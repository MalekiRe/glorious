#!/bin/sh
# Everything that is checked before a change is kept, from the repository
# alone: what the integrator's full verification runs, step by step, a line
# for each saying what it found, and every step's whole output kept in
# `LOGS` (default a new temporary directory). Exits 1 if a step failed.
#
#   sh tests/ci/verify.sh [STEP...]      (default: every step, in this order)
#
#   build     stage 1 (`lake build glorious`) and the VM (`cargo build
#             --release` in `vm`); `QUICK=1` with `-Kquick=1`, `QUICK=0` as
#             a release is built (`-R`), unset as it was last configured
#   selftest  `glorious selftest` with the Rust VM: every test program and
#             example compiled and run on the VM (on Core and the Lean
#             bytecode machine too with `GLORIOUS_LEAN=1`), and the checks of
#             `Glorious/Checks.lean`
#   errors    the error cases, `tests/ci/errcases` (`ci/expect.sh`, each compiled
#             from nothing; `ERRCASES` names another directory)
#   conformance  the conformance suite (`conformance/run.sh`), each case
#             built natively and run: every case passes or is a known
#             failure its README lists; `CHAPTERS` names chapters
#             (`01-authority.cases ...`) to run alone
#   native    every test program built natively gives what the interpreter
#             gives (`vm/check-native.sh --one` on each, from the IR
#             `glorious natives` writes of them all in one process)
#   memory    under AddressSanitizer, no program reads or writes memory it
#             should not, and none leaves any unreached (`vm/check-memory.sh
#             --one` on each, as `native`)
#   backends  `vm/check-backends.sh`: the VM, and built ahead of time
#             (native, memory and backends share one `glorious cases`)
#   examples  `tests/ci/examples.sh`: the examples, covey's programs and
#             `tests/ci/examples`'s that say what they give, by `glorious run`
#   fleet     `packages/covey/fleet.glorious` compiled from nothing and run: ends `0`
#   tools     the language server's and glorious-build's tests, and the
#             layout engine's (`ci/doccheck.sh`)
#   formal    the Stage 2 formal validator (`compiler/stage2/formal/core_check.glorious`)
#             compiled and run on the VM, plus `glorious formal` across
#             `tests/formal/*.glorious` verifying Layers 1, 2A, and 2B pass
#   bench     `tests/bench/run.sh` and `tests/bench/compile.sh` (its budgets): reported,
#             never failing
#
# What is known to differ, and why, is in `ci/known.txt`: errors, native
# and memory report it and do not fail for it (`ci/known.sh`).
# `SHARD=K/N` (native, memory; conformance by chapter): only every Nth test
# program (chapter) from the Kth,
# for running one step on several machines; `CASES=DIR`: the test programs
# a `glorious cases DIR` wrote before, not written again. `JOBS`: programs
# at a time (default: as many as there are cores, but no more than one for
# each 3 GB of memory available beyond 2 GB; also `GLORIOUS_JOBS`, the
# programs `glorious selftest` and `glorious cases` compile at a time, and
# the selftest runs on the VM, unless that is set). Needs Lean's `lake`
# (build), Rust's `cargo` and `rustc` (build, bench) and clang (native,
# memory, tools, bench). Like the integrator's, the native and memory steps
# empty the compiler's build directories in the user's cache when they are
# done. Each step says how little memory was left while it ran.
set -u
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root" || exit 1
find_glorious() {
    if [ -n "${GLORIOUS_BIN:-}" ] && [ -x "$GLORIOUS_BIN" ]; then
        printf '%s\n' "$GLORIOUS_BIN"
    elif [ -n "${GLORIOUS:-}" ] && [ -x "$GLORIOUS" ]; then
        printf '%s\n' "$GLORIOUS"
    elif [ -x "$root/build/bootstrap/glorious2" ]; then
        printf '%s\n' "$root/build/bootstrap/glorious2"
    elif [ -x "$root/build/glorious2" ]; then
        printf '%s\n' "$root/build/glorious2"
    elif command -v glorious2 >/dev/null 2>&1; then
        command -v glorious2
    elif command -v glorious2-base >/dev/null 2>&1; then
        command -v glorious2-base
    else
        printf '%s\n' "$root/build/bootstrap/glorious2"
    fi
}
G=$(find_glorious)
export GLORIOUS="$G"
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"
VM=$root/compiler/vm/target/release/glorious-vm
LOGS=${LOGS:-$(mktemp -d "${TMPDIR:-/tmp}/glorious-verify.XXXXXX")}
mkdir -p "$LOGS"
all="build selftest errors conformance native memory backends examples fleet tools formal bench"

if [ -z "${JOBS:-}" ]; then
    JOBS=$(awk -v cores="$(nproc)" '/^MemAvailable:/ {
        n = int(($2 / 1048576 - 2) / 3); if (n > cores) n = cores; if (n < 1) n = 1; print n }' /proc/meminfo)
fi
GLORIOUS_JOBS=${GLORIOUS_JOBS:-$JOBS}
export JOBS GLORIOUS_JOBS
# (On GitHub's runners: where memory runs out, the kernel stops what this
# starts, not the runner's own agent, which would leave the job with no log.)
if [ -n "${GITHUB_ACTIONS:-}" ]; then echo 1000 > /proc/self/oom_score_adj; fi

# What a step says goes to the terminal (descriptor 3); the rest to its log.
say() { echo "$*" >&3; }
built() {
    [ -x "$G" ] && return 0
    say "not built: run \`sh tests/ci/verify.sh build\` or \`make bootstrap-c99\` first"
    return 1
}
# The build directories the native programs leave (`glorious native` keeps
# one for each path it compiles).
empty_cache() {
    rm -rf "${XDG_CACHE_HOME:-$HOME/.cache}/glorious/build"
    mkdir -p "${XDG_CACHE_HOME:-$HOME/.cache}/glorious/build"
}

# `programs`: the test programs, in $programs: those of `CASES`, a
# directory `glorious cases` wrote before, or written by `glorious cases`
# once in this run, for every step that runs them (removed when it ends).
written=
trap 'rm -rf "$written"' EXIT
programs() {
    if [ -n "${CASES:-}" ]; then programs=$(cd "$CASES" && pwd); return 0; fi
    if [ -z "$written" ]; then
        written=$(mktemp -d)
        "$G" cases "$written" > /dev/null || { rm -rf "$written"; written=; return 1; }
    fi
    programs=$written
}

# `sharded SCRIPT RESULTS`: the test programs (`programs`), and SCRIPT's
# check of one program (`--one`) run on those of this shard (`SHARD`,
# default all of them, `1/1`); what each said in $dir/RESULTS, the programs
# in $dir/shard. The shard's programs are compiled in one process
# (`glorious natives`), and each checked as soon as its IR is written; any
# it did not get to (had it stopped) checked after, each compiled by itself.
sharded() {
    programs || return 1
    dir=$(mktemp -d)
    for f in "$programs"/*; do ln -s "$f" "$dir/"; done
    k=${SHARD:-1/1}
    n=${k#*/}
    k=${k%/*}
    printf '%s\n' "$dir"/*.gbc | awk -v k="$k" -v n="$n" '(NR - 1) % n == k - 1' > "$dir/shard"
    "$G" natives < "$dir/shard" | tee "$dir/natives" | xargs -P "$JOBS" -n 1 sh "$root/$1" --one > "$dir/$2" 2>&1
    grep -vxFf "$dir/natives" "$dir/shard" | xargs -r -P "$JOBS" -n 1 sh "$root/$1" --one >> "$dir/$2" 2>&1
    return 0
}

step_build() {
    (cd compiler/proofs && lake build -R) || { say "GloriousFormal proofs do not build"; return 1; }
    (cd compiler/vm && cargo build --release) || { say "the VM does not build"; return 1; }
    if [ ! -x "$G" ]; then
        sh compiler/bootstrap/bootstrap.sh build/bootstrap || { say "C99 bootstrap failed"; return 1; }
        G=$root/build/bootstrap/glorious2
        export GLORIOUS="$G"
    fi
    say "GloriousFormal, VM, and glorious2 built"
}

step_selftest() {
    built || return 1
    GLORIOUS="$G" sh tests/ci/native-suite.sh
    rc=$?
    line=$(tail -n 3 "$log" | tr '\n' ' ')
    say "${line:-no summary (exit $rc)}"
    [ "$rc" -eq 0 ]
}

step_errors() {
    built || return 1
    GLORIOUS_FRESH=1 sh tests/ci/expect.sh "${ERRCASES:-tests/ci/errcases}"
    rc=$?
    say "$(grep -m 1 '^[0-9]* cases, ' "$log" || echo "no summary (exit $rc)")"
    [ "$rc" -eq 0 ]
}

step_conformance() {
    built || return 1
    if [ -n "${CHAPTERS:-}" ]; then
        # shellcheck disable=SC2086
        set -- $CHAPTERS
    else
        # (A shard: every Nth chapter from the Kth.)
        k=${SHARD:-1/1}
        n=${k#*/}
        k=${k%/*}
        # shellcheck disable=SC2046
        set -- $(printf '%s\n' tests/conformance/*.cases | awk -v k="$k" -v n="$n" '(NR - 1) % n == k - 1')
    fi
    [ $# -gt 0 ] || { say "no chapters"; return 1; }
    GLORIOUS="$G" bash tests/conformance/run.sh -P "$JOBS" "$@"
    rc=$?
    # (`total CASES PASSED FAILED KNOWN`.)
    line=$(awk '$1 == "total" { printf "%d cases: %d passed, %d failed, %d known failures", $2, $3, $4, $5 }' "$log")
    say "${line:-no summary (exit $rc)} in $# chapters${SHARD:+ (shard $SHARD)}"
    [ "$rc" -eq 0 ]
}

# `key FILE`: how `ci/known.txt` names a test program: by its text.
key() { echo "case:$(sha256sum < "$1" | cut -c1-16)"; }
# `listed CHECK STEM`: whether `ci/known.txt` lists the program STEM.glorious
# for CHECK; if it does, says so, with the reason.
listed() {
    reason=$(sh tests/ci/known.sh "$1" "$(key "$2.glorious")") || return 1
    echo "known: $2 ($reason)"
}
# `program STEM`: the program, for a log to show what it was.
program() { head -c 600 "$1.glorious" | sed 's/^/    | /'; echo; }

step_native() {
    built || return 1
    sharded vm/check-native.sh results || return 1
    total=$(wc -l < "$dir/results")
    same=$(grep -c '^same$' "$dir/results")
    known=0
    new=0
    sed -n 's/^differs: //p' "$dir/results" > "$dir/differs"
    while read -r stem; do
        if listed native "$stem"; then known=$((known + 1)); else
            new=$((new + 1))
            echo "differs: $stem ($(key "$stem.glorious"))"
            program "$stem"
            echo "  interpreted:"; head -n 10 "$stem.want" | sed 's/^/    /'
            echo "  natively:"; head -n 10 "$stem.got" | sed 's/^/    /'
        fi
    done < "$dir/differs"
    unbuilt=$(grep -c '^not built' "$dir/results")
    grep '^not built' "$dir/results" | sort | uniq -c | sort -rn | head -30
    rm -rf "$dir"
    empty_cache
    say "$total programs${SHARD:+ (shard $SHARD)}: $same native as interpreted, $known known to differ (ci/known.txt), $new differ, $unbuilt not built"
    [ "$total" -gt 0 ] && [ "$new" -eq 0 ] && [ "$unbuilt" -eq 0 ]
}

step_memory() {
    built || return 1
    sharded vm/check-memory.sh memory || return 1
    total=$(wc -l < "$dir/shard")
    known=0
    errors=0
    leaks=0
    sed -n 's/^errors: \([^ ]*\).*/\1/p' "$dir/memory" > "$dir/errors"
    while read -r stem; do
        if listed memory "$stem"; then known=$((known + 1)); else
            errors=$((errors + 1))
            grep "^errors: $stem " "$dir/memory"
            program "$stem"
            grep -m 1 -A 12 'ERROR: AddressSanitizer' "$stem.asan" | sed 's/^/    /'
        fi
    done < "$dir/errors"
    sed -n 's/^leaks [0-9]* bytes: //p' "$dir/memory" > "$dir/leaks"
    while read -r stem; do
        if listed memory "$stem"; then known=$((known + 1)); else
            leaks=$((leaks + 1))
            grep ": $stem\$" "$dir/memory"
            program "$stem"
            grep -m 1 -A 12 'ERROR: LeakSanitizer' "$stem.asan" | sed 's/^/    /'
        fi
    done < "$dir/leaks"
    rm -rf "$dir"
    empty_cache
    say "$total programs${SHARD:+ (shard $SHARD)}: $errors with memory errors, $leaks leaving memory nothing reaches, $known known (ci/known.txt)"
    [ "$total" -gt 0 ] && [ "$errors" -eq 0 ] && [ "$leaks" -eq 0 ]
}

step_backends() {
    built || return 1
    programs || return 1
    CASES=$programs sh vm/check-backends.sh
    differ=$(grep -c 'built ahead of time, differs$\|building ahead of time failed$' "$log")
    say "$(grep -m 1 'programs on the interpreter' "$log" || echo "no summary"), $differ differ"
    [ "$differ" -eq 0 ] && grep -q 'programs on the interpreter' "$log"
}

step_examples() {
    built || return 1
    sh tests/ci/examples.sh
    rc=$?
    say "$(grep -m 1 '^[0-9]* programs, ' "$log" || echo "no summary (exit $rc)")"
    [ "$rc" -eq 0 ]
}

step_fleet() {
    built || return 1
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/glorious-fleet.XXXXXX")
    if "$G" native packages/covey/fleet.glorious -o "$tmp/fleet" --library "$GLORIOUS_LIBRARY" \
        && timeout "${FLEET_TIMEOUT:-1800}" "$tmp/fleet"; then
        rc=0
    else
        rc=$?
    fi
    rm -rf "$tmp"
    last=$(tail -n 1 "$log")
    say "ends with \`$last\` (exit $rc)"
    [ "$rc" -eq 0 ]
}

step_tools() {
    built || return 1
    ok=0
    echo "== packages/tools/lsp/test/run.sh"
    sh packages/tools/lsp/test/run.sh || ok=1
    lsp=$(grep '^[0-9]* passed, [0-9]* failed' "$log" | tail -n 1)
    echo "== packages/tools/build/test/run.sh"
    sh packages/tools/build/test/run.sh || ok=1
    build=$(grep '^glorious-build: ' "$log" | tail -n 1)
    echo "== ci/doccheck.sh"
    sh tests/ci/doccheck.sh || ok=1
    doc=$(grep '^doccheck: \|^FAIL: ' "$log" | tail -n 1)
    say "language server: ${lsp:-no summary}; ${build:-glorious-build: no summary}; ${doc:-doccheck: no summary}"
    return $ok
}

step_formal() {
    built || return 1
    ok=0
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/glorious-formal.XXXXXX")
    echo "== compiler/stage2/formal/core_check.glorious (native build + run)"
    if "$G" native compiler/stage2/formal/core_check.glorious -o "$tmp/core_check" --library "$GLORIOUS_LIBRARY" && "$tmp/core_check"; then
        s2="core_check.glorious ok"
    else
        s2="core_check.glorious FAILED"
        ok=1
    fi
    passed=0
    total=0
    for f in tests/formal/*.glorious; do
        total=$((total + 1))
        echo "== glorious2 check + native $f"
        if "$G" check "$f" --library "$GLORIOUS_LIBRARY" \
            && "$G" native "$f" -o "$tmp/f_$total" --library "$GLORIOUS_LIBRARY" \
            && "$tmp/f_$total" > /dev/null; then
            passed=$((passed + 1))
        else
            ok=1
        fi
    done
    rm -rf "$tmp"
    say "$s2; $passed/$total formal programs checked and ran natively"
    return "$ok"
}

step_bench() {
    built || return 1
    echo "== tests/bench/run.sh (ms, best of three)"
    sh tests/bench/run.sh
    echo "== tests/bench/compile.sh"
    if sh tests/bench/compile.sh; then budgets="within their budgets"; else budgets="OVER a budget (or failed)"; fi
    sed -n '/^== bench\/run.sh/,$p' "$log" >&3
    if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
        { echo '### Benchmarks'; echo '```'; sed -n '/^== bench\/run.sh/,$p' "$log"; echo '```'; } >> "$GITHUB_STEP_SUMMARY"
    fi
    say "compile times $budgets (reported, not failing)"
}

# shellcheck disable=SC2086
if [ $# -eq 0 ]; then set -- $all; fi
for step in "$@"; do
    case " $all " in *" $step "*) ;; *)
        echo "no step \`$step\`; the steps: $all" >&2
        exit 64 ;;
    esac
done

failed=
for step in "$@"; do
    log=$LOGS/$step.log
    printf '%s: ' "$(echo "$step" | tr '[:lower:]' '[:upper:]')"
    # (The memory available, every five seconds while the step runs.)
    (while :; do awk '/^MemAvailable:/ { print int($2 / 1024) }' /proc/meminfo; sleep 5; done) > "$LOGS/$step.memory" &
    sampler=$!
    if "step_$step" 3>&1 > "$log" 2>&1; then ok=1; else ok=0; fi
    kill "$sampler" 2> /dev/null
    echo "  (memory available: at least $(sort -n "$LOGS/$step.memory" | head -n 1) MB of $(awk '/^MemTotal:/ { print int($2 / 1024) }' /proc/meminfo) MB while it ran)"
    if [ $ok = 0 ]; then
        failed="$failed $step"
        echo "  (the end of $log:)"
        tail -n 40 "$log" | sed 's/^/  | /'
    fi
done
echo "logs in $LOGS"
if [ -n "$failed" ]; then echo "failed:$failed"; exit 1; fi
echo "every step passed"
