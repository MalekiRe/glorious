#!/bin/sh
# Everything that is checked before a change is kept, from the repository
# alone: what the integrator's full verification runs, step by step, a line
# for each saying what it found, and every step's whole output kept in
# `LOGS` (default a new temporary directory). Exits 1 if a step failed.
#
#   sh ci/verify.sh [STEP...]      (default: every step, in this order)
#
#   build     stage 1 (`lake build glorious`) and the VM (`cargo build
#             --release` in `vm`); `QUICK=1` with `-Kquick=1`, `QUICK=0` as
#             a release is built (`-R`), unset as it was last configured
#   selftest  `glorious selftest` with the Rust VM: every test program and
#             example on Core, the Lean bytecode machine and the VM, and the
#             checks of `Glorious/Checks.lean`
#   errors    the error cases, `ci/errcases` (`ci/expect.sh`, each compiled
#             from nothing; `ERRCASES` names another directory)
#   conformance  the conformance suite (`conformance/run.sh`): every case
#             passes or is a known failure its README lists; `CHAPTERS`
#             names chapters (`01-authority.cases ...`) to run alone
#   native    every test program built natively gives what the interpreter
#             gives (`vm/check-native.sh --one` on each)
#   memory    under AddressSanitizer, no program reads or writes memory it
#             should not, and none leaves any unreached (`vm/check-memory.sh
#             --one` on each)
#   backends  `vm/check-backends.sh`: the VM, and built ahead of time
#   examples  `ci/examples.sh`: the examples, covey's programs and
#             `ci/examples`'s that say what they give, by `glorious run`
#   fleet     `covey/fleet.glorious` compiled from nothing and run: ends `0`
#   tools     the language server's and glorious-build's tests, and the
#             layout engine's (`ci/doccheck.sh`)
#   bench     `bench/run.sh` and `bench/compile.sh` (its budgets): reported,
#             never failing
#
# What is known to differ, and why, is in `ci/known.txt`: errors, native
# and memory report it and do not fail for it (`ci/known.sh`).
# `SHARD=K/N` (native, memory; conformance by chapter): only every Nth test
# program (chapter) from the Kth,
# for running one step on several machines; `CASES=DIR`: the test programs
# a `glorious cases DIR` wrote before, not written again. `JOBS`: programs at a time
# (default: as many as there are cores). Needs Lean's `lake` (build), Rust's
# `cargo` and `rustc` (build, bench) and clang (native, memory, tools,
# bench). Like the integrator's, the native and memory steps empty the
# compiler's build directories in the user's cache when they are done.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1
G=$root/.lake/build/bin/glorious
VM=$root/vm/target/release/glorious-vm
LOGS=${LOGS:-$(mktemp -d "${TMPDIR:-/tmp}/glorious-verify.XXXXXX")}
mkdir -p "$LOGS"
all="build selftest errors conformance native memory backends examples fleet tools bench"

# What a step says goes to the terminal (descriptor 3); the rest to its log.
say() { echo "$*" >&3; }
built() {
    [ -x "$G" ] && [ -x "$VM" ] && return 0
    say "not built: run \`sh ci/verify.sh build\` first"
    return 1
}
# The build directories the native programs leave (`glorious native` keeps
# one for each path it compiles).
empty_cache() {
    rm -rf "${XDG_CACHE_HOME:-$HOME/.cache}/glorious/build"
    mkdir -p "${XDG_CACHE_HOME:-$HOME/.cache}/glorious/build"
}

# `sharded SCRIPT RESULTS`: the test programs written out (or those of
# `CASES`, a directory `glorious cases` wrote before), and SCRIPT's check of
# one program (`--one`) run on those of this shard (`SHARD`, default all of
# them, `1/1`); what each said in $dir/RESULTS, the programs in $dir/shard.
sharded() {
    dir=$(mktemp -d)
    if [ -n "${CASES:-}" ]; then
        for f in "$(cd "$CASES" && pwd)"/*; do ln -s "$f" "$dir/"; done
    else
        "$G" cases "$dir" > /dev/null || return 1
    fi
    k=${SHARD:-1/1}
    n=${k#*/}
    k=${k%/*}
    printf '%s\n' "$dir"/*.gbc | awk -v k="$k" -v n="$n" '(NR - 1) % n == k - 1' > "$dir/shard"
    xargs -P "${JOBS:-$(nproc)}" -n 1 sh "$root/$1" --one < "$dir/shard" > "$dir/$2" 2>&1
    return 0
}

step_build() {
    case ${QUICK-} in
        1) set -- -R -Kquick=1 ;;
        0) set -- -R ;;
        *) set -- ;;
    esac
    lake build "$@" glorious || { say "stage 1 does not build"; return 1; }
    (cd vm && cargo build --release) || { say "the VM does not build"; return 1; }
    say "stage 1 and the VM built"
}

step_selftest() {
    built || return 1
    timeout "${SELFTEST_TIMEOUT:-7200}" "$G" selftest "$VM"
    rc=$?
    line=$(grep 'checks: [0-9]* failures' "$log" | tail -n 1)
    say "${line:-no summary (exit $rc)}"
    [ "$rc" -eq 0 ]
}

step_errors() {
    built || return 1
    GLORIOUS_FRESH=1 sh ci/expect.sh "${ERRCASES:-ci/errcases}"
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
        set -- $(printf '%s\n' conformance/*.cases | awk -v k="$k" -v n="$n" '(NR - 1) % n == k - 1')
    fi
    [ $# -gt 0 ] || { say "no chapters"; return 1; }
    bash conformance/run.sh -P "${JOBS:-$(nproc)}" "$@"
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
    reason=$(sh ci/known.sh "$1" "$(key "$2.glorious")") || return 1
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
    sh vm/check-backends.sh
    differ=$(grep -c 'built ahead of time, differs$\|building ahead of time failed$' "$log")
    say "$(grep -m 1 'programs on the interpreter' "$log" || echo "no summary"), $differ differ"
    [ "$differ" -eq 0 ] && grep -q 'programs on the interpreter' "$log"
}

step_examples() {
    built || return 1
    sh ci/examples.sh
    rc=$?
    say "$(grep -m 1 '^[0-9]* programs, ' "$log" || echo "no summary (exit $rc)")"
    [ "$rc" -eq 0 ]
}

step_fleet() {
    built || return 1
    GLORIOUS_FRESH=1 timeout "${FLEET_TIMEOUT:-1800}" "$G" run covey/fleet.glorious
    last=$(tail -n 1 "$log")
    say "ends with \`$last\`"
    [ "$last" = 0 ]
}

step_tools() {
    built || return 1
    ok=0
    echo "== tools/lsp/test/run.sh"
    sh tools/lsp/test/run.sh || ok=1
    lsp=$(grep '^[0-9]* passed, [0-9]* failed' "$log" | tail -n 1)
    echo "== tools/build/test/run.sh"
    sh tools/build/test/run.sh || ok=1
    build=$(grep '^glorious-build: ' "$log" | tail -n 1)
    echo "== ci/doccheck.sh"
    sh ci/doccheck.sh || ok=1
    doc=$(grep '^doccheck: \|^FAIL: ' "$log" | tail -n 1)
    say "language server: ${lsp:-no summary}; ${build:-glorious-build: no summary}; ${doc:-doccheck: no summary}"
    return $ok
}

step_bench() {
    built || return 1
    echo "== bench/run.sh (ms, best of three)"
    sh bench/run.sh
    echo "== bench/compile.sh"
    if sh bench/compile.sh; then budgets="within their budgets"; else budgets="OVER a budget (or failed)"; fi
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
    if "step_$step" 3>&1 > "$log" 2>&1; then :; else
        failed="$failed $step"
        echo "  (the end of $log:)"
        tail -n 40 "$log" | sed 's/^/  | /'
    fi
done
echo "logs in $LOGS"
if [ -n "$failed" ]; then echo "failed:$failed"; exit 1; fi
echo "every step passed"
