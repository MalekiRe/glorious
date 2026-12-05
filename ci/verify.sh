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
#   errors    the error cases (`ci/expect.sh`, each compiled from nothing):
#             `ERRCASES` names their directory, of `eN.glorious` and
#             `eN.expect`; they are not in the repository (skipped without)
#   expect    programs and what each writes (`ci/expect.sh`): `EXPECTCASES`
#             names their directory (skipped without)
#   native    `vm/check-native.sh`: every test program built natively gives
#             what the interpreter gives
#   memory    `vm/check-memory.sh`: under AddressSanitizer, no program reads
#             or writes memory it should not, and none leaves any unreached
#   backends  `vm/check-backends.sh`: the VM, and built ahead of time
#   examples  `ci/examples.sh`: the examples and covey's programs that say
#             what they give
#   fleet     `covey/fleet.glorious` compiled from nothing and run: ends `0`
#   tools     the language server's and glorious-build's tests, and the
#             layout engine's (`ci/doccheck.sh`)
#   bench     `bench/run.sh` and `bench/compile.sh` (its budgets): reported,
#             never failing
#
# `SHARD=K/N` (native, memory): only every Nth test program from the Kth,
# for running one step on several machines. `JOBS`: programs at a time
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
all="build selftest errors expect native memory backends examples fleet tools bench"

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

# `sharded SCRIPT RESULTS`: the test programs written out, and SCRIPT's
# check of one program (`--one`) run on those of this shard; what each said
# in $dir/RESULTS.
sharded() {
    dir=$(mktemp -d)
    "$G" cases "$dir" > /dev/null || return 1
    k=${SHARD%/*}
    n=${SHARD#*/}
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

# `cases DIR`: `ci/expect.sh` on DIR.
cases() {
    sh ci/expect.sh "$1"
    rc=$?
    say "$(grep -m 1 '^[0-9]* cases, ' "$log" || echo "no summary (exit $rc)")"
    [ "$rc" -eq 0 ]
}
step_errors() {
    if [ -z "${ERRCASES:-}" ]; then
        say "skipped: the error cases are not in the repository; ERRCASES=DIR names a directory of them"
        return 0
    fi
    built || return 1
    GLORIOUS_FRESH=1 cases "$ERRCASES"
}
step_expect() {
    if [ -z "${EXPECTCASES:-}" ]; then
        say "skipped: EXPECTCASES=DIR names a directory of NAME.glorious and NAME.expect"
        return 0
    fi
    built || return 1
    cases "$EXPECTCASES"
}

step_native() {
    built || return 1
    if [ -z "${SHARD:-}" ]; then
        sh vm/check-native.sh
        line=$(grep -m 1 'native as interpreted' "$log")
    else
        sharded vm/check-native.sh results || return 1
        total=$(wc -l < "$dir/results")
        same=$(grep -c '^same$' "$dir/results")
        line="$total programs: $same native as interpreted (shard $SHARD)"
        echo "$line"
        grep '^differs' "$dir/results" | sort | head -50
        grep '^not built' "$dir/results" | sort | uniq -c | sort -rn | head -30
        rm -rf "$dir"
    fi
    empty_cache
    say "${line:-no summary}"
    # (`N programs: M native as interpreted`: every one.)
    echo "$line" | awk '{ exit !($1 == $3 && $1 > 0) }'
}

step_memory() {
    built || return 1
    if [ -z "${SHARD:-}" ]; then
        sh vm/check-memory.sh
        line=$(grep -m 1 'with memory errors' "$log")
    else
        sharded vm/check-memory.sh memory || return 1
        total=$(wc -l < "$dir/shard")
        errors=$(grep -c '^errors' "$dir/memory")
        leaks=$(grep -c '^leaks' "$dir/memory")
        line="$total programs: $errors with memory errors, $leaks leaving memory nothing reaches (shard $SHARD)"
        echo "$line"
        grep '^errors' "$dir/memory" | sort | head -50
        grep '^leaks' "$dir/memory" | sort -t' ' -k2 -rn | head -30
        rm -rf "$dir"
    fi
    empty_cache
    say "${line:-no summary}"
    # (`N programs: E with memory errors, L leaving ...`: none of either.)
    echo "$line" | awk '{ exit !($1 > 0 && $3 == 0 && $7 == 0) }'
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
