#!/bin/sh
# End-to-end native test suite: compiles and runs every program in
# `tests/formal/*.glorious`, `tests/bench/*.glorious`, and `examples/*.glorious`
# using the Stage 2 compiler (`GLORIOUS`, default `build/bootstrap/glorious2`),
# checking any `// input:` and `// expect:` annotations.
# Runs tests in parallel (override concurrency via `GLORIOUS_JOBS=N`).
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

if [ ! -x "$G" ]; then
    echo "no compiler at $G: run \`sh compiler/bootstrap/bootstrap.sh\` first" >&2
    exit 1
fi

jobs=${GLORIOUS_JOBS:-}
if [ -z "$jobs" ]; then
    if command -v nproc >/dev/null 2>&1; then
        jobs=$(nproc)
    elif command -v getconf >/dev/null 2>&1; then
        jobs=$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)
    else
        jobs=4
    fi
fi
[ "$jobs" -ge 1 ] 2>/dev/null || jobs=4

work=$(mktemp -d "${TMPDIR:-/tmp}/glorious-native-suite-XXXXXX")
trap 'rm -rf "$work"' EXIT

run_one() {
    idx=$1
    f=$2
    d="$work/t_$idx"
    mkdir -p "$d"
    bin="$d/prog"
    res="$d/result"
    log="$d/log"
    if ! "$G" native "$f" -o "$bin" --library "$lib" >"$d/comp.out" 2>"$d/comp.err"; then
        {
            echo "FAIL [compile]: $f"
            head -n 20 "$d/comp.err"
        } >"$log"
        echo FAIL >"$res"
        return 0
    fi

    # Extract // expect: and // input: blocks cleanly with awk.
    awk '
        BEGIN { mode = "" }
        {
            s = $0
            sub(/^[ \t]+/, "", s)
            if (index(s, "// expect:") == 1) {
                mode = "expect"
                rest = substr(s, 11)
                sub(/^[ \t]+/, "", rest)
                if (rest != "") print rest > expf
            } else if (index(s, "// input:") == 1) {
                mode = "input"
                rest = substr(s, 10)
                sub(/^[ \t]+/, "", rest)
                if (rest != "") print rest > inpf
            } else if (mode != "" && index(s, "//") == 1) {
                rest = substr(s, 3)
                sub(/^ /, "", rest)
                if (mode == "expect") print rest > expf
                else print rest > inpf
            } else {
                mode = ""
            }
        }
    ' expf="$d/expect" inpf="$d/input" "$f"

    if [ -s "$d/input" ]; then
        # shellcheck disable=SC2046
        if ! timeout 30 "$bin" $(cat "$d/input") >"$d/run.out" 2>"$d/run.err"; then
            {
                echo "FAIL [run]: $f"
                head -n 20 "$d/run.err"
            } >"$log"
            echo FAIL >"$res"
            return 0
        fi
    else
        if ! timeout 30 "$bin" >"$d/run.out" 2>"$d/run.err"; then
            {
                echo "FAIL [run]: $f"
                head -n 20 "$d/run.err"
            } >"$log"
            echo FAIL >"$res"
            return 0
        fi
    fi

    if [ -f "$d/expect" ]; then
        if ! cmp -s "$d/expect" "$d/run.out"; then
            {
                echo "FAIL [expect]: $f"
                diff -u "$d/expect" "$d/run.out" | head -n 20 || true
            } >"$log"
            echo FAIL >"$res"
            return 0
        fi
    fi

    echo PASS >"$res"
    return 0
}

total=0
active=0
for dir in "$root/tests/formal" "$root/tests/bench" "$root/packages/examples"; do
    for f in "$dir"/*.glorious; do
        [ -f "$f" ] || continue
        total=$((total + 1))
        run_one "$total" "$f" &
        active=$((active + 1))
        if [ "$active" -ge "$jobs" ]; then
            wait
            active=0
        fi
    done
done
wait

passed=0
failed=0
i=1
while [ "$i" -le "$total" ]; do
    d="$work/t_$i"
    if [ -f "$d/log" ]; then
        cat "$d/log"
    fi
    if [ -f "$d/result" ] && [ "$(cat "$d/result")" = "PASS" ]; then
        passed=$((passed + 1))
    else
        failed=$((failed + 1))
    fi
    i=$((i + 1))
done

echo "NATIVE SUITE: $passed/$total passed ($failed failed)"
[ "$failed" -eq 0 ]
