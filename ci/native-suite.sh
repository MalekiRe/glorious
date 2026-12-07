#!/bin/sh
# End-to-end native test suite: compiles and runs every program in
# `tests/formal/*.glorious`, `bench/*.glorious`, and `examples/*.glorious`
# using the Stage 2 compiler (`GLORIOUS`, default `build/bootstrap/glorious2`),
# checking any `// input:` and `// expect:` annotations.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd)
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/runtime/libglorious_rt.a}
export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

if [ ! -x "$G" ]; then
    echo "no compiler at $G: run \`sh bootstrap/bootstrap.sh\` first" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/glorious-native-suite-XXXXXX")
trap 'rm -rf "$work"' EXIT

passed=0
failed=0
total=0

run_one() {
    f=$1
    total=$((total + 1))
    bin="$work/prog"
    rm -f "$bin"
    if ! "$G" native "$f" -o "$bin" --library "$lib" >"$work/comp.out" 2>"$work/comp.err"; then
        echo "FAIL [compile]: $f"
        head -n 20 "$work/comp.err"
        failed=$((failed + 1))
        return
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
    ' expf="$work/expect" inpf="$work/input" "$f"

    rm -f "$work/run.out" "$work/run.err"
    if [ -s "$work/input" ]; then
        # shellcheck disable=SC2046
        if ! timeout 30 "$bin" $(cat "$work/input") >"$work/run.out" 2>"$work/run.err"; then
            echo "FAIL [run]: $f"
            head -n 20 "$work/run.err"
            failed=$((failed + 1))
            rm -f "$work/expect" "$work/input"
            return
        fi
    else
        if ! timeout 30 "$bin" >"$work/run.out" 2>"$work/run.err"; then
            echo "FAIL [run]: $f"
            head -n 20 "$work/run.err"
            failed=$((failed + 1))
            rm -f "$work/expect" "$work/input"
            return
        fi
    fi

    if [ -f "$work/expect" ]; then
        if ! cmp -s "$work/expect" "$work/run.out"; then
            echo "FAIL [expect]: $f"
            diff -u "$work/expect" "$work/run.out" | head -n 20 || true
            failed=$((failed + 1))
            rm -f "$work/expect" "$work/input"
            return
        fi
    fi

    rm -f "$work/expect" "$work/input"
    passed=$((passed + 1))
}

for dir in "$root/tests/formal" "$root/bench" "$root/examples"; do
    for f in "$dir"/*.glorious; do
        [ -f "$f" ] || continue
        run_one "$f"
    done
done

echo "NATIVE SUITE: $passed/$total passed ($failed failed)"
[ "$failed" -eq 0 ]
