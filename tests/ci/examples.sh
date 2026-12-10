#!/bin/sh
# The examples, `covey`'s programs and `tests/ci/examples`'s that say what they
# should give, run with `glorious run` and held to it. Such a program starts
# with comment lines:
#
#   // input: 3 4        (optional) the numbers it is given (`glorious run
#                        PROGRAM 3 4`, as `glorious selftest` gives them)
#   // expect:
#   // what it writes, a comment line each
#
# What it writes (standard output, then standard error) is read with the
# program's path before a message (`PATH: `) made `error: `, and `the program
# went wrong...` made `went wrong`. The expected text is the selftest's,
# which `glorious run` shows differently in two ways, both held to:
#   - a last line `()` is what `main` gave, which `glorious run` does not
#     show: what it writes is the rest, and no `()`;
#   - `went wrong` alone: the program went wrong, and what it wrote before
#     is not written down: `went wrong` is the last line it writes.
#     (Anything else is held to as it is: `tests/ci/examples` has a program that
#     writes, then goes wrong, the whole of it expected.)
# `// error containing: TEXT`: it should be refused, with TEXT in what it
# says. Run from anywhere; `GLORIOUS`: the compiler (default the
# repository's); `JOBS` programs at a time (default: as many as there are
# cores); `TIMEOUT` seconds
# each (default 1200: packages/covey/remote.glorious took over five minutes on a
# busy machine). Says how many differ, and how; exits 1 if any do.
#
#   sh tests/ci/examples.sh [PROGRAM...]     (default: every one)
set -u
root=$(cd "$(dirname "$0")/../.." && pwd)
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

if [ "${1:-}" = "--one" ]; then
    p=$2
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    # The comment lines at the top: `I numbers`, `F` where `// expect:` is,
    # `E line` each expected line after it.
    awk '!/^\/\// { exit }
        /^\/\/ input:/ { print "I" substr($0, 10); next }
        /^\/\/ expect:/ { found = 1; print "F"; next }
        found { print "E" substr($0, 4) }' "$p" > "$work/head"
    grep -q '^F' "$work/head" || exit 0
    expect=$(sed -n 's/^E//p' "$work/head")
    input=$(sed -n 's/^I//p' "$work/head" | tail -n 1 | tr ' ' '\n' | grep -E '^-?[0-9]+$' | tr '\n' ' ')
    # shellcheck disable=SC2086
    (cd "$root" && timeout "${TIMEOUT:-1200}" sh "$root/tests/ci/run-native.sh" "$p" $input < /dev/null > "$work/out" 2> "$work/err")
    got=$(cat "$work/out" "$work/err" | sed -e 's/^[^[:space:]]*\.glorious: /error: /' -e 's/^the program went wrong.*$/went wrong/')
    case $expect in
        "error containing: "*)
            want=${expect#error containing: }
            case $got in "error: "*"$want"*|*"$want"*) ok=yes ;; *) ok=no ;; esac ;;
        "went wrong")
            if [ "$(printf '%s\n' "$got" | tail -n 1)" = "went wrong" ]; then ok=yes; else ok=no; fi ;;
        *)
            want=$expect
            if [ "$(printf '%s\n' "$expect" | tail -n 1)" = "()" ]; then want=$(printf '%s\n' "$expect" | sed '$d'); fi
            if [ "$got" = "$want" ]; then ok=yes; else ok=no; fi ;;
    esac
    if [ $ok = yes ]; then echo "ok $p"; else
        echo "===== $(basename "$p")"
        echo "EXP: $(printf '%s' "$expect" | tr '\n' '|' | cut -c1-200)"
        echo "GOT: $(printf '%s' "$got" | tr '\n' '|' | cut -c1-300)"
    fi
    exit 0
fi

if [ $# -eq 0 ]; then set -- "$root"/packages/examples/*.glorious "$root"/packages/covey/*.glorious "$root"/tests/ci/examples/*.glorious; fi
results=$(for p in "$@"; do printf '%s/%s\n' "$(cd "$(dirname "$p")" && pwd)" "$(basename "$p")"; done |
    sort | xargs -P "${JOBS:-$(nproc)}" -n 1 sh "$0" --one)
total=$(printf '%s\n' "$results" | grep -c '^ok \|^=====' || true)
bad=$(printf '%s\n' "$results" | grep -c '^=====' || true)
echo "$total programs, $bad differ"
printf '%s\n' "$results" | grep -v '^ok ' || true
[ "$bad" -eq 0 ]
