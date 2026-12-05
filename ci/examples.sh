#!/bin/sh
# The examples and `covey`'s programs that say what they should give, run
# and held to it. Such a program starts with comment lines:
#
#   // input: 3 4        (optional) the numbers it is given (`glorious run
#                        PROGRAM 3 4`, as `glorious selftest` gives them)
#   // expect:
#   // what it writes, a comment line each
#
# What it writes (standard output, then standard error) is read with the
# program's path before a message (`PATH: `) made `error: `, and `the program
# went wrong...` made `went wrong`. `// error containing: TEXT` as the
# expected text: it should be refused, with TEXT in what it says. Run from
# anywhere; `GLORIOUS`: the compiler (default the repository's); `JOBS`
# programs at a time (default 12); `TIMEOUT` seconds each (default 300).
# Says how many differ, and how; exits 1 if any do.
#
#   sh ci/examples.sh [PROGRAM...]     (default: every one)
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
G=${GLORIOUS:-$root/.lake/build/bin/glorious}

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
    (cd "$root" && timeout "${TIMEOUT:-300}" "$G" run "$p" $input < /dev/null > "$work/out" 2> "$work/err")
    got=$(cat "$work/out" "$work/err" | sed -e 's/^[^[:space:]]*\.glorious: /error: /' -e 's/^the program went wrong.*$/went wrong/')
    case $expect in
        "error containing: "*)
            want=${expect#error containing: }
            case $got in "error: "*"$want"*) ok=yes ;; *) ok=no ;; esac ;;
        *) if [ "$got" = "$expect" ]; then ok=yes; else ok=no; fi ;;
    esac
    if [ $ok = yes ]; then echo "ok $p"; else
        echo "===== $(basename "$p")"
        echo "EXP: $(printf '%s' "$expect" | tr '\n' '|' | cut -c1-200)"
        echo "GOT: $(printf '%s' "$got" | tr '\n' '|' | cut -c1-300)"
    fi
    exit 0
fi

if [ $# -eq 0 ]; then set -- "$root"/examples/*.glorious "$root"/covey/*.glorious; fi
results=$(for p in "$@"; do printf '%s/%s\n' "$(cd "$(dirname "$p")" && pwd)" "$(basename "$p")"; done |
    sort | xargs -P "${JOBS:-12}" -n 1 sh "$0" --one)
total=$(printf '%s\n' "$results" | grep -c '^ok \|^=====' || true)
bad=$(printf '%s\n' "$results" | grep -c '^=====' || true)
echo "$total programs, $bad differ"
printf '%s\n' "$results" | grep -v '^ok ' || true
[ "$bad" -eq 0 ]
