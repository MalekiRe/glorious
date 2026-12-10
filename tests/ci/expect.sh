#!/bin/sh
# Programs and what running each should give: every `NAME.glorious` in DIR
# with a `NAME.expect` beside it is run (`glorious run`, from DIR, nothing on
# its input, `TIMEOUT` seconds, default 60) and what it writes compared
# with the expected text. Both are read the same way first: lines starting
# `Wall` dropped, the program's path before a message (`NAME.glorious: `)
# and an `error: ` at the start of a line taken away, `the program went
# wrong...` read as `went wrong`, and spaces at the ends of lines ignored.
# Says how many differ, and how; exits 1 if any do, but for those
# `ci/known.txt` lists (check `expect`, the program by its path from the
# repository's root), which are said with the reason it gives.
#
#   sh tests/ci/expect.sh DIR
#
# The error cases (`eN.glorious` and `eN.expect`, each a program the
# compiler refuses and its messages) are such a directory; run them with
# `GLORIOUS_FRESH=1`, so that nothing an earlier compile kept is read.
# `GLORIOUS`: the compiler (default the one this repository builds); `JOBS`
# programs at a time (default: as many as there are cores).
set -u
root=$(cd "$(dirname "$0")/../.." && pwd)
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
export GLORIOUS="$G"
export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

if [ ! -x "$G" ]; then
    echo "no compiler at $G: set GLORIOUS or run \`sh compiler/bootstrap/bootstrap.sh\` first" >&2
    exit 1
fi

# `normalize PATH NAME`: standard input read as said above.
normalize() {
    awk -v long="$1: " -v short="$2: " '
        function strip(s, p,   i, out) {
            out = ""
            while ((i = index(s, p)) > 0) { out = out substr(s, 1, i - 1); s = substr(s, i + length(p)) }
            return out s
        }
        /^Wall/ { next }
        {
            s = strip(strip($0, long), short)
            sub(/^error: /, "", s)
            if (s ~ /^the program went wrong/) s = "went wrong"
            sub(/[ \t\r]+$/, "", s)
            print s
        }'
}

if [ "${1:-}" = "--one" ]; then
    f=$2
    dir=$(dirname "$f")
    name=$(basename "$f")
    exp="${f%.glorious}.expect"
    first=$(head -n 1 "$exp" 2>/dev/null || true)
    is_err=0
    case "$first" in
        error:*|Error\[*|[0-9]*:[0-9]*:*) is_err=1 ;;
    esac
    if [ "$is_err" -eq 1 ]; then
        if [ "${EXPECT_REJECT_ONLY:-0}" = "1" ]; then
            (cd "$dir" && timeout "${TIMEOUT:-15}" "$G" check --library "$lib" "$name" < /dev/null >/dev/null 2>&1)
            rc=$?
            rel=${f#"$root"/}
            if [ "$rc" -eq 0 ]; then
                if reason=$(sh "$root/tests/ci/known.sh" expect "$rel"); then echo "KNOWN $name: $reason"; exit 0; fi
                echo "DIFF $name (accepted with RC=0)"
            elif [ "$rc" -eq 124 ]; then
                echo "DIFF $name (timed out)"
            fi
            exit 0
        fi
        got=$(cd "$dir" && timeout "${TIMEOUT:-15}" "$G" check --library "$lib" "$name" < /dev/null 2>&1 | normalize "$f" "$name")
    else
        tmpbin=$(mktemp "${TMPDIR:-/tmp}/glorious-expect-XXXXXX")
        if comp=$(cd "$dir" && timeout "${TIMEOUT:-60}" "$G" native --library "$lib" "$name" -o "$tmpbin" < /dev/null 2>&1); then
            got=$(timeout "${TIMEOUT:-60}" "$tmpbin" < /dev/null 2>&1 | normalize "$f" "$name")
        else
            got=$(printf '%s\n' "$comp" | normalize "$f" "$name")
        fi
        rm -f "$tmpbin"
    fi
    want=$(normalize "$f" "$name" < "$exp")
    rel=${f#"$root"/}
    if [ "$got" != "$want" ]; then
        if reason=$(sh "$root/tests/ci/known.sh" expect "$rel"); then echo "KNOWN $name: $reason"; exit 0; fi
        echo "DIFF $name"
        t=$(mktemp)
        printf '%s\n' "$want" > "$t"
        printf '%s\n' "$got" | diff "$t" - | head -10 | sed 's/^/    /'
        rm -f "$t"
    elif sh "$root/tests/ci/known.sh" expect "$rel" > /dev/null; then
        echo "PASSES $name, which ci/known.txt says differs: take it out of the list"
    fi
    exit 0
fi

if [ $# -ne 1 ] || [ ! -d "$1" ]; then
    echo "usage: sh tests/ci/expect.sh DIR (a directory of NAME.glorious and NAME.expect)" >&2
    exit 64
fi
dir=$(cd "$1" && pwd)
list=$(mktemp)
trap 'rm -rf "$list"' EXIT
for f in "$dir"/*.glorious; do
    [ -e "${f%.glorious}.expect" ] && printf '%s\n' "$f"
done > "$list"
total=$(wc -l < "$list")
if [ "$total" -eq 0 ]; then echo "$dir: no NAME.glorious with a NAME.expect"; exit 1; fi
results=$(xargs -P "${JOBS:-$(nproc)}" -n 1 sh "$0" --one < "$list")
differ=$(printf '%s\n' "$results" | grep -c '^DIFF' || true)
known=$(printf '%s\n' "$results" | grep -c '^KNOWN' || true)
echo "$total cases, $differ differ, $known known to differ (ci/known.txt)"
[ -z "$results" ] || printf '%s\n' "$results"
[ "$differ" -eq 0 ]
