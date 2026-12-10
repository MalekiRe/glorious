#!/bin/sh
# `packages/tools/fmt/doccheck.glorious`, the layout engine's checks, held to what it
# says it should give: each layout written in its comments (`// At 20:`, then
# the layout a comment line each, indented four) as it lays it out at each
# width; `glorious2 check` passing; native output matching expected layouts
# with no line ending in a space.
# Run from anywhere; `GLORIOUS`: the compiler (default `glorious2`).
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
src=$root/packages/tools/fmt/doccheck.glorious
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
failed=0
fail() { echo "FAIL: $1"; failed=1; }

# What it should give: for each `show(&d, "NAME", x)` in turn, the layouts
# of the comment numbered as it is (`// 1. ...` the first), at each width of
# `let widths = [..]`.
awk '
    match($0, /^\/\/ [0-9]+\. /) { section = substr($0, 4, RLENGTH - 5) + 0; widths = ""; next }
    /^\/\/ At [0-9, and]+:$/ {
        line = $0; gsub(/[^0-9]+/, " ", line); widths = line; next
    }
    /^\/\/     / && widths != "" {
        n = split(widths, ws, " ")
        for (i = 1; i <= n; i++) { k = section SUBSEP ws[i]; layout[k] = layout[k] substr($0, 8) "\n" }
        next
    }
    { widths = "" }
    match($0, /let widths = \[[0-9, ]+\]/) {
        line = substr($0, RSTART, RLENGTH); gsub(/[^0-9]+/, " ", line); nw = split(line, order, " ")
    }
    match($0, /show\(&d, "[^"]*"/) { shows[++ns] = substr($0, RSTART + 10, RLENGTH - 11) }
    END {
        for (s = 1; s <= ns; s++)
            for (i = 1; i <= nw; i++) {
                if (order[i] == "") continue
                printf "--- %s at %s\n%s", shows[s], order[i], layout[s SUBSEP order[i]]
            }
    }' "$src" | grep -v '^$' > "$work/expected"
[ -s "$work/expected" ] || fail "no layouts found in the comments of $src"

"$G" check "$src" --library "$GLORIOUS_LIBRARY" > "$work/check" 2>&1 || { fail "glorious2 check failed (exit $?)"; tail -5 "$work/check"; }

if "$G" native "$src" -o "$work/native" --library "$GLORIOUS_LIBRARY" > "$work/native.log" 2>&1; then
    "$work/native" > "$work/native.out" 2>&1 || fail "native binary exited nonzero"
    sed '/^big: /,$d' "$work/native.out" > "$work/layouts"
    if cmp -s "$work/expected" "$work/layouts"; then :; else
        fail "the layouts are not those its comments give"
        diff "$work/expected" "$work/layouts" | head -40
    fi
    grep -q '^big: ' "$work/native.out" || fail "no line for the big document"
    if grep -n ' $' "$work/native.out" > "$work/spaces"; then fail "lines end in a space:"; head -5 "$work/spaces"; fi
else
    fail "it does not build natively"; head -5 "$work/native.log"
fi

if [ $failed -eq 0 ]; then echo "doccheck: $(grep -c '^--- ' "$work/expected") layouts as written; $(grep '^big: ' "$work/native.out")"; fi
exit $failed
