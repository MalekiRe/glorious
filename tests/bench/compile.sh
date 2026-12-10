#!/bin/sh
# How long compiling takes with `glorious2`, against a budget for each:
# `compiler/glorious2.glorious` checked, `packages/covey/fleet.glorious` natively,
# and `tests/bench/nbody.glorious` natively.
# Each time in ms, best of two; exits 1 if any is over its budget.
set -eu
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
g=$(find_glorious)
lib=${GLORIOUS_LIBRARY:-$root/library}
export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
over=0
best() { b=999999999; for _ in 1 2; do s=$(date +%s%N); "$@" > "$dir/out" 2>&1 || { cat "$dir/out"; exit 1; }; e=$(date +%s%N); t=$(( (e - s) / 1000000 )); [ $t -lt $b ] && b=$t; done; echo $b; }
check() { # name, ms, budget
    status=ok; [ "$2" -gt "$3" ] && { status=OVER; over=1; }
    printf '%-28s %8s ms   budget %8s ms   %s\n' "$1" "$2" "$3" "$status"
}
check "glorious2, check" "$(best "$g" check "$root/compiler/glorious2.glorious" --library "$lib")" 15000
check "fleet, natively" "$(cd "$root/packages/covey" && best "$g" native fleet.glorious -o "$dir/f.nat" --library "$lib")" 90000
check "nbody, natively" "$(best "$g" native "$root/tests/bench/nbody.glorious" -o "$dir/n.nat" --library "$lib")" 5000
exit $over
