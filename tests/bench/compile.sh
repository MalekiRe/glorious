#!/bin/sh
# How long compiling takes, against a budget for each: packages/covey/fleet (about
# 22,000 functions with the library) compiled from nothing for the VM, again
# with what that kept, and natively; and the largest benchmark natively.
# Each time in ms, best of two; exits 1 if any is over its budget. Run from
# the repository's root, the compiler and VM built.
set -eu
root=$(pwd)
g="$root/compiler/proofs/.lake/build/bin/glorious"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
over=0
best() { b=999999999; for _ in 1 2; do s=$(date +%s%N); "$@" > "$dir/out" 2>&1 || { cat "$dir/out"; exit 1; }; e=$(date +%s%N); t=$(( (e - s) / 1000000 )); [ $t -lt $b ] && b=$t; done; echo $b; }
check() { # name, ms, budget
    status=ok; [ "$2" -gt "$3" ] && { status=OVER; over=1; }
    printf '%-28s %8s ms   budget %8s ms   %s\n' "$1" "$2" "$3" "$status"
}
check "fleet, from nothing (VM)" "$(cd packages/covey && GLORIOUS_FRESH=1 best "$g" build fleet.glorious "$dir/f.gbc")" 15000
check "fleet, kept (VM)" "$(cd packages/covey && best "$g" build fleet.glorious "$dir/f.gbc")" 2000
check "fleet, natively" "$(cd packages/covey && best "$g" native fleet.glorious "$dir/f.nat")" 90000
check "nbody, natively" "$(best "$g" native tests/bench/nbody.glorious "$dir/n.nat")" 3000
exit $over
