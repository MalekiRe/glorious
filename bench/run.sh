#!/bin/sh
# Each benchmark built natively (`glorious native`) and with rustc -O, the
# Rust one twice: as it is in release (no overflow checks) and with them on,
# as Glorious's arithmetic always is. Each run's time, best of three, in ms;
# and whether the two give the same number. Run from the repository's root.
set -eu
root=$(pwd)
g="$root/.lake/build/bin/glorious"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
best() { b=999999; for _ in 1 2 3; do s=$(date +%s%N); "$@" > "$dir/out" 2>&1; e=$(date +%s%N); t=$(( (e - s) / 1000000 )); [ $t -lt $b ] && b=$t; done; echo $b; }
printf '%-10s %10s %10s %10s  %s\n' program glorious rust rust+ovf same
for src in "$root"/bench/*.glorious; do
    n=$(basename "$src" .glorious)
    "$g" native "$src" "$dir/$n.g" > /dev/null
    rustc -O -o "$dir/$n.r" "$root/bench/$n.rs" 2> /dev/null
    rustc -O -C overflow-checks=on -o "$dir/$n.ro" "$root/bench/$n.rs" 2> /dev/null
    tg=$(best "$dir/$n.g"); og=$(tail -1 "$dir/out")
    tr=$(best "$dir/$n.r"); or=$(tail -1 "$dir/out")
    to=$(best "$dir/$n.ro")
    same=no; [ "$og" = "$or" ] && same=yes
    printf '%-10s %10s %10s %10s  %s\n' "$n" "$tg" "$tr" "$to" "$same"
done
