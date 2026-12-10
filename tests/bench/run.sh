#!/bin/sh
# The benchmarks of a directory (`tests/bench`, the default, or `tests/bench/workloads`),
# each built natively (`glorious2 native`) and with rustc -O, the Rust one
# twice: as it is in release (no overflow checks) and with them on, as
# Glorious's arithmetic always is. For each: its run's time, best of three,
# in ms; the user-space instructions of one run in millions (`perf stat -e
# instructions:u`; `-` where perf cannot count them); Glorious's time and
# instructions over Rust's (without overflow checks); and whether the two
# print the same. Run from the repository's root.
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
set=${1:-tests/bench}
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
best() { b=999999; for _ in 1 2 3; do s=$(date +%s%N); "$@" > "$dir/out" 2>&1; e=$(date +%s%N); t=$(( (e - s) / 1000000 )); [ $t -lt $b ] && b=$t; done; echo $b; }
count() {
    if perf stat -x, -e instructions:u -o "$dir/perf" "$@" > /dev/null 2>&1; then
        awk -F, '$3 ~ /^instructions/ { if ($1 ~ /^[0-9]+$/) printf "%.0f", $1 / 1000000; else printf "-"; n = 1 } END { if (!n) printf "-" }' "$dir/perf"
    else printf -- -; fi
}
ratio() { awk -v a="$1" -v b="$2" 'BEGIN { if (a == "-" || b == "-" || b == 0) print "-"; else printf "%.2f\n", a / b }'; }
printf '%-12s %9s %9s %9s %6s %10s %10s %6s  %s\n' program glorious rust rust+ovf 't g/r' 'g Minstr' 'r Minstr' 'i g/r' same
for src in "$root/$set"/*.glorious; do
    n=$(basename "$src" .glorious)
    [ -f "$root/$set/$n.rs" ] || continue
    "$g" native "$src" -o "$dir/$n.g" --library "$lib" > /dev/null
    rustc --edition 2021 -O -o "$dir/$n.r" "$root/$set/$n.rs" 2> /dev/null
    rustc --edition 2021 -O -C overflow-checks=on -o "$dir/$n.ro" "$root/$set/$n.rs" 2> /dev/null
    tg=$(best "$dir/$n.g"); mv "$dir/out" "$dir/$n.out.g"
    tr=$(best "$dir/$n.r"); mv "$dir/out" "$dir/$n.out.r"
    to=$(best "$dir/$n.ro")
    ig=$(count "$dir/$n.g")
    ir=$(count "$dir/$n.r")
    same=no; cmp -s "$dir/$n.out.g" "$dir/$n.out.r" && same=yes
    printf '%-12s %9s %9s %9s %6s %10s %10s %6s  %s\n' "$n" "$tg" "$tr" "$to" "$(ratio "$tg" "$tr")" "$ig" "$ir" "$(ratio "$ig" "$ir")" "$same"
done
