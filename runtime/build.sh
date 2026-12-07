#!/bin/sh
# Build the pure-Glorious native runtime (`runtime/libglorious_rt.a`) from
# `runtime/rt.glorious` + `runtime/switch.S` (zero Rust, zero C).
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
compiler=${GLORIOUSC:-${GLORIOUS2:-$root/build/bootstrap/gloriousc}}
if [ ! -x "$compiler" ] && command -v gloriousc >/dev/null 2>&1; then
    compiler=$(command -v gloriousc)
fi
lib=${GLORIOUS_LIBRARY:-$root/library}
out=${1:-$root/runtime/libglorious_rt.a}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/glorious-rt-XXXXXX")
trap 'rm -rf "$tmp"' EXIT

"$compiler" ir "$root/runtime/rt.glorious" --raw-rt -o "$tmp/rt.ll" --library "$lib"
clang -O2 -ffunction-sections -fdata-sections -c -Wno-override-module "$tmp/rt.ll" -o "$tmp/rt.o"
clang -O2 -c "$root/runtime/switch.S" -o "$tmp/switch.o"
ar rcs "$tmp/libglorious_rt.a" "$tmp/rt.o" "$tmp/switch.o"
mv -f "$tmp/libglorious_rt.a" "$out"
