#!/bin/sh
# A program built natively (`glorious native`) and run, as `glorious run`
# runs it on the VM:
#
#   sh tests/ci/run-native.sh FILE [INPUT...]
#
# What the compile refuses is said as `glorious native` says it, with its
# exit status; otherwise what the program writes, and its exit status. For
# what holds programs to what they should give (`conformance/run.sh -c`,
# `tests/ci/examples.sh`) to hold their native builds to it. `GLORIOUS`: the
# compiler (default the repository's).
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
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"
file=$1
shift
work=$(mktemp -d "${TMPDIR:-/tmp}/native.XXXXXX")
trap 'rm -rf "$work"' EXIT
"$G" native "$file" -o "$work/program" --library "$GLORIOUS_LIBRARY" > /dev/null || exit
"$work/program" "$@"
