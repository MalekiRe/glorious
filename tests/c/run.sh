#!/bin/sh
# C calls Glorious: `lib.glorious` built as a static library
# (`glorious2 native --lib`), its header written by `glorious2 headers`,
# `main.c` compiled against the header with `cc` and linked with it. Run from
# the repository's root; prints `ok` when what C prints is `expected`.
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
glorious=$(find_glorious)
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
"$glorious" headers "$root/tests/c/lib.glorious" -o "$dir/lib.h" --library "$GLORIOUS_LIBRARY"
"$glorious" native --lib "$root/tests/c/lib.glorious" -o "$dir/libglorious_test.a" --library "$GLORIOUS_LIBRARY"
cc -I"$dir" "$root/tests/c/main.c" "$dir/libglorious_test.a" "$GLORIOUS_RT" -lpthread -ldl -lm -o "$dir/main"
"$dir/main" > "$dir/got"
if diff "$root/tests/c/expected" "$dir/got"; then echo ok; else echo "differs"; exit 1; fi
