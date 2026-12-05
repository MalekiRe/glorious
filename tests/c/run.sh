#!/bin/sh
# C calls Glorious: `lib.glorious` built as a static library
# (`glorious native --lib`), its header written by `glorious headers`,
# `main.c` compiled against the header with `cc` and linked with it. Run from
# the repository's root after `lake build` and `cargo build --release` in
# `vm`; prints `ok` when what C prints is `expected`.
set -eu
root=$(pwd)
glorious="$root/.lake/build/bin/glorious"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
"$glorious" headers tests/c/lib.glorious "$dir/lib.h"
"$glorious" native --lib tests/c/lib.glorious "$dir/libglorious_test.a"
cc -I"$dir" tests/c/main.c "$dir/libglorious_test.a" -lpthread -ldl -lm -o "$dir/main"
"$dir/main" > "$dir/got"
if diff tests/c/expected "$dir/got"; then echo ok; else echo "differs"; exit 1; fi
