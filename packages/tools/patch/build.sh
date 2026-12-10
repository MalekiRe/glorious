#!/bin/sh
# Build standalone `glorious-patch` live binary hotpatching tool from
# `tools/patch/**` + `runtime/hotpatch.c`.
#
# Usage:
#   sh tools/patch/build.sh [OUT_PATH]
# Env:
#   GLORIOUS          compiler binary (default: build/bootstrap/glorious2)
#   GLORIOUS_LIBRARY  stdlib directory (default: library)
#   GLORIOUS_RT       runtime archive (default: runtime/libglorious_rt.a)
set -eu

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
out=${1:-/tmp/glorious-patch}
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
opt=${GLORIOUS_OPT:-1}

if [ ! -x "$G" ]; then
    echo "tools/patch/build.sh: compiler not found at $G" >&2
    exit 1
fi
if [ ! -f "$rt" ]; then
    echo "tools/patch/build.sh: runtime archive not found at $rt" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-hot-patch-build-XXXXXX")
trap 'rm -rf "$work"' EXIT

ln -s "$root/compiler/front" "$work/front"
ln -s "$root/compiler/stage2" "$work/stage2"
ln -s "$root/packages/tools/patch" "$work/patch"

cat > "$work/driver.glorious" << 'EOF'
pub mod front;
pub mod stage2;
pub mod patch;

fn main() {
    patch::run_cli()
}
EOF

clang -O2 -Wall -Wextra -Wno-unused-parameter -c "$root/compiler/runtime/hotpatch.c" -o "$work/hotpatch.o"
"$G" ir "$work/driver.glorious" --library "$lib" -o "$work/patch.bc"

ld_flag=""
if command -v ld.lld >/dev/null 2>&1; then
    ld_flag="-fuse-ld=lld"
fi

# shellcheck disable=SC2086
clang "-O$opt" $ld_flag -Wno-override-module -Wl,--gc-sections \
    "$work/patch.bc" "$work/hotpatch.o" "$rt" -o "$out" -lpthread -ldl -lm
echo "built $out"
