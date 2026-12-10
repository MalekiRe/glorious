#!/bin/sh
# Zero-Lean C99 bootstrap for the self-hosted Glorious compiler (`gloriousc` + `glorious2`).
#
# Chain:
#   1. Fetch & SHA-256 verify the frozen C99 seeds (`gloriousc.c.gz`, `glorious_rt.c.gz`)
#      from the orphan `bootstrap` branch (or `$GLORIOUS_SEED_DIR`), and compile Stage 0
#      with any C99 compiler (`CC`, default `cc`).
#   2. Build native `runtime/libglorious_rt.a` from `runtime/rt.glorious` via Stage 0.
#   3. Compile Stage 1 native `gloriousc` (LLVM) from `compiler/gloriousc.glorious` via Stage 0.
#   4. Compile Stage 1 native `glorious2` (parallel sharded driver) via Stage 1 `gloriousc`.
#   5. Compile Stage 2 native `gloriousc` via Stage 1 `glorious2` and verify Stage 1 == Stage 2
#      Core IR bit-for-bit identity (independent of the frozen Stage 0 seed version!).
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
out_dir=${1:-$root/build/bootstrap}
cc_bin=${CC:-cc}
clang_bin=${CLANG:-clang}
lib_dir=${GLORIOUS_LIBRARY:-$root/library}
rt_out=${GLORIOUS_RT_OUT:-$root/compiler/runtime/libglorious_rt.a}

read_seed() { awk -F= -v k="$1" '$1 == k { print $2; exit }' "$root/compiler/bootstrap/seed.env"; }
SEED_BRANCH=$(read_seed SEED_BRANCH)
SEED_COMMIT=$(read_seed SEED_COMMIT)
GLORIOUSC_SHA256=$(read_seed GLORIOUSC_SHA256)
GLORIOUS_RT_SHA256=$(read_seed GLORIOUS_RT_SHA256)

mkdir -p "$out_dir"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/glorious-boot-XXXXXX")
trap 'rm -rf "$tmp"' EXIT

fetch_seed() {
    if [ -n "${GLORIOUS_SEED_DIR:-}" ] \
        && [ -f "$GLORIOUS_SEED_DIR/gloriousc.c.gz" ] \
        && [ -f "$GLORIOUS_SEED_DIR/glorious_rt.c.gz" ]; then
        cp "$GLORIOUS_SEED_DIR/gloriousc.c.gz" "$tmp/gloriousc.c.gz"
        cp "$GLORIOUS_SEED_DIR/glorious_rt.c.gz" "$tmp/glorious_rt.c.gz"
        return 0
    fi
    if [ -f "$root/compiler/bootstrap/gloriousc.c.gz" ] && [ -f "$root/compiler/bootstrap/glorious_rt.c.gz" ]; then
        cp "$root/compiler/bootstrap/gloriousc.c.gz" "$tmp/gloriousc.c.gz"
        cp "$root/compiler/bootstrap/glorious_rt.c.gz" "$tmp/glorious_rt.c.gz"
        return 0
    fi
    if ! git -C "$root" cat-file -e "$SEED_COMMIT:gloriousc.c.gz" 2>/dev/null; then
        echo "[bootstrap 1/5] fetching C99 seed ($SEED_COMMIT) from origin/$SEED_BRANCH..."
        git -C "$root" fetch --no-tags --depth 1 origin "$SEED_COMMIT" 2>/dev/null \
            || git -C "$root" fetch --no-tags --depth 1 origin "$SEED_BRANCH"
    fi
    git -C "$root" show "$SEED_COMMIT:gloriousc.c.gz" > "$tmp/gloriousc.c.gz"
    git -C "$root" show "$SEED_COMMIT:glorious_rt.c.gz" > "$tmp/glorious_rt.c.gz"
}

verify_sha256() {
    file=$1
    want=$2
    got=$(sha256sum "$file" | awk '{ print $1 }')
    if [ "$got" != "$want" ]; then
        echo "bootstrap: SHA-256 mismatch for $file" >&2
        echo "  expected: $want" >&2
        echo "  got:      $got" >&2
        exit 1
    fi
}

echo "[bootstrap 1/5] obtaining and verifying C99 seeds, compiling Stage 0 with $cc_bin -std=c99 -O1..."
fetch_seed
verify_sha256 "$tmp/gloriousc.c.gz" "$GLORIOUSC_SHA256"
verify_sha256 "$tmp/glorious_rt.c.gz" "$GLORIOUS_RT_SHA256"
gzip -dc "$tmp/gloriousc.c.gz" > "$tmp/gloriousc.c"
gzip -dc "$tmp/glorious_rt.c.gz" > "$tmp/glorious_rt.c"
"$cc_bin" -std=c99 -O1 -w \
    "$tmp/gloriousc.c" "$tmp/glorious_rt.c" "$root/compiler/runtime/switch.S" "$root/compiler/runtime/intrinsics.c" "$root/compiler/runtime/abi_shims.c" \
    -lm -lpthread -o "$tmp/gloriousc-stage0"

echo "[bootstrap 2/5] building native compiler/runtime/libglorious_rt.a via Stage 0..."
"$tmp/gloriousc-stage0" ir "$root/compiler/runtime/rt.glorious" --raw-rt \
    -o "$tmp/rt.bc" --library "$lib_dir" --stats
"$clang_bin" -O2 -ffunction-sections -fdata-sections -c -Wno-override-module \
    "$tmp/rt.bc" -o "$tmp/rt.o"
"$clang_bin" -O2 -c "$root/compiler/runtime/switch.S" -o "$tmp/switch.o"
"$clang_bin" -O2 -ffunction-sections -fdata-sections -c "$root/compiler/runtime/intrinsics.c" -o "$tmp/intrinsics.o"
"$clang_bin" -O2 -ffunction-sections -fdata-sections -c "$root/compiler/runtime/abi_shims.c" -o "$tmp/abi_shims.o"
ar rcs "$tmp/libglorious_rt.a" "$tmp/rt.o" "$tmp/switch.o" "$tmp/intrinsics.o" "$tmp/abi_shims.o"
mv -f "$tmp/libglorious_rt.a" "$rt_out"

echo "[bootstrap 3/5] building Stage 1 native gloriousc (LLVM) via Stage 0..."
"$tmp/gloriousc-stage0" ir "$root/compiler/gloriousc.glorious" \
    -o "$tmp/gloriousc1.bc" --library "$lib_dir" --stats
"$clang_bin" -O1 -Wno-override-module \
    "$tmp/gloriousc1.bc" "$rt_out" -lm -lpthread -o "$out_dir/gloriousc"

echo "[bootstrap 4/5] building Stage 1 native glorious2 via Stage 1 gloriousc..."
"$out_dir/gloriousc" ir "$root/compiler/glorious2.glorious" \
    -o "$tmp/glorious2.bc" --library "$lib_dir" --stats
"$clang_bin" -O1 -Wno-override-module \
    "$tmp/glorious2.bc" "$rt_out" -lm -lpthread -o "$out_dir/glorious2"

echo "[bootstrap 5/5] building Stage 2 gloriousc and verifying Stage 1 == Stage 2 Core IR fixed point..."
GLORIOUS_LIBRARY="$lib_dir" GLORIOUS_RT="$rt_out" \
    "$out_dir/glorious2" native "$root/compiler/gloriousc.glorious" \
    -o "$tmp/gloriousc-stage2" --library "$lib_dir" --stats
"$out_dir/gloriousc" core "$root/compiler/gloriousc.glorious" \
    -o "$tmp/stage1.core" --library "$lib_dir" --stats
"$tmp/gloriousc-stage2" core "$root/compiler/gloriousc.glorious" \
    -o "$tmp/stage2.core" --library "$lib_dir" --stats
cmp "$tmp/stage1.core" "$tmp/stage2.core"
mv -f "$tmp/gloriousc-stage2" "$out_dir/gloriousc"
echo "[bootstrap 5/5] Stage 1 == Stage 2 Core IR bit-for-bit identical!"

echo "[bootstrap] done:"
echo "  $rt_out"
echo "  $out_dir/gloriousc"
echo "  $out_dir/glorious2"
