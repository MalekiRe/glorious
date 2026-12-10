#!/bin/sh
# Fast local Stage-2 CI verification script.
# Mirrors `.github/workflows/ci.yml` + direct x86-64, GPU, and C99 backend gates
# using an existing Stage-2 compiler (`SEED` / `GLORIOUS`).
#
# Usage:
#   sh tests/ci/stage2-ci.sh              # Gen1 -> Gen2 (LTO) -> Gen3 (warm) + all 7 parallel gates
#   SKIP_LTO=1 sh tests/ci/stage2-ci.sh   # Even faster (-O2 instead of ThinLTO)
#   GLORIOUS=/path/to/g2 sh tests/ci/stage2-ci.sh --gates-only  # Skip bootstrap, run all 7 gates on $GLORIOUS
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root" || exit 1

find_glorious() {
    if [ -n "${SEED:-}" ] && [ -x "$SEED" ]; then
        printf '%s\n' "$SEED"
    elif [ -n "${GLORIOUS_BIN:-}" ] && [ -x "$GLORIOUS_BIN" ]; then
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

seed=$(find_glorious)
out_dir=${OUT_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/glorious-s2ci.XXXXXX")}
keep_out=${KEEP_OUT:-0}
gates_only=0
if [ "${1:-}" = "--gates-only" ]; then
    gates_only=1
fi

# shellcheck disable=SC2317
cleanup() {
    if [ "$keep_out" = "0" ]; then
        rm -rf "$out_dir"
    fi
}
trap cleanup EXIT

mkdir -p "$out_dir/cache"
export XDG_CACHE_HOME="$out_dir/cache"
export GLORIOUS_CACHE_DIR="$out_dir/cache"
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"

t_start=$(date +%s)

if [ "$gates_only" = "0" ]; then
    echo "=== [1/2] Bootstrap Gen1 -> Gen2 -> Gen3 + Core/BC fixed point ==="
    "$seed" native compiler/glorious2.glorious -o "$out_dir/g1" --stats
    if [ "${SKIP_LTO:-0}" = "1" ]; then
        "$out_dir/g1" native compiler/glorious2.glorious -o "$out_dir/g2" --stats
        "$out_dir/g2" native compiler/glorious2.glorious -o "$out_dir/g3" --stats
    else
        GLORIOUS_LTO=1 "$out_dir/g1" native compiler/glorious2.glorious -o "$out_dir/g2" --stats
        GLORIOUS_LTO=1 "$out_dir/g2" native compiler/glorious2.glorious -o "$out_dir/g3" --stats
    fi
    "$out_dir/g1" core compiler/glorious2.glorious > "$out_dir/g1.core"
    "$out_dir/g2" core compiler/glorious2.glorious > "$out_dir/g2.core"
    cmp "$out_dir/g1.core" "$out_dir/g2.core" && echo "CORE_IDENTICAL_OK"
    "$out_dir/g2" ir compiler/glorious2.glorious -o "$out_dir/g2.bc"
    "$out_dir/g3" ir compiler/glorious2.glorious -o "$out_dir/g3.bc"
    cmp "$out_dir/g2.bc" "$out_dir/g3.bc" && echo "BC_IDENTICAL_OK"
    g2="$out_dir/g2"
else
    g2=${GLORIOUS:-$seed}
fi

echo "=== [2/2] Running all 7 Stage-2 verification gates in parallel ==="

(
    "$g2" native compiler/stage2/formal/core_check.glorious -o "$out_dir/core_check"
    "$out_dir/core_check"
    "$g2" check compiler/gloriousc.glorious
    "$g2" check compiler/glorious2.glorious
    echo "GATE1_CORE_CHECK_OK"
) > "$out_dir/gate1.log" 2>&1 &
p1=$!

(
    "$g2" c compiler/gloriousc.glorious > "$out_dir/gloriousc.c"
    "$g2" c --raw-rt compiler/runtime/rt.glorious > "$out_dir/rt.c"
    "$g2" c tests/formal/coerce.glorious > "$out_dir/coerce.c"
    "$g2" c tests/formal/effect_row.glorious > "$out_dir/effect_row.c"
    clang -O1 -std=c99 -w -fuse-ld=lld "$out_dir/coerce.c" "$out_dir/rt.c" compiler/runtime/switch.S compiler/runtime/intrinsics.c -lpthread -ldl -lm -o "$out_dir/coerce-c"
    clang -O1 -std=c99 -w -fuse-ld=lld "$out_dir/effect_row.c" "$out_dir/rt.c" compiler/runtime/switch.S compiler/runtime/intrinsics.c -lpthread -ldl -lm -o "$out_dir/effect_row-c"
    "$out_dir/coerce-c"
    "$out_dir/effect_row-c"
    echo "GATE2_C99_OK"
) > "$out_dir/gate2.log" 2>&1 &
p2=$!

(
    GLORIOUS="$g2" sh tests/ci/native-suite.sh
    echo "GATE3_LLVM_SUITE_OK"
) > "$out_dir/gate3.log" 2>&1 &
p3=$!

(
    GLORIOUS="$g2" GLORIOUS_BACKEND=x86 sh tests/ci/native-suite.sh
    echo "GATE4_X86_SUITE_OK"
) > "$out_dir/gate4.log" 2>&1 &
p4=$!

(
    GLORIOUS="$g2" sh packages/tools/build/test/run.sh
    echo "GATE5_BUILD_TESTS_OK"
) > "$out_dir/gate5.log" 2>&1 &
p5=$!

(
    GLORIOUS="$g2" sh packages/tools/lsp/test/run.sh
    echo "GATE6_LSP_OK"
) > "$out_dir/gate6.log" 2>&1 &
p6=$!

(
    if [ "${SKIP_GPU:-0}" = "1" ]; then
        echo "GATE7_GPU_SKIPPED_CPU_ONLY"
    else
        GLORIOUS="$g2" sh tests/gpu/run-all.sh
        echo "GATE7_GPU_OK"
    fi
    if command -v shellcheck >/dev/null 2>&1; then
        shellcheck compiler/bootstrap/*.sh tests/ci/*.sh tests/release/*.sh compiler/runtime/build.sh || true
    fi
    echo "GATE7_DONE"
) > "$out_dir/gate7.log" 2>&1 &
p7=$!

fail=0
for i in 1 2 3 4 5 6 7; do
    case $i in
        1) pid=$p1 ;; 2) pid=$p2 ;; 3) pid=$p3 ;; 4) pid=$p4 ;;
        5) pid=$p5 ;; 6) pid=$p6 ;; 7) pid=$p7 ;;
    esac
    if wait "$pid"; then
        echo "--- Gate $i PASS ---"
        tail -n 3 "$out_dir/gate$i.log"
    else
        echo "--- Gate $i FAIL ---"
        tail -n 30 "$out_dir/gate$i.log"
        fail=1
    fi
done

t_end=$(date +%s)
echo "=== Stage-2 CI finished in $((t_end - t_start))s (exit=$fail) ==="
exit "$fail"
