#!/bin/sh
# CI verification suite for The Glorious Programming Language Book (`book/`).
# STRICTLY CPU-ONLY: never touches GPU runtime/drivers (verifies GPU kernels via
# CPU-only PTX emission & static `.local` spill checks).
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root" || exit 1

if [ -n "${GLORIOUS_BASE:-}" ]; then
    base_g="$GLORIOUS_BASE"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    base_g="$root/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    base_g=$(command -v glorious2-base)
elif command -v glorious2 >/dev/null 2>&1; then
    base_g=$(command -v glorious2)
else
    base_g="$root/build/bootstrap/glorious2"
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/glo-book-test.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

export XDG_CACHE_HOME="$tmp/cache"
export GLORIOUS_CACHE_DIR="$tmp/cache"
export GLORIOUS_LIBRARY="$root/library"
mkdir -p "$tmp/cache"

# Build full libglorious_rt.a (including intrinsics.c + switch.S) in temp dir if needed
if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    rt_lib="$GLORIOUS_RT"
elif [ -f "$root/compiler/runtime/libglorious_rt.a" ]; then
    rt_lib="$root/compiler/runtime/libglorious_rt.a"
else
    if [ ! -x "$base_g" ]; then
        echo "test-book.sh: compiler not found at $base_g (override with GLORIOUS=... or GLORIOUS_BASE=...)" >&2
        exit 1
    fi
    GLORIOUSC="$base_g" GLORIOUS_LIBRARY="$root/library" sh "$root/compiler/runtime/build.sh" "$tmp/libglorious_rt.a" > "$tmp/rt.build.log" 2>&1
    rt_lib="$tmp/libglorious_rt.a"
fi
export GLORIOUS_RT="$rt_lib"

# Resolve a stage2 compiler that supports comptime (`for_fields_mut`), matching tests/ci/test-soa.sh.
has_comptime() {
    [ -x "$1" ] && strings "$1" 2>/dev/null | grep -Fq "for_fields_mut"
}

if [ -n "${GLORIOUS:-}" ] && has_comptime "$GLORIOUS"; then
    g2="$GLORIOUS"
elif has_comptime "$root/build/bootstrap/glorious2"; then
    g2="$root/build/bootstrap/glorious2"
elif has_comptime "$base_g"; then
    g2="$base_g"
elif [ -x "$base_g" ]; then
    echo "=== 0. Bootstrapping stage2 glorious2 with comptime support (temp dir) ==="
    g2="$tmp/glorious2"
    "$base_g" native "$root/compiler/glorious2.glorious" -o "$g2" --library "$root/library"
else
    echo "test-book.sh: no Glorious compiler found (set GLORIOUS or GLORIOUS_BASE)" >&2
    exit 1
fi

pass=0
fail=0

ok() {
    pass=$((pass + 1))
    printf '  PASS  %s\n' "$1"
}

bad() {
    fail=$((fail + 1))
    printf '  FAIL  %s: %s\n' "$1" "$2"
}

echo "=== 1. Verifying docs/book/book.toml & docs/book/SUMMARY.md chapter links ==="
if [ -f "$root/docs/book/book.toml" ] && [ -f "$root/docs/book/SUMMARY.md" ]; then
    ok "book.toml and SUMMARY.md exist"
else
    bad "book structure" "missing docs/book/book.toml or docs/book/SUMMARY.md"
fi

link_count=0
for rel in $(sed -n 's/.*](\([^)]*\.md\)).*/\1/p' "$root/docs/book/SUMMARY.md"); do
    link_count=$((link_count + 1))
    if [ -s "$root/docs/book/$rel" ]; then
        ok "link book/$rel"
    else
        bad "link book/$rel" "missing or empty file"
    fi
done
if [ "$link_count" -ge 20 ]; then
    ok "SUMMARY.md links count ($link_count >= 20)"
else
    bad "SUMMARY.md links count" "expected >= 20 chapters, found $link_count"
fi

run_cpu_example() {
    name=$1
    src="$root/docs/book/examples/$name.glorious"
    want=$2
    bin="$tmp/$name"
    if ! "$g2" native "$src" -o "$bin" --library "$root/library" > "$tmp/$name.build.log" 2>&1; then
        bad "$name" "compile failed: $(cat "$tmp/$name.build.log")"
        return
    fi
    if ! got=$(timeout 30s "$bin" 2>&1); then
        bad "$name" "execution failed: $got"
        return
    fi
    if [ "$got" = "$want" ]; then
        ok "$name"
    else
        bad "$name" "expected [$want], got [$got]"
    fi
}

echo "=== 2. Compiling & executing CPU examples (wrapped in timeout 30s) ==="
run_cpu_example ch01_hello "$(printf 'Hello, Glorious!\n2 + 2 = 4')"
run_cpu_example ch02_control_flow "ports=443,80,8080 sum=15 pair=9"
run_cpu_example ch02_loops_slicing_gen "mid=105 str=Glorious map=42 gen=6 lin=10 try=42 mask=15"
run_cpu_example ch03_linear_tx "commit#1 rollback#2:limit rollback#3:nonpos swapped=20,10"
run_cpu_example ch03_scoped_allocators "arena_len=200 arena_live=0 bump_last=225 bump_heap_allocs=0 clean=14"
run_cpu_example ch04_spread_variadics "%3 = add i64 %1, %2 | vec=(7,10)"
if "$g2" check "$root/docs/book/examples/ch04_variadic_typecheck.glorious" --library "$root/library" > "$tmp/ch04_var.log" 2>&1; then
    ok "ch04_variadic_typecheck (glorious2 check)"
else
    bad "ch04_variadic_typecheck" "check failed: $(cat "$tmp/ch04_var.log")"
fi
run_cpu_example ch05_effects "lines=2 first=15 ts=1000 log=boot@1000"
run_cpu_example ch06_async_pool "seq=9349 par=9349 match=true cancel_ok=1"
run_cpu_example ch07_comptime_reflect "fact6=720 pow=81 unroll=100 type=Settings sum=8091"
run_cpu_example ch07_tool_attrs_embed 'json={"user_id":7,"name":"Ada"} eq=true flag=-u tag=msg cont=user_v1 asset=[glorious-embedded-v1] bytes=20 raw=glorious-embedded-v1'
run_cpu_example ch08_intrinsics "atomic=10->11 mu=77,-1 unal=305419896 mul_hi=1 lo_even=true carry=true,0 ctz0=64 pop=8"
run_cpu_example ch10_simd_soa "simd=84 dp4a=170 p3x=4 aligned256=true live_vram=0"
run_cpu_example ch12_gpu_os_sim "$(printf 'hello-from-gpu-hostcall\nwarp_lanes=32 msg=gpu-tid=7 gvec_sum=66 slab_live=0 hc_handled=3 echo=4242')"

echo "=== 3. CPU-only GPU PTX verification (zero GPU runtime execution) ==="
ptx_out="$tmp/ch11_safe_gpu.ptx"
if "$g2" ptx "$root/docs/book/examples/ch11_safe_gpu.glorious" --sm sm_86 -o "$ptx_out" --library "$root/library" > "$tmp/ch11.build.log" 2>&1; then
    ok "ch11_safe_gpu PTX emission (sm_86)"
    if grep -q '\.visible \.entry' "$ptx_out" && grep -q 'bar\.sync' "$ptx_out"; then
        ok "ch11_safe_gpu PTX contains .visible .entry + bar.sync"
    else
        bad "ch11_safe_gpu PTX content" "missing .visible .entry or bar.sync"
    fi
    if grep -q '\.local ' "$ptx_out"; then
        bad "ch11_safe_gpu zero .local spills" "unexpected .local allocation in PTX"
    else
        ok "ch11_safe_gpu zero .local spills"
    fi
else
    bad "ch11_safe_gpu PTX emission" "compile failed: $(cat "$tmp/ch11.build.log")"
fi

echo "=== Book test summary: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
