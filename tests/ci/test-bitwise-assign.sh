#!/usr/bin/env bash
# End-to-end verification suite for:
#   1. Real infix bitwise operators (&, |, ^, <<, >>, unary ~) across all integer types
#   2. Compound assignment (+=, -=, *=, /=, %=, &=, |=, ^=, <<=, >>=) on locals, fields,
#      derefs, indexed Vec/slice/array (single-eval of index!), String in-place append
#      (LLVM + Clang C99 ASan/LSan 0 leaks), floats, SIMD, and comptime
#   3. Compile-fail mutability, borrow-checker, move, and type checks
#   4. CPU-only GPU PTX (ZERO .local spills!) + SPIR-V (spirv-val) + WGSL checks
set -euo pipefail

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
    else
        printf '%s\n' "$root/build/bootstrap/glorious2"
    fi
}

G=$(find_glorious)
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
CC=${CC:-clang}

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-bitwise-assign-XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/cache"
export XDG_CACHE_HOME="$work/cache"
export GLORIOUS_CACHE_DIR="$work/cache"
export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

if [ ! -f "$rt" ]; then
    rt="$work/libglorious_rt.a"
    export GLORIOUS_RT="$rt"
    GLORIOUS2="$G" GLORIOUS_LIBRARY="$lib" sh "$root/compiler/runtime/build.sh" "$rt"
fi

passed=0
failed=0
ok()  { passed=$((passed + 1)); echo "PASS [$passed]: $1"; }
bad() { failed=$((failed + 1)); echo "FAIL: $1" >&2; }

check_has() {
    local name=$1 file=$2 needle=$3
    if grep -qF -- "$needle" "$file"; then
        ok "$name"
    else
        bad "$name: missing \`$needle\`"
        head -n 40 "$file" >&2
    fi
}

check_lacks() {
    local name=$1 file=$2 needle=$3
    if grep -qF -- "$needle" "$file"; then
        bad "$name: unexpected \`$needle\`"
        grep -F -- "$needle" "$file" | head -n 10 >&2
    else
        ok "$name"
    fi
}

echo "=== Building C99 runtime with Clang ASan/LSan ==="
"$G" c --raw-rt "$root/compiler/runtime/rt.glorious" --library "$lib" > "$work/rt.c"
"$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$work/rt.c" -o "$work/rt_asan.o"
"$CC" -c "$root/compiler/runtime/switch.S" -o "$work/switch.o"
"$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$root/compiler/runtime/abi_shims.c" -o "$work/abi_shims_asan.o"
"$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$root/compiler/runtime/intrinsics.c" -o "$work/intrinsics_asan.o"

run_both() {
    local name=$1
    local src="$work/${name}.glorious"
    local exp="$work/${name}.expect"

    # 1. LLVM native
    local bin="$work/${name}_llvm"
    if ! "$G" native "$src" -o "$bin" --library "$lib" >"$work/${name}.llvm.out" 2>"$work/${name}.llvm.err"; then
        bad "$name [llvm compile]"
        cat "$work/${name}.llvm.err" >&2
    elif ! timeout 30s "$bin" >"$work/${name}.run.out" 2>"$work/${name}.run.err"; then
        bad "$name [llvm run]"
        cat "$work/${name}.run.err" >&2
    elif ! diff -u "$exp" "$work/${name}.run.out"; then
        bad "$name [llvm output mismatch]"
    else
        ok "$name [llvm]"
    fi

    # 2. C99 + Clang ASan/LSan
    local csrc="$work/${name}.c"
    local cbin="$work/${name}_asan"
    if ! "$G" c "$src" -o "$csrc" --library "$lib" >"$work/${name}.c.out" 2>"$work/${name}.c.err"; then
        bad "$name [c99 codegen]"
        cat "$work/${name}.c.err" >&2
    elif ! "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer \
        "$csrc" "$work/rt_asan.o" "$work/switch.o" "$work/abi_shims_asan.o" "$work/intrinsics_asan.o" \
        -lpthread -ldl -lm -o "$cbin" >"$work/${name}.cc.out" 2>"$work/${name}.cc.err"; then
        bad "$name [c99 clang-asan compile]"
        cat "$work/${name}.cc.err" >&2
    else
        set +e
        ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" timeout 30s "$cbin" >"$work/${name}.asan.out" 2>"$work/${name}.asan.err"
        local rc=$?
        set -e
        if [ "$rc" -ne 0 ] || grep -qE "ERROR: AddressSanitizer|ERROR: LeakSanitizer|SUMMARY: AddressSanitizer" "$work/${name}.asan.err"; then
            bad "$name [c99 asan/lsan rc=$rc]"
            cat "$work/${name}.asan.err" >&2
        elif ! diff -u "$exp" "$work/${name}.asan.out"; then
            bad "$name [c99 asan output mismatch]"
        else
            ok "$name [c99-asan 0 leaks]"
        fi
    fi
}

expect_reject() {
    local name=$1
    local src=$2
    local pat=$3
    set +e
    local out
    out=$(timeout 20s "$G" check --library "$lib" "$src" 2>&1)
    local rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        bad "$name (unexpectedly accepted)"
    elif [ -n "$pat" ] && ! printf '%s\n' "$out" | grep -qiF -- "$pat"; then
        bad "$name (rejected, missing \`$pat\`: $out)"
    else
        ok "$name [compile-fail]"
    fi
}

echo "=== 1. Bitwise Operators (&, |, ^, <<, >>, unary ~) + No Regressions ==="
cat > "$work/bitwise_ops.glorious" <<'EOF'
use std::vec::{Vec};

enum Tag { A, B, C }

fn classify(t: Tag) -> i64 {
    match(t) {
        Tag::A | Tag::B => 10,
        Tag::C => 20
    }
}

fn id<T>(x: T) -> T { x }

fn bump_ref(p: &mut i64, r: &i64) -> i64 {
    *p = *p + *r;
    *p
}

fn main() {
    // i64 basic bitwise + precedence
    let a: i64 = 0x1234;
    let b: i64 = 0xabcd;
    println((a << 16) | (b & 0xffff));
    println(a << 16 | b & 0xffff);
    println(a & 1 == 0);
    println((a | 1) & 1 == 1);
    println(1 << 4 - 1);
    println(0xff ^ 0x0f);
    println(~ ~42);
    println(~0);
    println(~(-1));
    println(~0x0f & 0xff);

    // Signed arithmetic right shift vs unsigned logical right shift
    let s32: i32 = -16i32;
    let u32_hi: u32 = 0x80000000u32;
    println(s32 >> 2i32);
    println(u32_hi >> 31u32);
    let s64: i64 = -1024;
    let u64_hi: u64 = 0x8000000000000000u64;
    println(s64 >> 3);
    println(u64_hi >> 63u64);

    // u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, i128, u128
    let b8: u8 = 0xf0u8;
    println(b8 >> 4u8);
    println((b8 >> 4u8) << 2u8);
    println(~0u8);
    println(~0u32);
    println((0x12u32 << 16u32) | (0x3456u32 & 0xffffu32));
    let us: usize = 0xdeadusize;
    println(((us << 4usize) ^ 0xffusize) & 0xffffusize);
    let s8: i8 = -8i8;
    println(s8 >> 1i8);
    let u128_v: u128 = 1u128 << 100u128;
    println(u128_v >> 96u128);
    let i128_v: i128 = -32i128;
    println(i128_v >> 2i128);

    // Comptime bitwise + ~
    let mask_ct: u32 = comptime { ((0x000au32 << 8u32) | 0x0055u32) ^ 0x00ffu32 };
    let inv8_ct: u8 = comptime { ~0x0fu8 };
    println(mask_ct);
    println(inv8_ct);

    // No regression on unary &x / &mut x, or-patterns A | B, nested generics Vec<Option<Vec<i64>>>
    let mut rx = 5;
    let ry = 7;
    println(bump_ref(&mut rx, &ry));
    println(classify(Tag::A) + classify(Tag::B) + classify(Tag::C));
    let mut outer: Vec<Option<Vec<i64>>> = Vec::new();
    let inner = Vec::from_array([100, 200]);
    Vec::push(&mut outer, Some(inner));
    let kept: Vec<Option<Vec<i64>>> = id<Vec<Option<Vec<i64>>>>(outer);
    match(&kept[0]) {
        Some(v) => println(v[0] + v[1]),
        None => println(-1)
    }
}
EOF
cat > "$work/bitwise_ops.expect" <<'EOF'
305441741
305441741
true
true
15
240
42
-1
0
240
-4
1
-128
1
15
60
255
4294967295
1193046
59951
-4
16
-8
2730
240
12
40
300
EOF
run_both "bitwise_ops"

echo "=== 2. Compound Assignment (+=, -=, *=, /=, %=, &=, |=, ^=, <<=, >>=) ==="
cat > "$work/compound_assign.glorious" <<'EOF'
use std::vec::{Vec};
use std::simd::{F32x4};

struct State {
    score: i64,
    flags: u32,
    name: String
}

struct Counter {
    n: i64
}

impl AddAssign<i64> for Counter {
    fn add_assign(c: &mut Counter, d: i64) {
        c.n += d * 10
    }
}

fn add_via_ref(p: &mut i64, delta: i64) {
    *p += delta;
    *p *= 2
}

fn mutate_slice(s: &mut [i64]) {
    s[0] += 100;
    s[1] -= 5;
    s[2] ^= 0xff
}

fn main() {
    // Locals: all 10 compound ops
    let mut x: i64 = 10;
    x += 5;      // 15
    x -= 3;      // 12
    x *= 4;      // 48
    x /= 6;      // 8
    x %= 5;      // 3
    x <<= 4;     // 48
    x |= 0x05;   // 53
    x &= 0x37;   // 53
    x ^= 0x03;   // 54
    x >>= 1;     // 27
    println(x);

    // Unsigned compound ops (logical >>=)
    let mut u: u32 = 0x80000000u32;
    u >>= 28u32;  // 8
    u |= 0x10u32; // 24
    u <<= 1u32;   // 48
    u &= 0x38u32; // 48
    u ^= 0x08u32; // 56
    println(u);

    // Struct fields + tuple fields
    let mut st = State { score: 100, flags: 1u32, name: String::from("hero") };
    st.score += 25;
    st.score -= 5;
    st.flags |= 4u32;
    st.flags <<= 2u32;
    st.name += "_v2";
    println(st.score);
    println(st.flags);
    println(st.name.as_str());

    let mut tup = (3, 16u32);
    tup.0 *= 7;
    tup.1 >>= 2u32;
    println(tup.0);
    println(tup.1);

    // Dereferenced &mut
    let mut count = 10;
    add_via_ref(&mut count, 5);
    println(count);

    // Indexed Vec + side-effecting index evaluated EXACTLY ONCE!
    let mut xs = Vec::from_array([10, 20, 30, 40]);
    let mut idx_calls = 0;
    let next_idx = fn() -> usize {
        idx_calls += 1;
        1usize
    };
    xs[next_idx()] += 7;
    xs[next_idx()] *= 2;
    xs[next_idx()] -= 4;
    println(xs[1]);       // ((20 + 7) * 2) - 4 = 50
    println(idx_calls);   // MUST be 3 (1 per statement, NOT 6!)

    // Fixed array + mutable slice
    let mut arr = [1, 10, 0x0f];
    arr[0] += 9;
    mutate_slice(arr.as_mut_slice());
    println(arr[0]);
    println(arr[1]);
    println(arr[2]);

    // String in-place append (&str, owned String, &String, temp .as_str(), inner scope, Vec<String>[idx])
    let mut s = String::from("hello");
    s += " world";
    let owned = String::from("!");
    s += owned;
    let borrowed = String::from(" [ok]");
    s += &borrowed;
    s += String::from(" temp").as_str();
    {
        let scoped = String::from(" end");
        s += scoped.as_str()
    };
    println(s.as_str());
    println(borrowed.as_str());

    let mut strs = Vec::from_array([String::from("a"), String::from("b")]);
    let mut s_calls = 0;
    let pick_str = fn() -> usize { s_calls += 1; 0usize };
    strs[pick_str()] += "_1";
    strs[pick_str()] += String::from("_2");
    println(strs[0].as_str());
    println(s_calls);

    // Custom AddAssign impl
    let mut ctr = Counter { n: 5 };
    ctr += 4;
    println(ctr.n);

    // Floats + SIMD
    let mut fl: f64 = 1.5;
    fl += 2.5;
    fl *= 3.0;
    println(fl as i64);
    let mut v4 = F32x4::new(1.0f32, 2.0f32, 3.0f32, 4.0f32);
    v4 += F32x4::splat(10.0f32);
    println(v4.x as i64 + v4.w as i64);

    // Comptime compound assignment
    let ct_sum: i64 = comptime {
        let mut acc = 1;
        acc += 9;
        acc *= 3;
        acc <<= 1;
        acc -= 2;
        acc
    };
    println(ct_sum)
}
EOF
cat > "$work/compound_assign.expect" <<'EOF'
27
56
120
20
hero_v2
21
4
30
50
3
110
5
240
hello world! [ok] temp end
 [ok]
a_1_2
2
45
12
25
58
EOF
run_both "compound_assign"

echo "=== 3. Compile-Fail Checks (Mutability, Borrow Checker, Move, Type, Expr Position) ==="

cat > "$work/cf_immut_local.glorious" <<'EOF'
fn main() {
    let x = 1;
    x += 1;
    println(x)
}
EOF
expect_reject "immutable_local_add_assign" "$work/cf_immut_local.glorious" "mut"

cat > "$work/cf_immut_field.glorious" <<'EOF'
struct S { v: i64 }
fn main() {
    let s = S { v: 1 };
    s.v += 1;
    println(s.v)
}
EOF
expect_reject "immutable_field_add_assign" "$work/cf_immut_field.glorious" "mut"

cat > "$work/cf_immut_deref.glorious" <<'EOF'
fn main() {
    let x = 1;
    let r = &x;
    *r += 1;
    println(x)
}
EOF
expect_reject "immutable_deref_add_assign" "$work/cf_immut_deref.glorious" "mut"

cat > "$work/cf_borrowed_local.glorious" <<'EOF'
fn main() {
    let mut x = 1;
    let r = &x;
    x += 1;
    println(*r)
}
EOF
expect_reject "borrowed_local_add_assign" "$work/cf_borrowed_local.glorious" "borrow"

cat > "$work/cf_borrowed_string.glorious" <<'EOF'
fn main() {
    let mut s = String::from("hi");
    let r = s.as_str();
    s += "!";
    println(r)
}
EOF
expect_reject "borrowed_string_add_assign" "$work/cf_borrowed_string.glorious" "borrow"

cat > "$work/cf_moved_string.glorious" <<'EOF'
fn main() {
    let mut s = String::from("hi");
    let t = s;
    s += "!";
    println(t.as_str())
}
EOF
expect_reject "moved_string_add_assign" "$work/cf_moved_string.glorious" "moved"

cat > "$work/cf_type_mismatch.glorious" <<'EOF'
fn main() {
    let mut x: i64 = 1;
    x += "bad";
    println(x)
}
EOF
expect_reject "type_mismatch_add_assign" "$work/cf_type_mismatch.glorious" ""

cat > "$work/cf_expr_pos.glorious" <<'EOF'
fn main() {
    let mut x = 1;
    let y = (x += 2);
    println(x)
}
EOF
expect_reject "compound_assign_in_expr_pos" "$work/cf_expr_pos.glorious" ""

echo "=== 4. GPU PTX + SPIR-V (spirv-val) + WGSL Verification (CPU-only!) ==="
cat > "$work/gpu_bitwise_ptx.glorious" <<'EOF'
use std::gpu::{global_id_x, gpu_ld_global_u32, gpu_st_global_u32};

#[gpu_kernel]
pub fn pack_and_accum(pa: u64, pb: u64, pout: u64, n: u32) {
    let i = global_id_x();
    if(i < n) {
        let idx = i as u64;
        let a = unsafe { gpu_ld_global_u32(pa, idx) };
        let b = unsafe { gpu_ld_global_u32(pb, idx) };
        let packed = (a << 16u32) | (b & 0xffffu32);
        let mut acc: u32 = packed ^ ~b;
        acc += a;
        acc |= (b >> 3u32);
        acc &= 0x7fffffffu32;
        acc <<= 1u32;
        unsafe { gpu_st_global_u32(pout, idx, acc) }
    };
}
EOF

if "$G" ptx "$work/gpu_bitwise_ptx.glorious" --sm sm_86 -o "$work/gpu_bitwise.ptx" --library "$lib" 2>"$work/ptx.err"; then
    ok "PTX compile (bitwise + compound assign)"
    check_lacks "PTX zero .local spills" "$work/gpu_bitwise.ptx" ".local"
    check_has "PTX native shl.b32" "$work/gpu_bitwise.ptx" "shl.b32"
    check_has "PTX native shr.b32" "$work/gpu_bitwise.ptx" "shr.b32"
    check_has "PTX native or.b32" "$work/gpu_bitwise.ptx" "or.b32"
    check_has "PTX native and.b32" "$work/gpu_bitwise.ptx" "and.b32"
    check_has "PTX native xor.b32" "$work/gpu_bitwise.ptx" "xor.b32"
else
    bad "PTX compile failed"
    cat "$work/ptx.err" >&2
fi

cat > "$work/gpu_bitwise_shader.glorious" <<'EOF'
use std::gpu::{global_id_x, gpu_ld_global_u32, gpu_st_global_u32};

#[spirv_compute]
pub fn shader_pack_and_accum(pa: u64, pb: u64, pout: u64, n: u32) {
    let i = global_id_x();
    if(i < n) {
        let idx = i as u64;
        let a = unsafe { gpu_ld_global_u32(pa, idx) };
        let b = unsafe { gpu_ld_global_u32(pb, idx) };
        let packed = (a << 16u32) | (b & 0xffffu32);
        let mut acc: u32 = packed ^ ~b;
        acc += a;
        acc |= (b >> 3u32);
        acc &= 0x7fffffffu32;
        acc <<= 1u32;
        unsafe { gpu_st_global_u32(pout, idx, acc) }
    };
}
EOF

if "$G" spirv "$work/gpu_bitwise_shader.glorious" -o "$work/gpu_bitwise.spv" --library "$lib" 2>"$work/spv.err"; then
    ok "SPIR-V compile (bitwise + compound assign)"
    if command -v spirv-val >/dev/null 2>&1; then
        if spirv-val --target-env vulkan1.2 "$work/gpu_bitwise.spv" 2>"$work/spv.val"; then
            ok "SPIR-V spirv-val vulkan1.2"
        else
            bad "SPIR-V spirv-val failed"
            cat "$work/spv.val" >&2
        fi
    fi
else
    bad "SPIR-V compile failed"
    cat "$work/spv.err" >&2
fi

if "$G" wgsl "$work/gpu_bitwise_shader.glorious" -o "$work/gpu_bitwise.wgsl" --library "$lib" 2>"$work/wgsl.err"; then
    ok "WGSL compile (bitwise + compound assign)"
    check_has "WGSL @compute" "$work/gpu_bitwise.wgsl" "@compute"
    check_has "WGSL fn shader_pack_and_accum" "$work/gpu_bitwise.wgsl" "fn shader_pack_and_accum"
else
    bad "WGSL compile failed"
    cat "$work/wgsl.err" >&2
fi

echo "=== BITWISE + COMPOUND ASSIGN SUITE: $passed passed, $failed failed ==="
[ "$failed" -eq 0 ]
