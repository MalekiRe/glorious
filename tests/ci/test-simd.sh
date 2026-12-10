#!/bin/sh
# Comprehensive CPU-only SIMD verification suite (`std::simd` + LLVM/PTX/SPIR-V/WGSL vector codegen).
# ZERO GPU execution: compiles & runs CPU SIMD tests, inspects x86-64 `objdump -d` vector ISA,
# and verifies PTX / SPIR-V (`spirv-val`) / WGSL output purely on CPU.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

if [ ! -x "$G" ]; then
    echo "error: compiler not found at $G (set GLORIOUS=/path/to/glorious2)" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/glorious-simd-test.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/cache"
export XDG_CACHE_HOME="$work/cache"
export GLORIOUS_CACHE_DIR="$work/cache"

passed=0
failed=0
ok() { passed=$((passed + 1)); }
bad() { failed=$((failed + 1)); echo "FAIL: $1"; }

check_has() {
    name=$1; file=$2; needle=$3
    if grep -qF -- "$needle" "$file"; then
        ok
    else
        bad "$name: missing \`$needle\`"
        sed 's/^/  | /' "$file" | head -n 25
    fi
}

check_has_re() {
    name=$1; file=$2; pat=$3
    if grep -qE -- "$pat" "$file"; then
        ok
    else
        bad "$name: missing regex \`$pat\`"
        sed 's/^/  | /' "$file" | head -n 25
    fi
}

check_lacks() {
    name=$1; file=$2; needle=$3
    if grep -qF -- "$needle" "$file"; then
        bad "$name: unexpected \`$needle\`"
        grep -F -- "$needle" "$file" | head -n 10 | sed 's/^/  | /'
    else
        ok
    fi
}

echo "=== 1. CPU Runtime Correctness (all SIMD types, ops, masks, loads/stores) ==="
cat > "$work/cpu_correctness.glorious" <<'EOF'
use std::vec::{Vec};
use std::host::{run_host, println, eprintln, exit};
use std::simd::{
    F32x4, F32x8, F64x4, I32x4, U32x4, Mask4, Mask8,
    F16x2, Bf16x2, I8x4, F32x32, U32x32, Mask32,
    simd_f32x4_add, simd_f32x4_sub, simd_f32x4_mul, simd_f32x4_fma, simd_f32x4_dot, simd_f32x8_fma
};

fn close32(a: f32, b: f32, eps: f32) -> Bool {
    let d = a - b;
    let ad = if(d < 0.0f32) { 0.0f32 - d } else { d };
    ad <= eps
}

fn close64(a: f64, b: f64, eps: f64) -> Bool {
    let d = a - b;
    let ad = if(d < 0.0) { 0.0 - d } else { d };
    ad <= eps
}

#[inline(never)]
fn bb_u32(x: u32) -> u32 { x }

fn fail(msg: &str) / {std::host::Console, std::host::Process} {
    eprintln(msg);
    exit(1i32)
}

fn main() {
    run_host({
        // ---- F32x4: operators, math, reductions, shuffles, masks, slice/vec/ptr loads & stores
        let a = F32x4::new(1.5f32, -2.0f32, 3.25f32, 4.0f32);
        let b = F32x4::new(2.0f32, 0.5f32, -1.0f32, 0.25f32);
        let c = F32x4::new(10.0f32, 20.0f32, 30.0f32, 40.0f32);
        let s_add = a + b;
        let s_sub = a - b;
        let s_mul = a * b;
        let s_div = F32x4::new(8.0f32, 9.0f32, 10.0f32, 12.0f32) / F32x4::new(2.0f32, 3.0f32, 4.0f32, 6.0f32);
        let s_neg = -a;
        let s_fma = a.fma(b, c);
        let s_sq = F32x4::new(4.0f32, 9.0f32, 16.0f32, 25.0f32).sqrt();
        let s_abs = a.abs();
        let s_min = a.min(b);
        let s_max = a.max(b);
        let s_cl = F32x4::new(-5.0f32, 0.5f32, 2.5f32, 10.0f32).clamp(F32x4::zero(), F32x4::splat(3.0f32));

        when(not(close32(s_add.x, 3.5f32, 1.0e-5f32)) or { not(close32(s_sub.y, -2.5f32, 1.0e-5f32)) }
             or { not(close32(s_mul.z, -3.25f32, 1.0e-5f32)) } or { not(close32(s_div.z, 2.5f32, 1.0e-5f32)) }
             or { not(close32(s_neg.y, 2.0f32, 1.0e-5f32)) } or { not(close32(s_fma.w, 41.0f32, 1.0e-5f32)) }) {
            fail("F32x4 arithmetic mismatch")
        };
        when(not(close32(s_sq.x, 2.0f32, 1.0e-5f32)) or { not(close32(s_sq.w, 5.0f32, 1.0e-5f32)) }
             or { not(close32(s_abs.y, 2.0f32, 1.0e-5f32)) } or { not(close32(s_min.x, 1.5f32, 1.0e-5f32)) }
             or { not(close32(s_max.y, 0.5f32, 1.0e-5f32)) }
             or { not(s_cl == F32x4::new(0.0f32, 0.5f32, 2.5f32, 3.0f32)) }) {
            fail("F32x4 math/clamp mismatch")
        };
        when(not(close32(a.dot(b), -0.25f32, 1.0e-5f32)) or { not(close32(c.reduce_add(), 100.0f32, 1.0e-5f32)) }
             or { not(close32(c.sum(), 100.0f32, 1.0e-5f32)) }
             or { not(close32(a.reduce_min(), -2.0f32, 1.0e-5f32)) }
             or { not(close32(a.reduce_max(), 4.0f32, 1.0e-5f32)) }) {
            fail("F32x4 reductions mismatch")
        };
        when(not(a.reverse() == F32x4::new(4.0f32, 3.25f32, -2.0f32, 1.5f32))
             or { not(a.splat_z() == F32x4::splat(3.25f32)) }
             or { not(a.zip_lo(b) == F32x4::new(1.5f32, 2.0f32, -2.0f32, 0.5f32)) }
             or { not(a.zip_hi(b) == F32x4::new(3.25f32, -1.0f32, 4.0f32, 0.25f32)) }) {
            fail("F32x4 shuffles mismatch")
        };
        // Branchless ReLU via Mask4::select
        let m_pos = a.gt(F32x4::zero());
        when(m_pos.bitmask() != 13u32 or { not(m_pos.any()) } or { m_pos.all() }) {
            fail("Mask4 bitmask/any/all mismatch")
        };
        let relu = m_pos.select(a, F32x4::zero());
        when(not(relu == F32x4::new(1.5f32, 0.0f32, 3.25f32, 4.0f32))) {
            fail("Mask4::select ReLU mismatch")
        };
        let m_inv = m_pos.not();
        when(m_inv.bitmask() != 2u32 or { not(m_pos.or(m_inv).all()) } or { m_pos.and(m_inv).any() }) {
            fail("Mask4 logical ops mismatch")
        };
        // Slice / Vec / Ptr load & store
        let mut vf = Vec::from_array([1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32, 7.0f32, 8.0f32]);
        let l0 = F32x4::load_vec(&vf, 0);
        let l1 = F32x4::load_slice(Vec::as_slice(&vf), 4);
        F32x4::store_vec(&mut vf, 0, l0 + l1);
        when(not(F32x4::load_vec(&vf, 0) == F32x4::new(6.0f32, 8.0f32, 10.0f32, 12.0f32))) {
            fail("F32x4 load_vec/store_vec mismatch")
        };
        let mut arr4 = [0.0f32; 4];
        unsafe { F32x4::store_ptr(ptr_mut_address(fixed_ptr(&arr4)), l1 * F32x4::splat(2.0f32)) };
        let lp4 = unsafe { F32x4::load_ptr(ptr_mut_address(fixed_ptr(&arr4))) };
        when(not(lp4 == F32x4::new(10.0f32, 12.0f32, 14.0f32, 16.0f32))) {
            fail("F32x4 load_ptr/store_ptr mismatch")
        };

        // ---- F32x8 + Mask8
        let a8 = F32x8::new(1.0f32, -2.0f32, 3.0f32, -4.0f32, 5.0f32, -6.0f32, 7.0f32, -8.0f32);
        let b8 = F32x8::new(2.0f32, 2.0f32, 2.0f32, 2.0f32, 3.0f32, 3.0f32, 3.0f32, 3.0f32);
        let c8 = F32x8::splat(10.0f32);
        let f8 = a8.fma(b8, c8);
        when(not(close32(f8.a0, 12.0f32, 1.0e-5f32)) or { not(close32(f8.a1, 6.0f32, 1.0e-5f32)) }
             or { not(close32(f8.a7, -14.0f32, 1.0e-5f32)) }) {
            fail("F32x8 fma mismatch")
        };
        let m8 = a8.gt(F32x8::zero());
        when(m8.bitmask() != 85u32 or { not(m8.any()) } or { m8.all() }) {
            fail("Mask8 bitmask mismatch")
        };
        let r8 = m8.select(a8, F32x8::zero());
        when(not(close32(r8.reduce_add(), 16.0f32, 1.0e-5f32)) or { not(close32(a8.abs().reduce_add(), 36.0f32, 1.0e-5f32)) }) {
            fail("F32x8 Mask8::select / abs mismatch")
        };
        let mut vf8 = Vec::filled(8, 0.0f32);
        F32x8::store_vec(&mut vf8, 0, r8 + F32x8::splat(1.0f32));
        when(not(close32(F32x8::load_vec(&vf8, 0).reduce_add(), 24.0f32, 1.0e-5f32))) {
            fail("F32x8 load_vec/store_vec mismatch")
        };

        // ---- F64x4
        let d1 = F64x4::new(1.5, -2.5, 3.0, 4.0);
        let d2 = F64x4::new(2.0, 4.0, -1.0, 0.5);
        let d3 = F64x4::splat(1.0);
        let df = d1.fma(d2, d3);
        when(not(close64(df.x, 4.0, 1.0e-12)) or { not(close64(df.y, -9.0, 1.0e-12)) }
             or { not(close64(df.z, -2.0, 1.0e-12)) } or { not(close64(df.w, 3.0, 1.0e-12)) }
             or { not(close64(d1.dot(d2), -8.0, 1.0e-12)) }
             or { not(close64(F64x4::new(4.0, 9.0, 16.0, 25.0).sqrt().reduce_add(), 14.0, 1.0e-12)) }) {
            fail("F64x4 ops mismatch")
        };
        let dm = d1.gt(F64x4::zero());
        let dr = dm.select(d1, F64x4::zero());
        when(not(close64(dr.reduce_add(), 8.5, 1.0e-12))) { fail("F64x4 Mask4::select mismatch") };

        // ---- I32x4 & U32x4
        let i1 = I32x4::new(-10i32, 20i32, -30i32, 40i32);
        let i2 = I32x4::new(3i32, -4i32, 5i32, -6i32);
        let isum = i1 + i2;
        let idiff = i1 - i2;
        let iprod = i1 * i2;
        when(not(isum == I32x4::new(-7i32, 16i32, -25i32, 34i32))
             or { not(idiff == I32x4::new(-13i32, 24i32, -35i32, 46i32)) }
             or { not(iprod == I32x4::new(-30i32, -80i32, -150i32, -240i32)) }
             or { not(i1.abs() == I32x4::new(10i32, 20i32, 30i32, 40i32)) }
             or { i1.dot(i2) != -500i32 }) {
            fail("I32x4 ops mismatch")
        };
        let im = i1.lt(I32x4::zero());
        when(not(im.select(i1.neg(), i1) == i1.abs())) { fail("I32x4 Mask4::select mismatch") };

        let u1 = U32x4::new(10u32, 20u32, 30u32, 40u32);
        let u2 = U32x4::new(1u32, 2u32, 3u32, 4u32);
        when(not((u1 + u2) == U32x4::new(11u32, 22u32, 33u32, 44u32))
             or { not((u1 - u2) == U32x4::new(9u32, 18u32, 27u32, 36u32)) }
             or { u1.dot(u2) != 300u32 }
             or { u1.reduce_max() != 40u32 } or { u1.reduce_min() != 10u32 }) {
            fail("U32x4 ops mismatch")
        };

        // ---- F16x2 (IEEE-754 binary16)
        let h1 = F16x2::pack(1.5f32, -2.25f32);
        let h2 = F16x2::pack(2.0f32, 4.0f32);
        let h3 = F16x2::pack(0.5f32, 1.0f32);
        let hf = h1.fma(h2, h3);
        let (hlo, hhi) = hf.unpack();
        when(not(close32(hlo, 3.5f32, 1.0e-3f32)) or { not(close32(hhi, -8.0f32, 1.0e-3f32)) }) {
            fail("F16x2 pack/fma/unpack mismatch")
        };
        let hsub = F16x2::pack(0.000030517578125f32, -0.0f32);
        when(not(close32(hsub.unpack_lo(), 0.000030517578125f32, 1.0e-7f32))) {
            fail("F16x2 subnormal mismatch")
        };

        // ---- Bf16x2
        let bf1 = Bf16x2::pack(3.5f32, -7.25f32);
        let bf2 = Bf16x2::pack(2.0f32, -4.0f32);
        let bfr = bf1 * bf2 + Bf16x2::splat(1.0f32);
        when(not(close32(bfr.unpack_lo(), 8.0f32, 1.0e-2f32)) or { not(close32(bfr.unpack_hi(), 30.0f32, 1.0e-2f32)) }) {
            fail("Bf16x2 pack/mul/add mismatch")
        };

        // ---- I8x4 (exact signed int8 dot product, tested dynamically at runtime)
        let q1 = I8x4::from_raw(bb_u32(I8x4::new(10i32, -20i32, 30i32, -128i32).raw));
        let q2 = I8x4::from_raw(bb_u32(I8x4::new(2i32, 3i32, -4i32, -1i32).raw));
        // 20 - 60 - 120 + 128 = -32; + 100 = 68
        when(q1.dot(q2) != -32i32 or { q1.dot_acc(q2, 100i32) != 68i32 } or { q1.w() != -128i32 }) {
            fail("I8x4 dot_acc mismatch")
        };

        // ---- Backwards-compatible simd_f32x4_* / simd_f32x8_fma & F32x32 / U32x32 / Mask32
        let mut r4 = [0.0f32; 4];
        let a4 = [1.0f32, 2.0f32, 3.0f32, 4.0f32];
        let b4 = [5.0f32, 6.0f32, 7.0f32, 8.0f32];
        let c4 = [10.0f32, 10.0f32, 10.0f32, 10.0f32];
        unsafe {
            simd_f32x4_add(ptr_mut_address(fixed_ptr(&r4)), ptr_mut_address(fixed_ptr(&a4)), ptr_mut_address(fixed_ptr(&b4)));
            when(not(close32(r4[3], 12.0f32, 1.0e-5f32))) { fail("simd_f32x4_add mismatch") };
            simd_f32x4_fma(ptr_mut_address(fixed_ptr(&r4)), ptr_mut_address(fixed_ptr(&a4)), ptr_mut_address(fixed_ptr(&b4)), ptr_mut_address(fixed_ptr(&c4)));
            when(not(close32(r4[3], 42.0f32, 1.0e-5f32))) { fail("simd_f32x4_fma mismatch") };
            let dp = simd_f32x4_dot(ptr_mut_address(fixed_ptr(&a4)), ptr_mut_address(fixed_ptr(&b4)));
            when(not(close32(dp, 70.0f32, 1.0e-5f32))) { fail("simd_f32x4_dot mismatch") }
        };
        let x32 = F32x32::iota();
        let r32 = x32.fma(F32x32::splat(2.0f32), F32x32::splat(1.0f32));
        when(not(close32(r32.reduce_sum(), 1024.0f32, 1.0e-3f32))) { fail("F32x32 mismatch") };
        when(U32x32::iota().reduce_sum() != 496u32 or { Mask32::all().count_ones() != 32u32 }) { fail("U32x32/Mask32 mismatch") };

        println("CPU_SIMD_ALL_OK")
    })
}
EOF

if GLORIOUS_OPT=3 GLORIOUS_CPU=native "$G" native "$work/cpu_correctness.glorious" -o "$work/cpu_correctness" >"$work/c1.out" 2>"$work/c1.err"; then
    ok
    if "$work/cpu_correctness" >"$work/r1.out" 2>"$work/r1.err"; then
        check_has "CPU LLVM SIMD correctness" "$work/r1.out" "CPU_SIMD_ALL_OK"
    else
        bad "CPU LLVM SIMD binary failed to run"
        cat "$work/r1.err"
    fi
else
    bad "CPU LLVM SIMD compile failed"
    cat "$work/c1.err"
fi

# Also verify CPU correctness under direct x86-64 ELF64 backend!
if GLORIOUS_BACKEND=x86 "$G" native "$work/cpu_correctness.glorious" -o "$work/cpu_correctness_x86" >"$work/c1x.out" 2>"$work/c1x.err"; then
    ok
    if "$work/cpu_correctness_x86" >"$work/r1x.out" 2>"$work/r1x.err"; then
        check_has "CPU direct x86-64 SIMD correctness" "$work/r1x.out" "CPU_SIMD_ALL_OK"
    else
        bad "CPU direct x86-64 SIMD binary failed to run"
        cat "$work/r1x.err"
    fi
else
    bad "CPU direct x86-64 SIMD compile failed"
    cat "$work/c1x.err"
fi

echo "=== 2. LLVM Bitcode Vector IR & x86-64 objdump -d Hardware Vector ISA Verification ==="
cat > "$work/cpu_codegen.glorious" <<'EOF'
use std::simd::{F32x4, F32x8, F64x4, I32x4, simd_f32x4_add, simd_f32x8_fma};

#[export_name = "simd_loop_f32x4_saxpy_relu"]
extern "C" fn simd_loop_f32x4_saxpy_relu(out: usize, a: usize, b: usize, n: usize, alpha: f32) {
    let va = F32x4::splat(alpha);
    let vz = F32x4::zero();
    let mut i = 0usize;
    while({ i < n }) {
        let off = int_wrapping_mul(i, 16usize);
        let x = unsafe { F32x4::load_ptr(int_wrapping_add(a, off)) };
        let y = unsafe { F32x4::load_ptr(int_wrapping_add(b, off)) };
        let r = x.fma(va, y);
        let out_v = r.gt(vz).select(r, vz);
        unsafe { F32x4::store_ptr(int_wrapping_add(out, off), out_v) };
        i = int_wrapping_add(i, 1usize)
    }
}

#[export_name = "simd_loop_f32x8_fma"]
extern "C" fn simd_loop_f32x8_fma(out: usize, a: usize, b: usize, c: usize, n: usize) {
    let mut i = 0usize;
    while({ i < n }) {
        let off = int_wrapping_mul(i, 32usize);
        let x = unsafe { F32x8::load_ptr(int_wrapping_add(a, off)) };
        let y = unsafe { F32x8::load_ptr(int_wrapping_add(b, off)) };
        let z = unsafe { F32x8::load_ptr(int_wrapping_add(c, off)) };
        unsafe { F32x8::store_ptr(int_wrapping_add(out, off), x.fma(y, z)) };
        i = int_wrapping_add(i, 1usize)
    }
}

#[export_name = "simd_loop_f64x4_fma"]
extern "C" fn simd_loop_f64x4_fma(out: usize, a: usize, b: usize, c: usize, n: usize) {
    let mut i = 0usize;
    while({ i < n }) {
        let off = int_wrapping_mul(i, 32usize);
        let x = unsafe { F64x4::load_ptr(int_wrapping_add(a, off)) };
        let y = unsafe { F64x4::load_ptr(int_wrapping_add(b, off)) };
        let z = unsafe { F64x4::load_ptr(int_wrapping_add(c, off)) };
        unsafe { F64x4::store_ptr(int_wrapping_add(out, off), x.fma(y, z) + x) };
        i = int_wrapping_add(i, 1usize)
    }
}

#[export_name = "simd_loop_i32x4_add_mul"]
extern "C" fn simd_loop_i32x4_add_mul(out: usize, a: usize, b: usize, n: usize) {
    let mut i = 0usize;
    while({ i < n }) {
        let off = int_wrapping_mul(i, 16usize);
        let x = unsafe { I32x4::load_ptr(int_wrapping_add(a, off)) };
        let y = unsafe { I32x4::load_ptr(int_wrapping_add(b, off)) };
        unsafe { I32x4::store_ptr(int_wrapping_add(out, off), (x + y) * x) };
        i = int_wrapping_add(i, 1usize)
    }
}

#[export_name = "simd_loop_f32x4_sqrt"]
extern "C" fn simd_loop_f32x4_sqrt(out: usize, a: usize, n: usize) {
    let mut i = 0usize;
    while({ i < n }) {
        let off = int_wrapping_mul(i, 16usize);
        let x = unsafe { F32x4::load_ptr(int_wrapping_add(a, off)) };
        unsafe { F32x4::store_ptr(int_wrapping_add(out, off), x.sqrt()) };
        i = int_wrapping_add(i, 1usize)
    }
}

#[export_name = "simd_intr_vec_ops"]
extern "C" fn simd_intr_vec_ops(out: usize, a: usize, b: usize, c: usize) {
    unsafe {
        simd_f32x4_add(out, a, b);
        simd_f32x8_fma(out, a, b, c)
    }
}

fn main() { () }
EOF

if "$G" ir "$work/cpu_codegen.glorious" -o "$work/cpu_codegen.bc" 2>"$work/bc.err"; then
    ok
    if command -v opt >/dev/null 2>&1; then
        if opt -passes=verify -disable-output "$work/cpu_codegen.bc" 2>"$work/ver.err"; then
            ok
        else
            bad "LLVM bitcode verify failed"
            cat "$work/ver.err"
        fi
    fi
    if command -v llvm-dis >/dev/null 2>&1; then
        llvm-dis "$work/cpu_codegen.bc" -o "$work/cpu_codegen.ll"
        check_has "LLVM IR <4 x float>" "$work/cpu_codegen.ll" "<4 x float>"
        check_has "LLVM IR <8 x float>" "$work/cpu_codegen.ll" "<8 x float>"
        check_has "LLVM IR llvm.fmuladd.v8f32" "$work/cpu_codegen.ll" "llvm.fmuladd.v8f32"
    fi
else
    bad "ir emit failed"
    cat "$work/bc.err"
fi

if GLORIOUS_OPT=3 GLORIOUS_CPU=x86-64-v3 "$G" native "$work/cpu_codegen.glorious" -o "$work/cpu_codegen" 2>"$work/cg.err"; then
    ok
    if command -v objdump >/dev/null 2>&1; then
        objdump -d --disassemble=simd_loop_f32x4_saxpy_relu "$work/cpu_codegen" > "$work/dis_f32x4.s"
        objdump -d --disassemble=simd_loop_f32x8_fma "$work/cpu_codegen" > "$work/dis_f32x8.s"
        objdump -d --disassemble=simd_loop_f64x4_fma "$work/cpu_codegen" > "$work/dis_f64x4.s"
        objdump -d --disassemble=simd_loop_i32x4_add_mul "$work/cpu_codegen" > "$work/dis_i32x4.s"
        objdump -d --disassemble=simd_loop_f32x4_sqrt "$work/cpu_codegen" > "$work/dis_sqrt.s"
        objdump -d --disassemble=simd_intr_vec_ops "$work/cpu_codegen" > "$work/dis_intr.s"

        check_has_re "x86-64 F32x4 FMA vector insn" "$work/dis_f32x4.s" "vfmadd[0-9]+ps|mulps"
        check_has_re "x86-64 F32x4 compare/blend vector insn" "$work/dis_f32x4.s" "vcmp[a-z]+ps|vblendvps|vmaxps"
        check_has_re "x86-64 F32x8 256-bit YMM FMA" "$work/dis_f32x8.s" "vfmadd[0-9]+ps.*%ymm"
        check_has_re "x86-64 F64x4 256-bit YMM FMA" "$work/dis_f64x4.s" "vfmadd[0-9]+pd.*%ymm"
        check_has_re "x86-64 F64x4 256-bit YMM addpd" "$work/dis_f64x4.s" "vaddpd.*%ymm"
        check_has_re "x86-64 I32x4 vpaddd" "$work/dis_i32x4.s" "vpaddd|paddd"
        check_has_re "x86-64 I32x4 vpmulld" "$work/dis_i32x4.s" "vpmulld|pmulld"
        check_has_re "x86-64 F32x4 vsqrtps" "$work/dis_sqrt.s" "vsqrtps|sqrtps"
        check_has_re "x86-64 intr vaddps + vfmadd213ps" "$work/dis_intr.s" "vaddps"
        check_has_re "x86-64 intr 256-bit vfmadd" "$work/dis_intr.s" "vfmadd[0-9]+ps.*%ymm"
    fi
else
    bad "CPU x86-64-v3 codegen compile failed"
    cat "$work/cg.err"
fi

echo "=== 3. NVIDIA PTX Compile-Time Verification (CPU-only, zero GPU execution!) ==="
cat > "$work/gpu_ptx_simd.glorious" <<'EOF'
use std::gpu::{global_id_x, gpu_tid_x, gpu_syncthreads, gpu_ld_global_u32, gpu_st_global_u32};
use std::simd::{F32x4, U32x4, Mask4, F16x2, Bf16x2, I8x4};

#[gpu_kernel]
#[smem(4096)]
pub fn simd_saxpy_relu_v4(a: u64, b: u64, out: u64, n4: u32, alpha: f32) {
    let i = global_id_x();
    when(i < n4) {
        let va = F32x4::gpu_load_global(a, i as u64);
        let vb = F32x4::gpu_load_global(b, i as u64);
        let vs = F32x4::splat(alpha);
        let vz = F32x4::zero();
        let r = va.fma(vs, vb) + va * vb;
        let relu = r.gt(vz).select(r, vz);
        let off = gpu_tid_x() * 16u32;
        F32x4::gpu_store_shared(off, relu);
        unsafe { gpu_syncthreads() };
        let sh = F32x4::gpu_load_shared(off);
        F32x4::gpu_store_global(out, i as u64, sh)
    }
}

#[gpu_kernel]
pub fn simd_f16x2_bf16_dp4a(p_a: u64, p_b: u64, p_c: u64, p_out: u64, p_dot: u64, n: u32) {
    let i = global_id_x();
    when(i < n) {
        let idx = i as u64;
        let (ha, hb, hc) = unsafe { (F16x2::from_raw(gpu_ld_global_u32(p_a, idx)), F16x2::from_raw(gpu_ld_global_u32(p_b, idx)), F16x2::from_raw(gpu_ld_global_u32(p_c, idx))) };
        let hr = ha.gpu_fma(hb, hc);
        let hs = ha.gpu_add(hb).gpu_mul(hr);
        let bf = Bf16x2::pack_gpu(hs.unpack_lo_gpu(), hs.unpack_hi_gpu());
        unsafe {
            gpu_st_global_u32(p_out, idx, bf.raw);
            let qa = I8x4::from_raw(gpu_ld_global_u32(p_a, idx));
            let qb = I8x4::from_raw(gpu_ld_global_u32(p_b, idx));
            gpu_st_global_u32(p_dot, idx, qa.gpu_dp4a(qb, 0i32) as u32)
        }
    }
}

#[gpu_kernel]
pub fn simd_u32x4_ops(a: u64, b: u64, out: u64, n4: u32) {
    let i = global_id_x();
    when(i < n4) {
        let va = U32x4::gpu_load_global(a, i as u64);
        let vb = U32x4::gpu_load_global(b, i as u64);
        U32x4::gpu_store_global(out, i as u64, (va + vb) * va)
    }
}
EOF

if "$G" ptx "$work/gpu_ptx_simd.glorious" --sm sm_86 -o "$work/gpu_ptx_simd.ptx" 2>"$work/ptx.err"; then
    ok
    check_lacks "PTX zero .local spills" "$work/gpu_ptx_simd.ptx" ".local"
    check_lacks "PTX zero fp64 widening" "$work/gpu_ptx_simd.ptx" "cvt.f64"
    check_has "PTX 128-bit ld.global.v4.f32" "$work/gpu_ptx_simd.ptx" "ld.global.v4.f32"
    check_has "PTX 128-bit st.global.v4.f32" "$work/gpu_ptx_simd.ptx" "st.global.v4.f32"
    check_has "PTX 128-bit ld.shared.v4.f32" "$work/gpu_ptx_simd.ptx" "ld.shared.v4.f32"
    check_has "PTX 128-bit st.shared.v4.f32" "$work/gpu_ptx_simd.ptx" "st.shared.v4.f32"
    check_has "PTX 128-bit ld.global.v4.u32" "$work/gpu_ptx_simd.ptx" "ld.global.v4.u32"
    check_has "PTX 128-bit st.global.v4.u32" "$work/gpu_ptx_simd.ptx" "st.global.v4.u32"
    check_has_re "PTX hardware fma.rn f32" "$work/gpu_ptx_simd.ptx" "fma\.rn(\.ftz)?\.f32"
    check_has "PTX branchless selp.f32" "$work/gpu_ptx_simd.ptx" "selp.f32"
    check_has "PTX native fma.rn.f16x2" "$work/gpu_ptx_simd.ptx" "fma.rn.f16x2"
    check_has "PTX native add.f16x2" "$work/gpu_ptx_simd.ptx" "add.f16x2"
    check_has "PTX native mul.f16x2" "$work/gpu_ptx_simd.ptx" "mul.f16x2"
    check_has "PTX native cvt.rn.bf16x2.f32" "$work/gpu_ptx_simd.ptx" "cvt.rn.bf16x2.f32"
    check_has "PTX native dp4a.s32.s32" "$work/gpu_ptx_simd.ptx" "dp4a.s32.s32"
else
    bad "PTX SIMD compile failed"
    cat "$work/ptx.err"
fi

echo "=== 4. SPIR-V (spirv-val) & WebGPU WGSL Compile-Time Verification (CPU-only!) ==="
cat > "$work/shader_simd.glorious" <<'EOF'
use std::gpu::{global_id_x, gpu_tid_x, gpu_syncthreads};
use std::simd::{F32x4, U32x4, Mask4};

#[spirv_compute]
#[smem(4096)]
pub fn shader_f32x4_saxpy_relu(a: u64, b: u64, out: u64, n4: u32, alpha: f32) {
    let i = global_id_x();
    when(i < n4) {
        let va = F32x4::gpu_load_global(a, i as u64);
        let vb = F32x4::gpu_load_global(b, i as u64);
        let vs = F32x4::splat(alpha);
        let vz = F32x4::zero();
        let r = va.fma(vs, vb);
        let relu = r.gt(vz).select(r, vz);
        let off = gpu_tid_x() * 16u32;
        F32x4::gpu_store_shared(off, relu);
        unsafe { gpu_syncthreads() };
        let sh = F32x4::gpu_load_shared(off);
        F32x4::gpu_store_global(out, i as u64, sh)
    }
}

#[spirv_compute]
pub fn shader_u32x4_add(a: u64, b: u64, out: u64, n4: u32) {
    let i = global_id_x();
    when(i < n4) {
        let va = U32x4::gpu_load_global(a, i as u64);
        let vb = U32x4::gpu_load_global(b, i as u64);
        U32x4::gpu_store_global(out, i as u64, va + vb)
    }
}
EOF

if "$G" spirv "$work/shader_simd.glorious" -o "$work/shader_simd.spv" 2>"$work/spv.err"; then
    ok
    if command -v spirv-val >/dev/null 2>&1; then
        if spirv-val --target-env vulkan1.2 "$work/shader_simd.spv" 2>"$work/spv.val"; then
            ok
        else
            bad "spirv-val failed on SIMD shaders"
            cat "$work/spv.val"
        fi
    fi
else
    bad "SPIR-V SIMD compile failed"
    cat "$work/spv.err"
fi

if "$G" wgsl "$work/shader_simd.glorious" -o "$work/shader_simd.wgsl" 2>"$work/wgsl.err"; then
    ok
    check_has "WGSL @compute" "$work/shader_simd.wgsl" "@compute"
    check_has "WGSL fn shader_f32x4_saxpy_relu" "$work/shader_simd.wgsl" "fn shader_f32x4_saxpy_relu"
    check_has "WGSL fn shader_u32x4_add" "$work/shader_simd.wgsl" "fn shader_u32x4_add"
    check_has "WGSL fma()" "$work/shader_simd.wgsl" "fma("
    check_has "WGSL workgroup shared memory" "$work/shader_simd.wgsl" "var<workgroup> glo_smem"
    check_has "WGSL workgroupBarrier" "$work/shader_simd.wgsl" "workgroupBarrier();"
else
    bad "WGSL SIMD compile failed"
    cat "$work/wgsl.err"
fi

echo "SIMD SUITE: $passed passed, $failed failed"
[ "$failed" -eq 0 ]
