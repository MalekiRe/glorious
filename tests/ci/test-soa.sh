#!/bin/sh
# Comprehensive CPU-only verification suite for `std::soa` (`SoaVec<T>` + `GpuSoa<T>`).
# STRICTLY CPU-ONLY — ZERO GPU hardware execution!
#
# Verifies:
#   1. `SoaVec<T>` full lifecycle, mixed field types, geometric growth, AoS <-> SoA round-trip,
#      `for_each_soa`, comptime schema queries, and zero runtime reflection in SSA.
#   2. 64-byte alignment of every column + CPU AVX2 `std::simd` (`F32x8`/`F32x4`) physics step
#      with exact numerical verification + `objdump -d` confirming YMM AVX2 vector instructions
#      and ZERO gather instructions.
#   3. `GpuSoa<T>` with CPU-simulated VRAM (`with_cpu_sim_vram`): 256-byte column alignment,
#      warp-32 padded capacity, zero-transpose `upload_all`/`download_all`, per-column
#      `upload_col`/`download_col` (proving untouched columns stay untouched), sub-range DMA,
#      and leak-free linear teardown.
#   4. Compile-time negative tests proving leaked or double-freed linear `GpuSoa<T>` (`Use<[1, 1]>`)
#      is statically rejected by the compiler.
#   5. Real `#[gpu_kernel]` kernels taking `GpuSoaView<T>` & `GpuSoaMutView<T>` by value compiled
#      to PTX (0B `.local`, coalesced unit-stride `ld.global`/`st.global` + `v4.f32`), SPIR-V 1.5
#      (`spirv-val`), and WebGPU WGSL — purely on CPU.
#   6. `glorious2-base check --library library compiler/glorious2.glorious` passes cleanly.
set -eu

ulimit -c 0 2>/dev/null || true

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root" || exit 1

if [ -n "${GLORIOUS_BASE:-}" ]; then
    BASE_G="$GLORIOUS_BASE"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    BASE_G="$root/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    BASE_G=$(command -v glorious2-base)
elif command -v glorious2 >/dev/null 2>&1; then
    BASE_G=$(command -v glorious2)
else
    BASE_G="$root/build/bootstrap/glorious2"
fi
L=${GLORIOUS_LIBRARY:-$root/library}
RT=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}

work=$(mktemp -d "${TMPDIR:-/tmp}/glorious-soa-test.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/cache"
export XDG_CACHE_HOME="$work/cache"
export GLORIOUS_CACHE_DIR="$work/cache"
export GLORIOUS_LIBRARY="$L"

if [ ! -f "$RT" ]; then
    RT="$work/libglorious_rt.a"
    boot_rt="$BASE_G"
    [ -n "${GLORIOUS:-}" ] && [ -x "${GLORIOUS:-}" ] && boot_rt="$GLORIOUS"
    echo "Building runtime archive $RT ..."
    nice -n 19 ionice -c 3 env GLORIOUSC="$boot_rt" GLORIOUS_LIBRARY="$L" sh "$root/compiler/runtime/build.sh" "$RT"
fi
export GLORIOUS_RT="$RT"

# Resolve a stage2 compiler that includes comptime + simd + gpu support.
# If GLORIOUS is unset or lacks comptime (`for_fields`), bootstrap stage2 from compiler/glorious2.glorious.
has_comptime() {
    [ -x "$1" ] && strings "$1" 2>/dev/null | grep -Fq "for_fields_mut"
}

if [ -n "${GLORIOUS:-}" ] && has_comptime "$GLORIOUS"; then
    G="$GLORIOUS"
elif has_comptime "$root/build/bootstrap/glorious2"; then
    G="$root/build/bootstrap/glorious2"
elif has_comptime "$BASE_G"; then
    G="$BASE_G"
elif [ -x "$BASE_G" ]; then
    echo "Bootstrapping stage2 compiler with comptime from compiler/glorious2.glorious via $BASE_G ..."
    G="$work/glorious2"
    nice -n 19 ionice -c 3 "$BASE_G" native "$root/compiler/glorious2.glorious" -o "$G"
else
    echo "error: no Glorious compiler found (set GLORIOUS or GLORIOUS_BASE)" >&2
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
    printf '  FAIL  %s: %s\n' "$1" "$2" >&2
}

check_has() {
    name=$1; file=$2; needle=$3
    if grep -qF -- "$needle" "$file"; then
        ok "$name"
    else
        bad "$name" "missing '$needle' in $file"
        head -n 30 "$file" | sed 's/^/    | /' >&2
    fi
}

check_has_re() {
    name=$1; file=$2; pat=$3
    if grep -qE -- "$pat" "$file"; then
        ok "$name"
    else
        bad "$name" "missing regex '$pat' in $file"
        head -n 30 "$file" | sed 's/^/    | /' >&2
    fi
}

check_lacks() {
    name=$1; file=$2; needle=$3
    if grep -qF -- "$needle" "$file"; then
        bad "$name" "unexpected '$needle' in $file"
        grep -F -- "$needle" "$file" | head -n 10 | sed 's/^/    | /' >&2
    else
        ok "$name"
    fi
}

echo "=== Glorious std::soa CPU-Only Test Suite ($G) ==="

# =========================================================================
# TEST 1: SoaVec<MixedParticle> lifecycle, mixed types, growth, AoS round-trip
# =========================================================================
echo "--- Test 1: SoaVec<T> lifecycle, mixed types, growth & AoS round-trip ---"
cat > "$work/t1_lifecycle.glorious" <<'EOF'
use std::vec::{Vec};
use std::host::{Console, Process, println, eprintln, exit};
use std::comptime::{comptime_assert, field_count, size_of};
use std::soa::{
    SOA_CPU_ALIGN, SOA_GPU_ALIGN, SOA_GPU_WARP,
    SoaVec, SoaCol, SoaColMut, for_each_soa,
    soa_column_count, soa_column_elem_size, soa_column_elem_align,
    soa_column_name, soa_column_index, soa_column_stride,
    soa_column_offset, soa_slab_bytes, soa_gpu_padded_cap, soa_gpu_slab_bytes
};

struct MixedParticle {
    x: f32,
    y: f32,
    energy: f64,
    id: i64,
    tag: u8,
    active: Bool
}

fn die(msg: &str) / {Console} {
    eprintln(msg);
    abort(msg)
}

fn eq_f32(a: f32, b: f32) -> Bool {
    let d = a - b;
    let ad = if(d < 0.0f32) { 0.0f32 - d } else { d };
    ad <= 1.0e-6f32
}

fn eq_f64(a: f64, b: f64) -> Bool {
    let d = a - b;
    let ad = if(d < 0.0) { 0.0 - d } else { d };
    ad <= 1.0e-12
}

fn eq_particle(a: MixedParticle, b: MixedParticle) -> Bool {
    eq_f32(a.x, b.x)
        and { eq_f32(a.y, b.y) }
        and { eq_f64(a.energy, b.energy) }
        and { a.id == b.id }
        and { a.tag == b.tag }
        and { a.active == b.active }
}

fn main() / {Console} {
    // Comptime schema invariants
    comptime_assert(field_count<MixedParticle>() == 6usize, "MixedParticle must have 6 columns");
    comptime_assert(SOA_CPU_ALIGN == 64usize, "CPU alignment must be 64B");
    comptime_assert(SOA_GPU_ALIGN == 256usize, "GPU alignment must be 256B");
    comptime_assert(SOA_GPU_WARP == 32usize, "GPU warp pad must be 32");
    if(soa_column_count<MixedParticle>() != 6usize) { die("soa_column_count != 6") };
    if(soa_column_elem_size<MixedParticle>(0) != 4usize) { die("col 0 size != 4") };
    if(soa_column_elem_size<MixedParticle>(1) != 4usize) { die("col 1 size != 4") };
    if(soa_column_elem_size<MixedParticle>(2) != 8usize) { die("col 2 size != 8") };
    if(soa_column_elem_size<MixedParticle>(3) != 8usize) { die("col 3 size != 8") };
    if(soa_column_elem_size<MixedParticle>(4) != 1usize) { die("col 4 size != 1") };
    if(soa_column_elem_size<MixedParticle>(5) != 1usize) { die("col 5 size != 1") };
    if(soa_column_elem_align<MixedParticle>(2) != 8usize) { die("col 2 align != 8") };
    if(soa_column_name<MixedParticle>(2) != "energy") { die("col 2 name != energy") };
    match(soa_column_index<MixedParticle>("tag")) {
        Some(ix) => if(ix != 4usize) { die("tag index != 4") };,
        None => die("tag index missing")
    };
    if(soa_column_stride<MixedParticle>(10) != 64usize) { die("mixed stride(10) != 64") };
    if(soa_gpu_padded_cap(50) != 64usize) { die("gpu_padded_cap(50) != 64") };
    // 64 * (f32:4->256B, f32:4->256B, f64:8->512B, i64:8->512B, u8:1->256B, Bool:1->256B) = 2048B
    if(soa_gpu_slab_bytes<MixedParticle>(50) != 2048usize) { die("gpu slab bytes mismatch") };

    // Lifecycle starting with small capacity = 4, growing past 4 -> 8 -> 16 -> 32 -> 64
    let mut soa: SoaVec<MixedParticle> = SoaVec::with_capacity(4);
    if(not(soa.is_empty()) or { soa.capacity() != 4usize }) { die("initial cap/empty mismatch") };

    let mut i = 0usize;
    while({ i < 50usize }) {
        let p = MixedParticle {
            x: (i as f32) * 1.25f32,
            y: -((i as f32) * 0.5f32),
            energy: (i as f64) * 3.1415926535,
            id: 1000i64 + (i as i64) * 7i64,
            tag: ((i * 13usize) % 251usize) as u8,
            active: (i % 3usize) != 0usize
        };
        soa.push(p);
        i = i + 1usize
    };
    if(soa.len() != 50usize or { soa.capacity() < 50usize }) { die("post-growth len/cap mismatch") };

    // Verify every single element survived multiple geometric reallocs!
    let mut j = 0usize;
    while({ j < 50usize }) {
        let want = MixedParticle {
            x: (j as f32) * 1.25f32,
            y: -((j as f32) * 0.5f32),
            energy: (j as f64) * 3.1415926535,
            id: 1000i64 + (j as i64) * 7i64,
            tag: ((j * 13usize) % 251usize) as u8,
            active: (j % 3usize) != 0usize
        };
        match(soa.get(j)) {
            Some(got) => if(not(eq_particle(got, want))) { die("row mismatch after growth") };,
            None => die("unexpected None from get")
        };
        j = j + 1usize
    };
    if(soa.get(50usize).is_some()) { die("OOB get must return None") };

    // Test set + try_set + unchecked access
    let updated = MixedParticle { x: 99.5f32, y: -88.25f32, energy: 42.5, id: -777i64, tag: 200u8, active: false };
    soa.set(17usize, updated);
    if(not(eq_particle(soa.index(17usize), updated))) { die("set/index mismatch") };
    if(soa.try_set(999usize, updated)) { die("OOB try_set must return false") };
    let unchk = unsafe { soa.get_unchecked(17usize) };
    if(not(eq_particle(unchk, updated))) { die("get_unchecked mismatch") };

    // Test pop (LIFO)
    let last_expected = soa.index(49usize);
    match(soa.pop()) {
        Some(p) => if(not(eq_particle(p, last_expected))) { die("pop value mismatch") };,
        None => die("pop returned None")
    };
    if(soa.len() != 49usize) { die("len after pop != 49") };

    // Test swap_remove(10): returns row 10, moves row 48 into slot 10 across ALL 6 columns!
    let r10 = soa.index(10usize);
    let r48 = soa.index(48usize);
    match(soa.swap_remove(10usize)) {
        Some(removed) => if(not(eq_particle(removed, r10))) { die("swap_remove returned wrong row") };,
        None => die("swap_remove returned None")
    };
    if(soa.len() != 48usize) { die("len after swap_remove != 48") };
    if(not(eq_particle(soa.index(10usize), r48))) { die("swap_remove failed to move last row into slot 10") };
    if(soa.swap_remove(48usize).is_some()) { die("OOB swap_remove must return None") };

    // Test AoS <-> SoA round-trip
    let aos: Vec<MixedParticle> = soa.to_aos();
    if(aos.len() != 48usize) { die("to_aos len mismatch") };
    let mut rt: SoaVec<MixedParticle> = SoaVec::from_vec(&aos);
    if(rt.len() != 48usize) { die("from_vec len mismatch") };
    let mut k = 0usize;
    while({ k < 48usize }) {
        if(not(eq_particle(soa.index(k), rt.index(k)))) { die("AoS round-trip mismatch") };
        k = k + 1usize
    };

    // Test for_each_soa & for_each_mut
    let mut id_sum = 0i64;
    for_each_soa(&rt) { _idx, item => id_sum = id_sum + item.id };
    rt.for_each_mut() { _idx, item => item.id = item.id + 1i64 };
    let mut id_sum2 = 0i64;
    for_each_soa(&rt) { _idx, item => id_sum2 = id_sum2 + item.id };
    if(id_sum2 != id_sum + 48i64) { die("for_each_mut sum mismatch") };

    // Direct column slice & typed handle check
    let tags: SoaCol<u8> = rt.col(4usize);
    if(tags.len() != 48usize or { tags.index(17usize) != 200u8 }) { die("SoaCol<u8> mismatch") };
    let mut active_col: SoaColMut<Bool> = rt.col_mut(5usize);
    active_col.set(17usize, true);
    if(not(rt.index(17usize).active)) { die("SoaColMut<Bool> set mismatch") };

    // Clear + explicit free
    rt.clear();
    if(not(rt.is_empty())) { die("clear failed") };
    rt.free();
    soa.free();

    println("T1_OK")
}
EOF

if nice -n 19 ionice -c 3 "$G" native "$work/t1_lifecycle.glorious" -o "$work/t1_lifecycle" >"$work/t1.log" 2>&1; then
    out=$("$work/t1_lifecycle" 2>&1) || true
    if [ "$out" = "T1_OK" ]; then
        ok "t1_soavec_lifecycle_mixed_types_roundtrip"
    else
        bad "t1_soavec_lifecycle_mixed_types_roundtrip" "expected T1_OK, got [$out]"
    fi
else
    bad "t1_soavec_lifecycle_mixed_types_roundtrip" "compile failed: $(cat "$work/t1.log")"
fi

# Verify zero runtime reflection calls in SSA
nice -n 19 ionice -c 3 "$G" ssa "$work/t1_lifecycle.glorious" > "$work/t1_lifecycle.ssa"
check_lacks "t1_zero_runtime_reflection_Reflect" "$work/t1_lifecycle.ssa" "Reflect"
check_lacks "t1_zero_runtime_reflection_for_fields" "$work/t1_lifecycle.ssa" "for_fields"

# =========================================================================
# TEST 2: 64-byte alignment + CPU AVX2 std::simd F32x8/F32x4 + objdump -d
# =========================================================================
echo "--- Test 2: 64-byte alignment + AVX2 F32x8/F32x4 physics + objdump ---"
cat > "$work/t2_avx2_physics.glorious" <<'EOF'
use std::intrinsics::*;
use std::host::{Console, Process, println, eprintln, exit};
use std::simd::{F32x4, F32x8};
use std::soa::{SOA_CPU_ALIGN, SoaVec, SoaCol, soa_is_aligned, map_col_f32x8};

struct PhysParticle {
    px: f32,
    py: f32,
    pz: f32,
    vx: f32,
    vy: f32,
    vz: f32
}

fn die(msg: &str) / {Console} {
    eprintln(msg);
    abort(msg)
}

fn close32(a: f32, b: f32, eps: f32) -> Bool {
    let d = a - b;
    let ad = if(d < 0.0f32) { 0.0f32 - d } else { d };
    ad <= eps
}

// Exported AVX2 kernel operating directly on contiguous SoA column pointers for objdump verification!
#[export_name = "soa_physics_step_avx2"]
extern "C" fn soa_physics_step_avx2(px: usize, vx: usize, n8: usize, dt: f32) {
    let vdt = F32x8::splat(dt);
    let mut i = 0usize;
    while({ i < n8 }) {
        let off = int_wrapping_mul(i, 32usize);
        let p = unsafe { F32x8::load_ptr(int_wrapping_add(px, off)) };
        let v = unsafe { F32x8::load_ptr(int_wrapping_add(vx, off)) };
        unsafe { F32x8::store_ptr(int_wrapping_add(px, off), v.fma(vdt, p)) };
        i = int_wrapping_add(i, 1usize)
    }
}

fn main() / {Console} {
    let n = 100usize; // 12 * 8 + 4 tail -> tests both AVX2 8-wide loop & non-multiple-of-8 tail!
    let mut ps: SoaVec<PhysParticle> = SoaVec::with_capacity(n);
    let mut i = 0usize;
    while({ i < n }) {
        let fi = i as f32;
        ps.push(PhysParticle {
            px: fi * 1.0f32,
            py: fi * 2.0f32,
            pz: fi * 3.0f32,
            vx: 0.5f32 + fi * 0.1f32,
            vy: -1.0f32 + fi * 0.2f32,
            vz: 2.0f32 - fi * 0.05f32
        });
        i = i + 1usize
    };

    // Verify 64-byte alignment of EVERY column pointer & SoaCol handle!
    let mut c = 0usize;
    while({ c < 6usize }) {
        let addr = ps.col_addr(c);
        if(addr == 0usize or { not(soa_is_aligned(addr, SOA_CPU_ALIGN)) }) {
            die("column pointer is NOT 64-byte aligned!")
        };
        let col_view: SoaCol<f32> = ps.col(c);
        if(not(col_view.is_aligned(64usize))) {
            die("SoaCol::is_aligned(64) returned false!")
        };
        let sl: &[f32] = ps.col_slice(c);
        if(sl.len() != n) { die("col_slice len mismatch") };
        c = c + 1usize
    };

    let dt = 0.25f32;
    // Column 0 (px): integrated via SoaVec::axpy_col_f32x8 (8-wide AVX2 FMA + tail)
    ps.axpy_col_f32x8(0usize, 3usize, dt);

    // Column 1 (py): integrated via explicit col_load_f32x8 / col_store_f32x8 + F32x4 tail
    let vdt8 = F32x8::splat(dt);
    let mut k = 0usize;
    while({ k + 8usize <= n }) {
        let py8 = ps.col_load_f32x8(1usize, k);
        let vy8 = ps.col_load_f32x8(4usize, k);
        ps.col_store_f32x8(1usize, k, vy8.fma(vdt8, py8));
        k = k + 8usize
    };
    let vdt4 = F32x4::splat(dt);
    let py4 = ps.col_load_f32x4(1usize, 96usize);
    let vy4 = ps.col_load_f32x4(4usize, 96usize);
    ps.col_store_f32x4(1usize, 96usize, vy4.fma(vdt4, py4));

    // Column 2 (pz): call exported AVX2 kernel on first 96 elements + F32x4 on tail
    soa_physics_step_avx2(ps.col_addr(2usize), ps.col_addr(5usize), 12usize, dt);
    let pz4 = ps.col_load_f32x4(2usize, 96usize);
    let vz4 = ps.col_load_f32x4(5usize, 96usize);
    ps.col_store_f32x4(2usize, 96usize, vz4.fma(vdt4, pz4));

    // Damp column 3 (vx) by 0.5x via map_col_f32x8
    map_col_f32x8(&mut ps, 3usize, { v => v * F32x8::splat(0.5f32) });

    // Verify exact numerical results across all 100 particles!
    let mut idx = 0usize;
    while({ idx < n }) {
        let fi = idx as f32;
        let orig_vx = 0.5f32 + fi * 0.1f32;
        let orig_vy = -1.0f32 + fi * 0.2f32;
        let orig_vz = 2.0f32 - fi * 0.05f32;
        let want_px = fi * 1.0f32 + orig_vx * dt;
        let want_py = fi * 2.0f32 + orig_vy * dt;
        let want_pz = fi * 3.0f32 + orig_vz * dt;
        let want_vx = orig_vx * 0.5f32;
        let got = ps.index(idx);
        if(not(close32(got.px, want_px, 1.0e-5f32))
             or { not(close32(got.py, want_py, 1.0e-5f32)) }
             or { not(close32(got.pz, want_pz, 1.0e-5f32)) }
             or { not(close32(got.vx, want_vx, 1.0e-5f32)) }) {
            die("AVX2 physics numerical mismatch!")
        };
        idx = idx + 1usize
    };

    println("T2_AVX2_OK")
}
EOF

if nice -n 19 ionice -c 3 env GLORIOUS_OPT=3 GLORIOUS_CPU=x86-64-v3 "$G" native "$work/t2_avx2_physics.glorious" -o "$work/t2_avx2_physics" >"$work/t2.log" 2>&1; then
    out=$("$work/t2_avx2_physics" 2>&1) || true
    if [ "$out" = "T2_AVX2_OK" ]; then
        ok "t2_64b_align_and_avx2_physics_exact"
    else
        bad "t2_64b_align_and_avx2_physics_exact" "expected T2_AVX2_OK, got [$out]"
    fi
    if command -v objdump >/dev/null 2>&1; then
        objdump -d --disassemble=soa_physics_step_avx2 "$work/t2_avx2_physics" > "$work/t2_dis.s"
        check_has_re "t2_objdump_avx2_ymm_vector_fma" "$work/t2_dis.s" "(vfmadd[0-9]+ps|vaddps|vmulps).*%ymm"
        check_lacks "t2_objdump_zero_gather_vgatherdps" "$work/t2_dis.s" "vgather"
    fi
else
    bad "t2_64b_align_and_avx2_physics_exact" "compile failed: $(cat "$work/t2.log")"
fi

# =========================================================================
# TEST 3: GpuSoa<Particle> with CPU-simulated VRAM backend (ZERO GPU calls!)
# =========================================================================
echo "--- Test 3: GpuSoa<T> CPU-simulated VRAM (256B align, warp-32 pad, per-col DMA) ---"
cat > "$work/t3_gpu_sim_vram.glorious" <<'EOF'
use std::intrinsics::*;
use std::host::{Console, Process, println, eprintln, exit};
use std::soa::{
    SOA_GPU_ALIGN, SOA_GPU_WARP,
    SoaVec, SoaColMut, GpuSoa, gpu_soa_free,
    SimVramStats, with_cpu_sim_vram,
    soa_is_aligned
};

struct Particle {
    px: f32,
    py: f32,
    vx: f32,
    vy: f32,
    id: u32
}

fn die(msg: &str) / {Console} {
    eprintln(msg);
    abort(msg)
}

fn close32(a: f32, b: f32) -> Bool {
    let d = a - b;
    let ad = if(d < 0.0f32) { 0.0f32 - d } else { d };
    ad <= 1.0e-6f32
}

fn main() / {Console} {
    let n = 50usize; // non-multiple of 32 -> must warp-pad to 64!
    let mut cpu: SoaVec<Particle> = SoaVec::with_capacity(n);
    let mut i = 0usize;
    while({ i < n }) {
        let fi = i as f32;
        cpu.push(Particle {
            px: fi * 1.5f32,
            py: fi * -2.0f32,
            vx: 10.0f32 + fi,
            vy: -5.0f32 - fi,
            id: (i as u32) + 100u32
        });
        i = i + 1usize
    };

    let mut roundtrip: SoaVec<Particle> = SoaVec::with_capacity(n);
    let mut col0_dst: SoaVec<Particle> = SoaVec::with_capacity(n);
    let mut range_dst: SoaVec<Particle> = SoaVec::with_capacity(n);
    let mut s0 = 0usize;
    while({ s0 < n }) {
        let sent = Particle { px: 12345.0f32, py: 12345.0f32, vx: 12345.0f32, vy: 12345.0f32, id: 99999u32 };
        col0_dst.push(sent);
        range_dst.push(sent);
        s0 = s0 + 1usize
    };

    let mut stats = SimVramStats::new();
    let mut err: &'static str = "";
    unsafe {
        with_cpu_sim_vram(&mut stats) {
            // 1. Allocate linear GpuSoa<Particle> for 50 items -> warp-padded capacity 64, 256B aligned!
            let gpu: GpuSoa<Particle> = GpuSoa::alloc(n);
            if(gpu.capacity() != 64usize or { (gpu.capacity() % SOA_GPU_WARP) != 0usize }) {
                err = "GpuSoa capacity was not warp-32 padded to 64!"
            };
            if(not(soa_is_aligned(gpu.device_ptr() as usize, SOA_GPU_ALIGN))) {
                err = "GpuSoa base device_ptr is not 256-byte aligned!"
            };
            let mut c = 0usize;
            while({ c < 5usize }) {
                let off = gpu.col_offset(c);
                let ptr = gpu.col_device_ptr(c);
                if(not(soa_is_aligned(off, SOA_GPU_ALIGN)) or { not(soa_is_aligned(ptr as usize, SOA_GPU_ALIGN)) }) {
                    err = "GpuSoa column pointer/offset is not 256-byte aligned!"
                };
                c = c + 1usize
            };

            // 2. Zero-transpose full upload_all + download_all round-trip
            let gpu = gpu.upload_all(&cpu).download_all(&mut roundtrip);
            if(gpu.len() != n) { err = "gpu.len() != n after upload_all" };

            // 3. Per-column upload_col(0): modify BOTH col 0 (px) and col 1 (py) on CPU,
            //    upload ONLY col 0 -> verify VRAM via with_mut_view has new col 0 & OLD untouched col 1,
            //    simulate device kernel mutating col 0 (px += 1.0) & col 2 (vx = -1.0),
            //    then download_col(0) into sentinel-filled col0_dst & sub-range download_col_range(2, 10, 8)!
            let mut k = 0usize;
            while({ k < n }) {
                cpu.col_set(0usize, k, 700.0f32 + (k as f32));
                cpu.col_set(1usize, k, 9999.0f32); // MUST NOT be uploaded!
                k = k + 1usize
            };
            let gpu = gpu
                .upload_col(0usize, &cpu)
                .with_mut_view({ view =>
                    let vram_px = ptr_mut_at<f32>(view.col_ptr(0u32) as usize);
                    let vram_py = ptr_mut_at<f32>(view.col_ptr(1u32) as usize);
                    let vram_vx = ptr_mut_at<f32>(view.col_ptr(2u32) as usize);
                    let mut m = 0usize;
                    while({ m < n }) {
                        let got_px = *ptr_ref(ptr_elem(vram_px, m));
                        let got_py = *ptr_ref(ptr_elem(vram_py, m));
                        let want_px = 700.0f32 + (m as f32);
                        let want_old_py = (m as f32) * -2.0f32;
                        if(got_px != want_px) { err = "upload_col(0) failed to update col 0 in VRAM" };
                        if(got_py != want_old_py) { err = "upload_col(0) unexpectedly modified col 1 in VRAM!" };
                        *ptr_mut_ref(ptr_elem(vram_px, m)) = got_px + 1.0f32;
                        *ptr_mut_ref(ptr_elem(vram_vx, m)) = -1.0f32;
                        m = m + 1usize
                    }
                })
                .download_col(0usize, &mut col0_dst)
                .download_col_range(2usize, &mut range_dst, 10usize, 8usize);

            // 4. Linear teardown: consume GpuSoa<Particle> via gpu_soa_free on every path!
            gpu_soa_free(gpu)
        }
    };
    if(not(err.is_empty())) { die(err) };

    // Verify full round-trip values (against original pre-mutation values)
    if(roundtrip.len() != n) { die("roundtrip.len() != n after download_all") };
    let mut r = 0usize;
    while({ r < n }) {
        let fi = r as f32;
        let b = roundtrip.index(r);
        if(not(close32(b.px, fi * 1.5f32)) or { not(close32(b.py, fi * -2.0f32)) }
             or { not(close32(b.vx, 10.0f32 + fi)) } or { not(close32(b.vy, -5.0f32 - fi)) }
             or { b.id != (r as u32) + 100u32 }) {
            die("upload_all/download_all round-trip mismatch!")
        };
        r = r + 1usize
    };

    // Verify download_col(0): ONLY col 0 updated, ALL other columns kept sentinel 12345.0 / 99999!
    let mut t = 0usize;
    while({ t < n }) {
        let p = col0_dst.index(t);
        if(not(close32(p.px, 701.0f32 + (t as f32)))) { die("download_col(0) px mismatch") };
        if(not(close32(p.py, 12345.0f32)) or { not(close32(p.vx, 12345.0f32)) }
             or { not(close32(p.vy, 12345.0f32)) } or { p.id != 99999u32 }) {
            die("download_col(0) unexpectedly overwrote untouched columns!")
        };
        t = t + 1usize
    };

    // Verify download_col_range(2, start=10, count=8): ONLY [10..18) of col 2 updated!
    let mut u = 0usize;
    while({ u < n }) {
        let p = range_dst.index(u);
        let want_vx = if(u >= 10usize and { u < 18usize }) { -1.0f32 } else { 12345.0f32 };
        if(not(close32(p.vx, want_vx)) or { not(close32(p.px, 12345.0f32)) } or { p.id != 99999u32 }) {
            die("download_col_range mismatch")
        };
        u = u + 1usize
    };

    // Verify exact DMA accounting and ZERO VRAM leaks!
    // Expected HtoD: upload_all (5 cols * 200B = 1000B) + upload_col(0) (1 col * 200B) = 6 transfers, 1200B
    // Expected DtoH: download_all (5 cols * 200B = 1000B) + download_col(0) (200B) + download_col_range (32B) = 7 transfers, 1232B
    if(not(stats.all_aligned_256)) { die("SimVram reported non-256B allocation") };
    if(stats.alloc_count != 1usize or { stats.free_count != 1usize } or { stats.live_allocs != 0usize }) {
        die("VRAM alloc/free leak accounting mismatch")
    };
    if(stats.htod_count != 6usize or { stats.htod_bytes != 1200usize }) {
        die("HtoD transfer count/bytes mismatch")
    };
    if(stats.dtoh_count != 7usize or { stats.dtoh_bytes != 1232usize }) {
        die("DtoH transfer count/bytes mismatch")
    };
    if(stats.last_htod_bytes != 200usize or { stats.last_dtoh_bytes != 32usize }) {
        die("last per-col/range DMA byte count mismatch")
    };

    println("T3_GPU_SIM_OK")
}
EOF

if nice -n 19 ionice -c 3 "$G" native "$work/t3_gpu_sim_vram.glorious" -o "$work/t3_gpu_sim_vram" >"$work/t3.log" 2>&1; then
    out=$("$work/t3_gpu_sim_vram" 2>&1) || true
    if [ "$out" = "T3_GPU_SIM_OK" ]; then
        ok "t3_gpusoa_sim_vram_256b_warp32_per_col_dma"
    else
        bad "t3_gpusoa_sim_vram_256b_warp32_per_col_dma" "expected T3_GPU_SIM_OK, got [$out]"
    fi
else
    bad "t3_gpusoa_sim_vram_256b_warp32_per_col_dma" "compile failed: $(cat "$work/t3.log")"
fi

# =========================================================================
# TEST 4: Compile-time negative tests for linear GpuSoa<T> (`Use<[1, 1]>`)
# =========================================================================
echo "--- Test 4: Static compile-time rejection of leaked / double-freed GpuSoa<T> ---"
cat > "$work/t4_neg_leak.glorious" <<'EOF'
use std::soa::{GpuSoa, GpuMemoryBackend};

struct Particle { x: f32, y: f32 }

fn leak_vram() / {GpuMemoryBackend} {
    let _leaked: GpuSoa<Particle> = GpuSoa::alloc(64);
    ()
}
EOF

if nice -n 19 ionice -c 3 "$G" check --lib --library "$L" "$work/t4_neg_leak.glorious" >"$work/t4_leak.err" 2>&1; then
    bad "t4_static_reject_leaked_gpusoa" "compiler accepted leaked linear GpuSoa<T>!"
else
    ok "t4_static_reject_leaked_gpusoa ($(head -n 1 "$work/t4_leak.err"))"
fi

cat > "$work/t4_neg_double_free.glorious" <<'EOF'
use std::soa::{GpuSoa, GpuMemoryBackend, gpu_soa_free};

struct Particle { x: f32, y: f32 }

fn double_free_vram() / {GpuMemoryBackend} {
    let g: GpuSoa<Particle> = GpuSoa::alloc(64);
    gpu_soa_free(g);
    gpu_soa_free(g)
}
EOF

if nice -n 19 ionice -c 3 "$G" check --lib --library "$L" "$work/t4_neg_double_free.glorious" >"$work/t4_dfree.err" 2>&1; then
    bad "t4_static_reject_double_free_gpusoa" "compiler accepted double-freed linear GpuSoa<T>!"
else
    ok "t4_static_reject_double_free_gpusoa ($(head -n 1 "$work/t4_dfree.err"))"
fi

# =========================================================================
# TEST 5: Real #[gpu_kernel] PTX / SPIR-V / WGSL compilation (CPU-ONLY!)
# =========================================================================
echo "--- Test 5: Real #[gpu_kernel] with GpuSoaView & GpuSoaMutView (PTX + SPIR-V + WGSL) ---"
cat > "$work/t5_gpu_kernels.glorious" <<'EOF'
use std::gpu::{global_id_x, gpu_f32_fma, gpu_f32_add, gpu_f32_mul};
use std::simd::{F32x4};
use std::soa::{GpuSoaView, GpuSoaMutView};

pub struct Particle {
    pub px: f32,
    pub py: f32,
    pub vx: f32,
    pub vy: f32
}
impl Use<[0, *]> for Particle {}

// 5a. Coalesced unit-stride scalar physics kernel taking GpuSoaMutView<Particle> by value
#[gpu_kernel]
pub fn soa_particle_integrate(view: GpuSoaMutView<Particle>, dt: f32) {
    let tid = global_id_x();
    if(tid < view.len()) {
        let px: f32 = view.get_col(0u32, tid);
        let py: f32 = view.get_col(1u32, tid);
        let vx: f32 = view.get_col(2u32, tid);
        let vy: f32 = view.get_col(3u32, tid);
        view.set_col(0u32, tid, gpu_f32_fma(vx, dt, px));
        view.set_col(1u32, tid, gpu_f32_fma(vy, dt, py))
    };
}

// 5b. Coalesced 128-bit SIMD v4.f32 physics kernel taking GpuSoaMutView<Particle> by value
#[gpu_kernel]
pub fn soa_particle_integrate_v4(view: GpuSoaMutView<Particle>, dt: f32) {
    let tid = global_id_x();
    let n4 = view.len() / 4u32;
    if(tid < n4) {
        let px = view.load_col_f32x4(0u32, tid);
        let vx = view.load_col_f32x4(2u32, tid);
        let vdt = F32x4::splat(dt);
        view.store_col_f32x4(0u32, tid, vx.fma(vdt, px))
    };
}

// 5c. Read-only GpuSoaView<Particle> -> mutable output view kinetic-energy kernel
#[gpu_kernel]
pub fn soa_particle_speed_sq(src: GpuSoaView<Particle>, dst: GpuSoaMutView<Particle>) {
    let tid = global_id_x();
    if(tid < src.len()) {
        let vx: f32 = src.get_col(2u32, tid);
        let vy: f32 = src.get_col(3u32, tid);
        let v2 = gpu_f32_add(gpu_f32_mul(vx, vx), gpu_f32_mul(vy, vy));
        dst.set_col(0u32, tid, v2)
    };
}
EOF

# 5.1 PTX (sm_86)
if nice -n 19 ionice -c 3 "$G" ptx "$work/t5_gpu_kernels.glorious" --library "$L" --sm sm_86 -o "$work/t5_gpu_kernels.ptx" >"$work/t5_ptx.log" 2>&1; then
    ok "t5_ptx_compile"
    check_lacks "t5_ptx_zero_local_spill" "$work/t5_gpu_kernels.ptx" ".local"
    check_lacks "t5_ptx_zero_fp64_widening" "$work/t5_gpu_kernels.ptx" "cvt.f64"
    check_has "t5_ptx_entry_integrate" "$work/t5_gpu_kernels.ptx" ".visible .entry soa_particle_integrate"
    check_has "t5_ptx_entry_integrate_v4" "$work/t5_gpu_kernels.ptx" ".visible .entry soa_particle_integrate_v4"
    check_has "t5_ptx_entry_speed_sq" "$work/t5_gpu_kernels.ptx" ".visible .entry soa_particle_speed_sq"
    check_has "t5_ptx_coalesced_ld_f32" "$work/t5_gpu_kernels.ptx" "ld.global.f32"
    check_has "t5_ptx_coalesced_st_f32" "$work/t5_gpu_kernels.ptx" "st.global.f32"
    check_has "t5_ptx_coalesced_ld_v4_f32" "$work/t5_gpu_kernels.ptx" "ld.global.v4.f32"
    check_has "t5_ptx_coalesced_st_v4_f32" "$work/t5_gpu_kernels.ptx" "st.global.v4.f32"
    check_has_re "t5_ptx_fma_f32" "$work/t5_gpu_kernels.ptx" "fma\.rn(\.ftz)?\.f32"
else
    bad "t5_ptx_compile" "PTX emit failed: $(cat "$work/t5_ptx.log")"
fi

# 5.2 SPIR-V 1.5 (+ spirv-val if installed)
if nice -n 19 ionice -c 3 "$G" spirv "$work/t5_gpu_kernels.glorious" --library "$L" -o "$work/t5_gpu_kernels.spv" >"$work/t5_spv.log" 2>&1; then
    ok "t5_spirv_compile"
    if command -v spirv-val >/dev/null 2>&1; then
        if spirv-val --target-env vulkan1.2 "$work/t5_gpu_kernels.spv" >"$work/t5_spv_val.log" 2>&1; then
            ok "t5_spirv_val_vulkan1_2"
        else
            bad "t5_spirv_val_vulkan1_2" "$(cat "$work/t5_spv_val.log")"
        fi
    fi
else
    bad "t5_spirv_compile" "SPIR-V emit failed: $(cat "$work/t5_spv.log")"
fi

# 5.3 WebGPU WGSL
if nice -n 19 ionice -c 3 "$G" wgsl "$work/t5_gpu_kernels.glorious" --library "$L" -o "$work/t5_gpu_kernels.wgsl" >"$work/t5_wgsl.log" 2>&1; then
    ok "t5_wgsl_compile"
    check_has "t5_wgsl_compute_attr" "$work/t5_gpu_kernels.wgsl" "@compute"
    check_has "t5_wgsl_fn_integrate" "$work/t5_gpu_kernels.wgsl" "fn soa_particle_integrate"
    check_has "t5_wgsl_fn_integrate_v4" "$work/t5_gpu_kernels.wgsl" "fn soa_particle_integrate_v4"
    check_has "t5_wgsl_fn_speed_sq" "$work/t5_gpu_kernels.wgsl" "fn soa_particle_speed_sq"
    check_has "t5_wgsl_fma" "$work/t5_gpu_kernels.wgsl" "fma("
else
    bad "t5_wgsl_compile" "WGSL emit failed: $(cat "$work/t5_wgsl.log")"
fi

# =========================================================================
# TEST 6: Full compiler check (`compiler/glorious2.glorious`)
# =========================================================================
echo "--- Test 6: Compiler check on compiler/glorious2.glorious ---"
if [ -x "$BASE_G" ]; then
    if nice -n 19 ionice -c 3 "$BASE_G" check --library "$L" "$root/compiler/glorious2.glorious" >"$work/t6_base.log" 2>&1; then
        ok "t6_glorious2_base_check_compiler"
    else
        bad "t6_glorious2_base_check_compiler" "$(cat "$work/t6_base.log")"
    fi
fi
if nice -n 19 ionice -c 3 "$G" check --library "$L" "$root/compiler/glorious2.glorious" >"$work/t6_s2.log" 2>&1; then
    ok "t6_stage2_check_compiler"
else
    bad "t6_stage2_check_compiler" "$(cat "$work/t6_s2.log")"
fi

echo "=== std::soa suite summary: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
