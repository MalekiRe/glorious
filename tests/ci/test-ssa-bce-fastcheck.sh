#!/usr/bin/env bash
# End-to-end CI verification suite for:
#   1. Multi-Check SSA Bounds-Check Elimination & Dominating Guard Propagation
#      (CPU LLVM IR + native runtime OOB soundness + GPU PTX/WGSL/SPIR-V)
#   2. Fast Persistent `prelude` + `std` Front-End Interface Caching & Invalidation
set -euo pipefail

ulimit -c 0 2>/dev/null || true
export SKIP_GPU=1
unset GLORIOUS_CACHE_DIR GLORIOUS_NO_CACHE || true

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"

if [ -n "${GLORIOUS:-}" ] && [ -x "$GLORIOUS" ]; then
    g2="$GLORIOUS"
elif [ -n "${GLORIOUS2:-}" ] && [ -x "$GLORIOUS2" ]; then
    g2="$GLORIOUS2"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    g2="$root/build/bootstrap/glorious2"
elif command -v glorious2 >/dev/null 2>&1; then
    g2=$(command -v glorious2)
else
    echo "FAIL: glorious2 compiler not found" >&2
    exit 1
fi

lib="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_LIBRARY="$lib"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glo-bce-fastcheck.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    rt="$GLORIOUS_RT"
elif [ -f "$root/compiler/runtime/libglorious_rt.a" ]; then
    rt="$root/compiler/runtime/libglorious_rt.a"
else
    rt="$tmp/libglorious_rt.a"
    nice -n 19 ionice -c 3 sh "$root/compiler/runtime/build.sh" "$rt" > "$tmp/rt.log" 2>&1 || {
        echo "FAIL: could not build runtime archive:" >&2
        cat "$tmp/rt.log" >&2
        exit 1
    }
fi
export GLORIOUS_RT="$rt"

pass=0
fail=0
ok() { pass=$((pass + 1)); printf '  PASS  %s\n' "$1"; }
bad() { fail=$((fail + 1)); printf '  FAIL  %s\n' "$1" >&2; }

now_ms() {
    python3 -c 'import time; print(int(time.monotonic() * 1000))'
}

echo "=== test-ssa-bce-fastcheck ($g2) ==="

# ==============================================================================
# Part 1: Multi-Check SSA BCE & Dominating Guard Propagation (CPU LLVM IR)
# ==============================================================================
echo "=== [1/3] CPU SSA BCE (guarded, assert, min, unguarded + OOB soundness) ==="

cat > "$tmp/vec_bce.glorious" << 'EOF'
#[inline(never)]
pub fn vec_add_guarded(a: &[f64], b: &[f64], out: &mut [f64]) {
    let n = a.len();
    if(b.len() < n or { out.len() < n }) { abort("len mismatch") } else { () };
    for(0..n) { i =>
        out[i] = a[i] + b[i]
    }
}

#[inline(never)]
pub fn vec_add_assert(a: &[f64], b: &[f64], out: &mut [f64]) {
    let n = a.len();
    assert(b.len() >= n);
    assert(out.len() >= n);
    for(0..n) { i =>
        out[i] = a[i] + b[i]
    }
}

#[inline(never)]
pub fn vec_add_min(a: &[f64], b: &[f64], out: &mut [f64]) {
    let n0 = if(a.len() < b.len()) { a.len() } else { b.len() };
    let n = if(n0 < out.len()) { n0 } else { out.len() };
    for(0..n) { i =>
        out[i] = a[i] + b[i]
    }
}

#[inline(never)]
pub fn vec_add_unguarded(a: &[f64], b: &[f64], out: &mut [f64]) {
    for(0..a.len()) { i =>
        out[i] = a[i] + b[i]
    }
}

pub fn main() {
    let a = Vec::from_array([1.0, 2.0, 3.0, 4.0]);
    let b = Vec::from_array([10.0, 20.0, 30.0, 40.0]);
    let mut c = Vec::from_array([0.0, 0.0, 0.0, 0.0]);
    vec_add_guarded(a.as_slice(), b.as_slice(), c.as_mut_slice());
    let s1 = c[0] + c[1] + c[2] + c[3];
    vec_add_assert(a.as_slice(), b.as_slice(), c.as_mut_slice());
    let s2 = c[0] + c[1] + c[2] + c[3];
    vec_add_min(a.as_slice(), b.as_slice(), c.as_mut_slice());
    let s3 = c[0] + c[1] + c[2] + c[3];
    vec_add_unguarded(a.as_slice(), b.as_slice(), c.as_mut_slice());
    let s4 = c[0] + c[1] + c[2] + c[3];
    let tot = (s1 + s2 + s3 + s4) as i64;
    println("sum=" + to_string(&tot).as_str())
}
EOF

nice -n 19 ionice -c 3 "$g2" ir "$tmp/vec_bce.glorious" -o "$tmp/vec_bce.bc" --library "$lib"
if opt -passes=verify -disable-output "$tmp/vec_bce.bc"; then
    ok "1a_opt_verify_vec_bce_bc"
else
    bad "1a_opt_verify_vec_bce_bc"
fi

llvm-dis "$tmp/vec_bce.bc" -o "$tmp/vec_bce.ll"

# Inspect all 4 noinline vec_add functions in raw pre-LLVM-O3 IR:
# 3 guarded/assert/min functions must have ZERO `glo3_panic_oob`,
# and the 1 unguarded function must hoist multi-slice checks (`and i1` + `llvm.expect.i1`) into a zero-OOB fast loop!
python3 - "$tmp/vec_bce.ll" << 'PY' > "$tmp/ir_check.out"
import re, sys

text = open(sys.argv[1]).read()
noinline_fadd = []
for m in re.finditer(r'; Function Attrs:[^\n]*noinline[^\n]*\n(define [^{]+\{.*?\n\})', text, re.S):
    body = m.group(1)
    if "fadd double" in body:
        noinline_fadd.append(body)

zero_oob = []
hoisted_fast = []
for body in noinline_fadd:
    oob_cnt = body.count("glo3_panic_oob")
    if oob_cnt == 0:
        zero_oob.append(body)
    else:
        has_and = "and i1" in body
        has_expect = "llvm.expect.i1" in body
        blocks = re.split(r'\n(?=[0-9A-Za-z_.]+:)', body)
        fast_blocks = [b for b in blocks if "fadd double" in b and "glo3_panic_oob" not in b and "icmp uge" not in b]
        if has_and and has_expect and len(fast_blocks) >= 1:
            hoisted_fast.append(body)

print(f"total={len(noinline_fadd)}:zero_oob={len(zero_oob)}:hoisted_fast={len(hoisted_fast)}")
PY

ir_summary=$(cat "$tmp/ir_check.out")
if [ "$ir_summary" = "total=4:zero_oob=3:hoisted_fast=1" ]; then
    ok "1b_guarded_assert_min_zero_oob_and_unguarded_multi_check_hoisted ($ir_summary)"
else
    bad "1b_guarded_assert_min_zero_oob_and_unguarded_multi_check_hoisted (got: $ir_summary)"
fi

# Build & run valid native binary
nice -n 19 ionice -c 3 "$g2" native "$tmp/vec_bce.glorious" -o "$tmp/vec_bce_bin" --library "$lib" --cache-dir "$tmp/nat-cache"
out_ok=$(timeout 30s "$tmp/vec_bce_bin")
if [ "$out_ok" = "sum=440" ]; then
    ok "1f_vec_bce_native_valid_run ($out_ok)"
else
    bad "1f_vec_bce_native_valid_run (got: $out_ok)"
fi

# Verify 100% OOB soundness: unguarded loop MUST still trap with exact file:line:col when b or out is short!
cat > "$tmp/oob_short_b.glorious" << 'EOF'
#[inline(never)]
pub fn vec_add_unguarded(a: &[f64], b: &[f64], out: &mut [f64]) {
    for(0..a.len()) { i =>
        out[i] = a[i] + b[i]
    }
}

pub fn main() {
    let a = Vec::from_array([1.0, 2.0, 3.0, 4.0]);
    let b = Vec::from_array([10.0, 20.0]);
    let mut c = Vec::from_array([0.0, 0.0, 0.0, 0.0]);
    vec_add_unguarded(a.as_slice(), b.as_slice(), c.as_mut_slice());
    println(to_string(&c[0]))
}
EOF

nice -n 19 ionice -c 3 "$g2" native "$tmp/oob_short_b.glorious" -o "$tmp/oob_short_b" --library "$lib" --cache-dir "$tmp/nat-cache"
nice -n 19 ionice -c 3 "$g2" native -g "$tmp/oob_short_b.glorious" -o "$tmp/oob_short_b_dbg" --library "$lib" --cache-dir "$tmp/nat-cache"
set +e
oob_b_err=$(timeout 30s "$tmp/oob_short_b" 2>&1)
oob_b_rc=$?
oob_b_dbg=$(timeout 30s "$tmp/oob_short_b_dbg" 2>&1)
oob_b_dbg_rc=$?
set -e
if [ "$oob_b_rc" -ne 0 ] && [ "$oob_b_dbg_rc" -ne 0 ] && printf '%s' "$oob_b_err" | grep -q 'index out of bounds: the len is 2 but the index is 2' && printf '%s' "$oob_b_dbg" | grep -q 'oob_short_b\.glorious:'; then
    ok "1g_unguarded_oob_short_b_traps_exact_loc ($(printf '%s' "$oob_b_err" | head -n 1))"
else
    bad "1g_unguarded_oob_short_b_traps_exact_loc (rc=$oob_b_rc/$oob_b_dbg_rc, err=$oob_b_err, dbg=$oob_b_dbg)"
fi

cat > "$tmp/oob_short_out.glorious" << 'EOF'
#[inline(never)]
pub fn vec_add_unguarded(a: &[f64], b: &[f64], out: &mut [f64]) {
    for(0..a.len()) { i =>
        out[i] = a[i] + b[i]
    }
}

pub fn main() {
    let a = Vec::from_array([1.0, 2.0, 3.0, 4.0]);
    let b = Vec::from_array([10.0, 20.0, 30.0, 40.0]);
    let mut c = Vec::from_array([0.0, 0.0]);
    vec_add_unguarded(a.as_slice(), b.as_slice(), c.as_mut_slice());
    println(to_string(&c[0]))
}
EOF

nice -n 19 ionice -c 3 "$g2" native "$tmp/oob_short_out.glorious" -o "$tmp/oob_short_out" --library "$lib" --cache-dir "$tmp/nat-cache"
nice -n 19 ionice -c 3 "$g2" native -g "$tmp/oob_short_out.glorious" -o "$tmp/oob_short_out_dbg" --library "$lib" --cache-dir "$tmp/nat-cache"
set +e
oob_o_err=$(timeout 30s "$tmp/oob_short_out" 2>&1)
oob_o_rc=$?
oob_o_dbg=$(timeout 30s "$tmp/oob_short_out_dbg" 2>&1)
oob_o_dbg_rc=$?
set -e
if [ "$oob_o_rc" -ne 0 ] && [ "$oob_o_dbg_rc" -ne 0 ] && printf '%s' "$oob_o_err" | grep -q 'index out of bounds: the len is 2 but the index is 2' && printf '%s' "$oob_o_dbg" | grep -q 'oob_short_out\.glorious:'; then
    ok "1h_unguarded_oob_short_out_traps_exact_loc ($(printf '%s' "$oob_o_err" | head -n 1))"
else
    bad "1h_unguarded_oob_short_out_traps_exact_loc (rc=$oob_o_rc/$oob_o_dbg_rc, err=$oob_o_err, dbg=$oob_o_dbg)"
fi

# Verify guarded function still aborts cleanly when guard is violated!
cat > "$tmp/oob_guarded.glorious" << 'EOF'
#[inline(never)]
pub fn vec_add_guarded(a: &[f64], b: &[f64], out: &mut [f64]) {
    let n = a.len();
    if(b.len() < n or { out.len() < n }) { abort("len mismatch") } else { () };
    for(0..n) { i =>
        out[i] = a[i] + b[i]
    }
}

pub fn main() {
    let a = Vec::from_array([1.0, 2.0, 3.0]);
    let b = Vec::from_array([10.0]);
    let mut c = Vec::from_array([0.0, 0.0, 0.0]);
    vec_add_guarded(a.as_slice(), b.as_slice(), c.as_mut_slice())
}
EOF

nice -n 19 ionice -c 3 "$g2" native "$tmp/oob_guarded.glorious" -o "$tmp/oob_guarded" --library "$lib" --cache-dir "$tmp/nat-cache"
set +e
oob_g_err=$(timeout 30s "$tmp/oob_guarded" 2>&1)
oob_g_rc=$?
set -e
if [ "$oob_g_rc" -ne 0 ] && printf '%s' "$oob_g_err" | grep -q 'len mismatch'; then
    ok "1i_guarded_abort_fires_on_mismatch ($(printf '%s' "$oob_g_err" | head -n 1))"
else
    bad "1i_guarded_abort_fires_on_mismatch (rc=$oob_g_rc, err=$oob_g_err)"
fi

# ==============================================================================
# Part 2: GPU SSA BCE (PTX + WGSL + SPIR-V, CPU-only inspection!)
# ==============================================================================
echo "=== [2/3] GPU SSA BCE (PTX, WGSL, SPIR-V) ==="

cat > "$tmp/gpu_bce.glorious" << 'EOF'
use std::gpu::{gpu_f32_add, GpuSlice, GpuMutSlice};

#[gpu_kernel]
pub fn gpu_vec_add_loop(a_ptr: u64, b_ptr: u64, out_ptr: u64, na: u32, nb: u32, nout: u32) {
    let a: GpuSlice<f32> = unsafe { GpuSlice::new(a_ptr, na) };
    let b: GpuSlice<f32> = unsafe { GpuSlice::new(b_ptr, nb) };
    let out: GpuMutSlice<f32> = unsafe { GpuMutSlice::new(out_ptr, nout) };
    if(nb >= na and { nout >= na }) {
        let mut i: u32 = 0u32;
        while({ i < na }) {
            out.set(i, gpu_f32_add(a.get(i), b.get(i)));
            i = i + 1u32
        }
    };
}
EOF

nice -n 19 ionice -c 3 "$g2" ptx "$tmp/gpu_bce.glorious" --lib --library "$lib" -o "$tmp/gpu_bce.ptx"
nice -n 19 ionice -c 3 "$g2" wgsl "$tmp/gpu_bce.glorious" --lib --library "$lib" -o "$tmp/gpu_bce.wgsl"
nice -n 19 ionice -c 3 "$g2" spirv "$tmp/gpu_bce.glorious" --lib --library "$lib" -o "$tmp/gpu_bce.spv"

ptx_lt_cnt=$(grep -c 'setp\.lt\.u32' "$tmp/gpu_bce.ptx" || true)
ptx_st_cnt=$(grep -c 'st\.global\.f32' "$tmp/gpu_bce.ptx" || true)
if [ "$ptx_lt_cnt" -eq 1 ] && [ "$ptx_st_cnt" -eq 1 ]; then
    ok "2a_ptx_zero_inner_bounds_checks (setp.lt.u32=$ptx_lt_cnt, st.global.f32=$ptx_st_cnt)"
else
    bad "2a_ptx_zero_inner_bounds_checks (expected setp.lt.u32=1, got $ptx_lt_cnt)"
    cat "$tmp/gpu_bce.ptx" >&2
fi

# In WGSL, check that the single block containing both `buf_0[` and `buf_1[` and `buf_2[` has ZERO `if (` inside it!
if python3 - "$tmp/gpu_bce.wgsl" << 'PY'
import re, sys
s = open(sys.argv[1]).read()
cases = re.findall(r'case [0-9]+u: \{(.*?)\n      \}', s, re.S)
hit = [c for c in cases if "buf_0[" in c and "buf_1[" in c and "buf_2[" in c and "if (" not in c]
sys.exit(0 if len(hit) == 1 else 1)
PY
then
    ok "2b_wgsl_single_straight_line_loop_body_zero_inner_checks"
else
    bad "2b_wgsl_single_straight_line_loop_body_zero_inner_checks"
    tail -n 60 "$tmp/gpu_bce.wgsl" >&2
fi

if [ -s "$tmp/gpu_bce.spv" ]; then
    if command -v spirv-dis >/dev/null 2>&1; then
        spirv-dis "$tmp/gpu_bce.spv" > "$tmp/gpu_bce.spvasm"
        spv_lt_cnt=$(grep -c 'OpULessThan' "$tmp/gpu_bce.spvasm" || true)
        spv_fadd_cnt=$(grep -c 'OpFAdd' "$tmp/gpu_bce.spvasm" || true)
        if [ "$spv_lt_cnt" -eq 1 ] && [ "$spv_fadd_cnt" -eq 1 ]; then
            ok "2c_spirv_zero_inner_bounds_checks (OpULessThan=$spv_lt_cnt, OpFAdd=$spv_fadd_cnt)"
        else
            bad "2c_spirv_zero_inner_bounds_checks (expected OpULessThan=1, got $spv_lt_cnt)"
        fi
    else
        ok "2c_spirv_emitted ($(stat -c %s "$tmp/gpu_bce.spv")B)"
    fi
else
    bad "2c_spirv_emitted (empty)"
fi

# ==============================================================================
# Part 3: Fast Persistent `prelude` + `std` Front-End Interface Caching
# ==============================================================================
echo "=== [3/3] Persistent prelude+std front-end cache & invalidation ==="

fc_xdg="$tmp/xdg"
mkdir -p "$fc_xdg"

cat > "$tmp/hello.glorious" << 'EOF'
fn main() -> i64 { 0 }
EOF

cat > "$tmp/multi_app.glorious" << 'EOF'
use std::hash::{HashMap};
use std::io::*;
use std::fs::*;
use std::path::*;
use std::text::*;
use std::json::*;
use std::time::*;
use std::process::*;

fn main() -> i64 {
    let mut m: HashMap<i64, i64> = HashMap::new();
    let _ = HashMap::insert(&mut m, 1i64, 42i64);
    0
}
EOF

# 3a. Cold vs warm hello.glorious via XDG_CACHE_HOME/glorious/front-cache
t0=$(now_ms)
XDG_CACHE_HOME="$fc_xdg" nice -n 19 ionice -c 3 "$g2" check "$tmp/hello.glorious" --library "$lib" --stats > "$tmp/hello_cold.log" 2>&1
t1=$(now_ms)
hello_cold_ms=$((t1 - t0))

t0=$(now_ms)
XDG_CACHE_HOME="$fc_xdg" nice -n 19 ionice -c 3 "$g2" check "$tmp/hello.glorious" --library "$lib" --stats > "$tmp/hello_warm.log" 2>&1
t1=$(now_ms)
hello_warm_ms=$((t1 - t0))

if [ "$hello_warm_ms" -lt "$hello_cold_ms" ] && [ "$hello_warm_ms" -lt 80 ] && grep -q 'front-cache hit' "$tmp/hello_warm.log"; then
    ok "3a_hello_warm_speedup (cold ${hello_cold_ms}ms -> warm ${hello_warm_ms}ms)"
else
    bad "3a_hello_warm_speedup (cold ${hello_cold_ms}ms, warm ${hello_warm_ms}ms; log: $(cat "$tmp/hello_warm.log"))"
fi

# Verify persistent bundle + lib-cx files under $XDG_CACHE_HOME/glorious/front-cache/
if ls "$fc_xdg/glorious/front-cache"/prelude-v2-*.bin >/dev/null 2>&1 && ls "$fc_xdg/glorious/front-cache"/lib-cx-v2-*.bin >/dev/null 2>&1; then
    ok "3b_xdg_front_cache_populated_prelude_and_libcx"
else
    bad "3b_xdg_front_cache_populated_prelude_and_libcx ($(ls -la "$fc_xdg/glorious/front-cache" 2>&1))"
fi

# 3c. Multi-import std app cold vs warm
t0=$(now_ms)
XDG_CACHE_HOME="$fc_xdg" nice -n 19 ionice -c 3 "$g2" check "$tmp/multi_app.glorious" --library "$lib" --stats > "$tmp/multi_cold.log" 2>&1
t1=$(now_ms)
multi_cold_ms=$((t1 - t0))

t0=$(now_ms)
XDG_CACHE_HOME="$fc_xdg" nice -n 19 ionice -c 3 "$g2" check "$tmp/multi_app.glorious" --library "$lib" --stats > "$tmp/multi_warm.log" 2>&1
t1=$(now_ms)
multi_warm_ms=$((t1 - t0))

if [ "$multi_warm_ms" -lt "$multi_cold_ms" ] && [ "$multi_warm_ms" -lt 80 ] && ls "$fc_xdg/glorious/front-cache"/std-v2-*.bin >/dev/null 2>&1; then
    ok "3c_multi_std_warm_speedup (cold ${multi_cold_ms}ms -> warm ${multi_warm_ms}ms)"
else
    bad "3c_multi_std_warm_speedup (cold ${multi_cold_ms}ms, warm ${multi_warm_ms}ms; log: $(cat "$tmp/multi_warm.log"))"
fi

# 3d. Edited user file invalidates manifest immediately AND catches injected type error!
printf 'fn main() -> i64 { "bad_type" }\n' > "$tmp/hello.glorious"
if XDG_CACHE_HOME="$fc_xdg" nice -n 19 ionice -c 3 "$g2" check "$tmp/hello.glorious" --library "$lib" > "$tmp/inv_user.log" 2>&1; then
    bad "3d_user_edit_invalidation (FALSELY PASSED on type error!)"
else
    ok "3d_user_edit_invalidation_rejected_type_error"
fi

# Restore hello.glorious -> recovers cleanly
printf 'fn main() -> i64 { 0 }\n' > "$tmp/hello.glorious"
if XDG_CACHE_HOME="$fc_xdg" nice -n 19 ionice -c 3 "$g2" check "$tmp/hello.glorious" --library "$lib" > "$tmp/inv_rec.log" 2>&1; then
    ok "3e_user_edit_recovery_clean"
else
    bad "3e_user_edit_recovery_clean ($(cat "$tmp/inv_rec.log"))"
fi

# 3f. Library file edit invalidation + different --library dir test!
tmp_lib="$tmp/alt_lib"
cp -r "$lib" "$tmp_lib"
cat > "$tmp/lib_probe.glorious" << 'EOF'
use std::hash::{HashMap};
fn main() -> i64 {
    let mut m: HashMap<i64, i64> = HashMap::new();
    let _ = HashMap::insert(&mut m, 1i64, 2i64);
    0
}
EOF

# Warm with alt_lib
XDG_CACHE_HOME="$fc_xdg" nice -n 19 ionice -c 3 "$g2" check "$tmp/lib_probe.glorious" --library "$tmp_lib" > "$tmp/alt1.log" 2>&1
XDG_CACHE_HOME="$fc_xdg" nice -n 19 ionice -c 3 "$g2" check "$tmp/lib_probe.glorious" --library "$tmp_lib" --stats > "$tmp/alt2.log" 2>&1
if grep -q 'front-cache hit' "$tmp/alt2.log"; then
    ok "3f_alt_library_warm_hit"
else
    bad "3f_alt_library_warm_hit ($(cat "$tmp/alt2.log"))"
fi

# Edit a cached library file inside alt_lib -> MUST invalidate immediately!
printf '\nthis is invalid syntax in std/hash !!!\n' >> "$tmp_lib/std/hash.glorious"
if XDG_CACHE_HOME="$fc_xdg" nice -n 19 ionice -c 3 "$g2" check "$tmp/lib_probe.glorious" --library "$tmp_lib" > "$tmp/alt_broken.log" 2>&1; then
    bad "3g_library_edit_invalidation (FALSELY PASSED after corrupting alt_lib/std/hash.glorious!)"
else
    ok "3g_library_edit_invalidation_immediately_detected"
fi

# Passing the original clean --library dir still passes immediately!
if XDG_CACHE_HOME="$fc_xdg" nice -n 19 ionice -c 3 "$g2" check "$tmp/lib_probe.glorious" --library "$lib" > "$tmp/orig_clean.log" 2>&1; then
    ok "3h_switching_library_dir_passes_cleanly"
else
    bad "3h_switching_library_dir_passes_cleanly ($(cat "$tmp/orig_clean.log"))"
fi

# 3i. GLORIOUS_CACHE_DIR env var support
gcache="$tmp/gcache_env"
GLORIOUS_CACHE_DIR="$gcache" nice -n 19 ionice -c 3 "$g2" check "$tmp/hello.glorious" --library "$lib" --stats > "$tmp/env1.log" 2>&1
GLORIOUS_CACHE_DIR="$gcache" nice -n 19 ionice -c 3 "$g2" check "$tmp/hello.glorious" --library "$lib" --stats > "$tmp/env2.log" 2>&1
if [ -d "$gcache/front-cache" ] && grep -q 'front-cache hit' "$tmp/env2.log"; then
    ok "3i_glorious_cache_dir_env_front_cache_hit"
else
    bad "3i_glorious_cache_dir_env_front_cache_hit ($(cat "$tmp/env2.log"))"
fi

echo ""
echo "=== test-ssa-bce-fastcheck: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
