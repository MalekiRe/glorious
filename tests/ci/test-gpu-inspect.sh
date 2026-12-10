#!/bin/sh
# CPU-only end-to-end verification suite for `glorious-gpu-inspect`.
# STRICTLY CPU-ONLY: ZERO CUDA/Vulkan/OpenGL runtime calls, ZERO GPU execution.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
if [ -n "${GLORIOUS:-}" ]; then
    G="$GLORIOUS"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    G="$root/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    G=$(command -v glorious2-base)
elif command -v glorious2 >/dev/null 2>&1; then
    G=$(command -v glorious2)
else
    G="$root/build/bootstrap/glorious2"
fi
lib=${GLORIOUS_LIBRARY:-$root/library}
export GLORIOUS_LIBRARY="$lib"

if [ ! -x "$G" ]; then
    echo "error: compiler not found at $G (set GLORIOUS=/path/to/glorious2-base)" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/glorious-gpu-inspect-test.XXXXXX")
trap 'rm -rf "$work"' EXIT

# Locate or build libglorious_rt.a without modifying the repository tree.
rt=${GLORIOUS_RT:-}
if [ -z "$rt" ] && [ -f "$root/compiler/runtime/libglorious_rt.a" ]; then
    rt="$root/compiler/runtime/libglorious_rt.a"
fi
if [ -z "$rt" ]; then
    common_git=$(git -C "$root" rev-parse --git-common-dir 2>/dev/null || true)
    if [ -n "$common_git" ]; then
        main_repo=$(cd "$root" && cd "$(dirname "$common_git")" && pwd)
        if [ -f "$main_repo/compiler/runtime/libglorious_rt.a" ]; then
            rt="$main_repo/compiler/runtime/libglorious_rt.a"
        fi
    fi
fi
if [ -z "$rt" ]; then
    echo "=== Building temporary libglorious_rt.a in $work ==="
    rt="$work/libglorious_rt.a"
    ulimit -c 0
    nice -n 19 ionice -c 3 env GLORIOUS="$G" GLORIOUS_LIBRARY="$lib" sh "$root/compiler/runtime/build.sh" "$rt"
fi
export GLORIOUS_RT="$rt"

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
        sed 's/^/  | /' "$file" | head -n 30
    fi
}

check_lacks() {
    name=$1; file=$2; needle=$3
    if grep -qF -- "$needle" "$file"; then
        bad "$name: unexpected \`$needle\`"
        sed 's/^/  | /' "$file" | head -n 30
    else
        ok
    fi
}

echo "=== 0. Build glorious-gpu-inspect (CPU-only, low priority) ==="
BIN="$work/glorious-gpu-inspect"
if (ulimit -c 0; nice -n 19 ionice -c 3 "$G" native "$root/packages/tools/gpu_inspect/main.glorious" -o "$BIN" --library "$lib" --stats) >"$work/build.out" 2>"$work/build.err"; then
    ok
    echo "Built $BIN cleanly"
else
    bad "glorious-gpu-inspect build failed"
    cat "$work/build.out" "$work/build.err"
    exit 1
fi

run_gi() {
    (ulimit -c 0; nice -n 19 ionice -c 3 "$BIN" --library "$lib" "$@")
}

echo "=== 1. Clean coalesced compute kernel ==="
cat > "$work/clean.glorious" <<'EOF'
use std::gpu::{global_id_x, gpu_ld_global_f32, gpu_st_global_f32, gpu_f32_fma};

#[gpu_kernel]
pub fn clean_saxpy(a: f32, x: u64, y: u64, n: u32) {
    let i = global_id_x();
    when(i < n) {
        unsafe {
            let xv = gpu_ld_global_f32(x, i as u64);
            let yv = gpu_ld_global_f32(y, i as u64);
            gpu_st_global_f32(y, i as u64, gpu_f32_fma(a, xv, yv))
        }
    }
}
EOF

if run_gi "$work/clean.glorious" --arch sm_86 --block-size 256 --no-color --check-no-spills --min-occupancy 50 >"$work/t1.out" 2>"$work/t1.err"; then
    ok
    check_has "clean kernel name" "$work/t1.out" "Kernel: clean_saxpy"
    check_has "clean static-ptx label" "$work/t1.out" "[static-ptx]"
    check_has "clean 0B local" "$work/t1.out" "0 B local, 0 B spill stores, 0 B spill loads"
    check_has "clean 100% occupancy" "$work/t1.out" "100.0%"
    check_has "clean coalesced count" "$work/t1.out" "gmem_coalesced=3 gmem_strided=0"
    check_lacks "clean no diagnostics" "$work/t1.out" "=== Diagnostics ==="
else
    bad "clean kernel failed gates"
    cat "$work/t1.out" "$work/t1.err"
fi

echo "=== 2. .local-spilling kernel & --check-no-spills gate ==="
cat > "$work/spill.glorious" <<'EOF'
use std::gpu::{global_id_x, gpu_tid_x, gpu_ld_global_f32, gpu_st_global_f32};

#[gpu_kernel]
pub fn local_spill_kernel(inp: u64, out: u64) {
    let i = global_id_x();
    let tid = gpu_tid_x();
    let mut scratch: [f32; 32] = [0.0f32; 32];
    let idx = (tid % 32u32) as usize;
    scratch[idx] = unsafe { gpu_ld_global_f32(inp, i as u64) };
    let v = scratch[(idx + 1) % 32];
    unsafe { gpu_st_global_f32(out, i as u64, v) }
}
EOF

if run_gi "$work/spill.glorious" --arch sm_86 --no-color --check-no-spills >"$work/t2.out" 2>"$work/t2.err"; then
    bad "spill kernel: --check-no-spills unexpectedly succeeded"
else
    ok
    check_has "spill GPU001 diagnostic" "$work/t2.out" "Error[GPU001]:"
    check_has "spill local bytes reported" "$work/t2.out" "256 B local"
    check_has "spill stores & loads reported" "$work/t2.out" "spill stores"
    check_has "spill Ariadne source span" "$work/t2.out" "scratch"
    check_has "spill Ariadne box drawing" "$work/t2.out" "╭─["
    check_has "spill CI gate message" "$work/t2.err" "FAIL [--check-no-spills]"
fi

echo "=== 3. SMEM 32-bank conflict strided kernel ==="
cat > "$work/smem_conflict.glorious" <<'EOF'
use std::gpu::{gpu_tid_x, gpu_syncthreads, gpu_st_shared_f32, gpu_ld_shared_f32, gpu_st_global_f32};

#[gpu_kernel]
#[smem(16384)]
pub fn smem_bank_hazard(out: u64) {
    let tid = gpu_tid_x();
    unsafe {
        gpu_st_shared_f32(tid * 128u32, 2.5f32);
        gpu_syncthreads();
        let v = gpu_ld_shared_f32(tid * 128u32);
        gpu_st_global_f32(out, tid as u64, v)
    }
}
EOF

if run_gi "$work/smem_conflict.glorious" --arch sm_86 --no-color >"$work/t3.out" 2>"$work/t3.err"; then
    ok
    check_has "smem conflict GPU002" "$work/t3.out" "Warning[GPU002]:"
    check_has "smem 32-way conflict" "$work/t3.out" "32-way"
    check_has "smem +1 padding hint" "$work/t3.out" "+1 element padding"
    check_has "smem stride 32 -> 33" "$work/t3.out" "32 -> 33"
    check_has "smem Ariadne span" "$work/t3.out" "gpu_st_shared_f32"
else
    bad "smem_conflict kernel inspect failed"
    cat "$work/t3.out" "$work/t3.err"
fi

echo "=== 4. Uncoalesced strided AoS global access kernel ==="
cat > "$work/uncoalesced.glorious" <<'EOF'
use std::gpu::{global_id_x, gpu_ld_global_f32, gpu_st_global_f32};

#[gpu_kernel]
pub fn aos_strided_copy(inp: u64, out: u64, n: u32) {
    let i = global_id_x();
    when(i < n) {
        unsafe {
            let v = gpu_ld_global_f32(inp, (i * 8u32) as u64);
            gpu_st_global_f32(out, (i * 8u32) as u64, v)
        }
    }
}
EOF

if run_gi "$work/uncoalesced.glorious" --arch sm_86 --no-color >"$work/t4.out" 2>"$work/t4.err"; then
    ok
    check_has "uncoalesced GPU003" "$work/t4.out" "Warning[GPU003]:"
    check_has "uncoalesced stride 8" "$work/t4.out" "stride = 8 elements"
    check_has "uncoalesced SoA hint" "$work/t4.out" "Structure-of-Arrays (SoA)"
    check_has "uncoalesced F32x4 hint" "$work/t4.out" "ld.global.v4.f32"
    check_has "uncoalesced Ariadne span" "$work/t4.out" "gpu_ld_global_f32"
else
    bad "uncoalesced kernel inspect failed"
    cat "$work/t4.out" "$work/t4.err"
fi

echo "=== 5. Divergent sync_threads / barrier hazard kernel ==="
cat > "$work/div_barrier.glorious" <<'EOF'
use std::gpu::{gpu_tid_x, gpu_syncthreads, gpu_st_shared_f32, gpu_ld_shared_f32, gpu_st_global_f32};

#[gpu_kernel]
#[smem(4096)]
pub fn divergent_sync_kernel(out: u64) {
    let tid = gpu_tid_x();
    unsafe { gpu_st_shared_f32(tid * 4u32, 1.0f32) };
    when(tid < 16u32) {
        unsafe { gpu_syncthreads() };
        let v = unsafe { gpu_ld_shared_f32(tid * 4u32) };
        unsafe { gpu_st_global_f32(out, tid as u64, v) }
    }
}
EOF

if run_gi "$work/div_barrier.glorious" --arch sm_86 --no-color >"$work/t5.out" 2>"$work/t5.err"; then
    ok
    check_has "div barrier GPU004" "$work/t5.out" "Error[GPU004]:"
    check_has "div barrier deadlock msg" "$work/t5.out" "potential deadlock"
    check_has "div barrier primary label" "$work/t5.out" "gpu_syncthreads"
    check_has "div barrier secondary cond label" "$work/t5.out" "branch condition depends on thread/lane ID"
    check_has "div barrier BlockToken help" "$work/t5.out" "BlockToken<P>"
    check_has "div barrier SSA count" "$work/t5.out" "div_barriers=1"
else
    bad "divergent barrier inspect failed"
    cat "$work/t5.out" "$work/t5.err"
fi

echo "=== 6. Multi-arch occupancy differences & --block-size sweep ==="
cat > "$work/smem_occ.glorious" <<'EOF'
use std::gpu::{gpu_tid_x, gpu_st_shared_f32, gpu_ld_shared_f32, gpu_st_global_f32};

#[gpu_kernel]
#[smem(32768)]
pub fn smem_32k_kernel(out: u64) {
    let tid = gpu_tid_x();
    unsafe {
        gpu_st_shared_f32(tid * 4u32, 1.0f32);
        let v = gpu_ld_shared_f32(tid * 4u32);
        gpu_st_global_f32(out, tid as u64, v)
    }
}
EOF

# 32 KB SMEM/block with block_size=256 (8 warps/block):
#   sm_86  (100 KB SMEM/SM, 48 warps/SM): 3 blocks -> 24/48 warps = 50.0%, limiter=shared_memory
#   sm_80  (164 KB SMEM/SM, 64 warps/SM): 5 blocks -> 40/64 warps = 62.5%, limiter=shared_memory
#   sm_90  (228 KB SMEM/SM, 64 warps/SM): 7 blocks -> 56/64 warps = 87.5%, limiter=shared_memory
#   sm_100 (228 KB SMEM/SM, 64 warps/SM): 7 blocks -> 56/64 warps = 87.5%, limiter=shared_memory
#   sm_120a(100 KB SMEM/SM, 48 warps/SM): 3 blocks -> 24/48 warps = 50.0%, limiter=shared_memory
run_gi "$work/smem_occ.glorious" --arch sm_86 --block-size 256 --no-color >"$work/occ_86.out"
run_gi "$work/smem_occ.glorious" --arch sm_89 --block-size 256 --no-color >"$work/occ_89.out"
run_gi "$work/smem_occ.glorious" --arch sm_80 --block-size 256 --no-color >"$work/occ_80.out"
run_gi "$work/smem_occ.glorious" --arch sm_90 --block-size 256 --no-color >"$work/occ_90.out"
run_gi "$work/smem_occ.glorious" --arch sm_100 --block-size 256 --no-color >"$work/occ_100.out"
run_gi "$work/smem_occ.glorious" --arch sm_120a --block-size 256 --no-color >"$work/occ_120a.out"

check_has "sm_86 50.0% occ" "$work/occ_86.out" "Occupancy    : 50.0% (24/48 warps/SM, 3 blocks/SM"
check_has "sm_86 smem limiter" "$work/occ_86.out" "limiter=shared_memory"
check_has "sm_89 50.0% occ" "$work/occ_89.out" "Occupancy    : 50.0% (24/48 warps/SM, 3 blocks/SM"
check_has "sm_80 62.5% occ" "$work/occ_80.out" "Occupancy    : 62.5% (40/64 warps/SM, 5 blocks/SM"
check_has "sm_90 87.5% occ" "$work/occ_90.out" "Occupancy    : 87.5% (56/64 warps/SM, 7 blocks/SM"
check_has "sm_100 87.5% occ" "$work/occ_100.out" "Occupancy    : 87.5% (56/64 warps/SM, 7 blocks/SM"
check_has "sm_120a 50.0% occ" "$work/occ_120a.out" "Occupancy    : 50.0% (24/48 warps/SM, 3 blocks/SM"
check_has "sm_86 block-size sweep hint" "$work/occ_86.out" "gives higher occupancy"

# Block size 32 sweep: sm_86 (max 16 blocks/SM -> 16/48 = 33.3%) vs sm_120a (max 24 blocks/SM -> 24/48 = 50.0%)!
run_gi "$work/clean.glorious" --arch sm_86 --block-size 32 --no-color >"$work/bs32_86.out"
run_gi "$work/clean.glorious" --arch sm_120a --block-size 32 --no-color >"$work/bs32_120a.out"
run_gi "$work/clean.glorious" --arch sm_80 --block-size 384 --no-color >"$work/bs384_80.out"
check_has "bs=32 sm_86 33.3% max_blocks" "$work/bs32_86.out" "Occupancy    : 33.3% (16/48 warps/SM, 16 blocks/SM"
check_has "bs=32 sm_86 limiter max_blocks" "$work/bs32_86.out" "limiter=max_blocks_per_sm"
check_has "bs=32 sm_120a 50.0% max_blocks" "$work/bs32_120a.out" "Occupancy    : 50.0% (24/48 warps/SM, 24 blocks/SM"
check_has "bs=384 sm_80 limiter block_size" "$work/bs384_80.out" "limiter=block_size"

# --min-occupancy failure gate check: sm_86 at 50.0% must fail `--min-occupancy 60`
if run_gi "$work/smem_occ.glorious" --arch sm_86 --block-size 256 --no-color --min-occupancy 60 >"$work/occ_gate.out" 2>"$work/occ_gate.err"; then
    bad "--min-occupancy 60 unexpectedly succeeded on 50.0% kernel"
else
    ok
    check_has "min-occupancy gate msg" "$work/occ_gate.err" "FAIL [--min-occupancy]"
fi

echo "=== 7. --json output validity & schema verification ==="
run_gi "$work/smem_conflict.glorious" --arch sm_86 --block-size 256 --json >"$work/report.json"
if python3 -m json.tool "$work/report.json" >"$work/report_pretty.json"; then
    ok
else
    bad "JSON output failed python3 -m json.tool"
    cat "$work/report.json"
fi

if python3 - "$work/report.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["arch"] == "sm_86", d["arch"]
assert d["block_size"] == 256, d["block_size"]
assert d["target"] == "ptx", d["target"]
assert d["targets"]["ptx"]["ok"] is True
assert len(d["kernels"]) == 1
k = d["kernels"][0]
assert k["name"] == "smem_bank_hazard", k["name"]
assert k["smem_bytes"] == 16384, k["smem_bytes"]
assert k["local_bytes"] == 0, k["local_bytes"]
assert k["has_spills"] is False
assert k["metric_source"] == "[static-ptx]", k["metric_source"]
assert k["occupancy"]["percent"] == 100.0, k["occupancy"]
assert k["static_analysis"]["smem_bank_conflict_ops"] >= 1, k["static_analysis"]
assert k["static_analysis"]["max_smem_conflict_ways"] == 32, k["static_analysis"]
assert any(diag["code"] == "GPU002" for diag in k["diagnostics"]), k["diagnostics"]
assert "instruction_mix" in k and "roofline" in k
print("JSON schema verified OK")
PY
then
    ok
else
    bad "JSON schema assertion failed"
fi

echo "=== 8. Mock ptxas overlay (--ptxas) ==="
cat > "$work/mock_ptxas_spill" <<'EOF'
#!/bin/sh
echo "ptxas info    : Compiling entry function 'clean_saxpy' for 'sm_86'" >&2
echo "ptxas info    : Used 48 registers, 2048 bytes smem, 360 bytes cmem[0], 16 bytes spill stores, 16 bytes spill loads" >&2
exit 0
EOF
chmod +x "$work/mock_ptxas_spill"

# With --check-no-spills, mock ptxas spill stores/loads MUST cause non-zero exit!
if run_gi "$work/clean.glorious" --arch sm_86 --block-size 256 --ptxas "$work/mock_ptxas_spill" --json --check-no-spills >"$work/ptxas_spill.json" 2>"$work/ptxas_spill.err"; then
    bad "mock ptxas spill: --check-no-spills unexpectedly succeeded"
else
    ok
    check_has "mock ptxas spill CI gate msg" "$work/ptxas_spill.err" "FAIL [--check-no-spills]"
fi

if python3 - "$work/ptxas_spill.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["ptxas_used"] is True
k = d["kernels"][0]
assert k["metric_source"] == "[ptxas]", k["metric_source"]
assert k["registers"] == 48, k["registers"]
assert k["smem_bytes"] == 2048, k["smem_bytes"]
assert k["cmem_bytes"] == 360, k["cmem_bytes"]
assert k["spill_stores_bytes"] == 16, k["spill_stores_bytes"]
assert k["spill_loads_bytes"] == 16, k["spill_loads_bytes"]
assert k["has_spills"] is True
# 48 regs on sm_86 (48 warps/SM, 256 threads = 8 warps/blk):
# regs/warp = round_up(48*32, 256) = 1536 -> 16384/1536 = 10 warps/SMSP -> 40 warps/SM -> 5 blocks = 40/48 = 83.3%
assert abs(k["occupancy"]["percent"] - 83.3) < 0.2, k["occupancy"]
assert k["occupancy"]["limiter"] == "registers", k["occupancy"]
assert any("reducing registers from 48 ->" in h for h in k["hints"]), k["hints"]
assert any(diag["code"] == "GPU001" for diag in k["diagnostics"]), k["diagnostics"]
print("Mock ptxas overlay + SASS occupancy verified OK")
PY
then
    ok
else
    bad "mock ptxas JSON verification failed"
    cat "$work/ptxas_spill.json"
fi

# Clean mock ptxas (0 spills) must PASS --check-no-spills!
cat > "$work/mock_ptxas_clean" <<'EOF'
#!/bin/sh
echo "ptxas info    : Used 32 registers, 1024 bytes smem, 352 bytes cmem[0]" >&2
exit 0
EOF
chmod +x "$work/mock_ptxas_clean"
if run_gi "$work/clean.glorious" --arch sm_86 --block-size 256 --ptxas "$work/mock_ptxas_clean" --no-color --check-no-spills >"$work/ptxas_clean.out" 2>"$work/ptxas_clean.err"; then
    ok
    check_has "clean ptxas 32 SASS regs" "$work/ptxas_clean.out" "32 SASS regs/thread [ptxas]"
    check_has "clean ptxas 1024 B smem" "$work/ptxas_clean.out" "1024 B /"
    check_has "clean ptxas cmem 352" "$work/ptxas_clean.out" "cmem: 352 B"
else
    bad "clean mock ptxas failed"
    cat "$work/ptxas_clean.out" "$work/ptxas_clean.err"
fi

echo "=== 9. Multi-target (--target all / spirv / wgsl) & multi-file inspection ==="
if run_gi "$work/clean.glorious" --target all --arch sm_86 --no-color >"$work/t9_all.out" 2>"$work/t9_all.err"; then
    ok
    check_has "target all PTX OK" "$work/t9_all.out" "- PTX    : OK"
    check_has "target all SPIR-V OK" "$work/t9_all.out" "- SPIR-V : OK"
    check_has "target all WGSL OK" "$work/t9_all.out" "- WGSL   : OK"
    check_has "target all WGSL @compute" "$work/t9_all.out" "1 @compute entry(s)"
else
    bad "--target all failed"
    cat "$work/t9_all.out" "$work/t9_all.err"
fi

if run_gi "$work/clean.glorious" --target spirv --json >"$work/t9_spv.json" 2>"$work/t9_spv.err"; then
    ok
    if python3 - "$work/t9_spv.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["targets"]["spirv"]["ok"] is True
assert d["targets"]["spirv"]["words"] > 20
assert d["targets"]["spirv"]["id_bound"] > 0
PY
    then ok; else bad "spirv JSON check failed"; fi
else
    bad "--target spirv failed"
    cat "$work/t9_spv.err"
fi

if run_gi "$work/clean.glorious" --target wgsl --json >"$work/t9_wgsl.json" 2>"$work/t9_wgsl.err"; then
    ok
    if python3 - "$work/t9_wgsl.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    d = json.load(f)
assert d["targets"]["wgsl"]["ok"] is True
assert d["targets"]["wgsl"]["lines"] > 5
assert d["targets"]["wgsl"]["entries"] == 1
PY
    then ok; else bad "wgsl JSON check failed"; fi
else
    bad "--target wgsl failed"
    cat "$work/t9_wgsl.err"
fi

# Multi-file JSON inspection
if run_gi "$work/clean.glorious" "$work/smem_occ.glorious" --arch sm_86 --json >"$work/t9_multi.json" 2>"$work/t9_multi.err"; then
    ok
    if python3 - "$work/t9_multi.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    arr = json.load(f)
assert isinstance(arr, list) and len(arr) == 2
assert arr[0]["kernels"][0]["name"] == "clean_saxpy"
assert arr[1]["kernels"][0]["name"] == "smem_32k_kernel"
PY
    then ok; else bad "multi-file JSON check failed"; fi
else
    bad "multi-file inspect failed"
    cat "$work/t9_multi.err"
fi

echo "=== 10. Real repository GPU test suites (CPU-only) ==="
if run_gi "$root/tests/gpu/kernels.glorious" --arch sm_86 --no-color --check-no-spills --min-occupancy 80 >"$work/repo_kernels.out" 2>"$work/repo_kernels.err"; then
    ok
    check_has "repo kernels saxpy" "$work/repo_kernels.out" "Kernel: saxpy"
    check_has "repo kernels saxpy_v4" "$work/repo_kernels.out" "Kernel: saxpy_v4"
    check_has "repo kernels warp_sum" "$work/repo_kernels.out" "Kernel: warp_sum"
    check_has "repo kernels async_pipeline" "$work/repo_kernels.out" "Kernel: async_pipeline"
else
    bad "repo tests/gpu/kernels.glorious failed"
    cat "$work/repo_kernels.out" "$work/repo_kernels.err"
fi

if run_gi "$root/tests/gpu/blackwell_megakernel.glorious" --arch sm_120a --no-color --check-no-spills >"$work/repo_bw.out" 2>"$work/repo_bw.err"; then
    ok
    check_has "repo blackwell kernel" "$work/repo_bw.out" "Kernel: blackwell_warp_spec_gemm"
else
    bad "repo tests/gpu/blackwell_megakernel.glorious failed"
    cat "$work/repo_bw.out" "$work/repo_bw.err"
fi

if run_gi "$root/tests/gpu/tensor_llm_3dgs.glorious" --arch sm_86 --no-color --check-no-spills >"$work/repo_tensor.out" 2>"$work/repo_tensor.err"; then
    ok
    check_has "repo tensor mma_f16_tile" "$work/repo_tensor.out" "Kernel: mma_f16_tile"
    check_has "repo tensor prims_3dgs_llm" "$work/repo_tensor.out" "Kernel: prims_3dgs_llm"
    check_has "repo tensor DP4A counted" "$work/repo_tensor.out" "DP4A=1"
else
    bad "repo tests/gpu/tensor_llm_3dgs.glorious failed"
    cat "$work/repo_tensor.out" "$work/repo_tensor.err"
fi

echo "GPU INSPECT SUITE: $passed passed, $failed failed"
[ "$failed" -eq 0 ]
