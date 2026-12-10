#!/bin/sh
# CPU-only GPU backend compile-time diagnostics & multi-architecture PTX/SPIR-V verification.
# ZERO GPU execution: only invokes the Stage-2 compiler (`ptx` / `spirv`) and CPU `spirv-val`.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
lib=${GLORIOUS_LIBRARY:-$root/library}
export GLORIOUS_LIBRARY="$lib"

if [ ! -x "$G" ]; then
    echo "error: compiler not found at $G (set GLORIOUS=/path/to/glorious2)" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/glorious-gpu-diag.XXXXXX")
trap 'rm -rf "$work"' EXIT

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
        sed 's/^/  | /' "$file" | head -n 20
    fi
}

check_lacks() {
    name=$1; file=$2; needle=$3
    if grep -qF -- "$needle" "$file"; then
        bad "$name: unexpected \`$needle\`"
        sed 's/^/  | /' "$file" | head -n 20
    else
        ok
    fi
}

expect_fail() {
    name=$1; shift
    errf="$work/err.log"
    if "$@" >"$work/out.log" 2>"$errf"; then
        bad "$name: expected failure, but succeeded"
        return 1
    fi
    ok
    return 0
}

echo "=== 1. Multi-architecture PTX emission (CPU-only) ==="
for spec in \
    "sm_80:7.8:sm_80" \
    "sm_86:7.8:sm_86" \
    "sm_87:7.8:sm_87" \
    "sm_89:7.8:sm_89" \
    "sm_90:8.5:sm_90" \
    "sm_90a:8.5:sm_90a" \
    "sm_100a:8.7:sm_100a" \
    "sm_120a:8.8:sm_120a"
do
    sm=$(printf '%s' "$spec" | cut -d: -f1)
    ver=$(printf '%s' "$spec" | cut -d: -f2)
    tgt=$(printf '%s' "$spec" | cut -d: -f3)
    out="$work/kernels_${sm}.ptx"
    if "$G" ptx "$root/tests/gpu/kernels.glorious" --sm "$sm" -o "$out" >"$work/ptx.out" 2>"$work/ptx.err"; then
        ok
        check_has "ptx $sm version" "$out" ".version $ver"
        check_has "ptx $sm target" "$out" ".target $tgt"
        check_has "ptx $sm entry saxpy" "$out" ".visible .entry saxpy("
        check_lacks "ptx $sm no spurious SMEM warning" "$out" "WARNING:"
    else
        bad "ptx $sm compile failed"
        cat "$work/ptx.err"
    fi
done

# Blackwell megakernel on sm_100a and sm_120a (compile-only)
for sm in sm_100a sm_120a; do
    out="$work/bw_${sm}.ptx"
    if "$G" ptx "$root/tests/gpu/blackwell_megakernel.glorious" --sm "$sm" -o "$out" 2>"$work/bw.err"; then
        ok
        check_has "blackwell $sm tcgen05" "$out" "tcgen05.mma"
    else
        bad "blackwell $sm failed"
        cat "$work/bw.err"
    fi
done

# Existing GPU suites compile cleanly (compile-only, zero GPU execution)
for gf in "$root/tests/gpu/tensor_llm_3dgs.glorious" "$root/tests/gpu/rtx3080_bench.glorious" "$root/tests/gpu/rich_gpu_and_simd.glorious"; do
    bn=$(basename "$gf" .glorious)
    if "$G" ptx "$gf" --sm sm_86 -o "$work/${bn}.ptx" 2>"$work/${bn}.err"; then
        ok
    else
        bad "existing GPU suite $bn failed to emit PTX"
        cat "$work/${bn}.err"
    fi
done

echo "=== 2. SPIR-V emission & CPU spirv-val validation ==="
for sf in "$root/tests/gpu/spv_compute.glorious" "$root/tests/gpu/spv_graphics.glorious"; do
    bn=$(basename "$sf" .glorious)
    if "$G" spirv "$sf" -o "$work/${bn}.spv" 2>"$work/${bn}.err"; then
        ok
        if command -v spirv-val >/dev/null 2>&1; then
            if spirv-val --target-env vulkan1.2 "$work/${bn}.spv" 2>"$work/${bn}.val"; then
                ok
            else
                bad "spirv-val failed on $bn"
                cat "$work/${bn}.val"
            fi
        fi
    else
        bad "spirv $bn failed"
        cat "$work/${bn}.err"
    fi
done

echo "=== 3. Invalid --sm architecture diagnostics ==="
if expect_fail "invalid sm_999" "$G" ptx "$root/tests/gpu/kernels.glorious" --sm sm_999 -o "$work/bad.ptx"; then
    check_has "invalid sm_999 message" "$work/err.log" "unsupported GPU architecture \`sm_999\`"
    check_has "invalid sm_999 lists targets" "$work/err.log" "sm_86"
fi
if expect_fail "invalid bogus arch" "$G" ptx "$root/tests/gpu/kernels.glorious" --sm bogus -o "$work/bad.ptx"; then
    check_has "invalid bogus message" "$work/err.log" "unsupported GPU architecture \`bogus\`"
fi

echo "=== 4. Architecture-gated Hopper/Blackwell ops on sm_86 ==="
if expect_fail "blackwell on sm_86" "$G" ptx "$root/tests/gpu/blackwell_megakernel.glorious" --sm sm_86 -o "$work/bw86.ptx"; then
    check_has "blackwell on sm_86 names kernel" "$work/err.log" "in kernel \`blackwell_warp_spec_gemm\`"
    check_has "blackwell on sm_86 names sm_86" "$work/err.log" "sm_86"
fi

echo "=== 5. Static SMEM budget warnings & errors ==="
cat > "$work/smem_64k.glorious" <<'EOF'
use std::gpu::{gpu_tid_x, gpu_st_shared_f32, gpu_ld_shared_f32, gpu_st_global_f32};

#[gpu_kernel]
#[smem(65536)]
pub fn big_smem_64k(out: u64) {
    let tid = gpu_tid_x();
    unsafe {
        gpu_st_shared_f32(tid * 4u32, 1.0f32);
        let v = gpu_ld_shared_f32(tid * 4u32);
        gpu_st_global_f32(out, tid as u64, v)
    }
}
EOF
if "$G" ptx "$work/smem_64k.glorious" --sm sm_86 -o "$work/smem_64k.ptx" 2>"$work/smem64.err"; then
    ok
    check_has "64k smem emits 48KB warning" "$work/smem_64k.ptx" "WARNING: ptx: in kernel \`big_smem_64k\`"
    check_has "64k smem mentions 48 KB" "$work/smem_64k.ptx" "48 KB"
else
    bad "64k smem on sm_86 should warn, not fail"
    cat "$work/smem64.err"
fi

cat > "$work/smem_120k.glorious" <<'EOF'
use std::gpu::{gpu_tid_x, gpu_st_shared_f32, gpu_ld_shared_f32, gpu_st_global_f32};

#[gpu_kernel]
#[smem(122880)]
pub fn huge_smem_120k(out: u64) {
    let tid = gpu_tid_x();
    unsafe {
        gpu_st_shared_f32(tid * 4u32, 1.0f32);
        let v = gpu_ld_shared_f32(tid * 4u32);
        gpu_st_global_f32(out, tid as u64, v)
    }
}
EOF
if expect_fail "120k smem rejected on sm_86" "$G" ptx "$work/smem_120k.glorious" --sm sm_86 -o "$work/smem_120k.ptx"; then
    check_has "120k smem names kernel" "$work/err.log" "in kernel \`huge_smem_120k\`"
    check_has "120k smem names hardware max" "$work/err.log" "101376 bytes"
fi
if "$G" ptx "$work/smem_120k.glorious" --sm sm_90a -o "$work/smem_120k_90a.ptx" 2>"$work/smem120_90a.err"; then
    ok
    check_has "120k smem on sm_90a warns >48KB" "$work/smem_120k_90a.ptx" "WARNING: ptx: in kernel \`huge_smem_120k\`"
else
    bad "120k smem should succeed with warning on sm_90a (227KB max)"
    cat "$work/smem120_90a.err"
fi

if expect_fail "120k smem rejected on spirv" "$G" spirv "$work/smem_120k.glorious" -o "$work/smem_120k.spv"; then
    check_has "120k smem spirv names shader" "$work/err.log" "in shader \`huge_smem_120k\`"
    check_has "120k smem spirv mentions limit" "$work/err.log" "101376 bytes"
fi

echo "=== 6. Unsupported construct diagnostics in PTX & SPIR-V ==="
# 6a. Early return via @label
cat > "$work/bad_early.glorious" <<'EOF'
use std::gpu::{global_id_x, gpu_st_global_u32};

#[gpu_kernel]
pub fn bad_early_ret(out: u64, n: u32) {
    let i = global_id_x();
    when(i >= n) { return((), @bad_early_ret) };
    unsafe { gpu_st_global_u32(out, i as u64, i) }
}
EOF
if expect_fail "ptx early return rejected" "$G" ptx "$work/bad_early.glorious" --sm sm_86 -o "$work/bad_early.ptx"; then
    check_has "ptx early return names kernel" "$work/err.log" "in kernel \`bad_early_ret\`"
    check_has "ptx early return explains why" "$work/err.log" "early return"
fi
if expect_fail "spirv early return rejected" "$G" spirv "$work/bad_early.glorious" -o "$work/bad_early.spv"; then
    check_has "spirv early return names shader" "$work/err.log" "in shader \`bad_early_ret\`"
    check_has "spirv early return explains why" "$work/err.log" "early return"
fi

# 6b. Heap allocation (Vec)
cat > "$work/bad_heap.glorious" <<'EOF'
use std::vec::{Vec};
use std::gpu::{global_id_x, gpu_st_global_u32};

#[gpu_kernel]
pub fn bad_heap_alloc(out: u64) {
    let mut v: Vec<u32> = Vec::new();
    Vec::push(&mut v, global_id_x());
    unsafe { gpu_st_global_u32(out, 0u64, v[0]) }
}
EOF
if expect_fail "ptx heap alloc rejected" "$G" ptx "$work/bad_heap.glorious" --sm sm_86 -o "$work/bad_heap.ptx"; then
    check_has "ptx heap alloc names kernel" "$work/err.log" "in kernel \`bad_heap_alloc\`"
    check_has "ptx heap alloc explains why" "$work/err.log" "heap"
fi
if expect_fail "spirv heap alloc rejected" "$G" spirv "$work/bad_heap.glorious" -o "$work/bad_heap.spv"; then
    check_has "spirv heap alloc names shader" "$work/err.log" "in shader \`bad_heap_alloc\`"
    check_has "spirv heap alloc explains why" "$work/err.log" "heap"
fi

# 6c. Algebraic effects / handlers
cat > "$work/bad_effect.glorious" <<'EOF'
use std::gpu::{global_id_x, gpu_st_global_u32};

effect Tick { [1, 1] tick() -> u32 }

#[gpu_kernel]
pub fn bad_effect_kernel(out: u64) {
    let v = handle { tick() }() { x => x, tick() => 7u32 };
    unsafe { gpu_st_global_u32(out, global_id_x() as u64, v) }
}
EOF
if expect_fail "ptx effect rejected" "$G" ptx "$work/bad_effect.glorious" --sm sm_86 -o "$work/bad_effect.ptx"; then
    check_has "ptx effect names kernel" "$work/err.log" "in kernel \`bad_effect_kernel\`"
    check_has "ptx effect explains why" "$work/err.log" "effect"
fi
if expect_fail "spirv effect rejected" "$G" spirv "$work/bad_effect.glorious" -o "$work/bad_effect.spv"; then
    check_has "spirv effect names shader" "$work/err.log" "in shader \`bad_effect_kernel\`"
    check_has "spirv effect explains why" "$work/err.log" "effect"
fi

# 6d. Indirect closure / dynamic dispatch
cat > "$work/bad_closure.glorious" <<'EOF'
use std::gpu::{global_id_x, gpu_st_global_u32};

fn apply_fn(f: fn(u32) -> u32, x: u32) -> u32 { f(x) }

#[gpu_kernel]
pub fn bad_dyn_dispatch(out: u64, flag: u32) {
    let i = global_id_x();
    let f: fn(u32) -> u32 = if(flag != 0u32) { fn(x: u32) -> u32 { x + 1u32 } } else { fn(x: u32) -> u32 { x * 2u32 } };
    unsafe { gpu_st_global_u32(out, i as u64, apply_fn(f, i)) }
}
EOF
if expect_fail "ptx indirect closure rejected" "$G" ptx "$work/bad_closure.glorious" --sm sm_86 -o "$work/bad_closure.ptx"; then
    check_has "ptx closure explains why" "$work/err.log" "closure"
fi
if expect_fail "spirv indirect closure rejected" "$G" spirv "$work/bad_closure.glorious" -o "$work/bad_closure.spv"; then
    check_has "spirv closure explains why" "$work/err.log" "closure"
fi

# 6e. Host C extern call inside kernel
cat > "$work/bad_extern.glorious" <<'EOF'
use std::gpu::{global_id_x, gpu_st_global_u32};

extern "C" {
    fn abs(x: i32) -> i32;
}

#[gpu_kernel]
pub fn bad_c_extern(out: u64) {
    let i = global_id_x();
    let v = unsafe { abs(i as i32) } as u32;
    unsafe { gpu_st_global_u32(out, i as u64, v) }
}
EOF
if expect_fail "ptx extern C call rejected" "$G" ptx "$work/bad_extern.glorious" --sm sm_86 -o "$work/bad_extern.ptx"; then
    check_has "ptx extern names kernel" "$work/err.log" "in kernel \`bad_c_extern\`"
    check_has "ptx extern names symbol" "$work/err.log" "abs"
fi
if expect_fail "spirv extern C call rejected" "$G" spirv "$work/bad_extern.glorious" -o "$work/bad_extern.spv"; then
    check_has "spirv extern names shader" "$work/err.log" "in shader \`bad_c_extern\`"
    check_has "spirv extern names symbol" "$work/err.log" "abs"
fi

# 6f. Module with no GPU kernels
cat > "$work/no_kernels.glorious" <<'EOF'
fn main() { () }
EOF
if expect_fail "ptx no kernels rejected" "$G" ptx "$work/no_kernels.glorious" --sm sm_86 -o "$work/none.ptx"; then
    check_has "ptx no kernels message" "$work/err.log" "no \`#[gpu_kernel]\` functions found"
fi
if expect_fail "spirv no shaders rejected" "$G" spirv "$work/no_kernels.glorious" -o "$work/none.spv"; then
    check_has "spirv no shaders message" "$work/err.log" "no \`#[spirv_compute]\`"
fi

echo "GPU DIAG SUITE: $passed passed, $failed failed"
[ "$failed" -eq 0 ]
