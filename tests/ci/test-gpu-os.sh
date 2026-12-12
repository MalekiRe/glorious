#!/bin/sh
# 100% CPU-ONLY end-to-end verification suite for GPU-Native Allocators (`std::gpu_alloc`)
# and VectorWare-Style GPU Hostcall OS Effects (`std::gpu_hostcall`).
#
# ZERO GPU EXECUTION: Never launches CUDA kernels or Vulkan shaders!
# Verifies:
#   1. Multi-architecture PTX emission (`sm_80`, `sm_86`, `sm_90`, `sm_120a`) + optional `ptxas`
#      for real `#[gpu_kernel]` functions using:
#        - `GpuArenaDev::warp_alloc_bytes` + `GpuString` (`shfl.sync.up.b32`, `atom.global.add.u32`, ZERO `.local`!)
#        - `GpuSlabDev::alloc`/`free` + `GpuVecU32`/`GpuVecF32`/`GpuVec<T>` (`clz.b32`, `atom.global.cas.b32`, ZERO `.local`!)
#        - `HostcallRingDev` (`membar.sys`, `atom.global.sys.add.u32`, `atom.global.sys.cas.b32`,
#          `atom.global.sys.exch.b32`, `ld.acquire.sys.global.u32`, `st.release.sys.global.u32`, ZERO `.local`!)
#   2. Static compile-time linearity (`Use<[1, 1]>`) rejections for unfreed `GpuArena`,
#      `GpuSlab`, and `HostcallServer`, plus `pub unsafe fn` intrinsic checks.
#   3. Live multi-threaded CPU stress tests for `GpuArena`, `GpuSlab`, `GpuString`,
#      `GpuVecU32`, `GpuVecF32`, and `HostcallServer` under BOTH real `std::host::run_host`
#      AND a custom pure in-memory Glorious algebraic effect handler!
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
G="${GLORIOUS:-$root/build/bootstrap/glorious2}"
L="${GLORIOUS_LIBRARY:-$root/library}"
RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"
export GLORIOUS_LIBRARY="$L"
export GLORIOUS_RT="$RT"

if [ ! -x "$G" ]; then
    echo "no compiler at $G: set GLORIOUS=/path/to/glorious2" >&2
    exit 1
fi

TMP=$(mktemp -d "${TMPDIR:-/tmp}/g2-gpuos-suite-XXXXXX")
trap 'rm -rf "$TMP"' EXIT
export XDG_CACHE_HOME="$TMP/cache"
export GLORIOUS_CACHE_DIR="$TMP/cache"
mkdir -p "$TMP/cache"

if [ ! -f "$RT" ]; then
    RT="$TMP/libglorious_rt.a"
    GLORIOUSC="$G" GLORIOUS_LIBRARY="$L" sh "$root/compiler/runtime/build.sh" "$RT"
    export GLORIOUS_RT="$RT"
fi

pass_count=0
ok() {
    pass_count=$((pass_count + 1))
    echo "  PASS: $1"
}

must_fail_check() {
    name=$1
    file=$2
    pattern=$3
    out="$TMP/neg_${pass_count}.err"
    if "$G" check "$file" --lib --library "$L" >"$out" 2>&1; then
        echo "  FAIL: expected compile-time rejection for '$name', but glorious2 check succeeded!" >&2
        exit 1
    fi
    if [ -n "$pattern" ]; then
        if ! grep -qiE "$pattern" "$out"; then
            echo "  FAIL: '$name' failed check, but error did not match /$pattern/:" >&2
            cat "$out" >&2
            exit 1
        fi
    fi
    ok "static rejection [$name]"
}

echo "=== Test 1: Multi-Arch PTX Verification (sm_80, sm_86, sm_90, sm_120a, ZERO .local) ==="

cat > "$TMP/gpu_os_kernels.glorious" << 'EOF'
use std::gpu::{global_id_x, gpu_tid_x, gpu_lane_id, gpu_f32_from_u32, gpu_f32_mul};
use std::gpu_alloc::{GpuArenaDev, GpuSlabDev, GpuString, GpuVec, GpuVecU32, GpuVecF32};
use std::gpu_hostcall::{
    HostcallRingDev,
    gpu_println_str, gpu_println_u32, gpu_println_f32,
    gpu_host_monotonic_ns, gpu_host_random_u64,
    gpu_host_write_file, gpu_host_read_file,
    gpu_host_nop, gpu_host_exit
};

// 1a. Warp-aggregated bump arena + GpuString formatting + hostcall println
#[gpu_kernel]
pub fn kernel_warp_arena_string(arena: GpuArenaDev, ring: HostcallRingDev, out_ptrs: u64) {
    let tid = global_id_x();
    let mut s = GpuString::new_in_arena_warp(arena, 64u32);
    if(s.is_valid()) {
        // "TID=" packed little-endian: 'T'=84, 'I'=73, 'D'=68, '='=61
        GpuString::push_ascii_u32(&mut s, 1027885396u32, 4u32);
        GpuString::push_u32_dec(&mut s, tid);
        GpuString::push_byte(&mut s, 32u8);
        GpuString::push_i32_dec(&mut s, 0i32 - (tid as i32));
        GpuString::push_byte(&mut s, 32u8);
        GpuString::push_f32_fixed(&mut s, gpu_f32_mul(gpu_f32_from_u32(tid), 0.25f32), 2u32);
        if(gpu_lane_id() == 0u32) {
            gpu_println_str(ring, &s)
        };
    };
    let _ = out_ptrs;
}

// 1b. SM-sharded lock-free slab allocator + dynamic VRAM GpuVecU32 / GpuVecF32 / GpuVec<u32>
#[gpu_kernel]
pub fn kernel_slab_vec(slab: GpuSlabDev, ring: HostcallRingDev, n: u32) {
    let tid = global_id_x();
    let mut vu = GpuVecU32::new();
    let mut i = 0u32;
    while({ i < n }) {
        let _ = GpuVecU32::push(&mut vu, slab, tid + i);
        i = i + 1u32
    };
    let mut sum = 0u32;
    let mut j = 0u32;
    while({ j < vu.len() }) {
        sum = sum + vu.get(j);
        j = j + 1u32
    };
    GpuVecU32::set(&mut vu, 0u32, sum);

    let mut vf = GpuVecF32::with_capacity(slab, 8u32);
    let _ = GpuVecF32::push(&mut vf, slab, gpu_f32_from_u32(sum));
    let f0 = vf.get(0u32);

    let mut vg: GpuVec<u32> = GpuVec::new();
    let _ = GpuVec::push(&mut vg, slab, sum);
    let g0 = vg.get(0u32);

    if(gpu_tid_x() == 0u32) {
        gpu_println_u32(ring, 1u32, g0);
        gpu_println_f32(ring, 2u32, f0)
    };

    vg.free(slab);
    vf.free(slab);
    vu.free(slab)
}

// 1c. Full VectorWare-style GPU std hostcall showcase (clock, rng, file write/read, exit)
#[gpu_kernel]
pub fn kernel_hostcall_std(arena: GpuArenaDev, ring: HostcallRingDev) {
    let tid = global_id_x();
    if(tid == 0u32) {
        let t0 = gpu_host_monotonic_ns(ring);
        let r0 = gpu_host_random_u64(ring);
        let echo = gpu_host_nop(ring, t0 + r0);

        let mut path = GpuString::new_in_arena(arena, 32u32);
        // "/tmp" -> 0x706d742f, "/g.t" -> 0x742e672f
        GpuString::push_ascii_u32(&mut path, 1886221359u32, 4u32);
        GpuString::push_ascii_u32(&mut path, 1949198127u32, 4u32);

        let mut payload = GpuString::new_in_arena(arena, 64u32);
        GpuString::push_u32_dec(&mut payload, echo as u32);

        let nw = gpu_host_write_file(ring, path.data_ptr(), path.len(), payload.data_ptr(), payload.len());
        let (ok, _, rbuf) = arena.alloc_bytes_scalar(64u32, 4u32);
        if(ok and { nw > 0i64 } and { rbuf != 0u64 }) {
            let nr = gpu_host_read_file(ring, path.data_ptr(), path.len(), rbuf, 64u32);
            if(nr > 0i64) {
                gpu_println_u32(ring, 99u32, nr as u32)
            };
        };
        gpu_host_exit(ring, 0u32)
    };
}
EOF

# Confirm zero `unsafe` needed in user kernel code!
if grep -qw "unsafe" "$TMP/gpu_os_kernels.glorious"; then
    echo "  FAIL: gpu_os_kernels.glorious should require zero 'unsafe'!" >&2
    exit 1
fi

"$G" check "$TMP/gpu_os_kernels.glorious" --lib --library "$L"
ok "glorious2 check --lib on zero-unsafe GPU OS kernels"

for sm in sm_80 sm_86 sm_90 sm_120a; do
    ptx="$TMP/gpu_os_${sm}.ptx"
    "$G" ptx "$TMP/gpu_os_kernels.glorious" --library "$L" --sm "$sm" -o "$ptx" --stats
    grep -q "\.target ${sm}" "$ptx" || { echo "  FAIL: missing .target ${sm}" >&2; exit 1; }
    for tok in \
        ".visible .entry kernel_warp_arena_string" \
        ".visible .entry kernel_slab_vec" \
        ".visible .entry kernel_hostcall_std" \
        "shfl.sync.up.b32" \
        "shfl.sync.idx.b32" \
        "atom.global.cas.b32" \
        "clz.b32" \
        "atom.global.cas.b32" \
        "membar.sys;" \
        "atom.global.sys.add.u32" \
        "atom.global.sys.cas.b32" \
        "atom.global.sys.exch.b32" \
        "ld.acquire.sys.global.u32" \
        "st.release.sys.global.u32"; do
        grep -q "$tok" "$ptx" || { echo "  FAIL ($sm): missing PTX instruction/symbol: $tok" >&2; exit 1; }
    done
    if grep -q "\.local" "$ptx"; then
        echo "  FAIL ($sm): unexpected .local stack spills in GPU OS PTX!" >&2
        grep "\.local" "$ptx" >&2
        exit 1
    fi
    ok "PTX ($sm): all 3 kernels + warp prefix sum + slab CAS + all 6 .sys intrinsics + ZERO .local spills"
done

if command -v ptxas >/dev/null 2>&1; then
    ptxas --gpu-name sm_86 -o "$TMP/gpu_os_sm_86.cubin" "$TMP/gpu_os_sm_86.ptx"
    ok "ptxas --gpu-name sm_86 assembled PTX cleanly"
else
    echo "  NOTE: ptxas not installed on PATH; structural PTX verification completed for sm_80/sm_86/sm_90/sm_120a"
fi

echo "=== Test 2: Static Linearity & Unsafe Intrinsic Checks ==="

for sym in \
    gpu_membar_sys \
    gpu_atomic_add_sys_u32 \
    gpu_atomic_cas_sys_u32 \
    gpu_atomic_exch_sys_u32 \
    gpu_ld_acquire_sys_u32 \
    gpu_st_release_sys_u32; do
    grep -qE "^(#\[intrinsic\] )?pub unsafe fn ${sym}\(" "$L/std/gpu.glorious" || {
        echo "  FAIL: expected '#[intrinsic] pub unsafe fn $sym(...)' in $L/std/gpu.glorious" >&2
        exit 1
    }
done
ok "all 6 system-scope GPU intrinsics declared 'pub unsafe fn' in std::gpu"

cat > "$TMP/neg_leak_arena.glorious" << 'EOF'
use std::gpu_alloc::{GpuArena};
pub fn leak_arena() {
    let _a = GpuArena::new_cpu_backed(1024u32);
}
EOF
must_fail_check "unfreed linear GpuArena" "$TMP/neg_leak_arena.glorious" "GpuArena"

cat > "$TMP/neg_leak_slab.glorious" << 'EOF'
use std::gpu_alloc::{GpuSlab};
pub fn leak_slab() {
    let _s = GpuSlab::new_cpu_backed(4u32, 32u32);
}
EOF
must_fail_check "unfreed linear GpuSlab" "$TMP/neg_leak_slab.glorious" "GpuSlab"

cat > "$TMP/neg_leak_server.glorious" << 'EOF'
use std::gpu_hostcall::{HostcallServer};
pub fn leak_server() {
    let _srv = HostcallServer::new_cpu_backed(16u32);
}
EOF
must_fail_check "unfreed linear HostcallServer" "$TMP/neg_leak_server.glorious" "HostcallServer"

echo "=== Test 3: Live Multi-Threaded CPU Allocators & Hostcall Effects (ZERO GPU!) ==="

cat > "$TMP/test_gpu_os_live.glorious" << 'EOF'
use std::vec::{Vec};
use std::host::{
    run_host, println, eprintln, exit, read_file, write_file, monotonic,
    Console, FileRead, FileWrite, Clock, IoError
};
use std::gpu_alloc::{
    GpuArena, GpuArenaDev, GpuSlab, GpuSlabDev,
    GpuString, GpuVecU32, GpuVecF32
};
use std::gpu_hostcall::{HostcallServer, HostcallRingDev};
use std::intrinsics::{os_thread_spawn, os_thread_join, mem_alloc, mem_free, ptr_at, ptr_mut_at, ptr_read, ptr_write, atomic_rmw};

fn fail(msg: &str) / {Console, std::host::Process} {
    eprintln(("FAIL: " + msg).as_str());
    exit(1i32)
}

fn check(cond: Bool, msg: &str) / {Console, std::host::Process} {
    if(not(cond)) { fail(msg) };
}

fn check_eq_u32(tag: &str, got: u32, want: u32) / {Console, std::host::Process} {
    if(got != want) {
        eprintln(("FAIL " + tag + ": got " + got as i64 + ", want " + want as i64).as_str());
        exit(1i32)
    };
}

fn check_eq_str(tag: &str, got: &str, want: &str) / {Console, std::host::Process} {
    if(got != want) {
        eprintln(("FAIL " + tag + ": got '" + got + "', want '" + want + "'").as_str());
        exit(1i32)
    };
}

// ---- Part A: Multi-threaded GpuArena + Warp Prefix Sum + GpuString + Reset + OOM ----
fn test_gpu_arena() / {Console, std::host::Process} {
    let mut arena = GpuArena::new_cpu_backed(65536u32);
    defer arena.free();
    let dev = arena.dev_view();

    // 1. Simulated 32-lane warp-aggregated allocation (1 single atomic RMW for all 32 lanes!)
    let mut lane_reqs: Vec<u32> = Vec::with_capacity(32);
    for(0..32) { i => Vec::push(&mut lane_reqs, ((i as u32) % 4u32 + 1u32) * 16u32) };
    let res = unsafe { dev.warp_alloc_bytes_cpu(lane_reqs.as_slice(), 16u32) };
    check_eq_u32("warp.len", res.len() as u32, 32u32);
    let mut expected_off = 0u32;
    for(0..32) { i =>
        let (ok, off, ptr) = res[i];
        check(ok, "warp lane alloc ok");
        check_eq_u32("warp.off", off, expected_off);
        check(ptr == dev.base_ptr() + (off as u64), "warp lane ptr");
        check(off % 16u32 == 0u32, "warp lane align");
        expected_off = expected_off + lane_reqs[i]
    };
    check_eq_u32("arena.used_after_warp", arena.used_bytes(), expected_off);

    // 2. O(1) reset
    arena.reset();
    check_eq_u32("arena.used_after_reset", arena.used_bytes(), 0u32);

    // 3. 8 concurrent OS threads allocating & formatting GpuStrings in the arena
    let mut threads: Vec<u64> = Vec::with_capacity(8);
    let mut t = 0u32;
    while({ t < 8u32 }) {
        let tid = t;
        let d = dev;
        let h = unsafe { os_thread_spawn(fn() -> i64 {
            let mut ok_cnt = 0i64;
            let mut k = 0u32;
            while({ k < 32u32 }) {
                let mut s = unsafe { GpuString::new_in_arena_cpu(d, 48u32) };
                if(s.is_valid()) {
                    // "T=" -> 'T'=84, '='=61 => 84 + 61*256 = 15700
                    unsafe {
                        GpuString::push_ascii_u32_cpu(&mut s, 15700u32, 2u32);
                        GpuString::push_u32_dec_cpu(&mut s, tid);
                        GpuString::push_byte_cpu(&mut s, 44u8); // ','
                        GpuString::push_i32_dec_cpu(&mut s, 0i32 - ((tid * 100u32 + k) as i32));
                        GpuString::push_byte_cpu(&mut s, 44u8);
                        GpuString::push_f32_fixed_cpu(&mut s, 3.25f32, 2u32)
                    };
                    let got = unsafe { s.to_string_cpu() };
                    let want = "T=" + tid as i64 + "," + (0i64 - ((tid * 100u32 + k) as i64)) + ",3.25";
                    if(got.as_str() == want.as_str()) { ok_cnt = ok_cnt + 1i64 };
                };
                k = k + 1u32
            };
            ok_cnt
        }, 0usize) };
        Vec::push(&mut threads, h);
        t = t + 1u32
    };
    let mut total_ok = 0i64;
    for(0..threads.len()) { i => total_ok = total_ok + unsafe { os_thread_join(threads[i]) } };
    check(total_ok == 256i64, "all 8x32 concurrent GpuString arena allocations & formats match");

    // 4. OOM bounds check
    let (oom_ok, _, oom_ptr) = unsafe { dev.alloc_bytes_cpu(100000u32, 16u32) };
    check(not(oom_ok) and { oom_ptr == 0u64 }, "arena OOM returns (false, _, 0)");

    // 5. from_host_backing check (explicit linear `.free()` without defer)
    let raw_mem = unsafe { mem_alloc(512usize, 64usize) } as u64;
    let mut backed = unsafe { GpuArena::from_host_backing(raw_mem, raw_mem + 256u64, 256u32) };
    let (b_ok, b_off, b_ptr) = unsafe { backed.dev_view().alloc_bytes_cpu(32u32, 16u32) };
    backed.reset();
    let backed_after_reset = backed.used_bytes();
    backed.free();
    unsafe { mem_free(raw_mem as usize) };
    check(b_ok and { b_off == 0u32 } and { b_ptr == raw_mem }, "from_host_backing alloc");
    check_eq_u32("backed.reset", backed_after_reset, 0u32);

    println("  [live] GpuArena concurrent + warp-prefix + GpuString + reset + OOM OK")
}

// ---- Part B: Multi-threaded GpuSlab Lock-Free Alloc/Free/Reuse + GpuVecU32/F32 Growth ----
fn test_gpu_slab_and_vecs() / {Console, std::host::Process} {
    let slab = GpuSlab::new_cpu_backed(8u32, 32u32);
    defer slab.free();
    let dev = slab.dev_view();

    // 1. 8 concurrent OS threads doing alloc/write/verify/free/reuse cycles across all 7 size classes
    let mut threads: Vec<u64> = Vec::with_capacity(8);
    let mut t = 0u32;
    while({ t < 8u32 }) {
        let tid = t;
        let d = dev;
        let h = unsafe { os_thread_spawn(fn() -> i64 {
            let sizes = [24u32, 60u32, 120u32, 250u32, 500u32, 1000u32, 4000u32];
            let mut ok_ops = 0i64;
            let mut round = 0u32;
            while({ round < 40u32 }) {
                let mut ptrs: Vec<u64> = Vec::with_capacity(7);
                let mut ci = 0usize;
                while({ ci < 7usize }) {
                    let p = unsafe { d.alloc_cpu(sizes[ci], tid) };
                    if(p != 0u64) {
                        let tag = (tid * 1000u32 + round * 10u32 + (ci as u32)) as i64;
                        unsafe { ptr_write(p as usize, 32, tag) };
                        unsafe { ptr_write((p as usize) + (sizes[ci] as usize) - 4usize, 32, tag) }
                    };
                    Vec::push(&mut ptrs, p);
                    ci = ci + 1usize
                };
                ci = 0usize;
                while({ ci < 7usize }) {
                    let p = ptrs[ci];
                    if(p != 0u64) {
                        let tag = tid * 1000u32 + round * 10u32 + (ci as u32);
                        let v0 = unsafe { ptr_read<u32>(p as usize, -32) };
                        let v1 = unsafe { ptr_read<u32>((p as usize) + (sizes[ci] as usize) - 4usize, -32) };
                        if(v0 == tag and { v1 == tag }) { ok_ops = ok_ops + 1i64 };
                        unsafe { d.free_cpu(p) }
                    };
                    ci = ci + 1usize
                };
                round = round + 1u32
            };
            ok_ops
        }, 0usize) };
        Vec::push(&mut threads, h);
        t = t + 1u32
    };
    let mut total_ops = 0i64;
    for(0..threads.len()) { i => total_ops = total_ops + unsafe { os_thread_join(threads[i]) } };
    check(total_ops == 2240i64, "all 8x40x7 concurrent slab alloc/verify/free cycles succeeded without corruption");
    check_eq_u32("slab.zero_leaks_after_threads", slab.allocated_blocks_cpu(), 0u32);

    // 2. Oversized allocation (>4096B) returns 0
    check(unsafe { dev.alloc_cpu(8192u32, 0u32) } == 0u64, "slab >4096B returns 0");

    // 3. GpuVecU32 dynamic growth across ALL size classes (0 -> 8 -> 16 -> 32 -> 64 -> 128 -> 256 -> 1024!)
    let mut vu = GpuVecU32::new();
    let mut i = 0u32;
    while({ i < 600u32 }) {
        check(unsafe { GpuVecU32::push_cpu(&mut vu, dev, i * 7u32 + 3u32, 0u32) }, "GpuVecU32 push");
        i = i + 1u32
    };
    check_eq_u32("vu.len", vu.len(), 600u32);
    check_eq_u32("vu.cap", vu.cap(), 1024u32);
    check_eq_u32("vu.get(0)", unsafe { vu.get_cpu(0u32) }, 3u32);
    check_eq_u32("vu.get(599)", unsafe { vu.get_cpu(599u32) }, 599u32 * 7u32 + 3u32);
    unsafe { GpuVecU32::set_cpu(&mut vu, 123u32, 999999u32) };
    check_eq_u32("vu.set(123)", unsafe { vu.get_cpu(123u32) }, 999999u32);
    unsafe { vu.free_cpu(dev) };

    // 4. GpuVecF32 dynamic growth + free
    let mut vf = GpuVecF32::new();
    let mut j = 0u32;
    while({ j < 100u32 }) {
        check(unsafe { GpuVecF32::push_cpu(&mut vf, dev, (j as f32) * 0.5f32, 1u32) }, "GpuVecF32 push");
        j = j + 1u32
    };
    check_eq_u32("vf.len", vf.len(), 100u32);
    check(unsafe { vf.get_cpu(50u32) } == 25.0f32, "vf.get(50) == 25.0");
    unsafe { vf.free_cpu(dev) };

    check_eq_u32("slab.zero_leaks_after_vecs", slab.allocated_blocks_cpu(), 0u32);
    println("  [live] GpuSlab lock-free concurrent stress + GpuVecU32/GpuVecF32 growth OK")
}

// ---- Part C: Live Multi-Threaded HostcallServer under REAL `run_host` Effects ----
fn test_hostcall_real_os(tmp_dir: &str) / {Console, FileRead, FileWrite, Clock, std::host::Process} {
    let mut server = HostcallServer::new_cpu_backed(16u32);
    defer server.free();
    let ring = server.dev_ring();
    let arena = GpuArena::new_cpu_backed(65536u32);
    defer arena.free();
    let adev = arena.dev_view();

    // Prepare 4 file paths in `arena` before launching simulated GPU threads
    let mut path_ptrs: Vec<u64> = Vec::with_capacity(4);
    let mut path_lens: Vec<u32> = Vec::with_capacity(4);
    for(0..4) { i =>
        let mut ps = unsafe { GpuString::new_in_arena_cpu(adev, 128u32) };
        let ptxt = "" + tmp_dir + "/gpu_hc_" + i as i64 + ".txt";
        unsafe { GpuString::push_str_cpu(&mut ps, ptxt.as_str()) };
        Vec::push(&mut path_ptrs, ps.data_ptr());
        Vec::push(&mut path_lens, ps.len())
    };

    // Counter of finished workers so the last worker sends `HC_EXIT` cleanly
    let done_cnt = unsafe { mem_alloc(8usize, 8usize) };
    let mut workers: Vec<u64> = Vec::with_capacity(4);
    for(0..4) { wi =>
        let wid = wi as u32;
        let r = ring;
        let ad = adev;
        let pp = path_ptrs[wi];
        let pl = path_lens[wi];
        let dc = done_cnt;
        let h = unsafe { os_thread_spawn(fn() -> i64 {
            unsafe {
                // 1. Clock & Random & NOP
                let t0 = r.monotonic_ns_cpu();
                let rnd0 = r.random_u64_cpu();
                let rnd1 = r.random_u64_cpu();
                let echo = r.nop_cpu(1000u64 + (wid as u64));

                // 2. Println (str, u32, f32)
                let mut msg = GpuString::new_in_arena_cpu(ad, 64u32);
                GpuString::push_str_cpu(&mut msg, "real-hostcall worker ");
                GpuString::push_u32_dec_cpu(&mut msg, wid);
                r.println_str_cpu(&msg);
                r.println_u32_cpu(wid, 42u32 + wid);
                r.println_f32_cpu(wid, 1.5f32 + (wid as f32));

                // 3. File write + File read round-trip through real OS filesystem!
                let mut content = GpuString::new_in_arena_cpu(ad, 64u32);
                GpuString::push_str_cpu(&mut content, "hello-from-gpu-warp-");
                GpuString::push_u32_dec_cpu(&mut content, wid);
                let nw = r.write_file_cpu(pp, pl, content.data_ptr(), content.len());
                let (ok_rb, _, rbuf) = ad.alloc_bytes_cpu(64u32, 4u32);
                let nr = if(ok_rb) { r.read_file_cpu(pp, pl, rbuf, 64u32) } else { 0i64 - 1i64 };

                let mut read_back = GpuString::from_raw(rbuf, 64u32);
                if(nr > 0i64) { GpuString::set_len(&mut read_back, nr as u32) };
                let match_file = (nw == (content.len() as i64)) and { nr == nw }
                    and { read_back.to_string_cpu().as_str() == content.to_string_cpu().as_str() };

                let t1 = r.monotonic_ns_cpu();
                let all_good = (t0 > 0u64) and { t1 >= t0 } and { rnd0 != rnd1 }
                    and { echo == 1000u64 + (wid as u64) } and { match_file };

                let finished = atomic_rmw<u32>(1, ptr_mut_at<u32>(dc), 1u32, 3) + 1u32;
                if(finished == 4u32) { r.exit_cpu(0u32) };
                if(all_good) { 1i64 } else { 0i64 }
            }
        }, 0usize) };
        Vec::push(&mut workers, h)
    };

    // Host thread serves all GPU RPCs via real `run_host` effects until `HC_EXIT`!
    let served = server.serve_until_stop();
    let mut passed_workers = 0i64;
    for(0..workers.len()) { i => passed_workers = passed_workers + unsafe { os_thread_join(workers[i]) } };
    check(passed_workers == 4i64, "all 4 simulated GPU worker threads passed real run_host RPC checks");
    // 4 workers * 10 RPCs (clock, rand, rand, nop, println_str, println_u32, println_f32, write, read, clock) + 1 exit = 41
    check_eq_u32("real_os.served_count", served, 41u32);
    check_eq_u32("real_os.completed_count", server.completed_count(), 41u32);

    // Double-check files exist on host disk with exact contents
    for(0..4) { i =>
        let p = "" + tmp_dir + "/gpu_hc_" + i as i64 + ".txt";
        match(read_file(p)) {
            Ok(bs) =>
                let got = match(String::from_utf8(bs)) { Ok(s) => s, Err(_) => String::new() };
                let want = "hello-from-gpu-warp-" + i as i64;
                check_eq_str("disk_file", got.as_str(), want.as_str()),
            Err(_) => fail("expected GPU-written file on host disk")
        }
    };

    unsafe { mem_free(done_cnt) };
    println("  [live] HostcallServer + real run_host effects (4 concurrent threads, 41 RPCs) OK")
}

fn capture_stdout_arm(bytes: Vec<u8>, out: &mut Vec<String>) -> Result<usize, IoError> {
    let n = bytes.len();
    let s = match(String::from_utf8(bytes)) { Ok(t) => t, Err(_) => String::new() };
    Vec::push(out, s);
    Ok(n)
}
fn consume_stderr_arm(bytes: Vec<u8>) -> Result<usize, IoError> { Ok(bytes.len()) }
fn capture_line_arm(text: String, out: &mut Vec<String>) { Vec::push(out, text) }
fn vfs_write_arm(path: String, bytes: Vec<u8>, vp: &mut String, vd: &mut Vec<u8>) -> Result<(), IoError> {
    *vp = path;
    *vd = bytes;
    Ok(())
}
fn vfs_read_arm(path: String, vp: &String, vd: &Vec<u8>) -> Result<Vec<u8>, IoError> {
    if(path.as_str() == vp.as_str()) { Ok(clone(vd)) } else { Err(IoError { code: 2i64 }) }
}

// ---- Part D: Live Multi-Threaded HostcallServer under CUSTOM PURE GLORIOUS EFFECT HANDLER ----
fn test_hostcall_custom_handler() / {Console, std::host::Process} {
    let mut server = HostcallServer::new_cpu_backed(16u32);
    defer server.free();
    let ring = server.dev_ring();
    let arena = GpuArena::new_cpu_backed(16384u32);
    defer arena.free();
    let adev = arena.dev_view();

    let worker = unsafe { os_thread_spawn(fn() -> i64 {
        unsafe {
            let mut s1 = GpuString::new_in_arena_cpu(adev, 64u32);
            GpuString::push_str_cpu(&mut s1, "GPU_EFFECT_HELLO");
            ring.println_str_cpu(&s1);
            ring.println_u32_cpu(7u32, 1337u32);

            let t0 = ring.monotonic_ns_cpu();
            let t1 = ring.monotonic_ns_cpu();

            let mut path = GpuString::new_in_arena_cpu(adev, 32u32);
            GpuString::push_str_cpu(&mut path, "virtual://tensor.bin");
            let mut data = GpuString::new_in_arena_cpu(adev, 32u32);
            GpuString::push_str_cpu(&mut data, "PURE_EFFECT_PAYLOAD");
            let nw = ring.write_file_cpu(path.data_ptr(), path.len(), data.data_ptr(), data.len());

            let (ok_rb, _, rbuf) = adev.alloc_bytes_cpu(64u32, 4u32);
            let nr = if(ok_rb) { ring.read_file_cpu(path.data_ptr(), path.len(), rbuf, 64u32) } else { 0i64 - 1i64 };
            let mut got = GpuString::from_raw(rbuf, 64u32);
            if(nr > 0i64) { GpuString::set_len(&mut got, nr as u32) };

            ring.exit_cpu(0u32);

            let ok = (t0 == 1000000000u64) and { t1 == 1000001000u64 }
                and { nw == 19i64 } and { nr == 19i64 }
                and { got.to_string_cpu().as_str() == "PURE_EFFECT_PAYLOAD" };
            if(ok) { 1i64 } else { 0i64 }
        }
    }, 0usize) };

    // Pure in-memory Glorious algebraic effect handler capturing Console, Clock, FileWrite & FileRead!
    let mut captured_stdout: Vec<String> = Vec::new();
    let mut vfs_path = String::new();
    let mut vfs_data: Vec<u8> = Vec::new();
    let mut clock_ticks = 0i64;

    let served = handle {
        server.serve_until_stop()
    }() {
        write_stdout(bytes, k) => let r = capture_stdout_arm(bytes, &mut captured_stdout); k(r),
        write_stderr(bytes, k) => let r = consume_stderr_arm(bytes); k(r),
        read_stdin(_most, k) => k(Ok(Vec::new())),
        write_line(text, k) => capture_line_arm(text, &mut captured_stdout); k(()),
        write_value(_w, k) => k(()),
        now(k) => k(1000000000i64),
        monotonic(k) =>
            let t = 1000000000i64 + clock_ticks * 1000i64;
            clock_ticks = clock_ticks + 1i64;
            k(t),
        write_file(path, bytes, k) => let r = vfs_write_arm(path, bytes, &mut vfs_path, &mut vfs_data); k(r),
        write_file_atomic(path, bytes, k) => let r = vfs_write_arm(path, bytes, &mut vfs_path, &mut vfs_data); k(r),
        read_file(path, k) => let r = vfs_read_arm(path, &vfs_path, &vfs_data); k(r),
        x => x
    };

    let worker_ok = unsafe { os_thread_join(worker) };
    check(worker_ok == 1i64, "custom pure effect handler worker verified clock + virtual FS roundtrip");
    check_eq_u32("custom_handler.served", served, 7u32);
    check_eq_u32("custom_handler.stdout_lines", captured_stdout.len() as u32, 2u32);
    check_eq_str("custom_handler.line0", captured_stdout[0].as_str(), "GPU_EFFECT_HELLO\n");
    check_eq_str("custom_handler.line1", captured_stdout[1].as_str(), "[gpu#7] 1337\n");
    check_eq_str("custom_handler.vfs_path", vfs_path.as_str(), "virtual://tensor.bin");

    println("  [live] HostcallServer + custom pure Glorious effect handler (zero OS syscalls!) OK")
}

fn main() {
    run_host({
        let tmp_dir = match(std::host::env(String::from("GPUOS_TMP"))) {
            Ok(Some(s)) => s,
            _ => String::from("/tmp")
        };
        test_gpu_arena();
        test_gpu_slab_and_vecs();
        test_hostcall_real_os(tmp_dir.as_str());
        test_hostcall_custom_handler();
        println("ALL_GPU_OS_LIVE_CPU_TESTS_PASSED")
    })
}
EOF

"$G" native "$TMP/test_gpu_os_live.glorious" --library "$L" -o "$TMP/test_gpu_os_live"
GPUOS_TMP="$TMP" timeout 30 "$TMP/test_gpu_os_live" | tee "$TMP/live.out"
grep -q "ALL_GPU_OS_LIVE_CPU_TESTS_PASSED" "$TMP/live.out"
ok "live multi-threaded CPU tests (GpuArena + GpuSlab + GpuVec + HostcallServer via run_host AND custom pure effect handler)"

echo "=== GPU STD OS VERIFICATION PASSED ($pass_count checks, 100% CPU-ONLY!) ==="
