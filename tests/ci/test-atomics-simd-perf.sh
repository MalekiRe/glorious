#!/usr/bin/env bash
# Regression & performance CI test for:
#   - Strike #1: Zero glo3_flush()/fflush(NULL) around atomics/intrinsics/futexes,
#                and native LLVM `cmpxchg` lowering for all `glo_intr_atomic_cas_*`
#                (both constant and dynamic memory orderings).
#   - Strike #7: Natural `align N` typed loads/stores on slice/Vec/struct accesses
#                (no `align 1` on i32/i64), redundant slice bounds-check elimination,
#                and LLVM `<4 x i32>` SIMD auto-vectorization for tight wrapping loops.
#   - Runtime correctness: exhaustive atomic CAS/load/store/swap/RMW/fence across all
#                types and orderings + multi-threaded Arc<Mutex<i64>> & Arc<RwLock<i64>>
#                stress + checked arithmetic overflow semantics preservation.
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
    elif command -v glorious2-base >/dev/null 2>&1; then
        command -v glorious2-base
    else
        printf '%s\n' "$root/build/bootstrap/glorious2"
    fi
}

G=$(find_glorious)
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
if [ ! -f "$rt" ] && [ -f /home/malek/Projects/grandiose-lower/compiler/runtime/libglorious_rt.a ]; then
    rt=/home/malek/Projects/grandiose-lower/compiler/runtime/libglorious_rt.a
fi

export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"
export SKIP_GPU=1

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glo-atomics-simd-XXXXXX")
trap 'rm -rf "$tmp"' EXIT

pass=0
fail=0
ok()  { pass=$((pass + 1)); printf '  PASS  %s\n' "$1"; }
bad() { fail=$((fail + 1)); printf '  FAIL  %s\n' "$1" >&2; }

echo "=== test-atomics-simd-perf ($G) ==="

# ------------------------------------------------------------------
# 1. LLVM IR audit: Mutex::lock/unlock + AtomicU32::compare_exchange
#    -> 0 glo3_flush, 0 fflush, 0 @glo_intr_atomic_*, native cmpxchg + load atomic + atomicrmw
# ------------------------------------------------------------------
cat > "$tmp/mutex_atomic_ir.glorious" << 'EOF'
use std::sync::{Mutex};
use std::atomic::{AtomicU32, Ordering};

#[inline(never)]
fn lock_inc(m: &Mutex<i64>) -> i64 {
    let mut g = m.lock();
    let v = *g.get() + 1;
    *g.get_mut() = v;
    g.unlock();
    v
}

#[inline(never)]
fn cas_u32_dyn(a: &AtomicU32, cur: u32, nxt: u32, s: Ordering, f: Ordering) -> u32 {
    match(a.compare_exchange(cur, nxt, s, f)) {
        Ok(v) => v,
        Err(v) => v
    }
}

fn main() -> i64 {
    let m = Mutex::new(41i64);
    let r1 = lock_inc(&m);
    let a = AtomicU32::new(10u32);
    let r2 = cas_u32_dyn(&a, 10u32, 20u32, Ordering::AcqRel, Ordering::Acquire);
    r1 + (r2 as i64)
}
EOF

ulimit -c 0
nice -n 19 ionice -c 3 "$G" ir "$tmp/mutex_atomic_ir.glorious" -o "$tmp/mutex_atomic_ir.bc" --library "$lib"
if opt -passes=verify -disable-output "$tmp/mutex_atomic_ir.bc"; then
    ok "opt -passes=verify mutex_atomic_ir.bc"
else
    bad "opt -passes=verify mutex_atomic_ir.bc"
fi
opt -mtriple=x86_64-unknown-linux-gnu -O3 -S "$tmp/mutex_atomic_ir.bc" -o "$tmp/mutex_atomic_ir.opt.ll"

if ! grep -q 'call .*@glo3_flush' "$tmp/mutex_atomic_ir.opt.ll"; then
    ok "mutex+atomic: 0 glo3_flush calls"
else
    bad "mutex+atomic: unexpected glo3_flush call in IR"
fi

if ! grep -q 'call .*@fflush' "$tmp/mutex_atomic_ir.opt.ll"; then
    ok "mutex+atomic: 0 fflush calls"
else
    bad "mutex+atomic: unexpected fflush call in IR"
fi

if ! grep -q 'glo_intr_atomic' "$tmp/mutex_atomic_ir.opt.ll"; then
    ok "mutex+atomic: 0 @glo_intr_atomic_* external calls"
else
    bad "mutex+atomic: unexpected @glo_intr_atomic_* call in IR"
fi

if grep -q 'cmpxchg ' "$tmp/mutex_atomic_ir.opt.ll"; then
    ok "mutex+atomic: native LLVM cmpxchg emitted"
else
    bad "mutex+atomic: expected native LLVM cmpxchg"
fi

if grep -q 'load atomic ' "$tmp/mutex_atomic_ir.opt.ll"; then
    ok "mutex+atomic: native LLVM load atomic emitted"
else
    bad "mutex+atomic: expected native LLVM load atomic"
fi

if grep -q 'atomicrmw ' "$tmp/mutex_atomic_ir.opt.ll"; then
    ok "mutex+atomic: native LLVM atomicrmw emitted"
else
    bad "mutex+atomic: expected native LLVM atomicrmw"
fi

# ------------------------------------------------------------------
# 2. LLVM IR audit: aligned loads (align 4 / align 8, 0 align 1) +
#    bounds check elimination + <4 x i32> SIMD auto-vectorization
# ------------------------------------------------------------------
cat > "$tmp/simd_dot_ir.glorious" << 'EOF'
#[inline(never)]
fn dot_i32_wrap(a: &[i32], b: &[i32]) -> i32 {
    let n = if(a.len() < b.len()) { a.len() } else { b.len() };
    let mut sum: i32 = 0i32;
    let mut i: usize = 0;
    while({ i < n }) {
        sum = i32::wrapping_add(sum, i32::wrapping_mul(a[i], b[i]));
        i = i + 1
    };
    sum
}

#[inline(never)]
fn dot_i64_wrap(a: &[i64], b: &[i64]) -> i64 {
    let n = if(a.len() < b.len()) { a.len() } else { b.len() };
    let mut sum: i64 = 0;
    let mut i: usize = 0;
    while({ i < n }) {
        sum = i64::wrapping_add(sum, i64::wrapping_mul(a[i], b[i]));
        i = i + 1
    };
    sum
}

fn main() -> i64 {
    let mut a32: Vec<i32> = Vec::with_capacity(64);
    let mut b32: Vec<i32> = Vec::with_capacity(64);
    let mut a64: Vec<i64> = Vec::with_capacity(64);
    let mut b64: Vec<i64> = Vec::with_capacity(64);
    let mut i: usize = 0;
    while({ i < 64 }) {
        a32.push((i as i32) + 1i32);
        b32.push((i as i32) * 2i32 - 3i32);
        a64.push((i as i64) + 1);
        b64.push((i as i64) * 2 - 3);
        i = i + 1
    };
    let s32 = dot_i32_wrap(a32.as_slice(), b32.as_slice());
    let s64 = dot_i64_wrap(a64.as_slice(), b64.as_slice());
    (s32 as i64) + s64
}
EOF

nice -n 19 ionice -c 3 "$G" ir "$tmp/simd_dot_ir.glorious" -o "$tmp/simd_dot_ir.bc" --library "$lib"
if opt -passes=verify -disable-output "$tmp/simd_dot_ir.bc"; then
    ok "opt -passes=verify simd_dot_ir.bc"
else
    bad "opt -passes=verify simd_dot_ir.bc"
fi
opt -mtriple=x86_64-unknown-linux-gnu -O3 -S "$tmp/simd_dot_ir.bc" -o "$tmp/simd_dot_ir.opt.ll"

# Extract dot_i32_wrap (noundef i32 with 4 i64 params) and dot_i64_wrap (noundef i64 with 4 i64 params)
awk '/define internal fastcc noundef i32 @__glo_fn_[0-9]+\(i64 noundef %0, i64 noundef %1, i64 noundef %2, i64 noundef %3\)/,/^}/' "$tmp/simd_dot_ir.opt.ll" > "$tmp/dot32.ll"
awk '/define internal fastcc noundef i64 @__glo_fn_[0-9]+\(i64 noundef %0, i64 noundef %1, i64 noundef %2, i64 noundef %3\)/,/^}/' "$tmp/simd_dot_ir.opt.ll" > "$tmp/dot64.ll"

if [ -s "$tmp/dot32.ll" ] && ! grep -q 'align 1' "$tmp/dot32.ll" && grep -q 'align 4' "$tmp/dot32.ll"; then
    ok "dot_i32_wrap: aligned loads (align 4, zero align 1)"
else
    bad "dot_i32_wrap: expected align 4 and zero align 1"
fi

if [ -s "$tmp/dot32.ll" ] && grep -q '<4 x i32>' "$tmp/dot32.ll"; then
    ok "dot_i32_wrap: auto-vectorized to <4 x i32> SIMD"
else
    bad "dot_i32_wrap: expected <4 x i32> SIMD vectorization"
fi

if [ -s "$tmp/dot32.ll" ] && ! grep -q 'call fastcc void @__glo_fn_' "$tmp/dot32.ll"; then
    ok "dot_i32_wrap: redundant slice bounds checks eliminated"
else
    bad "dot_i32_wrap: unexpected bounds-check panic call remained"
fi

if [ -s "$tmp/dot64.ll" ] && ! grep -q 'align 1' "$tmp/dot64.ll" && grep -q 'align 8' "$tmp/dot64.ll"; then
    ok "dot_i64_wrap: aligned loads (align 8, zero align 1)"
else
    bad "dot_i64_wrap: expected align 8 and zero align 1"
fi

if [ -s "$tmp/dot64.ll" ] && ! grep -q 'call fastcc void @__glo_fn_' "$tmp/dot64.ll"; then
    ok "dot_i64_wrap: redundant slice bounds checks eliminated"
else
    bad "dot_i64_wrap: unexpected bounds-check panic call remained"
fi

# Verify runtime output of simd_dot_ir
nice -n 19 ionice -c 3 "$G" native "$tmp/simd_dot_ir.glorious" -o "$tmp/simd_dot_ir.bin" --library "$lib" >/dev/null
got_dot=$(timeout 30s "$tmp/simd_dot_ir.bin")
# sum_{i=0..63} (i+1)*(2*i - 3) = 2*sum(i^2) - sum(i) - 3*64 = 2*85344 - 2016 - 192 = 168480; 2*168480 = 336960
if [ "$got_dot" = "336960" ]; then
    ok "simd_dot_ir native runtime checksum ($got_dot)"
else
    bad "simd_dot_ir expected 336960, got '$got_dot'"
fi

# ------------------------------------------------------------------
# 3. Runtime correctness: exhaustive atomics (all types, ops, dynamic orderings)
#    + multi-threaded Arc<Mutex<i64>> & Arc<RwLock<i64>> stress
# ------------------------------------------------------------------
cat > "$tmp/atomics_runtime.glorious" << 'EOF'
use std::atomic::{AtomicBool, AtomicI32, AtomicU32, AtomicI64, AtomicU64, AtomicUsize, Ordering, fence};
use std::sync::{Arc, Mutex, RwLock};
use std::thread::{spawn_os, join_os};
use std::host::{run_host};

#[inline(never)]
fn ord_from_idx(k: i64) -> Ordering {
    if(k == 0) { Ordering::Relaxed }
    else if(k == 1) { Ordering::Acquire }
    else if(k == 2) { Ordering::Release }
    else if(k == 3) { Ordering::AcqRel }
    else { Ordering::SeqCst }
}

fn mutex_worker(c: Arc<Mutex<i64>>) -> i64 {
    let mut i: i64 = 0;
    while({ i < 50000 }) {
        let mut g = c.as_ref().lock();
        *g.get_mut() = *g.get() + 1;
        g.unlock();
        i = i + 1
    };
    0
}

fn rw_reader(r: Arc<RwLock<i64>>) -> i64 {
    let mut s: i64 = 0;
    let mut i: i64 = 0;
    while({ i < 50000 }) {
        let g = r.as_ref().read();
        s = i64::wrapping_add(s, *g.get());
        g.unlock();
        i = i + 1
    };
    s
}

fn rw_writer(w: Arc<RwLock<i64>>) -> i64 {
    let mut i: i64 = 0;
    while({ i < 2000 }) {
        let mut g = w.as_ref().write();
        *g.get_mut() = *g.get() + 1;
        g.unlock();
        i = i + 1
    };
    0
}

fn chk(ok: Bool, msg: &str) {
    if(not(ok)) { abort(msg) };
}

fn main() {
    run_host({
        // 1. AtomicBool
        let ab = AtomicBool::new(false);
        chk(not(ab.load(Ordering::Acquire)), "ab init");
        ab.store(true, Ordering::Release);
        chk(ab.load(Ordering::SeqCst), "ab store");
        chk(ab.swap(false, Ordering::AcqRel), "ab swap");
        chk(match(ab.compare_exchange(false, true, Ordering::AcqRel, Ordering::Relaxed)) { Ok(v) => not(v), Err(_) => false }, "ab cas ok");
        chk(match(ab.compare_exchange(false, false, Ordering::SeqCst, Ordering::Acquire)) { Ok(_) => false, Err(v) => v }, "ab cas err");
        chk(ab.fetch_xor(true, Ordering::Relaxed), "ab xor");
        chk(not(ab.load(Ordering::Relaxed)), "ab after xor");

        // 2. AtomicU32: dynamic ordering matrix (all 5x5 success x failure pairs!)
        let au32 = AtomicU32::new(0u32);
        let mut si: i64 = 0;
        let mut cur: u32 = 0u32;
        while({ si < 5 }) {
            let mut fi: i64 = 0;
            while({ fi < 5 }) {
                let so = ord_from_idx(si);
                let fo = ord_from_idx(fi);
                let nxt = cur + 1u32;
                let ok_r = au32.compare_exchange(cur, nxt, so, fo);
                chk(match(ok_r) { Ok(v) => v == cur, Err(_) => false }, "au32 dyn cas ok");
                let err_r = au32.compare_exchange(cur, nxt + 10u32, so, fo);
                chk(match(err_r) { Ok(_) => false, Err(v) => v == nxt }, "au32 dyn cas err");
                cur = nxt;
                fi = fi + 1
            };
            si = si + 1
        };
        chk(au32.load(Ordering::SeqCst) == 25u32, "au32 25 cas");

        // 3. AtomicI32 signed min/max/add/sub/and/or/xor
        let ai32 = AtomicI32::new(-10i32);
        chk(ai32.fetch_add(15i32, Ordering::AcqRel) == -10i32, "ai32 add");
        chk(ai32.fetch_sub(2i32, Ordering::Relaxed) == 5i32, "ai32 sub");
        chk(ai32.fetch_max(20i32, Ordering::SeqCst) == 3i32, "ai32 max");
        chk(ai32.fetch_min(-5i32, Ordering::SeqCst) == 20i32, "ai32 min");
        chk(ai32.load(Ordering::Acquire) == -5i32, "ai32 final");

        // 4. AtomicI64, AtomicU64, AtomicUsize
        let ai64 = AtomicI64::new(100);
        chk(ai64.fetch_add(50, Ordering::Relaxed) == 100, "ai64 add");
        chk(match(ai64.compare_exchange_weak(150, 200, Ordering::Release, Ordering::Relaxed)) { Ok(v) => v == 150, Err(v) => v == 150 }, "ai64 cas_w");
        let au64 = AtomicU64::new(7u64);
        chk(au64.fetch_or(8u64, Ordering::AcqRel) == 7u64, "au64 or");
        chk(au64.fetch_and(10u64, Ordering::AcqRel) == 15u64, "au64 and");
        chk(au64.load(Ordering::Acquire) == 10u64, "au64 load");
        let aus = AtomicUsize::new(1usize);
        chk(match(aus.compare_exchange(1usize, 99usize, Ordering::SeqCst, Ordering::SeqCst)) { Ok(v) => v == 1usize, Err(_) => false }, "aus cas");
        fence(Ordering::SeqCst);

        // 5. 4-thread Arc<Mutex<i64>> stress (4 x 50k = 200,000)
        let m = Arc::new(Mutex::new(0i64));
        let m1 = m.clone(); let m2 = m.clone(); let m3 = m.clone(); let m4 = m.clone();
        let h1 = spawn_os(fn() -> i64 { mutex_worker(m1) });
        let h2 = spawn_os(fn() -> i64 { mutex_worker(m2) });
        let h3 = spawn_os(fn() -> i64 { mutex_worker(m3) });
        let h4 = spawn_os(fn() -> i64 { mutex_worker(m4) });
        discard(join_os(h1)); discard(join_os(h2)); discard(join_os(h3)); discard(join_os(h4));
        let gm = m.as_ref().lock();
        let mv = *gm.get();
        gm.unlock();
        chk(mv == 200000, "mutex 4x50k");

        // 6. 4R+1W Arc<RwLock<i64>> stress
        let rw = Arc::new(RwLock::new(1i64));
        let r1 = rw.clone(); let r2 = rw.clone(); let r3 = rw.clone(); let r4 = rw.clone(); let w1 = rw.clone();
        let hr1 = spawn_os(fn() -> i64 { rw_reader(r1) });
        let hr2 = spawn_os(fn() -> i64 { rw_reader(r2) });
        let hr3 = spawn_os(fn() -> i64 { rw_reader(r3) });
        let hr4 = spawn_os(fn() -> i64 { rw_reader(r4) });
        let hw1 = spawn_os(fn() -> i64 { rw_writer(w1) });
        discard(join_os(hw1));
        let s = join_os(hr1) + join_os(hr2) + join_os(hr3) + join_os(hr4);
        let grw = rw.as_ref().read();
        let rwv = *grw.get();
        grw.unlock();
        chk(rwv == 2001, "rwlock final");
        chk(s > 0, "rwlock reader sum");

        println("ATOMICS_AND_SYNC_OK")
    })
}
EOF

nice -n 19 ionice -c 3 "$G" native "$tmp/atomics_runtime.glorious" -o "$tmp/atomics_runtime.bin" --library "$lib" >/dev/null
got_rt=$(timeout 30s "$tmp/atomics_runtime.bin")
if [ "$got_rt" = "ATOMICS_AND_SYNC_OK" ]; then
    ok "atomics exhaustive + 4T Mutex + 5T RwLock stress"
else
    bad "atomics runtime failed: got '$got_rt'"
fi

# ------------------------------------------------------------------
# 4. Preserve exact checked overflow semantics on default i32 arithmetic
# ------------------------------------------------------------------
cat > "$tmp/checked_ovf.glorious" << 'EOF'
#[inline(never)]
fn add_checked(a: &[i32]) -> i32 {
    let mut sum: i32 = 2147483640i32;
    let mut i: usize = 0;
    while({ i < a.len() }) {
        sum = sum + a[i];
        i = i + 1
    };
    sum
}
fn main() -> i64 {
    let mut v: Vec<i32> = Vec::with_capacity(4);
    v.push(5i32);
    v.push(10i32);
    add_checked(v.as_slice()) as i64
}
EOF

nice -n 19 ionice -c 3 "$G" native "$tmp/checked_ovf.glorious" -o "$tmp/checked_ovf.bin" --library "$lib" >/dev/null
set +e
timeout 30s "$tmp/checked_ovf.bin" >/dev/null 2>&1
ovf_rc=$?
set -e
if [ "$ovf_rc" -ne 0 ] && [ "$ovf_rc" -ne 124 ]; then
    ok "default checked i32 overflow still traps cleanly (rc=$ovf_rc)"
else
    bad "default checked i32 overflow did not trap (rc=$ovf_rc)"
fi

echo "=== test-atomics-simd-perf: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
