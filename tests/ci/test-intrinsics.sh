#!/bin/sh
# Comprehensive test suite for Glorious core systems intrinsics:
#   - std::atomic (multi-threaded OS thread contention + CAS spinlock + all types/ops)
#   - std::ptr    (volatile, truly odd-address unaligned, bulk memcpy/memmove/memset/memcmp, arithmetic, drop_in_place)
#   - std::mem    (linear-sound MaybeUninit<T>, unsafe forget<T>, size_of/align_of, transmute_copy, negative linearity checks)
#   - std::hint   (likely, unlikely, assume, black_box, prefetch_read/write, spin_loop)
#   - std::bits   (ctz, clz, popcnt, bswap, endian, rotl/rotr, bit_reverse, 128-bit widening_mul, carrying_add, borrowing_sub, saturating, next_power_of_two)
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
G=${GLORIOUS:-${GLORIOUS2:-/home/malek/.local/bin/glorious2-base}}
if [ ! -x "$G" ] && [ -x "$root/build/bootstrap/glorious2" ]; then
    G="$root/build/bootstrap/glorious2"
fi
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}

if [ ! -x "$G" ]; then
    echo "FAIL: no compiler found at $G" >&2
    exit 1
fi

if [ ! -f "$rt" ]; then
    echo "Building runtime $rt..."
    GLORIOUSC="$G" GLORIOUS_LIBRARY="$lib" sh "$root/compiler/runtime/build.sh" "$rt"
fi

export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-intr-suite-XXXXXX")
trap 'rm -rf "$work"' EXIT

pass_count=0
fail_count=0

run_test() {
    name=$1
    src=$2
    expected=$3
    bin="$work/$name"
    if ! "$G" native "$src" -o "$bin" --library "$lib" >"$work/$name.comp.out" 2>"$work/$name.comp.err"; then
        echo "FAIL [compile]: $name"
        cat "$work/$name.comp.err"
        fail_count=$((fail_count + 1))
        return 0
    fi
    if ! timeout 30 "$bin" >"$work/$name.run.out" 2>"$work/$name.run.err"; then
        echo "FAIL [run]: $name"
        cat "$work/$name.run.err"
        fail_count=$((fail_count + 1))
        return 0
    fi
    printf '%s\n' "$expected" > "$work/$name.expect"
    if ! cmp -s "$work/$name.expect" "$work/$name.run.out"; then
        echo "FAIL [expect]: $name"
        diff -u "$work/$name.expect" "$work/$name.run.out" || true
        fail_count=$((fail_count + 1))
        return 0
    fi
    echo "PASS: $name"
    pass_count=$((pass_count + 1))
}

run_reject_test() {
    name=$1
    src=$2
    if "$G" check "$src" --library "$lib" >"$work/$name.out" 2>"$work/$name.err"; then
        echo "FAIL [expected compile rejection]: $name (unexpectedly accepted!)"
        fail_count=$((fail_count + 1))
    else
        echo "PASS [rejected as required]: $name"
        pass_count=$((pass_count + 1))
    fi
}

# ============================================================================
# 1. std::atomic — multi-threaded OS contention + CAS spinlock + all ops
# ============================================================================
cat > "$work/test_atomic.glorious" << 'EOF'
use std::atomic::{
    Ordering, AtomicI32, AtomicI64, AtomicU32, AtomicU64, AtomicUsize, AtomicBool,
    fence, compiler_fence,
    atomic_load_u64, atomic_store_u64, atomic_cas_u64, atomic_fetch_add_u64,
    atomic_fetch_sub_u64, atomic_fetch_max_i64, atomic_fetch_min_i64,
};
use std::ptr::{Ptr, PtrMut, ptr, ptr_mut, as_ref, as_mut, addr, addr_mut};
use std::hint::{spin_loop};

fn check(cond: Bool, msg: &str) {
    if(not cond) { abort(msg) } else { () }
}

fn test_scalar_atomics() {
    // AtomicI32 (including signed negative min/max)
    let ai32 = AtomicI32::new(10i32);
    check(ai32.load(Ordering::SeqCst) == 10i32, "ai32 init");
    check(ai32.fetch_add(-25i32, Ordering::AcqRel) == 10i32, "ai32 fetch_add");
    check(ai32.load(Ordering::Acquire) == -15i32, "ai32 after add");
    check(ai32.fetch_sub(5i32, Ordering::Release) == -15i32, "ai32 fetch_sub");
    check(ai32.load(Ordering::Relaxed) == -20i32, "ai32 after sub");
    check(ai32.fetch_min(-50i32, Ordering::SeqCst) == -20i32, "ai32 fetch_min");
    check(ai32.load(Ordering::SeqCst) == -50i32, "ai32 after min");
    check(ai32.fetch_max(-10i32, Ordering::SeqCst) == -50i32, "ai32 fetch_max");
    check(ai32.load(Ordering::SeqCst) == -10i32, "ai32 after max");
    check(ai32.swap(0x0Fi32, Ordering::AcqRel) == -10i32, "ai32 swap");
    check(ai32.fetch_or(0xF0i32, Ordering::SeqCst) == 0x0Fi32, "ai32 or");
    check(ai32.fetch_and(0x3Ci32, Ordering::SeqCst) == 0xFFi32, "ai32 and");
    check(ai32.fetch_xor(0x0Fi32, Ordering::SeqCst) == 0x3Ci32, "ai32 xor");
    check(ai32.into_inner() == 0x33i32, "ai32 into_inner");

    // AtomicI64
    let ai64 = AtomicI64::new(-100i64);
    check(ai64.fetch_max(-50i64, Ordering::SeqCst) == -100i64, "ai64 max");
    check(ai64.fetch_min(-200i64, Ordering::SeqCst) == -50i64, "ai64 min");
    check(ai64.fetch_add(250i64, Ordering::SeqCst) == -200i64, "ai64 add");
    match(ai64.compare_exchange(50i64, 77i64, Ordering::SeqCst, Ordering::Acquire)) {
        Ok(old) => check(old == 50i64, "ai64 cas ok"),
        Err(_) => abort("ai64 cas should succeed"),
    };
    match(ai64.compare_exchange(50i64, 88i64, Ordering::SeqCst, Ordering::Relaxed)) {
        Ok(_) => abort("ai64 cas should fail"),
        Err(actual) => check(actual == 77i64, "ai64 cas err actual"),
    };

    // AtomicU32
    let au32 = AtomicU32::new(100u32);
    check(au32.fetch_sub(40u32, Ordering::SeqCst) == 100u32, "au32 sub");
    check(au32.fetch_max(200u32, Ordering::SeqCst) == 60u32, "au32 max");
    check(au32.fetch_min(150u32, Ordering::SeqCst) == 200u32, "au32 min");
    check(au32.load(Ordering::SeqCst) == 150u32, "au32 final");

    // AtomicUsize
    let aus = AtomicUsize::new(1024usize);
    check(aus.fetch_add(256usize, Ordering::AcqRel) == 1024usize, "aus add");
    check(aus.swap(4096usize, Ordering::SeqCst) == 1280usize, "aus swap");
    check(aus.load(Ordering::Acquire) == 4096usize, "aus load");

    // AtomicBool
    let ab = AtomicBool::new(false);
    check(not ab.load(Ordering::Acquire), "ab init");
    check(not ab.fetch_or(true, Ordering::SeqCst), "ab or");
    check(ab.load(Ordering::Acquire), "ab after or");
    check(ab.fetch_xor(true, Ordering::SeqCst), "ab xor");
    check(not ab.load(Ordering::Acquire), "ab after xor");
    ab.store(true, Ordering::Release);
    check(ab.fetch_and(false, Ordering::SeqCst), "ab and");
    check(not ab.into_inner(), "ab into_inner");

    // Raw address atomic helpers
    let mut raw_u64: u64 = 10u64;
    let raw_addr = addr_mut(ptr_mut(&mut raw_u64));
    unsafe {
        check(atomic_load_u64(raw_addr, Ordering::Acquire) == 10u64, "raw load");
        atomic_store_u64(raw_addr, 20u64, Ordering::Release);
        check(atomic_fetch_add_u64(raw_addr, 5u64, Ordering::AcqRel) == 20u64, "raw add");
        check(atomic_fetch_sub_u64(raw_addr, 3u64, Ordering::AcqRel) == 25u64, "raw sub");
        match(atomic_cas_u64(raw_addr, 22u64, 99u64, Ordering::SeqCst, Ordering::Acquire)) {
            Ok(v) => check(v == 22u64, "raw cas ok"),
            Err(_) => abort("raw cas failed"),
        };
        check(atomic_load_u64(raw_addr, Ordering::SeqCst) == 99u64, "raw after cas");
    };

    let mut raw_i64: i64 = -5i64;
    let raw_iaddr = addr_mut(ptr_mut(&mut raw_i64));
    unsafe {
        check(atomic_fetch_max_i64(raw_iaddr, 12i64, Ordering::SeqCst) == -5i64, "raw max");
        check(atomic_fetch_min_i64(raw_iaddr, -30i64, Ordering::SeqCst) == 12i64, "raw min");
        check(raw_i64 == -30i64, "raw i64 final");
    };

    fence(Ordering::SeqCst);
    fence(Ordering::AcqRel);
    compiler_fence(Ordering::SeqCst);
    compiler_fence(Ordering::Acquire);
    compiler_fence(Ordering::Release);
}

fn spin_lock(flag: &AtomicBool) {
    let mut locked = false;
    while({ not locked }) {
        match(flag.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)) {
            Ok(_) => locked = true,
            Err(_) => while({ flag.load(Ordering::Relaxed) }) { spin_loop() },
        }
    }
}

fn spin_unlock(flag: &AtomicBool) {
    flag.store(false, Ordering::Release)
}

fn test_multithreaded_contention() -> (u64, i64) {
    // 1. 4 OS threads x 100,000 fetch_add = exact 400,000
    let counter = AtomicU64::new(0u64);
    let c_ptr: Ptr<AtomicU64> = ptr(&counter);

    let mut tids: [u64; 4] = [0u64, 0u64, 0u64, 0u64];
    let mut i = 0usize;
    while({ i < 4usize }) {
        let p = c_ptr;
        tids[i] = unsafe {
            os_thread_spawn(fn() -> i64 {
                let a: &AtomicU64 = unsafe { as_ref(p) };
                let mut k = 0i64;
                while({ k < 100000 }) {
                    let _ = a.fetch_add(1u64, Ordering::Relaxed);
                    k = k + 1
                };
                0
            }, 0usize)
        };
        i = i + 1usize
    };
    i = 0usize;
    while({ i < 4usize }) {
        let _ = unsafe { os_thread_join(tids[i]) };
        i = i + 1usize
    };
    let total_atomic = counter.load(Ordering::SeqCst);

    // 2. 4 OS threads x 25,000 increments protected by CAS spinlock = exact 100,000
    let lock_flag = AtomicBool::new(false);
    let mut shared_val: i64 = 0;
    let l_ptr: Ptr<AtomicBool> = ptr(&lock_flag);
    let v_ptr: PtrMut<i64> = ptr_mut(&mut shared_val);

    i = 0usize;
    while({ i < 4usize }) {
        let lp = l_ptr;
        let vp = v_ptr;
        tids[i] = unsafe {
            os_thread_spawn(fn() -> i64 {
                let lk: &AtomicBool = unsafe { as_ref(lp) };
                let mut k = 0i64;
                while({ k < 25000 }) {
                    spin_lock(lk);
                    unsafe {
                        let r = as_mut(vp);
                        *r = *r + 1;
                    };
                    spin_unlock(lk);
                    k = k + 1
                };
                0
            }, 0usize)
        };
        i = i + 1usize
    };
    i = 0usize;
    while({ i < 4usize }) {
        let _ = unsafe { os_thread_join(tids[i]) };
        i = i + 1usize
    };

    (total_atomic, shared_val)
}

fn main() / {Console} {
    test_scalar_atomics();
    let (a_tot, s_tot) = test_multithreaded_contention();
    check(a_tot == 400000u64, "atomic contention mismatch");
    check(s_tot == 100000, "spinlock contention mismatch");
    say(a_tot);
    say(s_tot)
}
EOF
run_test "atomic" "$work/test_atomic.glorious" "$(printf '400000\n100000')"

# ============================================================================
# 2. std::ptr — volatile, odd-address unaligned, bulk ops, arithmetic, drop_in_place
# ============================================================================
cat > "$work/test_ptr.glorious" << 'EOF'
use std::ptr::{
    Ptr, PtrMut, ptr, ptr_mut, as_const, dangling, dangling_mut, as_ref, as_mut,
    element, element_mut, read, write,
    null, null_mut, is_null, is_null_mut, addr, addr_mut, from_addr, from_addr_mut,
    cast, cast_mut, add, add_mut, sub, sub_mut, byte_add, byte_add_mut,
    byte_sub, byte_sub_mut, offset_from, offset_from_mut,
    volatile_read_u8, volatile_read_u16, volatile_read_u32, volatile_read_u64,
    volatile_read_i32, volatile_read_i64, volatile_read_usize, volatile_read_f32, volatile_read_f64,
    volatile_write_u8, volatile_write_u16, volatile_write_u32, volatile_write_u64,
    volatile_write_i32, volatile_write_i64, volatile_write_usize, volatile_write_f32, volatile_write_f64,
    volatile_read, volatile_write,
    read_unaligned_u16, read_unaligned_u32, read_unaligned_u64,
    read_unaligned_i32, read_unaligned_i64, read_unaligned_f32, read_unaligned_f64,
    write_unaligned_u16, write_unaligned_u32, write_unaligned_u64,
    write_unaligned_i32, write_unaligned_i64, write_unaligned_f32, write_unaligned_f64,
    read_unaligned, write_unaligned,
    copy_nonoverlapping, copy, write_bytes, memcmp_bytes, drop_in_place,
};

fn check(cond: Bool, msg: &str) {
    if(not cond) { abort(msg) } else { () }
}

struct Pair { a: u32, b: u64 }
impl Use<[0, *]> for Pair {}

struct Tracked { flag: PtrMut<i64>, id: i64 }
impl Drop for Tracked {
    fn drop(self: &mut Tracked) {
        unsafe {
            let r = as_mut(self.flag);
            *r = *r + self.id;
        }
    }
}

fn main() / {Console} {
    // 1. Null, addr, from_addr, cast, equality
    let np: Ptr<i64> = null();
    let npm: PtrMut<i64> = null_mut();
    check(is_null(np) and { np.is_null() }, "null ptr");
    check(is_null_mut(npm) and { npm.is_null() }, "null_mut ptr");
    check(addr(dangling<i64>()) == align_of<i64>(), "dangling");
    check(addr_mut(dangling_mut<i64>()) == align_of<i64>(), "dangling_mut");

    // 2. Pointer arithmetic: add, sub, byte_add, byte_sub, offset_from, read, write
    let mut arr: [i64; 6] = [10, 20, 30, 40, 50, 60];
    let p0: PtrMut<i64> = unsafe { element_mut(ptr_mut(&mut arr), 0usize) };
    check(not p0.is_null(), "p0 non-null");
    let p3: PtrMut<i64> = unsafe { add_mut(p0, 3usize) };
    let p1: PtrMut<i64> = unsafe { sub_mut(p3, 2usize) };
    check(unsafe { read(as_const(p3)) } == 40, "add read");
    check(unsafe { read(as_const(p1)) } == 20, "sub read");
    check(unsafe { offset_from_mut(p3, p0) } == 3isize, "offset_from pos");
    check(unsafe { offset_from_mut(p1, p3) } == -2isize, "offset_from neg");
    check(unsafe { offset_from(as_const(p0), as_const(p0)) } == 0isize, "offset_from zero");
    let p2_by_bytes: Ptr<i64> = unsafe { byte_add(as_const(p0), 16usize) };
    check(unsafe { read(p2_by_bytes) } == 30, "byte_add");
    check(unsafe { byte_sub(p2_by_bytes, 8usize) } == as_const(p1), "byte_sub eq");
    let roundtrip: Ptr<i64> = from_addr(addr(p2_by_bytes));
    check(roundtrip == p2_by_bytes, "from_addr roundtrip");

    // 3. Volatile reads & writes (all scalar types + generic struct)
    let mut vu8: u8 = 0u8;
    let mut vu16: u16 = 0u16;
    let mut vu32: u32 = 0u32;
    let mut vu64: u64 = 0u64;
    let mut vi32: i32 = 0i32;
    let mut vi64: i64 = 0i64;
    let mut vus: usize = 0usize;
    let mut vf32: f32 = 0.0f32;
    let mut vf64: f64 = 0.0;
    let mut vpair = Pair { a: 0u32, b: 0u64 };
    unsafe {
        volatile_write_u8(ptr_mut(&mut vu8), 0xABu8);
        check(volatile_read_u8(ptr(&vu8)) == 0xABu8, "vol u8");
        volatile_write_u16(ptr_mut(&mut vu16), 0xBEEFu16);
        check(volatile_read_u16(ptr(&vu16)) == 0xBEEFu16, "vol u16");
        volatile_write_u32(ptr_mut(&mut vu32), 0xDEADBEEFu32);
        check(volatile_read_u32(ptr(&vu32)) == 0xDEADBEEFu32, "vol u32");
        volatile_write_u64(ptr_mut(&mut vu64), 0x0123456789ABCDEFu64);
        check(volatile_read_u64(ptr(&vu64)) == 0x0123456789ABCDEFu64, "vol u64");
        volatile_write_i32(ptr_mut(&mut vi32), -123456i32);
        check(volatile_read_i32(ptr(&vi32)) == -123456i32, "vol i32");
        volatile_write_i64(ptr_mut(&mut vi64), -9876543210i64);
        check(volatile_read_i64(ptr(&vi64)) == -9876543210i64, "vol i64");
        volatile_write_usize(ptr_mut(&mut vus), 1234567usize);
        check(volatile_read_usize(ptr(&vus)) == 1234567usize, "vol usize");
        volatile_write_f32(ptr_mut(&mut vf32), 3.25f32);
        check(volatile_read_f32(ptr(&vf32)) == 3.25f32, "vol f32");
        volatile_write_f64(ptr_mut(&mut vf64), -12.5);
        check(volatile_read_f64(ptr(&vf64)) == -12.5, "vol f64");
        volatile_write(ptr_mut(&mut vpair), Pair { a: 77u32, b: 9999u64 });
        let got = volatile_read(ptr(&vpair));
        check(got.a == 77u32 and { got.b == 9999u64 }, "vol generic struct");
    };

    // 4. Truly odd-address unaligned reads & writes (base + 1 and base + 3)
    let mut raw: [u8; 32] = [0u8; 32];
    let base: PtrMut<u8> = unsafe { element_mut(ptr_mut(&mut raw), 0usize) };
    unsafe {
        let odd1 = byte_add_mut(base, 1usize);
        let odd3 = byte_add_mut(base, 3usize);
        check((addr_mut(odd1) % 2usize) == 1usize, "odd1 is truly odd");
        check((addr_mut(odd3) % 4usize) == 3usize, "odd3 is 3 mod 4");

        write_unaligned_u16(cast_mut(odd1), 0xCAFEu16);
        check(read_unaligned_u16(cast(as_const(odd1))) == 0xCAFEu16, "unaligned u16");

        write_unaligned_u32(cast_mut(odd3), 0x11223344u32);
        check(read_unaligned_u32(cast(as_const(odd3))) == 0x11223344u32, "unaligned u32");

        write_unaligned_u64(cast_mut(odd1), 0xFEDCBA9876543210u64);
        check(read_unaligned_u64(cast(as_const(odd1))) == 0xFEDCBA9876543210u64, "unaligned u64");

        write_unaligned_i32(cast_mut(odd1), -424242i32);
        check(read_unaligned_i32(cast(as_const(odd1))) == -424242i32, "unaligned i32");

        write_unaligned_i64(cast_mut(odd3), -1234567890123i64);
        check(read_unaligned_i64(cast(as_const(odd3))) == -1234567890123i64, "unaligned i64");

        write_unaligned_f32(cast_mut(odd1), 1.5f32);
        check(read_unaligned_f32(cast(as_const(odd1))) == 1.5f32, "unaligned f32");

        write_unaligned_f64(cast_mut(odd3), 2.75);
        check(read_unaligned_f64(cast(as_const(odd3))) == 2.75, "unaligned f64");

        // Generic unaligned struct at base + 1
        write_unaligned(cast_mut<u8, Pair>(odd1), Pair { a: 1234u32, b: 567890u64 });
        let up: Pair = read_unaligned(cast<u8, Pair>(as_const(odd1)));
        check(up.a == 1234u32 and { up.b == 567890u64 }, "unaligned generic struct");
    };

    // 5. Bulk memory ops: copy_nonoverlapping, overlapping copy (both directions!), write_bytes, memcmp_bytes
    let src: [u8; 8] = [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8];
    let mut dst: [u8; 8] = [0u8; 8];
    unsafe {
        let sp = element(ptr(&src), 0usize);
        let dp = element_mut(ptr_mut(&mut dst), 0usize);
        copy_nonoverlapping(sp, dp, 8usize);
        check(memcmp_bytes(sp, as_const(dp), 8usize) == 0i32, "copy_nonoverlapping eq");

        // Overlapping forward copy (dst > src): shift [1,2,3,4,5,6,7,8] -> [1,2,1,2,3,4,5,6]
        copy(as_const(dp), add_mut(dp, 2usize), 6usize);
        check(dst[0] == 1u8 and { dst[1] == 2u8 } and { dst[2] == 1u8 } and { dst[3] == 2u8 } and { dst[6] == 5u8 } and { dst[7] == 6u8 }, "memmove fwd");

        // Overlapping backward copy (dst < src): shift [1,2,1,2,3,4,5,6] from idx 2..8 to 0..6 -> [1,2,3,4,5,6,5,6]
        copy(as_const(add_mut(dp, 2usize)), dp, 6usize);
        check(dst[0] == 1u8 and { dst[1] == 2u8 } and { dst[2] == 3u8 } and { dst[3] == 4u8 } and { dst[4] == 5u8 } and { dst[5] == 6u8 }, "memmove bwd");

        // write_bytes + memcmp_bytes ordering
        write_bytes(dp, 0x5Au8, 8usize);
        check(dst[0] == 0x5Au8 and { dst[7] == 0x5Au8 }, "write_bytes");
        check(memcmp_bytes(sp, as_const(dp), 8usize) < 0i32, "memcmp lt");
        check(memcmp_bytes(as_const(dp), sp, 8usize) > 0i32, "memcmp gt");
        check(memcmp_bytes(sp, as_const(dp), 0usize) == 0i32, "memcmp zero");
    };

    // 6. drop_in_place
    let mut sum = 0i64;
    let sum_ptr = ptr_mut(&mut sum);
    unsafe {
        let mem = mem_alloc(size_of<Tracked>(), align_of<Tracked>());
        let tp: PtrMut<Tracked> = from_addr_mut(mem);
        write(tp, Tracked { flag: sum_ptr, id: 77 });
        check(sum == 0, "before drop_in_place");
        drop_in_place(tp);
        check(sum == 77, "after drop_in_place");
        mem_free(mem);
    };

    say("ptr_ok")
}
EOF
run_test "ptr" "$work/test_ptr.glorious" "ptr_ok"

# ============================================================================
# 3. std::mem — linear MaybeUninit, unsafe forget, layout, transmute_copy
# ============================================================================
cat > "$work/test_mem.glorious" << 'EOF'
use std::mem::{
    MaybeUninit, write_linear, assume_init, assume_init_ref, assume_init_mut,
    assume_init_drop, discard_uninit, forget, size_of, align_of,
    size_of_val, align_of_val, swap, transmute_copy,
};
use std::ptr::{PtrMut, ptr_mut, as_mut, add_mut, write, cast_mut};

fn check(cond: Bool, msg: &str) {
    if(not cond) { abort(msg) } else { () }
}

struct DropLog { flag: PtrMut<i64>, delta: i64 }
impl Drop for DropLog {
    fn drop(self: &mut DropLog) {
        unsafe {
            let r = as_mut(self.flag);
            *r = *r + self.delta;
        }
    }
}

struct LinearToken { code: i64 }
impl Use<[1, 1]> for LinearToken {}
fn consume_token(t: LinearToken) -> i64 { match(t) { LinearToken { code } => code } }

struct BigStruct { data: [u64; 12] }
impl Use<[0, *]> for BigStruct {}

fn main() / {Console} {
    let mut drops = 0i64;
    let dp = ptr_mut(&mut drops);

    // 1. MaybeUninit::uninit + discard_uninit -> 0 drops
    let m1: MaybeUninit<DropLog> = MaybeUninit::uninit();
    unsafe { discard_uninit(m1) };
    check(drops == 0, "discard_uninit should not drop");

    // 2. MaybeUninit::zeroed on struct and large struct (> 64 bytes)
    let mz: MaybeUninit<BigStruct> = MaybeUninit::zeroed();
    let big = unsafe { assume_init(mz) };
    check(big.data[0] == 0u64 and { big.data[11] == 0u64 }, "zeroed big struct");

    // 3. MaybeUninit::uninit + write + assume_init_ref/mut + assume_init_drop -> 1 drop
    let mut m2: MaybeUninit<DropLog> = MaybeUninit::uninit();
    let r_delta = MaybeUninit::write(&mut m2, DropLog { flag: dp, delta: 10 }).delta;
    let ref_delta = unsafe { assume_init_ref(&m2).delta };
    unsafe { assume_init_mut(&mut m2).delta = 15 };
    unsafe { assume_init_drop(m2) };
    check(r_delta == 10, "write ref");
    check(ref_delta == 10, "assume_init_ref");
    check(drops == 15, "assume_init_drop ran");

    // 4. MaybeUninit::new + assume_init -> drops when returned value dropped
    let m3 = MaybeUninit::new(DropLog { flag: dp, delta: 5 });
    let d3 = unsafe { assume_init(m3) };
    check(drops == 15, "not dropped yet");
    discard(d3);
    check(drops == 20, "dropped after discard");

    // 5. MaybeUninit array init via raw pointers ([i64; 4])
    let mut marr: MaybeUninit<[i64; 4]> = MaybeUninit::uninit();
    unsafe {
        let base: PtrMut<i64> = cast_mut(MaybeUninit::as_mut_ptr(&mut marr));
        write(add_mut(base, 0usize), 11);
        write(add_mut(base, 1usize), 22);
        write(add_mut(base, 2usize), 33);
        write(add_mut(base, 3usize), 44);
    };
    let arr = unsafe { assume_init(marr) };
    check(arr[0] == 11 and { arr[1] == 22 } and { arr[2] == 33 } and { arr[3] == 44 }, "array init");

    // 6. MaybeUninit with strictly linear Use<[1, 1]> token
    let mut mlin: MaybeUninit<LinearToken> = MaybeUninit::uninit();
    let _ = unsafe { write_linear(&mut mlin, LinearToken { code: 777 }) };
    let tok = unsafe { assume_init(mlin) };
    check(consume_token(tok) == 777, "linear token through MaybeUninit");

    // 7. MaybeUninit with ZST ()
    let mzst: MaybeUninit<()> = MaybeUninit::uninit();
    let _ = unsafe { assume_init(mzst) };

    // 8. unsafe forget suppresses Drop side effect
    let d_forget = DropLog { flag: dp, delta: 1000 };
    unsafe { forget(d_forget) };
    check(drops == 20, "forget suppressed drop");

    // 9. size_of / align_of / swap / transmute_copy
    check(size_of<u8>() == 1usize and { align_of<u8>() == 1usize }, "u8 layout");
    check(size_of<u64>() == 8usize and { align_of<u64>() == 8usize }, "u64 layout");
    check(size_of<BigStruct>() == 96usize and { align_of<BigStruct>() == 8usize }, "BigStruct layout");
    check(size_of<()>() == 0usize, "unit size");
    let x_val = 123u32;
    check(size_of_val(&x_val) == 4usize and { align_of_val(&x_val) == 4usize }, "val layout");

    let mut sa = 10i64;
    let mut sb = 20i64;
    swap(&mut sa, &mut sb);
    check(sa == 20 and { sb == 10 }, "swap");

    // transmute_copy: f64 -> u64 (1.0 == 0x3FF0000000000000) and [u8; 8] -> u64 (differing alignment!)
    let f: f64 = 1.0;
    let fbits: u64 = unsafe { transmute_copy(&f) };
    check(fbits == 0x3FF0000000000000u64, "transmute_copy f64->u64");
    let bytes: [u8; 8] = [0x78u8, 0x56u8, 0x34u8, 0x12u8, 0xF0u8, 0xDEu8, 0xBCu8, 0x9Au8];
    let w: u64 = unsafe { transmute_copy(&bytes) };
    check(w == 0x9ABCDEF012345678u64, "transmute_copy [u8;8]->u64");

    say("mem_ok")
}
EOF
run_test "mem" "$work/test_mem.glorious" "mem_ok"

# Negative linearity soundness checks for std::mem!
# 1. Verify `forget` is declared `pub unsafe fn` (never safe in Glorious!).
if grep -q '^pub unsafe fn forget<' "$lib/std/mem.glorious"; then
    echo "PASS [declaration check]: forget is pub unsafe fn"
    pass_count=$((pass_count + 1))
else
    echo "FAIL [declaration check]: forget MUST be pub unsafe fn!"
    fail_count=$((fail_count + 1))
fi

# If Stage-1 Lean checker (which enforces `unsafe` call-site boundaries) is built, verify rejection there too.
cat > "$work/reject_safe_forget.glorious" << 'EOF'
use std::mem::{forget};
fn main() {
    let x = 42i64;
    forget(x)
}
EOF
if [ -x "$root/compiler/proofs/.lake/build/bin/glorious" ]; then
    if "$root/compiler/proofs/.lake/build/bin/glorious" check "$work/reject_safe_forget.glorious" >"$work/reject_safe_forget.out" 2>"$work/reject_safe_forget.err"; then
        echo "FAIL [expected Stage-1 unsafe rejection]: reject_safe_forget"
        fail_count=$((fail_count + 1))
    else
        echo "PASS [rejected by Stage-1 unsafe checker]: reject_safe_forget"
        pass_count=$((pass_count + 1))
    fi
fi

cat > "$work/reject_drop_maybe_uninit.glorious" << 'EOF'
use std::mem::{MaybeUninit};
fn main() {
    let _m: MaybeUninit<i64> = MaybeUninit::uninit();
    ()
}
EOF
run_reject_test "reject_drop_maybe_uninit" "$work/reject_drop_maybe_uninit.glorious"

cat > "$work/reject_safe_write_linear.glorious" << 'EOF'
use std::mem::{MaybeUninit, assume_init};
struct Linear { id: i64 }
impl Use<[1, 1]> for Linear {}
fn main() {
    let mut m = MaybeUninit::new(Linear { id: 1 });
    let _ = MaybeUninit::write(&mut m, Linear { id: 2 });
    let Linear { id: _ } = unsafe { assume_init(m) };
    ()
}
EOF
run_reject_test "reject_safe_write_linear" "$work/reject_safe_write_linear.glorious"

cat > "$work/reject_drop_linear_without_forget.glorious" << 'EOF'
struct Linear { id: i64 }
impl Use<[1, 1]> for Linear {}
fn main() {
    let _x = Linear { id: 1 };
    ()
}
EOF
run_reject_test "reject_drop_linear_without_forget" "$work/reject_drop_linear_without_forget.glorious"

# ============================================================================
# 4. std::hint — likely, unlikely, assume, black_box, prefetch, spin_loop
# ============================================================================
cat > "$work/test_hint.glorious" << 'EOF'
use std::hint::{
    spin_loop, black_box, likely, unlikely, assume,
    prefetch_read, prefetch_write, prefetch_read_addr, prefetch_write_addr,
};
use std::ptr::{ptr, ptr_mut, addr, addr_mut};

fn check(cond: Bool, msg: &str) {
    if(not cond) { abort(msg) } else { () }
}

struct LinearBox { v: i64 }
impl Use<[1, 1]> for LinearBox {}

fn main() / {Console} {
    check(likely(true), "likely true");
    check(not likely(false), "likely false");
    check(unlikely(true), "unlikely true");
    check(not unlikely(false), "unlikely false");

    let x = black_box(42i64);
    check(x == 42, "black_box i64");
    unsafe { assume(x > 0) };

    let f = black_box(3.5);
    check(f == 3.5, "black_box f64");

    // black_box works on strictly linear Use<[1, 1]> types too!
    let lb = black_box(LinearBox { v: 99 });
    match(lb) { LinearBox { v } => check(v == 99, "black_box linear") };

    let mut buf: [u64; 8] = [1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64, 8u64];
    prefetch_read(ptr(&buf));
    prefetch_write(ptr_mut(&mut buf));
    prefetch_read_addr(addr(ptr(&buf)));
    prefetch_write_addr(addr_mut(ptr_mut(&mut buf)));

    let mut i = 0;
    while({ i < 16 }) {
        spin_loop();
        i = i + 1
    };

    say("hint_ok")
}
EOF
run_test "hint" "$work/test_hint.glorious" "hint_ok"

# ============================================================================
# 5. std::bits — ctz, clz, popcnt, bswap, endian, rotl/rotr, bit_reverse, wide arith
# ============================================================================
cat > "$work/test_bits.glorious" << 'EOF'
use std::bits::{
    ctz_u32, ctz_u64, clz_u32, clz_u64, popcnt_u32, popcnt_u64,
    bswap_u16, bswap_u32, bswap_u64,
    to_be_u16, from_be_u16, to_be_u32, from_be_u32, to_be_u64, from_be_u64,
    to_le_u16, from_le_u16, to_le_u32, from_le_u32, to_le_u64, from_le_u64,
    rotl_u32, rotr_u32, rotl_u64, rotr_u64,
    bit_reverse_u32, bit_reverse_u64,
    widening_mul_u64, carrying_add_u64, borrowing_sub_u64,
    saturating_add_u64, saturating_sub_u64,
    next_power_of_two_u64, checked_next_power_of_two_u64,
};

fn check(cond: Bool, msg: &str) {
    if(not cond) { abort(msg) } else { () }
}

fn main() / {Console} {
    // ctz / clz including 0 and powers of 2
    check(ctz_u32(0u32) == 32u32, "ctz_u32(0)");
    check(ctz_u32(1u32) == 0u32, "ctz_u32(1)");
    check(ctz_u32(0x80000000u32) == 31u32, "ctz_u32(msb)");
    check(ctz_u32(0x00100000u32) == 20u32, "ctz_u32(2^20)");

    check(ctz_u64(0u64) == 64u32, "ctz_u64(0)");
    check(ctz_u64(1u64) == 0u32, "ctz_u64(1)");
    check(ctz_u64(0x8000000000000000u64) == 63u32, "ctz_u64(msb)");
    check(ctz_u64(0x0000010000000000u64) == 40u32, "ctz_u64(2^40)");

    check(clz_u32(0u32) == 32u32, "clz_u32(0)");
    check(clz_u32(1u32) == 31u32, "clz_u32(1)");
    check(clz_u32(0x80000000u32) == 0u32, "clz_u32(msb)");
    check(clz_u32(0x0000FFFFu32) == 16u32, "clz_u32(16)");

    check(clz_u64(0u64) == 64u32, "clz_u64(0)");
    check(clz_u64(1u64) == 63u32, "clz_u64(1)");
    check(clz_u64(0x8000000000000000u64) == 0u32, "clz_u64(msb)");
    check(clz_u64(0x00000000FFFFFFFFu64) == 32u32, "clz_u64(32)");

    // popcnt
    check(popcnt_u32(0u32) == 0u32, "popcnt_u32(0)");
    check(popcnt_u32(0xFFFFFFFFu32) == 32u32, "popcnt_u32(all)");
    check(popcnt_u32(0x55555555u32) == 16u32, "popcnt_u32(alt)");
    check(popcnt_u64(0u64) == 0u32, "popcnt_u64(0)");
    check(popcnt_u64(0xFFFFFFFFFFFFFFFFu64) == 64u32, "popcnt_u64(all)");
    check(popcnt_u64(0xAAAAAAAAAAAAAAAAu64) == 32u32, "popcnt_u64(alt)");

    // bswap & endianness
    check(bswap_u16(0x1234u16) == 0x3412u16, "bswap_u16");
    check(bswap_u32(0x12345678u32) == 0x78563412u32, "bswap_u32");
    check(bswap_u64(0x0123456789ABCDEFu64) == 0xEFCDAB8967452301u64, "bswap_u64");
    check(from_be_u16(to_be_u16(0xABCDu16)) == 0xABCDu16, "be u16");
    check(from_be_u32(to_be_u32(0x12345678u32)) == 0x12345678u32, "be u32");
    check(from_be_u64(to_be_u64(0x0102030405060708u64)) == 0x0102030405060708u64, "be u64");
    check(from_le_u16(to_le_u16(0xABCDu16)) == 0xABCDu16, "le u16");
    check(from_le_u32(to_le_u32(0x12345678u32)) == 0x12345678u32, "le u32");
    check(from_le_u64(to_le_u64(0x0102030405060708u64)) == 0x0102030405060708u64, "le u64");

    // rotl / rotr
    check(rotl_u32(0x12345678u32, 8u32) == 0x34567812u32, "rotl_u32");
    check(rotr_u32(0x34567812u32, 8u32) == 0x12345678u32, "rotr_u32");
    check(rotl_u32(0x12345678u32, 0u32) == 0x12345678u32, "rotl_u32 0");
    check(rotl_u32(0x12345678u32, 32u32) == 0x12345678u32, "rotl_u32 32");
    check(rotl_u64(0x0123456789ABCDEFu64, 16u32) == 0x456789ABCDEF0123u64, "rotl_u64");
    check(rotr_u64(0x456789ABCDEF0123u64, 16u32) == 0x0123456789ABCDEFu64, "rotr_u64");
    check(rotr_u64(0x0123456789ABCDEFu64, 64u32) == 0x0123456789ABCDEFu64, "rotr_u64 64");

    // bit_reverse
    check(bit_reverse_u32(0x80000001u32) == 0x80000001u32, "bitrev32 sym");
    check(bit_reverse_u32(0x00000001u32) == 0x80000000u32, "bitrev32 lsb");
    check(bit_reverse_u32(bit_reverse_u32(0x12345678u32)) == 0x12345678u32, "bitrev32 inv");
    check(bit_reverse_u64(0x0000000000000001u64) == 0x8000000000000000u64, "bitrev64 lsb");
    check(bit_reverse_u64(bit_reverse_u64(0x0123456789ABCDEFu64)) == 0x0123456789ABCDEFu64, "bitrev64 inv");

    // widening_mul_u64 (full 128-bit product!)
    let (lo1, hi1) = widening_mul_u64(0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFFu64);
    check(lo1 == 1u64 and { hi1 == 0xFFFFFFFFFFFFFFFEu64 }, "wmul max*max");
    let (lo2, hi2) = widening_mul_u64(0x100000000u64, 0x100000000u64);
    check(lo2 == 0u64 and { hi2 == 1u64 }, "wmul 2^32 * 2^32");
    let (lo3, hi3) = widening_mul_u64(0x123456789ABCDEF0u64, 0xFEDCBA9876543210u64);
    // 0x123456789ABCDEF0 * 0xFEDCBA9876543210 = 0x121FA00AD77D7422_236D88FE5618CF00
    check(hi3 == 0x121FA00AD77D7422u64 and { lo3 == 0x236D88FE5618CF00u64 }, "wmul exact 128-bit");

    // carrying_add_u64
    let (s1, c1) = carrying_add_u64(10u64, 20u64, false);
    check(s1 == 30u64 and { not c1 }, "cadd simple");
    let (s2, c2) = carrying_add_u64(0xFFFFFFFFFFFFFFFFu64, 0u64, true);
    check(s2 == 0u64 and { c2 }, "cadd carry propagation");
    let (s3, c3) = carrying_add_u64(0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFFu64, true);
    check(s3 == 0xFFFFFFFFFFFFFFFFu64 and { c3 }, "cadd max+max+1");

    // borrowing_sub_u64
    let (d1, b1) = borrowing_sub_u64(30u64, 10u64, false);
    check(d1 == 20u64 and { not b1 }, "bsub simple");
    let (d2, b2) = borrowing_sub_u64(10u64, 10u64, true);
    check(d2 == 0xFFFFFFFFFFFFFFFFu64 and { b2 }, "bsub borrow underflow");
    let (d3, b3) = borrowing_sub_u64(0u64, 0u64, true);
    check(d3 == 0xFFFFFFFFFFFFFFFFu64 and { b3 }, "bsub 0-0-1");

    // saturating_add_u64 / saturating_sub_u64
    check(saturating_add_u64(0xFFFFFFFFFFFFFFF0u64, 100u64) == 0xFFFFFFFFFFFFFFFFu64, "sat_add clamp");
    check(saturating_add_u64(100u64, 200u64) == 300u64, "sat_add normal");
    check(saturating_sub_u64(10u64, 50u64) == 0u64, "sat_sub clamp");
    check(saturating_sub_u64(50u64, 10u64) == 40u64, "sat_sub normal");

    // next_power_of_two_u64
    check(next_power_of_two_u64(0u64) == 1u64, "npot 0");
    check(next_power_of_two_u64(1u64) == 1u64, "npot 1");
    check(next_power_of_two_u64(2u64) == 2u64, "npot 2");
    check(next_power_of_two_u64(3u64) == 4u64, "npot 3");
    check(next_power_of_two_u64(1000u64) == 1024u64, "npot 1000");
    check(next_power_of_two_u64(0x8000000000000000u64) == 0x8000000000000000u64, "npot 2^63");
    check(next_power_of_two_u64(0x8000000000000001u64) == 0u64, "npot overflow");
    match(checked_next_power_of_two_u64(0x8000000000000001u64)) {
        None => (),
        Some(_) => abort("checked npot should be None"),
    };
    match(checked_next_power_of_two_u64(17u64)) {
        Some(v) => check(v == 32u64, "checked npot 17"),
        None => abort("checked npot 17 should be Some"),
    };

    say("bits_ok")
}
EOF
run_test "bits" "$work/test_bits.glorious" "bits_ok"

# ============================================================================
# 6. C99 backend verification on std::bits + std::ptr + std::hint
# ============================================================================
if "$G" c "$work/test_bits.glorious" -o "$work/test_bits_c.c" --library "$lib" 2>"$work/c99.err" \
   && clang -O2 "$work/test_bits_c.c" "$rt" -lpthread -lm -o "$work/test_bits_c" 2>>"$work/c99.err" \
   && [ "$(timeout 30 "$work/test_bits_c")" = "bits_ok" ]; then
    echo "PASS: bits_c99_backend"
    pass_count=$((pass_count + 1))
else
    echo "FAIL: bits_c99_backend"
    cat "$work/c99.err"
    fail_count=$((fail_count + 1))
fi

echo "INTRINSICS SUITE: $pass_count/$((pass_count + fail_count)) passed ($fail_count failed)"
[ "$fail_count" -eq 0 ]
