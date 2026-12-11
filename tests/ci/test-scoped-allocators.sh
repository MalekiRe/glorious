#!/usr/bin/env bash
# End-to-end CI test suite for Effect-Scoped Custom Allocators (`std::alloc`):
#   1. Compile-fail soundness (`with_arena`, `with_bump`, `Arena::scope`, `Bump::scope`
#      statically reject returning non-Copy heap types via `R: Use<[0, *]>` / Error[E0300])
#   2. `with_tracking_alloc` exact stats (`Vec`, `String`, `HashMap`, `Box`, returned heap values)
#   3. `assert_no_leaks` pass on clean code & crisp abort on deliberate leak
#   4. `with_arena` heavy allocations inside `with_tracking_alloc`, multi-chunk growth, nesting, over-alignment
#   5. `with_bump` / `with_bump_array` zero-syscall stack bump (`alloc_count == 0` in outer tracker)
#   6. Cross-scope drop & cross-scope realloc safety + `with_system_alloc`
#   7. Early `@label` exit & cancelled effect (`defer` cleanup + unwind payload safety)
#   8. Multi-threaded isolation across concurrent OS threads
#   9. Standalone `Arena`, `Bump`, `Allocator` trait, `effect Alloc` handlers, `with_custom_alloc`
#  10. Direct x86-64 backend parity
#  11. Clang ASan + LSan (`detect_leaks=1`) 0 leaks, 0 UAF on C99 backend
#
# Respects GLORIOUS, GLORIOUS_LIBRARY, GLORIOUS_RT.
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
if [ ! -x "$G" ] && [ -x /home/malek/.local/bin/glorious2-base ]; then
    G=/home/malek/.local/bin/glorious2-base
fi
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi
if [ ! -f "$rt" ]; then
    echo "FAIL: runtime archive not found at $rt" >&2
    exit 1
fi

export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"
export SKIP_GPU=1

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-scoped-alloc-XXXXXX")
trap 'rm -rf "$work"' EXIT
export GLORIOUS_CACHE_DIR="$work/cache"
mkdir -p "$GLORIOUS_CACHE_DIR"

passed=0
failed=0
total=0

pass() {
    total=$((total + 1))
    passed=$((passed + 1))
    echo "  PASS [$total]: $1"
}

fail() {
    total=$((total + 1))
    failed=$((failed + 1))
    echo "  FAIL [$total]: $1" >&2
}

expect_reject() {
    local name=$1
    local file=$2
    local pat=${3:-}
    local out rc
    set +e
    out=$(timeout 20s "$G" check --library "$lib" "$file" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        fail "$name (unexpectedly accepted)"
        return
    fi
    if [ "$rc" -eq 124 ]; then
        fail "$name (timed out)"
        return
    fi
    if [ -n "$pat" ] && ! printf '%s\n' "$out" | grep -qF -- "$pat"; then
        fail "$name (rejected rc=$rc, missing '$pat': $(printf '%s' "$out" | head -n 3 | tr '\n' ' '))"
        return
    fi
    pass "$name"
}

expect_accept() {
    local name=$1
    local file=$2
    local out rc
    set +e
    out=$(timeout 20s "$G" check --library "$lib" "$file" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -ne 0 ]; then
        fail "$name (rc=$rc: $(printf '%s' "$out" | head -n 4 | tr '\n' ' '))"
        return
    fi
    pass "$name"
}

run_native() {
    local name=$1
    local src=$2
    local exp=$3
    local bin="$work/${name}.bin"
    local out rc
    set +e
    out=$(ulimit -c 0; nice -n 19 ionice -c 3 "$G" native --library "$lib" "$src" -o "$bin" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -ne 0 ]; then
        fail "$name (native compile failed rc=$rc: $(printf '%s' "$out" | head -n 5 | tr '\n' ' '))"
        return
    fi
    set +e
    out=$(timeout 30s "$bin" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -ne 0 ]; then
        fail "$name (run failed rc=$rc: $(printf '%s' "$out" | head -n 5 | tr '\n' ' '))"
        return
    fi
    if [ "$out" != "$exp" ]; then
        fail "$name (expected '$exp', got '$out')"
        return
    fi
    pass "$name"
}

# =============================================================================
# 1. Compile-fail soundness checks (`R: Use<[0, *]>` / Error[E0300])
# =============================================================================
echo "=== [1] Compile-fail soundness checks: arena/bump cannot return heap values ==="

cat > "$work/cf_arena_string.glorious" <<'EOF'
use std::alloc::{with_arena};
fn main() {
    let s: String = unsafe { with_arena(4096) { String::from("dangling") } };
    let _ = s;
    ()
}
EOF
expect_reject "with_arena returning String rejected (E0300)" "$work/cf_arena_string.glorious" "E0300"

cat > "$work/cf_arena_vec.glorious" <<'EOF'
use std::alloc::{with_arena};
fn main() {
    let v: Vec<i64> = unsafe { with_arena(4096) { Vec::from_array([1i64, 2i64]) } };
    let _ = v;
    ()
}
EOF
expect_reject "with_arena returning Vec<i64> rejected (E0300)" "$work/cf_arena_vec.glorious" "E0300"

cat > "$work/cf_arena_box.glorious" <<'EOF'
use std::alloc::{with_arena};
use std::boxed::{Box};
fn main() {
    let b: Box<i64> = unsafe { with_arena(4096) { Box::new(42i64) } };
    let _ = b;
    ()
}
EOF
expect_reject "with_arena returning Box<i64> rejected (E0300)" "$work/cf_arena_box.glorious" "E0300"

cat > "$work/cf_arena_struct_heap.glorious" <<'EOF'
use std::alloc::{with_arena};
struct Wrapper { name: String, val: i64 }
fn main() {
    let w: Wrapper = unsafe { with_arena(4096) { Wrapper { name: String::from("nope"), val: 1i64 } } };
    let _ = w;
    ()
}
EOF
expect_reject "with_arena returning struct containing String rejected (E0300)" "$work/cf_arena_struct_heap.glorious" "E0300"

cat > "$work/cf_bump_string.glorious" <<'EOF'
use std::alloc::{with_bump};
fn main() {
    let mut buf: [u8; 4096] = [0u8; 4096];
    let s: String = unsafe { with_bump(buf.as_mut_slice()) { String::from("dangling") } };
    let _ = s;
    ()
}
EOF
expect_reject "with_bump returning String rejected (E0300)" "$work/cf_bump_string.glorious" "E0300"

cat > "$work/cf_bump_vec.glorious" <<'EOF'
use std::alloc::{with_bump_array};
fn main() {
    let mut buf: [u8; 4096] = [0u8; 4096];
    let v: Vec<i64> = unsafe { with_bump_array(&mut buf) { Vec::from_array([10i64, 20i64]) } };
    let _ = v;
    ()
}
EOF
expect_reject "with_bump_array returning Vec<i64> rejected (E0300)" "$work/cf_bump_vec.glorious" "E0300"

cat > "$work/cf_arena_scope_vec.glorious" <<'EOF'
use std::alloc::{Arena};
fn main() {
    let mut a = Arena::new(4096);
    let v: Vec<i64> = unsafe { Arena::scope(&mut a) { Vec::from_array([1i64]) } };
    let _ = v;
    ()
}
EOF
expect_reject "Arena::scope returning Vec<i64> rejected (E0300)" "$work/cf_arena_scope_vec.glorious" "E0300"

cat > "$work/cf_bump_scope_str.glorious" <<'EOF'
use std::alloc::{Bump};
fn main() {
    let mut buf: [u8; 4096] = [0u8; 4096];
    let mut b = Bump::new(buf.as_mut_slice());
    let s: String = unsafe { Bump::scope(&mut b) { String::from("dangling") } };
    let _ = s;
    ()
}
EOF
expect_reject "Bump::scope returning String rejected (E0300)" "$work/cf_bump_scope_str.glorious" "E0300"

cat > "$work/cf_handle_arena_str.glorious" <<'EOF'
use std::alloc::{handle_arena_alloc};
fn main() {
    let s: String = unsafe { handle_arena_alloc(4096) { String::from("dangling") } };
    let _ = s;
    ()
}
EOF
expect_reject "handle_arena_alloc returning String rejected (E0300)" "$work/cf_handle_arena_str.glorious" "E0300"

cat > "$work/ca_valid_returns.glorious" <<'EOF'
use std::alloc::{with_arena, with_bump, with_bump_array, with_tracking_alloc};
struct Point { x: i64, y: f64, ok: Bool }
impl Use<[0, *]> for Point {}

fn main() {
    let p: Point = unsafe {
        with_arena(4096) {
            let mut v: Vec<i64> = Vec::from_array([1i64, 2i64, 3i64]);
            Vec::push(&mut v, 4i64);
            Point { x: v[3], y: 3.5, ok: true }
        }
    };
    let mut buf: [u8; 4096] = [0u8; 4096];
    let q: (i64, Bool) = unsafe { with_bump(buf.as_mut_slice()) { (p.x, p.ok) } };
    let r: i64 = unsafe { with_bump_array(&mut buf) { q.0 } };
    let (s, _stats): (String, _) = with_tracking_alloc { String::from("safe return") };
    let _ = (r, s);
    ()
}
EOF
expect_accept "Copy structs/scalars allowed from arena/bump; String allowed from with_tracking_alloc" "$work/ca_valid_returns.glorious"

# =============================================================================
# 2. Leak detection abort test (`assert_no_leaks`)
# =============================================================================
echo "=== [2] assert_no_leaks abort test ==="

cat > "$work/test_leak_abort.glorious" <<'EOF'
use std::intrinsics::*;
use std::alloc::{assert_no_leaks};
use std::hint::{black_box};

fn main() {
    assert_no_leaks {
        let p = unsafe { mem_alloc(128usize, 8usize) };
        let _ = black_box(p);
        ()
    }
}
EOF

set +e
compile_out=$(ulimit -c 0; nice -n 19 ionice -c 3 "$G" native --library "$lib" "$work/test_leak_abort.glorious" -o "$work/test_leak_abort.bin" 2>&1)
compile_rc=$?
set -e
if [ "$compile_rc" -ne 0 ]; then
    fail "assert_no_leaks leak-abort compile failed: $compile_out"
else
    set +e
    leak_out=$(GLORIOUS_BACKTRACE=0 timeout 30s "$work/test_leak_abort.bin" 2>&1)
    leak_rc=$?
    set -e
    if [ "$leak_rc" -eq 0 ]; then
        fail "assert_no_leaks did NOT abort on leaked 128-byte block"
    elif ! printf '%s\n' "$leak_out" | grep -qF "memory leak detected: 1 allocations (128 bytes) still live"; then
        fail "assert_no_leaks abort message mismatch (rc=$leak_rc): $leak_out"
    else
        pass "assert_no_leaks aborts cleanly (rc=$leak_rc) with exact leak report"
    fi
fi

# =============================================================================
# 3. Full runtime test suite (LLVM native + direct x86-64 + C99 ASan/LSan)
# =============================================================================
echo "=== [3] Full runtime test suite (LLVM native) ==="

cat > "$work/test_all_runtime.glorious" <<'EOF'
use std::intrinsics::*;
use std::alloc::{
    with_arena, with_bump, with_bump_array, with_tracking_alloc, assert_no_leaks,
    with_system_alloc, with_custom_alloc,
    AllocStats, Arena, Bump, Allocator, SystemAllocator, Layout,
    Alloc, alloc_raw, alloc_zeroed_raw, realloc_raw, dealloc_raw,
    handle_system_alloc, handle_allocator, handle_arena_alloc, handle_bump_alloc, handle_tracking_alloc
};
use std::boxed::{Box};
use std::hash::{HashMap};
use std::thread::{spawn_os, join_os};
use std::sync::{Arc};
use std::atomic::{AtomicUsize, Ordering};
use std::hint::{black_box};

effect AbortEarly {
    [0, 0] bail(code: i64) -> !
}

effect YieldVal {
    [1, 1] yield_v(x: i64) -> i64
}

extern "C" {
    fn glo_alloc_sys_alloc(size: usize, align: usize, zeroed: i32) -> usize;
    fn glo_alloc_sys_realloc(ptr: usize, size: usize, align: usize, zeroed: i32) -> usize;
    fn glo_alloc_sys_free(ptr: usize);
    fn glo3_callback_free(cb: usize);
}

fn test_tracking_basic() {
    let (sum, stats) = with_tracking_alloc {
        let mut v: Vec<i64> = Vec::new();
        let mut i = 0i64;
        while({ i < 200i64 }) { Vec::push(&mut v, i); i = i + 1i64 };
        let mut s = String::from("hello ");
        let mut j = 0i64;
        while({ j < 20i64 }) { s.push_str("world!"); j = j + 1i64 };
        let mut m: HashMap<i64, String> = HashMap::new();
        let mut k = 0i64;
        while({ k < 30i64 }) {
            HashMap::insert(&mut m, k, "key_" + k);
            k = k + 1i64
        };
        let b = Box::new(1234i64);
        v[199] + *Box::as_ref(&b) + (s.len() as i64) + (HashMap::len(&m) as i64)
    };
    if(sum != 199i64 + 1234i64 + 126i64 + 30i64) { abort("tracking_basic: wrong sum") };
    if(stats.alloc_count == 0usize) { abort("tracking_basic: alloc_count == 0") };
    if(stats.free_count != stats.alloc_count) { abort("tracking_basic: free_count != alloc_count") };
    if(stats.live_bytes != 0usize or { stats.live_allocs != 0usize }) { abort("tracking_basic: non-zero live") };
    if(stats.peak_bytes == 0usize) { abort("tracking_basic: peak_bytes == 0") };
    if(stats.bytes_allocated != stats.bytes_freed) { abort("tracking_basic: bytes mismatch") };

    // Verify returning heap-allocated Vec & String from with_tracking_alloc
    let ((rv, rs), rstats) = with_tracking_alloc {
        let v = Vec::from_array([10i64, 20i64, 30i64]);
        let s = String::from("returned safely from tracker");
        (v, s)
    };
    if(rv[2] != 30i64 or { rs.as_str() != "returned safely from tracker" }) { abort("tracking_return: bad data") };
    if(rstats.live_allocs < 2usize or { rstats.live_bytes == 0usize }) { abort("tracking_return: expected live allocs") };
}

fn test_assert_no_leaks_clean() {
    let ans = assert_no_leaks {
        let mut v: Vec<String> = Vec::new();
        let mut i = 0i64;
        while({ i < 50i64 }) {
            Vec::push(&mut v, "item-" + i);
            i = i + 1i64
        };
        let mut m: HashMap<String, i64> = HashMap::new();
        let mut j = 0usize;
        while({ j < v.len() }) {
            HashMap::insert(&mut m, clone(&v[j]), j as i64);
            j = j + 1usize
        };
        HashMap::len(&m) as i64
    };
    if(ans != 50i64) { abort("assert_no_leaks_clean: wrong result") };
}

fn test_arena_heavy_and_nested() {
    let (res, outer_stats) = with_tracking_alloc {
        unsafe {
            with_arena(65536usize) {
                let mut acc = 0i64;
                let mut i = 0i64;
                while({ i < 500i64 }) {
                    let mut s = String::from("arena_str_");
                    s.push_str("payload_data");
                    let mut v: Vec<i64> = Vec::new();
                    Vec::push(&mut v, i);
                    Vec::push(&mut v, i * 2i64);
                    Vec::push(&mut v, i * 3i64);
                    acc = acc + v[2] + (s.len() as i64);
                    i = i + 1i64
                };
                let mut hm: HashMap<i64, i64> = HashMap::new();
                let mut k = 0i64;
                while({ k < 64i64 }) { HashMap::insert(&mut hm, k, k * k); k = k + 1i64 };
                // Over-aligned allocation check inside arena (64-byte alignment)
                let p64 = mem_alloc(256usize, 64usize);
                if((p64 & 63usize) != 0usize) { abort("arena: 64-byte align broken") };
                ptr_write(p64, 64, 777i64);
                let read_back = ptr_read<i64>(p64, 64);
                mem_free(p64);
                acc + read_back + (HashMap::len(&hm) as i64)
            }
        }
    };
    // 500 * 22 + 3 * (499*500/2) + 777 + 64 = 11000 + 374250 + 841 = 386091
    if(res != 386091i64) { abort("arena_heavy: wrong result") };
    // Arena should hit parent allocator only for its chunk(s) (<= 2 chunks for 65536 cap!)
    if(outer_stats.alloc_count == 0usize or { outer_stats.alloc_count > 2usize }) {
        abort("arena_heavy: expected <= 2 chunk allocations in outer tracker")
    };
    if(outer_stats.free_count != outer_stats.alloc_count) { abort("arena_heavy: chunk free mismatch") };
    if(outer_stats.live_bytes != 0usize or { outer_stats.live_allocs != 0usize }) { abort("arena_heavy: leak after arena exit") };

    // Multi-chunk growth (tiny initial capacity 256) + nested with_arena
    let (nested_sum, nstats) = with_tracking_alloc {
        unsafe {
            with_arena(256usize) {
                let mut big: Vec<i64> = Vec::new();
                let mut i = 0i64;
                while({ i < 500i64 }) { Vec::push(&mut big, i); i = i + 1i64 };
                let inner = with_arena(512usize) {
                    let mut s = String::from("nested ");
                    let mut j = 0i64;
                    while({ j < 40i64 }) { s.push_str("chunk!"); j = j + 1i64 };
                    s.len() as i64
                };
                big[499] + inner
            }
        }
    };
    if(nested_sum != 499i64 + 247i64) { abort("arena_nested: wrong sum") };
    if(nstats.live_bytes != 0usize or { nstats.live_allocs != 0usize }) { abort("arena_nested: leak") };
}

fn test_bump_zero_heap() {
    let mut stack_buf: [u8; 32768] = [0u8; 32768];
    let (res, outer_stats) = with_tracking_alloc {
        unsafe {
            with_bump(stack_buf.as_mut_slice()) {
                let mut v: Vec<i64> = Vec::new();
                let mut i = 0i64;
                while({ i < 120i64 }) { Vec::push(&mut v, i * 3i64); i = i + 1i64 };
                let mut s = String::from("zero-syscall-bump:");
                s.push_str("hello-glorious");
                let b = Box::new(42i64);
                let p64 = mem_alloc(128usize, 64usize);
                if((p64 & 63usize) != 0usize) { abort("bump: 64-byte align broken") };
                mem_free(p64);
                v[119] + *Box::as_ref(&b) + (s.len() as i64)
            }
        }
    };
    if(res != 357i64 + 42i64 + 32i64) { abort("bump_zero_heap: wrong res") };
    if(outer_stats.alloc_count != 0usize or { outer_stats.realloc_count != 0usize } or { outer_stats.free_count != 0usize } or { outer_stats.bytes_allocated != 0usize }) {
        abort("bump_zero_heap: expected ZERO system heap allocations!")
    };

    // Also test with_bump_array convenience helper
    let (res2, stats2) = with_tracking_alloc {
        unsafe {
            with_bump_array(&mut stack_buf) {
                let mut s = String::from("array-bump");
                s.push_str("-ok");
                s.len() as i64
            }
        }
    };
    if(res2 != 13i64 or { stats2.alloc_count != 0usize }) { abort("bump_array: failed") };
}

fn test_cross_scope_safety() {
    assert_no_leaks {
        // 1. Create Vec outside arena, drop it INSIDE arena
        let pre_drop_arena: Vec<i64> = Vec::from_array([1i64, 2i64, 3i64, 4i64]);
        let mut pre_grow_arena: Vec<i64> = Vec::from_array([10i64, 20i64]);
        let r1 = unsafe {
            with_arena(8192usize) {
                let local_v = Vec::from_array([99i64, 100i64]);
                let s0 = pre_drop_arena[3];
                discard(pre_drop_arena); // cross-scope drop!
                // Grow pre-existing Vec inside arena (must stay on parent allocator!)
                let mut i = 0i64;
                while({ i < 100i64 }) { Vec::push(&mut pre_grow_arena, i); i = i + 1i64 };
                // Also test with_system_alloc dropping an arena Vec inside system scope!
                let sys_len = with_system_alloc {
                    let sys_s = String::from("allocated on system heap");
                    let n = sys_s.len() as i64;
                    discard(local_v); // arena-owned Vec dropped while system alloc active!
                    n
                };
                s0 + sys_len
            }
        };
        // pre_grow_arena MUST still be valid after arena teardown!
        if(pre_grow_arena.len() != 102usize or { pre_grow_arena[0] != 10i64 } or { pre_grow_arena[101] != 99i64 }) {
            abort("cross_scope: pre_grow_arena corrupted after arena exit")
        };
        if(r1 != 4i64 + 24i64) { abort("cross_scope: r1 wrong") };

        // 2. Create heap String outside bump, drop & grow inside bump
        let pre_drop_bump = String::from("drop me inside bump (heap allocated string > 23 bytes)");
        let mut pre_grow_bump = String::from("existing_heap_string_before_bump:");
        let mut sbuf: [u8; 8192] = [0u8; 8192];
        let r2 = unsafe {
            with_bump_array(&mut sbuf) {
                let n = pre_drop_bump.len() as i64;
                discard(pre_drop_bump);
                pre_grow_bump.push_str(" safely grown outside bump buffer!");
                n
            }
        };
        if(r2 != 54i64 or { pre_grow_bump.as_str() != "existing_heap_string_before_bump: safely grown outside bump buffer!" }) {
            abort("cross_scope: bump pre_grow corrupted")
        };
        ()
    }
}

fn helper_early_label_arena() -> i64 {
    @outer {
        let x = unsafe {
            with_arena(8192usize) {
                let mut v: Vec<i64> = Vec::new();
                let mut i = 0i64;
                while({ i < 50i64 }) { Vec::push(&mut v, i); i = i + 1i64 };
                if(v[10] == 10i64) {
                    return(4242i64, @outer)
                };
                0i64
            }
        };
        x
    }
}

fn helper_early_label_tracking() -> i64 {
    @outer {
        let (x, _) = with_tracking_alloc {
            let mut v: Vec<i64> = Vec::from_array([1i64, 2i64, 3i64]);
            Vec::push(&mut v, 4i64);
            return(7777i64, @outer);
            0i64
        };
        x
    }
}

fn test_early_exit_and_effects() {
    // 1. Early @label exit from with_arena & with_tracking_alloc
    assert_no_leaks {
        let a = helper_early_label_arena();
        let b = helper_early_label_tracking();
        if(a != 4242i64 or { b != 7777i64 }) { abort("early_label: wrong value") };
        // Verify allocator is properly restored after early @label exit
        let (ok_sum, st) = with_tracking_alloc {
            let v = Vec::from_array([5i64, 6i64]);
            v[0] + v[1]
        };
        if(ok_sum != 11i64 or { st.alloc_count != 1usize } or { st.live_bytes != 0usize }) {
            abort("early_label: allocator hook not restored")
        };
        ()
    };

    // 2. Cancelled (non-resuming) effect unwinding out of with_arena & with_tracking_alloc
    assert_no_leaks {
        let caught = handle {
            unsafe {
                with_arena(8192usize) {
                    let mut v: Vec<i64> = Vec::new();
                    let mut i = 0i64;
                    while({ i < 40i64 }) { Vec::push(&mut v, i); i = i + 1i64 };
                    let _ = bail(9001i64);
                    0i64
                }
            }
        } {
            done => done,
            bail(code) => code + 9i64
        };
        if(caught != 9010i64) { abort("cancelled_effect_arena: wrong code") };

        let caught2 = handle {
            let (r, _) = with_tracking_alloc {
                let s = String::from("about to bail");
                let n = s.len() as i64;
                bail(n)
            };
            r
        } {
            done => done,
            bail(code) => code * 2i64
        };
        if(caught2 != 26i64) { abort("cancelled_effect_tracking: wrong code") };

        // 3. Resumptive effect inside with_arena
        let resumed_sum = handle {
            unsafe {
                with_arena(8192usize) {
                    let mut v: Vec<i64> = Vec::new();
                    let a = yield_v(10i64);
                    Vec::push(&mut v, a);
                    let b = yield_v(20i64);
                    Vec::push(&mut v, b);
                    v[0] + v[1]
                }
            }
        } {
            done => done,
            yield_v(x) => x * 3i64
        };
        if(resumed_sum != 90i64) { abort("resumptive_effect_arena: wrong sum") };
        ()
    }
}

fn test_multithreaded_isolation() {
    let ok_count = Arc::new(AtomicUsize::new(0usize));

    let c1 = clone(&ok_count);
    let t1 = spawn_os {
        let mine = c1;
        let mut iter = 0i64;
        while({ iter < 20i64 }) {
            let s = unsafe {
                with_arena(4096usize) {
                    let mut v: Vec<i64> = Vec::new();
                    let mut i = 0i64;
                    while({ i < 80i64 }) { Vec::push(&mut v, i); i = i + 1i64 };
                    v[79]
                }
            };
            if(s != 79i64) { abort("mt_t1: bad sum") };
            iter = iter + 1i64
        };
        let _ = AtomicUsize::fetch_add(Arc::as_ref(&mine), 1usize, Ordering::SeqCst);
        1i64
    };

    let c2 = clone(&ok_count);
    let t2 = spawn_os {
        let mine = c2;
        let mut iter = 0i64;
        while({ iter < 20i64 }) {
            let (n, st) = with_tracking_alloc {
                let mut v: Vec<String> = Vec::new();
                let mut i = 0i64;
                while({ i < 20i64 }) { Vec::push(&mut v, "mt_" + i); i = i + 1i64 };
                v.len() as i64
            };
            if(n != 20i64 or { st.alloc_count == 0usize } or { st.free_count != st.alloc_count } or { st.live_bytes != 0usize }) {
                abort("mt_t2: tracking interference")
            };
            iter = iter + 1i64
        };
        let _ = AtomicUsize::fetch_add(Arc::as_ref(&mine), 1usize, Ordering::SeqCst);
        2i64
    };

    let c3 = clone(&ok_count);
    let t3 = spawn_os {
        let mine = c3;
        let mut buf: [u8; 16384] = [0u8; 16384];
        let mut iter = 0i64;
        while({ iter < 20i64 }) {
            let (n, st) = with_tracking_alloc {
                unsafe {
                    with_bump_array(&mut buf) {
                        let mut v: Vec<i64> = Vec::new();
                        let mut i = 0i64;
                        while({ i < 60i64 }) { Vec::push(&mut v, i); i = i + 1i64 };
                        v[59]
                    }
                }
            };
            if(n != 59i64 or { st.alloc_count != 0usize }) { abort("mt_t3: bump interference") };
            iter = iter + 1i64
        };
        let _ = AtomicUsize::fetch_add(Arc::as_ref(&mine), 1usize, Ordering::SeqCst);
        3i64
    };

    let c4 = clone(&ok_count);
    let t4 = spawn_os {
        let mine = c4;
        let mut iter = 0i64;
        while({ iter < 20i64 }) {
            let (n, st) = with_tracking_alloc {
                unsafe {
                    with_arena(8192usize) {
                        let mut m: HashMap<i64, i64> = HashMap::new();
                        let mut i = 0i64;
                        while({ i < 30i64 }) { HashMap::insert(&mut m, i, i + 1i64); i = i + 1i64 };
                        HashMap::len(&m) as i64
                    }
                }
            };
            if(n != 30i64 or { st.alloc_count > 2usize } or { st.live_bytes != 0usize }) {
                abort("mt_t4: nested interference")
            };
            iter = iter + 1i64
        };
        let _ = AtomicUsize::fetch_add(Arc::as_ref(&mine), 1usize, Ordering::SeqCst);
        4i64
    };

    let r1 = join_os(t1);
    let r2 = join_os(t2);
    let r3 = join_os(t3);
    let r4 = join_os(t4);
    if(r1 + r2 + r3 + r4 != 10i64) { abort("mt: join mismatch") };
    if(AtomicUsize::load(Arc::as_ref(&ok_count), Ordering::SeqCst) != 4usize) { abort("mt: ok_count != 4") };
}

fn alloc_effect_helper() -> i64 / {Alloc} {
    let p = alloc_zeroed_raw(64usize, 16usize);
    unsafe { ptr_write(p, 64, 555i64) };
    let v = unsafe { ptr_read<i64>(p, 64) };
    dealloc_raw(p);
    v
}

fn test_standalone_and_effects_and_custom() {
    // 1. Standalone reusable Arena (scope + reset)
    let mut arena = Arena::new(8192usize);
    let mut frame = 0i64;
    while({ frame < 5i64 }) {
        let r = unsafe {
            Arena::scope(&mut arena) {
                let mut v: Vec<i64> = Vec::new();
                let mut i = 0i64;
                while({ i < 100i64 }) { Vec::push(&mut v, i + frame); i = i + 1i64 };
                v[99]
            }
        };
        if(r != 99i64 + frame) { abort("standalone_arena: wrong value") };
        if(Arena::bytes_used(&arena) == 0usize) { abort("standalone_arena: expected bytes_used > 0") };
        Arena::reset(&mut arena);
        if(Arena::bytes_used(&arena) != 0usize) { abort("standalone_arena: reset did not clear bytes_used") };
        frame = frame + 1i64
    };

    // 2. Standalone Bump (try_alloc + scope + reset)
    let mut raw_buf: [u8; 4096] = [0u8; 4096];
    let mut bump = Bump::new(raw_buf.as_mut_slice());
    if(Bump::capacity(&bump) != 4096usize) { abort("standalone_bump: bad cap") };
    let p_opt = Bump::try_alloc(&mut bump, 128usize, 16usize);
    match(p_opt) {
        Some(p) => if((p & 15usize) != 0usize) { abort("standalone_bump: unaligned") };,
        None => abort("standalone_bump: try_alloc failed")
    };
    let bres = unsafe {
        Bump::scope(&mut bump) {
            let s = String::from("inside Bump::scope");
            s.len() as i64
        }
    };
    if(bres != 18i64) { abort("standalone_bump: bad scope res") };
    if(Bump::bytes_used(&bump) == 0usize) { abort("standalone_bump: expected used > 0") };
    Bump::reset(&mut bump);
    if(Bump::bytes_used(&bump) != 0usize or { Bump::remaining(&bump) != 4096usize }) { abort("standalone_bump: reset failed") };

    // 3. Explicit `effect Alloc` handlers
    assert_no_leaks {
        let v1 = unsafe { handle_system_alloc { alloc_effect_helper() } };
        let v2 = unsafe { handle_arena_alloc(4096usize) { alloc_effect_helper() } };
        let mut ebuf: [u8; 4096] = [0u8; 4096];
        let v3 = unsafe { handle_bump_alloc(ebuf.as_mut_slice()) { alloc_effect_helper() } };
        let (v4, estats) = unsafe { handle_tracking_alloc { alloc_effect_helper() } };
        let mut sys = SystemAllocator::new();
        let v5 = unsafe { handle_allocator(&mut sys) { alloc_effect_helper() } };
        let v6 = unsafe { handle_allocator(&mut arena) { alloc_effect_helper() } };
        let v7 = unsafe { handle_allocator(&mut bump) { alloc_effect_helper() } };
        if(v1 != 555i64 or { v2 != 555i64 } or { v3 != 555i64 } or { v4 != 555i64 } or { v5 != 555i64 } or { v6 != 555i64 } or { v7 != 555i64 }) {
            abort("effect_alloc: wrong value")
        };
        if(estats.alloc_count != 1usize or { estats.free_count != 1usize } or { estats.live_bytes != 0usize }) {
            abort("effect_alloc: bad tracking stats")
        };
        ()
    };

    // 4. Custom C-ABI hook with reentrancy protection (via `c_callback`)
    let mut counts: [usize; 3] = [0usize; 3];
    let ctx_ptr = unsafe { ptr_mut_address(fixed_ptr(&counts)) };
    let afn = unsafe {
        c_callback(fn(ctx: usize, size: usize, align: usize, zeroed: usize) -> usize {
            unsafe {
                let cnt = ptr_read<usize>(ctx, -64);
                ptr_write(ctx, 64, cnt + 1usize);
                // Exercise reentrancy safety: allocate a temporary Vec inside the callback!
                let mut tmp: Vec<i64> = Vec::new();
                Vec::push(&mut tmp, size as i64);
                let _ = black_box(tmp[0]);
                glo_alloc_sys_alloc(size, align, zeroed as i32)
            }
        }, 4)
    };
    let rfn = unsafe {
        c_callback(fn(ctx: usize, ptr: usize, size: usize, align: usize, zeroed: usize) -> usize {
            unsafe {
                let cnt = ptr_read<usize>(ctx + 8usize, -64);
                ptr_write(ctx + 8usize, 64, cnt + 1usize);
                glo_alloc_sys_realloc(ptr, size, align, zeroed as i32)
            }
        }, 5)
    };
    let ffn = unsafe {
        c_callback(fn(ctx: usize, ptr: usize) -> usize {
            unsafe {
                let cnt = ptr_read<usize>(ctx + 16usize, -64);
                ptr_write(ctx + 16usize, 64, cnt + 1usize);
                glo_alloc_sys_free(ptr);
                0usize
            }
        }, 2)
    };
    defer { unsafe { glo3_callback_free(afn); glo3_callback_free(rfn); glo3_callback_free(ffn) } };
    let csum = unsafe {
        with_custom_alloc(afn, rfn, ffn, ctx_ptr) {
            let mut v: Vec<i64> = Vec::new();
            let mut i = 0i64;
            while({ i < 32i64 }) { Vec::push(&mut v, i); i = i + 1i64 };
            v[31]
        }
    };
    if(csum != 31i64) { abort("custom_hook: wrong sum") };
    if(counts[0] == 0usize or { counts[1] == 0usize } or { counts[2] != counts[0] }) {
        abort("custom_hook: callback counts mismatch")
    };
}

fn main() / {Console} {
    test_tracking_basic();
    test_assert_no_leaks_clean();
    test_arena_heavy_and_nested();
    test_bump_zero_heap();
    test_cross_scope_safety();
    test_early_exit_and_effects();
    test_multithreaded_isolation();
    test_standalone_and_effects_and_custom();
    println("ALL_SCOPED_ALLOC_OK")
}
EOF

run_native "all_runtime_llvm" "$work/test_all_runtime.glorious" "ALL_SCOPED_ALLOC_OK"

# =============================================================================
# 4. Direct x86-64 backend parity
# =============================================================================
echo "=== [4] Direct x86-64 backend parity ==="

set +e
x86_out=$(ulimit -c 0; nice -n 19 ionice -c 3 env GLORIOUS_BACKEND=x86 "$G" native --library "$lib" "$work/test_all_runtime.glorious" -o "$work/test_all_runtime_x86.bin" 2>&1)
x86_rc=$?
set -e
if [ "$x86_rc" -ne 0 ]; then
    fail "x86-64 compile failed (rc=$x86_rc: $(printf '%s' "$x86_out" | head -n 5 | tr '\n' ' '))"
else
    set +e
    x86_run=$(timeout 30s "$work/test_all_runtime_x86.bin" 2>&1)
    x86_run_rc=$?
    set -e
    if [ "$x86_run_rc" -ne 0 ] || [ "$x86_run" != "ALL_SCOPED_ALLOC_OK" ]; then
        fail "x86-64 run failed (rc=$x86_run_rc, out='$x86_run')"
    else
        pass "x86-64 backend full runtime suite (ALL_SCOPED_ALLOC_OK)"
    fi
fi

# =============================================================================
# 5. Clang ASan + LSan (detect_leaks=1) on C99 backend: 0 leaks, 0 UAF!
# =============================================================================
echo "=== [5] Clang ASan + LSan (detect_leaks=1) on C99 backend ==="

set +e
c_out=$(ulimit -c 0; nice -n 19 ionice -c 3 "$G" c --library "$lib" "$work/test_all_runtime.glorious" > "$work/all_runtime.c" 2>&1)
c_rc=$?
rt_out=$(ulimit -c 0; nice -n 19 ionice -c 3 "$G" c --raw-rt --library "$lib" "$root/compiler/runtime/rt.glorious" > "$work/rt.c" 2>&1)
rt_rc=$?
set -e
if [ "$c_rc" -ne 0 ] || [ "$rt_rc" -ne 0 ]; then
    fail "C99 codegen failed (c_rc=$c_rc rt_rc=$rt_rc)"
else
    set +e
    asan_cc=$(ulimit -c 0; nice -n 19 ionice -c 3 clang -O1 -g -std=c99 -w -fsanitize=address -fno-omit-frame-pointer \
        "$work/all_runtime.c" "$work/rt.c" \
        "$root/compiler/runtime/switch.S" \
        "$root/compiler/runtime/intrinsics.c" \
        "$root/compiler/runtime/abi_shims.c" \
        -lpthread -ldl -lm -o "$work/all_runtime_asan" 2>&1)
    asan_cc_rc=$?
    set -e
    if [ "$asan_cc_rc" -ne 0 ]; then
        fail "C99 ASan compile failed (rc=$asan_cc_rc: $(printf '%s' "$asan_cc" | head -n 5 | tr '\n' ' '))"
    else
        set +e
        asan_run=$(ASAN_OPTIONS="detect_leaks=1:halt_on_error=1:abort_on_error=1" timeout 30s "$work/all_runtime_asan" 2>&1)
        asan_run_rc=$?
        set -e
        if [ "$asan_run_rc" -ne 0 ] || [ "$asan_run" != "ALL_SCOPED_ALLOC_OK" ]; then
            fail "C99 ASan+LSan run failed (rc=$asan_run_rc, out='$(printf '%s' "$asan_run" | head -n 15)')"
        else
            pass "C99 ASan + LSan (detect_leaks=1): 0 leaks, 0 UAF (ALL_SCOPED_ALLOC_OK)"
        fi
    fi
fi

echo ""
echo "=== Summary: $passed/$total passed, $failed failed ==="
if [ "$failed" -ne 0 ]; then
    exit 1
fi
