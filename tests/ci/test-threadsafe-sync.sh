#!/usr/bin/env bash
# End-to-end CI test suite for Beat-Rust Tier 1 #3:
#   1. Compile-time data-race freedom (`ThreadSafe` auto-trait) rejections & acceptances
#   2. Compile-time linear lock/borrow guard enforcement (`Use<[1, 1]>`, Error[E0302])
#   3. Live multi-threaded stress tests (4-8 OS threads) for futex `std::sync`
#      (`Arc`, `Weak`, `Mutex`, `RwLock`, `Condvar`, `OnceLock`, `Barrier`)
#      and single-threaded `std::cell` (`Cell`, `RefCell`, `Rc`, `RcWeak`).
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

export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"
export SKIP_GPU=1

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-threadsafe-sync-XXXXXX")
trap 'rm -rf "$work"' EXIT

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
# 1. Compile-fail checks: ThreadSafe data-race freedom
# =============================================================================
echo "=== [1] Compile-fail checks: ThreadSafe auto-trait ==="

cat > "$work/cf_raw_ptr_mut.glorious" <<'EOF'
use std::intrinsics::{ptr_mut_at};
use std::thread::{spawn_os, join_os};
fn main() -> i64 {
    let p: *mut i64 = ptr_mut_at(0usize);
    let h = spawn_os(fn() -> i64 / {Console} { let _ = p; 1 });
    join_os(h)
}
EOF
expect_reject "cf_spawn_raw_ptr_mut" "$work/cf_raw_ptr_mut.glorious" "ThreadSafe"

cat > "$work/cf_raw_ptr_const.glorious" <<'EOF'
use std::intrinsics::{ptr_at};
use std::thread::{spawn_os, join_os};
fn main() -> i64 {
    let p: *const i64 = ptr_at(0usize);
    let h = spawn_os(fn() -> i64 / {Console} { let _ = p; 1 });
    join_os(h)
}
EOF
expect_reject "cf_spawn_raw_ptr_const" "$work/cf_raw_ptr_const.glorious" "ThreadSafe"

cat > "$work/cf_ret_raw_ptr.glorious" <<'EOF'
use std::intrinsics::{ptr_mut_at};
use std::thread::{spawn_os, join_os};
fn main() -> i64 {
    let h = spawn_os(fn() -> *mut i64 / {Console} { ptr_mut_at(0usize) });
    let _ = join_os(h);
    0
}
EOF
expect_reject "cf_spawn_return_raw_ptr" "$work/cf_ret_raw_ptr.glorious" "ThreadSafe"

cat > "$work/cf_unsafe_cell.glorious" <<'EOF'
use std::intrinsics::{unsafe_cell_new};
use std::thread::{spawn_os, join_os};
fn main() -> i64 {
    let c = unsafe_cell_new(42i64);
    let h = spawn_os(fn() -> i64 / {Console} { let _ = c; 1 });
    join_os(h)
}
EOF
expect_reject "cf_spawn_unsafe_cell" "$work/cf_unsafe_cell.glorious" "ThreadSafe"

cat > "$work/cf_cell.glorious" <<'EOF'
use std::cell::{Cell};
use std::thread::{spawn_os, join_os};
fn main() -> i64 {
    let c = Cell::new(10i64);
    let h = spawn_os(fn() -> i64 / {Console} { let mine = c; Cell::get(&mine) });
    join_os(h)
}
EOF
expect_reject "cf_spawn_cell" "$work/cf_cell.glorious" "ThreadSafe"

cat > "$work/cf_refcell.glorious" <<'EOF'
use std::cell::{RefCell};
use std::thread::{spawn_os, join_os};
fn main() -> i64 {
    let c = RefCell::new(10i64);
    let h = spawn_os(fn() -> i64 / {Console} { let mine = c; RefCell::with_borrow(&mine, { v => *v }) });
    join_os(h)
}
EOF
expect_reject "cf_spawn_refcell" "$work/cf_refcell.glorious" "ThreadSafe"

cat > "$work/cf_rc.glorious" <<'EOF'
use std::cell::{Rc};
use std::thread::{spawn_os, join_os};
fn main() -> i64 {
    let r = Rc::new(99i64);
    let r2 = Rc::clone(&r);
    let h = spawn_os(fn() -> i64 / {Console} { let mine = r2; *Rc::as_ref(&mine) });
    join_os(h)
}
EOF
expect_reject "cf_spawn_rc" "$work/cf_rc.glorious" "ThreadSafe"

cat > "$work/cf_struct_wrapping_cell.glorious" <<'EOF'
use std::cell::{Cell};
use std::thread::{spawn_os, join_os};
struct Inner { count: Cell<i64> }
struct Outer { name: String, inner: Inner }
fn main() -> i64 {
    let o = Outer { name: String::from("bad"), inner: Inner { count: Cell::new(1) } };
    let h = spawn_os(fn() -> i64 / {Console} { let mine = o; Cell::get(&mine.inner.count) });
    join_os(h)
}
EOF
expect_reject "cf_spawn_struct_wrapping_cell" "$work/cf_struct_wrapping_cell.glorious" "ThreadSafe"

cat > "$work/cf_arc_cell.glorious" <<'EOF'
use std::cell::{Cell};
use std::sync::{Arc};
use std::thread::{spawn_os, join_os};
fn main() -> i64 {
    let a = Arc::new(Cell::new(7i64));
    let a2 = Arc::clone(&a);
    let h = spawn_os(fn() -> i64 / {Console} { let mine = a2; Cell::get(Arc::as_ref(&mine)) });
    join_os(h)
}
EOF
expect_reject "cf_spawn_arc_of_cell" "$work/cf_arc_cell.glorious" "ThreadSafe"

cat > "$work/cf_mutex_guard_not_ts.glorious" <<'EOF'
use std::sync::{Mutex, MutexGuard};
fn needs_ts<T>(x: T) where T: ThreadSafe, T: Use<[1, 1]> { let _ = x; () }
fn check<'a>(g: MutexGuard<'a, i64>) {
    needs_ts(g)
}
fn main() -> i64 { 0 }
EOF
expect_reject "cf_mutex_guard_not_threadsafe" "$work/cf_mutex_guard_not_ts.glorious" "ThreadSafe"

cat > "$work/cf_rwlock_read_guard_not_ts.glorious" <<'EOF'
use std::sync::{RwLockReadGuard};
fn needs_ts<T>(x: T) where T: ThreadSafe, T: Use<[1, 1]> { let _ = x; () }
fn check<'a>(g: RwLockReadGuard<'a, i64>) { needs_ts(g) }
fn main() -> i64 { 0 }
EOF
expect_reject "cf_rwlock_read_guard_not_threadsafe" "$work/cf_rwlock_read_guard_not_ts.glorious" "ThreadSafe"

cat > "$work/cf_rwlock_write_guard_not_ts.glorious" <<'EOF'
use std::sync::{RwLockWriteGuard};
fn needs_ts<T>(x: T) where T: ThreadSafe, T: Use<[1, 1]> { let _ = x; () }
fn check<'a>(g: RwLockWriteGuard<'a, i64>) { needs_ts(g) }
fn main() -> i64 { 0 }
EOF
expect_reject "cf_rwlock_write_guard_not_threadsafe" "$work/cf_rwlock_write_guard_not_ts.glorious" "ThreadSafe"

cat > "$work/cf_mutex_refcell_not_ts.glorious" <<'EOF'
use std::cell::{RefCell};
use std::sync::{Mutex};
use std::thread::{spawn_os, join_os};
fn main() -> i64 {
    let m = Mutex::new(RefCell::new(1i64));
    let h = spawn_os(fn() -> i64 / {Console} { let mine = m; let _ = mine; 0 });
    join_os(h)
}
EOF
expect_reject "cf_spawn_mutex_of_refcell" "$work/cf_mutex_refcell_not_ts.glorious" "ThreadSafe"

cat > "$work/cf_resumption_not_ts.glorious" <<'EOF'
use std::thread::{spawn_os, join_os};
effect Ask { ask() -> i64 }
fn main() -> i64 {
    handle ask() + 1 {
        ask(k) =>
            let h = spawn_os(fn() -> i64 / {Console} { k(1) });
            join_os(h)
    }
}
EOF
expect_reject "cf_resumption_not_threadsafe" "$work/cf_resumption_not_ts.glorious" "ThreadSafe"

cat > "$work/cf_generic_missing_ts.glorious" <<'EOF'
fn needs_ts<T>(_x: T) where T: ThreadSafe {}
fn forward<T>(x: T) { needs_ts(x) }
fn main() -> i64 { 0 }
EOF
expect_reject "cf_generic_missing_threadsafe_bound" "$work/cf_generic_missing_ts.glorious" "ThreadSafe"

cat > "$work/cf_safe_impl_ts.glorious" <<'EOF'
struct RawWrap { p: *mut i64 }
impl ThreadSafe for RawWrap {}
fn main() -> i64 { 0 }
EOF
expect_reject "cf_impl_threadsafe_requires_unsafe" "$work/cf_safe_impl_ts.glorious" "unsafe trait"

# =============================================================================
# 2. Compile-accept checks: ThreadSafe types & explicit unsafe impl
# =============================================================================
echo "=== [2] Compile-accept checks: ThreadSafe valid types ==="

cat > "$work/ca_threadsafe_valid.glorious" <<'EOF'
use std::intrinsics::{ptr_mut_at};
use std::vec::{Vec};
use std::hash::{HashMap};
use std::atomic::{AtomicI64};
use std::sync::{Arc, Mutex, RwLock, Condvar, OnceLock, Barrier};
use std::thread::{spawn_os, join_os};

struct SafeRec {
    id: i64,
    name: String,
    nums: Vec<i64>,
    map: HashMap<String, i64>,
    pair: (Bool, char),
    opt: Option<Result<i64, String>>,
    arr: [u8; 4]
}
enum SafeEnum {
    Empty,
    Full(SafeRec)
}
struct SafePtrWrap { p: *mut i64 }
unsafe impl ThreadSafe for SafePtrWrap {}

fn needs_ts<T>(_x: T) where T: ThreadSafe {}

fn main() -> i64 {
    let v: Vec<i64> = Vec::new();
    let shared = Arc::new(Mutex::new(v));
    let s2 = Arc::clone(&shared);
    let h = spawn_os(fn() -> i64 / {Console} {
        let mine = s2;
        Mutex::with_lock(Arc::as_ref(&mine), { vec => Vec::push(vec, 42); vec.len() as i64 })
    });
    let _ = join_os(h);
    needs_ts(SafeEnum::Empty);
    needs_ts(SafePtrWrap { p: ptr_mut_at(0usize) });
    needs_ts(AtomicI64::new(0));
    needs_ts(RwLock::new(1i64));
    needs_ts(Condvar::new());
    needs_ts(OnceLock::new<String>());
    needs_ts(Barrier::new(2usize));
    0
}
EOF
expect_accept "ca_threadsafe_valid_types_and_spawn" "$work/ca_threadsafe_valid.glorious"

# =============================================================================
# 3. Compile-fail checks: Linear Use<[1, 1]> lock & borrow guards (E0302)
# =============================================================================
echo "=== [3] Compile-fail checks: Linear Use<[1, 1]> guards (Error[E0302]) ==="

cat > "$work/cf_leak_mutex_guard.glorious" <<'EOF'
use std::sync::{Mutex};
fn main() -> i64 {
    let m = Mutex::new(10i64);
    let _g = Mutex::lock(&m);
    0
}
EOF
expect_reject "cf_leak_mutex_guard" "$work/cf_leak_mutex_guard.glorious" "E0302"

cat > "$work/cf_leak_mutex_guard_branch.glorious" <<'EOF'
use std::sync::{Mutex, MutexGuard};
fn test(flag: Bool) -> i64 {
    let m = Mutex::new(10i64);
    let g = Mutex::lock(&m);
    if(flag) {
        let v = *MutexGuard::get(&g);
        MutexGuard::unlock(g);
        v
    } else {
        0
    }
}
fn main() -> i64 { test(true) }
EOF
expect_reject "cf_leak_mutex_guard_one_branch" "$work/cf_leak_mutex_guard_branch.glorious" "E0302"

cat > "$work/cf_leak_rwlock_read_guard.glorious" <<'EOF'
use std::sync::{RwLock};
fn main() -> i64 {
    let rw = RwLock::new(10i64);
    let _g = RwLock::read(&rw);
    0
}
EOF
expect_reject "cf_leak_rwlock_read_guard" "$work/cf_leak_rwlock_read_guard.glorious" "E0302"

cat > "$work/cf_leak_rwlock_write_guard.glorious" <<'EOF'
use std::sync::{RwLock};
fn main() -> i64 {
    let rw = RwLock::new(10i64);
    let _g = RwLock::write(&rw);
    0
}
EOF
expect_reject "cf_leak_rwlock_write_guard" "$work/cf_leak_rwlock_write_guard.glorious" "E0302"

cat > "$work/cf_leak_refcell_ref.glorious" <<'EOF'
use std::cell::{RefCell};
fn main() -> i64 {
    let c = RefCell::new(10i64);
    let _g = RefCell::borrow(&c);
    0
}
EOF
expect_reject "cf_leak_refcell_ref" "$work/cf_leak_refcell_ref.glorious" "E0302"

cat > "$work/cf_leak_refcell_refmut.glorious" <<'EOF'
use std::cell::{RefCell};
fn main() -> i64 {
    let c = RefCell::new(10i64);
    let _g = RefCell::borrow_mut(&c);
    0
}
EOF
expect_reject "cf_leak_refcell_refmut" "$work/cf_leak_refcell_refmut.glorious" "E0302"

# =============================================================================
# 4. Live multi-threaded runtime stress tests (4-8 OS threads, timeout 30s)
# =============================================================================
echo "=== [4] Live multi-threaded futex std::sync & std::cell stress tests ==="

# 4A: Arc<Mutex<Vec<i64>>> 8 threads x 2000 pushes + linear MutexGuard + with_lock
cat > "$work/rt_arc_mutex.glorious" <<'EOF'
use std::vec::{Vec};
use std::sync::{Arc, Mutex, MutexGuard};
use std::thread::{spawn_os, join_os, OsThread};

fn main() {
    let shared = Arc::new(Mutex::new(Vec::new<i64>()));
    let mut handles: Vec<OsThread<i64>> = Vec::new();
    let n_threads = 8i64;
    let per_thread = 2000i64;

    let mut t = 0i64;
    while({ t < n_threads }) {
        let m = Arc::clone(&shared);
        let tid = t;
        let h = spawn_os(fn() -> i64 / {Console} {
            let mine = m;
            let mut i = 0i64;
            while({ i < per_thread }) {
                if(i % 2 == 0) {
                    let mut g = Mutex::lock(Arc::as_ref(&mine));
                    Vec::push(MutexGuard::get_mut(&mut g), tid * per_thread + i);
                    MutexGuard::unlock(g)
                } else {
                    Mutex::with_lock(Arc::as_ref(&mine), { v => Vec::push(v, tid * per_thread + i) })
                };
                i = i + 1
            };
            per_thread
        });
        Vec::push(&mut handles, h);
        t = t + 1
    };

    let mut total_done = 0i64;
    while({ handles.len() > 0usize }) {
        if(Vec::pop(&mut handles)) { h => total_done = total_done + join_os(h) };
    };

    // Sole owner now: try_unwrap + into_inner + verify exact count and sum
    let mu = match(Arc::try_unwrap(shared)) {
        Ok(m) => m,
        Err(_) => abort("Arc::try_unwrap failed")
    };
    let vec = Mutex::into_inner(mu);
    let n = vec.len() as i64;
    let mut sum = 0i64;
    let mut k = 0usize;
    while({ k < vec.len() }) { sum = sum + vec[k]; k = k + 1usize };
    let expected_n = n_threads * per_thread;
    let expected_sum = expected_n * (expected_n - 1) / 2;
    if(total_done != expected_n or { n != expected_n } or { sum != expected_sum }) {
        abort("Arc<Mutex<Vec<i64>>> mismatch")
    };

    // Also test try_lock contention
    let m2 = Mutex::new(100i64);
    let g1 = Mutex::lock(&m2);
    let locked_twice = match(Mutex::try_lock(&m2)) {
        Some(g2) => MutexGuard::unlock(g2); true,
        None => false
    };
    MutexGuard::unlock(g1);
    if(locked_twice) { abort("try_lock succeeded while locked") };

    println("ARC_MUTEX_OK")
}
EOF
run_native "rt_arc_mutex_8_threads" "$work/rt_arc_mutex.glorious" "ARC_MUTEX_OK"

# 4B: Arc<T> & Weak<T> upgrade, clone, drop, exact destructor count
cat > "$work/rt_arc_weak.glorious" <<'EOF'
use std::vec::{Vec};
use std::atomic::{AtomicI64, Ordering};
use std::sync::{Arc, Weak};
use std::thread::{spawn_os, join_os, OsThread};

struct DropSpy {
    val: i64,
    drops: Arc<AtomicI64>
}

impl Drop for DropSpy {
    fn drop(self: &mut DropSpy) {
        discard(AtomicI64::fetch_add(Arc::as_ref(&self.drops), 1i64, Ordering::SeqCst))
    }
}

fn main() {
    let drop_cnt = Arc::new(AtomicI64::new(0i64));
    let a = Arc::new(DropSpy { val: 777i64, drops: Arc::clone(&drop_cnt) });
    let w = Arc::downgrade(&a);
    if(Arc::strong_count(&a) != 1usize or { Arc::weak_count(&a) != 1usize }) {
        abort("initial counts wrong")
    };

    let mut handles: Vec<OsThread<i64>> = Vec::new();
    let mut t = 0i64;
    while({ t < 4i64 }) {
        let wc = Weak::clone(&w);
        let h = spawn_os(fn() -> i64 / {Console} {
            let mine = wc;
            let mut hits = 0i64;
            let mut i = 0i64;
            while({ i < 500i64 }) {
                match(Weak::upgrade(&mine)) {
                    Some(strong) =>
                        if(Arc::as_ref(&strong).val != 777i64) { abort("corrupt value") };
                        hits = hits + 1;
                        discard(strong),
                    None => ()
                };
                i = i + 1
            };
            hits
        });
        Vec::push(&mut handles, h);
        t = t + 1
    };

    let mut total_hits = 0i64;
    while({ handles.len() > 0usize }) {
        if(Vec::pop(&mut handles)) { h => total_hits = total_hits + join_os(h) };
    };
    if(total_hits != 2000i64) { abort("expected 2000 upgrades while strong alive") };
    if(AtomicI64::load(Arc::as_ref(&drop_cnt), Ordering::SeqCst) != 0i64) { abort("dropped too early") };

    // Drop last strong reference: destructor must run EXACTLY ONCE, allocation stays alive for Weak
    discard(a);
    if(AtomicI64::load(Arc::as_ref(&drop_cnt), Ordering::SeqCst) != 1i64) { abort("destructor did not run once") };
    if(Weak::strong_count(&w) != 0usize) { abort("strong count not 0") };
    if(Weak::upgrade(&w).is_some()) { abort("upgrade succeeded after strong=0") };
    discard(w);

    // get_mut succeeds iff sole strong and 0 weak
    let mut solo = Arc::new(10i64);
    let w2 = Arc::downgrade(&solo);
    if(Arc::get_mut(&mut solo).is_some()) { abort("get_mut succeeded with active Weak") };
    discard(w2);
    match(Arc::get_mut(&mut solo)) {
        Some(r) => *r = 55i64,
        None => abort("get_mut failed for sole Arc")
    };
    if(*Arc::as_ref(&solo) != 55i64) { abort("get_mut write lost") };

    println("ARC_WEAK_OK")
}
EOF
run_native "rt_arc_weak_upgrade_drop" "$work/rt_arc_weak.glorious" "ARC_WEAK_OK"

# 4C: RwLock concurrent readers + writers stress test
cat > "$work/rt_rwlock.glorious" <<'EOF'
use std::vec::{Vec};
use std::sync::{Arc, RwLock, RwLockReadGuard, RwLockWriteGuard};
use std::thread::{spawn_os, join_os, OsThread};

struct PairState {
    a: i64,
    b: i64
}

fn main() {
    let rw = Arc::new(RwLock::new(PairState { a: 0i64, b: 0i64 }));
    let mut handles: Vec<OsThread<i64>> = Vec::new();

    // 2 writers x 1000 updates (invariant: a == b always!)
    let mut wi = 0i64;
    while({ wi < 2i64 }) {
        let rwc = Arc::clone(&rw);
        let h = spawn_os(fn() -> i64 / {Console} {
            let mine = rwc;
            let mut i = 0i64;
            while({ i < 1000i64 }) {
                if(i % 2 == 0) {
                    let mut g = RwLock::write(Arc::as_ref(&mine));
                    let st = RwLockWriteGuard::get_mut(&mut g);
                    let next = st.a + 1;
                    st.a = next;
                    st.b = next;
                    RwLockWriteGuard::unlock(g)
                } else {
                    RwLock::with_write(Arc::as_ref(&mine), { st =>
                        let next = st.a + 1;
                        st.a = next;
                        st.b = next
                    })
                };
                i = i + 1
            };
            1000i64
        });
        Vec::push(&mut handles, h);
        wi = wi + 1
    };

    // 4 concurrent readers checking a == b and monotonic progress
    let mut ri = 0i64;
    while({ ri < 4i64 }) {
        let rwc = Arc::clone(&rw);
        let h = spawn_os(fn() -> i64 / {Console} {
            let mine = rwc;
            let mut prev = 0i64;
            let mut i = 0i64;
            while({ i < 1500i64 }) {
                let (a, b) = if(i % 2 == 0) {
                    let g = RwLock::read(Arc::as_ref(&mine));
                    let st = RwLockReadGuard::get(&g);
                    let pair = (st.a, st.b);
                    RwLockReadGuard::unlock(g);
                    pair
                } else {
                    RwLock::with_read(Arc::as_ref(&mine), { st => (st.a, st.b) })
                };
                if(a != b or { a < prev }) { abort("RwLock torn read or regression") };
                prev = a;
                i = i + 1
            };
            1500i64
        });
        Vec::push(&mut handles, h);
        ri = ri + 1
    };

    while({ handles.len() > 0usize }) {
        if(Vec::pop(&mut handles)) { h => discard(join_os(h)) };
    };

    let final_st = RwLock::with_read(Arc::as_ref(&rw), { st => (st.a, st.b) });
    if(final_st.0 != 2000i64 or { final_st.1 != 2000i64 }) { abort("RwLock final count mismatch") };

    // Multiple simultaneous readers allowed, try_write blocked while read held
    let g1 = RwLock::read(Arc::as_ref(&rw));
    let g2 = match(RwLock::try_read(Arc::as_ref(&rw))) { Some(g) => g, None => abort("try_read failed with reader") };
    let w_blocked = match(RwLock::try_write(Arc::as_ref(&rw))) { Some(w) => RwLockWriteGuard::unlock(w); false, None => true };
    RwLockReadGuard::unlock(g2);
    RwLockReadGuard::unlock(g1);
    if(not(w_blocked)) { abort("try_write succeeded while read held") };

    println("RWLOCK_OK")
}
EOF
run_native "rt_rwlock_6_threads" "$work/rt_rwlock.glorious" "RWLOCK_OK"

# 4D: Condvar multi-producer / multi-consumer queue
cat > "$work/rt_condvar.glorious" <<'EOF'
use std::vec::{Vec};
use std::sync::{Arc, Mutex, MutexGuard, Condvar};
use std::thread::{spawn_os, join_os, OsThread};

struct QueueState {
    items: Vec<i64>,
    done_producers: i64
}

struct SharedQueue {
    mu: Mutex<QueueState>,
    cv: Condvar
}

fn main() {
    let q = Arc::new(SharedQueue {
        mu: Mutex::new(QueueState { items: Vec::new(), done_producers: 0i64 }),
        cv: Condvar::new()
    });
    let n_prod = 2i64;
    let per_prod = 500i64;
    let mut handles: Vec<OsThread<i64>> = Vec::new();

    // 2 producers pushing 1..=500 and 501..=1000
    let mut p = 0i64;
    while({ p < n_prod }) {
        let qc = Arc::clone(&q);
        let base = p * per_prod;
        let h = spawn_os(fn() -> i64 / {Console} {
            let mine = qc;
            let mut i = 1i64;
            while({ i <= per_prod }) {
                let mut g = Mutex::lock(&Arc::as_ref(&mine).mu);
                Vec::push(&mut MutexGuard::get_mut(&mut g).items, base + i);
                MutexGuard::unlock(g);
                Condvar::notify_one(&Arc::as_ref(&mine).cv);
                i = i + 1
            };
            let mut g = Mutex::lock(&Arc::as_ref(&mine).mu);
            let st = MutexGuard::get_mut(&mut g);
            st.done_producers = st.done_producers + 1;
            MutexGuard::unlock(g);
            Condvar::notify_all(&Arc::as_ref(&mine).cv);
            0i64
        });
        Vec::push(&mut handles, h);
        p = p + 1
    };

    // 2 consumers popping via Condvar::wait_while
    let mut c = 0i64;
    while({ c < 2i64 }) {
        let qc = Arc::clone(&q);
        let h = spawn_os(fn() -> i64 / {Console} {
            let mine = qc;
            let mut local_sum = 0i64;
            let mut running = true;
            while({ running }) {
                let g0 = Mutex::lock(&Arc::as_ref(&mine).mu);
                let mut g = Condvar::wait_while(&Arc::as_ref(&mine).cv, g0, { st =>
                    st.items.len() == 0usize and { st.done_producers < n_prod }
                });
                let st = MutexGuard::get_mut(&mut g);
                match(Vec::pop(&mut st.items)) {
                    Some(v) => local_sum = local_sum + v,
                    None => running = false
                };
                MutexGuard::unlock(g)
            };
            local_sum
        });
        Vec::push(&mut handles, h);
        c = c + 1
    };

    let mut total_sum = 0i64;
    while({ handles.len() > 0usize }) {
        if(Vec::pop(&mut handles)) { h => total_sum = total_sum + join_os(h) };
    };

    let total_items = n_prod * per_prod;
    let expected = total_items * (total_items + 1) / 2;
    if(total_sum != expected) { abort("Condvar MPMC sum mismatch") };

    println("CONDVAR_OK")
}
EOF
run_native "rt_condvar_mpmc_4_threads" "$work/rt_condvar.glorious" "CONDVAR_OK"

# 4E: OnceLock 8-thread concurrent init race (init runs EXACTLY ONCE!)
cat > "$work/rt_oncelock.glorious" <<'EOF'
use std::vec::{Vec};
use std::atomic::{AtomicI64, Ordering};
use std::sync::{Arc, OnceLock};
use std::thread::{spawn_os, join_os, OsThread};

struct InitSpy {
    label: String,
    drops: Arc<AtomicI64>
}

impl Drop for InitSpy {
    fn drop(self: &mut InitSpy) {
        discard(AtomicI64::fetch_add(Arc::as_ref(&self.drops), 1i64, Ordering::SeqCst))
    }
}

struct SharedOnce {
    cell: OnceLock<InitSpy>,
    init_calls: AtomicI64,
    drops: Arc<AtomicI64>
}

fn main() {
    let drops = Arc::new(AtomicI64::new(0i64));
    // Dropping an uninitialized OnceLock must NOT run destructor
    let unused = OnceLock::new<InitSpy>();
    if(OnceLock::get(&unused).is_some()) { abort("unused OnceLock was Some") };
    discard(unused);
    if(AtomicI64::load(Arc::as_ref(&drops), Ordering::SeqCst) != 0i64) { abort("uninit OnceLock ran Drop") };

    let shared = Arc::new(SharedOnce {
        cell: OnceLock::new<InitSpy>(),
        init_calls: AtomicI64::new(0i64),
        drops: Arc::clone(&drops)
    });

    let mut handles: Vec<OsThread<i64>> = Vec::new();
    let mut t = 0i64;
    while({ t < 8i64 }) {
        let sc = Arc::clone(&shared);
        let h = spawn_os(fn() -> i64 / {Console} {
            let mine = sc;
            let s = Arc::as_ref(&mine);
            let r = OnceLock::get_or_init(&s.cell, { =>
                discard(AtomicI64::fetch_add(&s.init_calls, 1i64, Ordering::SeqCst));
                InitSpy { label: String::from("glorious-once"), drops: Arc::clone(&s.drops) }
            });
            if(r.label.as_str() != "glorious-once") { abort("OnceLock value mismatch") };
            r.label.len() as i64
        });
        Vec::push(&mut handles, h);
        t = t + 1
    };

    let mut sum_lens = 0i64;
    while({ handles.len() > 0usize }) {
        if(Vec::pop(&mut handles)) { h => sum_lens = sum_lens + join_os(h) };
    };

    if(sum_lens != 8 * 13) { abort("OnceLock len sum mismatch") };
    if(AtomicI64::load(&Arc::as_ref(&shared).init_calls, Ordering::SeqCst) != 1i64) {
        abort("OnceLock init ran more than once")
    };
    // set() on initialized OnceLock must return Err(val)
    let extra = InitSpy { label: String::from("extra"), drops: Arc::clone(&drops) };
    match(OnceLock::set(&Arc::as_ref(&shared).cell, extra)) {
        Ok(_) => abort("OnceLock::set succeeded after init"),
        Err(returned) => discard(returned)
    };
    // 1 drop from `extra`
    if(AtomicI64::load(Arc::as_ref(&drops), Ordering::SeqCst) != 1i64) { abort("extra drop mismatch") };
    // Dropping `shared` drops the OnceLock's InitSpy once -> total drops == 2
    discard(shared);
    if(AtomicI64::load(Arc::as_ref(&drops), Ordering::SeqCst) != 2i64) { abort("OnceLock drop count mismatch") };

    println("ONCELOCK_OK")
}
EOF
run_native "rt_oncelock_8_threads_race" "$work/rt_oncelock.glorious" "ONCELOCK_OK"

# 4F: Barrier 6-thread x 50-phase synchronization
cat > "$work/rt_barrier.glorious" <<'EOF'
use std::vec::{Vec};
use std::atomic::{AtomicI64, Ordering};
use std::sync::{Arc, Barrier, BarrierWaitResult};
use std::thread::{spawn_os, join_os, OsThread};

struct BarrierCtx {
    barrier: Barrier,
    phase_work: AtomicI64,
    leaders: AtomicI64
}

fn main() {
    let n_threads = 6i64;
    let n_phases = 50i64;
    let ctx = Arc::new(BarrierCtx {
        barrier: Barrier::new(n_threads as usize),
        phase_work: AtomicI64::new(0i64),
        leaders: AtomicI64::new(0i64)
    });

    let mut handles: Vec<OsThread<i64>> = Vec::new();
    let mut t = 0i64;
    while({ t < n_threads }) {
        let cc = Arc::clone(&ctx);
        let h = spawn_os(fn() -> i64 / {Console} {
            let mine = cc;
            let c = Arc::as_ref(&mine);
            let mut phase = 1i64;
            while({ phase <= n_phases }) {
                discard(AtomicI64::fetch_add(&c.phase_work, 1i64, Ordering::SeqCst));
                let res = Barrier::wait(&c.barrier);
                if(BarrierWaitResult::is_leader(&res)) {
                    discard(AtomicI64::fetch_add(&c.leaders, 1i64, Ordering::SeqCst))
                };
                // After barrier, ALL n_threads must have incremented phase_work for this phase!
                let cur = AtomicI64::load(&c.phase_work, Ordering::SeqCst);
                if(cur < phase * n_threads) { abort("Barrier phase violated") };
                // Second barrier before next phase starts
                discard(Barrier::wait(&c.barrier));
                phase = phase + 1
            };
            n_phases
        });
        Vec::push(&mut handles, h);
        t = t + 1
    };

    while({ handles.len() > 0usize }) {
        if(Vec::pop(&mut handles)) { h => discard(join_os(h)) };
    };

    let c = Arc::as_ref(&ctx);
    if(AtomicI64::load(&c.phase_work, Ordering::SeqCst) != n_threads * n_phases) {
        abort("Barrier total work mismatch")
    };
    if(AtomicI64::load(&c.leaders, Ordering::SeqCst) != n_phases) {
        abort("Barrier leader count mismatch")
    };

    println("BARRIER_OK")
}
EOF
run_native "rt_barrier_6_threads_50_phases" "$work/rt_barrier.glorious" "BARRIER_OK"

# 4G: std::cell (Cell, RefCell, linear Ref/RefMut, Rc/RcWeak)
cat > "$work/rt_std_cell.glorious" <<'EOF'
use std::cell::{Cell, RefCell, Ref, RefMut, Rc, RcWeak};

struct RcSpy {
    v: i64,
    counter: Rc<Cell<i64>>
}

impl Drop for RcSpy {
    fn drop(self: &mut RcSpy) {
        let cur = Cell::get(Rc::as_ref(&self.counter));
        Cell::set(Rc::as_ref(&self.counter), cur + 1)
    }
}

fn main() {
    // 1. Cell<T>
    let c1 = Cell::new(10i64);
    let c2 = Cell::new(20i64);
    if(Cell::get(&c1) != 10i64) { abort("Cell::get") };
    if(Cell::replace(&c1, 15i64) != 10i64) { abort("Cell::replace") };
    Cell::swap(&c1, &c2);
    if(Cell::get(&c1) != 20i64 or { Cell::get(&c2) != 15i64 }) { abort("Cell::swap") };
    let u = Cell::update(&c1, { x => x * 2 });
    if(u != 40i64 or { Cell::into_inner(c1) != 40i64 }) { abort("Cell::update/into_inner") };

    // 2. RefCell<T> + linear Ref / RefMut guards
    let rc = RefCell::new(String::from("hello"));
    {
        let r1 = RefCell::borrow(&rc);
        let r2 = match(RefCell::try_borrow(&rc)) { Some(r) => r, None => abort("second Ref failed") };
        let mut_blocked = match(RefCell::try_borrow_mut(&rc)) { Some(m) => RefMut::release(m); false, None => true };
        if(not(mut_blocked)) { abort("try_borrow_mut succeeded during Ref") };
        if(Ref::get(&r1).as_str() != "hello" or { Ref::get(&r2).as_str() != "hello" }) { abort("Ref::get mismatch") };
        Ref::release(r2);
        Ref::release(r1)
    };
    {
        let mut m1 = RefCell::borrow_mut(&rc);
        RefMut::get_mut(&mut m1).push_str(" world");
        let rd_blocked = match(RefCell::try_borrow(&rc)) { Some(r) => Ref::release(r); false, None => true };
        if(not(rd_blocked)) { abort("try_borrow succeeded during RefMut") };
        RefMut::release(m1)
    };

    let len = RefCell::with_borrow(&rc, { s => s.len() as i64 });
    if(len != 11i64) { abort("with_borrow len mismatch") };
    RefCell::with_borrow_mut(&rc, { s => s.push('!') });
    let s = RefCell::into_inner(rc);
    if(s.as_str() != "hello world!") { abort("RefCell::into_inner mismatch") };

    // 3. Rc<T> & RcWeak<T>
    let drops = Rc::new(Cell::new(0i64));
    let a = Rc::new(RcSpy { v: 123i64, counter: Rc::clone(&drops) });
    let b = Rc::clone(&a);
    let w = Rc::downgrade(&a);
    if(Rc::strong_count(&a) != 2usize or { Rc::weak_count(&a) != 1usize }) { abort("Rc counts") };
    if(not(Rc::ptr_eq(&a, &b))) { abort("Rc::ptr_eq") };
    match(RcWeak::upgrade(&w)) {
        Some(c) => if(Rc::as_ref(&c).v != 123i64) { abort("RcWeak::upgrade val") }; discard(c),
        None => abort("RcWeak::upgrade failed")
    };
    discard(b);
    if(Cell::get(Rc::as_ref(&drops)) != 0i64) { abort("Rc dropped early") };
    discard(a);
    if(Cell::get(Rc::as_ref(&drops)) != 1i64) { abort("Rc drop count != 1") };
    if(RcWeak::upgrade(&w).is_some()) { abort("RcWeak upgraded after strong=0") };
    discard(w);

    // Rc::try_unwrap & get_mut
    let mut solo = Rc::new(5i64);
    match(Rc::get_mut(&mut solo)) { Some(p) => *p = 88i64, None => abort("Rc::get_mut") };
    let v = match(Rc::try_unwrap(solo)) { Ok(x) => x, Err(_) => abort("Rc::try_unwrap") };
    if(v != 88i64) { abort("Rc::try_unwrap val") };

    println("STD_CELL_OK")
}
EOF
run_native "rt_std_cell_all" "$work/rt_std_cell.glorious" "STD_CELL_OK"

echo ""
echo "================================================="
echo "test-threadsafe-sync.sh: $passed/$total passed, $failed failed"
echo "================================================="
[ "$failed" -eq 0 ]
