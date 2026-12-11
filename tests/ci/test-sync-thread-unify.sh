#!/usr/bin/env bash
# End-to-end CI verification suite for:
#   - Unification of `std::sync::Mutex` / `std::thread::Mutex` (and `RwLock`)
#   - Reconciliation of `std::iter` and `std::iterator`
#
# Respects GLORIOUS_BIN, GLORIOUS, GLORIOUS_LIBRARY, GLORIOUS_RT.
set -euo pipefail

export SKIP_GPU=1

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
    elif [ -x "/home/malek/.local/bin/glorious2-base" ]; then
        printf '%s\n' "/home/malek/.local/bin/glorious2-base"
    elif command -v glorious2 >/dev/null 2>&1; then
        command -v glorious2
    else
        printf '%s\n' "$root/build/bootstrap/glorious2"
    fi
}

G=$(find_glorious)
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-sync-thread-unify-XXXXXX")
trap 'rm -rf "$work"' EXIT

if [ ! -f "$rt" ]; then
    rt="$work/libglorious_rt.a"
    (ulimit -c 0; nice -n 19 ionice -c 3 env GLORIOUSC="$G" GLORIOUS_LIBRARY="$lib" \
        sh "$root/compiler/runtime/build.sh" "$rt")
fi

export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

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
    local out rc
    set +e
    out=$(ulimit -c 0; nice -n 19 ionice -c 3 timeout 20s "$G" check --library "$lib" "$file" 2>&1)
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
    pass "$name"
}

run_native() {
    local name=$1
    local file=$2
    local expected=$3
    local bin="$work/${name}_bin"
    local out rc
    set +e
    out=$(ulimit -c 0; nice -n 19 ionice -c 3 timeout 60s "$G" native --library "$lib" "$file" -o "$bin" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -ne 0 ]; then
        fail "$name (native compile failed rc=$rc: $(printf '%s' "$out" | head -n 5 | tr '\n' ' '))"
        return
    fi
    set +e
    out=$(ulimit -c 0; nice -n 19 ionice -c 3 timeout 30s "$bin" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -ne 0 ]; then
        fail "$name (runtime failed rc=$rc: $(printf '%s' "$out" | head -n 5 | tr '\n' ' '))"
        return
    fi
    if [ "$out" != "$expected" ]; then
        fail "$name (expected '$expected', got '$out')"
        return
    fi
    pass "$name"
}

echo "=== [1] std::sync::Mutex & std::thread::Mutex / RwLock Type Identity & API Interop ==="

cat > "$work/mutex_type_identity.glorious" <<'EOF'
use std::sync;
use std::thread;

fn add_via_sync_guard(m: &sync::Mutex<i64>, delta: i64) -> i64 {
    let mut g: sync::MutexGuard<i64> = m.lock();
    let next = *g.get() + delta;
    *g.get_mut() = next;
    g.unlock();
    next
}

fn add_via_sync_with_lock(m: &sync::Mutex<i64>, delta: i64) -> i64 {
    m.with_lock({ v => *v = *v + delta; *v })
}

fn add_via_thread_lock(m: &thread::Mutex<i64>, delta: i64) -> i64 {
    thread::lock(m, { v => *v = *v + delta; *v })
}

fn read_via_sync_rwlock(rw: &sync::RwLock<i64>) -> i64 {
    let g: sync::RwLockReadGuard<i64> = rw.read();
    let v = *g.get();
    g.unlock();
    v
}

fn write_via_thread_rwlock(rw: &thread::RwLock<i64>, val: i64) {
    let mut g: thread::RwLockWriteGuard<i64> = rw.write();
    *g.get_mut() = val;
    g.unlock()
}

fn check_busy_while_locked(m: &sync::Mutex<i64>) -> Bool {
    let g = m.lock();
    let busy1 = match(m.try_lock()) { Some(g2) => g2.unlock(); true, None => false };
    let busy2 = match(m.try_with_lock({ v => *v })) { Some(_) => true, None => false };
    let busy3 = match(thread::try_lock(m, { v => *v })) { Some(_) => true, None => false };
    g.unlock();
    not(busy1) and { not(busy2) } and { not(busy3) }
}

fn main() -> i64 / Console {
    // Constructed with `std::thread::mutex`, passed directly as `&std::sync::Mutex<i64>`
    let m: thread::Mutex<i64> = thread::mutex(10i64);
    let a = add_via_sync_guard(&m, 5);
    let b = add_via_sync_with_lock(&m, 7);
    let c = add_via_thread_lock(&m, 3);

    // try_lock / try_with_lock contention behavior while linear guard is held
    let not_busy = check_busy_while_locked(&m);

    // try_lock / try_with_lock succeed once unlocked
    let ok_try1 = match(m.try_with_lock({ v => *v = *v + 1; *v })) { Some(x) => x, None => -1 };
    let ok_try2 = match(thread::try_lock(&m, { v => *v = *v + 4; *v })) { Some(x) => x, None => -1 };
    let final_m = sync::Mutex::into_inner(m);

    // Reverse direction: constructed with `std::sync::Mutex::new`, consumed with `std::thread::into_inner`
    let ms: sync::Mutex<String> = sync::Mutex::new(String::from("hello"));
    thread::lock(&ms, { s => s.push_str("-unified") });
    let s_out = thread::into_inner(ms);

    // RwLock identity between `std::sync::RwLock` and `std::thread::RwLock`
    let rw: thread::RwLock<i64> = thread::RwLock::new(100i64);
    let r0 = read_via_sync_rwlock(&rw);
    write_via_thread_rwlock(&rw, 250i64);
    let r1 = match(rw.try_with_read({ v => *v })) { Some(x) => x, None => -1 };
    let r2 = match(rw.try_with_write({ v => *v = *v + 50; *v })) { Some(x) => x, None => -1 };
    let r3 = rw.into_inner();

    if(a == 15 and { b == 22 } and { c == 25 }
       and { not_busy }
       and { ok_try1 == 26 } and { ok_try2 == 30 } and { final_m == 30 }
       and { s_out.as_str() == "hello-unified" }
       and { r0 == 100 } and { r1 == 250 } and { r2 == 300 } and { r3 == 300 }) {
        println("MUTEX_RWLOCK_IDENTITY_OK");
        0
    } else {
        println("MUTEX_RWLOCK_IDENTITY_BAD");
        1
    }
}
EOF
run_native "sync_thread_mutex_type_identity" "$work/mutex_type_identity.glorious" "$(printf 'MUTEX_RWLOCK_IDENTITY_OK\n0')"

echo "=== [2] Multi-Threaded Contention: Arc<Mutex<i64>> Mixing .lock(), .with_lock, and std::thread::lock ==="

cat > "$work/mutex_4threads_mixed.glorious" <<'EOF'
use std::sync::{Arc, Mutex};
use std::thread::{spawn_os, join_os, mutex, lock, try_lock};
use std::hint::spin_loop;

fn main() -> i64 / Console {
    let shared: Arc<Mutex<i64>> = Arc::new(mutex(0i64));

    let a0 = shared.clone();
    let t0 = spawn_os(fn() -> i64 {
        let mut i = 0i64;
        while({ i < 5000 }) {
            let mut g = a0.as_ref().lock();
            *g.get_mut() = *g.get() + 1;
            g.unlock();
            i = i + 1
        };
        5000
    });

    let a1 = shared.clone();
    let t1 = spawn_os(fn() -> i64 {
        let mut i = 0i64;
        while({ i < 5000 }) {
            lock(a1.as_ref(), { v => *v = *v + 1 });
            i = i + 1
        };
        5000
    });

    let a2 = shared.clone();
    let t2 = spawn_os(fn() -> i64 {
        let mut i = 0i64;
        while({ i < 5000 }) {
            a2.as_ref().with_lock({ v => *v = *v + 1 });
            i = i + 1
        };
        5000
    });

    let a3 = shared.clone();
    let t3 = spawn_os(fn() -> i64 {
        let mut i = 0i64;
        while({ i < 5000 }) {
            if(i % 2 == 0) {
                let mut done = false;
                while({ not(done) }) {
                    match(try_lock(a3.as_ref(), { v => *v = *v + 1 })) {
                        Some(_) => done = true,
                        None => spin_loop()
                    }
                }
            } else {
                let mut g = a3.as_ref().lock();
                *g.get_mut() = *g.get() + 1;
                g.unlock()
            };
            i = i + 1
        };
        5000
    });

    let s = join_os(t0) + join_os(t1) + join_os(t2) + join_os(t3);
    let total = lock(shared.as_ref(), { v => *v });
    if(s == 20000 and { total == 20000 }) {
        println("CONTENTION_4THREADS_20000_OK");
        0
    } else {
        println(total);
        1
    }
}
EOF
run_native "arc_mutex_4threads_mixed_lock" "$work/mutex_4threads_mixed.glorious" "$(printf 'CONTENTION_4THREADS_20000_OK\n0')"

echo "=== [3] Defer Unlock on Early @label Exit & Cancelled Effects (with_lock, try_with_lock, thread::lock, try_lock, RwLock) ==="

cat > "$work/mutex_defer_unlock.glorious" <<'EOF'
use std::sync::{Mutex, RwLock};
use std::thread::{mutex, lock, try_lock};

effect Abort { abort_op() -> i64 }

fn main() -> i64 / Console {
    // 1. m.with_lock early @label exit
    let m1 = Mutex::new(1i64);
    let _ = @out1 { m1.with_lock({ v => *v = 11; @out1(0) }) };
    let v1 = lock(&m1, { v => *v });

    // 2. std::thread::lock early @label exit (heap String)
    let m2 = mutex(String::from("init"));
    let _ = @out2 { lock(&m2, { s => *s = String::from("escaped-label-ok"); @out2(0) }) };
    let v2 = m2.with_lock({ s => clone(s) });

    // 3. m.try_with_lock and std::thread::try_lock early @label exit
    let m3 = mutex(2i64);
    let _ = @out3 { let _ = m3.try_with_lock({ v => *v = 22; @out3(0) }); 0 };
    let _ = @out4 { let _ = try_lock(&m3, { v => *v = *v + 11; @out4(0) }); 0 };
    let v3 = m3.with_lock({ v => *v });

    // 4. Cancelled effect inside both m.with_lock and std::thread::lock
    let m4 = mutex(5i64);
    let _ = handle m4.with_lock({ v => *v = 55; abort_op() }) { abort_op(k) => cancel(k); 0 };
    let _ = handle lock(&m4, { v => *v = *v + 45; abort_op() }) { abort_op(k) => cancel(k); 0 };
    let v4 = lock(&m4, { v => *v });

    // 5. RwLock try_with_read / try_with_write early @label exit
    let rw = RwLock::new(7i64);
    let _ = @out5 { let _ = rw.try_with_read({ v => let _ = *v; @out5(0) }); 0 };
    let _ = @out6 { let _ = rw.try_with_write({ v => *v = 77; @out6(0) }); 0 };
    let v5 = rw.with_read({ v => *v });

    if(v1 == 11 and { v2.as_str() == "escaped-label-ok" } and { v3 == 33 } and { v4 == 100 } and { v5 == 77 }) {
        println("DEFER_UNLOCK_ALL_OK");
        0
    } else {
        println("DEFER_UNLOCK_ALL_BAD");
        1
    }
}
EOF
run_native "mutex_rwlock_defer_unlock_both" "$work/mutex_defer_unlock.glorious" "$(printf 'DEFER_UNLOCK_ALL_OK\n0')"

echo "=== [4] Compile-Time Soundness Checks (Variance, Linearity, Closure Escape, 'static Borrow) ==="

cat > "$work/reject_variance.glorious" <<'EOF'
use std::sync;
use std::thread;
fn put<'a>(m: &sync::Mutex<&'a str>, r: &'a str) { thread::lock(m, { slot => *slot = r }) }
fn bad(m: &thread::Mutex<&'static str>) {
    let local = String::from("local-uaf-string");
    put(m, local.as_str())
}
fn main() -> i64 { 0 }
EOF
expect_reject "reject_cross_module_mutex_variance_uaf" "$work/reject_variance.glorious"

cat > "$work/reject_guard_leak.glorious" <<'EOF'
use std::thread::{mutex};
fn main() -> i64 {
    let m = mutex(1i64);
    let _g = m.lock();
    0
}
EOF
expect_reject "reject_thread_mutex_linear_guard_leak" "$work/reject_guard_leak.glorious"

cat > "$work/reject_closure_escape.glorious" <<'EOF'
use std::thread::{Mutex, lock};
use std::vec::Vec;
fn stash(m: &Mutex<fn() -> i64>) {
    let mut v: Vec<i64> = Vec::new();
    v.push(99);
    let r = Vec::index(&v, 0);
    lock(m, { slot => *slot = { => *r } })
}
fn main() -> i64 { 0 }
EOF
expect_reject "reject_thread_mutex_closure_escape" "$work/reject_closure_escape.glorious"

cat > "$work/reject_stack_mutex_in_spawn_os.glorious" <<'EOF'
use std::thread::{mutex, lock, spawn_os, join_os};
fn main() -> i64 {
    let m = mutex(0i64);
    let t = spawn_os(fn() -> i64 { lock(&m, { v => *v }) });
    join_os(t)
}
EOF
expect_reject "reject_stack_thread_mutex_borrow_in_spawn_os" "$work/reject_stack_mutex_in_spawn_os.glorious"

echo "=== [5] std::iter & std::iterator Type Identity & Monomorphized Adapter Parity ==="

cat > "$work/iter_iterator_identity.glorious" <<'EOF'
use core::iter;
use std::iterator;
use std::vec::Vec;

fn consume_range(mut r: iterator::Range<i64>) -> i64 {
    iterator::sum(&mut r)
}

fn make_range_via_iterator(lo: i64, hi: i64) -> iter::Range<i64> {
    iterator::range(lo, hi)
}

fn sum_generic<I: iterator::Iterator<Item = i64>>(it: &mut I) -> i64 / <I as iterator::Iterator>::Effects {
    iter::fold(it, 0i64, { (acc, x) => acc + x })
}

fn take_lines(mut it: iterator::LinesIter<'_>) -> usize {
    iter::count(&mut it)
}

fn main() -> i64 / Console {
    // 1. Direct Range<T> type identity in both directions
    let r1: iter::Range<i64> = iter::range(1i64, 11i64);
    let s1 = consume_range(r1);
    let mut r2: iterator::Range<i64> = make_range_via_iterator(1i64, 6i64);
    let s2 = iter::sum(&mut r2);

    // 2. Monomorphized adapters capturing local non-'static reference via std::iter,
    //    passed to generic function bounded by std::iterator::Iterator!
    let thresh = 3i64;
    let factor = 10i64;
    let mut piped = iter::map(
        iter::filter(iter::range(1i64, 7i64), { x => *x > thresh }),
        { x => x * factor }
    );
    // Elements > 3 in [1..7): 4, 5, 6 -> *10 = 40 + 50 + 60 = 150
    let s3 = sum_generic(&mut piped);

    // 3. collect_vec & collect & take & skip & zip & chain & enumerate & rev
    let v_chain: Vec<i64> = iter::collect_vec(iter::chain(iter::range(1i64, 3i64), iterator::range(3i64, 5i64)));
    let mut zipped = iter::zip(iter::range(10i64, 13i64), iterator::range(1i64, 4i64));
    let zip_sum = iterator::fold(&mut zipped, 0i64, { (acc, pair) => acc + pair.0 + pair.1 });

    let mut r_collect = iter::take(iter::skip(iter::range(0i64, 20i64), 5usize), 4usize);
    let v_collected: Vec<i64> = iter::collect(&mut r_collect);

    // 4. LinesIter & SplitIter identity
    let text = "alpha\nbeta\ngamma\n";
    let n_lines = take_lines(iter::lines_iter(text));
    let mut sp: iterator::SplitIter<'_, '_> = iter::split_iter("a,b,c,d", ",");
    let n_parts = iterator::count(&mut sp);

    if(s1 == 55 and { s2 == 15 } and { s3 == 150 }
       and { v_chain.len() == 4usize } and { zip_sum == 39 }
       and { v_collected.len() == 4usize } and { v_collected[0] == 5 } and { v_collected[3] == 8 }
       and { n_lines == 3usize } and { n_parts == 4usize }) {
        println("ITER_ITERATOR_IDENTITY_OK");
        0
    } else {
        println("ITER_ITERATOR_IDENTITY_BAD");
        1
    }
}
EOF
run_native "iter_iterator_type_identity" "$work/iter_iterator_identity.glorious" "$(printf 'ITER_ITERATOR_IDENTITY_OK\n0')"

echo ""
echo "========================================="
echo "test-sync-thread-unify.sh: ${passed}/${total} passed, ${failed} failed"
echo "========================================="
[ "$failed" -eq 0 ]
