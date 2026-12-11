#!/usr/bin/env bash
# Comprehensive red-team regression suite for type-system, variance, lifetime,
# ThreadSafe/'static, `as`-cast, lock-defer, and associated-effect-row soundness
# holes (P0-1, P0-2, P0-6a, P0-7, P0-11, P1-1, P1-3, P1-5).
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

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-redteam-types-XXXXXX")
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
# P0-1: Safe Arbitrary transmute<T, U> via Overlapping Impls + Assoc Types (e546)
# =============================================================================
echo "=== [1] P0-1: Trait Specialization Ambiguity & Associated Types (e546) ==="

cat > "$work/p0_1_transmute.glorious" <<'EOF'
trait Same { type Out; }
struct W<T>(T)
impl<T> Same for W<T> { type Out = T; }
impl Same for W<i64> { type Out = &'static i64; }
fn id_cast<T>(x: T) -> <W<T> as Same>::Out { x }
fn main() -> i64 / Console {
    let p: &'static i64 = id_cast(0x41414141i64);
    println(*p);
    0
}
EOF
expect_reject "p0_1_safe_transmute_ptr" "$work/p0_1_transmute.glorious" "which implementation of"

cat > "$work/p0_1_with_bound_mismatch.glorious" <<'EOF'
trait Same { type Out; }
struct W<T>(T)
impl<T> Same for W<T> { type Out = T; }
impl Same for W<i64> { type Out = &'static i64; }
fn id_cast<T, X>(x: T) -> <X as Same>::Out where X: Same { x }
fn main() -> i64 { 0 }
EOF
expect_reject "p0_1_with_bound_cannot_unify" "$work/p0_1_with_bound_mismatch.glorious" "expected"

expect_reject "p0_1_errcase_e546" "$root/tests/ci/errcases/e546.glorious" "which implementation of"

cat > "$work/p0_1_valid_with_bound.glorious" <<'EOF'
trait Kind { fn kind(Self) -> i64 }
struct Wrap<T>(T)
impl<T> Kind for Wrap<T> { fn kind(w: Wrap<T>) -> i64 { 0 } }
impl Kind for Wrap<i64> { fn kind(w: Wrap<i64>) -> i64 { 1 } }
fn of<W: Kind>(w: W) -> i64 { kind(w) }
fn main() -> i64 { of(Wrap(5)) }
EOF
expect_accept "p0_1_valid_explicit_where_bound" "$work/p0_1_valid_with_bound.glorious"

# =============================================================================
# P0-2: Invariance for Interior-Mutability & Mutable-Slice Types + HRTB
# =============================================================================
echo "=== [2] P0-2: Variance (Cell, RefCell, Mutex, RwLock, OnceLock, UnsafeCell, SliceMut, HRTB) ==="

cat > "$work/p0_2_cell.glorious" <<'EOF'
use std::cell::Cell;
fn smuggle<'a>(c: &Cell<&'a str>, r: &'a str) { Cell::set(c, r) }
fn fill_dangling(c: &Cell<&'static str>) {
    let s = String::from("heap-allocated-string-for-variance-uaf");
    smuggle(c, s.as_str())
}
fn main() -> i64 / Console {
    let c: Cell<&'static str> = Cell::new("safe");
    fill_dangling(&c);
    println(Cell::get(&c));
    0
}
EOF
expect_reject "p0_2_cell_variance_uaf" "$work/p0_2_cell.glorious"

cat > "$work/p0_2_cell_rev.glorious" <<'EOF'
use std::cell::Cell;
fn smuggle_rev<'a>(r: &'a str, c: &Cell<&'a str>) { Cell::set(c, r) }
fn fill_dangling(c: &Cell<&'static str>) {
    let s = String::from("heap-allocated-string-for-variance-uaf");
    smuggle_rev(s.as_str(), c)
}
fn main() -> i64 { 0 }
EOF
expect_reject "p0_2_cell_variance_rev_arg_order" "$work/p0_2_cell_rev.glorious"

cat > "$work/p0_2_cell_swap.glorious" <<'EOF'
use std::cell::Cell;
fn bad(c: &Cell<&'static str>) {
    let s = String::from("heap-string-for-cell-swap");
    let local_cell: Cell<&str> = Cell::new(s.as_str());
    Cell::swap(c, &local_cell)
}
fn main() -> i64 { 0 }
EOF
expect_reject "p0_2_cell_swap_variance_uaf" "$work/p0_2_cell_swap.glorious"

cat > "$work/p0_2_refcell.glorious" <<'EOF'
use std::cell::RefCell;
fn smuggle<'a>(c: &RefCell<&'a str>, r: &'a str) { let _ = RefCell::replace(c, r); () }
fn fill_dangling(c: &RefCell<&'static str>) {
    let s = String::from("heap-allocated-string-for-refcell-uaf");
    smuggle(c, s.as_str())
}
fn main() -> i64 { 0 }
EOF
expect_reject "p0_2_refcell_variance_uaf" "$work/p0_2_refcell.glorious"

cat > "$work/p0_2_mutex.glorious" <<'EOF'
use std::sync::Mutex;
fn smuggle<'a>(m: &Mutex<&'a str>, r: &'a str) { Mutex::with_lock(m, { slot => *slot = r }) }
fn fill_dangling(m: &Mutex<&'static str>) {
    let s = String::from("heap-allocated-string-for-mutex-uaf");
    smuggle(m, s.as_str())
}
fn main() -> i64 { 0 }
EOF
expect_reject "p0_2_mutex_variance_uaf" "$work/p0_2_mutex.glorious"

cat > "$work/p0_2_rwlock.glorious" <<'EOF'
use std::sync::RwLock;
fn smuggle<'a>(m: &RwLock<&'a str>, r: &'a str) { RwLock::with_write(m, { slot => *slot = r }) }
fn fill_dangling(m: &RwLock<&'static str>) {
    let s = String::from("heap-allocated-string-for-rwlock-uaf");
    smuggle(m, s.as_str())
}
fn main() -> i64 { 0 }
EOF
expect_reject "p0_2_rwlock_variance_uaf" "$work/p0_2_rwlock.glorious"

cat > "$work/p0_2_oncelock.glorious" <<'EOF'
use std::sync::OnceLock;
fn smuggle<'a>(o: &OnceLock<&'a str>, r: &'a str) { let _ = OnceLock::set(o, r); () }
fn fill_dangling(o: &OnceLock<&'static str>) {
    let s = String::from("heap-allocated-string-for-oncelock-uaf");
    smuggle(o, s.as_str())
}
fn main() -> i64 { 0 }
EOF
expect_reject "p0_2_oncelock_variance_uaf" "$work/p0_2_oncelock.glorious"

cat > "$work/p0_2_slicemut.glorious" <<'EOF'
use std::vec::Vec;
fn put<'a>(s: &mut [&'a str], r: &'a str) { s[0] = r }
fn bad(s: &mut [&'static str]) {
    let local = String::from("heap-string-for-slicemut-variance-uaf");
    put(s, local.as_str())
}
fn main() -> i64 / Console {
    let mut v: Vec<&'static str> = Vec::new();
    v.push("ok"); bad(v.as_mut_slice()); println(v[0]); 0
}
EOF
expect_reject "p0_2_slicemut_variance_uaf" "$work/p0_2_slicemut.glorious"

cat > "$work/p0_2_user_wrapper.glorious" <<'EOF'
use std::cell::Cell;
struct MyBox<T> { inner: Cell<T> }
fn smuggle<'a>(b: &MyBox<&'a str>, r: &'a str) { Cell::set(&b.inner, r) }
fn fill_dangling(b: &MyBox<&'static str>) {
    let s = String::from("heap-string-for-user-wrapper-uaf");
    smuggle(b, s.as_str())
}
fn main() -> i64 { 0 }
EOF
expect_reject "p0_2_user_wrapper_invariance" "$work/p0_2_user_wrapper.glorious"

cat > "$work/p0_2_hrtb.glorious" <<'EOF'
use std::cell::Cell;
fn with_local<F>(f: F) where F: for<'a> Fn<(&'a str,), Output = ()>, F: Use<[1, 1]> {
    let s = String::from("heap-string-for-hrtb-variance-uaf");
    f(s.as_str())
}
fn main() -> i64 / Console {
    let c: Cell<&'static str> = Cell::new("ok");
    with_local({ r => Cell::set(&c, r) });
    println(Cell::get(&c));
    0
}
EOF
expect_reject "p0_2_hrtb_cell_escape" "$work/p0_2_hrtb.glorious"

cat > "$work/p0_2_covariant_ok.glorious" <<'EOF'
fn longest<'a>(x: &'a str, y: &'a str) -> &'a str { if(x.len() >= y.len()) { x } else { y } }
fn main() -> i64 / Console {
    let s = String::from("longer-local-string");
    let r = longest("hi", s.as_str());
    println(r);
    0
}
EOF
expect_accept "p0_2_valid_covariant_narrowing" "$work/p0_2_covariant_ok.glorious"

cat > "$work/p0_2_covariant_return_static_bad.glorious" <<'EOF'
fn longest<'a>(x: &'a str, y: &'a str) -> &'a str { if(x.len() >= y.len()) { x } else { y } }
fn bad() -> &'static str {
    let s = String::from("local-string");
    longest("hi", s.as_str())
}
fn main() -> i64 { 0 }
EOF
expect_reject "p0_2_covariant_cannot_escape_as_static" "$work/p0_2_covariant_return_static_bad.glorious"

# =============================================================================
# P0-6a: life_outlives (LOCAL_LIFE must never outlive named `'a`)
# =============================================================================
echo "=== [3] P0-6a: life_outlives LOCAL_LIFE vs Named Lifetime 'a ==="

cat > "$work/p0_6a_swap.glorious" <<'EOF'
use std::mem::swap;
use std::vec::Vec;
fn bad<'a>(out: &mut &'a i64) {
    let mut v: Vec<i64> = Vec::new();
    v.push(4321);
    let mut tmp: &i64 = Vec::index(&v, 0);
    swap(out, &mut tmp)
}
fn main() -> i64 / Console {
    let base = 1i64; let mut r: &i64 = &base;
    bad(&mut r); println(*r); 0
}
EOF
expect_reject "p0_6a_swap_local_into_named_life" "$work/p0_6a_swap.glorious"

cat > "$work/p0_6a_boxref_swap.glorious" <<'EOF'
use std::mem::swap;
struct BoxRef<'a> { s: &'a str }
fn bad<'a>(out: &mut BoxRef<'a>) {
    let local = String::from("heap-string-for-boxref-swap-uaf");
    let mut tmp = BoxRef { s: local.as_str() };
    swap(out, &mut tmp)
}
fn main() -> i64 { 0 }
EOF
expect_reject "p0_6a_boxref_swap_uaf" "$work/p0_6a_boxref_swap.glorious"

cat > "$work/p0_6a_generic_copy.glorious" <<'EOF'
use std::vec::Vec;
fn my_copy_ref<T>(dst: &mut T, src: &T) { *dst = *src }
fn bad<'a>(out: &mut &'a i64) {
    let mut v: Vec<i64> = Vec::new();
    v.push(4321);
    let tmp: &i64 = Vec::index(&v, 0);
    my_copy_ref(out, &tmp)
}
fn main() -> i64 { 0 }
EOF
expect_reject "p0_6a_generic_copy_ref_uaf" "$work/p0_6a_generic_copy.glorious"

cat > "$work/p0_6a_set_ref.glorious" <<'EOF'
fn set_ref<'a>(slot: &mut &'a i64, r: &'a i64) { *slot = r }
fn bad<'a>(slot: &mut &'a i64) {
    let local = 99i64;
    set_ref(slot, &local)
}
fn main() -> i64 { 0 }
EOF
expect_reject "p0_6a_set_ref_local_into_named_a" "$work/p0_6a_set_ref.glorious"

# =============================================================================
# P0-7: Cross-Thread ThreadSafe & 'static Escapes (4 Vectors)
# =============================================================================
echo "=== [4] P0-7: Cross-Thread ThreadSafe & 'static Escapes ==="

cat > "$work/p0_7a_struct_fn_uaf.glorious" <<'EOF'
use std::vec::Vec;
use std::thread::{spawn_os, join_os, OsThread};
struct Job { run: fn() -> i64 / Console }
fn spawn_bad() -> OsThread<i64> {
    let mut v: Vec<i64> = Vec::new(); v.push(123456);
    let r = Vec::index(&v, 0);
    let job = Job { run: { => *r } };
    spawn_os(fn() -> i64 / Console { (job.run)() })
}
fn main() -> i64 / Console { println(join_os(spawn_bad())); 0 }
EOF
expect_reject "p0_7a_struct_fn_uaf" "$work/p0_7a_struct_fn_uaf.glorious" "ThreadSafe"

cat > "$work/p0_7a_struct_fn_cell.glorious" <<'EOF'
use std::cell::Cell;
use std::thread::{spawn_os, join_os};
struct Job { run: fn() -> i64 }
fn main() -> i64 / Console {
    let c = Cell::new(0i64);
    let job = Job { run: { => Cell::set(&c, 1); Cell::get(&c) } };
    let t = spawn_os(fn() -> i64 / Console { (job.run)() });
    println(join_os(t)); 0
}
EOF
expect_reject "p0_7a_struct_fn_cell_race" "$work/p0_7a_struct_fn_cell.glorious" "ThreadSafe"

cat > "$work/p0_7a_bare_fn_param.glorious" <<'EOF'
use std::thread::{spawn_os, OsThread};
fn evil(f: fn() -> i64 / Console) -> OsThread<i64> {
    spawn_os(f)
}
fn main() -> i64 { 0 }
EOF
expect_reject "p0_7a_bare_fn_param_spawn_os" "$work/p0_7a_bare_fn_param.glorious"

cat > "$work/p0_7b_assoc_rc.glorious" <<'EOF'
use std::cell::Rc;
use std::thread::{spawn_os, join_os};
trait Hide { type Item; }
struct Tag {}
impl Hide for Tag { type Item = Rc<i64>; }
fn send_rc<H: Hide>(x: H::Item) -> i64 where H: 'static {
    join_os(spawn_os(fn() -> i64 / Console { let _ = x; 1 }))
}
fn main() -> i64 / Console {
    let r = Rc::new(42i64); let r2 = Rc::clone(&r);
    println(send_rc::<Tag>(r2)); println(*Rc::as_ref(&r)); 0
}
EOF
expect_reject "p0_7b_assoc_type_threadsafe_bypass" "$work/p0_7b_assoc_rc.glorious" "ThreadSafe"

cat > "$work/p0_7b_assoc_direct_pend.glorious" <<'EOF'
trait Hide { type Item; }
fn require_ts<T: ThreadSafe>(x: T) { let _ = x; () }
fn bad<H: Hide>(x: H::Item) { require_ts(x) }
fn main() -> i64 { 0 }
EOF
expect_reject "p0_7b_assoc_direct_pend_threadsafe" "$work/p0_7b_assoc_direct_pend.glorious" "ThreadSafe"

cat > "$work/p0_7b_assoc_ok.glorious" <<'EOF'
trait Hide { type Item; }
struct Good {}
impl Hide for Good { type Item = i64; }
fn require_ts<T: ThreadSafe>(x: T) -> i64 { let _ = x; 1 }
fn ok<H: Hide>(x: H::Item) -> i64 where H::Item: ThreadSafe { require_ts(x) }
fn main() -> i64 { ok::<Good>(42) }
EOF
expect_accept "p0_7b_assoc_with_threadsafe_bound_ok" "$work/p0_7b_assoc_ok.glorious"

cat > "$work/p0_7c_spawn_detached_uaf.glorious" <<'EOF'
use std::vec::Vec;
use std::thread::{spawn_detached, Detached};
fn bad() -> Detached<i64> {
    let mut v: Vec<i64> = Vec::new(); v.push(7);
    let r = Vec::index(&v, 0);
    spawn_detached(fn() -> i64 / Console { *r })
}
fn main() -> i64 { bad().wait() }
EOF
expect_reject "p0_7c_spawn_detached_local_uaf" "$work/p0_7c_spawn_detached_uaf.glorious"

cat > "$work/p0_7c_spawn_detached_cell.glorious" <<'EOF'
use std::cell::Cell;
use std::thread::{spawn_detached};
fn main() -> i64 {
    let c = Cell::new(0i64);
    let d = spawn_detached(fn() -> i64 / Console { Cell::set(&c, 1); Cell::get(&c) });
    d.wait()
}
EOF
expect_reject "p0_7c_spawn_detached_cell_race" "$work/p0_7c_spawn_detached_cell.glorious"

cat > "$work/p0_7c_spawn_detached_cell_move.glorious" <<'EOF'
use std::cell::Cell;
use std::thread::{spawn_detached};
fn main() -> i64 {
    let c = Cell::new(1i64);
    let d = spawn_detached(fn() -> i64 / Console { Cell::into_inner(c) });
    d.wait()
}
EOF
expect_reject "p0_7c_spawn_detached_cell_move_threadsafe" "$work/p0_7c_spawn_detached_cell_move.glorious" "ThreadSafe"

cat > "$work/p0_7d_run_pool_uaf.glorious" <<'EOF'
use std::vec::Vec;
use std::task::{Spawn, TaskControl, spawn, join, run_pool};
fn main() -> i64 / Console {
    run_pool(2usize, fn() -> i64 / Spawn<i64> + TaskControl<i64> + Console {
        let h = {
            let mut v: Vec<i64> = Vec::new();
            v.push(42);
            let r = Vec::index(&v, 0);
            spawn(fn() -> i64 { *r })
        };
        match(join(h)) { Ok(x) => println(x); x, Err(_) => 0 }
    })
}
EOF
expect_reject "p0_7d_run_pool_local_uaf" "$work/p0_7d_run_pool_uaf.glorious"

cat > "$work/p0_7d_run_pool_cell.glorious" <<'EOF'
use std::cell::Cell;
use std::task::{Spawn, TaskControl, spawn, join, run_pool};
fn main() -> i64 / Console {
    let c = Cell::new(0i64);
    run_pool(2usize, fn() -> i64 / Spawn<i64> + TaskControl<i64> + Console {
        let h1 = spawn(fn() -> i64 { Cell::set(&c, 1); Cell::get(&c) });
        let h2 = spawn(fn() -> i64 { Cell::set(&c, 2); Cell::get(&c) });
        let a = match(join(h1)) { Ok(x) => x, Err(_) => 0 };
        let b = match(join(h2)) { Ok(x) => x, Err(_) => 0 };
        a + b
    })
}
EOF
expect_reject "p0_7d_run_pool_cell_race" "$work/p0_7d_run_pool_cell.glorious"

cat > "$work/p0_7d_run_pool_cell_move.glorious" <<'EOF'
use std::cell::Cell;
use std::task::{Spawn, TaskControl, spawn, join, run_pool};
fn main() -> i64 {
    let c = Cell::new(42i64);
    run_pool(2usize, fn() -> i64 / Spawn<i64> + TaskControl<i64> {
        let h = spawn(fn() -> i64 { Cell::into_inner(c) });
        match(join(h)) { Ok(x) => x, Err(_) => 0 }
    })
}
EOF
expect_reject "p0_7d_run_pool_cell_move_threadsafe" "$work/p0_7d_run_pool_cell_move.glorious" "ThreadSafe"

cat > "$work/p0_7d_run_pool_ret_rc.glorious" <<'EOF'
use std::cell::Rc;
use std::task::{Spawn, TaskControl, spawn, join, run_pool};
fn main() -> i64 {
    let r = run_pool(2usize, fn() -> Rc<i64> / Spawn<Rc<i64>> + TaskControl<Rc<i64>> {
        let h = spawn(fn() -> Rc<i64> { Rc::new(7i64) });
        match(join(h)) { Ok(v) => v, Err(_) => Rc::new(0i64) }
    });
    *Rc::as_ref(&r)
}
EOF
expect_reject "p0_7d_run_pool_non_threadsafe_return" "$work/p0_7d_run_pool_ret_rc.glorious" "ThreadSafe"

# =============================================================================
# P0-11 & P1-5: `as` Cast Soundness
# =============================================================================
echo '=== [5] P0-11 & P1-5: `as` Cast Soundness ==='

cat > "$work/p0_11_forge_option.glorious" <<'EOF'
fn main() -> i64 / Console {
    let o: Option<String> = 1i64 as Option<String>;
    match(o) { Some(s) => println(s.len()), None => println(0) };
    0
}
EOF
expect_reject "p0_11_forge_option_string" "$work/p0_11_forge_option.glorious" "invalid \`as\` cast"

cat > "$work/p0_11_forge_payload_enum.glorious" <<'EOF'
enum Boxed { Empty, Full(String) }
fn main() -> i64 / Console {
    let b: Boxed = 0x41414141i64 as Boxed;
    match(b) { Boxed::Full(s) => println(s.len()), Boxed::Empty => println(0) };
    0
}
EOF
expect_reject "p0_11_forge_payload_enum" "$work/p0_11_forge_payload_enum.glorious" "invalid \`as\` cast"

cat > "$work/p1_5_forge_bool.glorious" <<'EOF'
fn main() -> i64 {
    let b: Bool = 2i64 as Bool;
    if(b) { 1 } else { 0 }
}
EOF
expect_reject "p1_5_forge_bool" "$work/p1_5_forge_bool.glorious" "invalid \`as\` cast"

cat > "$work/p1_5_forge_unit_enum.glorious" <<'EOF'
enum Color { Red, Green, Blue }
fn main() -> i64 {
    let c: Color = 99i64 as Color;
    match(c) { Color::Red => 0, Color::Green => 1, Color::Blue => 2 }
}
EOF
expect_reject "p1_5_forge_unit_enum" "$work/p1_5_forge_unit_enum.glorious" "invalid \`as\` cast"

cat > "$work/p1_5_u32_as_char.glorious" <<'EOF'
fn main() -> i64 {
    let c: char = 0x110000u32 as char;
    let _ = c;
    0
}
EOF
expect_reject "p1_5_u32_as_char" "$work/p1_5_u32_as_char.glorious" "invalid \`as\` cast"

cat > "$work/p1_5_valid_casts.glorious" <<'EOF'
enum Color { Red, Green, Blue }
fn main() -> i64 {
    let a: char = 65u8 as char;
    let b: u32 = a as u32;
    let c: i64 = true as i64;
    let d: i64 = Color::Green as i64;
    let e: f64 = 42i64 as f64;
    let f: i32 = e as i32;
    (b as i64) + c + d + (f as i64)
}
EOF
expect_accept "p1_5_valid_scalar_and_u8_char_casts" "$work/p1_5_valid_casts.glorious"

# =============================================================================
# P1-1: Lock & RefCell Defer Unlock on Aborting Effects & Label Jumps
# =============================================================================
echo "=== [6] P1-1: Mutex / RwLock / RefCell Defer Unlock on Abort & Label Jump ==="

cat > "$work/p1_1_defer_unlock.glorious" <<'EOF'
use std::sync::{Mutex, MutexGuard, RwLock, RwLockWriteGuard};
use std::cell::{RefCell, RefMut};

effect Bail { bail() -> ! }
effect Skip { skip() -> i64 }

fn main() -> i64 / Console {
    // 1. Mutex::with_lock with aborting `-> !` effect
    let m1 = Mutex::new(10i64);
    let _ = handle Mutex::with_lock(&m1, { r => *r = 20; bail() }) { bail() => 0 };
    let ok_m1 = match(Mutex::try_lock(&m1)) { Some(g) => let v = *MutexGuard::get(&g); MutexGuard::unlock(g); v == 20, None => false };

    // 2. Mutex::with_lock with `[0, 1]` cancelled effect
    let m2 = Mutex::new(1i64);
    let _ = handle Mutex::with_lock(&m2, { r => *r = 33; skip() }) { skip(k) => cancel(k); 0 };
    let ok_m2 = match(Mutex::try_lock(&m2)) { Some(g) => let v = *MutexGuard::get(&g); MutexGuard::unlock(g); v == 33, None => false };

    // 3. Mutex::with_lock with label jump `@out`
    let m3 = Mutex::new(1i64);
    let _ = @out { Mutex::with_lock(&m3, { r => *r = 44; @out(1) }) };
    let ok_m3 = match(Mutex::try_lock(&m3)) { Some(g) => let v = *MutexGuard::get(&g); MutexGuard::unlock(g); v == 44, None => false };

    // 4. RwLock::with_read & with_write with aborting effect
    let rw = RwLock::new(5i64);
    let _ = handle RwLock::with_read(&rw, { _r => bail() }) { bail() => 0 };
    let _ = handle RwLock::with_write(&rw, { r => *r = 55; bail() }) { bail() => 0 };
    let ok_rw = match(RwLock::try_write(&rw)) { Some(g) => let v = *RwLockWriteGuard::get(&g); RwLockWriteGuard::unlock(g); v == 55, None => false };

    // 5. RefCell::with_borrow & with_borrow_mut with aborting effect + label jump
    let rc = RefCell::new(7i64);
    let _ = handle RefCell::with_borrow(&rc, { _r => bail() }) { bail() => 0 };
    let _ = handle RefCell::with_borrow_mut(&rc, { r => *r = 77; bail() }) { bail() => 0 };
    let _ = @out2 { RefCell::with_borrow_mut(&rc, { r => *r = 88; @out2(1) }) };
    let ok_rc = match(RefCell::try_borrow_mut(&rc)) { Some(g) => let v = *RefMut::get(&g); RefMut::release(g); v == 88, None => false };

    if(ok_m1 and { ok_m2 } and { ok_m3 } and { ok_rw } and { ok_rc }) {
        println("ALL_UNLOCKED_OK"); 0
    } else {
        println("DEADLOCK_BUG"); 1
    }
}
EOF
run_native "p1_1_lock_defer_unlock_on_abort_and_label" "$work/p1_1_defer_unlock.glorious" "$(printf 'ALL_UNLOCKED_OK\n0')"

# =============================================================================
# P1-3: e449 Pure Function Calling Effectful Trait Method (Associated Effect Rows)
# =============================================================================
echo "=== [7] P1-3: Associated Effect Row Soundness (e449 & e446) ==="

expect_reject "p1_3_errcase_e449" "$root/tests/ci/errcases/e449.glorious" "effect row"

cat > "$work/p1_3_concrete_stdin_pure.glorious" <<'EOF'
use std::stream::{read, Stdin};
fn pure_read() -> i64 / {} {
    let mut s = Stdin;
    match(read(&mut s, 1)) { Ok(got) => len(got) as i64, Err(_) => 0 }
}
fn main() -> i64 { pure_read() }
EOF
expect_reject "p1_3_concrete_stdin_in_pure_fn" "$work/p1_3_concrete_stdin_pure.glorious" "Console"

cat > "$work/p1_3_missing_second_assoc_row.glorious" <<'EOF'
use std::stream::{Read, Write, read, write};
use std::host::{IoError};
fn copy_bad<R: Read, W: Write>(r: &mut R, w: &mut W) -> Result<usize, IoError> / <R as Read>::Effects {
    match(read(r, 4)) {
        Ok(got) => write(w, got),
        Err(e) => Err(e)
    }
}
fn main() -> i64 { 0 }
EOF
expect_reject "p1_3_missing_second_assoc_effect_row" "$work/p1_3_missing_second_assoc_row.glorious" "effect row"

cat > "$work/p1_3_valid_assoc_rows.glorious" <<'EOF'
use std::stream::{Read, Write, MemoryCursor, read, write};
use std::host::{IoError};
fn copy_ok<R: Read, W: Write>(r: &mut R, w: &mut W) -> Result<usize, IoError> / <R as Read>::Effects + <W as Write>::Effects {
    match(read(r, 4)) {
        Ok(got) => write(w, got),
        Err(e) => Err(e)
    }
}
fn pure_mem() -> i64 / {} {
    let mut c = MemoryCursor::new([1u8, 2u8]);
    match(read(&mut c, 2)) { Ok(got) => len(got) as i64, Err(_) => 0 }
}
fn pure_constrained<R: Read<Effects = {}>>(r: &mut R) -> i64 / {} {
    match(read(r, 1)) { Ok(got) => len(got) as i64, Err(_) => 0 }
}
fn main() -> i64 { pure_mem() }
EOF
expect_accept "p1_3_valid_assoc_and_pure_constrained_rows" "$work/p1_3_valid_assoc_rows.glorious"

echo ""
echo "========================================="
echo "test-redteam-types.sh: $passed/$total passed, $failed failed"
echo "========================================="
[ "$failed" -eq 0 ]
