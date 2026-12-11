#!/usr/bin/env bash
# Round-2 red-team regression suite for type-system, variance, thread::lock defer,
# and const-generic soundness holes (R2-P0-5, R2-P0-6, R2-P0-7, R2-P1-2, R2-P1-3).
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

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-r2-types-XXXXXX")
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
# 1. R2-P0-5: fn(&'static str) Contravariance & Invariant Elided Lifetimes
# =============================================================================
echo "=== [1] R2-P0-5: Function-Pointer Contravariance & Invariant Lifetimes ==="

cat > "$work/r2_p0_5_fn_str_contra.glorious" <<'EOF'
use std::cell::Cell;
fn bad(c: &Cell<&'static str>) {
    let local = String::from("heap-string-fn-contra-uaf-0123456789abcdef");
    let f: fn(&'static str) -> () = fn(x: &'static str) { Cell::set(c, x) };
    let g: fn(&str) -> () = f;
    g(local.as_str())
}
fn main() -> i64 / Console {
    let c: Cell<&'static str> = Cell::new("ok");
    bad(&c);
    println(Cell::get(&c)); 0
}
EOF
expect_reject "r2_p0_5_fn_static_to_anon_str_contra_uaf" "$work/r2_p0_5_fn_str_contra.glorious"

cat > "$work/r2_p0_5_fn_named_contra.glorious" <<'EOF'
use std::cell::Cell;
fn bad<'a>(c: &Cell<&'static str>, s: &'a str) {
    let f: fn(&'static str) -> () = fn(x: &'static str) { Cell::set(c, x) };
    let g: fn(&'a str) -> () = f;
    g(s)
}
fn main() -> i64 { 0 }
EOF
expect_reject "r2_p0_5_fn_static_to_named_a_contra_uaf" "$work/r2_p0_5_fn_named_contra.glorious"

cat > "$work/r2_p0_5_fn_named_to_anon.glorious" <<'EOF'
fn bad<'a>(f: fn(&'a str) -> ()) {
    let local = String::from("heap-string-named-to-anon-uaf");
    let g: fn(&str) -> () = f;
    g(local.as_str())
}
fn main() -> i64 { 0 }
EOF
expect_reject "r2_p0_5_fn_named_a_to_anon_contra_uaf" "$work/r2_p0_5_fn_named_to_anon.glorious"

cat > "$work/r2_p0_5_fn_ref_i64_contra.glorious" <<'EOF'
use std::cell::Cell;
fn bad(c: &Cell<&'static i64>) {
    let local = 42i64;
    let f: fn(&'static i64) -> () = fn(x: &'static i64) { Cell::set(c, x) };
    let g: fn(&i64) -> () = f;
    g(&local)
}
fn main() -> i64 { 0 }
EOF
expect_reject "r2_p0_5_fn_static_ref_to_anon_ref_contra_uaf" "$work/r2_p0_5_fn_ref_i64_contra.glorious"

cat > "$work/r2_p0_5_fn_nested_return.glorious" <<'EOF'
use std::cell::Cell;
fn make(c: &Cell<&'static str>) -> fn(&str) -> () {
    fn(x: &'static str) { Cell::set(c, x) }
}
fn main() -> i64 { 0 }
EOF
expect_reject "r2_p0_5_fn_return_nested_contra_uaf" "$work/r2_p0_5_fn_nested_return.glorious"

cat > "$work/r2_p0_5_cell_static_to_anon.glorious" <<'EOF'
use std::cell::Cell;
fn bad(c: &Cell<&'static str>) {
    let c2: &Cell<&str> = c;
    let local = String::from("heap-string-cell-anon-uaf");
    Cell::set(c2, local.as_str())
}
fn main() -> i64 { 0 }
EOF
expect_reject "r2_p0_5_cell_static_to_anon_invariant_uaf" "$work/r2_p0_5_cell_static_to_anon.glorious"

cat > "$work/r2_p0_5_valid_contra_and_cov.glorious" <<'EOF'
fn use_contra<'a>(f: fn(&'a str) -> usize) -> usize {
    let g: fn(&'static str) -> usize = f;
    g("hello")
}
fn use_contra_anon(f: fn(&str) -> usize) -> usize {
    let g: fn(&'static str) -> usize = f;
    g("world")
}
fn use_ret_cov<'a>(f: fn() -> &'static str) -> &'a str {
    let g: fn() -> &'a str = f;
    let h: fn() -> &str = f;
    let _ = h();
    g()
}
fn main() -> i64 / Console {
    let a = use_contra(fn(s: &str) -> usize { s.len() });
    let b = use_contra_anon(fn(s: &str) -> usize { s.len() });
    let c = use_ret_cov(fn() -> &'static str { "ok" });
    println(a + b + c.len());
    0
}
EOF
expect_accept "r2_p0_5_valid_contravariance_and_return_covariance" "$work/r2_p0_5_valid_contra_and_cov.glorious"
run_native "r2_p0_5_valid_contra_and_cov_run" "$work/r2_p0_5_valid_contra_and_cov.glorious" "$(printf '12\n0')"

# =============================================================================
# 2. R2-P0-6: T_ASSOC & GAT Variance Invariance
# =============================================================================
echo "=== [2] R2-P0-6: Associated Type & GAT Variance ==="

cat > "$work/r2_p0_6_assoc_cell.glorious" <<'EOF'
use std::cell::Cell;
trait Boxed { type Elem; }
struct Hold<'a> { _m: &'a () }
impl<'a> Boxed for Hold<'a> { type Elem = Cell<&'a str>; }
fn put<'a>(c: &<Hold<'a> as Boxed>::Elem, r: &'a str) { Cell::set(c, r) }
fn bad(c: &<Hold<'static> as Boxed>::Elem) {
    let local = String::from("heap-string-assoc-cell-uaf-0123456789abcdef");
    put(c, local.as_str())
}
fn main() -> i64 / Console {
    let c: Cell<&'static str> = Cell::new("ok");
    bad(&c);
    println(Cell::get(&c)); 0
}
EOF
expect_reject "r2_p0_6_assoc_type_cell_uaf" "$work/r2_p0_6_assoc_cell.glorious"

cat > "$work/r2_p0_6_gat_cell.glorious" <<'EOF'
use std::cell::Cell;
trait Gat { type Elem<'a>; }
struct H {}
impl Gat for H { type Elem<'a> = Cell<&'a str>; }
fn put<'a>(c: &<H as Gat>::Elem<'a>, r: &'a str) { Cell::set(c, r) }
fn bad(c: &<H as Gat>::Elem<'static>) {
    let local = String::from("heap-string-gat-cell-uaf-0123456789abcdef");
    put(c, local.as_str())
}
fn main() -> i64 / Console {
    let c: Cell<&'static str> = Cell::new("ok");
    bad(&c);
    println(Cell::get(&c)); 0
}
EOF
expect_reject "r2_p0_6_gat_cell_uaf" "$work/r2_p0_6_gat_cell.glorious"

cat > "$work/r2_p0_6_wrapper_assoc.glorious" <<'EOF'
use std::cell::Cell;
trait Boxed { type Elem; }
struct Hold<'a> { _m: &'a () }
impl<'a> Boxed for Hold<'a> { type Elem = Cell<&'a str>; }
struct Wrap<'a> { inner: <Hold<'a> as Boxed>::Elem }
fn put<'a>(w: &Wrap<'a>, r: &'a str) { Cell::set(&w.inner, r) }
fn bad(w: &Wrap<'static>) {
    let local = String::from("heap-string-wrap-assoc-uaf");
    put(w, local.as_str())
}
fn main() -> i64 { 0 }
EOF
expect_reject "r2_p0_6_struct_wrapping_assoc_invariance" "$work/r2_p0_6_wrapper_assoc.glorious"

cat > "$work/r2_p0_6_gat_direct_cell.glorious" <<'EOF'
use std::cell::Cell;
trait Gat { type Elem<'a>; }
struct H {}
impl Gat for H { type Elem<'a> = Cell<&'a str>; }
fn put<'a>(c: &<H as Gat>::Elem<'a>, r: &'a str) { Cell::set(c, r) }
fn main() -> i64 / Console {
    let c: Cell<&'static str> = Cell::new("ok");
    let local = String::from("heap-string-gat-direct-cell-uaf");
    put(&c, local.as_str());
    println(Cell::get(&c)); 0
}
EOF
expect_reject "r2_p0_6_gat_direct_cell_uaf" "$work/r2_p0_6_gat_direct_cell.glorious"

cat > "$work/r2_p0_6_valid_gat.glorious" <<'EOF'
use std::cell::Cell;
trait Gat { type Elem<'a>; }
struct H {}
impl Gat for H { type Elem<'a> = Cell<&'a str>; }
fn put<'a>(c: &<H as Gat>::Elem<'a>, r: &'a str) { Cell::set(c, r) }
fn good(c: &<H as Gat>::Elem<'static>) {
    put(c, "updated-static")
}
fn main() -> i64 / Console {
    let c: Cell<&'static str> = Cell::new("ok");
    good(&c);
    println(Cell::get(&c)); 0
}
EOF
expect_accept "r2_p0_6_valid_gat_same_lifetime" "$work/r2_p0_6_valid_gat.glorious"

# =============================================================================
# 3. R2-P0-7: std::thread::Mutex / Shared / Sender / Receiver / Held / Opaque Variance
# =============================================================================
echo "=== [3] R2-P0-7: std::thread::Mutex, Shared, Sender, Receiver & Opaque Variance ==="

cat > "$work/r2_p0_7_thread_mutex.glorious" <<'EOF'
use std::thread::{Mutex, lock};
fn put<'a>(m: &Mutex<&'a str>, r: &'a str) { lock(m, { slot => *slot = r }) }
fn bad(m: &Mutex<&'static str>) {
    let local = String::from("heap-string-for-thread-mutex-variance-uaf-0123456789abcdef");
    put(m, local.as_str())
}
fn main() -> i64 / Console {
    let m: Mutex<&'static str> = Mutex::new("ok");
    bad(&m);
    lock(&m, { slot => println(*slot) }); 0
}
EOF
expect_reject "r2_p0_7_thread_mutex_variance_uaf" "$work/r2_p0_7_thread_mutex.glorious"

cat > "$work/r2_p0_7_thread_shared.glorious" <<'EOF'
use std::thread::{Shared};
fn take_shared<'a>(_s: &Shared<&'a str>, _r: &'a str) {}
fn bad(s: &Shared<&'static str>) {
    let local = String::from("local");
    take_shared(s, local.as_str())
}
fn main() -> i64 { 0 }
EOF
expect_reject "r2_p0_7_thread_shared_invariance" "$work/r2_p0_7_thread_shared.glorious"

cat > "$work/r2_p0_7_thread_sender.glorious" <<'EOF'
use std::thread::{Sender, send};
fn put<'a>(tx: &Sender<&'a str>, r: &'a str) { send(tx, r) }
fn bad(tx: &Sender<&'static str>) {
    let local = String::from("heap-string-sender-variance-uaf");
    put(tx, local.as_str())
}
fn main() -> i64 { 0 }
EOF
expect_reject "r2_p0_7_thread_sender_invariance" "$work/r2_p0_7_thread_sender.glorious"

cat > "$work/r2_p0_7_thread_receiver.glorious" <<'EOF'
use std::thread::{Receiver};
fn take_rx<'a>(_rx: &Receiver<&'a str>, _r: &'a str) {}
fn bad(rx: &Receiver<&'static str>) {
    let local = String::from("local");
    take_rx(rx, local.as_str())
}
fn main() -> i64 { 0 }
EOF
expect_reject "r2_p0_7_thread_receiver_invariance" "$work/r2_p0_7_thread_receiver.glorious"

cat > "$work/r2_p0_7_opaque_zero_ctor.glorious" <<'EOF'
enum Opaque<T> {}
fn use_op<'a>(_o: &Opaque<&'a str>, _r: &'a str) {}
fn bad(o: &Opaque<&'static str>) {
    let local = String::from("local");
    use_op(o, local.as_str())
}
fn main() -> i64 { 0 }
EOF
expect_reject "r2_p0_7_opaque_zero_ctor_invariance" "$work/r2_p0_7_opaque_zero_ctor.glorious"

cat > "$work/r2_p0_7_valid_thread_mutex.glorious" <<'EOF'
use std::thread::{Mutex, lock};
fn put<'a>(m: &Mutex<&'a str>, r: &'a str) { lock(m, { slot => *slot = r }) }
fn main() -> i64 / Console {
    let m: Mutex<&'static str> = Mutex::new("init");
    put(&m, "updated");
    lock(&m, { slot => println(*slot) });
    0
}
EOF
run_native "r2_p0_7_valid_thread_mutex_same_life" "$work/r2_p0_7_valid_thread_mutex.glorious" "$(printf 'updated\n0')"

# =============================================================================
# 4. R2-P1-2: std::thread::lock & with_shared Defer Unlock on @out + Abort
# =============================================================================
echo "=== [4] R2-P1-2: std::thread::lock & with_shared Defer Unlock ==="

cat > "$work/r2_p1_2_thread_lock_defer.glorious" <<'EOF'
use std::thread::{Mutex, Shared, lock, with_shared};

effect Skip { skip() -> i64 }

fn main() -> i64 / Console {
    // 1. Mutex<i64> with @out label jump
    let m1 = Mutex::new(1i64);
    let _ = @out1 { lock(&m1, { r => *r = 5; @out1(1) }) };
    let v1 = lock(&m1, { r => *r });

    // 2. Mutex<String> (non-Copy heap type!) with @out label jump
    let m2 = Mutex::new(String::from("before-jump"));
    let _ = @out2 { lock(&m2, { r => *r = String::from("after-jump-0123456789"); @out2(1) }) };
    let v2 = lock(&m2, { r => clone(r) });

    // 3. Mutex<i64> with cancelled/aborting effect
    let m3 = Mutex::new(10i64);
    let _ = handle lock(&m3, { r => *r = 42; skip() }) { skip(k) => cancel(k); 0 };
    let v3 = lock(&m3, { r => *r });

    // 4. Mutex<String> with cancelled/aborting effect
    let m4 = Mutex::new(String::from("before-abort"));
    let _ = handle lock(&m4, { r => *r = String::from("after-abort-0123456789"); skip() }) { skip(k) => cancel(k); 0 };
    let v4 = lock(&m4, { r => clone(r) });

    // 5. Shared<i64> with @out label jump
    let s1 = Shared::new(77i64);
    let _ = @out3 { with_shared(&s1, { r => let _ = *r; @out3(1) }) };
    let v5 = with_shared(&s1, { r => *r });

    if(v1 == 5 and { v2.as_str() == "after-jump-0123456789" } and { v3 == 42 } and { v4.as_str() == "after-abort-0123456789" } and { v5 == 77 }) {
        println("THREAD_LOCK_DEFER_OK");
        0
    } else {
        println("THREAD_LOCK_DEFER_BAD");
        1
    }
}
EOF
run_native "r2_p1_2_thread_lock_defer_unlock_native" "$work/r2_p1_2_thread_lock_defer.glorious" "$(printf 'THREAD_LOCK_DEFER_OK\n0')"

# =============================================================================
# 5. R2-P1-3: Const Generic Kind Validation, Inference & Huge Array Rejection
# =============================================================================
echo "=== [5] R2-P1-3: Const Generics Validation & Array Bounds ==="

cat > "$work/r2_p1_3_string_arg.glorious" <<'EOF'
fn f<const N: usize>() -> usize { N }
fn main() -> i64 / Console { println(f::<String>()); 0 }
EOF
expect_reject "r2_p1_3_const_generic_string_arg_rejected" "$work/r2_p1_3_string_arg.glorious" "const integer"

cat > "$work/r2_p1_3_type_param_arg.glorious" <<'EOF'
fn f<const N: usize>() -> usize { N }
fn bad<T>() -> usize { f::<T>() }
fn main() -> i64 { bad::<i64>() as i64 }
EOF
expect_reject "r2_p1_3_const_generic_type_param_rejected" "$work/r2_p1_3_type_param_arg.glorious" "const integer"

cat > "$work/r2_p1_3_uninferred.glorious" <<'EOF'
fn f<const N: usize>() -> usize { N }
fn main() -> i64 / Console { println(f()); 0 }
EOF
expect_reject "r2_p1_3_const_generic_uninferred_rejected" "$work/r2_p1_3_uninferred.glorious" "cannot infer"

cat > "$work/r2_p1_3_struct_string_arg.glorious" <<'EOF'
struct Matrix<const R: usize, const C: usize> { data: [[i64; C]; R] }
fn bad(_m: Matrix<String, 3>) {}
fn main() -> i64 { 0 }
EOF
expect_reject "r2_p1_3_struct_const_generic_string_rejected" "$work/r2_p1_3_struct_string_arg.glorious" "const integer"

cat > "$work/r2_p1_3_array_mismatch.glorious" <<'EOF'
fn dot<const N: usize>(a: &[i64; N], b: &[i64; N]) -> i64 { a[0] + b[0] }
fn main() -> i64 { dot(&[1, 2, 3], &[1, 2, 3, 4]) }
EOF
expect_reject "r2_p1_3_const_generic_array_len_mismatch" "$work/r2_p1_3_array_mismatch.glorious"

cat > "$work/r2_p1_3_turbofish_mismatch.glorious" <<'EOF'
fn dot<const N: usize>(a: &[i64; N], b: &[i64; N]) -> i64 { a[0] + b[0] }
fn main() -> i64 { dot::<3>(&[1, 2, 3, 4], &[1, 2, 3, 4]) }
EOF
expect_reject "r2_p1_3_const_generic_turbofish_len_mismatch" "$work/r2_p1_3_turbofish_mismatch.glorious"

cat > "$work/r2_p1_3_huge_const_array.glorious" <<'EOF'
fn f<const N: usize>() -> [i64; N] { [0; N] }
fn main() -> i64 { let _ = f::<999999999999>(); 0 }
EOF
expect_reject "r2_p1_3_huge_const_generic_array_rejected" "$work/r2_p1_3_huge_const_array.glorious" "maximum supported size"

cat > "$work/r2_p1_3_huge_lit_type.glorious" <<'EOF'
fn bad(_a: [i64; 999999999999]) {}
fn main() -> i64 { 0 }
EOF
expect_reject "r2_p1_3_huge_array_type_rejected" "$work/r2_p1_3_huge_lit_type.glorious" "maximum supported size"

cat > "$work/r2_p1_3_huge_repeat.glorious" <<'EOF'
fn main() -> i64 { let _a = [0i64; 999999999999]; 0 }
EOF
expect_reject "r2_p1_3_huge_array_repeat_rejected" "$work/r2_p1_3_huge_repeat.glorious" "maximum supported size"

cat > "$work/r2_p1_3_valid_const.glorious" <<'EOF'
struct Matrix<const R: usize, const C: usize> { data: [[i64; C]; R] }
impl<const R: usize, const C: usize> Matrix<R, C> {
    fn dims(self: &Self) -> usize { R * 10 + C }
}
fn zeros<const R: usize, const C: usize>() -> Matrix<R, C> { Matrix { data: [[0; C]; R] } }
fn swap_dims<const R: usize, const C: usize>(_m: &Matrix<R, C>) -> Matrix<C, R> { zeros::<C, R>() }
fn dot<const N: usize>(a: &[i64; N], b: &[i64; N]) -> i64 {
    let mut s = 0i64;
    let mut i = 0usize;
    while({ i < N }) { s = s + a[i] * b[i]; i = i + 1 };
    s
}
fn id_const<const N: usize>() -> usize { N }
fn main() -> i64 / Console {
    let m = zeros::<2, 3>();
    let t = swap_dims(&m);
    let d = dot(&[1, 2, 3], &[4, 5, 6]);
    let d2 = dot::<2>(&[3, 4], &[5, 6]);
    println(t.dims() + id_const::<7>() + (d as usize) + (d2 as usize));
    0
}
EOF
expect_accept "r2_p1_3_valid_const_generics_check" "$work/r2_p1_3_valid_const.glorious"
run_native "r2_p1_3_valid_const_generics_run" "$work/r2_p1_3_valid_const.glorious" "$(printf '110\n0')"

echo ""
echo "========================================="
echo "test-r2-types.sh: $passed/$total passed, $failed failed"
echo "========================================="
[ "$failed" -eq 0 ]
