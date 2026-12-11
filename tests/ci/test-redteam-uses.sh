#!/usr/bin/env bash
# Comprehensive red-team soundness regression suite for `compiler/front/uses/**`.
# Verifies compile-time rejection of all 8 ownership / borrow / closure /
# resumption / label / linearity holes (P0-3, P0-4, P0-5, P0-6b, P0-8, P0-9,
# P0-10, P1-2) plus positive must-accept sanity checks.
#
# Respects GLORIOUS_BIN, GLORIOUS, GLORIOUS_LIBRARY, and GLORIOUS_RT.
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
export GLORIOUS_LIBRARY="$lib"
export SKIP_GPU=1

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-redteam-uses-XXXXXX")
trap 'rm -rf "$work"' EXIT

passed=0
failed=0
total=0

pass() {
    total=$((total + 1))
    passed=$((passed + 1))
    echo "PASS [$total]: $1"
}

fail() {
    total=$((total + 1))
    failed=$((failed + 1))
    echo "FAIL [$total]: $1" >&2
}

expect_reject() {
    local name=$1
    local file=$2
    local out rc
    set +e
    out=$(timeout 15s "$G" check --library "$lib" "$file" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        fail "$name (unexpectedly accepted with rc=0)"
        return
    fi
    if [ "$rc" -eq 124 ]; then
        fail "$name (timed out)"
        return
    fi
    pass "$name"
}

expect_accept() {
    local name=$1
    local file=$2
    local out rc
    set +e
    out=$(timeout 15s "$G" check --library "$lib" "$file" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -ne 0 ]; then
        fail "$name (unexpectedly rejected rc=$rc: $(printf '%s' "$out" | head -n 3 | tr '\n' ' '))"
        return
    fi
    pass "$name"
}

# =============================================================================
# 1. P0-3: Safe Double-Free & Linear Double-Consume via Move-Closure -> fn(...)
# =============================================================================
echo "=== [1] P0-3: Move-closure coerced to copyable fn(...) ==="

cat > "$work/p0_3_vec_string_double_free.glorious" <<'EOF'
use std::vec::Vec;
fn eat(s: String) -> usize / Console { println(s.len()); s.len() }
fn main() -> i64 / Console {
    let s = String::from("heap-string-for-vec-closure-double-free-0123456789abcdef");
    let mut fs: Vec<fn() -> usize / Console> = Vec::new();
    fs.push({ => eat(s) });
    let f = fs[0];
    (f() + f()) as i64
}
EOF
expect_reject "P0-3a Vec<fn()> move-closure String double-free (B2_14)" "$work/p0_3_vec_string_double_free.glorious"

cat > "$work/p0_3_struct_string_double_free.glorious" <<'EOF'
struct BoxFn { f: fn() -> usize / Console }
fn eat(s: String) -> usize / Console { println(s.len()); s.len() }
fn main() -> i64 / Console {
    let s = String::from("heap-string-for-struct-closure-double-free-0123456789abcdef");
    let b = BoxFn { f: { => eat(s) } };
    ((b.f)() + (b.f)()) as i64
}
EOF
expect_reject "P0-3b struct { f: fn() } move-closure String double-free (B2_16)" "$work/p0_3_struct_string_double_free.glorious"

cat > "$work/p0_3_vec_ticket_double_consume.glorious" <<'EOF'
use std::vec::Vec;
struct Ticket(i64)
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 { match(t) { Ticket(n) => n } }
fn main() -> i64 / Console {
    let t = Ticket(777);
    let mut fs: Vec<fn() -> i64> = Vec::new();
    fs.push({ => redeem(t) });
    let f = fs[0];
    println(f() + f());
    0
}
EOF
expect_reject "P0-3c Vec<fn()> move-closure linear Ticket 2x consume (B2_13)" "$work/p0_3_vec_ticket_double_consume.glorious"

cat > "$work/p0_3_effect_ticket_double_consume.glorious" <<'EOF'
struct Ticket(i64)
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 { match(t) { Ticket(n) => n } }
effect Save { save(f: fn() -> i64) -> () }
fn work(t: Ticket) / Save { save({ => redeem(t) }) }
fn main() -> i64 / Console {
    let mut total = 0;
    handle work(Ticket(555)) { save(f, k) => total = f() + f(); k(()) };
    println(total);
    0
}
EOF
expect_reject "P0-3d effect op move-closure linear Ticket 2x consume (B2_18)" "$work/p0_3_effect_ticket_double_consume.glorious"

cat > "$work/p0_3_vec_ticket_leak.glorious" <<'EOF'
use std::vec::Vec;
struct Ticket(i64)
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 { match(t) { Ticket(n) => n } }
fn main() -> i64 {
    let t = Ticket(1);
    let mut fs: Vec<fn() -> i64> = Vec::new();
    fs.push({ => redeem(t) });
    0
}
EOF
expect_reject "P0-3e Vec<fn()> move-closure linear Ticket leak (S1_05)" "$work/p0_3_vec_ticket_leak.glorious"

cat > "$work/p0_3_return_fn_double_free.glorious" <<'EOF'
fn eat(s: String) -> usize / Console { println(s.len()); s.len() }
fn make(s: String) -> fn() -> usize / Console { { => eat(s) } }
fn main() -> i64 / Console {
    let f = make(String::from("returned-move-closure-double-free"));
    (f() + f()) as i64
}
EOF
expect_reject "P0-3f returning move-closure as copyable fn()" "$work/p0_3_return_fn_double_free.glorious"

cat > "$work/p0_3_mut_var_move_clo.glorious" <<'EOF'
fn eat(s: String) -> usize / Console { println(s.len()); s.len() }
fn main() -> i64 / Console {
    let s = String::from("mut-var-move-closure");
    let mut f = { => eat(s) };
    (f() + f()) as i64
}
EOF
expect_reject "P0-3g let mut move-closure double-free" "$work/p0_3_mut_var_move_clo.glorious"

cat > "$work/p0_3_tuple_move_clo.glorious" <<'EOF'
fn eat(s: String) -> usize / Console { println(s.len()); s.len() }
fn main() -> i64 / Console {
    let s = String::from("tuple-move-closure");
    let p = ({ => eat(s) }, 1);
    ((p.0)() + (p.0)()) as i64
}
EOF
expect_reject "P0-3h tuple move-closure double-free" "$work/p0_3_tuple_move_clo.glorious"

# =============================================================================
# 2. P0-4: Escaping Closures in Non-Generic Structs & Algebraic Effects
# =============================================================================
echo "=== [2] P0-4: Escaping closures in structs & algebraic effects ==="

cat > "$work/p0_4_struct_escape.glorious" <<'EOF'
use std::vec::Vec;
struct Cb { f: fn() -> i64 }
fn make_bad() -> Cb {
    let mut v: Vec<i64> = Vec::new();
    v.push(42);
    let r = Vec::index(&v, 0);
    Cb { f: { => *r } }
}
fn main() -> i64 / Console { println((make_bad().f)()); 0 }
EOF
expect_reject "P0-4a non-generic struct Cb returning borrowing closure (S2_10)" "$work/p0_4_struct_escape.glorious"

cat > "$work/p0_4_struct_alias_mut.glorious" <<'EOF'
use std::vec::Vec;
struct Cb { f: fn() -> i64 }
fn main() -> i64 / Console {
    let mut v: Vec<i64> = Vec::new();
    v.push(42);
    let r = Vec::index(&v, 0);
    let cb = Cb { f: { => *r } };
    for(0..1000) { i => v.push(i as i64) };
    println((cb.f)());
    0
}
EOF
expect_reject "P0-4b non-generic struct Cb aliasing mutation of borrowed Vec (B2_46)" "$work/p0_4_struct_alias_mut.glorious"

cat > "$work/p0_4_effect_escape.glorious" <<'EOF'
use std::vec::Vec;
effect SendClo { send_clo(f: fn() -> i64) -> () }
fn inner() / SendClo {
    let mut v: Vec<i64> = Vec::new();
    v.push(42);
    let r = Vec::index(&v, 0);
    send_clo({ => *r })
}
fn main() -> i64 / Console {
    let mut saved: Option<fn() -> i64> = None;
    handle inner() { send_clo(f, k) => saved = Some(f); k(()) };
    match(saved) { Some(f) => println(f()), None => () }; 0
}
EOF
expect_reject "P0-4c closure capturing local borrow escaped via effect op (S2_13)" "$work/p0_4_effect_escape.glorious"

cat > "$work/p0_4_effect_struct_escape.glorious" <<'EOF'
use std::vec::Vec;
struct Cb { f: fn() -> i64 }
effect SendCb { send_cb(c: Cb) -> () }
fn inner() / SendCb {
    let mut v: Vec<i64> = Vec::new();
    v.push(42);
    let r = Vec::index(&v, 0);
    send_cb(Cb { f: { => *r } })
}
fn main() -> i64 / Console {
    let mut saved: Option<Cb> = None;
    handle inner() { send_cb(c, k) => saved = Some(c); k(()) };
    match(saved) { Some(c) => println((c.f)()), None => () }; 0
}
EOF
expect_reject "P0-4d struct-wrapped borrowing closure escaped via effect op" "$work/p0_4_effect_struct_escape.glorious"

# =============================================================================
# 3. P0-5: Closure &mut Capture Aliasing & / &mut Borrows
# =============================================================================
echo "=== [3] P0-5: Closure &mut capture aliasing ==="

cat > "$work/p0_5_same_scope_uaf.glorious" <<'EOF'
use std::vec::Vec;
fn main() -> i64 / Console {
    let mut v: Vec<String> = Vec::new();
    v.push(String::from("first-heap-string-0123456789abcdef"));
    let f = { => v.clear(); 0usize };
    let r = &v[0];
    let _ = f();
    println(r.as_str());
    0
}
EOF
expect_reject "P0-5a 8-line closure v.clear() aliasing &v[0] (B3_30)" "$work/p0_5_same_scope_uaf.glorious"

cat > "$work/p0_5_arg_mut_and_clo.glorious" <<'EOF'
use std::vec::Vec;
fn exploit<F>(v: &mut Vec<i64>, f: F) -> i64 where F: Fn<(), Output = ()> {
    let r = Vec::index(v, 0);
    f();
    *r
}
fn main() -> i64 / Console {
    let mut v: Vec<i64> = Vec::new();
    v.push(1337);
    println(exploit(&mut v, { => for(0..1000) { i => v.push(i as i64) } }));
    0
}
EOF
expect_reject "P0-5b simultaneous &mut v and mutating closure arg (B3_01)" "$work/p0_5_arg_mut_and_clo.glorious"

cat > "$work/p0_5_arg_ref_and_clo.glorious" <<'EOF'
use std::vec::Vec;
fn exploit<F>(r: &i64, f: F) -> i64 where F: Fn<(), Output = ()> {
    f();
    *r
}
fn main() -> i64 / Console {
    let mut v: Vec<i64> = Vec::new();
    v.push(1337);
    println(exploit(&v[0], { => for(0..1000) { i => v.push(i as i64) } }));
    0
}
EOF
expect_reject "P0-5c simultaneous &v[0] and mutating closure arg" "$work/p0_5_arg_ref_and_clo.glorious"

cat > "$work/p0_5_arg_mut_and_named_clo.glorious" <<'EOF'
use std::vec::Vec;
fn exploit<F>(v: &mut Vec<i64>, f: F) -> i64 where F: Fn<(), Output = ()> {
    let r = Vec::index(v, 0);
    f();
    *r
}
fn main() -> i64 / Console {
    let mut v: Vec<i64> = Vec::new();
    v.push(1337);
    let mutator = { => for(0..1000) { i => v.push(i as i64) } };
    println(exploit(&mut v, mutator));
    0
}
EOF
expect_reject "P0-5d simultaneous &mut v and named mutating closure variable" "$work/p0_5_arg_mut_and_named_clo.glorious"

cat > "$work/p0_5_struct_field_clo.glorious" <<'EOF'
use std::vec::Vec;
struct Holder { v: Vec<i64> }
fn main() -> i64 / Console {
    let mut h = Holder { v: Vec::new() };
    h.v.push(42);
    let f = { => h.v.clear() };
    let r = &h.v[0];
    f();
    println(*r);
    0
}
EOF
expect_reject "P0-5e closure mutating struct field aliasing &h.v[0] (B3_23)" "$work/p0_5_struct_field_clo.glorious"

cat > "$work/p0_5_two_arg_param_clo.glorious" <<'EOF'
use std::vec::Vec;
fn run2(x: &i64, f: fn(i64)) -> i64 { f(*x); *x }
fn main() -> i64 / Console {
    let mut v: Vec<i64> = Vec::new();
    v.push(42);
    println(run2(&v[0], { _: i64 => for(0..1000) { i => v.push(i as i64) } }));
    0
}
EOF
expect_reject "P0-5f 2-arg call with &v[0] and 1-param mutating closure" "$work/p0_5_two_arg_param_clo.glorious"

# =============================================================================
# 4. P0-6b: std::mem::swap & Generic &mut T Loan Flow
# =============================================================================
echo "=== [4] P0-6b: std::mem::swap & generic &mut T ==="

cat > "$work/p0_6b_swap_ref.glorious" <<'EOF'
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
expect_reject "P0-6b-a swap smuggling local &i64 into out (S2_19)" "$work/p0_6b_swap_ref.glorious"

cat > "$work/p0_6b_swap_boxref.glorious" <<'EOF'
use std::mem::swap;
struct BoxRef<'a> { s: &'a str }
fn bad<'a>(out: &mut BoxRef<'a>) {
    let local = String::from("heap-string-for-swap-boxref-uaf-0123456789abcdef");
    let mut tmp = BoxRef { s: local.as_str() };
    swap(out, &mut tmp)
}
fn main() -> i64 / Console {
    let mut b = BoxRef { s: "ok" };
    bad(&mut b); println(b.s); 0
}
EOF
expect_reject "P0-6b-b swap smuggling BoxRef<'local> into out (B4_14)" "$work/p0_6b_swap_boxref.glorious"

cat > "$work/p0_6b_generic_copy_ref.glorious" <<'EOF'
use std::vec::Vec;
fn my_copy_ref<T>(dst: &mut T, src: &T) where T: Use<[0, *]> { *dst = *src }
fn bad<'a>(out: &mut &'a i64) {
    let mut v: Vec<i64> = Vec::new();
    v.push(4321);
    let tmp: &i64 = Vec::index(&v, 0);
    my_copy_ref(out, &tmp)
}
fn main() -> i64 / Console {
    let base = 1i64; let mut r: &i64 = &base;
    bad(&mut r); println(*r); 0
}
EOF
expect_reject "P0-6b-c generic my_copy_ref<T>(&mut T, &T) smuggling local ref (B5_05)" "$work/p0_6b_generic_copy_ref.glorious"

# =============================================================================
# 5. P0-8: Multi-Shot Saved Effect Resumption (e86, e439)
# =============================================================================
echo "=== [5] P0-8: Multi-shot saved effect resumption ==="

cat > "$work/p0_8_saved_resumption_2x.glorious" <<'EOF'
effect Fork { fork() -> i64 }
fn work() -> i64 / Fork + Console {
    let s = String::from("heap-string-for-saved-resumption-double-free-0123456789abc");
    let x = fork();
    println(s.len()); x
}
fn main() -> i64 / Console {
    let mut saved: Option<fn(i64) -> i64 / Console> = None;
    let _ = handle work() { fork(k) => saved = Some(k); 0 };
    let a = match(saved) { Some(k) => k(1), None => 0 };
    let b = match(saved) { Some(k) => k(2), None => 0 };
    a + b
}
EOF
expect_reject "P0-8a saved resumption resumed twice (B2_21 / e86)" "$work/p0_8_saved_resumption_2x.glorious"

cat > "$work/p0_8_vec_resumption.glorious" <<'EOF'
use std::vec::Vec;
effect Fork { fork() -> i64 }
fn work() -> i64 / Fork { fork() + 1 }
fn main() -> i64 {
    let mut ks: Vec<fn(i64) -> i64> = Vec::new();
    let _ = handle work() { fork(k) => ks.push(k); 0 };
    let f = ks[0];
    f(1) + f(2)
}
EOF
expect_reject "P0-8b resumption stored in Vec<fn(...)>" "$work/p0_8_vec_resumption.glorious"

cat > "$work/p0_8_struct_resumption.glorious" <<'EOF'
struct SavedK { k: fn(i64) -> i64 }
effect Fork { fork() -> i64 }
fn work() -> i64 / Fork { fork() + 1 }
fn main() -> i64 {
    let s = handle work() { fork(k) => SavedK { k: k } };
    (s.k)(1) + (s.k)(2)
}
EOF
expect_reject "P0-8c resumption stored in copyable struct field" "$work/p0_8_struct_resumption.glorious"

expect_reject "P0-8d errcases/e86.glorious" "$root/tests/ci/errcases/e86.glorious"
expect_reject "P0-8e errcases/e439.glorious" "$root/tests/ci/errcases/e439.glorious"

# =============================================================================
# 6. P0-9: Escaping Label Jump (e59 / e60)
# =============================================================================
echo "=== [6] P0-9: Escaping label jump ==="

cat > "$work/p0_9_label_escape_mut.glorious" <<'EOF'
fn f(cell: &mut fn() -> i64) -> i64 { *cell = { => @f(1) }; 0 }
fn main() -> i64 / Console {
    let mut c: fn() -> i64 = { => 0 };
    let _ = f(&mut c);
    println(c()); 0
}
EOF
expect_reject "P0-9a escaping label stored through &mut fn() (e60 / S2_24)" "$work/p0_9_label_escape_mut.glorious"

cat > "$work/p0_9_label_escape_struct.glorious" <<'EOF'
struct Callback { run: fn() -> i64 }
fn main() -> i64 / Console {
    let cb = @out { Callback { run: { => @out(1) } } };
    println((cb.run)());
    0
}
EOF
expect_reject "P0-9b escaping label stored in struct Callback (B4_08)" "$work/p0_9_label_escape_struct.glorious"

expect_reject "P0-9c errcases/e59.glorious" "$root/tests/ci/errcases/e59.glorious"
expect_reject "P0-9d errcases/e60.glorious" "$root/tests/ci/errcases/e60.glorious"

# =============================================================================
# 7. P0-10: Non-HRTB Higher-Order Fn<(&T,)> Borrow Escape (e67)
# =============================================================================
echo "=== [7] P0-10: Non-HRTB Fn<(&T,)> borrow escape ==="

cat > "$work/p0_10_non_hrtb_escape.glorious" <<'EOF'
use std::vec::Vec;
fn with<F>(body: F) where F: Fn<(&i64,), Output = ()>, F: Use<[1, 1]> {
    let mut v: Vec<i64> = Vec::new(); v.push(98765);
    body(Vec::index(&v, 0))
}
fn main() -> i64 / Console {
    let mut saved: Option<&i64> = None;
    with({ r => saved = Some(r) });
    match(saved) { Some(r) => println(*r), None => () }; 0
}
EOF
expect_reject "P0-10a non-HRTB Fn<(&i64,)> borrow escape (B5_01)" "$work/p0_10_non_hrtb_escape.glorious"

expect_reject "P0-10b errcases/e67.glorious" "$root/tests/ci/errcases/e67.glorious"

# =============================================================================
# 8. P1-2: Linear Leaks via Partial Field Move (e482), is-Pattern (e235), defer replace (e179)
# =============================================================================
echo "=== [8] P1-2: Linear leaks (e482, e235, e179) ==="

cat > "$work/p1_2_partial_field_mutex.glorious" <<'EOF'
use std::sync::{Mutex, MutexGuard};
struct TwoGuards<'a> { a: MutexGuard<'a, i64>, b: MutexGuard<'a, i64> }
fn main() -> i64 / Console {
    let m1 = Mutex::new(1i64); let m2 = Mutex::new(2i64);
    let tg = TwoGuards { a: Mutex::lock(&m1), b: Mutex::lock(&m2) };
    MutexGuard::unlock(tg.a);
    if(false) { MutexGuard::unlock(tg.b) } else { () };
    0
}
EOF
expect_reject "P1-2a partial struct field MutexGuard leak (B3_05 / e482)" "$work/p1_2_partial_field_mutex.glorious"

cat > "$work/p1_2_is_pattern_ticket.glorious" <<'EOF'
struct Ticket { id: i64 }
impl Use<[1, 1]> for Ticket {}
fn main() -> i64 {
    let o = Some(Ticket { id: 10 });
    if(o is Some(g)) { 1 } else { 0 }
}
EOF
expect_reject "P1-2b is-pattern linear Ticket leak (B3_08 / e235)" "$work/p1_2_is_pattern_ticket.glorious"

cat > "$work/p1_2_defer_replace_mutex.glorious" <<'EOF'
use std::sync::{Mutex, MutexGuard};
fn drain<'a>(o: Option<MutexGuard<'a, i64>>) {
    match(o) { Some(g) => MutexGuard::unlock(g), None => () }
}
fn main() -> i64 {
    let m1 = Mutex::new(1i64); let m2 = Mutex::new(2i64);
    let mut slot = Some(Mutex::lock(&m1));
    defer drain(replace(&mut slot, Some(Mutex::lock(&m2))));
    0
}
EOF
expect_reject "P1-2c defer replace linear MutexGuard leak (B4_09 / e179)" "$work/p1_2_defer_replace_mutex.glorious"

expect_reject "P1-2d errcases/e482.glorious" "$root/tests/ci/errcases/e482.glorious"
expect_reject "P1-2e errcases/e235.glorious" "$root/tests/ci/errcases/e235.glorious"
expect_reject "P1-2f errcases/e234.glorious" "$root/tests/ci/errcases/e234.glorious"
expect_reject "P1-2g errcases/e179.glorious" "$root/tests/ci/errcases/e179.glorious"

# =============================================================================
# 9. Positive Must-Accept Sanity Checks (No False Positives!)
# =============================================================================
echo "=== [9] Positive must-accept sanity checks ==="

cat > "$work/ok_swap_same_scope.glorious" <<'EOF'
use std::mem::swap;
fn main() -> i64 / Console {
    let x = 10i64;
    let y = 20i64;
    let mut a: &i64 = &x;
    let mut b: &i64 = &y;
    swap(&mut a, &mut b);
    println(*a + *b);
    0
}
EOF
expect_accept "OK-1 valid swap(&mut a, &mut b) on same-scope refs" "$work/ok_swap_same_scope.glorious"

cat > "$work/ok_while_vec_push.glorious" <<'EOF'
use std::vec::Vec;
fn main() -> i64 / Console {
    let mut v: Vec<i64> = Vec::new();
    let mut i = 0usize;
    while({ i < 5 and { v.len() < 10 } }) {
        v.push(i as i64);
        i = i + 1
    };
    println(v.len());
    0
}
EOF
expect_accept "OK-2 valid while({ v.len() < 10 }) { v.push(...) }" "$work/ok_while_vec_push.glorious"

cat > "$work/ok_capture_mutable_no_loan.glorious" <<'EOF'
fn main() -> i64 / Console {
    let mut c = 0;
    let inc = { => c = c + 1 };
    println(c);
    inc();
    println(c);
    0
}
EOF
expect_accept "OK-3 valid capture-mutable-no-loan (spec §8.2)" "$work/ok_capture_mutable_no_loan.glorious"

cat > "$work/ok_hrtb_with.glorious" <<'EOF'
fn with_hrtb<F>(body: F) -> i64 where F: for<'a> Fn<(&'a mut i64,), Output = ()> {
    let mut n = 0;
    body(&mut n);
    n
}
fn main() -> i64 { with_hrtb({ p => *p = 5 }) }
EOF
expect_accept "OK-4 valid HRTB for<'a> Fn<(&'a mut i64,)>" "$work/ok_hrtb_with.glorious"

cat > "$work/ok_defer_replace_none.glorious" <<'EOF'
struct Ticket(i64)
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 { match(t) { Ticket(n) => n } }
fn drain(o: Option<Ticket>) { match(o) { Some(t) => let _ = redeem(t); (), None => () } }
fn main() -> i64 {
    let mut slot = Some(Ticket(2));
    defer drain(replace(&mut slot, None));
    0
}
EOF
expect_accept "OK-5 valid defer drain(replace(&mut slot, None))" "$work/ok_defer_replace_none.glorious"

cat > "$work/ok_partial_field_both_consumed.glorious" <<'EOF'
struct Ticket(i64)
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 { match(t) { Ticket(n) => n } }
struct Two { a: Ticket, b: Ticket }
fn main() -> i64 {
    let t = Two { a: Ticket(1), b: Ticket(20) };
    let n = redeem(t.a);
    n + redeem(t.b)
}
EOF
expect_accept "OK-6 valid partial struct field consume on all paths" "$work/ok_partial_field_both_consumed.glorious"

cat > "$work/ok_once_clo_called_once.glorious" <<'EOF'
fn eat(s: String) -> usize { s.len() }
fn call_once<F>(f: F) -> usize where F: Fn<(), Output = usize>, F: Use<[1, 1]> { f() }
fn main() -> i64 {
    let s = String::from("ok-once");
    call_once({ => eat(s) }) as i64
}
EOF
expect_accept "OK-7 valid move-closure passed to F: Use<[1, 1]>" "$work/ok_once_clo_called_once.glorious"

echo "=== Summary: $passed/$total passed, $failed failed ==="
if [ "$failed" -ne 0 ]; then
    exit 1
fi
