#!/usr/bin/env bash
# Regression suite for P0 type-soundness & generic-effect fixes:
#   1. Associated-type equality constraint enforcement (`Vec::from_array` / `ToVec<Elem = T>`
#      and arbitrary `Trait<Assoc = T>` bounds on both concrete impls and generic `assumed` bounds)
#   2. Parameterized effects (`std::value::Fail<E>`, `Report<D>`, `catch_fail`):
#      - Untyped literal inference in `Fail<i64>` / `Fail<u8>` (pre-defaulting effect unification)
#      - Multi-word payloads (`&'static str`, `String`, `(i64, i64, i64)`) without truncation/SIGSEGV
#      - Type-argument display in E0202 effect mismatch diagnostics
#   3. `Deref::Target` type inference for `*g` (`MutexGuard`, `RefMut`, `Ref`, `RwLock*Guard`, `Arc`, `Rc`, generic `G: Deref`)
#   4. Clean `Option<T>` / `Bool` formatting in type diagnostics (no `Result<T, ()>` leak)
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)

find_glorious() {
    if [ -n "${GLORIOUS_BIN:-}" ] && [ -x "$GLORIOUS_BIN" ]; then
        printf '%s\n' "$GLORIOUS_BIN"
    elif [ -n "${GLORIOUS:-}" ] && [ -x "$GLORIOUS" ]; then
        printf '%s\n' "$GLORIOUS"
    elif [ -x "$root/build/bootstrap/glorious2" ]; then
        printf '%s\n' "$root/build/bootstrap/glorious2"
    elif [ -x "/home/malek/.local/bin/glorious2-base" ]; then
        printf '%s\n' "/home/malek/.local/bin/glorious2-base"
    else
        printf '%s\n' "$root/build/bootstrap/glorious2"
    fi
}

G=$(find_glorious)
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
if [ ! -f "$rt" ] && [ -f "/home/malek/Projects/grandiose-lower/compiler/runtime/libglorious_rt.a" ]; then
    rt="/home/malek/Projects/grandiose-lower/compiler/runtime/libglorious_rt.a"
fi
export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-p0-tovec-fail-XXXXXX")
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
    local pat=${3:-}
    local forbid=${4:-}
    local out rc
    set +e
    out=$(ulimit -c 0; timeout 20s "$G" check --library "$lib" "$file" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        fail "$name (unexpectedly accepted!)"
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
    if [ -n "$forbid" ] && printf '%s\n' "$out" | grep -qF -- "$forbid"; then
        fail "$name (rejected rc=$rc, contains forbidden '$forbid': $(printf '%s' "$out" | head -n 3 | tr '\n' ' '))"
        return
    fi
    pass "$name"
}

expect_accept() {
    local name=$1
    local file=$2
    local out rc
    set +e
    out=$(ulimit -c 0; timeout 20s "$G" check --library "$lib" "$file" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -ne 0 ]; then
        fail "$name (rc=$rc: $(printf '%s' "$out" | head -n 4 | tr '\n' ' '))"
        return
    fi
    pass "$name"
}

expect_run() {
    local name=$1
    local file=$2
    local want=$3
    local bin="$work/${name}.bin"
    local out rc
    set +e
    out=$(ulimit -c 0; timeout 30s "$G" native --library "$lib" "$file" -o "$bin" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -ne 0 ]; then
        fail "$name (compile failed rc=$rc: $(printf '%s' "$out" | head -n 4 | tr '\n' ' '))"
        return
    fi
    set +e
    out=$(ulimit -c 0; timeout 30s "$bin" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -ne 0 ]; then
        fail "$name (runtime failed rc=$rc: $out)"
        return
    fi
    if [ "$out" != "$want" ]; then
        fail "$name (expected '$want', got '$out')"
        return
    fi
    pass "$name"
}

echo "=== [1] Vec::from_array & Trait<Assoc = T> Soundness ==="

cat > "$work/tovec_str_as_i64.glorious" <<'EOF'
fn make() -> Result<Vec<Option<i64>>, String> {
    Ok(Vec::from_array([Some("oops")]))
}
fn main() { let _ = make(); }
EOF
expect_reject "tovec_str_as_i64" "$work/tovec_str_as_i64.glorious" "expected \`Option<i64>\`, found \`Option<&str>\`"

cat > "$work/tovec_i64_as_str.glorious" <<'EOF'
fn make2() -> Result<Vec<Option<&'static str>>, String> {
    Ok(Vec::from_array([Some(0x41414141i64)]))
}
fn main() { let _ = make2(); }
EOF
expect_reject "tovec_i64_as_str" "$work/tovec_i64_as_str.glorious" "expected \`Option<&str>\`, found \`Option<i64>\`"

cat > "$work/tovec_i32_as_i64.glorious" <<'EOF'
fn make3() -> Result<Vec<Option<i64>>, String> {
    Ok(Vec::from_array([Some(42i32)]))
}
fn main() { let _ = make3(); }
EOF
expect_reject "tovec_i32_as_i64" "$work/tovec_i32_as_i64.glorious" "expected \`Option<i64>\`, found \`Option<i32>\`"

cat > "$work/tovec_intlit_as_str.glorious" <<'EOF'
fn make4() -> Vec<Option<&'static str>> {
    Vec::from_array([Some(42)])
}
fn main() { let _ = make4(); }
EOF
expect_reject "tovec_intlit_as_str" "$work/tovec_intlit_as_str.glorious" "E0201"

cat > "$work/assoc_custom_generic_mismatch.glorious" <<'EOF'
trait Foo { type Assoc; fn get(Self) -> Self::Assoc }
struct Wrap<T> { val: T }
impl<T> Foo for Wrap<T> { type Assoc = T; fn get(w: Wrap<T>) -> T { w.val } }
fn take<T, A: Foo<Assoc = T>>(a: A) -> T { Foo::get(a) }
fn bad() -> i64 { take(Wrap { val: "not_an_int" }) }
fn main() { let _ = bad(); }
EOF
expect_reject "assoc_custom_generic_mismatch" "$work/assoc_custom_generic_mismatch.glorious" "expected \`i64\`, found \`&str\`"

cat > "$work/assoc_custom_concrete_mismatch.glorious" <<'EOF'
trait Foo { type Assoc; fn get(Self) -> Self::Assoc }
struct S
impl Foo for S { type Assoc = i64; fn get(_: S) -> i64 { 7 } }
fn take<T, A: Foo<Assoc = T>>(a: A) -> T { Foo::get(a) }
fn bad() -> String { take(S) }
fn main() { let _ = bad(); }
EOF
expect_reject "assoc_custom_concrete_mismatch" "$work/assoc_custom_concrete_mismatch.glorious" "S"

cat > "$work/assoc_assumed_eq_mismatch.glorious" <<'EOF'
trait Foo { type Assoc; fn get(Self) -> Self::Assoc }
fn take<T, A: Foo<Assoc = T>>(a: A) -> T { Foo::get(a) }
fn bad<A: Foo<Assoc = i64>>(a: A) -> String { take(a) }
fn main() { () }
EOF
expect_reject "assoc_assumed_eq_mismatch" "$work/assoc_assumed_eq_mismatch.glorious" "expected \`String\`, found \`i64\`"

cat > "$work/assoc_assumed_unconstrained_mismatch.glorious" <<'EOF'
trait Foo { type Assoc; fn get(Self) -> Self::Assoc }
fn take<T, A: Foo<Assoc = T>>(a: A) -> T { Foo::get(a) }
fn bad<A: Foo>(a: A) -> String { take(a) }
fn main() { () }
EOF
expect_reject "assoc_assumed_unconstrained_mismatch" "$work/assoc_assumed_unconstrained_mismatch.glorious" "expected \`String\`, found \`A::Assoc\`"

cat > "$work/assoc_and_tovec_valid.glorious" <<'EOF'
trait Foo { type Assoc; fn get(Self) -> Self::Assoc }
struct Wrap<T> { val: T }
impl<T> Foo for Wrap<T> { type Assoc = T; fn get(w: Wrap<T>) -> T { w.val } }
fn take<T, A: Foo<Assoc = T>>(a: A) -> T { Foo::get(a) }
fn forward<A: Foo<Assoc = i64>>(a: A) -> i64 { take(a) }

fn make_ok() -> Result<Vec<Option<i64>>, String> {
    Ok(Vec::from_array([Some(10), None, Some(32)]))
}

fn main() {
    let sum = match(make_ok()) {
        Ok(v) =>
            let a = match(*v.get(0).unwrap()) { Some(x) => x, None => 0 };
            let b = match(*v.get(2).unwrap()) { Some(x) => x, None => 0 };
            a + b,
        Err(_) => -1
    };
    let w = forward(Wrap { val: 58i64 });
    say(to_string(&(sum + w)))
}
EOF
expect_run "assoc_and_tovec_valid" "$work/assoc_and_tovec_valid.glorious" "100"

echo "=== [2] std::value::Fail<E>, Report<D>, & catch_fail ==="

cat > "$work/fail_all_payloads.glorious" <<'EOF'
use std::value::{Fail, fail, catch_fail, Report, report};

fn boom_i64() -> i64 / {Fail<i64>} { fail(42) }
fn boom_u8() -> i64 / {Fail<u8>} { fail(7) }
fn boom_str() -> i64 / {Fail<&'static str>} { fail("negative") }
fn boom_string() -> i64 / {Fail<String>} { fail(String::from("heap-boom-1234567890")) }
fn boom_tup() -> i64 / {Fail<(i64, i64, i64)>} { fail((10, 20, 30)) }
fn ok_fn() -> i64 / {Fail<String>} { 99 }
fn emit_reports() -> i64 / {Report<&'static str>} { report("alpha"); report("beta"); 2 }

fn main() {
    let r1 = match(catch_fail({ boom_i64() })) { Err(n) => n, Ok(_) => -1 };
    let r2 = match(catch_fail({ boom_u8() })) { Err(b) => b as i64, Ok(_) => -1 };
    let r3 = match(catch_fail({ boom_str() })) {
        Err(s) => if(s.len() == 8 and { s == "negative" }) { 1 } else { 0 },
        Ok(_) => -1
    };
    let r4 = match(catch_fail({ boom_string() })) {
        Err(s) => if(s.len() == 20 and { s.as_str() == "heap-boom-1234567890" }) { 1 } else { 0 },
        Ok(_) => -1
    };
    let r5 = match(catch_fail({ boom_tup() })) { Err((a, b, c)) => a + b + c, Ok(_) => -1 };
    let r6 = match(catch_fail({ ok_fn() })) { Ok(v) => v, Err(_) => -1 };
    let mut rlen: usize = 0;
    let r7 = handle emit_reports() {
        x => x,
        report(msg, k) => rlen = rlen + msg.len(); k(())
    };
    say(str_cat((
        "r1=", to_string(&r1).as_str(),
        " r2=", to_string(&r2).as_str(),
        " r3=", to_string(&r3).as_str(),
        " r4=", to_string(&r4).as_str(),
        " r5=", to_string(&r5).as_str(),
        " r6=", to_string(&r6).as_str(),
        " r7=", to_string(&r7).as_str(),
        " rlen=", to_string(&rlen).as_str()
    )))
}
EOF
expect_run "fail_all_payloads" "$work/fail_all_payloads.glorious" "r1=42 r2=7 r3=1 r4=1 r5=60 r6=99 r7=2 rlen=9"

cat > "$work/fail_wrong_arg_str.glorious" <<'EOF'
use std::value::{Fail, fail};
fn boom() -> i64 / {Fail<i64>} { fail("oops") }
fn main() { () }
EOF
expect_reject "fail_wrong_arg_str" "$work/fail_wrong_arg_str.glorious" "std::value::Fail<&str>"

cat > "$work/fail_wrong_arg_int.glorious" <<'EOF'
use std::value::{Fail, fail};
fn boom() -> i64 / {Fail<&'static str>} { fail(42i64) }
fn main() { () }
EOF
expect_reject "fail_wrong_arg_int" "$work/fail_wrong_arg_int.glorious" "std::value::Fail<i64>"

cat > "$work/fail_unhandled.glorious" <<'EOF'
use std::value::{fail};
fn boom() -> i64 { fail(42) }
fn main() { () }
EOF
expect_reject "fail_unhandled" "$work/fail_unhandled.glorious" "E0202"

echo "=== [3] Deref::Target Type Inference ==="

cat > "$work/deref_guards_infer.glorious" <<'EOF'
use std::sync::{Mutex, RwLock, Arc};
use std::cell::{RefCell, Rc};

fn guard_mutex(m: &Mutex<i64>) -> i64 {
    let g = m.lock();
    let v = *g;
    v + 1
}

fn guard_rw_read(rw: &RwLock<i64>) -> i64 {
    let g = rw.read();
    let v = *g;
    v + 2
}

fn guard_rw_write(rw: &RwLock<i64>) -> i64 {
    let g = rw.write();
    let v = *g;
    v + 3
}

fn guard_ref(c: &RefCell<i64>) -> i64 {
    let g = c.borrow();
    let v = *g;
    v + 4
}

fn guard_refmut(c: &RefCell<i64>) -> i64 {
    let g = c.borrow_mut();
    let v = *g;
    v + 5
}

fn smart_arc_rc(a: Arc<i64>, r: Rc<i64>) -> i64 {
    let x = *a;
    let y = *r;
    x + y
}

fn generic_deref<G: Deref<Target = i64>>(g: G) -> i64 {
    let v = *g;
    v + 10
}

fn main() { () }
EOF
expect_accept "deref_guards_infer" "$work/deref_guards_infer.glorious"

cat > "$work/deref_mutex_mismatch.glorious" <<'EOF'
use std::sync::{Mutex};
fn bad(m: &Mutex<i64>) -> &str {
    let g = m.lock();
    let s: &str = *g;
    s
}
fn main() { () }
EOF
expect_reject "deref_mutex_mismatch" "$work/deref_mutex_mismatch.glorious" "expected \`&str\`, found \`i64\`"

cat > "$work/deref_refmut_mismatch.glorious" <<'EOF'
use std::cell::{RefCell};
fn bad(c: &RefCell<i64>) -> &str {
    let g = c.borrow_mut();
    let s: &str = *g;
    s
}
fn main() { () }
EOF
expect_reject "deref_refmut_mismatch" "$work/deref_refmut_mismatch.glorious" "expected \`&str\`, found \`i64\`"

echo "=== [4] Option<T> & Bool Diagnostic Display ==="

cat > "$work/diag_option.glorious" <<'EOF'
fn make() -> Result<Vec<Option<i64>>, String> {
    let mut v: Vec<Option<i64>> = Vec::new();
    v.push(Some("oops"));
    Ok(v)
}
fn main() { let _ = make(); }
EOF
expect_reject "diag_option_display" "$work/diag_option.glorious" "expected \`Option<i64>\`, found \`Option<&str>\`" "Result<i64, ()>"

cat > "$work/diag_bool.glorious" <<'EOF'
fn bad() -> Bool { 42i64 }
fn main() { let _ = bad(); }
EOF
expect_reject "diag_bool_display" "$work/diag_bool.glorious" "expected \`Bool\`, found \`i64\`" "Result<(), ()>"

cat > "$work/diag_real_result.glorious" <<'EOF'
fn bad() -> Result<i64, String> { 42i64 }
fn main() { let _ = bad(); }
EOF
expect_reject "diag_real_result_display" "$work/diag_real_result.glorious" "expected \`Result<i64, String>\`, found \`i64\`"

echo ""
echo "========================================="
echo "test-p0-tovec-fail.sh: $passed/$total passed, $failed failed"
echo "========================================="
[ "$failed" -eq 0 ]
