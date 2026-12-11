#!/usr/bin/env bash
# Comprehensive Round-2 soundness regression suite for `compiler/front/uses/**`.
# Verifies compile-time rejection of R2-P0-1, R2-P0-2, R2-P0-3, R2-P0-4, and R2-P1-1
# plus positive must-accept sanity checks.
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

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-r2-uses-XXXXXX")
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
# 1. R2-P0-1: Match-Guard Scrutinee Mutation -> Safe SIGSEGV & Heap-UAF
# =============================================================================
echo "=== [1] R2-P0-1: Match-guard scrutinee mutation ==="

cat > "$work/p0_1a_enum_type_confusion.glorious" <<'EOF'
enum E { Text(String), Fake(usize, usize, usize) }
fn main() -> i64 / Console {
    let mut e = E::Text(String::from("hello-heap-0123456789"));
    match(&e) {
        E::Text(s) if { e = E::Fake(0x41414141usize, 16usize, 16usize); true } => println(s.as_str()),
        _ => ()
    };
    0
}
EOF
expect_reject "R2-P0-1a enum guard scrutinee mutation (type_confusion_guard_enum)" "$work/p0_1a_enum_type_confusion.glorious"

cat > "$work/p0_1b_slice_vec_clear.glorious" <<'EOF'
use std::vec::Vec;
fn main() -> i64 / Console {
    let mut v: Vec<String> = Vec::new();
    v.push(String::from("guard-mutate-slice-heap-uaf-0123456789abcdef"));
    match(v.as_slice()) {
        [a, ..] if { v.clear(); true } => println(a.as_str()),
        _ => ()
    };
    0
}
EOF
expect_reject "R2-P0-1b slice guard v.clear() heap-UAF (W_C3_01)" "$work/p0_1b_slice_vec_clear.glorious"

cat > "$work/p0_1c_option_none.glorious" <<'EOF'
fn main() -> i64 / Console {
    let mut opt = Some(String::from("guard-option-none-uaf-0123456789"));
    match(&opt) {
        Some(s) if { opt = None; true } => println(s.as_str()),
        _ => ()
    };
    0
}
EOF
expect_reject "R2-P0-1c Option guard opt=None heap-UAF (W_C3_02)" "$work/p0_1c_option_none.glorious"

cat > "$work/p0_1d_box_replace.glorious" <<'EOF'
use std::boxed::Box;
fn main() -> i64 / Console {
    let mut b = Box::new(String::from("guard-box-replace-uaf-0123456789"));
    match(Box::as_ref(&b)) {
        s if { let _ = replace(&mut b, Box::new(String::from("new"))); true } => println(s.as_str()),
        _ => ()
    };
    0
}
EOF
expect_reject "R2-P0-1d Box guard replace UAF (C3_10)" "$work/p0_1d_box_replace.glorious"

cat > "$work/p0_1e_struct_variant.glorious" <<'EOF'
enum V { S { a: String }, Other }
fn main() -> i64 / Console {
    let mut v = V::S { a: String::from("struct-variant-guard-uaf-0123456789") };
    match(&v) {
        V::S { a } if { v = V::Other; true } => println(a.as_str()),
        _ => ()
    };
    0
}
EOF
expect_reject "R2-P0-1e struct-variant guard mutation UAF (W_C3_40)" "$work/p0_1e_struct_variant.glorious"

cat > "$work/p0_1f_closure_captured_scrutinee.glorious" <<'EOF'
enum E { Text(String), Fake(usize, usize, usize) }
fn main() -> i64 / Console {
    let mut e = E::Text(String::from("hello-heap-0123456789"));
    let f = { => e = E::Fake(0x41414141usize, 16usize, 16usize) };
    match(&e) {
        E::Text(s) if { f(); true } => println(s.as_str()),
        _ => ()
    };
    0
}
EOF
expect_reject "R2-P0-1f guard mutates closure-captured scrutinee (C3_41)" "$work/p0_1f_closure_captured_scrutinee.glorious"

cat > "$work/p0_1g_nested_when_in_guard.glorious" <<'EOF'
enum E { Text(String), Fake(usize, usize, usize) }
fn main() -> i64 / Console {
    let mut e = E::Text(String::from("hello-heap-0123456789"));
    match(&e) {
        E::Text(s) if { if(true) { e = E::Fake(0x41414141usize, 16usize, 16usize) }; true } => println(s.as_str()),
        _ => ()
    };
    0
}
EOF
expect_reject "R2-P0-1g nested when() inside guard mutating scrutinee" "$work/p0_1g_nested_when_in_guard.glorious"

cat > "$work/p0_1h_nested_match_in_guard.glorious" <<'EOF'
enum E { Text(String), Fake(usize, usize, usize) }
fn main() -> i64 / Console {
    let mut e = E::Text(String::from("hello-heap-0123456789"));
    match(&e) {
        E::Text(s) if match(1i64) { _ => { e = E::Fake(0x41414141usize, 16usize, 16usize); true } } => println(s.as_str()),
        _ => ()
    };
    0
}
EOF
expect_reject "R2-P0-1h nested match() inside guard mutating scrutinee" "$work/p0_1h_nested_match_in_guard.glorious"

cat > "$work/p0_1i_guard_false_fallthrough_mut.glorious" <<'EOF'
enum E { Text(String), Fake(usize, usize, usize) }
fn main() -> i64 / Console {
    let mut e = E::Text(String::from("hello-heap-0123456789"));
    match(&e) {
        E::Text(_) if { e = E::Fake(0x41414141usize, 16usize, 16usize); false } => (),
        E::Text(s) => println(s.as_str()),
        _ => ()
    };
    0
}
EOF
expect_reject "R2-P0-1i guard returns false after mutating scrutinee before arm 2" "$work/p0_1i_guard_false_fallthrough_mut.glorious"

cat > "$work/p0_1j_mut_param_slice_guard.glorious" <<'EOF'
use std::vec::Vec;
fn bad(v: &mut Vec<String>) / Console {
    match(v.as_slice()) {
        [a, ..] if { v.clear(); true } => println(a.as_str()),
        _ => ()
    }
}
fn main() -> i64 / Console {
    let mut v: Vec<String> = Vec::new();
    v.push(String::from("abc"));
    bad(&mut v); 0
}
EOF
expect_reject "R2-P0-1j &mut Vec param cleared in slice match guard" "$work/p0_1j_mut_param_slice_guard.glorious"

# =============================================================================
# 2. R2-P0-2: Match-Guard Moves Outer Var / Resumption k / Linear Ticket
# =============================================================================
echo "=== [2] R2-P0-2: Match-guard move outer var & fallthrough ==="

cat > "$work/p0_2a_guard_double_resume_k.glorious" <<'EOF'
effect Fork { fork() -> i64 }
fn work() -> i64 / Fork + Console {
    let s = String::from("heap-string-guard-double-resume-k-uaf-0123456789abcdef");
    let x = fork();
    println(s.as_str());
    x
}
fn main() -> i64 / Console {
    let v = handle work() {
        fork(k) => match(1i64) {
            1 if { let _ = k(1); false } => 0,
            _ => k(2)
        }
    };
    println(v); 0
}
EOF
expect_reject "R2-P0-2a guard double-resumes k via fallthrough (guard_double_resume_k_uaf)" "$work/p0_2a_guard_double_resume_k.glorious"

cat > "$work/p0_2b_guard_move_outer_string.glorious" <<'EOF'
fn eat(s: String) -> Bool { s.len() > 1000 }
fn main() -> i64 / Console {
    let outer = String::from("guard-move-outer-double-free-0123456789abcdef");
    match(1i64) {
        1 if eat(outer) => println("arm1"),
        _ => println(outer.as_str())
    };
    0
}
EOF
expect_reject "R2-P0-2b guard moves outer String, arm 2 borrows it (W_C3_06)" "$work/p0_2b_guard_move_outer_string.glorious"

cat > "$work/p0_2c_guard_double_consume_ticket.glorious" <<'EOF'
struct Ticket { v: i64 }
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 { let Ticket { v } = t; v }
fn main() -> i64 / Console {
    let t = Ticket { v: 777 };
    let r = match(1i64) {
        1 if { let _ = redeem(t); false } => 0,
        _ => redeem(t)
    };
    println(r); 0
}
EOF
expect_reject "R2-P0-2c guard double-consumes linear Ticket (guard_double_consume_ticket)" "$work/p0_2c_guard_double_consume_ticket.glorious"

cat > "$work/p0_2d_guard_partial_linear_leak.glorious" <<'EOF'
struct Ticket { v: i64 }
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 { let Ticket { v } = t; v }
fn bad(x: i64, t: Ticket) -> i64 {
    match(x) {
        1 if { let _ = redeem(t); false } => 0,
        _ => 0
    }
}
fn main() -> i64 { bad(2, Ticket { v: 1 }) }
EOF
expect_reject "R2-P0-2d fallible guard moves linear Ticket leaving non-matching path unconsumed" "$work/p0_2d_guard_partial_linear_leak.glorious"

cat > "$work/p0_2e_guard_move_then_same_arm.glorious" <<'EOF'
fn eat(s: String) -> Bool { s.len() > 0 }
fn main() -> i64 / Console {
    let outer = String::from("hello");
    match(1i64) {
        1 if eat(outer) => println(outer.as_str()),
        _ => ()
    };
    0
}
EOF
expect_reject "R2-P0-2e guard moves outer String then arm 1 body uses it" "$work/p0_2e_guard_move_then_same_arm.glorious"

cat > "$work/p0_2f_guard_move_then_after_match.glorious" <<'EOF'
fn eat(s: String) -> Bool { s.len() > 0 }
fn main() -> i64 / Console {
    let outer = String::from("hello");
    let _ = match(1i64) {
        1 if eat(outer) => 1,
        _ => 2
    };
    println(outer.as_str()); 0
}
EOF
expect_reject "R2-P0-2f guard moves outer String then code after match uses it" "$work/p0_2f_guard_move_then_after_match.glorious"

cat > "$work/p0_2g_two_guards_move_outer.glorious" <<'EOF'
fn eat(s: String) -> Bool { s.len() > 100 }
fn main() -> i64 {
    let outer = String::from("hello");
    match(1i64) {
        1 if eat(outer) => 1,
        1 if eat(outer) => 2,
        _ => 3
    }
}
EOF
expect_reject "R2-P0-2g two consecutive guards both move outer String" "$work/p0_2g_two_guards_move_outer.glorious"

# =============================================================================
# 3. R2-P0-3: `@` Subpattern on `&mut` Aliasing
# =============================================================================
echo "=== [3] R2-P0-3: whole @ subpat on &mut aliasing ==="

cat > "$work/p0_3a_at_mut_enum.glorious" <<'EOF'
enum E { Text(String), Fake(usize, usize, usize) }
fn main() -> i64 / Console {
    let mut e = E::Text(String::from("hello-heap-0123456789"));
    match(&mut e) {
        whole @ E::Text(s) => *whole = E::Fake(0x41414141usize, 16usize, 16usize); println(s.as_str()),
        _ => ()
    };
    0
}
EOF
expect_reject "R2-P0-3a whole @ E::Text(s) on &mut E (type_confusion_at_mut_enum)" "$work/p0_3a_at_mut_enum.glorious"

cat > "$work/p0_3b_at_mut_slice.glorious" <<'EOF'
use std::vec::Vec;
fn main() -> i64 / Console {
    let mut v: Vec<String> = Vec::new();
    v.push(String::from("slice-mut-at-aliasing-uaf-0123456789abcdef"));
    match(v.as_mut_slice()) {
        whole @ [first, ..] =>
            let sref: &str = first.as_str();
            whole[0].clear();
            for(0..20) { _ => whole[0].push_str("ZZZZZZZZZZ") };
            println(sref),
        _ => ()
    };
    0
}
EOF
expect_reject "R2-P0-3b whole @ [first, ..] on &mut [String] (W_C3_23)" "$work/p0_3b_at_mut_slice.glorious"

cat > "$work/p0_3c_at_mut_option_string.glorious" <<'EOF'
fn main() -> i64 / Console {
    let mut opt = Some(String::from("option-mut-at-aliasing-uaf"));
    match(&mut opt) {
        whole @ Some(s) => *whole = None; println(s.as_str()),
        _ => ()
    };
    0
}
EOF
expect_reject "R2-P0-3c whole @ Some(s) on &mut Option<String> (W_C3_22)" "$work/p0_3c_at_mut_option_string.glorious"

cat > "$work/p0_3d_at_mut_option_i64.glorious" <<'EOF'
fn main() -> i64 {
    let mut opt = Some(10i64);
    match(&mut opt) {
        whole @ Some(n) => *whole = None; *n = 20; 1,
        _ => 0
    }
}
EOF
expect_reject "R2-P0-3d whole @ Some(n) on &mut Option<i64>" "$work/p0_3d_at_mut_option_i64.glorious"

cat > "$work/p0_3e_at_tuple_mut_ref.glorious" <<'EOF'
enum E { Text(String), Fake(usize, usize, usize) }
fn main() -> i64 / Console {
    let mut e = E::Text(String::from("hello"));
    match((&mut e, 1i64)) {
        whole @ (E::Text(s), _) => *(whole.0) = E::Fake(0x41414141usize, 16usize, 16usize); println(s.as_str()),
        _ => ()
    };
    0
}
EOF
expect_reject "R2-P0-3e whole @ (E::Text(s), _) on (&mut E, i64)" "$work/p0_3e_at_tuple_mut_ref.glorious"

cat > "$work/p0_3f_is_at_mut.glorious" <<'EOF'
enum E { Text(String), Fake(usize, usize, usize) }
fn main() -> i64 / Console {
    let mut e = E::Text(String::from("hello"));
    if(&mut e is whole @ E::Text(s)) {
        *whole = E::Fake(0x41414141usize, 16usize, 16usize);
        println(s.as_str())
    };
    0
}
EOF
expect_reject "R2-P0-3f is-pattern whole @ E::Text(s) on &mut E" "$work/p0_3f_is_at_mut.glorious"

cat > "$work/p0_3g_by_val_at_noncopy.glorious" <<'EOF'
fn main() -> i64 / Console {
    let opt = Some(String::from("double-free"));
    match(opt) {
        whole @ Some(s) => println(s.as_str()); let _ = whole; 0,
        None => 0
    }
}
EOF
expect_reject "R2-P0-3g by-value whole @ Some(s) on Option<String>" "$work/p0_3g_by_val_at_noncopy.glorious"

cat > "$work/p0_3h_by_val_at_linear.glorious" <<'EOF'
struct Ticket { v: i64 }
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 { let Ticket { v } = t; v }
fn main() -> i64 {
    let opt = Some(Ticket { v: 1 });
    match(opt) {
        whole @ Some(t) => let _ = redeem(t); match(whole) { Some(t2) => redeem(t2), None => 0 },
        None => 0
    }
}
EOF
expect_reject "R2-P0-3h by-value whole @ Some(t) on Option<Ticket>" "$work/p0_3h_by_val_at_linear.glorious"

# =============================================================================
# 4. R2-P0-4: Interior-Mutability Closure & Label Escape
# =============================================================================
echo "=== [4] R2-P0-4: Interior-mutability closure & label escape ==="

cat > "$work/p0_4a_cell_label_escape.glorious" <<'EOF'
use std::cell::Cell;
fn stash(c: &Cell<fn() -> i64>) -> i64 {
    Cell::set(c, { => @stash(99) });
    0
}
fn main() -> i64 / Console {
    let c: Cell<fn() -> i64> = Cell::new(fn() -> i64 { 0 });
    let _ = stash(&c);
    println((Cell::get(&c))());
    0
}
EOF
expect_reject "R2-P0-4a label escape via &Cell<fn()> (C2_15)" "$work/p0_4a_cell_label_escape.glorious"

cat > "$work/p0_4b_cell_clo_ref_escape.glorious" <<'EOF'
use std::cell::Cell;
use std::vec::Vec;
fn stash(c: &Cell<fn() -> i64>) {
    let mut v: Vec<i64> = Vec::new();
    v.push(1337);
    let r = Vec::index(&v, 0);
    Cell::set(c, { => *r })
}
fn main() -> i64 / Console {
    let c: Cell<fn() -> i64> = Cell::new(fn() -> i64 { 0 });
    stash(&c);
    println((Cell::get(&c))());
    0
}
EOF
expect_reject "R2-P0-4b borrowing closure escape via &Cell<fn()> (cell_clo_ref_escape_uaf)" "$work/p0_4b_cell_clo_ref_escape.glorious"

cat > "$work/p0_4c_refcell_clo_ref_escape.glorious" <<'EOF'
use std::cell::RefCell;
use std::vec::Vec;
fn stash(c: &RefCell<fn() -> i64>) {
    let mut v: Vec<i64> = Vec::new();
    v.push(1337);
    let r = Vec::index(&v, 0);
    let _ = RefCell::replace(c, { => *r })
}
fn main() -> i64 / Console {
    let c: RefCell<fn() -> i64> = RefCell::new(fn() -> i64 { 0 });
    stash(&c);
    let r = RefCell::with_borrow(&c, { f => (*f)() });
    println(r); 0
}
EOF
expect_reject "R2-P0-4c borrowing closure escape via &RefCell<fn()> (refcell_clo_ref_escape_uaf)" "$work/p0_4c_refcell_clo_ref_escape.glorious"

cat > "$work/p0_4d_oncelock_clo_ref_escape.glorious" <<'EOF'
use std::sync::OnceLock;
use std::vec::Vec;
fn stash(c: &OnceLock<fn() -> i64>) {
    let mut v: Vec<i64> = Vec::new();
    v.push(1337);
    let r = Vec::index(&v, 0);
    let _ = OnceLock::set(c, { => *r })
}
fn main() -> i64 / Console {
    let c: OnceLock<fn() -> i64> = OnceLock::new();
    stash(&c);
    match(OnceLock::get(&c)) { Some(f) => println((*f)()), None => () };
    0
}
EOF
expect_reject "R2-P0-4d borrowing closure escape via &OnceLock<fn()> (oncelock_clo_ref_escape_uaf)" "$work/p0_4d_oncelock_clo_ref_escape.glorious"

cat > "$work/p0_4e_scoped_label_cell.glorious" <<'EOF'
use std::cell::Cell;
fn main() -> i64 / Console {
    let c: Cell<fn() -> i64> = Cell::new(fn() -> i64 { 0 });
    let _ = @blk {
        Cell::set(&c, { => @blk(99) });
        0
    };
    println((Cell::get(&c))());
    0
}
EOF
expect_reject "R2-P0-4e scoped @blk label escape via local &Cell<fn()>" "$work/p0_4e_scoped_label_cell.glorious"

cat > "$work/p0_4f_local_block_cell_escape.glorious" <<'EOF'
use std::cell::Cell;
use std::vec::Vec;
fn main() -> i64 / Console {
    let c: Cell<fn() -> i64> = Cell::new(fn() -> i64 { 0 });
    {
        let mut v: Vec<i64> = Vec::new();
        v.push(1337);
        let r = Vec::index(&v, 0);
        Cell::set(&c, { => *r })
    };
    println((Cell::get(&c))());
    0
}
EOF
expect_reject "R2-P0-4f local block borrow escape via Cell::set(&c, ...)" "$work/p0_4f_local_block_cell_escape.glorious"

cat > "$work/p0_4g_indirect_ref_cell_escape.glorious" <<'EOF'
use std::cell::Cell;
use std::vec::Vec;
fn main() -> i64 / Console {
    let c: Cell<fn() -> i64> = Cell::new(fn() -> i64 { 0 });
    {
        let rc = &c;
        let mut v: Vec<i64> = Vec::new();
        v.push(1337);
        let r = Vec::index(&v, 0);
        Cell::set(rc, { => *r })
    };
    println((Cell::get(&c))());
    0
}
EOF
expect_reject "R2-P0-4g indirect local ref &Cell escape in inner block" "$work/p0_4g_indirect_ref_cell_escape.glorious"

cat > "$work/p0_4h_struct_field_cell_escape.glorious" <<'EOF'
use std::cell::Cell;
use std::vec::Vec;
struct Holder { c: Cell<fn() -> i64> }
fn stash(h: &Holder) {
    let mut v: Vec<i64> = Vec::new();
    v.push(1337);
    let r = Vec::index(&v, 0);
    Cell::set(&h.c, { => *r })
}
fn main() -> i64 / Console {
    let h = Holder { c: Cell::new(fn() -> i64 { 0 }) };
    stash(&h);
    println((Cell::get(&h.c))());
    0
}
EOF
expect_reject "R2-P0-4h struct transitively containing Cell escape via &h.c" "$work/p0_4h_struct_field_cell_escape.glorious"

cat > "$work/p0_4i_struct_method_cell_escape.glorious" <<'EOF'
use std::cell::Cell;
use std::vec::Vec;
struct Holder { c: Cell<fn() -> i64> }
impl Holder {
    fn put(self: &Holder, f: fn() -> i64) { Cell::set(&self.c, f) }
}
fn stash(h: &Holder) {
    let mut v: Vec<i64> = Vec::new();
    v.push(1337);
    let r = Vec::index(&v, 0);
    h.put({ => *r })
}
fn main() -> i64 / Console {
    let h = Holder { c: Cell::new(fn() -> i64 { 0 }) };
    stash(&h);
    println((Cell::get(&h.c))());
    0
}
EOF
expect_reject "R2-P0-4i struct transitively containing Cell escape via h.put()" "$work/p0_4i_struct_method_cell_escape.glorious"

cat > "$work/p0_4j_refcell_with_borrow_mut_escape.glorious" <<'EOF'
use std::cell::RefCell;
use std::vec::Vec;
fn stash(c: &RefCell<fn() -> i64>) {
    let mut v: Vec<i64> = Vec::new();
    v.push(1337);
    let r = Vec::index(&v, 0);
    RefCell::with_borrow_mut(c, { slot => *slot = { => *r } })
}
fn main() -> i64 / Console {
    let c: RefCell<fn() -> i64> = RefCell::new(fn() -> i64 { 0 });
    stash(&c);
    println(RefCell::with_borrow(&c, { f => (*f)() }));
    0
}
EOF
expect_reject "R2-P0-4j RefCell::with_borrow_mut closure escape" "$work/p0_4j_refcell_with_borrow_mut_escape.glorious"

cat > "$work/p0_4k_sync_mutex_with_lock_escape.glorious" <<'EOF'
use std::sync::Mutex;
use std::vec::Vec;
fn stash(m: &Mutex<fn() -> i64>) {
    let mut v: Vec<i64> = Vec::new();
    v.push(1337);
    let r = Vec::index(&v, 0);
    m.with_lock({ slot => *slot = { => *r } })
}
fn main() -> i64 / Console {
    let m: Mutex<fn() -> i64> = Mutex::new(fn() -> i64 { 0 });
    stash(&m);
    println(m.with_lock({ slot => (*slot)() }));
    0
}
EOF
expect_reject "R2-P0-4k std::sync::Mutex::with_lock closure escape" "$work/p0_4k_sync_mutex_with_lock_escape.glorious"

cat > "$work/p0_4l_sync_mutex_guard_escape.glorious" <<'EOF'
use std::sync::Mutex;
use std::vec::Vec;
fn stash(m: &Mutex<fn() -> i64>) {
    let mut v: Vec<i64> = Vec::new();
    v.push(1337);
    let r = Vec::index(&v, 0);
    let mut g = m.lock();
    *g.get_mut() = { => *r };
    g.unlock()
}
fn main() -> i64 / Console {
    let m: Mutex<fn() -> i64> = Mutex::new(fn() -> i64 { 0 });
    stash(&m);
    println(m.with_lock({ slot => (*slot)() }));
    0
}
EOF
expect_reject "R2-P0-4l std::sync::Mutex::lock guard *g.get_mut() closure escape" "$work/p0_4l_sync_mutex_guard_escape.glorious"

cat > "$work/p0_4m_thread_mutex_lock_escape.glorious" <<'EOF'
use std::thread::{Mutex, lock};
use std::vec::Vec;
fn stash(m: &Mutex<fn() -> i64>) {
    let mut v: Vec<i64> = Vec::new();
    v.push(1337);
    let r = Vec::index(&v, 0);
    lock(m, { slot => *slot = { => *r } })
}
fn main() -> i64 / Console {
    let m: Mutex<fn() -> i64> = Mutex::new(fn() -> i64 { 0 });
    stash(&m);
    println(lock(&m, { slot => (*slot)() }));
    0
}
EOF
expect_reject "R2-P0-4m std::thread::lock closure escape" "$work/p0_4m_thread_mutex_lock_escape.glorious"

cat > "$work/p0_4n_cell_param_ref_capture_escape.glorious" <<'EOF'
use std::cell::Cell;
fn bad(c: &Cell<fn() -> i64>, s: &String) {
    Cell::set(c, { => s.len() as i64 })
}
fn main() -> i64 / Console {
    let c: Cell<fn() -> i64> = Cell::new(fn() -> i64 { 0 });
    {
        let s = String::from("hello-heap-0123456789");
        bad(&c, &s)
    };
    println((Cell::get(&c))());
    0
}
EOF
expect_reject "R2-P0-4n Cell::set closure capturing &String param" "$work/p0_4n_cell_param_ref_capture_escape.glorious"

cat > "$work/p0_4o_cell_local_str_ref_escape.glorious" <<'EOF'
use std::cell::Cell;
fn main() -> i64 / Console {
    let c: Cell<&str> = Cell::new("ok");
    {
        let s = String::from("local-heap-string-0123456789");
        Cell::set(&c, s.as_str())
    };
    println(Cell::get(&c));
    0
}
EOF
expect_reject "R2-P0-4o local &str escape via Cell::set(&c, s.as_str())" "$work/p0_4o_cell_local_str_ref_escape.glorious"

# =============================================================================
# 5. R2-P1-1: Label Jump Inside Match Guard Leaks Linear MutexGuard / Ticket
# =============================================================================
echo "=== [5] R2-P1-1: Label jump inside match guard leaks linear values ==="

cat > "$work/p1_1a_guard_label_jump_mutex.glorious" <<'EOF'
use std::sync::Mutex;
fn main() -> i64 / Console {
    let m = Mutex::new(1i64);
    let _ = @out {
        let g = m.lock();
        let _ = match(1i64) { _ if { @out(99); true } => 1, _ => 0 };
        g.unlock(); 0
    };
    let locked = match(m.try_lock()) { Some(g) => { g.unlock(); 0 }, None => 999 };
    println(locked); 0
}
EOF
expect_reject "R2-P1-1a @out in match guard leaks linear MutexGuard (W_C2_10)" "$work/p1_1a_guard_label_jump_mutex.glorious"

cat > "$work/p1_1b_guard_label_jump_ticket.glorious" <<'EOF'
struct Ticket { v: i64 }
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 { let Ticket { v } = t; v }
fn main() -> i64 {
    @out {
        let t = Ticket { v: 1 };
        let _ = match(1i64) { _ if { @out(99); true } => 1, _ => 0 };
        redeem(t)
    }
}
EOF
expect_reject "R2-P1-1b @out in match guard leaks linear Ticket (C2_10)" "$work/p1_1b_guard_label_jump_ticket.glorious"

cat > "$work/p1_1c_guard_cond_label_jump_ticket.glorious" <<'EOF'
struct Ticket { v: i64 }
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 { let Ticket { v } = t; v }
fn bad(flag: Bool) -> i64 {
    @out {
        let t = Ticket { v: 1 };
        let _ = match(1i64) { _ if { if(flag) { @out(99) }; true } => 1, _ => 0 };
        redeem(t)
    }
}
fn main() -> i64 { bad(true) }
EOF
expect_reject "R2-P1-1c conditional @out in match guard leaks linear Ticket" "$work/p1_1c_guard_cond_label_jump_ticket.glorious"

# =============================================================================
# 6. Positive Must-Accept Sanity Checks
# =============================================================================
echo "=== [6] Positive sanity checks (must accept) ==="

cat > "$work/ok_1_shared_ref_at_guard.glorious" <<'EOF'
fn check_opt(o: &Option<String>) -> usize {
    match(o) {
        whole @ Some(s) if s.len() > 2 => match(whole) { Some(s2) => s.len() + s2.len(), None => 0 },
        _ => 0
    }
}
fn main() -> i64 {
    let o = Some(String::from("hello"));
    check_opt(&o) as i64
}
EOF
expect_accept "OK-1 whole @ Some(s) if s.len() > 2 on &Option<String>" "$work/ok_1_shared_ref_at_guard.glorious"

cat > "$work/ok_2_copy_scalar_at.glorious" <<'EOF'
fn classify(x: i64) -> i64 {
    match(x) {
        a @ 1..=5 => a * 10,
        v @ (10 | 20 | 30) => v + 1,
        _ => 0
    }
}
fn main() -> i64 { classify(3) + classify(20) }
EOF
expect_accept "OK-2 Copy scalar @ patterns (a @ 1..=5, v @ (10 | 20 | 30))" "$work/ok_2_copy_scalar_at.glorious"

cat > "$work/ok_3_readonly_guards_drop_or_slice.glorious" <<'EOF'
use std::vec::Vec;
enum Msg { A(String), B(String), C }
fn check_msg(m: &Msg) -> usize {
    match(m) {
        Msg::A(s) | Msg::B(s) if s.len() > 3 => s.len(),
        _ => 0
    }
}
fn check_slice(v: &Vec<String>) -> usize {
    match(v.as_slice()) {
        [a, ..] if a.len() > 2 => a.len(),
        _ => 0
    }
}
fn main() -> i64 {
    let m = Msg::A(String::from("hello"));
    let mut v: Vec<String> = Vec::new();
    v.push(String::from("world"));
    (check_msg(&m) + check_slice(&v)) as i64
}
EOF
expect_accept "OK-3 read-only guards on Drop or-patterns & slice patterns" "$work/ok_3_readonly_guards_drop_or_slice.glorious"

cat > "$work/ok_4_guard_mut_unrelated_local.glorious" <<'EOF'
enum E { Text(String), Empty }
fn main() -> i64 / Console {
    let e = E::Text(String::from("hello"));
    let mut count = 0i64;
    match(&e) {
        E::Text(s) if { count = count + 1; s.len() > 2 } => println(s.as_str()),
        _ => ()
    };
    count
}
EOF
expect_accept "OK-4 mutating unrelated local inside match(&e) guard" "$work/ok_4_guard_mut_unrelated_local.glorious"

cat > "$work/ok_5_mut_at_wild_and_rest.glorious" <<'EOF'
fn bump_opt(o: &mut Option<String>) {
    match(o) {
        whole @ Some(_) => *whole = None,
        None => ()
    }
}
fn bump_slice(xs: &mut [i64]) -> i64 {
    match(xs) {
        [head, tl @ ..] => *head = *head + 1; tl.len() as i64,
        [] => 0
    }
}
fn main() -> i64 {
    let mut o = Some(String::from("x"));
    bump_opt(&mut o);
    let mut a = [1, 2, 3];
    bump_slice(a.as_mut_slice())
}
EOF
expect_accept "OK-5 whole @ Some(_) on &mut and [head, tl @ ..] on &mut [i64]" "$work/ok_5_mut_at_wild_and_rest.glorious"

cat > "$work/ok_6_interior_mut_static_fn.glorious" <<'EOF'
use std::cell::{Cell, RefCell};
use std::sync::OnceLock;
fn set_all(c: &Cell<fn() -> i64>, r: &RefCell<fn() -> i64>, o: &OnceLock<fn() -> i64>) {
    Cell::set(c, fn() -> i64 { 42 });
    let _ = RefCell::replace(r, fn() -> i64 { 43 });
    let _ = OnceLock::set(o, fn() -> i64 { 44 });
    ()
}
fn main() -> i64 {
    let c: Cell<fn() -> i64> = Cell::new(fn() -> i64 { 0 });
    let r: RefCell<fn() -> i64> = RefCell::new(fn() -> i64 { 0 });
    let o: OnceLock<fn() -> i64> = OnceLock::new();
    set_all(&c, &r, &o);
    (Cell::get(&c))()
}
EOF
expect_accept "OK-6 Cell::set / RefCell::replace / OnceLock::set with static fn()" "$work/ok_6_interior_mut_static_fn.glorious"

cat > "$work/ok_7_refcell_with_borrow_local.glorious" <<'EOF'
use std::cell::RefCell;
fn read_with_local(c: &RefCell<fn() -> i64>) -> i64 / Console {
    let s = String::from("ok-local");
    RefCell::with_borrow(c, { f => println(s.as_str()); (*f)() })
}
fn main() -> i64 / Console {
    let c: RefCell<fn() -> i64> = RefCell::new(fn() -> i64 { 7 });
    read_with_local(&c)
}
EOF
expect_accept "OK-7 RefCell::with_borrow callback reading local String" "$work/ok_7_refcell_with_borrow_local.glorious"

cat > "$work/ok_8_refcell_with_borrow_mut_read_local.glorious" <<'EOF'
use std::cell::RefCell;
fn read_in_mut_cb(c: &RefCell<fn() -> i64>) -> i64 / Console {
    let s = String::from("ok-local");
    RefCell::with_borrow_mut(c, { slot => println(s.as_str()); (*slot)() })
}
fn main() -> i64 / Console {
    let c: RefCell<fn() -> i64> = RefCell::new(fn() -> i64 { 7 });
    read_in_mut_cb(&c)
}
EOF
expect_accept "OK-8 RefCell::with_borrow_mut reading local without storing into *slot" "$work/ok_8_refcell_with_borrow_mut_read_local.glorious"

cat > "$work/ok_9_mutex_guard_static_write.glorious" <<'EOF'
use std::sync::Mutex;
fn put_static(m: &Mutex<fn() -> i64>) {
    let mut g = m.lock();
    *g.get_mut() = fn() -> i64 { 42 };
    g.unlock()
}
fn main() -> i64 {
    let m: Mutex<fn() -> i64> = Mutex::new(fn() -> i64 { 0 });
    put_static(&m);
    m.with_lock({ slot => (*slot)() })
}
EOF
expect_accept "OK-9 Mutex::lock guard writing static fn() and unlocking" "$work/ok_9_mutex_guard_static_write.glorious"

cat > "$work/ok_10_guard_label_jump_after_consume.glorious" <<'EOF'
struct Ticket { v: i64 }
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 { let Ticket { v } = t; v }
fn main() -> i64 {
    @out {
        let t = Ticket { v: 1 };
        let _ = match(1i64) { _ if { let x = redeem(t); @out(x); true } => 1, _ => 0 };
        0
    }
}
EOF
expect_accept "OK-10 @out in match guard AFTER consuming linear Ticket" "$work/ok_10_guard_label_jump_after_consume.glorious"

echo ""
echo "========================================="
echo "test-r2-uses.sh: $passed/$total passed, $failed failed"
echo "========================================="
[ "$failed" -eq 0 ]
