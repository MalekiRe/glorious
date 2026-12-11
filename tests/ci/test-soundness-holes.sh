#!/bin/sh
# Regression suite for P0 front-end soundness holes, trait-solver hang,
# and key errcases regressions.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"
export SKIP_GPU=1

if [ ! -x "$G" ]; then
    echo "no compiler at $G: set GLORIOUS or build stage2 first" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/glorious-soundness-XXXXXX")
trap 'rm -rf "$work"' EXIT

pass=0
fail=0

expect_reject() {
    name=$1
    file=$2
    tlimit=${3:-5}
    set +e
    out=$(timeout "${tlimit}s" "$G" check --library "$lib" "$file" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [should reject]: $name (accepted with RC=0)"
        fail=$((fail + 1))
    elif [ "$rc" -eq 124 ]; then
        echo "FAIL [timeout >${tlimit}s]: $name"
        fail=$((fail + 1))
    else
        echo "PASS [rejected rc=$rc]: $name"
        pass=$((pass + 1))
    fi
}

expect_run() {
    name=$1
    file=$2
    want=$3
    bin="$work/bin_$name"
    set +e
    comp=$(timeout 30s "$G" native --library "$lib" "$file" -o "$bin" 2>&1)
    crc=$?
    set -e
    if [ "$crc" -ne 0 ]; then
        echo "FAIL [compile rc=$crc]: $name"
        printf '%s\n' "$comp" | head -n 20
        fail=$((fail + 1))
        return 0
    fi
    set +e
    got=$(timeout 30s "$bin" 2>&1)
    rrc=$?
    set -e
    if [ "$rrc" -ne 0 ] || [ "$got" != "$want" ]; then
        echo "FAIL [run rc=$rrc]: $name"
        echo "  want: $want"
        echo "  got:  $got"
        fail=$((fail + 1))
    else
        echo "PASS [compiled & ran]: $name"
        pass=$((pass + 1))
    fi
}

# --- P0 #1a: Safe heap UAF via Vec::index borrow-return ---
cat > "$work/uaf_vec_index.glorious" <<'EOF'
use std::vec::{Vec};
fn main() -> i64 / {Console} {
    let mut v: Vec<i64> = Vec::new();
    v.push(41);
    let r = Vec::index(&v, 0);
    for(0..100000) { i => v.push(7) };
    print(*r);
    0
}
EOF
expect_reject "P0#1a borrow-return UAF (Vec::index)" "$work/uaf_vec_index.glorious"

# --- P0 #1b: Safe heap UAF via &v[0] desugaring ---
cat > "$work/uaf_index_op.glorious" <<'EOF'
use std::vec::{Vec};
fn main() -> i64 / {Console} {
    let mut v: Vec<i64> = Vec::new();
    v.push(41);
    let r = &v[0];
    v.push(7);
    v.clear();
    print(*r);
    0
}
EOF
expect_reject "P0#1b borrow-return UAF (&v[0])" "$work/uaf_index_op.glorious"

# --- P0 #2a: Linear-consuming closure direct double-call ---
cat > "$work/linear_clo_double.glorious" <<'EOF'
struct Ticket { id: i64 }
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 / {Console} { let Ticket { id } = t; print(id); id }
fn main() -> i64 / {Console} {
    let ticket = Ticket { id: 7 };
    let f = { => redeem(ticket) };
    let a = f();
    let b = f();
    a + b
}
EOF
expect_reject "P0#2a linear closure double-call f(); f()" "$work/linear_clo_double.glorious"

# --- P0 #2b: Spec §8.3 two stored closures capturing same linear value ---
cat > "$work/linear_two_clo.glorious" <<'EOF'
struct Ticket { id: i64 }
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 / {Console} { let Ticket { id } = t; print(id); id }
fn main() -> i64 / {Console} {
    let ticket = Ticket { id: 7 };
    let f = { => redeem(ticket) };
    let g = { => redeem(ticket) };
    f()
}
EOF
expect_reject "P0#2b two stored closures capturing linear ticket" "$work/linear_two_clo.glorious"

# --- P0 #2c: Two stored closures capturing linear ticket, used in if/else ---
cat > "$work/linear_two_clo_if.glorious" <<'EOF'
struct Ticket { id: i64 }
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 / {Console} { let Ticket { id } = t; print(id); id }
fn main() -> i64 / {Console} {
    let ticket = Ticket { id: 7 };
    let f = { => redeem(ticket) };
    let g = { => redeem(ticket) };
    if(1 < 2) { f() } else { g() }
}
EOF
expect_reject "P0#2c two stored closures capturing linear ticket in if/else" "$work/linear_two_clo_if.glorious"

# --- P0 #3: e586 trait-solver hang must terminate rapidly with error ---
expect_reject "P0#3 e586 recursive trait bound termination" "$root/tests/ci/errcases/e586.glorious" 2

# --- Key closed errcases regressions ---
expect_reject "errcase e18 tuple OOB" "$root/tests/ci/errcases/e18.glorious"
expect_reject "errcase e56 label escape through compose" "$root/tests/ci/errcases/e56.glorious"
expect_reject "errcase e120 duplicate trait impl" "$root/tests/ci/errcases/e120.glorious"
expect_reject "errcase e164 handler mutating borrowed cell" "$root/tests/ci/errcases/e164.glorious"
expect_reject "errcase e186 lifetime outlives" "$root/tests/ci/errcases/e186.glorious"
expect_reject "errcase e192 local borrow as 'static" "$root/tests/ci/errcases/e192.glorious"
expect_reject "errcase e204 &mut through &" "$root/tests/ci/errcases/e204.glorious"
expect_reject "errcase e264 integer literal range" "$root/tests/ci/errcases/e264.glorious"
expect_reject "errcase e502 deref copy of Drop" "$root/tests/ci/errcases/e502.glorious"
expect_reject "errcase e572 GAT borrow-return aliasing" "$root/tests/ci/errcases/e572.glorious"
expect_reject "errcase e583 generic as-cast forge" "$root/tests/ci/errcases/e583.glorious"

# --- Positive #1: Valid NLL borrows (r dead before v.push) ---
cat > "$work/nll_ok.glorious" <<'EOF'
use std::vec::{Vec};
fn main() -> i64 / {Console} {
    let mut v: Vec<i64> = Vec::new();
    v.push(41);
    let r = Vec::index(&v, 0);
    let a = *r;
    v.push(7);
    let r2 = &v[0];
    let b = *r2;
    v.clear();
    print(a + b);
    0
}
EOF
expect_run "positive_nll_borrows" "$work/nll_ok.glorious" "$(printf '82\n0')"

# --- Positive #2: Mutually-exclusive linear capture sharing in if/else AND user-defined my_if ---
cat > "$work/if_linear_ok.glorious" <<'EOF'
struct Ticket { id: i64 }
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 / {Console} { let Ticket { id } = t; print(id); id }
fn my_if<Out, Body, e: EffectRow>(cond: Bool, body: Body) -> Result<Out, Body> / e
where Body: Fn<(), Output = Out, Effects = e>, Body: Use<[0, 1]> {
    match(cond) { true => Ok(body()), false => Err(body) }
}
fn main() -> i64 / {Console} {
    let t1 = Ticket { id: 7 };
    let a = if(1 < 2) { redeem(t1) } else { redeem(t1) };
    let t2 = Ticket { id: 9 };
    let b = my_if(2 < 1) { redeem(t2) } else { redeem(t2) };
    let _ = a + b;
    0
}
EOF
expect_run "positive_if_and_my_if_linear_sharing" "$work/if_linear_ok.glorious" "$(printf '7\n9\n0')"

# ==============================================================================
# Hole 1: Use-After-Move for Borrows + Per-Field / Per-Tuple-Element Moves
# ==============================================================================

cat > "$work/uam_push.glorious" <<'EOF'
use std::vec::{Vec};
fn mkvec() -> Vec<i64> { let mut v = Vec::new(); v.push(42); v }
fn eat(v: Vec<i64>) {}
fn main() -> i64 {
    let mut v = mkvec();
    eat(v);
    v.push(1);
    0
}
EOF
expect_reject "Hole1a use-after-move mut borrow (v.push)" "$work/uam_push.glorious"

cat > "$work/uam_index.glorious" <<'EOF'
use std::vec::{Vec};
fn mkvec() -> Vec<i64> { let mut v = Vec::new(); v.push(42); v }
fn eat(v: Vec<i64>) {}
fn main() -> i64 / {Console} {
    let v = mkvec();
    eat(v);
    print(*Vec::index(&v, 0));
    0
}
EOF
expect_reject "Hole1b use-after-move shared borrow (&v in Vec::index)" "$work/uam_index.glorious"

cat > "$work/uam_let_move.glorious" <<'EOF'
use std::vec::{Vec};
fn mkvec() -> Vec<i64> { let mut v = Vec::new(); v.push(42); v }
fn main() -> i64 / {Console} {
    let v = mkvec();
    let w = v;
    discard(w);
    print(*Vec::index(&v, 0));
    0
}
EOF
expect_reject "Hole1c use-after-move via let w = v then &v" "$work/uam_let_move.glorious"

cat > "$work/uam_dot_len.glorious" <<'EOF'
use std::vec::{Vec};
fn mkvec() -> Vec<i64> { let mut v = Vec::new(); v.push(42); v }
fn eat(v: Vec<i64>) {}
fn main() -> i64 / {Console} {
    let v = mkvec();
    eat(v);
    print(v.len());
    0
}
EOF
expect_reject "Hole1d use-after-move dot-call (v.len())" "$work/uam_dot_len.glorious"

cat > "$work/uam_when_branch.glorious" <<'EOF'
use std::vec::{Vec};
fn mkvec() -> Vec<i64> { let mut v = Vec::new(); v.push(42); v }
fn eat(v: Vec<i64>) {}
fn main() -> i64 / {Console} {
    let v = mkvec();
    if(1 < 2) { eat(v) };
    print(v.len());
    0
}
EOF
expect_reject "Hole1e maybe-moved on when branch then v.len()" "$work/uam_when_branch.glorious"

cat > "$work/uam_linear_borrow.glorious" <<'EOF'
struct Ticket { id: i64 }
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 { let Ticket { id } = t; id }
fn main() -> i64 / {Console} {
    let ticket = Ticket { id: 7 };
    let a = redeem(ticket);
    let r = &ticket;
    print(r.id);
    a
}
EOF
expect_reject "Hole1f consumed linear Ticket borrowed (&ticket)" "$work/uam_linear_borrow.glorious"

cat > "$work/uam_field_double.glorious" <<'EOF'
use std::vec::{Vec};
struct BoxV { v: Vec<i64> }
fn mkb() -> BoxV { let mut v = Vec::new(); v.push(1); BoxV { v: v } }
fn main() -> i64 {
    let b = mkb();
    let v1 = b.v;
    let v2 = b.v;
    discard(v1);
    discard(v2);
    0
}
EOF
expect_reject "Hole1g per-field double move (b.v twice)" "$work/uam_field_double.glorious"

cat > "$work/uam_field_borrow.glorious" <<'EOF'
use std::vec::{Vec};
struct BoxV { v: Vec<i64> }
fn mkb() -> BoxV { let mut v = Vec::new(); v.push(1); BoxV { v: v } }
fn main() -> i64 / {Console} {
    let b = mkb();
    let v1 = b.v;
    print(b.v.len());
    discard(v1);
    0
}
EOF
expect_reject "Hole1h per-field borrow after move (b.v.len())" "$work/uam_field_borrow.glorious"

cat > "$work/uam_field_whole_move.glorious" <<'EOF'
use std::vec::{Vec};
struct BoxV { v: Vec<i64> }
fn mkb() -> BoxV { let mut v = Vec::new(); v.push(1); BoxV { v: v } }
fn main() -> i64 {
    let b = mkb();
    let v1 = b.v;
    let b2 = b;
    discard(v1);
    discard(b2);
    0
}
EOF
expect_reject "Hole1i whole struct move after field move (b.v then b)" "$work/uam_field_whole_move.glorious"

cat > "$work/uam_field_whole_borrow.glorious" <<'EOF'
use std::vec::{Vec};
struct BoxV { v: Vec<i64> }
fn mkb() -> BoxV { let mut v = Vec::new(); v.push(1); BoxV { v: v } }
fn main() -> i64 / {Console} {
    let b = mkb();
    let v1 = b.v;
    let r = &b;
    print(r.v.len());
    discard(v1);
    0
}
EOF
expect_reject "Hole1j whole struct borrow after field move (b.v then &b)" "$work/uam_field_whole_borrow.glorious"

cat > "$work/uam_tuple_double.glorious" <<'EOF'
use std::vec::{Vec};
fn mkvec() -> Vec<i64> { let mut v = Vec::new(); v.push(1); v }
fn main() -> i64 {
    let t = (mkvec(), mkvec());
    let v1 = t.0;
    let v2 = t.0;
    discard(v1);
    discard(v2);
    0
}
EOF
expect_reject "Hole1k per-tuple-element double move (t.0 twice)" "$work/uam_tuple_double.glorious"

cat > "$work/uam_tuple_borrow_elem.glorious" <<'EOF'
use std::vec::{Vec};
fn mkvec() -> Vec<i64> { let mut v = Vec::new(); v.push(1); v }
fn main() -> i64 / {Console} {
    let t = (mkvec(), mkvec());
    let v1 = t.0;
    print(t.0.len());
    discard(v1);
    0
}
EOF
expect_reject "Hole1l per-tuple-element borrow after move (t.0.len())" "$work/uam_tuple_borrow_elem.glorious"

cat > "$work/uam_tuple_borrow_whole.glorious" <<'EOF'
use std::vec::{Vec};
fn mkvec() -> Vec<i64> { let mut v = Vec::new(); v.push(1); v }
fn main() -> i64 / {Console} {
    let t = (mkvec(), mkvec());
    let v1 = t.0;
    let r = &t;
    print(r.1.len());
    discard(v1);
    0
}
EOF
expect_reject "Hole1m whole tuple borrow after element move (t.0 then &t)" "$work/uam_tuple_borrow_whole.glorious"

cat > "$work/uam_linear_field_double.glorious" <<'EOF'
struct Ticket { id: i64 }
impl Use<[1, 1]> for Ticket {}
struct Wrap { t: Ticket }
fn redeem(t: Ticket) -> i64 { let Ticket { id } = t; id }
fn main() -> i64 {
    let w = Wrap { t: Ticket { id: 7 } };
    let a = redeem(w.t);
    let b = redeem(w.t);
    a + b
}
EOF
expect_reject "Hole1n linear field double consume (w.t twice)" "$work/uam_linear_field_double.glorious"

cat > "$work/uam_linear_field_borrow.glorious" <<'EOF'
struct Ticket { id: i64 }
impl Use<[1, 1]> for Ticket {}
struct Wrap { t: Ticket }
fn redeem(t: Ticket) -> i64 { let Ticket { id } = t; id }
fn main() -> i64 / {Console} {
    let w = Wrap { t: Ticket { id: 7 } };
    let a = redeem(w.t);
    let r = &w.t;
    print(r.id);
    a
}
EOF
expect_reject "Hole1o linear field borrow after consume (&w.t)" "$work/uam_linear_field_borrow.glorious"

cat > "$work/uam_linear_field_whole_borrow.glorious" <<'EOF'
struct Ticket { id: i64 }
impl Use<[1, 1]> for Ticket {}
struct Wrap { t: Ticket }
fn redeem(t: Ticket) -> i64 { let Ticket { id } = t; id }
fn main() -> i64 / {Console} {
    let w = Wrap { t: Ticket { id: 7 } };
    let a = redeem(w.t);
    let r = &w;
    print(r.t.id);
    a
}
EOF
expect_reject "Hole1p whole struct borrow after linear field consume (&w)" "$work/uam_linear_field_whole_borrow.glorious"

expect_reject "errcase e429 borrow after move" "$root/tests/ci/errcases/e429.glorious"
expect_reject "errcase e431 same-expr borrow after move" "$root/tests/ci/errcases/e431.glorious"
expect_reject "errcase e432 defer borrow after move" "$root/tests/ci/errcases/e432.glorious"
expect_reject "errcase e434 borrow after closure move-capture" "$root/tests/ci/errcases/e434.glorious"

# ==============================================================================
# Hole 2: References Outliving By-Value Parameters or Temporaries
# ==============================================================================

cat > "$work/escape_byval_param.glorious" <<'EOF'
use std::vec::{Vec};
fn first_of<'a>(v: Vec<i64>) -> &'a i64 { Vec::index(&v, 0) }
fn main() -> i64 { 0 }
EOF
expect_reject "Hole2a reference escaping by-value parameter" "$work/escape_byval_param.glorious"

cat > "$work/escape_temp_vec.glorious" <<'EOF'
use std::vec::{Vec};
fn mkvec() -> Vec<i64> { let mut v = Vec::new(); v.push(42); v }
fn main() -> i64 / {Console} {
    let r = Vec::index(&mkvec(), 0);
    let junk = mkvec();
    discard(junk);
    print(*r);
    0
}
EOF
expect_reject "Hole2b reference outliving temporary mkvec()" "$work/escape_temp_vec.glorious"

cat > "$work/escape_temp_field.glorious" <<'EOF'
use std::vec::{Vec};
struct BoxV { v: Vec<i64> }
fn mkb() -> BoxV { let mut v = Vec::new(); v.push(42); BoxV { v: v } }
fn main() -> i64 / {Console} {
    let r = Vec::index(&mkb().v, 0);
    let junk = mkb();
    discard(junk);
    print(*r);
    0
}
EOF
expect_reject "Hole2c reference outliving temporary field mkb().v" "$work/escape_temp_field.glorious"

cat > "$work/escape_temp_str.glorious" <<'EOF'
fn main() -> i64 / {Console} {
    let s = String::from("hello").as_str();
    print(s.len());
    0
}
EOF
expect_reject "Hole2d reference outliving temporary String::from().as_str()" "$work/escape_temp_str.glorious"

# ==============================================================================
# Hole 3: Loans Stored Through &mut Container, Deref Assignment, or Field
# ==============================================================================

cat > "$work/store_mut_deref.glorious" <<'EOF'
use std::vec::{Vec};
fn mkvec(x: i64) -> Vec<i64> { let mut v = Vec::new(); v.push(x); v }
fn main() -> i64 / {Console} {
    let base = mkvec(1);
    let mut slot_val: &i64 = Vec::index(&base, 0);
    let slot: &mut &i64 = &mut slot_val;
    let mut x = mkvec(42);
    *slot = Vec::index(&x, 0);
    for(0..1000) { i => x.push(i as i64) };
    print(**slot);
    0
}
EOF
expect_reject "Hole3a loan stored through *slot = &x then mutate x" "$work/store_mut_deref.glorious"

cat > "$work/store_mut_deref_underlying.glorious" <<'EOF'
use std::vec::{Vec};
fn mkvec(x: i64) -> Vec<i64> { let mut v = Vec::new(); v.push(x); v }
fn main() -> i64 / {Console} {
    let base = mkvec(1);
    let mut slot_val: &i64 = Vec::index(&base, 0);
    let slot: &mut &i64 = &mut slot_val;
    let x = mkvec(42);
    *slot = Vec::index(&x, 0);
    discard(x);
    print(*slot_val);
    0
}
EOF
expect_reject "Hole3b loan stored through *slot = &x then drop x, read slot_val" "$work/store_mut_deref_underlying.glorious"

cat > "$work/store_vec_push.glorious" <<'EOF'
use std::vec::{Vec};
fn mkvec(x: i64) -> Vec<i64> { let mut v = Vec::new(); v.push(x); v }
fn main() -> i64 / {Console} {
    let mut refs: Vec<&i64> = Vec::new();
    let mut x = mkvec(42);
    Vec::push(&mut refs, Vec::index(&x, 0));
    for(0..1000) { i => x.push(i as i64) };
    print(*refs[0]);
    0
}
EOF
expect_reject "Hole3c loan stored via Vec::push(&mut refs, &x) then mutate x" "$work/store_vec_push.glorious"

cat > "$work/store_vec_dot_push.glorious" <<'EOF'
use std::vec::{Vec};
fn mkvec(x: i64) -> Vec<i64> { let mut v = Vec::new(); v.push(x); v }
fn main() -> i64 / {Console} {
    let mut refs: Vec<&i64> = Vec::new();
    let x = mkvec(42);
    refs.push(Vec::index(&x, 0));
    discard(x);
    print(*refs[0]);
    0
}
EOF
expect_reject "Hole3d loan stored via refs.push(&x) then drop x" "$work/store_vec_dot_push.glorious"

cat > "$work/store_field_mut_local.glorious" <<'EOF'
use std::vec::{Vec};
struct Holder<'a> { r: &'a i64 }
fn mkvec(x: i64) -> Vec<i64> { let mut v = Vec::new(); v.push(x); v }
fn main() -> i64 / {Console} {
    let base = mkvec(1);
    let mut holder = Holder { r: Vec::index(&base, 0) };
    let mut x = mkvec(42);
    holder.r = Vec::index(&x, 0);
    for(0..1000) { i => x.push(i as i64) };
    print(*holder.r);
    0
}
EOF
expect_reject "Hole3e loan stored via mut holder.r = &x then mutate x" "$work/store_field_mut_local.glorious"

cat > "$work/store_field_mut_ref.glorious" <<'EOF'
use std::vec::{Vec};
struct Holder<'a> { r: &'a i64 }
fn mkvec(x: i64) -> Vec<i64> { let mut v = Vec::new(); v.push(x); v }
fn main() -> i64 / {Console} {
    let base = mkvec(1);
    let mut h = Holder { r: Vec::index(&base, 0) };
    let holder: &mut Holder = &mut h;
    let x = mkvec(42);
    holder.r = Vec::index(&x, 0);
    discard(x);
    print(*h.r);
    0
}
EOF
expect_reject "Hole3f loan stored via (&mut Holder).r = &x then drop x" "$work/store_field_mut_ref.glorious"

# ==============================================================================
# Positive regressions for Holes 1, 2, 3
# ==============================================================================

cat > "$work/pos_reinit_and_disjoint.glorious" <<'EOF'
use std::vec::{Vec};
struct Pair { a: Vec<i64>, b: Vec<i64> }
struct HasCopy { v: Vec<i64>, n: i64 }
fn mkvec(x: i64) -> Vec<i64> { let mut v = Vec::new(); v.push(x); v }
fn eat(v: Vec<i64>) {}
fn eat_pair(p: Pair) {}
fn slice_first<'a>(s: &'a [i64]) -> &'a i64 { &s[0] }
fn main() -> i64 / {Console} {
    // Re-assignment restores initializedness
    let mut v = mkvec(10);
    eat(v);
    v = mkvec(20);
    v.push(30);
    let n1 = v.len();

    // Disjoint struct fields + re-assignment restoring whole struct
    let mut p = Pair { a: mkvec(1), b: mkvec(2) };
    let x = p.a;
    let n2 = p.b.len();
    discard(x);
    p.a = mkvec(3);
    let rp = &p;
    let n3 = rp.a.len() + rp.b.len();
    eat_pair(p);

    // Disjoint tuple elements
    let t = (mkvec(4), mkvec(5));
    let t0 = t.0;
    let n4 = t.1.len();
    let t1 = t.1;
    discard(t0);
    discard(t1);

    // Copy types and Copy fields stay usable after reading
    let hc = HasCopy { v: mkvec(6), n: 7 };
    let c1 = hc.n;
    let c2 = hc.n;
    let cr = &hc.n;
    let hv = hc.v;
    let c3 = hc.n;
    discard(hv);

    // Temporaries used only within the same expression stay valid
    let slen = String::from("hello").as_str().len();
    println(String::from("ok").as_str());

    // Slice param borrow-return stays valid
    let sf = *slice_first(v.as_slice());

    print(n1 + n2 + n3 + n4 + slen + ((c1 + c2 + *cr + c3 + sf) as usize));
    0
}
EOF
expect_run "positive_reinit_disjoint_copy_temps" "$work/pos_reinit_and_disjoint.glorious" "$(printf 'ok\n59\n0')"

cat > "$work/store_out_param_local.glorious" <<'EOF'
fn bad<'a>(slot: &mut &'a i64) {
    let x = 42;
    *slot = &x;
}
fn main() -> i64 { 0 }
EOF
expect_reject "Hole3g storing &local into &mut &T out-parameter" "$work/store_out_param_local.glorious"

cat > "$work/store_out_vec_local.glorious" <<'EOF'
use std::vec::{Vec};
fn bad<'a>(refs: &mut Vec<&'a i64>) {
    let x = 42;
    refs.push(&x);
}
fn main() -> i64 { 0 }
EOF
expect_reject "Hole3h pushing &local into &mut Vec<&T> out-parameter" "$work/store_out_vec_local.glorious"

cat > "$work/uam_loop_field_move.glorious" <<'EOF'
use std::vec::{Vec};
struct BoxV { v: Vec<i64> }
fn mkb() -> BoxV { let mut v = Vec::new(); v.push(1); BoxV { v: v } }
fn main() -> i64 {
    let mut b = mkb();
    for(0..3) { i => let v = b.v; discard(v) };
    0
}
EOF
expect_reject "Hole1q moving struct field inside loop without re-assign" "$work/uam_loop_field_move.glorious"

cat > "$work/escape_return_byval.glorious" <<'EOF'
use std::vec::{Vec};
fn first_of<'a>(v: Vec<i64>) -> &'a i64 { return(Vec::index(&v, 0), @first_of) }
fn main() -> i64 { 0 }
EOF
expect_reject "Hole2e reference escaping by-value param via return(@fn)" "$work/escape_return_byval.glorious"

cat > "$work/escape_return_temp.glorious" <<'EOF'
use std::vec::{Vec};
fn mkvec() -> Vec<i64> { let mut v = Vec::new(); v.push(42); v }
fn bad<'a>() -> &'a i64 { return(Vec::index(&mkvec(), 0), @bad) }
fn main() -> i64 { 0 }
EOF
expect_reject "Hole2f reference escaping temporary via return(@fn)" "$work/escape_return_temp.glorious"

cat > "$work/store_helper_fn.glorious" <<'EOF'
use std::vec::{Vec};
struct Holder<'a> { r: &'a i64 }
fn set_r<'a>(h: &mut Holder<'a>, r: &'a i64) { h.r = r }
fn mkvec(x: i64) -> Vec<i64> { let mut v = Vec::new(); v.push(x); v }
fn main() -> i64 / {Console} {
    let base = mkvec(1);
    let mut h = Holder { r: Vec::index(&base, 0) };
    let mut x = mkvec(42);
    set_r(&mut h, Vec::index(&x, 0));
    x.push(99);
    print(*h.r);
    0
}
EOF
expect_reject "Hole3i loan stored via helper fn(&mut Holder, &x) then mutate x" "$work/store_helper_fn.glorious"

echo "SOUNDNESS REGRESSION SUITE: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
