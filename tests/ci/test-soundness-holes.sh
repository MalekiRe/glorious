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
    for_n(100000) { i => v.push(7) };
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

echo "SOUNDNESS REGRESSION SUITE: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
