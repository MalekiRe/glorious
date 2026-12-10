#!/usr/bin/env bash
# End-to-end CI regression suite for front-end type soundness, comptime
# evaluation diagnostics, associated-type defaults (Covey ECS), and the full
# `tests/ci/errcases/` sweep.
#
# Sections:
#   1. `'static` closure capture enforcement (`spawn_os` / `F: 'static`)
#   2. Associated-type defaults + Covey ECS type-checking (68/68 ECS programs)
#   3. Compile-time evaluation failure diagnostics (`e521`, `e522`, `e523`, `e525`, `e582`, `comptime`)
#   4. Full `tests/ci/errcases/` sweep with exact hard ceiling (`MAX_ACCEPTED=21`, down from 47)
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
    elif [ -x "/home/malek/.local/bin/glorious2-base" ]; then
        printf '%s\n' "/home/malek/.local/bin/glorious2-base"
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

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-errcases-XXXXXX")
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
    local out rc
    set +e
    out=$(timeout 15s "$G" check --library "$lib" "$file" 2>&1)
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
        fail "$name (rejected rc=$rc, missing '$pat': $(printf '%s' "$out" | head -n 2 | tr '\n' ' '))"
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
        fail "$name (rc=$rc: $(printf '%s' "$out" | head -n 3 | tr '\n' ' '))"
        return
    fi
    pass "$name"
}

# -----------------------------------------------------------------------------
# 1. 'static closure capture enforcement
# -----------------------------------------------------------------------------
echo "=== [1] 'static closure capture enforcement ==="

cat > "$work/st_uaf_borrow.glorious" <<'EOF'
use std::vec::Vec;
use std::thread::{spawn_os, join_os};

fn mkvec() -> Vec<i64> {
    let mut v = Vec::new();
    Vec::push(&mut v, 42);
    v
}

fn main() -> i64 {
    let v = mkvec();
    let h = spawn_os({ => *Vec::index(&v, 0) });
    discard(v);
    join_os(h)
}
EOF
expect_reject "static_capture_uaf_borrow" "$work/st_uaf_borrow.glorious" "'static"

cat > "$work/st_mut_race.glorious" <<'EOF'
use std::vec::Vec;
use std::thread::{spawn_os, join_os};

fn main() -> i64 {
    let mut v: Vec<i64> = Vec::new();
    let h = spawn_os({ => Vec::push(&mut v, 1); 0 });
    Vec::push(&mut v, 2);
    join_os(h)
}
EOF
expect_reject "static_capture_mut_race" "$work/st_mut_race.glorious" "'static"

cat > "$work/st_ret_borrow.glorious" <<'EOF'
use std::vec::Vec;
use std::thread::{OsThread, spawn_os, join_os};

fn spawn_local() -> OsThread<i64> {
    let mut v = Vec::new();
    Vec::push(&mut v, 7);
    spawn_os({ => *Vec::index(&v, 0) })
}

fn main() -> i64 {
    join_os(spawn_local())
}
EOF
expect_reject "static_capture_return_borrowing_thread" "$work/st_ret_borrow.glorious" "'static"

cat > "$work/st_let_mut_capture.glorious" <<'EOF'
use std::thread::{spawn_os, join_os};

fn main() -> i64 {
    let mut x = 1;
    let h = spawn_os({ => x = x + 1; x });
    join_os(h)
}
EOF
expect_reject "static_capture_let_mut_local" "$work/st_let_mut_capture.glorious" "'static"

cat > "$work/st_valid_move.glorious" <<'EOF'
use std::vec::Vec;
use std::thread::{spawn_os, join_os};

fn mkvec() -> Vec<i64> {
    let mut v = Vec::new();
    Vec::push(&mut v, 10);
    Vec::push(&mut v, 20);
    v
}

fn main() -> i64 {
    let v = mkvec();
    let h = spawn_os({ => v.len() as i64 });
    join_os(h)
}
EOF
expect_accept "static_capture_valid_owned_move" "$work/st_valid_move.glorious"

cat > "$work/st_double_move.glorious" <<'EOF'
use std::vec::Vec;
use std::thread::{spawn_os, join_os};

fn mkvec() -> Vec<i64> {
    let mut v = Vec::new();
    Vec::push(&mut v, 10);
    v
}

fn main() -> i64 {
    let v = mkvec();
    let h1 = spawn_os({ => let w = v; w.len() as i64 });
    let h2 = spawn_os({ => let w = v; w.len() as i64 });
    join_os(h1) + join_os(h2)
}
EOF
expect_reject "static_capture_double_move" "$work/st_double_move.glorious" "after its value was moved"

expect_reject "static_capture_e384" "$root/tests/ci/errcases/e384.glorious" "'static"

# -----------------------------------------------------------------------------
# 2. Associated-type defaults + Covey ECS type-checking
# -----------------------------------------------------------------------------
echo "=== [2] Associated-type defaults + Covey ECS ==="

cat > "$work/assoc_default_ok.glorious" <<'EOF'
trait Plugin {
    type Components = ();
    type Out;
    fn run(Self) -> Self::Out;
}
struct Empty
impl Plugin for Empty {
    type Out = i64;
    fn run(e: Empty) -> i64 { 42 }
}
fn main() -> i64 { <Empty as Plugin>::run(Empty) }
EOF
expect_accept "assoc_type_default_omitted" "$work/assoc_default_ok.glorious"

cat > "$work/assoc_default_override.glorious" <<'EOF'
trait Plugin {
    type Components = ();
    fn tag(Self, Self::Components) -> i64;
}
struct Custom
impl Plugin for Custom {
    type Components = i64;
    fn tag(c: Custom, x: i64) -> i64 { x + 1 }
}
fn main() -> i64 { <Custom as Plugin>::tag(Custom, 41) }
EOF
expect_accept "assoc_type_default_override" "$work/assoc_default_override.glorious"

cat > "$work/assoc_missing_err.glorious" <<'EOF'
trait Need {
    type Out;
    fn make(Self) -> Self::Out;
}
struct Bad
impl Need for Bad {
    fn make(b: Bad) -> i64 { 1 }
}
fn main() -> i64 { 0 }
EOF
expect_reject "assoc_type_missing_required" "$work/assoc_missing_err.glorious" "does not say what"

covey_pass=0
covey_fail=0
covey_total=0
for f in "$root"/packages/covey/*.glorious; do
    base=$(basename "$f")
    case "$base" in
        ui_*|refused_*|debugtext.glorious|mcp_session.glorious|relations.glorious|states2.glorious)
            continue
            ;;
    esac
    covey_total=$((covey_total + 1))
    set +e
    out=$(timeout 20s "$G" check --library "$lib" "$f" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        covey_pass=$((covey_pass + 1))
    else
        covey_fail=$((covey_fail + 1))
        echo "  COVEY FAIL($rc) $base: $(printf '%s' "$out" | head -n 2 | tr '\n' ' ')" >&2
    fi
done
echo "Covey ECS type-check: $covey_pass/$covey_total passed"
if [ "$covey_fail" -eq 0 ] && [ "$covey_total" -ge 68 ]; then
    pass "covey_ecs_typecheck ($covey_pass/$covey_total)"
else
    fail "covey_ecs_typecheck ($covey_pass/$covey_total passed, $covey_fail failed)"
fi

# -----------------------------------------------------------------------------
# 3. Compile-time evaluation failure diagnostics
# -----------------------------------------------------------------------------
echo "=== [3] Compile-time evaluation failures ==="

expect_reject "comptime_e521_const_assert" "$root/tests/ci/errcases/e521.glorious" "arithmetic is broken"
expect_reject "comptime_e522_const_block" "$root/tests/ci/errcases/e522.glorious" "A is not valid"
expect_reject "comptime_e523_oob" "$root/tests/ci/errcases/e523.glorious" ""
expect_reject "comptime_e525_generic_assert" "$root/tests/ci/errcases/e525.glorious" ""
expect_reject "comptime_e582_const_block" "$root/tests/ci/errcases/e582.glorious" ""

cat > "$work/ct_div0.glorious" <<'EOF'
fn main() -> i64 {
    const { 1 / 0 }
}
EOF
expect_reject "comptime_block_div_zero" "$work/ct_div0.glorious" "division by zero"

cat > "$work/ct_abort.glorious" <<'EOF'
fn main() -> i64 {
    const { abort("bad constant"); 0 }
}
EOF
expect_reject "comptime_block_abort" "$work/ct_abort.glorious" "bad constant"

cat > "$work/ct_valid.glorious" <<'EOF'
const X: i64 = 6 * 7;
fn main() -> i64 { const { X + 0 } }
EOF
expect_accept "comptime_valid_const_block" "$work/ct_valid.glorious"

# -----------------------------------------------------------------------------
# 4. Full tests/ci/errcases/ sweep with exact hard ceiling
# -----------------------------------------------------------------------------
echo "=== [4] Full tests/ci/errcases/ sweep ==="

# Individually assert every newly closed types/comptime errcase stays rejected.
for ec in e3 e59 e60 e67 e86 e124 e179 e195 e234 e235 e255 e384 e402 e417 e418 e439 e449 e482 e517 e518 e521 e522 e523 e525 e545 e546 e547 e573 e574 e575 e576 e582; do
    expect_reject "errcase_${ec}_closed" "$root/tests/ci/errcases/${ec}.glorious" ""
done

# Full sweep ceiling (baseline before soundness work: 47 accepted out of 583;
# 3 of the remaining 33 are valid non-error programs e498/e499/e530, 23 are
# uses-checker cases, 2 are syntax/names, and 5 are intentional/out-of-scope).
MAX_ACCEPTED=21
err_total=0
err_accepted=0
accepted_list="$work/accepted.txt"
: > "$accepted_list"

for f in "$root"/tests/ci/errcases/*.glorious; do
    err_total=$((err_total + 1))
    set +e
    timeout 10s "$G" check --library "$lib" "$f" >/dev/null 2>&1
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        err_accepted=$((err_accepted + 1))
        basename "$f" >> "$accepted_list"
    fi
done

echo "Errcases sweep: $err_total total, $err_accepted accepted (ceiling: $MAX_ACCEPTED)"
if [ "$err_accepted" -le "$MAX_ACCEPTED" ] && [ "$err_total" -ge 583 ]; then
    pass "errcases_sweep_ceiling ($err_accepted/$err_total <= $MAX_ACCEPTED)"
else
    echo "Unexpectedly accepted errcases:" >&2
    cat "$accepted_list" >&2
    fail "errcases_sweep_ceiling ($err_accepted/$err_total exceeded ceiling $MAX_ACCEPTED)"
fi

echo ""
echo "========================================="
echo "test-errcases.sh: $passed/$total passed, $failed failed"
echo "========================================="
[ "$failed" -eq 0 ]
