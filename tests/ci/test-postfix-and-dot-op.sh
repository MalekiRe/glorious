#!/usr/bin/env bash
# End-to-end test suite verifying Glorious parser & prelude purity:
#   1. ZERO hardcoded `"await"` or `"?"` special-cases in `compiler/front/syntax/parse/parse.glorious`
#   2. User-defined `postfix .name` (inherent, free fn, aliased `= target`, chaining, cross-module `pub postfix`)
#   3. Module-scoped `postfix` isolation (a module without `postfix .boom` still reads struct field `.boom`!)
#   4. General `.OP(...)` dot-calls (custom `x.!(msg)`, `x.<?>(a, b)`, and `x.?(@label)`)
#   5. All 15 removed Rust-style `Option`/`Result` combinators are rejected by the compiler
set -euo pipefail

export SKIP_GPU=1

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
GLORIOUS="${GLORIOUS:-$ROOT/build/bootstrap/glorious2}"
LIB="${GLORIOUS_LIBRARY:-$ROOT/library}"
RT="${GLORIOUS_RT:-$ROOT/compiler/runtime/libglorious_rt.a}"

if [ ! -x "$GLORIOUS" ]; then
    echo "FAIL: compiler not found at $GLORIOUS" >&2
    exit 1
fi

WORK="$(mktemp -d "${TMPDIR:-/tmp}/g2-postfix-dotop-XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

if [ ! -f "$RT" ]; then
    RT="$WORK/libglorious_rt.a"
    (ulimit -c 0; nice -n 19 ionice -c 3 env GLORIOUSC="$GLORIOUS" GLORIOUS_LIBRARY="$LIB" \
        sh "$ROOT/compiler/runtime/build.sh" "$RT")
fi

export GLORIOUS_LIBRARY="$LIB"
export GLORIOUS_RT="$RT"

PASS=0
FAIL=0

ok() {
    PASS=$((PASS + 1))
    printf '  PASS: %s\n' "$1"
}

bad() {
    FAIL=$((FAIL + 1))
    printf '  FAIL: %s (%s)\n' "$1" "$2" >&2
}

run_pass() {
    local name="$1"
    local src="$WORK/${name}.glorious"
    local bin="$WORK/${name}"
    local expect="$2"
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" native --library "$LIB" "$src" -o "$bin" >"$WORK/${name}.comp.log" 2>&1); then
        bad "$name" "compile failed: $(head -n 20 "$WORK/${name}.comp.log")"
        return
    fi
    if ! timeout 30s "$bin" >"$WORK/${name}.out" 2>"$WORK/${name}.err"; then
        bad "$name" "run failed: $(cat "$WORK/${name}.out" "$WORK/${name}.err")"
        return
    fi
    local got
    got="$(cat "$WORK/${name}.out")"
    if [ "$got" != "$expect" ]; then
        bad "$name" "expected '$expect', got '$got'"
        return
    fi
    ok "$name"
}

run_compile_fail() {
    local name="$1"
    local src="$WORK/${name}.glorious"
    if (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" check --library "$LIB" "$src" >"$WORK/${name}.log" 2>&1); then
        bad "$name" "expected compile error, but check succeeded"
        return
    fi
    ok "$name"
}

echo "=== [1] Parser purity check: ZERO hardcoded \"await\" or \"?\" in parse.glorious ==="
if grep -n '"await"\|"?"' "$ROOT/compiler/front/syntax/parse/parse.glorious" >"$WORK/hardcode.log" 2>&1; then
    bad "parser_zero_hardcoded" "found hardcoded await/?: $(cat "$WORK/hardcode.log")"
else
    ok "parser_zero_hardcoded"
fi

echo "=== [2] User-defined postfix .boom, alias = explode, module scoping, and field coexistence ==="
cat > "$WORK/t_postfix_custom.glorious" <<'EOF'
pub mod explosives {
    pub postfix .boom;
    pub postfix .bang = explode;

    pub struct Bomb { pub power: i64 }
    impl Bomb {
        pub fn boom(b: Bomb) -> i64 { b.power * 10 }
    }
    pub fn explode(b: Bomb) -> i64 { b.power * 100 }
    pub fn inside(b: Bomb) -> i64 { b.boom }
}

mod plain_fields {
    // Does NOT import `postfix .boom` — `.boom` is just an ordinary struct field!
    pub struct Record { pub boom: i64 }
    pub fn read_field(r: Record) -> i64 { r.boom }
}

mod explicit_import {
    use crate::explosives::{Bomb, boom, explode};
    pub fn run() -> i64 {
        let a = Bomb { power: 4 }.boom;
        let b = Bomb { power: 3 }.bang;
        a + b
    }
}

mod standalone_await {
    // Custom `postfix .await` with ONLY prelude (no `std::task` import)!
    postfix .await;
    pub struct Boxed { pub v: i64 }
    impl Await for Boxed {
        type Output = i64;
        type Effects = {};
        fn await(b: Boxed) -> i64 { b.v + 1 }
    }
    pub fn run() -> i64 { Boxed { v: 6 }.await }
}

fn main() / {Console} {
    let a = explosives::inside(explosives::Bomb { power: 2 });
    let b = plain_fields::read_field(plain_fields::Record { boom: 9 });
    let c = explicit_import::run();
    let d = standalone_await::run();
    println("postfix=" + (a + b + c + d).to_string())
}
EOF
# 20 + 9 + (40 + 300) + 7 = 376
run_pass "t_postfix_custom" "postfix=376"

echo "=== [3] Private postfix is NOT leaked across modules ==="
cat > "$WORK/t_postfix_private_fail.glorious" <<'EOF'
pub mod secret {
    postfix .zap;
    pub struct Box { pub v: i64 }
    impl Box { pub fn zap(b: Box) -> i64 { b.v } }
}
mod caller {
    use crate::secret::Box;
    pub fn bad(b: Box) -> i64 { b.zap }
}
fn main() -> i64 { caller::bad(secret::Box { v: 1 }) }
EOF
run_compile_fail "t_postfix_private_fail"

echo "=== [4] General .OP(...) dot-calls: custom x.!(msg), x.<?>(a, b), and x.?(@label) ==="
cat > "$WORK/t_dot_op_custom.glorious" <<'EOF'
fn !<T>(opt: Option<T>, msg: &str) -> T {
    opt else { abort(msg) }
}

fn <?>(base: i64, lo: i64, hi: i64) -> i64 {
    if(base < lo) { lo }
    else if(base > hi) { hi }
    else { base }
}

fn parse_and_clamp(raw: Option<&str>) -> Result<i64, &'static str> {
    let s = (raw or { Err("missing") }).?(@parse_and_clamp);
    let n = (s.parse_int() or { Err("bad") }).?(@parse_and_clamp);
    Ok(n.<?>(0, 100))
}

fn main() / {Console} {
    let a = Some(42i64).!("must exist");
    let b = 150i64.<?>(0, 100);
    let c = (-5i64).<?>(0, 100);
    let d = parse_and_clamp(Some("75")) else { _ => -1 };
    let e = parse_and_clamp(None) else { _ => 7 };
    println("dot_op=" + (a + b + c + d + e).to_string())
}
EOF
# 42 + 100 + 0 + 75 + 7 = 224
run_pass "t_dot_op_custom" "dot_op=224"

echo "=== [5] All 15 removed Rust-style Result/Option combinators are rejected ==="
check_removed() {
    local name="$1"
    local expr="$2"
    cat > "$WORK/t_removed_${name}.glorious" <<EOF
fn main() {
    let o: Option<i64> = Some(1i64);
    let r: Result<i64, &str> = Ok(1i64);
    let _ = ${expr};
    let _ = o;
    let _ = r;
}
EOF
    run_compile_fail "removed_${name}"
}

check_removed "unwrap_or"      'o.unwrap_or(0)'
check_removed "unwrap_or_else" 'o.unwrap_or_else({ 0 })'
check_removed "map"            'o.map({ x => x + 1 })'
check_removed "map_err"        'r.map_err({ e => e.len() })'
check_removed "map_or"         'o.map_or(0, { x => x + 1 })'
check_removed "map_or_else"    'o.map_or_else({ 0 }, { x => x + 1 })'
check_removed "and_then"       'o.and_then({ x => Some(x + 1) })'
check_removed "or_else"        'o.or_else({ Some(2) })'
check_removed "ok_or"          'o.ok_or("err")'
check_removed "ok_or_else"     'o.ok_or_else({ "err" })'
check_removed "ok"             'r.ok()'
check_removed "err"            'r.err()'
check_removed "filter"         'o.filter({ x => *x > 0 })'
check_removed "inspect"        'o.inspect({ _ => () })'
check_removed "inspect_err"    'r.inspect_err({ _ => () })'

echo ""
echo "=== Postfix & Dot-Op Purity Suite: $PASS passed, $FAIL failed ==="
[ "$FAIL" -eq 0 ]
