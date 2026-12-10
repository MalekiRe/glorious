#!/bin/sh
# End-to-end test suite for Glorious's Zig-style `comptime` system:
#   1. Pure `comptime { ... }` evaluation + Core/SSA zero-loop folding proof
#   2. Effect-purity rejection (pure `{}` row enforcement + runtime-local barrier)
#   3. Infinite-loop step-limit, recursion-depth, and div-by-zero rejection
#   4. `comptime` value-parameter specialization & dead-branch elimination
#   5. `std::comptime` layout queries & `comptime_assert` (pass + exact-message fail)
#   6. Idiomatic zero-overhead `for_fields` / `for_fields_mut` generic serialization
#   7. Direct x86-64 backend parity check
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root" || exit 1

if [ -n "${GLORIOUS:-}" ]; then
    g2="$GLORIOUS"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    g2="$root/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    g2=$(command -v glorious2-base)
elif command -v glorious2 >/dev/null 2>&1; then
    g2=$(command -v glorious2)
else
    g2="$root/build/bootstrap/glorious2"
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/glo-comptime-test.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

export XDG_CACHE_HOME="$tmp/cache"
export GLORIOUS_CACHE_DIR="$tmp/cache"
export GLORIOUS_LIBRARY="$root/library"
export GLORIOUS_RT="$root/compiler/runtime/libglorious_rt.a"
mkdir -p "$tmp/cache"

pass=0
fail=0

ok() {
    pass=$((pass + 1))
    printf '  PASS  %s\n' "$1"
}

bad() {
    fail=$((fail + 1))
    printf '  FAIL  %s: %s\n' "$1" "$2"
}

run_expect_out() {
    name=$1
    src=$2
    want=$3
    bin="$tmp/$name"
    if ! "$g2" native "$src" -o "$bin" > "$tmp/$name.build.log" 2>&1; then
        bad "$name" "compile failed: $(cat "$tmp/$name.build.log")"
        return
    fi
    got=$("$bin" 2>&1) || {
        bad "$name" "runtime failed: $got"
        return
    }
    if [ "$got" = "$want" ]; then
        ok "$name"
    else
        bad "$name" "expected [$want], got [$got]"
    fi
}

run_expect_fail() {
    name=$1
    mode=$2
    src=$3
    needle=$4
    out="$tmp/$name.err"
    if [ "$mode" = "check" ]; then
        if "$g2" check "$src" > "$out" 2>&1; then
            bad "$name" "expected check failure containing '$needle', but succeeded"
            return
        fi
    else
        if "$g2" native "$src" -o "$tmp/$name.bin" > "$out" 2>&1; then
            bad "$name" "expected compile failure containing '$needle', but succeeded"
            return
        fi
    fi
    if grep -Fq "$needle" "$out"; then
        ok "$name"
    else
        bad "$name" "error did not contain '$needle'; got: $(cat "$out")"
    fi
}

echo "=== Glorious comptime test suite ($g2) ==="

# ------------------------------------------------------------------ 1. Pure comptime { ... } + zero-loop IR check
cat > "$tmp/t1_eval.glorious" <<'EOF'
use std::host::{Console, println};

struct Config {
    lanes: usize,
    scale: f64,
    label: &'static str,
    enabled: Bool
}

enum Op { Add(i64, i64), Mul(i64, i64) }

fn fact(n: i64) -> i64 {
    if(n <= 1) { 1 } else { n * fact(n - 1) }
}

fn eval_op(o: Op) -> i64 {
    match(o) {
        Op::Add(a, b) => a + b,
        Op::Mul(a, b) => a * b
    }
}

fn build_primes() -> [i64; 10] {
    let mut out = [0; 10];
    let mut found = 0usize;
    let mut cand = 2;
    while({ found < 10 }) {
        let mut is_p = true;
        let mut d = 2;
        while({ d * d <= cand }) {
            when(cand % d == 0) { is_p = false };
            d = d + 1
        };
        when(is_p) { out[found] = cand; found = found + 1 };
        cand = cand + 1
    };
    out
}

const PRIMES: [i64; 10] = comptime { build_primes() };

const CFG: Config = comptime {
    Config {
        lanes: 4usize * 2usize,
        scale: 1.5 * 2.0,
        label: "fast-path",
        enabled: true
    }
};

fn main() / {Console} {
    let f10 = comptime { fact(10) };
    let op_res = comptime { eval_op(Op::Mul(6, 7)) + eval_op(Op::Add(10, 5)) };
    let sum_sq = comptime {
        let mut s = 0;
        for_n(6) { i => s = s + (i as i64) * (i as i64) };
        s
    };
    let greeting: String = comptime {
        let mut s = String::from("hello");
        s.push_str(", comptime!");
        s
    };
    let ps = PRIMES;
    let c = CFG;
    let mut out = String::new();
    push_parts(&mut out, (f10, "|", op_res, "|", sum_sq, "|"));
    push_parts(&mut out, (ps[0], ",", ps[4], ",", ps[9], "|"));
    push_parts(&mut out, (c.lanes, ",", (c.scale * 100.0) as i64, ",", c.label, ",", format(&c.enabled).as_str(), "|", greeting.as_str()));
    println(out.as_str())
}
EOF

run_expect_out "t1_pure_eval" "$tmp/t1_eval.glorious" "3628800|57|55|2,11,29|8,300,fast-path,true|hello, comptime!"

# Verify Core IR and SSA have ZERO runtime calls to `fact` or `build_primes` and fold constants directly!
"$g2" core "$tmp/t1_eval.glorious" > "$tmp/t1_eval.core"
"$g2" ssa "$tmp/t1_eval.glorious" > "$tmp/t1_eval.ssa"
if ! grep -Fq "build_primes" "$tmp/t1_eval.core" && ! grep -Fq "fact" "$tmp/t1_eval.core" && grep -Fq "3628800" "$tmp/t1_eval.core"; then
    ok "t1_core_zero_loop_folded"
else
    bad "t1_core_zero_loop_folded" "expected fact/build_primes absent and 3628800 folded in Core IR"
fi
if ! grep -Fq "build_primes" "$tmp/t1_eval.ssa" && grep -Fq "3628800" "$tmp/t1_eval.ssa"; then
    ok "t1_ssa_zero_loop_folded"
else
    bad "t1_ssa_zero_loop_folded" "expected build_primes absent and 3628800 folded in SSA"
fi

# ------------------------------------------------------------------ 2. Effect-purity rejection & runtime barrier
cat > "$tmp/t2_impure_fn.glorious" <<'EOF'
use std::host::{Console, println};
fn main() / {Console} {
    let x = comptime { println("forbidden"); 42 };
    println(x.to_string().as_str())
}
EOF
run_expect_fail "t2_impure_comptime_check" "check" "$tmp/t2_impure_fn.glorious" "pure"
run_expect_fail "t2_impure_comptime_native" "native" "$tmp/t2_impure_fn.glorious" "Console"

cat > "$tmp/t2_impure_const.glorious" <<'EOF'
use std::host::{Console, println};
const BAD: i64 = comptime { println("nope"); 7 };
fn main() / {Console} { println(BAD.to_string().as_str()) }
EOF
run_expect_fail "t2_impure_const_check" "check" "$tmp/t2_impure_const.glorious" "Console"

cat > "$tmp/t2_runtime_var.glorious" <<'EOF'
use std::host::{Console, println};
fn main() / {Console} {
    let rt = 10;
    let x = comptime { rt + 1 };
    println(x.to_string().as_str())
}
EOF
run_expect_fail "t2_runtime_local_blocked" "check" "$tmp/t2_runtime_var.glorious" "unknown name"

# ------------------------------------------------------------------ 3. Infinite loop, recursion depth, div-by-zero guards
cat > "$tmp/t3_inf_loop.glorious" <<'EOF'
fn main() -> i64 {
    comptime {
        let mut i = 0;
        while({ i >= 0 }) { i = i + 1 };
        i
    }
}
EOF
run_expect_fail "t3_infinite_loop_step_limit" "native" "$tmp/t3_inf_loop.glorious" "step limit"

cat > "$tmp/t3_inf_rec.glorious" <<'EOF'
fn spin(n: i64) -> i64 { spin(n + 1) }
fn main() -> i64 { comptime { spin(0) } }
EOF
run_expect_fail "t3_infinite_recursion_limit" "native" "$tmp/t3_inf_rec.glorious" "recursion depth limit"

cat > "$tmp/t3_div_zero.glorious" <<'EOF'
fn main() -> i64 { comptime { 10 / 0 } }
EOF
run_expect_fail "t3_div_by_zero_rejected" "native" "$tmp/t3_div_zero.glorious" "division by zero"

# ------------------------------------------------------------------ 4. comptime value-parameter specialization & dead-branch elimination
cat > "$tmp/t4_spec.glorious" <<'EOF'
use std::host::{Console, println};
use std::comptime::{unroll};

fn pow_n(comptime N: usize, x: i64) -> i64 {
    if(N == 0) { 1 } else { x * pow_n(N - 1, x) }
}

fn step(comptime UNROLL: usize, comptime USE_SCALE: Bool, x: i64) -> i64 {
    let mut acc = 0;
    unroll(UNROLL) { i =>
        let term = x + (i as i64);
        acc = acc + (if(USE_SCALE) { term * 10 } else { term })
    };
    let bonus = comptime { (UNROLL as i64) * 100 };
    acc + bonus
}

const FOUR: usize = comptime { 2usize + 2usize };

fn main() / {Console} {
    let p0 = pow_n(0, 7);
    let p4 = pow_n(FOUR, 3);
    let p5 = pow_n(5, 2);
    let s_scaled = step(4, true, 1);
    let s_plain = step(4, false, 1);
    println(str_cat((p0, "|", p4, "|", p5, "|", s_scaled, "|", s_plain)).as_str())
}
EOF

# step(4, true, 1): sum_{i=0..3} (1+i)*10 = (1+2+3+4)*10 = 100, + 400 = 500
# step(4, false, 1): sum_{i=0..3} (1+i) = 10, + 400 = 410
run_expect_out "t4_value_specialization" "$tmp/t4_spec.glorious" "1|81|32|500|410"

"$g2" core "$tmp/t4_spec.glorious" > "$tmp/t4_spec.core"
"$g2" ssa "$tmp/t4_spec.glorious" > "$tmp/t4_spec.ssa"
# Decode Core IR `names` hex symbols (`x...`) for exact symbol inspection.
hex_of() { printf '%s' "$1" | od -An -tx1 | tr -d ' \n'; }
if grep -Fq "x$(hex_of pow_n__ct_4)" "$tmp/t4_spec.core" && grep -Fq "x$(hex_of pow_n__ct_0)" "$tmp/t4_spec.core" && grep -Fq "x$(hex_of step__ct_4_true)" "$tmp/t4_spec.core" && grep -Fq "x$(hex_of step__ct_4_false)" "$tmp/t4_spec.core"; then
    ok "t4_specialized_symbols_emitted"
else
    bad "t4_specialized_symbols_emitted" "expected pow_n__ct_4/0 and step__ct_4_true/false in Core IR"
fi
cat > "$tmp/t4_dead.glorious" <<'EOF'
use std::comptime::{unroll};
fn pow_n(comptime N: usize, x: i64) -> i64 {
    if(N == 0) { 1 } else { x * pow_n(N - 1, x) }
}
fn step(comptime UNROLL: usize, comptime USE_SCALE: Bool, x: i64) -> i64 {
    let mut acc = 0;
    unroll(UNROLL) { i =>
        let term = x + (i as i64);
        acc = acc + (if(USE_SCALE) { term * 10 } else { term })
    };
    acc
}
fn main() -> i64 { pow_n(4, 3) + step(4, true, 1) + step(4, false, 1) }
EOF
"$g2" core "$tmp/t4_dead.glorious" > "$tmp/t4_dead.core"
"$g2" ssa "$tmp/t4_dead.glorious" > "$tmp/t4_dead.ssa"
if ! grep -Fq "x$(hex_of %if_)" "$tmp/t4_dead.core" && ! grep -Fq "%if_" "$tmp/t4_dead.ssa"; then
    ok "t4_dead_branches_eliminated"
else
    bad "t4_dead_branches_eliminated" "expected zero %if_ runtime branches in Core/SSA for comptime conditions"
fi

cat > "$tmp/t4_runtime_arg_err.glorious" <<'EOF'
fn pow_n(comptime N: usize, x: i64) -> i64 {
    if(N == 0) { 1 } else { x * pow_n(N - 1, x) }
}
fn run(k: usize, x: i64) -> i64 { pow_n(k, x) }
fn main() -> i64 { run(3, 2) }
EOF
run_expect_fail "t4_runtime_arg_rejected" "native" "$tmp/t4_runtime_arg_err.glorious" "not known at compile time"

# ------------------------------------------------------------------ 5. Layout queries & comptime_assert
cat > "$tmp/t5_queries.glorious" <<'EOF'
use std::host::{Console, println};
use std::comptime::{comptime_assert, size_of, align_of, type_name, field_count};

struct Point { x: i64, y: f64 }
struct Padded { a: u8, b: i64, c: u16 }

fn main() / {Console} {
    comptime_assert(size_of::<Point>() == 16usize, "Point must be 16 bytes");
    comptime_assert(align_of::<Point>() == 8usize, "Point must be 8-byte aligned");
    comptime_assert(field_count::<Point>() == 2usize, "Point must have 2 fields");
    comptime_assert(size_of::<Padded>() == 24usize, "Padded must be 24 bytes");
    comptime_assert(field_count::<Padded>() == 3usize, "Padded must have 3 fields");
    let ct_sz = comptime { size_of::<Point>() + size_of::<Padded>() };
    comptime_assert(ct_sz == 40usize, "sum of sizes must be 40");
    let mut out = String::new();
    push_parts(&mut out, (size_of::<Point>(), "|", align_of::<Point>(), "|", type_name::<Point>(), "|", field_count::<Point>(), "|"));
    push_parts(&mut out, (size_of::<Padded>(), "|", align_of::<Padded>(), "|", type_name::<Padded>(), "|", field_count::<Padded>(), "|"));
    push_parts(&mut out, (type_name::<i64>(), "|", type_name::<Bool>(), "|", ct_sz));
    println(out.as_str())
}
EOF
run_expect_out "t5_layout_queries_and_assert" "$tmp/t5_queries.glorious" "16|8|Point|2|24|8|Padded|3|i64|Bool|40"

cat > "$tmp/t5_assert_fail.glorious" <<'EOF'
use std::comptime::{comptime_assert};
fn main() -> i64 {
    comptime_assert(1 + 1 == 3, "arithmetic invariant violated");
    0
}
EOF
run_expect_fail "t5_assert_fail_exact_msg" "native" "$tmp/t5_assert_fail.glorious" "arithmetic invariant violated"

# ------------------------------------------------------------------ 6. Idiomatic for_fields & for_fields_mut zero-overhead unrolling
cat > "$tmp/t6_for_fields.glorious" <<'EOF'
use std::host::{Console, println};
use std::comptime::{for_fields, for_fields_mut, type_name, type_name_of, size_of_val};

struct User {
    id: i64,
    score: f64,
    name: &'static str,
    active: Bool
}

struct Metric {
    tag: &'static str,
    count: u32,
    ok: Bool
}

struct Pair {
    a: i64,
    b: i64
}

trait Encode {
    fn encode(&Self, out: &mut String)
}
impl Encode for i64 {
    fn encode(x: &i64, out: &mut String) { out.push_str(format(x).as_str()) }
}
impl Encode for u32 {
    fn encode(x: &u32, out: &mut String) { out.push_str(format(x).as_str()) }
}
impl Encode for f64 {
    fn encode(x: &f64, out: &mut String) {
        let scaled = (*x * 10.0) as i64;
        push_parts(out, (scaled / 10, ".", scaled % 10))
    }
}
impl<'a> Encode for StrRef<'a> {
    fn encode(x: &StrRef<'a>, out: &mut String) { push_parts(out, ("\"", *x, "\"")) }
}
impl Encode for Result<(), ()> {
    fn encode(x: &Result<(), ()>, out: &mut String) { out.push_str(if(*x) { "true" } else { "false" }) }
}

fn serialize_struct<T>(v: &T) -> String {
    let mut out = String::from(type_name::<T>());
    out.push_str("{");
    let mut first = true;
    for_fields(v) { name, field =>
        when(not(first)) { out.push_str(", ") };
        first = false;
        out.push_str(name);
        out.push_str(":");
        out.push_str(type_name_of(field));
        out.push_str("=");
        Encode::encode(field, &mut out)
    };
    out.push_str("}");
    out
}

fn serialize_debug<T>(v: &T) -> String {
    let mut out = String::from(type_name::<T>());
    out.push_str("(");
    let mut first = true;
    for_fields(v) { name, field =>
        when(not(first)) { out.push_str(", ") };
        first = false;
        out.push_str(name);
        out.push_str("=");
        out.push_str(format_debug(field).as_str())
    };
    out.push_str(")");
    out
}

fn sum_field_sizes<T>(v: &T) -> usize {
    let mut total = 0usize;
    for_fields(v) { _, field => total = total + size_of_val(field) };
    total
}

fn main() / {Console} {
    let u = User { id: 42, score: 9.5, name: "ada", active: true };
    let m = Metric { tag: "fps", count: 120u32, ok: false };
    let tup = (7i64, true, "ok");
    let mut p = Pair { a: 10, b: 20 };
    for_fields_mut(&mut p) { name, field =>
        if(name == "a") { *field = *field + 5 } else { *field = *field * 2 }
    };
    println(serialize_struct(&u).as_str());
    println(serialize_debug(&m).as_str());
    println(serialize_struct(&tup).as_str());
    println(str_cat((sum_field_sizes(&u), "|", p.a, "|", p.b)).as_str())
}
EOF

want_t6='User{id:i64=42, score:f64=9.5, name:&str="ada", active:Bool=true}
Metric(tag="fps", count=120, ok=false)
(i64, Bool, &str){0:i64=7, 1:Bool=true, 2:&str="ok"}
33|15|40'
run_expect_out "t6_for_fields_generic_serialize" "$tmp/t6_for_fields.glorious" "$want_t6"

"$g2" ssa "$tmp/t6_for_fields.glorious" > "$tmp/t6_for_fields.ssa"
if ! grep -Fq "Reflect" "$tmp/t6_for_fields.ssa" && ! grep -Fq "Described" "$tmp/t6_for_fields.ssa" && ! grep -Fq "for_fields" "$tmp/t6_for_fields.ssa"; then
    ok "t6_zero_runtime_reflection_overhead"
else
    bad "t6_zero_runtime_reflection_overhead" "expected zero Reflect/Described/for_fields runtime calls in SSA"
fi

# ------------------------------------------------------------------ 7. Direct x86-64 backend parity
for pair in t1_eval:t1_pure_eval t4_spec:t4_value_specialization t5_queries:t5_layout_queries_and_assert t6_for_fields:t6_for_fields_generic_serialize; do
    tc=${pair%%:*}
    ref_bin=${pair#*:}
    if GLORIOUS_BACKEND=x86 "$g2" native "$tmp/$tc.glorious" -o "$tmp/${tc}_x86" > "$tmp/${tc}_x86.log" 2>&1; then
        got_llvm=$("$tmp/$ref_bin" 2>&1) || true
        got_x86=$("$tmp/${tc}_x86" 2>&1) || true
        if [ "$got_llvm" = "$got_x86" ]; then
            ok "t7_x86_parity_$tc"
        else
            bad "t7_x86_parity_$tc" "x86 output differed from LLVM: [$got_x86] vs [$got_llvm]"
        fi
    else
        bad "t7_x86_parity_$tc" "x86 compile failed: $(cat "$tmp/${tc}_x86.log")"
    fi
done

echo "=== comptime suite summary: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
