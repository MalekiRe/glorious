#!/usr/bin/env bash
# End-to-end CI test suite for Beat-Rust Tier 1 #4: Pattern Matching Completeness.
#
# Tests all 5 features + ownership/linearity + Maranget exhaustiveness + diagnostics
# across ALL 4 backends: LLVM native, C99 (+ASan), x86-64 ELF, and WASM/Node WASI:
#   1. Or-patterns (`A | B`, nested `Some(1 | 2 | 3)`, binding-carrying `Left(x) | Right(x)`,
#      linear `Use<[1, 1]>`, Maranget exhaustiveness, mismatch diagnostics)
#   2. Match guards (`pat if cond => body`, fallthrough, borrowing Drop/linear bindings,
#      `and`/`is` in guards, non-exhaustive and move-in-guard diagnostics)
#   3. Inclusive range patterns (`0..=9`, `-10..=-1`, `-10..=10`, `u8`, `'a'..='z'`,
#      or+range+guard combos, inverted range diagnostics)
#   4. `@` subpattern bindings (`n @ 1..=9`, `opt @ Some(_)` on Copy & Drop, `p @ (a, b)`,
#      ref `@`, non-copy double-bind diagnostics)
#   5. Slice patterns on `&[T]` and `&mut [T]` (`[]`, `[x]`, `[a, b]`, `[first, ..]`,
#      `[.., last]`, `[first, .., last]`, `[head, tail @ ..]`, `[head, ..rest]`,
#      nested patterns, Maranget exhaustiveness, fixed-array `[T; N]`)
#
# CPU-only (`SKIP_GPU=1`). Respects GLORIOUS, GLORIOUS_BIN, GLORIOUS_LIBRARY, GLORIOUS_RT.
set -euo pipefail

export SKIP_GPU=1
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
    else
        printf '%s\n' "$root/build/bootstrap/glorious2"
    fi
}

G=$(find_glorious)
CC=${CC:-clang}
NODE=${NODE:-$(command -v node)}

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi

export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/g2-patterns-XXXXXX")
trap 'rm -rf "$tmp"' EXIT

if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    rt_lib="$GLORIOUS_RT"
elif [ -f "$root/compiler/runtime/libglorious_rt.a" ]; then
    rt_lib="$root/compiler/runtime/libglorious_rt.a"
else
    GLORIOUSC="$G" GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" sh "$root/compiler/runtime/build.sh" "$tmp/libglorious_rt.a" >/dev/null
    rt_lib="$tmp/libglorious_rt.a"
fi
export GLORIOUS_RT="$rt_lib"

# Precompile C99 runtime once
"$G" c --raw-rt "$root/compiler/runtime/rt.glorious" --library "$GLORIOUS_LIBRARY" > "$tmp/rt.c"
"$CC" -O1 -std=c99 -w -c "$tmp/rt.c" -o "$tmp/rt.o"
"$CC" -O1 -c "$root/compiler/runtime/switch.S" -o "$tmp/switch.o"
"$CC" -O1 -w -c "$root/compiler/runtime/intrinsics.c" -o "$tmp/intrinsics.o"
"$CC" -O1 -w -c "$root/compiler/runtime/abi_shims.c" -o "$tmp/abi_shims.o"

cat > "$tmp/wasi_run.mjs" << 'EOF'
import fs from "node:fs";
import { WASI } from "node:wasi";
const wasmPath = process.argv[2];
const wasi = new WASI({ version: "preview1", args: [wasmPath], env: process.env, returnOnExit: true });
const mod = await WebAssembly.compile(fs.readFileSync(wasmPath));
const inst = await WebAssembly.instantiate(mod, wasi.getImportObject());
const code = wasi.start(inst);
if (code) process.exit(code);
EOF

passed=0
failed=0
total=0

pass() {
    total=$((total + 1))
    passed=$((passed + 1))
    echo "  [PASS #$total] $1"
}

fail() {
    total=$((total + 1))
    failed=$((failed + 1))
    echo "  [FAIL #$total] $1: $2" >&2
}

run_all_backends() {
    local name=$1
    local src=$2
    local want=$3
    local d="$tmp/$name"
    local out_llvm="" out_asan="" out_x86="" out_wasm=""
    mkdir -p "$d"

    # 1. LLVM native
    if "$G" native "$src" -o "$d/prog_llvm" --library "$GLORIOUS_LIBRARY" >"$d/llvm.out" 2>"$d/llvm.err" \
        && out_llvm=$(timeout 30s "$d/prog_llvm") && [ "$out_llvm" = "$want" ]; then
        pass "$name [LLVM]"
    else
        fail "$name [LLVM]" "got='${out_llvm:-<err>}' want='$want' err=$(head -n 3 "$d/llvm.err" | tr '\n' ' ')"
    fi

    # 2. C99 + ASan
    if "$G" c "$src" --library "$GLORIOUS_LIBRARY" >"$d/prog.c" 2>"$d/c.err" \
        && "$CC" -O1 -g -fsanitize=address -std=c99 -w -fuse-ld=lld \
            "$d/prog.c" "$tmp/rt.c" "$root/compiler/runtime/switch.S" "$root/compiler/runtime/intrinsics.c" "$root/compiler/runtime/abi_shims.c" \
            -lpthread -ldl -lm -o "$d/prog_asan" 2>"$d/asan.err" \
        && out_asan=$(ASAN_OPTIONS=detect_leaks=0 timeout 30s "$d/prog_asan") && [ "$out_asan" = "$want" ]; then
        pass "$name [C99+ASan]"
    else
        fail "$name [C99+ASan]" "got='${out_asan:-<err>}' want='$want' err=$(head -n 3 "$d/c.err" "$d/asan.err" 2>/dev/null | tr '\n' ' ')"
    fi

    # 3. x86-64 ELF
    if "$G" x86 "$src" -o "$d/prog.o" --library "$GLORIOUS_LIBRARY" >"$d/x86.out" 2>"$d/x86.err" \
        && "$CC" "$d/prog.o" "$GLORIOUS_RT" -lpthread -ldl -lm -o "$d/prog_x86" 2>"$d/x86l.err" \
        && out_x86=$(timeout 30s "$d/prog_x86") && [ "$out_x86" = "$want" ]; then
        pass "$name [x86-64]"
    else
        fail "$name [x86-64]" "got='${out_x86:-<err>}' want='$want' err=$(head -n 3 "$d/x86.err" "$d/x86l.err" 2>/dev/null | tr '\n' ' ')"
    fi

    # 4. WASM / Node WASI
    if "$G" wasm "$src" -o "$d/prog.wasm" --library "$GLORIOUS_LIBRARY" >"$d/w.out" 2>"$d/w.err" \
        && out_wasm=$(timeout 30s "$NODE" --no-warnings "$tmp/wasi_run.mjs" "$d/prog.wasm") && [ "$out_wasm" = "$want" ]; then
        pass "$name [WASM]"
    else
        fail "$name [WASM]" "got='${out_wasm:-<err>}' want='$want' err=$(head -n 3 "$d/w.err" 2>/dev/null | tr '\n' ' ')"
    fi
}

expect_reject() {
    local name=$1
    local src=$2
    local pat=$3
    local out rc
    set +e
    out=$(timeout 15s "$G" check --library "$GLORIOUS_LIBRARY" "$src" 2>&1)
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        fail "$name [reject]" "unexpectedly accepted"
    elif [ -n "$pat" ] && ! printf '%s\n' "$out" | grep -qF -- "$pat"; then
        fail "$name [reject]" "missing '$pat' in: $(printf '%s' "$out" | head -n 3 | tr '\n' ' ')"
    else
        pass "$name [reject]"
    fi
}

# =============================================================================
# 1. Or-Patterns (exhaustiveness, nested, binding-carrying, linear Use<[1, 1]>, `is`)
# =============================================================================
echo "=== [1/6] Or-Patterns ==="

cat > "$tmp/or_patterns.glorious" << 'EOF'
enum Color { Red, Green, Blue }
enum Either { Left(i64), Right(i64) }
struct Token { id: i64 }
impl Use<[1, 1]> for Token {}
enum LinEither { L(Token), R(Token) }

fn consume_tok(t: Token) -> i64 {
    let Token { id } = t;
    id
}

fn color_code(c: Color) -> i64 {
    // 100% exhaustive without wildcard!
    match(c) {
        Color::Red | Color::Blue => 10,
        Color::Green => 20
    }
}

fn color_all(c: Color) -> i64 {
    match(c) {
        Color::Red | Color::Green | Color::Blue => 7
    }
}

fn nested_opt(o: Option<i64>) -> i64 {
    match(o) {
        Some(1 | 2 | 3) => 100,
        Some(4 | 5) => 200,
        Some(x) => x,
        None => -1
    }
}

fn either_val(e: Either) -> i64 {
    match(e) {
        Either::Left(x) | Either::Right(x) => x * 3
    }
}

fn linear_or(e: LinEither) -> i64 {
    match(e) {
        LinEither::L(tok) | LinEither::R(tok) => consume_tok(tok)
    }
}

fn is_small(x: i64) -> i64 {
    if(x is 1 | 2 | 3) { 1 } else { 0 }
}

fn main() {
    let a = color_code(Color::Red) + color_code(Color::Green) + color_code(Color::Blue) + color_all(Color::Green);
    let b = nested_opt(Some(2)) + nested_opt(Some(5)) + nested_opt(Some(9)) + nested_opt(None);
    let c = either_val(Either::Left(4)) + either_val(Either::Right(6));
    let d = linear_or(LinEither::L(Token { id: 11 })) + linear_or(LinEither::R(Token { id: 22 }));
    let e = is_small(2) + is_small(5);
    println(a + b + c + d + e)
}
EOF
# a = 10+20+10+7 = 47
# b = 100+200+9-1 = 308
# c = 12+18 = 30
# d = 11+22 = 33
# e = 1+0 = 1
# total = 419
run_all_backends "or_patterns" "$tmp/or_patterns.glorious" "419"

cat > "$tmp/err_or_mismatch_name.glorious" << 'EOF'
enum E { A(i64), B(i64) }
fn f(e: E) -> i64 { match(e) { E::A(x) | E::B(y) => x } }
fn main() -> i64 { f(E::A(1)) }
EOF
expect_reject "or_mismatch_name" "$tmp/err_or_mismatch_name.glorious" "not bound in all patterns"

cat > "$tmp/err_or_missing_bind.glorious" << 'EOF'
fn f(o: Option<i64>) -> i64 { match(o) { Some(x) | None => x } }
fn main() -> i64 { f(Some(1)) }
EOF
expect_reject "or_missing_bind" "$tmp/err_or_missing_bind.glorious" "not bound in all patterns"

cat > "$tmp/err_or_mismatch_type.glorious" << 'EOF'
enum V { N(i64), S(String) }
fn f(v: V) -> i64 { match(v) { V::N(x) | V::S(x) => 0 } }
fn main() -> i64 { f(V::N(1)) }
EOF
expect_reject "or_mismatch_type" "$tmp/err_or_mismatch_type.glorious" "expected"

# =============================================================================
# 2. Match Guards (fallthrough, Drop/String borrow, linear Use<[1, 1]>, `is`)
# =============================================================================
echo "=== [2/6] Match Guards ==="

cat > "$tmp/match_guards.glorious" << 'EOF'
struct Ticket { val: i64 }
impl Use<[1, 1]> for Ticket {}

fn redeem(t: Ticket) -> i64 {
    let Ticket { val } = t;
    val
}

fn classify(x: i64) -> i64 {
    match(x) {
        n if n > 100 => 3,
        n if n > 10 and { n <= 100 } => 2,
        n if n > 0 => 1,
        0 => 0,
        _ => -1
    }
}

fn guard_string_fallthrough(o: Option<String>) -> usize {
    match(o) {
        Some(s) if s.len() > 4 => s.len() * 10,
        Some(s) => s.len(),
        None => 0
    }
}

fn guard_linear_fallthrough(o: Option<Ticket>) -> i64 {
    match(o) {
        Some(t) if t.val > 10 => redeem(t) * 2,
        Some(t) => redeem(t),
        None => 0
    }
}

fn guard_with_is(x: i64, flag: Option<i64>) -> i64 {
    match(x) {
        n if flag is Some(k) and { n == k } => n * 100,
        n => n
    }
}

fn main() {
    let c = classify(200) + classify(50) + classify(5) + classify(0) + classify(-9);
    let s = guard_string_fallthrough(Some(String::from("hello!")))
          + guard_string_fallthrough(Some(String::from("hi")))
          + guard_string_fallthrough(None);
    let l = guard_linear_fallthrough(Some(Ticket { val: 20 }))
          + guard_linear_fallthrough(Some(Ticket { val: 7 }))
          + guard_linear_fallthrough(None);
    let g = guard_with_is(5, Some(5)) + guard_with_is(5, Some(3)) + guard_with_is(5, None);
    println(c + (s as i64) + l + g)
}
EOF
# c = 3+2+1+0-1 = 5
# s = 60+2+0 = 62
# l = 40+7+0 = 47
# g = 500+5+5 = 510
# total = 624
run_all_backends "match_guards" "$tmp/match_guards.glorious" "624"

cat > "$tmp/err_guard_non_exhaustive.glorious" << 'EOF'
fn f(x: i64) -> i64 { match(x) { n if n > 0 => 1 } }
fn main() -> i64 { f(5) }
EOF
expect_reject "guard_non_exhaustive" "$tmp/err_guard_non_exhaustive.glorious" "do not cover every case"

cat > "$tmp/err_guard_move_binding.glorious" << 'EOF'
fn eat(s: String) -> Bool { s.len() > 0 }
fn f(o: Option<String>) -> usize {
    match(o) {
        Some(s) if eat(s) => s.len(),
        _ => 0
    }
}
fn main() -> i64 { let _ = f(Some(String::from("a"))); 0 }
EOF
expect_reject "guard_move_binding" "$tmp/err_guard_move_binding.glorious" "cannot move"

cat > "$tmp/err_guard_non_bool.glorious" << 'EOF'
fn f(x: i64) -> i64 { match(x) { n if n => 1, _ => 0 } }
fn main() -> i64 { f(5) }
EOF
expect_reject "guard_non_bool" "$tmp/err_guard_non_bool.glorious" "expected"

# =============================================================================
# 3. Inclusive Range Patterns (signed, negative, unsigned, char, combos)
# =============================================================================
echo "=== [3/6] Inclusive Range Patterns ==="

cat > "$tmp/range_patterns.glorious" << 'EOF'
fn score_i64(x: i64) -> i64 {
    match(x) {
        -10..=-1 => 1,
        0..=0 => 2,
        1..=9 => 3,
        10..=100 if x % 2 == 0 => 4,
        10..=100 => 5,
        _ => 6
    }
}

fn classify_char(c: char) -> i64 {
    match(c) {
        'a'..='z' | 'A'..='Z' | '_' => 10,
        '0'..='9' => 20,
        _ => 30
    }
}

fn score_u8(b: u8) -> i64 {
    match(b) {
        0u8..=127u8 => 1,
        128u8..=255u8 => 2,
        _ => 0
    }
}

fn main() {
    let a = score_i64(-10) + score_i64(-1) + score_i64(0) + score_i64(5) + score_i64(42) + score_i64(43) + score_i64(200);
    let b = classify_char('m') + classify_char('Z') + classify_char('_') + classify_char('7') + classify_char('!');
    let c = score_u8(0u8) + score_u8(127u8) + score_u8(128u8) + score_u8(255u8);
    let d = if('g' is 'a'..='z') { 1 } else { 0 };
    println(a + b + c + d)
}
EOF
# a = 1+1+2+3+4+5+6 = 22
# b = 10+10+10+20+30 = 80
# c = 1+1+2+2 = 6
# d = 1
# total = 109
run_all_backends "range_patterns" "$tmp/range_patterns.glorious" "109"

cat > "$tmp/err_range_inverted_int.glorious" << 'EOF'
fn f(x: i64) -> i64 { match(x) { 9..=0 => 1, _ => 0 } }
fn main() -> i64 { f(5) }
EOF
expect_reject "range_inverted_int" "$tmp/err_range_inverted_int.glorious" "lower bound"

cat > "$tmp/err_range_inverted_neg.glorious" << 'EOF'
fn f(x: i64) -> i64 { match(x) { -1..=-10 => 1, _ => 0 } }
fn main() -> i64 { f(-5) }
EOF
expect_reject "range_inverted_neg" "$tmp/err_range_inverted_neg.glorious" "lower bound"

cat > "$tmp/err_range_inverted_char.glorious" << 'EOF'
fn f(c: char) -> i64 { match(c) { 'z'..='a' => 1, _ => 0 } }
fn main() -> i64 { f('m') }
EOF
expect_reject "range_inverted_char" "$tmp/err_range_inverted_char.glorious" "lower bound"

# =============================================================================
# 4. `@` Subpattern Bindings (ranges, enums, tuples, Drop ownership, refs, `is`)
# =============================================================================
echo "=== [4/6] @ Subpattern Bindings ==="

cat > "$tmp/at_patterns.glorious" << 'EOF'
fn at_range(x: i64) -> i64 {
    match(x) {
        n @ 1..=9 => n * 2,
        n @ 10..=20 if n % 2 == 0 => n * 3,
        _ => 0
    }
}

fn at_option_copy(o: Option<i64>) -> i64 {
    match(o) {
        Some(n @ 1..=9) => n * 10,
        opt @ Some(_) => match(opt) { Some(v) => v, None => 0 },
        None => -1
    }
}

fn at_option_drop(o: Option<String>) -> usize {
    // Non-Copy Option<String>: `opt @ Some(_)` binds `opt` without double-dropping inner String!
    match(o) {
        opt @ Some(_) => match(opt) { Some(s) => s.len(), None => 0 },
        None => 0
    }
}

fn at_tuple(p: (i64, i64)) -> i64 {
    match(p) {
        whole @ (a, b) => whole.0 + whole.1 + a + b
    }
}

fn at_ref(r: &Option<i64>) -> i64 {
    match(r) {
        whole @ &Some(x) => match(whole) { Some(y) => *x + *y, None => 0 },
        _ => 0
    }
}

fn main() {
    let a = at_range(5) + at_range(12) + at_range(13);
    let b = at_option_copy(Some(4)) + at_option_copy(Some(25)) + at_option_copy(None);
    let c = at_option_drop(Some(String::from("abcd"))) as i64;
    let d = at_tuple((3, 7));
    let o = Some(9);
    let e = at_ref(&o);
    let f = if(15 is k @ 10..=20) { k } else { 0 };
    println(a + b + c + d + e + f)
}
EOF
# a = 10+36+0 = 46
# b = 40+25-1 = 64
# c = 4
# d = 3+7+3+7 = 20
# e = 18
# f = 15
# total = 167
run_all_backends "at_patterns" "$tmp/at_patterns.glorious" "167"

cat > "$tmp/err_at_noncopy_double.glorious" << 'EOF'
fn f(o: Option<String>) -> usize {
    match(o) {
        opt @ Some(s) => s.len(),
        None => 0
    }
}
fn main() -> i64 { let _ = f(Some(String::from("x"))); 0 }
EOF
expect_reject "at_noncopy_double_bind" "$tmp/err_at_noncopy_double.glorious" "cannot bind both"

# =============================================================================
# 5. Slice Patterns on `&[T]` and `&mut [T]` + Fixed `[T; N]`
# =============================================================================
echo "=== [5/6] Slice & Array Patterns ==="

cat > "$tmp/slice_patterns.glorious" << 'EOF'
fn describe(xs: &[i64]) -> i64 {
    // 100% exhaustive without `_`: covers len 0, len 1, len 2, and len >= 3!
    match(xs) {
        [] => 0,
        [x] => *x,
        [a, b] => *a * 10 + *b,
        [first, .., last] => *first * 100 + *last
    }
}

fn sum_at(xs: &[i64]) -> i64 {
    match(xs) {
        [] => 0,
        [head, tl @ ..] => *head + sum_at(tl)
    }
}

fn sum_dots(xs: &[i64]) -> i64 {
    match(xs) {
        [] => 0,
        [head, ..rest] => *head + sum_dots(rest)
    }
}

fn middle_sum(xs: &[i64]) -> i64 {
    match(xs) {
        [first, mid @ .., last] => *first + sum_at(mid) + *last,
        [x] => *x,
        [] => 0
    }
}

fn nested_slice(xs: &[i64]) -> i64 {
    match(xs) {
        [0] => 100,
        [1 | 2, ..] => 200,
        [first, ..] if *first > 50 => *first,
        [_, .., last] => *last,
        _ => -1
    }
}

fn mutate_ends(xs: &mut [i64]) {
    match(xs) {
        [first, .., last] => *first = *first + 10; *last = *last + 20,
        [only] => *only = *only + 1,
        [] => ()
    }
}

fn main() {
    let a0: [i64; 0] = [];
    let a1 = [7];
    let a2 = [3, 4];
    let a4 = [2, 5, 6, 9];
    let r1 = describe(a0.as_slice()) + describe(a1.as_slice()) + describe(a2.as_slice()) + describe(a4.as_slice());
    let r2 = sum_at(a4.as_slice()) + sum_dots(a4.as_slice());
    let r3 = middle_sum(a4.as_slice());
    let b1 = [0];
    let b2 = [2, 99];
    let b3 = [60, 1];
    let b4 = [5, 8, 12];
    let r4 = nested_slice(b1.as_slice()) + nested_slice(b2.as_slice()) + nested_slice(b3.as_slice()) + nested_slice(b4.as_slice());
    let mut m = [1, 2, 3, 4];
    mutate_ends(m.as_mut_slice());
    let [m0, m1, m2, m3] = m;
    let r5 = m0 + m1 + m2 + m3;
    let r6 = if(a2.as_slice() is [p, q]) { *p + *q } else { 0 };
    println(r1 + r2 + r3 + r4 + r5 + r6)
}
EOF
# r1 = 0 + 7 + 34 + 209 = 250
# r2 = 22 + 22 = 44
# r3 = 2 + 11 + 9 = 22
# r4 = 100 + 200 + 60 + 12 = 372
# r5 = 11 + 2 + 3 + 24 = 40
# r6 = 7
# total = 735
run_all_backends "slice_patterns" "$tmp/slice_patterns.glorious" "735"

cat > "$tmp/err_slice_missing_empty.glorious" << 'EOF'
fn head(xs: &[i64]) -> i64 { match(xs) { [x, ..] => *x } }
fn main() -> i64 { let a = [1]; head(a.as_slice()) }
EOF
expect_reject "slice_missing_empty" "$tmp/err_slice_missing_empty.glorious" "do not cover every case"

cat > "$tmp/err_slice_missing_len1.glorious" << 'EOF'
fn f(xs: &[i64]) -> i64 { match(xs) { [0] => 10, [a, b, ..] => *a + *b, [] => -1 } }
fn main() -> i64 { let a = [0]; f(a.as_slice()) }
EOF
expect_reject "slice_missing_len1" "$tmp/err_slice_missing_len1.glorious" "do not cover every case"

# =============================================================================
# 6. Combined Kitchen-Sink Stress Test (all 5 features composed together!)
# =============================================================================
echo "=== [6/6] Combined Kitchen-Sink Stress Test ==="

cat > "$tmp/patterns_combo.glorious" << 'EOF'
enum Cmd {
    Num(i64),
    Pair(i64, i64),
    Tag(char, i64),
    Empty
}

fn eval_cmd(c: Cmd) -> i64 {
    match(c) {
        Cmd::Num(n @ 0..=9) | Cmd::Pair(n @ 0..=9, 0) => n * 10,
        Cmd::Pair(a, b) if a == b => a * 100,
        Cmd::Pair(a, b) => a + b,
        Cmd::Tag('a'..='z' | 'A'..='Z', n @ 1..=50) if n % 2 == 0 => n + 1000,
        Cmd::Tag(_, n) => n,
        Cmd::Num(n) => n,
        Cmd::Empty => 0
    }
}

fn main() {
    let r = eval_cmd(Cmd::Num(7))
          + eval_cmd(Cmd::Pair(4, 0))
          + eval_cmd(Cmd::Pair(3, 3))
          + eval_cmd(Cmd::Pair(2, 5))
          + eval_cmd(Cmd::Tag('Q', 12))
          + eval_cmd(Cmd::Tag('Q', 13))
          + eval_cmd(Cmd::Num(99))
          + eval_cmd(Cmd::Empty);
    println(r)
}
EOF
# 70 + 40 + 300 + 7 + 1012 + 13 + 99 + 0 = 1541
run_all_backends "patterns_combo" "$tmp/patterns_combo.glorious" "1541"

echo ""
echo "========================================="
echo "test-patterns.sh: $passed/$total passed, $failed failed"
echo "========================================="
[ "$failed" -eq 0 ]
