#!/bin/sh
# End-to-end test suite for Glorious's `.?(@label)` operator (ordinary prelude
# `pub fn ?` + minimal dot-call parser support + identity `From<T> for T`).
#
# Verifies every positive case on BOTH:
#   1. Native LLVM backend (exact output & exit code)
#   2. C99 backend with Clang AddressSanitizer + LeakSanitizer
#      (-fsanitize=address -fno-omit-frame-pointer, detect_leaks=1)
#      confirming ZERO leaks, ZERO double-frees, ZERO UAFs on early exits
#      with live String, Vec, and custom impl Drop values!
# Plus negative compile-time rejection tests (missing From, non-Result label,
# non-Result receiver, and borrowing-escape soundness checks).
#
# Respects GLORIOUS, GLORIOUS_LIBRARY, GLORIOUS_RT, and CC environment variables.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
if [ -n "${GLORIOUS:-}" ]; then
    G="$GLORIOUS"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    G="$root/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    G=$(command -v glorious2-base)
elif command -v glorious2 >/dev/null 2>&1; then
    G=$(command -v glorious2)
else
    G="$root/build/bootstrap/glorious2"
fi
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
CC=${CC:-clang}

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi
if ! command -v "$CC" >/dev/null 2>&1; then
    echo "FAIL: C compiler not found at $CC" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-dot-try-XXXXXX")
trap 'rm -rf "$work"' EXIT

if [ ! -f "$rt" ]; then
    rt="$work/libglorious_rt.a"
    GLORIOUS2="$G" GLORIOUS_LIBRARY="$lib" sh "$root/compiler/runtime/build.sh" "$rt"
fi

export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

echo "=== Building C99 runtime with Clang ASan ==="
"$G" c --raw-rt "$root/compiler/runtime/rt.glorious" > "$work/rt.c"
"$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$work/rt.c" -o "$work/rt_asan.o"
"$CC" -c "$root/compiler/runtime/switch.S" -o "$work/switch.o"
"$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$root/compiler/runtime/abi_shims.c" -o "$work/abi_shims_asan.o"
"$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$root/compiler/runtime/intrinsics.c" -o "$work/intrinsics_asan.o"

passed=0
failed=0
total=0

run_dual_test() {
    name=$1
    src="$work/$name.glorious"
    exp="$work/$name.expect"
    total=$((total + 1))
    printf "=== [%d] %s (LLVM + C99 Clang ASan/LSan) ===\n" "$total" "$name"

    ok=1
    bin="$work/${name}_llvm"
    if ! "$G" native "$src" -o "$bin" --library "$lib" >"$work/$name.llvm.comp.out" 2>"$work/$name.llvm.comp.err"; then
        echo "FAIL [llvm compile]: $name"
        cat "$work/$name.llvm.comp.err" >&2
        ok=0
    elif ! timeout 30s "$bin" >"$work/$name.llvm.out" 2>"$work/$name.llvm.err"; then
        echo "FAIL [llvm run]: $name"
        cat "$work/$name.llvm.out" >&2
        cat "$work/$name.llvm.err" >&2
        ok=0
    elif ! diff -u "$exp" "$work/$name.llvm.out"; then
        echo "FAIL [llvm output mismatch]: $name"
        ok=0
    fi

    csrc="$work/${name}.c"
    cbin="$work/${name}_asan"
    if ! "$G" c "$src" -o "$csrc" --library "$lib" >"$work/$name.c.comp.out" 2>"$work/$name.c.comp.err"; then
        echo "FAIL [c99 codegen]: $name"
        cat "$work/$name.c.comp.err" >&2
        ok=0
    elif ! "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer \
        "$csrc" "$work/rt_asan.o" "$work/switch.o" "$work/abi_shims_asan.o" "$work/intrinsics_asan.o" \
        -lpthread -ldl -lm -o "$cbin" >"$work/$name.cc.out" 2>"$work/$name.cc.err"; then
        echo "FAIL [c99 clang-asan compile]: $name"
        cat "$work/$name.cc.err" >&2
        ok=0
    else
        set +e
        ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" \
            timeout 30s "$cbin" >"$work/$name.asan.out" 2>"$work/$name.asan.err"
        rc_asan=$?
        set -e
        if [ "$rc_asan" -ne 0 ]; then
            echo "FAIL [c99 asan/lsan rc=$rc_asan]: $name"
            cat "$work/$name.asan.out" >&2
            cat "$work/$name.asan.err" >&2
            ok=0
        elif ! diff -u "$exp" "$work/$name.asan.out"; then
            echo "FAIL [c99 asan output mismatch]: $name"
            ok=0
        fi
    fi

    if [ "$ok" -eq 1 ]; then
        echo "PASS: $name (LLVM + C99 ASan/LSan 0-leak)"
        passed=$((passed + 1))
    else
        failed=$((failed + 1))
    fi
}

run_compile_fail_test() {
    name=$1
    src="$work/$name.glorious"
    needle=$2
    total=$((total + 1))
    printf "=== [%d] %s (expect compile error: %s) ===\n" "$total" "$name" "$needle"
    if "$G" check "$src" --library "$lib" >"$work/$name.comp.out" 2>"$work/$name.comp.err"; then
        echo "FAIL [expected compile error]: $name unexpectedly succeeded"
        failed=$((failed + 1))
    elif grep -q "$needle" "$work/$name.comp.err"; then
        echo "PASS: $name (rejected as expected)"
        passed=$((passed + 1))
    else
        echo "FAIL [unexpected compile error]: $name"
        cat "$work/$name.comp.err" >&2
        failed=$((failed + 1))
    fi
}

# -----------------------------------------------------------------------------
# Test 1: Method-chaining ergonomics (`load_config`), local `String` borrow
#         through `(opt or { Err(...) }).?(@load_config).parse::<i64>().?(@load_config)`,
#         multiple `impl From<E_i> for AppError`, plus identity `From<T> for T`
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t1_config_chaining_from.glorious"
enum AppError {
    Missing(&'static str),
    BadInt(IntParseError),
    Io(String),
    Sub(i64)
}

impl From<IntParseError> for AppError {
    fn from(e: IntParseError) -> AppError { AppError::BadInt(e) }
}

struct SubError { code: i64 }
impl From<SubError> for AppError {
    fn from(e: SubError) -> AppError { AppError::Sub(e.code) }
}

fn read_to_string_mock(path: &str) -> Result<String, AppError> {
    if(path == "ok.cfg") { Ok(String::from("port=8080")) }
    else if(path == "bad.cfg") { Ok(String::from("port=notanumber")) }
    else if(path == "missing.cfg") { Ok(String::from("host=127.0.0.1")) }
    else { Err(AppError::Io(String::from("enoent:") + path)) }
}

fn find_key<'a>(text: &'a str, key: &str) -> Option<&'a str> {
    if(text == "port=8080" and { key == "port" }) { Some("8080") }
    else if(text == "port=notanumber" and { key == "port" }) { Some("notanumber") }
    else { None }
}

fn load_config(path: &str) -> Result<i64, AppError> {
    let text = read_to_string_mock(path).?(@load_config);
    let port = (find_key(text.as_str(), "port") or { Err(AppError::Missing("port")) })
        .?(@load_config)
        .parse::<i64>()
        .?(@load_config);
    Ok(port)
}

fn sub_step(fail: Bool) -> Result<i64, SubError> {
    if(fail) { Err(SubError { code: 77 }) } else { Ok(12) }
}

fn multi_from(fail_sub: Bool, s: &str) -> Result<i64, AppError> {
    let a = sub_step(fail_sub).?(@multi_from);
    let b = s.parse::<i64>().?(@multi_from);
    Ok(a + b)
}

fn show(r: Result<i64, AppError>) / {Console} {
    match(r) {
        Ok(n) => println(String::from("Ok:") + n.to_string().as_str()),
        Err(AppError::Missing(k)) => println(String::from("Missing:") + k),
        Err(AppError::BadInt(_)) => println("BadInt"),
        Err(AppError::Io(m)) => println(String::from("Io:") + m.as_str()),
        Err(AppError::Sub(c)) => println(String::from("Sub:") + c.to_string().as_str())
    }
}

fn main() {
    show(load_config("ok.cfg"));
    show(load_config("missing.cfg"));
    show(load_config("bad.cfg"));
    show(load_config("gone.cfg"));
    show(multi_from(false, "30"));
    show(multi_from(true, "30"));
    show(multi_from(false, "oops"))
}
EOF
cat << 'EOF' > "$work/t1_config_chaining_from.expect"
Ok:8080
Missing:port
BadInt
Io:enoent:gone.cfg
Ok:42
Sub:77
BadInt
EOF
run_dual_test "t1_config_chaining_from"

# -----------------------------------------------------------------------------
# Test 2: `Option<T>` propagation + `@try_blk` block scope labels (try blocks!)
#         including nested scopes jumping to inner vs outer labels
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t2_option_and_try_blocks.glorious"
use std::vec::{Vec};

struct E1 { code: i64 }
struct E2 { msg: String }
impl From<E1> for E2 {
    fn from(e: E1) -> E2 { E2 { msg: String::from("e1:") + e.code.to_string().as_str() } }
}

fn find_sum(xs: &Vec<i64>, i: usize, j: usize) -> Option<i64> {
    let a = xs.get(i).?(@find_sum);
    let b = xs.get(j).?(@find_sum);
    Some(*a + *b)
}

fn step_a(v: i64) -> Result<i64, E1> {
    if(v >= 0) { Ok(v * 2) } else { Err(E1 { code: -v }) }
}

fn step_b(v: i64) -> Result<i64, E2> {
    if(v < 100) { Ok(v + 5) } else { Err(E2 { msg: String::from("too_big") }) }
}

fn run_try_block(x: i64) -> Result<i64, E2> {
    let res: Result<i64, E2> = @try_blk {
        let a = step_a(x).?(@try_blk);
        let b = step_b(a).?(@try_blk);
        Ok(b)
    };
    res
}

fn nested_scopes(jump_outer: Bool) -> Result<i64, E2> {
    @outer: Result<i64, E2> {
        let inner: Result<i64, E1> = @inner {
            let a = step_a(if(jump_outer) { -3 } else { 4 }).?(@outer);
            let b = step_a(-9).?(@inner);
            Ok(a + b)
        };
        let fallback = match(inner) {
            Ok(v) => v,
            Err(e) => e.code * 10
        };
        Ok(fallback)
    }
}

fn main() {
    let xs = Vec::from_array([10, 20, 30]);
    println(match(find_sum(&xs, 0usize, 2usize)) { Some(n) => n, None => -1 });
    println(match(find_sum(&xs, 0usize, 9usize)) { Some(n) => n, None => -1 });
    match(run_try_block(10)) { Ok(v) => println(v), Err(e) => println(e.msg.as_str()) };
    match(run_try_block(-4)) { Ok(v) => println(v), Err(e) => println(e.msg.as_str()) };
    match(run_try_block(60)) { Ok(v) => println(v), Err(e) => println(e.msg.as_str()) };
    match(nested_scopes(false)) { Ok(v) => println(v), Err(e) => println(e.msg.as_str()) };
    match(nested_scopes(true)) { Ok(v) => println(v), Err(e) => println(e.msg.as_str()) }
}
EOF
cat << 'EOF' > "$work/t2_option_and_try_blocks.expect"
40
-1
25
e1:4
too_big
90
e1:3
EOF
run_dual_test "t2_option_and_try_blocks"

# -----------------------------------------------------------------------------
# Test 3: `.?(@label)` inside `while`, `for_n`, `match`, `if`, plus custom
#         `fn(Result<U, F>) -> ! / Eff` continuations and affine closures
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t3_control_flow_and_cont.glorious"
use std::vec::{Vec};

struct ErrCode { n: i64 }

fn sum_parsed(xs: &Vec<&'static str>) -> Result<i64, IntParseError> {
    let mut acc = 0i64;
    let mut i = 0usize;
    while({ i < xs.len() }) {
        let v = xs[i].parse::<i64>().?(@sum_parsed);
        acc = acc + v;
        i = i + 1
    };
    for(0..3usize) { k =>
        let r: Result<i64, IntParseError> = if(k == 0usize) { "1".parse::<i64>() } else { "2".parse::<i64>() };
        acc = acc + r.?(@sum_parsed)
    };
    let fin = match(acc > 0) {
        true => Ok(acc).?(@sum_parsed),
        false => "bad".parse::<i64>().?(@sum_parsed)
    };
    Ok(fin)
}

fn custom_fn_out(r: Result<i64, ErrCode>) -> Result<i64, ErrCode> {
    let out: fn(Result<i64, ErrCode>) -> ! = fn(e: Result<i64, ErrCode>) -> ! {
        return(e, @custom_fn_out)
    };
    let v = r.?(out);
    Ok(v * 3)
}

fn effectful_cont(r: Result<i64, ErrCode>) -> Result<i64, ErrCode> / {Console} {
    let v = r.?(fn(e: Result<i64, ErrCode>) -> ! / {Console} {
        println("on_err_effect");
        return(e, @effectful_cont)
    });
    Ok(v + 100)
}

fn affine_mut_cont(r: Result<i64, ErrCode>, log: &mut Vec<i64>) -> Result<i64, ErrCode> {
    let v = r.?({ e =>
        log.push(999);
        return(e, @affine_mut_cont)
    });
    log.push(v);
    Ok(v + 1)
}

fn main() {
    let good = Vec::from_array(["10", "20", "30"]);
    let bad = Vec::from_array(["10", "nope", "30"]);
    println(match(sum_parsed(&good)) { Ok(v) => v, Err(_) => -1 });
    println(match(sum_parsed(&bad)) { Ok(v) => v, Err(_) => -1 });
    println(match(custom_fn_out(Ok(7))) { Ok(v) => v, Err(e) => -e.n });
    println(match(custom_fn_out(Err(ErrCode { n: 5 }))) { Ok(v) => v, Err(e) => -e.n });
    println(match(effectful_cont(Ok(8))) { Ok(v) => v, Err(e) => -e.n });
    println(match(effectful_cont(Err(ErrCode { n: 6 }))) { Ok(v) => v, Err(e) => -e.n });
    let mut log = Vec::new();
    println(match(affine_mut_cont(Ok(41), &mut log)) { Ok(v) => v, Err(e) => -e.n });
    println(match(affine_mut_cont(Err(ErrCode { n: 9 }), &mut log)) { Ok(v) => v, Err(e) => -e.n });
    println(log.len() as i64);
    println(log[0] + log[1])
}
EOF
cat << 'EOF' > "$work/t3_control_flow_and_cont.expect"
65
-1
21
-5
108
on_err_effect
-6
42
-9
2
1040
EOF
run_dual_test "t3_control_flow_and_cont"

# -----------------------------------------------------------------------------
# Test 4: Drop-glue zero-leak verification on early exit via `.?(@label)` with
#         live `String`, `Vec<String>`, and custom `impl Drop for Spy`!
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t4_drop_glue_early_exit.glorious"
use std::vec::{Vec};

struct Spy { id: i64 }
impl Drop for Spy {
    fn drop(self: &mut Spy) {
        std::host::console(fn() { println(String::from("drop:") + self.id.to_string().as_str()) })
    }
}

struct BigErr { label: String, items: Vec<String> }
struct SmallErr { code: i64 }
impl From<SmallErr> for BigErr {
    fn from(e: SmallErr) -> BigErr {
        let mut items = Vec::new();
        items.push(String::from("converted_from_small_error_payload_1"));
        items.push(String::from("converted_from_small_error_payload_2"));
        BigErr { label: String::from("small:") + e.code.to_string().as_str(), items: items }
    }
}

fn fallible_step(fail: Bool, tag: i64) -> Result<String, SmallErr> {
    if(fail) { Err(SmallErr { code: tag }) }
    else { Ok(String::from("heap_ok_payload_that_must_not_leak")) }
}

fn early_exit_fn(fail_at: i64) -> Result<String, BigErr> {
    let s1 = Spy { id: 1 };
    let owned_str = String::from("live_heap_string_before_try_operator_0001");
    let mut owned_vec = Vec::new();
    owned_vec.push(String::from("vec_elem_heap_string_0001"));
    owned_vec.push(String::from("vec_elem_heap_string_0002"));

    let a = fallible_step(fail_at == 1, 101).?(@early_exit_fn);
    let s2 = Spy { id: 2 };
    let b = fallible_step(fail_at == 2, 202).?(@early_exit_fn);
    let _ = s1.id + s2.id;
    Ok(owned_str + ":" + a.as_str() + ":" + b.as_str() + ":" + owned_vec.len().to_string().as_str())
}

fn early_exit_scope(fail: Bool) -> Result<i64, BigErr> {
    let outer_spy = Spy { id: 10 };
    let r: Result<i64, BigErr> = @blk {
        let inner_spy = Spy { id: 20 };
        let tmp = String::from("scope_local_heap_string_must_be_freed_on_early_exit");
        let v = fallible_step(fail, 303).?(@blk);
        let len = (tmp.len() + v.len()) as i64;
        let _ = inner_spy.id;
        Ok(len)
    };
    let _ = outer_spy.id;
    r
}

fn main() {
    println("--- fn fail_at=1 ---");
    match(early_exit_fn(1)) {
        Ok(s) => println(s.as_str()),
        Err(e) => println(e.label.as_str())
    };
    println("--- fn fail_at=2 ---");
    match(early_exit_fn(2)) {
        Ok(s) => println(s.as_str()),
        Err(e) => println(e.label.as_str())
    };
    println("--- fn ok ---");
    match(early_exit_fn(0)) {
        Ok(s) => println(s.len() as i64),
        Err(e) => println(e.label.as_str())
    };
    println("--- scope fail ---");
    match(early_exit_scope(true)) {
        Ok(n) => println(n),
        Err(e) => println(e.label.as_str())
    };
    println("--- scope ok ---");
    match(early_exit_scope(false)) {
        Ok(n) => println(n),
        Err(e) => println(e.label.as_str())
    }
}
EOF
cat << 'EOF' > "$work/t4_drop_glue_early_exit.expect"
--- fn fail_at=1 ---
drop:1
small:101
--- fn fail_at=2 ---
drop:2
drop:1
small:202
--- fn ok ---
drop:2
drop:1
113
--- scope fail ---
drop:20
drop:10
small:303
--- scope ok ---
drop:20
drop:10
85
EOF
run_dual_test "t4_drop_glue_early_exit"

# -----------------------------------------------------------------------------
# Test 5 (Negative): Rejected when E1 has no `From<E1>` for E2
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t5_neg_no_from.glorious"
struct ErrA { a: i64 }
struct ErrB { b: i64 }
fn step() -> Result<i64, ErrA> { Err(ErrA { a: 1 }) }
fn caller() -> Result<i64, ErrB> {
    let x = step().?(@caller);
    Ok(x)
}
fn main() { let _ = caller(); () }
EOF
run_compile_fail_test "t5_neg_no_from" "From<ErrA>"

# -----------------------------------------------------------------------------
# Test 6 (Negative): Rejected when `@label` does not accept `Result<_, _>`
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t6_neg_bad_label.glorious"
fn step() -> Result<i64, i64> { Ok(1) }
fn not_a_result() -> i64 {
    let x = step().?(@not_a_result);
    x + 1
}
fn main() { let _ = not_a_result(); () }
EOF
run_compile_fail_test "t6_neg_bad_label" "Result"

# -----------------------------------------------------------------------------
# Test 7 (Negative): Rejected when receiver is not a `Result`
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t7_neg_non_result_recv.glorious"
fn caller() -> Result<i64, i64> {
    let x = 42.?(@caller);
    Ok(x)
}
fn main() { let _ = caller(); () }
EOF
run_compile_fail_test "t7_neg_non_result_recv" "Result"

# -----------------------------------------------------------------------------
# Test 8 (Negative soundness): Err(&local) escaping via `.?(@label)` rejected!
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t8_neg_err_borrow_escape.glorious"
fn bad<'a>() -> Result<i64, &'a str> {
    let local = String::from("dangling_err");
    let r: Result<i64, &str> = Err(local.as_str());
    let x = r.?(@bad);
    Ok(x)
}
fn main() { let _ = bad(); () }
EOF
run_compile_fail_test "t8_neg_err_borrow_escape" "E0304"

# -----------------------------------------------------------------------------
# Test 9 (Negative soundness): Unwrapped Ok(&local) escaping function rejected!
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t9_neg_ok_borrow_escape.glorious"
struct MyErr { code: i64 }
fn find_key<'a>(text: &'a str) -> Option<&'a str> { Some(text) }
fn bad<'a>() -> Result<&'a str, MyErr> {
    let local = String::from("dangling_ok");
    let s = (find_key(local.as_str()) or { Err(MyErr { code: 1 }) }).?(@bad);
    Ok(s)
}
fn main() { let _ = bad(); () }
EOF
run_compile_fail_test "t9_neg_ok_borrow_escape" "does not live long enough"

echo ""
echo "=== Dot-Try (.?(@label)) Test Suite Summary: $passed/$total passed, $failed failed ==="
[ "$failed" -eq 0 ]
