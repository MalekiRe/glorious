#!/bin/bash
# End-to-end CI Regression Suite for Round-2 Codegen Soundness & ICE Fixes:
#   - R2-P0-8: Algebraic effect ops returning `-> !` (no uninit fn-ptr call / SIGSEGV)
#   - R2-P0-9: Rust-style saturating float-to-int `as` casts (0 LLVM SIGSEGV, 0 UBSan,
#              bit-identical across Native LLVM, C99 Clang ASan+UBSan+LSan, and x86-64)
#   - R2-P0-10: Huge const-generic fixed arrays rejected cleanly with E0502 (0 SIGABRT)
#   - R2-P1-4: Never-type `!` operands in binary/unary/as/index/method/field exprs (0 E0503)
set -euo pipefail

export SKIP_GPU=1
root=$(cd "$(dirname "$0")/../.." && pwd)
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
if [ ! -x "$G" ] && [ -x /home/malek/.local/bin/glorious2-base ]; then
    G=/home/malek/.local/bin/glorious2-base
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

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-r2-codegen-XXXXXX")
trap 'rm -rf "$work"' EXIT

if [ ! -f "$rt" ]; then
    rt="$work/libglorious_rt.a"
    GLORIOUS2="$G" GLORIOUS_LIBRARY="$lib" sh "$root/compiler/runtime/build.sh" "$rt"
fi

export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

echo "=== Building C99 runtime with Clang ASan + UBSan ==="
"$G" c --raw-rt "$root/compiler/runtime/rt.glorious" --library "$lib" > "$work/rt.c"
"$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer -c "$work/rt.c" -o "$work/rt_san.o"
"$CC" -c "$root/compiler/runtime/switch.S" -o "$work/switch.o"
"$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer -c "$root/compiler/runtime/abi_shims.c" -o "$work/abi_shims_san.o"
"$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer -c "$root/compiler/runtime/intrinsics.c" -o "$work/intrinsics_san.o"

llvm_pass=0
llvm_fail=0
san_pass=0
san_fail=0
x86_pass=0
x86_fail=0
neg_pass=0
neg_fail=0
total=0

run_case() {
    name=$1
    src="$work/$name.glorious"
    exp="$work/$name.expect"
    total=$((total + 1))

    # 1. Native LLVM
    bin="$work/${name}_llvm"
    if ! "$G" native "$src" -o "$bin" --library "$lib" >"$work/$name.llvm.comp.out" 2>"$work/$name.llvm.comp.err"; then
        echo "FAIL [llvm compile]: $name"
        cat "$work/$name.llvm.comp.err" >&2
        llvm_fail=$((llvm_fail + 1))
    else
        if ! timeout 30s "$bin" >"$work/$name.llvm.out" 2>"$work/$name.llvm.err"; then
            echo "FAIL [llvm run]: $name"
            cat "$work/$name.llvm.out" >&2
            cat "$work/$name.llvm.err" >&2
            llvm_fail=$((llvm_fail + 1))
        elif ! diff -u "$exp" "$work/$name.llvm.out"; then
            echo "FAIL [llvm output mismatch]: $name"
            llvm_fail=$((llvm_fail + 1))
        else
            llvm_pass=$((llvm_pass + 1))
        fi
    fi

    # 2. C99 + Clang ASan + UBSan + LSan
    csrc="$work/${name}.c"
    cbin="$work/${name}_san"
    if ! "$G" c "$src" -o "$csrc" --library "$lib" >"$work/$name.c.comp.out" 2>"$work/$name.c.comp.err"; then
        echo "FAIL [c99 codegen]: $name"
        cat "$work/$name.c.comp.err" >&2
        san_fail=$((san_fail + 1))
    elif ! "$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer \
        "$csrc" "$work/rt_san.o" "$work/switch.o" "$work/abi_shims_san.o" "$work/intrinsics_san.o" \
        -lpthread -ldl -lm -o "$cbin" >"$work/$name.cc.out" 2>"$work/$name.cc.err"; then
        echo "FAIL [c99 clang-asan+ubsan compile]: $name"
        cat "$work/$name.cc.err" >&2
        san_fail=$((san_fail + 1))
    else
        set +e
        ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" \
        UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1" \
            timeout 30s "$cbin" >"$work/$name.san.out" 2>"$work/$name.san.err"
        rc_san=$?
        set -e
        if [ "$rc_san" != 0 ] || grep -qE "ERROR: AddressSanitizer|ERROR: LeakSanitizer|SUMMARY: AddressSanitizer|runtime error:|SUMMARY: UndefinedBehaviorSanitizer" "$work/$name.san.err"; then
            echo "FAIL [c99 asan+ubsan+lsan rc=$rc_san]: $name"
            cat "$work/$name.san.err" >&2
            san_fail=$((san_fail + 1))
        elif ! diff -u "$exp" "$work/$name.san.out"; then
            echo "FAIL [c99 asan+ubsan output mismatch]: $name"
            san_fail=$((san_fail + 1))
        else
            san_pass=$((san_pass + 1))
        fi
    fi

    # 3. Direct x86-64
    xobj="$work/${name}.o"
    xbin="$work/${name}_x86"
    if ! "$G" x86 "$src" -o "$xobj" --library "$lib" >"$work/$name.x86.comp.out" 2>"$work/$name.x86.comp.err"; then
        echo "FAIL [x86 codegen]: $name"
        cat "$work/$name.x86.comp.err" >&2
        x86_fail=$((x86_fail + 1))
    elif ! "$CC" "$xobj" "$rt" -lpthread -ldl -lm -o "$xbin" >"$work/$name.x86l.out" 2>"$work/$name.x86l.err"; then
        echo "FAIL [x86 link]: $name"
        cat "$work/$name.x86l.err" >&2
        x86_fail=$((x86_fail + 1))
    else
        if ! timeout 30s "$xbin" >"$work/$name.x86.out" 2>"$work/$name.x86.err"; then
            echo "FAIL [x86 run]: $name"
            cat "$work/$name.x86.out" >&2
            cat "$work/$name.x86.err" >&2
            x86_fail=$((x86_fail + 1))
        elif ! diff -u "$exp" "$work/$name.x86.out"; then
            echo "FAIL [x86 output mismatch]: $name"
            x86_fail=$((x86_fail + 1))
        else
            x86_pass=$((x86_pass + 1))
        fi
    fi

    echo "  done: $name"
}

run_reject_e0502() {
    name=$1
    src="$work/$name.glorious"
    for mode in native c; do
        out="$work/${name}_${mode}.out"
        set +e
        ulimit -c 0
        timeout 30s "$G" "$mode" "$src" -o "$out" --library "$lib" >"$work/${name}_${mode}.stdout" 2>"$work/${name}_${mode}.stderr"
        rc=$?
        set -e
        if [ "$rc" -eq 0 ]; then
            echo "FAIL [reject $mode]: $name unexpectedly compiled (rc=0)" >&2
            neg_fail=$((neg_fail + 1))
        elif [ "$rc" -ge 128 ]; then
            echo "FAIL [reject $mode]: $name crashed compiler with signal rc=$rc" >&2
            cat "$work/${name}_${mode}.stderr" >&2
            neg_fail=$((neg_fail + 1))
        elif ! grep -qE "E0502|E0200" "$work/${name}_${mode}.stderr"; then
            echo "FAIL [reject $mode]: $name did not emit E0502/E0200 (rc=$rc)" >&2
            cat "$work/${name}_${mode}.stderr" >&2
            neg_fail=$((neg_fail + 1))
        else
            neg_pass=$((neg_pass + 1))
        fi
    done
    echo "  done [reject E0502]: $name"
}

# ============================================================================
# 1. R2-P0-8: Algebraic effect ops returning `-> !`
# ============================================================================

cat > "$work/r2_p0_8_bail_basic.glorious" << 'EOF'
effect Bail { bail() -> ! }

fn work(flag: Bool) -> i64 / Bail + Console {
    let s = String::from("hello-heap-0123456789-bail-drop");
    defer { println("deferred") };
    if(flag) { bail() };
    s.len() as i64
}

fn main() / Console {
    let r1 = handle work(true) { bail(_k) => 42 };
    let r2 = handle work(false) { bail(_k) => 99 };
    let cap = 100i64;
    let r3 = handle work(true) { bail() => cap + 7 };
    let r4 = handle work(true) { bail(k) => let _ = k; cap + 23 };
    println(r1);
    println(r2);
    println(r3);
    println(r4)
}
EOF
cat > "$work/r2_p0_8_bail_basic.expect" << 'EOF'
deferred
deferred
deferred
deferred
42
31
107
123
EOF
run_case r2_p0_8_bail_basic

cat > "$work/r2_p0_8_abort_args_and_str.glorious" << 'EOF'
use std::boxed::Box;

effect Abort { abort_with(i64) -> ! }
effect AbortStr { abort_str(&'static str) -> ! }

fn run_abort(x: i64) -> i64 / Abort {
    let b = Box::new(String::from("boxed-heap-string-cleaned-on-abort"));
    if(x < 0) { abort_with(x * -10) };
    (b.as_ref().len() as i64) + x
}

fn run_abort_str(bad: Bool) -> i64 / AbortStr {
    let s = String::from("owned-string-cleaned-on-abort-str");
    if(bad) { abort_str("boom-static-msg") };
    s.len() as i64
}

fn main() / Console {
    let bias = 5i64;
    let a1 = handle run_abort(-7) { abort_with(v, _k) => v + bias };
    let a2 = handle run_abort(-3) { abort_with(v) => v + bias };
    let a3 = handle run_abort(2) { abort_with(v, _k) => v };
    let b1 = handle run_abort_str(true) { abort_str(m, _k) => println(m); 11 };
    let b2 = handle run_abort_str(true) { abort_str(m) => println(m); 22 };
    let b3 = handle run_abort_str(false) { abort_str(m, _k) => println(m); 33 };
    println(a1);
    println(a2);
    println(a3);
    println(b1);
    println(b2);
    println(b3)
}
EOF
cat > "$work/r2_p0_8_abort_args_and_str.expect" << 'EOF'
boom-static-msg
boom-static-msg
75
35
36
11
22
33
EOF
run_case r2_p0_8_abort_args_and_str

cat > "$work/r2_p0_8_std_fail_and_mixed_fiber.glorious" << 'EOF'
use std::value::{Fail, fail};

effect Ask { ask() -> i64 }
effect Bail { bail() -> ! }

fn compute_fail(x: i64) -> i64 / Fail<String> {
    let tmp = String::from("temp-buffer-dropped-on-fail");
    if(x == 0) { fail(String::from("zero-err")) };
    (tmp.len() as i64) + x
}

fn mixed_work() -> i64 / Ask + Bail {
    let s = String::from("fiber-owned-string-dropped-on-bail");
    let a = ask();
    let b = ask();
    if(a + b > 5) { bail() };
    (s.len() as i64) + a + b
}

fn main() / Console {
    let f1 = handle compute_fail(0) { fail(e) => println(e.as_str()); -1 };
    let f2 = handle compute_fail(0) { fail(e, _k) => println(e.as_str()); -2 };
    let f3 = handle compute_fail(10) { fail(e, _k) => println(e.as_str()); -3 };
    let m1 = handle mixed_work() {
        ask(k) => k(4),
        bail(_k) => 777
    };
    let m2 = handle mixed_work() {
        ask(k) => k(2),
        bail() => 888
    };
    println(f1);
    println(f2);
    println(f3);
    println(m1);
    println(m2)
}
EOF
cat > "$work/r2_p0_8_std_fail_and_mixed_fiber.expect" << 'EOF'
zero-err
zero-err
-1
-2
37
777
38
EOF
run_case r2_p0_8_std_fail_and_mixed_fiber

# ============================================================================
# 2. R2-P0-9: Saturating float-to-int `as` conversions
# ============================================================================

cat > "$work/r2_p0_9_f64_signed.glorious" << 'EOF'
fn check_f64_signed(x: f64) / Console {
    println(x as i8);
    println(x as i16);
    println(x as i32);
    println(x as i64)
}

fn main() / Console {
    let z = 0.0f64;
    let one = 1.0f64;
    let nan = z / z;
    let pinf = one / z;
    let ninf = (0.0f64 - one) / z;
    let big = 1.0e30f64;
    let nbig = -1.0e30f64;
    let p2_63 = 9223372036854775808.0f64;
    let n2_63 = -9223372036854775808.0f64;
    let just_below_63 = 9223372036854774784.0f64;
    check_f64_signed(nan);
    check_f64_signed(pinf);
    check_f64_signed(ninf);
    check_f64_signed(big);
    check_f64_signed(nbig);
    check_f64_signed(0.0f64);
    check_f64_signed(-0.0f64);
    check_f64_signed(42.9f64);
    check_f64_signed(-42.9f64);
    check_f64_signed(127.9f64);
    check_f64_signed(-128.9f64);
    check_f64_signed(2147483648.0f64);
    check_f64_signed(-2147483648.0f64);
    check_f64_signed(p2_63);
    check_f64_signed(n2_63);
    check_f64_signed(just_below_63)
}
EOF
cat > "$work/r2_p0_9_f64_signed.expect" << 'EOF'
0
0
0
0
127
32767
2147483647
9223372036854775807
-128
-32768
-2147483648
-9223372036854775808
127
32767
2147483647
9223372036854775807
-128
-32768
-2147483648
-9223372036854775808
0
0
0
0
0
0
0
0
42
42
42
42
-42
-42
-42
-42
127
127
127
127
-128
-128
-128
-128
127
32767
2147483647
2147483648
-128
-32768
-2147483648
-2147483648
127
32767
2147483647
9223372036854775807
-128
-32768
-2147483648
-9223372036854775808
127
32767
2147483647
9223372036854774784
EOF
run_case r2_p0_9_f64_signed

cat > "$work/r2_p0_9_f64_unsigned.glorious" << 'EOF'
fn check_f64_unsigned(x: f64) / Console {
    println(x as u8);
    println(x as u16);
    println(x as u32);
    println(x as u64);
    println(x as usize)
}

fn main() / Console {
    let z = 0.0f64;
    let one = 1.0f64;
    let nan = z / z;
    let pinf = one / z;
    let ninf = (0.0f64 - one) / z;
    check_f64_unsigned(nan);
    check_f64_unsigned(pinf);
    check_f64_unsigned(ninf);
    check_f64_unsigned(-5.0f64);
    check_f64_unsigned(-0.9f64);
    check_f64_unsigned(-0.0f64);
    check_f64_unsigned(0.0f64);
    check_f64_unsigned(0.9f64);
    check_f64_unsigned(255.9f64);
    check_f64_unsigned(1.0e19f64);
    check_f64_unsigned(18446744073709549568.0f64);
    check_f64_unsigned(18446744073709551616.0f64);
    check_f64_unsigned(1.0e30f64)
}
EOF
cat > "$work/r2_p0_9_f64_unsigned.expect" << 'EOF'
0
0
0
0
0
255
65535
4294967295
18446744073709551615
18446744073709551615
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
255
255
255
255
255
255
65535
4294967295
10000000000000000000
10000000000000000000
255
65535
4294967295
18446744073709549568
18446744073709549568
255
65535
4294967295
18446744073709551615
18446744073709551615
255
65535
4294967295
18446744073709551615
18446744073709551615
EOF
run_case r2_p0_9_f64_unsigned

cat > "$work/r2_p0_9_f32_all.glorious" << 'EOF'
fn check_f32(x: f32) / Console {
    println(x as i8);
    println(x as i32);
    println(x as i64);
    println(x as u8);
    println(x as u32);
    println(x as u64)
}

fn main() / Console {
    let z = 0.0f32;
    let one = 1.0f32;
    let nan = z / z;
    let pinf = one / z;
    let ninf = (0.0f32 - one) / z;
    check_f32(nan);
    check_f32(pinf);
    check_f32(ninf);
    check_f32(1.0e30f32);
    check_f32(-1.0e30f32);
    check_f32(-5.0f32);
    check_f32(0.0f32);
    check_f32(-0.0f32);
    check_f32(2147483648.0f32);
    check_f32(-2147483648.0f32);
    check_f32(9223372036854775808.0f32);
    check_f32(18446744073709551616.0f32);
    check_f32(37.75f32)
}
EOF
cat > "$work/r2_p0_9_f32_all.expect" << 'EOF'
0
0
0
0
0
0
127
2147483647
9223372036854775807
255
4294967295
18446744073709551615
-128
-2147483648
-9223372036854775808
0
0
0
127
2147483647
9223372036854775807
255
4294967295
18446744073709551615
-128
-2147483648
-9223372036854775808
0
0
0
-5
-5
-5
0
0
0
0
0
0
0
0
0
0
0
0
0
0
0
127
2147483647
2147483648
255
2147483648
2147483648
-128
-2147483648
-2147483648
0
0
0
127
2147483647
9223372036854775807
255
4294967295
9223372036854775808
127
2147483647
9223372036854775807
255
4294967295
18446744073709551615
37
37
37
37
37
37
EOF
run_case r2_p0_9_f32_all

# ============================================================================
# 3. R2-P0-10: Huge const-generic fixed arrays rejected cleanly with E0502
# ============================================================================

cat > "$work/r2_p0_10_huge_const_arr.glorious" << 'EOF'
fn f<const N: usize>() -> [i64; N] { [0; N] }
fn main() -> i64 { let _ = f::<999999999999>(); 0 }
EOF
run_reject_e0502 r2_p0_10_huge_const_arr

cat > "$work/r2_p0_10_nested_huge_arr.glorious" << 'EOF'
fn f<const N: usize>() -> [[i64; N]; N] { [[0; N]; N] }
fn main() -> i64 { let _ = f::<65536>(); 0 }
EOF
run_reject_e0502 r2_p0_10_nested_huge_arr

cat > "$work/r2_p0_10_valid_const.glorious" << 'EOF'
fn scalar_const<const N: usize>() -> usize { N }
fn make_small<const N: usize>() -> [i64; N] { [7; N] }
fn main() / Console {
    let a = make_small::<8>();
    println(a[0] + a[7]);
    println(scalar_const::<999999999999>())
}
EOF
cat > "$work/r2_p0_10_valid_const.expect" << 'EOF'
14
999999999999
EOF
run_case r2_p0_10_valid_const

# ============================================================================
# 4. R2-P1-4: Never-type `!` operands in binary/unary/as/index/method/field
# ============================================================================

cat > "$work/r2_p1_4_never_ops.glorious" << 'EOF'
effect Bail { bail() -> ! }

fn die() -> ! { abort("unreachable") }

fn ret_plus_one() -> i64 {
    return(42, @ret_plus_one) + 1
}

fn one_plus_ret() -> i64 {
    1 + return(43, @one_plus_ret)
}

fn neg_ret() -> i64 {
    -return(44, @neg_ret)
}

fn bail_in_ops() -> i64 / Bail {
    let _a: i64 = bail() + 1;
    0
}

fn dead_never_branches(cond: Bool) -> i64 {
    let a: i64 = if(cond) { die() + 1 } else { 10 };
    let b: i64 = if(cond) { 1 + die() } else { 20 };
    let c: i64 = if(cond) { -die() } else { 30 };
    let d: Bool = if(cond) { die() == 0 } else { true };
    let e: i64 = if(cond) { die() * 2 - 3 } else { 40 };
    let f: i64 = if(cond) { (die() + 1) + 2 } else { 50 };
    a + b + c + e + f + (if(d) { 1 } else { 0 })
}

fn main() / Console {
    println(dead_never_branches(false));
    println(ret_plus_one());
    println(one_plus_ret());
    println(neg_ret());
    let r = handle bail_in_ops() { bail(_k) => 99 };
    println(r)
}
EOF
cat > "$work/r2_p1_4_never_ops.expect" << 'EOF'
151
42
43
44
99
EOF
run_case r2_p1_4_never_ops

echo ""
echo "=== R2 Codegen Summary ==="
echo "  Native LLVM:           $llvm_pass / $total passed ($llvm_fail failed)"
echo "  C99 ASan+UBSan+LSan:   $san_pass / $total passed ($san_fail failed)"
echo "  Direct x86-64:         $x86_pass / $total passed ($x86_fail failed)"
echo "  Clean E0502 rejects:   $neg_pass / $((neg_pass + neg_fail)) passed ($neg_fail failed)"

if [ "$llvm_fail" -ne 0 ] || [ "$san_fail" -ne 0 ] || [ "$x86_fail" -ne 0 ] || [ "$neg_fail" -ne 0 ]; then
    exit 1
fi
echo "ALL R2 CODEGEN REGRESSION TESTS PASSED!"
