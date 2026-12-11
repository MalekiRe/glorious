#!/bin/sh
# Comprehensive CPU-only test suite for the 6 Prelude & Compiler Polish improvements:
#   1. Spread-based arbitrary-arity tuples for WritePart, Clone, Eq, Debug (0..16-tuples)
#   2. Compile-time rejection of immutable &[T] mutation (s[i] = v, &mut s[i], index_set)
#   3. Real Vec::shrink_to_fit & String::shrink_to_fit reallocation + drop safety
#   4. Exact IEEE-754 f64 & f32 decimal parsing past 19 digits, subnormals, & half-to-even ties
#   5. Pure-Glorious integer scalar methods, constants, byte conversions, & float bit helpers
#   6. Unicode case mapping (to_uppercase/to_lowercase) + ASCII-only (to_ascii_uppercase/lowercase)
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
LIB=${GLORIOUS_LIBRARY:-$root/library}
RT=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
export GLORIOUS_LIBRARY="$LIB"
export GLORIOUS_RT="$RT"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glorious-prelude-polish.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

pass=0
fail=0

run_ok() {
    name=$1
    src=$2
    bin="$tmp/$name"
    if "$G" native --library "$LIB" "$src" -o "$bin" >"$tmp/$name.build.log" 2>&1; then
        if timeout 30s "$bin" >"$tmp/$name.run.log" 2>&1; then
            echo "  PASS  $name"
            pass=$((pass + 1))
        else
            echo "  FAIL  $name (runtime failure)"
            cat "$tmp/$name.run.log"
            fail=$((fail + 1))
        fi
    else
        echo "  FAIL  $name (compile failure)"
        cat "$tmp/$name.build.log"
        fail=$((fail + 1))
    fi
}

run_compile_fail() {
    name=$1
    src=$2
    expect_pat=$3
    bin="$tmp/$name"
    if "$G" native --library "$LIB" "$src" -o "$bin" >"$tmp/$name.err.log" 2>&1; then
        echo "  FAIL  $name (unexpectedly compiled!)"
        fail=$((fail + 1))
    else
        if grep -q "$expect_pat" "$tmp/$name.err.log"; then
            echo "  PASS  $name (rejected at compile time)"
            pass=$((pass + 1))
        else
            echo "  FAIL  $name (wrong error message, expected '$expect_pat')"
            cat "$tmp/$name.err.log"
            fail=$((fail + 1))
        fi
    fi
}

echo "=== Prelude Polish Test Suite (GLORIOUS=$G) ==="

# ------------------------------------------------------------------
# 1. Spread arbitrary-arity tuples: WritePart, Clone, Eq, Debug
# ------------------------------------------------------------------
cat << 'EOF' > "$tmp/t1_spread_tuples.glorious"
fn main() / Console {
    // WritePart across 0-, 1-, 2-, 3-, 4-, 5-, 8-, and 16-tuples
    assert(String::new().as_str() == "");
    assert(String::from("only").as_str() == "only");
    assert(("a" + 2).as_str() == "a2");
    assert(("x" + "=" + 42i64).as_str() == "x=42");
    assert(("a" + "-" + "b" + "-" + 4).as_str() == "a-b-4");
    assert(("" + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8).as_str() == "12345678");
    let s16 = "a" + "b" + "c" + "d" + "e" + "f" + "g" + "h" + "i" + "j" + "k" + "l" + "m" + "n" + "o" + "p";
    assert(s16.as_str() == "abcdefghijklmnop");

    // Clone, Eq, Debug across 0-, 1-, 2-, 3-, 4-, 5-, 8-, and 16-tuples
    // (including non-Copy String, Vec, and mixed-alignment u8/u8/u64!)
    let t0 = ();
    let t1 = (42i64,);
    let t2 = (1u8, String::from("two"));
    let t3 = (1i64, 2i64, 3i64);
    let t4 = (1u8, 2u8, 3u64, String::from("four"));
    let t5 = (1i64, 2i64, 3i64, 4i64, 5i64);
    let t8 = (1i64, 2i64, 3i64, 4i64, 5i64, 6i64, 7i64, 8i64);
    let t16 = (1i64, 2i64, 3i64, 4i64, 5i64, 6i64, 7i64, 8i64, 9i64, 10i64, 11i64, 12i64, 13i64, 14i64, 15i64, 16i64);
    let tnested = ((1i64,), (2i64, 3i64), (4i64, 5i64, 6i64, 7i64));

    assert(clone(&t0) == t0);
    assert(clone(&t1) == t1);
    assert(eq(&clone(&t2), &t2));
    assert(clone(&t3) == t3);
    assert(eq(&clone(&t4), &t4));
    assert(clone(&t5) == t5);
    assert(clone(&t8) == t8);
    assert(clone(&t16) == t16);
    assert(clone(&tnested) == tnested);
    assert(not(t5 == (1i64, 2i64, 3i64, 4i64, 99i64)));
    assert(not(eq(&t4, &(1u8, 2u8, 3u64, String::from("nope")))));

    assert(format_debug(&t0).as_str() == "()");
    assert(format_debug(&t1).as_str() == "(42,)");
    assert(format_debug(&t2).as_str() == "(1, \"two\")");
    assert(format_debug(&t3).as_str() == "(1, 2, 3)");
    assert(format_debug(&t4).as_str() == "(1, 2, 3, \"four\")");
    assert(format_debug(&t5).as_str() == "(1, 2, 3, 4, 5)");
    assert(format_debug(&t8).as_str() == "(1, 2, 3, 4, 5, 6, 7, 8)");
    assert(format_debug(&t16).as_str() == "(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)");
    assert(format_debug(&tnested).as_str() == "((1,), (2, 3), (4, 5, 6, 7))");

    println("t1_ok")
}
EOF
run_ok "t1_spread_tuples" "$tmp/t1_spread_tuples.glorious"

# ------------------------------------------------------------------
# 2. Immutable &[T] mutation rejected at compile time; &[T] read & &mut [T] write work
# ------------------------------------------------------------------
cat << 'EOF' > "$tmp/t2_slice_valid.glorious"
fn read_sum(s: &[i64]) -> i64 { s[0] + s[1] + s[2] }
fn double_all(s: &mut [i64]) {
    let mut s = s;
    for(0..s.len()) { i => s[i] = s[i] * 2 }
}
fn main() / Console {
    let mut a = [10i64, 20i64, 30i64];
    assert(read_sum(&a) == 60);
    double_all(a.as_mut_slice());
    assert(read_sum(&a) == 120);
    let mut v = Vec::from_array([1i64, 2i64, 3i64]);
    let s2 = index_set(Vec::as_mut_slice(&mut v), 1, 99i64);
    assert(s2.len() == 3);
    assert(v[1] == 99);
    println("t2_ok")
}
EOF
run_ok "t2_slice_valid" "$tmp/t2_slice_valid.glorious"

cat << 'EOF' > "$tmp/t2_fail_slice_assign.glorious"
fn bad(s: &[i64]) {
    let mut s = s;
    s[0] = 42i64
}
fn main() / Console { let a = [1i64, 2i64]; bad(&a) }
EOF
run_compile_fail "t2_fail_slice_assign" "$tmp/t2_fail_slice_assign.glorious" "immutable slice"

cat << 'EOF' > "$tmp/t2_fail_slice_mut_borrow.glorious"
fn bad(s: &[i64]) -> i64 {
    let r = &mut s[0];
    *r
}
fn main() / Console { let a = [1i64, 2i64]; println(bad(&a)) }
EOF
run_compile_fail "t2_fail_slice_mut_borrow" "$tmp/t2_fail_slice_mut_borrow.glorious" "immutable slice"

cat << 'EOF' > "$tmp/t2_fail_slice_index_set.glorious"
fn bad(s: &[i64]) {
    let _ = index_set(s, 0, 42i64);
    ()
}
fn main() / Console { let a = [1i64, 2i64]; bad(&a) }
EOF
run_compile_fail "t2_fail_slice_index_set" "$tmp/t2_fail_slice_index_set.glorious" "does not implement"

# ------------------------------------------------------------------
# 3. Real Vec::shrink_to_fit & String::shrink_to_fit
# ------------------------------------------------------------------
cat << 'EOF' > "$tmp/t3_shrink_to_fit.glorious"
fn main() / Console {
    // Empty Vec with preallocated capacity -> cap becomes 0
    let mut v0: Vec<i64> = Vec::with_capacity(64);
    assert(v0.capacity() == 64 and { v0.len() == 0 });
    v0.shrink_to_fit();
    assert(v0.capacity() == 0 and { v0.len() == 0 });
    v0.push(7);
    assert(v0.len() == 1 and { v0[0] == 7 });

    // Partially filled Vec<i64> -> shrinks to exact len
    let mut v1: Vec<i64> = Vec::with_capacity(128);
    v1.push(10); v1.push(20); v1.push(30);
    assert(v1.capacity() == 128);
    v1.shrink_to_fit();
    assert(v1.capacity() == 3 and { v1.len() == 3 });
    assert(v1[0] == 10 and { v1[1] == 20 } and { v1[2] == 30 });
    // Already full -> no-op, preserves data
    v1.shrink_to_fit();
    assert(v1.capacity() == 3 and { v1[2] == 30 });
    // Clear then shrink -> cap 0
    v1.clear();
    v1.shrink_to_fit();
    assert(v1.capacity() == 0 and { v1.len() == 0 });

    // Vec<String> drop safety & heap string preservation
    let mut vs: Vec<String> = Vec::with_capacity(32);
    vs.push(String::from("this is a heap-allocated string longer than 23 bytes!"));
    vs.push(String::from("inline"));
    vs.push(String::from("another heap string that definitely exceeds twenty three bytes"));
    assert(vs.capacity() == 32);
    vs.shrink_to_fit();
    assert(vs.capacity() == 3 and { vs.len() == 3 });
    assert(vs[0].as_str() == "this is a heap-allocated string longer than 23 bytes!");
    assert(vs[1].as_str() == "inline");
    assert(vs[2].as_str() == "another heap string that definitely exceeds twenty three bytes");
    vs.clear();
    vs.shrink_to_fit();
    assert(vs.capacity() == 0 and { vs.len() == 0 });

    // String::shrink_to_fit (back to SSO <= 23 bytes, and exact heap > 23 bytes)
    let mut s_small = String::with_capacity(128);
    s_small.push_str("hello");
    assert(s_small.capacity() == 128);
    s_small.shrink_to_fit();
    assert(s_small.capacity() == 23 and { s_small.as_str() == "hello" });

    let mut s_big = String::with_capacity(256);
    s_big.push_str("012345678901234567890123456789");
    assert(s_big.capacity() == 256);
    s_big.shrink_to_fit();
    assert(s_big.capacity() == 30 and { s_big.as_str() == "012345678901234567890123456789" });

    println("t3_ok")
}
EOF
run_ok "t3_shrink_to_fit" "$tmp/t3_shrink_to_fit.glorious"

# ------------------------------------------------------------------
# 4. Exact IEEE-754 float parsing past 19 digits (f64 & f32)
# ------------------------------------------------------------------
cat << 'EOF' > "$tmp/t4_exact_float_parse.glorious"
use std::intrinsics::{f64_bits, f32_bits};
fn b64(s: &str) -> i64 {
    match(<f64 as FromStr>::from_str(s)) { Ok(x) => f64_bits(x), Err(_) => -1 }
}
fn b32(s: &str) -> i64 {
    match(<f32 as FromStr>::from_str(s)) { Ok(x) => f32_bits(x), Err(_) => -1 }
}
fn main() / Console {
    // Exact half-to-even midpoint ties past 19 digits (f64)
    // 1 + 2^-53 -> exact tie, 1.0 has even LSB -> 0x3ff0000000000000 (4607182418800017408)
    assert(b64("1.00000000000000011102230246251565404236316680908203125") == 4607182418800017408);
    // 1 + 2^-53 + eps -> rounds up -> 0x3ff0000000000001 (4607182418800017409)
    assert(b64("1.0000000000000001110223024625156540423631668090820312500000000001") == 4607182418800017409);
    // 1 + 3*2^-53 -> exact tie, odd LSB rounds up to even -> 0x3ff0000000000002 (4607182418800017410)
    assert(b64("1.00000000000000033306690738754696212708950042724609375") == 4607182418800017410);
    // 0.5 + 2^-54 exact tie vs slightly above
    assert(b64("0.500000000000000055511151231257827021181583404541015625") == 4602678819172646912);
    assert(b64("0.5000000000000000555111512312578270211815834045410156251") == 4602678819172646913);
    // 0.5000000000000000000000000001 -> 0.5
    assert(b64("0.5000000000000000000000000001") == 4602678819172646912);

    // Subnormal/normal boundary & extreme exponents
    assert(b64("2.2250738585072011e-308") == 4503599627370495);  // largest subnormal
    assert(b64("2.2250738585072012e-308") == 4503599627370496);  // smallest normal
    assert(b64("5e-324") == 1);                                  // smallest positive subnormal
    assert(b64("1e-323") == 2);
    assert(b64("2.4e-324") == 0);
    assert(b64("-2.4e-324") == -9223372036854775808);
    assert(b64("1.7976931348623157e308") == 9218868437227405311); // f64::MAX
    assert(b64("1.7976931348623159e308") == 9218868437227405312); // +inf
    assert(b64("1e308") == 9214871658872686752);
    assert(b64("1e500") == 9218868437227405312);
    assert(b64("1e-500") == 0);
    // Exact 2^-1075 (767 significant digits: half smallest subnormal -> rounds to even 0) vs +eps -> 1
    let half_min_sub = "2.4703282292062327208828439643411068618252990130716238221279284125033775363510437593264991818081799618989828234772285886546332835517796989819938739800539093906315035659515570226392290858392449105184435931802849936536152500319370457678249219365623669863658480757001585769269903706311928279558551332927834338409351978015531246597263579574622766465272827220056374006485499977096599470454020828166226237857393450736339007967761930577506740176324673600968951340535537458516661134223766678604162159680461914467291840300530057530849048765391711386591646239524912623653881879636239373280423891018672348497668235089863388587925628302755995657524455507255189313690836254779186948667994968324049705821028513185451396213837722826145437693412532098591327667236328125e-324";
    assert(b64(half_min_sub) == 0);
    let above_half_min_sub = "2.470328229206232720882843964341106861825299013071623822127928412503377536351043759326499181808179961898982823477228588654633283551779698981993873980053909390631503565951557022639229085839244910518443593180284993653615250031937045767824921936562366986365848075700158576926990370631192827955855133292783433840935197801553124659726357957462276646527282722005637400648549997709659947045402082816622623785739345073633900796776193057750674017632467360096895134053553745851666113422376667860416215968046191446729184030053005753084904876539171138659164623952491262365388187963623937328042389101867234849766823508986338858792562830275599565752445550725518931369083625477918694866799496832404970582102851318545139621383772282614543769341253209859132766723632812500001e-324";
    assert(b64(above_half_min_sub) == 1);

    // Special values & errors
    assert(b64("inf") == 9218868437227405312);
    assert(b64("-inf") == -4503599627370496);
    assert(b64("+Infinity") == 9218868437227405312);
    assert(b64("NaN") == 9221120237041090560);
    assert(b64("-0.0") == -9223372036854775808);
    assert(<f64 as FromStr>::from_str("").is_err());
    assert(<f64 as FromStr>::from_str("abc").is_err());
    assert(<f64 as FromStr>::from_str("1e").is_err());
    assert(<f64 as FromStr>::from_str("1.5x").is_err());

    // Exact f32 single-rounding (no f64 double-rounding!)
    assert(b32("16777217.0") == 1266679808);
    assert(b32("16777217.000000000000000000001") == 1266679809);
    assert(b32("1.000000059604644775390625") == 1065353216);
    assert(b32("1.000000059604644775390625000000001") == 1065353217);
    assert(b32("1.4e-45") == 1);
    assert(b32("3.4028234e38") == 2139095039);

    println("t4_ok")
}
EOF
run_ok "t4_exact_float_parse" "$tmp/t4_exact_float_parse.glorious"

# ------------------------------------------------------------------
# 5. Pure-Glorious integer scalar methods, constants, & float bit helpers
# ------------------------------------------------------------------
cat << 'EOF' > "$tmp/t5_integer_scalars.glorious"
fn main() / Console {
    // Constants
    assert(i8::MIN == -128i8 and { i8::MAX == 127i8 } and { i8::BITS == 8u32 });
    assert(u8::MIN == 0u8 and { u8::MAX == 255u8 } and { u8::BITS == 8u32 });
    assert(i32::MIN == -2147483648i32 and { i32::MAX == 2147483647i32 } and { i32::BITS == 32u32 });
    assert(u64::BITS == 64u32 and { u128::BITS == 128u32 });

    // Checked / wrapping / saturating arithmetic
    assert(i32::checked_add(2147483647i32, 1i32).is_none());
    assert(i32::checked_add(10i32, 32i32) == Some(42i32));
    assert(i32::checked_div(10i32, 0i32).is_none());
    assert(i32::checked_div(i32::MIN, -1i32).is_none());
    assert(u8::wrapping_add(250u8, 10u8) == 4u8);
    assert(u8::wrapping_sub(3u8, 5u8) == 254u8);
    assert(i8::saturating_add(100i8, 50i8) == 127i8);
    assert(i8::saturating_sub(-100i8, 50i8) == -128i8);
    assert(u16::saturating_sub(5u16, 10u16) == 0u16);

    // Bit operations & endian bytes
    assert(u64::count_ones(0xF0F0u64) == 8u32);
    assert(u32::leading_zeros(1u32) == 31u32);
    assert(u32::trailing_zeros(16u32) == 4u32);
    assert(u128::leading_zeros(1u128) == 127u32);
    assert(u16::swap_bytes(0x1234u16) == 0x3412u16);
    assert(u32::rotate_left(0x80000001u32, 1u32) == 3u32);
    assert(u32::is_power_of_two(64u32) and { not(u32::is_power_of_two(63u32)) });
    assert(u32::checked_next_power_of_two(33u32) == Some(64u32));
    let be = u32::to_be_bytes(0x01020304u32);
    assert(be[0] == 1u8 and { be[1] == 2u8 } and { be[2] == 3u8 } and { be[3] == 4u8 });
    assert(u32::from_be_bytes(be) == 0x01020304u32);
    let le = u32::to_le_bytes(0x01020304u32);
    assert(le[0] == 4u8 and { le[3] == 1u8 });
    assert(u32::from_le_bytes(le) == 0x01020304u32);

    // Signed/unsigned casts, abs_diff, radix parse, and float methods using u128/i64 helpers
    assert(i32::abs(-42i32) == 42i32);
    assert(i8::unsigned_abs(-128i8) == 128u8);
    assert(i8::abs_diff(-10i8, 20i8) == 30u8);
    assert(i64::cast_unsigned(-1i64) == 18446744073709551615u64);
    assert(u64::cast_signed(18446744073709551615u64) == -1i64);
    assert(u32::from_str_radix("ff", 16u32).unwrap() == 255u32);
    assert(<i64 as FromStr>::from_str("-123456").unwrap() == -123456i64);
    assert(f64::to_bits(1.0) == 4607182418800017408u64);
    assert(f64::from_bits(4607182418800017408u64) == 1.0);
    assert(f64::mul_add(2.0, 3.0, 4.0) == 10.0);

    println("t5_ok")
}
EOF
run_ok "t5_integer_scalars" "$tmp/t5_integer_scalars.glorious"

# ------------------------------------------------------------------
# 6. Unicode case mapping & explicit ASCII case mapping
# ------------------------------------------------------------------
cat << 'EOF' > "$tmp/t6_unicode_case.glorious"
fn main() / Console {
    // Latin-1 Supplement (French, German, Spanish, Nordic)
    assert("café".to_uppercase().as_str() == "CAFÉ");
    assert("CAFÉ".to_lowercase().as_str() == "café");
    assert("über naïve résumé".to_uppercase().as_str() == "ÜBER NAÏVE RÉSUMÉ");
    assert("ÜBER NAÏVE RÉSUMÉ".to_lowercase().as_str() == "über naïve résumé");
    assert("Straße".to_uppercase().as_str() == "STRASSE");
    assert("Straße".to_lowercase().as_str() == "straße");
    assert("STRASSE".to_lowercase().as_str() == "strasse");
    assert("GROẞ".to_lowercase().as_str() == "groß");

    // Latin Extended-A (Polish, Czech, etc.)
    assert("zażółć gęślą jaźń".to_uppercase().as_str() == "ZAŻÓŁĆ GĘŚLĄ JAŹŃ");
    assert("ZAŻÓŁĆ GĘŚLĄ JAŹŃ".to_lowercase().as_str() == "zażółć gęślą jaźń");

    // Greek
    assert("Ελλάδα".to_uppercase().as_str() == "ΕΛΛΆΔΑ");
    assert("ΕΛΛΆΔΑ".to_lowercase().as_str() == "ελλάδα");
    assert("αβγδεζηθικλμνξοπρστυφχψω".to_uppercase().as_str() == "ΑΒΓΔΕΖΗΘΙΚΛΜΝΞΟΠΡΣΤΥΦΧΨΩ");

    // Cyrillic
    assert("Привет".to_uppercase().as_str() == "ПРИВЕТ");
    assert("ПРИВЕТ".to_lowercase().as_str() == "привет");
    assert("ёжик".to_uppercase().as_str() == "ЁЖИК");
    assert("ЁЖИК".to_lowercase().as_str() == "ёжик");

    // Explicit ASCII-only mapping leaves non-ASCII bytes unchanged
    assert("café".to_ascii_uppercase().as_str() == "CAFé");
    assert("CAFÉ".to_ascii_lowercase().as_str() == "cafÉ");
    assert("Straße".to_ascii_uppercase().as_str() == "STRAßE");

    // Pure ASCII fast path
    assert("Hello, World! 123".to_uppercase().as_str() == "HELLO, WORLD! 123");
    assert("Hello, World! 123".to_lowercase().as_str() == "hello, world! 123");
    assert("".to_uppercase().as_str() == "");
    assert("".to_lowercase().as_str() == "");

    println("t6_ok")
}
EOF
run_ok "t6_unicode_case" "$tmp/t6_unicode_case.glorious"

echo "=== Prelude Polish Summary: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
