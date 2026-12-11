#!/bin/sh
# Regression test suite for Compiler, WGSL, Reflect, Comptime, Borrow-Checker & Runtime-Leak fixes.
# Strictly CPU-only (zero GPU execution).
#
# Usage:
#   GLORIOUS=/tmp/g2-fix-comp sh tests/ci/test-audit-compiler.sh
set -eu
ulimit -c 0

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
if [ ! -x "$G" ]; then
    echo "test-audit-compiler.sh: compiler not found at $G (set GLORIOUS=...)" >&2
    exit 1
fi

export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/g2-audit-comp.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

pass=0
fail=0

ok() {
    pass=$((pass + 1))
    printf '  [PASS] %s\n' "$1"
}

bad() {
    fail=$((fail + 1))
    printf '  [FAIL] %s: %s\n' "$1" "$2" >&2
}

run_cpu() {
    nice -n 19 ionice -c 3 timeout 30s "$@"
}

echo "=== [1/7] program_fingerprint distinguishes a+b vs a-b & std::hot FNV-1a ==="
mkdir -p "$tmp/fp_cache"
cat > "$tmp/fp_prog.glorious" <<'EOF'
fn calc(a: i64, b: i64) -> i64 { a + b }
fn main() / {Console} {
    let x = calc(10, 3);
    println(x)
}
EOF
if GLORIOUS_BACKEND=x86 GLORIOUS_CACHE_DIR="$tmp/fp_cache" XDG_CACHE_HOME="$tmp/fp_cache" run_cpu "$G" native "$tmp/fp_prog.glorious" -o "$tmp/fp_bin1" >"$tmp/fp1.log" 2>&1; then
    out1=$(timeout 10s "$tmp/fp_bin1")
    if [ "$out1" = "13" ]; then
        ok "t1a_x86_cache_add_13"
    else
        bad "t1a_x86_cache_add_13" "expected 13, got '$out1'"
    fi
else
    bad "t1a_x86_cache_add_13" "$(cat "$tmp/fp1.log")"
fi

cat > "$tmp/fp_prog.glorious" <<'EOF'
fn calc(a: i64, b: i64) -> i64 { a - b }
fn main() / {Console} {
    let x = calc(10, 3);
    println(x)
}
EOF
if GLORIOUS_BACKEND=x86 GLORIOUS_CACHE_DIR="$tmp/fp_cache" XDG_CACHE_HOME="$tmp/fp_cache" run_cpu "$G" native "$tmp/fp_prog.glorious" -o "$tmp/fp_bin2" >"$tmp/fp2.log" 2>&1; then
    out2=$(timeout 10s "$tmp/fp_bin2")
    if [ "$out2" = "7" ]; then
        ok "t1b_x86_cache_invalidates_sub_7"
    else
        bad "t1b_x86_cache_invalidates_sub_7" "expected 7 (cache stale?), got '$out2'"
    fi
else
    bad "t1b_x86_cache_invalidates_sub_7" "$(cat "$tmp/fp2.log")"
fi

# Verify std::hot::ext_field_key uses true 64-bit FNV-1a offset basis (0xcbf29ce484222325).
cat > "$tmp/hot_fnv.glorious" <<'EOF'
use std::hot::{ext_field_key};
fn main() / {Console} {
    let k = ext_field_key("A", "b");
    println(k)
}
EOF
expected_fnv=$(python3 -c '
h = 0xcbf29ce484222325
for b in b"A.b":
    h = ((h ^ b) * 1099511628211) & 0xFFFFFFFFFFFFFFFF
print(h)
')
if run_cpu "$G" native "$tmp/hot_fnv.glorious" -o "$tmp/hot_fnv_bin" >"$tmp/hot.log" 2>&1; then
    got_fnv=$(timeout 10s "$tmp/hot_fnv_bin")
    if [ "$got_fnv" = "$expected_fnv" ]; then
        ok "t1c_hot_ext_field_key_true_fnv1a"
    else
        bad "t1c_hot_ext_field_key_true_fnv1a" "expected $expected_fnv, got '$got_fnv'"
    fi
else
    bad "t1c_hot_ext_field_key_true_fnv1a" "$(cat "$tmp/hot.log")"
fi

echo "=== [2/7] Library syntax errors are NOT silently swallowed ==="
mkdir -p "$tmp/badlib/std"
cp -r "$GLORIOUS_LIBRARY/prelude" "$tmp/badlib/"
cat > "$tmp/badlib/std.glorious" <<'EOF'
pub mod broken;
EOF
cat > "$tmp/badlib/std/broken.glorious" <<'EOF'
pub fn oops(x: i64) -> i64 { x + }
EOF
cat > "$tmp/use_broken.glorious" <<'EOF'
use std::broken::{oops};
fn main() -> i64 { oops(1) }
EOF
if run_cpu "$G" check --library "$tmp/badlib" "$tmp/use_broken.glorious" >"$tmp/badlib.log" 2>&1; then
    bad "t2_library_syntax_error_reported" "expected compile error for broken library module, but check succeeded!"
else
    if grep -q "std::broken" "$tmp/badlib.log"; then
        ok "t2_library_syntax_error_reported"
    else
        bad "t2_library_syntax_error_reported" "failed without naming std::broken: $(cat "$tmp/badlib.log")"
    fi
fi

echo "=== [3/7] WGSL fixes: f64->f32 const, conditional subgroups/f16, Switch edge copies ==="
cat > "$tmp/wgsl_plain.glorious" <<'EOF'
use std::gpu::{gpu_tid_x, gpu_ld_global_f32, gpu_st_global_f32};
#[spirv_compute]
pub fn add_one_f64(inp: u64, out: u64) {
    let i = gpu_tid_x() as u64;
    let x = unsafe { gpu_ld_global_f32(inp, i) };
    let one_d: f64 = 1.0;
    let one_f: f32 = narrow(one_d);
    unsafe { gpu_st_global_f32(out, i, x + one_f) }
}
EOF
if run_cpu "$G" wgsl "$tmp/wgsl_plain.glorious" -o "$tmp/wgsl_plain.wgsl" >"$tmp/wgsl_plain.log" 2>&1; then
    if grep -q "bitcast<f32>(1065353216u)" "$tmp/wgsl_plain.wgsl"; then
        ok "t3a_wgsl_f64_1_0_is_1_0f32"
    else
        bad "t3a_wgsl_f64_1_0_is_1_0f32" "expected 1065353216u (1.0f32), got: $(grep bitcast "$tmp/wgsl_plain.wgsl" || true)"
    fi
    if ! grep -q "subgroup_invocation_id" "$tmp/wgsl_plain.wgsl" && ! grep -q "enable subgroups;" "$tmp/wgsl_plain.wgsl" && ! grep -q "enable f16;" "$tmp/wgsl_plain.wgsl"; then
        ok "t3b_wgsl_no_spurious_subgroups_or_f16"
    else
        bad "t3b_wgsl_no_spurious_subgroups_or_f16" "unexpected subgroup/f16 emission in plain kernel"
    fi
else
    bad "t3a_wgsl_plain_emit" "$(cat "$tmp/wgsl_plain.log")"
fi

cat > "$tmp/wgsl_sub.glorious" <<'EOF'
use std::gpu::{gpu_tid_x, gpu_lane_id, gpu_st_global_u32};
#[spirv_compute]
pub fn write_lane(out: u64) {
    let i = gpu_tid_x() as u64;
    unsafe { gpu_st_global_u32(out, i, gpu_lane_id()) }
}
EOF
if run_cpu "$G" wgsl "$tmp/wgsl_sub.glorious" -o "$tmp/wgsl_sub.wgsl" >"$tmp/wgsl_sub.log" 2>&1; then
    if grep -q "enable subgroups;" "$tmp/wgsl_sub.wgsl" && grep -q "subgroup_invocation_id" "$tmp/wgsl_sub.wgsl"; then
        ok "t3c_wgsl_subgroups_enabled_when_used"
    else
        bad "t3c_wgsl_subgroups_enabled_when_used" "missing enable subgroups / builtin in subgroup kernel"
    fi
else
    bad "t3c_wgsl_sub_emit" "$(cat "$tmp/wgsl_sub.log")"
fi

cat > "$tmp/wgsl_f16.glorious" <<'EOF'
use std::gpu::{gpu_tid_x, gpu_ld_global_f32, gpu_st_global_f32, gpu_f16_from_f32, gpu_f16_to_f32, gpu_f16_add};
#[spirv_compute]
pub fn add_half(inp: u64, out: u64) {
    let i = gpu_tid_x() as u64;
    let x = gpu_f16_from_f32(unsafe { gpu_ld_global_f32(inp, i) });
    let y = gpu_f16_add(x, x);
    unsafe { gpu_st_global_f32(out, i, gpu_f16_to_f32(y)) }
}
EOF
if run_cpu "$G" wgsl "$tmp/wgsl_f16.glorious" -o "$tmp/wgsl_f16.wgsl" >"$tmp/wgsl_f16.log" 2>&1; then
    if grep -q "enable f16;" "$tmp/wgsl_f16.wgsl"; then
        ok "t3d_wgsl_f16_enabled_when_used"
    else
        bad "t3d_wgsl_f16_enabled_when_used" "missing enable f16; in f16 kernel"
    fi
else
    bad "t3d_wgsl_f16_emit" "$(cat "$tmp/wgsl_f16.log")"
fi

cat > "$tmp/wgsl_sw.glorious" <<'EOF'
use std::gpu::{gpu_tid_x, gpu_ld_global_u32, gpu_st_global_u32};
#[spirv_compute]
pub fn switch_kernel(inp: u64, out: u64) {
    let i = gpu_tid_x() as u64;
    let k = unsafe { gpu_ld_global_u32(inp, i) };
    let mut acc = 0u32;
    if(k == 0u32) { acc = 10u32 }
    else if(k == 1u32) { acc = 20u32 }
    else if(k == 2u32) { acc = 30u32 }
    else if(k == 3u32) { acc = 40u32 }
    else if(k == 4u32) { acc = 50u32 }
    else { acc = 99u32 };
    unsafe { gpu_st_global_u32(out, i, acc) }
}
EOF
if run_cpu "$G" wgsl "$tmp/wgsl_sw.glorious" -o "$tmp/wgsl_sw.wgsl" >"$tmp/wgsl_sw.log" 2>&1; then
    if grep -q "switch (" "$tmp/wgsl_sw.wgsl"; then
        ok "t3e_wgsl_switch_emits_cleanly"
    else
        bad "t3e_wgsl_switch_emits_cleanly" "missing switch in wgsl output"
    fi
else
    bad "t3e_wgsl_switch_emits_cleanly" "$(cat "$tmp/wgsl_sw.log")"
fi

echo "=== [4/7] std::reflect Stage-2 lowering + privacy enforcement ==="
cat > "$tmp/reflect_test.glorious" <<'EOF'
use std::reflect::{
    describe, describe_unchecked, set_field, set_field_unchecked,
    type_info, type_info_unchecked, Described, NoValue, FlagValue, WholeValue,
    FloatValue, CharValue, TextValue, StructValue, ListValue, OpaqueValue
};
pub struct Armor { pub value: u8, tough: Bool }
pub struct Hp(pub i64)
struct Secret { code: i64 }
enum Shape { Dot, Line(i64, i64) }
pub enum Color { Red, Rgb(u8, u8, u8) }
pub struct Metrics { pub big: u64, pub ratio: f64, pub small: f32 }

fn show_d(d: Described) -> String {
    match(d) {
        NoValue => String::from("()"),
        FlagValue(b) => String::from(if(b) { "true" } else { "false" }),
        WholeValue(n) => to_string(&n),
        FloatValue(x) => to_string(&x),
        CharValue(_) => String::from("char"),
        TextValue(t) => t,
        StructValue(name, fields) =>
            let mut out = String::from(name) + "{";
            for(0..fields.len()) { i =>
                let f = &fields[i];
                let shown = show_d(clone_d(&f.1));
                out = out + " " + f.0 + ": " + shown.as_str()
            };
            out + " }",
        ListValue(_) => String::from("list"),
        OpaqueValue(n) => String::from("opaque ") + n
    }
}
fn clone_d(d: &Described) -> Described {
    match(d) {
        NoValue => NoValue,
        FlagValue(b) => FlagValue(*b),
        WholeValue(n) => WholeValue(*n),
        FloatValue(x) => FloatValue(*x),
        CharValue(c) => CharValue(*c),
        TextValue(t) => TextValue(clone(t)),
        StructValue(n, fs) => StructValue(*n, map_n(fs.len()) { i => let fi = &fs[i]; (fi.0, clone_d(&fi.1)) }),
        ListValue(xs) => ListValue(map_n(xs.len()) { i => clone_d(&xs[i]) }),
        OpaqueValue(n) => OpaqueValue(*n)
    }
}

fn main() / {Console} {
    let mut a = Armor { value: 3u8, tough: false };
    println(show_d(describe(&a)));
    println(show_d(unsafe { describe_unchecked(&a) }));
    println(match(set_field(&mut a, "value", "200")) { Ok(d) => show_d(d), Err(e) => e });
    println(match(set_field(&mut a, "value", "300")) { Ok(d) => show_d(d), Err(e) => e });
    println(match(set_field(&mut a, "tough", "true")) { Ok(d) => show_d(d), Err(e) => e });
    println(match(unsafe { set_field_unchecked(&mut a, "tough", "true") }) { Ok(d) => show_d(d), Err(e) => e });
    println(show_d(unsafe { describe_unchecked(&a) }));
    let s = Secret { code: 7 };
    println(show_d(describe(&s)));
    println(show_d(unsafe { describe_unchecked(&s) }));
    println(show_d(describe(&Shape::Line(1, 2))));
    println(show_d(describe(&Color::Rgb(10u8, 20u8, 30u8))));
    let info = type_info<Armor>();
    println(info.variants[0].fields.len());
    let all = unsafe { type_info_unchecked<Armor>() };
    println(all.variants[0].fields[1].name);
    let mut m = Metrics { big: 18446744073709551615u64, ratio: 1.5, small: 2.25f32 };
    println(show_d(describe(&m)));
    let _ = set_field(&mut m, "ratio", "3.25");
    let _ = set_field(&mut m, "small", "4.5");
    println(show_d(describe(&m)))
}
EOF
cat > "$tmp/reflect_expect.txt" <<'EOF'
Armor{ value: 3 }
Armor{ value: 3 tough: false }
200
out of range
`tough` is private: set it with `set_field_unchecked`
true
Armor{ value: 200 tough: true }
opaque Secret
Secret{ code: 7 }
opaque Shape
Rgb{ 0: 10 1: 20 2: 30 }
1
tough
Metrics{ big: 18446744073709551615 ratio: 1.5 small: 2.25 }
Metrics{ big: 18446744073709551615 ratio: 3.25 small: 4.5 }
EOF
if run_cpu "$G" native "$tmp/reflect_test.glorious" -o "$tmp/reflect_bin" >"$tmp/reflect.log" 2>&1; then
    timeout 10s "$tmp/reflect_bin" > "$tmp/reflect_got.txt"
    if diff -u "$tmp/reflect_expect.txt" "$tmp/reflect_got.txt" >"$tmp/reflect.diff"; then
        ok "t4a_reflect_stage2_native_exact"
    else
        bad "t4a_reflect_stage2_native_exact" "$(cat "$tmp/reflect.diff")"
    fi
else
    bad "t4a_reflect_stage2_native_exact" "$(cat "$tmp/reflect.log")"
fi

# Privacy bypass test: safe code CANNOT access Reflect::INFO or construct Unchecked!
cat > "$tmp/reflect_bypass1.glorious" <<'EOF'
use std::reflect::{Reflect};
struct Secret { code: i64 }
fn main() -> i64 { let info = <Secret as Reflect>::INFO; info.variants.len() as i64 }
EOF
if run_cpu "$G" check "$tmp/reflect_bypass1.glorious" >"$tmp/bypass1.log" 2>&1; then
    bad "t4b_reflect_no_const_INFO_bypass" "expected compile error for Reflect::INFO, but succeeded!"
else
    ok "t4b_reflect_no_const_INFO_bypass"
fi

cat > "$tmp/reflect_bypass2.glorious" <<'EOF'
use std::reflect::{Reflect, Unchecked};
struct Secret { code: i64 }
fn main() -> i64 { let info = <Secret as Reflect>::raw_info(Unchecked { none: () }); info.variants.len() as i64 }
EOF
if run_cpu "$G" check "$tmp/reflect_bypass2.glorious" >"$tmp/bypass2.log" 2>&1; then
    bad "t4c_reflect_unchecked_cannot_be_forged" "expected compile error constructing Unchecked outside std::reflect!"
else
    ok "t4c_reflect_unchecked_cannot_be_forged"
fi

echo "=== [5/7] comptime ct_val_key handles u64::MAX / i64::MIN / i128 without trapping ==="
cat > "$tmp/ct_wide.glorious" <<'EOF'
use std::intrinsics::{int_and};
fn wide_u64(comptime K: u64, x: u64) -> u64 { int_and(K, x) }
fn wide_i128(comptime K: i128, x: i128) -> i128 { K + x }
fn main() / {Console} {
    let a = wide_u64(18446744073709551615u64, 42u64);
    let b = wide_u64(9223372036854775808u64, 9223372036854775808u64);
    let c = wide_i128(100000000000000000000i128, 7i128);
    let d = wide_i128(-100000000000000000000i128, 7i128);
    println("" + a + "|" + b + "|" + c + "|" + d)
}
EOF
if run_cpu "$G" native "$tmp/ct_wide.glorious" -o "$tmp/ct_wide_bin" >"$tmp/ct_wide.log" 2>&1; then
    got_ct=$(timeout 10s "$tmp/ct_wide_bin")
    want_ct="42|9223372036854775808|100000000000000000007|-99999999999999999993"
    if [ "$got_ct" = "$want_ct" ]; then
        ok "t5_comptime_wide_int_keys"
    else
        bad "t5_comptime_wide_int_keys" "expected '$want_ct', got '$got_ct'"
    fi
else
    bad "t5_comptime_wide_int_keys" "$(cat "$tmp/ct_wide.log")"
fi

echo "=== [6/7] Runtime glo3_heap_free freelist recycling & glo3_callback_free ==="
cat > "$tmp/rt_cells.glorious" <<'EOF'
use std::intrinsics::{ptr_at, ptr_mut_at, ptr_mut_address, fixed_ptr};
extern "C" {
    fn glo3_heap_new(at: *const u8, size: i64) -> i64;
    fn glo3_heap_take(at: i64, out: *mut u8, size: i64);
    fn glo3_heap_put(at: i64, from: *const u8, size: i64);
    fn glo3_heap_free(at: i64);
    fn glo3_callback(adapt: *const u8, code: *const u8, env: *const u8) -> u64;
    fn glo3_callback_free(cb: u64);
}
fn main() / {Console} {
    let mut max_id = 0i64;
    let mut sum = 0i64;
    for(0..500) { i =>
        let v: [i64; 1] = [(i as i64) + 100i64];
        let mut out: [i64; 1] = [0i64];
        unsafe {
            let id = glo3_heap_new(ptr_at<u8>(ptr_mut_address(fixed_ptr(&v))), 8i64);
            if(id > max_id) { max_id = id };
            glo3_heap_take(id, ptr_mut_at<u8>(ptr_mut_address(fixed_ptr(&out))), 8i64);
            let v2: [i64; 1] = [out[0] + 1i64];
            glo3_heap_put(id, ptr_at<u8>(ptr_mut_address(fixed_ptr(&v2))), 8i64);
            glo3_heap_take(id, ptr_mut_at<u8>(ptr_mut_address(fixed_ptr(&out))), 8i64);
            glo3_heap_free(id);
            glo3_heap_free(id)
        };
        sum = sum + out[0]
    };
    unsafe {
        glo3_callback_free(0u64);
        for(0..64) { _ =>
            let cb = glo3_callback(ptr_at<u8>(0), ptr_at<u8>(0), ptr_at<u8>(0));
            glo3_callback_free(cb)
        }
    };
    println("" + max_id + "|" + sum)
}
EOF
if run_cpu "$G" native "$tmp/rt_cells.glorious" -o "$tmp/rt_cells_bin" >"$tmp/rt_cells.log" 2>&1; then
    got_rt=$(timeout 10s "$tmp/rt_cells_bin")
    # sum_{i=0..499} (i + 101) = 500 * 101 + 499*500/2 = 50500 + 124750 = 175250; max_id must be 0!
    if [ "$got_rt" = "0|175250" ]; then
        ok "t6_runtime_cell_freelist_and_callback_free"
    else
        bad "t6_runtime_cell_freelist_and_callback_free" "expected '0|175250', got '$got_rt'"
    fi
else
    bad "t6_runtime_cell_freelist_and_callback_free" "$(cat "$tmp/rt_cells.log")"
fi

echo "=== [7/7] Borrow checker O(S) linear scaling on large statement blocks ==="
python3 - "$tmp/borrow_big.glorious" <<'PY'
import sys
with open(sys.argv[1], "w") as f:
    f.write("fn big(mut x: i64) -> i64 {\n")
    for i in range(400):
        f.write(f"    let r{i} = &x; x = *r{i} + 1;\n")
    f.write("    x\n}\nfn main() -> i64 { big(0) }\n")
PY
if run_cpu "$G" check "$tmp/borrow_big.glorious" >"$tmp/borrow_big.log" 2>&1; then
    ok "t7a_borrow_checker_400_stmts_ok"
else
    bad "t7a_borrow_checker_400_stmts_ok" "$(cat "$tmp/borrow_big.log")"
fi

cat > "$tmp/borrow_err.glorious" <<'EOF'
fn bad_borrow() -> i64 {
    let mut x = 1;
    let r = &x;
    x = 2;
    *r
}
fn main() -> i64 { bad_borrow() }
EOF
if run_cpu "$G" check "$tmp/borrow_err.glorious" >"$tmp/borrow_err.log" 2>&1; then
    bad "t7b_borrow_checker_still_catches_conflict" "expected borrow error, but check succeeded!"
else
    ok "t7b_borrow_checker_still_catches_conflict"
fi

echo ""
echo "Summary: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
