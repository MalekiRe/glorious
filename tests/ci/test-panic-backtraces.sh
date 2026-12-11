#!/bin/sh
# End-to-End Test Suite: Descriptive Panic Messages (file:line:col + exact reason)
# & Symbolized Native Stack Backtraces across LLVM, C99, x86-64, WASM, and Windows cross.
#
# Usage:
#   GLORIOUS=/path/to/glorious2 GLORIOUS_RT=/path/to/libglorious_rt.a sh tests/ci/test-panic-backtraces.sh
set -u

root=$(cd "$(dirname "$0")/../.." && pwd)
if [ -n "${GLORIOUS:-${GLORIOUS2:-}}" ]; then
    G="${GLORIOUS:-${GLORIOUS2:-}}"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    G="$root/build/bootstrap/glorious2"
elif command -v glorious2 >/dev/null 2>&1; then
    G=$(command -v glorious2)
elif command -v glorious2-base >/dev/null 2>&1; then
    G=$(command -v glorious2-base)
else
    echo "test-panic-backtraces.sh: no compiler found (set GLORIOUS=/path/to/glorious2)" >&2
    exit 1
fi

lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
export GLORIOUS="$G"
export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"
export SKIP_GPU=1

if [ ! -f "$rt" ]; then
    echo "test-panic-backtraces.sh: runtime archive not found at $rt" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-panic-bt.XXXXXX")
trap 'rm -rf "$work"' EXIT
export GLORIOUS_CACHE_DIR="$work/cache"
mkdir -p "$GLORIOUS_CACHE_DIR"

passed=0
failed=0
ok()  { passed=$((passed + 1)); echo "  PASS: $1"; }
bad() { failed=$((failed + 1)); echo "  FAIL: $1"; }

run_native_trap() {
    tag=$1
    src=$2
    want_re=$3
    extra_fn=${4:-}
    if "$G" native -g "$src" -o "$work/$tag" --library "$lib" >"$work/$tag.c.out" 2>"$work/$tag.c.err"; then
        rc=0
        unset GLORIOUS_BACKTRACE || true
        timeout 30s "$work/$tag" >"$work/$tag.out" 2>"$work/$tag.err" || rc=$?
        if [ "$rc" -eq 2 ] \
            && grep -qE "$want_re" "$work/$tag.err" \
            && grep -Fq "stack backtrace:" "$work/$tag.err" \
            && { [ -z "$extra_fn" ] || grep -Fq "$extra_fn" "$work/$tag.err"; }; then
            ok "$tag: $(head -n 1 "$work/$tag.err")"
        else
            bad "$tag: rc=$rc want=/$want_re/ err=[$(cat "$work/$tag.err")]"
        fi
    else
        bad "$tag: compile failed: $(cat "$work/$tag.c.err")"
    fi
}

echo "=== [1] Array / Slice / Vec out-of-bounds indexing (exact file:line:col + len + idx) ==="
cat > "$work/arr_oob.glorious" << 'EOF'
#[inline(never)]
fn arr_get(a: [i64; 3], i: usize) -> i64 {
    a[i]
}
fn main() / Console {
    println(arr_get([10, 20, 30], 5usize))
}
EOF
run_native_trap "arr_oob" "$work/arr_oob.glorious" \
    "panic at .*arr_oob\.glorious:3:[0-9]+: index out of bounds: the len is 3 but the index is 5" \
    "arr_get"

cat > "$work/arr_const_oob.glorious" << 'EOF'
#[inline(never)]
fn arr_const(a: [i64; 3]) -> i64 {
    a[4usize]
}
fn main() / Console {
    println(arr_const([1, 2, 3]))
}
EOF
run_native_trap "arr_const_oob" "$work/arr_const_oob.glorious" \
    "panic at .*arr_const_oob\.glorious:3:[0-9]+: index out of bounds: the len is 3 but the index is 4" \
    "arr_const"

cat > "$work/slice_oob.glorious" << 'EOF'
#[inline(never)]
fn slice_get(s: &[i64], i: usize) -> i64 {
    s[i]
}
fn main() / Console {
    let a: [i64; 3] = [10, 20, 30];
    println(slice_get(&a, 7usize))
}
EOF
run_native_trap "slice_oob" "$work/slice_oob.glorious" \
    "panic at .*slice_oob\.glorious:3:[0-9]+: index out of bounds: the len is 3 but the index is 7" \
    "slice_get"

cat > "$work/vec_oob.glorious" << 'EOF'
use std::vec::{Vec};
#[inline(never)]
fn vec_get(v: &Vec<i64>, i: usize) -> i64 {
    v[i]
}
fn main() / Console {
    let v = Vec::from_array([10, 20, 30]);
    println(vec_get(&v, 9usize))
}
EOF
run_native_trap "vec_oob" "$work/vec_oob.glorious" \
    "panic at .*vec_oob\.glorious:4:[0-9]+: index out of bounds: the len is 3 but the index is 9" \
    "vec_get"

echo "=== [2] Division by zero, remainder by zero, and signed i64::MIN / -1 overflow ==="
cat > "$work/div0.glorious" << 'EOF'
#[inline(never)]
fn do_div(a: i64, b: i64) -> i64 {
    a / b
}
fn main() / Console {
    println(do_div(42, 0))
}
EOF
run_native_trap "div0" "$work/div0.glorious" \
    "panic at .*div0\.glorious:3:[0-9]+: attempt to divide by zero" \
    "do_div"

cat > "$work/rem0.glorious" << 'EOF'
#[inline(never)]
fn do_rem(a: i64, b: i64) -> i64 {
    a % b
}
fn main() / Console {
    println(do_rem(42, 0))
}
EOF
run_native_trap "rem0" "$work/rem0.glorious" \
    "panic at .*rem0\.glorious:3:[0-9]+: attempt to calculate the remainder with a divisor of zero" \
    "do_rem"

cat > "$work/div_min.glorious" << 'EOF'
#[inline(never)]
fn do_min_div(a: i64, b: i64) -> i64 {
    a / b
}
fn main() / Console {
    let min_v: i64 = -9223372036854775807 - 1;
    println(do_min_div(min_v, -1))
}
EOF
run_native_trap "div_min" "$work/div_min.glorious" \
    "panic at .*div_min\.glorious:3:[0-9]+: attempt to divide with overflow" \
    "do_min_div"

echo "=== [3] Integer arithmetic overflow (+, -, *) & checked integer cast overflow ==="
cat > "$work/ovf_add.glorious" << 'EOF'
#[inline(never)]
fn bad_add(x: i64) -> i64 {
    x + 1i64
}
fn main() / Console {
    println(bad_add(9223372036854775807i64))
}
EOF
run_native_trap "ovf_add" "$work/ovf_add.glorious" \
    "panic at .*ovf_add\.glorious:3:[0-9]+: attempt to add with overflow" \
    "bad_add"

cat > "$work/ovf_sub.glorious" << 'EOF'
#[inline(never)]
fn bad_sub(x: u64) -> u64 {
    x - 1u64
}
fn main() / Console {
    println(bad_sub(0u64))
}
EOF
run_native_trap "ovf_sub" "$work/ovf_sub.glorious" \
    "panic at .*ovf_sub\.glorious:3:[0-9]+: attempt to subtract with overflow" \
    "bad_sub"

cat > "$work/ovf_mul.glorious" << 'EOF'
#[inline(never)]
fn bad_mul(x: i64) -> i64 {
    x * 2i64
}
fn main() / Console {
    println(bad_mul(9223372036854775807i64))
}
EOF
run_native_trap "ovf_mul" "$work/ovf_mul.glorious" \
    "panic at .*ovf_mul\.glorious:3:[0-9]+: attempt to multiply with overflow" \
    "bad_mul"

cat > "$work/cast_ovf.glorious" << 'EOF'
#[inline(never)]
fn bad_cast(x: i64) -> u8 {
    x as u8
}
fn main() / Console {
    println(bad_cast(300i64))
}
EOF
run_native_trap "cast_ovf" "$work/cast_ovf.glorious" \
    "panic at .*cast_ovf\.glorious:3:[0-9]+: integer cast overflow" \
    "bad_cast"

echo "=== [4] Nested 3-function call stack (main -> outer_caller -> inner_boom) with -g + GLORIOUS_BACKTRACE=0 ==="
cat > "$work/nested_bt.glorious" << 'EOF'
#[inline(never)]
fn inner_boom(n: i64) -> i64 {
    if(n == 0) { abort("boom from inner") } else { inner_boom(n - 1) + 1 }
}

#[inline(never)]
fn outer_caller(x: i64) -> i64 {
    inner_boom(x) + 10
}

fn main() / Console {
    println(outer_caller(1))
}
EOF
if "$G" native -g "$work/nested_bt.glorious" -o "$work/nested_bt" --library "$lib" >"$work/nb.c.out" 2>"$work/nb.c.err"; then
    rc=0
    unset GLORIOUS_BACKTRACE || true
    timeout 30s "$work/nested_bt" >"$work/nb.out" 2>"$work/nb.err" || rc=$?
    if [ "$rc" -eq 2 ] \
        && grep -qE "panic at .*nested_bt\.glorious:3:[0-9]+: boom from inner" "$work/nb.err" \
        && grep -Fq "stack backtrace:" "$work/nb.err" \
        && grep -Fq "inner_boom" "$work/nb.err" \
        && grep -Fq "outer_caller" "$work/nb.err" \
        && grep -Fq "main" "$work/nb.err"; then
        ok "nested_bt(-g): exit=2, file:line:col + inner_boom -> outer_caller -> main backtrace"
    else
        bad "nested_bt(-g): rc=$rc err=[$(cat "$work/nb.err")]"
    fi

    rc0=0
    GLORIOUS_BACKTRACE=0 timeout 30s "$work/nested_bt" >"$work/nb0.out" 2>"$work/nb0.err" || rc0=$?
    if [ "$rc0" -eq 2 ] \
        && grep -qE "panic at .*nested_bt\.glorious:3:[0-9]+: boom from inner" "$work/nb0.err" \
        && ! grep -Fq "stack backtrace:" "$work/nb0.err"; then
        ok "nested_bt(GLORIOUS_BACKTRACE=0): exit=2, panic line kept, backtrace silenced"
    else
        bad "nested_bt(GLORIOUS_BACKTRACE=0): rc=$rc0 err=[$(cat "$work/nb0.err")]"
    fi
else
    bad "nested_bt compile failed: $(cat "$work/nb.c.err")"
fi

echo "=== [5] C99 backend diagnostic panic messages ==="
for pair in "ovf_add:attempt to add with overflow" "div0:attempt to divide by zero" "arr_oob:index out of bounds: the len is 3 but the index is 5" "vec_oob:index out of bounds: the len is 3 but the index is 9"; do
    tag=${pair%%:*}
    want=${pair#*:}
    if "$G" c "$work/$tag.glorious" -o "$work/${tag}_c99.c" --library "$lib" >"$work/${tag}_c99.g.out" 2>"$work/${tag}_c99.g.err" \
        && clang -std=c99 -O1 -w "$work/${tag}_c99.c" "$rt" -lm -lpthread -ldl -o "$work/${tag}_c99" 2>"$work/${tag}_c99.cc.err"; then
        rc=0
        GLORIOUS_BACKTRACE=0 timeout 30s "$work/${tag}_c99" >"$work/${tag}_c99.out" 2>"$work/${tag}_c99.err" || rc=$?
        if [ "$rc" -eq 2 ] \
            && grep -qE "panic at .*${tag}\.glorious:[0-9]+:[0-9]+: " "$work/${tag}_c99.err" \
            && grep -Fq "$want" "$work/${tag}_c99.err"; then
            ok "C99 $tag: $(head -n 1 "$work/${tag}_c99.err")"
        else
            bad "C99 $tag: rc=$rc err=[$(cat "$work/${tag}_c99.err")]"
        fi
    else
        bad "C99 $tag compile failed: $(cat "$work/${tag}_c99.g.err" "$work/${tag}_c99.cc.err" 2>/dev/null)"
    fi
done

echo "=== [6] Native x86-64 ELF backend diagnostic panic messages ==="
for pair in "ovf_add:attempt to add with overflow" "div0:attempt to divide by zero" "arr_oob:index out of bounds: the len is 3 but the index is 5" "cast_ovf:integer cast overflow"; do
    tag=${pair%%:*}
    want=${pair#*:}
    if "$G" x86 "$work/$tag.glorious" -o "$work/${tag}_x86.o" --library "$lib" >"$work/${tag}_x86.g.out" 2>"$work/${tag}_x86.g.err" \
        && clang -no-pie "$work/${tag}_x86.o" "$rt" -lm -lpthread -ldl -o "$work/${tag}_x86" 2>"$work/${tag}_x86.ld.err"; then
        rc=0
        GLORIOUS_BACKTRACE=0 timeout 30s "$work/${tag}_x86" >"$work/${tag}_x86.out" 2>"$work/${tag}_x86.err" || rc=$?
        if [ "$rc" -eq 2 ] \
            && grep -qE "panic at .*${tag}\.glorious:[0-9]+:[0-9]+: " "$work/${tag}_x86.err" \
            && grep -Fq "$want" "$work/${tag}_x86.err"; then
            ok "x86-64 $tag: $(head -n 1 "$work/${tag}_x86.err")"
        else
            bad "x86-64 $tag: rc=$rc err=[$(cat "$work/${tag}_x86.err")]"
        fi
    else
        bad "x86-64 $tag compile failed: $(cat "$work/${tag}_x86.g.err" "$work/${tag}_x86.ld.err" 2>/dev/null)"
    fi
done

echo "=== [7] WASM backend compiles trap programs cleanly ==="
for tag in arr_oob slice_oob vec_oob div0 rem0 div_min ovf_add cast_ovf nested_bt; do
    if "$G" wasm "$work/$tag.glorious" -o "$work/${tag}.wasm" --library "$lib" >"$work/${tag}_w.out" 2>"$work/${tag}_w.err"; then
        ok "WASM compile $tag"
    else
        bad "WASM compile $tag failed: $(cat "$work/${tag}_w.err")"
    fi
done

echo "=== [8] Windows x86_64-windows-gnu runtime cross-compilation ==="
if command -v zig >/dev/null 2>&1; then
    if "$G" native --target x86_64-windows-gnu "$work/nested_bt.glorious" -o "$work/nested_bt.exe" --library "$lib" >"$work/win.out" 2>"$work/win.err"; then
        ok "x86_64-windows-gnu cross-compile (runtime + binary) succeeded cleanly"
    else
        bad "x86_64-windows-gnu cross-compile failed: $(cat "$work/win.err")"
    fi
else
    echo "  SKIP: zig not found for x86_64-windows-gnu cross-compilation"
fi

echo "=== Panic & Backtrace Suite Summary: $passed passed, $failed failed ==="
[ "$failed" -eq 0 ]
