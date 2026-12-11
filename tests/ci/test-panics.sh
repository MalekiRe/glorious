#!/bin/sh
# Comprehensive Panic Diagnostics & Symbolized Stack Backtrace CI Suite.
#
# Verifies:
#   1. `abort("custom panic reason")` with `-g`: stdout flush, `panic: ...`,
#      numbered symbolized frames (`inner_boom`, `middle_step`, `main`) with
#      source `file:line`, exit code 2.
#   2. `abort("custom panic reason")` without `-g`: `panic: ...`, numbered
#      ELF `.symtab` frames (including exported symbol name), `-g` hint, exit 2.
#   3. `GLORIOUS_BACKTRACE=0`: suppresses backtrace while preserving panic reason.
#   4. `GLORIOUS_BACKTRACE=full`: includes runtime/internal frames.
#   5. Division by zero: clear `panic: runtime check failed ...` + backtrace, exit 2.
#   6. Integer arithmetic overflow: clear panic + backtrace, exit 2.
#   7. Fixed-array out-of-bounds: clear panic + backtrace, exit 2.
#   8. Slice out-of-bounds (`s[i]` & `split_at`): exact `len` and `index` + backtrace, exit 2.
#   9. `Option::unwrap` and direct `glo3_wrong_msg` runtime hook: clear panic + backtrace, exit 2.
#  10. Re-entrant / double-panic guard: exits cleanly with code 2 without looping.
#  11. Static `x86_64-linux-musl` panic + symbolized backtrace execution (when Zig is available).
#
# Usage:
#   GLORIOUS=/path/to/glorious2 GLORIOUS_RT=/path/to/libglorious_rt.a sh tests/ci/test-panics.sh
set -u

root=$(cd "$(dirname "$0")/../.." && pwd)
if [ -n "${GLORIOUS:-${GLORIOUS2:-}}" ]; then
    G="${GLORIOUS:-${GLORIOUS2:-}}"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    G="$root/build/bootstrap/glorious2"
elif [ -x /tmp/g2-promote-soundness/g2 ]; then
    G=/tmp/g2-promote-soundness/g2
elif command -v glorious2 >/dev/null 2>&1; then
    G=$(command -v glorious2)
elif command -v glorious2-base >/dev/null 2>&1; then
    G=$(command -v glorious2-base)
else
    echo "test-panics.sh: no compiler found (set GLORIOUS=/path/to/glorious2)" >&2
    exit 1
fi

lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
export GLORIOUS="$G"
export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"
export SKIP_GPU=1

if [ ! -f "$rt" ]; then
    echo "test-panics.sh: runtime archive not found at $rt" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-panics-suite.XXXXXX")
trap 'rm -rf "$work"' EXIT
export GLORIOUS_CACHE_DIR="$work/cache"
mkdir -p "$GLORIOUS_CACHE_DIR"

passed=0
failed=0
ok()  { passed=$((passed + 1)); echo "  PASS: $1"; }
bad() { failed=$((failed + 1)); echo "  FAIL: $1"; }

echo "=== [1] abort(\"custom panic reason\") with -g (DWARF function names + file:line) ==="
cat > "$work/abort_demo.glorious" << 'EOF'
#[inline(never)]
fn inner_boom(x: i64) -> i64 {
    if(x <= 0) { abort("custom panic reason") } else { inner_boom(x - 1) + 1 }
}

#[inline(never)]
fn middle_step(y: i64) -> i64 {
    inner_boom(y - 1) + 1
}

fn main() / Console {
    println("flushed-before-panic");
    let _ = middle_step(2);
}
EOF

if "$G" native -g "$work/abort_demo.glorious" -o "$work/abort_dbg" --library "$lib" >"$work/c1.out" 2>"$work/c1.err"; then
    rc=0
    unset GLORIOUS_BACKTRACE || true
    timeout 30s "$work/abort_dbg" >"$work/r1.out" 2>"$work/r1.err" || rc=$?
    if [ "$rc" -eq 2 ] \
        && grep -Fq "flushed-before-panic" "$work/r1.out" \
        && grep -qE "panic at .*abort_demo\.glorious:3:[0-9]+: custom panic reason" "$work/r1.err" \
        && grep -Fq "stack backtrace:" "$work/r1.err" \
        && grep -qE "^[[:space:]]+0:.*inner_boom" "$work/r1.err" \
        && grep -Fq "middle_step" "$work/r1.err" \
        && grep -Fq "main" "$work/r1.err" \
        && grep -Fq "abort_demo.glorious:" "$work/r1.err"; then
        ok "abort(-g): exit=2, stdout flushed, panic reason + symbolized stack frames + file:line"
    else
        bad "abort(-g): rc=$rc out=[$(cat "$work/r1.out")] err=[$(cat "$work/r1.err")]"
    fi
else
    bad "abort(-g): compile failed: $(cat "$work/c1.err")"
fi

echo "=== [2] GLORIOUS_BACKTRACE=0 suppresses backtrace while preserving panic reason ==="
if [ -x "$work/abort_dbg" ]; then
    rc=0
    GLORIOUS_BACKTRACE=0 timeout 30s "$work/abort_dbg" >"$work/r2.out" 2>"$work/r2.err" || rc=$?
    if [ "$rc" -eq 2 ] \
        && grep -qE "panic at .*abort_demo\.glorious:3:[0-9]+: custom panic reason" "$work/r2.err" \
        && ! grep -Fq "stack backtrace:" "$work/r2.err"; then
        ok "GLORIOUS_BACKTRACE=0: exit=2, panic reason printed, backtrace suppressed"
    else
        bad "GLORIOUS_BACKTRACE=0: rc=$rc err=[$(cat "$work/r2.err")]"
    fi
fi

echo "=== [3] GLORIOUS_BACKTRACE=full includes internal/runtime frames ==="
if [ -x "$work/abort_dbg" ]; then
    rc=0
    GLORIOUS_BACKTRACE=full timeout 30s "$work/abort_dbg" >"$work/r3.out" 2>"$work/r3.err" || rc=$?
    if [ "$rc" -eq 2 ] \
        && grep -qE "panic at .*abort_demo\.glorious:3:[0-9]+: custom panic reason" "$work/r3.err" \
        && grep -Fq "stack backtrace:" "$work/r3.err" \
        && grep -Fq "wasm_trap" "$work/r3.err"; then
        ok "GLORIOUS_BACKTRACE=full: exit=2, includes internal runtime frames"
    else
        bad "GLORIOUS_BACKTRACE=full: rc=$rc err=[$(cat "$work/r3.err")]"
    fi
fi

echo "=== [4] Normal native build (no -g) prints ELF .symtab symbol names + -g hint ==="
if "$G" native "$work/abort_demo.glorious" -o "$work/abort_rel" --library "$lib" >"$work/c4.out" 2>"$work/c4.err"; then
    rc=0
    timeout 30s "$work/abort_rel" >"$work/r4.out" 2>"$work/r4.err" || rc=$?
    if [ "$rc" -eq 2 ] \
        && grep -qE "panic at .*abort_demo\.glorious:3:[0-9]+: custom panic reason" "$work/r4.err" \
        && grep -Fq "stack backtrace:" "$work/r4.err" \
        && grep -qE "^[[:space:]]+0: __glo_fn_[0-9]+\+0x" "$work/r4.err" \
        && grep -qE "^[[:space:]]+1: __glo_fn_[0-9]+\+0x" "$work/r4.err" \
        && ! grep -Fq "<unknown>" "$work/r4.err" \
        && grep -Fq "recompile with -g" "$work/r4.err"; then
        ok "normal native (no -g): exit=2, multi-frame ELF .symtab symbols resolved + -g hint"
    else
        bad "normal native (no -g): rc=$rc err=[$(cat "$work/r4.err")]"
    fi
else
    bad "normal native (no -g): compile failed: $(cat "$work/c4.err")"
fi

echo "=== [5] Division by zero exits 2 with clear panic message + backtrace ==="
cat > "$work/div0.glorious" << 'EOF'
#[inline(never)]
fn bad_div(a: i64, b: i64) -> i64 { a / b }
#[inline(never)]
fn div_caller(x: i64) -> i64 { bad_div(100, x) }
fn main() / Console {
    println(div_caller(0))
}
EOF
if "$G" native -g "$work/div0.glorious" -o "$work/div0" --library "$lib" >"$work/c5.out" 2>"$work/c5.err"; then
    rc=0
    timeout 30s "$work/div0" >"$work/r5.out" 2>"$work/r5.err" || rc=$?
    if [ "$rc" -eq 2 ] \
        && grep -qE "panic at .*div0\.glorious:2:[0-9]+: attempt to divide by zero" "$work/r5.err" \
        && grep -Fq "stack backtrace:" "$work/r5.err" \
        && grep -Fq "bad_div" "$work/r5.err" \
        && grep -Fq "div_caller" "$work/r5.err" \
        && grep -Fq "div0.glorious:" "$work/r5.err"; then
        ok "division by zero: exit=2, clear panic + symbolized backtrace (bad_div -> div_caller -> main)"
    else
        bad "division by zero: rc=$rc err=[$(cat "$work/r5.err")]"
    fi
else
    bad "division by zero: compile failed: $(cat "$work/c5.err")"
fi

echo "=== [6] Arithmetic overflow exits 2 with clear panic message + backtrace ==="
cat > "$work/ovf.glorious" << 'EOF'
#[inline(never)]
fn bump_overflow(x: i64) -> i64 { x + 1i64 }
fn main() / Console {
    println(bump_overflow(9223372036854775807i64))
}
EOF
if "$G" native -g "$work/ovf.glorious" -o "$work/ovf" --library "$lib" >"$work/c6.out" 2>"$work/c6.err"; then
    rc=0
    timeout 30s "$work/ovf" >"$work/r6.out" 2>"$work/r6.err" || rc=$?
    if [ "$rc" -eq 2 ] \
        && grep -qE "panic at .*ovf\.glorious:2:[0-9]+: attempt to add with overflow" "$work/r6.err" \
        && grep -Fq "stack backtrace:" "$work/r6.err" \
        && grep -Fq "bump_overflow" "$work/r6.err"; then
        ok "arithmetic overflow: exit=2, clear panic + symbolized backtrace"
    else
        bad "arithmetic overflow: rc=$rc err=[$(cat "$work/r6.err")]"
    fi
else
    bad "arithmetic overflow: compile failed: $(cat "$work/c6.err")"
fi

echo "=== [7] Fixed-array out-of-bounds exits 2 with clear panic message + backtrace ==="
cat > "$work/arr_oob.glorious" << 'EOF'
#[inline(never)]
fn array_at(a: [i64; 3], i: usize) -> i64 { a[i] }
fn main() / Console {
    println(array_at([10, 20, 30], 5usize))
}
EOF
if "$G" native -g "$work/arr_oob.glorious" -o "$work/arr_oob" --library "$lib" >"$work/c7.out" 2>"$work/c7.err"; then
    rc=0
    timeout 30s "$work/arr_oob" >"$work/r7.out" 2>"$work/r7.err" || rc=$?
    if [ "$rc" -eq 2 ] \
        && grep -qE "panic at .*arr_oob\.glorious:2:[0-9]+: index out of bounds: the len is 3 but the index is 5" "$work/r7.err" \
        && grep -Fq "stack backtrace:" "$work/r7.err" \
        && grep -Fq "array_at" "$work/r7.err"; then
        ok "fixed-array OOB: exit=2, clear panic + symbolized backtrace"
    else
        bad "fixed-array OOB: rc=$rc err=[$(cat "$work/r7.err")]"
    fi
else
    bad "fixed-array OOB: compile failed: $(cat "$work/c7.err")"
fi

echo "=== [8] Slice out-of-bounds & split_at print exact len/index + backtrace ==="
cat > "$work/slice_oob.glorious" << 'EOF'
#[inline(never)]
fn slice_grab(s: &[i64], idx: usize) -> i64 { s[idx] }
fn main() / Console {
    let a: [i64; 3] = [10, 20, 30];
    println(slice_grab(&a, 5usize))
}
EOF
if "$G" native -g "$work/slice_oob.glorious" -o "$work/slice_oob" --library "$lib" >"$work/c8.out" 2>"$work/c8.err"; then
    rc=0
    timeout 30s "$work/slice_oob" >"$work/r8.out" 2>"$work/r8.err" || rc=$?
    if [ "$rc" -eq 2 ] \
        && grep -qE "panic at .*slice_oob\.glorious:2:[0-9]+: index out of bounds: the len is 3 but the index is 5" "$work/r8.err" \
        && grep -Fq "stack backtrace:" "$work/r8.err" \
        && grep -Fq "slice_grab" "$work/r8.err"; then
        ok "slice OOB: exit=2, exact len=3 index=5 message + symbolized backtrace"
    else
        bad "slice OOB: rc=$rc err=[$(cat "$work/r8.err")]"
    fi
else
    bad "slice OOB: compile failed: $(cat "$work/c8.err")"
fi

cat > "$work/split_oob.glorious" << 'EOF'
#[inline(never)]
fn bad_split(s: &[i64]) -> usize {
    let (a, _) = s.split_at(7usize);
    a.len()
}
fn main() / Console {
    let a: [i64; 3] = [1, 2, 3];
    println(bad_split(&a))
}
EOF
if "$G" native -g "$work/split_oob.glorious" -o "$work/split_oob" --library "$lib" >"$work/c8b.out" 2>"$work/c8b.err"; then
    rc=0
    timeout 30s "$work/split_oob" >"$work/r8b.out" 2>"$work/r8b.err" || rc=$?
    if [ "$rc" -eq 2 ] \
        && grep -qE "panic at .*split_oob\.glorious:3:[0-9]+: slice split_at index out of bounds: the len is 3 but the index is 7" "$work/r8b.err" \
        && grep -Fq "bad_split" "$work/r8b.err"; then
        ok "slice split_at OOB: exit=2, exact len=3 index=7 message + backtrace"
    else
        bad "slice split_at OOB: rc=$rc err=[$(cat "$work/r8b.err")]"
    fi
else
    bad "slice split_at OOB: compile failed: $(cat "$work/c8b.err")"
fi

echo "=== [9] Option::unwrap() and direct glo3_wrong_msg() runtime hook ==="
cat > "$work/unwrap_none.glorious" << 'EOF'
#[inline(never)]
fn unwrap_helper(v: Option<i64>) -> i64 { v.unwrap() }
fn main() / Console {
    let x: Option<i64> = None;
    println(unwrap_helper(x))
}
EOF
if "$G" native -g "$work/unwrap_none.glorious" -o "$work/unwrap_none" --library "$lib" >"$work/c9a.out" 2>"$work/c9a.err"; then
    rc=0
    timeout 30s "$work/unwrap_none" >"$work/r9a.out" 2>"$work/r9a.err" || rc=$?
    if [ "$rc" -eq 2 ] \
        && grep -qE "panic at .*unwrap_none\.glorious:2:[0-9]+: unwrap of nothing" "$work/r9a.err" \
        && grep -Fq "stack backtrace:" "$work/r9a.err" \
        && grep -Fq "unwrap_helper" "$work/r9a.err"; then
        ok "Option::unwrap(None): exit=2, panic message + symbolized backtrace"
    else
        bad "Option::unwrap(None): rc=$rc err=[$(cat "$work/r9a.err")]"
    fi
else
    bad "Option::unwrap(None): compile failed: $(cat "$work/c9a.err")"
fi

cat > "$work/wrong_msg.glorious" << 'EOF'
use std::intrinsics::{ptr_at};
extern "C" {
    fn glo3_wrong_msg(msg: *const u8, len: usize);
}
#[inline(never)]
fn call_wrong_msg() {
    let m = "direct runtime wrong_msg panic";
    unsafe { glo3_wrong_msg(ptr_at(m.address()), m.len()) }
}
fn main() {
    call_wrong_msg()
}
EOF
if "$G" native -g "$work/wrong_msg.glorious" -o "$work/wrong_msg" --library "$lib" >"$work/c9.out" 2>"$work/c9.err"; then
    rc=0
    timeout 30s "$work/wrong_msg" >"$work/r9.out" 2>"$work/r9.err" || rc=$?
    if [ "$rc" -eq 2 ] \
        && grep -Fq "panic: direct runtime wrong_msg panic" "$work/r9.err" \
        && grep -Fq "stack backtrace:" "$work/r9.err" \
        && grep -Fq "call_wrong_msg" "$work/r9.err"; then
        ok "glo3_wrong_msg: exit=2, custom message + symbolized backtrace"
    else
        bad "glo3_wrong_msg: rc=$rc err=[$(cat "$work/r9.err")]"
    fi
else
    bad "glo3_wrong_msg: compile failed: $(cat "$work/c9.err")"
fi

echo "=== [10] Re-entrant / double-panic guard (atexit triggering second panic) ==="
cat > "$work/double_panic.c" << 'EOF'
#include <stdlib.h>
extern void glo3_wrong(void);
int main(void) {
    atexit(glo3_wrong);
    glo3_wrong();
    return 0;
}
EOF
if clang -O2 "$work/double_panic.c" "$rt" -lpthread -lm -ldl -o "$work/double_panic" >"$work/c10.out" 2>"$work/c10.err"; then
    rc=0
    GLORIOUS_BACKTRACE=0 timeout 10s "$work/double_panic" >"$work/r10.out" 2>"$work/r10.err" || rc=$?
    if [ "$rc" -eq 2 ] \
        && grep -Fq "panic: runtime check failed" "$work/r10.err" \
        && grep -Fq "fatal runtime error: panic in a panic handler; aborting" "$work/r10.err"; then
        ok "double-panic guard: detected re-entrant panic and aborted cleanly with exit=2"
    else
        bad "double-panic guard: rc=$rc err=[$(cat "$work/r10.err")]"
    fi
else
    bad "double-panic guard: compile failed: $(cat "$work/c10.err")"
fi

echo "=== [11] Static x86_64-linux-musl panic + symbolized backtrace ==="
if "$G" native --target x86_64-linux-musl -g "$work/abort_demo.glorious" -o "$work/abort_musl" --library "$lib" >"$work/c11.out" 2>"$work/c11.err"; then
    rc=0
    timeout 30s "$work/abort_musl" >"$work/r11.out" 2>"$work/r11.err" || rc=$?
    if [ "$rc" -eq 2 ] \
        && grep -qE "panic at .*abort_demo\.glorious:3:[0-9]+: custom panic reason" "$work/r11.err" \
        && grep -Fq "stack backtrace:" "$work/r11.err" \
        && grep -Fq "inner_boom" "$work/r11.err" \
        && grep -Fq "middle_step" "$work/r11.err"; then
        ok "x86_64-linux-musl panic: exit=2, symbolized backtrace without execinfo.h"
    else
        bad "x86_64-linux-musl panic: rc=$rc err=[$(cat "$work/r11.err")]"
    fi
else
    bad "x86_64-linux-musl panic compile failed: $(cat "$work/c11.err")"
fi

echo "=== Panic Suite Summary: $passed passed, $failed failed ==="
[ "$failed" -eq 0 ]
