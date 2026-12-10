#!/usr/bin/env bash
# Regression tests for packages/apps/glorious_grep (strictly CPU-only).
# Covers:
#   1. UTF-8 scalar-value `.` matching ("caf. au" matches "café au", "caf€ au", "caf🦀 au")
#   2. Linear-time O(n*m) Thompson NFA (`x+y` on a 3 MB line of 'x' finishes in < 2s)
#   3. Clean binary file skipping (no false `0` count under `-c`/`-rc`, exit code 1 on no matches)
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
if [ -n "${GLORIOUS:-}" ]; then
    COMPILER="$GLORIOUS"
elif [ -x "$ROOT/build/bootstrap/glorious2" ]; then
    COMPILER="$ROOT/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    COMPILER="$(command -v glorious2-base)"
else
    echo "FAIL: no glorious compiler found (set GLORIOUS or build build/bootstrap/glorious2)" >&2
    exit 1
fi
LIB="${GLORIOUS_LIBRARY:-$ROOT/library}"
TMPDIR="$(mktemp -d /tmp/glorious-grep-test-XXXXXX)"
trap 'rm -rf "$TMPDIR"' EXIT

if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    RT="$GLORIOUS_RT"
elif [ -f "$ROOT/compiler/runtime/libglorious_rt.a" ]; then
    RT="$ROOT/compiler/runtime/libglorious_rt.a"
else
    RT="$TMPDIR/libglorious_rt.a"
    (ulimit -c 0; nice -n 19 ionice -c 3 env GLORIOUSC="$COMPILER" GLORIOUS_LIBRARY="$LIB" \
        sh "$ROOT/compiler/runtime/build.sh" "$RT")
fi

# Zero-unsafe & zero legacy effect syntax check
if grep -v '^[[:space:]]*//' "$ROOT/packages/apps/glorious_grep/main.glorious" | grep -qw "unsafe"; then
    echo "FAIL: glorious_grep/main.glorious must contain zero 'unsafe'!" >&2
    exit 1
fi

BIN="$TMPDIR/glorious_grep"
(ulimit -c 0; nice -n 19 ionice -c 3 env GLORIOUS_RT="$RT" \
    "$COMPILER" native --library "$LIB" "$ROOT/packages/apps/glorious_grep/main.glorious" -o "$BIN")

PASS=0
ok() {
    PASS=$((PASS + 1))
    printf '  PASS  %s\n' "$1"
}

echo "=== packages/apps/glorious_grep Regression Suite ==="

# 1. UTF-8 scalar-value `.` matching
printf 'café au lait\ncaf€ au\ncaf🦀 au\nplain line\n' > "$TMPDIR/utf8.txt"
utf8_cnt=$(timeout 30s "$BIN" -n "caf. au" "$TMPDIR/utf8.txt" | wc -l)
[ "$utf8_cnt" -eq 3 ] || { echo "FAIL: expected 3 UTF-8 dot matches, got $utf8_cnt" >&2; exit 1; }
timeout 30s "$BIN" -i "CAF. AU" "$TMPDIR/utf8.txt" | grep -q "café au lait"
timeout 30s "$BIN" --color=always "caf. au" "$TMPDIR/utf8.txt" | grep -q "1;31m"
ok "utf8_dot_matches_2_3_4_byte_codepoints"

# 2. Linear-time O(n*m) NFA on 3 MB line of 'x' with `x+y`
python3 -c 'import sys; sys.stdout.write("x" * 3000000 + "\n")' > "$TMPDIR/3mb.txt"
t0=$(date +%s%3N)
rc=0
timeout 30s "$BIN" "x+y" "$TMPDIR/3mb.txt" >/dev/null || rc=$?
t1=$(date +%s%3N)
elapsed=$((t1 - t0))
[ "$rc" -eq 1 ] || { echo "FAIL: expected exit code 1 on 3MB x+y mismatch, got $rc" >&2; exit 1; }
[ "$elapsed" -lt 2000 ] || { echo "FAIL: 3MB x+y took ${elapsed}ms (expected < 2000ms)" >&2; exit 1; }
printf '  INFO  3MB x+y completed in %dms (rc=%d)\n' "$elapsed" "$rc"
ok "linear_time_3mb_x_plus_y"

# 3. Clean binary file skipping
printf 'hello\x00world\n' > "$TMPDIR/bin.dat"
rc_bin=0
out_bin=$(timeout 30s "$BIN" "hello" "$TMPDIR/bin.dat") || rc_bin=$?
[ "$rc_bin" -eq 1 ] && [ -z "$out_bin" ] || { echo "FAIL: binary file normal search: rc=$rc_bin out=[$out_bin]" >&2; exit 1; }

rc_binc=0
out_binc=$(timeout 30s "$BIN" -c "hello" "$TMPDIR/bin.dat") || rc_binc=$?
[ "$rc_binc" -eq 1 ] && [ -z "$out_binc" ] || { echo "FAIL: binary file -c search: rc=$rc_binc out=[$out_binc]" >&2; exit 1; }

mkdir -p "$TMPDIR/mix"
cp "$TMPDIR/bin.dat" "$TMPDIR/mix/bin.dat"
printf 'hello there\n' > "$TMPDIR/mix/ok.txt"
out_mix=$(timeout 30s "$BIN" -rc "hello" "$TMPDIR/mix")
[ "$out_mix" = "$TMPDIR/mix/ok.txt:1" ] || { echo "FAIL: mixed dir -rc: got [$out_mix]" >&2; exit 1; }
ok "binary_file_skip_clean_no_false_zero_count"

# 4. Invalid regex exits with code 2
rc_bad=0
timeout 30s "$BIN" "[unclosed" "$TMPDIR/utf8.txt" >/dev/null 2>&1 || rc_bad=$?
[ "$rc_bad" -eq 2 ] || { echo "FAIL: expected exit code 2 on invalid regex, got $rc_bad" >&2; exit 1; }
ok "invalid_regex_exit_code_2"

echo "GLORIOUS_GREP_TESTS_PASSED: $PASS checks"
