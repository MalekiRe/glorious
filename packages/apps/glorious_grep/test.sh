#!/usr/bin/env bash
# Regression tests for packages/apps/glorious_grep (strictly CPU-only).
# Covers:
#   1. UTF-8 scalar-value `.` and character class matching ("caf. au", "^caf[^a-z] au$")
#   2. Linear-time O(n*m) Thompson NFA / PikeVM (`x+y` on 3 MB of 'x' < 2s, `(a+)+b` on 100 'a's)
#   3. GNU-grep-compatible binary file handling (Binary file <path> matches, -c, -l, -I)
#   4. Standard grep flags (-i, -n, -c, -v, -l, -r, -F, -I) & exit codes (0, 1, 2)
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

# 1. UTF-8 scalar-value `.` and negated class matching
printf 'café au lait\ncaf€ au\ncaf🦀 au\nplain line\n' > "$TMPDIR/utf8.txt"
utf8_cnt=$(timeout 30s "$BIN" -n "caf. au" "$TMPDIR/utf8.txt" | wc -l)
[ "$utf8_cnt" -eq 3 ] || { echo "FAIL: expected 3 UTF-8 dot matches, got $utf8_cnt" >&2; exit 1; }
neg_cnt=$(timeout 30s "$BIN" "^caf[^a-z] au$" "$TMPDIR/utf8.txt" | wc -l)
[ "$neg_cnt" -eq 2 ] || { echo "FAIL: expected 2 UTF-8 negated-class matches, got $neg_cnt" >&2; exit 1; }
timeout 30s "$BIN" -i "CAF. AU" "$TMPDIR/utf8.txt" | grep -q "café au lait"
timeout 30s "$BIN" --color=always "caf. au" "$TMPDIR/utf8.txt" | grep -q "1;31m"
ok "utf8_dot_and_class_2_3_4_byte_codepoints"

# 2. Linear-time O(n*m) PikeVM on 3 MB line of 'x' with `x+y` and ReDoS `(a+)+b`
python3 -c 'import sys; sys.stdout.write("x" * 3000000 + "\n")' > "$TMPDIR/3mb.txt"
t0=$(date +%s%3N)
rc=0
timeout 30s "$BIN" "x+y" "$TMPDIR/3mb.txt" >/dev/null || rc=$?
t1=$(date +%s%3N)
elapsed=$((t1 - t0))
[ "$rc" -eq 1 ] || { echo "FAIL: expected exit code 1 on 3MB x+y mismatch, got $rc" >&2; exit 1; }
[ "$elapsed" -lt 2000 ] || { echo "FAIL: 3MB x+y took ${elapsed}ms (expected < 2000ms)" >&2; exit 1; }
printf '  INFO  3MB x+y completed in %dms (rc=%d)\n' "$elapsed" "$rc"

python3 -c 'import sys; sys.stdout.write("a" * 100 + "\n")' > "$TMPDIR/redos.txt"
rc_redos=0
timeout 30s "$BIN" "(a+)+b" "$TMPDIR/redos.txt" >/dev/null || rc_redos=$?
[ "$rc_redos" -eq 1 ] || { echo "FAIL: expected exit code 1 on (a+)+b mismatch, got $rc_redos" >&2; exit 1; }
ok "linear_time_3mb_x_plus_y_and_redos"

# 3. GNU-grep-compatible binary file handling (default & -I)
printf 'hello\x00world\n' > "$TMPDIR/bin.dat"

# Default normal match: prints "Binary file <path> matches" and exits 0 (never prints raw binary!)
rc_bin=0
out_bin=$(timeout 30s "$BIN" "hello" "$TMPDIR/bin.dat") || rc_bin=$?
[ "$rc_bin" -eq 0 ] && [ "$out_bin" = "Binary file $TMPDIR/bin.dat matches" ] \
    || { echo "FAIL: binary file normal match: rc=$rc_bin out=[$out_bin]" >&2; exit 1; }

# Default normal non-match: exits 1 with no output
rc_bin_miss=0
out_bin_miss=$(timeout 30s "$BIN" "zzz_nope" "$TMPDIR/bin.dat") || rc_bin_miss=$?
[ "$rc_bin_miss" -eq 1 ] && [ -z "$out_bin_miss" ] \
    || { echo "FAIL: binary file normal non-match: rc=$rc_bin_miss out=[$out_bin_miss]" >&2; exit 1; }

# Count mode (-c) on binary file: matches GNU grep -c (1/rc=0 on match, 0/rc=1 on miss)
rc_binc=0
out_binc=$(timeout 30s "$BIN" -c "hello" "$TMPDIR/bin.dat") || rc_binc=$?
[ "$rc_binc" -eq 0 ] && [ "$out_binc" = "1" ] \
    || { echo "FAIL: binary file -c match: rc=$rc_binc out=[$out_binc]" >&2; exit 1; }

rc_binc_miss=0
out_binc_miss=$(timeout 30s "$BIN" -c "zzz_nope" "$TMPDIR/bin.dat") || rc_binc_miss=$?
[ "$rc_binc_miss" -eq 1 ] && [ "$out_binc_miss" = "0" ] \
    || { echo "FAIL: binary file -c non-match: rc=$rc_binc_miss out=[$out_binc_miss]" >&2; exit 1; }

# Skip binary mode (-I / -Ic): matches GNU grep -I / -Ic
rc_bin_I=0
out_bin_I=$(timeout 30s "$BIN" -I "hello" "$TMPDIR/bin.dat") || rc_bin_I=$?
[ "$rc_bin_I" -eq 1 ] && [ -z "$out_bin_I" ] \
    || { echo "FAIL: binary file -I: rc=$rc_bin_I out=[$out_bin_I]" >&2; exit 1; }

rc_bin_Ic=0
out_bin_Ic=$(timeout 30s "$BIN" -Ic "hello" "$TMPDIR/bin.dat") || rc_bin_Ic=$?
[ "$rc_bin_Ic" -eq 1 ] && [ "$out_bin_Ic" = "0" ] \
    || { echo "FAIL: binary file -Ic: rc=$rc_bin_Ic out=[$out_bin_Ic]" >&2; exit 1; }

# Mixed dir -rc and -rIc
mkdir -p "$TMPDIR/mix"
cp "$TMPDIR/bin.dat" "$TMPDIR/mix/bin.dat"
printf 'hello there\n' > "$TMPDIR/mix/ok.txt"
out_mix_rc=$(timeout 30s "$BIN" -rc "hello" "$TMPDIR/mix" | sort)
exp_mix_rc=$(printf '%s\n%s\n' "$TMPDIR/mix/bin.dat:1" "$TMPDIR/mix/ok.txt:1" | sort)
[ "$out_mix_rc" = "$exp_mix_rc" ] || { echo "FAIL: mixed dir -rc: got [$out_mix_rc]" >&2; exit 1; }

out_mix_rIc=$(timeout 30s "$BIN" -rIc "hello" "$TMPDIR/mix" | sort)
exp_mix_rIc=$(printf '%s\n%s\n' "$TMPDIR/mix/bin.dat:0" "$TMPDIR/mix/ok.txt:1" | sort)
[ "$out_mix_rIc" = "$exp_mix_rIc" ] || { echo "FAIL: mixed dir -rIc: got [$out_mix_rIc]" >&2; exit 1; }
ok "binary_file_gnu_grep_parity"

# 4. -v (invert-match) and -l (files-with-matches)
out_v=$(timeout 30s "$BIN" -vn "caf. au" "$TMPDIR/utf8.txt")
[ "$out_v" = "4:plain line" ] || { echo "FAIL: -vn got [$out_v]" >&2; exit 1; }
out_l=$(timeout 30s "$BIN" -l "plain" "$TMPDIR/utf8.txt" "$TMPDIR/mix/ok.txt")
[ "$out_l" = "$TMPDIR/utf8.txt" ] || { echo "FAIL: -l got [$out_l]" >&2; exit 1; }
ok "invert_match_and_files_with_matches"

# 5. Invalid regex exits with code 2
rc_bad=0
timeout 30s "$BIN" "[unclosed" "$TMPDIR/utf8.txt" >/dev/null 2>&1 || rc_bad=$?
[ "$rc_bad" -eq 2 ] || { echo "FAIL: expected exit code 2 on invalid regex, got $rc_bad" >&2; exit 1; }
ok "invalid_regex_exit_code_2"

echo "GLORIOUS_GREP_TESTS_PASSED: $PASS checks"
