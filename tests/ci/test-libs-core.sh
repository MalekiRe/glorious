#!/usr/bin/env bash
# Core First-Party Glorious Packages Verification Suite (strictly CPU-only).
# Compiles & runs:
#   1. packages/serde  (Zero-macro RFC 8259 JSON, TOML, RFC 8949 CBOR)
#   2. packages/cli    (Zero-macro struct-driven CLI parser & auto-help)
#   3. packages/regex  (Thompson NFA regex, Hinnant/RFC 3339 datetime, effect tracing)
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
if [ -n "${GLORIOUS:-}" ]; then
    :
elif [ -x "$ROOT/build/bootstrap/glorious2" ]; then
    GLORIOUS="$ROOT/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    GLORIOUS="$(command -v glorious2-base)"
elif command -v glorious2 >/dev/null 2>&1; then
    GLORIOUS="$(command -v glorious2)"
else
    GLORIOUS="$ROOT/build/bootstrap/glorious2"
fi
LIB="${GLORIOUS_LIBRARY:-$ROOT/library}"
TMPDIR="$(mktemp -d /tmp/glorious-libs-core-XXXXXX)"
trap 'rm -rf "$TMPDIR"' EXIT

if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    RT="$GLORIOUS_RT"
elif [ -f "$ROOT/compiler/runtime/libglorious_rt.a" ]; then
    RT="$ROOT/compiler/runtime/libglorious_rt.a"
else
    echo "=== [0] Building temporary native runtime into $TMPDIR/libglorious_rt.a ==="
    RT="$TMPDIR/libglorious_rt.a"
    (ulimit -c 0; nice -n 19 ionice -c 3 env GLORIOUSC="$GLORIOUS" GLORIOUS_LIBRARY="$LIB" \
        sh "$ROOT/compiler/runtime/build.sh" "$RT")
fi

export GLORIOUS_LIBRARY="$LIB"
export GLORIOUS_RT="$RT"

PASS=0
FAIL=0

ok() {
    PASS=$((PASS + 1))
    printf 'PASS %s\n' "$1"
}

bad() {
    FAIL=$((FAIL + 1))
    printf 'FAIL %s: %s\n' "$1" "$2" >&2
}

echo "=== [1] Library --lib checks ==="
for entry in \
    "serde_lib:$ROOT/packages/serde/serde.glorious" \
    "cli_lib:$ROOT/packages/cli/cli.glorious" \
    "regex_lib:$ROOT/packages/regex/lib.glorious"; do
    name="${entry%%:*}"
    src="${entry#*:}"
    if (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" check --lib --library "$LIB" "$src" > "$TMPDIR/$name.log" 2>&1); then
        ok "check_$name"
    else
        bad "check_$name" "$(cat "$TMPDIR/$name.log")"
    fi
done

echo "=== [2] Native compile & run: packages/serde ==="
if (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" native --library "$LIB" \
    "$ROOT/packages/serde/tests.glorious" -o "$TMPDIR/test_serde" > "$TMPDIR/test_serde.build.log" 2>&1); then
    if timeout 30s "$TMPDIR/test_serde" | tee "$TMPDIR/test_serde.run.log" && grep -q "SERDE_TESTS_PASSED" "$TMPDIR/test_serde.run.log"; then
        ok "native_packages_serde"
    else
        bad "native_packages_serde" "runtime test failure"
    fi
else
    bad "native_packages_serde" "compile failed: $(cat "$TMPDIR/test_serde.build.log")"
fi

echo "=== [3] Native compile & run: packages/cli ==="
if (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" native --library "$LIB" \
    "$ROOT/packages/cli/tests.glorious" -o "$TMPDIR/test_cli" > "$TMPDIR/test_cli.build.log" 2>&1); then
    if timeout 30s "$TMPDIR/test_cli" | tee "$TMPDIR/test_cli.run.log" && grep -q "CLI_TESTS_PASSED" "$TMPDIR/test_cli.run.log"; then
        ok "native_packages_cli"
    else
        bad "native_packages_cli" "runtime test failure"
    fi
else
    bad "native_packages_cli" "compile failed: $(cat "$TMPDIR/test_cli.build.log")"
fi

echo "=== [4] Native compile & run: packages/regex (regex + datetime + tracing) ==="
if (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" native --library "$LIB" \
    "$ROOT/packages/regex/tests.glorious" -o "$TMPDIR/test_regex" > "$TMPDIR/test_regex.build.log" 2>&1); then
    if timeout 30s "$TMPDIR/test_regex" | tee "$TMPDIR/test_regex.run.log" && grep -q "REGEX_DATETIME_TRACING_TESTS_PASSED" "$TMPDIR/test_regex.run.log"; then
        ok "native_packages_regex"
    else
        bad "native_packages_regex" "runtime test failure"
    fi
else
    bad "native_packages_regex" "compile failed: $(cat "$TMPDIR/test_regex.build.log")"
fi

echo "=== [5] Native compile & run: packages/apps/glorious_grep (UTF-8 dot, 3MB x+y, binary skip) ==="
if (GLORIOUS="$GLORIOUS" GLORIOUS_LIBRARY="$LIB" GLORIOUS_RT="$RT" \
    bash "$ROOT/packages/apps/glorious_grep/test.sh" | tee "$TMPDIR/test_grep.run.log") \
    && grep -q "GLORIOUS_GREP_TESTS_PASSED" "$TMPDIR/test_grep.run.log"; then
    ok "native_packages_glorious_grep"
else
    bad "native_packages_glorious_grep" "glorious_grep regression test failure"
fi

echo "=== [6] Idiom & safety audit (zero legacy effect syntax, zero unsafe) ==="
if ! grep -rnE '\{[^}]*\|' "$ROOT/packages/serde" "$ROOT/packages/cli" "$ROOT/packages/regex" "$ROOT/packages/apps/glorious_grep/main.glorious" > /dev/null 2>&1; then
    ok "no_legacy_effect_row_syntax"
else
    bad "no_legacy_effect_row_syntax" "found legacy {| E} effect syntax"
fi

if ! grep -rn '\bunsafe\b' "$ROOT/packages/serde" "$ROOT/packages/cli" "$ROOT/packages/regex" > /dev/null 2>&1 \
    && ! grep -v '^[[:space:]]*//' "$ROOT/packages/apps/glorious_grep/main.glorious" | grep -qw "unsafe"; then
    ok "zero_unsafe_blocks"
else
    bad "zero_unsafe_blocks" "found unexpected unsafe keyword"
fi

echo "=== LIBS-CORE SUITE: $PASS passed, $FAIL failed ==="
[ "$FAIL" -eq 0 ]
