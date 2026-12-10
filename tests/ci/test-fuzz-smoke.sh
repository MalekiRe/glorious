#!/usr/bin/env bash
# Fast deterministic CI smoke test for the Glorious 4-backend differential &
# adversarial crash fuzzer (`tests/fuzz/diff_fuzz.py`).
#
# Runs:
#   - 20 structure-aware valid Glorious programs (seed 42) across all 4 CPU backends:
#       1. LLVM native      (`glorious2 native`)
#       2. x86-64 direct    (`GLORIOUS_BACKEND=x86 glorious2 native`)
#       3. C99              (`glorious2 c` + `clang -O1 -std=c99`)
#       4. WebAssembly WASI (`glorious2 wasm` + `node` WASI preview1)
#   - 20 adversarial / mutated crash-fuzz inputs through `glorious2 check` (timeout 5s)
#
# Fails immediately (exit != 0) on any compiler crash, hang, panic, refusal of a
# valid generated program, or cross-backend exit-code / stdout mismatch.
set -euo pipefail

ulimit -c 0 2>/dev/null || true

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
DIFF_N="${FUZZ_DIFF_N:-20}"
CRASH_N="${FUZZ_CRASH_N:-20}"
SEED="${FUZZ_SEED:-42}"
WORKERS="${FUZZ_WORKERS:-8}"
DIFF_TIMEOUT="${FUZZ_DIFF_TIMEOUT:-15}"
CRASH_TIMEOUT="${FUZZ_CRASH_TIMEOUT:-5}"
KEEP_FAIL="${KEEP_FAIL:-0}"

find_glorious() {
    if [ -n "${GLORIOUS_BIN:-}" ] && [ -x "$GLORIOUS_BIN" ]; then
        printf '%s\n' "$GLORIOUS_BIN"
    elif [ -n "${GLORIOUS:-}" ] && [ -x "$GLORIOUS" ]; then
        printf '%s\n' "$GLORIOUS"
    elif [ -x "$ROOT/build/bootstrap/glorious2" ]; then
        printf '%s\n' "$ROOT/build/bootstrap/glorious2"
    elif [ -x "$ROOT/build/glorious2" ]; then
        printf '%s\n' "$ROOT/build/glorious2"
    elif command -v glorious2 >/dev/null 2>&1; then
        command -v glorious2
    elif command -v glorious2-base >/dev/null 2>&1; then
        command -v glorious2-base
    elif [ -x "$HOME/.local/bin/glorious2-base" ]; then
        printf '%s\n' "$HOME/.local/bin/glorious2-base"
    else
        printf '%s\n' "$ROOT/build/bootstrap/glorious2"
    fi
}

G="$(find_glorious)"
if [ ! -x "$G" ]; then
    echo "test-fuzz-smoke.sh: compiler not found at $G (set GLORIOUS=/path/to/glorious2)" >&2
    exit 1
fi

for tool in python3 clang node; do
    if ! command -v "$tool" >/dev/null 2>&1; then
        echo "test-fuzz-smoke.sh: required tool '$tool' not found in PATH" >&2
        exit 1
    fi
done

FINDINGS_DIR="$(mktemp -d "${TMPDIR:-/tmp}/glorious-fuzz-smoke.XXXXXX")"
STATUS=0
cleanup() {
    if [ "$STATUS" -eq 0 ] || [ "$KEEP_FAIL" = "0" ]; then
        rm -rf "$FINDINGS_DIR"
    else
        echo "test-fuzz-smoke.sh: findings preserved in $FINDINGS_DIR" >&2
    fi
}
trap cleanup EXIT

echo "=== Glorious Fuzz Smoke CI (diff=$DIFF_N, crash=$CRASH_N, seed=$SEED, compiler=$G) ==="
START_TS="$(date +%s)"

set +e
python3 "$ROOT/tests/fuzz/diff_fuzz.py" campaign \
    --diff-n "$DIFF_N" \
    --crash-n "$CRASH_N" \
    --seed "$SEED" \
    --workers "$WORKERS" \
    --diff-timeout "$DIFF_TIMEOUT" \
    --crash-timeout "$CRASH_TIMEOUT" \
    --compiler "$G" \
    --library "${GLORIOUS_LIBRARY:-$ROOT/library}" \
    --findings-dir "$FINDINGS_DIR"
STATUS=$?
set -e

END_TS="$(date +%s)"
ELAPSED=$((END_TS - START_TS))

if [ "$STATUS" -ne 0 ]; then
    echo "FAIL: test-fuzz-smoke.sh detected crash/hang/mismatch in ${ELAPSED}s" >&2
    if [ -d "$FINDINGS_DIR" ]; then
        find "$FINDINGS_DIR" -maxdepth 2 -type f | sort >&2 || true
    fi
    exit "$STATUS"
fi

echo "PASS: test-fuzz-smoke.sh ($DIFF_N 4-backend diff + $CRASH_N adversarial crash inputs) in ${ELAPSED}s"
