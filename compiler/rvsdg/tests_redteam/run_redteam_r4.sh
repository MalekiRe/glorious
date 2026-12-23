#!/usr/bin/env bash
set -u

DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$DIR/.." && pwd)"
LIB="/home/malek/Projects/grandiose-lower/library"

if [ -n "${RVSDG_CC:-}" ]; then
  CC="$RVSDG_CC"
else
  CC="$ROOT/rvsdg_cc"
  if [ -x "$ROOT/rvsdg_cc_gen1" ] && [ "$ROOT/rvsdg_cc_gen1" -nt "$CC" ]; then
    CC="$ROOT/rvsdg_cc_gen1"
  fi
fi
echo "Using compiler: $CC"
echo "Library: $LIB"
echo "========================================"

echo ""
echo "--- ROUND 4 POSITIVE / STRESS TESTS (r4_01..r4_08) ---"
for f in "$DIR"/r4_*.glorious; do
  bn=$(basename "$f" .glorious)
  out="/tmp/rt_r4_$bn"
  rm -f "$out"
  echo "=== $bn ==="
  if timeout 15 "$CC" native "$f" -o "$out" --library "$LIB" >/tmp/rt_r4_cc.log 2>&1; then
    timeout 15 "$out" 2>&1
    echo "[EXIT: $?]"
  else
    rc=$?
    echo "[COMPILE FAILED: $rc]"
    head -n 8 /tmp/rt_r4_cc.log
  fi
done

echo ""
echo "--- ROUND 4 SOUNDNESS TESTS (s31..s38 — ALL MUST FAIL CHECK!) ---"
bypassed=0
caught=0
for f in "$DIR"/s31_*.glorious "$DIR"/s32_*.glorious "$DIR"/s33_*.glorious "$DIR"/s34_*.glorious "$DIR"/s35_*.glorious "$DIR"/s36_*.glorious "$DIR"/s37_*.glorious "$DIR"/s38_*.glorious; do
  bn=$(basename "$f" .glorious)
  res=$(timeout 15 "$CC" check "$f" --library "$LIB" 2>&1)
  rc=$?
  if [ $rc -eq 0 ]; then
    echo "BYPASSED [BUG]: $bn (exit 0)"
    bypassed=$((bypassed + 1))
  else
    echo "CAUGHT   [OK ]: $bn -> $(echo "$res" | head -n 1)"
    caught=$((caught + 1))
  fi
done
echo "Round 4 Soundness summary: $caught caught, $bypassed BYPASSED"
