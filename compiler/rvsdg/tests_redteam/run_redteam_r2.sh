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
echo "========================================"

echo ""
echo "--- ROUND 2 POSITIVE / STRESS TESTS ---"
for f in "$DIR"/r2_*.glorious; do
  bn=$(basename "$f" .glorious)
  out="/tmp/rt_r2_$bn"
  rm -f "$out"
  echo "=== $bn ==="
  if timeout 10 "$CC" native "$f" -o "$out" --library "$LIB" >/tmp/rt_r2_cc.log 2>&1; then
    timeout 3 "$out" 2>&1
    echo "[EXIT: $?]"
  else
    rc=$?
    echo "[COMPILE FAILED: $rc]"
    head -n 5 /tmp/rt_r2_cc.log
  fi
done

echo ""
echo "--- ROUND 2 SOUNDNESS TESTS (s15..s23 — ALL MUST FAIL CHECK!) ---"
bypassed=0
caught=0
for f in "$DIR"/s15_*.glorious "$DIR"/s16_*.glorious "$DIR"/s17_*.glorious "$DIR"/s18_*.glorious "$DIR"/s19_*.glorious "$DIR"/s20_*.glorious "$DIR"/s21_*.glorious "$DIR"/s22_*.glorious "$DIR"/s23_*.glorious; do
  bn=$(basename "$f" .glorious)
  res=$(timeout 10 "$CC" check "$f" --library "$LIB" 2>&1)
  rc=$?
  if [ $rc -eq 0 ]; then
    echo "BYPASSED [BUG]: $bn (exit 0)"
    bypassed=$((bypassed + 1))
  else
    echo "CAUGHT   [OK ]: $bn -> $(echo "$res" | head -n 1)"
    caught=$((caught + 1))
  fi
done
echo "Round 2 Soundness summary: $caught caught, $bypassed BYPASSED"
