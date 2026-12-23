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
echo "--- ROUND 3 POSITIVE / STRESS TESTS ---"
for f in "$DIR"/r3_*.glorious; do
  bn=$(basename "$f" .glorious)
  out="/tmp/rt_r3_$bn"
  rm -f "$out"
  echo "=== $bn ==="
  if timeout 10 "$CC" native "$f" -o "$out" --library "$LIB" >/tmp/rt_r3_cc.log 2>&1; then
    timeout 3 "$out" 2>&1
    echo "[EXIT: $?]"
  else
    rc=$?
    echo "[COMPILE FAILED: $rc]"
    head -n 5 /tmp/rt_r3_cc.log
  fi
done

echo ""
echo "--- ROUND 3 SOUNDNESS TESTS (s24..s30 — ALL MUST FAIL CHECK!) ---"
bypassed=0
caught=0
for f in "$DIR"/s24_*.glorious "$DIR"/s25_*.glorious "$DIR"/s26_*.glorious "$DIR"/s27_*.glorious "$DIR"/s28_*.glorious "$DIR"/s29_*.glorious "$DIR"/s30_*.glorious; do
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
echo "Round 3 Soundness summary: $caught caught, $bypassed BYPASSED"
