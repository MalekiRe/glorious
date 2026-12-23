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
echo "--- ROUND 7 POSITIVE / STRESS TESTS (r7_01..r7_06) ---"
for f in "$DIR"/r7_*.glorious; do
  bn=$(basename "$f" .glorious)
  out="/tmp/rt_r7_$bn"
  rm -f "$out"
  echo "=== $bn ==="
  if timeout 15 "$CC" native "$f" -o "$out" --library "$LIB" >/tmp/rt_r7_cc.log 2>&1; then
    timeout 10 "$out" 2>&1
    echo "[EXIT: $?]"
  else
    rc=$?
    echo "[COMPILE FAILED: $rc]"
    head -n 10 /tmp/rt_r7_cc.log
  fi
done

echo ""
echo "--- ROUND 7 SOUNDNESS TESTS (s63..s70 — ALL MUST FAIL CHECK!) ---"
bypassed=0
caught=0
for f in "$DIR"/s63_*.glorious "$DIR"/s64_*.glorious "$DIR"/s65_*.glorious "$DIR"/s66_*.glorious "$DIR"/s67_*.glorious "$DIR"/s68_*.glorious "$DIR"/s69_*.glorious "$DIR"/s70_*.glorious; do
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
echo "Round 7 Soundness summary: $caught caught, $bypassed BYPASSED"
