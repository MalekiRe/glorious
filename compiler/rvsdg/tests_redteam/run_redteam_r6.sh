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
echo "--- ROUND 6 POSITIVE / STRESS TESTS (r6_01..r6_06) ---"
for f in "$DIR"/r6_01_*.glorious "$DIR"/r6_02_*.glorious "$DIR"/r6_03_*.glorious "$DIR"/r6_04_*.glorious "$DIR"/r6_06_*.glorious; do
  bn=$(basename "$f" .glorious)
  out="/tmp/rt_r6_$bn"
  rm -f "$out"
  echo "=== $bn ==="
  if timeout 15 "$CC" native "$f" -o "$out" --library "$LIB" >/tmp/rt_r6_cc.log 2>&1; then
    timeout 10 "$out" 2>&1
    echo "[EXIT: $?]"
  else
    rc=$?
    echo "[COMPILE FAILED: $rc]"
    head -n 10 /tmp/rt_r6_cc.log
  fi
done

echo ""
echo "=== r6_05_backend_parity_torture (ALL BACKENDS: native, run, c99, x86, x86-obj, wasm) ==="
R6_05="$DIR/r6_05_backend_parity_torture.glorious"
rm -f /tmp/rt_r6_05_nat /tmp/rt_r6_05.c /tmp/rt_r6_05_c /tmp/rt_r6_05.s /tmp/rt_r6_05_x86 /tmp/rt_r6_05.o /tmp/rt_r6_05_x86o /tmp/rt_r6_05.wasm
if timeout 15 "$CC" native "$R6_05" -o /tmp/rt_r6_05_nat --library '' >/tmp/rt_r6_cc.log 2>&1; then
  timeout 10 /tmp/rt_r6_05_nat; echo "native:  exit=$? (expected 0)"
else echo "native:  COMPILE FAIL"; head -n 5 /tmp/rt_r6_cc.log; fi
timeout 10 "$CC" run "$R6_05" --library '' >/dev/null 2>&1; echo "run(VM): exit=$? (expected 0)"
if timeout 15 "$CC" c "$R6_05" -o /tmp/rt_r6_05.c --library '' >/tmp/rt_r6_cc.log 2>&1 \
   && clang -O2 -Wall -Werror -Wno-unused-function -Wno-unused-variable -Wno-unused-but-set-variable /tmp/rt_r6_05.c -lm -o /tmp/rt_r6_05_c >/tmp/rt_r6_cc.log 2>&1; then
  timeout 10 /tmp/rt_r6_05_c; echo "c99:     exit=$? (expected 0)"
else echo "c99:     COMPILE FAIL"; head -n 8 /tmp/rt_r6_cc.log; fi
if timeout 15 "$CC" x86 "$R6_05" -o /tmp/rt_r6_05_x86 --library '' >/tmp/rt_r6_cc.log 2>&1; then
  chmod +x /tmp/rt_r6_05_x86
  timeout 10 /tmp/rt_r6_05_x86; echo "x86:     exit=$? (expected 0)"
else echo "x86:     COMPILE FAIL"; head -n 8 /tmp/rt_r6_cc.log; fi
if timeout 15 "$CC" x86-obj "$R6_05" -o /tmp/rt_r6_05.o --library '' >/tmp/rt_r6_cc.log 2>&1 \
   && clang /tmp/rt_r6_05.o -lm -o /tmp/rt_r6_05_x86o >/tmp/rt_r6_cc.log 2>&1; then
  timeout 10 /tmp/rt_r6_05_x86o; echo "x86-obj: exit=$? (expected 0)"
else echo "x86-obj: COMPILE FAIL"; head -n 8 /tmp/rt_r6_cc.log; fi
if timeout 15 "$CC" wasm "$R6_05" -o /tmp/rt_r6_05.wasm --library '' >/tmp/rt_r6_cc.log 2>&1; then
  node -e 'const fs=require("fs");const m=new WebAssembly.Module(fs.readFileSync("/tmp/rt_r6_05.wasm"));const i=new WebAssembly.Instance(m,{});console.log("wasm:    ret="+i.exports.main()+" (expected 0)");' 2>&1 || echo "wasm:    RUN FAIL"
else echo "wasm:    COMPILE FAIL"; head -n 5 /tmp/rt_r6_cc.log; fi

echo ""
echo "--- ROUND 6 SOUNDNESS TESTS (s45..s62 — ALL MUST FAIL CHECK!) ---"
bypassed=0
caught=0
for f in "$DIR"/s45_*.glorious "$DIR"/s46_*.glorious "$DIR"/s47_*.glorious "$DIR"/s48_*.glorious "$DIR"/s49_*.glorious "$DIR"/s50_*.glorious "$DIR"/s51_*.glorious "$DIR"/s52_*.glorious "$DIR"/s53_*.glorious "$DIR"/s54_*.glorious "$DIR"/s55_*.glorious "$DIR"/s56_*.glorious "$DIR"/s57_*.glorious "$DIR"/s58_*.glorious "$DIR"/s59_*.glorious "$DIR"/s60_*.glorious "$DIR"/s61_*.glorious "$DIR"/s62_*.glorious; do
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
echo "Round 6 Soundness summary: $caught caught, $bypassed BYPASSED"
