#!/usr/bin/env bash
set -u

DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$DIR/.." && pwd)"
LIB="/home/malek/Projects/grandiose-lower/library"

# Pick compiler binary (overrideable via RVSDG_CC env var)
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
echo "--- POSITIVE / ADVERSARIAL RUNTIME TESTS ---"
for f in "$DIR"/t*.glorious; do
  bn=$(basename "$f" .glorious)
  out="/tmp/rt_run_$bn"
  rm -f "$out"
  echo "=== $bn ==="
  if timeout 10 "$CC" native "$f" -o "$out" --library "$LIB" >/tmp/rt_cc.log 2>&1; then
    timeout 3 "$out" 2>&1
    rc=$?
    echo "[EXIT: $rc]"
  else
    rc=$?
    echo "[COMPILE FAILED: $rc]"
    head -n 5 /tmp/rt_cc.log
  fi
done

echo ""
echo "--- NEGATIVE / SOUNDNESS TESTS (ALL MUST FAIL CHECK!) ---"
bypassed=0
caught=0
for f in "$DIR"/s*.glorious; do
  bn=$(basename "$f" .glorious)
  res=$(timeout 10 "$CC" check "$f" --library "$LIB" 2>&1)
  rc=$?
  if [ $rc -eq 0 ]; then
    echo "BYPASSED [BUG]: $bn (exit 0)"
    bypassed=$((bypassed + 1))
  else
    first=$(echo "$res" | head -n 1)
    echo "CAUGHT   [OK ]: $bn -> $first"
    caught=$((caught + 1))
  fi
done
echo "Soundness summary: $caught caught, $bypassed BYPASSED"

echo ""
echo "--- BACKEND PARITY (t14_backend_parity.glorious) ---"
PF="$DIR/t14_backend_parity.glorious"
echo -n "native: "
if timeout 10 "$CC" native "$PF" -o /tmp/rt_par_nat --library "$LIB" >/dev/null 2>&1; then
  timeout 3 /tmp/rt_par_nat 2>&1
else echo "COMPILE FAIL"; fi

echo -n "run:    "
timeout 10 "$CC" run "$PF" --library "$LIB" 2>&1

echo -n "c99:    "
if timeout 10 "$CC" c "$PF" -o /tmp/rt_par.c --library "$LIB" >/dev/null 2>&1; then
  if clang -O2 -Wall -Werror /tmp/rt_par.c -o /tmp/rt_par_c >/tmp/rt_c.log 2>&1; then
    timeout 3 /tmp/rt_par_c 2>&1; echo "exit=$?"
  else echo "CLANG FAIL: $(head -n 2 /tmp/rt_c.log | tr '\n' ' ')"; fi
else echo "EMIT FAIL"; fi

echo -n "x86:    "
if timeout 10 "$CC" x86 "$PF" -o /tmp/rt_par_x86 --library "$LIB" >/dev/null 2>&1; then
  chmod +x /tmp/rt_par_x86; timeout 3 /tmp/rt_par_x86 2>&1; echo "exit=$?"
else echo "EMIT FAIL"; fi

echo -n "wasm:   "
if timeout 10 "$CC" wasm "$PF" -o /tmp/rt_par.wasm --library "$LIB" >/dev/null 2>&1; then
  node -e 'const fs=require("fs"); WebAssembly.instantiate(fs.readFileSync("/tmp/rt_par.wasm")).then(r=>console.log("ret=", r.instance.exports.main ? r.instance.exports.main() : "no main")).catch(e=>console.log("WASM ERR:", e.message))' 2>&1
else echo "EMIT FAIL"; fi
