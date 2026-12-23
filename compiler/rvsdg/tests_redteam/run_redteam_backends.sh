#!/usr/bin/env bash
set -u

DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$DIR/.." && pwd)"
LIB="/home/malek/Projects/grandiose-lower/library"
RT="/home/malek/Projects/grandiose-lower/build/bootstrap/libglorious_rt.a"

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

# ------------------------------------------------------------------
# 1. b01_x86_stress (pure standalone: native, run, x86, x86-obj, c, wasm)
# ------------------------------------------------------------------
echo ""
echo "=== b01_x86_stress (standalone --library '') ==="
B1="$DIR/b01_x86_stress.glorious"

echo -n "native:  "
if timeout 15 "$CC" native "$B1" -o /tmp/rt_b01_nat --library "" >/tmp/rt_b.log 2>&1; then
  timeout 5 /tmp/rt_b01_nat; echo "exit=$? (expected 0)"
else echo "COMPILE FAIL: $(head -n 2 /tmp/rt_b.log | tr '\n' ' ')"; fi

echo -n "run(VM): "
timeout 15 "$CC" run "$B1" --library "" 2>&1 | tr '\n' ' '; echo ""

echo -n "x86:     "
if timeout 15 "$CC" x86 "$B1" -o /tmp/rt_b01_x86 --library "" >/tmp/rt_b.log 2>&1; then
  chmod +x /tmp/rt_b01_x86
  timeout 5 /tmp/rt_b01_x86; echo "exit=$? (expected 0)"
else echo "EMIT FAIL: $(head -n 2 /tmp/rt_b.log | tr '\n' ' ')"; fi

echo -n "x86-obj: "
if timeout 15 "$CC" x86-obj "$B1" -o /tmp/rt_b01.o --library "" >/tmp/rt_b.log 2>&1; then
  if command -v readelf >/dev/null 2>&1; then
    et=$(readelf -h /tmp/rt_b01.o 2>/dev/null | grep "Type:" | xargs)
    echo -n "[$et] "
  fi
  if clang /tmp/rt_b01.o -o /tmp/rt_b01_obj >/tmp/rt_b_obj.log 2>&1; then
    timeout 5 /tmp/rt_b01_obj; echo "exit=$? (expected 0)"
  else echo "LINK FAIL: $(head -n 2 /tmp/rt_b_obj.log | tr '\n' ' ')"; fi
else echo "EMIT FAIL: $(head -n 2 /tmp/rt_b.log | tr '\n' ' ')"; fi

echo -n "c99:     "
if timeout 15 "$CC" c "$B1" -o /tmp/rt_b01.c --library "" >/tmp/rt_b.log 2>&1; then
  if clang -O2 -Wall -Werror /tmp/rt_b01.c -o /tmp/rt_b01_c >/tmp/rt_b_c.log 2>&1; then
    timeout 5 /tmp/rt_b01_c; echo "exit=$? (expected 0)"
  else echo "CLANG FAIL: $(head -n 3 /tmp/rt_b_c.log | tr '\n' ' ')"; fi
else echo "EMIT FAIL"; fi

echo -n "wasm:    "
if timeout 15 "$CC" wasm "$B1" -o /tmp/rt_b01.wasm --library "" >/tmp/rt_b.log 2>&1; then
  if command -v node >/dev/null 2>&1; then
    node -e 'const fs=require("fs"); WebAssembly.instantiate(fs.readFileSync("/tmp/rt_b01.wasm")).then(r=>console.log("ret=" + r.instance.exports.main() + " (expected 0)")).catch(e=>console.log("WASM ERR:", e.message))' 2>&1
  else echo "WASM emitted (no node)"; fi
else echo "EMIT FAIL"; fi

# ------------------------------------------------------------------
# 2. b02_c99_stress (with stdlib: native vs c99 clang -O2 -Wall -Werror)
# ------------------------------------------------------------------
echo ""
echo "=== b02_c99_stress (native vs c99 with stdlib) ==="
B2="$DIR/b02_c99_stress.glorious"

echo "--- native ---"
if timeout 15 "$CC" native "$B2" -o /tmp/rt_b02_nat --library "$LIB" >/tmp/rt_b.log 2>&1; then
  timeout 5 /tmp/rt_b02_nat >/tmp/rt_b02_nat.out 2>&1
  echo "[nat EXIT: $?]"
  cat /tmp/rt_b02_nat.out
else echo "NATIVE FAIL: $(head -n 3 /tmp/rt_b.log)"; fi

echo "--- c99 (clang -O2 -Wall -Werror) ---"
if timeout 15 "$CC" c "$B2" -o /tmp/rt_b02.c --library "$LIB" >/tmp/rt_b.log 2>&1; then
  if clang -O2 -Wall -Werror /tmp/rt_b02.c "$RT" -lpthread -lm -o /tmp/rt_b02_c >/tmp/rt_b2_c.log 2>&1; then
    timeout 5 /tmp/rt_b02_c >/tmp/rt_b02_c.out 2>&1
    echo "[c99 EXIT: $?]"
    if diff -u /tmp/rt_b02_nat.out /tmp/rt_b02_c.out >/tmp/rt_b02.diff 2>&1; then
      echo "PARITY OK (native == c99 stdout)"
    else
      echo "PARITY MISMATCH:"
      cat /tmp/rt_b02.diff
    fi
  else
    echo "CLANG -Wall -Werror FAIL:"
    head -n 8 /tmp/rt_b2_c.log
  fi
else echo "C99 EMIT FAIL"; fi

# ------------------------------------------------------------------
# 3. b03_wasm_gpu_kernels (native, run, wasm, spirv, wgsl, ptx)
# ------------------------------------------------------------------
echo ""
echo "=== b03_wasm_gpu_kernels (WASM + SPIR-V + WGSL + PTX) ==="
B3="$DIR/b03_wasm_gpu_kernels.glorious"

echo -n "native:  "
if timeout 15 "$CC" native "$B3" -o /tmp/rt_b03_nat --library "" >/tmp/rt_b.log 2>&1; then
  timeout 5 /tmp/rt_b03_nat; echo "exit=$? (expected 0)"
else echo "COMPILE FAIL"; fi

echo -n "run(VM): "
timeout 15 "$CC" run "$B3" --library "" 2>&1 | tr '\n' ' '; echo ""

echo -n "wasm:    "
if timeout 15 "$CC" wasm "$B3" -o /tmp/rt_b03.wasm --library "" >/tmp/rt_b.log 2>&1; then
  if command -v node >/dev/null 2>&1; then
    node -e 'const fs=require("fs"); WebAssembly.instantiate(fs.readFileSync("/tmp/rt_b03.wasm")).then(r=>console.log("ret=" + r.instance.exports.main() + " (expected 0)")).catch(e=>console.log("WASM ERR:", e.message))' 2>&1
  else echo "WASM emitted"; fi
else echo "EMIT FAIL"; fi

echo -n "spirv:   "
if timeout 15 "$CC" spirv "$B3" -o /tmp/rt_b03.spv --library "" >/tmp/rt_b.log 2>&1; then
  sz=$(wc -c < /tmp/rt_b03.spv)
  if command -v spirv-val >/dev/null 2>&1; then
    if spirv-val /tmp/rt_b03.spv >/tmp/rt_spv.log 2>&1; then echo "VALID SPIR-V (${sz}B)"
    else echo "SPIRV-VAL FAIL: $(head -n 2 /tmp/rt_spv.log | tr '\n' ' ')"; fi
  else
    magic=$(od -An -tx4 -N4 /tmp/rt_b03.spv | xargs)
    echo "emitted ${sz}B magic=0x${magic} (no spirv-val)"
  fi
else echo "EMIT FAIL"; fi

echo -n "wgsl:    "
if timeout 15 "$CC" wgsl "$B3" -o /tmp/rt_b03.wgsl --library "" >/tmp/rt_b.log 2>&1; then
  echo "emitted $(wc -c < /tmp/rt_b03.wgsl)B ($(grep -c '^fn ' /tmp/rt_b03.wgsl) fns)"
else echo "EMIT FAIL"; fi

echo -n "ptx:     "
if timeout 15 "$CC" ptx "$B3" -o /tmp/rt_b03.ptx --library "" >/tmp/rt_b.log 2>&1; then
  echo "emitted $(wc -c < /tmp/rt_b03.ptx)B ($(grep -c '\.entry ' /tmp/rt_b03.ptx) entries)"
else echo "EMIT FAIL"; fi

# ------------------------------------------------------------------
# 4. b04_c_abi_layout (native, native -g + DWARF readelf -S, c99)
# ------------------------------------------------------------------
echo ""
echo "=== b04_c_abi_layout (native + DWARF -g + c99) ==="
B4="$DIR/b04_c_abi_layout.glorious"

echo "--- native ---"
if timeout 15 "$CC" native "$B4" -o /tmp/rt_b04_nat --library "$LIB" >/tmp/rt_b.log 2>&1; then
  timeout 5 /tmp/rt_b04_nat 2>&1
  echo "[nat EXIT: $?]"
else echo "NATIVE FAIL: $(head -n 3 /tmp/rt_b.log)"; fi

echo "--- native -g (DWARF check) ---"
if timeout 15 "$CC" native -g "$B4" -o /tmp/rt_b04_dbg --library "$LIB" >/tmp/rt_b.log 2>&1; then
  timeout 5 /tmp/rt_b04_dbg >/tmp/rt_b04_dbg.out 2>&1
  echo -n "[dbg EXIT: $?] "
  if command -v readelf >/dev/null 2>&1; then
    dsecs=$(readelf -S /tmp/rt_b04_dbg 2>/dev/null | grep -o '\.debug_[a-z_]*' | sort -u | tr '\n' ' ')
    echo "DWARF sections: ${dsecs:-NONE!}"
  else echo "(no readelf)"; fi
else echo "NATIVE -g FAIL: $(head -n 3 /tmp/rt_b.log)"; fi

echo "--- c99 (clang -O2 -Wall -Werror) ---"
if timeout 15 "$CC" c "$B4" -o /tmp/rt_b04.c --library "$LIB" >/tmp/rt_b.log 2>&1; then
  if clang -O2 -Wall -Werror /tmp/rt_b04.c "$RT" -lpthread -lm -o /tmp/rt_b04_c >/tmp/rt_b4_c.log 2>&1; then
    timeout 5 /tmp/rt_b04_c 2>&1
    echo "[c99 EXIT: $?]"
  else echo "CLANG FAIL: $(head -n 3 /tmp/rt_b4_c.log | tr '\n' ' ')"; fi
else echo "C99 EMIT FAIL"; fi
