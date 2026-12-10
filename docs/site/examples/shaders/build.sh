#!/usr/bin/env bash
# Build all 3 WebGPU + PTX + WASM shader flagships from single-source Glorious.
# CPU-ONLY: compiles WGSL, PTX (sm_86), and WASM (--lib) without touching the GPU.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"

if [ -z "${GLORIOUS:-}" ]; then
    if [ -x "$ROOT/build/bootstrap/glorious2" ]; then GLORIOUS="$ROOT/build/bootstrap/glorious2"
    elif command -v glorious2-base >/dev/null 2>&1; then GLORIOUS="$(command -v glorious2-base)"
    elif command -v glorious2 >/dev/null 2>&1; then GLORIOUS="$(command -v glorious2)"
    else GLORIOUS="$ROOT/build/bootstrap/glorious2"; fi
fi
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$ROOT/library}"
WASM_OPT="${WASM_OPT:-$(command -v wasm-opt 2>/dev/null || echo "${HOME:-}/.cargo/bin/wasm-opt")}"

if [ ! -x "$GLORIOUS" ]; then
    echo "build.sh: compiler not found at $GLORIOUS (set GLORIOUS=/path/to/glorious2-base)" >&2
    exit 1
fi

DEMOS=(raymarch_sdf gaussian_splat path_tracer)

echo "=== Building Glorious Shader Flagships ==="
echo "  Compiler : $GLORIOUS"
echo "  Library  : $GLORIOUS_LIBRARY"
echo "  wasm-opt : ${WASM_OPT:-none}"
echo ""

for demo in "${DEMOS[@]}"; do
    dir="$SCRIPT_DIR/$demo"
    src="$dir/main.glorious"
    wasm_out="$dir/app.wasm"
    wasm_tmp="$dir/.app.raw.wasm"
    wgsl_out="$dir/kernel.wgsl"
    ptx_out="$dir/kernel.ptx"

    echo "[$demo] Compiling WGSL, PTX (sm_86), and WASM (--lib)..."
    (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" wgsl "$src" -o "$wgsl_out")
    (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" ptx --sm sm_86 "$src" -o "$ptx_out")
    (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" wasm --lib "$src" -o "$wasm_tmp")

    if [ -n "${WASM_OPT:-}" ] && [ -x "$WASM_OPT" ]; then
        (ulimit -c 0; nice -n 19 ionice -c 3 "$WASM_OPT" -O3 "$wasm_tmp" -o "$wasm_out")
        rm -f "$wasm_tmp"
    else
        mv "$wasm_tmp" "$wasm_out"
    fi

    printf "  OK: app.wasm (%s), kernel.wgsl (%s), kernel.ptx (%s)\n" \
        "$(wc -c < "$wasm_out" | tr -d ' ') B" \
        "$(wc -c < "$wgsl_out" | tr -d ' ') B" \
        "$(wc -c < "$ptx_out" | tr -d ' ') B"
done

echo ""
echo "=== All 3 shader flagships built cleanly! ==="
