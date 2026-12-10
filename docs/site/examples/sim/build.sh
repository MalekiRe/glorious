#!/usr/bin/env bash
# Build all 3 Physics, Particles & Simulation flagships (CPU-only):
#   - Glorious -> zero-import WebAssembly (`app.wasm`) + Binaryen `wasm-opt -O3`
#   - Glorious `#[gpu_kernel]` -> WebGPU WGSL (`kernel.wgsl`) + NVIDIA PTX (`kernel.ptx`)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"

if [ -z "${GLORIOUS:-}" ]; then
  if [ -x "$REPO_ROOT/build/bootstrap/glorious2" ]; then GLORIOUS="$REPO_ROOT/build/bootstrap/glorious2"
  elif command -v glorious2-base >/dev/null 2>&1; then GLORIOUS="$(command -v glorious2-base)"
  elif command -v glorious2 >/dev/null 2>&1; then GLORIOUS="$(command -v glorious2)"
  else GLORIOUS="$REPO_ROOT/build/bootstrap/glorious2"; fi
fi
LIB_DIR="${GLORIOUS_LIBRARY:-$REPO_ROOT/library}"
WASM_OPT="${WASM_OPT:-$(command -v wasm-opt 2>/dev/null || echo "${HOME:-}/.cargo/bin/wasm-opt")}"

if [[ ! -x "$GLORIOUS" ]]; then
  echo "error: Glorious compiler not found at $GLORIOUS" >&2
  exit 1
fi

run_cpu() {
  ulimit -c 0
  nice -n 19 ionice -c 3 timeout 30s "$@"
}

EXAMPLES=(boids_galaxy falling_sand verlet_cloth)

for name in "${EXAMPLES[@]}"; do
  dir="$SCRIPT_DIR/$name"
  echo "==> Building $name"

  run_cpu "$GLORIOUS" wasm --lib "$dir/main.glorious" -o "$dir/app.wasm" --library "$LIB_DIR"
  if [[ -x "$WASM_OPT" ]]; then
    run_cpu "$WASM_OPT" -O3 "$dir/app.wasm" -o "$dir/app.wasm"
  fi

  if [[ -f "$dir/kernel.glorious" ]]; then
    run_cpu "$GLORIOUS" wgsl "$dir/kernel.glorious" -o "$dir/kernel.wgsl" --library "$LIB_DIR"
    run_cpu "$GLORIOUS" ptx  "$dir/kernel.glorious" -o "$dir/kernel.ptx"  --library "$LIB_DIR"
  fi

  ls -lh "$dir/app.wasm" "$dir/kernel.wgsl" "$dir/kernel.ptx"
done

echo "==> All 3 simulation flagships built cleanly."
