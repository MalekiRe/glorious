#!/usr/bin/env bash
# Build all 4 Compiler & GPU Systems Lab flagships to WebAssembly (`--lib`).
# Strictly CPU-only.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"
if [ -z "${GLORIOUS:-}" ]; then
  if [ -x "$REPO_ROOT/build/bootstrap/glorious2" ]; then GLORIOUS="$REPO_ROOT/build/bootstrap/glorious2"
  elif command -v glorious2-base >/dev/null 2>&1; then GLORIOUS="$(command -v glorious2-base)"
  elif command -v glorious2 >/dev/null 2>&1; then GLORIOUS="$(command -v glorious2)"
  else GLORIOUS="$REPO_ROOT/build/bootstrap/glorious2"; fi
fi
LIBRARY="${GLORIOUS_LIBRARY:-$REPO_ROOT/library}"
WASM_OPT="${WASM_OPT:-$(command -v wasm-opt 2>/dev/null || echo "${HOME:-}/.cargo/bin/wasm-opt")}"

if [ ! -x "$GLORIOUS" ]; then
  echo "build.sh: compiler not found at $GLORIOUS (set GLORIOUS=...)" >&2
  exit 1
fi

LABS=(gpu_profiler_lab soa_warp_lab hotpatch_sim escape_room)

for lab in "${LABS[@]}"; do
  src="$SCRIPT_DIR/$lab/main.glorious"
  out="$SCRIPT_DIR/$lab/app.wasm"
  echo "==> Building $lab ($src -> $out)"
  (
    ulimit -c 0
    nice -n 19 ionice -c 3 timeout 30s \
      "$GLORIOUS" wasm --lib --library "$LIBRARY" "$src" -o "$out"
  )
  if [ -x "$WASM_OPT" ]; then
    (
      ulimit -c 0
      nice -n 19 ionice -c 3 timeout 30s \
        "$WASM_OPT" -O2 "$out" -o "$out"
    )
  fi
  ls -lh "$out"
done

echo "All 4 lab WASM binaries built successfully."
