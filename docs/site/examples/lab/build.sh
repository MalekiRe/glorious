#!/usr/bin/env bash
# Build all 4 Compiler & GPU Systems Lab flagships to WebAssembly (`--lib`).
# Strictly CPU-only.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"
GLORIOUS="${GLORIOUS:-/home/malek/.local/bin/glorious2-base}"
LIBRARY="${GLORIOUS_LIBRARY:-$REPO_ROOT/library}"
WASM_OPT="${WASM_OPT:-$(command -v wasm-opt || echo /home/malek/.cargo/bin/wasm-opt)}"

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
