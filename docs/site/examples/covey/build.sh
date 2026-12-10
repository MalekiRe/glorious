#!/usr/bin/env bash
# Build all 4 Covey ECS & Pure-Glorious UI WASM flagships.
# Strictly CPU-only. Uses `glorious2-base wasm --lib` + optional `wasm-opt -O2`.
set -euo pipefail
ulimit -c 0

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
  echo "ERROR: compiler not found at $GLORIOUS" >&2
  exit 1
fi

APPS=(covey_arena covey_timetravel covey_relations covey_ui)

echo "=== Building Covey ECS & Pure-Glorious UI Flagships ==="
for app in "${APPS[@]}"; do
  src="$SCRIPT_DIR/$app/main.glorious"
  out="$SCRIPT_DIR/$app/app.wasm"
  tmp="$SCRIPT_DIR/$app/app.raw.wasm"
  printf "  [BUILD] %s ... " "$app"
  nice -n 19 ionice -c 3 timeout 30s "$GLORIOUS" wasm --lib --library "$LIBRARY" "$src" -o "$tmp"
  if [ -x "$WASM_OPT" ]; then
    nice -n 19 ionice -c 3 timeout 30s "$WASM_OPT" -O2 "$tmp" -o "$out"
    rm -f "$tmp"
  else
    mv "$tmp" "$out"
  fi
  sz=$(du -h "$out" | cut -f1)
  printf "OK (%s)\n" "$sz"
done
echo "=== All 4 Covey WASM flagships built successfully! ==="
