#!/usr/bin/env bash
# Build all 3 Audio & Science Glorious WASM flagships (CPU-only, zero-import --lib).
set -euo pipefail
ulimit -c 0

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../../../.." && pwd)"

if [ -z "${GLORIOUS:-}" ]; then
  if [ -x "${REPO_ROOT}/build/bootstrap/glorious2" ]; then GLORIOUS="${REPO_ROOT}/build/bootstrap/glorious2"
  elif command -v glorious2-base >/dev/null 2>&1; then GLORIOUS="$(command -v glorious2-base)"
  elif command -v glorious2 >/dev/null 2>&1; then GLORIOUS="$(command -v glorious2)"
  else GLORIOUS="${REPO_ROOT}/build/bootstrap/glorious2"; fi
fi
WASM_OPT="${WASM_OPT:-$(command -v wasm-opt 2>/dev/null || echo "${HOME:-}/.cargo/bin/wasm-opt")}"

if [ ! -x "${GLORIOUS}" ]; then
  echo "ERROR: Glorious compiler not found at ${GLORIOUS}" >&2
  exit 1
fi

if [ ! -x "${WASM_OPT}" ]; then
  WASM_OPT="$(command -v wasm-opt || true)"
fi

cd "${REPO_ROOT}"
export GLORIOUS_LIBRARY="${REPO_ROOT}/library"

EXAMPLES=(fm_synth feynman_lab procedural_terrain)

for ex in "${EXAMPLES[@]}"; do
  src="docs/site/examples/science/${ex}/main.glorious"
  out="docs/site/examples/science/${ex}/app.wasm"
  tmp="docs/site/examples/science/${ex}/app.unopt.wasm"

  echo "==> Building science/${ex} -> app.wasm"
  nice -n 19 ionice -c 3 timeout 30s "${GLORIOUS}" wasm --lib --library library "${src}" -o "${tmp}"

  if [ -n "${WASM_OPT}" ] && [ -x "${WASM_OPT}" ]; then
    nice -n 19 ionice -c 3 timeout 30s "${WASM_OPT}" -O2 "${tmp}" -o "${out}"
    rm -f "${tmp}"
  else
    mv "${tmp}" "${out}"
  fi

  size=$(wc -c < "${out}")
  echo "    [OK] science/${ex}/app.wasm (${size} bytes)"
done

echo "All 3 science WASM flagships built successfully."
