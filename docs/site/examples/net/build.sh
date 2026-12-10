#!/usr/bin/env sh
# Build all 3 Track S8 Networking, Cryptography & Algebraic Effects WASM flagships.
# Strictly CPU-only (`nice -n 19 ionice -c 3`, `ulimit -c 0`).
set -eu

DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$DIR/../../../.." && pwd)"
if [ -z "${GLORIOUS:-}" ]; then
    if [ -x "$ROOT/build/bootstrap/glorious2" ]; then GLORIOUS="$ROOT/build/bootstrap/glorious2"
    elif command -v glorious2-base >/dev/null 2>&1; then GLORIOUS="$(command -v glorious2-base)"
    elif command -v glorious2 >/dev/null 2>&1; then GLORIOUS="$(command -v glorious2)"
    else GLORIOUS="$ROOT/build/bootstrap/glorious2"; fi
fi
LIB="${GLORIOUS_LIBRARY:-$ROOT/library}"

# Ensure relative symlinks to real `packages/iroh/` modules exist
ln -sfn ../../../../../packages/iroh/crypto "$DIR/crypto_workbench/crypto"
for d in crypto wire tls quic relay; do
    ln -sfn "../../../../../packages/iroh/$d" "$DIR/iroh_quic/$d"
done

build_one() {
    name="$1"
    echo "=== Building $name/app.wasm ==="
    ulimit -c 0
    nice -n 19 ionice -c 3 timeout 30s "$GLORIOUS" wasm --lib --library "$LIB" \
        "$DIR/$name/main.glorious" -o "$DIR/$name/app.wasm"
    ls -lh "$DIR/$name/app.wasm"
}

build_one crypto_workbench
build_one iroh_quic
build_one effects_matrix

echo "=== All 3 WASM flagships built successfully ==="
