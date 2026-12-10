#!/bin/sh
# Fast local verification entry point (CPU-safe by default).
# Runs the Stage-2 verification gates (`tests/ci/stage2-ci.sh --gates-only`)
# against the self-hosted `glorious2` compiler.
#
# Usage:
#   sh tests/verify.sh
#   GLORIOUS=/path/to/glorious2 sh tests/verify.sh
set -eu

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1

find_glorious() {
    if [ -n "${GLORIOUS_BIN:-}" ] && [ -x "$GLORIOUS_BIN" ]; then
        printf '%s\n' "$GLORIOUS_BIN"
    elif [ -n "${GLORIOUS:-}" ] && [ -x "$GLORIOUS" ]; then
        printf '%s\n' "$GLORIOUS"
    elif [ -x "$root/build/bootstrap/glorious2" ]; then
        printf '%s\n' "$root/build/bootstrap/glorious2"
    elif [ -x "$root/build/glorious2" ]; then
        printf '%s\n' "$root/build/glorious2"
    elif command -v glorious2 >/dev/null 2>&1; then
        command -v glorious2
    elif command -v glorious2-base >/dev/null 2>&1; then
        command -v glorious2-base
    else
        printf '%s\n' "$root/build/bootstrap/glorious2"
    fi
}

G=$(find_glorious)
if [ ! -x "$G" ]; then
    echo "tests/verify.sh: compiler not found at $G (set GLORIOUS or run \`make bootstrap-c99\`)" >&2
    exit 1
fi

export GLORIOUS="$G"
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"
export SKIP_GPU="${SKIP_GPU:-1}"

sh "$root/tests/ci/stage2-ci.sh" --gates-only
