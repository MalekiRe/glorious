#!/usr/bin/env bash
# Master build script for the Glorious static site (`docs/site/`).
# Builds in-browser compiler, micro-examples, flagship demos, The Book (mdbook),
# and Stdlib HTML API docs (`glorious-doc`) into `docs/site/` with 100% relative paths.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SITE_DIR="$SCRIPT_DIR"
ROOT_DIR="$(cd "$SITE_DIR/../.." && pwd)"

# CPU-friendly execution wrapper (respects core-dump limits and low I/O/CPU priority)
run_heavy() {
  ulimit -c 0 2>/dev/null || true
  if command -v ionice >/dev/null 2>&1; then
    nice -n 19 ionice -c 3 "$@"
  elif command -v nice >/dev/null 2>&1; then
    nice -n 19 "$@"
  else
    "$@"
  fi
}

# Resolve host Glorious compiler (if available)
if [ -z "${GLORIOUS:-}" ]; then
  if [ -x "/home/malek/.local/bin/glorious2-base" ]; then
    GLORIOUS="/home/malek/.local/bin/glorious2-base"
  elif [ -x "$ROOT_DIR/build/bootstrap/glorious2" ]; then
    GLORIOUS="$ROOT_DIR/build/bootstrap/glorious2"
  elif command -v glorious2 >/dev/null 2>&1; then
    GLORIOUS="$(command -v glorious2)"
  else
    GLORIOUS=""
  fi
fi

export GLORIOUS
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$ROOT_DIR/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$ROOT_DIR/compiler/runtime/libglorious_rt.a}"

echo "==> Glorious Site Build"
echo "    ROOT_DIR         = $ROOT_DIR"
echo "    SITE_DIR         = $SITE_DIR"
echo "    GLORIOUS         = ${GLORIOUS:-<not found>}"
echo "    GLORIOUS_LIBRARY = $GLORIOUS_LIBRARY"

# 1. In-browser WASM compiler (Track S1)
if [ -f "$SITE_DIR/compiler/build.sh" ]; then
  if [ -n "$GLORIOUS" ] || [ "${ALLOW_PREBUILT:-0}" != "1" ]; then
    echo "==> [1/5] Building in-browser compiler (docs/site/compiler/build.sh)..."
    run_heavy bash "$SITE_DIR/compiler/build.sh"
  else
    echo "==> [1/5] Keeping prebuilt docs/site/compiler/ (ALLOW_PREBUILT=1, no host GLORIOUS)"
  fi
else
  echo "==> [1/5] Skipping docs/site/compiler/build.sh (not present)"
fi

# 2. Inline micro-examples (Track S3)
if [ -f "$SITE_DIR/micro/build.sh" ]; then
  if [ -n "$GLORIOUS" ] || [ "${ALLOW_PREBUILT:-0}" != "1" ]; then
    echo "==> [2/5] Building inline micro-examples (docs/site/micro/build.sh)..."
    run_heavy bash "$SITE_DIR/micro/build.sh"
  else
    echo "==> [2/5] Keeping prebuilt docs/site/micro/ (ALLOW_PREBUILT=1, no host GLORIOUS)"
  fi
else
  echo "==> [2/5] Skipping docs/site/micro/build.sh (not present)"
fi

# 3. Heavy flagship demos (Tracks S4-S9)
echo "==> [3/5] Checking flagship demo build scripts (docs/site/examples/*/build.sh)..."
flagship_count=0
for build_script in "$SITE_DIR"/examples/*/build.sh; do
  if [ -f "$build_script" ]; then
    flagship_count=$((flagship_count + 1))
    if [ -n "$GLORIOUS" ] || [ "${ALLOW_PREBUILT:-0}" != "1" ]; then
      echo "    -> Running ${build_script#"$ROOT_DIR"/}..."
      run_heavy bash "$build_script"
    else
      echo "    -> Keeping prebuilt ${build_script#"$ROOT_DIR"/} (ALLOW_PREBUILT=1)"
    fi
  fi
done
if [ "$flagship_count" -eq 0 ]; then
  echo "    (No flagship build.sh scripts present yet)"
fi

# 4. The Glorious Programming Language Book (`docs/book/` -> `docs/site/book/`)
if [ -f "$ROOT_DIR/docs/book/book.toml" ]; then
  if command -v mdbook >/dev/null 2>&1; then
    echo "==> [4/5] Building The Book into docs/site/book/..."
    mkdir -p "$SITE_DIR/book"
    run_heavy mdbook build "$ROOT_DIR/docs/book" --dest-dir "$SITE_DIR/book"
  else
    echo "==> [4/5] Warning: mdbook not installed; skipping docs/site/book/"
  fi
else
  echo "==> [4/5] Skipping docs/book/ (book.toml not found)"
fi

# 5. Stdlib HTML API Docs (`glorious-doc` -> `docs/site/api/`)
echo "==> [5/5] Building Stdlib HTML API docs into docs/site/api/..."
GLORIOUS_DOC="${GLORIOUS_DOC:-}"
if [ -z "$GLORIOUS_DOC" ]; then
  for cand in \
    "$(command -v glorious-doc 2>/dev/null || true)" \
    "$ROOT_DIR/build/bootstrap/glorious-doc" \
    "$ROOT_DIR/build/doc/bin/doc" \
    "/home/malek/.local/bin/glorious-doc"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      GLORIOUS_DOC="$cand"
      break
    fi
  done
fi

# Build glorious-doc on demand if glorious-build & host compiler exist
if [ -z "$GLORIOUS_DOC" ] && [ -n "$GLORIOUS" ] && [ -x "$GLORIOUS" ]; then
  GLORIOUS_BUILD_BIN="${GLORIOUS_BUILD:-$(command -v glorious-build 2>/dev/null || true)}"
  if [ -z "$GLORIOUS_BUILD_BIN" ] && [ -x "$ROOT_DIR/build/bootstrap/glorious-build" ]; then
    GLORIOUS_BUILD_BIN="$ROOT_DIR/build/bootstrap/glorious-build"
  fi
  if [ -n "$GLORIOUS_BUILD_BIN" ] && [ -x "$GLORIOUS_BUILD_BIN" ] && [ -f "$ROOT_DIR/packages/tools/doc/Glorious.toml" ]; then
    echo "    -> Compiling glorious-doc via glorious-build..."
    run_heavy "$GLORIOUS_BUILD_BIN" --manifest-path "$ROOT_DIR/packages/tools/doc" --target-dir "$ROOT_DIR/build/doc" build
    if [ -x "$ROOT_DIR/build/doc/bin/doc" ]; then
      GLORIOUS_DOC="$ROOT_DIR/build/doc/bin/doc"
    fi
  fi
fi

if [ -n "$GLORIOUS_DOC" ] && [ -x "$GLORIOUS_DOC" ]; then
  mkdir -p "$SITE_DIR/api"
  run_heavy "$GLORIOUS_DOC" "$GLORIOUS_LIBRARY" "$SITE_DIR/api"
  echo "    -> Built API docs at docs/site/api/"
else
  echo "    Warning: glorious-doc binary not found; skipping docs/site/api/"
fi

# Verify JS syntax when Node.js is available
if command -v node >/dev/null 2>&1; then
  echo "==> Verifying site JavaScript syntax..."
  for js_file in "$SITE_DIR"/js/*.js; do
    if [ -f "$js_file" ]; then
      node --check "$js_file"
    fi
  done
fi

# Prevent GitHub Pages Jekyll processing so all relative assets & underscore files serve cleanly
touch "$SITE_DIR/.nojekyll"

echo "==> Done! Serve locally with: python3 -m http.server -d \"$SITE_DIR\" 8080"
