#!/usr/bin/env bash
# Build the interactive Glorious stdlib HTML API documentation (`glorious-doc`)
# into `docs/site/docs/` (or a custom output directory passed as `$1`) for
# offline browsing and GitHub Pages hosting.
#
# Usage:
#   bash docs/site/build-docs.sh [OUT_DIR]
#
# Environment overrides:
#   GLORIOUS          Host Glorious compiler binary (used if rebuilding glorious-doc)
#   GLORIOUS_DOC      Prebuilt glorious-doc binary (skips rebuild)
#   GLORIOUS_LIBRARY  Path to Glorious library/ (default: <repo>/library)
#   GLORIOUS_RT       Path to libglorious_rt.a (default: <repo>/compiler/runtime/libglorious_rt.a)

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SITE_DIR="$SCRIPT_DIR"
ROOT_DIR="$(cd "$SITE_DIR/../.." && pwd)"
OUT_DIR="${1:-$SITE_DIR/docs}"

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

export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$ROOT_DIR/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$ROOT_DIR/compiler/runtime/libglorious_rt.a}"

# Resolve host Glorious compiler (if needed to build glorious-doc)
if [ -z "${GLORIOUS:-}" ]; then
  for cand in \
    "$ROOT_DIR/build/bootstrap/glorious2" \
    "$(command -v glorious2-base 2>/dev/null || true)" \
    "$(command -v glorious2 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      GLORIOUS="$cand"
      break
    fi
  done
fi
export GLORIOUS="${GLORIOUS:-}"

# Resolve or build glorious-doc
GLORIOUS_DOC="${GLORIOUS_DOC:-}"
if [ -z "$GLORIOUS_DOC" ]; then
  if [ -x "$ROOT_DIR/build/bootstrap/glorious-doc" ]; then
    GLORIOUS_DOC="$ROOT_DIR/build/bootstrap/glorious-doc"
  elif command -v glorious-doc >/dev/null 2>&1; then
    GLORIOUS_DOC="$(command -v glorious-doc)"
  fi
fi

if [ -z "$GLORIOUS_DOC" ] || [ ! -x "$GLORIOUS_DOC" ]; then
  if [ -z "$GLORIOUS" ] || [ ! -x "$GLORIOUS" ]; then
    echo "error: neither glorious-doc nor a host Glorious compiler was found." >&2
    echo "       Set GLORIOUS_DOC=/path/to/glorious-doc or GLORIOUS=/path/to/glorious2" >&2
    exit 1
  fi
  echo "==> Building glorious-doc via packages/tools/build/tool.sh..."
  mkdir -p "$ROOT_DIR/build/bootstrap"
  run_heavy sh "$ROOT_DIR/packages/tools/build/tool.sh" \
    "$ROOT_DIR/packages/tools/doc" doc "$ROOT_DIR/build/bootstrap/glorious-doc"
  GLORIOUS_DOC="$ROOT_DIR/build/bootstrap/glorious-doc"
fi

echo "==> Generating Glorious Stdlib HTML docs"
echo "    glorious-doc     = $GLORIOUS_DOC"
echo "    GLORIOUS_LIBRARY = $GLORIOUS_LIBRARY"
echo "    OUT_DIR          = $OUT_DIR"

rm -rf "$OUT_DIR"
mkdir -p "$OUT_DIR"
run_heavy "$GLORIOUS_DOC" "$GLORIOUS_LIBRARY" "$OUT_DIR"

# Sanity-check core assets
for req in index.html all.html style.css search.js search-index.js search.json; do
  if [ ! -f "$OUT_DIR/$req" ]; then
    echo "error: expected output file missing: $OUT_DIR/$req" >&2
    exit 1
  fi
done

if command -v node >/dev/null 2>&1; then
  node --check "$OUT_DIR/search.js"
  node --check "$OUT_DIR/search-index.js"
fi

# Prevent Jekyll stripping on GitHub Pages
touch "$OUT_DIR/.nojekyll"

src_count=$(find "$OUT_DIR/src" -maxdepth 1 -name '*.html' 2>/dev/null | wc -l | tr -d ' ')
page_count=$(find "$OUT_DIR" -maxdepth 1 -name '*.html' 2>/dev/null | wc -l | tr -d ' ')
echo "==> Done! Generated $page_count doc pages and $src_count source pages in $OUT_DIR"
echo "    Preview locally: python3 -m http.server -d \"$OUT_DIR\" 8080"
