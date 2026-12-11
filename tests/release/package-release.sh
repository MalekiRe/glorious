#!/usr/bin/env bash
# package-release.sh — Reproducible self-contained Glorious release packager.
#
# Creates `glorious-<version>-<target>.tar.gz` and `glorious-<version>-<target>.tar.gz.sha256`
# containing:
#   - `lib/glorious/{glorious2,glorious-build,glorious-lsp,glorious-fmt,glorious-lint,glorious-doc,glorious-verify}` + relocatable `bin/` wrappers
#   - `bin/gloriousup` (rustup-style toolchain manager)
#   - `library/` (full Glorious prelude & stdlib)
#   - `compiler/runtime/` (runtime sources + prebuilt `libglorious_rt.a`)
#   - `LICENSE`, `README.md`, `VERSION`
#
# Usage:
#   bash tests/release/package-release.sh [--version VER] [--target TARGET] [--compiler BIN] [--tools-dir DIR] [--rt FILE] [--out DIR]
set -euo pipefail

ulimit -c 0

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)

VERSION="0.2.0-nightly"
TARGET=""
COMPILER="${GLORIOUS:-}"
TOOLS_DIR="${GLORIOUS_TOOLS_DIR:-}"
RT_PATH="${GLORIOUS_RT:-}"
OUT_DIR="${OUT:-$(pwd)}"

detect_target() {
    local os arch
    os=$(uname -s)
    arch=$(uname -m)
    case "$os" in
        Linux)  os="linux" ;;
        Darwin) os="macos" ;;
        *)      os=$(printf '%s' "$os" | tr '[:upper:]' '[:lower:]') ;;
    esac
    case "$arch" in
        x86_64|amd64)  arch="x86_64" ;;
        aarch64|arm64) arch="aarch64" ;;
    esac
    if [[ "$os" == "macos" && "$arch" == "aarch64" ]]; then
        printf 'arm64-macos\n'
    else
        printf '%s-%s\n' "$arch" "$os"
    fi
}

find_compiler() {
    if [[ -n "$COMPILER" && -x "$COMPILER" ]]; then
        printf '%s\n' "$COMPILER"
    elif [[ -x "$ROOT/build/bootstrap/glorious2" ]]; then
        printf '%s\n' "$ROOT/build/bootstrap/glorious2"
    elif [[ -x "$ROOT/build/glorious2" ]]; then
        printf '%s\n' "$ROOT/build/glorious2"
    elif command -v glorious2-base >/dev/null 2>&1; then
        command -v glorious2-base
    elif command -v glorious2 >/dev/null 2>&1; then
        command -v glorious2
    else
        echo "package-release.sh: error: no glorious2 compiler found (pass --compiler or set GLORIOUS)" >&2
        exit 1
    fi
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --version)   VERSION="$2"; shift 2 ;;
        --target)    TARGET="$2"; shift 2 ;;
        --compiler)  COMPILER="$2"; shift 2 ;;
        --tools-dir) TOOLS_DIR="$2"; shift 2 ;;
        --rt)        RT_PATH="$2"; shift 2 ;;
        --out)       OUT_DIR="$2"; shift 2 ;;
        -h|--help)
            sed -n '2,14p' "${BASH_SOURCE[0]}"
            exit 0
            ;;
        -*)
            echo "package-release.sh: unknown option: $1" >&2
            exit 2
            ;;
        *)
            if [[ "$VERSION" == "0.2.0-nightly" ]]; then
                VERSION="$1"
            else
                OUT_DIR="$1"
            fi
            shift
            ;;
    esac
done

case "$VERSION" in
    "" | *[!0-9A-Za-z.+-]*)
        echo "package-release.sh: invalid version '$VERSION'" >&2
        exit 2
        ;;
esac

[[ -n "$TARGET" ]] || TARGET=$(detect_target)
COMPILER=$(find_compiler)
mkdir -p "$OUT_DIR"
OUT_DIR=$(cd "$OUT_DIR" && pwd)

COMMIT="unknown"
SOURCE_EPOCH=1704067200
if git -C "$ROOT" rev-parse --verify -q HEAD >/dev/null 2>&1; then
    COMMIT=$(git -C "$ROOT" rev-parse --short=12 HEAD)
    SOURCE_EPOCH=$(git -C "$ROOT" log -1 --format=%ct HEAD 2>/dev/null || echo 1704067200)
fi

NAME="glorious-${VERSION}-${TARGET}"
WORK=$(mktemp -d "${TMPDIR:-/tmp}/glorious-pkg.XXXXXX")
trap 'rm -rf "$WORK"' EXIT

STAGE="$WORK/$NAME"
mkdir -p "$STAGE/bin" "$STAGE/lib/glorious" "$STAGE/compiler"

# 1. Stage compiler binary
cp "$COMPILER" "$STAGE/lib/glorious/glorious2"
chmod 755 "$STAGE/lib/glorious/glorious2"

# 2. Stage library/ and compiler/runtime/
cp -R "$ROOT/library" "$STAGE/library"
cp -R "$ROOT/compiler/runtime" "$STAGE/compiler/runtime"

# 3. Ensure libglorious_rt.a is built inside the staged compiler/runtime/ (never touching $ROOT)
if [[ -n "$RT_PATH" && -f "$RT_PATH" ]]; then
    cp "$RT_PATH" "$STAGE/compiler/runtime/libglorious_rt.a"
elif [[ -f "$ROOT/compiler/runtime/libglorious_rt.a" ]]; then
    cp "$ROOT/compiler/runtime/libglorious_rt.a" "$STAGE/compiler/runtime/libglorious_rt.a"
else
    echo "==> Building libglorious_rt.a into staging directory..."
    nice -n 19 ionice -c 3 env GLORIOUSC="$COMPILER" GLORIOUS_LIBRARY="$ROOT/library" \
        sh "$ROOT/compiler/runtime/build.sh" "$STAGE/compiler/runtime/libglorious_rt.a"
fi
chmod 644 "$STAGE/compiler/runtime/libglorious_rt.a"

# 4. Install relocatable bin/ wrappers & gloriousup
for exe in glorious2 glorious; do
    cat > "$STAGE/bin/$exe" <<EOF
#!/bin/sh
set -eu
here=\$(cd "\$(dirname "\$0")" && pwd)
root=\$(cd "\$here/.." && pwd)
if [ "\$#" -eq 1 ] && [ "\$1" = "--version" ]; then
    printf 'glorious2 %s (%s)\n' "$VERSION" "$COMMIT"
    exit 0
fi
GLORIOUS_LIBRARY=\${GLORIOUS_LIBRARY:-\$root/library}
GLORIOUS_RT=\${GLORIOUS_RT:-\$root/compiler/runtime/libglorious_rt.a}
GLORIOUS_RT_SRC=\${GLORIOUS_RT_SRC:-\$root/compiler/runtime}
GLORIOUS=\${GLORIOUS:-\$here/glorious2}
export GLORIOUS_LIBRARY GLORIOUS_RT GLORIOUS_RT_SRC GLORIOUS
exec "\$root/lib/glorious/glorious2" "\$@"
EOF
    chmod 755 "$STAGE/bin/$exe"
done

COMP_DIR=$(dirname "$COMPILER")
for tool in gloriousc glorious-build glorious-lsp glorious-fmt glorious-lint glorious-doc glorious-verify glorious-vm; do
    tool_src=""
    if [[ -n "$TOOLS_DIR" && -x "$TOOLS_DIR/$tool" ]]; then
        tool_src="$TOOLS_DIR/$tool"
    elif [[ -x "$COMP_DIR/$tool" ]]; then
        tool_src="$COMP_DIR/$tool"
    elif [[ -x "$ROOT/build/bootstrap/$tool" ]]; then
        tool_src="$ROOT/build/bootstrap/$tool"
    fi
    if [[ -n "$tool_src" ]]; then
        cp "$tool_src" "$STAGE/lib/glorious/$tool"
        chmod 755 "$STAGE/lib/glorious/$tool"
        cat > "$STAGE/bin/$tool" <<EOF
#!/bin/sh
set -eu
here=\$(cd "\$(dirname "\$0")" && pwd)
root=\$(cd "\$here/.." && pwd)
GLORIOUS_LIBRARY=\${GLORIOUS_LIBRARY:-\$root/library}
GLORIOUS_RT=\${GLORIOUS_RT:-\$root/compiler/runtime/libglorious_rt.a}
GLORIOUS_RT_SRC=\${GLORIOUS_RT_SRC:-\$root/compiler/runtime}
GLORIOUS=\${GLORIOUS:-\$here/glorious2}
export GLORIOUS_LIBRARY GLORIOUS_RT GLORIOUS_RT_SRC GLORIOUS
exec "\$root/lib/glorious/$tool" "\$@"
EOF
        chmod 755 "$STAGE/bin/$tool"
    fi
done

cp "$ROOT/tests/release/gloriousup" "$STAGE/bin/gloriousup"
chmod 755 "$STAGE/bin/gloriousup"

# 5. Stage LICENSE, README.md, VERSION
if [[ -f "$ROOT/LICENSE" ]]; then
    cp "$ROOT/LICENSE" "$STAGE/LICENSE"
else
    cat > "$STAGE/LICENSE" <<'EOF'
Glorious Programming Language
See https://github.com/MalekiRe/glorious for full license terms.
EOF
fi
cp "$ROOT/README.md" "$STAGE/README.md"
printf '%s\n%s\n%s\n' "$VERSION" "$COMMIT" "$TARGET" > "$STAGE/VERSION"

# 6. Create reproducible tarball + SHA-256 checksum
TARBALL="$OUT_DIR/${NAME}.tar.gz"
TMP_TAR="$WORK/${NAME}.tar"
if tar --version 2>/dev/null | grep -qi "GNU tar"; then
    tar -C "$WORK" \
        --sort=name \
        --owner=0 --group=0 --numeric-owner \
        --mtime="@${SOURCE_EPOCH}" \
        -cf "$TMP_TAR" "$NAME"
else
    tar -C "$WORK" -cf "$TMP_TAR" "$NAME"
fi
gzip -n -f "$TMP_TAR"
mv -f "${TMP_TAR}.gz" "$TARBALL"

(
    cd "$OUT_DIR"
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "${NAME}.tar.gz" > "${NAME}.tar.gz.sha256"
    else
        shasum -a 256 "${NAME}.tar.gz" > "${NAME}.tar.gz.sha256"
    fi
)

echo "PACKAGED: $TARBALL ($(du -h "$TARBALL" | cut -f1))"
echo "CHECKSUM: $(cat "${TARBALL}.sha256")"
