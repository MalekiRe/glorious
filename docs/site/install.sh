#!/bin/sh
# Glorious installer (`gloriousup` style, POSIX `curl | sh` compatible).
#
# Online install:
#   curl -sSf https://malekire.github.io/glorious/install.sh | sh
#
# Offline local tarball install:
#   sh install.sh --from-local path/to/glorious-VERSION-TARGET.tar.gz
#
# Options:
#   --channel <ver>         Release channel/tag to fetch (default: nightly)
#   --version <ver>         Alias for --channel
#   --from-local <tarball>  Install offline from a local .tar.gz release archive
#   --sha256 <file>         Explicit SHA-256 checksum file (auto-detected at <tarball>.sha256)
#   --toolchain <name>      Toolchain name under $GLORIOUS_HOME/toolchains/ (default: nightly or version)
#   --home <dir>            Install root (default: $GLORIOUS_HOME or ~/.glorious)
#   --no-modify-path        Do not print shell rc suggestions
#   -h, --help              Show this help
set -eu

GLORIOUS_HOME="${GLORIOUS_HOME:-$HOME/.glorious}"
GLORIOUS_REPO="${GLORIOUS_REPO:-MalekiRe/glorious}"
SITE_BASE="${GLORIOUS_SITE_URL:-https://malekire.github.io/glorious}"
GLORIOUS_RELEASE_URL="${GLORIOUS_RELEASE_URL:-}"

FROM_LOCAL=""
SHA256_FILE=""
TOOLCHAIN_NAME=""
VERSION="${GLORIOUS_CHANNEL:-nightly}"
NO_MODIFY_PATH=0

die() {
    printf 'install.sh: error: %s\n' "$*" >&2
    exit 1
}

info() {
    printf '==> %s\n' "$*"
}

print_help() {
    cat <<EOF
Glorious Toolchain Installer (gloriousup)

USAGE:
    curl -sSf ${SITE_BASE}/install.sh | sh
    sh install.sh [OPTIONS]

OPTIONS:
    --channel <VER>          Release channel/tag to download (default: nightly)
    --version <VER>          Alias for --channel
    --from-local <TARBALL>   Install offline from a local release archive
    --sha256 <FILE>          SHA-256 checksum file (defaults to <TARBALL>.sha256)
    --toolchain <NAME>       Toolchain slot name (default: nightly or version)
    --home <DIR>             Installation directory (default: ~/.glorious)
    --no-modify-path         Suppress PATH export banner
    -h, --help               Show this help

ENVIRONMENT:
    GLORIOUS_HOME            Installation directory (default: ~/.glorious)
    GLORIOUS_CHANNEL         Default release channel (default: nightly)
    GLORIOUS_RELEASE_URL     Override release download base URL
EOF
}

detect_target() {
    os=$(uname -s 2>/dev/null || printf 'unknown')
    arch=$(uname -m 2>/dev/null || printf 'unknown')
    case "$os" in
        Linux)  os_tag="linux" ;;
        Darwin) os_tag="macos" ;;
        *)      die "unsupported OS '$os' (Linux x86_64/aarch64 and macOS aarch64/x86_64 are supported)" ;;
    esac
    case "$arch" in
        x86_64|amd64)   arch_tag="x86_64" ;;
        aarch64|arm64)  arch_tag="aarch64" ;;
        *)              die "unsupported architecture '$arch' (x86_64 and aarch64/arm64 are supported)" ;;
    esac
    printf '%s-%s\n' "$os_tag" "$arch_tag"
}

sha256_file() {
    f=$1
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$f" | awk '{print $1}'
    elif command -v shasum >/dev/null 2>&1; then
        shasum -a 256 "$f" | awk '{print $1}'
    elif command -v openssl >/dev/null 2>&1; then
        openssl dgst -sha256 "$f" | awk '{print $NF}'
    else
        die "no SHA-256 utility available (install sha256sum, shasum, or openssl)"
    fi
}

verify_checksum() {
    archive=$1
    csum=$2
    [ -f "$csum" ] || die "checksum file not found: $csum"
    expected=$(awk 'NF {print $1; exit}' "$csum")
    [ -n "$expected" ] || die "invalid empty checksum file: $csum"
    actual=$(sha256_file "$archive")
    if [ "$actual" != "$expected" ]; then
        die "SHA-256 verification failed for $archive!
  expected: $expected
  actual:   $actual"
    fi
    info "SHA-256 verified: $actual"
}

download() {
    url=$1
    dest=$2
    if command -v curl >/dev/null 2>&1; then
        curl -fsSL --retry 3 -o "$dest" "$url" || die "failed to download $url"
    elif command -v wget >/dev/null 2>&1; then
        wget -qO "$dest" "$url" || die "failed to download $url"
    else
        die "neither curl nor wget was found on PATH"
    fi
}

write_shims() {
    mkdir -p "$GLORIOUS_HOME/bin"
    for shim in glorious2 glorious; do
        cat > "$GLORIOUS_HOME/bin/$shim" <<'EOF'
#!/bin/sh
set -eu
GLORIOUS_HOME="${GLORIOUS_HOME:-$HOME/.glorious}"
tc="${GLORIOUS_TOOLCHAIN:-}"
if [ -z "$tc" ] && [ -f "$GLORIOUS_HOME/default" ]; then
    tc=$(head -n 1 "$GLORIOUS_HOME/default")
fi
if [ -z "$tc" ]; then
    echo "glorious2: no active toolchain configured in $GLORIOUS_HOME" >&2
    exit 1
fi
tc_dir="$GLORIOUS_HOME/toolchains/$tc"
if [ "$#" -eq 1 ] && [ "$1" = "--version" ]; then
    ver="unknown"
    [ -f "$tc_dir/VERSION" ] && ver=$(head -n 1 "$tc_dir/VERSION")
    printf 'glorious2 %s (toolchain: %s)\n' "$ver" "$tc"
    exit 0
fi
GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$tc_dir/library}"
GLORIOUS_RT="${GLORIOUS_RT:-$tc_dir/compiler/runtime/libglorious_rt.a}"
GLORIOUS_RT_SRC="${GLORIOUS_RT_SRC:-$tc_dir/compiler/runtime}"
GLORIOUS="${GLORIOUS:-$GLORIOUS_HOME/bin/glorious2}"
export GLORIOUS_LIBRARY GLORIOUS_RT GLORIOUS_RT_SRC GLORIOUS
bin="$tc_dir/lib/glorious/glorious2"
if [ ! -x "$bin" ]; then
    bin="$tc_dir/bin/glorious2-bin"
fi
if [ ! -x "$bin" ]; then
    bin="$tc_dir/bin/glorious2"
fi
exec "$bin" "$@"
EOF
        chmod 755 "$GLORIOUS_HOME/bin/$shim"
    done
    for tool in gloriousc glorious-build glorious-lsp glorious-fmt glorious-lint glorious-doc glorious-verify glorious-bindgen glorious-vm; do
        if [ -x "$TC_DIR/lib/glorious/$tool" ] || [ -x "$TC_DIR/bin/$tool" ]; then
            cat > "$GLORIOUS_HOME/bin/$tool" <<EOF
#!/bin/sh
set -eu
GLORIOUS_HOME="\${GLORIOUS_HOME:-\$HOME/.glorious}"
tc="\${GLORIOUS_TOOLCHAIN:-}"
if [ -z "\$tc" ] && [ -f "\$GLORIOUS_HOME/default" ]; then
    tc=\$(head -n 1 "\$GLORIOUS_HOME/default")
fi
if [ -z "\$tc" ]; then
    echo "${tool}: no active toolchain configured in \$GLORIOUS_HOME" >&2
    exit 1
fi
tc_dir="\$GLORIOUS_HOME/toolchains/\$tc"
GLORIOUS_LIBRARY="\${GLORIOUS_LIBRARY:-\$tc_dir/library}"
GLORIOUS_RT="\${GLORIOUS_RT:-\$tc_dir/compiler/runtime/libglorious_rt.a}"
GLORIOUS_RT_SRC="\${GLORIOUS_RT_SRC:-\$tc_dir/compiler/runtime}"
GLORIOUS="\${GLORIOUS:-\$GLORIOUS_HOME/bin/glorious2}"
export GLORIOUS_LIBRARY GLORIOUS_RT GLORIOUS_RT_SRC GLORIOUS
bin="\$tc_dir/lib/glorious/${tool}"
if [ ! -x "\$bin" ]; then
    bin="\$tc_dir/bin/${tool}"
fi
exec "\$bin" "\$@"
EOF
            chmod 755 "$GLORIOUS_HOME/bin/$tool"
        fi
    done
}

while [ $# -gt 0 ]; do
    case "$1" in
        --from-local)
            [ $# -ge 2 ] || die "--from-local requires a tarball path"
            FROM_LOCAL=$2
            shift 2
            ;;
        --sha256|--checksum)
            [ $# -ge 2 ] || die "$1 requires a checksum file path"
            SHA256_FILE=$2
            shift 2
            ;;
        --toolchain)
            [ $# -ge 2 ] || die "--toolchain requires a name"
            TOOLCHAIN_NAME=$2
            shift 2
            ;;
        --channel|--version)
            [ $# -ge 2 ] || die "$1 requires a version/tag"
            VERSION=$2
            shift 2
            ;;
        --home)
            [ $# -ge 2 ] || die "--home requires a directory"
            GLORIOUS_HOME=$2
            shift 2
            ;;
        --no-modify-path)
            NO_MODIFY_PATH=1
            shift
            ;;
        -h|--help)
            print_help
            exit 0
            ;;
        *)
            die "unknown option: $1 (try --help)"
            ;;
    esac
done

case "$GLORIOUS_HOME" in
    /*) ;;
    *)  GLORIOUS_HOME="$(pwd)/$GLORIOUS_HOME" ;;
esac

WORK=$(mktemp -d "${TMPDIR:-/tmp}/glorious-install.XXXXXX")
trap 'rm -rf "$WORK"' EXIT

ARCHIVE=""
CSUM=""

if [ -n "$FROM_LOCAL" ]; then
    [ -f "$FROM_LOCAL" ] || die "local archive not found: $FROM_LOCAL"
    ARCHIVE=$FROM_LOCAL
    if [ -n "$SHA256_FILE" ]; then
        CSUM=$SHA256_FILE
    elif [ -f "${FROM_LOCAL}.sha256" ]; then
        CSUM="${FROM_LOCAL}.sha256"
    fi
    if [ -n "$CSUM" ]; then
        verify_checksum "$ARCHIVE" "$CSUM"
    else
        info "warning: no checksum file found alongside $ARCHIVE; proceeding without SHA-256 check"
    fi
else
    TARGET=$(detect_target)
    if [ -n "$GLORIOUS_RELEASE_URL" ]; then
        trimmed="${GLORIOUS_RELEASE_URL%/}"
        case "$trimmed" in
            */download) BASE_URL="${trimmed}/${VERSION}" ;;
            *)          BASE_URL="$trimmed" ;;
        esac
    else
        BASE_URL="https://github.com/${GLORIOUS_REPO}/releases/download/${VERSION}"
    fi
    TAR_NAME="glorious-${TARGET}.tar.gz"
    ARCHIVE="$WORK/$TAR_NAME"
    CSUM="$WORK/${TAR_NAME}.sha256"
    info "downloading Glorious ($VERSION) for $TARGET from $BASE_URL"
    download "${BASE_URL}/${TAR_NAME}" "$ARCHIVE"
    download "${BASE_URL}/${TAR_NAME}.sha256" "$CSUM"
    verify_checksum "$ARCHIVE" "$CSUM"
fi

info "extracting archive..."
mkdir -p "$WORK/unpack"
tar -xzf "$ARCHIVE" -C "$WORK/unpack" || die "failed to extract $ARCHIVE"

SRC_DIR=""
entry_count=0
for entry in "$WORK/unpack"/*; do
    [ -e "$entry" ] || continue
    entry_count=$((entry_count + 1))
    if [ -d "$entry" ]; then
        SRC_DIR=$entry
    fi
done
if [ "$entry_count" -ne 1 ] || [ -z "$SRC_DIR" ]; then
    SRC_DIR="$WORK/unpack"
fi

if [ ! -d "$SRC_DIR/library" ]; then
    die "invalid Glorious release archive: missing library/"
fi
if [ ! -x "$SRC_DIR/lib/glorious/glorious2" ] && [ ! -x "$SRC_DIR/bin/glorious2" ]; then
    die "invalid Glorious release archive: missing glorious2 binary"
fi

if [ -z "$TOOLCHAIN_NAME" ]; then
    if [ -f "$SRC_DIR/VERSION" ]; then
        TOOLCHAIN_NAME=$(head -n 1 "$SRC_DIR/VERSION")
    else
        TOOLCHAIN_NAME="$VERSION"
    fi
fi

TC_DIR="$GLORIOUS_HOME/toolchains/$TOOLCHAIN_NAME"
mkdir -p "$GLORIOUS_HOME/toolchains" "$GLORIOUS_HOME/bin"
rm -rf "$TC_DIR"
mkdir -p "$TC_DIR"
cp -R "$SRC_DIR"/. "$TC_DIR/"
chmod 755 "$TC_DIR"/bin/* 2>/dev/null || true
chmod 755 "$TC_DIR"/lib/glorious/* 2>/dev/null || true

# Install gloriousup binary (from archive, sibling script, or site fallback)
if [ -f "$SRC_DIR/bin/gloriousup" ]; then
    cp "$SRC_DIR/bin/gloriousup" "$GLORIOUS_HOME/bin/gloriousup"
    chmod 755 "$GLORIOUS_HOME/bin/gloriousup"
else
    script_dir=$(cd "$(dirname "$0")" 2>/dev/null && pwd || printf '')
    if [ -n "$script_dir" ] && [ -f "$script_dir/gloriousup" ]; then
        cp "$script_dir/gloriousup" "$GLORIOUS_HOME/bin/gloriousup"
        chmod 755 "$GLORIOUS_HOME/bin/gloriousup"
    elif [ -z "$FROM_LOCAL" ]; then
        download "${SITE_BASE%/}/gloriousup" "$GLORIOUS_HOME/bin/gloriousup"
        chmod 755 "$GLORIOUS_HOME/bin/gloriousup"
    fi
fi

printf '%s\n' "$TOOLCHAIN_NAME" > "$GLORIOUS_HOME/default"
write_shims

VER_STR=$([ -f "$TC_DIR/VERSION" ] && head -n 1 "$TC_DIR/VERSION" || printf '%s' "$TOOLCHAIN_NAME")
info "Glorious $VER_STR installed successfully into $GLORIOUS_HOME"
printf '  Active toolchain: %s\n' "$TOOLCHAIN_NAME"
printf '  Binaries:         %s/bin\n' "$GLORIOUS_HOME"
printf '  Tools:            glorious2, glorious, glorious-build, glorious-lsp, glorious-fmt, glorious-lint, glorious-doc, glorious-verify, glorious-vm, gloriousup\n'
printf '  Stdlib:           %s/library\n' "$TC_DIR"

if [ "$NO_MODIFY_PATH" -eq 0 ]; then
    case ":${PATH:-}:" in
        *":$GLORIOUS_HOME/bin:"*) ;;
        *)
            printf '\nAdd Glorious to your PATH by appending this to ~/.profile, ~/.bashrc, or ~/.zshrc:\n\n'
            printf "    export PATH=\"%s/bin:\$PATH\"\n\n" "$GLORIOUS_HOME"
            ;;
    esac
fi

if ! command -v clang >/dev/null 2>&1; then
    printf 'Note: clang was not found on PATH; native LLVM linking requires clang (LLVM 15+).\n'
fi
