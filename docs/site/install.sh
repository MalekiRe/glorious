#!/bin/sh
# Glorious one-line installer (gloriousup)
# Usage: curl -sSf https://malekire.github.io/glorious/install.sh | sh
set -eu

GLORIOUS_HOME="${GLORIOUS_HOME:-$HOME/.glorious}"
CHANNEL="${GLORIOUS_CHANNEL:-nightly}"
SITE_BASE="${GLORIOUS_SITE_URL:-https://malekire.github.io/glorious}"
LOCAL_TARBALL=""

while [ $# -gt 0 ]; do
  case "$1" in
    --channel) CHANNEL="$2"; shift 2 ;;
    --from-local) LOCAL_TARBALL="$2"; shift 2 ;;
    -h|--help)
      printf 'Usage: install.sh [--channel nightly|vX.Y.Z] [--from-local <tarball>]\n'
      exit 0
      ;;
    *) printf 'install.sh: unknown option: %s\n' "$1" >&2; exit 1 ;;
  esac
done

say() { printf '%s\n' "$*"; }

download() {
  if command -v curl >/dev/null 2>&1; then
    curl -fsSL "$1" -o "$2"
  elif command -v wget >/dev/null 2>&1; then
    wget -qO "$2" "$1"
  else
    printf 'install.sh: error: curl or wget is required\n' >&2
    exit 1
  fi
}

say "Installing Glorious ($CHANNEL) into $GLORIOUS_HOME..."
mkdir -p "$GLORIOUS_HOME/bin"

if [ -n "$LOCAL_TARBALL" ] && [ -f "$(dirname "$0")/gloriousup" ]; then
  cp "$(dirname "$0")/gloriousup" "$GLORIOUS_HOME/bin/gloriousup"
else
  download "$SITE_BASE/gloriousup" "$GLORIOUS_HOME/bin/gloriousup"
fi
chmod +x "$GLORIOUS_HOME/bin/gloriousup"

if [ -n "$LOCAL_TARBALL" ]; then
  GLORIOUS_HOME="$GLORIOUS_HOME" "$GLORIOUS_HOME/bin/gloriousup" toolchain install "$CHANNEL" --from-local "$LOCAL_TARBALL"
else
  GLORIOUS_HOME="$GLORIOUS_HOME" "$GLORIOUS_HOME/bin/gloriousup" toolchain install "$CHANNEL"
fi

say ""
say "Glorious is installed!"
say "Add this to your shell profile (~/.bashrc, ~/.zshrc, or ~/.profile):"
say "  export PATH=\"$GLORIOUS_HOME/bin:\$PATH\""
say "  export GLORIOUS_LIBRARY=\"$GLORIOUS_HOME/library\""
say ""
say "Then run:"
say "  gloriousup show"
say "  glorious2 --help"
