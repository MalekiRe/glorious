#!/bin/sh
# Glorious one-line installer (gloriousup)
# Usage: curl -sSf https://malekire.github.io/glorious/install.sh | sh
set -eu

GLORIOUS_HOME="${GLORIOUS_HOME:-$HOME/.glorious}"
CHANNEL="${GLORIOUS_CHANNEL:-nightly}"
SITE_BASE="${GLORIOUS_SITE_URL:-https://malekire.github.io/glorious}"
LOCAL_TARBALL=""
NO_MODIFY_PATH=0

while [ $# -gt 0 ]; do
  case "$1" in
    --channel) CHANNEL="$2"; shift 2 ;;
    --from-local) LOCAL_TARBALL="$2"; shift 2 ;;
    --no-modify-path) NO_MODIFY_PATH=1; shift ;;
    -h|--help)
      printf 'Usage: install.sh [--channel nightly|vX.Y.Z] [--from-local <tarball>] [--no-modify-path]\n'
      exit 0
      ;;
    *) printf 'install.sh: unknown option: %s\n' "$1" >&2; exit 1 ;;
  esac
done

say() { printf '%s\n' "$*"; }

append_path_line() {
  rc_file="$1"
  line="$2"
  if [ -f "$rc_file" ] && grep -Fqs "$GLORIOUS_HOME/bin" "$rc_file"; then
    return 0
  fi
  mkdir -p "$(dirname "$rc_file")"
  printf '\n# Glorious toolchain\n%s\n' "$line" >> "$rc_file"
  return 0
}

configure_shell_path() {
  if [ "$NO_MODIFY_PATH" -ne 0 ]; then
    return 0
  fi
  updated=""
  export_line="export PATH=\"$GLORIOUS_HOME/bin:\$PATH\""
  for rc in "$HOME/.profile" "$HOME/.bashrc" "$HOME/.zshrc"; do
    if [ -f "$rc" ]; then
      append_path_line "$rc" "$export_line"
      updated="$updated $rc"
    fi
  done
  if [ -z "$updated" ]; then
    append_path_line "$HOME/.profile" "$export_line"
    updated=" $HOME/.profile"
  fi
  if [ -d "$HOME/.config/fish" ]; then
    fish_rc="$HOME/.config/fish/config.fish"
    append_path_line "$fish_rc" "fish_add_path \"$GLORIOUS_HOME/bin\""
    updated="$updated $fish_rc"
  fi
  say "Added $GLORIOUS_HOME/bin to PATH in:$updated"
}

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

configure_shell_path

say ""
say "Glorious is installed! Tools installed in $GLORIOUS_HOME/bin:"
say "  glorious2, glorious, glorious-build, glorious-fmt, glorious-lint, glorious-lsp, gloriousup"
say ""
say "To use immediately in your current shell, run:"
say "  export PATH=\"$GLORIOUS_HOME/bin:\$PATH\""
say ""
say "Then run:"
say "  gloriousup show"
say "  glorious2 --help"
say "  glorious-build --help"
