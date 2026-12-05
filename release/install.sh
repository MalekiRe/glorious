#!/bin/sh
# Glorious installed under a prefix (default ~/.local):
#
#   ./install.sh [PREFIX]
#
# PREFIX/bin gets glorious, glorious-vm, glorious-build and glorious-lsp;
# PREFIX/lib/glorious what they run (anything there before is replaced);
# PREFIX/share/doc/glorious the documents and the examples. Run from the
# unpacked release, or from anywhere naming it: `sh DIR/install.sh PREFIX`.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
prefix=${1:-${PREFIX:-$HOME/.local}}
case $prefix in /*) ;; *) prefix=$(pwd)/$prefix ;; esac
for f in bin/glorious bin/glorious-vm bin/glorious-build bin/glorious-lsp lib/glorious/glorious; do
    [ -e "$here/$f" ] || { echo "$here is not an unpacked Glorious release: no $f" >&2; exit 1; }
done

mkdir -p "$prefix/bin" "$prefix/lib" "$prefix/share/doc"
rm -rf "$prefix/lib/glorious" "$prefix/share/doc/glorious"
cp -R "$here/lib/glorious" "$prefix/lib/glorious"
cp -R "$here/share/doc/glorious" "$prefix/share/doc/glorious"
cp -R "$here/examples" "$prefix/share/doc/glorious/examples"
cp "$here/README" "$here/VERSION" "$prefix/share/doc/glorious/"
for f in glorious glorious-vm glorious-build glorious-lsp; do
    cp "$here/bin/$f" "$prefix/bin/$f"
    chmod 755 "$prefix/bin/$f"
done
echo "Glorious $(head -n 1 "$here/VERSION") installed in $prefix"

case ":$PATH:" in
    *":$prefix/bin:"*) ;;
    *)
        echo
        echo "$prefix/bin is not on your PATH. Add it, in ~/.profile (or your shell's"
        echo "own file: ~/.bashrc, ~/.zshrc, ~/.config/fish/config.fish):"
        echo
        echo "    export PATH=\"$prefix/bin:\$PATH\""
        ;;
esac
if ! command -v clang > /dev/null; then
    echo
    echo "clang is not installed: \`glorious native\` and glorious-build need it (LLVM 15"
    echo "or later), e.g. \`sudo apt install clang\`. \`glorious run\` does not."
fi
echo
echo "To uninstall: rm -r $prefix/lib/glorious $prefix/share/doc/glorious; and in"
echo "$prefix/bin: rm glorious glorious-vm glorious-build glorious-lsp"
