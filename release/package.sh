#!/bin/sh
# A release of Glorious for x86-64 Linux, `glorious-VERSION-x86_64-linux.tar.gz`
# (and its `.sha256`), written in the current directory (or `OUT`):
#
#   bin/glorious          stage 1, the compiler; finds the rest in lib/glorious
#   bin/glorious-vm       the VM, which runs bytecode (`glorious build`)
#   bin/glorious-build    the build tool and package manager (tools/build)
#   bin/glorious-lsp      the language server (tools/lsp)
#   lib/glorious/         the programs themselves, and libglorious_vm.a, the
#                         runtime `glorious native` links every program with
#   examples/             programs to try
#   share/doc/glorious/   the specifications, stability and versioning
#   README, install.sh, VERSION
#
#   sh release/package.sh VERSION      (e.g. 0.1.0, from the tag v0.1.0)
#
# Stage 1 and the VM are taken as built (`lake build -R glorious`, and
# `cargo build --release` in `vm`): this builds neither. The tools are built
# natively here, with that stage 1 and clang. The tools, examples and
# documents are taken from the commit `REF` (default HEAD), so that nothing
# uncommitted is released; outside a git checkout, from the files as they
# are. The package is unpacked and tried before it is kept.
set -eu
if [ $# -ne 1 ]; then echo "usage: sh release/package.sh VERSION" >&2; exit 64; fi
version=$1
case $version in
    "" | *[!0-9A-Za-z.+-]*) echo "a version is letters, digits, \`.\`, \`+\` and \`-\`: $version" >&2; exit 64 ;;
esac
root=$(cd "$(dirname "$0")/.." && pwd)
out=$(cd "${OUT:-.}" && pwd)
G=$root/.lake/build/bin/glorious
vmdir=$root/vm/target/release
for f in "$G" "$vmdir/glorious-vm" "$vmdir/libglorious_vm.a"; do
    if [ ! -e "$f" ]; then
        echo "no $f: build stage 1 (lake build -R glorious) and the VM (cd vm && cargo build --release) first" >&2
        exit 1
    fi
done
command -v clang > /dev/null || { echo "clang is needed to build the tools (glorious native)" >&2; exit 1; }

name=glorious-$version-x86_64-linux
work=$(mktemp -d "${TMPDIR:-/tmp}/glorious-package.XXXXXX")
trap 'rm -rf "$work"' EXIT
stage=$work/$name
src=$work/src
mkdir -p "$stage/bin" "$stage/lib/glorious" "$stage/share/doc/glorious" "$src"

ref=${REF:-HEAD}
if git -C "$root" rev-parse --verify -q "$ref^{commit}" > /dev/null 2>&1; then
    git -C "$root" archive "$ref" tools examples docs \
        glorious-language-specification.md glorious-standard-library-specification.md | tar -x -C "$src"
    commit=$(git -C "$root" rev-parse "$ref^{commit}")
else
    (cd "$root" && cp -R tools examples docs \
        glorious-language-specification.md glorious-standard-library-specification.md "$src/")
    commit=unknown
fi

echo "stage 1 and the VM"
cp "$G" "$stage/lib/glorious/glorious"
cp "$vmdir/glorious-vm" "$vmdir/libglorious_vm.a" "$stage/lib/glorious/"
# (Symbols kept in the runtime: every program is linked with it.)
if command -v strip > /dev/null; then strip "$stage/lib/glorious/glorious" "$stage/lib/glorious/glorious-vm"; fi

# The tools, built by this stage 1 as it is installed: with the runtime it
# links them with. glorious-build first; then the language server, a
# package (tools/lsp/Glorious.toml), by it.
echo "glorious-build (tools/build), natively"
if ! GLORIOUS_VM_DIR=$stage/lib/glorious "$stage/lib/glorious/glorious" native \
    "$src/tools/build/build.glorious" "$stage/lib/glorious/glorious-build" > "$work/glorious-build.log" 2>&1; then
    cat "$work/glorious-build.log" >&2
    echo "tools/build does not build" >&2
    exit 1
fi
rm -f "$stage/lib/glorious/glorious-build.ll"
echo "glorious-lsp (tools/lsp), by glorious-build"
if ! GLORIOUS_VM_DIR=$stage/lib/glorious GLORIOUS=$stage/lib/glorious/glorious "$stage/lib/glorious/glorious-build" \
    --manifest-path "$src/tools/lsp" --target-dir "$work/lsp" build > "$work/glorious-lsp.log" 2>&1; then
    cat "$work/glorious-lsp.log" >&2
    echo "tools/lsp does not build" >&2
    exit 1
fi
cp "$work/lsp/bin/lsp" "$stage/lib/glorious/glorious-lsp"

# What is run: small scripts that say where the rest is.
cat > "$stage/bin/glorious" <<EOF
#!/bin/sh
# Glorious $version: stage 1, the compiler. The VM it runs programs on and
# the runtime \`glorious native\` links them with are in lib/glorious.
here=\$(dirname "\$(readlink -f "\$0")")
if [ "\$#" -eq 1 ] && [ "\$1" = --version ]; then echo "glorious $version ($commit)"; exit 0; fi
GLORIOUS_VM_DIR=\${GLORIOUS_VM_DIR:-\$here/../lib/glorious}
export GLORIOUS_VM_DIR
exec "\$here/../lib/glorious/glorious" "\$@"
EOF
cat > "$stage/bin/glorious-vm" <<'EOF'
#!/bin/sh
# The Glorious VM: runs a bytecode file (`glorious build FILE OUT`).
here=$(dirname "$(readlink -f "$0")")
exec "$here/../lib/glorious/glorious-vm" "$@"
EOF
for exe in glorious-build glorious-lsp; do
    cat > "$stage/bin/$exe" <<EOF
#!/bin/sh
# $exe, with the compiler installed beside it (unless GLORIOUS names one).
here=\$(dirname "\$(readlink -f "\$0")")
GLORIOUS=\${GLORIOUS:-\$here/glorious}
export GLORIOUS
exec "\$here/../lib/glorious/$exe" "\$@"
EOF
done
chmod 755 "$stage"/bin/*

cp -R "$src/examples" "$stage/examples"
cp "$src/glorious-language-specification.md" "$src/glorious-standard-library-specification.md" \
    "$src/docs/stability.md" "$stage/share/doc/glorious/"
if [ -e "$src/docs/versioning.md" ]; then cp "$src/docs/versioning.md" "$stage/share/doc/glorious/"; fi
printf '%s\n%s\n' "$version" "$commit" > "$stage/VERSION"
cp "$root/release/install.sh" "$stage/install.sh"
chmod 755 "$stage/install.sh"
sed -e "s/@VERSION@/$version/g" -e "s/@COMMIT@/$commit/g" "$root/release/README.in" > "$stage/README"

# (Made in the work directory, and put in OUT once it has been tried.)
tarball=$work/$name.tar.gz
tar -C "$work" --owner=0 --group=0 --numeric-owner --sort=name -czf "$tarball" "$name"

# Tried as a user would: unpacked elsewhere, nothing of the repository's.
echo "trying it"
mkdir "$work/try"
tar -C "$work/try" -xzf "$tarball"
try=$work/try/$name
fail() { echo "$1" >&2; exit 1; }
got=$(cd "$try" && env -u GLORIOUS_VM_DIR -u GLORIOUS bin/glorious run examples/lists.glorious 2>&1) ||
    { echo "$got" >&2; fail "bin/glorious does not run examples/lists.glorious"; }
"$try/bin/glorious" --version
# (A package made, built natively and run: glorious-build finding the
# compiler beside it, and the compiler its runtime.)
got=$(cd "$work/try" && env -u GLORIOUS_VM_DIR -u GLORIOUS "$try/bin/glorious-build" new hello > /dev/null 2>&1 &&
    cd hello && env -u GLORIOUS_VM_DIR -u GLORIOUS "$try/bin/glorious-build" run 2> /dev/null) || true
[ "$(printf '%s\n' "$got" | head -n 1)" = "Hello, world!" ] ||
    fail "bin/glorious-build does not build and run a new package (it gave: $got)"
[ -x "$try/lib/glorious/glorious-lsp" ] || fail "no glorious-lsp"

mv "$tarball" "$out/$name.tar.gz"
(cd "$out" && sha256sum "$name.tar.gz" > "$name.tar.gz.sha256")
echo "$out/$name.tar.gz ($(du -h "$out/$name.tar.gz" | cut -f1))"
