#!/bin/sh
# A release of Glorious for x86-64 Linux, `glorious-VERSION-x86_64-linux.tar.gz`
# (and its `.sha256`), written in the current directory (or `OUT`):
#
#   bin/glorious          self-hosted compiler driver (`glorious2`)
#   bin/gloriousc         standalone pure compiler (`check|core|ir|c`)
#   bin/glorious2         sharded parallel native driver
#   bin/glorious-build    the build tool and package manager (tools/build)
#   bin/glorious-lsp      the language server (tools/lsp)
#   bin/glorious-fmt      the formatter (tools/fmt)
#   bin/glorious-vm       the sandboxed bytecode VM (vm)
#   lib/glorious/         binaries, `libglorious_rt.a`, and `library/`
#   packages/examples/             programs to try
#   share/doc/glorious/   the specifications and stability docs
#   README, install.sh, VERSION
#
#   sh tests/release/package.sh VERSION      (e.g. 0.1.0, from the tag v0.1.0)
set -eu
if [ $# -ne 1 ]; then echo "usage: sh tests/release/package.sh VERSION" >&2; exit 64; fi
version=$1
case $version in
    "" | *[!0-9A-Za-z.+-]*) echo "a version is letters, digits, \`.\`, \`+\` and \`-\`: $version" >&2; exit 64 ;;
esac
root=$(cd "$(dirname "$0")/../.." && pwd)
out=$(cd "${OUT:-.}" && pwd)
bootdir=${GLORIOUS_DIST_DIR:-$root/build/bootstrap}
vmdir=${GLORIOUS_VM_DIR:-$root/compiler/vm/target/release}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}

for f in "$bootdir/gloriousc" "$bootdir/glorious2" "$bootdir/glorious-build" \
         "$bootdir/glorious-lsp" "$bootdir/glorious-fmt" "$rt" "$vmdir/glorious-vm"; do
    if [ ! -e "$f" ]; then
        echo "missing $f: build the Stage 2 toolchain and VM first" >&2
        exit 1
    fi
done

name=glorious-$version-x86_64-linux
work=$(mktemp -d "${TMPDIR:-/tmp}/glorious-package.XXXXXX")
trap 'rm -rf "$work"' EXIT
stage=$work/$name
src=$work/src
mkdir -p "$stage/bin" "$stage/lib/glorious" "$stage/share/doc/glorious" "$src"

ref=${REF:-HEAD}
if git -C "$root" rev-parse --verify -q "$ref^{commit}" > /dev/null 2>&1; then
    git -C "$root" archive "$ref" library examples docs \
        docs/specs/glorious-language-specification.md docs/specs/glorious-standard-library-specification.md | tar -x -C "$src"
    commit=$(git -C "$root" rev-parse "$ref^{commit}")
else
    (cd "$root" && cp -R library examples docs \
        docs/specs/glorious-language-specification.md docs/specs/glorious-standard-library-specification.md "$src/")
    commit=unknown
fi

cp "$bootdir/gloriousc" "$bootdir/glorious2" "$bootdir/glorious-build" \
   "$bootdir/glorious-lsp" "$bootdir/glorious-fmt" "$vmdir/glorious-vm" \
   "$rt" "$stage/lib/glorious/"
cp -R "$src/library" "$stage/lib/glorious/library"

if command -v strip > /dev/null; then
    strip "$stage/lib/glorious/gloriousc" "$stage/lib/glorious/glorious2" \
          "$stage/lib/glorious/glorious-build" "$stage/lib/glorious/glorious-lsp" \
          "$stage/lib/glorious/glorious-fmt" "$stage/lib/glorious/glorious-vm"
fi

cat > "$stage/bin/glorious" <<EOF
#!/bin/sh
# Glorious $version: self-hosted native compiler driver.
here=\$(dirname "\$(readlink -f "\$0")")
if [ "\$#" -eq 1 ] && [ "\$1" = --version ]; then echo "glorious $version ($commit)"; exit 0; fi
GLORIOUS_LIBRARY=\${GLORIOUS_LIBRARY:-\$here/../lib/glorious/library}
GLORIOUS_RT=\${GLORIOUS_RT:-\$here/../lib/glorious/libglorious_rt.a}
export GLORIOUS_LIBRARY GLORIOUS_RT
exec "\$here/../lib/glorious/glorious2" "\$@"
EOF

for exe in gloriousc glorious2; do
    cat > "$stage/bin/$exe" <<EOF
#!/bin/sh
here=\$(dirname "\$(readlink -f "\$0")")
GLORIOUS_LIBRARY=\${GLORIOUS_LIBRARY:-\$here/../lib/glorious/library}
GLORIOUS_RT=\${GLORIOUS_RT:-\$here/../lib/glorious/libglorious_rt.a}
export GLORIOUS_LIBRARY GLORIOUS_RT
exec "\$here/../lib/glorious/$exe" "\$@"
EOF
done

for exe in glorious-build glorious-lsp glorious-fmt; do
    cat > "$stage/bin/$exe" <<EOF
#!/bin/sh
here=\$(dirname "\$(readlink -f "\$0")")
GLORIOUS=\${GLORIOUS:-\$here/glorious}
GLORIOUS_LIBRARY=\${GLORIOUS_LIBRARY:-\$here/../lib/glorious/library}
GLORIOUS_RT=\${GLORIOUS_RT:-\$here/../lib/glorious/libglorious_rt.a}
export GLORIOUS GLORIOUS_LIBRARY GLORIOUS_RT
exec "\$here/../lib/glorious/$exe" "\$@"
EOF
done

cat > "$stage/bin/glorious-vm" <<'EOF'
#!/bin/sh
here=$(dirname "$(readlink -f "$0")")
exec "$here/../lib/glorious/glorious-vm" "$@"
EOF

chmod 755 "$stage"/bin/*

cp -R "$src/examples" "$stage/examples"
cp "$src/docs/specs/glorious-language-specification.md" "$src/docs/specs/glorious-standard-library-specification.md" \
    "$src/docs/stability.md" "$stage/share/doc/glorious/"
if [ -e "$src/docs/versioning.md" ]; then cp "$src/docs/versioning.md" "$stage/share/doc/glorious/"; fi
printf '%s\n%s\n' "$version" "$commit" > "$stage/VERSION"
cp "$root/release/install.sh" "$stage/install.sh"
chmod 755 "$stage/install.sh"
sed -e "s/@VERSION@/$version/g" -e "s/@COMMIT@/$commit/g" "$root/release/README.in" > "$stage/README"

tarball=$work/$name.tar.gz
tar -C "$work" --owner=0 --group=0 --numeric-owner --sort=name -czf "$tarball" "$name"

# Smoke-test the unpacked release outside the repository.
mkdir "$work/try"
tar -C "$work/try" -xzf "$tarball"
try=$work/try/$name
"$try/bin/glorious" --version
got=$(cd "$work/try" && env -u GLORIOUS -u GLORIOUS_LIBRARY -u GLORIOUS_RT "$try/bin/glorious-build" new hello > /dev/null 2>&1 &&
    cd hello && env -u GLORIOUS -u GLORIOUS_LIBRARY -u GLORIOUS_RT "$try/bin/glorious-build" run 2> /dev/null) || true
[ "$(printf '%s\n' "$got" | head -n 1)" = "Hello, world!" ] || {
    echo "bin/glorious-build failed on fresh package (got: $got)" >&2
    exit 1
}

mv "$tarball" "$out/$name.tar.gz"
(cd "$out" && sha256sum "$name.tar.gz" > "$name.tar.gz.sha256")
echo "$out/$name.tar.gz ($(du -h "$out/$name.tar.gz" | cut -f1))"
