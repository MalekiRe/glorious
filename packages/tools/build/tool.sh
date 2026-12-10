#!/bin/sh
# A program of one of the repository's packages (the language server, the
# formatter, glorious-doc: `tools/*/Glorious.toml`) built by glorious-build
# and copied to OUT:
#
#   sh tools/build/tool.sh PACKAGE_DIR PROGRAM OUT
#
# glorious-build is `$GLORIOUS_BUILD`, else built here (natively, by stage
# 1) and kept for its sources and stage 1 as they are; the compiler is
# `$GLORIOUS`, else the repository's stage 1. What the build makes is kept in
# `$XDG_CACHE_HOME/glorious-tools` (else `~/.cache/glorious-tools`), one
# target directory for each stage 1 and package, so that a program whose
# sources did not change is not built again.
set -u
if [ $# -ne 3 ]; then echo "usage: sh tools/build/tool.sh PACKAGE_DIR PROGRAM OUT" >&2; exit 64; fi
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
GLORIOUS=${GLORIOUS:-$root/build/bootstrap/glorious2}
GLORIOUS_LIBRARY=${GLORIOUS_LIBRARY:-$root/library}
GLORIOUS_RT=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
export GLORIOUS GLORIOUS_LIBRARY GLORIOUS_RT
dir=$(cd "$1" && pwd) || exit 1
program=$2
out=$3
cache=${XDG_CACHE_HOME:-$HOME/.cache}/glorious-tools
mkdir -p "$cache"
# (Stage 1 as it is: where, how long, when made.)
stage1=$(ls -lL --time-style=+%s "$GLORIOUS" 2>/dev/null | awk '{ print $5 "-" $6 }')
[ -n "$stage1" ] || stage1=none

gb=${GLORIOUS_BUILD:-}
if [ -z "$gb" ]; then
    key=$( { echo "$GLORIOUS $stage1"; find "$here" -name '*.glorious' -not -path "$here/test/*" | sort | xargs cat; } | sha256sum | cut -c 1-16)
    gb=$cache/glorious-build-$key
    if [ ! -x "$gb" ]; then
        rm -f "$cache"/glorious-build-*
        if ! "$GLORIOUS" native "$here/build.glorious" "$gb.part" > "$cache/glorious-build.log" 2>&1; then
            echo "glorious-build does not compile:"; cat "$cache/glorious-build.log"; rm -f "$gb.part" "$gb.part.ll"; exit 1
        fi
        rm -f "$gb.part.ll"
        mv "$gb.part" "$gb"
    fi
fi

# (Those made by another stage 1 taken away.)
built_by=$cache/target/$(echo "$GLORIOUS $stage1" | sha256sum | cut -c 1-16)
for d in "$cache"/target/*; do [ "$d" = "$built_by" ] || rm -rf "$d"; done
target=$built_by/$(echo "$dir" | sha256sum | cut -c 1-16)
"$gb" --manifest-path "$dir" --target-dir "$target" build --bin "$program" || exit 1
cp "$target/bin/$program" "$out"
