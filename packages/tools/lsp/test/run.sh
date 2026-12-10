#!/bin/sh
# The language server's tests: each session `NAME.in` (framed messages, as a
# client sends them; made from `NAME.jsonl` by `frame.sh`) piped into the
# native server, what it writes and its exit code compared with `NAME.out`.
# The documents of the sessions are in `/tmp/glorious-lsp-test`, made from
# `files/` first, with the library linked beside them (so that the places
# of its declarations are the same wherever the repository is).
#
#   sh tools/lsp/test/run.sh            build the server, run every session
#   sh tools/lsp/test/run.sh NAME...    only these
#   sh tools/lsp/test/run.sh --update   make every `.in` again from its
#                                       `.jsonl`, and every `.out` from what
#                                       the server writes now
#
# `GLORIOUS`: stage 1 (default the repository's build); `LSP`: a server
# already built, to use instead of building one (else it is built by
# glorious-build, `tools/build/tool.sh`).
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"
update=false
if [ "${1:-}" = "--update" ]; then update=true; shift; fi

work=$(mktemp -d /tmp/glorious-lsp-run.XXXXXX)
trap 'rm -rf "$work"' EXIT INT TERM

bin=${LSP:-}
if [ -z "$bin" ]; then
    if ! GLORIOUS=$G sh "$root/packages/tools/build/tool.sh" "$here/.." lsp "$work/lsp"; then echo "the server does not build"; exit 1; fi
    bin=$work/lsp
fi

docs=/tmp/glorious-lsp-test
rm -rf "$docs"
mkdir -p "$docs"
cp -R "$here/files/." "$docs/"
ln -s "$root/library" "$docs/library"

if [ $# -eq 0 ]; then
    set --
    for f in "$here"/*.jsonl; do set -- "$@" "$(basename "$f" .jsonl)"; done
fi

# A message a line, for a diff to read.
split() { tr -d '\r' < "$1" | sed 's/}Content-Length/}\nContent-Length/g'; }

ok=0
bad=0
for name in "$@"; do
    if $update; then sh "$here/frame.sh" < "$here/$name.jsonl" > "$here/$name.in"; fi
    start=$(date +%s%N)
    GLORIOUS=$G "$bin" < "$here/$name.in" > "$work/$name.out"
    code=$?
    end=$(date +%s%N)
    printf '\n-- exit %s\n' "$code" >> "$work/$name.out"
    ms=$(( (end - start) / 1000000 ))
    if $update; then
        cp "$work/$name.out" "$here/$name.out"
        echo "updated $name ($ms ms)"
    elif cmp -s "$work/$name.out" "$here/$name.out"; then
        ok=$((ok + 1))
        echo "ok   $name ($ms ms)"
    else
        bad=$((bad + 1))
        echo "FAIL $name ($ms ms)"
        split "$here/$name.out" > "$work/expected"
        split "$work/$name.out" > "$work/actual"
        diff "$work/expected" "$work/actual" | head -40
    fi
done
rm -rf "$docs"
if ! $update; then echo "$ok passed, $bad failed"; fi
[ "$bad" -eq 0 ]
