#!/bin/sh
# The tools' syntax tree against the compiler's parser, on the files given:
# of each file, whether it parses (`ok`, or `error` and where the first
# error is) and the outline of its items, from both; and whether the
# tree's tokens are the file again. (`compiler/front/syntax`; the compiler's is
# `Glorious/Syntax/Parser.lean`.) What each says is wrong is left out of the
# comparison, where it is: only where.
set -e
root=$(cd "$(dirname "$0")/../../.." && pwd)
out=${OUT:-$(mktemp -d)}
"$root/.lake/build/bin/glorious" native "$root/compiler/checks/parsecheck.glorious" "$out/parsecheck" > /dev/null
rm -f "$out/parsecheck.ll"
(cd "$root" && lake env lean --run compiler/checks/oracle/Parse.lean "$@") > "$out/stage1.full" 2>&1
"$out/parsecheck" "$@" | sed '$d' > "$out/tools.full"
sed 's/^\(error [0-9:?]*\) .*/\1/' "$out/stage1.full" > "$out/stage1.txt"
grep -v '^whole$' "$out/tools.full" | sed 's/^\(error [0-9:?]*\) .*/\1/' > "$out/tools.txt"
echo "$# files; $(grep -c 'NOT WHOLE' "$out/tools.full" || true) not whole;" \
  "$(grep -c '^error' "$out/stage1.txt" || true) refused by the compiler, $(grep -c '^error' "$out/tools.txt" || true) with errors in the tree; differences:"
diff "$out/tools.txt" "$out/stage1.txt" || true
