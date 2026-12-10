#!/bin/sh
# The tools' lexer against the compiler's, on the files given: each file's
# tokens that are not white space or comments, their line, column and
# class, from both; and whether the tokens' texts are the file again.
# (`compiler/front/lex`; the compiler's is `Glorious/Syntax/Lexer.lean`.)
set -e
root=$(cd "$(dirname "$0")/../../.." && pwd)
out=${OUT:-$(mktemp -d)}
glorious=${GLORIOUS:-}
if [ -z "$glorious" ]; then
  if [ -x "$root/build/bootstrap/glorious2" ]; then glorious="$root/build/bootstrap/glorious2"
  elif command -v glorious2-base >/dev/null 2>&1; then glorious=$(command -v glorious2-base)
  elif command -v glorious2 >/dev/null 2>&1; then glorious=$(command -v glorious2)
  else glorious="$root/build/bootstrap/glorious2"; fi
fi
"$glorious" native --library "$root/library" "$root/compiler/checks/lexcheck.glorious" -o "$out/lexcheck" > /dev/null
(cd "$root" && lake env lean --run compiler/checks/oracle/Lex.lean "$@") > "$out/stage1.txt" 2>&1
for f in "$@"; do echo "== $f"; "$out/lexcheck" "$f" | sed '$d'; done > "$out/tools.txt"
echo "$# files; $(grep -c 'NOT WHOLE' "$out/tools.txt" || true) not whole; differences:"
diff "$out/tools.txt" "$out/stage1.txt" || true
