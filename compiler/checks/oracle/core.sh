#!/bin/sh
# The back end of stage 2 against the compiler's, on the programs given:
# the compiler writes each program's Core as it hands it to its bytecode
# compiler, the Core before its passes, the Core before its typed lowering
# with its types, and the bytecode file it makes
# (`compiler/checks/oracle/Core.lean`); `tools/corecheck.glorious` (`compiler/stage2`)
# makes its own file of the first and says of each whether it is the same,
# or where it first differs and what is there; and runs its own passes on
# the second and says whether what they make is the first, or the first
# line that differs; and from the Core as elaborated, with its types
# (`NAME.typed`), runs the whole chain, its typed lowering, its passes and
# its bytecode, against each of those; and from the Core as the elaborator
# gives it, its constants not yet worked out and its types not found, with
# what the checker found (`NAME.elab`), its constants worked out
# (`stage2::comptime`) and its types found (`stage2::hints`), the two
# against `NAME.typed`, and then the same chain; and the native module
# stage 2 writes of `NAME.pre.core` (`stage2::native`) against `NAME.ll`,
# the module stage 1 writes. A program the compiler refuses is counted,
# not compared;
# one whose compile the oracle could not repeat to its types
# (`NAME.elab.err`) is counted too. With `WRITE=1` stage 2's files are
# kept beside (`NAME.s2.gbc`, `NAME.s2.typed`, `NAME.s2.ll`). With `ELAB=1`, stage 2's
# elaborator (`tools/elabcheck.glorious`, `stage2::elab`) is run too on what
# stage 1's was given (`NAME.flat`), each function of its Core against
# stage 1's (`NAME.elab`, by `NAME.elab.keys`), counted by tranche
# (`elab.txt`).
#
# The oracle is the compiler's library linked with `Core.lean` as a program
# of its own, from the objects its last build left (`.lake/build/ir`): run
# by `lean --run` it is interpreted, some fifty times slower. Where it cannot
# be linked so, `lean --run` it is. At most `JOBS` (4) compiles at a time.
set -e
root=$(cd "$(dirname "$0")/../../.." && pwd)
out=${OUT:-$(mktemp -d)}
jobs=${JOBS:-4}
mkdir -p "$out"
rm -rf "$out/core"
# (The system's compiler and linker: those of Lean's toolchain do not link
# the runtime of native programs.)
PATH=$(echo "$PATH" | tr ':' '\n' | grep -v '/\.elan/toolchains/' | paste -sd: -)
glorious=${GLORIOUS:-}
if [ -z "$glorious" ]; then
  if [ -x "$root/build/bootstrap/glorious2" ]; then glorious="$root/build/bootstrap/glorious2"
  elif command -v glorious2-base >/dev/null 2>&1; then glorious=$(command -v glorious2-base)
  elif command -v glorious2 >/dev/null 2>&1; then glorious=$(command -v glorious2)
  else glorious="$root/build/bootstrap/glorious2"; fi
fi
"$glorious" native --library "$root/library" "$root/compiler/checks/corecheck.glorious" -o "$out/corecheck" > /dev/null
rm -f "$out/corecheck.ll"

oracle="$out/core-oracle"
(
  cd "$root"
  toolchain=$(lake env printenv LEAN_SYSROOT 2>/dev/null || true)
  [ -n "$toolchain" ] || toolchain=$(dirname "$(dirname "$(elan which lean)")")
  leanc="$toolchain/bin/leanc"
  lake env lean -c "$out/Core.c" compiler/checks/oracle/Core.lean
  "$leanc" -c -O2 "$out/Core.c" -o "$out/Core.o"
  "$leanc" -c -O2 -DLEAN_EXPORTING .lake/build/ir/Glorious.c -o "$out/Glorious.o"
  # (The objects of the modules there are now: of one since removed, an
  # object may be left.)
  objs=$(find .lake/build/ir/Glorious -name '*.c.o.export' | while read -r f; do
    m=${f#.lake/build/ir/}; m=${m%.c.o.export}; [ -f "$m.lean" ] && echo "$f"; done)
  # shellcheck disable=SC2086
  "$leanc" "$out/Core.o" "$out/Glorious.o" $objs -o "$oracle"
) > "$out/oracle-build.log" 2>&1 || oracle=""

# Each directory's programs into a directory of their own (names repeat
# across directories), 16 to a process.
for f in "$@"; do
  abs="$(cd "$(dirname "$f")" && pwd)/$(basename "$f")"
  d="$out/core/$(dirname "$abs" | tr '/' '_')"
  mkdir -p "$d"
  echo "$abs" >> "$d/files"
done
for d in "$out"/core/*/; do
  if [ -n "$oracle" ]; then
    (cd "$root" && xargs -P "$jobs" -n 16 sh -c '"$0" "$@" "'"$d"'"' "$oracle" < "$d/files")
  else
    (cd "$root" && xargs -P "$jobs" -n 16 sh -c 'lake env lean --run compiler/checks/oracle/Core.lean "$@" "'"$d"'"' _ < "$d/files")
  fi
done
"$out/corecheck" --elab --typed --passes --native ${WRITE:+--write} "$out"/core/*/ | sed '$d' > "$out/check.txt"
refused=$(find "$out/core" -name '*.err' ! -name '*.elab.err' ! -name '*.ll.err' | wc -l)
unrepeated=$(find "$out/core" -name '*.elab.err' | wc -l)
unnative=$(find "$out/core" -name '*.ll.err' | wc -l)
echo "$# programs; $refused refused by the compiler; $unrepeated not repeated to the types; $unnative not built natively by it; bytecode: $(tail -n 1 "$out/check.txt");" \
  "passes: $(tail -n 2 "$out/check.txt" | head -n 1); whole chain: $(tail -n 3 "$out/check.txt" | head -n 1);" \
  "from the elaborated Core: $(tail -n 4 "$out/check.txt" | head -n 1);" \
  "native: $(tail -n 5 "$out/check.txt" | head -n 1);" \
  "differences (in $out):"
grep -v ' same$' "$out/check.txt" || true
if [ -n "${ELAB:-}" ]; then
  "$glorious" native --library "$root/library" "$root/compiler/checks/elabcheck.glorious" -o "$out/elabcheck" > /dev/null
  rm -f "$out/elabcheck.ll"
  "$out/elabcheck" "$out"/core/*/ > "$out/elab.txt"
  echo "elaborated by stage 2:"
  tail -n 8 "$out/elab.txt" | sed '$d'
fi
