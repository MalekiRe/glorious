#!/bin/sh
# The tools' name resolution against the compiler's, on the files given
# (`compiler/front/names`, through `compiler/checks/namecheck.glorious --oracle`; the
# compiler's is `Glorious/Syntax/Modules.lean` and its checker, through
# `compiler/checks/oracle/Names.lean`). Of each file, from both:
#
# * what is said of its names: `ok`, or the errors, a line each, the first
#   first. The compiler says the first error of the program whole; where it
#   is about names (a name not found, private, ambiguous, declared twice, a
#   module not found or in a circle, a `use` that brings nothing, fields
#   named wrong, a name written after a type, an effect or a trait it is
#   not of), the tools' first error must be the same line, place
#   (`line:col:`, the statement's), function (`in `f`:`) and message. Where
#   the compiler accepts the program, the tools must say nothing. Where it
#   refuses it for something else (types, borrows), what the tools say
#   cannot be checked: counted apart. A text the compiler does not read is
#   left out (`compiler/checks/oracle/parse.sh` compares those).
# * for each module of the program's own, each declaration its items name
#   (`use MODULE GLOBAL`, see `compiler/checks/oracle/Names.lean`): the two sets must
#   be the same, where the compiler resolved the program's names.
#
# A function written in a block is named by the compiler with a number of
# the parser's (`inner%1000007`): compared as `inner%?`.
#
# The oracle is the compiler's library linked with `Names.lean` as a program
# of its own, from the objects its last build left (`.lake/build/ir`), as
# `compiler/checks/oracle/core.sh` links its own; where it cannot be linked so, `lean
# --run` it is (some fifty times slower). The files go in groups of 32, at
# most `JOBS` (4) groups at a time, on each side. With `NAMECHECK` naming a
# `namecheck` already built, it is not built again.
set -e
root=$(cd "$(dirname "$0")/../../.." && pwd)
out=${OUT:-$(mktemp -d)}
jobs=${JOBS:-4}
mkdir -p "$out"
rm -rf "$out/groups"
mkdir "$out/groups"
# (The system's compiler and linker: those of Lean's toolchain do not link
# the runtime of native programs.)
PATH=$(echo "$PATH" | tr ':' '\n' | grep -v '/\.elan/toolchains/' | paste -sd: -)
namecheck=${NAMECHECK:-$out/namecheck}
if [ -z "${NAMECHECK:-}" ]; then
  glorious=${GLORIOUS:-}
  if [ -z "$glorious" ]; then
    if [ -x "$root/build/bootstrap/glorious2" ]; then glorious="$root/build/bootstrap/glorious2"
    elif command -v glorious2-base >/dev/null 2>&1; then glorious=$(command -v glorious2-base)
    elif command -v glorious2 >/dev/null 2>&1; then glorious=$(command -v glorious2)
    else glorious="$root/build/bootstrap/glorious2"; fi
  fi
  "$glorious" native --library "$root/library" "$root/compiler/checks/namecheck.glorious" -o "$out/namecheck" > /dev/null
  rm -f "$out/namecheck.ll"
fi
oracle="$out/names-oracle"
(
  cd "$root"
  toolchain=$(lake env printenv LEAN_SYSROOT 2>/dev/null || true)
  [ -n "$toolchain" ] || toolchain=$(dirname "$(dirname "$(elan which lean)")")
  leanc="$toolchain/bin/leanc"
  lake env lean -c "$out/Names.c" compiler/checks/oracle/Names.lean
  "$leanc" -c -O2 "$out/Names.c" -o "$out/Names.o"
  "$leanc" -c -O2 -DLEAN_EXPORTING .lake/build/ir/Glorious.c -o "$out/Glorious.o"
  # (The objects of the modules there are now: of one since removed, an
  # object may be left.)
  objs=$(find .lake/build/ir/Glorious -name '*.c.o.export' | while read -r f; do
    m=${f#.lake/build/ir/}; m=${m%.c.o.export}; [ -f "$m.lean" ] && echo "$f"; done)
  # shellcheck disable=SC2086
  "$leanc" "$out/Names.o" "$out/Glorious.o" $objs -o "$oracle"
) > "$out/oracle-build.log" 2>&1 || oracle=""
# (By their whole paths: the oracle runs where the compiler's library is.)
for f in "$@"; do case $f in /*) echo "$f" ;; *) echo "$PWD/$f" ;; esac; done | split -l 32 -a 4 - "$out/groups/"
export root namecheck oracle
ls "$out"/groups/* | xargs -P "$jobs" -n 1 sh -c '
  for f in $(cat "$0"); do
    timeout 60 "$namecheck" --library "$root/library" --oracle "$f" || printf "== %s\nerror the tools took too long\n" "$f"
  done > "$0.tools"
  if [ -n "$oracle" ]; then (cd "$root" && "$oracle" $(cat "$0")) > "$0.stage1" 2>&1
  else (cd "$root" && lake env lean --run compiler/checks/oracle/Names.lean $(cat "$0")) > "$0.stage1" 2>&1; fi'
cat "$out"/groups/*.tools > "$out/tools.txt"
cat "$out"/groups/*.stage1 > "$out/stage1.txt"
rm -f "$out/differences.txt" "$out/uses.txt" "$out/unchecked.txt"
awk -v out="$out" '
function names(line) {
    return line ~ /unknown name|unknown type|unknown effect|unknown trait|unknown constructor|is private to|cannot name module|is two things here|is a function of more than one trait|is a constructor of more than one type|has no `|there is no module|is declared twice|is the name of two constructors|has no file|is written twice|a module cannot be named|a module does not use itself|modules use each other in a circle|has private fields|the prelude is not brought in|has no field|of `[^`]*` is missing|is written once|is not a constructor|is not a function of|is not an operation of|has no operation|there is no function|and more than that are written|have no names|`super`: the first module|an implementation is written in the module|how often a type is used is said|alone is no type/
}
function norm(s) { gsub(/%[0-9]+/, "%?", s); return s }
FNR == 1 { side++ }
/^== / { file = substr($0, 4); if (side == 1) order[++n] = file; next }
/^ok$/ { st[side, file] = "ok"; next }
/^error / {
    line = norm(substr($0, 7))
    if (!((side, file) in first)) first[side, file] = line
    errs[side, file] = errs[side, file] "\n" line
    st[side, file] = "error"
    next
}
/^use / { if ($3 ~ /^(i8|i16|i32|i64|isize|i128|u8|u16|u32|u64|usize|u128|f32|f64|char)$/) next; uses[side, file, $0] = 1; has[side, file] = has[side, file] "\n" $0; next }
END {
    for (i = 1; i <= n; i++) {
        f = order[i]
        s1 = first[1, f]; s2 = first[2, f]
        if (s1 == "syntax") { syntax++; continue }
        if (st[1, f] == "ok") {
            accepted++
            if (st[2, f] == "ok") ok_ok++
            else { ok_err++; print "accepted by the compiler, the tools say: " s2 "\n  " f > out "/differences.txt" }
        } else if (names(s1)) {
            refused++
            if (s1 == s2) same++
            else {
                p1 = s1; sub(/:.*/, "", p1)
                print "the compiler: " s1 "\n  the tools: " (s2 == "" ? "ok" : s2) "\n  " f > out "/differences.txt"
                if (index(errs[2, f], "\n" s1) > 0) later++
                else other_err++
            }
        } else {
            unchecked++
            if (st[2, f] == "error") { unchecked_err++; print "refused by the compiler for another reason (" s1 "), the tools say: " s2 "\n  " f > out "/unchecked.txt" }
        }
        # (The names each module names, where the compiler resolved them.)
        if (has[1, f] != "" || st[1, f] == "ok") {
            resolved++
            m = split(has[1, f], a, "\n"); d = 0
            for (j = 2; j <= m; j++) { both_total++; if ((2, f, a[j]) in uses) agree++; else { only1++; d = 1; print "only the compiler: " a[j] "\n  " f > out "/uses.txt" } }
            m = split(has[2, f], b, "\n")
            for (j = 2; j <= m; j++) if (!((1, f, b[j]) in uses)) { only2++; d = 1; print "only the tools: " b[j] "\n  " f > out "/uses.txt" }
            if (d) differing++
        }
    }
    printf "%d files; %d not read by the compiler.\n", n, syntax
    printf "accepted by the compiler: %d; the tools accept %d, refuse %d.\n", accepted, ok_ok, ok_err
    printf "refused by the compiler for names: %d; the tools say the same first error of %d (the same error later: %d; otherwise: %d).\n", refused, same, later, other_err
    printf "refused by the compiler for another reason: %d; the tools say something of %d (not checked).\n", unchecked, unchecked_err
    printf "names resolved: %d files, %d differing; %d names of a module the compiler keeps, %d the same, %d only the compiler, %d only the tools.\n", resolved, differing, both_total, agree, only1, only2
}' "$out/stage1.txt" "$out/tools.txt"
echo "differences: $out/differences.txt $out/uses.txt; not checked: $out/unchecked.txt"
