#!/bin/sh
# The types stage 2 finds (`compiler/front/types`, through
# `compiler/checks/typecheck.glorious --oracle`) against those the compiler's checker
# finds (`compiler/checks/oracle/Types.lean`), on the programs given. Of each program,
# from both: each function's type (`fn NAME: TYPE`), what each performs as
# its signature is written (`row NAME: {..}`), each `let`'s names with
# their types (`let LINE:COL NAME: TYPE`), and `ok`; or the first error.
# Compared:
#
# * where the compiler accepts the program: each line of the compiler's,
#   the same in the tools' (a type the compiler does not know whole, `?`
#   or with `_` in it, compared as far as it is known), rows counted apart;
#   and whether the tools accept it too;
# * where it refuses it for types (a message the tools say of types:
#   `expected`, `found`, `has no`, ..., or of effects: `is not handled
#   here`, ...), the first error: the same line. Where it refuses it for
#   something else (borrows, uses), counted apart.
#
# The oracle is the compiler's library linked with `Types.lean` as a
# program of its own, as `core.sh` links `Core.lean` (`ORACLE` names one
# already built, kept in `$OUT/types-oracle` otherwise). At most `JOBS` (4)
# processes at a time, 16 programs each (`LEAN_NUM_THREADS`, 2 unless
# given: the compiler checks on threads of its own). `STAGE1` names the
# compiler's output of a run before, `TOOL` a `typecheck` built before.
set -e
root=$(cd "$(dirname "$0")/../../.." && pwd)
out=${OUT:-$(mktemp -d)}
jobs=${JOBS:-4}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
mkdir -p "$out"
PATH=$(echo "$PATH" | tr ':' '\n' | grep -v '/\.elan/toolchains/' | paste -sd: -)
if [ -z "${TOOL:-}" ]; then
  glorious=${GLORIOUS:-}
  if [ -z "$glorious" ]; then
    if [ -x "$root/build/bootstrap/glorious2" ]; then glorious="$root/build/bootstrap/glorious2"
    elif command -v glorious2-base >/dev/null 2>&1; then glorious=$(command -v glorious2-base)
    elif command -v glorious2 >/dev/null 2>&1; then glorious=$(command -v glorious2)
    else glorious="$root/build/bootstrap/glorious2"; fi
  fi
  "$glorious" native --library "$root/library" "$root/compiler/checks/typecheck.glorious" -o "$out/typecheck" > /dev/null
  rm -f "$out/typecheck.ll"
  TOOL="$out/typecheck"
fi

oracle=${ORACLE:-}
if [ -n "$STAGE1" ]; then
  : # (The compiler's, from a run before: `STAGE1` names its output.)
elif [ -z "$oracle" ]; then
  oracle="$out/types-oracle"
  (
    cd "$root"
    toolchain=$(lake env printenv LEAN_SYSROOT 2>/dev/null || true)
    [ -n "$toolchain" ] || toolchain=$(dirname "$(dirname "$(elan which lean)")")
    leanc="$toolchain/bin/leanc"
    lake env lean -c "$out/Types.c" compiler/checks/oracle/Types.lean
    "$leanc" -c -O2 "$out/Types.c" -o "$out/Types.o"
    "$leanc" -c -O2 -DLEAN_EXPORTING .lake/build/ir/Glorious.c -o "$out/Glorious.o"
    objs=$(find .lake/build/ir/Glorious -name '*.c.o.export' | while read -r f; do
      m=${f#.lake/build/ir/}; m=${m%.c.o.export}; [ -f "$m.lean" ] && echo "$f"; done)
    # shellcheck disable=SC2086
    "$leanc" "$out/Types.o" "$out/Glorious.o" $objs -o "$oracle"
  ) > "$out/oracle-build.log" 2>&1 || oracle=""
fi

if [ -n "$STAGE1" ]; then cp "$STAGE1" "$out/stage1.txt"; else
for f in "$@"; do echo "$f"; done > "$out/list"
rm -rf "$out/parts"; mkdir -p "$out/parts"
split -l 16 "$out/list" "$out/parts/p"
if [ -n "$oracle" ]; then
  ls "$out"/parts/p* | xargs -P "$jobs" -I{} sh -c 'cd "$1" && xargs "$2" < "$3" > "$3.stage1" 2>&1' _ "$root" "$oracle" {}
else
  ls "$out"/parts/p* | xargs -P "$jobs" -I{} sh -c 'cd "$1" && xargs lake env lean --run compiler/checks/oracle/Types.lean < "$2" > "$2.stage1" 2>&1' _ "$root" {}
fi
cat "$out"/parts/p*.stage1 > "$out/stage1.txt"
fi
for f in "$@"; do timeout 60 "$TOOL" --library "$root/library" --oracle "$f" 2>&1 || echo "error the tools stopped"; done > "$out/tools.txt"
awk -v out="$out" '
function typed(line) {
    return line ~ /expected `|found `|has no |is not a |takes [0-9]+ arguments|unknown type|cannot be|mismatch|no implementation|does not implement|is given [0-9]+|ambiguous|is not known|of no type|infinite type|occurs in|is not handled here|nothing handles|says it performs|cannot perform effects|unknown effect|performs the row|performs what the implementation/
}
# (A type of the compiler'"'"'s with `_` or `?` in it: the tools'"'"' agrees if it
# is the same where the compiler'"'"'s is known.)
function agrees(a, b,   i, n, pa, pb) {
    if (a == b) return 1
    if (index(a, "_") == 0 && index(a, "?") == 0) return 0
    pa = a; pb = b
    gsub(/[][(){}<>,;:&]/, " & ", pa); gsub(/[][(){}<>,;:&]/, " & ", pb)
    return wild(pa, pb)
}
function wild(a, b,   ta, tb, n, m, i, j, depth) {
    n = split(a, ta, " +"); m = split(b, tb, " +")
    i = 1; j = 1
    while (i <= n && j <= m) {
        if (ta[i] == "_" || ta[i] == "?") {
            depth = 0
            do {
                if (tb[j] ~ /^[(<\[{]$/) depth++
                else if (tb[j] ~ /^[)>\]}]$/) depth--
                j++
            } while (j <= m && depth > 0)
            i++
            continue
        }
        if (ta[i] != tb[j]) return 0
        i++; j++
    }
    return i > n && j > m
}
function norm(s) { gsub(/%[0-9]+/, "%?", s); return s }
FNR == 1 { side++ }
/^== / { file = substr($0, 4); if (side == 1) order[++n] = file; next }
/^ok$/ { st[side, file] = "ok"; next }
/^error / { if (!((side, file) in first)) first[side, file] = norm(substr($0, 7)); st[side, file] = "error"; next }
/^(fn|let|row) / {
    # (The name before the first `: `, which no name has; of a `let`, with
    # its place.)
    at = index($0, ": "); k = substr($0, 1, at - 1); t = substr($0, at + 2)
    if ($1 == "let") k = $1 " " $2 " " $3
    # (A name the compiler writes, `borrowed%3`: no `let` of the program.)
    if ($1 == "let" && $3 ~ /%/) next
    k = norm(k)
    # (A function of the prelude, which stage 1 checks with a program
    # that declares a name the prelude has: not the program own.)
    if (k ~ /prelude::/) next
    if ($1 == "row") {
        if (!((side, file, k) in rty)) { rty[side, file, k] = t; rkeys[side, file] = rkeys[side, file] "\n" k }
    } else if (!((side, file, k) in ty)) { ty[side, file, k] = t; keys[side, file] = keys[side, file] "\n" k }
    next
}
END {
    for (i = 1; i <= n; i++) {
        f = order[i]
        if (st[1, f] == "ok") {
            accepted++
            if (st[2, f] == "ok") both_ok++
            else print "accepted by the compiler, the tools say: " first[2, f] "\n  " f > out "/differences.txt"
            m = split(keys[1, f], a, "\n"); d = 0
            for (j = 2; j <= m; j++) {
                k = a[j]; total++
                if (!((2, f, k) in ty)) { missing++; d = 1; print "missing " k ": " ty[1, f, k] "\n  " f > out "/types.txt" }
                else if (agrees(ty[1, f, k], ty[2, f, k])) same++
                else { differ++; d = 1; print k ": the compiler " ty[1, f, k] ", the tools " ty[2, f, k] "\n  " f > out "/types.txt" }
            }
            if (d == 0 && st[2, f] == "ok") whole++
            m = split(rkeys[1, f], a, "\n")
            for (j = 2; j <= m; j++) {
                k = a[j]; rtotal++
                if (!((2, f, k) in rty)) { rmissing++; print "missing " k ": " rty[1, f, k] "\n  " f > out "/rows.txt" }
                else if (rty[1, f, k] == rty[2, f, k]) rsame++
                else { rdiffer++; print k ": the compiler " rty[1, f, k] ", the tools " rty[2, f, k] "\n  " f > out "/rows.txt" }
            }
        } else if (typed(first[1, f])) {
            refused++
            if (first[1, f] == first[2, f]) said++
            else print "the compiler: " first[1, f] "\n  the tools: " (st[2, f] == "ok" ? "ok" : first[2, f]) "\n  " f > out "/differences.txt"
        } else {
            other++
            if (st[2, f] == "error") other_err++
        }
    }
    printf "%d files.\n", n
    printf "accepted by the compiler: %d; the tools accept %d; every type the same in %d.\n", accepted, both_ok, whole
    printf "types: %d, the same %d, different %d, missing %d.\n", total, same, differ, missing
    printf "rows: %d, the same %d, different %d, missing %d.\n", rtotal, rsame, rdiffer, rmissing
    printf "refused by the compiler for types: %d; the tools say the same first error of %d.\n", refused, said
    printf "refused by the compiler for something else: %d; the tools refuse %d (not checked).\n", other, other_err
}' "$out/stage1.txt" "$out/tools.txt"
echo "differences: $out/differences.txt $out/types.txt $out/rows.txt"
