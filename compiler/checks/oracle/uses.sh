#!/bin/sh
# The uses and borrows stage 2 finds (`compiler/front/uses`, through
# `compiler/checks/usecheck.glorious --oracle`) against those the compiler's checker
# finds (`compiler/checks/oracle/Uses.lean`), on the programs given. Of each program,
# from both: of each `let`'s names, how often the rest of its block uses
# each (`uses LINE:COL NAME: N`, 0, 1 or 2 for more) and, of those used
# more than once, the most along any one path (`most LINE:COL NAME: N`);
# each `let` borrowed, and so kept in a variable (`place LINE:COL NAME`);
# each place a value with a `drop` is destroyed (`drop LINE:COL KIND
# NAME`); and `ok`; or the first error. Compared:
#
# * where the compiler accepts the program: each fact of the compiler's,
#   the same in the tools' (a fact of the tools' the compiler has not,
#   counted apart: `extra`); and whether the tools accept it too;
# * where it refuses it for uses or borrows (a message of uses: `is used
#   more than once`, `has to be used`, ..., or of borrows: `holds a
#   reference to it`, `borrows from it`, `could be used after its block
#   has ended`, ...), the first error: the same line. Where it refuses it
#   for something else (types, names), whether the tools refuse it too.
#
# The oracle is the compiler's library linked with `Uses.lean` as a
# program of its own, as `types.sh` links `Types.lean` (`ORACLE` names one
# already built, kept in `$OUT/uses-oracle` otherwise). At most `JOBS` (4)
# processes at a time, 16 programs each (`LEAN_NUM_THREADS`, 2 unless
# given). `STAGE1` names the compiler's output of a run before, `TOOL` a
# `usecheck` built before.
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
  "$glorious" native --library "$root/library" "$root/compiler/checks/usecheck.glorious" -o "$out/usecheck" > /dev/null
  rm -f "$out/usecheck.ll"
  TOOL="$out/usecheck"
fi

oracle=${ORACLE:-}
if [ -n "$STAGE1" ]; then
  : # (The compiler's, from a run before: `STAGE1` names its output.)
elif [ -z "$oracle" ]; then
  oracle="$out/uses-oracle"
  (
    cd "$root"
    toolchain=$(lake env printenv LEAN_SYSROOT 2>/dev/null || true)
    [ -n "$toolchain" ] || toolchain=$(dirname "$(dirname "$(elan which lean)")")
    leanc="$toolchain/bin/leanc"
    lake env lean -c "$out/Uses.c" compiler/checks/oracle/Uses.lean
    "$leanc" -c -O2 "$out/Uses.c" -o "$out/Uses.o"
    "$leanc" -c -O2 -DLEAN_EXPORTING .lake/build/ir/Glorious.c -o "$out/Glorious.o"
    objs=$(find .lake/build/ir/Glorious -name '*.c.o.export' | while read -r f; do
      m=${f#.lake/build/ir/}; m=${m%.c.o.export}; [ -f "$m.lean" ] && echo "$f"; done)
    # shellcheck disable=SC2086
    "$leanc" "$out/Uses.o" "$out/Glorious.o" $objs -o "$oracle"
  ) > "$out/oracle-build.log" 2>&1 || oracle=""
fi

if [ -n "$STAGE1" ]; then cp "$STAGE1" "$out/stage1.txt"; else
for f in "$@"; do echo "$f"; done > "$out/list"
rm -rf "$out/parts"; mkdir -p "$out/parts"
split -l 16 "$out/list" "$out/parts/p"
if [ -n "$oracle" ]; then
  ls "$out"/parts/p* | xargs -P "$jobs" -I{} sh -c 'cd "$1" && xargs "$2" < "$3" > "$3.stage1" 2>&1' _ "$root" "$oracle" {}
else
  ls "$out"/parts/p* | xargs -P "$jobs" -I{} sh -c 'cd "$1" && xargs lake env lean --run compiler/checks/oracle/Uses.lean < "$2" > "$2.stage1" 2>&1' _ "$root" {}
fi
cat "$out"/parts/p*.stage1 > "$out/stage1.txt"
fi
rm -rf "$out/tparts"; mkdir -p "$out/tparts"
for f in "$@"; do echo "$f"; done | split -l 64 - "$out/tparts/p"
ls "$out"/tparts/p* | xargs -P "$jobs" -I{} sh -c 'for f in $(cat "$1"); do timeout 60 "$2" --library "$3/library" --oracle "$f" 2>&1 || printf "== %s\nerror the tools stopped (%s)\n" "$f" "$?"; done > "$1.tools"' _ {} "$TOOL" "$root"
cat "$out"/tparts/p*.tools > "$out/tools.txt"
awk -v out="$out" '
# (A refusal for uses or borrows.)
function owned(line) {
    return line ~ /used more than once|has to be used|can be used only once|is not used on every path|may leave what it is given unused|may use what it is given more than once|is given away more than once|is called after it is given away|lets go of what it holds|lets go of the rest|holds a reference to it|holds a `&mut` reference to it|borrows from it|could be used after its block has ended|could be called after|outlives the scope|is borrowed after its value is given away|copies its value|which uses it, can still be called|runs in the environment|is used on one path and not on another|is given away while|has `Drop`, so only the module|a field is read of a|nothing would run|nothing holds, not a reference|is not a mutable variable|which would then run once for each|run in the environment|the environment `/
}
function norm(s) { gsub(/%[0-9]+/, "%?", s); return s }
FNR == 1 { side++ }
/^== / { file = substr($0, 4); if (side == 1) order[++n] = file; next }
/^ok$/ { st[side, file] = "ok"; next }
/^error / { if (!((side, file) in first)) first[side, file] = norm(substr($0, 7)); st[side, file] = "error"; next }
/^(uses|most|place|drop) / {
    # (The fact without its value: the line before `: `, if it has one.)
    at = index($0, ": "); k = at ? substr($0, 1, at - 1) : $0; v = at ? substr($0, at + 2) : "yes"
    kind[$1] = 1
    if (!((side, file, k) in val)) { val[side, file, k] = v; keys[side, file] = keys[side, file] "\n" k }
    next
}
END {
    for (i = 1; i <= n; i++) {
        f = order[i]
        if (st[1, f] == "ok") {
            accepted++
            if (st[2, f] == "ok") both_ok++
            else {
                # (Why the tools refuse it: for uses or borrows, of this
                # checker; for types or names, of stage 2 before it; or the
                # tools stopped.)
                if (first[2, f] ~ /^the tools stopped/) wrong_stopped++
                else if (owned(first[2, f])) wrong_uses++
                else wrong_types++
                print "accepted by the compiler, the tools say: " first[2, f] "\n  " f > out "/differences.txt"
            }
            m = split(keys[1, f], a, "\n"); d = 0
            for (j = 2; j <= m; j++) {
                k = a[j]; split(k, w, " "); t = w[1]; total[t]++
                if (!((2, f, k) in val)) { missing[t]++; d = 1; print "missing " k ": " val[1, f, k] "\n  " f > out "/facts.txt" }
                else if (val[1, f, k] == val[2, f, k]) same[t]++
                else { differ[t]++; d = 1; print k ": the compiler " val[1, f, k] ", the tools " val[2, f, k] "\n  " f > out "/facts.txt" }
            }
            m = split(keys[2, f], a, "\n")
            for (j = 2; j <= m; j++) {
                k = a[j]; split(k, w, " "); t = w[1]
                if (!((1, f, k) in val)) { extra[t]++; d = 1; print "extra " k ": " val[2, f, k] "\n  " f > out "/facts.txt" }
            }
            if (d == 0 && st[2, f] == "ok") whole++
        } else if (owned(first[1, f])) {
            refused++
            if (st[2, f] == "error") refused_too++
            if (first[1, f] == first[2, f]) said++
            else print "the compiler: " first[1, f] "\n  the tools: " (st[2, f] == "ok" ? "ok" : first[2, f]) "\n  " f > out "/differences.txt"
        } else {
            other++
            if (st[2, f] == "error") other_err++
            if (first[1, f] == first[2, f]) other_said++
        }
    }
    printf "%d files.\n", n
    printf "accepted by the compiler: %d; the tools accept %d; every fact the same in %d.\n", accepted, both_ok, whole
    printf "  of those the tools refuse: for uses or borrows %d, for types or names (of stage 2 before this checker) %d, the tools stopped %d.\n", wrong_uses, wrong_types, wrong_stopped
    split("uses most place drop", ks, " ")
    for (j = 1; j <= 4; j++) {
        t = ks[j]
        printf "%s: %d, the same %d, different %d, missing %d; extra %d.\n", t, total[t], same[t], differ[t], missing[t], extra[t]
    }
    printf "refused by the compiler for uses or borrows: %d; the tools refuse %d, with the same first error %d.\n", refused, refused_too, said
    printf "refused by the compiler for something else: %d; the tools refuse %d, with the same first error %d.\n", other, other_err, other_said
    printf "the verdict the same: %d of %d.\n", both_ok + refused_too + other_err, n
}' "$out/stage1.txt" "$out/tools.txt"
echo "differences: $out/differences.txt $out/facts.txt"
