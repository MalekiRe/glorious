#!/bin/sh
# What `glorious-doc` wrote, checked: in `OUT`, every link of every page
# (`href="..."`, and `[..](..)` in markdown) to a file there (or, a path
# with `/`, from there: the library's pages of `--library-docs`), and to an
# anchor of it (`id="..."`) where it names one; no anchor twice in a page.
# With `LIBRARY`, the library's directory the pages are of: each item its
# files write at the top of a module (`pub` there, any in the prelude) once
# in `search.json`, under its module.
#
#   sh tools/doc/test/check.sh OUT [LIBRARY]
set -u
out=${1:?usage: check.sh OUT [LIBRARY]}
lib=${2:-}
bad=0

ls "$out" > "$out/.files"
: > "$out/.outside"
# (The pages, and the other files, by name; then each page.)
set --
for f in "$out"/*.html "$out"/*.md; do if [ -f "$f" ]; then set -- "$@" "$f"; fi; done
if ! awk -v outside="$out/.outside" '
FNR == NR { files[$0] = 1; next }
FNR == 1 { f = FILENAME; sub(/.*\//, "", f) }
{
    line = $0
    while (match(line, /id="[^"]*"/)) {
        key = f "#" substr(line, RSTART + 4, RLENGTH - 5)
        if (key in ids) { print "anchor twice: " key; bad++ }
        ids[key] = 1
        line = substr(line, RSTART + RLENGTH)
    }
    line = $0
    while (match(line, /href="[^"]*"/)) {
        refs[++n] = f "\t" substr(line, RSTART + 6, RLENGTH - 7)
        line = substr(line, RSTART + RLENGTH)
    }
    if (f ~ /\.md$/) {
        line = $0
        while (match(line, /\]\([^) ]*\)/)) {
            refs[++n] = f "\t" substr(line, RSTART + 2, RLENGTH - 3)
            line = substr(line, RSTART + RLENGTH)
        }
    }
}
END {
    for (i = 1; i <= n; i++) {
        split(refs[i], r, "\t")
        h = r[2]
        if (h ~ /^[a-z]+:/) continue
        gsub(/&amp;/, "\\&", h)
        file = h; anchor = ""
        p = index(h, "#")
        if (p > 0) { file = substr(h, 1, p - 1); anchor = substr(h, p + 1) }
        if (file == "") file = r[1]
        checked++
        if (file ~ /\//) { print file "\t" (anchor == "" ? "-" : anchor) "\t" r[1] > outside; continue }
        if (!(file in files)) { print r[1] ": no file " file; bad++ }
        else if (anchor != "" && !((file "#" anchor) in ids)) { print r[1] ": no anchor " file "#" anchor; bad++ }
    }
    print checked " links checked"
    exit (bad > 0 ? 1 : 0)
}' "$out/.files" "$@"; then bad=1; fi
rm -f "$out/.files"
# (Each page outside `OUT` linked to, and each of its anchors, once.)
sort -u -t "$(printf '\t')" -k1,2 "$out/.outside" > "$out/.outside-once"
while IFS="$(printf '\t')" read -r file anchor from; do
    if [ ! -f "$out/$file" ]; then echo "$from: no file $file"; bad=1
    elif [ "$anchor" != - ] && ! grep -qF "id=\"$anchor\"" "$out/$file"; then echo "$from: no anchor $file#$anchor"; bad=1
    fi
done < "$out/.outside-once"
rm -f "$out/.outside" "$out/.outside-once"

if [ -n "$lib" ]; then
    # (Module, kind, name of each item written at the top of a module: at
    # no depth of braces, counted outside comments, texts and characters.
    # `prelude/int_operators.glorious` is the prelude of a program that is
    # not checked, in place of `operators.glorious`: not the library's.)
    for f in "$lib"/*.glorious "$lib"/*/*.glorious "$lib"/*/*/*.glorious; do
        [ -f "$f" ] || continue
        rel=${f#"$lib"/}
        rel=${rel%.glorious}
        case $rel in
            prelude/int_operators) continue ;;
            prelude/*) module=prelude; all=1 ;;
            *) module=$(printf '%s' "$rel" | sed 's|/|::|g'); all=0 ;;
        esac
        awk -v m="$module" -v all="$all" '
        {
            line = $0
            top = depth == 0
            code = line
            gsub(/\\./, "", code)
            gsub(/"[^"]*"/, "", code)
            gsub(/'\''[^'\'']'\''/, "", code)
            sub(/\/\/.*/, "", code)
            depth += gsub(/{/, "{", code) - gsub(/}/, "}", code)
            if (!top) next
            while (match(line, /^#\[[^]]*\] */)) line = substr(line, RLENGTH + 1)
            pub = 0
            if (line ~ /^pub /) { pub = 1; line = substr(line, 5) }
            if (!pub && !all) next
            if (!match(line, /^(fn|struct|enum|trait|effect|type|const|let) /)) next
            kind = substr(line, 1, RLENGTH - 1)
            rest = substr(line, RLENGTH + 1)
            if (match(rest, /^[A-Za-z_][A-Za-z0-9_]*/) || match(rest, /^[-+*\/%<>=!&|^~?]+/)) print m "\t" kind "\t" substr(rest, 1, RLENGTH)
        }' "$f"
    done | sort > "$out/.expected"
    sed -n 's/^{"kind":"\([^"]*\)","module":"\([^"]*\)","name":"\([^"]*\)".*/\2\t\1\t\3/p' "$out/search.json" | sort > "$out/.found"
    if ! awk -F '\t' '
    FNR == NR { count[$0]++; next }
    { want++; if (count[$0] != 1) { print "in search.json " (count[$0] + 0) " times: " $0; bad++ } }
    END { print want " items of the library, each once"; exit (bad > 0 ? 1 : 0) }' "$out/.found" "$out/.expected"; then bad=1; fi
    rm -f "$out/.expected" "$out/.found"
fi
[ "$bad" -eq 0 ]
