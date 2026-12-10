#!/bin/sh
# glorious-doc's tests: the documentation of the program `files/shapes.glorious`
# (and its module `files/geometry`), as HTML and as markdown, compared with
# `expected/html` and `expected/md`, and each checked (`check.sh`: every
# link to a page and an anchor that are there); then the whole library's,
# checked so too, and each of its items once in its search index; then the
# program's again with its names of the library linked to those pages, and
# `packages/examples/modules.glorious`'s, their links checked.
#
#   sh tools/doc/test/run.sh            build glorious-doc, run the tests
#   sh tools/doc/test/run.sh --update   make `expected/` again from what
#                                       glorious-doc writes now
#
# `GLORIOUS`: stage 1 (default the repository's build); `DOC`: a
# glorious-doc already built, to use instead of building one (else it is
# built by glorious-build, `tools/build/tool.sh`).
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"
update=false
if [ "${1:-}" = "--update" ]; then update=true; fi

work=$(mktemp -d /tmp/glorious-doc-run.XXXXXX)
trap 'rm -rf "$work"' EXIT INT TERM

bin=${DOC:-}
if [ -z "$bin" ]; then
    if ! GLORIOUS=$G sh "$root/packages/tools/build/tool.sh" "$here/.." doc "$work/glorious-doc"; then echo "glorious-doc does not build"; exit 1; fi
    bin=$work/glorious-doc
fi

ok=0
bad=0
pass() { ok=$((ok + 1)); echo "ok   $1"; }
fail() { bad=$((bad + 1)); echo "FAIL $1"; }

for form in html md; do
    flag=
    [ "$form" = md ] && flag=--markdown
    out=$work/$form
    if ! "$bin" $flag --library "$root/library" "$here/files/shapes.glorious" "$out" > /dev/null; then fail "shapes ($form): glorious-doc failed"; continue; fi
    if $update; then
        rm -rf "${here:?}/expected/$form"
        mkdir -p "$here/expected"
        cp -R "$out" "$here/expected/$form"
        echo "updated expected/$form"
    elif diff -r "$here/expected/$form" "$out" > "$work/diff"; then pass "shapes ($form)"
    else fail "shapes ($form)"; head -40 "$work/diff"
    fi
    if sh "$here/check.sh" "$out" > "$work/check"; then pass "shapes ($form) links: $(tail -1 "$work/check")"
    else fail "shapes ($form) links"; head -20 "$work/check"
    fi
done

if ! $update; then
    out=$work/library
    start=$(date +%s%N)
    if "$bin" "$root/library" "$out" > /dev/null; then
        end=$(date +%s%N)
        if sh "$here/check.sh" "$out" "$root/library" > "$work/check"; then pass "library ($(( (end - start) / 1000000 )) ms): $(tr '\n' ';' < "$work/check")"
        else fail "library"; head -20 "$work/check"
        fi
    else fail "library: glorious-doc failed"
    fi
    # The program's names of the library linked to the library's pages, and
    # the example of modules: every link checked.
    out=$work/linked
    if "$bin" --library "$root/library" --library-docs ../library "$here/files/shapes.glorious" "$out" > /dev/null; then
        if sh "$here/check.sh" "$out" > "$work/check"; then pass "shapes linked to the library: $(tail -1 "$work/check")"
        else fail "shapes linked to the library"; head -20 "$work/check"
        fi
    else fail "shapes linked to the library: glorious-doc failed"
    fi
    out=$work/modules
    if "$bin" --library "$root/library" "$root/packages/examples/modules.glorious" "$out" > /dev/null; then
        if sh "$here/check.sh" "$out" > "$work/check"; then pass "packages/examples/modules.glorious: $(tail -1 "$work/check")"
        else fail "packages/examples/modules.glorious"; head -20 "$work/check"
        fi
    else fail "packages/examples/modules.glorious: glorious-doc failed"
    fi
    # Modern syntax: `///` doc comments, attributes (`#[inline(always)]`,
    # `#[gpu_kernel]`), and effect rows (`/ {Log}`).
    cat > "$work/modern.glorious" << 'EOF'
//! Module doc with slash-bang.

/// A logging effect.
pub effect Log {
    /// Emit a numeric log value.
    emit(v: i64) -> ()
}

/// Compute a value with attributes and an effect row.
#[inline(always)]
pub fn compute(x: i64) -> i64 / {Log} {
    emit(x);
    x + 1
}
EOF
    out=$work/modern
    if "$bin" --library "$root/library" "$work/modern.glorious" "$out" > /dev/null; then
        if sh "$here/check.sh" "$out" > "$work/check" \
            && grep -q "Module doc with slash-bang." "$out/crate.html" \
            && grep -q "Compute a value with attributes and an effect row." "$out/crate.html" \
            && ! grep -q "<p>/ Compute" "$out/crate.html" \
            && grep -q "/ {.*Log.*}" "$out/crate.html"; then
            pass "modern syntax (///, attrs, effects): $(tail -1 "$work/check")"
        else fail "modern syntax (///, attrs, effects)"; cat "$work/check"
        fi
    else fail "modern syntax: glorious-doc failed"
    fi
    echo "$ok passed, $bad failed"
fi
[ "$bad" -eq 0 ]
