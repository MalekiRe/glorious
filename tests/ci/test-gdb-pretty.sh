#!/bin/sh
# End-to-end verification suite for Glorious native GDB & LLDB pretty-printers
# (`tools/debug/glorious-gdb`, `tools/debug/glorious_gdb.py`, `tools/debug/glorious_lldb.py`).
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root" || exit 1

if [ -n "${GLORIOUS:-${GLORIOUS2:-}}" ]; then
    g2="${GLORIOUS:-${GLORIOUS2:-}}"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    g2="$root/build/bootstrap/glorious2"
elif command -v glorious2 >/dev/null 2>&1; then
    g2=$(command -v glorious2)
elif command -v glorious2-base >/dev/null 2>&1; then
    g2=$(command -v glorious2-base)
else
    g2="$root/build/bootstrap/glorious2"
fi
if [ ! -x "$g2" ]; then
    echo "test-gdb-pretty: compiler not found or not executable: $g2" >&2
    exit 1
fi

echo "=== [1/4] Python syntax & shell wrapper validation ==="
python3 -m py_compile "$root/tools/debug/glorious_gdb.py" "$root/tools/debug/glorious_lldb.py"
sh -n "$root/tools/debug/glorious-gdb"
sh -n "$root/tools/debug/glorious-lldb"
[ -x "$root/tools/debug/glorious-gdb" ]
[ -x "$root/tools/debug/glorious-lldb" ]
echo "PY_AND_SH_SYNTAX_OK"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/g2-gdb-pretty.XXXXXX")
# shellcheck disable=SC2317
cleanup() { rm -rf "$tmp"; }
trap cleanup EXIT

export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"
export GLORIOUS_CACHE_DIR="$tmp/cache"
export XDG_CACHE_HOME="$tmp/cache"

src="$tmp/pretty_demo.glorious"
cat > "$src" << 'EOF'
use std::host::{run_host, println};
use std::hash::HashMap;
use std::collections::BTreeMap;

#[inline(never)]
fn inspect(
    s_empty: String,
    s_short: String,
    s_esc: String,
    s_long: String,
    sr: &str,
    v: Vec<i64>,
    vs: Vec<String>,
    vb: Vec<Bool>,
    sl: &[i64],
    slm: &mut [i64],
    b_t: Bool,
    b_f: Bool,
    o_s: Option<i64>,
    o_n: Option<i64>,
    o_str: Option<String>,
    o_ref: Option<&i64>,
    o_bool: Option<Bool>,
    r_ok: Result<i64, String>,
    r_err: Result<i64, String>,
    m: HashMap<String, i64>,
    bt: BTreeMap<String, i64>,
) -> i64 {
    let total = v.len() as i64 + vs.len() as i64 + vb.len() as i64
        + sl.len() as i64 + slm.len() as i64
        + m.len() as i64 + bt.len() as i64;
    let uninit_later = String::from("initialized later");
    total + uninit_later.len() as i64
}

fn main() {
    run_host({
        let s_empty = String::new();
        let s_short = String::from("hello glorious");
        let s_esc = String::from("tab\t\"q\"\n");
        let s_long = String::from("this is a much longer string that definitely lives on the heap");
        let sr = "hello slice";

        let mut v: Vec<i64> = Vec::new();
        Vec::push(&mut v, 10);
        Vec::push(&mut v, 20);
        Vec::push(&mut v, 30);

        let mut vs: Vec<String> = Vec::new();
        Vec::push(&mut vs, String::from("alpha"));
        Vec::push(&mut vs, String::from("a very long beta string stored on the heap"));

        let mut vb: Vec<Bool> = Vec::new();
        Vec::push(&mut vb, true);
        Vec::push(&mut vb, false);
        Vec::push(&mut vb, true);

        let mut mv: Vec<i64> = Vec::new();
        Vec::push(&mut mv, 100);
        Vec::push(&mut mv, 200);

        let mut m: HashMap<String, i64> = HashMap::new();
        HashMap::insert(&mut m, String::from("a"), 1);
        HashMap::insert(&mut m, String::from("b"), 2);
        HashMap::insert(&mut m, String::from("gone"), 99);
        let _ = HashMap::remove(&mut m, &"gone");

        let mut bt: BTreeMap<String, i64> = BTreeMap::new();
        BTreeMap::insert(&mut bt, String::from("k1"), 100);
        BTreeMap::insert(&mut bt, String::from("k2"), 200);

        let target: i64 = 99;
        let n = inspect(
            s_empty,
            s_short,
            s_esc,
            s_long,
            sr,
            v,
            vs,
            vb,
            &[10, 20, 30],
            Vec::as_mut_slice(&mut mv),
            true,
            false,
            Some(42),
            None,
            Some(String::from("nested")),
            Some(&target),
            Some(true),
            Ok(7),
            Err(String::from("boom")),
            m,
            bt,
        );
        println(n.to_string().as_str())
    })
}
EOF

echo "=== [2/4] Compile with -g and verify LLVM bitcode ==="
"$g2" ir -g "$src" -o "$tmp/pretty.bc"
opt -passes=verify "$tmp/pretty.bc" -disable-output
"$g2" native -g "$src" -o "$tmp/pretty_app"
out=$(timeout 30s "$tmp/pretty_app")
[ "$out" = "34" ]
echo "COMPILE_AND_VERIFY_OK"

echo "=== [3/4] GDB pretty-printer end-to-end assertions ==="
if ! command -v gdb >/dev/null 2>&1; then
    echo "SKIP: gdb not installed on this host"
    echo "TEST_GDB_PRETTY_SKIPPED"
    exit 0
fi

timeout 30s "$root/tools/debug/glorious-gdb" --batch \
    -ex "set debuginfod enabled off" \
    -ex "set print elements 100" \
    -ex "b inspect" \
    -ex "run" \
    -ex "info locals" \
    -ex "p s_empty" \
    -ex "p s_short" \
    -ex "p s_esc" \
    -ex "p s_long" \
    -ex "p sr" \
    -ex "p v" \
    -ex "p vs" \
    -ex "p vb" \
    -ex "p sl" \
    -ex "p slm" \
    -ex "p b_t" \
    -ex "p b_f" \
    -ex "p o_s" \
    -ex "p o_n" \
    -ex "p o_str" \
    -ex "p o_ref" \
    -ex "p o_bool" \
    -ex "p r_ok" \
    -ex "p r_err" \
    -ex "p m" \
    -ex "p bt" \
    "$tmp/pretty_app" > "$tmp/gdb_pretty.txt" 2>&1

cat "$tmp/gdb_pretty.txt"

assert_line() {
    if ! grep -Fqx -- "$1" "$tmp/gdb_pretty.txt"; then
        echo "FAIL: expected exact line: $1" >&2
        exit 1
    fi
}

assert_grep() {
    if ! grep -Eq -- "$1" "$tmp/gdb_pretty.txt"; then
        echo "FAIL: expected pattern: $1" >&2
        exit 1
    fi
}

assert_line '$1 = ""'
assert_line '$2 = "hello glorious"'
assert_line '$3 = "tab\t\"q\"\n"'
assert_line '$4 = "this is a much longer string that definitely lives on the heap"'
assert_line '$5 = "hello slice"'
assert_line '$6 = Vec(len=3) = {10, 20, 30}'
assert_line '$7 = Vec(len=2) = {"alpha", "a very long beta string stored on the heap"}'
assert_line '$8 = Vec(len=3) = {true, false, true}'
assert_line '$9 = &[i64](len=3) = {10, 20, 30}'
assert_line '$10 = &mut [i64](len=2) = {100, 200}'
assert_line '$11 = true'
assert_line '$12 = false'
assert_line '$13 = Some(42)'
assert_line '$14 = None'
assert_line '$15 = Some("nested")'
assert_grep '^\$16 = Some\(0x[0-9a-fA-F]+\)$'
assert_line '$17 = Some(true)'
assert_line '$18 = Ok(7)'
assert_line '$19 = Err("boom")'
assert_grep '^\$20 = HashMap\(len=2\) = \{'
assert_grep '\["a"\] = 1'
assert_grep '\["b"\] = 2'
if grep -Fq '"gone"' "$tmp/gdb_pretty.txt"; then
    echo "FAIL: deleted HashMap key 'gone' should not be printed" >&2
    exit 1
fi
assert_line '$21 = BTreeMap(len=2) = {["k1"] = 100, ["k2"] = 200}'
if grep -Fq "Traceback (most recent call last):" "$tmp/gdb_pretty.txt"; then
    echo "FAIL: Python exception inside GDB pretty-printer" >&2
    exit 1
fi
echo "GDB_PRETTY_ASSERTIONS_OK"

echo "=== [4/4] Verify GDB/MI variable-children expansion ==="
timeout 30s "$root/tools/debug/glorious-gdb" --batch \
    -ex "set debuginfod enabled off" \
    -ex "b inspect" \
    -ex "run" \
    -ex 'interpreter-exec mi "-enable-pretty-printing"' \
    -ex 'interpreter-exec mi "-var-create var_v * v"' \
    -ex 'interpreter-exec mi "-var-list-children --all-values var_v"' \
    -ex 'interpreter-exec mi "-var-create var_vs * vs"' \
    -ex 'interpreter-exec mi "-var-list-children --all-values var_vs"' \
    "$tmp/pretty_app" > "$tmp/gdb_mi.txt" 2>&1

grep -Fq 'exp="[0]",numchild="0",value="10"' "$tmp/gdb_mi.txt"
grep -Fq 'exp="[1]",numchild="0",value="20"' "$tmp/gdb_mi.txt"
grep -Fq 'exp="[2]",numchild="0",value="30"' "$tmp/gdb_mi.txt"
grep -Fq 'exp="[0]",numchild="0",value="\"alpha\""' "$tmp/gdb_mi.txt"
echo "GDB_MI_CHILDREN_OK"

echo "TEST_GDB_PRETTY_ALL_OK"
