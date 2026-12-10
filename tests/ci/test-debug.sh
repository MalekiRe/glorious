#!/bin/sh
# DWARF debug-info (`-g` / `--debug`) end-to-end verification suite for Stage-2 Glorious.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root" || exit 1

if [ -n "${GLORIOUS:-${GLORIOUS2:-}}" ]; then
    g2="${GLORIOUS:-${GLORIOUS2:-}}"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    g2="$root/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    g2=$(command -v glorious2-base)
elif command -v glorious2 >/dev/null 2>&1; then
    g2=$(command -v glorious2)
else
    g2="$root/build/bootstrap/glorious2"
fi
if [ ! -x "$g2" ]; then
    echo "test-debug: compiler not found or not executable: $g2" >&2
    exit 1
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/g2-debug-suite.XXXXXX")
# shellcheck disable=SC2317
cleanup() { rm -rf "$tmp"; }
trap cleanup EXIT

export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"
export GLORIOUS_CACHE_DIR="$tmp/cache"
export XDG_CACHE_HOME="$tmp/cache"

src="$tmp/debug_demo.glorious"
cat > "$src" << 'EOF'
use std::host::{run_host, println};

fn add_nums(a: i64, b: i64) -> i64 {
    let sum = a + b;
    sum
}

fn compute(x: i64) -> i64 {
    let first = add_nums(x, 10);
    let second = add_nums(first, 32);
    second
}

fn inspect_types(n: i64, ratio: f64, flag: Bool, ptr_n: &i64) -> i64 {
    let mut acc: i64 = n;
    let doubled: i64 = *ptr_n * 2;
    acc = acc + doubled;
    let small: u8 = 7u8;
    let ch: char = 'A';
    if(flag and { ratio > 0.0 } and { small == 7u8 } and { ch == 'A' }) { acc } else { 0 }
}

fn main() {
    run_host({
        let res = compute(5);
        let extra = inspect_types(res, 2.5, true, &res);
        println(extra.to_string().as_str())
    })
}
EOF

echo "=== [1/6] Non-debug vs -g bitcode verification (llvm-dis + opt -passes=verify) ==="
"$g2" ir "$src" -o "$tmp/nodbg.bc"
llvm-dis "$tmp/nodbg.bc" -o "$tmp/nodbg.ll"
if grep -q "!llvm.dbg.cu" "$tmp/nodbg.ll"; then
    echo "FAIL: non-debug bitcode unexpectedly contains !llvm.dbg.cu" >&2
    exit 1
fi
opt -passes=verify "$tmp/nodbg.bc" -disable-output

"$g2" ir -g "$src" -o "$tmp/dbg.bc"
opt -passes=verify "$tmp/dbg.bc" -disable-output
llvm-dis "$tmp/dbg.bc" -o "$tmp/dbg.ll"
grep -q "!llvm.dbg.cu" "$tmp/dbg.ll"
grep -q '"Dwarf Version", i32 4' "$tmp/dbg.ll"
grep -q '"Debug Info Version", i32 3' "$tmp/dbg.ll"
grep -q 'DISubprogram(name: "add_nums"' "$tmp/dbg.ll"
grep -q 'DISubprogram(name: "compute"' "$tmp/dbg.ll"
grep -q 'DISubprogram(name: "inspect_types"' "$tmp/dbg.ll"
grep -q 'DISubprogram(name: "main"' "$tmp/dbg.ll"
grep -q 'DIBasicType(name: "i64", size: 64, encoding: DW_ATE_signed)' "$tmp/dbg.ll"
grep -q 'DIBasicType(name: "f64", size: 64, encoding: DW_ATE_float)' "$tmp/dbg.ll"
grep -q 'DIBasicType(name: "Bool", size: 8, encoding: DW_ATE_boolean)' "$tmp/dbg.ll"
grep -q 'DIBasicType(name: "u8", size: 8, encoding: DW_ATE_unsigned)' "$tmp/dbg.ll"
grep -q 'DIBasicType(name: "char", size: 32, encoding: DW_ATE_UTF)' "$tmp/dbg.ll"
grep -q 'DIDerivedType(tag: DW_TAG_pointer_type,' "$tmp/dbg.ll"
grep -q 'DILocalVariable(name: "a", arg: 1,' "$tmp/dbg.ll"
grep -q 'DILocalVariable(name: "b", arg: 2,' "$tmp/dbg.ll"
grep -q 'DILocalVariable(name: "sum",' "$tmp/dbg.ll"
grep -q 'DILocalVariable(name: "first",' "$tmp/dbg.ll"
grep -q 'DILocalVariable(name: "second",' "$tmp/dbg.ll"
grep -q 'DILocalVariable(name: "acc",' "$tmp/dbg.ll"
grep -q '#dbg_declare(' "$tmp/dbg.ll"
grep -q 'DILocation(line: 9,' "$tmp/dbg.ll"
grep -q 'DILocation(line: 10,' "$tmp/dbg.ll"

"$g2" ir --debug "$src" -o "$tmp/dbg2.bc"
cmp "$tmp/dbg.bc" "$tmp/dbg2.bc"
echo "IR_DEBUG_VERIFY_OK"

echo "=== [2/6] Cache isolation: non-debug build followed by -g build ==="
"$g2" native "$src" -o "$tmp/app_nodbg"
out_nodbg=$("$tmp/app_nodbg")
[ "$out_nodbg" = "141" ]

"$g2" native -g "$src" -o "$tmp/app_dbg"
out_dbg=$("$tmp/app_dbg")
[ "$out_dbg" = "141" ]

"$g2" native --debug "$src" -o "$tmp/app_dbg2"
out_dbg2=$("$tmp/app_dbg2")
[ "$out_dbg2" = "141" ]
echo "NATIVE_CACHE_ISOLATION_OK"

echo "=== [3/6] ELF .debug_info & .debug_line inspection (llvm-dwarfdump + readelf) ==="
llvm-dwarfdump --debug-info "$tmp/app_dbg" > "$tmp/dwarf_info.txt"
grep -q 'DW_AT_producer.*"glorious2"' "$tmp/dwarf_info.txt"
grep -q 'DW_AT_name.*"debug_demo.glorious"' "$tmp/dwarf_info.txt"
grep -q 'DW_AT_name.*"add_nums"' "$tmp/dwarf_info.txt"
grep -q 'DW_AT_name.*"compute"' "$tmp/dwarf_info.txt"
grep -q 'DW_AT_name.*"inspect_types"' "$tmp/dwarf_info.txt"
grep -q 'DW_AT_name.*"main"' "$tmp/dwarf_info.txt"
grep -q 'DW_TAG_formal_parameter' "$tmp/dwarf_info.txt"
grep -q 'DW_TAG_variable' "$tmp/dwarf_info.txt"
grep -q 'DW_TAG_base_type' "$tmp/dwarf_info.txt"
grep -q 'DW_TAG_pointer_type' "$tmp/dwarf_info.txt"
for vname in a b sum x first second n ratio flag ptr_n acc doubled small ch res extra; do
    if ! grep -q "DW_AT_name.*\"$vname\"" "$tmp/dwarf_info.txt"; then
        echo "FAIL: missing DWARF variable/param entry for '$vname'" >&2
        exit 1
    fi
done

readelf --debug-dump=decodedline "$tmp/app_dbg" > "$tmp/decodedline.txt"
grep -q "debug_demo.glorious" "$tmp/decodedline.txt"
for ln in 3 4 5 8 9 10 11 14 15 16 18 19 20 23 24; do
    if ! awk -v line="$ln" '/debug_demo\.glorious/ && $2 == line { found=1 } END { exit !found }' "$tmp/decodedline.txt"; then
        echo "FAIL: missing .debug_line entry for debug_demo.glorious:$ln" >&2
        cat "$tmp/decodedline.txt" >&2
        exit 1
    fi
done
echo "DWARF_INFO_AND_LINE_OK"

echo "=== [4/6] addr2line verification ==="
if command -v addr2line >/dev/null 2>&1; then
    addr_ln9=$(awk '/debug_demo\.glorious/ && $2 == 9 { print $3; exit }' "$tmp/decodedline.txt")
    addr_ln4=$(awk '/debug_demo\.glorious/ && $2 == 4 { print $3; exit }' "$tmp/decodedline.txt")
    res9=$(addr2line -f -e "$tmp/app_dbg" "$addr_ln9")
    res4=$(addr2line -f -e "$tmp/app_dbg" "$addr_ln4")
    printf '%s\n' "$res9" | grep -q "compute"
    printf '%s\n' "$res9" | grep -q "debug_demo.glorious:9"
    printf '%s\n' "$res4" | grep -q "add_nums"
    printf '%s\n' "$res4" | grep -q "debug_demo.glorious:4"
    echo "ADDR2LINE_OK"
fi

echo "=== [5/6] GDB batch breakpoint, backtrace, info args/locals & live print verification ==="
if command -v gdb >/dev/null 2>&1; then
    gdb --batch \
        -ex "set debuginfod enabled off" \
        -ex "b add_nums" \
        -ex "b debug_demo.glorious:20" \
        -ex "run" \
        -ex "bt 5" \
        -ex "info args" \
        -ex "print a" \
        -ex "print b" \
        -ex "next" \
        -ex "info locals" \
        -ex "print sum" \
        -ex "continue" \
        -ex "bt 5" \
        -ex "info args" \
        -ex "next" \
        -ex "print sum" \
        -ex "up" \
        -ex "info locals" \
        -ex "print first" \
        -ex "continue" \
        -ex "info args" \
        -ex "info locals" \
        -ex "print acc" \
        -ex "print doubled" \
        -ex "print ratio" \
        -ex "print flag" \
        -ex "print *ptr_n" \
        -ex "print small" \
        -ex "print ch" \
        -ex "continue" \
        "$tmp/app_dbg" > "$tmp/gdb.txt" 2>&1
    grep -q "Breakpoint 1, add_nums (a=5, b=10) at debug_demo.glorious:4" "$tmp/gdb.txt"
    grep -q "in compute (x=5) at debug_demo.glorious:9" "$tmp/gdb.txt"
    grep -q "in compute (x=5) at debug_demo.glorious:10" "$tmp/gdb.txt"
    grep -q "in main () at debug_demo.glorious:24" "$tmp/gdb.txt"
    grep -q "^a = 5$" "$tmp/gdb.txt"
    grep -q "^b = 10$" "$tmp/gdb.txt"
    grep -q "^sum = 15$" "$tmp/gdb.txt"
    grep -q "^a = 15$" "$tmp/gdb.txt"
    grep -q "^b = 32$" "$tmp/gdb.txt"
    grep -q '^\$4 = 47$' "$tmp/gdb.txt"
    grep -q "^first = 15$" "$tmp/gdb.txt"
    grep -q '^\$5 = 15$' "$tmp/gdb.txt"
    grep -q "^n = 47$" "$tmp/gdb.txt"
    grep -q "^ratio = 2.5$" "$tmp/gdb.txt"
    grep -q "^flag = true$" "$tmp/gdb.txt"
    grep -q "^acc = 141$" "$tmp/gdb.txt"
    grep -q "^doubled = 94$" "$tmp/gdb.txt"
    grep -q '^\$6 = 141$' "$tmp/gdb.txt"
    grep -q '^\$7 = 94$' "$tmp/gdb.txt"
    grep -q '^\$8 = 2.5$' "$tmp/gdb.txt"
    grep -q '^\$9 = true$' "$tmp/gdb.txt"
    grep -q '^\$10 = 47$' "$tmp/gdb.txt"
    grep -q '^\$11 = 7 ' "$tmp/gdb.txt"
    grep -q '^\$12 = 65 ' "$tmp/gdb.txt"
    echo "GDB_BACKTRACE_AND_LOCALS_OK"
fi

echo "=== [6/6] Optimized (-O2 -g) build verification ==="
GLORIOUS_OPT=2 "$g2" native -g "$src" -o "$tmp/app_dbg_o2"
out_o2=$("$tmp/app_dbg_o2")
[ "$out_o2" = "141" ]
readelf -S "$tmp/app_dbg_o2" | grep -q "\.debug_info"
readelf -S "$tmp/app_dbg_o2" | grep -q "\.debug_line"
llvm-dwarfdump --debug-info "$tmp/app_dbg_o2" | grep -q 'DW_TAG_inlined_subroutine'
echo "OPTIMIZED_DEBUG_OK"

echo "TEST_DEBUG_ALL_OK"
