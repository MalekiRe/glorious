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

fn main() {
    run_host({
        let res = compute(5);
        println(res.to_string().as_str())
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
grep -q 'DISubprogram(name: "main"' "$tmp/dbg.ll"
grep -q 'DILocation(line: 9,' "$tmp/dbg.ll"
grep -q 'DILocation(line: 10,' "$tmp/dbg.ll"

"$g2" ir --debug "$src" -o "$tmp/dbg2.bc"
cmp "$tmp/dbg.bc" "$tmp/dbg2.bc"
echo "IR_DEBUG_VERIFY_OK"

echo "=== [2/6] Cache isolation: non-debug build followed by -g build ==="
"$g2" native "$src" -o "$tmp/app_nodbg"
out_nodbg=$("$tmp/app_nodbg")
[ "$out_nodbg" = "47" ]

"$g2" native -g "$src" -o "$tmp/app_dbg"
out_dbg=$("$tmp/app_dbg")
[ "$out_dbg" = "47" ]

"$g2" native --debug "$src" -o "$tmp/app_dbg2"
out_dbg2=$("$tmp/app_dbg2")
[ "$out_dbg2" = "47" ]
echo "NATIVE_CACHE_ISOLATION_OK"

echo "=== [3/6] ELF .debug_info & .debug_line inspection (llvm-dwarfdump + readelf) ==="
llvm-dwarfdump --debug-info "$tmp/app_dbg" > "$tmp/dwarf_info.txt"
grep -q 'DW_AT_producer.*"glorious2"' "$tmp/dwarf_info.txt"
grep -q 'DW_AT_name.*"debug_demo.glorious"' "$tmp/dwarf_info.txt"
grep -q 'DW_AT_name.*"add_nums"' "$tmp/dwarf_info.txt"
grep -q 'DW_AT_name.*"compute"' "$tmp/dwarf_info.txt"
grep -q 'DW_AT_name.*"main"' "$tmp/dwarf_info.txt"

readelf --debug-dump=decodedline "$tmp/app_dbg" > "$tmp/decodedline.txt"
grep -q "debug_demo.glorious" "$tmp/decodedline.txt"
for ln in 3 4 5 8 9 10 11 14 15; do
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

echo "=== [5/6] GDB batch breakpoint & backtrace verification ==="
if command -v gdb >/dev/null 2>&1; then
    gdb --batch \
        -ex "set debuginfod enabled off" \
        -ex "b add_nums" \
        -ex "run" \
        -ex "bt 5" \
        -ex "continue" \
        -ex "bt 5" \
        -ex "continue" \
        "$tmp/app_dbg" > "$tmp/gdb.txt" 2>&1
    grep -q "Breakpoint 1, add_nums () at debug_demo.glorious:4" "$tmp/gdb.txt"
    grep -q "in compute () at debug_demo.glorious:9" "$tmp/gdb.txt"
    grep -q "in compute () at debug_demo.glorious:10" "$tmp/gdb.txt"
    grep -q "in main () at debug_demo.glorious:15" "$tmp/gdb.txt"
    echo "GDB_BACKTRACE_OK"
fi

echo "=== [6/6] Optimized (-O2 -g) build verification ==="
GLORIOUS_OPT=2 "$g2" native -g "$src" -o "$tmp/app_dbg_o2"
out_o2=$("$tmp/app_dbg_o2")
[ "$out_o2" = "47" ]
readelf -S "$tmp/app_dbg_o2" | grep -q "\.debug_info"
readelf -S "$tmp/app_dbg_o2" | grep -q "\.debug_line"
echo "OPTIMIZED_DEBUG_OK"

echo "TEST_DEBUG_ALL_OK"
