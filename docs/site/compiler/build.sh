#!/bin/sh
# Build the in-browser self-hosted Glorious compiler (`docs/site/compiler/gloriousc.wasm`),
# bundle the standard library VFS (`docs/site/compiler/library-vfs.json`), and verify
# everything end-to-end in Node.js (`docs/site/compiler/test-node.mjs`).
set -eu

dir=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$dir/../../.." && pwd)
out_wasm="$dir/gloriousc.wasm"
out_vfs="$dir/library-vfs.json"
src="$dir/glorious_web.glorious"
lib="$root/library"

G=${GLORIOUS:-}
if [ -z "$G" ]; then
    if [ -x /home/malek/.local/bin/glorious2-base ]; then
        G=/home/malek/.local/bin/glorious2-base
    elif command -v glorious2-base >/dev/null 2>&1; then
        G=$(command -v glorious2-base)
    elif command -v glorious2 >/dev/null 2>&1; then
        G=$(command -v glorious2)
    else
        echo "build.sh: glorious2-base not found (set GLORIOUS=/path/to/glorious2)" >&2
        exit 1
    fi
fi

WASM_OPT=${WASM_OPT:-}
if [ -z "$WASM_OPT" ]; then
    if [ -x /home/malek/.cargo/bin/wasm-opt ]; then
        WASM_OPT=/home/malek/.cargo/bin/wasm-opt
    elif command -v wasm-opt >/dev/null 2>&1; then
        WASM_OPT=$(command -v wasm-opt)
    fi
fi

NODE=${NODE:-$(command -v node)}

echo "=== [1/3] Generating library-vfs.json from library/**/*.glorious ==="
"$NODE" -e '
const fs = require("fs");
const path = require("path");
const root = process.argv[1];
const libDir = path.join(root, "library");
const outPath = process.argv[2];
const files = {};
function walk(d) {
  for (const ent of fs.readdirSync(d, { withFileTypes: true }).sort((a, b) => a.name.localeCompare(b.name))) {
    const full = path.join(d, ent.name);
    if (ent.isDirectory()) walk(full);
    else if (ent.name.endsWith(".glorious")) {
      const rel = path.relative(root, full).split(path.sep).join("/");
      files[rel] = fs.readFileSync(full, "utf8");
    }
  }
}
walk(libDir);
fs.writeFileSync(outPath, JSON.stringify(files));
const keys = Object.keys(files);
const bytes = fs.statSync(outPath).size;
console.log(`  bundled ${keys.length} .glorious files (${(bytes / 1024).toFixed(1)} KiB) -> ${path.relative(root, outPath)}`);
' "$root" "$out_vfs"

echo "=== [2/3] Compiling glorious_web.glorious -> gloriousc.wasm ==="
tmp_raw="${TMPDIR:-/tmp}/gloriousc-web-raw.$$.wasm"
tmp_opt="${TMPDIR:-/tmp}/gloriousc-web-opt.$$.wasm"
tmp_err="${TMPDIR:-/tmp}/gloriousc-web-err.$$.log"
trap 'rm -f "$tmp_raw" "$tmp_opt" "$tmp_err"' EXIT

# Pick a compiler binary that includes our stage2::wasm fixes (e.g. glo3_par_join).
# If the cached host compiler at /tmp/glorious2-web-host is up to date, reuse it;
# otherwise try $G first and bootstrap a fresh compiler from compiler/glorious2.glorious if needed.
host_cache="${TMPDIR:-/tmp}/glorious2-web-host"
compile_compiler="$G"
if [ -x "$host_cache" ] && [ "$host_cache" -nt "$root/compiler/stage2/wasm/wasm.glorious" ] && [ "$host_cache" -nt "$root/compiler/stage2/wasm/runtime/runtime.glorious" ]; then
    compile_compiler="$host_cache"
fi

compile_web() {
    ulimit -c 0
    nice -n 19 ionice -c 3 "$1" wasm --lib --library "$lib" "$src" -o "$tmp_raw" --stats
}

if ! compile_web "$compile_compiler" 2>"$tmp_err"; then
    if grep -q "glo3_par_join" "$tmp_err" && [ -f "$root/compiler/glorious2.glorious" ]; then
        echo "  host compiler lacks WASM glo3_par_join support; building fresh stage2 compiler from tree..."
        rt_lib="${GLORIOUS_RT:-}"
        if [ -z "$rt_lib" ] || [ ! -f "$rt_lib" ]; then
            if [ -f "$root/compiler/runtime/libglorious_rt.a" ]; then
                rt_lib="$root/compiler/runtime/libglorious_rt.a"
            else
                rt_lib="${TMPDIR:-/tmp}/libglorious_rt_web.a"
                if [ ! -f "$rt_lib" ]; then
                    ulimit -c 0
                    GLORIOUS2="$G" GLORIOUS_LIBRARY="$lib" nice -n 19 ionice -c 3 sh "$root/compiler/runtime/build.sh" "$rt_lib"
                fi
            fi
        fi
        ulimit -c 0
        GLORIOUS_RT="$rt_lib" nice -n 19 ionice -c 3 "$G" native --library "$lib" "$root/compiler/glorious2.glorious" -o "$host_cache" --stats
        compile_compiler="$host_cache"
        compile_web "$compile_compiler"
    else
        cat "$tmp_err" >&2
        exit 1
    fi
fi

raw_size=$(wc -c < "$tmp_raw")
echo "  raw gloriousc.wasm: $raw_size bytes ($(awk "BEGIN{printf \"%.2f MiB\", $raw_size/1048576}"))"

if [ -n "$WASM_OPT" ] && [ -x "$WASM_OPT" ]; then
    echo "  optimizing with wasm-opt -O2..."
    ulimit -c 0
    if nice -n 19 ionice -c 3 "$WASM_OPT" -O2 "$tmp_raw" -o "$tmp_opt"; then
        mv -f "$tmp_opt" "$out_wasm"
        opt_size=$(wc -c < "$out_wasm")
        echo "  optimized gloriousc.wasm: $opt_size bytes ($(awk "BEGIN{printf \"%.2f MiB\", $opt_size/1048576}"))"
    else
        echo "  warning: wasm-opt -O2 failed; keeping unoptimized binary" >&2
        mv -f "$tmp_raw" "$out_wasm"
    fi
else
    echo "  warning: wasm-opt not found; keeping unoptimized binary" >&2
    mv -f "$tmp_raw" "$out_wasm"
fi

if command -v gzip >/dev/null 2>&1; then
    gz_size=$(gzip -c "$out_wasm" | wc -c)
    echo "  gzipped gloriousc.wasm: $gz_size bytes ($(awk "BEGIN{printf \"%.2f MiB\", $gz_size/1048576}"))"
fi

echo "=== [3/3] Running Node.js end-to-end verification (test-node.mjs) ==="
timeout 60s "$NODE" "$dir/test-node.mjs"
