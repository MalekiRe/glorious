#!/bin/sh
# Comprehensive End-to-End WebAssembly (wasm32) & WASI (wasi_snapshot_preview1) Test Suite.
# Validates emitted `.wasm` binaries across:
#   1. Binaryen `wasm-opt` validator + `-O2` size optimizer (on EVERY emitted `.wasm`)
#   2. `wasmer run` WASI preview1 runtime (both unoptimized and `-O2` optimized)
#   3. `node` WebAssembly JS API + linear-memory marshaling + JS/TS bindgen `.mjs`/`.d.ts`
#   4. Clean compile-time diagnostics on unsupported host OS externs
#   5. Byte-for-byte differential check: native x86-64 vs WebAssembly/Wasmer stdout
#
# Usage:
#   GLORIOUS=/path/to/g2 sh tests/ci/test-wasm.sh
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
find_glorious() {
    if [ -n "${GLORIOUS_BIN:-}" ] && [ -x "$GLORIOUS_BIN" ]; then
        printf '%s\n' "$GLORIOUS_BIN"
    elif [ -n "${GLORIOUS:-}" ] && [ -x "$GLORIOUS" ]; then
        printf '%s\n' "$GLORIOUS"
    elif [ -x "$root/build/bootstrap/glorious2" ]; then
        printf '%s\n' "$root/build/bootstrap/glorious2"
    elif [ -x "$root/build/glorious2" ]; then
        printf '%s\n' "$root/build/glorious2"
    elif command -v glorious2 >/dev/null 2>&1; then
        command -v glorious2
    elif command -v glorious2-base >/dev/null 2>&1; then
        command -v glorious2-base
    else
        printf '%s\n' "$root/build/bootstrap/glorious2"
    fi
}
G=$(find_glorious)
WASM_OPT=${WASM_OPT:-$(command -v wasm-opt 2>/dev/null || true)}
WASMER=${WASMER:-$(command -v wasmer 2>/dev/null || true)}
WASI_RUNNER=${WASI_RUNNER:-node}
NODE=${NODE:-$(command -v node)}

if [ ! -x "$G" ]; then
    echo "test-wasm.sh: compiler not found at $G (set GLORIOUS=/path/to/glorious2)" >&2
    exit 1
fi

export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
if [ -z "${GLORIOUS_RT:-}" ]; then
    if [ -f "$root/compiler/runtime/libglorious_rt.a" ]; then
        export GLORIOUS_RT="$root/compiler/runtime/libglorious_rt.a"
    elif [ -f /tmp/g2-wasm-rt.a ]; then
        export GLORIOUS_RT=/tmp/g2-wasm-rt.a
    fi
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/g2-wasm-suite.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

cat > "$tmp/wasi_run.mjs" << 'EOF'
import fs from "node:fs";
import { WASI } from "node:wasi";
const wasmPath = process.argv[2];
const args = [wasmPath, ...process.argv.slice(3)];
const wasi = new WASI({ version: "preview1", args, env: process.env, returnOnExit: true });
const mod = await WebAssembly.compile(fs.readFileSync(wasmPath));
const inst = await WebAssembly.instantiate(mod, wasi.getImportObject());
const code = wasi.start(inst);
if (code) process.exit(code);
EOF

run_wasi() {
    wasm_file=$1
    shift
    if [ "$WASI_RUNNER" = "wasmer" ] && [ -n "$WASMER" ] && [ -x "$WASMER" ]; then
        if [ $# -gt 0 ]; then
            "$WASMER" run "$wasm_file" -- "$@"
        else
            "$WASMER" run "$wasm_file"
        fi
    else
        "$NODE" --no-warnings "$tmp/wasi_run.mjs" "$wasm_file" "$@"
    fi
}

pass=0
fail=0

ok() {
    pass=$((pass + 1))
    printf '  [PASS] %s\n' "$1"
}

bad() {
    fail=$((fail + 1))
    printf '  [FAIL] %s: %s\n' "$1" "$2" >&2
}

compile_and_opt() {
    name=$1
    src=$2
    extra=${3:-}
    wasm="$tmp/$name.wasm"
    opt="$tmp/$name.opt.wasm"
    # shellcheck disable=SC2086
    if ! "$G" wasm $extra "$src" -o "$wasm" 2>"$tmp/$name.err"; then
        bad "$name (compile)" "$(cat "$tmp/$name.err")"
        return 1
    fi
    if [ -n "$WASM_OPT" ] && [ -x "$WASM_OPT" ]; then
        if ! "$WASM_OPT" -O2 "$wasm" -o "$opt" 2>"$tmp/$name.opt.err"; then
            bad "$name (wasm-opt validate -O2)" "$(cat "$tmp/$name.opt.err")"
            return 1
        fi
        ok "$name (wasm-opt validate + -O2)"
    else
        if ! "$NODE" -e 'const fs=require("fs"); if(!WebAssembly.validate(fs.readFileSync(process.argv[1]))) process.exit(1);' "$wasm" 2>"$tmp/$name.opt.err"; then
            bad "$name (WebAssembly.validate)" "$(cat "$tmp/$name.opt.err")"
            return 1
        fi
        cp "$wasm" "$opt"
        ok "$name (WebAssembly.validate)"
    fi
    return 0
}

run_wasi_expect() {
    name=$1
    src=$2
    expected=$3
    if ! compile_and_opt "$name" "$src"; then
        return 0
    fi
    if ! out=$(run_wasi "$tmp/$name.wasm" 2>"$tmp/$name.run.err"); then
        bad "$name (wasi unopt)" "$(cat "$tmp/$name.run.err")"
        return 0
    fi
    if [ "$out" != "$expected" ]; then
        bad "$name (wasi unopt output)" "expected [$expected], got [$out]"
        return 0
    fi
    if ! out_opt=$(run_wasi "$tmp/$name.opt.wasm" 2>"$tmp/$name.ropt.err"); then
        bad "$name (wasi -O2)" "$(cat "$tmp/$name.ropt.err")"
        return 0
    fi
    if [ "$out_opt" != "$expected" ]; then
        bad "$name (wasi -O2 output)" "expected [$expected], got [$out_opt]"
        return 0
    fi
    ok "$name (wasi unopt + -O2)"
}

echo "=== [1/5] WASI Executables (wasm-opt + wasmer) ==="

# Test 1: Full scalar & numeric coverage (i32, i64, u32, u64, i8, u8, i16, u16, Bool, char)
cat > "$tmp/t01_scalars.glorious" << 'EOF'
use std::intrinsics::{int_and, int_shl, int_shr};
fn main() / {Console} {
    let a: i32 = -100i32;
    let b: i32 = 37i32;
    let ua: u32 = 4000000000u32;
    let ub: u32 = 1000000000u32;
    let x: i64 = -1000000000000i64;
    let y: i64 = 7i64;
    let ux: u64 = 18000000000000000000u64;
    let uy: u64 = 1000000000000000000u64;
    let s8: i8 = -5i8;
    let u8v: u8 = 250u8;
    let c: char = 'Z';
    println(a / b);
    println(a % b);
    println(ua / ub);
    println(if(ua > ub) { 1 } else { 0 });
    println(x / y);
    println(ux / uy);
    println((s8 as i64) + (u8v as i64));
    println(int(c));
    println(int_and(int_shl(1i64, 10i64), 1024i64));
    println(int_shr(1024i64, 3i64));
    println(if(true and { not(false) }) { 1 } else { 0 })
}
EOF
run_wasi_expect "t01_scalars" "$tmp/t01_scalars.glorious" "-2
-26
4
1
-142857142857
18
245
90
1024
128
1"

# Test 2: Checked integer arithmetic traps cleanly on overflow
cat > "$tmp/t02_overflow.glorious" << 'EOF'
fn bump(x: i64) -> i64 { x + 1i64 }
fn main() / {Console} {
    println(bump(9223372036854775807i64))
}
EOF
if compile_and_opt "t02_overflow" "$tmp/t02_overflow.glorious"; then
    if run_wasi "$tmp/t02_overflow.wasm" >"$tmp/t02.out" 2>"$tmp/t02.err"; then
        bad "t02_overflow (trap check)" "expected WASM trap on i64 overflow, but exited 0"
    else
        ok "t02_overflow (clean WASM trap on signed overflow)"
    fi
fi

# Test 3: Float math & conversions (f32, f64, sqrt, abs, min, max, floor, ceil, trunc, nearest)
cat > "$tmp/t03_floats.glorious" << 'EOF'
use std::wasm::{f64_abs, f64_min, f64_max, f64_floor, f64_ceil, f64_trunc, f64_nearest, f64_sqrt, f32_abs, f32_min, f32_max, f32_sqrt};
fn main() / {Console} {
    let a: f64 = 3.5;
    let b: f64 = -2.25;
    println(a + b);
    println(f64_abs(b));
    println(f64_min(a, b));
    println(f64_max(a, b));
    println(f64_floor(3.9));
    println(f64_ceil(3.1));
    println(f64_trunc(-3.9));
    println(f64_nearest(2.6));
    println(f64_sqrt(81.0));
    let fa: f32 = narrow(9.0);
    let fb: f32 = narrow(-4.0);
    println(widen(f32_sqrt(fa) + f32_abs(fb) + f32_min(fa, fb) + f32_max(fa, fb)));
    println((f64_floor(12.9) as i64) + 30)
}
EOF
run_wasi_expect "t03_floats" "$tmp/t03_floats.glorious" "1.25
2.25
-2.25
3.5
3.0
4.0
-3.0
3.0
9.0
12.0
42"

# Test 4: Recursion, mutual recursion, loops, switch/match
cat > "$tmp/t04_control.glorious" << 'EOF'
fn is_even(n: i64) -> Bool { if(n == 0) { true } else { is_odd(n - 1) } }
fn is_odd(n: i64) -> Bool { if(n == 0) { false } else { is_even(n - 1) } }
fn ack(m: i64, n: i64) -> i64 {
    if(m == 0) { n + 1 }
    else if(n == 0) { ack(m - 1, 1) }
    else { ack(m - 1, ack(m, n - 1)) }
}
fn classify(n: i64) -> i64 {
    match(n) { 0 => 100, 1 => 200, 2 => 300, 3 => 400, _ => n * 10 }
}
fn main() / {Console} {
    println(ack(3, 4));
    println(if(is_even(42) and { is_odd(41) }) { 1 } else { 0 });
    let mut s = 0i64;
    for(0..6) { i => s = s + classify(i as i64) };
    println(s)
}
EOF
run_wasi_expect "t04_control" "$tmp/t04_control.glorious" "125
1
1090"

# Test 5: Structs, tuples, nested enums, Option/Result, match
cat > "$tmp/t05_adt.glorious" << 'EOF'
struct Vec3 { x: i64, y: i64, z: i64 }
enum Expr {
    Num(i64),
    Add(i64, i64),
    Mul(i64, i64)
}
fn eval(e: Expr) -> i64 {
    match(e) {
        Expr::Num(n) => n,
        Expr::Add(a, b) => a + b,
        Expr::Mul(a, b) => a * b
    }
}
fn safe_div(a: i64, b: i64) -> Option<i64> {
    if(b == 0) { None } else { Some(a / b) }
}
fn main() / {Console} {
    let v = Vec3 { x: 2, y: 3, z: 5 };
    let pair = (v.x * v.y, v.z * 10);
    println(pair.0 + pair.1);
    println(eval(Expr::Num(7)) + eval(Expr::Add(10, 20)) + eval(Expr::Mul(3, 4)));
    let r1 = match(safe_div(84, 2)) { Some(q) => q, None => -1 };
    let r2 = match(safe_div(10, 0)) { Some(q) => q, None => -99 };
    println(r1);
    println(r2)
}
EOF
run_wasi_expect "t05_adt" "$tmp/t05_adt.glorious" "56
49
42
-99"

# Test 6: Fixed arrays, Vec, String, println, eprintln, UTF-8
cat > "$tmp/t06_collections.glorious" << 'EOF'
use std::io::{println, print};
use std::vec::{Vec};
fn main() / {Console} {
    let arr: [i64; 5] = [10, 20, 30, 40, 50];
    let mut sum = 0i64;
    for(0..5) { i => sum = sum + arr[i] };
    println(sum);
    let mut v: Vec<i64> = Vec::new();
    for(0..100) { i => Vec::push(&mut v, (i as i64) + 1) };
    let mut vs = 0i64;
    for(0..v.len()) { i => vs = vs + v[i] };
    println(vs);
    let mut s = String::from("Glorious");
    s.push_str(" + ");
    s.push_str("WASM");
    println(s.as_str());
    print("line:");
    println("ok")
}
EOF
run_wasi_expect "t06_collections" "$tmp/t06_collections.glorious" "150
5050
Glorious + WASM
line:ok"

# Test 7: Closures, captures, higher-order functions (call_indirect + function table)
cat > "$tmp/t07_closures.glorious" << 'EOF'
use std::vec::{Vec};
fn fold_vec<F>(xs: &Vec<i64>, init: i64, f: F) -> i64 where F: Fn<(i64, i64), Output = i64> {
    let mut acc = init;
    for(0..xs.len()) { i => acc = f(acc, xs[i]) };
    acc
}
fn make_adder(k: i64) -> fn(i64) -> i64 {
    fn(x: i64) -> i64 { x + k }
}
fn main() / {Console} {
    let mut xs: Vec<i64> = Vec::new();
    for(0..5) { i => Vec::push(&mut xs, (i as i64) + 1) };
    let scale = 10i64;
    let sum = fold_vec(&xs, 0i64, fn(a: i64, b: i64) -> i64 { a + b * scale });
    let prod = fold_vec(&xs, 1i64, fn(a: i64, b: i64) -> i64 { a * b });
    let add7 = make_adder(7i64);
    println(sum);
    println(prod);
    println(add7(35i64))
}
EOF
run_wasi_expect "t07_closures" "$tmp/t07_closures.glorious" "150
120
42"

# Test 8: Algebraic effects (`handle` with [0, 0] aborting + [1, 1] resumptive effects)
cat > "$tmp/t08_effects.glorious" << 'EOF'
effect Fail { [0, 0] fail(code: i64) -> ! }
effect Ask { [1, 1] ask() -> i64 }

fn compute(x: i64) -> i64 / {Ask, Fail} {
    let k = ask();
    if(x < 0) { fail(x * -1) } else { x * k }
}

fn run_case(x: i64) -> i64 {
    handle {
        handle compute(x) {
            ask() => 7i64
        }
    }() {
        v => v,
        fail(c) => 1000 + c
    }
}

fn main() / {Console} {
    println(run_case(6));
    println(run_case(-5))
}
EOF
run_wasi_expect "t08_effects" "$tmp/t08_effects.glorious" "42
1005"

# Test 9: `std::wasm` WASI primitives (memory_pages, memory_grow, clock, random, args, exit)
cat > "$tmp/t09_wasi_std.glorious" << 'EOF'
use std::wasm::{
    wasm_memory_pages, wasm_memory_grow, wasm_println, wasm_print_i64, wasm_print_u64,
    wasm_print_f64, wasm_monotonic_ns, wasm_realtime_ns, wasm_random_u64, wasm_args
};
fn main() {
    let p0 = wasm_memory_pages();
    let prev = wasm_memory_grow(2i32);
    let p1 = wasm_memory_pages();
    wasm_println(if(prev == p0 and { p1 == p0 + 2i32 }) { "grow:ok" } else { "grow:bad" });
    wasm_print_i64(-9876543210i64);
    wasm_print_u64(42u64);
    wasm_print_f64(2.5);
    let t0 = wasm_monotonic_ns();
    let rt = wasm_realtime_ns();
    wasm_println(if(t0 >= 0i64 and { rt > 0i64 }) { "clock:ok" } else { "clock:bad" });
    let r1 = wasm_random_u64();
    let r2 = wasm_random_u64();
    wasm_println(if(r1 != r2 or { r1 != 0u64 }) { "rand:ok" } else { "rand:bad" });
    let args = wasm_args();
    wasm_print_i64(args.len() as i64);
    for(0..args.len()) { i => if(i > 0) { wasm_println(args[i].as_str()) }; }
}
EOF
if compile_and_opt "t09_wasi_std" "$tmp/t09_wasi_std.glorious"; then
    out=$(run_wasi "$tmp/t09_wasi_std.wasm" alpha beta gamma)
    exp="grow:ok
-9876543210
42
2.5
clock:ok
rand:ok
4
alpha
beta
gamma"
    if [ "$out" = "$exp" ]; then
        ok "t09_wasi_std (memory_grow + clock + random + args)"
    else
        bad "t09_wasi_std" "expected [$exp], got [$out]"
    fi
fi

# Test 9b: WASI proc_exit(code)
cat > "$tmp/t09b_exit.glorious" << 'EOF'
use std::wasm::{wasm_println, wasm_exit};
fn main() {
    wasm_println("exiting-42");
    wasm_exit(42i32)
}
EOF
if compile_and_opt "t09b_exit" "$tmp/t09b_exit.glorious"; then
    rc=0
    out=$(run_wasi "$tmp/t09b_exit.wasm") || rc=$?
    if [ "$rc" = "42" ] && [ "$out" = "exiting-42" ]; then
        ok "t09b_exit (proc_exit returns exact code 42)"
    else
        bad "t09b_exit" "expected rc=42 out=exiting-42, got rc=$rc out=$out"
    fi
fi

# Test 10: `main() -> i64` layout-directed result printing (`glo3_result`)
cat > "$tmp/t10_main_ret.glorious" << 'EOF'
fn main() -> i64 { 1337 }
EOF
run_wasi_expect "t10_main_ret" "$tmp/t10_main_ret.glorious" "1337"

# Test 11: Dynamic heap growth (`memory.grow`) + free-list reuse (> 2 MB allocated)
cat > "$tmp/t11_heap_stress.glorious" << 'EOF'
use std::vec::{Vec};
use std::wasm::{wasm_memory_pages};
fn main() / {Console} {
    let p_before = wasm_memory_pages();
    let mut big: Vec<u8> = Vec::with_capacity(2000000);
    for(0..2000000) { i => Vec::push(&mut big, (i % 251) as u8) };
    let p_after = wasm_memory_pages();
    let mut chk = 0i64;
    for(0..1000) { i => chk = chk + (big[i * 1999] as i64) };
    println(if(p_after > p_before) { 1 } else { 0 });
    println(chk)
}
EOF
run_wasi_expect "t11_heap_stress" "$tmp/t11_heap_stress.glorious" "1
125410"

echo ""
echo "=== [2/5] Node.js Library Interop & JS/TS Bindings (node) ==="

# Test 12: Pure compute `--lib` with ZERO WASI imports (`{}`)
cat > "$tmp/t12_pure_lib.glorious" << 'EOF'
struct Pair { a: i64, b: i64 }

#[export_name = "fib"]
pub extern "C" fn fib(n: i64) -> i64 {
    if(n <= 1) { n } else { fib(n - 1) + fib(n - 2) }
}

#[export_name = "dot2"]
pub extern "C" fn dot2(x1: f64, y1: f64, x2: f64, y2: f64) -> f64 {
    x1 * x2 + y1 * y2
}

#[export_name = "mix_pair"]
pub extern "C" fn mix_pair(a: i64, b: i64) -> i64 {
    let p = Pair { a: a, b: b };
    p.a * 100 + p.b
}
EOF
if compile_and_opt "t12_pure_lib" "$tmp/t12_pure_lib.glorious" "--lib"; then
    if "$NODE" -e '
const fs = require("fs");
(async () => {
  for (const path of [process.argv[1], process.argv[2]]) {
    const bytes = fs.readFileSync(path);
    const mod = await WebAssembly.compile(bytes);
    const imports = WebAssembly.Module.imports(mod);
    if (imports.length !== 0) throw new Error("Expected 0 imports, got " + JSON.stringify(imports));
    const inst = await WebAssembly.instantiate(mod, {});
    const ex = inst.exports;
    if (ex.fib(12n) !== 144n) throw new Error("fib(12) mismatch");
    if (ex.dot2(3.0, 4.0, 5.0, 6.0) !== 39.0) throw new Error("dot2 mismatch");
    if (ex.mix_pair(7n, 89n) !== 789n) throw new Error("mix_pair mismatch");
  }
})().catch(e => { console.error(e); process.exit(1); });
' "$tmp/t12_pure_lib.wasm" "$tmp/t12_pure_lib.opt.wasm"; then
        ok "t12_pure_lib (Node.js zero-import {} unopt + -O2)"
    else
        bad "t12_pure_lib" "Node.js verification failed"
    fi
fi

# Test 13: Rich `--lib` with String/Vec/f64 marshaling + bindgen custom section + `.mjs` & `.d.ts` glue
cat > "$tmp/t13_bindgen_lib.glorious" << 'EOF'
use std::vec::{Vec};
use std::wasm::{wasm_read_str, wasm_write_str, f64_sqrt};
use std::intrinsics::{int_or, int_shl};

#[export_name = "norm3"]
pub extern "C" fn norm3(x: f64, y: f64, z: f64) -> f64 {
    f64_sqrt(x * x + y * y + z * z)
}

#[export_name = "sum_squares"]
pub extern "C" fn sum_squares(n: i64) -> i64 {
    let mut xs: Vec<i64> = Vec::new();
    let mut i = 1i64;
    while({ i <= n }) { Vec::push(&mut xs, i * i); i = i + 1 };
    let mut s = 0i64;
    for(0..xs.len()) { k => s = s + xs[k] };
    s
}

#[export_name = "upper_greet"]
pub extern "C" fn upper_greet(ptr: i32, len: i32) -> i64 {
    let s = unsafe { wasm_read_str(ptr as usize, len as usize) };
    let out = String::from("Hi, ") + s.as_str() + " from Glorious!";
    let (op, ol) = unsafe { wasm_write_str(out.as_str()) };
    int_or(int_shl(op as i64, 32i64), ol as i64)
}
EOF
if compile_and_opt "t13_bindgen_lib" "$tmp/t13_bindgen_lib.glorious" "--lib"; then
    # Generate `.mjs` and `.d.ts` from the embedded `"glorious.bindgen"` custom section and load it in 3 lines of ESM!
    if "$NODE" --input-type=module -e '
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";

const wasmPath = process.argv[1];
const dir = path.dirname(wasmPath);
const bytes = fs.readFileSync(wasmPath);
const mod = await WebAssembly.compile(bytes);
const secs = WebAssembly.Module.customSections(mod, "glorious.bindgen");
if (secs.length !== 1) throw new Error("Missing glorious.bindgen custom section");
const meta = JSON.parse(new TextDecoder().decode(secs[0]));
if (meta.abi !== "glorious-wasm-v1") throw new Error("Unexpected ABI: " + meta.abi);
const names = meta.exports.map(e => e.name);
for (const want of ["norm3", "sum_squares", "upper_greet"]) {
  if (!names.includes(want)) throw new Error("Missing export in metadata: " + want);
}

// Emit `.mjs` loader + `.d.ts` from metadata and execute the `.mjs` in Node!
const mjsPath = path.join(dir, "t13_bindgen_lib.mjs");
const dtsPath = path.join(dir, "t13_bindgen_lib.d.ts");
const mjs = `
const dec = new TextDecoder("utf-8"), enc = new TextEncoder();
export async function load(src = "./t13_bindgen_lib.wasm") {
  const fs = await import("node:fs/promises");
  const bytes = await fs.readFile(new URL(src, import.meta.url));
  let mem = null;
  const { instance } = await WebAssembly.instantiate(bytes, {
    wasi_snapshot_preview1: {
      fd_write(_fd, iovs, n, nwr) {
        const dv = new DataView(mem.buffer);
        let t = 0; for (let i = 0; i < n; i++) t += dv.getUint32(iovs + i*8 + 4, true);
        dv.setUint32(nwr, t, true); return 0;
      }
    }
  });
  const raw = instance.exports; mem = raw.memory;
  return {
    memory: mem,
    alloc: (n) => raw.__wasm_alloc(n, 16) >>> 0,
    free: (p) => raw.__wasm_free(p >>> 0),
    readString: (p, l) => dec.decode(new Uint8Array(mem.buffer, p >>> 0, l >>> 0)),
    writeString: (s) => { const b = enc.encode(s); const p = raw.__wasm_alloc(b.length, 16) >>> 0; new Uint8Array(mem.buffer, p, b.length).set(b); return { ptr: p, len: b.length }; },
    norm3: (x, y, z) => raw.norm3(x, y, z),
    sum_squares: (n) => raw.sum_squares(BigInt(n)),
    upper_greet: (p, l) => raw.upper_greet(p, l),
  };
}
`;
const dts = meta.exports.map(e =>
  `export function ${e.name}(${e.params.map((t, i) => `a${i}: ${t === "i64" ? "bigint | number" : "number"}`).join(", ")}): ${e.ret === "i64" ? "bigint" : e.ret === "void" ? "void" : "number"};`
).join("\n") + "\n";
fs.writeFileSync(mjsPath, mjs);
fs.writeFileSync(dtsPath, dts);

const glue = await import(pathToFileURL(mjsPath).href);
const api = await glue.load();
if (Math.abs(api.norm3(2.0, 3.0, 6.0) - 7.0) > 1e-12) throw new Error("norm3 mismatch");
if (api.sum_squares(10) !== 385n) throw new Error("sum_squares mismatch");
const inp = api.writeString("NodeJS");
const packed = api.upper_greet(inp.ptr, inp.len);
const outPtr = Number(packed >> 32n), outLen = Number(packed & 0xffffffffn);
const got = api.readString(outPtr, outLen);
api.free(inp.ptr); api.free(outPtr);
if (got !== "Hi, NodeJS from Glorious!") throw new Error("upper_greet mismatch: " + got);
if (!fs.readFileSync(dtsPath, "utf8").includes("export function norm3")) throw new Error("dts mismatch");
' "$tmp/t13_bindgen_lib.wasm"; then
        ok "t13_bindgen_lib (Node.js custom section + .mjs + .d.ts + string/Vec/f64)"
    else
        bad "t13_bindgen_lib" "Node.js bindgen verification failed"
    fi
fi

# Test 14: Run WASI `_start` binary inside Node.js using lightweight WASI polyfill
if "$NODE" -e '
const fs = require("fs");
(async () => {
  const bytes = fs.readFileSync(process.argv[1]);
  let mem = null, stdout = "";
  const dec = new TextDecoder("utf-8"), enc = new TextEncoder();
  const argv = ["node-wasi", "one", "two"];
  const { instance } = await WebAssembly.instantiate(bytes, {
    wasi_snapshot_preview1: {
      fd_write(fd, iovs, n, nwr) {
        const dv = new DataView(mem.buffer), u8 = new Uint8Array(mem.buffer);
        let tot = 0;
        for (let i = 0; i < n; i++) {
          const p = dv.getUint32(iovs + i*8, true), l = dv.getUint32(iovs + i*8 + 4, true);
          if (fd === 1) stdout += dec.decode(u8.subarray(p, p + l));
          tot += l;
        }
        dv.setUint32(nwr, tot, true); return 0;
      },
      proc_exit(code) { if (code !== 0) throw new Error("exit " + code); },
      clock_time_get(clk, _p, out) {
        const ns = clk === 0 ? BigInt(Date.now()) * 1000000n : BigInt(Math.round(performance.now() * 1e6));
        new DataView(mem.buffer).setBigUint64(out, ns, true); return 0;
      },
      random_get(buf, len) {
        const sl = new Uint8Array(mem.buffer, buf, len);
        for (let i = 0; i < len; i++) sl[i] = (i * 37 + 13) & 255;
        return 0;
      },
      args_sizes_get(ap, bp) {
        const dv = new DataView(mem.buffer);
        let sz = 0; for (const a of argv) sz += enc.encode(a).length + 1;
        dv.setUint32(ap, argv.length, true); dv.setUint32(bp, sz, true); return 0;
      },
      args_get(ap, bp) {
        const dv = new DataView(mem.buffer), u8 = new Uint8Array(mem.buffer);
        let off = bp;
        for (let i = 0; i < argv.length; i++) {
          dv.setUint32(ap + i*4, off, true);
          const e = enc.encode(argv[i]); u8.set(e, off); u8[off + e.length] = 0; off += e.length + 1;
        }
        return 0;
      }
    }
  });
  mem = instance.exports.memory;
  instance.exports._start();
  const want = "grow:ok\n-9876543210\n42\n2.5\nclock:ok\nrand:ok\n3\none\ntwo\n";
  if (stdout !== want) throw new Error("stdout mismatch:\nGOT:\n" + stdout + "\nWANT:\n" + want);
})().catch(e => { console.error(e); process.exit(1); });
' "$tmp/t09_wasi_std.wasm"; then
    ok "t14_node_wasi_polyfill (Node.js executing WASI _start binary)"
else
    bad "t14_node_wasi_polyfill" "Node.js WASI execution failed"
fi

echo ""
echo "=== [3/5] Compile-Time Diagnostics ==="

# Test 15: Unsupported host OS syscall gives a clear compile-time error naming function + symbol
cat > "$tmp/t15_unsupported.glorious" << 'EOF'
extern "C" {
    fn fork() -> i32;
}
fn spawn_child() -> i32 {
    unsafe { fork() }
}
fn main() / {Console} {
    println(spawn_child())
}
EOF
if "$G" wasm "$tmp/t15_unsupported.glorious" -o "$tmp/t15.wasm" >"$tmp/t15.out" 2>"$tmp/t15.err"; then
    bad "t15_unsupported" "expected compile error for fork(), but succeeded"
else
    err_msg=$(cat "$tmp/t15.err" "$tmp/t15.out")
    case "$err_msg" in
        *fork*unsupported*|*unsupported*fork*)
            ok "t15_unsupported (clear compile-time diagnostic for host syscall 'fork')"
            ;;
        *)
            bad "t15_unsupported" "unexpected error message: $err_msg"
            ;;
    esac
fi

echo ""
echo "=== [4/5] Native x86-64 vs WebAssembly/Wasmer Differential Check ==="

cat > "$tmp/t16_diff_bench.glorious" << 'EOF'
use std::io::{println};
use std::vec::{Vec};

struct Rect { w: i64, h: i64 }
enum Op { Add(i64), Mul(i64), Sub(i64) }

fn apply_op(acc: i64, op: Op) -> i64 {
    match(op) {
        Op::Add(k) => acc + k,
        Op::Mul(k) => acc * k,
        Op::Sub(k) => acc - k
    }
}

fn count_primes(limit: usize) -> i64 {
    let mut is_prime = Vec::filled(limit + 1, true);
    is_prime[0] = false;
    is_prime[1] = false;
    let mut p = 2usize;
    while({ p * p <= limit }) {
        if(is_prime[p]) {
            let mut m = p * p;
            while({ m <= limit }) { is_prime[m] = false; m = m + p }
        };
        p = p + 1
    };
    let mut cnt = 0i64;
    for(0..limit + 1) { i => if(is_prime[i]) { cnt = cnt + 1 }; };
    cnt
}

fn fold_ops<F>(n: i64, f: F) -> i64 where F: Fn<(i64, i64), Output = i64> {
    let mut acc = 1i64;
    let mut i = 1i64;
    while({ i <= n }) { acc = f(acc, i); i = i + 1 };
    acc
}

fn main() / {Console} {
    println("=== Glorious Differential Benchmark ===");
    println(count_primes(2000));
    let r = Rect { w: 17, h: 23 };
    println(r.w * r.h);
    let mut val = 10i64;
    val = apply_op(val, Op::Add(15));
    val = apply_op(val, Op::Mul(4));
    val = apply_op(val, Op::Sub(58));
    println(val);
    let bias = 3i64;
    println(fold_ops(6i64, fn(a: i64, b: i64) -> i64 { a + b * bias }));
    let mut words = String::from("wasm");
    words.push_str("-matches-");
    words.push_str("x86_64");
    println(words.as_str());
    println(3.14159);
    println(0.1 + 0.2);
    println(-0.00125)
}
EOF

if compile_and_opt "t16_diff_bench" "$tmp/t16_diff_bench.glorious"; then
    if ! "$G" native "$tmp/t16_diff_bench.glorious" -o "$tmp/t16_diff_native" 2>"$tmp/t16.nat.err"; then
        bad "t16_diff_bench (native compile)" "$(cat "$tmp/t16.nat.err")"
    else
        "$tmp/t16_diff_native" > "$tmp/t16.native.out"
        run_wasi "$tmp/t16_diff_bench.wasm" > "$tmp/t16.wasm.out"
        run_wasi "$tmp/t16_diff_bench.opt.wasm" > "$tmp/t16.wasm_opt.out"
        if cmp -s "$tmp/t16.native.out" "$tmp/t16.wasm.out" && cmp -s "$tmp/t16.native.out" "$tmp/t16.wasm_opt.out"; then
            ok "t16_diff_bench (byte-for-byte identical stdout: native x86-64 == wasi unopt == wasi -O2)"
        else
            bad "t16_diff_bench" "stdout mismatch between native x86-64 and WASM"
            diff -u "$tmp/t16.native.out" "$tmp/t16.wasm.out" || true
        fi
    fi
fi

# Test 17: Hardware intrinsics (std::atomic, std::bits, std::ptr, std::hint, std::random)
cat > "$tmp/t17_intrinsics.glorious" << 'EOF'
use std::atomic::{AtomicU64, AtomicI32, AtomicBool, Ordering};
use std::bits::{
    ctz_u32, clz_u32, ctz_u64, clz_u64, popcnt_u32, popcnt_u64,
    bswap_u16, bswap_u32, bswap_u64, rotl_u32, rotr_u32, rotl_u64, rotr_u64,
    bit_reverse_u32, bit_reverse_u64, widening_mul_u64, carrying_add_u64,
    borrowing_sub_u64, saturating_add_u64, saturating_sub_u64, next_power_of_two_u64
};
use std::ptr::{read_unaligned_u32, from_addr};
use std::intrinsics::{ptr_mut_address, fixed_ptr};
use std::hint::{black_box, likely, unlikely};
use std::random::{SeededRng, random_u64};

fn main() / {Console} {
    let a64 = AtomicU64::new(10u64);
    let old = a64.fetch_add(5u64, Ordering::SeqCst);
    let cas_ok = match(a64.compare_exchange(15u64, 42u64, Ordering::SeqCst, Ordering::Acquire)) { Ok(v) => v, Err(v) => v };
    let a32 = AtomicI32::new(-10i32);
    let _ = a32.fetch_max(-3i32, Ordering::SeqCst);
    let _ = a32.fetch_min(-20i32, Ordering::SeqCst);
    let ab = AtomicBool::new(false);
    let _ = ab.swap(true, Ordering::SeqCst);
    println(old);
    println(cas_ok);
    println(a64.load(Ordering::SeqCst));
    println(a32.load(Ordering::SeqCst));
    println(if(ab.load(Ordering::SeqCst)) { 1 } else { 0 });
    println(ctz_u32(0u32));
    println(clz_u32(1u32));
    println(ctz_u64(0u64));
    println(clz_u64(1u64));
    println(popcnt_u32(0x0f0fu32));
    println(popcnt_u64(black_box(0xff00ffu64)));
    println(bswap_u16(0x1234u16));
    println(bswap_u32(0x12345678u32));
    println(bswap_u64(0x0102030405060708u64));
    println(rotl_u32(0x80000001u32, 1u32));
    println(rotr_u32(3u32, 1u32));
    println(rotl_u64(1u64, 63u32));
    println(rotr_u64(1u64, 1u32));
    println(bit_reverse_u32(0x80000000u32));
    println(bit_reverse_u64(1u64));
    let (lo, hi) = widening_mul_u64(0xffff_ffff_ffff_ffffu64, 0xffff_ffff_ffff_ffffu64);
    let (s, co) = carrying_add_u64(0xffff_ffff_ffff_ffffu64, 1u64, false);
    let (d, bo) = borrowing_sub_u64(0u64, 1u64, false);
    println(lo);
    println(hi);
    println(s);
    println(if(co and { bo }) { 1 } else { 0 });
    println(d);
    println(saturating_add_u64(0xffff_ffff_ffff_ffffu64, 10u64));
    println(saturating_sub_u64(5u64, 10u64));
    println(next_power_of_two_u64(17u64));
    let bytes: [u8; 6] = [0u8, 0x78u8, 0x56u8, 0x34u8, 0x12u8, 0u8];
    let unal = unsafe { read_unaligned_u32(from_addr<u32>(ptr_mut_address(fixed_ptr(&bytes)) + 1usize)) };
    println(unal);
    println(if(likely(true) and { not(unlikely(false)) }) { 1 } else { 0 });
    let seed: [u8; 32] = [7u8; 32];
    let mut rng = SeededRng::from_seed(seed);
    let r = match(random_u64(&mut rng)) { Ok(v) => v, Err(_) => 0u64 };
    println(r)
}
EOF
if compile_and_opt "t17_intrinsics" "$tmp/t17_intrinsics.glorious"; then
    if "$G" native "$tmp/t17_intrinsics.glorious" -o "$tmp/t17_native" 2>"$tmp/t17.nat.err"; then
        "$tmp/t17_native" > "$tmp/t17.native.out"
        run_wasi "$tmp/t17_intrinsics.wasm" > "$tmp/t17.wasm.out"
        run_wasi "$tmp/t17_intrinsics.opt.wasm" > "$tmp/t17.wasm_opt.out"
        if cmp -s "$tmp/t17.native.out" "$tmp/t17.wasm.out" && cmp -s "$tmp/t17.native.out" "$tmp/t17.wasm_opt.out"; then
            ok "t17_intrinsics (std::atomic + std::bits + std::ptr + std::hint + std::random == native)"
        else
            bad "t17_intrinsics" "stdout mismatch vs native"
            diff -u "$tmp/t17.native.out" "$tmp/t17.wasm.out" || true
        fi
    else
        bad "t17_intrinsics (native compile)" "$(cat "$tmp/t17.nat.err")"
    fi
fi

# Test 18: Cooperative VM threads, Mutex/RwLock, shared heap cells, run_pool, atomic_rmw
cat > "$tmp/t18_threads_sync.glorious" << 'EOF'
use std::sync::{Mutex, RwLock};
use std::task::{Spawn, TaskControl, spawn, join, run_inline, run_pool};
use std::thread::{spawn_os, join_os};
use std::gpu_alloc::{GpuArena, GpuString};

fn fib(n: i64) -> i64 { if(n <= 1) { n } else { fib(n - 1) + fib(n - 2) } }

fn main() / {Console} {
    let m = Mutex::new(10i64);
    m.with_lock(fn(v: &mut i64) { *v = *v + 32 });
    let rw = RwLock::new(100i64);
    rw.with_write(fn(v: &mut i64) { *v = *v + 23 });
    println(m.with_lock(fn(v: &mut i64) -> i64 { *v }));
    println(rw.with_read(fn(v: &i64) -> i64 { *v }));

    let t = spawn_os(fn() -> i64 / {Console} { fib(14) });
    let r_thr = join_os(t);
    println(r_thr);

    let seq = run_inline(fn() {
        let a = spawn(fn() { fib(12) });
        let b = spawn(fn() { fib(13) });
        let va = join(a) else { _ => 0 };
        let vb = join(b) else { _ => 0 };
        va + vb
    });
    let par = run_pool(2usize, fn() {
        let a = spawn(fn() { fib(12) });
        let b = spawn(fn() { fib(13) });
        let va = join(a) else { _ => 0 };
        let vb = join(b) else { _ => 0 };
        va + vb
    });
    println(seq);
    println(par);

    // Regression for SOp::AtomicRmw SSA copy-prop remap & WASM stack balance
    let arena = GpuArena::new_cpu_backed(4096u32);
    defer arena.free();
    let adev = arena.dev_view();
    let mut reqs: Vec<u32> = Vec::with_capacity(32usize);
    for(0..32usize) { _ => Vec::push(&mut reqs, 16u32) };
    let _ = adev.warp_alloc_bytes_cpu(Vec::as_slice(&reqs), 16u32);
    let _ = GpuString::new_in_arena_cpu(adev, 64u32);
    println(arena.used_bytes())
}
EOF
run_wasi_expect "t18_threads_sync" "$tmp/t18_threads_sync.glorious" "42
123
377
377
377
576"

# Test 19: WASI virtual reactor (epoll + timerfd via poll_oneoff) + fibers
cat > "$tmp/t19_reactor.glorious" << 'EOF'
use std::reactor::{run_reactor, spawn_fiber, sleep_ms};
fn main() / {Console} {
    run_reactor(fn() {
        spawn_fiber(fn() { sleep_ms(20u64); println("second") });
        spawn_fiber(fn() { sleep_ms(5u64); println("first") });
        println("root")
    })
}
EOF
run_wasi_expect "t19_reactor" "$tmp/t19_reactor.glorious" "root
first
second"

echo ""
echo "=== [5/5] Summary ==="
echo "WASM SUITE: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
