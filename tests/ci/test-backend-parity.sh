#!/bin/sh
# Targeted Multi-Backend Parity Regression Suite (CPU-only, SKIP_GPU=1).
# Verifies:
#   1. `tests/bench/binary_trees.glorious` (by-reference match on recursive boxed enum
#      with two recursive fields) produces identical output across LLVM, C99, C99+ASan,
#      direct x86-64 ELF (`glorious2 x86`), x86-64 native, and WebAssembly/Node WASI.
#   2. Synthetic by-reference enum match (both boxed recursive and unboxed multi-field)
#      across LLVM, C99 (+ASan), x86-64 ELF, and WASM.
#   3. `packages/examples/running_total.glorious` with CLI args `5 10 -3` (and empty args)
#      across LLVM, C99 (+ASan), x86-64 ELF, and WASM (unopt + wasm-opt -O2).
#   4. 20+ WebAssembly programs in Node WASI (all 10 `packages/examples/`, all 9
#      `tests/formal/`, `tests/bench/fft.glorious` testing pure-WASM sin/cos, and
#      portable book examples) matching native LLVM stdout byte-for-byte.
#   5. Standalone zero-runtime lean SSA regression (`tests/x86/x86_suite.glorious`) on C99 and x86-64.
#
# Usage:
#   GLORIOUS=/path/to/glorious2 sh tests/ci/test-backend-parity.sh
set -eu

export SKIP_GPU=1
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
NODE=${NODE:-$(command -v node)}
WASM_OPT=${WASM_OPT:-$(command -v wasm-opt 2>/dev/null || true)}
CC=${CC:-clang}

if [ ! -x "$G" ]; then
    echo "test-backend-parity.sh: compiler not found at $G (set GLORIOUS=...)" >&2
    exit 1
fi

export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/g2-backend-parity.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    rt_lib="$GLORIOUS_RT"
elif [ -f "$root/compiler/runtime/libglorious_rt.a" ]; then
    rt_lib="$root/compiler/runtime/libglorious_rt.a"
else
    GLORIOUSC="$G" GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" sh "$root/compiler/runtime/build.sh" "$tmp/libglorious_rt.a" >/dev/null
    rt_lib="$tmp/libglorious_rt.a"
fi
export GLORIOUS_RT="$rt_lib"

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
    timeout 30s "$NODE" --no-warnings "$tmp/wasi_run.mjs" "$wasm_file" "$@"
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

# Precompile C99 runtime objects once
"$G" c --raw-rt "$root/compiler/runtime/rt.glorious" > "$tmp/rt.c"
"$CC" -O1 -std=c99 -w -c "$tmp/rt.c" -o "$tmp/rt.o"
"$CC" -O1 -c "$root/compiler/runtime/switch.S" -o "$tmp/switch.o"
"$CC" -O1 -w -c "$root/compiler/runtime/intrinsics.c" -o "$tmp/intrinsics.o"
"$CC" -O1 -w -c "$root/compiler/runtime/abi_shims.c" -o "$tmp/abi_shims.o"

echo "=== [1/5] binary_trees Parity (LLVM, C99, C99+ASan, x86 ELF, x86 native, WASM) ==="
bt_src="$root/tests/bench/binary_trees.glorious"
if "$G" native "$bt_src" -o "$tmp/bt_llvm" >/dev/null 2>"$tmp/bt_llvm.err" \
    && bt_llvm=$(timeout 30s "$tmp/bt_llvm") && [ "$bt_llvm" = "16689836" ]; then
    ok "binary_trees LLVM native ($bt_llvm)"
else
    bad "binary_trees LLVM native" "failed or wrong output"
    bt_llvm="16689836"
fi

if "$G" c "$bt_src" > "$tmp/bt.c" 2>"$tmp/bt_c.err" \
    && "$CC" -O1 -std=c99 -w -fuse-ld=lld "$tmp/bt.c" "$tmp/rt.o" "$tmp/switch.o" "$tmp/intrinsics.o" "$tmp/abi_shims.o" -lpthread -ldl -lm -o "$tmp/bt_c" 2>"$tmp/bt_cc.err" \
    && bt_c=$(timeout 30s "$tmp/bt_c") && [ "$bt_c" = "$bt_llvm" ]; then
    ok "binary_trees C99 ($bt_c == LLVM)"
else
    bad "binary_trees C99" "$(cat "$tmp/bt_c.err" "$tmp/bt_cc.err" 2>/dev/null | head -n 5)"
fi

if "$CC" -O1 -g -fsanitize=address -std=c99 -w -fuse-ld=lld "$tmp/bt.c" "$tmp/rt.c" "$root/compiler/runtime/switch.S" "$root/compiler/runtime/intrinsics.c" "$root/compiler/runtime/abi_shims.c" -lpthread -ldl -lm -o "$tmp/bt_asan" 2>"$tmp/bt_asan.err" \
    && bt_asan=$(timeout 30s "$tmp/bt_asan") && [ "$bt_asan" = "$bt_llvm" ]; then
    ok "binary_trees C99+ASan ($bt_asan == LLVM)"
else
    bad "binary_trees C99+ASan" "$(cat "$tmp/bt_asan.err" 2>/dev/null | head -n 5)"
fi

if "$G" x86 "$bt_src" -o "$tmp/bt.o" >/dev/null 2>"$tmp/bt_x86.err" \
    && "$CC" "$tmp/bt.o" "$GLORIOUS_RT" -lpthread -ldl -lm -o "$tmp/bt_x86" 2>"$tmp/bt_x86l.err" \
    && bt_x86=$(timeout 30s "$tmp/bt_x86") && [ "$bt_x86" = "$bt_llvm" ]; then
    ok "binary_trees x86-64 ELF ($bt_x86 == LLVM)"
else
    bad "binary_trees x86-64 ELF" "$(cat "$tmp/bt_x86.err" "$tmp/bt_x86l.err" 2>/dev/null | head -n 5)"
fi

if GLORIOUS_BACKEND=x86 "$G" native "$bt_src" -o "$tmp/bt_x86nat" >/dev/null 2>"$tmp/bt_x86nat.err" \
    && bt_x86nat=$(timeout 30s "$tmp/bt_x86nat") && [ "$bt_x86nat" = "$bt_llvm" ]; then
    ok "binary_trees x86-64 native ($bt_x86nat == LLVM)"
else
    bad "binary_trees x86-64 native" "$(cat "$tmp/bt_x86nat.err" 2>/dev/null | head -n 5)"
fi

if "$G" wasm "$bt_src" -o "$tmp/bt.wasm" 2>"$tmp/bt_w.err" \
    && bt_wasm=$(run_wasi "$tmp/bt.wasm") && [ "$bt_wasm" = "$bt_llvm" ]; then
    ok "binary_trees WASM/Node WASI ($bt_wasm == LLVM)"
else
    bad "binary_trees WASM" "$(cat "$tmp/bt_w.err" 2>/dev/null | head -n 5)"
fi

echo ""
echo "=== [2/5] By-Reference Enum Match Parity (Boxed Recursive + Unboxed Multi-Field) ==="
cat > "$tmp/ref_match.glorious" << 'EOF'
enum Pair { Empty, Single(i64), Both(i64, i64) }
enum Expr { Lit(i64), Add(Expr, Expr), Mul(Expr, Expr) }

fn sum_pair(p: &Pair) -> i64 {
    match(p) {
        &Pair::Empty => 0,
        &Pair::Single(a) => *a,
        &Pair::Both(a, b) => *a * 10 + *b
    }
}

fn eval(e: &Expr) -> i64 {
    match(e) {
        &Expr::Lit(v) => *v,
        &Expr::Add(l, r) => eval(l) + eval(r),
        &Expr::Mul(l, r) => eval(l) * eval(r)
    }
}

fn main() -> i64 {
    let p0 = Pair::Empty;
    let p1 = Pair::Single(7);
    let p2 = Pair::Both(3, 4);
    let expr = Expr::Mul(Expr::Add(Expr::Lit(2), Expr::Lit(5)), Expr::Add(Expr::Lit(3), Expr::Lit(6)));
    sum_pair(&p0) + sum_pair(&p1) + sum_pair(&p2) + eval(&expr)
}
EOF

"$G" native "$tmp/ref_match.glorious" -o "$tmp/rm_llvm" >/dev/null
rm_llvm=$(timeout 30s "$tmp/rm_llvm")
"$G" c "$tmp/ref_match.glorious" > "$tmp/rm.c"
"$CC" -O1 -g -fsanitize=address -std=c99 -w -fuse-ld=lld "$tmp/rm.c" "$tmp/rt.c" "$root/compiler/runtime/switch.S" "$root/compiler/runtime/intrinsics.c" "$root/compiler/runtime/abi_shims.c" -lpthread -ldl -lm -o "$tmp/rm_c"
rm_c=$(timeout 30s "$tmp/rm_c")
"$G" x86 "$tmp/ref_match.glorious" -o "$tmp/rm.o" >/dev/null
"$CC" "$tmp/rm.o" "$GLORIOUS_RT" -lpthread -ldl -lm -o "$tmp/rm_x86"
rm_x86=$(timeout 30s "$tmp/rm_x86")
"$G" wasm "$tmp/ref_match.glorious" -o "$tmp/rm.wasm"
rm_wasm=$(run_wasi "$tmp/rm.wasm")

if [ "$rm_llvm" = "104" ] && [ "$rm_c" = "$rm_llvm" ] && [ "$rm_x86" = "$rm_llvm" ] && [ "$rm_wasm" = "$rm_llvm" ]; then
    ok "ref_match (LLVM == C99+ASan == x86 ELF == WASM == $rm_llvm)"
else
    bad "ref_match" "llvm=$rm_llvm c=$rm_c x86=$rm_x86 wasm=$rm_wasm"
fi

echo ""
echo "=== [3/5] running_total Parity (LLVM, C99+ASan, x86 ELF, WASM unopt + -O2) ==="
rt_src="$root/packages/examples/running_total.glorious"
rt_want=$(printf '5\n15\n12\n12\n12\n')
rt_want_empty=$(printf '0\n0\n')

"$G" native "$rt_src" -o "$tmp/rt_llvm" >/dev/null
"$G" c "$rt_src" > "$tmp/rt_ex.c"
"$CC" -O1 -g -fsanitize=address -std=c99 -w -fuse-ld=lld "$tmp/rt_ex.c" "$tmp/rt.c" "$root/compiler/runtime/switch.S" "$root/compiler/runtime/intrinsics.c" "$root/compiler/runtime/abi_shims.c" -lpthread -ldl -lm -o "$tmp/rt_c"
"$G" x86 "$rt_src" -o "$tmp/rt_ex.o" >/dev/null
"$CC" "$tmp/rt_ex.o" "$GLORIOUS_RT" -lpthread -ldl -lm -o "$tmp/rt_x86"
"$G" wasm "$rt_src" -o "$tmp/rt_ex.wasm"
if [ -n "$WASM_OPT" ] && [ -x "$WASM_OPT" ]; then
    "$WASM_OPT" -O2 "$tmp/rt_ex.wasm" -o "$tmp/rt_ex.opt.wasm"
else
    cp "$tmp/rt_ex.wasm" "$tmp/rt_ex.opt.wasm"
fi

got_llvm=$(timeout 30s "$tmp/rt_llvm" 5 10 -3)
got_c=$(timeout 30s "$tmp/rt_c" 5 10 -3)
got_x86=$(timeout 30s "$tmp/rt_x86" 5 10 -3)
got_wasm=$(run_wasi "$tmp/rt_ex.wasm" 5 10 -3)
got_wasm_opt=$(run_wasi "$tmp/rt_ex.opt.wasm" 5 10 -3)
got_wasm_empty=$(run_wasi "$tmp/rt_ex.wasm")

if [ "$got_llvm" = "$rt_want" ] && [ "$got_c" = "$rt_want" ] && [ "$got_x86" = "$rt_want" ] \
    && [ "$got_wasm" = "$rt_want" ] && [ "$got_wasm_opt" = "$rt_want" ] && [ "$got_wasm_empty" = "$rt_want_empty" ]; then
    ok "running_total (LLVM == C99+ASan == x86 ELF == WASM unopt == WASM -O2; empty args == 0/0)"
else
    bad "running_total" "mismatch across backends"
fi

echo ""
echo "=== [4/5] 30+ WASM Example, Book, Formal, Micro & Math Benchmark Parity in Node WASI ==="
for f in \
    "$root"/packages/examples/*.glorious \
    "$root"/tests/formal/*.glorious \
    "$root/tests/bench/fft.glorious" \
    "$root/docs/book/examples/ch01_hello.glorious" \
    "$root/docs/book/examples/ch02_control_flow.glorious" \
    "$root/docs/book/examples/ch03_linear_tx.glorious" \
    "$root/docs/book/examples/ch04_spread_variadics.glorious" \
    "$root/docs/book/examples/ch05_effects.glorious" \
    "$root/docs/book/examples/ch06_async_pool.glorious" \
    "$root/docs/book/examples/ch07_comptime_reflect.glorious" \
    "$root/docs/book/examples/ch08_intrinsics.glorious" \
    "$root/docs/book/examples/ch10_simd_soa.glorious" \
    "$root/docs/book/examples/ch12_gpu_os_sim.glorious" \
    "$root/docs/site/micro/11_zero_color_async.glorious" \
    "$root/docs/site/micro/19_gpu_arena_warp.glorious" \
    "$root/docs/site/micro/22_unsafe_intrinsics.glorious"; do
    base=$(basename "$f" .glorious)
    dir=$(basename "$(dirname "$f")")
    tag="${dir}_${base}"
    inp=$(awk '/^\/\/ input:/ { sub(/^\/\/ input:[ \t]*/, ""); print; exit }' "$f")

    if ! "$G" native "$f" -o "$tmp/n_$tag" >/dev/null 2>"$tmp/n_$tag.err"; then
        bad "wasm_parity_$tag (native)" "$(head -n 3 "$tmp/n_$tag.err")"
        continue
    fi
    # shellcheck disable=SC2086
    timeout 30s "$tmp/n_$tag" $inp > "$tmp/n_$tag.out"

    if ! "$G" wasm "$f" -o "$tmp/w_$tag.wasm" 2>"$tmp/w_$tag.err"; then
        bad "wasm_parity_$tag (compile)" "$(head -n 3 "$tmp/w_$tag.err")"
        continue
    fi
    if [ -n "$WASM_OPT" ] && [ -x "$WASM_OPT" ]; then
        if ! "$WASM_OPT" -O2 "$tmp/w_$tag.wasm" -o "$tmp/w_$tag.opt.wasm" 2>"$tmp/wo_$tag.err"; then
            bad "wasm_parity_$tag (wasm-opt -O2)" "$(head -n 3 "$tmp/wo_$tag.err")"
            continue
        fi
    else
        cp "$tmp/w_$tag.wasm" "$tmp/w_$tag.opt.wasm"
    fi
    # shellcheck disable=SC2086
    if ! run_wasi "$tmp/w_$tag.wasm" $inp > "$tmp/w_$tag.out" 2>"$tmp/wr_$tag.err"; then
        bad "wasm_parity_$tag (run unopt)" "$(head -n 3 "$tmp/wr_$tag.err")"
        continue
    fi
    # shellcheck disable=SC2086
    if ! run_wasi "$tmp/w_$tag.opt.wasm" $inp > "$tmp/wo_$tag.out" 2>"$tmp/wro_$tag.err"; then
        bad "wasm_parity_$tag (run -O2)" "$(head -n 3 "$tmp/wro_$tag.err")"
        continue
    fi
    if cmp -s "$tmp/n_$tag.out" "$tmp/w_$tag.out" && cmp -s "$tmp/n_$tag.out" "$tmp/wo_$tag.out"; then
        ok "wasm_parity_$tag (Node WASI unopt + -O2 == native)"
    else
        bad "wasm_parity_$tag (diff)" "stdout mismatch vs native"
        diff -u "$tmp/n_$tag.out" "$tmp/w_$tag.out" | head -n 10 >&2 || true
    fi
done

echo ""
echo "=== [5/5] Standalone Zero-Runtime Lean SSA Sanity (x86_suite) ==="
if "$G" c "$root/tests/x86/x86_suite.glorious" -o "$tmp/x86_suite.c" 2>"$tmp/xs_c.err" \
    && "$CC" -O2 -std=c99 -w "$tmp/x86_suite.c" -lm -o "$tmp/x86_suite_c" 2>"$tmp/xs_cc.err" \
    && timeout 10s "$tmp/x86_suite_c"; then
    ok "standalone_x86_suite C99 (zero runtime)"
else
    bad "standalone_x86_suite C99" "$(cat "$tmp/xs_c.err" "$tmp/xs_cc.err" 2>/dev/null | head -n 5)"
fi

if "$G" x86 "$root/tests/x86/x86_suite.glorious" -o "$tmp/x86_suite.o" 2>"$tmp/xs_x.err" \
    && "$CC" "$tmp/x86_suite.o" -lm -o "$tmp/x86_suite_x86" 2>"$tmp/xs_xl.err" \
    && timeout 10s "$tmp/x86_suite_x86"; then
    ok "standalone_x86_suite x86-64 ELF (zero runtime)"
else
    bad "standalone_x86_suite x86-64 ELF" "$(cat "$tmp/xs_x.err" "$tmp/xs_xl.err" 2>/dev/null | head -n 5)"
fi

echo ""
echo "=== BACKEND PARITY SUITE: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
