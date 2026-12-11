#!/bin/sh
# End-to-end verification suite for Stage 2 Hardening:
#   1. Pure-Glorious in-process `core_check` (zero Lean!) on normal programs + self-compiling `glorious2`
#   2. Ariadne `Error[E05xx]` lowering diagnostics with source spans & help hints
#   3. WebAssembly Explicit-Stack Fiber VM emulation for `generators`, `tasks`, `shapes`,
#      `ch05_effects`, `10_multishot_choose`, `ch10_simd_soa`, and all runnable examples
#      (0 `unreachable` traps, `wasm-opt -O2` validated, byte-for-byte identical to native!)
#   4. Type-level `for_fields_of<T>` (runtime + comptime + effectful) and ZERO null-ref sites in `std::soa`
#
# STRICTLY CPU-ONLY (`SKIP_GPU=1`).
set -eu

ulimit -c 0 2>/dev/null || true

root=$(cd "$(dirname "$0")/../.." && pwd)
if [ -n "${GLORIOUS:-}" ]; then
    G="$GLORIOUS"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    G="$root/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    G=$(command -v glorious2-base)
elif command -v glorious2 >/dev/null 2>&1; then
    G=$(command -v glorious2)
else
    G="$root/build/bootstrap/glorious2"
fi
L=${GLORIOUS_LIBRARY:-$root/library}
RT=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
WASM_OPT=${WASM_OPT:-}
if [ -z "$WASM_OPT" ]; then
    WASM_OPT=$(command -v wasm-opt 2>/dev/null || true)
fi
if [ -z "$WASM_OPT" ] && [ -x "${HOME:-}/.cargo/bin/wasm-opt" ]; then
    WASM_OPT="$HOME/.cargo/bin/wasm-opt"
fi
NODE=${NODE:-$(command -v node)}

export SKIP_GPU=1
export GLORIOUS_LIBRARY="$L"
export GLORIOUS_RT="$RT"

if [ ! -x "$G" ]; then
    echo "test-stage2-hardening.sh: compiler not found at $G (set GLORIOUS=/path/to/glorious2)" >&2
    exit 1
fi
if [ -n "$WASM_OPT" ] && [ ! -x "$WASM_OPT" ]; then
    WASM_OPT=$(command -v wasm-opt 2>/dev/null || true)
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/glorious-stage2-hardening.XXXXXX")
trap 'rm -rf "$work"' EXIT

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

run_node_wasi() {
    wasm_path=$1
    timeout 30s "$NODE" --no-warnings -e '
const fs = require("fs");
const { WASI } = require("wasi");
(async () => {
  const wasi = new WASI({ version: "preview1", args: ["prog"], env: {} });
  const mod = await WebAssembly.compile(fs.readFileSync(process.argv[1]));
  const inst = await WebAssembly.instantiate(mod, wasi.getImportObject());
  wasi.start(inst);
})().catch(e => { console.error(e.message || e); process.exit(1); });
' "$wasm_path"
}

echo "=== [1/4] Pure-Glorious core_check (Zero Lean!) ==="

# 1a. Verify --verify-core (default) and --stats report core_check timing on self-compiling glorious2
if nice -n 19 ionice -c 3 "$G" core "$root/compiler/glorious2.glorious" -o "$work/self.core" --stats --verify-core 2>"$work/self_verify.err"; then
    if grep -q "core_check [1-9][0-9]* us" "$work/self_verify.err"; then
        ok "core_check_self_verify_glorious2 ($(tr '\n' ' ' < "$work/self_verify.err"))"
    else
        bad "core_check_self_verify_glorious2" "missing core_check timing in stats: $(cat "$work/self_verify.err")"
    fi
else
    bad "core_check_self_verify_glorious2" "$(cat "$work/self_verify.err")"
fi

# 1b. Verify --no-verify-core escape hatch reports 0 us
if nice -n 19 ionice -c 3 "$G" core "$root/tests/formal/add_double.glorious" -o "$work/ad.core" --stats --no-verify-core 2>"$work/noverify.err"; then
    if grep -q "core_check 0 us" "$work/noverify.err"; then
        ok "core_check_no_verify_escape_hatch"
    else
        bad "core_check_no_verify_escape_hatch" "expected core_check 0 us, got: $(cat "$work/noverify.err")"
    fi
else
    bad "core_check_no_verify_escape_hatch" "$(cat "$work/noverify.err")"
fi

# 1c. Standalone compiler/stage2/formal/core_check.glorious still builds & runs cleanly
if nice -n 19 ionice -c 3 "$G" native "$root/compiler/stage2/formal/core_check.glorious" -o "$work/core_check_bin" 2>"$work/cc_standalone.err"; then
    if timeout 30s "$work/core_check_bin"; then
        ok "core_check_standalone_exec"
    else
        bad "core_check_standalone_exec" "non-zero exit"
    fi
else
    bad "core_check_standalone_exec" "$(cat "$work/cc_standalone.err")"
fi

echo ""
echo "=== [2/4] Ariadne Lowering Diagnostics (Error[E05xx]) ==="

# 2a. comptime_assert failure -> Error[E0501] + Ariadne box + help
cat > "$work/d1_assert.glorious" <<'EOF'
use std::comptime::{comptime_assert};
fn main() {
    comptime_assert(2 + 2 == 5, "two plus two is not five")
}
EOF
if "$G" core "$work/d1_assert.glorious" -o "$work/d1.core" >"$work/d1.out" 2>"$work/d1.err"; then
    bad "diag_e0501_comptime_assert" "expected failure, but succeeded"
else
    if grep -qF "Error[E0501]:" "$work/d1.err" && grep -qF "╭─[" "$work/d1.err" && grep -qF "help:" "$work/d1.err"; then
        ok "diag_e0501_comptime_assert (Ariadne box + span + help)"
    else
        bad "diag_e0501_comptime_assert" "missing Ariadne formatting: $(cat "$work/d1.err")"
    fi
fi

# 2b. for_fields_of<i64> -> Error[E0502] + Ariadne box + help
cat > "$work/d2_fields.glorious" <<'EOF'
use std::comptime::{for_fields_of};
fn main() {
    for_fields_of<i64>() { _n, _s, _a, _t => () }
}
EOF
if "$G" core "$work/d2_fields.glorious" -o "$work/d2.core" >"$work/d2.out" 2>"$work/d2.err"; then
    bad "diag_e0502_for_fields_of" "expected failure, but succeeded"
else
    if grep -qF "Error[E0502]:" "$work/d2.err" && grep -qF "╭─[" "$work/d2.err" && grep -qF "help:" "$work/d2.err"; then
        ok "diag_e0502_for_fields_of (Ariadne box + span + help)"
    else
        bad "diag_e0502_for_fields_of" "missing Ariadne formatting: $(cat "$work/d2.err")"
    fi
fi

# 2c. unroll(2000) -> Error[E0502] + Ariadne box + help
cat > "$work/d3_unroll.glorious" <<'EOF'
use std::comptime::{unroll};
fn main() {
    unroll(2000) { _i => () }
}
EOF
if "$G" core "$work/d3_unroll.glorious" -o "$work/d3.core" >"$work/d3.out" 2>"$work/d3.err"; then
    bad "diag_e0502_unroll_limit" "expected failure, but succeeded"
else
    if grep -qF "Error[E0502]:" "$work/d3.err" && grep -qF "╭─[" "$work/d3.err" && grep -qF "help:" "$work/d3.err"; then
        ok "diag_e0502_unroll_limit (Ariadne box + span + help)"
    else
        bad "diag_e0502_unroll_limit" "missing Ariadne formatting: $(cat "$work/d3.err")"
    fi
fi

# 2d. Missing main() -> Error[E0505] + help
cat > "$work/d4_nomain.glorious" <<'EOF'
fn helper(x: i64) -> i64 { x + 1 }
EOF
if "$G" core "$work/d4_nomain.glorious" -o "$work/d4.core" >"$work/d4.out" 2>"$work/d4.err"; then
    bad "diag_e0505_no_main" "expected failure, but succeeded"
else
    if grep -qF "Error[E0505]:" "$work/d4.err" && grep -qF "help:" "$work/d4.err"; then
        ok "diag_e0505_no_main (Ariadne Error[E0505] + help)"
    else
        bad "diag_e0505_no_main" "missing Error[E0505]: $(cat "$work/d4.err")"
    fi
fi

echo ""
echo "=== [3/4] WebAssembly Fiber VM Emulation & Example Differential Matrix ==="

# 3a. All runnable examples (including fiber-backed generators, tasks, shapes, ch05_effects, plus 10_multishot_choose & ch10_simd_soa)
for f in \
    "$root/packages/examples/backtracking.glorious" \
    "$root/packages/examples/calculator.glorious" \
    "$root/packages/examples/generators.glorious" \
    "$root/packages/examples/json.glorious" \
    "$root/packages/examples/lists.glorious" \
    "$root/packages/examples/modules.glorious" \
    "$root/packages/examples/orders.glorious" \
    "$root/packages/examples/running_total.glorious" \
    "$root/packages/examples/shapes.glorious" \
    "$root/packages/examples/tasks.glorious" \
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
    "$root/docs/site/micro/10_multishot_choose.glorious"; do
    name=$(basename "$f" .glorious)
    if ! nice -n 19 ionice -c 3 "$G" wasm "$f" -o "$work/$name.wasm" 2>"$work/$name.werr"; then
        bad "wasm_ex_$name (compile)" "$(cat "$work/$name.werr")"
        continue
    fi
    if [ -n "$WASM_OPT" ]; then
        if ! nice -n 19 ionice -c 3 "$WASM_OPT" -O2 "$work/$name.wasm" -o "$work/$name.opt.wasm" 2>"$work/$name.oerr"; then
            bad "wasm_ex_$name (wasm-opt -O2)" "$(cat "$work/$name.oerr")"
            continue
        fi
    fi
    if ! nice -n 19 ionice -c 3 "$G" native "$f" -o "$work/$name.nat" 2>"$work/$name.nerr"; then
        bad "wasm_ex_$name (native)" "$(cat "$work/$name.nerr")"
        continue
    fi
    timeout 30s "$work/$name.nat" >"$work/$name.nat.out"
    if ! run_node_wasi "$work/$name.wasm" >"$work/$name.wasm.out" 2>"$work/$name.rerr"; then
        bad "wasm_ex_$name (node unopt)" "$(cat "$work/$name.rerr")"
        continue
    fi
    if [ -n "$WASM_OPT" ]; then
        if ! run_node_wasi "$work/$name.opt.wasm" >"$work/$name.opt.out" 2>"$work/$name.roerr"; then
            bad "wasm_ex_$name (node -O2)" "$(cat "$work/$name.roerr")"
            continue
        fi
        if cmp -s "$work/$name.nat.out" "$work/$name.wasm.out" && cmp -s "$work/$name.nat.out" "$work/$name.opt.out"; then
            ok "wasm_ex_$name (wasm-opt -O2 + Node WASI == native)"
        else
            bad "wasm_ex_$name (diff)" "stdout mismatch vs native"
        fi
    else
        if cmp -s "$work/$name.nat.out" "$work/$name.wasm.out"; then
            ok "wasm_ex_$name (Node WASI == native)"
        else
            bad "wasm_ex_$name (diff)" "stdout mismatch vs native"
        fi
    fi
done

# 3b. Custom nested fiber + early cancel + defer cleanup test on WASM
cat > "$work/w_defer_cancel.glorious" <<'EOF'
effect Gen { yield_val(i64) }

fn produce() / {Console, Gen} {
    defer { println("cleanup_ran") };
    yield_val(10);
    yield_val(20);
    yield_val(30)
}

fn main() / {Console} {
    let found = handle produce() {
        _ => -1,
        yield_val(v, k) =>
            println(v);
            if(v == 20) { cancel(k); v } else { k(()) }
    };
    println(found)
}
EOF
if nice -n 19 ionice -c 3 "$G" wasm "$work/w_defer_cancel.glorious" -o "$work/w_dc.wasm" 2>"$work/w_dc.err" \
    && nice -n 19 ionice -c 3 "$G" native "$work/w_defer_cancel.glorious" -o "$work/w_dc.nat" 2>"$work/w_dc.nerr"; then
    timeout 30s "$work/w_dc.nat" >"$work/w_dc.nat.out"
    run_node_wasi "$work/w_dc.wasm" >"$work/w_dc.wasm.out"
    opt_ok=1
    if [ -n "$WASM_OPT" ]; then
        if nice -n 19 ionice -c 3 "$WASM_OPT" -O2 "$work/w_dc.wasm" -o "$work/w_dc.opt.wasm" 2>"$work/w_dc.oerr"; then
            run_node_wasi "$work/w_dc.opt.wasm" >"$work/w_dc.opt.out"
            cmp -s "$work/w_dc.nat.out" "$work/w_dc.opt.out" || opt_ok=0
        else
            opt_ok=0
        fi
    fi
    if [ "$opt_ok" -eq 1 ] && cmp -s "$work/w_dc.nat.out" "$work/w_dc.wasm.out" && grep -qF "cleanup_ran" "$work/w_dc.wasm.out"; then
        ok "wasm_fiber_defer_cancel (defer cleanup ran on early cancel == native)"
    else
        bad "wasm_fiber_defer_cancel" "mismatch: $(cat "$work/w_dc.wasm.out")"
    fi
else
    bad "wasm_fiber_defer_cancel" "compile/opt failed"
fi

# 3c. Truly host-OS-only C FFI externals are cleanly refused at compile time (0 runtime traps)
cat > "$work/w_host_ffi.glorious" <<'EOF'
extern "C" {
    fn host_only_ioctl(fd: i32, req: i64) -> i32;
}
fn main() -> i64 {
    let r = unsafe { host_only_ioctl(0i32, 0i64) };
    r as i64
}
EOF
if nice -n 19 ionice -c 3 "$G" wasm "$work/w_host_ffi.glorious" -o "$work/w_host_ffi.wasm" >"$work/w_host_ffi.out" 2>"$work/w_host_ffi.err"; then
    bad "wasm_refuse_host_ffi" "expected compile-time refusal for host-only externs"
else
    if grep -q "unsupported host/OS external" "$work/w_host_ffi.err"; then
        ok "wasm_refuse_host_ffi (clean compile-time refusal for host-only externs)"
    else
        bad "wasm_refuse_host_ffi" "unexpected error: $(cat "$work/w_host_ffi.err")"
    fi
fi

echo ""
echo "=== [4/4] Type-Level for_fields_of<T> & Zero Null-Ref Sites in std::soa ==="

null_refs=$(grep -c "ptr_mut_at.*0" "$root/library/std/soa.glorious" || true)
if [ "$null_refs" = "0" ]; then
    ok "soa_zero_null_ref_sites (0 occurrences of ptr_mut_at.*0 in library/std/soa.glorious)"
else
    bad "soa_zero_null_ref_sites" "found $null_refs null-ref sites in library/std/soa.glorious"
fi

cat > "$work/t_for_fields_of.glorious" <<'EOF'
use std::comptime::{for_fields_of, comptime_assert};

struct Vertex {
    px: f32,
    py: f32,
    energy: f64,
    flag: u8
}

effect Collect {
    [1, 1] record(name: &'static str, sz: usize) -> ()
}

fn ct_total_field_bytes() -> usize {
    comptime {
        let mut tot = 0usize;
        for_fields_of<Vertex>() { _name, sz, _al, _tname =>
            tot = tot + sz
        };
        tot
    }
}

fn main() / {Console} {
    comptime_assert(ct_total_field_bytes() == 17usize, "Vertex payload bytes must be 4+4+8+1=17");

    // Runtime unrolled struct iteration
    let mut sum_sz = 0usize;
    let mut sum_al = 0usize;
    for_fields_of<Vertex>() { name, sz, al, tname =>
        sum_sz = sum_sz + sz;
        sum_al = sum_al + al;
        println("" + name + ":" + tname + ":" + sz + "/" + al)
    };
    println(sum_sz);
    println(sum_al);

    // Tuple iteration
    let mut tup_sz = 0usize;
    for_fields_of<(i64, u16, Bool)>() { name, sz, _al, _tname =>
        tup_sz = tup_sz + sz;
        println("tup." + name + "=" + sz)
    };
    println(tup_sz);

    // Effectful body inside for_fields_of<T>
    let mut eff_sum = 0usize;
    handle {
        for_fields_of<Vertex>() { name, sz, _al, _tname =>
            record(name, sz)
        }
    }() {
        record(_nm, sz) => eff_sum = eff_sum + sz
    };
    println(eff_sum)
}
EOF

if nice -n 19 ionice -c 3 "$G" native "$work/t_for_fields_of.glorious" -o "$work/t_ffo" 2>"$work/t_ffo.err"; then
    out=$(timeout 30s "$work/t_ffo")
    exp="px:f32:4/4
py:f32:4/4
energy:f64:8/8
flag:u8:1/1
17
17
tup.0=8
tup.1=2
tup.2=1
11
17"
    if [ "$out" = "$exp" ]; then
        ok "for_fields_of_runtime_comptime_tuple_effectful"
    else
        bad "for_fields_of_runtime_comptime_tuple_effectful" "output mismatch: [$out]"
    fi
else
    bad "for_fields_of_runtime_comptime_tuple_effectful" "$(cat "$work/t_ffo.err")"
fi

# Verify zero runtime reflection / for_fields_of calls remain in SSA
nice -n 19 ionice -c 3 "$G" ssa "$work/t_for_fields_of.glorious" >"$work/t_ffo.ssa"
if grep -qF "for_fields_of" "$work/t_ffo.ssa"; then
    bad "for_fields_of_zero_overhead_ssa" "found residual for_fields_of in SSA"
else
    ok "for_fields_of_zero_overhead_ssa (fully unrolled at compile time)"
fi

echo ""
echo "=== STAGE 2 HARDENING SUITE: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
