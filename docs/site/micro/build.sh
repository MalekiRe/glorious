#!/bin/sh
# Build, execute, and precompile all 22 Glorious landing-page micro-examples
# (plus all paired `*_broken.glorious` Ariadne diagnostic demos).
#
# STRICTLY CPU-ONLY (never touches any GPU device).
# Usage:
#   sh docs/site/micro/build.sh
#
# Outputs (all inside docs/site/micro/):
#   - docs/site/micro/wasm/<id>.wasm     (validated WebAssembly/WASI binaries)
#   - docs/site/micro/manifest.json      (landing-page section & card metadata)
#   - docs/site/micro/precompiled.json   (real sources, outputs, WGSL, PTX, SSA, Core, Ariadne diagnostics)
set -eu

ulimit -c 0 2>/dev/null || true

micro_dir=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$micro_dir/../../.." && pwd)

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
if [ ! -x "$G" ]; then
    echo "build.sh: compiler not found at $G (set GLORIOUS=...)" >&2
    exit 1
fi

LIB=${GLORIOUS_LIBRARY:-$root/library}
WASM_OPT=${WASM_OPT:-$(command -v wasm-opt 2>/dev/null || echo "${HOME:-}/.cargo/bin/wasm-opt")}
NODE=${NODE:-$(command -v node)}
PYTHON=${PYTHON:-$(command -v python3)}

work=$(mktemp -d "${TMPDIR:-/tmp}/glorious-micro-build.XXXXXX")
trap 'rm -rf "$work" "$micro_dir/.glorious-cache"' EXIT
mkdir -p "$work/cache" "$work/data" "$micro_dir/wasm"
export XDG_CACHE_HOME="$work/cache"
export GLORIOUS_CACHE_DIR="$work/cache"
export GLORIOUS_LIBRARY="$LIB"

# Resolve or build native runtime archive into temp dir (never modifies repo outside docs/site/micro/)
RT=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
if [ ! -f "$RT" ]; then
    RT="$work/libglorious_rt.a"
    echo "[micro] Building temporary libglorious_rt.a ..."
    nice -n 19 ionice -c 3 env GLORIOUSC="$G" GLORIOUS_LIBRARY="$LIB" \
        sh "$root/compiler/runtime/build.sh" "$RT"
fi
export GLORIOUS_RT="$RT"

run_cpu() {
    nice -n 19 ionice -c 3 "$@"
}

run_wasi() {
    wasm_file=$1
    timeout 30s "$NODE" --no-warnings -e '
const fs = require("fs");
const { WASI } = require("wasi");
(async () => {
  const wasi = new WASI({ version: "preview1" });
  const mod = await WebAssembly.compile(fs.readFileSync(process.argv[1]));
  const inst = await WebAssembly.instantiate(mod, wasi.getImportObject());
  wasi.start(inst);
})().catch((e) => { console.error(e); process.exit(1); });
' "$wasm_file"
}

cd "$micro_dir"

IDS="
01_linear_resource
02_library_if_else
03_scoped_labels
04_custom_control_flow
05_custom_operators
06_maybe_uninit
07_pure_vs_effects
08_swap_handler
09_yield_generator
10_multishot_choose
11_zero_color_async
12_spread_tuples
13_comptime_lut
14_reflect_for_fields
15_gpu_kernel_saxpy
16_unified_simd
17_soavec_columns
18_gpusoa_vram
19_gpu_arena_warp
20_pure_crypto_sha256
21_covey_static_safety
22_unsafe_intrinsics
"

GPU_IDS=" 15_gpu_kernel_saxpy 16_unified_simd "

rm -f "$micro_dir/wasm/"*.wasm

pass_valid=0
pass_broken=0

echo "=== Building & verifying 22 Glorious landing-page micro-examples ==="
for id in $IDS; do
    src="${id}.glorious"
    if [ ! -f "$src" ]; then
        echo "FAIL: missing $src" >&2
        exit 1
    fi
    d="$work/data/$id"
    mkdir -p "$d"

    # 1. Type & linearity check (must succeed with zero errors)
    if ! run_cpu "$G" check --library "$LIB" "$src" >"$d/check.out" 2>&1; then
        echo "FAIL [check]: $id" >&2
        cat "$d/check.out" >&2
        exit 1
    fi

    # 2. Extract compact SSA and Core IR
    run_cpu "$G" ssa --library "$LIB" "$src" >"$d/ssa.full" 2>"$d/ssa.err" || {
        echo "FAIL [ssa]: $id" >&2
        cat "$d/ssa.err" >&2
        exit 1
    }
    run_cpu "$G" core --library "$LIB" "$src" >"$d/core.full" 2>"$d/core.err" || {
        echo "FAIL [core]: $id" >&2
        cat "$d/core.err" >&2
        exit 1
    }

    # 3. Compile to WASM where supported (and validate/optimize with wasm-opt -O2)
    wasm_ok=0
    if run_cpu "$G" wasm --library "$LIB" "$src" -o "$d/raw.wasm" >"$d/wasm.err" 2>&1; then
        if [ -x "$WASM_OPT" ]; then
            if run_cpu "$WASM_OPT" -O2 "$d/raw.wasm" -o "$micro_dir/wasm/${id}.wasm" 2>"$d/opt.err"; then
                wasm_ok=1
            else
                cp "$d/raw.wasm" "$micro_dir/wasm/${id}.wasm"
                wasm_ok=1
            fi
        else
            cp "$d/raw.wasm" "$micro_dir/wasm/${id}.wasm"
            wasm_ok=1
        fi
    fi

    # 4. Execute to capture real output (WASM via Node WASI if available, else Native)
    if [ "$wasm_ok" -eq 1 ]; then
        if run_wasi "$micro_dir/wasm/${id}.wasm" >"$d/output.txt" 2>"$d/run.err"; then
            printf 'wasm\n' >"$d/exec_mode.txt"
        else
            echo "FAIL [wasm run]: $id" >&2
            cat "$d/run.err" >&2
            exit 1
        fi
    else
        if ! run_cpu "$G" native --library "$LIB" "$src" -o "$d/native_bin" >"$d/native.err" 2>&1; then
            echo "FAIL [native compile]: $id" >&2
            cat "$d/native.err" >&2
            exit 1
        fi
        if timeout 30s "$d/native_bin" >"$d/output.txt" 2>"$d/run.err"; then
            printf 'native\n' >"$d/exec_mode.txt"
        else
            echo "FAIL [native run]: $id" >&2
            cat "$d/run.err" >&2
            exit 1
        fi
    fi

    # 5. Extract real WGSL + PTX for GPU kernel examples (strictly CPU-only compilation!)
    case "$GPU_IDS" in
        *" $id "*)
            if ! run_cpu "$G" wgsl --library "$LIB" "$src" -o "$d/out.wgsl" >"$d/wgsl.err" 2>&1; then
                echo "FAIL [wgsl]: $id" >&2
                cat "$d/wgsl.err" >&2
                exit 1
            fi
            if ! run_cpu "$G" ptx --library "$LIB" "$src" -o "$d/out.ptx" >"$d/ptx.err" 2>&1; then
                echo "FAIL [ptx]: $id" >&2
                cat "$d/ptx.err" >&2
                exit 1
            fi
            ;;
    esac

    # 6. Verify paired *_broken.glorious fails with real Ariadne / compile-time diagnostic!
    broken_src="${id}_broken.glorious"
    if [ -f "$broken_src" ]; then
        if run_cpu "$G" check --library "$LIB" "$broken_src" >"$d/broken.diag" 2>&1; then
            # Some failures (e.g. comptime_assert) trigger during comptime/lowering (`ssa`)
            if run_cpu "$G" ssa --library "$LIB" "$broken_src" >"$d/broken.diag" 2>&1; then
                echo "FAIL [broken unexpectedly passed]: $broken_src" >&2
                exit 1
            fi
        fi
        if [ ! -s "$d/broken.diag" ]; then
            echo "FAIL [broken empty diagnostic]: $broken_src" >&2
            exit 1
        fi
        pass_broken=$((pass_broken + 1))
    fi

    pass_valid=$((pass_valid + 1))
    mode=$(cat "$d/exec_mode.txt")
    extra=""
    [ -f "$d/out.wgsl" ] && extra="$extra +wgsl +ptx"
    [ -f "$d/broken.diag" ] && extra="$extra +broken(FAIL_OK)"
    printf '  PASS  %-24s [%s%s]\n' "$id" "$mode" "$extra"
done

echo "=== Generating manifest.json and precompiled.json ==="
"$PYTHON" - "$micro_dir" "$work/data" << 'PYEOF'
import json
import os
import sys

micro_dir = sys.argv[1]
data_dir = sys.argv[2]

def read_text(path):
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        return f.read()

def compact_ir(text, max_lines=70, max_chars=4500):
    lines = text.splitlines()
    if len(lines) <= max_lines and len(text) <= max_chars:
        return text.rstrip() + "\n"
    out = []
    total = 0
    for line in lines[:max_lines]:
        if total + len(line) + 1 > max_chars:
            break
        out.append(line)
        total += len(line) + 1
    omitted = len(lines) - len(out)
    if omitted > 0:
        out.append(f"; ... ({omitted} more lines omitted for preview)")
    return "\n".join(out) + "\n"

SECTIONS = [
    {
        "sectionId": "ownership",
        "sectionTitle": "Ownership & Library Control Flow",
        "sectionBlurb": "True linear types (Use<[1, 1]>) meet user-defined library control flow — zero macros, leak-proof early returns, and unified Bool/Option/Result.",
        "examples": [
            {
                "id": "01_linear_resource",
                "title": "Linear Transactions (Use<[1, 1]>)",
                "subtitle": "Every path must commit or roll back a linear Tx — even early returns.",
                "badges": ["Use<[1, 1]>", "Early Return", "E0302"],
                "brokenLabel": "Break it: leak tx on early return",
                "defaultTab": "output",
            },
            {
                "id": "02_library_if_else",
                "title": "Library if / else Ownership Handoff",
                "subtitle": "if returns Result<Out, Body> so mutually exclusive branches safely share linear tx.",
                "badges": ["Library Control Flow", "Unified Result", "E0301"],
                "brokenLabel": "Break it: double-use linear tx",
                "defaultTab": "output",
            },
            {
                "id": "03_scoped_labels",
                "title": "First-Class @label, .?(@label) & Cleanup",
                "subtitle": "Zero-cost scoped jumps via @search, explicit .?(@label) error propagation, and deterministic defer.",
                "badges": ["@label", ".?(@label)", "defer"],
                "defaultTab": "output",
            },
            {
                "id": "04_custom_control_flow",
                "title": "Custom retry(3) & unless (Zero Macros)",
                "subtitle": "Author effect-polymorphic control flow with trailing blocks — no proc macros.",
                "badges": ["Trailing Blocks", "Zero Macros", "/ E"],
                "defaultTab": "output",
            },
            {
                "id": "05_custom_operators",
                "title": "First-Class infixl & prefix Operators",
                "subtitle": "Define custom pipeline |>, dot-product <*>, and unary ~~ with explicit precedence.",
                "badges": ["infixl", "prefix", "Zero Overhead"],
                "defaultTab": "output",
            },
            {
                "id": "06_maybe_uninit",
                "title": "Linear-Sound MaybeUninit<T>",
                "subtitle": "Cannot silently drop an uninitialized slot — must call assume_init or discard_uninit.",
                "badges": ["std::mem", "Use<[1, 1]>", "E0302"],
                "brokenLabel": "Break it: drop without init",
                "defaultTab": "output",
            },
        ],
    },
    {
        "sectionId": "effects",
        "sectionTitle": "Algebraic Effects (Zero-Color Everywhere)",
        "sectionBlurb": "Pure / {}, concrete / {Console}, and polymorphic / E rows replace async coloring, Pin, and mock trait objects with one zero-overhead mechanism.",
        "examples": [
            {
                "id": "07_pure_vs_effects",
                "title": "Pure / {} vs. / {Console} vs. / E",
                "subtitle": "Write higher-order functions once — works identically for pure and effectful closures.",
                "badges": ["Effect Rows", "/ E Polymorphism", "E0202"],
                "brokenLabel": "Break it: call Console from pure / {}",
                "defaultTab": "output",
            },
            {
                "id": "08_swap_handler",
                "title": "Swap Handler: Production vs. 10-Line Mock",
                "subtitle": "Test the exact same Clock + Audit business logic deterministically — zero mock traits.",
                "badges": ["Handler Swap", "Deterministic Test", "Zero Alloc"],
                "defaultTab": "output",
            },
            {
                "id": "09_yield_generator",
                "title": "Resumptive [1, 1] Yield Generator",
                "subtitle": "Stateful Fibonacci streaming compiled straight to direct calls with zero heap allocation.",
                "badges": ["[1, 1] Tail-Resumptive", "Generators", "Zero Alloc"],
                "defaultTab": "output",
            },
            {
                "id": "10_multishot_choose",
                "title": "Backtracking Search & One-Shot Soundness",
                "subtitle": "25-line Pythagorean-triple search via Search effect — while multi-shot k reuse is refused.",
                "badges": ["Backtracking", "One-Shot Soundness", "E0301"],
                "brokenLabel": "Break it: resume k twice (multi-shot)",
                "defaultTab": "output",
            },
            {
                "id": "11_zero_color_async",
                "title": "Zero-Color .await & Linear Tasks",
                "subtitle": "Postfix .await on linear Use<[1, 1]> Task<T> + work-stealing pool with zero async fn coloring.",
                "badges": [".await", "Linear Task<T>", "Zero Coloring"],
                "defaultTab": "output",
            },
        ],
    },
    {
        "sectionId": "meta",
        "sectionTitle": "Variadics, Comptime & Reflection",
        "sectionBlurb": "Arbitrary-arity (H, ..R) tuples, pure effect-checked comptime evaluation, and zero-derive compile-time reflection eliminate proc-macro boilerplate.",
        "examples": [
            {
                "id": "12_spread_tuples",
                "title": "Arbitrary-Arity Spread Tuples (H, ..R)",
                "subtitle": "Stream 6-tuples and 14-tuples (past Rust's 12-tuple limit) with zero macro_rules!.",
                "badges": ["Spread (H, ..R)", "Variadic Generics", "Zero Alloc"],
                "defaultTab": "output",
            },
            {
                "id": "13_comptime_lut",
                "title": "Pure comptime LUT & Layout Assertions",
                "subtitle": "Prime sieve folds at compile time (zero loops in SSA) + static ABI size_of checks.",
                "badges": ["comptime", "comptime_assert", "Zero Runtime Cost"],
                "brokenLabel": "Break it: fail ABI size_of assertion",
                "defaultTab": "output",
            },
            {
                "id": "14_reflect_for_fields",
                "title": "Zero-Macro #[serde::rename] & impl Debug/Eq",
                "subtitle": "Open namespaced attributes, comptime field reflection, and zero-macro defaults with zero runtime overhead.",
                "badges": ["#[ns::attr]", "for_fields", "Zero Macros"],
                "defaultTab": "output",
            },
        ],
    },
    {
        "sectionId": "systems",
        "sectionTitle": "GPU, SIMD, SoA & Systems",
        "sectionBlurb": "Direct PTX & WebGPU WGSL kernels, unified CPU+GPU SIMD, linear VRAM SoA containers, GPU hostcalls, zero-dep crypto, and compile-time ECS safety.",
        "examples": [
            {
                "id": "15_gpu_kernel_saxpy",
                "title": "Direct #[gpu_kernel] SAXPY -> PTX & WGSL",
                "subtitle": "One Glorious kernel emits real NVIDIA PTX (fma.rn.f32) and WebGPU WGSL — zero LLVM.",
                "badges": ["#[gpu_kernel]", "PTX", "WGSL"],
                "defaultTab": "wgsl",
            },
            {
                "id": "16_unified_simd",
                "title": "Unified CPU + GPU F32x4 SIMD",
                "subtitle": "Same F32x4 FMA + Mask4 select runs on CPU/WASM and compiles to PTX & WGSL shaders.",
                "badges": ["std::simd", "F32x4", "PTX + WGSL"],
                "defaultTab": "output",
            },
            {
                "id": "17_soavec_columns",
                "title": "SoaVec<T> Zero-Transpose Columns",
                "subtitle": "64-byte aligned Struct-of-Arrays generated at comptime with AVX2 F32x8 column AXPY.",
                "badges": ["std::soa", "64B Aligned", "AVX2"],
                "defaultTab": "output",
            },
            {
                "id": "18_gpusoa_vram",
                "title": "Linear GpuSoa<T> Warp-32 VRAM",
                "subtitle": "256B-aligned warp-padded columns + per-column DMA — linear Use<[1, 1]> forbids leaks.",
                "badges": ["GpuSoa<T>", "Use<[1, 1]>", "E0302"],
                "brokenLabel": "Break it: leak VRAM allocation",
                "defaultTab": "output",
            },
            {
                "id": "19_gpu_arena_warp",
                "title": "Warp GpuArena & GPU HostcallServer",
                "subtitle": "32-lane warp-coalesced allocator + GPU println! RPCs forwarded into host effects (CPU sim).",
                "badges": ["std::gpu_alloc", "HostcallServer", "CPU-Simulated"],
                "defaultTab": "output",
            },
            {
                "id": "20_pure_crypto_sha256",
                "title": "Pure-Glorious FIPS 180-4 SHA-256",
                "subtitle": "Zero C or OpenSSL dependencies — bit-exact NIST digests on x86-64 and WebAssembly.",
                "badges": ["Pure Glorious", "Zero C Deps", "WASM"],
                "defaultTab": "output",
            },
            {
                "id": "21_covey_static_safety",
                "title": "Covey Compile-Time ECS Alias Safety",
                "subtitle": "Query component conflicts (Write<Pos>, Read<Pos>) fail at compile time, not runtime.",
                "badges": ["Covey ECS", "Static Aliasing", "E0200"],
                "brokenLabel": "Break it: alias Write<Pos> & Read<Pos>",
                "defaultTab": "output",
            },
            {
                "id": "22_unsafe_intrinsics",
                "title": "Safe Atomics vs. unsafe Raw Intrinsics",
                "subtitle": "Hardware AtomicU64 CAS and widening_mul are safe; unaligned pointer reads require unsafe.",
                "badges": ["std::atomic", "std::ptr", "E0200"],
                "brokenLabel": "Break it: call unsafe fn in safe code",
                "defaultTab": "output",
            },
        ],
    },
]

manifest = []
precompiled = {}

for sec in SECTIONS:
    sec_out = {
        "sectionId": sec["sectionId"],
        "sectionTitle": sec["sectionTitle"],
        "sectionBlurb": sec["sectionBlurb"],
        "examples": [],
    }
    for ex in sec["examples"]:
        ex_id = ex["id"]
        d = os.path.join(data_dir, ex_id)
        src_file = f"{ex_id}.glorious"
        broken_file = f"{ex_id}_broken.glorious"
        has_broken = os.path.isfile(os.path.join(micro_dir, broken_file))
        has_wasm = os.path.isfile(os.path.join(micro_dir, "wasm", f"{ex_id}.wasm"))
        has_wgsl = os.path.isfile(os.path.join(d, "out.wgsl"))
        has_ptx = os.path.isfile(os.path.join(d, "out.ptx"))

        targets = []
        if has_wasm:
            targets.append("wasm")
        targets.append("native")
        if has_wgsl:
            targets.append("wgsl")
        if has_ptx:
            targets.append("ptx")
        targets.extend(["ssa", "core"])

        m_entry = {
            "id": ex_id,
            "title": ex["title"],
            "subtitle": ex["subtitle"],
            "badges": ex["badges"],
            "file": src_file,
            "defaultTab": ex.get("defaultTab", "output"),
            "targets": targets,
        }
        if has_broken:
            m_entry["brokenFile"] = broken_file
            m_entry["brokenLabel"] = ex.get("brokenLabel", "Break it!")
        sec_out["examples"].append(m_entry)

        p_entry = {
            "source": read_text(os.path.join(micro_dir, src_file)),
            "output": read_text(os.path.join(d, "output.txt")),
            "diagnostics": read_text(os.path.join(d, "check.out")).strip(),
            "ssa": compact_ir(read_text(os.path.join(d, "ssa.full"))),
            "core": compact_ir(read_text(os.path.join(d, "core.full"))),
        }
        if has_wasm:
            p_entry["wasmPath"] = f"micro/wasm/{ex_id}.wasm"
        if has_wgsl:
            p_entry["wgsl"] = read_text(os.path.join(d, "out.wgsl"))
        if has_ptx:
            p_entry["ptx"] = read_text(os.path.join(d, "out.ptx"))
        if has_broken:
            p_entry["brokenSource"] = read_text(os.path.join(micro_dir, broken_file))
            p_entry["brokenDiagnostics"] = read_text(os.path.join(d, "broken.diag")).rstrip() + "\n"
        precompiled[ex_id] = p_entry

    manifest.append(sec_out)

with open(os.path.join(micro_dir, "manifest.json"), "w", encoding="utf-8") as f:
    json.dump(manifest, f, indent=2)
    f.write("\n")

with open(os.path.join(micro_dir, "precompiled.json"), "w", encoding="utf-8") as f:
    json.dump(precompiled, f, indent=2)
    f.write("\n")

print(f"[micro] Wrote manifest.json ({len(manifest)} sections, {len(precompiled)} examples) and precompiled.json")
PYEOF

echo "=== SUMMARY: $pass_valid/22 valid examples PASSED, $pass_broken broken variants FAILED with real diagnostics ==="
if [ "$pass_valid" -ne 22 ]; then
    echo "FAIL: expected 22 valid examples, got $pass_valid" >&2
    exit 1
fi
