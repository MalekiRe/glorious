# Chapter 14: WebAssembly, WASI, and Browser Interop

Glorious compiles directly from Stage-2 SSA to **WebAssembly 1.0** (`compiler/stage2/wasm/`) — no LLVM `wasm32` target installation, no Emscripten SDK, and no `wasm-bindgen` proc-macro crate required.

You get two first-class output modes from one compiler command:
1. **WASI executables (`_start`):** Standalone CLI/edge modules targeting `wasi_snapshot_preview1` (runnable in Wasmer, Wasmtime, or Node/Browser WASI polyfills).
2. **Zero-import JS/Browser libraries (`--lib`):** Pure compute and library `.wasm` modules with `{}` (zero) required imports, embedded `"glorious.bindgen"` metadata, and generated `.mjs` + `.d.ts` host glue.

---

## Compiling to WebAssembly

```bash
# 1. Compile a standalone WASI executable (`_start`):
glorious2 wasm app.glorious -o app.wasm
# Equivalent via cross-target flag:
glorious2 native app.glorious --target wasm32-wasi -o app.wasm

# Run under Wasmer (or Wasmtime):
wasmer run app.wasm

# 2. Compile a zero-import JS/Browser library (`--lib`):
glorious2 wasm --lib math_lib.glorious -o math_lib.wasm

# 3. Optional Binaryen optimization pass (size + speed):
wasm-opt -O2 app.wasm -o app.opt.wasm
```

### On-Demand WASI Imports & Zero-Import `--lib` Modules

`compiler/stage2/wasm/runtime/` inspects which runtime capabilities your program actually uses and emits **only** the required `wasi_snapshot_preview1` imports (`fd_write`, `fd_read`, `proc_exit`, `clock_time_get`, `random_get`, `args_sizes_get`, `args_get`).

For a pure library module compiled with `--lib`:
- **0 WASI imports** are emitted — `WebAssembly.instantiate(bytes, {})` succeeds directly in every browser, Cloudflare Worker, Deno, Bun, and Node.js runtime!
- Linear memory uses a clean deterministic layout: 256 KiB stack (`STACK_SIZE = 262144`), static data base at `1024`, free-list heap allocator exporting `__wasm_alloc(n, align)` and `__wasm_free(ptr)`.
- If your code accidentally calls a host-only POSIX syscall (such as `extern "C" { fn fork() -> i32; }`), the WASM backend rejects it at compile time with an actionable diagnostic pointing you to `std::wasm` or portable Glorious stdlib APIs.

---

## Exporting Functions to JavaScript & TypeScript

Mark exported functions with `#[export_name = "..."]` and `pub extern "C" fn`:

```glorious
use std::wasm::{wasm_read_str, wasm_write_str, wasm_free_bytes};

#[export_name = "fib"]
pub extern "C" fn fib(n: i64) -> i64 {
    if(n <= 1) { n } else { fib(n - 1) + fib(n - 2) }
}

// Exchange UTF-8 strings across WASM linear memory by returning packed (ptr << 32) | len:
#[export_name = "greet_packed"]
pub extern "C" fn greet_packed(ptr: usize, len: usize) -> i64 {
    let name = unsafe { wasm_read_str(ptr, len) };
    let msg = str_cat(("Hello from Glorious WASM, ", name.as_str(), "!"));
    let (out_ptr, out_len) = unsafe { wasm_write_str(msg.as_str()) };
    int_or(int_shl(out_ptr as i64, 32i64), out_len as i64)
}
```

### Embedded `"glorious.bindgen"` Metadata + `.mjs` / `.d.ts` Glue

Every `--lib` module embeds a JSON custom section named `"glorious.bindgen"`:

```json
{
  "abi": "glorious-wasm-v1",
  "wasi": false,
  "alloc": true,
  "exports": [
    { "name": "fib", "params": ["i64"], "ret": "i64" },
    { "name": "greet_packed", "params": ["i32", "i32"], "ret": "i64" }
  ]
}
```

`stage2::wasm::bindgen` (`emit_js_glue` and `emit_ts_dts`) generates ready-to-import ESM JavaScript (`.mjs`) and TypeScript declarations (`.d.ts`) exposing `load(source, opts)` for both Node.js and browsers:

```js
import { load } from "./math_lib.mjs";

const mod = await load("./math_lib.wasm");
console.log(mod.fib(20n)); // 6765n

// Zero-boilerplate UTF-8 string round-trip via __wasm_alloc / __wasm_free:
const { ptr, len } = mod.writeString("Browser");
const packed = mod.greet_packed(ptr, len);
mod.free(ptr);
const outPtr = Number(packed >> 32n);
const outLen = Number(packed & 0xffffffffn);
console.log(mod.readString(outPtr, outLen));
mod.free(outPtr);
```

When a module *does* use WASI console/clock/random calls, the generated `.mjs` glue automatically attaches a built-in WASI polyfill so the same module runs smoothly in browsers as well as Node.js!

---

## The `std::wasm` Standard Library

`library/std/wasm.glorious` gives you direct, safe wrappers for WASM linear memory, WASI syscalls, hardware IEEE-754 float ops, and JS buffer exchange:

| Category | Functions |
|---|---|
| **Linear memory & traps** | `wasm_memory_pages()`, `wasm_memory_bytes()`, `wasm_memory_grow(delta)`, `wasm_abort()`, `wasm_exit(code)` |
| **WASI console** | `wasm_write_fd(fd, &[u8])`, `wasm_print`, `wasm_println`, `wasm_eprintln`, `wasm_print_i64`, `wasm_print_u64`, `wasm_print_f64` |
| **WASI clocks, CSPRNG, args** | `wasm_clock_time_ns(clock_id)`, `wasm_monotonic_ns()`, `wasm_realtime_ns()`, `wasm_random_fill(&mut Vec<u8>)`, `wasm_random_u64()`, `wasm_args()` |
| **Hardware IEEE-754 floats** | `f64_{abs,min,max,floor,ceil,trunc,nearest,sqrt}`, `f32_{abs,min,max,floor,ceil,trunc,nearest,sqrt}` |
| **JS linear-memory interop** | `wasm_alloc_bytes(n)` (16B aligned), `wasm_free_bytes(ptr)`, `unsafe wasm_read_bytes`, `unsafe wasm_write_bytes`, `unsafe wasm_read_str`, `unsafe wasm_write_str` |

---

## Bridging Glorious Effects & WebGPU WGSL in the Browser

Because Glorious cleanly separates **what effects an application performs** from **what host handles them**, targeting the browser follows the exact same architecture as targeting native Linux or GPU hostcalls:

1. **Core logic stays pure or effect-parameterized** (`/ {Console, Clock, ...}`), compiling identically to native x86-64 (for instant local unit testing and differential verification against `wasmer` — `tests/ci/test-wasm.sh` checks byte-for-byte identical stdout between native x86-64, unoptimized `.wasm`, and `wasm-opt -O2`!) and to `wasm32`.
2. **Browser host bindings** live at the thin WASM↔JS boundary: JavaScript imports wire `Console`, `Clock`, `Random`, `Fetch`, OPFS/`Storage`, and DOM events over linear memory using `readBytes`/`writeBytes`/`readString`/`writeString`, while `std::wasm` handles WASI console/clock/entropy out of the box.
3. **Browser GPU compute uses the exact same language:** Compile your `#[gpu_kernel]` / `#[spirv_compute]` shaders directly to WebGPU WGSL with `glorious2 wgsl shaders.glorious -o shaders.wgsl`, load the resulting `.wgsl` source into `device.createShaderModule({ code })` from your `.mjs` host glue, and dispatch buffers computed in your Glorious WASM module!

---

## Common Pitfalls

1. **Forgetting `#[export_name = "..."]` on JS-callable functions.** Internal Glorious names are mangled; always annotate exported entry points with `#[export_name = "my_fn"] pub extern "C" fn ...`.
2. **Leaking linear-memory buffers passed from JS.** Every `mod.writeString(...)` or `wasm_write_str(...)` allocates via `__wasm_alloc`; pair it with `mod.free(ptr)` / `wasm_free_bytes(ptr)` once read.
3. **JavaScript `BigInt` for `i64`/`u64`.** WebAssembly `i64` parameters and returns map to JavaScript `BigInt` (`20n`); use `i32` / `f64` at the JS boundary if you want plain JS `number` values without `BigInt` conversions.

> **Coming from Rust (`wasm-pack` / `wasm-bindgen`)?**
> You don't need `rustup target add wasm32-unknown-unknown`, `wasm-bindgen-cli`, or proc-macro attribute expansion. Glorious emits WebAssembly 1.0, on-demand WASI imports, `"glorious.bindgen"` metadata, `.mjs`/`.d.ts` glue, and WebGPU `.wgsl` shaders directly from one compiler binary.

Next, Chapter 15 covers zero-config native cross-compilation across Linux/Windows/macOS and building signed multi-ABI Android APKs.
