# Chapter 1: Getting Started

## Why Glorious Exists

Every modern systems language carries a list of compromises that feel unrelated until you try to fix one of them:

- **Affine ownership stops halfway.** Rust guarantees you never use a value *twice*, which prevents use-after-free, but it never forces you to use a value *at least once*. Dropping a database transaction without committing, leaking a GPU synchronization barrier on an early return, or abandoning an async task handle compiles cleanly — because `Drop` cannot return an error, cannot take parameters, and cannot perform asynchronous I/O.
- **Effects fracture into incompatible worlds.** Once resource teardown needs to perform real work (flush a socket, commit a transaction, yield to a scheduler), languages without algebraic effects split into `sync` vs. `async`, `std` vs. `#![no_std]`, and real code vs. mock trait objects.
- **Control flow welded into the compiler forces proc macros.** When `if`, `while`, `try`, and custom scoping constructs cannot be written as ordinary functions, libraries fall back on `macro_rules!` and slow procedural macros.
- **Three branching algebras where one suffices.** `bool`, `Option<T>`, and `Result<T, E>` each accumulate their own syntax (`if`, `if let`, `let else`, `?`) and dozens of overlapping combinators (`.and_then`, `.or_else`, `.unwrap_or_else`, `.ok`).
- **Accelerators and the browser live in separate languages.** Stepping onto a GPU or into WebAssembly usually means abandoning your host type system for CUDA C++, GLSL, WGSL, or glue-heavy bindings.

Glorious treats all of these as **one design problem** — and solves them inside a self-hosted compiler core of roughly 41,000 lines of Glorious code (`compiler/front/` + `compiler/stage2/`) whose Core IR operational semantics are machine-checked in Lean 4 (`Glorious/Formal/`).

> **Coming from Rust, Zig, or CUDA?**
> - **From Rust:** You keep zero-cost abstractions, algebraic data types, traits, and borrow checking, and gain true linear types (`Use<[1, 1]>`), zero-color algebraic effects (no `async fn`, no `Pin`), real variadic tuples (`Spread`), effect-checked `comptime`, and direct GPU/WASM backends — with no proc-macro compile tax.
> - **From Zig:** You get pure, effect-checked `comptime` blocks and value specialization alongside full memory safety, borrow checking, linear resource tracking, and built-in reflection — without manual allocator plumbing in every signature.
> - **From CUDA:** You write `#[gpu_kernel]` functions in the same language as your host code, with linear deadlock-free block/warp phase tokens (`BlockToken<P>`), typestate shared-memory views (`SmemView<T, Dirty/Ready>`), warp-aggregated GPU allocators, bidirectional hostcalls, and a CPU-only PTX/occupancy profiler (`glorious-gpu-inspect`).

---

## Bootstrapping and Installing

Glorious bootstraps from a frozen, SHA-256-verified C99 seed with **zero external language dependencies** — you only need a standard C99 compiler (`cc` or `clang`) and `ar`.

```bash
# Clone and run the 5-stage zero-Lean C99 bootstrap
sh compiler/bootstrap/bootstrap.sh
```

Here is what `compiler/bootstrap/bootstrap.sh` executes:

1. **Stage 0 (C99 seed):** Fetches and SHA-256-verifies `gloriousc.c.gz` and `glorious_rt.c.gz` (pinned in `bootstrap/seed.env`) and compiles `gloriousc-stage0` with `$CC -std=c99 -O1` plus `runtime/switch.S`.
2. **Native Runtime:** Compiles `runtime/rt.glorious` to LLVM bitcode via Stage 0, assembles `runtime/switch.S`, and archives `compiler/runtime/libglorious_rt.a`.
3. **Stage 1 `gloriousc`:** Compiles the pure self-hosted compiler (`compiler/gloriousc.glorious`) to a native LLVM binary.
4. **Stage 1 `glorious2`:** Compiles the full multi-backend driver (`compiler/glorious2.glorious`).
5. **Stage 2 Fixed-Point Check:** Recompiles `gloriousc` using Stage 1 `glorious2` and asserts with `cmp` that Stage 1 and Stage 2 emit **bit-for-bit identical Core IR**.

The resulting compiler binaries live in `build/bootstrap/glorious2` and `build/bootstrap/gloriousc`. Add `build/bootstrap` to your `PATH`, or invoke them directly.

To build the project manager (`glorious-build`) and developer tools (`glorious-fmt`, `glorious-doc`, `glorious-lsp`, `glorious-gpu-inspect`, `glorious-bindgen`, `glorious-patch`), compile their respective entry points under `tools/` with `glorious2 native`:

```bash
build/bootstrap/glorious2 native packages/tools/build/main.glorious -o build/glorious-build
build/bootstrap/glorious2 native packages/tools/gpu_inspect/main.glorious -o build/glorious-gpu-inspect
build/bootstrap/glorious2 native packages/tools/bindgen/main.glorious -o build/glorious-bindgen
```

---

## Your First Program: Hello World

Create a file called `hello.glorious` (or inspect `book/examples/ch01_hello.glorious`):

```glorious
// book/examples/ch01_hello.glorious

fn greet(target: &str) -> String {
    str_cat(("Hello, ", target, "!"))
}

fn main() / {Console} {
    let msg = greet("Glorious");
    say(msg);
    say(str_cat(("2 + 2 = ", format(&(2 + 2)))))
}
```

Compile and run it with `glorious2`:

```bash
glorious2 native hello.glorious -o ./hello --stats
./hello
```

Output:

```text
Hello, Glorious!
2 + 2 = 4
```

Look closely at five details already visible in ten lines of code:

1. **Explicit effect rows (`/ {Console}`):** `greet` has no `/` clause, so the compiler proves it is *pure* (`/ {}`). `main` performs console output, so its signature declares `/ {Console}`. The runtime automatically wraps `main` in the prelude's `run_main` handler for `Console`.
2. **Prelude printing (`say`, `say_debug`, `print`):** `say` prints any `Display` value followed by a newline, `say_debug` prints any `Debug` value (like Rust's `println!("{:?}", v)`), and `print` prints the machine representation of any value. If you want `println(&str)` or `eprintln(&str)`, import them from `std::host`: `use std::host::{println, eprintln};`.
3. **Variadic string concatenation (`str_cat`):** `str_cat(("Hello, ", target, "!"))` uses Glorious's `Spread` tuples (Chapter 4) to stream heterogeneous parts straight into a single `String` buffer without format-string macros.
4. **Expression-oriented blocks:** The last expression in a function body without a trailing semicolon is its return value.
5. **No `main` return boilerplate:** `fn main() / {Console}` returns `()` implicitly; `fn main() -> i64` returns a process exit code.

---

## Understanding `glorious2` vs. `glorious-build`

Glorious separates the single-file/multi-backend compiler driver (`glorious2`) from the workspace/package build manager (`glorious-build`).

### `glorious2` — Direct Compiler Driver

```text
glorious2 <mode> FILE.glorious [-o OUT] [OPTIONS]
```

| Mode | Output | Use Case |
|---|---|---|
| `check` | None (exit status + diagnostics) | Fast type, effect, and linearity verification |
| `core` | Glorious Core IR (`.core`) | Inspecting monomorphized, Lean-verified Core IR |
| `ssa` | Stage-2 SSA IR | Inspecting optimizations, inlining, BCE, SROA |
| `ir` | LLVM 22 bitcode (`.bc`) | Feeding custom LLVM passes or inspecting IR |
| `c` | Portable C99 (`.c`) | Bootstrapping, ASan/UBSan fuzzing, unusual hosts |
| `x86` | Native x86-64 ELF `.o` | Millisecond direct codegen (no LLVM) |
| `native` | Linked native executable / `.so` | Production builds (LLVM default; `GLORIOUS_BACKEND=x86` for direct x86-64) |
| `ptx` | NVIDIA PTX text (`--sm sm_86`) | CUDA GPU kernels (`sm_80`..`sm_120a`) |
| `spirv` | Vulkan SPIR-V 1.5 binary | Cross-vendor Vulkan compute/graphics shaders |
| `wgsl` | WebGPU WGSL text | Browser and wgpu compute shaders |
| `wasm` | WebAssembly 1.0 / WASI `.wasm` | Standalone WASI binaries or zero-import `--lib` modules |

Useful flags include `-g` / `--debug` (DWARF v4 debug info), `--target TRIPLE` (cross-compilation), `--shared` (shared library), `--lib` (library without `main`), `--library DIR` (override stdlib path), and `--stats` (phase timings).

### `glorious-build` — Packages, Workspaces, and Workflows

For multi-file projects, initialize a workspace or binary package:

```bash
glorious-build new myapp
cd myapp
glorious-build run
glorious-build test
```

A minimal `Glorious.toml` looks like:

```toml
[package]
name = "myapp"
version = "0.1.0"
entry = "src/main.glorious"

[profile.release]
opt-level = 3
lto = "thin"
```

`glorious-build` also handles workspaces (`[workspace]`), reproducible lockfiles (`Glorious.lock` with `--locked`, `--offline`, `--frozen`), formatting (`glorious-build fmt --check`), HTML/Markdown documentation (`glorious-build doc`), target discovery (`glorious-build targets`), and signed Android APKs (`glorious-build android build`). We cover the full tooling suite in Chapters 15 and 18.

---

## Reading Ariadne Diagnostics

Glorious's front end (`compiler/front/`) uses lossless concrete syntax trees with **multi-error parser recovery** and an Ariadne-style Unicode renderer (`compiler/front/render/`). Rather than bailing out at the first typo, the compiler recovers inside structs, `impl` blocks, statements, and expressions, reporting structured error codes:

- `E0001` — syntax errors (with recovery)
- `E0100` / `E0101` — unresolved names and typos (with Damerau-Levenshtein `"did you mean ...?"` suggestions for locals, functions, types, struct fields, enum variants, and methods)
- `E0200` / `E0201` — type and trait mismatches
- `E0202` — unhandled or missing algebraic effects (with exact signature hints)
- `E0300` / `E0301` — quantitative ownership, linearity, and borrow violations

For example, forgetting to declare an effect on a helper function produces:

```text
error[E0202]: unhandled effect `Console` in `announce`
  ╭─[hello.glorious:4:5]
  │
4 │     say("working")
  │     ^^^^^^^^^^^^^^ performs `Console`
  │
  ├─ help: add `/ {Console}` to the signature of `announce`
  ╰─
```

And moving a linear `Use<[1, 1]>` resource twice points to *both* sites with secondary spans (`first moved/used at` and `used again here`).

---

## Common Pitfalls on Day One

1. **Parentheses are required on `if`, `match`, and `while`.** Because `if(cond) { ... }`, `match(val) { ... }`, and `while({ cond }) { ... }` are ordinary functions in the prelude — not grammar keywords — omitting the parentheses is a syntax error.
2. **`while` takes a block condition.** Write `while({ i < 10 }) { i = i + 1 }`, not `while(i < 10)`. Without the braces, `i < 10` would be evaluated eagerly once before calling `while`.
3. **Passing `&String` to `&str`.** Pass `s.as_str()` (or `String::as_str(&s)`) when a function explicitly takes `&str` rather than a generic parameter.
4. **Pure by default.** If a helper calls `say(...)` or touches files/sockets, add `/ {Console}` (or the relevant effect row) to its signature — or pass `/ e` when it is effect-polymorphic.

Next, Chapter 2 introduces Glorious's types, pattern matching, and the unified control-flow algebra that replaces separate `bool`, `Option`, and `Result` worlds.
