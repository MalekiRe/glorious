# Glorious

If you've written serious Rust, you know the feeling.

You start with a clean function — say, transferring money inside a database transaction. First you realize Rust's `Drop` can't return an error, can't take arguments, and can't do async I/O. If someone hits an early `return` before `tx.commit()`, the compiler quietly shrugs and drops the transaction on the floor. Fine — you slap `#[must_use]` on it and pray nobody ignores the warning.

Then you need to touch the network inside that function. Suddenly `async` infects every caller all the way up to `main`, `Pin<&mut Self>` shows up uninvited, your tests need three trait objects just to mock a clock, and your crate splits into `std` vs `#![no_std]` and sync vs async worlds. Half an hour later you're wrestling `if let` vs `let else` vs `.and_then().or_else().unwrap_or_else()`, staring at a 12-tuple `macro_rules!` hack, writing a second language (CUDA/GLSL/WGSL) to touch the GPU, and waiting two minutes for a rebuild to tell you a lifetime was wrong.

**None of these are separate problems.** They're all symptoms of stopping halfway.

**Glorious** is a compiled, self-hosted systems, GPU, and WebAssembly language built by asking: *what happens if you finish the ideas Rust started — and keep the entire compiler small enough to hold in your head?*

> **New here?** Read **[The Glorious Programming Language Book](book/SUMMARY.md)** for a complete tour from first program to GPU megakernels, live hotpatching, and browser WASM.

---

## Everything Built Into Glorious

Glorious ships as a cohesive, self-hosted compiler and toolchain (**~38k LOC** for the entire multi-backend compiler core):

### Language & Type System
- **True Linear Ownership (`Use<[1, 1]>`)** — resources that *must* be consumed exactly once on every path (leak-proof DB transactions, GPU barriers, VRAM allocations, async `Task<T>`, linear `MaybeUninit<T>`, and strictly `unsafe` `std::mem::forget`).
- **Algebraic Effects & Zero-Color Async** — one effect system replaces `async`/`await`, `Pin`, `#![no_std]` splits, and mock trait objects; backed by a real Linux `epoll`/`timerfd`/`eventfd` reactor (`std::reactor`) and multi-threaded work-stealing `run_pool` (**3.96×** speedup on 4 cores).
- **Effect-Checked `comptime`** — pure `comptime { ... }` blocks, `comptime` value specialization with dead-branch elimination, and zero-macro structural metaprogramming (`for_fields`, `for_fields_mut`, `unroll`, `comptime_assert`, `size_of`/`align_of`).
- **Control Flow as Ordinary Library Functions (`if`, `return`, `break`, `continue`, `@labels`)** — `if`, `else`, `when`, `while`, `for_n`, `loop`, `break`, `continue`, `return`, and `break_at` are all ordinary prelude functions (not compiler-hardcoded keywords), powered by zero-cost trailing blocks, first-class labels (`@fn`, `@lbl`, `L: Label<T>`), and `LoopControl` effects — so you write custom early-exit guards, scoped builders, and `?`-style helpers without a single proc macro.
- **Unified `Bool`/`Option`/`Result` & Variadic `Spread` Tuples** — `Bool` and `Option<T>` are just `Result<(), ()>` and `Result<T, ()>`, collapsing 40 combinators into one 5-operator algebra (`if`/`else`/`and`/`or`/`not`) that shares linear values across mutually exclusive branches; plus true variadic `(H, ..R)` tuples eliminating 1..12-tuple `macro_rules!`.
- **Built-In Privacy-Respecting Reflection (`std::reflect`)** — zero-derive `type_info<T>()`, `describe(&v)`, and checked `set_field` on every struct/enum, plus `unsafe` unchecked inspection for devtools.
- **Core Semantics Proved Sound in Lean 4** — machine-checked progress, preservation, linearity, borrows, concurrency, and memory layout proofs in [`Glorious/Formal/`](Glorious/Formal/).

### First-Class GPU, SIMD & Data-Oriented Computing
- **Direct Multi-Target GPU Compiler (`PTX`, `SPIR-V`, `WGSL`)** — compile `#[gpu_kernel]` / `#[spirv_compute]` / `#[spirv_vertex]` / `#[spirv_fragment]` kernels directly from Glorious SSA to NVIDIA PTX (`sm_80..sm_120a` Blackwell, including `tcgen05` / TMA warp-specialization), Vulkan SPIR-V 1.5, and WebGPU WGSL with static SMEM & subset diagnostics.
- **Type-Level Fast Math & Precision Codegen Attributes** — zero-cost `FastF32` / `FastF64` types (`std::num`) plus `#[fast_math]`, `#[ftz]` (flush-to-zero), launch-bound `.maxntid`/`.minnctapersm`, and `#[inline(always|never)]` (emitting PTX `.pragma "noinline"`, hardware `fma.rn` / `.approx` SFU ops, and 0-byte `.local` register discipline) — without globally turning on `-ffast-math`.
- **Safe-by-Default `std::gpu`** — linear `BlockToken<P>`/`WarpToken<P>` deadlock-free phase barriers, typestate `SmemView<T, Dirty/Ready>` & `SmemTile2D`, bank-conflict-aware `SmemArena`, and bounds-checked `GpuSlice`/`GpuMutSlice` (raw unchecked intrinsics isolated behind `unsafe`).
- **GPU-Native Allocators & Live `std` on the GPU (`std::gpu_alloc`, `std::gpu_hostcall`)** — warp-aggregated `GpuArena` (5-shuffle ballot prefix sum, 32× fewer L2 atomics), SM-sharded lock-free 7-class `GpuSlab` (`32B..4096B`), register-only `GpuString`/`GpuVec<T>`, and a VectorWare-style pinned zero-copy `HostcallServer` over PTX `.sys` coherence forwarding live GPU `println`, `Clock`, `Random`, and `FS` straight into Glorious host effect handlers.
- **Unified CPU + GPU SIMD (`std::simd`)** — flat register-value `F32x4`, `F32x8`, `F64x4`, `I32x4`, `U32x4`, `F16x2`, `Bf16x2`, `I8x4`, and `Mask4`/`Mask8` lowering to AVX2/FMA3 on CPU and `ld.global.v4.f32`/`fma.rn.f16x2`/`dp4a` on GPU.
- **Compile-Time `SoaVec<T>` & Linear `GpuSoa<T>` (`std::soa`)** — automatic Struct-of-Arrays from normal structs via `comptime` + `for_fields`: 64B AVX2-aligned CPU columns (`SoaVec<T>`) and 256B warp-coalesced linear VRAM columns (`GpuSoa<T>`) with per-column zero-transpose DMA.
- **GPU Kernel Profiler & Occupancy Inspector (`glorious-gpu-inspect`)** — static PTX/SSA `.local` spill, 32-bank SMEM conflict, uncoalesced global load, and divergent barrier diagnostics rendered with Ariadne source spans, multi-arch occupancy (`sm_80..sm_120a`), optional `ptxas -v` SASS overlay, `--json`, and CI gates (`--check-no-spills`, `--min-occupancy`).

### Everywhere Compilation, Live Hotpatching & Interop
- **Zero-Overhead Live Binary Hotpatching (`glorious-patch`)** — hot-patch *normal* running binaries with **no `--hot` dev mode** (0-cycle 5-byte NOP prologues + 0-RAM `SHT_NOTE` metadata), supporting live function replacement, inlined-callee expansion, multi-level rollback, live struct reorder/field addition, in-place enum growth, and static effect/ABI safety gates.
- **First-Class WebAssembly (`wasm32`/`WASI`) & `std` in the Browser (`std::wasm`, `std::browser`)** — direct WebAssembly 1.0 + on-demand `wasi_snapshot_preview1` (zero-import `{}` `--lib` modules, embedded `"glorious.bindgen"` custom section + `.mjs`/`.d.ts` glue), plus `run_browser_host` forwarding `Console`, `Clock`, `Random`, `FS`/OPFS, `Fetch`, `Storage`, `DOM`, and WebGPU WGSL dispatch over WASM↔JS.
- **Zero-Config Cross-Compilation & Multi-ABI Android APKs** — `--target` for `aarch64-linux-gnu`, static `x86_64`/`aarch64` `musl`, Windows PE32+, macOS Mach-O, `wasm32-wasi`, and signed multi-ABI fat Android APKs (`arm64-v8a` + `x86_64`) via `glorious-build android`.
- **Zero-Boilerplate C Header Importer (`glorious-bindgen`)** — pure-Glorious Clang AST + `#define` importer emitting layout-verified (`comptime_assert(size_of/align_of)`) `extern "C"` bindings straight from C headers (`math.h`, `zlib.h`, `time.h`, custom C libraries).
- **Hardware Systems Intrinsics (`std::atomic`, `ptr`, `mem`, `hint`, `bits`)** — hardware atomics/fences, volatile & UB-free unaligned pointer ops, linear `MaybeUninit<T>`, `black_box`/`spin_loop`/`prefetch`, and 128-bit widening bit math.
- **Zero-Overhead Sandboxed Modding VM (`glorious-vm`)** — native code and sandboxed `.gbc` bytecode share the exact same types, layouts, and capability-sandboxed effect ABI.

### Production Compiler & DevTools Experience
- **Fast Native Codegen & Full DWARF Debugging (`-g`)** — LLVM 22 bitcode backend (**4.25% faster than `rustc -O`** on our systems benchmark suite) with `gdb`-verified DWARF v4 debug info, plus a millisecond native x86-64 ELF backend, C99 seed backend, and 3-way differential fuzzer (`LLVM` vs `x86` vs `C99`).
- **Ariadne-Style Diagnostics & Parser Recovery** — multi-error recovery, Damerau-Levenshtein "did you mean" suggestions, secondary spans for types/effects/linear moves, and Unicode/ANSI rendering.
- **Complete Toolchain** — `glorious-build` (workspaces, `test`, `tree`, `fmt`, `doc`, `--locked`/`--offline`/`--frozen`), `glorious-lsp` (hover docs, completion, signature help, inlay hints, type definition, fuzzy workspace symbols), `glorious-fmt`, and `glorious-doc`.

### Standard Library & Libraries Written in Glorious
- **Pure-Glorious Standard Library ([`library/std/`](library/std/), ~70 modules):**
  - *Core & Data:* `vec`, `slice`, `map`, `set`, `hash`, `collections`, `boxed`, `bytes`, `text`, `fmt`, `parse`, `json`, `graph`, `iter`, `stream`, `generator`, `diagnostic`, `fingerprint`.
  - *OS & Concurrency:* `reactor` (`epoll`/`timerfd`/`eventfd`), `task` (`run_pool`, linear `Task<T>`), `thread`, `net`, `io`, `fs`, `path`, `env`, `process`, `time`, `random`, `host`, `budget`.
  - *GPU, SIMD & Systems:* `simd`, `soa`, `gpu`, `gpu_alloc`, `gpu_hostcall`, `cuda`, `vulkan`, `atomic`, `ptr`, `mem`, `hint`, `bits`, `ffi`, `comptime`, `reflect`, `wasm`, `browser`, `android`, `hot`.
- **Ecosystem & Showcase Libraries Written in Glorious:**
  - **[Covey ECS](covey/):** Statically typed Entity Component System where unregistered components, query aliasing, parallel read/write conflicts, and invalid `OneToMany`/`OneToOne`/`ManyToMany` relation joins are compile errors — with time-travel debugging and a live MCP server.
  - **Self-Hosted Compiler & Full Toolchain ([`tools/`](tools/), [`runtime/`](runtime/), [`vm/`](vm/)):** The compiler, native runtime (`libglorious_rt.a`), build system, LSP, formatter, doc generator, live hotpatcher, GPU profiler, C bindgen, and sandboxed bytecode VM — all written in Glorious itself.
  - **Real-World GPU & Runtime Workloads:** GPU-accelerated symbolic regression (BEAGLE / Feynman-100 using Glorious PTX + AVX2 SIMD) and parallel interaction-net / UI apps built directly in Glorious.

---

## 1. Finish Ownership: Values That *Must* Be Used

Rust's ownership system is **affine (`[0, 1]`)**, not linear. It guarantees you use a resource *at most* once — never *at least* once. You can leak a transaction, forget to close a file that needs to flush, or abandon a GPU barrier on an early return, and Rust calls it memory-safe.

Glorious generalizes ownership to quantitative multiplicities:
- `Use<[0, *]>` — freely copyable & droppable
- `Use<[0, 1]>` — affine (used at most once; types with `Drop`, like `Vec` and `String`)
- **`Use<[1, 1]>` — linear (must be consumed *exactly once* on every control-flow path)**

In Rust, forgetting `tx.commit()` on an early exit compiles without a peep:

```rust
// Rust: compiles! `tx` is silently dropped, and Drop cannot fail or take args.
fn transfer(db: &mut Db, amount: u64) -> Result<(), DbErr> {
    let tx = db.begin()?;
    tx.debit(amount)?;
    if amount > 10_000 {
        return Ok(());
    }
    tx.commit()
}
```

In Glorious, mark `TxToken` as linear with `impl Use<[1, 1]> for TxToken {}`. Forgetting to consume it isn't a lint — **it's a compile error**:

```rust
// Glorious
struct TxToken { id: usize }
impl Use<[1, 1]> for TxToken {}

fn commit(tx: TxToken) -> Result<(), DbErr> / {Db} { ... }
fn rollback(tx: TxToken) / {Db} { ... }

fn transfer(amount: u64) -> Result<(), DbErr> / {Db} {
    let tx = begin() else { e => return(Err(e), @transfer) };

    when(amount > 10_000) {
        // Omit `rollback(tx)` and the compiler rejects the function:
        // "`tx` is linear [1, 1] and was not used."
        rollback(tx);
        return(Ok(()), @transfer)
    };

    commit(tx)
}
```

Transactions, effectful file closes, lock handoffs, VRAM buffers (`GpuArena`, `GpuSlab`, `GpuSoa`), async `Task<T>` handles, `MaybeUninit<T>`, and GPU synchronization tickets (`BlockToken<P>`, `WarpToken<P>`) become **protocol-safe by construction** — and generic functions stay linear-polymorphic with `where T: Use<[1, 1]>`.

---

## 2. Linear Cleanup Needs Effects — Which Kills `async` Coloring Too

Once resources have real finishing operations (`commit`, `close`, `flush`), cleanup needs to *do things* — I/O, logging, suspension, failure. In Rust, that's where everything fractures: `async fn` colors your entire call stack, `Pin<&mut Self>` leaks into user APIs, bare-metal/GPU/browser code bifurcate into `#![no_std]`, and testing requires threading mock trait objects through every signature.

Glorious solves all four with **one mechanism: algebraic effects**.

- Pure functions declare `/ {}`.
- Effect-polymorphic helpers carry `/ {| e}` — write `for_n`, `when`, or `with_scope` *once*, and it works identically for pure code, I/O code, Linux `epoll` async concurrency, GPU hostcalls, and Browser WASM. Zero function coloring. Zero `Pin`.
- `Console`, `FileRead`/`FileWrite`, `Net`, `Clock`, `Spawn`, and even **`LoopControl` (`break` / `continue`)** are ordinary effects.
- Common handlers that resume directly compile straight to normal function calls with **zero heap allocation**.

```rust
// Glorious
effect Emit {
    line(String) -> ()
}

fn emit_stub(name: &str) / {Emit} {
    line(format("define void @{}() {", name));
    line(String::from("  ret void\n}"))
}

fn collect<T, e: EffectRow>(body: fn() -> T / {Emit | e}) -> (T, Vec<String>) / {| e} {
    let mut out = Vec::new();
    let result = handle(body()) {
        line(text, k) => {
            out.push(text);
            k(())
        }
    };
    (result, out)
}
```

Want deterministic unit tests for filesystem, network, or clock code? Wrap `main()` in a 10-line in-memory `handle`. Want the exact same code running concurrently on `epoll` + a work-stealing thread pool, inside a GPU kernel via `HostcallServer`, or in a web browser via `run_browser_host`? **Swap the handler at the edge.**

---

## 3. When Control Flow Is Just Library Code, Proc Macros Disappear

In Rust, control flow is welded into the compiler. Want a custom scoping construct, a clean early-exit guard, or a small DSL? Enjoy writing `macro_rules!` or 500 lines of `syn`/`quote` proc macros — and paying the compile-time tax on every build.

In Glorious, **`if`, `else`, `and`, `or`, `not`, `when`, `while`, `for_n`, `loop`, `break`, `continue`, `return`, and `break_at` are all ordinary functions in the prelude**. Combined with **effect-checked `comptime`**, three small features make library code look and run like built-in syntax:

- **Trailing blocks** (`when(c) { ... }`, `branch(c) { then } { else }`, `for_fields(&x) { name, val => ... }`) — zero-cost closures with no heap allocation.
- **First-class custom operators** (`infixl`, `infixr`, `prefix`, `coerce`).
- **First-class zero-cost labels (`@fn`, `@lbl`, `L: Label<T>`)** — every function has an implicit label `@fn_name`, `@lbl { ... }` creates a scoped label, and generic helpers taking `L: Label<T>` compile straight to a direct jump while still running every cleanup in scope.

Here's your own `?` operator, your own early-return guard, and a leak-proof syntax-tree node builder — zero macros:

```rust
// Glorious
fn ret_if<T, L>(cond: Bool, val: T, out: L)
where L: Label<T>, T: Use<[1, 1]> {
    when(cond) { return(val, out) }
}

fn try_or<T, E, R, L>(res: Result<T, E>, out: L) -> T
where L: Label<Result<R, E>>, T: Use<[1, 1]>, E: Use<[1, 1]> {
    res else { e => return(Err(e), out) }
}

fn node<R, F, e: EffectRow>(p: &mut Parser, kind: Kind, body: F) -> R / {| e}
where F: Fn<(&mut Parser,), Output = R, Effects = {| e}> {
    let mark = start(p);
    let out = body(p);
    finish(p, mark, kind);
    out
}

fn parse_fn(p: &mut Parser) -> Result<FnAst, ParseErr> {
    ret_if(not(at_kw(p, "fn")), Ok(empty_fn()), @parse_fn);

    node(p, Kind::Fn) { p =>
        let sig = try_or(parse_sig(p), @parse_fn);
        let body = try_or(parse_block(p), @parse_fn);
        Ok(FnAst { sig, body })
    }
}
```

When we refactored Glorious's own parser using these exact patterns, it shrank from **3,786 → 2,022 lines (−46.6%)** and actually got *faster*.

---

## 4. Once `if` and `else` Are Functions, Booleans Disappear

Rust maintains three parallel branching universes: `bool` (`if`, `&&`, `||`), `Option<T>` (`if let`, `let else`, `.map`, `.and_then`, `.or_else`, `.unwrap_or_else`, `.ok_or`), and `Result<T, E>` (all the same combinators again, plus `.ok()`, `.map_err()`, and `?`).

Inspired by *"Imagining a Language without Booleans"*, Glorious collapses all three into a single definition in [`library/prelude/core.glorious`](library/prelude/core.glorious):

```rust
// Glorious
enum Result<T, E> { Ok(T), Err(E) }

type Option<T> = Result<T, ()>;
type Bool      = Result<(), ()>;
```

Five operators (`if`, `else`, `and`, `or`, `not`, plus `when`, `is`, and automatic `Result` → `Option` coercion) replace Rust's entire 40-method combinator zoo — and mutually exclusive branches can even **share linear values** without fighting the borrow checker.

Compare Rust's combinator soup:

```rust
// Rust
let port = env_port()
    .and_then(|s| parse_u16(&s).ok())
    .or_else(|| config.default_port())
    .unwrap_or_else(|| 8080);

if let Some(user) = lookup(id) {
    greet(user);
}
```

Against Glorious:

```rust
// Glorious
let port = env_port()
    and { s => parse_u16(s) }
    or { config.default_port() }
    else { 8080 };

when(lookup(id)) { user =>
    greet(user)
};

// Mutually exclusive branches sharing a linear value `tx`:
let res = if(is_vip) { commit_fast(tx) }
    or { if(is_valid) { commit(tx) } }
    else { rollback(tx) };
```

One algebra for `Bool`, `Option`, and `Result`. No `unwrap_or_else`, no `and_then`, no `or_else`, no `if let`, no `let else`, no `.ok()`.

---

## 5. Real Variadic Generics: Goodbye 1..12-Tuple Macro Hacks

In Rust, implementing a trait for tuples means writing a `macro_rules!` that stamps out 12 copy-pasted impls and breaks the moment someone passes a 13-element tuple.

Glorious has first-class variadic **`Spread` tuples `(H, ..R)`** with `spread_split`, `spread_cons`, and `spread_call`:

```rust
// Glorious
trait IrPart {
    fn push_ir(Self, out: &mut String);
}

impl IrPart for () {
    fn push_ir(_: (), _: &mut String) {}
}

impl<H, ..R> IrPart for (H, ..R)
where H: IrPart, R: IrPart, R: Spread {
    fn push_ir(parts: (H, ..R), out: &mut String) {
        let (head, rest) = spread_split(parts);
        IrPart::push_ir(head, out);
        IrPart::push_ir(rest, out)
    }
}

// Stream any arity straight into a buffer with zero intermediate Strings:
ir(s, ("%", dst, " = add i64 ", lhs, ", ", rhs));
```

Using this exact streaming `IrPart` DSL inside our own LLVM backend deleted **1,624 lines** of string-concatenation chains and sped up IR emission by **~15%**.

---

## 6. Built-In, Privacy-Respecting Reflection & `comptime`

In Rust, compile-time reflection (`type_info`) is still an incomplete nightly experiment — so in practice you're stuck pulling in proc-macro crates, sprinkling `#[derive(Debug, Reflect, Serialize)]` across every type, and losing reflection the moment a third-party type forgot the attribute.

Glorious combines built-in reflection (`std::reflect`) with effect-checked **`comptime`** (`std::comptime`):
- Safe `type_info<T>()`, `describe(&v)`, and range-checked `set_field(&mut v, "value", "200")` work out of the box on **every struct and enum** with **zero derives** and **strict privacy enforcement** — private types and private fields stay opaque to safe code, while devtools can opt into `unsafe { describe_unchecked(&v) }`.
- Pure `comptime { ... }` blocks, `comptime` value specialization, and trailing-block `for_fields` / `for_fields_mut` / `unroll` power zero-overhead generic code — including `SoaVec<T>` / `GpuSoa<T>` Struct-of-Arrays layouts and `glorious-bindgen --verify-layout` C ABI assertions — with **zero runtime reflection overhead in SSA**.

---

## 7. Zero-Overhead Modding & Live Binary Hotpatching

In Rust, adding user modding or live hot-reload means either bolting on a second scripting language (Lua, Rhai, WebAssembly) or compiling special dev-mode wrapper shims.

Glorious gives you **both** natively:
- **Zero-Overhead Live Binary Hotpatching (`glorious-patch`):** Normal native x86-64 binaries carry 0-cycle 5-byte NOP prologues and 0-RAM `SHT_NOTE` semantic metadata — so you can hot-patch a running process (`v1 → v2 → v3`), expand inlined callees, roll back live, reorder/extend structs, and add enum variants **without a `--hot` flag**, guarded by static ABI/effect/FFI safety checks.
- **Zero-Overhead Native ↔ Sandboxed VM Interop (`glorious-vm`):** Native LLVM code and sandboxed `.gbc` bytecode share the exact same types, memory layouts, and capability-sandboxed algebraic effect ABI — mods can't touch any OS resource the host doesn't explicitly handle, and can be ahead-of-time compiled to native code without changing a line.

---

## 8. Core Semantics Proved Sound in Lean 4 — Not "Formalization Coming Soon"

Rust shipped 1.0 in 2015 and is still working out Stacked/Tree Borrows and MiniRust a decade later.

Glorious ships with a machine-checked **Lean 4 formalization** in [`Glorious/Formal/`](Glorious/Formal/) proving specific properties directly over **Glorious Core's operational semantics** (the verified IR boundary):
- [`Soundness.lean`](Glorious/Formal/Soundness.lean) & [`Typing.lean`](Glorious/Formal/Typing.lean) — Core progress & preservation
- [`Ownership.lean`](Glorious/Formal/Ownership.lean) — quantitative linearity (linear values are never duplicated or discarded) and one-shot continuation safety
- [`Borrows.lean`](Glorious/Formal/Borrows.lean) — Core borrow & loan safety
- [`Concurrency.lean`](Glorious/Formal/Concurrency.lean) — structured concurrency & cancellation
- [`Layout.lean`](Glorious/Formal/Layout.lean) — memory layout soundness

*(Trusted boundary: these proofs cover Glorious Core IR semantics and its static checkers; extending formal verification into the surface elaborator and backend passes is ongoing work.)*

---

## 9. Small Enough to Hold in Your Head, Fast Enough to Flow

`rustc` is over 600,000 lines of code. Glorious dogfoods every feature above so its entire self-hosted multi-backend compiler stays tiny, fast, and readable:

```text
  .glorious source
        │
        ▼  tools/front/ (lex → lossless CST + recovery → names → HIR → types, effects, comptime → linearity & borrows)
    Checked HIR  ──►  Ariadne diagnostics (tools/front/render/)
        │
        ▼  tools/stage2/direct/ (monomorphizing lowering & layout)
  Glorious Core IR   ◄── formally verified in Lean 4 (Glorious/Formal/)
        │
        ▼  tools/stage2/ssa/ (SSA IR + optimizer + SIMD/BCE/scalarization)
        ├──► stage2/native/ (LLVM 22 bitcode + DWARF -g, cross-compile, Android APKs)
        ├──► stage2/x86/    (millisecond native x86-64 ELF + live hotpatch metadata)
        ├──► stage2/cuda/   (NVIDIA PTX sm_80..sm_120a + .sys coherence + GPU alloc/hostcall)
        ├──► stage2/spirv/  (Vulkan SPIR-V 1.5)  &  stage2/wgsl/ (WebGPU WGSL)
        ├──► stage2/wasm/   (WebAssembly 1.0 + WASI preview1 + Browser std JS/TS glue)
        ├──► stage2/cgen/   (deterministic C99 bootstrap seed)
        └──► bytecode (.gbc) ◄── zero-overhead ──► Sandboxed VM (glorious-vm)
```

- **Self-hosted compiler core (`tools/front` + `tools/stage2` + drivers):** **~38k LOC** — covering 7 backends, `comptime`, DWARF `-g`, Ariadne diagnostics, GPU PTX/SPIR-V/WGSL, WASM/WASI, and native x86-64 hotpatch emission.
- **Full DevTools suite (`tools/build`, `lsp`, `patch`, `gpu_inspect`, `bindgen`, `fmt`, `doc`):** **~22k LOC** in pure Glorious.
- **Zero-Lean C99 bootstrap (`bootstrap/bootstrap.sh`):** frozen deterministic C99 seeds compile with any `-std=c99` compiler → build native `runtime/libglorious_rt.a` & three-stage self-hosted `gloriousc` → verify **bit-for-bit identical Core IR and LLVM bitcode** (`CORE_IDENTICAL_OK` + `BC_IDENTICAL_OK`).
- **Performance:** Wave 45 LLVM 22 codegen (scalarized `fastcc` struct ABI, FMA, speculative checked-arith if-conversion, tagless 2-variant boxes, loop BCE) runs **4.25% faster than `rustc -O`** (**8.08% faster than `rustc -O` with overflow checks**) across our systems benchmark suite.

---

## Built with Glorious: Covey ECS

In [`covey/`](covey/), we also built **Covey** — a statically typed Entity Component System where the entire application (component columns, resources, typed relations, queries, parallel groups, and async task envelopes) is a single static type.

Unregistered components or resources, query aliasing, parallel write/read conflicts, immutable writes, conflicting `OneOf` bundles, invalid relation joins, and out-of-envelope remote bridges are all **compile errors** (verified by 28 compile-fail tests) rather than runtime panics — with zero `TypeId` hash lookups, arbitrary tuple arity, built-in `OneToMany`/`OneToOne`/`ManyToMany` relation joins, time-travel debugging, and a live MCP server.

See [covey/README.md](covey/README.md) for a factual comparison with Bevy ECS.

---

## Quick Start

```bash
# 1. Bootstrap the self-hosted compiler from pure C99 (no Lean or prebuilt binaries needed):
sh bootstrap/bootstrap.sh

# 2. Compile and run a native executable (with optional -g DWARF debug info):
build/bootstrap/glorious2 native -g path/to/program.glorious -o /tmp/program --stats
/tmp/program

# 3. Compile to WebAssembly / WASI or cross-compile / build an Android APK:
build/bootstrap/glorious2 wasm path/to/program.glorious -o /tmp/program.wasm
glorious-build build --target aarch64-linux-musl
glorious-build android build

# 4. Inspect @gpu kernels for spills, bank conflicts, and occupancy (CPU-only):
glorious-gpu-inspect path/to/kernels.glorious --arch sm_86 --check-no-spills

# 5. Generate layout-verified Glorious bindings from any C header:
glorious-bindgen /usr/include/zlib.h --link z --verify-layout -o zlib.glorious

# 6. Hot-patch a live running binary (no --hot build flag needed):
glorious-patch --pid <PID> --old v1.glorious --new v2.glorious

# 7. (Optional) Verify the Lean 4 Core soundness proofs:
lake build
```

---

## Roadmap

- **End-to-End Backend Verification in Lean 4:** Extend the Lean 4 ownership proofs down into the native SSA optimization passes and closure-memory management.
- **Additional GPU & Mobile Targets:** Native Apple Metal (`AIR`/MSL) and AMD ROCm (`AMDGCN`) backends alongside PTX, SPIR-V, and WGSL, plus live GPU kernel hot-reload in `glorious-patch`.
- **Deterministic Time-Travel Replay & Multi-Node `std::rpc`:** Effect-swappable trace recording/fault-injection (`std::replay`) and remote distributed `Spawn<T>` over TCP.
- **Ecosystem Libraries:** Pure-Glorious differentiable computing / autograd built on `comptime`, `std::simd`, `std::soa`, and safe `std::gpu`.
