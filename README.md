# Glorious

**No prior language lets users define `if`, `while`, and `return` as ordinary functions under linear ownership.** Smalltalk, Lisp, Koka, and Kotlin have library control flow, all without ownership; Rust has ownership and can't express it.

The reason is simple: **two closures can't both own the same linear value, even when only one of them runs.** Solve that — combine true linear types (`Use<[1, 1]>`), mutually exclusive linear capture sharing, first-class zero-cost labels, and algebraic effects — and `async`/`await` coloring, `Pin`, `Drop`'s blind spots, 40 `Option`/`Result` combinators, proc macros, and `#![no_std]` splits all collapse into one small, unified systems, GPU, and WebAssembly language.

> **New here?** Read **[The Glorious Programming Language Book](docs/book/SUMMARY.md)** (20 chapters + verified runnable examples), or try the **[Interactive Website & In-Browser Playground](https://malekire.github.io/glorious/)** ([Playground](https://malekire.github.io/glorious/playground/)) powered by `gloriousc.wasm` — the real self-hosted Glorious compiler running client-side in WebAssembly.

---

## At a Glance: Why Nothing Else Has This Combination

| Capability | **Glorious** | Rust | Zig | Koka | Austral |
| :--- | :---: | :---: | :---: | :---: | :---: |
| User-defined `if`, `while`, `for`, `break`, `return` under linear ownership | **Yes** | No | No | No | No |
| True linear types (`Use<[1, 1]>`) alongside affine & copy | **Yes** | Affine only | No | No | Yes |
| Algebraic effects, `.await`, & effect-scoped allocators (`with_arena`) | **Yes** | No | No | Partial | No |
| Pure `comptime`, zero-macro defaults, `#[ns::attr]` reflection & `embed_bytes` | **Yes** | Proc macros | `comptime` | No | No |
| Variadic `Spread` tuples `(H, ..R)` & unified `Bool`/`Option`/`Result` | **Yes** | No | Partial | No | No |
| Direct GPU (`PTX`/`SPIR-V`/`WGSL`), linear barriers, GPU `alloc` & `std` | **Yes** | External | Partial | No | No |
| Unified CPU+GPU SIMD (`F32x8`/`F16x2`), `FastF32`, & `SoaVec`/`GpuSoa` | **Yes** | CPU only | CPU only | No | No |
| Live binary hotpatching on `x86` binaries (`GLORIOUS_BACKEND=x86`, no `--hot` mode) | **Yes** | No | No | No | No |
| Same effectful `std` on Linux, Android, GPU (`Hostcall`), & Browser (`wasm32`) | **Yes** | No | No | No | No |
| Machine-checked Core soundness proofs (Lean 4: 631 theorems, 0 `sorry`) | **~Yes** | No | No | ~Yes | No |
| Self-hosted multi-backend compiler | **Yes** | Yes | Yes | No | No |
| Compiler size (LOC, core only, excl. stdlib & LLVM) | **~65.8k (self-hosted, 7 backends)** | ~900k–1M | ~650k | ~65k | ~14k |

---

## Tier 1 — New to the World

- **User-Defined Control Flow (`if`, `while`, `for`, `break`, `continue`, `return`, `.?`) Under True Linear Ownership:** Glorious has a tiny 5-trait compiler kernel (`Use`, `Label`, `EffectRow`, `Environment`, `RunsIn` — analogous to Rust's `Sized`/`Copy`/`Fn`). On top of those 5 primitives, `if`, `else`, `match`, `when`, `and`, `or`, `not`, `while`, `for(0..n)` / `for(0..=n)` / `for(&xs)` / `for(&mut xs)` / `for(...) else { ... }`, linear-safe `for_all`, `Yield<T>` / `gen { ... }`, `loop`, `break`, `continue`, `return`, `break_at`, and postfix `.?(@label)` are all ordinary library functions in [`library/prelude/`](library/prelude/) — not hardcoded compiler keywords, yet compiling straight to zero-overhead direct CPU and GPU loops (zero `.local` spills on PTX, `spirv-val vulkan1.2` clean). Powered by zero-cost trailing blocks, mutually exclusive linear capture sharing, first-class labels (`@fn`, `@lbl`, `L: Label<T>`), and `LoopControl` effects, you can write custom early-exit guards, scoped builders, and `?`-style helpers that are statically leak-proof — with zero proc macros.
- **One Algebra for `Bool`, `Option`, and `Result` That Shares Linear Values:** `Bool` is `Result<(), ()>` and `Option<T>` is `Result<T, ()>`, collapsing Rust's 40-method combinator zoo (`if let`, `let else`, `and_then`, `or_else`, `unwrap_or_else`, `.ok()`) into five prelude operators (`if`, `else`, `and`, `or`, `not`, plus statement-position `if(cond) { ... };` and postfix `.?(@label)`) where mutually exclusive branches safely share linear values (`tx`).
- **One Effect-Swappable `std` Across CPU, GPU, and Browser + Effect-Scoped Custom Allocators:** Effectful Glorious code runs natively on Linux/Android (`Console`, `Clock`, `Random`, `FS`, `Net`, `Spawn` via `std::host`, Linux `epoll` `std::reactor`, work-stealing `run_pool`, and postfix `.await` on linear `Task<T>`), **live inside running GPU kernels** (bidirectional pinned-memory `HostcallServer` over PTX `.sys` coherence + warp-aggregated `GpuArena` / SM-sharded `GpuSlab`), and **in the browser** (`std::browser::run_browser_host` + JS `createBrowserHost` over `wasm32`, supporting `Console`, `Clock`, `Random`, `DOM`/`Canvas`, in-memory `FS`/`Storage`, `Fetch`, `Timer`, and WebGPU WGSL dispatch directly on WASM, with a bytecode/VM emulation fallback for delimited/multi-shot fiber effects such as `generators` and `tasks` so they run on WASM without `unreachable` traps, at slower speed than native direct fibers) — just by swapping the handler at the edge. The same effect model powers **`std::alloc` effect-scoped custom allocators** (`with_arena(65536) { ... }`, `with_bump(&mut buf) { ... }`, `with_tracking_alloc { ... }`, `assert_no_leaks { ... }`) with zero extra function parameters and compile-time anti-escape safety via `where R: Use<[0, *]>`.
- **Zero-Overhead Live Binary Hotpatching (`GLORIOUS_BACKEND=x86`) + Sandboxed Reference VM:** Binaries compiled with the direct x86-64 backend (`GLORIOUS_BACKEND=x86`) carry 0-cycle 5-byte NOP prologues and 0-RAM `SHT_NOTE` (`.note.glorious.meta`) semantic metadata so `glorious-patch` hot-patches live processes (`v1 → v2 → v3`, inlined-callee expansion, rollback, live struct reorder/field addition, in-place enum growth, static effect/ABI safety gates) with **no `--hot` dev mode** — alongside `glorious-vm` ([`compiler/vm/`](compiler/vm/)), a sandboxed Rust bytecode VM and reference interpreter with capability-sandboxed algebraic effects.

## Tier 2 — Built Together for the First Time

- **True Linear Ownership (`Use<[1, 1]>`) Everywhere:** Leak-proof DB transactions, async `Task<T>` handles (with postfix `.await`), linear `MaybeUninit<T>` (with strictly `unsafe` `std::mem::forget`), linear GPU barriers (`BlockToken<P>`/`WarpToken<P>`), typestate shared memory (`SmemView<T, Dirty/Ready>`), and linear VRAM owners (`GpuArena`, `GpuSlab`, `GpuSoa<T>`).
- **Zero-Macro Comptime Defaults, Open Namespaced Tool Attributes (`#[ns::attr]`), & Asset Embedding:** One-line `impl Debug / Eq / Clone / Hash for Point {}` with zero imports and zero runtime reflection; **open namespaced tool attributes** (`#[serde::rename = "user_id"]`, `#[serde::skip]`, `#[lint::allow(GLINT001)]`, `#[verify::ensures(...)]`, `#[doc::hidden]`, `#![mytool::config(...)]`) on items, struct fields, and enum variants — keeping unqualified attributes typo-checked while exposing both external tool metadata (`front::attrs` + `glorious2 metadata <file> --json`) and **zero-overhead `comptime` attribute reflection** (`has_field_attr`, `field_attr`, `field_attr_kv`, `has_type_attr`, `variant_attr`); compile-time asset embedding (`embed_bytes` / `embed_str` + `std::comptime::{static_bytes, static_str}` for comptime-transformed `.rodata` blobs); built-in privacy-respecting `std::reflect`; and first-class `(H, ..R)` variadic `Spread` tuples.
- **Direct Multi-Target GPU + Type-Level Fast Math + Unified SIMD/SoA:** Direct SSA → NVIDIA PTX (`sm_80..sm_120a` Blackwell incl. `tcgen05`/TMA), Vulkan SPIR-V 1.5, and WebGPU WGSL; zero-cost type-level `FastF32`/`FastF64` (`std::num`) plus `#[fast_math]`, `#[ftz]`, `.maxntid`/`.minnctapersm`, and `#[inline(always|never)]` without global `-ffast-math`; flat register-value CPU+GPU SIMD (`F32x4`/`F32x8`/`F64x4`/`I32x4`/`F16x2`/`Bf16x2`/`I8x4`); and `comptime`-generated `SoaVec<T>` (64B AVX2) & `GpuSoa<T>` (256B coalesced VRAM with per-column zero-transpose DMA).
- **Lean 4 Machine-Checked Core Proofs + `glorious-verify` in a ~65.8k-LOC Self-Hosted Compiler:** 631 theorems (0 `sorry`) proving Core IR soundness offline in [`compiler/proofs/`](compiler/proofs/) (paired with an in-compiler pure-Glorious Core validator in [`compiler/stage2/formal/core_check.glorious`](compiler/stage2/formal/core_check.glorious), **0/583 genuine error-case soundness holes**, and the zero-unsafe [`glorious-verify`](packages/tools/verify/) prototype CIC kernel & certificate checker), while Stage 2 LLVM 22 codegen runs **3.91% faster geomean than `rustc -O`** (**7.89% faster** with overflow checks, **11.01% fewer instructions**) across our 31-benchmark suite ([`tests/bench/RESULTS.md`](tests/bench/RESULTS.md)).

## Tier 3 — The Production Toolchain You'd Expect

- **Targets & Backends:** LLVM 22 bitcode with full composite DWARF `-g` debug info, millisecond native x86-64 ELF, direct WebAssembly 1.0 + on-demand `wasi_snapshot_preview1` (**100% WASI parity: 86/86 byte-for-byte with native LLVM**, zero-import `{}` `--lib` + `"glorious.bindgen"` `.mjs`/`.d.ts`), zero-config cross-compilation (`aarch64`, static `musl`, Windows PE32+, macOS Mach-O), signed multi-ABI fat Android APKs (`glorious-build android`), C99 seed, and 3-way differential fuzzer (`LLVM` vs `x86` vs `C99`).
- **Diagnostics, Debugging, Profiling & Interop:** Ariadne Unicode/ANSI diagnostics with multi-error parser recovery & Damerau-Levenshtein suggestions; exact `file:line:col` runtime panics (OOB `len`/`idx`, div-by-zero, overflow) with symbolized native stack backtraces; **`glorious-gdb` / `glorious-lldb`** pretty-printers for `String`, `Vec`, `Option`, `Result`, `HashMap`, and `BTreeMap`; **`glorious-gpu-inspect`** (static PTX/SSA `.local` spill, 32-bank SMEM conflict, uncoalesced load, and divergent barrier Ariadne diagnostics + multi-arch occupancy `sm_80..sm_120a` + optional `ptxas -v` + CI gates); and **`glorious-bindgen`** (pure-Glorious Clang AST C header importer emitting `comptime_assert`-verified `extern "C"` bindings).
- **Everyday DevTools & Libraries:** **`glorious-build`** (workspaces, declarative `[native]` / `[target.<os>.native]` C/C++ sources & linker flags, portable `build.glorious` pre-build scripts, git monorepo `subdir = "..."` + auto-discovery, `#[test]`/`#[bench]` runner, `tree`, `fmt`, `doc`, `--locked`/`--offline`/`--frozen`); fast in-process **`glorious-lsp`** with `Glorious.toml` cross-package resolution + official VS Code extension ([`editors/vscode/`](editors/vscode/)) & Neovim/Zed configs ([`editors/README.md`](editors/README.md)); **`glorious-doc` v2** (`rustdoc`-quality interactive HTML with effect pills, `Use<[1, 1]>` badges, `[src]` anchors, and fuzzy `/Effect` + `linear` search); **`glorious-lint`** (`--fix` / `--diff`); **`glorious-fmt`**; **[Interactive Website & In-Browser Playground](https://malekire.github.io/glorious/)** (`gloriousc.wasm` client-side compiler + multi-target explorer); **70 pure-Glorious stdlib modules** ([`library/std/`](library/std/): `alloc`, `reactor`, `task`, `net`, `http` incl. full RFC 7540/7541 HTTP/2 & RFC 6455 WebSocket, `regex` O(n) UTF-8 PikeVM, `fs`, `json`, `simd`, `soa`, `gpu`, `gpu_alloc`, `gpu_hostcall`, `wasm`, `browser`, `android`, `comptime`, `reflect`, `atomic`, `ptr`, `mem`, `hint`, `bits`, `hot`, …); **[Covey ECS](packages/covey/)** (compile-time query/relation/parallelism verification + time-travel + MCP server); **[Glorious Iroh & QUIC v1](packages/iroh/)** (~4.3k-LOC zero-dependency RFC 9000/9001/9002 QUIC v1 + TLS 1.3 + STUN/DISCO/Relay, tested against RFC test vectors and self-to-self UDP/loopback roundtrips; external peer interop and formal cryptographic audit are not yet done); and real GPU/runtime workloads (BEAGLE Feynman-100 symbolic regression).

---

## Why This Matters (Coming from Rust)

If you've written serious Rust, you know the feeling: `Drop` can't return an error, take arguments, or do async I/O; `async` infects every caller with `Pin<&mut Self>`; testing needs mock trait objects; crates fracture across `std`/`no_std` and sync/async; and `if let`/`let else`/combinators pile up alongside 12-tuple `macro_rules!` hacks. **None of these are separate problems.** Here is how each piece works in Glorious:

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
    let tx = begin().?(@transfer);

    if(amount > 10_000) {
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
- Effect-polymorphic helpers carry `/ E` — write `for`, `when`, or `with_scope` *once*, and it works identically for pure code, I/O code, Linux `epoll` async concurrency (with ergonomic postfix `.await` on linear `Task<T>`), GPU hostcalls, and Browser WASM. Zero function coloring. Zero `Pin`.
- `Console`, `FileRead`/`FileWrite`, `Net`, `Clock`, `Spawn`, **`std::alloc`** (`with_arena`, `with_bump`, `with_tracking_alloc`, `assert_no_leaks`), **`Yield<T>` / `gen { ... }`**, and **`LoopControl` (`break` / `continue`)** are ordinary effects.
- Common handlers that resume directly compile straight to normal function calls with **zero heap allocation**.

```rust
// Glorious — Zero-color concurrency (.await) + effect-scoped custom allocators
use std::alloc::{with_arena, assert_no_leaks};
use std::task::{spawn_task};

fn fetch_and_sum(xs: &[i64]) -> i64 / {Reactor} {
    let left  = spawn_task { sum_slice(xs[0..xs.len() / 2]) };
    let right = spawn_task { sum_slice(xs[xs.len() / 2..xs.len()]) };
    left.await + right.await
}

// Scoped arena with ZERO allocator parameters & compile-time anti-escape safety (`R: Use<[0, *]>`):
let total = assert_no_leaks {
    with_arena(65536) {
        let mut buf = String::from("batch:");
        for(0..100) { i => buf += "x" };
        buf.len() as i64 // returning `String` or `Vec` here is a static compile error (E0300)!
    }
};
```

Want deterministic unit tests for filesystem, network, or clock code? Wrap `main()` in a 10-line in-memory `handle` (or `std::browser::run_browser_mock`). Want portable effectful code running concurrently on `epoll` + a work-stealing thread pool, inside a GPU kernel via `HostcallServer`, or in a web browser via `run_browser_host` & `createBrowserHost` (`Console`, `Clock`, `Random`, `DOM`/`Canvas`, in-memory `FS`/`Storage`, `Fetch`, `Timer`, and WebGPU WGSL dispatch directly on `wasm32`, with VM emulation fallback for delimited/multi-shot fiber effects such as `generators` and `tasks`)? **Swap the handler at the edge.**

---

## 3. When Control Flow Is Just Library Code, Proc Macros Disappear

In Rust, control flow is welded into the compiler. Want a custom scoping construct, a clean early-exit guard, or a small DSL? Enjoy writing `macro_rules!` or 500 lines of `syn`/`quote` proc macros — and paying the compile-time tax on every build.

Glorious has a tiny **5-trait compiler kernel** (`Use`, `Label`, `EffectRow`, `Environment`, `RunsIn` — analogous to Rust's `Sized`, `Copy`, and `Fn`). On top of those 5 primitives, **`if`, `else`, `match`, `and`, `or`, `not`, `when`, `while`, `for(0..n)` / `for(&xs)` / `for(&mut xs)` / `for_all`, `gen`, `loop`, `break`, `continue`, `return`, `break_at`, and `.?(@label)` are all ordinary library functions in [`library/prelude/`](library/prelude/)**. Combined with **effect-checked `comptime`**, three small features make library code look and run like built-in syntax:

- **Trailing blocks & unified loops/slicing** (`for(0..n) { i => ... }`, `for(0..=n)`, `for(&mut xs)`, `for(...) else { ... }`, `xs[1..4]`, `s[0..5]`, `map[&key] = val`, `for_fields(&x) { name, val => ... }`) — zero-cost closures with direct CPU/GPU lowering and zero heap allocation.
- **First-class custom operators** (`infixl`, `infixr`, `prefix`, `coerce`), plus full bitwise (`&`, `|`, `^`, `<<`, `>>`, `~`), compound assignment (`+=`..`>>=`), and 9-way `String`/`&str` `+`.
- **First-class zero-cost labels (`@fn`, `@lbl`, `L: Label<T>`)** — every function has an implicit label `@fn_name`, `@lbl { ... }` creates a scoped label, and generic helpers taking `L: Label<T>` — including the prelude's own `.?(@fn)` — compile straight to a direct jump while still running every cleanup in scope.

Here's your own early-return guard, a leak-proof syntax-tree node builder, and postfix `.?(@parse_fn)` — zero macros:

```rust
// Glorious
fn ret_if<T, L>(cond: Bool, val: T, out: L)
where L: Label<T>, T: Use<[1, 1]> {
    if(cond) { return(val, out) };
}

fn node<R, F, E: EffectRow>(p: &mut Parser, kind: Kind, body: F) -> R / E
where F: Fn<(&mut Parser,), Output = R, Effects = E> {
    let mark = start(p);
    let out = body(p);
    finish(p, mark, kind);
    out
}

fn parse_fn(p: &mut Parser) -> Result<FnAst, ParseErr> {
    ret_if(not(at_kw(p, "fn")), Ok(empty_fn()), @parse_fn);

    node(p, Kind::Fn) { p =>
        let sig = parse_sig(p).?(@parse_fn);
        let body = parse_block(p).?(@parse_fn);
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
// Glorious (from library/prelude/string.glorious, lines 2014–2038)
trait WritePart { fn write_part(Self, &mut String) -> () }

impl WritePart for () {
    fn write_part(_: (), _: &mut String) { () }
}

impl<H, ..R> WritePart for (H, ..R)
where H: WritePart, (..R): WritePart {
    fn write_part(t: (H, ..R), o: &mut String) {
        let (h, ..r) = t;
        write_part(h, o);
        write_part((..r), o)
    }
}

fn push_parts<P: WritePart>(out: &mut String, parts: P) {
    WritePart::write_part(parts, out)
}

// Stream any arity of mixed types straight into a buffer with zero intermediate Strings:
push_parts(&mut out, ("    ", dst.as_str(), " = ", lhs.as_str(), " + ", rhs.as_str(), ";\n"));
```

One recursive `Spread` impl in [`library/prelude/string.glorious`](library/prelude/string.glorious) handles arbitrary tuple arities (no hand-written 2..14-tuple boilerplate) and powers direct text emission across Glorious's own backends (such as [`compiler/stage2/wgsl/wgsl.glorious`](compiler/stage2/wgsl/wgsl.glorious) and [`compiler/stage2/x86/meta/meta.glorious`](compiler/stage2/x86/meta/meta.glorious)).

---

## 6. Zero-Macro Comptime Defaults, Open Namespaced Attributes, Reflection & Asset Embedding

In Rust, getting `#[derive(Debug, Eq, Clone, Hash)]` plus `#[serde(rename = "user_id")]` or `#[clap(short)]` pulls in heavy proc-macro crates (`syn`/`quote`) on every build, while compile-time reflection (`type_info`) remains an incomplete nightly experiment.

Glorious replaces proc macros with **effect-checked `comptime`** (`std::comptime`), **open namespaced tool attributes**, and **built-in privacy-respecting reflection** (`std::reflect`):
- **Zero-macro comptime default traits:** Write `impl Debug for Point {}`, `impl Eq for Point {}`, `impl Clone for Point {}`, and `impl Hash for Point {}` on any struct, enum, or generic — zero imports, zero derives, zero runtime reflection in LLVM IR.
- **Open namespaced tool attributes (`#[ns::attr(...)]`) + comptime field/type/variant reflection:** Unqualified attributes (`#[inline(always)]`, `#[repr(C)]`, `#[gpu_kernel]`) stay typo-checked by the compiler, while namespaced attributes (`#[serde::rename = "user_id"]`, `#[serde::skip]`, `#[lint::allow(GLINT001)]`, `#[verify::ensures(...)]`, `#[doc::hidden]`, `#![mytool::strict = true]`) are open on items, struct fields, and enum variants — queryable externally via `front::attrs` & `glorious2 metadata <file> --json`, and **inside pure `comptime` code** via `has_field_attr`, `field_attr`, `field_attr_kv`, `has_type_attr`, and `variant_attr`:

```rust
// Glorious — Rust's `#[serde(rename, skip)]` & `#[derive(Debug, Eq, Clone)]` with ZERO proc macros!
use std::comptime::{for_fields, has_field_attr, field_attr};

struct User {
    #[serde::rename = "user_id"]
    pub id: i64,
    #[serde::skip]
    pub secret: String,
    pub name: String
}
impl Debug for User {}
impl Eq for User {}
impl Clone for User {}

fn to_json<T>(val: &T) -> String {
    let mut out = String::from("{");
    let mut first = true;
    for_fields(val) { fname, fval =>
        if(not(has_field_attr::<T>(fname, "serde::skip"))) {
            if(not(first)) { out += "," };
            first = false;
            let renamed = field_attr::<T>(fname, "serde::rename");
            let key = if(renamed.len() > 0) { renamed } else { fname };
            push_parts(&mut out, ("\"", key, "\":", format(fval).as_str()))
        };
    };
    out += "}";
    out
}
```

- **Compile-time asset embedding:** `embed_bytes("assets/logo.png") -> &'static [u8]` and `embed_str("schema.sql") -> &'static str` bake files straight into `.rodata` — and pair with `std::comptime::{static_bytes, static_str}` for comptime-transformed assets (such as comptime XOR obfuscation where plaintext never appears in the binary).
- **Privacy-respecting runtime reflection & SoA:** Safe `type_info<T>()`, `describe(&v)`, and range-checked `set_field(&mut v, "value", "200")` work out of the box on every struct and enum while keeping private fields opaque (with `unsafe { describe_unchecked(&v) }` for devtools). The same `for_fields` / `for_fields_mut` / `unroll` engine powers `SoaVec<T>` / `GpuSoa<T>` and `glorious-bindgen --verify-layout` with **zero runtime reflection overhead in SSA**.

---

## 7. Live Binary Hotpatching & Sandboxed Reference VM

In Rust, adding live hot-reload or capability-sandboxed execution means bolting on external scripting engines or compiling special dev-mode wrapper shims.

Glorious includes **both** in-tree:
- **Zero-Overhead Live Binary Hotpatching (`glorious-patch`):** Binaries compiled with the direct x86-64 backend (`GLORIOUS_BACKEND=x86`) carry 0-cycle 5-byte NOP prologues and 0-RAM `SHT_NOTE` (`.note.glorious.meta`) semantic metadata — so you can hot-patch a running process (`v1 → v2 → v3`), expand inlined callees, roll back live, reorder/extend structs, and add enum variants **without a `--hot` flag**, guarded by static ABI/effect/FFI safety checks.
- **Sandboxed Rust Bytecode VM & Reference Interpreter (`glorious-vm`):** [`compiler/vm/`](compiler/vm/) provides a boxed Rust bytecode VM and reference interpreter with capability-sandboxed algebraic effects — guest bytecode can only invoke effects that the host explicitly handles, serving as both a sandboxed execution engine and a reference interpreter aligned with the formal semantics.

---

## 8. Core Semantics Proved Sound in Lean 4 — Not "Formalization Coming Soon"

Rust shipped 1.0 in 2015 and is still working out Stacked/Tree Borrows and MiniRust a decade later.

Glorious ships with an offline, machine-checked **Lean 4 formalization** (**631 theorems, 0 `sorry`**) in [`compiler/proofs/`](compiler/proofs/) (primarily [`compiler/proofs/Glorious/Formal/`](compiler/proofs/Glorious/Formal/)) proving specific properties directly over **Glorious Core's operational semantics** (the verified IR boundary):
- [`Soundness.lean`](compiler/proofs/Glorious/Formal/Soundness.lean) & [`Typing.lean`](compiler/proofs/Glorious/Formal/Typing.lean) — Core progress & preservation
- [`Ownership.lean`](compiler/proofs/Glorious/Formal/Ownership.lean) — quantitative linearity (linear values are never duplicated or discarded) and one-shot continuation safety
- [`Borrows.lean`](compiler/proofs/Glorious/Formal/Borrows.lean) — Core borrow & loan safety
- [`Concurrency.lean`](compiler/proofs/Glorious/Formal/Concurrency.lean) — structured concurrency & cancellation
- [`Layout.lean`](compiler/proofs/Glorious/Formal/Layout.lean) — memory layout soundness

At compile time, a pure-Glorious Core IR validator ([`compiler/stage2/formal/core_check.glorious`](compiler/stage2/formal/core_check.glorious)) validates compiled Core IR invariants directly without invoking Lean.

*(Trusted boundary: Lean 4 proves Glorious Core IR soundness offline; the surface elaborator (`compiler/front/`) and native/GPU/WASM backends (`compiler/stage2/`) currently remain outside the Lean kernel.)*

---

## 9. Small Enough to Hold in Your Head, Fast Enough to Flow

`rustc` is ~900k–1M lines of code (excluding stdlib and LLVM). Glorious dogfoods every feature above so its entire self-hosted multi-backend compiler stays tiny, fast, and readable:

```text
  .glorious source
        │
        ▼  compiler/front/ (lex → lossless CST + recovery → names → HIR → types, effects, comptime → linearity & borrows)
    Checked HIR  ──►  Ariadne diagnostics (compiler/front/render/)
        │
        ▼  compiler/stage2/direct/ (monomorphizing lowering & layout)
  Glorious Core IR   ◄── formally verified in Lean 4 (compiler/proofs/Glorious/Formal/)
        │
        ▼  compiler/stage2/ssa/ (SSA IR + optimizer + SIMD/BCE/scalarization)
        ├──► stage2/native/ (LLVM 22 bitcode + DWARF -g, cross-compile, Android APKs)
        ├──► stage2/x86/    (millisecond native x86-64 ELF + live hotpatch metadata)
        ├──► stage2/cuda/   (NVIDIA PTX sm_80..sm_120a + .sys coherence + GPU alloc/hostcall)
        ├──► stage2/spirv/  (Vulkan SPIR-V 1.5)  &  stage2/wgsl/ (WebGPU WGSL)
        ├──► stage2/wasm/   (WebAssembly 1.0 + WASI preview1 + Browser std JS/TS glue)
        └──► stage2/cgen/   (deterministic C99 bootstrap seed)
```

- **Self-hosted compiler core (`compiler/front` + `compiler/stage2` + `compiler/native`):** **~65.8k LOC** (65,796 lines across 55 files; 65,878 incl. CLI entrypoints) — covering 7 backends (LLVM, C99, x86-64, WebAssembly, PTX, SPIR-V, WGSL), `comptime` & attribute reflection, composite DWARF `-g`, Ariadne diagnostics, exact `file:line:col` panics & backtraces, WASI/browser runtime glue, and native x86-64 hotpatch emission. See [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) for the full repository layout and compilation pipeline.
- **Full DevTools suite (`packages/tools/build`, `lsp`, `patch`, `gpu_inspect`, `bindgen`, `fmt`, `doc`, `lint`, `android`, `verify`):** **~30.2k LOC** (30,155 lines) in pure Glorious, including the zero-unsafe `glorious-verify` Lean 4 CIC kernel & certificate checker prototype.
- **Sandboxed reference VM ([`compiler/vm/`](compiler/vm/)):** standalone Rust bytecode VM & reference interpreter with capability-sandboxed algebraic effects.
- **Zero-Lean C99 bootstrap (`compiler/bootstrap/bootstrap.sh`):** frozen deterministic C99 seeds compile Stage 0 with any `-std=c99` compiler (we recommend `CC=clang` with `-O0` on machines with ≤8 GB RAM, since `gcc -O1` on the ~86 MB C99 seed can exceed 7 GB RAM), then Stages 1–2 require **LLVM/clang 22** (or the C99 backend path) to build native `compiler/runtime/libglorious_rt.a` & self-hosted `gloriousc`/`glorious2` and verify **bit-for-bit identical Core IR and LLVM bitcode** (`CORE_IDENTICAL_OK` + `BC_IDENTICAL_OK`).
- **Performance:** Stage 2 LLVM 22 codegen (scalarized `fastcc` struct ABI, FMA, speculative checked-arith if-conversion, tagless 2-variant boxes, loop BCE) runs **3.91% faster geomean than `rustc -O`** (**7.89% faster** than `rustc -O -C overflow-checks=on`, **11.01% fewer instructions**) across our 31-benchmark suite — see [`tests/bench/RESULTS.md`](tests/bench/RESULTS.md) and reproduce with `sh tests/bench/run.sh`.

---

## Built with Glorious: Covey ECS

In [`packages/covey/`](packages/covey/), we also built **Covey** — a statically typed Entity Component System where the entire application (component columns, resources, typed relations, queries, parallel groups, and async task envelopes) is a single static type.

Unregistered components or resources, query aliasing, parallel write/read conflicts, immutable writes, conflicting `OneOf` bundles, invalid relation joins, and out-of-envelope remote bridges are all **compile errors** (verified by 28 compile-fail tests) rather than runtime panics — with zero `TypeId` hash lookups, arbitrary tuple arity, built-in `OneToMany`/`OneToOne`/`ManyToMany` relation joins, time-travel debugging, and a live MCP server.

See [packages/covey/README.md](packages/covey/README.md) for a factual comparison with Bevy ECS.

---

## Quick Start

> **Prerequisites:** Stage 0 builds from the pinned ~86 MB C99 seed using any `-std=c99` compiler (on machines with ≤8 GB RAM, use `CC=clang` / `-O0` because `gcc -O1` on the seed can exceed 7 GB RAM). Stages 1–2 require **LLVM/clang 22** (`clang`, `lld`) for the native LLVM backend, or you can target the portable C99 backend (`glorious2 c`).

```bash
# 0. One-line prebuilt toolchain install (glorious2 + gloriousup + glorious-build + glorious-lsp):
curl -sSf https://malekire.github.io/glorious/install.sh | sh

# 1. Or bootstrap the self-hosted compiler from pure C99 (no Lean or prebuilt binaries needed):
sh compiler/bootstrap/bootstrap.sh

# 2. Compile and run a native executable (with composite DWARF -g & pretty-printer support):
build/bootstrap/glorious2 native -g path/to/program.glorious -o /tmp/program --stats
/tmp/program
glorious-gdb /tmp/program

# 3. Compile to WebAssembly / WASI or cross-compile / build an Android APK:
build/bootstrap/glorious2 wasm path/to/program.glorious -o /tmp/program.wasm
glorious-build build --target aarch64-linux-musl
glorious-build android build

# 4. Inspect #[gpu_kernel] spills/bank-conflicts, export #[ns::attr] JSON metadata, or bind C headers:
glorious-gpu-inspect path/to/kernels.glorious --arch sm_86 --check-no-spills
build/bootstrap/glorious2 metadata path/to/file.glorious --json
glorious-bindgen /usr/include/zlib.h --link z --verify-layout -o zlib.glorious

# 5. Hot-patch a live running x86-64 binary (no --hot build flag needed):
GLORIOUS_BACKEND=x86 glorious2 native v1.glorious -o /tmp/app && glorious-patch <PID> v2.glorious

# 6. (Optional) Verify the Lean 4 Core soundness proofs:
cd compiler/proofs && lake build
```

---

## Roadmap

- **End-to-End Backend Verification in Lean 4:** Extend the Lean 4 ownership proofs down into the native SSA optimization passes and closure-memory management.
- **Additional GPU & Mobile Targets:** Native Apple Metal (`AIR`/MSL) and AMD ROCm (`AMDGCN`) backends alongside PTX, SPIR-V, and WGSL, plus live GPU kernel hot-reload in `glorious-patch`.
- **Deterministic Time-Travel Replay & Multi-Node `std::rpc`:** Effect-swappable trace recording/fault-injection (`std::replay`) and remote distributed `Spawn<T>` over TCP.
- **Ecosystem Libraries:** Pure-Glorious differentiable computing / autograd built on `comptime`, `std::simd`, `std::soa`, and safe `std::gpu`.
