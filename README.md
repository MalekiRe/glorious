# Glorious

If you've written serious Rust, you know the feeling.

You start with a clean function — say, transferring money inside a database transaction. First you realize Rust's `Drop` can't return an error, can't take arguments, and can't do async I/O. If someone hits an early `return` before `tx.commit()`, the compiler quietly shrugs and drops the transaction on the floor. Fine — you slap `#[must_use]` on it and pray nobody ignores the warning.

Then you need to touch the network inside that function. Suddenly `async` infects every caller all the way up to `main`, `Pin<&mut Self>` shows up uninvited, your tests need three trait objects just to mock a clock, and your crate splits into `std` vs `#![no_std]` and sync vs async worlds. Half an hour later you're wrestling `if let` vs `let else` vs `.and_then().or_else().unwrap_or_else()`, staring at a 12-tuple `macro_rules!` hack, and waiting two minutes for a rebuild to tell you a lifetime was wrong.

**None of these are separate problems.** They're all symptoms of stopping halfway.

**Glorious** is a compiled, self-hosted, LLVM-backed systems language built by asking: *what happens if you finish the ideas Rust started?*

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

Transactions, effectful file closes, lock handoffs, and GPU synchronization tickets become **protocol-safe by construction** — and generic functions stay linear-polymorphic with `where T: Use<[1, 1]>`.

---

## 2. Linear Cleanup Needs Effects — Which Kills `async` Coloring Too

Once resources have real finishing operations (`commit`, `close`, `flush`), cleanup needs to *do things* — I/O, logging, suspension, failure. In Rust, that's where everything fractures: `async fn` colors your entire call stack, `Pin<&mut Self>` leaks into user APIs, bare-metal and GPU code bifurcate into `#![no_std]`, and testing requires threading mock trait objects through every signature.

Glorious solves all four with **one mechanism: algebraic effects**.

- Pure functions declare `/ {}`.
- Effect-polymorphic helpers carry `/ {| e}` — write `for_n`, `when`, or `with_scope` *once*, and it works identically for pure code, I/O code, and cooperative concurrency. Zero function coloring. Zero `Pin`.
- `Console`, `Fs`, `Net`, `Clock`, and even **`LoopControl` (`break` / `continue`)** are ordinary effects.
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

Want deterministic unit tests for filesystem, network, or clock code? Wrap `main()` in a 10-line in-memory `handle`. Want the same library on a GPU without `#![no_std]`? Swap the handler at the edge.

---

## 3. When Control Flow Is Just Library Code, Proc Macros Disappear

In Rust, control flow is welded into the compiler. Want a custom scoping construct, a clean early-exit guard, or a small DSL? Enjoy writing `macro_rules!` or 500 lines of `syn`/`quote` proc macros — and paying the compile-time tax on every build.

In Glorious, **`if`, `else`, `and`, `or`, `not`, `when`, `while`, `for_n`, `loop`, `break`, `continue`, `return`, and `break_at` are all ordinary functions in the prelude**. Three small features make library code look and run like built-in syntax:

- **Trailing blocks** (`when(c) { ... }`, `branch(c) { then } { else }`, `node(p, k) { p => ... }`) — zero-cost closures with no heap allocation.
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

## 6. Built-In, Privacy-Respecting Reflection — Taking Rust's `type_info` All the Way

In Rust, compile-time reflection (`type_info`) is still an incomplete nightly experiment — so in practice you're stuck pulling in proc-macro crates, sprinkling `#[derive(Debug, Reflect, Serialize)]` across every type, and losing reflection the moment a third-party type forgot the attribute.

Glorious takes the `type_info` style all the way and makes it a first-class, built-in feature (`std::reflect`) synthesized automatically for **every declared struct and enum**:
- Safe `type_info<T>()`, `describe(&v)`, and range-checked `set_field(&mut v, "value", "200")` work out of the box with **zero derives** and **respect visibility** — private types and private fields stay opaque so invariants can't be broken by safe code.
- Devtools and live inspectors can opt into `unsafe { type_info_unchecked<T>() }`, `unsafe { describe_unchecked(&v) }`, and `unsafe { set_field_unchecked(...) }` to inspect or edit private fields directly, without a single `#[derive(Debug)]` or `#[derive(Reflect)]` anywhere in the codebase.

---

## 7. Zero-Overhead Modding: A Sandboxed VM Interoperable with Native Code

In Rust, adding user modding or plugin scripting to a game or application means bolting on a second language — Lua, Rhai, or WebAssembly — and paying for it twice: first in binding/glue-code boilerplate, and again at runtime on every call that crosses the FFI or serialization boundary.

Glorious compiles every program through the **exact same Glorious Core IR** to two interoperable execution tiers: **optimized LLVM native machine code** and **Glorious's sandboxed bytecode VM (`glorious-vm`)**:

- **Zero-overhead native ↔ VM interop:** Native code and sandboxed VM bytecode share the exact same types, algebraic data layouts, and effect ABI — so mods can inspect host structs, call native engine systems, and be invoked by native hooks with **zero serialization, zero FFI marshalling, and zero glue language**.
- **Capability sandboxing by construction:** Because I/O, filesystem, networking, and engine hooks are all algebraic effects, a mod literally *cannot* access any resource the host doesn't explicitly handle for it — no `unsafe` escape hatch, no ambient OS authority, and instant hot-reloading of `.gbc` mod bytecode while the native engine keeps running.
- **One language, seamless promotion:** Mod authors write real Glorious with full static types, ownership, and IDE support (`glorious-lsp`) — and verified or first-party mods can be ahead-of-time compiled straight to native LLVM machine code without changing a single line.

---

## 8. Core Semantics Proved Sound in Lean 4 — Not "Formalization Coming Soon"

Rust shipped 1.0 in 2015 and is still working out Stacked/Tree Borrows and MiniRust a decade later.

Glorious ships with a machine-checked **Lean 4 formalization** in [`Glorious/Formal/`](Glorious/Formal/) proving specific properties directly over **Glorious Core's operational semantics** (the verified IR boundary — not the entire compiler stack):
- [`Soundness.lean`](Glorious/Formal/Soundness.lean) & [`Typing.lean`](Glorious/Formal/Typing.lean) — Core progress & preservation
- [`Ownership.lean`](Glorious/Formal/Ownership.lean) — quantitative linearity (linear values are never duplicated or discarded) and one-shot continuation safety
- [`Borrows.lean`](Glorious/Formal/Borrows.lean) — Core borrow & loan safety
- [`Concurrency.lean`](Glorious/Formal/Concurrency.lean) — structured concurrency & cancellation
- [`Layout.lean`](Glorious/Formal/Layout.lean) — memory layout soundness

To be clear about the trusted boundary: these proofs cover the **Glorious Core IR semantics and its static checkers** — they do **not** yet verify the surface front-end elaborator, the native Core optimization passes, the LLVM/C99 emitters, or the native runtime (extending verification further down the backend is on the roadmap below).

---

## 9. Small Enough to Hold in Your Head, Fast Enough to Flow

`rustc` is over 600,000 lines of code. Glorious dogfoods every feature above so its entire self-hosted native compiler stays tiny and fast:

```text
  .glorious source
        │
        ▼  tools/front/ (lex → lossless CST → names → flat HIR → types & effects → linearity & borrows)
    Checked HIR
        │
        ▼  tools/stage2/direct/ (monomorphizing single-pass lowering & layout)
  Glorious Core IR   ◄── formally verified in Lean 4 (Glorious/Formal/)
        ├──────────────────────────────┬───────────────────────────┐
        ▼  stage2/native/ (LLVM IR)    ▼  stage2/cgen/ (C99 seed)  ▼  bytecode (.gbc)
   Native binary  ◄── zero-overhead ──►  Sandboxed VM (glorious-vm)
```

- **Pure self-hosted compiler (`gloriousc`, LLVM + C99 backends included):** **~21.9k lines** across 31 `.glorious` files, structured as a pure compiler library (`stage2::compile`) consumed by `gloriousc`, `glorious2`, and `glorious-build`.
- **Zero-Lean C99 bootstrap (`bootstrap/bootstrap.sh`):** frozen deterministic C99 seeds (`gloriousc.c.gz` + `glorious_rt.c.gz`, stored on the orphan `bootstrap` branch and SHA-256 pinned in `bootstrap/seed.env`) plus 147-line `runtime/switch.S` compile with any `-std=c99` compiler → build native `runtime/libglorious_rt.a` & Stage 1/2 `gloriousc` via LLVM → verify Stage 1 == Stage 2 bit-for-bit identical Core IR! Lean 4 is dedicated strictly to the formal soundness proofs in [`Glorious/Formal/`](Glorious/Formal/).
- **Pure-Glorious native runtime (`runtime/libglorious_rt.a`):** **2,277 lines** of Glorious + **147 lines** of `switch.S` (**78 KiB** archive, zero Rust and zero C; hello-world native binaries are **49 KiB**, **43 KiB** stripped).
- **Self-compile (`tools/glorious2.glorious`):**
  - Full front-end + Core IR (`glorious2 core`): **`1.27 s`** (`front` `790 ms`, `direct+lower` `420 ms`)
  - Warm cached ThinLTO native self-build (16/16 shards): **`4.94 s`**
  - Cold native self-build (0/16 shards): **`11.92 s`** (`-O2`) / **`13.73 s`** (`GLORIOUS_LTO=1`)
- **Self-hosting verification:** three-stage ThinLTO bootstrap produces **bit-for-bit identical Core IR** and passes all **36/36** end-to-end native test suites.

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

# 2. Type-check and lower a program to Core IR:
build/bootstrap/glorious2 core path/to/program.glorious -o /tmp/out.core --stats

# 3. Compile to an optimized native executable:
GLORIOUS_OPT=2 GLORIOUS_LTO=thin build/bootstrap/glorious2 native path/to/program.glorious -o /tmp/program --stats
/tmp/program

# 4. Self-compile the compiler itself:
GLORIOUS_OPT=2 GLORIOUS_LTO=thin GLORIOUS_JOBS=12 GLORIOUS_SHARDS=16 \
  build/bootstrap/glorious2 native tools/glorious2.glorious -o /tmp/glorious2-new --stats

# 5. (Optional) Verify the Lean 4 Core soundness proofs:
lake build
```

---

## Roadmap

- **Sub-10k-line Self-Hosted Compiler:**
  - Desugar the syntax tree into a tiny intermediate representation once (instead of walking raw syntax across every compiler pass) and unify optimization passes on Core IR so the LLVM backend becomes a thin, straightforward emitter with fast incremental caching.
- **End-to-End Backend Verification in Lean 4:**
  - Extend the Lean 4 ownership proofs down into the native backend's closure-memory management so memory safety is machine-checked across optimization passes too.
- **Unified CPU + GPU Megakernels (CUDA, AMD ROCm, Apple Metal):**
  - See [docs/cuda-plan.md](docs/cuda-plan.md) and [docs/gpu-megakernels.md](docs/gpu-megakernels.md).
  - **1 Thread = 1 GPU Warp, Lanes = `Simd<T, W>`** — eliminating warp divergence by construction while letting the exact same code run on CPU SIMD (for differential testing), NVIDIA CUDA, AMD ROCm, and Apple Metal.
  - **Linear `Use<[1, 1]>` GPU protocols:** compile-time deadlock-free barriers and async shared-memory ringbuffers for warp-specialized megakernels (3D Gaussian Splatting, FlashAttention, GPU databases), with algebraic effects letting GPU code reuse standard libraries without `#![no_std]` splits.
- **Direct Core → SPIR-V Shaders & Zero-Overhead Vulkan/XR Graphics:**
  - The same properties that shrink our native compiler position Glorious to be a strictly better shader compiler than GLSL, HLSL, WGSL, Slang, or `rust-gpu` — especially on register- and tile-memory-constrained mobile/XR GPUs (like Quest 3's Adreno 740):
  - **Direct `Core IR → SPIR-V`:** Lower straight from Glorious's compact, explicitly laid-out Core IR to flat structured SPIR-V (`OpSelectionMerge` / `OpLoopMerge`) without fighting a CPU-centric compiler IR, statically rejecting heap allocations, non-tail recursion, and escaping closures at compile time.
  - **Compile-time uniformity, barrier, and derivative safety:** Model workgroup, subgroup, and quad convergence as linear tokens/effects so calling a workgroup barrier, subgroup shuffle, or implicit-LOD texture sample inside divergent control flow is a compile error rather than UB, a GPU hang, or a brittle heuristic.
  - **Strict `f16` / `u16` register discipline:** Explicit, non-implicitly-widening 16-bit types that emit exact `Float16` / `Int16` SPIR-V without the silent `fp32` promotion of GLSL's `mediump`, preserving wave occupancy on mobile GPUs.
  - **Zero-cost shader specialization instead of `#ifdef` soup:** Compose materials, lighting, multiview, and foveation with generics and algebraic effects, then specialize and inline them into flat, branchless, zero-call SPIR-V.
  - **One-source CPU ↔ GPU contract + linear Vulkan/TBDR discipline:** Share exact structs between host and shader, derive vertex/push-constant/descriptor layouts with `std::reflect`, and use `Use<[1, 1]>` linear tokens + scoped effects to enforce render passes, image layout transitions, OpenXR frame lifecycles, and on-chip tile `SubpassData` passes at compile time with zero runtime state-tracking overhead.
