# Glorious

If you've written serious Rust, you know the feeling.

You start with a clean function — say, transferring money inside a database transaction. First you realize Rust's `Drop` can't return an error, can't take arguments, and can't do async I/O. If someone hits an early `return` before `tx.commit()`, the compiler quietly shrugs and drops the transaction on the floor. Fine — you slap `#[must_use]` on it and pray nobody ignores the warning.

Then you need to touch the network inside that function. Suddenly `async` infects every caller all the way up to `main`, `Pin<&mut Self>` shows up uninvited, your tests need three trait objects just to mock a clock, and your crate splits into `std` vs `#![no_std]` and sync vs async worlds. Half an hour later you're wrestling `if let` vs `let else` vs `.and_then().or_else().unwrap_or_else()`, staring at a 12-tuple `macro_rules!` hack, and waiting two minutes for a rebuild to tell you a lifetime was wrong.

**None of these are separate problems.** They're all symptoms of stopping halfway.

**Glorious** is a compiled, self-hosted, LLVM-backed systems language built by asking: *what happens if you finish the ideas Rust started?*

---

## 1. Finish Ownership: Values That *Must* Be Used

Rust's ownership system is **affine (`[0, 1]`)**, not linear. It guarantees you use a resource *at most* once — never *at least* once. You can leak a transaction, forget to close an effectful file, or abandon a GPU barrier on an early return, and Rust calls it memory-safe.

Glorious generalizes ownership to quantitative multiplicities:
- `Use<[0, *]>` — freely copyable & droppable
- `Use<[0, 1]>` — affine (used at most once; `Drop` types like `Vec` and `String`)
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

In Glorious, leave `Use<[0, *]>` and `Drop` off `TxToken` and it becomes linear (`Use<[1, 1]>`). Forgetting to consume it isn't a lint — **it's a compile error**:

```rust
// Glorious
struct TxToken { id: usize }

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

Transactions, effectful file closes, lock handoffs, and async GPU barrier tickets become **protocol-safe by construction** — and generic functions stay linear-polymorphic with `where T: Use<[1, 1]>`.

---

## 2. Linear Cleanup Needs Effects — Which Kills `async` Coloring Too

Once resources have real finishing operations (`commit`, `close`, `flush`), cleanup needs to *do things* — I/O, logging, suspension, failure. In Rust, that's where everything fractures: `async fn` colors your entire call stack, `Pin<&mut Self>` leaks into user APIs, bare-metal/GPU code bifurcates into `#![no_std]`, and testing requires threading mock trait objects through every signature.

Glorious solves all four with **one mechanism: algebraic effects + row polymorphism (`/ {| e}`)**.

- Pure functions have `/ {}`.
- Effect-polymorphic helpers carry `/ {| e}` — write `for_n`, `when`, or `with_scope` *once*, and it works identically for pure code, I/O code, and cooperative concurrency. Zero function coloring. Zero `Pin`.
- `Console`, `Fs`, `Net`, `Clock`, and even **`LoopControl` (`break` / `continue`)** are ordinary effects.
- **Tail-resumptive (`[1, 1]`) handlers** compile to direct calls — **zero heap allocation, zero fibers**.

```rust
// Glorious
effect Emit {
    line(String) -> ()
}

fn emit_stub(name: &str) / {Emit} {
    line(format("define void @{}() {", name));
    line(String::from("  ret void\n}"))
}

// Tail-resumptive handler: `k(())` in tail position compiles to a direct call.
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

In Rust, control flow is welded into the compiler. Want a custom scoping construct, a clean early-exit guard, or a small DSL? Enjoy writing `macro_rules!` or 500 lines of `syn`/`quote` proc macros (and paying the compile-time tax on every build).

In Glorious, **`if`, `else`, `and`, `or`, `not`, `when`, `while`, `for_n`, `loop`, `break`, `continue`, `return`, and `break_at` are all ordinary functions in `library/prelude/`**. Three small features make library code look and run like built-in syntax:

- **Trailing blocks** (`when(c) { ... }`, `branch(c) { then } { else }`, `node(p, k) { p => ... }`) — monomorphized and **stack-allocated with zero heap allocations** via escape analysis.
- **First-class custom operators** (`infixl`, `infixr`, `prefix`, `coerce`).
- **First-class zero-cost labels (`@fn`, `@lbl`, `L: Label<T>`)** — every function has an implicit label `@fn_name`, `@lbl { ... }` creates a scoped label, and generic helpers taking `L: Label<T>` compile straight to a **single LLVM `br` (`jmp`)** (automatically falling back to unwind only when crossing a `Drop`/`defer`/`handle` cleanup).

Here's your own `?` operator, your own early-return guard, and a leak-proof CST node builder — zero macros:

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

When we refactored Glorious's own parser (`parse.glorious`) with `node`, `delim_commas`, and `@fn` labels, it shrank from **3,786 → 2,022 LOC (−46.6%)** and actually got *faster*.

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

Five operators (`if`, `else`, `and`, `or`, `not`, plus `when`, `is`, and `coerce option`) replace Rust's entire 40-method combinator zoo — and because `if`/`or`/`else` pass unrun closures through `RunsIn<E>`, mutually exclusive branches can even **share linear captures** without fighting the borrow checker.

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

Using this exact streaming `IrPart` DSL inside our own LLVM backend (`native.glorious`) deleted **1,624 lines** of `String::from(...) + ...` chains and sped up IR emission by **~15%**.

---

## 6. Proved Sound in Lean 4 — Not "Formalization Coming Soon"

Rust shipped 1.0 in 2015 and is still working out Stacked/Tree Borrows and MiniRust a decade later.

Glorious ships with a machine-checked **Lean 4 formalization** in [`Glorious/Formal/`](Glorious/Formal/) over Glorious Core's CEK semantics:
- [`Soundness.lean`](Glorious/Formal/Soundness.lean) & [`Typing.lean`](Glorious/Formal/Typing.lean) — progress & preservation
- [`Ownership.lean`](Glorious/Formal/Ownership.lean) — quantitative multiplicities (`linear_never_discarded`) and one-shot continuation uniqueness (`ContUnique`)
- [`Borrows.lean`](Glorious/Formal/Borrows.lean) — borrow & loan safety
- [`Concurrency.lean`](Glorious/Formal/Concurrency.lean) — structured concurrency & cancellation
- [`Layout.lean`](Glorious/Formal/Layout.lean) — memory layout soundness

---

## 7. Small Enough to Hold in Your Head, Fast Enough to Flow

`rustc` is over 600k lines of code. Glorious dogfoods every feature above so its entire self-hosted native compiler stays tiny and fast:

```text
  .glorious source
        │
        ▼  tools/front/ (lex → lossless CST parse → names → types/effects → uses/borrows)
   Checked AST/CST
        │
        ▼  tools/stage2/direct/ (monomorphizing single-pass lowering + layout)
  Glorious Core IR   ◄── formally verified in Lean 4 (Glorious/Formal/)
        │
        ▼  tools/stage2/native/ (escape/release/effect analyses → streaming LLVM IR → ThinLTO)
   Native binary
```

- **Entire self-hosted compiler (LLVM backend included):** **~28.2k raw LOC** (~24.6k SLOC)
- **Self-compile (`tools/glorious2.glorious`):**
  - Full front-end + Core IR check (`glorious2 core`): **`~2.56s`** (`front 1.39s`, `direct+lower 0.92s`, `core 0.25s`)
  - Cached native `-O2` ThinLTO self-build: **`~7.1s`** (`~17.5s` completely cold)
- **Self-hosting verification:** Gen1 → Gen2 → Gen3 produces **bit-for-bit identical Core IR** and passes **36/36** end-to-end native test suites.

---

## Quick Start

```bash
# Type-check and lower a program to Core IR:
glorious2 core path/to/program.glorious -o /tmp/out.core --stats

# Compile to an optimized native executable:
GLORIOUS_OPT=2 GLORIOUS_LTO=thin glorious2 native path/to/program.glorious -o /tmp/program --stats
/tmp/program

# Self-compile the Stage 2 compiler:
GLORIOUS_OPT=2 GLORIOUS_LTO=thin GLORIOUS_JOBS=12 GLORIOUS_SHARDS=16 \
  glorious2 native tools/glorious2.glorious -o /tmp/glorious2-new --stats
```

---

## Roadmap

- **Sub-10k SLOC Self-Hosted Compiler:**
  - Lower lossless CST into a tiny canonical HIR *once* (eliminating 4× raw CST traversal across `names`, `types`, `uses`, and `direct`, and moving quantitative borrow checking onto HIR/Core).
  - Run closure specialization, small-function inlining, and direct-arm handler lowering as Core-to-Core passes *before* escape/release analysis — unlocking deeper stack allocation while turning `native.glorious` into a thin Core → LLVM emitter.
  - Direct canonical per-shard LLVM IR emission (deleting text shard-splitting for `15/16` incremental cache hits on single-file edits).
- **Lean 4 Backend Proofs:**
  - Extend `Ownership.lean`'s `ContUnique` machinery to prove `EnvUnique` soundness for the native backend's closure-environment release pass (`release_of`).
- **Unified CPU + GPU Megakernels (CUDA, AMD ROCm, Apple Metal):**
  - See [docs/cuda-plan.md](docs/cuda-plan.md) and [docs/gpu-megakernels.md](docs/gpu-megakernels.md).
  - **1 Thread = 1 Warp, Lanes = `Simd<T, WARP_WIDTH>`** — zero warp divergence by construction, type-level uniform (`UR`/`SGPR`) vs. lane-varying (`VGPR`) register splitting, and identical execution on CPU SIMD (for differential testing), NVIDIA CUDA (`nvptx64`), AMD ROCm (`amdgcn`), and Apple Metal.
  - **Linear `Use<[1, 1]>` GPU protocols:** compile-time deadlock-free `MBarrierTicket`s, async TMA tokens, and typed `SmemChannel<T, K>` ringbuffers for warp-specialized persistent megakernels (3D Gaussian Splatting, FlashAttention, GPU databases), with algebraic effects (`GpuDevice`, hostcall `Console`) eliminating `#![no_std]` splits.
