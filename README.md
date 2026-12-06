# Glorious

**Systems programming without the Stockholm syndrome.**

Rust proved you can have memory safety without a garbage collector — and then buried you under `async` function coloring, `Pin<&mut Self>`, `Drop` that can't fail or take arguments, `#[must_use]` prayer, `#![no_std]` ecosystem splits, proc-macro sorcery, 12-tuple boilerplate macros, three redundant APIs for `bool`/`Option`/`Result`, and multi-minute builds.

**Glorious** is a compiled, self-hosted, LLVM-backed systems language with **quantitative linear types**, **algebraic effects**, **first-class zero-cost labels**, **no separate boolean type**, **real variadic `Spread` generics**, and a **machine-checked Lean 4 soundness proof** — all implemented in a fast, self-hosting compiler under 30k LOC.

| Pain Point | Rust | Glorious |
|---|---|---|
| Must-close resources / transactions | Affine only (`Drop` can't fail, take args, or do async; `#[must_use]` is a lint) | **True linear types `Use<[1, 1]>`** — forgetting to consume is a hard compile error |
| Async / DI / `no_std` / exceptions | Function coloring (`async`/`Pin`), `#![no_std]` splits, trait-object mock gymnastics | **Algebraic effects (`/ {| e}`)** — one composable mechanism, zero-cost `[1, 1]` handlers |
| Custom control flow | Hardcoded keywords or unreadable proc macros | **Library functions** — trailing blocks, custom operators, zero-cost `Label<T>` (`@fn`) |
| `bool` vs `Option` vs `Result` | Three separate worlds + 40 combinators (`if let`, `let else`, `.and_then`, `.unwrap_or_else`) | **One algebra** (`Bool = Option<()> = Result<(), ()>`) — `if`, `else`, `and`, `or`, `not`, `when` |
| Variadic tuples | Copy-paste `macro_rules!` for 1..12 tuples forever | **First-class `Spread` tuples `(H, ..R)`** — one recursive trait impl for any arity |
| Formal soundness | Still catching up years after 1.0 | **Lean 4 proof suite** (`Glorious/Formal/`) over Core IR |
| Self-hosted compiler | `rustc`: 600k+ LOC, minutes to rebuild | **`glorious2`: ~28k LOC**, `~2.6s` full check, `~7.1s` cached native ThinLTO self-build |

---

## 1. True Linear Types (`Use<[1, 1]>`), Not Just Affine `Drop`

Rust's ownership system is **affine (`[0, 1]`)**, not linear. You can't use a value twice — *great* — but you can silently drop it on the floor anytime you want. `Drop::drop(&mut self)` can't return a `Result`, can't take parameters, can't perform async I/O, and can't stop someone from ignoring a `#[must_use]` warning or calling `mem::forget`.

In Glorious, every type has a static **usage multiplicity**:
- `Use<[0, *]>` — freely copyable & droppable (POD scalars, copy structs)
- `Use<[0, 1]>` — affine (used at most once; `Drop` types like `Vec`, `String`)
- **`Use<[1, 1]>` — linear (MUST be consumed *exactly once* on every control-flow path)**

### Rust: praying nobody forgets to commit or close
```rust
// Rust: compiles without error! Transaction silently rolled back (or leaked)
// in Drop, and Drop cannot return an error or take a commit timestamp.
fn transfer(db: &mut Db, amount: u64) -> Result<(), DbErr> {
    let tx = db.begin()?;
    tx.debit(amount)?;
    if amount > 10_000 {
        return Ok(()); // Oops — silently dropped `tx`!
    }
    tx.commit()
}
```

### Glorious: illegal protocol states don't compile
```glorious
// No `Use<[0, *]>` and no `Drop` => `TxToken` is linear (`Use<[1, 1]>`).
struct TxToken { id: usize }

fn commit(tx: TxToken) -> Result<(), DbErr> / {Db} { ... }
fn rollback(tx: TxToken) / {Db} { ... }

fn transfer(amount: u64) -> Result<(), DbErr> / {Db} {
    let tx = begin() else { e => return(Err(e), @transfer) };
    if(amount > 10000u64) {
        rollback(tx);                // Omit this line => COMPILE ERROR:
        return(Ok(()), @transfer)    // "`tx` is linear [1, 1] and was not used"
    } else { () };
    commit(tx)
}
```
Linear tokens make forgotten commits, unclosed effectful files, leaked GPU barrier tickets, and half-finished state transitions **impossible by construction** — and generic code simply writes `where T: Use<[1, 1]>` to stay 100% linear-polymorphic.

---

## 2. Algebraic Effects Kill `async` Coloring, `Pin`, `#![no_std]`, and Mock Gymnastics

In Rust, adding async or I/O infects your entire call graph (`async fn`, `.await`, `Pin<&mut Self>`, `Send + Sync + 'static`, `async_trait`, duplicate sync/async crates like `reqwest` vs `reqwest::blocking`), and targeting bare-metal or GPUs fractures the entire ecosystem into `std` vs `#![no_std]`.

Glorious replaces **all of that** with one mechanism: **algebraic effects + row polymorphism (`/ {| e}`)**.
- Pure functions carry `/ {}`.
- Generic combinators carry `/ {| e}` — write `for_n`, `map`, `when`, or `with_scope` **once**, and it works for pure code, I/O code, async code, or aborting code with zero coloring.
- `Console`, `Fs`, `Net`, `Clock`, and even **`LoopControl` (`break` / `continue`)** are ordinary effects.
- **Tail-resumptive (`[1, 1]`) handlers** compile to direct calls — **zero heap allocation, zero fibers, zero `Pin`**.

### Rust: trait boilerplate, generics soup, or `async` coloring
```rust
// Rust: want testable logging + clock without globals? Thread trait objects
// everywhere, duplicate sync/async versions, and fight lifetime bounds.
fn run_job<C: Clock, L: Logger>(clock: &C, log: &mut L) -> Result<(), Err> { ... }
```

### Glorious: declare what you perform, swap the handler at the edge
```glorious
effect Emit { line(String) -> () }

fn emit_header(name: &str) / {Emit} {
    line(String::from("define void @") + name + "() {");
    line(String::from("  ret void\n}"))
}

// Tail-resumptive handler (`k(())` in tail position => zero fiber overhead!):
fn capture<T, e: EffectRow>(body: fn() -> T / {Emit | e}) -> (T, Vec<String>) / {| e} {
    let mut out: Vec<String> = Vec::new();
    let r = handle(body()) {
        line(s, k) => Vec::push(&mut out, s); k(())
    };
    (r, out)
}
```
Want deterministic unit tests for filesystem/network/clock code? Wrap `main()` in a 10-line in-memory `handle` — zero DI frameworks, zero mock crates, zero `#![no_std]` rewrites.

---

## 3. Control Flow Is Library Code — Zero Proc Macros Needed

Rust's control flow is bolted into the compiler; if you want a custom scoping construct, a DSL, or a specialized early-exit guard, you reach for `macro_rules!` or 500 lines of `syn`/`quote` proc macros (and tank your compile times).

In Glorious, **`if`, `else`, `and`, `or`, `not`, `when`, `while`, `for_n`, `loop`, `break`, `continue`, `return`, and `break_at` are all ordinary functions in `library/prelude/`!** Three features make library-defined control flow look and run like built-in syntax:

1. **Multi-block trailing closures:** any call accepts trailing `{ ... }` blocks (`when(c) { ... }`, `branch(c) { then } { else }`, `with_scope(s) { s => ... }`), monomorphized and **stack-allocated with zero heap allocs** via escape analysis.
2. **Custom operators:** `infixl`, `infixr`, `prefix`, and `coerce` are first-class declarations.
3. **Zero-cost first-class & generic labels (`@fn`, `@lbl`, `L: Label<T>`):** every function has an implicit label `@fn_name`, `@lbl { ... }` creates a scoped label, and generic helpers taking `L: Label<T>` compile directly to a **single LLVM `br` (`jmp`)** (automatically falling back to unwind only when crossing a `Drop`/`defer`/`handle` cleanup).

```glorious
// Build your own `?`, guard clauses, and scoped CST/resource blocks in 3 lines — zero macros!
fn ret_if<T, L>(cond: Bool, val: T, out: L) where L: Label<T>, T: Use<[1, 1]> {
    if(cond) { return(val, out) } else { () }
}
fn try_or<T, E, R, L>(r: Result<T, E>, out: L) -> T
where L: Label<Result<R, E>>, T: Use<[1, 1]>, E: Use<[1, 1]> {
    r else { e => return(Err(e), out) }
}
fn node<R, F, e: EffectRow>(p: &mut Parser, k: Kind, body: F) -> R / {| e}
where F: Fn<(&mut Parser,), Output = R, Effects = {| e}> {
    let m = start(p);
    let r = body(p);
    finish(p, m, k);
    r
}

fn parse_fn(p: &mut Parser) -> Result<i64, Err> {
    ret_if(not(at_kw(p, "fn")), Ok(0), @parse_fn);      // Compiles to a single `jmp`!
    node(p, Kind::Fn) { p =>
        let sig = try_or(parse_sig(p), @parse_fn);      // Custom `?` — plain library fn!
        Ok(sig)
    }
}
```
Notice how `node(p, Kind::Fn) { ... }` makes forgetting `finish(p, m, k)` impossible — our own parser (`parse.glorious`) dropped **−31% LOC** (`3,786 → 2,609`) with zero runtime overhead just by using this pattern.

---

## 4. One Unified Algebra Instead of `bool` + `Option` + `Result`

Rust splits branching across three completely separate worlds: `bool` (`if`/`&&`/`||`), `Option<T>` (`if let`, `let else`, `.map`, `.and_then`, `.or_else`, `.unwrap_or_else`, `.ok_or`), and `Result<T, E>` (all the same combinators again, plus `.ok()`, `.map_err()`, `?`).

Inspired by *"Imagining a Language without Booleans"*, Glorious unifies all three into **one type** (`library/prelude/core.glorious`):
```glorious
enum Result<T, E> { Ok(T), Err(E) }
type Option<T> = Result<T, ()>;
type Bool      = Result<(), ()>;
```
And **five infix/prefix operators** (`if`, `else`, `and`, `or`, `not`, plus `when`, `is`, and `coerce option`) replace Rust's entire 40-method combinator zoo — while also letting mutually exclusive branches **share linear captures** via `RunsIn<E>`!

### Rust: combinator salad & `if let` / `let else` ceremony
```rust
let port = env_port()
    .and_then(|s| parse_u16(&s).ok())
    .or_else(|| config.default_port())
    .unwrap_or_else(|| 8080);

if let Some(user) = lookup(id) {
    greet(user);
}
```

### Glorious: one uniform algebra for `Bool`, `Option`, and `Result`
```glorious
let port = env_port() and { s => parse_u16(s) } or { default_port(config) } else { 8080 };

when(lookup(id)) { user => greet(user) };

// Even linear-capture-sharing chained branches are just `if` + `or` + `else`:
let out = if(a) { consume(lin) } or { if(b) { consume(lin) } } else { consume(lin) };
```
No `unwrap_or_else`, no `and_then`, no `or_else`, no `if let`, no `let else`, no `.ok()` — and it works seamlessly with linear values!

---

## 5. Real Variadic Generics (`Spread` Tuples — Goodbye 1..12-Tuple Hacks!)

In Rust, implementing a trait over tuples means writing a grotesque `macro_rules!` that stamps out 12 copy-pasted impls (and breaks the moment someone passes a 13-element tuple — ask any Bevy or Axum user).

Glorious has **first-class variadic `Spread` tuples `(H, ..R)`** with `spread_split`, `spread_cons`, and `spread_call`:
```glorious
trait IrPart { fn push_ir(Self, out: &mut String); }

impl IrPart for () { fn push_ir(_: (), _: &mut String) {} }
impl<H, ..R> IrPart for (H, ..R) where H: IrPart, R: IrPart, R: Spread {
    fn push_ir(t: (H, ..R), out: &mut String) {
        let (h, r) = spread_split(t);
        IrPart::push_ir(h, out);
        IrPart::push_ir(r, out)
    }
}

// Now stream ANY arity directly into a buffer with zero intermediate String allocations:
ir(s, ("%", dst, " = add i64 ", lhs, ", ", rhs));
```
We used this exact streaming `IrPart` pattern inside our own LLVM backend (`native.glorious`), cutting **−1,624 LOC** and speeding up LLVM IR generation by **~15%** at the same time.

---

## 6. Machine-Checked Soundness in Lean 4

Rust shipped 1.0 in 2015 and is *still* formalizing Stacked/Tree Borrows and MiniRust a decade later.

Glorious treats formal verification as a first-class engineering pillar in [`Glorious/Formal/`](Glorious/Formal/):
- [`Soundness.lean`](Glorious/Formal/Soundness.lean) & [`Typing.lean`](Glorious/Formal/Typing.lean) — type safety over Glorious Core's CEK machine
- [`Ownership.lean`](Glorious/Formal/Ownership.lean) — quantitative multiplicities (`linear_never_discarded`, one-shot continuation uniqueness `ContUnique`)
- [`Borrows.lean`](Glorious/Formal/Borrows.lean) — borrow & loan safety
- [`Concurrency.lean`](Glorious/Formal/Concurrency.lean) — structured concurrency & cancellation
- [`Layout.lean`](Glorious/Formal/Layout.lean) — memory layout soundness

---

## 7. Fast, Tiny, Self-Hosted Native Compiler

Rust's compiler (`rustc`) is 600k+ lines of code and notoriously slow to compile. Glorious dogfoods every feature above to keep its entire self-hosted compiler compact and fast:

```text
  .glorious source
        │
        ▼  tools/front/ (lex → lossless CST parse → names → types/effects → uses/borrows)
   Checked AST/CST
        │
        ▼  tools/stage2/direct/ (monomorphizing single-pass lowering + layout)
  Glorious Core IR   ◄── formally modeled in Lean 4 (Glorious/Formal/)
        │
        ▼  tools/stage2/native/ (escape/release/effect analyses → streaming LLVM IR → ThinLTO)
   Native binary
```

- **Self-hosted size:** **~28.8k raw LOC** (~25k SLOC, including the full LLVM backend — and actively shrinking toward `< 15k` SLOC)
- **Self-compile speed (`tools/glorious2.glorious`):**
  - Full front-end + Core IR check (`glorious2 core`): **`~2.6s`** (`front 1.4s`, `direct+lower 0.9s`, `core 0.24s`)
  - Cached native `-O2` ThinLTO self-build: **`~7.1s`** (`~17.5s` completely cold)
- **Bootstrap integrity:** Gen1 → Gen2 → Gen3 self-compilation produces **bit-for-bit identical Core IR** and passes **36/36** end-to-end native test suites.

---

## Quick Start

```bash
# Type-check and lower a Glorious program to Core IR:
glorious2 core path/to/program.glorious -o /tmp/out.core --stats

# Compile a Glorious program to an optimized native executable:
GLORIOUS_OPT=2 GLORIOUS_LTO=thin glorious2 native path/to/program.glorious -o /tmp/program --stats
/tmp/program

# Self-compile the Glorious Stage 2 compiler:
GLORIOUS_OPT=2 GLORIOUS_LTO=thin GLORIOUS_JOBS=12 GLORIOUS_SHARDS=16 \
  glorious2 native tools/glorious2.glorious -o /tmp/glorious2-new --stats
```

---

## Roadmap

- **Sub-15k → Sub-10k SLOC Self-Hosted Compiler:**
  - Lower CST → a tiny canonical HIR *once* (eliminating 4× raw CST traversal across `names`, `types`, `uses`, `direct` and moving quantitative borrow checking onto HIR/Core).
  - Run closure specialization, small-fn inlining, and direct-arm handler lowering as Core-to-Core passes *before* escape/release analysis (unlocking deeper stack allocation while turning `native.glorious` into a thin Core → LLVM emitter).
  - Direct canonical per-shard LLVM IR emission (deleting text shard-splitting for `15/16` incremental cache hits on single-file edits).
- **Lean 4 Backend Verification:**
  - Extend `Ownership.lean`'s `ContUnique` machinery to prove `EnvUnique` soundness for the native backend's closure-environment release pass (`release_of`).
- **Unified CPU + GPU Megakernels (CUDA, AMD ROCm, Apple Metal):**
  - See [docs/cuda-plan.md](docs/cuda-plan.md) and [docs/gpu-megakernels.md](docs/gpu-megakernels.md).
  - **1 Thread = 1 Warp, Lanes = `Simd<T, WARP_WIDTH>`** — zero warp divergence by construction, type-level uniform (`UR`/`SGPR`) vs. lane-varying (`VGPR`) register splitting, and identical execution on CPU SIMD (for differential testing), NVIDIA CUDA (`nvptx64`), AMD ROCm (`amdgcn`), and Apple Metal.
  - **Linear `Use<[1, 1]>` GPU protocols:** compile-time deadlock-free `MBarrierTicket`s, async TMA tokens, and typed `SmemChannel<T, K>` ringbuffers for warp-specialized persistent megakernels (3D Gaussian Splatting, FlashAttention, GPU databases) — plus algebraic effects (`GpuDevice`, hostcall `Console`) with zero `#![no_std]` split.
