---
name: glorious
description: >-
  Opinionated guide to writing concise, correct-by-construction Glorious code
  using its native abstractions: Result/Option/Bool unification, trailing-block
  primitives, zero-cost generic Label<T> early exits, linear Use<[1, 1]> tokens,
  tail-resumptive effects, and variadic Spread DSLs. Use whenever writing,
  designing, or refactoring Glorious (.glorious) code or stdlib APIs.
---

# Writing Concise, Correct-by-Construction Glorious

**Core rule:** Do NOT write C-style or Rust-style boilerplate in Glorious. Whenever a pattern repeats 3+ times (loops, open/close, save/restore, early-exit guards, formatting/IR emission, context threading), **lift it into a Glorious primitive** — generic trailing-block combinators, zero-cost `Label<T>` helpers, linear tokens, `[1, 1]` effects, or `Spread` tuple DSLs.

## 1. No Separate Booleans (`Bool = Option<()> = Result<(), ()>`)
Truth is success (`library/prelude/core.glorious`): `Option<T> = Result<T, ()>`, `Bool = Result<(), ()>`, `Some = Ok`, `None = Err(())`, `true = Ok(())`, `false = Err(())`.

**Never add or use Rust-style `unwrap_or`, `unwrap_or_else`, `and_then`, `or_else`, `ok()`, `map_err`, or `Option::map` combinators.** Never write `if(c) { ... } else { () }` or `match(o) { Some(x) => ..., None => () }`. Use the built-in operators directly (they work uniformly on `Bool`, `Option<T>`, and `Result<T, E>` and share linear captures via `RunsIn<E>`):

| Instead of verbose boilerplate | Write idiomatic Glorious |
|---|---|
| `match(o) { Some(x) => x, None => d }` / `unwrap_or_else` | `o else { d }` or `res else { e => handle(e) }` |
| `match(r) { Ok(v) => f(v), Err(e) => Err(e) }` / `and_then` | `r and { v => f(v) }` |
| `match(r) { Ok(v) => Ok(v), Err(e) => g(e) }` / `or_else` | `r or { e => g(e) }` |
| `match(o) { Some(v) => Some(f(v)), None => None }` | `option(if(o) { v => f(v) })` (or implicit via `coerce option`) |
| `map` / `map_err` on `Result` | `r and { v => Ok(f(v)) }` / `r or { e => Err(f(e)) }` |
| `if(c) { body } else { () }` / `if let Some(v) = o` | `when(c) { body }` / `when(o) { v => body }` |
| `!b` / swap `Ok` ↔ `Err` | `not(x)` |
| Pattern guard returning `Option` | `x is Pat(a, b)` (composes with `if`, `when`, `and`, `else`) |
| Chained branches sharing linear caps | `if(a) { ... } or { if(b) { ... } } else { ... }` |

Keep only non-redundant borrowing/mutating helpers: `.is_some()` / `.is_none()` / `.is_ok()` / `.is_err()`, `.as_ref()` / `.as_mut()`, `std::option::take`, `zip`, `unwrap`/`expect`.

## 2. Zero-Cost First-Class & Generic Labels (`@fn`, `@lbl`, `L: Label<T>`)
**Flatten deep `else { if(...) }` pyramids aggressively** using first-class labels:
- Every function `fn foo(...) -> R` has an implicit label **`@foo`**; **`@lbl { ... }`** introduces a block-scoped label.
- `return(val, @foo)`, `break_at(val, @lbl)`, and direct `@lbl(val)` jump out immediately.
- **Abstract early-exit patterns with generic `L: Label<T>` helpers** (like custom `?` / guards):
```glorious
fn ret_if<T, L>(cond: Bool, val: T, out: L) where L: Label<T>, T: Use<[1, 1]> {
    if(cond) { return(val, out) } else { () }
}
fn try_or<T, E, R, L>(r: Result<T, E>, out: L) -> T where L: Label<Result<R, E>>, T: Use<[1, 1]>, E: Use<[1, 1]> {
    r else { e => return(Err(e), out) }
}
fn parse_item(x: i64) -> i64 {
    ret_if(x < 0, -1, @parse_item);        // compiles to a single `br` / `jmp`!
    let v = @scan { ... break_at(42, @scan) ... };
    v * 2
}
```
- **Performance:** Non-escaping labels (including through `if`, `match`, `else`, and generic `L: Label<T>` helpers) compile to a **single direct LLVM `br` (`jmp`)** — zero runtime overhead! Jumps crossing `Drop`/`defer`/`handle` or loops automatically unwind safely so all cleanups run.

## 3. Build Custom Control Primitives (Trailing Blocks & Operators)
Prefer stdlib loop/collection primitives over manual `let mut i = 0; while(...)`:
- `for_n(n) { i => ... }`, `for_range(start, end) { i => ... }`
- `find_idx(n) { i => ... }`, `any_of(n) { i => ... }`, `all_of(n) { i => ... }`
- `Vec::filled(len, val)`, `HashMap::get_or(&mut m, k) { init }`, `HashMap::push_at(&mut m, k, v)`

**Make illegal states & forgotten cleanups unrepresentable** by wrapping paired operations (`open`/`close`, `push`/`pop`, `save`/`restore`, `lock`/`unlock`, speculative rollback) in **scoped trailing-block combinators** using **generic effect-polymorphic `Fn` bounds** (never `fn(...)`, so closures monomorphize, capture `&mut`, and stack-allocate with zero heap allocs):
```glorious
fn with_scope<R, F, e: EffectRow>(s: &mut State, body: F) -> R / {| e}
where F: Fn<(&mut State,), Output = R, Effects = {| e}> {
    let mark = enter(s);
    let out = body(s);
    leave(s, mark);
    out
}
// Multi-block control primitive: `branch(cond) { then_arm } { else_arm }`
fn branch<R, F, G, e: EffectRow>(c: Bool, a: F, b: G) -> R / {| e}
where F: Fn<((),), Output = R, Effects = {| e}>, G: Fn<((),), Output = R, Effects = {| e}> { ... }
```
- Declare custom operators with `infixl N op`, `infixr N op`, `prefix N op`; implicit conversions with `coerce name`; linear-capture-sharing branches with `E: Environment<'e>` + `RunsIn<E, ...>`.

## 4. Correct-by-Construction Protocols with Linear Types (`Use<[1, 1]>`)
Usage multiplicities are enforced statically by the compiler:
- `Use<[0, *]>` — freely copyable & droppable (`impl Use<[0, *]> for MyPod {}`).
- `Use<[0, 1]>` — affine (used at most once; `Drop` types, `Vec`, `String`).
- **`Use<[1, 1]>` — linear (MUST be consumed *exactly once* on every path — cannot be duplicated, silently dropped, or discarded by `_`).**

Use linear tokens whenever forgetting a finishing step is a bug (transactions, barriers, open writers, state transitions, channel slots):
```glorious
struct OpenNode { mark: usize }
impl Use<[1, 1]> for OpenNode {}        // explicit linear [1, 1]: compiler forces every path to finish!
fn finish(p: &mut Parser, tok: OpenNode, k: Kind) { ... }
// Generic functions accepting linear values MUST bound `T: Use<[1, 1]>`:
fn pass<T>(x: T) -> T where T: Use<[1, 1]> { x }
```

## 5. Algebraic Effects & Tail-Resumptive Handlers (`effect`, `handle`)
Use effects to eliminate deep context/emitter/DI parameter threading (`(p, cx, s, out)`) and keep code portable across backends:
```glorious
effect Emit { line(String) -> () }
fn emit_all() / {Emit} { line(String::from("ret void")) }

// Tail-resumptive handler (`k(...)` in tail position => direct call, zero fiber allocation):
fn collect<T, e: EffectRow>(body: fn() -> T / {Emit | e}) -> (T, Vec<String>) / {| e} {
    let mut out: Vec<String> = Vec::new();
    let r = handle(body()) { line(s, k) => Vec::push(&mut out, s); k(()) };
    (r, out)
}
```
- Pure functions carry `/ {}`; effect-polymorphic combinators carry `e: EffectRow` and `/ {| e}`.
- Aborting ops (`break(B) -> !`) omit `k` in the handler arm and return directly.

## 6. Variadic `Spread` & Streaming Tuple DSLs
Eliminate `String::from(...) + ...` allocation chains and repetitive multi-arg builders using traits + `(H, ..R)` (`Spread`) or tuple impls that stream directly into a buffer:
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
```

## 7. Quick Syntax & Stage-2 Checklist
- **Parens & lazy blocks:** `if(c) { ... }`, `match(x) { ... }`, `while({ cond }) { ... }`, `a and { b }`, `a or { b }`.
- **Narrowing casts:** `as` traps on overflow when narrowing widths; mask with `int_and` first when bit-truncating.
- **Stage-2 `&str` coercion:** Pass `.as_str()` explicitly when passing `&String` to non-generic `&str` parameters or callbacks.
