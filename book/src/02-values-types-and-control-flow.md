# Chapter 2: Values, Types, and Control Flow

Glorious looks familiar on the surface — `struct`, `enum`, `let`, `let mut`, `fn`, `match` — until you notice something startling: **there is no built-in `bool` type, and `if`, `else`, `and`, `or`, `not`, `when`, `while`, `loop`, `for_n`, and `return` are all ordinary functions in the standard prelude.**

Understanding this single design choice unlocks the rest of the language.

---

## Primitive Types and Bindings

Glorious ships with fixed-width integers, pointer-sized integers, IEEE-754 floats, Unicode scalar values, strings, slices, fixed arrays, and tuples:

| Category | Types | Notes |
|---|---|---|
| Signed integers | `i8`, `i16`, `i32`, `i64`, `isize` | Checked overflow; `i64` is the default integer literal type |
| Unsigned integers | `u8`, `u16`, `u32`, `u64`, `usize` | Explicit suffixes like `0u32`, `64usize` |
| Floating-point | `f32`, `f64` | IEEE-754; `f64` is the default float literal type |
| Text & chars | `char`, `&str`, `String` | UTF-8 strings; `String` is owned (`Use<[0, 1]>`) |
| Unit & Never | `()`, `!` | `!` is the diverging type (`abort`, `break`, `return`) |
| Compounds | `(A, B)`, `[T; N]`, `&[T]`, `&mut [T]` | Fixed arrays, slices, arbitrary-arity tuples |

Bindings are immutable by default; opt into mutability with `let mut`:

```glorious
let limit: usize = 64;
let mut total: i64 = 0;
total = total + 10;
```

> **Pitfall — narrowing casts trap on overflow:** In Glorious, `as` performs checked narrowing. If you intentionally want C-style bit truncation (for example, taking the low 8 bits of an integer), mask first with `int_and(x, 0xff)` before casting.

---

## Structs, Enums, and Pattern Matching

Structs and enums follow clean algebraic data type syntax:

```glorious
struct Point {
    x: f64,
    y: f64,
}
impl Use<[0, *]> for Point {}

enum Shape {
    Circle(f64),
    Rect(f64, f64),
    Empty,
}
```

Notice the `impl Use<[0, *]> for Point {}` line. By default, user-defined structs are **affine** (`Use<[0, 1]>` — moved on use, never implicitly copied). Adding `impl Use<[0, *]> for Point {}` marks `Point` as freely copyable, analogous to Rust's `#[derive(Copy, Clone)]` (Chapter 3 covers the full multiplicity spectrum).

Pattern matching uses `match(subject) { ... }`:

```glorious
fn area(s: &Shape) -> f64 {
    match(s) {
        &Shape::Circle(r) => 3.141592653589793 * r * r,
        &Shape::Rect(w, h) => w * h,
        &Shape::Empty => 0.0,
    }
}
```

Notice that `match` itself is a prelude function:

```glorious
// From library/prelude/core.glorious
#[inline(always)]
fn match<S, R, F, E: EffectRow>(subject: S, arms: F) -> R / E
where
    F: Fn<(S,), Output = R, Effects = E> + Use<[1, 1]>,
    S: Use<[1, 1]>,
    R: Use<[1, 1]>
{ tail arms(subject) }
```

The `{ Pat => expr, ... }` block after `match(subject)` is a **pattern callable** passed as a trailing block. Because `S: Use<[1, 1]>` and `R: Use<[1, 1]>`, `match` works seamlessly on linear values as well as copyable ones.

---

## One Algebra for `Bool`, `Option`, and `Result`

Rust maintains three parallel branching universes: `bool` (`if`, `&&`, `||`, `!`), `Option<T>` (`if let`, `let else`, `.and_then`, `.or_else`, `.unwrap_or_else`, `.ok_or`), and `Result<T, E>` (all the same combinators again, plus `.ok()`, `.map_err()`, and `?`).

Glorious collapses all three into **five lines** in `library/prelude/core.glorious`:

```glorious
enum Result<T, E> { Ok(T), Err(E) }

type Option<T> = Result<T, ()>;
type Bool      = Result<(), ()>;

let Some: fn(_) -> Result<_, ()> = Ok;
let None = Err(());
let true: Result<(), ()>  = Ok(());
let false: Result<(), ()> = Err(());
```

**Truth is `Ok(...)`; falsehood is `Err(...)`.**

Because `Bool`, `Option<T>`, and `Result<T, E>` are literally the same `Result` type, a single 5-operator algebra (`if`, `else`, `and`, `or`, `not`, plus `when` and automatic `Result<T, E>` → `Option<T>` coercion) handles all three:

| Operator / Function | Meaning on `Result<Found, Miss>` |
|---|---|
| `if(cond) { found => ... }` | Runs body with `found` on `Ok(found)`; on `Err(_)`, returns `Err(body)` (giving back the unexecuted closure and its captures!) |
| `val else { miss => ... }` | Unwraps `Ok(v)` or runs fallback on `Err(miss)` |
| `lhs and { found => rhs }` | Lazy short-circuiting bind: if `Ok(found)`, evaluates `rhs(found)`; else propagates `Err` |
| `lhs or { miss => rhs }` | Lazy fallback chain: if `Ok(v)`, returns `Ok(v)`; else evaluates `rhs(miss)` |
| `not(val)` | Swaps `Ok(found) <-> Err(miss)` |
| `when(cond) { found => ... }` | One-sided branch returning `()` |

Let's see how this eliminates combinator soup in practice:

```glorious
fn parse_port(raw: Option<&str>, fallback: Option<u16>) -> u16 {
    raw
        and { s => parse_u16(s) }
        or { fallback }
        else { 8080u16 }
}
```

Compare that with Rust's `.and_then(|s| parse_u16(s).ok()).or_else(|| fallback).unwrap_or(8080)`:

- There is no `.ok()` needed because `coerce option` automatically forgets the `Err` payload when converting a `Result<T, E>` to an `Option<T>` (`Result<T, ()>`).
- There is no `if let Some(u) = lookup(id)` special syntax — `when(lookup(id)) { u => greet(u) }` passes the unwrapped payload directly into the trailing block!
- There is no `let Some(x) = opt else { ... }` special syntax — `let x = opt else { return(default, @my_fn) };` uses the exact same `else` operator!

### Pattern Testing with `is`

The `is` test integrates directly into the same algebra via `coerce branch_result`:

```glorious
when(shape is Shape::Circle(r)) {
    say(str_cat(("radius = ", format(&r))))
};
```

And you can combine `is` with `and`, `or`, `not`, `if`, and `else` without changing idioms.

### Sharing Linear Captures Across Mutually Exclusive Branches

Look back at the signature of `if` in `library/prelude/core.glorious`:

```glorious
fn if<'e, Env, Found, Miss, Out, Body, E: EffectRow>(
    condition: Result<Found, Miss>,
    body: Body
) -> Result<Out, Body> / E
where
    Env: Environment<'e>,
    Body: RunsIn<Env, (Found,), Output = Out, Effects = E> + Use<[1, 1]>,
    Found: Use<[1, 1]>,
    Out: Use<[1, 1]>
```

Why does `if` return `Err(body)` when `condition` is `Err`? Because **if the `then` branch did not run, any linear resource captured by `body` was NOT consumed!** `else` and `or` receive that unexecuted `body` in the same branded environment `Env` and run the next branch *in its place* over those exact same captured variables:

```glorious
// `tx` is linear (`Use<[1, 1]>`), yet all three mutually exclusive branches use it!
let outcome = if(is_vip) { commit_fast(tx) }
    or { if(is_valid) { commit(tx) } }
    else { rollback(tx) };
```

That's not a compiler hardcoding `if`/`else` — it is a completely general property of `Environment<'e>` and `RunsIn<Env, ...>` in the prelude!

---

## Loops as Library Functions

Loops in Glorious are ordinary prelude functions built on a single algebraic effect, `LoopControl<B>` (from `library/prelude/world.glorious`):

```glorious
effect LoopControl<B> {
    break(B) -> !,
    continue() -> !
}

fn loop<T, U, E: EffectRow>(body: fn() -> T / LoopControl<U> + E) -> U / E
where U: Use<[1, 1]> {
    handle body() {
        _ => tail loop(body),
        break(value) => value,
        continue() => tail loop(body)
    }
}
```

Notice `tail loop(body)` — Glorious has an explicit **`tail` keyword** guaranteeing tail-call elimination so `loop` compiles to a zero-overhead machine jump.

Built on top of `loop`, the prelude provides ergonomic, zero-allocation loop combinators:

```glorious
// `while` takes a lazy condition block `{ ... }`
let mut i: usize = 0;
while({ i < 5 }) {
    say(format(&i));
    i = i + 1
};

// Counted loops with trailing blocks
for_n(5) { idx =>
    say(format(&idx))
};

for_range(2, 6) { idx =>
    say(format(&idx))
};

// Counted loop with early exit via `break(())` / `continue()`
for_n_break(100) { idx =>
    when(idx * idx > 50) { break(()) };
    say(format(&idx))
};

// Functional index combinators (zero iterator boilerplate)
let sum = fold_n(10, 0i64) { acc, idx => acc + (idx as i64) };
let squares = map_n(5) { idx => idx * idx };
let first_big = find_idx(100) { idx => idx * idx > 40 };
```

Also available in the prelude: `for_n_rev`, `repeat_n`, `loop_state`, `any_of`, `all_of`, `find_map_n`, `find_map_rev`, and `filter_map_n`.

---

## Trailing Blocks, First-Class Labels, and Custom Operators

Three small features turn library code into zero-macro syntax:

### 1. Trailing Blocks

When a function's final argument is a callable, pass a `{ ... }` block directly after the argument list (or even with no parens for zero-arg functions like `loop { ... }`):

```glorious
fn with_bracket<R, F, E: EffectRow>(tag: &str, body: F) -> R / {Console | E}
where F: Fn<(), Output = R, Effects = {Console | E}> {
    say(str_cat(("<", tag, ">")));
    let result = body();
    say(str_cat(("</", tag, ">")));
    result
}

// Call site reads like built-in syntax:
with_bracket("section") {
    say("inside section")
};
```

### 2. First-Class Zero-Cost Labels (`@fn`, `@lbl`)

Every function `fn foo(...) -> R` implicitly binds a first-class label `@foo` of type `Label<R>`. You can also introduce scoped labels with `@outer { ... }`:

```glorious
fn find_first_pair(limit: usize, target: usize) -> Option<(usize, usize)> {
    @search {
        for_n(limit) { a =>
            for_n(limit) { b =>
                when(a + b == target and { a < b }) {
                    break_at(Some((a, b)), @search)
                }
            }
        };
        None
    }
}
```

And because labels are values implementing `Label<T>`, you can pass `@fn_name` into **ordinary generic helper functions**! That is how the prelude implements `try`, `ensure`, and `some_or_leave` — with zero special `?` syntax in the compiler:

```glorious
fn parse_config(a: Result<i64, &str>, b: Result<i64, &str>) -> Result<i64, &str> {
    let x = try(a, @parse_config);
    let y = try(b, @parse_config);
    ensure(x + y > 0, @parse_config, fn() { "sum must be positive" });
    Ok(x + y)
}
```

You can write your own control-flow helpers just as easily:

```glorious
fn ret_if<T, L>(cond: Bool, val: T, target: L)
where L: Label<T> {
    when(cond) { return(val, target) }
}
```

In SSA and native codegen, every `Label<T>` jump compiles to a direct machine branch while still executing all `defer` and `Drop` cleanups in every exited scope.

### 3. Custom Operators and `ref` Borrowing

Operators in Glorious are declared with associativity and precedence:

```glorious
infixl 6 +
infixr 1 else
prefix 8 not
```

Comparison operators carry an optional `ref` fallback (`infix 4 == ref eq`) so comparing non-copyable types like two `String`s borrows both operands (`eq(&a, &b)`) instead of moving them!

```glorious
let a = String::from("glorious");
let b = String::from("glorious");
// Neither `a` nor `b` is moved by `==`:
if(a == b) { say(a) } else { say(b) };
```

---

## Putting It Together

See the runnable, CI-verified example in `book/examples/ch02_control_flow.glorious` demonstrating unified `Bool`/`Option`/`Result` chains, `and`/`or`/`else`/`when`, labeled `break_at`, custom `ret_if`, and `for_n`/`fold_n`.

> **Coming from Rust?**
> - Replace `if cond { ... }` with `if(cond) { ... }`.
> - Replace `a && b` / `a || b` with `a and { b }` / `a or { b }`.
> - Replace `if let Some(x) = opt { ... }` with `when(opt) { x => ... }`.
> - Replace `opt.unwrap_or_else(|| d)` with `opt else { d }`.
> - Replace `res?` with `try(res, @current_fn)` or `res else { e => return(Err(e), @current_fn) }`.
> - Replace `while cond { ... }` with `while({ cond }) { ... }`.

In Chapter 3, we go deeper into Glorious's signature superpower: quantitative ownership and linear types (`Use<[1, 1]>`).
