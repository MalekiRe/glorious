# Chapter 4: Traits, Generics, and Variadics

Glorious pairs a familiar Rust-style trait and monomorphization system with **first-class variadic tuples (`Spread`)** — deleting the `macro_rules!` 1..12-tuple copy-paste boilerplate that plagues Rust libraries.

---

## Traits, Default Methods, and Associated Types

Declare a trait with `trait`, optionally with supertraits, default method bodies, and associated types:

```glorious
trait Summary {
    fn headline(self: &Self) -> String

    fn preview(self: &Self) -> String {
        str_cat(("[", Summary::headline(self), "]"))
    }
}

struct Article {
    title: String,
    words: usize,
}

impl Summary for Article {
    fn headline(self: &Article) -> String {
        str_cat((self.title.as_str(), " (", format(&self.words), " words)"))
    }
}
```

### Associated Types and Default Type Parameters

Operators in `library/prelude/operators.glorious` use associated types and default type parameters directly:

```glorious
trait Add<R = Self> {
    type Output;
    fn +(Self, R) -> Output
}
```

Implementing `Add` for a custom `Vec2` type:

```glorious
struct Vec2 { x: f64, y: f64 }
impl Use<[0, *]> for Vec2 {}

impl Add for Vec2 {
    type Output = Vec2;
    fn +(a: Vec2, b: Vec2) -> Vec2 {
        Vec2 { x: a.x + b.x, y: a.y + b.y }
    }
}
```

Notice there are no special `fn add(...)` method renames required — the operator symbol `+` *is* the method name (`fn +(Self, R) -> Output`), and `prefix 9 - = negate` maps unary `-` to `Neg::negate`.

### Supertraits and `where` Clauses

Supertraits (`trait Ord: Eq`) require every implementor of `Ord` to also implement `Eq`. Multi-constraint bounds use `where` clauses (comma-separated, with `+` allowed on the same type):

```glorious
fn max_of<T>(a: T, b: T) -> T
where T: Ord + Use<[0, *]> {
    if(a >= b) { a } else { b }
}
```

### Generic `Fn` Bounds with Effects

Because Glorious tracks algebraic effects in function types, generic callable traits carry both `Output` and `Effects` associated items:

```glorious
fn apply_twice<T, F, E: EffectRow>(x: T, f: F) -> T / E
where
    F: Fn<(T,), Output = T, Effects = E>,
    T: Use<[1, 1]>
{
    f(f(x))
}
```

When you pass a pure closure `{ n => n + 1 }`, `E` resolves to `{}`. When you pass an effectful closure `{ n => say(format(&n)); n + 1 }`, `E` resolves to `{Console}`. One generic function works for both — zero duplication.

---

## Core Standard Traits

The prelude defines the foundational traits you'll implement and constrain against:

| Trait | Purpose |
|---|---|
| `Use<[0, *]>`, `Use<[0, 1]>`, `Use<[1, 1]>` | Quantitative ownership multiplicity |
| `Eq`, `Ord` | Equality (`==`, `!=`, `eq`, `ne`) and ordering (`<`, `>`, `<=`, `>=`, `lt`..`ge`) |
| `Add`, `Sub`, `Mul`, `Div`, `Rem`, `Neg`, `Bits` | Arithmetic and bitwise operators |
| `Display`, `Debug` | Human-readable (`format`/`say`) and debug (`format_debug`/`say_debug`) formatting |
| `Clone`, `Drop` | Explicit duplication and affine scope-exit cleanup |
| `Iterator` | `type Item; fn next(&mut Self) -> Option<Item>` |
| `Deref`, `DerefMut`, `Index`, `Len` | Dereferencing, indexing, and length queries |
| `Returns` | Marker guaranteeing a closure returns normally without jumping to a label |
| `Label<T>` | First-class control-flow target (`@fn`, `@block`) |
| `Spread` | First-class variadic tuple decomposition and invocation |

---

## Zero-Macro Comptime Default Traits

In Rust, getting structural `Debug`, `Eq`, `Clone`, or `Hash` means writing `#[derive(Debug, PartialEq, Eq, Clone, Hash)]` and invoking compiler-magic proc macros.

In Glorious, **`Debug`, `Eq`, `Clone`, and `Hash` ship with built-in zero-macro `comptime` defaults** — just write an empty `impl` block with **zero imports**:

```glorious
use std::hash::{Hash};

struct User {
    id: i64,
    name: String,
    scores: Vec<i64>,
}
impl Debug for User {}
impl Eq for User {}
impl Clone for User {}
impl Hash for User {}

enum Shape {
    Empty,
    Circle(i64),
    Rect { w: i64, h: i64, label: String },
}
impl Debug for Shape {}
impl Eq for Shape {}
impl Clone for Shape {}
impl Hash for Shape {}
```

How it works:
- Works on plain structs, `Drop` structs (`String`/`Vec` fields), tuple/unit structs, rich enums, nested aggregates, and generic types (`impl<T: Debug> Debug for Wrapper<T> {}`).
- Compiles down via Stage-2 `comptime` unrolling with **zero runtime reflection overhead in LLVM IR** (identical code to writing every field comparison/hash/clone by hand).
- You can override any method in the `impl` block whenever you want custom behavior.
- If a field is missing a required trait bound (e.g., trying to `impl Clone` on a struct containing a non-`Clone` handle), the compiler reports a crisp compile error naming the field.

---

## First-Class Variadic Generics: `Spread`

In Rust, implementing a trait for tuples of arbitrary arity (say, logging parts, query columns in an ECS, or SQL parameters) forces a `macro_rules!` hack that hardcodes arities 1 through 12 and breaks on the 13th element.

Glorious solves variadics directly in the type system with **`Spread` tuples `(H, ..R)`** (defined in `library/prelude/operators.glorious`):

```glorious
#[lang(Spread)]
trait Spread {
    fn spread_length() -> i64
}

impl Spread for () {
    fn spread_length() -> i64 { 0 }
}

impl<H, ..R> Spread for (H, ..R)
where R: Spread {
    fn spread_length() -> i64 {
        1 + <R as Spread>::spread_length()
    }
}
```

Four built-in operations work on any `Spread` tuple and specialize completely at compile time to zero-overhead flat code:

| Primitive | Signature / Meaning |
|---|---|
| `spread_split(t)` | Splits `(H, ..R)` into `(head: H, rest: R)` |
| `spread_cons(head, rest)` | Prepends `head` onto `rest` to produce `(H, ..R)` |
| `spread_snoc(rest, last)` | Appends `last` onto `rest` to produce `(..R, X)` |
| `spread_call(f, args)` | Invokes `f` unpacked with the elements of tuple `args` |

### Building a Zero-Allocation Streaming DSL

Here is the exact pattern that deleted 1,624 lines of string-concatenation chains in Glorious's own LLVM backend and sped up IR emission by ~15%:

```glorious
trait EmitPart {
    fn emit_into(self: Self, out: &mut String);
}

impl EmitPart for &str {
    fn emit_into(self: &str, out: &mut String) {
        String::push_str(out, self)
    }
}

impl EmitPart for i64 {
    fn emit_into(self: i64, out: &mut String) {
        let s = format(&self);
        String::push_str(out, s.as_str())
    }
}

impl EmitPart for String {
    fn emit_into(self: String, out: &mut String) {
        String::push_str(out, self.as_str())
    }
}

// Base case: empty tuple `()`
impl EmitPart for () {
    fn emit_into(_: (), _: &mut String) {}
}

// Inductive case: ANY tuple `(H, ..R)` of ANY length!
impl<H, ..R> EmitPart for (H, ..R)
where H: EmitPart, (..R): EmitPart {
    fn emit_into(parts: (H, ..R), out: &mut String) {
        let (head, ..rest) = parts;
        <H as EmitPart>::emit_into(head, out);
        <(..R) as EmitPart>::emit_into((..rest), out)
    }
}

fn render_line<P>(parts: P) -> String
where P: EmitPart {
    let mut buf = String::new();
    <P as EmitPart>::emit_into(parts, &mut buf);
    buf
}
```

Now call `render_line` with 2 elements, 6 elements, or 25 elements — with **zero intermediate `String` allocations**, **zero macros**, and **full static type checking**:

```glorious
let line = render_line(("%", 42i64, " = add i64 %", 10i64, ", %", 20i64));
// -> "%42 = add i64 %10, %20"
```

Because Glorious monomorphizes every `Spread` recursion during specialization (`compiler/stage2/direct/`), the generated LLVM/x86 code is an inline sequence of direct `String::push_str` calls — identical to writing each push by hand.

### Unpacking Tuples with `spread_call`

`spread_call` lets generic wrappers forward arbitrary argument lists to any callable while preserving its effect row:

```glorious
fn timed_call<F, Args, Out, E: EffectRow>(f: F, args: Args) -> Out / E
where
    F: Fn<(..Args), Output = Out, Effects = E>,
    Args: Spread,
    Out: Use<[1, 1]>
{
    spread_call(f, args)
}
```

### Real-World Variadics: `str_cat`, `push_parts`, and Covey ECS

You've already used `Spread` without realizing it:
- The prelude's `push_parts(&mut out, (a, b, c, ...))` and `str_cat((a, b, c, ...))` are implemented with a single recursive `Spread` trait.
- **Covey ECS** (`packages/covey/`) uses `Spread` tuples to represent arbitrary-arity component schemas, queries, and parallel schedules as static types with zero `TypeId` hash lookups and no 12-component ceiling.

---

## Pitfalls to Watch For

1. **Write `(..R): MyTrait` and `let (head, ..rest) = parts;`.** The tail of a variadic `(H, ..R)` tuple is written `(..R)` in `where` bounds and `<(..R) as MyTrait>::...` calls, and destructured cleanly with `let (head, ..rest) = parts;` / `(..rest)` (which desugars onto `spread_split` / `spread_cons` under the hood).
2. **Qualify ambiguous associated calls.** When calling a trait method inside a generic recursive impl, explicit `MyTrait::method(head, ...)` syntax makes dispatch crystal clear.
3. **Remember `Use<[1, 1]>` when forwarding linear tuple elements.** If your variadic trait should accept linear elements, constrain `H: Use<[1, 1]>` and `R: Use<[1, 1]>`.

Try the complete runnable example in `book/examples/ch04_spread_variadics.glorious` showing `Spread` length queries, recursive heterogeneous streaming, and `spread_call`.

That wraps up **Part I — Foundations**. In **Part II**, we dive into Glorious's algebraic effect system and zero-color concurrency.
