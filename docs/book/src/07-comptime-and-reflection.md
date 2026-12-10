# Chapter 7: Comptime and Reflection

Rust splits metaprogramming into three awkward mechanisms: `const fn` (a restricted subset that still lacks generics and reflection), `macro_rules!` (hygienic token rewriting), and procedural macros (separate crates that parse Rust inside Rust and add seconds to every build). Zig's `comptime` unifies metaprogramming brilliantly, but without effect tracking or borrow safety.

Glorious gives you **effect-checked `comptime`** paired with **built-in, privacy-respecting reflection (`std::reflect`)** — zero proc macros, zero `#[derive(...)]` boilerplate, and zero runtime overhead for structural code generation.

---

## Pure `comptime { ... }` Blocks

Any expression wrapped in `comptime { ... }` is evaluated by the compiler's Stage-2 compile-time interpreter (`compiler/stage2/comptime/`) and folded straight into a constant in Core IR and SSA:

```glorious
fn fact(n: i64) -> i64 {
    if(n <= 1) { 1 } else { n * fact(n - 1) }
}

const FACT_10: i64 = comptime { fact(10) };

fn build_squares() -> [i64; 8] {
    let mut out = [0; 8];
    for_n(8) { i =>
        out[i] = (i as i64) * (i as i64)
    };
    out
}

const SQUARES: [i64; 8] = comptime { build_squares() };
```

When you inspect the generated SSA for `FACT_10`, there is no loop and no call to `fact` — only the literal constant `3628800`.

### Effect Purity Is Statically Enforced

Because Glorious tracks effects in every function's type, **`comptime { ... }` requires an empty effect row `/ {}`**:

- Calling `say(...)` (`Console`), `read_text(...)` (`FileRead`), or touching sockets (`Net`) inside `comptime` is a static type error.
- Reading a runtime local variable inside `comptime { ... }` is rejected with a clear diagnostic.
- Non-terminating compile-time code is bounded: infinite loops hit the evaluator's step limit, infinite recursion hits the recursion-depth limit, and integer division by zero fails cleanly at compile time instead of hanging the build.

---

## `comptime` Value Parameters and Dead-Branch Elimination

Just like Zig, a function parameter marked `comptime` is specialized at each call site and dead branches are eliminated completely before SSA codegen:

```glorious
fn pow_n(comptime N: usize, x: i64) -> i64 {
    if(N == 0) { 1 } else { x * pow_n(N - 1, x) }
}

fn transform(comptime DOUBLE: Bool, comptime BIAS: i64, x: i64) -> i64 {
    let scaled = if(DOUBLE) { x * 2 } else { x };
    scaled + BIAS
}
```

Calling `pow_n(4, v)` specializes into `v * v * v * v` with zero loop or recursion overhead. Calling `transform(false, 10, v)` eliminates the `if(DOUBLE)` branch completely, leaving `v + 10`.

If you accidentally pass a runtime variable to a `comptime` parameter, the compiler rejects it with `"not known at compile time"`.

---

## `std::comptime`: Structural Metaprogramming Without Macros

`library/std/comptime.glorious` provides compile-time assertions, type layout queries, loop unrolling, and zero-overhead struct field iteration:

### Compile-Time Assertions and Layout Queries

```glorious
use std::comptime::{
    comptime_assert, size_of, align_of, type_name, field_count,
    size_of_val, align_of_val, type_name_of, field_count_of
};

#[repr(C)]
struct PacketHeader {
    magic: u32,
    version: u16,
    flags: u16,
    length: u64,
}

fn verify_packet_abi() {
    comptime_assert(size_of<PacketHeader>() == 16usize, "PacketHeader must be 16 bytes");
    comptime_assert(align_of<PacketHeader>() == 8usize, "PacketHeader must be 8-byte aligned");
    comptime_assert(field_count<PacketHeader>() == 4usize, "PacketHeader must have 4 fields");
}
```

If a `comptime_assert` fails, compilation aborts immediately with your exact message string — which is how `glorious-bindgen --verify-layout` (Chapter 9) guarantees C struct ABI compatibility at compile time.

### Zero-Overhead Field Unrolling: `for_fields` and `for_fields_mut`

Here is where proc macros disappear. `for_fields(&v) { name, field => ... }` and `for_fields_mut(&mut v) { name, field => ... }` unroll at compile time into straight-line code where `name` is a `&'static str` constant and `field` has the **exact concrete `&FieldTy` / `&mut FieldTy` type** of each field!

Write a generic serializer **once** — no `#[derive(Serialize)]`, no proc-macro crate, zero runtime reflection overhead in SSA:

```glorious
use std::comptime::{for_fields, for_fields_mut, type_name_of};

trait Encode {
    fn encode(self: &Self, out: &mut String);
}

impl Encode for i64 {
    fn encode(self: &i64, out: &mut String) {
        let s = format(self);
        String::push_str(out, s.as_str())
    }
}

impl Encode for &str {
    fn encode(self: &&str, out: &mut String) {
        String::push_str(out, "\"");
        String::push_str(out, *self);
        String::push_str(out, "\"")
    }
}

fn encode_struct<T>(v: &T) -> String {
    let mut out = String::from("{");
    let mut first = true;
    for_fields(v) { name, field =>
        when(not(first)) { String::push_str(&mut out, ", ") };
        first = false;
        String::push_str(&mut out, name);
        String::push_str(&mut out, ":");
        Encode::encode(field, &mut out)
    };
    String::push_str(&mut out, "}");
    out
}
```

And with `for_fields_mut`, you can mutate every field of a struct generically:

```glorious
struct Metrics { hits: i64, misses: i64 }

fn double_all_i64(m: &mut Metrics) {
    for_fields_mut(m) { name, field =>
        *field = *field * 2
    }
}
```

This exact `for_fields` mechanism is what powers `std::soa::SoaVec<T>` and `GpuSoa<T>` (Chapter 10): pass any plain struct, and `std::soa` computes every column's element size, alignment, and byte offset completely at compile time.

### Compile-Time Loop Unrolling: `unroll`

`unroll(COUNT) { i => ... }` requires a compile-time-known `usize` and stamps out `COUNT` sequential copies of the body with constant `i`:

```glorious
use std::comptime::unroll;

fn dot4(a: &[f32; 4], b: &[f32; 4]) -> f32 {
    let mut sum: f32 = 0.0f32;
    unroll(4usize) { i =>
        sum = sum + a[i] * b[i]
    };
    sum
}
```

---

## Built-In, Privacy-Respecting Reflection (`std::reflect`)

Whereas `std::comptime` runs at compile time with zero runtime representation, `library/std/reflect.glorious` provides **runtime reflection** for debugging, inspectors, config editors, and devtools — automatically available on **every struct and enum** with zero `#[derive(Reflect)]` attributes.

### Core Types and Functions

- `type_info<T>() -> TypeInfo` — returns `TypeInfo { name, kind: TypeKind, public: Bool, variants: Vec<VariantInfo> }`.
- `describe<T>(v: &T) -> Described` — converts any value into a structured tree (`WholeValue`, `FloatValue`, `FlagValue`, `CharValue`, `TextValue`, `StructValue`, `ListValue`, `OpaqueValue`).
- `set_field<T>(v: &mut T, field: &str, text: &str) -> Result<Described, String>` — parses and assigns a field by name at runtime with full type and range validation.

### Strict Privacy by Default (and `unsafe` Escape Hatch)

Reflection in many languages silently shatters module encapsulation by exposing private fields to any caller. Glorious refuses to break invariants:

- **Safe `type_info`, `describe`, and `set_field` strictly respect `pub` visibility.** Private types appear as `TypeKind::KindOpaque` / `Described::OpaqueValue`, and private fields are omitted from `describe` and rejected by `set_field` — so a private linear token or invariant-bearing struct stays completely sealed.
- **Devtools, debuggers, and serializers that legitimately need raw inspection** can opt into `unsafe`:
  - `unsafe { type_info_unchecked<T>() }`
  - `unsafe { describe_unchecked(&v) }`
  - `unsafe { set_field_unchecked(&mut v, "secret", "42") }`

```glorious
use std::reflect::{type_info, describe, set_field};

pub struct Config {
    pub port: i64,
    pub host: String,
    secret_key: i64, // private!
}

fn inspect_and_update(cfg: &mut Config) / {Console} {
    let info = type_info<Config>();
    say(str_cat(("type: ", info.name)));

    // Safe `set_field` succeeds on `pub` fields and rejects private fields:
    let _ = set_field(cfg, "port", "9090");
    let denied = set_field(cfg, "secret_key", "0"); // Err(...)!
    say(str_cat(("port=", format(&cfg.port), " private_denied=", format(&denied.is_err()))))
}
```

---

## Choosing Between `std::comptime` and `std::reflect`

| Need | Use | Runtime Cost |
|---|---|---|
| Serialization, Struct-of-Arrays layouts, ABI layout checks, generic field transforms | `std::comptime` (`for_fields`, `size_of`, `comptime_assert`) | **Zero** (fully unrolled & folded before SSA) |
| Dynamic property editors, live debuggers, runtime CLI overrides (`--set key=val`) | `std::reflect` (`type_info`, `describe`, `set_field`) | Small runtime tree/dispatch, zero `#[derive]` required |

---

## Common Pitfalls

1. **Expecting `comptime` to run side effects.** `comptime { ... }` is pure (`/ {}`) by design so builds stay hermetic and reproducible.
2. **Using `std::reflect` in hot inner loops.** Use `std::comptime::for_fields` when types are known statically; reserve `std::reflect` for dynamic inspection boundaries.
3. **Forgetting `pub` on reflected struct fields.** If `describe(&v)` omits a field or `set_field` rejects it, check whether both the struct and the field are marked `pub`.

> **Coming from Zig or Rust?**
> - **From Zig:** Glorious's `comptime { ... }`, `comptime` parameters, and `for_fields` give you Zig's clean compile-time specialization while adding effect purity enforcement and full static borrow/linearity checking.
> - **From Rust:** You can delete your `serde_derive` / `proc-macro` build time for structural code — `for_fields` + traits cover generic serialization, hashing, and AoS↔SoA transforms directly in ordinary Glorious.

Run `book/examples/ch07_comptime_reflect.glorious` to test pure `comptime` tables, `comptime` specialization, `comptime_assert`, `for_fields` / `for_fields_mut`, `unroll`, and privacy-respecting `std::reflect`.

Next, Chapter 8 covers Glorious's `unsafe` boundary and hardware systems intrinsics (`std::atomic`, `ptr`, `mem`, `hint`, `bits`).
