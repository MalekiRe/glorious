# What is stable: the language as implemented, feature by feature

The input for freezing a first stable version. For each feature of the
language and its library it says what stage 1 (the Lean compiler in
`Glorious/`, the library in `library/`, the Rust VM in `vm/src/lib.rs`, the
native runtime in `vm/src/rt3.rs`) does today, and where that differs from
the specification.

**Sources.** "The spec" is `glorious-language-specification.md` at the
repository root (consolidated draft 1.0, 7 September 2026); "the library
spec" is `glorious-standard-library-specification.md`. The copies under
`~/Downloads/` are older: `glorious-language-specification(1)(1).md` is the
same draft 1.0 without the pre-alpha policy paragraph and with an `i64`
literal default (the root copy says `i32`, which is what the compiler does);
the other four are revisions 0.10 to 0.15 of an earlier "Minimal Language"
specification and are not compared here. "DEC *title*" is the section of
`docs/decisions.md` with that title (a long title may be cut after its
first words). "P*n*", "T*n*" and "U*n*" are the probe
programs in the appendix, run with `glorious run` (the Rust VM, `Main.lean`
`runOnVm`) and, where marked, `glorious native` (LLVM through clang `-O2`,
`Main.lean` 889-894).

**Status.**

- **stable**: implemented, held by test cases, and agrees with the spec or
  with a recorded decision that the spec should take over. A candidate to
  freeze as it is.
- **unstable**: implemented, but partial, differing from the spec without a
  recorded decision, known to be wrong in a case, or still being changed.
  Not to be frozen as it is.
- **not implemented**: the spec has it; the compiler refuses it or has no
  such thing.

A difference from the spec is marked **Δ**; the numbered list of every
difference is at the end ("Differences from the specification").

## 1. Text, tokens, literals

| feature | status | rests on | spec |
|---|---|---|---|
| UTF-8 source; a byte-order mark at the start skipped | stable | DEC "What the specification's audit turned away" | §3.1 |
| `//` and nestable `/* */` comments | stable | P16 | §3.1 |
| Integer literals: decimal, `0b`, `0o`, `0x`, `_` between digits, type suffixes | stable | P17; `tests/cases.cases` | §3.2 |
| Unsuffixed integer literal is `i32` unless its uses decide; too large is an error | stable | P12; `docs/soundness.md` F1 | §3.2 (root copy) |
| Float literals with `e` exponent and `f32`/`f64` suffix | stable | P18 | §3.2 |
| An unsuffixed float literal is `f64` even where `f32` is expected (`let a: f32 = 1.5` refused) | unstable | P18 | §3.2 says only "otherwise the default is f64"; whether the expected type selects the width is open |
| Character escapes `\n \r \t \0 \\ \' \" \xNN \u{..}`; surrogates refused | stable | P34; `tests/cases.cases` | §3.3 |
| Byte literals `b'x'`, byte strings `b"..."`; non-ASCII must be `\xNN` | stable | DEC "What the specification's audit turned away"; `tests/cases.cases` (61 cases) | §3.3 |
| `"..."` is `&'static str` | stable (decided) | DEC "`Str` gone", "`&[T]` is a slice, and every literal a `[T; N]`" | **Δ1** spec: `Str<'static>` |
| `()`, `(x)`, `(x,)` | stable | P35 | §3.4 |
| Words not reserved (`if`, `match`, `loop`, `true`, ...) are library names | stable | `library/prelude/core.glorious`, `world.glorious`; P (shadowing `if` as a local accepted) | §3.1 |
| `defer e;` (a cleanup run when the block is left) | stable | `Glorious/Syntax/Parser/Expr.lean` (`"defer"`); `tests/cases.cases` 570; P (`defer`) | **Δ2** not in the spec |
| `coerce f` (a declared coercion) | unstable | `Parser.lean` 433; `library/prelude/scalars.glorious` 159-165; DEC "Coercions are declared by the program" | **Δ3** spec §14: only structural coercions |
| `else if(c) { .. }` without braces | unstable | `Parser/Expr.lean` 195-201 (by the spelling `else`); P25 (accepted, lazy) | **Δ4** spec §5.4 and D37 reject it; DEC "No syntax for library names" still says it is refused |

## 2. Items and declarations

| feature | status | rests on | spec |
|---|---|---|---|
| `fn`, result arrow optional for `()`, `/ row` optional for `{}` | stable | P (unit arrow, `/ {}`) | §5.1 |
| No overloading: a name declared twice is refused | stable | P36 | §5.1, L02 |
| `struct` (record, tuple, unit), `enum`, `type` alias (transparent) | stable | `tests/cases.cases` (145 aliases) | §4.2, §4.3 |
| A struct that holds itself directly in every constructor is refused | stable | P40 | §4.2 |
| `const NAME: T = e;`, worked out at compile time on the Core machine | stable | P19; DEC "Constants are worked out at compile time" | §13.1 |
| A `const` initializer that writes output is accepted and its output lost | unstable | P49; `local://gaps.md` | **Δ5** §13.1: const normalization cannot perform I/O |
| `const { .. }` blocks in expressions | unstable | DEC "Constants are worked out at compile time" | **Δ6** not in the spec |
| Top-level `let NAME: T = e;` (global) | stable | P19 | §20 |
| Fixity declarations `infixl/infixr/infix/prefix N op [= path]`, 0..255, non-associative chains refused | stable | P26; DEC "What the specification's audit turned away" | §14 |
| Attributes: `#[repr(C)]` | unstable | `Parser.lean` 700-760 | **Δ7** only adds `T::c_size/c_write/c_read` for flat structs; values are not laid out as C's and cannot be passed to C (P47) |
| `#[repr(transparent)]`, `#[non_exhaustive]`, `#[export_name]` | unstable | `Parser.lean` 674-681 (accepted); nothing reads them (no other use in `Glorious/`) | **Δ8** spec §4.2, §16 give them meaning |
| `#![no_std]`, `#![no_implicit_prelude]` | unstable | `Parser.lean` 658-661; `Driver.lean` 466, 790 (`hasText src "#![no_std]"`: a search of the text, so the words in a comment count too) | §2.5 |
| `#[intrinsic]`, `#[fallback]` | unstable (internal) | `Parser.lean` 662-673 | **Δ9** not in the spec; library-only |
| Variadic tuples `(H, ..R)`, `f(..t)` | unstable | `library/prelude/operators.glorious` (Spread); DEC "Variadic implementations checked once" | **Δ10** not in the spec |

## 3. Types and data

| feature | status | rests on | spec |
|---|---|---|---|
| `i8..i128`, `u8..u128`, `usize`, `isize`, `f32`, `f64`, `char`, `!`, tuples, `[T; N]` | stable | `Glorious/Syntax/Ast.lean` 322-326 (builtin names); P48 | §4.1 |
| No `Int`; integers are sized | stable | DEC "No `Int`: integers are sized" | §4.1 (`docs/abi-3.md` §2 and §10.3 still name `Int`) |
| `usize`/`isize` are 8 bytes; x86-64 Linux is the only target | unstable | P14; `Lower/Layout.lean` 76-77; DEC "What C is given" | **Δ11** §4.4: target pointer width, with descriptors |
| `Bool = Result<(), ()>`, `Option<T> = Result<T, ()>`, `true`/`false`/`Some`/`None` as library constants | stable | `library/prelude/core.glorious` | §4.3 |
| Integer arithmetic checked; `as` checked; division by zero a stop | stable | P13; `library/prelude/intrinsics.glorious` 5-25; `docs/soundness.md` (stops) | §14, §18 |
| Floats: `f64` operations as intrinsics on its bits; decimal conversion and rounding by the runtime | stable | `intrinsics.glorious` 26-39; `rt3.rs` 300-316 (`glo3_float`) | §18 (NaN and signed-zero rules not checked here) |
| `&T`, `&mut T` | stable | `docs/soundness.md` F5, F6 | §9 |
| `&[T]`, `&mut [T]`, `&str` as two-word views (`SliceRef`, `SliceMut`, `StrRef`) | stable (decided) | `library/prelude/scalars.glorious` 148-154, 298-310 | **Δ1** spec: library `Slice`/`Str` |
| Raw pointers `*const T`, `*mut T` (prelude `Ptr<T>(usize)`, `PtrMut<T>(usize)`) | unstable | `scalars.glorious` 132-140, 324-363; DEC "Raw pointers are pointers natively" | §15.2; **Δ12** no `*p` dereference (`ptr_ref`/`ptr_load` instead); `std::ptr` has a second, different `Ptr`/`PtrMut` (`library/std/ptr.glorious`) |
| Layout: fields in order at their alignment; one tag byte then the variant's fields; no niches; self-holding types boxed | stable | `Glorious/Lower/Layout.lean`; `Glorious/Lay.lean`; P48 | §17.2 (spec: "an unsigned tag sufficient for the declared variants"; implemented as one byte, see `docs/unsafe.md`) |
| `size_of<T>()`, `align_of<T>()` | stable | `library/prelude/layouts.glorious`; DEC "size_of, align_of and NilRepresented" | library spec §22.1 |
| `dyn Trait` | not implemented (refused, as the spec wants) | P22 | §13.2 |
| Unsized types | not implemented (as the spec wants) | — | §4.1 |

## 4. Functions, callables, patterns

| feature | status | rests on | spec |
|---|---|---|---|
| Callables `fn(..) -> R / row { }`, `{ => e }`, `{ x => e }`, `{ (x, y) => e }` | stable | `tests/cases.cases` | §5.4 |
| A block given where a callable is wanted becomes one; otherwise it runs | stable | DEC "A block where no callable is wanted" | §5.4 |
| Trailing block arguments | stable | `library/prelude/world.glorious` (`loop { .. }`) | §5.4 |
| `move x`, `move (places) { .. }` | stable | P10; DEC "`move`, a fixity's function by its path" | §5.3, §8.2 |
| No implicit borrow or deref at a call | stable | P37 | §5.3 |
| Implicit function label `@f(v)` | stable | P4 | §5.5 |
| `x += e` refused | stable | `tests/cases.cases` 10805 | §5.3 |
| `a[i] = v` (by `Index::index_set` or in place) | unstable | `scalars.glorious` 365-371; DEC "Reading a part of a value with `drop`..." | **Δ13** §5.3: general assignment through indexing excluded |
| Dot calls `x.f(..)` with receiver adjustment | unstable (extension) | DEC "Dot calls by the receiver's type, as Rust's", "No syntax for library names" | **Δ14** §13.2: no method syntax in version 1 |
| Pattern callables, exhaustive; unreachable clause refused | stable | P35; `docs/soundness.md` F10 | §6.1, §6.2 |
| Patterns: binders, `_`, constants, tuples, arrays by length, structs, enums, references, `..` | stable | P35; DEC "`..` in a pattern", "An array is taken apart by its length" | §6.2 |
| Range, or-, guard, float patterns refused | stable | P35 | §6.2, §4.3 |
| `_` on a value that has to be used refused | stable | P41 | §6.2, L11 |
| `subject is Pattern`, its names given to `if`'s body | stable | P11; DEC "`is` gives what it found to the block that runs" | §9.3 (mechanism differs: **Δ15** no `Bindings`/`BindingContext`/`BranchResult`; nothing by those names in `Glorious/` or `library/`) |
| `if`, `else`, `and`, `or`, `not`, `match`, `while`, `loop`, `return`, `break_at` as library functions | stable | `library/prelude/core.glorious`, `world.glorious` | §1.1, §11 |
| The compiler looks up some prelude names itself (`if`, `else`, `index`, `deref`, `replace`, `eq`, `lt`, ...) | unstable | `Glorious/Syntax/Ast.lean` 320-336 | **Δ16** §1.1, §19: no semantic path selected by a spelling |
| `continue_at` | not implemented | P5 | §11 |
| `?`, `for x in`, Rust's closure bars, `&&`, double bar, `!` | not implemented (refused, as the spec wants) | P15; DEC "No syntax for library names, no Rust surface forms" | §14 |
| Bitwise operators | named functions only (`Bits`) | P33; `operators.glorious` | §14 |

## 5. Traits and generics

| feature | status | rests on | spec |
|---|---|---|---|
| Traits with associated types, consts, default bodies, supertraits | stable | P (supertrait, default method); `scalars.glorious` 380-383 | §13.2 |
| Associated effect rows (`Effects`) | stable | P (assoc row); `core.glorious` | §13.2 |
| Generic associated types | unstable | P (`type It<'a>;` parses; use not checked) | §13.2 |
| Type parameter defaults (`Add<R = Self>`) | stable | `operators.glorious`; DEC "A trait's type parameters with defaults" | §13.1 |
| Explicit type arguments at a call | stable | P (explicit targs) | §13.1 |
| Higher-ranked bounds `for<'a>` | stable | P38; 36 cases | §13.3 |
| `impl Trait` in parameters | stable | DEC "`impl Trait` in a function's parameters" | — |
| Negative impls `impl !T for X {}` | stable | P20; DEC "A type can be said not to have a trait" | §13.2 |
| Blanket impls `impl<T: B> C for T` (expanded per type) | unstable | DEC "Implementations for every type" | §13.2 |
| Overlapping impls: the one that asks more is chosen | unstable | P21; DEC "Implementations for every type" (Specialization) | **Δ17** §13.2: no specialization, overlap is an error |
| `unsafe trait` / `unsafe impl` | stable | P39; DEC "`move`, a fixity's function by its path, `unsafe trait`" | §15.1 |
| Orphan rules | not implemented (one package only) | §9 below | §13.2 |
| Const generics | not implemented; lengths are type-level binary numbers `B0/B1/Z` | `scalars.glorious` 374-383 | **Δ18** §13.1 |
| Solver limits reported as diagnostics | not checked | — | §13.5 |

## 6. Effects and handlers

| feature | status | rests on | spec |
|---|---|---|---|
| `effect E<..> { op(T..) -> R }`, terminal ops `-> !` | stable | P30; `library/std/host.glorious` | §10.1 |
| Rows `/ {A, B}` with a row variable as tail, and with several tails (`/ {\| e1, e2}`) | stable | P9; DEC "A row with several unknown parts" | §10.2 |
| Direct operation calls; selective and renaming imports | stable | P44 | §2.4, §10.4 |
| Instances of one effect told apart by type arguments | stable | DEC "Instances of an effect, told apart by their type arguments" | §10.3 |
| `handle e { completion arms, op(p..) => .., op(p.., k) => .. }`; tail-resume arms | stable | P29, P45 | §10.4 |
| Payload patterns that can fail forward the operation outward | stable | P45 (11); DEC "Other standing decisions" | §10.5 |
| Deep handlers; an arm performs outside its handler | stable | P45 (202); P (`clause_forward`, 22) | §10.5 |
| Operations as values | stable | P45; DEC "Operations as values" | §10.8 |
| One-shot resumptions; `cancel(k)` | stable (decided) | DEC "Resumptions are one-shot", "Exactly once is resumed" | §10.6 |
| An operation without a quantity is `[0, 1]` (its resumption may be dropped) | stable (decided) | P29; DEC "Exactly once is resumed" | **Δ19** §10.1: a resumptive operation defaults to `[1, 1]` |
| `[n, n]`, n > 1 | not implemented (decided: refused) | `tests/cases.cases` 730, 7737 | **Δ20** §10.6 |
| A resumption given to another thread | refused | T3 | — |
| Handler blocks as first-class values | not implemented (as the spec wants) | DEC "Other standing decisions" | §10.8 |

## 7. Labels and `tail`

| feature | status | rests on | spec |
|---|---|---|---|
| `@name: T { .. }`, `@name(v)`, labels as values of `L: Label<T>`, cannot escape | stable | P23, P (label escape refused); `docs/soundness.md` F4 | §11 |
| A label is reached by unwinding to its scope's identity at run time | unstable | DEC "Other standing decisions" ("a known gap"); `rt3.rs` `glo3_scope`, `glo3_unwind_to` | **Δ21** §11: label helpers must be fused into the destination's frame, no dynamic search |
| `tail f(..)` checked: refused with work after, or with a reference to a local | stable | P24; 26 cases | §12 |
| Native `tail`: a jump for a self call, otherwise LLVM `tail call fastcc` (not `musttail`) | unstable | `Native.lean` 1394, 2620 (`selfCall`) | **Δ22** §12.1, §17.4: must not depend on optional LLVM optimization |
| `loop`/`break`/`continue` by an unbranded `LoopControl<B>` | unstable | `library/prelude/world.glorious` 13-24 | **Δ23** spec §22.1: unbranded `LoopControl<B>` can misroute between nested loops; generative loop identity required |

## 8. Ownership, borrowing, use counts

| feature | status | rests on | spec |
|---|---|---|---|
| `Use<[0, *]>`, `Use<[0, 1]>`, `Use<[1, 1]>`, as bounds and as `impl` | stable | `docs/soundness.md` F7; 155 cases with `Use<[1, 1]>` | §7.1 |
| A type that holds itself is at most affine and boxed | stable | DEC "A type that holds itself is used once"; `Lower/Layout.lean` 92-99 | §7.3, §17.2 |
| Moves, copies, partial moves, drop flags, conditional initialization | stable | `docs/soundness.md` F8; DEC "Drop flags in place of reading a body again" | §7.4, §7.5 |
| `Drop`: once, locals newest first, fields last declared first | stable | P31; DEC "Reading a part of a value with `drop`..." | §7.6 |
| `Drop` on a type that has to be used refused | stable | P41 | §7.6 |
| Taking a non-copy field out of a `Drop` type in its own module: accepted, its `drop` does not run | unstable | P42; DEC "Reading a part of a value with `drop`..." | **Δ24** §6.3, §7.6, L23: refused in safe code |
| Borrows: exclusive `&mut`, shared `&`, NLL-like, field borrows, lifetimes written and elided | stable | `docs/soundness.md` F5, F6; DEC "Lifetimes, finished", "Field borrows, finished" | §9.1, §9.2 |
| Variance rules, drop check | not checked here | — | §9.2 |
| Scoped brands for labels and mutable variables | stable | `docs/soundness.md` F4, F5 | §11, §9 |
| Control combinators: callables of one environment (`E: Environment<'e>`, `RunsIn<E \| &E \| &mut E, ..>`, `After = E2`, `E: Use<[1, 1]>`), the unrun callable given back (`if`'s `Result<B, F>`, `F: Use<[1, 1]>`) and taken over by a parameterless `RunsIn<E, (X,)>` block; no control contracts, no `Available` | stable (spec-freeze §5 Q14); three departures: a written `Use` of a `RunsIn` callable unchecked against the callee's body, exclusion also taken from a selector's body, a callable holding an exact-linear value returnable as a written `fn(..)` type | `Glorious/Check/Group.lean` `checkGroupFn`, `Uses.lean` `runLowerChecks`, `Bounds.lean` `settleScheme`, `Expr.lean` `inferCallFn`/`checkArg`, `Program.lean` `finish`; `core.glorious` (`if`, `else`, `or`); KF `chained-callee-drops-unrun`, `alternatives-need-one-environment`, `l18-unrun-returned-as-fn` | **Δ25** §8.3–§8.5, resolved by Q14 |

## 9. Modules and visibility

| feature | status | rests on | spec |
|---|---|---|---|
| `mod child;` is `D/child/child.glorious`; inline `mod m { }` | stable | `Main.lean` 200-213 | §2.1 |
| `use` paths with `crate`, `self`, `super`, groups, aliases, globs, `pub use` | stable | P44; `Parser.lean` 1264-1266 | §2.3 |
| Two explicit imports of one name: an error | stable | P44 | §2.3, L08 |
| Items and fields private by default; `pub` | stable | P3 | §2.2 |
| `pub(crate)`, `pub(super)` | unstable | P1, P2 (accepted; restriction not checked here) | §2.2 |
| Modules may not use each other in a cycle, re-exports included | stable (decided) | P44; DEC "A module is a unit, and modules have no cycle" | **Δ26** §2.3: benign re-export cycles are legal |
| Packages, dependencies, normalized package names | not implemented | no such notion in `Glorious/` | §2.1 |
| Standard library optional (`#![no_std]`) | unstable | see §2 | §2.5 |

## 10. Unsafe

Details, and what each operation may do, are in `docs/unsafe.md`.

| feature | status | rests on | spec |
|---|---|---|---|
| `unsafe { .. }`, `unsafe fn` | stable | `Glorious/Check/Expr.lean` 2745-2757; `Check/Borrows.lean` 639-665 | §15.1 |
| The body of an `unsafe fn` may use unsafe operations without `unsafe { }` | unstable | P46; `Borrows.lean` 639 (`unsafeFns.contains s.owner.id`) | **Δ27** §15.1: an unsafe function's body still needs explicit unsafe scopes |
| A closure written in `unsafe { }` is not unsafe inside | stable | P8; `Check/Expr.lean` 3068-3069 | §15.1, L39 |
| `unsafe Fn<..>` bounds | not implemented | P7; DEC "What is unsafe" ("There is no `unsafe Fn` bound") | §8.1 |
| `transmute`, `read_out`, `overwrite`, `ptr_read`, `ptr_write`, `mem_*`, `heap_*`, foreign calls | unstable | `docs/unsafe.md` | §15.2-§15.4 |

## 11. C foreign-function interface

| feature | status | rests on | spec |
|---|---|---|---|
| `extern "C" { fn ..; }` and `unsafe extern "C" { }`; calls unsafe | stable | P47; `tests/foreign.cases` | §16.1 |
| C scalar names `c_int`, `c_long`, `c_double`, ... (x86-64 Linux) | stable | P47; `library/std/c.glorious` | §16.2 |
| Arguments: whole numbers, `f32`, `f64`, addresses; VM: ≤ 6 integer and ≤ 8 float arguments | unstable | `vm/src/lib.rs` 1212-1297; `Native.lean` 1771- | §16.2 |
| `#[repr(C)]` structs by value and by pointer (x86-64 System V) | unstable | DEC "C interop: `#[repr(C)]` by value"; `tests/foreign.cases` | §16.2: C function pointer types are `usize` |
| `c_callback(f, n)`: C may call a callable that performs nothing, ≤ 5 integer arguments, never freed | unstable | `rt3.rs` 777-862; `lib.rs` 1299-1373; DEC "What C is given" | §16.3: needs a registration owner |
| Exporting functions (`pub extern "C" fn`, `#[export_name]`), `glorious native --lib`, `glorious headers` | unstable | DEC "C interop: `#[repr(C)]` by value"; `tests/c/run.sh` | §16.1 |
| Unwinding into C: the program stops (exit 2) | stable | `rt3.rs` 810-819; DEC "Handlers natively: fibers, threads and C" | §16.4 |
| Symbol resolution: VM `dlsym` in the process, then `libm.so.6`; native: linked with `-lpthread -ldl -lm` | unstable | `lib.rs` 1254-1267; `Main.lean` 889-894 | §16.1: an explicitly configured import table |

## 12. Engines, ABI, artifacts

| feature | status | rests on | spec |
|---|---|---|---|
| Core machine and Lean bytecode machine (proved compilation Core → bytecode) | stable | DEC "Other standing decisions" | §19 |
| Rust VM runs `glorious run` | stable | `Main.lean` 738-752 | §17 |
| Native code from typed Core (`glorious native`) | unstable | `Glorious/Native.lean`; `docs/abi-3.md` ("decided, being built") | §17 |
| Programs with `unsafe`/`extern` run only on the Rust VM and natively | stable | DEC "What is unsafe" | §15.4 |
| ABI descriptor (generation, target, layout hash) checked at load | not implemented | `rt3.rs` `glo3_start` takes names and boxes only | §17.1, §17.5 |
| One layout for every engine | unstable | `Lay.lean`; U1, U2, U7 (engines differ under `unsafe`) | §17.1 |
| `docs/bytecode.md` | stale | it describes Generation 1; DEC "Bytecode format 9: layouts in a table" | §17.5 |

## 13. Standard library modules

`library/std.glorious` lists the modules; `library/core.glorious` and
`library/alloc.glorious` re-export parts of `std` under Rust's names
(`library/core/*.glorious`, `library/alloc/*.glorious` are one-line `pub use`s).
The library spec numbers are its sections.

| module | status | notes |
|---|---|---|
| prelude: `Result`, `Option`, `Bool`, control functions, operators and their traits | stable | `library/prelude/core.glorious`, `operators.glorious`, `world.glorious`; library spec §3-§9 |
| prelude: `Vec`, `String`, `&str`, `&[T]`, `Display`/`Debug`/`Formatter`, `say` | unstable | Rust's shape (DEC "`Vec` and iteration in the prelude", "`String`, `Display`, `Debug` and `Formatter` in the prelude"); library spec §13-§15 name `Str`/`Slice` (**Δ1**). `say`/`print` write without an effect (`world.glorious` 3; `scalars.glorious` 538): **Δ28** spec §1.3 "effects express observable requests" |
| `std::option`, `result`, `cmp`, `int`, `char`, `value`, `tuple` | stable | small, function-only modules |
| `std::vec`, `slice`, `iter`, `iterator`, `collections`, `map`, `set`, `hash` | unstable | library spec §14-§19; DEC "`HashMap` as Rust's alone, over `Vec`"; `VecDeque` (ring buffer), `BinaryHeap`, `BTreeMap`/`BTreeSet` (not in the spec), `DoubleEndedIterator` and the adapters: DEC "The library, round 2"; what the spec asks against what exists: `docs/library-status.md` |
| `std::text`, `fmt` | unstable | §12, §13, §21; searching, splitting, editing, `FromStr`/`parse`, `from_str_radix`/`format_radix`, strict UTF-8: DEC "The library, round 2". Splitting gives `Vec`s, not the spec's iterators (**Δ1**); float parsing exact to 19 significant digits, `fmt::fixed` to 17 |
| `std::bytes`, `index`, `error`, `budget`, `parse`, `graph`, `source`, `diagnostic`, `fingerprint` | unstable | library spec §20, §21, §23-§26, §32; DEC "`std::bytes`, `std::index`, `std::error`", "Budgets, cursors, graphs and source maps" |
| `std::json` | unstable | not in the library spec |
| `std::host` (+ `std::io`, `fs`, `env`, `process` re-exports) | unstable | effects as library spec §27, types not (`&str` paths, `IoError` its own: DEC "The host is effects"); `FileHandle` and `std::fs::File`, `Seek`, `read_exact`, `std::process::Command`: DEC "The library, round 2" (a `File` is affine, closed by `close`, where spec §29.2 makes it linear; no `Child`/`spawn`) |
| `std::path`, `time`, `random` | unstable | §29 |
| `std::stream` | unstable | §28 |
| `std::generator`, `future`, `task` | unstable | §30; all single-threaded (`task.glorious` 1-3) |
| `std::thread` | unstable | not in the library spec (§1: concurrency is a separately versioned extension); see `docs/concurrency.md` |
| `std::c`, `ffi`, `ptr`, `boxed` | unstable | §22; addresses are `usize`, `Box<T>` is `T` (DEC "C strings, addresses and `Box`"); two pointer types (**Δ12**) |
| `std::reflect`, `any` | unstable | not in the library spec ("reflection/macros" excluded, library spec §1) |

## 14. Threads

Not in the spec. Two kinds exist (`library/std/thread.glorious`): threads
that take turns on one machine under `scope`, and threads of the system's
(`spawn_os`). Status: **unstable**; what they guarantee is in
`docs/concurrency.md`.

## Differences from the specification

Each is a place where the implementation and the spec disagree. "Decided"
means `docs/decisions.md` records the choice; freezing it means amending the
spec. The others are for a decision before freezing.

1. **Text and slices are Rust's `&str`, `&[T]`**, not `Str<'a>`/`Slice<'a, T>`
   (spec §3.3, §4.1, library spec §13-§14). Decided (DEC "`Str` gone").
2. **`defer`** is a statement form the spec does not have.
3. **`coerce f`** declares a coercion; spec §14 admits only structural
   coercions.
4. **`else if`** is parsed as sugar, recognised by the spelling `else`
   (`Parser/Expr.lean` 195-201); spec §5.4, D37 and DEC "No syntax for library
   names" say it is refused.
5. **A `const` initializer may write output**, which is lost (P49); spec §13.1:
   const normalization cannot perform I/O.
6. **`const { .. }` blocks** are not in the spec.
7. **`#[repr(C)]`** gives byte-level `c_write`/`c_read`, not a C layout of the
   value; `repr(C)` values cannot cross to C (spec §16.2).
8. **`#[repr(transparent)]`, `#[non_exhaustive]`, `#[export_name]`** are
   accepted and ignored (spec §4.2, §16).
9. **`#[intrinsic]`, `#[fallback]`** attributes, not in the spec.
10. **Variadic tuples** (`..R`), not in the spec.
11. **`usize` is fixed at 8 bytes, one target** (spec §4.4: the target's
    pointer width, recorded in a descriptor).
12. **Raw pointers** are `Ptr<T>(usize)`/`PtrMut<T>(usize)` with no `*p`, and
    `std::ptr` has a second, unrelated `Ptr`/`PtrMut` built by `transmute`
    (spec §15.2: one pair of raw pointer types).
13. **`a[i] = v`** assigns through indexing (spec §5.3 excludes it).
14. **Dot calls** (spec §13.2: no method syntax in version 1). Decided as an
    extension (DEC "No syntax for library names").
15. **`is`** binds names without `Bindings`/`BindingContext`/`BranchResult`
    (spec §9.3, §9.4).
16. **The compiler looks up prelude functions by name** (`if`, `else`,
    `index`, `deref`, `eq`, ...: `Ast.lean` 320-336); spec §1.1, §19 forbid
    semantics chosen by a spelling.
17. **Overlapping implementations are allowed and the narrower chosen**
    (spec §13.2: no specialization).
18. **No const generics**; array lengths are binary type-level numbers
    (spec §13.1).
19. **An operation with no quantity is `[0, 1]`** (spec §10.1: `[1, 1]`).
    Decided (DEC "Resumptions are one-shot").
20. **No `[n, n]` multi-shot resumptions** (spec §10.6). Decided (DEC
    "Resumptions are one-shot"; `docs/abi-3.md` §10.1).
21. **Labels are found by unwinding at run time** (spec §11: fused into the
    destination, no dynamic search). Recorded as a known gap (DEC "Other
    standing decisions").
22. **Native `tail` relies on LLVM's `tail` marker** except for self calls
    (spec §12.1, §17.4).
23. **Loops use an unbranded `LoopControl<B>`** (spec §22.1); no
    `continue_at` (spec §11).
24. **A non-copy field may be moved out of a `Drop` type** in its own module,
    and its `drop` then does not run (spec §6.3, §7.6, L23).
25. **No control contracts or `Available`** (spec §8.4, §8.5). Decided:
    spec-freeze §5 Q14 replaces §8.4–§8.5 by `Environment`/`RunsIn` bounds
    and the unrun callable given back, as stage 1 has them.
26. **Module cycles are refused**, re-exports included (spec §2.3 allows
    benign re-export cycles). Decided.
27. **An `unsafe fn` body is an unsafe scope throughout** (spec §15.1).
28. **Output by `say`/`print` is no effect**: a function that prints has an
    empty row (spec §1.3, §2.4, library spec §27).
29. **No `unsafe Fn` bounds** (spec §8.1). Decided (DEC "What is unsafe").
30. **C FFI**: no struct or callback-pointer types, no exports, no import
    table, callbacks never freed (spec §16).
31. **No ABI descriptor**; engines disagree under `unsafe` (U1, U2, U7) (spec
    §17.1, §17.5).
32. **No packages** (spec §2.1).
33. **Threads exist** though the spec has none (library spec §1, §34
    exclude concurrency and a memory model).

Stale documents found on the way: `docs/bytecode.md` (Generation 1);
`docs/abi-3.md` (names `Int`, `glo_*` entry points where the runtime has
`glo3_*`, fibers that grow by copying where they are a fixed 256 MiB reserve:
`rt3.rs` 467-469); `Main.lean` 16 ("`run` runs on the bytecode machine",
where it runs on the Rust VM when built, `Main.lean` 738-752); DEC "Threads of
the system's" (says the VM counts values with `Arc`; `vm/src/lib.rs` 26-29
uses `Rc`); `docs/soundness.md` ("Deadlock is a stop", T8).

## Open questions

- Whether an expected `f32` should select an unsuffixed float literal's width.
- Whether `pub(crate)`/`pub(super)` restrict anything when everything is one
  package.
- Whether the layout of an enum with more than 256 constructors is handled:
  the tag is one byte (`Lay.lean` 27-29, `Lay.write` writes `idxOf tag` in one
  byte); not tried.
- Variance, drop check, GAT use, solver limits: not examined here.

## Appendix: probes

Each was a file of its own, run with `glorious run`; "native" where also built
with `glorious native` and run. One line each; `→` what happened.

- P1 `pub(crate) fn f() -> i64 { 1 }` → accepted. P2 `pub(super)` → accepted.
- P3 reading a non-`pub` field from another module → "this field of `P` is not `pub`".
- P4 `fn f(n: i64) -> i64 { if(n > 0) { @f(7) } else { 0 }; 1 }`, `f(1)` → 7.
- P5 `continue_at(@x)` → "unknown name `continue_at`".
- P7 `where F: unsafe Fn<(), Output = i64>` → "expected `{`, found `Fn`".
- P8 `unsafe { let f = { => abs(0 - 3) }; f() }` (`abs` foreign) → "`abs` is unsafe".
- P9 `fn both<..>(a: A, b: B) -> i64 / {| e1, e2}` → 3.
- P10 `let f = move (x) { => x + 1 }` → 4. P11 `if(o is Some(v)) { v }` → 4.
- P12 `let x = 3000000000;` → "does not fit in `i32`". P13 `300 as u8` → stop.
- P14 `size_of<usize>()` → 8. P15 `Ok(1)?` → "operator `?` has no infix fixity".
- P16 `/* a /* b */ c */` → accepted. P17 `0b101 + 0o17 + 0x1F + 1_000` → 1051.
- P18 `1.5e3f32` → 1500.0; `let a: f32 = 1.5` → "expected `f32`, found `f64`"; `1.5f32 * 2.25f32` → 3.375 (run, native).
- P19 `const N: i64 = 3 + 4` → 7; `let G: i64 = k();` → 5.
- P20 `impl !T for A {}` → accepted.
- P21 `impl<X> T for X` and `impl T for i64`, `<i64 as T>::f()` → 2.
- P22 `&dyn T` → "`dyn Trait` is not read".
- P23 `@out: i64 { @out(4) }` → 4.
- P24 `(tail f(n - 1)) + 1` → "`tail` call is not in tail position"; `tail g(&x)` of a local → "`x` is released after the call returns".
- P25 `if(x == 1) { 1 } else if(noisy(7) == 2) { 2 } else { 3 }` with `x = 1` → 1, `noisy` not run.
- P26 `prefix 50 ~ = neg2;` → -3. P27 `#[non_exhaustive]` → accepted. P28 `#[repr(transparent)]` → accepted.
- P29 tail-resume arm `ask() => 41` → 42; `[0, 1]` arm dropping `k` → accepted; `[1, 1]` arm dropping `k` → "has to be used"; no quantity, arm dropping `k` → accepted.
- P30 `effect Fail { fail(i64) -> ! }` handled → 30.
- P31 two locals with `Drop` → dropped 2 then 1.
- P33 `(6 & 3) | 8` → "operator `&` has no infix fixity". P34 `'\u{D800}'` → refused.
- P35 `(5,).0` → 5; `[x, y, z]` pattern → 6; `1..5 =>`, `1 | 3 =>`, `x if x > 2 =>`, `1.5 =>` → refused; `_ => 1, 3 => 0` → "clause 2 is never reached".
- P36 `fn f` twice with different arity → "declared twice".
- P37 `f(a)` for `f(x: &i64)` → refused; `&a + 1` → "`&i32` does not implement `Add<i32>`".
- P38 `F: for<'a> Fn<(&'a i64,), Output = i64>` → 3.
- P39 `impl S for i64` of an `unsafe trait` → "written `unsafe impl`".
- P40 `struct S { s: S }` → refused.
- P41 `match(T(1)) { _ => 0 }` for a `Use<[1, 1]>` type → refused; `impl Drop` for it → refused.
- P42 `struct D { a: String, b: i64 }` with `Drop`; `let s = d.a; say(s)` → prints `abc`, `drop` never runs (run, native).
- P44 `use m::*` → 3; `use a::f; use b::f;` → "`f` is two things here"; `use m::E::{op as other}` → 3; `pub use crate::m::f` → 1; `pub mod a { pub use crate::b::g; .. } pub mod b { pub use crate::a::f; .. }` → "modules use each other in a circle".
- P45 `handle ap(op) { op(x) => x + 1 }` → 3; inner `op(2) => 5`, outer `op(x) => x + 10`, `op(1)` → 11; completion `v => v * 2` → 10; `op(k) => k(1) + 100` over `op() + op()` → 202; `k(1) + k(2)` → refused; inner arm `op(x) => op(x + 10)` under outer `op(y) => y * 2` → 22.
- P46 `unsafe fn f() -> usize { mem_alloc(8, 8) }` → accepted.
- P47 `cos(0.0)` → 1.0; `sqrtf(4.0f32)` → 2.0; `strlen` of a literal → 5; `#[export_name] pub extern "C" fn` → "expected `{`, found `fn`"; a `#[repr(C)]` struct as a foreign argument → refused.
- P48 `size_of`: `Bool` 1, `Option<i64>` 16, `align_of<i128>` 16, `fn() -> ()` 16, `&i64` 8, `(u8, i32, u8)` 12.
- P49 `const N: i64 = k();` where `k` says `"side effect"` → prints only the result, on both engines.
- Threads (T1-T11) and unsafe operations (U1-U7): see `docs/concurrency.md` and `docs/unsafe.md`.
