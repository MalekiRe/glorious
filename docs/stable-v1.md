# Glorious 1.0: what is stable, what is not, what is left to decide

The list for the first stable version of the language: what version 1
promises, section by section of the specification, with the conformance
cases that test each; what stays unstable or experimental, and why; and the
decisions the user still has to make before version 1 is declared. It
changes nothing itself: the specification and `docs/redesign.md` are not
edited here, and every claim names the file and section it rests on.

## Sources and notation

| mark | means |
|---|---|
| §n | a section of `glorious-language-specification.md` ("the spec", consolidated draft 1.0) |
| Qn | decision n of `docs/spec-freeze.md` §5 ("Decisions taken (2026-12-04)"); the question it answers is spec-freeze §3 Qn |
| Δn | difference n of `docs/stability.md`, "Differences from the specification"; spec-freeze §2.1 says what to do with each |
| Gn | gap n of `docs/spec-freeze.md` §2.2 ("Known failures and gaps not in the Δ list") |
| KF `name` | a case stage 1 fails, listed in `conformance/README.md` "Known failures" |
| DEC *title* | the section of `docs/decisions.md` with that title |
| `NN-x n/m` | `conformance/NN-x.cases`: n of the section's m cases pass |

**Counts.** The results are `conformance/README.md` "Results against stage
1": 830 cases run with `glorious run` (the Rust VM) on 5 December 2026,
814 passed, 0 unexpected failures, 16 known failures. Per-section totals are
the `#### case NAME §SECTION` headers of `conformance/*.cases`; a section's
passes are its total less its known failures in the README's table.
`docs/spec-freeze.md` §1 counts an earlier run (746 cases, 58 known
failures, spec-freeze "Sources and notation"); where it and the README
differ, this document follows the README, and where `docs/stability.md`
(written before spec-freeze §5) and a later DEC differ, the DEC.

**Statuses.**

- **Stable**: in version 1. The section's text as the spec writes it, or as
  a decision of spec-freeze §5 amends it ("the amendment is this section's,
  and the spec's text stands until a new edition is written from it",
  spec-freeze §5), and every conformance case of the section passes.
- **Frozen, fix owed**: the text is decided, but stage 1 fails a case of it
  (a known failure) or a recorded defect. Version 1 can promise it only once
  stage 1 is fixed (decision 2 in §5 below).
- **Unstable**: not part of version 1: not implemented, implemented in part,
  or differing from the spec without a decision. `docs/versioning.md` §3
  proposes that a program use such a feature only under `[package] unstable
  = true` or `--unstable`, with no promise.

## 1. Stable in version 1, by section

### Chapter 1. Authority, scope, principles (`01-authority`, 18 of 19 pass)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 1.1 | stable | `01-authority` 10/10 | Δ16 fixed by Q4: the compiler knows no library name but its intrinsics; what it needs is bound by `#[lang(key)]` marks (DEC "What the compiler knows of the library: keys the library marks, not names (Q4, Q7)"; KF `is-through-renamed-if` removed there) |
| 1.2 | stable, except the pre-alpha evolution policy paragraph (decision 11 below) | none | spec-freeze §1.2 ("F"); intrinsics bound by name, the rest by declaration (same DEC) |
| 1.3 | frozen, fix owed | `01-authority` 8/9 | KF `output-is-an-effect`: Q5 (output is an effect) decided, not implemented (Δ28) |

### Chapter 2. Modules, imports, preludes (`02-modules`, 52 of 52)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 2.1 | stable for modules and files; packages unstable | `02-modules` 5/5 | spec-freeze §1.2; Δ32 |
| 2.2 | stable as amended: a module is a unit (Δ26, Q1); `pub(crate)`, `pub(super)` defined for modules as units and checked (Q12) | `02-modules` 15/15 | DEC "A module is a unit, and modules have no cycle"; DEC "Spec-freeze decisions Q2, Q6, Q11, Q12" |
| 2.3 | stable as amended: no module cycles, re-exports included (Δ26, Q1) | `02-modules` 21/21 | spec-freeze Δ26; G1's KF `inherent-generic-owner-args` no longer listed in the README |
| 2.4 | stable | `02-modules` 8/8 | spec-freeze §1.2 ("F") |
| 2.5 | stable without the optional standard library | `02-modules` 3/3 | `#![no_std]` is found by searching the source text (`Glorious/Driver.lean` 514, 982; `docs/stability.md` §2) |

### Chapter 3. Lexical structure (`03-lexical`, 60 of 60)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 3.1 | stable | `03-lexical` 15/15 | G3 fixed (spec-freeze §2.2) |
| 3.2 | stable; a float literal's width taken from the type expected of it (Q11) | `03-lexical` 26/26 | DEC "Spec-freeze decisions Q2, Q6, Q11, Q12" (Q11, with its limit: a literal whose type is decided only later is `f64`; decision 9 below) |
| 3.3 | stable as amended: `"..."` is `&'static str` (Δ1, Q1) | `03-lexical` 12/12 | DEC "`Str` gone" |
| 3.4 | stable | `03-lexical` 7/7 | spec-freeze §1.2 |

### Chapter 4. Types, data, representation (`04-types`, 51 of 51)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 4.1 | stable as amended: `&str`, `&[T]` (Δ1, Q1) | `04-types` 14/14 | spec-freeze Δ1; G4 fixed (spec-freeze §2.2) |
| 4.2 | stable, except the `#[non_exhaustive]` and `#[repr(transparent)]` paragraphs | `04-types` 18/18 | Δ8: both accepted (`Glorious/Syntax/Parser.lean` 804-806) and ignored (`docs/stability.md` §2); decision 4 below |
| 4.3 | stable | `04-types` 17/17 | G5 fixed (DEC "A constant of a constructor called is a pattern") |
| 4.4 | stable only as the one target profile: x86-64 Linux, `usize`/`isize` 8 bytes (Q9) | `04-types` 2/2 | Q9: §4.4's target width stays normative and unstable until a second target |

### Chapter 5. Functions, binding (`05-functions`, 76 of 76)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 5.1 | stable | `05-functions` 15/15 | spec-freeze §1.2 |
| 5.2 | stable | `05-functions` 12/12 | spec-freeze §1.2 |
| 5.3 | stable as amended: `place[i] = v` is `*(&mut place[i]) = v` (Δ13, Q1) | `05-functions` 26/26 | spec-freeze Δ13 |
| 5.4 | stable as amended: a block outside a call argument runs where it is unless a callable is expected (Q2); `else if` by the parameter's type, not by the name `else` (Q7) | `05-functions` 18/18 | DEC "Spec-freeze decisions Q2, Q6, Q11, Q12"; DEC "What the compiler knows of the library ... (Q4, Q7)" |
| 5.5 | stable | `05-functions` 5/5 | spec-freeze §1.2 |

### Chapter 6. Pattern callables (`06-patterns`, 48 of 50)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 6.1 | stable | `06-patterns` 7/7 | spec-freeze §1.2 |
| 6.2 | stable | `06-patterns` 28/28 | G10 fixed (DEC "`_` the program writes is told from the compiler's") |
| 6.3 | frozen, fix owed | `06-patterns` 5/6 | KF `match-custom-drop-no-deconstruct` (Δ24) |
| 6.4 | frozen, fix owed | `06-patterns` 8/9 | KF `clauses-each-must-consume-constant` (G11) |

### Chapter 7. Ownership and destruction (`07-ownership`, 50 of 50)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 7.1 | stable | `07-ownership` 15/15 | G12 fixed (spec-freeze §2.2) |
| 7.2-7.4 | stable | `07-ownership` 5/5, 8/8, 4/4 | spec-freeze §1.2 |
| 7.5 | stable | `07-ownership` 4/4 | G14 fixed (DEC "A field moved out and assigned again; the `Use` bound refusal") |
| 7.6 | frozen, fix owed | `07-ownership` 8/8 | Δ24 (its cases are in §6.3 and §21: KF `l23-field-move-from-drop`); a `mut` clause name never dropped (G22) fixed (DEC "Clause names under `mut`, values lost to a raise, ...") |
| 7.7 | stable as amended: `defer e;` (Δ2, Q1) | `07-ownership` 6/6 | spec-freeze Δ2 |

### Chapter 8. Callable evidence (`08-callables`, 58 of 60)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 8.1 | stable as amended: no `unsafe Fn` bounds (Δ29, Q1); `RunsIn`, `Environment` as Q14 uses them | `08-callables` 9/9 | DEC "What is unsafe"; spec-freeze §5 Q14 |
| 8.2 | stable as amended (Q3): a callable that mentions a mutable variable holds no loan of it; each call is checked against the loans live at it | `08-callables` 15/15 | spec-freeze §5 Q3; DEC "References are exclusive" |
| 8.3 | stable as refined by Q14: mutual exclusion is what a signature says (one environment's callables, or the unrun callable handed on) | `08-callables` 5/5 | spec-freeze §5 Q14; DEC "An environment is shared where signatures say so" |
| 8.4, 8.5 | stable as replaced by Q14 (Δ25 resolved): single-call combinators over one `E: Environment<'e>` (at most once, `E: Use<[1, 1]>`, `After = E2`, `&E` then `E`); chained combinators giving back the unrun callable, `F: Use<[1, 1]>`, taken over by a parameterless `RunsIn<E, (X,)>` block; no control contracts, no `Available`, no sealing; frozen, fix owed (§2) | `08-callables` 13/14, 12/13 | spec-freeze §5 Q14; KF `alternatives-need-one-environment`, `chained-callee-drops-unrun` |
| 8.6, 8.7 | stable | `08-callables` 2/2, 2/2 | spec-freeze §1.2 |

### Chapter 9. Lifetimes, borrowing (`09-borrowing`, 35 of 35)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 9.1 | stable | `09-borrowing` 20/20 | spec-freeze §1.2; programs the spec accepts and stage 1 refuses (two indexings, a `Copy` field read while another is borrowed) are G22, no fix recorded in `docs/decisions.md` |
| 9.2 | stable for elision; variance and drop check unstable | `09-borrowing` 4/4 | `docs/stability.md` §8 ("not checked here") |
| 9.3, 9.4 | stable as amended: `is` without `Bindings`/`BindingContext`/`BranchResult` (Δ15, Q1) | `09-borrowing` 8/8, 3/3 | spec-freeze Δ15 |

### Chapter 10. Effects, handlers, resumptions (`10-effects`, 56 of 56)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 10.1 | stable as amended: an operation without a quantity is `[0, 1]` (Δ19, Q1) | `10-effects` 9/9 | DEC "Resumptions are one-shot", "Exactly once is resumed" |
| 10.2, 10.3 | stable | `10-effects` 10/10, 3/3 | spec-freeze §1.2 |
| 10.4 | stable, without its `[n, n]` sentences (Δ20, Q1) | `10-effects` 10/10 | spec-freeze Δ20 |
| 10.5 | stable | `10-effects` 6/6 | G22's label in a handler's arm fixed (DEC "Clause names under `mut`, ..."); an operation raised through another handler's arm: no fix recorded |
| 10.6 | stable as amended: one-shot resumptions only, `[0, 1]` and `[1, 1]` (Δ20, Q1) | `10-effects` 10/10 | DEC "Resumptions are one-shot" |
| 10.7, 10.8 | stable | `10-effects` 3/3, 5/5 | spec-freeze §1.2 |

### Chapters 11-12. Labels, `tail` (`11-labels` 22 of 24, `12-tail` 19 of 19)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 11 | frozen, fix owed; the no-dynamic-search requirement (¶3) unstable | `11-labels` 22/24 | KF `loop-break-lexical-loop`, `continue-at-label` and (§21) `l27-label-brands-invariant`: Δ23, unbranded `LoopControl<B>`, no `continue_at`; Δ21 |
| 12.1 | frozen; native code owes a fix | `12-tail` 6/6 | Δ22: native non-self `tail` is LLVM's `tail call` (`Glorious/Native.lean` 2005), not a guaranteed transfer |
| 12.2, 12.3 | stable | `12-tail` 9/9, 3/3 | G16 fixed (DEC "Clause names under `mut`, ..., `tail`'s order and handlers"; DEC "`tail` after `defer`: the scopes a `tail` call leaves; constant cycles placed") |
| 12.4 | stable | `12-tail` 1/1 | spec-freeze §1.2 |

### Chapter 13. Traits, generics (`13-traits`, 36 of 39)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 13.1 | stable for type and lifetime parameters and defaults; const parameters unstable; the const no-I/O rule frozen, fix owed | `13-traits` 9/11 | KF `const-generic-length` (Δ18); KF `const-no-io` (Δ5: refused, without a source position); G17's KF no longer listed |
| 13.2 | stable as amended: dot calls (Δ14, Q1), a concrete implementation overrides a blanket one (Q8); fix owed for ambiguous dot calls; generic associated types and orphan rules unstable | `13-traits` 21/22 | KF `trait-dot-call-ambiguous` (gap); `docs/stability.md` §5 |
| 13.3, 13.4 | stable | `13-traits` 2/2, 2/2 | spec-freeze §1.2 |
| 13.5 | stable for refused recursive obligations; the declared limit open (decision 8) | `13-traits` 2/2 | DEC "A trait obligation that asks itself of ever larger types is refused" (G18); required case L46 has none |

### Chapter 14. Operators, conversion (`14-operators`, 36 of 36)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 14 | stable as amended: comparisons of places by reference are the library's declared choice (`infix 4 == ref eq`, Q4); declared coercions only the library's six (Q6); float → integer `as` saturates, NaN gives 0 (Q13); `as` makes no callable, reference or program type from bits | `14-operators` 36/36 | DEC "What the compiler knows of the library ..."; DEC "Spec-freeze decisions Q2, Q6, Q11, Q12"; DEC "`as` of floats, integer bounds, dot calls through `Deref`, comparisons of places"; DEC "`as` forges nothing; ..." |

### Chapters 15-17. Unsafe, C, ABI (`15-unsafe` 19 of 21, `16-ffi` 17 of 17, `17-abi` 16 of 16)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 15.1 | frozen, fix owed | `15-unsafe` 14/15 | KF `unsafe-fn-body-needs-scope` (Δ27; `Glorious/Check/Borrows.lean` 639) |
| 15.2 | unstable | `15-unsafe` 4/5 | KF `raw-pointer-deref` (Δ12) |
| 15.3 | stable | `15-unsafe` 1/1 | DEC "`as` forges nothing; ..."; DEC "`as` of a type parameter is held where the parameter is decided" |
| 15.4 | stable (text); the unsafe operations themselves unstable | none | spec-freeze §1.2 ("F"); `docs/stability.md` §10 |
| 16.1, 16.2 | stable for `extern "C"` blocks, calls as unsafe, and C's scalar names on x86-64 Linux; the rest unstable | `16-ffi` 9/9, 8/8 | `docs/stability.md` §11 (rows marked stable); `docs/versioning.md` §6 (the parts §11 marks stable promised from 1.0); Δ7, Δ30 |
| 16.3 | unstable | none | Δ30 |
| 16.4 | stable: unwinding into C stops the program | none | `docs/stability.md` §11; DEC "C interop: `#[repr(C)]` by value, ..." ("one that unwinds stops the program") |
| 17.2 | stable, with a one-byte tag | `17-abi` 13/13 | `docs/stability.md` §3 (Layout row); spec-freeze §1.2 |
| 17.1, 17.3-17.6 | unstable | `17-abi` 3/3 | Δ31, Δ22, Q9 |

### Chapters 18-22 (`18-failure` 18/18, `19-core` 9/9, `20-grammar` 17/18, `21-required` 64/67, `22-decisions` 16/16)

| § | in version 1 | cases | rests on |
|---|---|---|---|
| 18 | stable, NaN and signed zero included | `18-failure` 18/18; `21-required` `l48-float-contracts` | spec-freeze §4 listed the float rules unchecked; the L48 case now exists and passes |
| 19 | stable | `19-core` 9/9 | Δ16 fixed (Q4, DEC above) |
| 20 | stable as amended by `defer` (Δ2); globals stable; a global's initializer that writes frozen, fix owed; `const { }`, library attributes and variadic tuples not in the version 1 grammar | `20-grammar` 17/18 | KF `global-let-no-effects` (Q5, Δ28); G20 fixed (DEC "A top-level `let` computed by a function of its own; every constant worked out"); Δ6, Δ9, Δ10 |
| 21 | follows the sections above; L15-L18 as restated by Q14 | `21-required` 64/67 | KF `l18-unrun-returned-as-fn` (Q14 rule 9), `l23-field-move-from-drop` (Δ24), `l27-label-brands-invariant` (Δ23); no case for L34, L43, L46 (case names of `21-required.cases`) |
| 22 | stable, with the rows the amendments rewrite: D07, D10, D17, D24, D27, D37, D39 | `22-decisions` 16/16 | spec-freeze §1.1 (row 22); D40 with §1.2's policy (decision 11) |

### Threads (`docs/concurrency.md`; `23-threads`, 21 of 21)

Normative for 1.0 by Q10 (`docs/concurrency.md`, status line): its §1-§10
are requirements, §11 is informative, §12 unstable. Cases `§23.3`-`§23.9`
(`conformance/README.md` "Chapters") all pass. `docs/stability.md` §13-§14
still calls `std::thread` unstable; for what `docs/concurrency.md` §1-§10
specify, Q10 supersedes it.

### In short

Stable, all cases passing: §1.1, §1.2 (without the pre-alpha policy),
§2.1 (modules), §2.2-§2.4, §2.5 (without no-std), §3, §4.1-§4.3 (without
`#[non_exhaustive]`, `#[repr(transparent)]`), §4.4 (one target profile),
§5, §6.1, §6.2, §7.1-§7.5, §7.7, §8.1-§8.3, §8.6, §8.7, §9.1, §9.2
(elision), §9.3, §9.4, §10, §12.2-§12.4, §13.1 (type and lifetime
parameters), §13.2 (without GATs, orphan rules), §13.3-§13.5, §14, §15.3,
§15.4, §16.1-§16.2 (declarations, scalars), §16.4, §17.2, §18, §19, §20
(as amended), §22, threads (`docs/concurrency.md` §1-§10).

Frozen, fix owed: §1.3, §6.3, §6.4, §7.6, §8.4, §8.5 (Q14), §11, §12.1
(native), §13.1 (const no-I/O position), §13.2 (dot-call ambiguity), §15.1,
§20 (global initializers that write), §21 (L18, L23, L27). Section 2 lists
each.

## 2. Frozen, fix owed

The 16 known failures (`conformance/README.md`) and the recorded defects
with no case. "Changes acceptance" says whether the fix refuses, or changes
the meaning of, a program stage 1 accepts today; `docs/versioning.md` §3
allows, within an edition, only accepting more, soundness fixes and new
diagnostic text, so those fixes have to land before version 1 or their
sections leave it (decision 2).

| what | KF | § | source | changes acceptance |
|---|---|---|---|---|
| Output is an effect (Q5) | `output-is-an-effect`, `global-let-no-effects` | 1.3, 20 | Δ28; spec-freeze Q5 (cost: the rows of every function that prints) | yes |
| A non-copy field moved out of a `Drop` type in safe code refused | `match-custom-drop-no-deconstruct`, `l23-field-move-from-drop` | 6.3, 7.6, L23 | Δ24 | yes |
| Every clause checked under a constant subject | `clauses-each-must-consume-constant` | 6.4 | G11 | yes |
| Generative loop identity; `loop_at`/`continue_at` | `loop-break-lexical-loop`, `continue-at-label`, `l27-label-brands-invariant` | 11, L27 | Δ23 (spec-freeze: `world.glorious`'s loop signatures change; programs keep their source) | yes (which loop a `break` in a callback leaves) |
| Ambiguous dot calls refused | `trait-dot-call-ambiguous` | 13.2 | Q1, Δ14 | yes |
| An `unsafe fn` body needs `unsafe { }` | `unsafe-fn-body-needs-scope` | 15.1 | Δ27 | yes |
| Q14's rules checked as written: a written `Use` of a `RunsIn` callable checked against the callee's body; exclusion taken from signatures only; a callable holding an exact-linear value not returned as a written `fn(..)` type | `chained-callee-drops-unrun`, `alternatives-need-one-environment`, `l18-unrun-returned-as-fn` | 8.4, 8.5, L18 | spec-freeze §5 Q14 ("Stage 1") | yes (the last is a soundness fix) |
| A constant that writes refused at its position | `const-no-io` | 13.1 | Δ5 | no (diagnostic position) |
| Native non-self `tail` a guaranteed transfer | none | 12.1, 17.4 | Δ22 | no |
| A function nothing calls is checked | none | 18 ¶1 | G22; no fix recorded in `docs/decisions.md` | yes |
| Borrow refusals of programs the spec accepts | none | 9.1, 7.5 | G22; no fix recorded | no (accepts more) |
| An operation raised through another handler's arm | none | 10.5 | G22; no fix recorded | no |
| The method-call section Δ14's amendment needs (lookup by receiver type, adjustments, ambiguity) written | — | 13.2 | spec-freeze Δ14 | — |

Raw pointers (`raw-pointer-deref`, Δ12) and const generics
(`const-generic-length`, Δ18) are also known failures, but their sections
are unstable (§3), so they do not hold version 1 back.

## 3. Unstable or experimental at version 1

| feature | why | rests on |
|---|---|---|
| Multi-shot resumptions `[n, n]`, n > 1 | not in version 1 at all: removed by Q1 (Δ20); the compiler has none, a second resume shared mutable cells and ran scope ends and `defer`s twice; L34 has no case | DEC "Resumptions are one-shot"; `docs/abi-3.md` §5 (the `[n,n]` note: "when multi-shot lands, ... frames on the heap") and §10 item 1 ("the design leaves room") |
| Platforms other than x86-64 Linux | one target profile (Q9); `usize` fixed at 8 bytes; C conventions of aarch64 and Windows not done; releases are built only as `glorious-VERSION-x86_64-linux` on `ubuntu-24.04` | Δ11; DEC "C interop: `#[repr(C)]` by value, ..." ("Not done"); `release/package.sh` 2, 41; `.github/workflows/ci.yml` (`runs-on`) |
| Native code generation (`glorious native`) as a conformance promise | marked unstable; the suite's recorded results are of `glorious run` only; native `tail` not guaranteed | `docs/stability.md` §12; `conformance/README.md` "Results against stage 1"; Δ22; decision 10 |
| Shared VM/native ABI (§17.1, §17.3-§17.6) | no ABI descriptor; engines differ under `unsafe` (U1, U2, U7) | Δ31; `docs/unsafe.md`; `docs/versioning.md` §6 |
| Bytecode format | no promise across releases: the VM reads only its own format number | `docs/versioning.md` §5 |
| Packages, dependencies (§2.1) | no package notion in the compiler | Δ32 |
| `#![no_std]`, `#![no_implicit_prelude]` (§2.5) | found by searching the text (a comment counts) | `docs/stability.md` §2; `Glorious/Driver.lean` 514, 982 |
| `#[repr(transparent)]`, `#[non_exhaustive]` (§4.2, §16.2) | accepted and ignored | Δ8; decision 4 |
| `const { .. }` blocks | not in the spec | Δ6; spec-freeze Δ6 ("Unstable") |
| Variadic tuples `(H, ..R)`, `f(..t)` | not in the spec; the library uses them | Δ10; spec-freeze Δ10 ("Unstable") |
| `#[intrinsic]`, `#[fallback]`, `#[lang]`, `#[prelude]` | the library's own; a program's `#[lang]` is refused | Δ9; DEC "What the compiler knows of the library ..." ("Only the library may mark"); decision 5 |
| `coerce f` in a program | refused (Q6) | DEC "Spec-freeze decisions Q2, Q6, Q11, Q12" |
| Variance, drop check (§9.2) | not examined | `docs/stability.md` §8, "Open questions" |
| Direct label jumps without search (§11 ¶3) | labels unwind at run time | Δ21 |
| Const generics (§13.1) | lengths are type-level binary numbers | Δ18 |
| Generic associated types (§13.2) | parse; use unchecked | `docs/stability.md` §5 |
| Orphan rules (§13.2 ¶2) | one package only | `docs/stability.md` §5 |
| A program's inherent `impl` of a type it does not declare | accepted (Rust refuses it); collides with the library's semver | DEC "A program's `impl` of a type it does not declare"; decision 7 |
| Raw pointers (§15.2) | two pointer types, no `*p` | Δ12 |
| `transmute`, `read_out`, `ptr_*`, `mem_*`, `heap_*` | unsafe operations; engines differ | `docs/stability.md` §10; `docs/unsafe.md` |
| C FFI beyond declarations and scalars (§16.1-§16.3) | one convention (System V); no C function-pointer types (`usize`), no `long double`/`__int128`/over-aligned structs by value, callbacks never freed, the VM resolves symbols by `dlsym` | Δ7, Δ30; DEC "C interop: ..." ("Not done"); `docs/stability.md` §11 |
| Enums of more than 256 constructors | one-byte tag; untried | `docs/stability.md` "Open questions" |
| Threads: `Send`/`Sync`, borrowing threads of the system, cell destruction, atomics on raw memory, `recv` for threads of the system, closing channels, `available_parallelism()` | not frozen by the concurrency text | `docs/concurrency.md` §12 |
| The library beyond the core prelude | Rust's shapes, not the library spec's; `Vec`, `String`, `&str`, `&[T]`, formatting, and all of `std` but `option`, `result`, `cmp`, `int`, `char`, `value`, `tuple` unstable | `docs/stability.md` §13; `docs/library-status.md`; decision 12 |

## 4. The differences Δ1-Δ33 at version 1

| Δ | at version 1 | source |
|---|---|---|
| 1 `&str`, `&[T]` | stable, spec amended | Q1 |
| 2 `defer` | stable, spec amended (§7.7, §20) | Q1 |
| 3 `coerce` | the library's six stable, a program's refused | Q6; DEC "Spec-freeze decisions Q2, Q6, Q11, Q12" |
| 4 `else if` | stable, by the parameter's type | Q7; DEC "What the compiler knows of the library ..." |
| 5 const that writes | refused; position owed | KF `const-no-io` |
| 6 `const { }` | unstable | spec-freeze Δ6 |
| 7 `#[repr(C)]` | by value and pointer (System V); unstable | DEC "C interop: ..."; spec-freeze Δ7 |
| 8 `repr(transparent)`, `non_exhaustive` | accepted and ignored; open | decision 4 |
| 9 library attributes | open | decision 5 |
| 10 variadic tuples | unstable | spec-freeze Δ10 |
| 11 one target | the one profile of 1.0 | Q9 |
| 12 raw pointers | unstable | spec-freeze Δ12 |
| 13 `a[i] = v` | stable, spec amended | Q1 |
| 14 dot calls | stable, spec amended; section to write, ambiguity fix owed | Q1; KF `trait-dot-call-ambiguous` |
| 15 `is` | stable, spec amended | Q1 |
| 16 names by spelling | fixed | Q4; DEC "What the compiler knows of the library ..." |
| 17 overlap | stable, spec amended | Q8 |
| 18 const generics | unstable | spec-freeze Δ18 |
| 19 `[0, 1]` default | stable, spec amended | Q1 |
| 20 multi-shot | removed from the spec | Q1 |
| 21 labels by unwinding | spec text kept; the guarantee unstable | spec-freeze Δ21 |
| 22 native `tail` | fix owed | spec-freeze Δ22 |
| 23 `LoopControl<B>` | fix owed | KFs of §2 |
| 24 field moved out of `Drop` | fix owed | KFs of §2 |
| 25 control contracts | replaced by Q14 (Δ25 resolved); fix owed | spec-freeze §5 Q14; KFs of §2 |
| 26 modules as units | stable, spec amended | Q1 |
| 27 `unsafe fn` body | fix owed | KF `unsafe-fn-body-needs-scope` |
| 28 output | decided an effect (Q5); fix owed | KFs `output-is-an-effect`, `global-let-no-effects` |
| 29 no `unsafe Fn` | stable, spec amended | Q1 |
| 30 C FFI | unstable | spec-freeze Δ30 |
| 31 ABI descriptor | unstable | Q9; spec-freeze Δ31 |
| 32 packages | unstable | spec-freeze Δ32 |
| 33 threads | in 1.0 (`docs/concurrency.md` §1-§10) | Q10 |

## 5. Decisions left to the user

spec-freeze §5 answered Q1-Q13, and Q14 answered decision 6 below. These
are what it left open, or what follows from it. Each: the question, the
options, the recommended one first.

**1. What is the version 1 text?** spec-freeze §5 amends the spec without
editing it, until "a new edition is written from it". (a) **Write the
consolidated specification 1.0** from the spec, spec-freeze §5,
`docs/concurrency.md` §1-§10 and the library-spec amendments Δ1 implies,
before version 1 is declared: `docs/versioning.md` §3 defines edition 1 as
the specification at 1.0 with each Δ written into it or removed, and §8
item 3 asks it. (b) Declare version 1 as draft 1.0 plus the amendment
documents.

**2. Does version 1 wait for the fixes of §2?** (a) **Yes for every fix
marked "changes acceptance"**; the others (a diagnostic's position, native
`tail`, accepting more) may follow in 1.x: `docs/versioning.md` §3 lets a
release within an edition only accept more, fix a soundness hole, and
change diagnostics. (b) Ship version 1 with those sections marked unstable
(§1.3, §6.3, §6.4, §11, §15.1 and parts of §13.2, §20 would leave it).

**3. The recommendations of spec-freeze §2 that §5 did not decide**: Δ6,
Δ10, Δ12, Δ18, Δ21, Δ30, Δ31, Δ32 unstable; Δ22 fixed with the text kept.
(a) **Adopt them as written** (spec-freeze §2.1, §4). (b) Decide one by one.

**4. `#[repr(transparent)]` and `#[non_exhaustive]` (Δ8).** (a) **Refuse
both until they mean what §4.2 and §16.2 say**, as spec-freeze Δ8
recommends: §20 reserves attribute syntax for specified forms, and stage 1
accepts both (`Glorious/Syntax/Parser.lean` 804-806). (b) Implement
`#[non_exhaustive]` for version 1: `docs/versioning.md` §4 makes adding a
variant to a public enum a major change until it means what the spec says.

**5. Library-only attributes (Δ9).** `#[intrinsic]`, `#[fallback]`, and
since Q4 `#[lang(key)]` and `#[prelude]` (DEC "What the compiler knows of the
library ..."). (a) **Name them in §20 as distribution metadata accepted only
in the distribution's library**, as spec-freeze Δ9 recommends for the first
two; a program's `#[lang]` is already refused. (b) Leave them outside the
spec as the library's internals.

**6. §8.4-§8.5, control contracts and `Available` (Δ25).** Answered by
spec-freeze §5 Q14: §8.4-§8.5 are replaced by the explicit mechanisms stage
1 has (callables of one `E: Environment<'e>`; the unrun callable given back
linearly and taken over by a parameterless `RunsIn<E, (X,)>` block), §8.3 is
refined, and contracts inferred from bodies and attached to plain `Result`
values are ruled out in principle. L15-L18 are restated in
`21-required.cases`; an explicit `Unrun<E, F>` carrier is the path after 1.0.

**7. A program's inherent `impl` of a library type** (DEC "A program's `impl`
of a type it does not declare": accepted, and a program's function of a
name the type already has is refused). Under `docs/versioning.md` §4 a
library minor release may add `Vec::second`, which would then refuse a
program that declared its own. (a) **Unstable in version 1** (or refused,
as Rust does) until §13.2 ¶2's package-locality rule covers inherent
implementations. (b) Stable, with adding an inherent function to a library
type counted as a major change.

**8. §13.5's declared limit.** Stage 1 refuses an obligation that asks
itself of ever larger types by the same implementation, and does not use a
count ("a deep but finite program could reach it", DEC "A trait obligation
that asks itself of ever larger types is refused"); §13.5 asks resource
bounds "for a fixed configured limit" with exhaustion an explicit
diagnostic, and allows refusing programs past the declared limit. (a)
**Keep §13.5**: the recursion refusal is the precise diagnostic, the
declared limit the backstop for what it does not catch, and L46 gets its
case. (b) Amend §13.5 to the recursion rule alone.

**9. Float literals decided later (Q11's limit).** `let b = 1.5; let a: f32
= b` keeps `b` an `f64` (DEC "Spec-freeze decisions Q2, Q6, Q11, Q12").
(a) **Freeze Q11 as implemented** (the width taken where the literal is
checked); settling it later as integer literals are would only accept more,
which `docs/versioning.md` §3 allows within an edition. (b) Settle it as
integers before version 1.

**10. Is native code part of the version 1 promise?** (a) **Yes for safe
programs**, once the suite is run with a command that builds natively
(`conformance/README.md` "Chapters") with no unexpected failure and Δ22 is
fixed; the ABI (§17.1, §17.3-§17.6) stays unstable as Q9 says. (b) Version 1
promises `glorious run` (the Rust VM) only; `glorious native` stays
unstable (`docs/stability.md` §12).

**11. The pre-alpha policy (§1.2, D40).** It promises nothing: "no legacy
source, API, ABI ... compatibility obligation". (a) **Replace it at 1.0 by
`docs/versioning.md`**: one toolchain version from the tag, editions from 1,
unstable features only under `unstable = true` / `--unstable`, stable
library modules kept for the major version; and do its §8 items 1, 2, 5 and
6 before version 1 (item 4 is done). (b) Semver of the toolchain only, no
editions.

**12. The library in version 1.** `docs/versioning.md` §4 makes an unstable
module usable only as unstable features are, and `docs/stability.md` §13
marks `Vec`, `String`, `&str`, `&[T]`, `Display`/`Debug` unstable, while
the conformance suite itself relies on `String::from` and `say`
(`conformance/README.md` "What the cases assume"). (a) **Amend the library
spec to the Rust shapes the DECs chose** for the prelude (Δ1; DEC "`Vec` and
iteration in the prelude", "`String`, `Display`, `Debug` and `Formatter` in
the prelude") and freeze those with the modules §13 marks stable; the rest
stays unstable. (b) Freeze only what §13 marks stable today; every program
that uses `Vec` or `String` needs `unstable = true`.

## 6. Owed before version 1 (no decision needed)

- The fixes of §2 that change acceptance (decision 2).
- The method-call section of §13.2 that Q1's Δ14 needs (spec-freeze Δ14).
- Required cases: L34 (to go with Δ20's amendment, spec-freeze Δ20), L43
  (Δ31) and L46 (decision 8) have no case in
  `conformance/21-required.cases`.
- The stale documents of spec-freeze §4: `docs/bytecode.md` (Generation 1),
  `docs/abi-3.md` (`Int`, `glo_*`), `docs/soundness.md`; and
  `docs/stability.md` itself, written before spec-freeze §5 (it still calls
  `pub(crate)` unchecked, §9, against Q12, and the block rule of G9 stable,
  §4, against Q2).
- An enum of more than 256 constructors tried (`docs/stability.md` "Open
  questions").
