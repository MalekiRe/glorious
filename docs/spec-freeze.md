# Freezing the specification for 1.0 (a proposal)

The todo: freeze the core of the language specification before the stage 2
checker is written, and list what is unstable. This document says which parts
of `glorious-language-specification.md` ("the spec", consolidated draft 1.0)
stage 1 already agrees with, every place it does not, what to do about each,
which of those only the user can decide, and what stays unstable at 1.0. It
changes nothing by itself: the spec and `docs/redesign.md` are not edited
here; each recommendation names the text that would change.

## Sources and notation

| mark | means |
|---|---|
| §n | a section of the spec |
| Δn | difference n of `docs/stability.md`, "Differences from the specification" |
| KF `name` | a conformance case stage 1 fails, listed in `conformance/README.md` "Known failures"; the case is in `conformance/NN-*.cases` |
| DEC *title* | the section of `docs/decisions.md` with that title |
| DEC⁺ *title* (P) | a section of `docs/decisions.md` added by the agent patch P (`/home/malek/Projects/agents/P`), queued for this tree and not yet in it |
| gaps: *title* | an entry of the shared gaps file (`/home/malek/.omp/agent/sessions/-tmp/2026-11-10T00-56-36-015Z_01a1c2f4-f5af-76b7-b10b-4bf4c3f42626/local/gaps.md`) |
| case N | the case at line N of `tests/cases.cases` |
| L*nn*, D*nn* | the spec's required cases (§21) and decision register (§22) |

Pass counts are those of `conformance/README.md` "Results against stage 1"
(this tree's binary of 4 December 2026 18:02: 746 cases, 688 passed, 0
unexpected failures, 58 known failures). Per-section counts below are the
cases whose header names that section, counted from the `.cases` files.
Where a known failure is fixed by a queued patch, that is said with the
patch and the gaps entry; I did not run the suite against the patched
compiler, so "fixed" is the patch's claim, not a measured pass. Use counts
("≈ N lines") are `rg` line counts over `library/ tests/ examples/ covey/
tools/ bench/ conformance/`, estimates of how much source a change touches.

---

## 1. The core to freeze

Verdicts:

- **F** — freeze as written: every conformance case of the section passes
  and no Δ, known failure or open gap touches it.
- **F\*** — freeze the text as written; the implementation has a defect to
  fix (§2), no spec change.
- **A** — freeze after the spec takes a departure the implementation has
  decided (§2 says the amendment).
- **Q** — depends on a user decision (§3).
- **U** — unstable at 1.0 (§4): not frozen.

A section may carry several marks, for different paragraphs.

### 1.1 By chapter

| chapter | cases | passed | known failures | verdict |
|---|---|---|---|---|
| 1 Authority, principles | 18 | 18 | 0 | F; Δ16 and Δ28 break §1.1/§1.3 in mechanism (F\*, Q) |
| 2 Modules, imports | 48 | 42 | 6 | §2.4 F; §2.2/§2.3 A (Δ26); §2.1 packages U |
| 3 Lexical | 58 | 56 | 2 | §3.1, §3.2 (integers), §3.4 F; §3.3 A (Δ1) |
| 4 Types, layout | 51 | 48 | 3 | §4.2, §4.3 F\*; §4.1 A (Δ1); §4.4 U (Δ11) |
| 5 Functions, binding | 74 | 66 | 8 | §5.1, §5.2, §5.5 F; §5.3 A (Δ13); §5.4 Q |
| 6 Pattern callables | 50 | 47 | 3 | §6.1 F; §6.2–§6.4 F\* |
| 7 Ownership | 48 | 44 | 4 | §7.2–§7.4 F; §7.1, §7.5–§7.7 F\* |
| 8 Callable evidence | 33 | 31 | 2 | §8.3, §8.6, §8.7 F; §8.1 A (Δ29); §8.2 Q; §8.4, §8.5 U (Δ25) |
| 9 Borrowing | 35 | 34 | 1 | §9.1 F; §9.2 elision F, variance U; §9.3, §9.4 A (Δ15) |
| 10 Effects | 55 | 52 | 3 | §10.2–§10.5, §10.7, §10.8 F; §10.1, §10.6 A (Δ19, Δ20) |
| 11 Labels | 24 | 22 | 2 | F\* (Δ23); direct-jump requirement U (Δ21) |
| 12 Tail | 19 | 16 | 3 | §12.1, §12.4 F\* (Δ22); §12.2, §12.3 F\* |
| 13 Traits | 38 | 32 | 6 | §13.3, §13.4 F; §13.2 Q (Δ14, Δ17), U (GAT, orphans); §13.1 consts U (Δ18); §13.5 F\* |
| 14 Operators | 35 | 32 | 3 | fixity F\*; comparisons and coercions Q (Δ16, Δ3) |
| 15 Unsafe | 21 | 19 | 2 | §15.3, §15.4 F; §15.1 F\* (Δ27); §15.2 U (Δ12) |
| 16 C FFI | 17 | 15 | 2 | §16.4 F; §16.1–§16.3 U (Δ7, Δ30) |
| 17 Shared ABI | 16 | 16 | 0 | §17.2 F; §17.1, §17.3–§17.6 U (Δ31, Δ11) |
| 18 Failure, determinism | 18 | 18 | 0 | F (float rules unchecked, §4) |
| 19 Core boundary | 9 | 8 | 1 | F\* (Δ16) |
| 20 Grammar | 18 | 14 | 4 | A (Δ2, Δ6, Δ9, Δ10); globals F\* |
| 21 Required cases | 45 | 42 | 3 | follows the sections; 9 of L01–L48 have no case (§4) |
| 22 Decision register | 16 | 16 | 0 | F, except rows the amendments of §2 rewrite (D07, D10, D17, D24, D27, D37, D39) |

### 1.2 By section

`n/m` is passed/total conformance cases of the section.

| § | cases | what touches it | verdict |
|---|---|---|---|
| 1.1 | 10/10 | Δ16: the compiler finds `if`, `else`, `eq`, `lt`, `index`, ... by spelling (`Glorious/Syntax/Ast.lean` `builtinNames`) | F text, F\* Δ16 (Q4) |
| 1.2 | — | — | F |
| 1.3 | 8/8 | Δ28: output is not an effect | F text, Q5 |
| 2.1 | 5/5 | Δ32: no packages | F (modules and files); packages U |
| 2.2 | 10/12 | Δ26 (KF `vis-descendant-reads-private`, `vis-descendant-reads-crate-private`); `pub(crate)`/`pub(super)` not checked (`docs/stability.md` §9) | A (Q1), Q12 |
| 2.3 | 17/20 | Δ26 (KF `use-crate-path-from-child`, `use-reexport-cycle-benign`); gap `Type<Args>::member` (KF `inherent-generic-owner-args`) | A (Q1), F\* |
| 2.4 | 8/8 | — | F |
| 2.5 | 2/3 | gap: prelude names (KF `prelude-type-name-shadowed`, fixed); `#![no_std]` found by a text search (`docs/stability.md` §2) | F\*; no-std U |
| 3.1 | 14/15 | gap: invalid UTF-8 (KF `utf8-invalid-encoding`, fixed) | F\* |
| 3.2 | 24/24 | an expected `f32` does not select a float literal's width (`docs/stability.md` §1, open question) | F integers; Q11 floats |
| 3.3 | 11/12 | Δ1 (KF `string-literal-is-str`) | A |
| 3.4 | 7/7 | — | F |
| 4.1 | 12/14 | Δ1; gap: literals past 64 bits (KF `int-u64-max-literal`, `int-128-literals`, fixed) | A, F\* |
| 4.2 | 18/18 | Δ8: `#[non_exhaustive]` accepted and ignored | F except the `#[non_exhaustive]` paragraph (U) |
| 4.3 | 16/17 | gap: struct constants in patterns (KF `constant-pattern-struct-const`, partly fixed) | F\* |
| 4.4 | 2/2 | Δ11: `usize` fixed at 8 bytes, one target | U (Q9) |
| 5.1 | 15/15 | (a `;` before a body was accepted: fixed, DEC⁺ "Front-end gaps (FrontGaps)" (FrontGaps.patch)) | F |
| 5.2 | 12/12 | — | F |
| 5.3 | 22/25 | Δ13 (KF `index-assign-excluded`); gaps: KF `assign-uninitialized-no-drop`, `move-into-unused-binding-then-use` (both fixed) | A (Q1), F\* |
| 5.4 | 12/17 | blocks outside arguments (KF `block-let-evaluated`, `block-let-typed-evaluated`, `block-statement-evaluated`); Δ4 (KF `else-if-unbraced-refused`); gap KF `closure-compact-result-position` (fixed) | Q2, Q7 |
| 5.5 | 5/5 | — | F |
| 6.1 | 7/7 | — | F |
| 6.2 | 27/28 | gap: `_` after a binder not unreachable (KF `unreachable-wildcard-after-binder`) | F\* |
| 6.3 | 5/6 | Δ24 (KF `match-custom-drop-no-deconstruct`) | F\* |
| 6.4 | 8/9 | gap: constant subject (KF `clauses-each-must-consume-constant`) | F\* |
| 7.1 | 12/15 | gaps: `Use` classes (KF `class-affine-restriction`, `bound-zero-zero-not-public`, `bound-other-interval-not-public`, fixed) | F\* |
| 7.2–7.4 | 17/17 | — | F |
| 7.5 | 3/4 | gap: KF `partial-move-restore` (fixed by SoundGaps-2.patch) | F\* |
| 7.6 | 8/8 | Δ24; gap: a `mut` clause binder never dropped | F\* |
| 7.7 | 4/4 | gap: natively, clause bindings not destroyed when an operation is raised out | F\* |
| 8.1 | 7/8 | Δ29 (KF `unsafe-fn-bound`); Δ25 (`RunsIn`, `Environment` as bounds only) | A (Q1) |
| 8.2 | 12/13 | unique capture (KF `capture-borrow-conflict`) | Q3 |
| 8.3 | 5/5 | built otherwise (DEC "Blocks that share an environment"), same behaviour | F |
| 8.4 | — | Δ25 | U |
| 8.5 | 3/3 | Δ25; `available_to_unit` replaced by the `option` coercion (DEC "Coercions are declared by the program") | U |
| 8.6, 8.7 | 4/4 | — | F |
| 9.1 | 20/20 | refusals of some programs Rust accepts (gaps: "Names (agent `Names`)") | F |
| 9.2 | 4/4 | variance and drop check not examined (`docs/stability.md` §8) | F elision; variance, drop check U |
| 9.3 | 7/8 | Δ15; gap: `is` moved its subject (KF `is-observational`, fixed) | A, F\* |
| 9.4 | 3/3 | Δ15 | A |
| 10.1 | 7/8 | Δ19 (KF `effect-resumptive-default-exact`) | A (Q1) |
| 10.2–10.4 | 23/23 | — | F |
| 10.5 | 6/6 | gaps: a label in a handler's arm, an operation raised through another handler's arm: compiler defects | F\* |
| 10.6 | 8/10 | Δ20 (KF `resume-exact-two`, `resume-exact-two-tail-resume`) | A (Q1) |
| 10.7, 10.8 | 8/8 | — | F |
| 11 | 22/24 | Δ23 (KF `loop-break-lexical-loop`, `continue-at-label`); Δ21 | F\*; direct jumps U |
| 12.1 | 6/6 | Δ22 | F\* |
| 12.2 | 8/9 | gap: cleanup before arguments (KF `tail-arguments-before-cleanup`) | F\* |
| 12.3 | 1/3 | gaps: KF `tail-handler-transformation`, `tail-handler-delimiter` | F\* |
| 12.4 | 1/1 | — | F |
| 13.1 | 8/11 | Δ18 (KF `const-generic-length`); Δ5 (KF `const-no-io`, fixed); gap KF `generic-lifetime-not-type` | consts U; F\* |
| 13.2 | 19/21 | Δ17 (KF `trait-overlap-no-specialization`); Δ14 (KF `trait-no-method-syntax`); GAT use unchecked; no orphan rules | Q8, Q1; U |
| 13.3, 13.4 | 4/4 | — | F |
| 13.5 | 1/2 | gap: solver depth (KF `solver-recursive-obligation`, partly fixed) | F\* |
| 14 | 32/35 | Δ16 (KF `op-no-hidden-clone`); Δ3; gaps KF `op-conflicting-fixities`, `as-float-integer` (fixed, but see G13) | F\* fixity; Q4, Q6, Q13 |
| 15.1 | 14/15 | Δ27 (KF `unsafe-fn-body-needs-scope`) | F\* |
| 15.2 | 4/5 | Δ12 (KF `raw-pointer-deref`) | U |
| 15.3, 15.4 | 1/1 | — | F |
| 16.1 | 8/9 | Δ30 (KF `export-function`) | U |
| 16.2 | 7/8 | Δ7 (KF `c-types-repr-c-struct`) | U |
| 16.3 | — | Δ30 | U |
| 16.4 | — | unwinding into C stops the program (`docs/stability.md` §11) | F |
| 17.1 | — | Δ31 | U |
| 17.2 | 13/13 | the tag is one byte; past 256 constructors untried (`docs/stability.md`, open questions) | F (one-byte tag noted) |
| 17.3–17.6 | 3/3 | Δ31, Δ22 | U |
| 18 | 18/18 | NaN and signed-zero rules not checked (`docs/stability.md` §3) | F |
| 19 | 8/9 | Δ16 (KF `is-through-renamed-if`) | F\* (Q4) |
| 20 | 14/18 | Δ2, Δ6, Δ9, Δ10 (forms not in the grammar); Δ28 (KF `global-let-no-effects`); gaps KF `global-let-uses-global`, `global-let-duplicable` (fixed), `global-recursive-init` (fixed) | A; F\*; Q5 |
| 21 | 42/45 | Δ24 (KF `l23-field-move-from-drop`), Δ20 (KF `l32-tail-resume-exact-two`), gap KF `l44-usize-target` (fixed) | follows §6.3, §10.6 |
| 22 | 16/16 | — | F, rows rewritten by §2 amendments |

### 1.3 The frozen core, in short

Frozen as written: §1.2, §2.4, §3.4, §5.1, §5.2, §5.5, §6.1, §7.2–§7.4,
§8.3, §8.6, §8.7, §9.1, §10.2–§10.4, §10.7, §10.8, §12.4, §13.3, §13.4,
§15.3, §15.4, §16.4, §17.2, §18 — together 168 conformance cases, all
passing. Frozen as written with implementation fixes owed (F\*, each listed
in §2 with its cost): §1.1, §2.5 (without no-std), §3.1, §3.2 (integers),
§4.2 (without `#[non_exhaustive]`), §4.3, §6.2–§6.4, §7.1, §7.5–§7.7,
§10.5, §11 (without the direct-jump requirement), §12.1–§12.3, §13.5, §14
(fixity), §15.1, §19, §20 (globals). The rest waits on an amendment (A,
mostly ratifying decisions already recorded, Q1) or a user question, or is
unstable.

---

## 2. Every departure

Each entry: what the spec says; what stage 1 does; evidence; the
recommendation — **spec** (change the spec to match), **fix** (fix the
implementation), **unstable** (mark it so, freeze neither) — and its cost:
which programs, cases and spec text change. 2.1 is the Δ list of
`docs/stability.md`, all 33; 2.2 is every other known failure and open gap
that departs from the spec. The index at the end of this section maps each
of the 58 known failures to its entry.

### 2.1 The differences of `docs/stability.md`

**Δ1. Text and slices are `&str`, `&[T]`** (§3.3, §4.1, §9.2; library spec §13–§14).
Spec: `"..."` is `Str<'static>`, `b"..."` `Slice<'static, u8>`; library
`Str`/`Slice`. Stage 1: `&'static str`, `&[T]`, two-word views `StrRef`,
`SliceRef` (`library/prelude/scalars.glorious` 148-154). Evidence: DEC
"`Str` gone", "`&[T]` is a slice, and every literal a `[T; N]`"; KF
`string-literal-is-str`. **Spec.** Cost: no program; spec §3.3 ¶2, §4.1 ¶3,
§9.2 ("`Str` is shorthand for `Str<'_>`"), the `Str` in the examples of §5.1
and §5.5, library spec §13–§14; KF `string-literal-is-str` rewritten.

**Δ2. `defer e;`** (§7.7, §20). Spec: no such form. Stage 1: a cleanup run
when the block is left (`Glorious/Syntax/Parser/Expr.lean`, `"defer"`).
Evidence: DEC "A variable destroys what it holds" ("The word `defer`
stays": a `Drop` guard cannot hold a callable that touches a mutable
variable). **Spec**: add to §7.7 (a cleanup, run on every exit, performs no
effect, DEC "An exit runs each cleanup in place") and §20 `Statement`. Cost:
none to programs (≈ 71 lines use it: tests 66, tools 4, examples 1).

**Δ3. `coerce f`** (§14). Spec: only structural coercions (reborrowing,
lifetime shortening, bottom, literal materialization). Stage 1: a function
declared a coercion is applied where one fits, one step, at arguments and
clause results. Evidence: DEC "Coercions are declared by the program"
(user decision); the library declares six (`option`, `string_as_str`,
`fixed_slice`, `fixed_slice_mut`, `vec_slice`, `vec_slice_mut`:
`library/prelude/core.glorious` 48, `string.glorious` 46, `scalars.glorious`
159-163, `vec.glorious` 411-413). **Q6.**

**Δ4. `else if(c) { .. }`** (§5.4, D37). Spec: "A special unbraced `else if`
parser rule is not introduced." Stage 1: the parser takes `if` after the
spelling `else` as a block run in its place
(`Glorious/Syntax/Parser/Expr.lean` 195-201), lazily (`docs/stability.md`
P25); also against §1.1 (a semantic path by a spelling), and DEC "No syntax
for library names" says it is refused. LangGaps-2.patch extends it (`if(a)
{ .. } else if(b) { .. };` without a last `else`; DEC⁺ "`match` on texts,
comparisons in callables, what an `if` lets go" (LangGaps-2.patch)). KF
`else-if-unbraced-refused`. **Q7.**

**Δ5. A `const` initializer may write output** (§13.1). Spec: const
normalization cannot perform I/O. Stage 1 (this tree): the output is lost
(P49). Fixed by Stage1Gaps-2.patch: a constant whose working out writes is
refused (`Comptime.runConst`; DEC⁺ "Gaps fixed: a field of a call's result
as a receiver; nested functions' names; constants that write"; gaps: "what a
constant's initializer writes is dropped silently"). KF `const-no-io`.
**Fix** (done). Cost: none.

**Δ6. `const { .. }` blocks** (§20). Not in the spec. Evidence: DEC
"Constants are worked out at compile time". **Unstable** (keep, do not
freeze; add to the spec once const evaluation's limits, §13.5, are
reported). Cost of removal instead: ≈ 11 lines (tests 10, tools 1).

**Δ7. `#[repr(C)]`** (§16.2, §17.2). Spec: C layout, C-representable.
Stage 1 (this tree): only `T::c_size/c_write/c_read`; values cannot cross to
C (P47). CInterop-2.patch passes `#[repr(C)]` structs by value and by
pointer (x86-64 System V) (DEC⁺ "C interop: `#[repr(C)]` by value, `extern
"C" fn`, libraries and headers" (CInterop-2.patch)); C function-pointer types
remain `usize`. KF `c-types-repr-c-struct` (may pass with the patch; not
run). **Unstable** (one target's convention; see Q9). Cost: none.

**Δ8. `#[repr(transparent)]`, `#[non_exhaustive]`, `#[export_name]`
accepted and ignored** (§4.2, §16.1, §16.2). Evidence:
`docs/stability.md` §2 (P27, P28). CInterop-2.patch gives `#[export_name]`
its meaning. **Fix**: refuse `repr(transparent)` and `non_exhaustive` until
they mean what §4.2 and §16.2 say (accepting and ignoring is the one
outcome §20 does not allow: "Attribute syntax is reserved for specified
forms"); mark both **unstable**. Cost: ≈ 10 lines (tests 5, tools 2,
conformance 3).

**Δ9. `#[intrinsic]`, `#[fallback]`** (§20, §1.2). Library-only attributes.
**Spec**: name them under §20's "compiler/distribution metadata with a
validated identity", accepted in the distribution's library only. Cost:
§20 sentence; a program's own use refused if it is not already (not checked
here).

**Δ10. Variadic tuples `(H, ..R)`, `f(..t)`** (§13.1, §20). Not in the spec.
Evidence: DEC "Variadic implementations checked once", "Lists of values
spread, and no copies for each length". **Unstable.** Cost: none now; ≈ 75
lines use them (covey 44, tests 20, library 6, tools 5).

**Δ11. `usize` is 8 bytes; one target** (§4.4, §17.1, D17, L44). Evidence:
P14; `Glorious/Lower/Layout.lean` 76-77. **Unstable**, Q9.

**Δ12. Raw pointers** (§15.2). Spec: one pair `*const T`, `*mut T`,
dereferenced with `*p` under `unsafe`. Stage 1: prelude `Ptr<T>(usize)`,
`PtrMut<T>(usize)` read with `ptr_ref`/`ptr_load`, and a second unrelated
`Ptr`/`PtrMut` in `library/std/ptr.glorious` built by `transmute`. Evidence:
DEC "Raw pointers are pointers natively"; KF `raw-pointer-deref`. **Fix**
(one pair; `*p` of a raw pointer allowed in `unsafe`), **unstable** until
done. Cost: `std::ptr`'s users (≈ 56 lines in covey, 16 in library); KF
`raw-pointer-deref` then passes.

**Δ13. `a[i] = v`** (§5.3). Spec: "General assignment through overloaded
indexing is excluded from version 1; obtain a checked unique element
reference and assign through it." Stage 1: where the array is a place, the
element is written in place as `*(&mut xs[i]) = v` — the spec's own
recipe, written for the program — else `Index::index_set`
(`scalars.glorious` 365-371). Evidence: DEC "Reading a part of a value with
`drop`; writing over what a reference points to"; KF
`index-assign-excluded`. **Spec**: admit `place[i] = v` as exactly
`*(&mut place[i]) = v` with the one-evaluation place contract §5.3 asks of
compound assignments; drop `index_set`. Cost: §5.3 ¶6; KF rewritten; ≈ 156
lines use it (tests 55, covey 44, bench 26, tools 17, library 14). Q1.

**Δ14. Dot calls `x.f(..)`** (§13.2, D10). Spec: no method syntax in
version 1; "a future method-sugar revision must define receiver adjustment
and ambiguity". Stage 1: dot calls with Rust's receiver adjustment (autoref,
deref through `Deref`, field and element receivers). Evidence: DEC "No
syntax for library names, no Rust surface forms" ("Dot calls stay: they are
the accepted extension"), "Dot calls by the receiver's type, as Rust's",
"Dot-call receivers: where each is decided"; DEC⁺ "`as` of floats, integer
bounds, dot calls through `Deref`, comparisons of places" (LangGaps.patch);
KF `trait-no-method-syntax`. **Spec**: write the method-call section the
spec asks for (lookup by the receiver's type, the adjustments in the order
the DECs give, ambiguity an error), Q1. Cost of the other way: ≈ 4300 lines
with dot calls (covey 1913, tools 1644, tests 390, bench 212, library 129,
examples 30); §13.2 ¶4 and D10 rewritten either way.

**Δ15. `is` without `Bindings`, `BindingContext`, `BranchResult`** (§9.3,
§9.4, D24; library spec `BranchResult`, `Test`). Stage 1: the resolver marks
the subject and the names go to the block the test's success runs (DEC "`is`
gives what it found to the block that runs"); with SoundGaps.patch the test
only looks (DEC⁺ "Soundness gaps: a move into a name, `Use` classes, `is`,
top-level `let`, moving and assigning again"). **Spec**: state §9.3's
observable rule (evaluated once; observational; positive names to the body
selected on success, negative to the fallback; joins export names of one
binder identity) and make §9.4's carriers an implementation's choice. Cost:
§9.4 rewritten, D24, library spec `BranchResult`/`Test`; no program.

**Δ16. The compiler looks up prelude names** (§1.1, §14, §19). Spec: no
semantic path selected by a spelling. Stage 1: `builtinNames`
(`Glorious/Syntax/Ast.lean` 322-336: `if`, `else`, `index`, `deref`,
`replace`, `eq`, `lt`, `cancel`, `transmute`, ...). Seen in KF
`is-through-renamed-if` (`let when = if;` loses `is`'s names) and KF
`op-no-hidden-clone` (`==` of two `String`s borrows both: DEC "`eq` and `lt`
by reference"; LangGaps.patch widens it to places). **Fix**, Q4. Cost:
compiler (bind by declaration identity, §1.2); both KFs.

**Δ17. Overlapping implementations, the narrower chosen** (§13.2). Spec:
no specialization; overlapping heads conflict. Evidence: DEC
"Implementations for every type: `impl<T: Num> Double for T`"
("Specialization"); P21; KF `trait-overlap-no-specialization`. **Q8.**

**Δ18. No const generics** (§13.1). Array lengths are binary type-level
numbers `B0/B1/Z` (`scalars.glorious` 374-383). KF `const-generic-length`.
**Unstable** (the const-parameter paragraph of §13.1). Cost: none now;
implementing it is a checker feature for stage 2.

**Δ19. An operation with no quantity is `[0, 1]`** (§10.1). Spec: a
resumptive operation defaults to `[1, 1]`. Evidence: DEC "Resumptions are
one-shot" (user decision), "Exactly once is resumed"; P29; KF
`effect-resumptive-default-exact`. **Spec** (Q1). Cost: §10.1 sentence; KF
rewritten. Fixing instead would make every undeclared operation's arm resume
or be refused: generators that may stop early (`examples/generators`,
DEC "Exactly once is resumed") would have to say `[0, 1]`.

**Δ20. No `[n, n]` with n > 1** (§10.6, §10.4, §17.4, D27, L32, L34).
Evidence: DEC "Resumptions are one-shot" (user decision: a second resume
shared every mutable cell, ran scope ends and `defer`s twice); cases 730,
7737; KF `resume-exact-two`, `resume-exact-two-tail-resume`,
`l32-tail-resume-exact-two`. **Spec** (Q1): §10.6 admits `[0, 1]` and
`[1, 1]`; the `[n, n]` sentences of §10.4, §10.6 ¶3, §17.4 and L32, L34 go;
D27 rewritten. Cost: no program; three KFs rewritten or removed.

**Δ21. Labels found by unwinding at run time** (§11 ¶3, L36). Spec: label
helpers fused into the destination's frame, no dynamic search. Evidence:
DEC "Other standing decisions" ("a known gap, not a decision against it");
`vm/src/rt3.rs` `glo3_scope`, `glo3_unwind_to`. **Unstable** as an
implementation guarantee; keep the spec text. Observable difference: none
in the suite (§11 passes 22/24 for other reasons); it is cost, and the
foreign-frame rule (§16.4) holds because unwinding into C stops.

**Δ22. Native `tail` relies on LLVM's `tail` marker** except self calls
(§12.1, §17.4). Evidence: `Glorious/Native.lean` 1394, 2620. **Fix**
(`musttail` or a proven constant-space transfer), keep the spec. Cost:
the native back end only.

**Δ23. Unbranded `LoopControl<B>`; no `continue_at`** (§11, §22.1, D07,
D39). Evidence: `library/prelude/world.glorious` 13-24; P5; KF
`loop-break-lexical-loop` (a `break` in a callback written in the outer
loop's body leaves the inner loop), `continue-at-label`. **Fix**: generative
loop identity (§10.3 contextual instances), `loop_at`/`continue_at` in the
library. Cost: `world.glorious`'s loop signatures; programs keep their
source; both KFs pass.

**Δ24. A non-copy field moved out of a `Drop` type in its own module; its
`drop` does not run** (§6.3, §7.6, L23). Evidence: P42; DEC "Reading a part
of a value with `drop`; writing over what a reference points to"; KF
`match-custom-drop-no-deconstruct`, `l23-field-move-from-drop`. **Fix**:
refuse in safe code; the declaring module uses `unsafe` `read_out` (§6.3
"use a defining-module consuming API whose unsafe internals establish a
separate contract"). Cost: code in a type's own module that takes non-copy
fields out of a `Drop` value (not counted); two KFs pass.

**Δ25. No control contracts, no `Available`** (§8.4, §8.5, D04, D05, D23,
L15–L18). `RunsIn`, `Environment` exist as bounds only
(`Glorious/Syntax/Ast.lean` 1256-1261). The behaviour §8.3/§8.5 describe is
reached otherwise: environments carried in values (DEC "Blocks that share an
environment", "Blocks no longer share an environment at run time") and the
`option` coercion in place of `available_to_unit` (DEC "Coercions are
declared by the program"). **Unstable**: §8.4–§8.5 are the stage 2 checker's
design question; the cases that exist pass (§8.5 3/3, L15, L17). Cost: none
now.

**Δ26. Modules are units without cycles** (§2.2, §2.3). Spec: a module's
descendants see its private items; names resolve to a fixed point; benign
re-export cycles legal. Stage 1: a module is like a crate — a child sees
only what its parent makes `pub`, and module use has no cycle. Evidence:
DEC "A module is a unit, and modules have no cycle" (user decision); P44; KF
`vis-descendant-reads-private`, `vis-descendant-reads-crate-private`,
`use-crate-path-from-child`, `use-reexport-cycle-benign`. **Spec** (Q1).
Cost: §2.2 ¶2, §2.3 ¶3 rewritten; four KFs rewritten as refusals.

**Δ27. An `unsafe fn` body is an unsafe scope throughout** (§15.1). Spec: it
still needs explicit `unsafe { }`. Evidence: P46;
`Glorious/Check/Borrows.lean` 639; KF `unsafe-fn-body-needs-scope`. **Fix**.
Cost: the bodies of `unsafe fn`s that use unsafe
operations get `unsafe { }` (≈ 75 `unsafe fn` lines in library, 20 tests, 3
covey, 14 conformance; not every body needs it).

**Δ28. `say`/`print` are not an effect** (§1.3, §2.4, §20; library spec
§27). A function that prints has the empty row (`world.glorious` 3;
`scalars.glorious` 538). KF `global-let-no-effects` (a global's initializer
writes). **Q5.**

**Δ29. No `unsafe Fn` bounds** (§8.1 ¶3). Evidence: DEC "What is unsafe"
("a function is unsafe to name, and once it is a value the one who named it
has answered for it"); P7; KF `unsafe-fn-bound`. **Spec** (Q1). Cost: §8.1
¶3 and §8.1's `unsafe RunsIn`; KF rewritten as a refusal.

**Δ30. C FFI: no function-pointer types, no import table, callbacks never
freed; exports** (§16.1–§16.3, L42). This tree: no exports (KF
`export-function`). CInterop-2.patch adds `extern "C" fn`, `#[export_name]`,
`#[link(name)]`, `glorious native --lib`, `glorious headers` (DEC⁺ "C
interop: ..." (CInterop-2.patch)); still no C function-pointer types (`usize`),
no registration owner for retained callbacks (`docs/stability.md` §11), the
VM resolves symbols by `dlsym` in the process. **Unstable.** Cost: none.

**Δ31. No ABI descriptor; engines differ under `unsafe`** (§17.1, §17.5,
§17.6, L43, L44). Evidence: `rt3.rs` `glo3_start`; `docs/unsafe.md` U1, U2,
U7; `docs/versioning.md` §1. **Unstable.** Cost: none.

**Δ32. No packages** (§2.1 ¶1, ¶3). The compiler has no package notion;
`tools/build` has manifests. **Unstable**; Q12.

**Δ33. Threads** (library spec §1, §34: concurrency is a separately
versioned extension). `library/std/thread.glorious`; `docs/concurrency.md`.
**Unstable**, outside 1.0 (Q10).

### 2.2 Known failures and gaps not in the Δ list

**G1. `Type<Args>::member` in an expression** (§2.3 ¶4). `B<i64>::with(..)`
does not parse. gaps: "`Type<Args>::member` in an expression does not
parse"; "FrontGaps: still open" (needs the impl's self type unified at the
call). KF `inherent-generic-owner-args`. **Fix.** Cost: none to programs.

**G2. A program type named like a prelude internal (`Z`, `B0`, `B1`)**
(§2.5). gaps: "a program type named `Z` ... breaks the prelude" — FIXED by
FrontGaps (DEC⁺ "Front-end gaps (FrontGaps)"). KF
`prelude-type-name-shadowed`. **Fix** (done).

**G3. Invalid UTF-8 refused without a position** (§3.1). FIXED by FrontGaps
(`readSource`). KF `utf8-invalid-encoding`. **Fix** (done).

**G4. Integer literals past 64 bits** (§3.2, §4.1). FIXED by FrontGaps
(`Parse.plainInt`, `settleIntLits`). KF `int-u64-max-literal`,
`int-128-literals`. **Fix** (done).

**G5. A struct `const` as a pattern** (§4.3 ¶4). PARTLY FIXED by FrontGaps:
a record constant written in field order works; a tuple-struct constant and
a record in another order do not. gaps: "a struct `const` is not a
pattern". KF `constant-pattern-struct-const`. **Fix** the rest.

**G6. Assigning a moved-out local whose type has `Drop`** (§5.3 ¶2). FIXED
by SoundGaps (`markMovedRefills`). KF `assign-uninitialized-no-drop`.

**G7. Use after a move into an unused binding** (§5.3, §7.2; a memory fault
at run time). FIXED by SoundGaps (`Uses.runStmts`). KF
`move-into-unused-binding-then-use`.

**G8. A compact callable's shape from an expected result type** (§5.4 ¶1).
FIXED by FrontGaps (`Check.tupledFor`). KF `closure-compact-result-position`.

**G9. A block that is not a call argument is a callable** (§5.4 ¶2). Spec:
"Otherwise it is an ordinary immediately evaluated block." Stage 1: braces
make a callable wherever a block is not an argument or operand whose
expected type is known and no callable; where the expected type is a type
parameter the block is a callable too. Evidence: DEC "A braced block a
clause ends with: the refusal says what it is" ("The rule itself is
unchanged"), "A block where no callable is wanted; `return` and `break_at`"
(Limits), "The audit of what the checker decides and what an argument may
be"; case 7607 ("Conformance L06: not run", pins the stage 1 reading), case
682; gaps: "a block that is not a call argument is a callable, not
evaluated". KF `block-let-evaluated`, `block-let-typed-evaluated`,
`block-statement-evaluated`. (`docs/stability.md` §4 calls the rule stable
and agreeing with §5.4; it agrees only for arguments.) **Q2.**

**G10. `_` after a binder clause not reported unreachable** (§6.2). gaps:
"`_` after a binder clause is not reported unreachable"; FrontGaps: the
program's `_` and the compiler's own catch-alls are one `Pattern.wild`, a
mark is needed. KF `unreachable-wildcard-after-binder`. **Fix.** Cost:
programs with such a dead `_` are refused (not counted).

**G11. A constant subject checks only the clause it selects** (§6.4 ¶1).
Same gaps entry. KF `clauses-each-must-consume-constant`. **Fix.**

**G12. `Use` classes** (§7.1): `impl Use<[0, 1]>` on a duplicable type not
enforced; `Use<[0, 0]>`, `Use<[1, *]>` accepted as bounds. FIXED by
SoundGaps (`onceBy`; the parser refuses other intervals; SoundGaps-2.patch
words the refusal). KF `class-affine-restriction`,
`bound-zero-zero-not-public`, `bound-other-interval-not-public`.

**G13. `as` between floats and integers** (§14 ¶5). This tree copies the
bits. FIXED by LangGaps (DEC⁺ "`as` of floats, integer bounds, dot calls
through `Deref`, comparisons of places"): converts as Rust's `as` — KF
`as-float-integer` then passes — but a float that does not fit the integer
type gives the type's bound and NaN gives 0, where §14 says `as` between
numeric types is checked ("a value that does not fit `T` is a runtime
fault"). **Q13.**

**G14. A field moved out and restored, then the owner used whole** (§7.5).
gaps: "NOT FIXED (SoundGaps)"; fixed since by SoundGaps-2.patch (DEC⁺ "A
field moved out and assigned again; the `Use` bound refusal"). KF
`partial-move-restore`. **Fix** (done; gaps entry not yet updated).

**G15. A unique capture does not exclude reading the place** (§8.2, §9.1).
Spec: captures are inferred by place; a mutation requests unique access for
the closure's life. Stage 1: a callable that mentions a mutable variable
does not borrow it; calling it is checked against live borrows. Evidence:
DEC "References are exclusive" ("Decision: a callable that mentions a
mutable variable does not borrow it"); `docs/soundness.md` F6; DEC⁺
"Soundness gaps: ..." ("Not changed"); gaps: "a unique capture does not
exclude reading the place while the closure is live" (DECIDED with Main, not
the user; "the spec text to reconcile at the freeze"); cases 682, 1617. KF
`capture-borrow-conflict`. **Q3.**

**G16. `tail` checks** (§12.2 ¶2, §12.3, L37). Locals are dropped before a
`tail` call's arguments are evaluated; a `tail` under a handler with a
completion arm, or under its own live delimiter, is accepted and runs as an
ordinary call. gaps: "`tail` checks: cleanup order and handlers". KF
`tail-arguments-before-cleanup`, `tail-handler-transformation`,
`tail-handler-delimiter`. **Fix** (evaluate into protected storage, then
clean up; refuse the two handler cases). Cost: programs that `tail` under
such a handler are refused (not counted); destructor order of `tail` calls
changes.

**G17. A lifetime as a parameter's type** (§13.1 ¶1). gaps: "smaller
refusals missing". KF `generic-lifetime-not-type`. **Fix.**

**G18. Solver exhaustion runs forever** (§13.5, L46). PARTLY FIXED by
FrontGaps (const and global cycles refused); trait-solver depth exhaustion
(fuels in `Check/Bounds.lean`, `Traits`) still not reported. KF
`solver-recursive-obligation`. **Fix**: report exhaustion with the declared
limit (§13.5).

**G19. Conflicting fixities accepted** (§14 ¶2). gaps: "smaller refusals
missing". KF `op-conflicting-fixities`. **Fix.**

**G20. Top-level `let`** (§20 ¶3). An operator or generic call in an
initializer is not found (`G * 2`: "unknown name `*`"): KF
`global-let-uses-global`, open (gaps: "top-level `let`", PARTLY FIXED; needs
a mark for non-written-out lets). Nonduplicable values accepted: FIXED by
SoundGaps (`copiedLet`), KF `global-let-duplicable`. Recursive
initialization crashed the compiler: FIXED by FrontGaps (refused with the
way round), KF `global-recursive-init`. **Fix** the first.

**G21. `<*const T>` lexed as `<*`** (§3.1, L44). FIXED by FrontGaps. KF
`l44-usize-target` (which then checks `usize` is 8 bytes, the one target's
width; Δ11).

**G22. Open defects without a conformance case**, each **fix**, no spec
change:
- A `mut` name a `match` clause binds is never dropped (§7.6). gaps:
  "LangGaps2: a `mut` name a `match` clause binds is never dropped".
- Natively, values a clause bound are not destroyed when an operation is
  raised out of it (§7.7, §10.7): a leak under AddressSanitizer. gaps:
  "EffectsPerf: open after handlers run in place natively".
- A label used inside a handler's arm, and an operation raised through
  another handler's arm, end in "this is a compiler defect" (§10.5, §11).
  Same gaps entry.
- A function nothing calls is not checked (§18 ¶1: safe source errors are
  diagnosed before execution; §1.1 negative examples MUST be rejected).
  gaps: "a function nothing calls is not checked at all".
- Programs the spec accepts that stage 1 refuses as borrow conflicts:
  place expressions through two indexings, a `Copy` field read while
  another field is borrowed (§9.1 ¶3), gaps: "Names (agent `Names`)"; a
  field of a call's result whose type has a `Drop` field (§7.5), gaps:
  "Formatter: a field of a call's result whose type has a `Drop` field is
  refused".

### 2.3 Index of the known failures

| KF | entry | | KF | entry |
|---|---|---|---|---|
| `vis-descendant-reads-private` | Δ26 | | `capture-borrow-conflict` | G15 |
| `vis-descendant-reads-crate-private` | Δ26 | | `is-observational` | Δ15 (fixed by SoundGaps) |
| `use-crate-path-from-child` | Δ26 | | `effect-resumptive-default-exact` | Δ19 |
| `use-reexport-cycle-benign` | Δ26 | | `resume-exact-two` | Δ20 |
| `inherent-generic-owner-args` | G1 | | `resume-exact-two-tail-resume` | Δ20 |
| `prelude-type-name-shadowed` | G2 | | `loop-break-lexical-loop` | Δ23 |
| `utf8-invalid-encoding` | G3 | | `continue-at-label` | Δ23 |
| `string-literal-is-str` | Δ1 | | `tail-arguments-before-cleanup` | G16 |
| `int-u64-max-literal` | G4 | | `tail-handler-transformation` | G16 |
| `int-128-literals` | G4 | | `tail-handler-delimiter` | G16 |
| `constant-pattern-struct-const` | G5 | | `generic-lifetime-not-type` | G17 |
| `assign-uninitialized-no-drop` | G6 | | `const-generic-length` | Δ18 |
| `move-into-unused-binding-then-use` | G7 | | `const-no-io` | Δ5 |
| `index-assign-excluded` | Δ13 | | `trait-overlap-no-specialization` | Δ17 |
| `closure-compact-result-position` | G8 | | `trait-no-method-syntax` | Δ14 |
| `block-let-evaluated` | G9 | | `solver-recursive-obligation` | G18 |
| `block-let-typed-evaluated` | G9 | | `op-conflicting-fixities` | G19 |
| `block-statement-evaluated` | G9 | | `op-no-hidden-clone` | Δ16 |
| `else-if-unbraced-refused` | Δ4 | | `as-float-integer` | G13 |
| `unreachable-wildcard-after-binder` | G10 | | `unsafe-fn-body-needs-scope` | Δ27 |
| `match-custom-drop-no-deconstruct` | Δ24 | | `raw-pointer-deref` | Δ12 |
| `clauses-each-must-consume-constant` | G11 | | `export-function` | Δ30 |
| `class-affine-restriction` | G12 | | `c-types-repr-c-struct` | Δ7 |
| `bound-zero-zero-not-public` | G12 | | `is-through-renamed-if` | Δ16 |
| `bound-other-interval-not-public` | G12 | | `global-let-uses-global` | G20 |
| `partial-move-restore` | G14 | | `global-let-duplicable` | G20 |
| `unsafe-fn-bound` | Δ29 | | `global-let-no-effects` | Δ28 |
| | | | `global-recursive-init` | G20 |
| | | | `l23-field-move-from-drop` | Δ24 |
| | | | `l32-tail-resume-exact-two` | Δ20 |
| | | | `l44-usize-target` | G21 |

(58 rows: 27 left, 31 right.)

---

## 3. Questions only the user can decide

Each: options, the recommended one first, and its cost.

**Q1. Ratify the departures already decided, by amending the spec?**
Δ1 (`&str`), Δ2 (`defer`), Δ13 (`a[i] = v` as `*(&mut a[i]) = v`), Δ14
(dot calls, with a method-call section written), Δ15 (`is` without the
sealed carriers), Δ19 and Δ20 (one-shot resumptions), Δ26 (modules as
units), Δ29 (no `unsafe Fn`). (a) **Amend the spec for all** — no program
changes; the spec sections and register rows of §2.1, and 12 KFs rewritten.
(b) Revert some: each entry of §2.1 gives the cost; Δ14's is ≈ 4300 lines,
Δ26's the module structure of every multi-module program.

**Q2. A block outside a call argument (§5.4, G9).** (a) **Fix: as the spec,
a block runs where it is unless the type expected of it is a callable**;
`{ => .. }` and `fn() { .. }` make callables. Removes a trap Rust users hit
(DEC "A braced block a clause ends with"). Cost: ≈ 56 lines in
`tests/*.cases` bind `let f = { .. }` as a callable (none in library,
covey, tools, bench), case 7607 and case 682 change; a type-parameter
argument runs the block. (b) Amend the spec to stage 1's rule (braces make a
callable except where a known non-callable is expected). Cost: §5.4 ¶2-3,
L05, L06 rewritten; three KFs rewritten.

**Q3. Callables and mutable variables (§8.2, G15).** (a) **Amend §8.2**: a
callable that mentions a mutable variable holds no loan of it; each call is
checked against the loans live at it (and a move out is refused while such
a callable can run). This is what lets `while({ i < 5 }) { i = i + 1 }` be
two library callables without control contracts (Δ25). Cost: §8.2 ¶1; KF
`capture-borrow-conflict` rewritten. (b) Fix to the spec: needs §8.3–§8.5's
contracts for every loop first; cases 682, 1617 refused.

**Q4. What the compiler may know of the library (Δ16, §1.1, §19).** (a)
**Fix: bind by declaration identity, not spelling** — the library marks the
declarations the compiler needs (as §1.2 says intrinsics are bound), so
`let when = if;` keeps `is`'s names (KF `is-through-renamed-if`), and the
comparison of non-copied places by reference becomes the library's
declared choice: the `==`/`<` fixities bound to functions over references,
with §14 amended to say a comparison operator borrows its place operands
(KF `op-no-hidden-clone` rewritten; no program changes, it is today's
behaviour). (b) Amend §1.1/§19 to allow a fixed list of names — gives up
L01's renaming guarantee for those names.

**Q5. Is writing output an effect (§1.3, Δ28)?** (a) **Yes, as the spec**:
`say`/`print` perform a console effect that `main`'s host handles. Keeps
§1.3 and makes §20's memoizable globals and §13.1's const rule checks of
rows instead of run-time detection. Cost: the row of every function that
prints (≈ 610 lines with `say` in tests, 670 in covey, 990 in conformance,
whose README already provides `say` unrestricted). (b) Amend §1.3: output
is a host write outside rows. Cost: §1.3, §20 ¶3, library spec §27; KF
`global-let-no-effects` must then be refused another way.

**Q6. Declared coercions (Δ3).** (a) **Keep for the library only**: the six
library coercions (Rust's deref and unsizing: `String` → `&str`, arrays and
`Vec` → slices, plus `Result` → `Option`) listed in §14 as the library's
manifest coercions; `coerce` in a program refused and unstable. Cost: ≈ 10
test and tools lines that declare their own. (b) Amend §14 to admit
`coerce` generally (DEC "Coercions are declared by the program" rules). (c)
Remove: every implicit use becomes a call (not counted; the `Result` →
`Option` one is behind every `if` without `else` matched as an `Option`).

**Q7. `else if` (Δ4).** (a) **Amend §5.4 with a rule by grammar, not by
spelling**: where a trailing block may stand, a call with a trailing block
may stand, meaning `{ => that call }` (lazy, as P25 shows). Cost: §5.4 ¶3,
D37; the parser's `name == "else"` test goes. (b) Refuse, as written. Cost:
≈ 55 lines (covey 49, tests 3, library 2, conformance 1) rewritten as
`else { if(..) .. }`.

**Q8. Overlapping implementations (Δ17).** (a) **Refuse overlap, as §13.2**:
the library has no blanket implementation that a program's type could
overlap (DEC "Implementations for every type", Limits). Cost: programs that
give a type its own implementation beside a blanket one (blanket heads: ≈ 33
lines in tests, 29 in covey; how many overlap is not counted). (b) Admit
"a concrete implementation overrides a blanket one" as stage 1 does, and
amend §13.2. (c) Leave it unstable.

**Q9. Targets (Δ11, Δ31, §4.4, §17).** (a) **1.0 has one target profile,
x86-64 Linux, `usize` 8 bytes**, said in the spec; §4.4's target width and
§17's descriptor stay normative for when a second target comes, unstable
until then. (b) Build the descriptor before 1.0.

**Q10. Threads in 1.0 (Δ33)?** (a) **No: a separately versioned extension**,
as the library spec §1 says. (b) Specify a memory model now
(`docs/concurrency.md` as the start).

**Q11. Float literal width (§3.2).** (a) **The expected type selects it**:
`let a: f32 = 1.5` accepted, `f64` only where nothing decides, as integer
literals already work. Cost: none (accepts more). (b) Always `f64` unless
suffixed (today).

**Q12. `pub(crate)`, `pub(super)` without packages (§2.2, Δ26, Δ32).** (a)
**Refuse both until packages exist** (with Δ26 a module is already the unit
of privacy). Cost: ≈ 12 lines (tests 3, tools 4, conformance 5). (b)
Define them for modules-as-units and check them.

**Q13. Float → integer `as` that does not fit (G13).** (a) **A run-time
fault, as §14 and the integer `as`**, with saturating conversion as a named
library function. Cost: LangGaps.patch's `select` of bounds becomes a check;
no known program relies on saturation. (b) Amend §14: float → integer `as`
saturates (Rust).

---

## 4. What stays unstable at 1.0

Not frozen: implemented partly or not at all, or differing without a
decision. From `docs/stability.md` (statuses **unstable** and **not
implemented**) and §2–§3 above.

| feature | why | rests on |
|---|---|---|
| Packages, dependencies, normalized names (§2.1) | not in the compiler | Δ32 |
| `pub(crate)`, `pub(super)` | accepted, restriction unchecked | `docs/stability.md` §9; Q12 |
| `#![no_std]`, `#![no_implicit_prelude]` (§2.5) | found by searching the text (a comment counts) | `docs/stability.md` §2 (`Driver.lean` 466, 790) |
| Float literal width from an expected type (§3.2) | open | Q11 |
| `#[repr(transparent)]`, `#[non_exhaustive]` (§4.2, §16.2) | accepted and ignored | Δ8 |
| Target-size `usize`, more than one target (§4.4) | fixed 8 bytes, x86-64 Linux | Δ11; Q9 |
| `const { .. }` | not in the spec | Δ6 |
| `#[intrinsic]`, `#[fallback]` | library-internal | Δ9 |
| Variadic tuples, spreads | not in the spec | Δ10 |
| Declared coercions in programs | not in the spec | Δ3; Q6 |
| Control contracts, `Available`, `RunsIn` as relations (§8.4, §8.5) | not built as specified | Δ25 |
| Variance, drop check (§9.2) | not examined | `docs/stability.md` §8 |
| Direct label jumps without search (§11 ¶3) | labels unwind at run time | Δ21 |
| Mandatory native tail calls for non-self calls (§12.1, §17.4) | LLVM `tail` marker only | Δ22 (fix owed; text frozen) |
| Const generics (§13.1 ¶2) | binary type-level lengths | Δ18 |
| Generic associated types (§13.2) | parse; use unchecked | `docs/stability.md` §5 |
| Blanket implementations, overlap (§13.2) | expanded per type; narrower chosen | Δ17; Q8 |
| Orphan rules (§13.2 ¶2) | one package only | `docs/stability.md` §5 |
| Solver limits as diagnostics (§13.5) | depth exhaustion unreported | G18 |
| Raw pointers (§15.2) | two pointer types, no `*p` | Δ12 |
| `transmute`, `read_out`, `ptr_*`, `mem_*`, `heap_*` | unsafe operations, engines differ (U1, U2, U7) | `docs/unsafe.md`; Δ31 |
| C FFI beyond scalars and addresses (§16.1–§16.3) | `repr(C)` and exports by patch, one convention; no function-pointer types, no registration owner, symbols by `dlsym` | Δ7, Δ30 |
| Shared VM/native ABI (§17.1, §17.3–§17.6) | no descriptor; engines differ under `unsafe` | Δ31 |
| Enums of more than 256 constructors | one-byte tag, untried | `docs/stability.md`, open questions |
| NaN, signed zero, deterministic float formatting (§18 ¶3, L48) | not checked here | `docs/stability.md` §3 |
| Threads | not in the spec | Δ33; Q10 |
| Output as an effect | `say` has no row | Δ28; Q5 |
| Library: `Vec`, `String`, slices, formatting in the prelude; `std::vec`, `iter`, `collections`, `text`, `fmt`, `bytes`, `json`, `host`, `path`, `time`, `random`, `stream`, `generator`, `future`, `task`, `thread`, `c`, `ffi`, `ptr`, `boxed`, `reflect`, `any` | Rust's shapes, not the library spec's; several not in it | `docs/stability.md` §13 |
| Native code generation (`glorious native`) | ABI generation 3 "being built" | `docs/stability.md` §12 |

Unverified by the suite: `conformance/21-required.cases` has no case for
L16, L18, L24, L27, L34, L40, L41, L43, L46 (case names `l01`–`l48`
checked); of those, L18 rests on Δ25, L34 on Δ20, L43 on Δ31 and L46 on
G18, so they are unstable with them; L16, L24, L27, L40, L41 are frozen
text without a required case of their own, which the suite should add
before the freeze is declared.

Stale documents to correct with the freeze (`docs/stability.md`,
"Stale documents"): `docs/bytecode.md` (Generation 1), `docs/abi-3.md`
(`Int`, `glo_*`), `docs/soundness.md` ("Deadlock is a stop", now true after
RuntimeThreads.patch: gaps, "Fixed (RuntimeThreads)"); and
`docs/stability.md` §4 itself, which calls the block rule of G9 stable and
agreeing with §5.4.

---

## 5. Decisions taken (2026-12-04)

The specification (`glorious-language-specification.md`) is not edited:
where a decision amends it, the amendment is this section's, and the
spec's text stands until a new edition is written from it. Q2, Q5 and Q6
were left to the implementers; what was chosen, and why, is said with
them.

| Q | Decision | What follows |
|---|---|---|
| Q1 | Amend: the departures already decided stand (Δ1, Δ2, Δ13, Δ14, Δ15, Δ19, Δ20, Δ26, Δ29) | the conformance cases that test the old text rewritten to the decided behaviour |
| Q2 | As the spec: a block outside a call argument runs where it is, unless the type expected of it is a callable; `{ => .. }` and `fn() { .. }` make callables. Chosen because it is the rule Rust users expect and the spec already states | stage 1's rule changed; the ≈ 56 test lines that bind `let f = { .. }` as a callable rewritten |
| Q3 | Amend §8.2: a callable that mentions a mutable variable holds no loan of it; each call is checked against the loans live at it, and a move out is refused while such a callable can run | KF `capture-borrow-conflict` rewritten |
| Q4 | The compiler knows no library names but specific intrinsics: not `if`, `else`, `eq`, `index` or any other by spelling. What it needs of the library is bound by declaration (intrinsics and marked declarations), as §1.2 binds intrinsics | the by-name lookups in stage 1 removed; comparisons by reference become the library's declared choice |
| Q5 | As the spec: writing output is an effect (`say`/`print` perform a console effect handled by `main`'s host). Chosen because it keeps §1.3 and makes §13.1's constant rule and §20's globals checks of rows instead of run-time detection | the rows of functions that print, in tests, covey and conformance |
| Q6 | Declared coercions for the library only (`String` → `&str`, arrays and `Vec` → slices, `Result` → `Option`), listed as the library's; `coerce` in a program refused and unstable. Chosen because the six are Rust's deref and unsizing and nothing else needs the general form | the ≈ 10 lines that declare their own |
| Q7 | `else if`, no `elif`: where an infix operator's right operand is written as a call with a trailing block, it means `{ => that call }` when the operator's function takes a callable there (as `else` and `or` do), and stays an eager call otherwise (`x + f(a) { b }`); decided by the parameter's type, never by the operator's name | the parser's test of the name `else` goes; `if(a) { x } else if(b) { y } else { z }` |
| Q8 | Admit overlap: a concrete implementation overrides a blanket one, as stage 1 does; §13.2 amended | — |
| Q9 | One target profile for 1.0, x86-64 Linux, `usize` 8 bytes; §4.4's target width and §17's descriptor stay normative and unstable until a second target | — |
| Q10 | Threads are specified for 1.0: the memory model (`docs/concurrency.md` as its start) becomes normative | the concurrency text made a specification, with conformance cases |
| Q11 | A float literal's width is taken from the type expected of it, `f64` where nothing decides | accepts more |
| Q12 | `pub(crate)` and `pub(super)` defined for modules as units, and checked | — |
| Q13 | Float → integer `as` saturates, NaN gives 0 (Rust's); §14 amended | LangGaps' conversion stands |
| Q14 | Control combinators by explicit evidence only (decided 2026-12-05): §8.4 and §8.5 replaced, §8.3 refined, by the two mechanisms stage 1 has: single-call combinators whose callables run in one `E: Environment<'e>`, and chained combinators that give back the unrun callable linearly for a parameterless `RunsIn<E, (X,)>` block to take over. Inferring hidden control contracts from bodies and attaching them to plain `Result` values is ruled out in principle, not only for 1.0. Note Q14 | Δ25 resolved; L15–L18 restated (`21-required`), §8.3–§8.5 cases (`08-callables`); KF `chained-callee-drops-unrun`, `alternatives-need-one-environment`, `l18-unrun-returned-as-fn` |
| Q16 | Thread safety and parallelism (decided 2026-12-05, the approved `docs/parallelism-design.md`): one compiler-derived `unsafe trait ThreadSafe` instead of Rust's `Send` and `Sync`; synchronisation (atomics, `Mutex`, `RwLock`, `Condvar`, `Arc`, channels) is library code over atomic, futex and thread intrinsics; spawned and joined callables are `ThreadSafe`, `Returns` and of row `{}`; OS threads, scoped OS threads (`os::scope`) and a work-stealing pool (`par::join`, `par::scope`); the memory model is C++20's for atomics, with mutexes, spawns and joins ordering as Rust's; a data race needs `unsafe`. Replaces the one-lock cell model of `docs/concurrency.md` §1-§12 (Q10 stands: threads are specified for 1.0). Note Q16 | `docs/concurrency.md` §1-§12 rewritten; `conformance/23-threads.cases` rewritten, a case per rule; KF tagged "phase N of docs/parallelism-design.md" until phases 2-5 land; cooperative scopes kept, as `std::thread::coop` |

**Q14. Control combinators: explicit evidence only** (§8.3–§8.5, Δ25,
D04, D05, D23, L15–L18). §8.4 and §8.5 are replaced by this note, and §8.3
is refined by it; §8.1, §8.2, §8.6 and §8.7 stand. There is no control
contract beyond a function's signature, no `Available<'env, E>`, no
`available_to_unit`, no guarded post-environment and no sealing rule. What a
combinator does with the callables it is given is said by the ordinary
types and bounds of its signature (`Environment`, `RunsIn`, `Use`), its body
is checked against them, and its callers rely on the signature alone.

*Terms.* An *environment* of a function `f` is a type parameter `E` with
`E: Environment<'e>`; its quantity is its `E: Use<[l, h]>`, `[0, 1]` where
none is written. A *callable of `E`* is a parameter `x: F` of `f` with
`F: RunsIn<A, Args, ..>`: *given* `E` when `A` is `E`, *lent* it when `A` is
`&E` or `&mut E`. `E`'s *group* is the callables given `E`. A callable of
the group *uses* `E` where it is called, and where it is handed on
(returned, stored, given to a call), except as the argument of a call of
another callable of the group, where it runs in that one's place (rule 8).

*Single-call combinators* (`select`, `map_or_else`, `with_lock`, `retry`):
the callables run in environments the function is given, and the return
type does not change.

1. *At most once.* Where `E`'s quantity has upper bound 1, no path through
   `f`'s body uses `E` twice: of its group at most one callable is called,
   once, or handed on (cases `runsin-alternatives-both-called`,
   `l16-environment-used-up`, `chained-callee-runs-and-returns`).
2. *Has to run.* Where `E`'s lower bound is 1 or more (`E: Use<[1, 1]>`),
   every path uses `E` (`runsin-must-be-used`).
3. *Sequencing.* `F: RunsIn<E, .., After = E2>`, `E2` another environment of
   `f`: on no path is a callable of `E2` called before a call of `F`
   (`runsin-after-called-first`). `E2`'s group is held to rules 1 and 2.
4. *Borrow, then consume.* A callable lent `E` may be called any number of
   times, and on no path after a callable given `E` has used it (a `retry`:
   attempts lent `&mut E`, the last resort given `E`;
   `runsin-lent-then-given`, `runsin-lent-after-given`).
5. *What callers rely on.* The quantity of a callable `x: F` of `E` is `F`'s
   own `Use` bound where one is written, checked against `f`'s body as any
   type parameter's is; otherwise `[0, *]` when it is lent, `[1, 1]` when it
   is the only callable given `E` and `E` has to be used (a `with_lock`,
   `runsin-must-lone-callable`), and `[0, 1]` otherwise.
6. *The caller's ledger* (§8.3). The blocks written at one call for the
   callables of one group are alternatives over one environment: they are
   checked against one ledger of the caller, and a place several of them
   mention or move is counted once (`runsin-alternatives-share-move`). Each
   block is held to its callable's quantity (rule 5): one that holds an
   exact-linear value, given for a callable that may go unused, is refused
   (`runsin-may-be-unused-linear`, `runsin-independent-linear`,
   `l15-independent-alternatives`); to share such a value, the selector says
   it runs the first or hands it on (`A: Use<[1, 1]>`, `B: RunsIn<E, (A,)>`,
   `b(a)`; rule 8; `runsin-hand-over-linear`, `l15-selector-hands-over`).
   Where `E` has to be used, each block of its group holds every value that
   has to be used any of them holds (`runsin-must-every-block-holds`).
   Blocks given for callables of different environments, or for plain `Fn`
   bounds, are not alternatives: each captures for itself (§8.2), whatever
   the callee's body does (`runsin-after-both-consume`,
   `l16-sequence-reuses-consumed`, `alternatives-need-one-environment`).

*Chained combinators* (`if`, `else`, `or`): the choice is left to a later
call, and what passes between the calls is a value of a written type.

7. *The unrun callable is returned linearly.* `fn if<'e, E, A, X, B, F>
   (condition: Result<A, X>, body: F) -> Result<B, F> where E:
   Environment<'e>, F: RunsIn<E, (A,), Output = B>, F: Use<[1, 1]>` gives
   back on failure the body it did not run. `F`'s `Use` bound is the
   evidence, by parametricity: with `F: Use<[1, 1]>` the callee uses `body`
   exactly once on every path, so it either ran it or gave it back, never
   both (`chained-callee-runs-and-returns`) and never neither
   (`chained-callee-drops-unrun`); with `F: Use<[0, 1]>` it may let it go,
   and its callers cannot give it a block that holds an exact-linear value
   (`chained-may-drop-linear`, `chained-may-drop-affine`). This replaces
   `Available<'env, E>`: the evidence that the environment is unspent is the
   unrun callable itself.
8. *Taking over.* A block written without parameters, given at a call for a
   callable `G: RunsIn<E, (X,)>` where `X` is a type parameter of the
   callee, is given the `X` value. Where `X` is, at that call, the type of
   exactly one block of the program given for a `RunsIn` callable (a block
   that is the value given, so not run), the block runs in that one's place:
   the captures it mentions by name are taken over, held once, and the
   rest of the unrun block's captures are let go, which an exact-linear
   value cannot be (`chained-fallback-lets-go`). Where `X` is no such
   block, or may be more than one, the block takes nothing over and lets
   go of what it is given (`chained-takeover-needs-runsin`). A block that
   names its parameter is given the unrun callable as a value
   (`chained-fallback-runs-unrun`). So `if(c) { redeem(t) } else {
   refund(t) }` holds `t` once (`l15-inline-alternatives`,
   `chained-user-if-else`, `chained-or-chain`).
9. *No seal.* A `Result<B, F>` holding an unrun `F` that holds an
   exact-linear value is itself one. Dropping it, turning it into a type
   that drops `F` (`option`), or returning `F` as a written `fn(..)` type,
   which may go unused, is refused by ordinary `Use` checking; kept in a
   variable, its type unchanged, it is finished later like any value
   (`l18-unrun-dropped`, `l18-unrun-to-option`,
   `l18-unrun-returned-as-fn`, `l18-unrun-stored-then-finished`).
10. *No rollback.* A callable that ran has run: an `Err` it returned comes
    after its effects on what it captured, and `Err(F)` is given only for a
    callable that did not run (`l17-err-post-state`,
    `l17-chained-err-post-state`).

§8.3's "structurally proven mutual exclusion" is rule 1 over one group, or
rules 7 and 8 over an unrun callable handed on; no name, `choose` or `if`,
has more. Two closures stored independently capture each for itself (§8.2).

*Why inferred contracts are ruled out in principle.* §8.4's contracts would
be derived from a function's body and attach to a plain `Result<B, E>` a
hidden typestate keyed on its constructor (`Ok`: the callable ran; `Err`:
its environment is unspent). The type would not say what the value is: two
values of one `Result` type would differ in what may be done with them,
and a caller would rely on a body it does not see, against "a function's
body is checked against its signature, and every use of it against the
signature alone" (DEC "Every function's signature is written"). And every
nominal type that could carry such a value (aggregates, returns, opaque
calls, serialized interfaces) would need sealing and escape rules of its
own (§8.5 ¶4), which ordinary `Use` checking gives once the unrun callable
is a value of a written type. Rules 1–10 are parametric: a caller relies on
the callee's signature only.

*After 1.0.* Payload-preserving chained combinators over exact-linear
captures, `map_ok(r, { redeem(t) }) else { err => refund(t); handle(err) }`,
are refused in 1.0: `map_ok` lets its unrun body go on `Err`
(`chained-payload-preserving-linear`). If real code needs them, the
extension stays explicit and parametric: a carrier `Unrun<E, F>` of the
failure `E` and the unrun `F`, a `coerce` that strips `F` to give
`Result<B, E>` where `F: Use<[0, 1]>`, and a fallback that unpacks `E` in
place while taking over `F`'s captures (rule 8). No checker work for 1.0.

*Stage 1.* Rules 1–4 and 6's "every block holds" are checked in
`Glorious/Check/Uses.lean:runLowerChecks` (`envGroups`, `envAfter`,
`envLent`, `envHeld`), from what `Glorious/Check/Group.lean:checkGroupFn`
records of the signature; rule 5 is `Glorious/Check/Bounds.lean:settleScheme`;
rule 8 is `Glorious/Check/Expr.lean:inferCallFn` (`envBlocks`, `inPlace`)
and `checkArg` (`unrun`, `unrunGiven`), `Glorious/Check/Program.lean:finish`
(exactly one block) and the end of `runLowerChecks` (what is let go); rule
7 is the prelude's `if`, `else`, `or` (`library/prelude/core.glorious`).
Three departures, each a known failure: `settleScheme` does not check a
written `Use` of a `RunsIn` callable against the body
(`chained-callee-drops-unrun`; lent, `F: RunsIn<&E, ..>, F: Use<[1, 1]>`
run and given back is accepted too), though its callers are still refused
a block holding an exact-linear value; a selector's exclusion is also
taken from its body, so blocks for plain `Fn` bounds may share a moved
value (`alternatives-need-one-environment`, accepts more); and a callable
holding an exact-linear value returned as a written `fn(..)` type is
accepted and its caller may let it go (`l18-unrun-returned-as-fn`; with a
closure too, `fn make() -> fn() -> i64`).

**Q16. Thread safety and parallelism** (Q10, Δ33; decided 2026-12-05 from
`docs/parallelism-design.md`, which is the plan; where it and this note
differ, this note holds). It replaces the cell model of
`docs/concurrency.md` §1-§12 (one global lock, `Use<[0, *]>` handles,
`Shared`, `AtomicInt`, `lock(m, f)`, threads of the system that perform
`Console`); `docs/concurrency.md` is rewritten to it and states the rules in
full, with conformance cases in `conformance/23-threads.cases`. Rust/Rayon-level
parallelism is the aim, built on the language's own model (`UnsafeCell`
and freezing, `Use` classes, `Returns`, labels, effect rows) rather than on
Rust's `Send` + `Sync` split.

*1. `ThreadSafe`.* `unsafe trait ThreadSafe {}` is in the prelude. The
compiler derives it structurally, as it derives `Use`: derivation is
compiler-sealed, and a program can only add `unsafe impl ThreadSafe for ..`
lines, which are unsafe code (§15) and answer for it.

| type | `ThreadSafe` when |
|---|---|
| scalars, `()`, `!`, `str` | always |
| struct, enum, tuple, array | every field of every constructor is |
| `&'a T`, `&'a mut T` | `T: ThreadSafe` |
| `Box<T>`, `Vec<T>`, `String` | `T: ThreadSafe` (the library's `unsafe impl`: they hold raw pointers) |
| `*const T`, `*mut T`, `UnsafeCell<T>` | never (built-in negatives) |
| resumptions, labels | never (built-in negatives) |
| a closure | every capture is, under the capture rule below |
| a function item (no captures) | always |
| a type parameter `T` | only through a written `T: ThreadSafe` bound |

The only built-in negatives are raw pointers, `UnsafeCell`, resumptions and
labels: a type that holds one is not `ThreadSafe` unless the library or the
program says `unsafe impl` (so `Cell`, `RefCell`, `Rc` and the lock guards
are not). The library opts back in for `Mutex<T>`, `RwLock<T>`, `Arc<T>`,
`Sender<T>` and `Receiver<T>` where `T: ThreadSafe`, and for `Condvar` and the
atomics. `ThreadSafe` is Rust's `Send` and `Sync` together: a value of a
`ThreadSafe` type may be moved to another thread, and a `&` to it shared
with one.

*Captures* (stage 1's checker and stage 2's `front::types` alike). A capture
by value is `ThreadSafe` if its type is; a borrow capture (`&x`, `&mut x`)
if `x`'s type is. **A callable that mentions a mutable place it does not
own is not `ThreadSafe`**, whatever the place's type: a `let mut`
variable, or a place reached through a `&mut` reference the callable
captures without owning it. Under Q3 such a callable holds no unique loan
of the place, and each call reaches it live: two such callables over one
place are accepted when called in turn, and from two threads they would
race. Moving the variable or the reference in (`move (x) { .. }`) makes the
capture a value capture, which the ordinary rules let only one callable
hold. `ThreadSafe` says nothing of rows: rows are
restricted where tasks are spawned or joined (4).

*Freezing.* `noalias` and `readonly` are unchanged: `&T` is `noalias
readonly` exactly when `T` holds no `UnsafeCell` (`freezeTy`); `Mutex`,
`RwLock`, `Condvar`, the atomics and `Arc`'s count hold one, so a reference
to them never is. Many threads holding `&T` of a frozen type only read it;
disjoint `&mut` (`split_at_mut`, `par_chunks_mut`) is exactly `noalias`.
Atomic operations are atomic instructions, never plain loads and stores.

*2. Intrinsics.* Synchronisation is library code, written in Glorious over
unsafe intrinsics (`docs/parallelism-design.md` §2): `atomic_load`,
`atomic_store`, `atomic_rmw`, `atomic_cmpxchg`, `atomic_fence`,
`futex_wait`, `futex_wake`, `os_thread_spawn`, `os_thread_join`,
`available_parallelism`, `thread_id`, `yield_now`, and the pool's
`par_join`, `par_scope_spawn`, `par_scope_wait`. Each primitive owns its
memory; there is no global table of cells and no global lock.

*3. The library's required API.* A conforming library provides at least
these, with these signatures (`std::thread`, its modules `os`, `par` and
`coop`, and `std::slice`); their implementations are the library's.

```glorious
// std::thread
enum Ordering { Relaxed, Acquire, Release, AcqRel, SeqCst }

struct AtomicI64 { v: UnsafeCell<i64> }      // also AtomicBool, AtomicU32, AtomicU64, AtomicUsize, AtomicPtr<T>
unsafe impl ThreadSafe for AtomicI64 {}
impl AtomicI64 {
    pub fn new(v: i64) -> AtomicI64;
    pub fn load(a: &AtomicI64, o: Ordering) -> i64;
    pub fn store(a: &AtomicI64, v: i64, o: Ordering);
    pub fn swap(a: &AtomicI64, v: i64, o: Ordering) -> i64;
    pub fn fetch_add(a: &AtomicI64, v: i64, o: Ordering) -> i64;   // fetch_sub, fetch_and, fetch_or, fetch_xor, fetch_max, fetch_min
    pub fn compare_exchange(a: &AtomicI64, cur: i64, new: i64, ok: Ordering, fail: Ordering) -> Result<i64, i64>;
    pub fn get_mut<'a>(a: &'a mut AtomicI64) -> &'a mut i64;
    pub fn into_inner(a: AtomicI64) -> i64;
}

struct Mutex<T> { state: AtomicU32, value: UnsafeCell<T> }
unsafe impl<T> ThreadSafe for Mutex<T> where T: ThreadSafe {}
impl<T> Mutex<T> {
    pub fn new(v: T) -> Mutex<T>;
    pub fn lock<'a>(m: &'a Mutex<T>) -> MutexGuard<'a, T>;
    pub fn try_lock<'a>(m: &'a Mutex<T>) -> Option<MutexGuard<'a, T>>;
    pub fn get_mut<'a>(m: &'a mut Mutex<T>) -> &'a mut T;
    pub fn into_inner(m: Mutex<T>) -> T;
}
struct MutexGuard<'a, T> { m: &'a Mutex<T>, here: *const () }   // not ThreadSafe: a raw pointer
// MutexGuard: Deref, DerefMut (Target = T); Drop unlocks.
pub fn with_lock<T, R, F, e: EffectRow>(m: &Mutex<T>, f: F) -> R / {| e}
    where F: for<'b> Fn<(&'b mut T,), Output = R, Effects = {| e}>, F: Use<[1, 1]>;

// RwLock<T>: new, read<'a>(&'a RwLock<T>) -> RwLockReadGuard<'a, T>,
// write<'a>(&'a RwLock<T>) -> RwLockWriteGuard<'a, T>, try_read, try_write,
// get_mut, into_inner. Guards not ThreadSafe; Deref (and DerefMut for the
// write guard); Drop unlocks. unsafe impl<T> ThreadSafe for RwLock<T> where T: ThreadSafe.

struct Condvar { seq: AtomicU32 }
impl Condvar {
    pub fn new() -> Condvar;
    pub fn wait<'a, T>(c: &Condvar, g: MutexGuard<'a, T>) -> MutexGuard<'a, T>;
    pub fn wait_while<'a, T, P>(c: &Condvar, g: MutexGuard<'a, T>, p: P) -> MutexGuard<'a, T>
        where P: for<'b> Fn<(&'b mut T,), Output = Bool>;
    pub fn notify_one(c: &Condvar);
    pub fn notify_all(c: &Condvar);
}

// Arc<T> is Use<[0, 1]>: `clone` (explicit) adds a reference, Drop takes one
// away and destroys the value with the last. T: Use<[0, 1]>.
struct Arc<T> { inner: *mut ArcInner<T> }
unsafe impl<T> ThreadSafe for Arc<T> where T: ThreadSafe {}
impl<T> Arc<T> where T: Use<[0, 1]> {
    pub fn new(v: T) -> Arc<T>;
    pub fn strong_count(a: &Arc<T>) -> usize;
    pub fn try_unwrap(a: Arc<T>) -> Result<T, Arc<T>>;
    pub fn get_mut<'a>(a: &'a mut Arc<T>) -> Option<&'a mut T>;
}
// Arc: Clone, Deref (Target = T), Drop.

// A queue under a Mutex and a Condvar. Sender: Clone; both Use<[0, 1]>.
pub fn channel<T>() -> (Sender<T>, Receiver<T>) where T: ThreadSafe, T: Use<[0, 1]>;
pub fn send<T>(s: &Sender<T>, v: T) -> Result<(), T>;   // Err(v): the Receiver is gone
pub fn recv<T>(r: &Receiver<T>) -> Option<T>;           // waits; None: every Sender is gone and the queue is empty
pub fn try_recv<T>(r: &Receiver<T>) -> Option<T>;

// Threads of the system. The outward row of every spawned or joined callable
// is {}: a body that needs host I/O handles it inside (`std::host::console(..)`,
// `run_host(..)`).
pub fn spawn_os<T, F>(f: F) -> JoinHandle<T>
    where F: Fn<(), Output = T, Effects = {}>, F: ThreadSafe, F: Use<[1, 1]>, F: Returns, F: 'static, T: ThreadSafe;
struct JoinHandle<T> { .. }                      // Use<[1, 1]>: joined or detached
pub fn join<T>(h: JoinHandle<T>) -> T;
pub fn detach<T>(h: JoinHandle<T>) where T: Use<[0, 1]>;
pub fn available_parallelism() -> usize;
pub fn yield_now();

mod os {
    pub fn scope<'env, R, F>(f: F) -> R
        where F: for<'scope> Fn<(&'scope Scope<'scope, 'env>,), Output = R, Effects = {}>, F: Use<[1, 1]>, F: Returns;
    // Scope::spawn<T, G>(s: &'scope Scope<'scope, 'env>, g: G) -> ScopedJoinHandle<'scope, T>
    //   where G: Fn<(), Output = T, Effects = {}>, G: ThreadSafe, G: Use<[1, 1]>, G: Returns, G: 'scope, T: ThreadSafe;
    // join<'scope, T>(h: ScopedJoinHandle<'scope, T>) -> T; a handle not joined is joined when
    // `scope` ends, its result dropped (so it may go unjoined only where T: Use<[0, 1]>).
}

mod par {
    pub fn join<A, B, RA, RB>(a: A, b: B) -> (RA, RB)
        where A: Fn<(), Output = RA, Effects = {}>, A: ThreadSafe, A: Use<[1, 1]>, A: Returns,
              B: Fn<(), Output = RB, Effects = {}>, B: ThreadSafe, B: Use<[1, 1]>, B: Returns,
              RA: ThreadSafe, RB: ThreadSafe;
    pub fn scope<'env, R, F>(f: F) -> R
        where F: for<'s> Fn<(&'s Scope<'s, 'env>,), Output = R, Effects = {}>, F: Use<[1, 1]>, F: Returns;
    // Scope::spawn<G>(s: &'s Scope<'s, 'env>, g: G)
    //   where G: Fn<(), Output = (), Effects = {}>, G: ThreadSafe, G: Use<[1, 1]>, G: Returns, G: 's;
    // par_iter, par_iter_mut, par_chunks_mut over slices: map, for_each, reduce, sum,
    // collect_vec; built on `join` by splitting.
}

mod coop {   // cooperative scopes: one OS thread, deterministic (docs/concurrency.md §3)
    pub effect Threads { block_until(fn() -> Bool) }
    pub fn scope<R, F>(f: F) -> R
        where F: for<'a> Fn<(&'a Scope,), Output = R, Effects = {Threads, Console}>, F: Use<[1, 1]>;
    // Scope::spawn<'s, T, F>(s: &'s Scope, f: F) -> Handle<'s, T>
    //   where F: Fn<(), Output = T, Effects = {Threads, Console}>, F: 'static, F: Use<[1, 1]>;
    // Scope::spawn_joined<T>(s: &Scope, f: fn() -> T / {Threads, Console}) -> T / {Threads};
    // join(h) -> T / {Threads}; yield_now() / {Threads}; wait_until(fn() -> Bool) / {Threads};
    // recv<T>(r: &Receiver<T>) -> Option<T> / {Threads}: waits by `block_until`;
    // unsafe spawn_unchecked: as spawn, but f may borrow; the caller joins it before the borrows end.
}

// std::slice
pub fn split_at_mut<'a, T>(s: &'a mut [T], mid: usize) -> (&'a mut [T], &'a mut [T]);
```

`Mutex`, `RwLock`, `Condvar` and the atomics are never duplicable (a copy
would be a second lock over a second value): their class is at most
`Use<[0, 1]>`, and `T`'s where `T` is exact-linear. `par::join` and
`par::scope` are library functions over the `par_*` intrinsics; an
implementation may run their tasks at once or one after another in any
order (the VM runs `a`, then `b`, deterministically, for differential
testing; native code uses the pool). A `Par` effect, a user's handler as
scheduler, is not in 1.0: it would let a handler answer across threads.

*4. Soundness.* These rules hold for every program, and each is checked
by the types of the API above, not by a special case of the checker.

| case | rule |
|---|---|
| effects in a task | the outward row of every spawned or joined callable is `{}`: a task handles inside what it performs (row subtraction); host I/O goes through `std::host::console(..)` or `run_host(..)` in the body. A perform never reaches a handler on another thread |
| resumptions | not `ThreadSafe`: a suspended computation never moves threads; each thread has its own current fiber |
| labels | spawned and joined callables are `Returns`: no label exit crosses threads |
| faults | a fault in any thread stops the whole process (Rust's `panic=abort`): no lock poisoning, no unwinding across the pool |
| drop order | `os::scope` and `par::scope` join every task before they return, before the `'env` borrows end; `JoinHandle` is `Use<[1, 1]>`: joined or `detach`ed |
| forgetting (the scoped-task trilemma) | nothing forgets a `Use<[1, 1]>` value; `Arc<T>` and channels require `T: Use<[0, 1]>`, so a reference cycle or a queue left unread can lose only what may be dropped: linear handles stay unleakable, which is what lets scopes borrow |
| guards across effects | `MutexGuard` is not `ThreadSafe` (it cannot move threads); holding one across a cooperative `yield_now` or `block_until` can still deadlock a cooperative scope (a lint later) |
| `Condvar` | `wait` takes the guard by value and gives it back; wakeups may be spurious; `wait_while` loops |
| sanitizers | atomics are LLVM atomics; futex waits, the pool's hand-offs and fiber switches are annotated for ThreadSanitizer |
| deadlocks | not detected by default (as Rust's): a deadlocked program may hang; `GLORIOUS_DEADLOCK=1` keeps a wait-for graph and stops with a message. A cooperative scope none of whose threads can go on is a stop (its handler sees it) |
| output from many threads | each line is written whole; the order of lines of different threads is unspecified |
| cooperative scopes (`coop::Threads`) | kept: one OS thread, deterministic; `spawn_joined` borrows, sound against forgetting by the two rules above |

*5. The memory model.* For a program that performs atomic operations,
locks, spawns and joins:

1. *Atomics* have the semantics of C++20's atomic operations
   ([intro.races], [atomics.order]) with LLVM's orderings: `Relaxed` is
   `monotonic`, `Acquire`, `Release`, `AcqRel` and `SeqCst` are theirs;
   there is no `consume`. Modification order, release sequences,
   synchronises-with, the single total order of `SeqCst` operations and
   fences, and the coherence rules are C++20's. A load or the failure
   ordering of a `compare_exchange` given `Release` or `AcqRel`, or a store
   given `Acquire` or `AcqRel`, is a fault (Rust's panic).
2. *Happens-before* is the smallest transitive relation containing:
   program order (each thread's evaluation order, spec §5); C++20's
   synchronises-with between atomic operations; and these edges, which the
   library's implementation gives with release/acquire atomics:
   - each unlock of a `Mutex` happens-before the next lock of it (the locks
     and unlocks of one mutex are totally ordered); an `RwLock`'s write
     unlock happens-before every later read or write lock, and a read
     unlock before the next write lock; a `Condvar::wait` releases and
     reacquires its mutex as an unlock and a lock;
   - the spawn of a task (`spawn_os`, `os::Scope::spawn`, `par::join`'s
     call, `par::Scope::spawn`) happens-before the first action of its body;
   - the end of a task's body happens-before the return of what waits for
     it: `join`, a scoped `join`, the end of `os::scope` or `par::scope`;
   - `par::join`'s tasks both happen-before its return;
   - a `send` happens-before the `recv` or `try_recv` that receives its
     value;
   - every `Arc` drop that does not destroy the value happens-before the
     destruction by the last one.
3. *Data races.* Two accesses to one memory location from two threads
   conflict when at least one writes and at least one is not atomic; a
   data race is two conflicting accesses neither of which happens-before
   the other. A program with a data race has no meaning (undefined
   behaviour), on every engine. Without a data race, a non-atomic read sees
   the one write to its location that happens-before it with no other
   write between (C++20's visible side effect); a value moved into a task,
   out of one, or through a lock or a channel is seen whole, with all it
   owns.
4. *Data races only through `unsafe`.* A program whose code outside the
   library is safe has no data race: what two threads both reach is a
   `&T` of a frozen type (only read), disjoint `&mut`, or memory behind
   `UnsafeCell` that the library synchronises; every other way in is a raw
   pointer, `UnsafeCell`'s pointer, an `unsafe impl ThreadSafe`,
   `spawn_unchecked`, an intrinsic or C, which only `unsafe` code reaches
   (spec §15). Unsafe code that races is the program's fault, not the
   implementation's.
5. Values out of thin air are not produced (C++20's recommendation, which
   LLVM gives); futex waits and wakes order nothing beyond the atomics
   around them; C's own synchronisation orders what C's memory model says.

*Stage 1.* Of this note stage 1 has only the cooperative scopes, at
`std::thread` rather than `std::thread::coop`; the rest lands in phases 2-5
of `docs/parallelism-design.md` (intrinsics and runtime; the `ThreadSafe`
checker; the standard library, with `Shared`, `AtomicInt` and `lock(m, f)`
removed and their callers migrated; benchmarks). Until then
`library/std/thread.glorious` is the cell model, and the cases of
`conformance/23-threads.cases` that need what is not built are known
failures tagged with their phase (`conformance/README.md`).
