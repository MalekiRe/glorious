# Conformance suite

Cases of what a conforming implementation of Glorious must accept and print,
and must refuse, one file per chapter of the language specification
(`glorious-language-specification.md`, consolidated draft 1.0). They are
written from the specification, from the standard library specification
where a case needs a library name, and from `docs/stability.md` for what is
implemented and how it differs, not from the compiler's internals or its own
tests (`tests/*.cases`). A case that stage 1 fails because it differs from the
specification is written to the specification and listed below as a known
failure.

## Running

```sh
conformance/run.sh                         # every case, stage 1's `glorious run`
conformance/run.sh -c "glorious check"     # another command: `COMMAND main.glorious`
conformance/run.sh 10-effects.cases        # one chapter
conformance/run.sh handler-deep tail-post-work   # cases by name
conformance/run.sh -v                      # with each failure's expected and actual output
```

Options: `-c COMMAND` runs a program as `COMMAND main.glorious` in the case's
own directory (default: `.lake/build/bin/glorious run` of this checkout);
`-P JOBS` cases at once (default 4); `-t SECONDS` per case (default 120); `-v`
the output of every failure. Every case gets an empty directory, cache
(`XDG_CACHE_HOME`) and `TMPDIR` of its own, removed when it ends: nothing one
case leaves behind reaches another. Set `TMPDIR` to say where the work
directory goes.

The report counts, by chapter, the cases that passed, failed, and failed as a
known failure (a case listed below); it names each failure and why, and any
listed case that now passes. The exit status is 0 when every failure is a
listed one.

## Case format

```
#### case NAME §SECTION [SECONDS]
#### Any number of comment lines: what the case checks.
program (main.glorious)
#### file child/child.glorious
another file of the program, beside main.glorious (optional, repeatable)
#### expect
the exact standard output
```

`NAME` is unique in the suite (lower case, digits, `-`); `§SECTION` is the
section of the specification the case tests (`§21` for the required cases
L01-L48, `§22` for the decision register); `SECONDS` overrides `-t`. Lines of
`main.glorious` count from the line after the comments. The outcome is one
of:

- `#### expect` then the output: the program is accepted, runs to the end
  (exit status 0), and writes exactly that on standard output.
- `#### refuse LINE`: the program is refused before it runs: a nonzero exit
  status, nothing on standard output, and the first source position in the
  diagnostic (`LINE:COLUMN`, or `LINE:`, in standard error or output) is on
  that line. The wording of a diagnostic is not checked (spec §1.1), nor the
  column. `#### refuse` without a line checks only the refusal: used where the
  specification does not tie the error to one line (a whole declaration, a
  value used twice, a program-wide check). Where a refused program could
  instead run and stop, it says something first, so that a stop is not taken
  for a refusal.
- `#### fault` then output: the program is accepted, starts, and stops with a
  nonzero exit status (abort, overflow, a failed `as`, division by zero, an
  index out of bounds; spec §14, §18); its standard output begins with the
  given lines (what the fault itself says may follow).

## What the cases assume

Observable output needs a little of the library: `say(x)` writes `x`
(`Display`) and a newline; `abort("..")`; `Option`, `Result`, `Bool`, `true`,
`false`, `Some`, `None`; the control functions `if`, `else`, `and`, `or`,
`not`, `match`, `loop`, `break`, `continue`, `while`, `return`, `break_at`,
`loop_at`, `continue_at`; arithmetic and comparison operators of the integer
and float types; `bit_and`, `bit_or`, `shl`; `String::from`, `String::len`,
`String::as_str`, `len` of a string literal, `eq`; `size_of`, `align_of`;
`std::ffi` (`c_int`, `c_bool`, `c_bool_from_bool`, `bool_from_c_bool`);
`ptr_from_ref`; and from the C library `abs`, `labs`, `llabs`, `cos`, `sqrt`,
`fmax`, `malloc`, `free`. Their names are stage 1's where the library
specification does not settle one (`String::from`, `say`). In stage 1 `say` is
no effect (stability Δ28); an implementation in which writing output is an
effect provides `say` to the suite unrestricted. The language spec gives no
method syntax (§13.2), so no case uses a dot call except the one that checks
it is refused.

## Chapters

| file | chapter |
|---|---|
| `01-authority.cases` | 1. Authority, scope, design principles |
| `02-modules.cases` | 2. Compilation units, modules, imports, preludes |
| `03-lexical.cases` | 3. Lexical structure and literals |
| `04-types.cases` | 4. Types, data, aliases, representation |
| `05-functions.cases` | 5. Functions, application, binding |
| `06-patterns.cases` | 6. Pattern callables and structural matching |
| `07-ownership.cases` | 7. Ownership and destruction |
| `08-callables.cases` | 8. Callable evidence, captures, control composition |
| `09-borrowing.cases` | 9. Lifetimes, borrowing, refinements |
| `10-effects.cases` | 10. Effects, handlers, resumptions |
| `11-labels.cases` | 11. Labels and direct nonlocal control |
| `12-tail.cases` | 12. Explicit proper tail invocation |
| `13-traits.cases` | 13. Traits, generics, inference |
| `14-operators.cases` | 14. Operators, fixity, conversion |
| `15-unsafe.cases` | 15. Unsafe code and memory |
| `16-ffi.cases` | 16. C foreign-function interface |
| `17-abi.cases` | 17. Shared VM/native ABI (layout and what one engine shows) |
| `18-failure.cases` | 18. Failure, determinism, resource limits |
| `19-core.cases` | 19. Core boundary and compilation invariants |
| `20-grammar.cases` | 20. Compact grammar and declaration inventory |
| `21-required.cases` | 21. Required conformance cases L01-L48 |
| `22-decisions.cases` | 22. Decision register |

Chapter 23 (the source register) states no requirement. §17's cross-engine
requirements (one backing allocation seen by VM and native code, descriptors)
need two engines in one process; run the suite with `-c "glorious check"` to
compare stage 1's two machines on every case, and natively through a command
that builds and runs (`glorious native`).

## Known failures

Each row is a case stage 1 fails. "Δn" is difference n of
`docs/stability.md` ("Differences from the specification"). "gap" is a
difference stability.md does not list, written up in the shared gaps file
for the compiler; the case still states what the specification requires.

| case | section | difference |
|---|---|---|
| `vis-descendant-reads-private` | §2.2 | Δ26 |
| `vis-descendant-reads-crate-private` | §2.2 | Δ26 |
| `use-crate-path-from-child` | §2.3 | Δ26 |
| `use-reexport-cycle-benign` | §2.3 | Δ26 |
| `inherent-generic-owner-args` | §2.3 | gap: `Type<Args>::member` in an expression |
| `prelude-type-name-shadowed` | §2.5 | gap: a program type named `Z` (or `B0`, `B1`) breaks the prelude |
| `utf8-invalid-encoding` | §3.1 | gap: invalid UTF-8 refused without a position |
| `string-literal-is-str` | §3.3 | Δ1 |
| `int-u64-max-literal` | §4.1 | gap: integer literals past 64 bits |
| `int-128-literals` | §4.1 | gap: integer literals past 64 bits |
| `constant-pattern-struct-const` | §4.3 | gap: a struct `const` in a pattern |
| `assign-uninitialized-no-drop` | §5.3 | gap: assigning a moved-out local of a type with `Drop` |
| `move-into-unused-binding-then-use` | §5.3 | gap: use after a move into an unused binding accepted |
| `index-assign-excluded` | §5.3 | Δ13 |
| `closure-compact-result-position` | §5.4 | gap: a compact callable's shape from an expected result type |
| `block-let-evaluated` | §5.4 | gap: a block outside an argument is a callable, not evaluated |
| `block-let-typed-evaluated` | §5.4 | gap: a block outside an argument is a callable, not evaluated |
| `block-statement-evaluated` | §5.4 | gap: a block outside an argument is a callable, not evaluated |
| `else-if-unbraced-refused` | §5.4 | Δ4 |
| `unreachable-wildcard-after-binder` | §6.2 | gap: `_` after a binder clause not reported unreachable |
| `match-custom-drop-no-deconstruct` | §6.3 | Δ24 |
| `clauses-each-must-consume-constant` | §6.4 | gap: a clause a constant subject cannot select is not checked |
| `class-affine-restriction` | §7.1 | gap: `impl Use<[0, 1]>` on a structurally duplicable type not enforced |
| `bound-zero-zero-not-public` | §7.1 | gap: `Use` bounds other than the three classes accepted |
| `bound-other-interval-not-public` | §7.1 | gap: `Use` bounds other than the three classes accepted |
| `partial-move-restore` | §7.5 | gap: moving a field out of an owner that is later restored and used whole |
| `unsafe-fn-bound` | §8.1 | Δ29 |
| `capture-borrow-conflict` | §8.2 | gap: a place read while a closure holding a unique capture of it is live |
| `is-observational` | §9.3 | gap: `is` moves a nonduplicable subject (Δ15: `is` built without the spec's binding carriers) |
| `effect-resumptive-default-exact` | §10.1 | Δ19 |
| `resume-exact-two` | §10.6 | Δ20 |
| `resume-exact-two-tail-resume` | §10.6 | Δ20 |
| `loop-break-lexical-loop` | §11 | Δ23 |
| `continue-at-label` | §11 | Δ23 |
| `tail-arguments-before-cleanup` | §12.2 | gap: frame cleanup runs before a `tail` call's arguments are evaluated |
| `tail-handler-transformation` | §12.3 | gap: `tail` that bypasses a completion transformation accepted |
| `tail-handler-delimiter` | §12.3 | gap: `tail` under a live handler of its own accepted |
| `generic-lifetime-not-type` | §13.1 | gap: a lifetime accepted as a parameter's type |
| `const-generic-length` | §13.1 | Δ18 |
| `const-no-io` | §13.1 | Δ5 |
| `trait-overlap-no-specialization` | §13.2 | Δ17 |
| `trait-no-method-syntax` | §13.2 | Δ14 |
| `solver-recursive-obligation` | §13.5 | gap: a recursive trait obligation runs until stopped |
| `op-conflicting-fixities` | §14 | gap: conflicting fixity declarations accepted |
| `op-no-hidden-clone` | §14 | Δ16 |
| `as-float-integer` | §14 | gap: `as` between floats and integers reinterprets bits |
| `unsafe-fn-body-needs-scope` | §15.1 | Δ27 |
| `raw-pointer-deref` | §15.2 | Δ12 |
| `export-function` | §16.1 | Δ30 |
| `c-types-repr-c-struct` | §16.2 | Δ7 |
| `is-through-renamed-if` | §19 | Δ16 |
| `global-let-uses-global` | §20 | gap: an operator in a top-level `let` initializer |
| `global-let-duplicable` | §20 | gap: a top-level `let` of a nonduplicable type accepted |
| `global-let-no-effects` | §20 | Δ28 |
| `global-recursive-init` | §20 | gap: recursive global initialization crashes the compiler |
| `l23-field-move-from-drop` | §21 | Δ24 |
| `l32-tail-resume-exact-two` | §21 | Δ20 |
| `l44-usize-target` | §21 | gap: `<*const T>` in type arguments lexed as the operator `<*` |

## Results against stage 1

`conformance/run.sh` with the default command (stage 1 `glorious run`,
binary of 4 December 2026 18:02): 746 cases, 688 passed, 0 failed, 58 known
failures.

| chapter | cases | passed | known failures |
|---|---|---|---|
| 01-authority | 18 | 18 | 0 |
| 02-modules | 48 | 42 | 6 |
| 03-lexical | 58 | 56 | 2 |
| 04-types | 51 | 48 | 3 |
| 05-functions | 74 | 66 | 8 |
| 06-patterns | 50 | 47 | 3 |
| 07-ownership | 48 | 44 | 4 |
| 08-callables | 33 | 31 | 2 |
| 09-borrowing | 35 | 34 | 1 |
| 10-effects | 55 | 52 | 3 |
| 11-labels | 24 | 22 | 2 |
| 12-tail | 19 | 16 | 3 |
| 13-traits | 38 | 32 | 6 |
| 14-operators | 35 | 32 | 3 |
| 15-unsafe | 21 | 19 | 2 |
| 16-ffi | 17 | 15 | 2 |
| 17-abi | 16 | 16 | 0 |
| 18-failure | 18 | 18 | 0 |
| 19-core | 9 | 8 | 1 |
| 20-grammar | 18 | 14 | 4 |
| 21-required | 45 | 42 | 3 |
| 22-decisions | 16 | 16 | 0 |
