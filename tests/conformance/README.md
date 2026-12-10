# Conformance suite

Cases of what a conforming implementation of Glorious must accept and print,
and must refuse, one file per chapter of the language specification
(`docs/specs/glorious-language-specification.md`, consolidated draft 1.0) as the
decisions of `docs/spec-freeze.md` §5 ("Decisions taken") amend it. They are
written from the specification, from the standard library specification
where a case needs a library name, and from `docs/stability.md` for what is
implemented and how it differs, not from the compiler's internals or its own
tests (`tests/*.cases`). Where a decision amends the specification, the case
is written to the decision and says so (`spec-freeze.md §5 Qn`, with the
difference Δn of `docs/stability.md` it ratifies). A case that stage 1 fails
because it differs from the specification, or from a decision it does not
implement yet, is written to the specification or the decision and listed
below as a known failure.

## Running

```sh
conformance/run.sh                         # every case, built natively by stage 1 and run
conformance/run.sh -c "glorious run"       # on the VM; any command: `COMMAND main.glorious`
conformance/run.sh 10-effects.cases        # one chapter
conformance/run.sh handler-deep tail-post-work   # cases by name
conformance/run.sh -v                      # with each failure's expected and actual output
```

Options: `-c COMMAND` runs a program as `COMMAND main.glorious` in the case's
own directory (default: `ci/run-native.sh`, the program built by this
checkout's `glorious native` and run, the native build being what the
suite holds to it);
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
L01-L48, `§22` for the decision register, `§23.n` for section n of
`docs/concurrency.md`); `SECONDS` overrides `-t`. Lines of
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
`ptr_from_ref`; the unsafe memory operations `mem_alloc`, `mem_free`,
`mem_copy`, `ptr_read`, `ptr_write`, `transmute`; `std::thread` (chapter
23); and from the C library `abs`, `labs`, `llabs`, `cos`, `sqrt`, `fmax`,
`malloc`, `free`. Their names are stage 1's where the library specification
does not settle one (`String::from`, `say`). Writing output is an effect
(spec-freeze.md §5 Q5): the library's `print` performs it, and the cases
that test that use `print`; the suite's `say` is provided to every case
unrestricted, outside rows, so that a case's rows are about what it tests.
(In stage 1 neither is an effect yet, stability Δ28.) Dot calls are the
amended §13.2's (spec-freeze.md §5 Q1, Δ14); outside the cases of §13.2 the
cases call functions by path.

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
| `23-threads.cases` | Threads and the memory model (`docs/concurrency.md`, spec-freeze.md §5 Q10, Q16) |

The specification's chapter 23 (the source register) states no
requirement; threads, specified for 1.0 by spec-freeze.md §5 Q10 and Q16,
take its number: in `23-threads.cases` a header `§23.n` names section n of
`docs/concurrency.md`. A case per rule: `ThreadSafe`'s derivation and its
negatives, the capture rule, rows `{}` and `Returns` of spawned and joined
callables, `JoinHandle`, `Arc`, the locks, atomics, `par::join`,
`os::scope`, `par::scope`, channels, faults and the cooperative scopes. Its
cases are deterministic: results joined in a fixed order, counts under a
`Mutex` or by atomic additions, channels read to the end; a race-free
program whose results do not depend on the order threads run in
(threads of the system need an engine that runs C: stage 1's Rust VM or
native code). The cases of what Q16 adds are known failures until the
phase of `docs/parallelism-design.md` that builds it (tagged so below).
§17's cross-engine requirements (one backing allocation seen
by VM and native code, descriptors) need two engines in one process; run
the suite with `-c "glorious check"` to compare stage 1's two machines on
every case, and natively through a command that builds and runs (`glorious
native`).

## Known failures

Each row is a case stage 1 fails. "Δn" is difference n of
`docs/stability.md` ("Differences from the specification"). "gap" is a
difference stability.md does not list, written up in the shared gaps file
for the compiler; the case still states what the specification requires.
"Decided, not yet implemented (Qn)" is a case written to a decision of
`docs/spec-freeze.md` §5 that stage 1 does not carry out yet.

| case | section | difference |
|---|---|---|
| `match-custom-drop-no-deconstruct` | §6.3 | Δ24 |
| `clauses-each-must-consume-constant` | §6.4 | gap: a clause a constant subject cannot select is not checked |
| `loop-break-lexical-loop` | §11 | Δ23 |
| `continue-at-label` | §11 | Δ23 |
| `const-generic-length` | §13.1 | Δ18 |
| `trait-dot-call-ambiguous` | §13.2 | gap: of two traits' functions of one name, a dot call takes one instead of refusing (Q1, Δ14) |
| `unsafe-fn-body-needs-scope` | §15.1 | Δ27 |
| `raw-pointer-deref` | §15.2 | Δ12 |
| `l23-field-move-from-drop` | §21 | Δ24 |
| `l27-label-brands-invariant` | §21 | gap: two labels of one result type are one type (Δ23: no generative label identity) |
| `coop-scope-join` | §23.3 | phase 4 of docs/parallelism-design.md: cooperative scopes at `std::thread::coop` |
| `coop-scope-order` | §23.3 | phase 4 of docs/parallelism-design.md: cooperative scopes at `std::thread::coop` |
| `coop-scope-move-owned` | §23.3 | phase 4 of docs/parallelism-design.md: cooperative scopes at `std::thread::coop` |
| `coop-scope-borrow-refused` | §23.3 | phase 4 of docs/parallelism-design.md: cooperative scopes at `std::thread::coop` |
| `coop-scope-joined-borrows` | §23.3 | phase 4 of docs/parallelism-design.md: cooperative scopes at `std::thread::coop` |
| `coop-spawn-unchecked-needs-unsafe` | §23.3 | phase 4 of docs/parallelism-design.md: cooperative scopes at `std::thread::coop` |
| `coop-scope-channel` | §23.3 | phase 4 of docs/parallelism-design.md: cooperative scopes at `std::thread::coop`; `coop::recv` and `None` once every sender is gone |
| `coop-scope-deadlock` | §23.9 | phase 4 of docs/parallelism-design.md: cooperative scopes at `std::thread::coop` |
| `spawn-os-join` | §23.4 | phase 4 of docs/parallelism-design.md: `spawn_os` of row `{}`, `JoinHandle`, `join`, `detach` |
| `spawn-os-moves-owned` | §23.4 | phase 4 of docs/parallelism-design.md: `spawn_os` of row `{}`, `JoinHandle`, `join`, `detach` |
| `spawn-os-borrow-refused` | §23.4 | phase 4 of docs/parallelism-design.md: `spawn_os` of row `{}`, `JoinHandle`, `join`, `detach` |
| `join-handle-unjoined-refused` | §23.4 | phase 4 of docs/parallelism-design.md: `spawn_os` of row `{}`, `JoinHandle`, `join`, `detach` |
| `join-handle-detach` | §23.4 | phase 4 of docs/parallelism-design.md: `spawn_os` of row `{}`, `JoinHandle`, `join`, `detach` |
| `detach-linear-result-refused` | §23.4 | phase 4 of docs/parallelism-design.md: `spawn_os` of row `{}`, `JoinHandle`, `join`, `detach` |
| `spawn-os-fn-item` | §23.5 | phase 4 of docs/parallelism-design.md: `spawn_os` of row `{}`, `JoinHandle`, `join`, `detach` |
| `os-scope-borrows` | §23.4 | phase 4 of docs/parallelism-design.md: `std::thread::os::scope` |
| `os-scope-disjoint-mut` | §23.4 | phase 4 of docs/parallelism-design.md: `std::thread::os::scope` |
| `os-scope-conflict-refused` | §23.4 | phase 4 of docs/parallelism-design.md: `std::thread::os::scope` |
| `os-scope-handle-escape-refused` | §23.4 | phase 4 of docs/parallelism-design.md: `std::thread::os::scope`; then a gap: a scope's higher-ranked `'s` escaping into its result is not refused |
| `par-join-results` | §23.4 | phase 4 of docs/parallelism-design.md: `std::thread::par`; stage 1 refuses `par::join`'s two `Use<[1, 1]>` callables called in turn (docs/decisions.md, Q16 phase 1) |
| `par-join-shared-borrow` | §23.4 | phase 4 of docs/parallelism-design.md: `std::thread::par`; stage 1 refuses `par::join`'s two `Use<[1, 1]>` callables called in turn (docs/decisions.md, Q16 phase 1) |
| `par-join-disjoint-mut` | §23.4 | phase 4 of docs/parallelism-design.md: `std::thread::par`; stage 1 refuses `par::join`'s two `Use<[1, 1]>` callables called in turn (docs/decisions.md, Q16 phase 1) |
| `par-join-same-mut-refused` | §23.4 | phase 4 of docs/parallelism-design.md: `std::thread::par`; stage 1 refuses `par::join`'s two `Use<[1, 1]>` callables called in turn (docs/decisions.md, Q16 phase 1) |
| `par-join-recursive` | §23.4 | phase 4 of docs/parallelism-design.md: `std::thread::par`; stage 1 refuses `par::join`'s two `Use<[1, 1]>` callables called in turn (docs/decisions.md, Q16 phase 1) |
| `par-scope-disjoint-mut` | §23.4 | phase 4 of docs/parallelism-design.md: `std::thread::par` |
| `par-scope-same-mut-refused` | §23.4 | phase 4 of docs/parallelism-design.md: `std::thread::par`; then a gap: `G: 's` does not keep a `&mut` reborrow live for `'s` (docs/decisions.md, Q16 phase 1) |
| `threadsafe-derived` | §23.5 | phase 3 of docs/parallelism-design.md: `ThreadSafe` and its derivation |
| `threadsafe-raw-pointer-refused` | §23.5 | phase 3 of docs/parallelism-design.md: `ThreadSafe` and its derivation |
| `threadsafe-unsafe-cell-refused` | §23.5 | phase 3 of docs/parallelism-design.md: `ThreadSafe` and its derivation |
| `threadsafe-unsafe-impl` | §23.5 | phase 3 of docs/parallelism-design.md: `ThreadSafe` and its derivation |
| `threadsafe-impl-needs-unsafe` | §23.5 | phase 3 of docs/parallelism-design.md: `ThreadSafe` and its derivation |
| `threadsafe-param-needs-bound` | §23.5 | phase 3 of docs/parallelism-design.md: `ThreadSafe` and its derivation |
| `threadsafe-resumption-refused` | §23.5 | phase 3 of docs/parallelism-design.md: `ThreadSafe` and its derivation |
| `spawn-os-resumption-refused` | §23.5 | phases 3 and 4 of docs/parallelism-design.md: `ThreadSafe` (captures), the library's `spawn_os`/`par`/guards |
| `threadsafe-closure-let-mut-refused` | §23.5 | phases 3 and 4 of docs/parallelism-design.md: `ThreadSafe` (captures), the library's `spawn_os`/`par`/guards |
| `threadsafe-closure-move-accepted` | §23.5 | phases 3 and 4 of docs/parallelism-design.md: `ThreadSafe` (captures), the library's `spawn_os`/`par`/guards |
| `threadsafe-closure-mut-ref-refused` | §23.5 | phases 3 and 4 of docs/parallelism-design.md: `ThreadSafe` (captures), the library's `spawn_os`/`par`/guards |
| `threadsafe-closure-pointer-refused` | §23.5 | phases 3 and 4 of docs/parallelism-design.md: `ThreadSafe` (captures), the library's `spawn_os`/`par`/guards |
| `spawn-row-console-refused` | §23.8 | phase 4 of docs/parallelism-design.md: `spawn_os` of row `{}`, `JoinHandle`, `join`, `detach` |
| `spawn-console-inside` | §23.8 | phase 4 of docs/parallelism-design.md: `spawn_os` of row `{}`, `JoinHandle`, `join`, `detach` |
| `spawn-handler-not-shared` | §23.8 | phase 4 of docs/parallelism-design.md: `spawn_os` of row `{}`, `JoinHandle`, `join`, `detach` |
| `spawn-handled-inside` | §23.8 | phase 4 of docs/parallelism-design.md: `spawn_os` of row `{}`, `JoinHandle`, `join`, `detach` |
| `par-join-label-exit-refused` | §23.8 | phase 4 of docs/parallelism-design.md: `std::thread::par`; stage 1 refuses `par::join`'s two `Use<[1, 1]>` callables called in turn (docs/decisions.md, Q16 phase 1) |
| `arc-across-threads` | §23.6 | phase 4 of docs/parallelism-design.md: `Arc` |
| `arc-not-copied-refused` | §23.6 | phase 4 of docs/parallelism-design.md: `Arc` |
| `arc-linear-refused` | §23.6 | phase 4 of docs/parallelism-design.md: `Arc` |
| `mutex-guard-counter` | §23.6 | phase 4 of docs/parallelism-design.md: `Mutex`, guards, `Condvar`, `RwLock` |
| `mutex-with-lock` | §23.6 | phase 4 of docs/parallelism-design.md: `Mutex`, guards, `Condvar`, `RwLock` |
| `mutex-try-lock` | §23.6 | phase 4 of docs/parallelism-design.md: `Mutex`, guards, `Condvar`, `RwLock` |
| `mutex-guard-not-threadsafe-refused` | §23.6 | phases 3 and 4 of docs/parallelism-design.md: `ThreadSafe` (captures), the library's `spawn_os`/`par`/guards |
| `condvar-wait-while` | §23.6 | phase 4 of docs/parallelism-design.md: `Mutex`, guards, `Condvar`, `RwLock` |
| `rwlock-readers-writer` | §23.6 | phase 4 of docs/parallelism-design.md: `Mutex`, guards, `Condvar`, `RwLock` |
| `atomic-operations` | §23.6 | phase 4 of docs/parallelism-design.md: atomics over phase 2's intrinsics |
| `atomic-counter-threads` | §23.6 | phase 4 of docs/parallelism-design.md: atomics over phase 2's intrinsics |
| `atomic-release-acquire` | §23.6 | phase 4 of docs/parallelism-design.md: atomics over phase 2's intrinsics |
| `atomic-load-release-fault` | §23.6 | phase 4 of docs/parallelism-design.md: atomics over phase 2's intrinsics |
| `channel-order` | §23.6 | phase 4 of docs/parallelism-design.md: channels |
| `channel-many-senders` | §23.6 | phase 4 of docs/parallelism-design.md: channels |
| `spawn-os-fault-stops` | §23.9 | phase 4 of docs/parallelism-design.md: `spawn_os` of row `{}`, `JoinHandle`, `join`, `detach` |

## Results against stage 1

`conformance/run.sh` with the compiler of the batch committed after
`docs/spec-freeze.md` §5 (`glorious run`, 5 December 2026), `08-callables`
and `21-required` again after Q14 (the binary of 5 December 2026 09:15):
830 cases, 814 passed, 0 failed, 16 known failures.

| chapter | cases | passed | known failures |
|---|---|---|---|
| 01-authority | 19 | 18 | 1 |
| 02-modules | 52 | 52 | 0 |
| 03-lexical | 60 | 60 | 0 |
| 04-types | 51 | 51 | 0 |
| 05-functions | 76 | 76 | 0 |
| 06-patterns | 50 | 48 | 2 |
| 07-ownership | 50 | 50 | 0 |
| 08-callables | 60 | 58 | 2 |
| 09-borrowing | 35 | 35 | 0 |
| 10-effects | 56 | 56 | 0 |
| 11-labels | 24 | 22 | 2 |
| 12-tail | 19 | 19 | 0 |
| 13-traits | 39 | 36 | 3 |
| 14-operators | 36 | 36 | 0 |
| 15-unsafe | 21 | 19 | 2 |
| 16-ffi | 17 | 17 | 0 |
| 17-abi | 16 | 16 | 0 |
| 18-failure | 18 | 18 | 0 |
| 19-core | 9 | 9 | 0 |
| 20-grammar | 18 | 17 | 1 |
| 21-required | 67 | 64 | 3 |
| 22-decisions | 16 | 16 | 0 |
| 23-threads | 61 | 2 | 59 |
