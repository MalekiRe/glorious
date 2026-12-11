# Chapter 19: Compiler Architecture and Lean 4 Proofs

Most modern production compilers grow beyond half a million lines of code (`rustc` is >600k LOC before counting LLVM). Glorious is built on a different thesis: **if a language's core abstractions are unified (linear types, algebraic effects, library control flow, `Spread` tuples, `comptime`), the entire self-hosted multi-backend compiler stays small enough for one engineer to read and hold in their head.**

---

## Inside the Self-Hosted Compiler Pipeline

The entire self-hosted compiler — front end, type/effect/linearity checker, Ariadne renderer, `comptime` evaluator & attribute reflection, Core IR, SSA optimizer, and **7 codegen backends** — is **~65.8k lines of pure Glorious** (65,796 lines across 55 source files in `compiler/front/` + `compiler/stage2/` + `compiler/native/`; 65,878 incl. CLI entrypoints):

```text
  .glorious source
        │
        ▼  compiler/front/ (21 files, ~20.2k LOC)
        │    1. lex/         Lossless lexer with trivia
        │    2. syntax/      Flat-arena CST + multi-error parser recovery
        │    3. attrs/       Shared open namespaced `#[ns::attr]` API & `metadata --json`
        │    4. names/       Module loader & lexical/module name resolution
        │    5. hir/         High-level IR
        │    6. types/       Type, trait, and effect-row inference
        │    7. uses/        Quantitative linearity Use<[l, u]> & borrow checking
        │    8. render/      Ariadne Unicode diagnostic renderer
        │
        ▼  compiler/stage2/ (33 files, ~43.4k LOC) + compiler/native/ (1 file, ~2.2k LOC)
        │    • comptime/     Pure effect-checked compile-time evaluator & attr reflection
        │    • direct/       Monomorphizing lowering & memory layout computation
        │
  Glorious Core IR   ◄══════ Formally proved sound in Lean 4 (Glorious/Formal/)
        │                    + Stage-2 explicit validator (stage2/formal/core_check.glorious)
        ▼
  Stage-2 SSA IR (stage2/ssa/: lowering, SROA, inlining, BCE, FMA, scalarization)
        ├──► stage2/native/  Direct LLVM 22 binary bitcode (.bc) + composite DWARF v4 -g
        ├──► stage2/x86/     Direct x86-64 machine code + ELF64 .o + .note.glorious.meta
        ├──► stage2/cuda/    NVIDIA PTX (sm_80..sm_120a, .sys coherence, Tensor Core MMA)
        ├──► stage2/spirv/   Vulkan SPIR-V 1.5 binary
        ├──► stage2/wgsl/    WebGPU WGSL text
        ├──► stage2/wasm/    WebAssembly 1.0 + 100% WASI parity + "glorious.bindgen" JS/TS
        └──► stage2/cgen/    Deterministic C99 bootstrap seed & ASan/UBSan backend
```

### Two Compiler Drivers: `gloriousc` vs. `glorious2`

Glorious dogfoods its own effect system in the compiler architecture itself:
- **`gloriousc` (`compiler/gloriousc.glorious`):** The *pure* compiler core — has **no `Process` effect** and cannot spawn external commands (`clang`, `ld`, `zig`). It reads source files and emits `check`, `core`, `ir` (LLVM bitcode), or `c` (C99).
- **`glorious2` (`compiler/glorious2.glorious`):** Wraps `stage2::compile` with `compiler/native/` to add parallel sharded compilation (`GLORIOUS_SHARDS`, `GLORIOUS_JOBS`), content-addressed caching, cross-target runtime compilation, linking, and GPU/WASM/x86 drivers.

### Zero-Lean C99 Bootstrap and Fixed-Point Verification

How do you build a self-hosted compiler cleanly on a fresh machine with no prebuilt binaries and no Lean installation?

`compiler/bootstrap/bootstrap.sh` runs a 5-stage deterministic chain using any `-std=c99` compiler:

1. **Stage 0:** Fetches and SHA-256-verifies frozen deterministic C99 seeds (`gloriousc.c.gz` + `glorious_rt.c.gz`, pinned in `bootstrap/seed.env`) and compiles `gloriousc-stage0` with `$CC -std=c99 -O1` + `runtime/switch.S`.
2. **Native Runtime:** Compiles `runtime/rt.glorious` to LLVM bitcode via Stage 0, assembles `runtime/switch.S`, and archives `compiler/runtime/libglorious_rt.a`.
3. **Stage 1 `gloriousc`:** Compiles `compiler/gloriousc.glorious` via Stage 0 → native LLVM binary.
4. **Stage 1 `glorious2`:** Compiles `compiler/glorious2.glorious` via Stage 1 `gloriousc`.
5. **Stage 2 Fixed-Point Proof:** Compiles `compiler/gloriousc.glorious` via Stage 1 `glorious2` and verifies with `cmp` that **Stage 1 and Stage 2 emit bit-for-bit identical Core IR** — proving independence from the frozen C99 seed.

### Native Codegen Performance

Stage 2's LLVM 22 bitcode emitter (`stage2/native/`) writes binary `.bc` directly (skipping textual `.ll` parsing overhead) with scalarized `fastcc` struct ABIs, FMA fusion, speculative checked-arithmetic if-conversion, tagless 2-variant boxes, and loop bounds-check elimination (BCE) — outperforming `rustc -O` by **3.91% geomean** (**7.89% faster** with overflow checks enabled, **11.01% fewer instructions**) across our 31-benchmark suite (`tests/bench/RESULTS.md`). When you want sub-second edit-compile loops or zero-overhead live hotpatching (Chapter 16), set `GLORIOUS_BACKEND=x86` to bypass LLVM entirely and emit ELF64 `.o` machine code straight from pure Glorious.

---

## Formal Verification in Lean 4 (`Glorious/Formal/`)

Many languages promise formal verification "someday." Glorious ships a machine-checked **Lean 4 (`v4.35.0`)** formalization directly in the repository (`lake build`, compiled with `-DwarningAsError=true -DautoImplicit=false`):

- **Total formalization size:** **631 proved theorems, `0` `sorry`, `0` custom axioms** across `compiler/proofs/` (including **629 theorems across 13 files / 24,866 LOC in `Glorious/Formal/`**), plus **0/583 genuine error-case soundness holes** in the red-team & negative-test suite (`tests/ci/test-errcases.sh`).
- **Zero-unsafe `glorious-verify` prototype (`packages/tools/verify/`):** A pure-Glorious, zero-`unsafe` Lean 4 Calculus of Inductive Constructions (CIC) proof kernel, Core-IR pure-function extractor, and proof-certificate checker integrated with `#[verify::ensures(...)]` / `#[verify::spec(...)]` namespaced attributes.
- **Mechanical axiom & non-vacuity audit (`Glorious/Formal/Audit.lean`):** Every public theorem is checked with `#guard_msgs in #print axioms` (confirming only standard Lean axioms `[propext, Classical.choice, Quot.sound]` — and `noalias_readonly_sound` depends on **zero axioms at all**!), accompanied by 10 explicit **non-vacuity witnesses** proving the theorem hypotheses are actually satisfiable on concrete executing programs.

### Map of `Glorious/Formal/`

| File | Scope | Key Proved Theorems |
|---|---|---|
| `Types.lean` | Quantitative multiplicities (`dup`/`affine`/`linear`), regions `Rgn`, types `FTy`, freeze/thread-safety predicates | `useOf`, `freezeOf`, `threadSafeOf` invariants (37 theorems) |
| `Typing.lean` | Declarative Core typing (`ProgramOk`, `HasVal`, `StateOk`, exhaustiveness `coversBool`) | Structural typing & constructor/layout lemmas (21 theorems) |
| `Layout.lean` | Byte-addressed memory layout soundness for `cellL`/`cellTailL`, `loadL`/`storeL`/`swapL`/`tagL`/`focusL` | `lay_read_ok`, `lay_write_ok`, `followLay_write_preserves`, `StoreOk.allocLaid`, `StoreOk.releaseLaid` (75 theorems) |
| `Soundness.lean` | **Phase 1:** Core operational progress & preservation (pure + host I/O) | `progress`, `preservation`, `halt_typed`, `core_type_safety`, `coreIO_type_safety` (95 theorems) |
| `Check.lean` | Executable Layer-1 Core validator `checkProgram` | `checkProgram_sound`, `checked_core_safety`, `checked_coreIO_safety` (19 theorems) |
| `Ownership.lean` | **Phase 2A:** Quantitative linearity & one-shot continuation uniqueness | `linear_never_discarded`, `mem_load_requires_dup`, `case_clause_no_linear_leak`, `cancel_requires_mayDrop`, `contUnique_no_contUsed`, `owned_core_safety`, `owned_coreIO_safety` (113 theorems) |
| `Borrows.lean` | **Phase 2B:** Region-branded label/cell liveness & exclusive borrow safety | `labelsLive_no_deadLabel`, `cellsLive_no_deadCell`, `exclusive_borrow_safety`, `full_sequential_safety`, `full_sequential_run_safety` (eliminates `contUsed`, `deadLabel`, `deadCell`, leaving only `OnlyPrimFault`!) (162 theorems) |
| `Concurrency.lean` | **Phase 3:** Operational multi-threaded capability & data-race-freedom model | `concStep_preserves_concOk`, `threadSafe_data_race_free`, `arc_no_linear_leak`, `noalias_readonly_sound` *(0 axioms!)*, `mutexGuard_thread_pinned`, `label_thread_pinned`, `cont_thread_pinned` (27 theorems) |
| `Extract.lean` | **Phase 4:** Verified fuel-bounded evaluators | `extractPure_sound`, `extractLaid_init_sound`, `extractMutFn_sound`, `mutCell_seq_sound` (29 theorems) |
| `Stage2Bridge.lean` | Executable Lean model `stage2CoreCheck` mirroring `compiler/stage2/formal/core_check.glorious` | `stage2CoreCheck_refines`, `stage2CoreCheck_oneShot`, `stage2CoreCheck_sound`, `stage2CoreCheck_safety` (11 theorems) |
| `Examples.lean` | Concrete end-to-end verified Core AST programs | 6 verified programs including handlers, mutable cells, and byte-laid structs (25 theorems) |
| `Audit.lean` | Mechanical `#print axioms` verification + 10 non-vacuity witnesses + leak-fix witnesses | `non_vacuous_full_seq_safety`, `mixed_freeze_sync_is_race`, `non_vacuous_host_io` (15 theorems) |

### Being Honest About the Trusted Computing Base (TCB)

Rigorous engineering means stating clearly what *is* proved and what remains in the TCB:
- **Machine-checked in Lean 4:** Glorious Core IR's operational semantics (`Glorious/Core/Semantics.lean`), type safety, byte-addressed memory layouts, quantitative linearity (`Use<[1, 1]>` values are never duplicated or discarded), one-shot continuation uniqueness, region-based label/cell borrow liveness (`full_sequential_safety`), and the Phase-3 concurrent capability model (`threadSafe_data_race_free`, `arc_no_linear_leak`).
- **Currently in the TCB (verified by testing & 3-way differential fuzzing):** The surface elaborator (`compiler/front/` + `compiler/stage2/direct/`), the SSA optimizer and machine-code backends (`stage2/ssa/`, `native/`, `x86/`, `cuda/`, `spirv/`, `wgsl/`, `wasm/`), and the correspondence between `compiler/stage2/formal/core_check.glorious` and its Lean model `Stage2Bridge.lean`. Extending formal verification down into SSA optimization passes is an active roadmap track.

---

## Verifying the Proofs Yourself

If you have Lean 4 (`elan`) installed, verifying all 631 theorems takes one command:

```bash
cd compiler/proofs && lake build
```

A clean exit with zero warnings guarantees every single theorem in `Glorious/Formal/` and every `#guard_msgs` axiom check in `Audit.lean` passed from scratch.

Finally, Chapter 20 gives you a compact desk reference covering Glorious syntax, multiplicities, stdlib modules, CLI commands, and quick translation tables from Rust, Zig, and CUDA.
