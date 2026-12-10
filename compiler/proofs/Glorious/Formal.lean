module

public import Glorious.Formal.Types
public import Glorious.Formal.Typing
public import Glorious.Formal.Layout
public import Glorious.Formal.Soundness
public import Glorious.Formal.Check
public import Glorious.Formal.Ownership
public import Glorious.Formal.Borrows
public import Glorious.Formal.Concurrency
public import Glorious.Formal.Extract
public import Glorious.Formal.Examples
public import Glorious.Formal.Stage2Bridge
public import Glorious.Formal.FromCompiler
public import Glorious.Formal.Audit

/-!
# Glorious Core Formal Verification Library (`GloriousFormal`)

Zero-`sorry`, zero-custom-axiom Lean 4 formalization of the Glorious Core IR
(`Glorious.Core.Ast` / `Glorious.Core.Semantics`), verified on the repo's pinned
Lean toolchain (`lean-toolchain`):
- **Phase 1 (`Types`, `Typing`, `Layout`, `Soundness`, `Check`)**: explicit typed Core validator
  `checkProgram` + Progress, Preservation, and multi-step `checked_core_safety` (F1, F2, F9, F10),
  with active-term `Fault.contUsed` / `Fault.deadLabel` witnesses, full byte-layout soundness for
  `Tm.cellL`, `Tm.cellTailL`, and laid-out `MemOp`s (`loadL`, `storeL`, `swapL`, `tagL`, `focusL`)
  backed by total `Lay.write`, `Lay.read`, and `Lay.path` (`Layout`), plus safe host I/O (`Tm.host`,
  ops `0`/`1`/`21`/`22`) verified under `Core.stepIO` (`stepIO_safe`, `preservationIO`,
  `checked_coreIO_safety`).
- **Phase 2 (`Ownership`, `Borrows`)**:
  - Quantitative `UseClass` (`[0,*]`/`[0,1]`/`[1,1]`), exact-linear non-discard
    (`linear_never_discarded`), and **multi-step `ContUnique` preservation** for both pure
    `Core.step` (`step_preserves_stateUseOk`, `contUnique_preserved`, `owned_core_safety`) and
    `Core.stepIO` (`stepIO_preserves_stateUseOk`, `owned_coreIO_safety`), eliminating
    `Fault.contUsed` at every step (F3, F7, F8).
  - **Multi-step semantic region-branded preservation** of `LabelsLiveFull` (F4), `CellsLiveFull`
    (F5), and structural non-circular `BorrowRespected` (F6) across `env`, `stack`, `store.conts`,
    and `store.cells` (`step_preserves_stateRgnOk`, `step_preserves_fullSeqStateOk`,
    `fullSeqStateOk_preserved`, `full_sequential_multi_step`, `full_sequential_safety`,
    `full_sequential_run_safety`), eliminating `Fault.contUsed`, `Fault.deadLabel`, and
    `Fault.deadCell` across all steps `n < memBase` (leaving only `OnlyPrimFault`).
- **Phase 3 (`Concurrency`)**: standalone operational capability model (`ConcState`, `ConcStep`,
  `ConcOk`, `ForkRecord`, `ForksOk`) with per-address `LocKind` consistency, mixed `.sync`/plain
  race detection, parent-only `join` with exclusive capability restoration (`restorePerms`),
  `threadSafe_data_race_free`, zero-axiom `noalias_readonly_sound`, `concStep_preserves_concOk`,
  `non_parent_cannot_join`, `non_parent_cannot_reclaim_split`, `concOk_init_nonempty`,
  `conc_fork_read_join_write_witness`, and structural `ThreadSafe` corollaries
  (`docs/parallelism-design.md`).
- **Phase 4 (`Extract`, `Examples`, `Stage2Bridge`)**: verified fuel-bounded Core evaluators
  (`extractPure_sound`, `extractLaid_init_sound`) and single-cell `&mut` state-passing semantics
  (`extractMutFn_sound`), six hand-constructed Core AST examples (including byte-laid `Tm.cellL`
  and `Tm.cellTailL` struct-focus examples), and a Lean model of the Stage 2 Core validator
  (`stage2CoreCheck_refines`, `stage2CoreCheck_sound`).
- **Audit (`Audit`)**: `#guard_msgs in #print axioms` across every public theorem plus
  mechanical non-vacuity checks (`¬ Fault`, live multi-step execution, multi-step
  `fullSeqStateOk_preserved` / `full_sequential_run_safety` including `Tm.cellL` and `Tm.cellTailL`,
  4-op `Core.stepIO` execution, `conc_fork_read_join_write_witness`, and mixed `.sync`/plain race witness).
-/
