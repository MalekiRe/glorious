module

public import Glorious.Formal.Stage2Bridge

/-!
# Zero-`sorry` / Zero-Custom-Axiom & Non-Vacuity Audit (`Glorious.Formal.Audit`)

This module mechanically audits `GloriousFormal` in two complementary ways:
1. **Axiom audit**: `#guard_msgs in #print axioms ...` across every public theorem in Phases 1–4.
   Under `-DwarningAsError=true`, `lake build GloriousFormal` fails if any theorem depends on
   `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
2. **Non-vacuity checks**: concrete, witness-bearing theorems proving that:
   - `∃ p s, ¬ Fault p s` (directly ruling out vacuous `Fault` definitions),
   - `preservation` fires on a real non-faulting step of `addDoubleProg`,
   - `addDoubleProg` executes multi-step to `.halt` with `¬ Fault` at every intermediate step,
   - `full_sequential_safety` and `fullSeqStateOk_init` have satisfiable premises on concrete
     checked programs (`addDoubleProg`, `bumpCellProg`, `askHandlerProg`),
   - `contUnique_preserved` preserves `StateUseOk` across an actual step of `askHandlerProg`
     (an effectful one-shot continuation program),
   - `ConcOk` and `noalias_readonly_sound` are inhabited (`concOk_init_nonempty`), and
   - a mixed `.freeze`/`.sync` pair on the same address IS classified as `DataRace`.
-/

public section

namespace Glorious.Formal.Audit

open Glorious Core Glorious.Formal

/-! ## Part 1: Axiom Audit Across Phases 1–4 -/

/-! ### Phase 1: Soundness & Executable Core Validator (`Soundness.lean`, `Check.lean`) -/

/-- info: 'Glorious.Formal.preservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms preservation

/-- info: 'Glorious.Formal.progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms progress

/-- info: 'Glorious.Formal.halt_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms halt_typed

/-- info: 'Glorious.Formal.core_type_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms core_type_safety

/-- info: 'Glorious.Formal.core_init_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms core_init_safety

/-- info: 'Glorious.Formal.checkProgram_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkProgram_sound

/-- info: 'Glorious.Formal.checked_core_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checked_core_safety

/-- info: 'Glorious.Formal.stepIO_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stepIO_safe

/-- info: 'Glorious.Formal.preservationIO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms preservationIO

/-- info: 'Glorious.Formal.progressIO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms progressIO

/-- info: 'Glorious.Formal.coreIO_type_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coreIO_type_safety

/-- info: 'Glorious.Formal.coreIO_init_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coreIO_init_safety

/-- info: 'Glorious.Formal.checked_coreIO_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checked_coreIO_safety

/-! ### Phase 2A: Quantitative Ownership, One-Shot Resumptions & Multi-Step `ContUnique` Preservation (`Ownership.lean`) -/

/-- info: 'Glorious.Formal.HasVal.occVal_zero_of_dup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HasVal.occVal_zero_of_dup

/-- info: 'Glorious.Formal.linear_never_discarded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linear_never_discarded

/-- info: 'Glorious.Formal.mem_load_requires_dup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_load_requires_dup

/-- info: 'Glorious.Formal.case_clause_no_linear_leak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms case_clause_no_linear_leak

/-- info: 'Glorious.Formal.cancel_requires_mayDrop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cancel_requires_mayDrop

/-- info: 'Glorious.Formal.cancel_requires_handled_effects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cancel_requires_handled_effects

/-- info: 'Glorious.Formal.contUnique_no_contUsed_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contUnique_no_contUsed_atom

/-- info: 'Glorious.Formal.contUnique_no_contUsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contUnique_no_contUsed

/-- info: 'Glorious.Formal.invoke_liveEnvOcc_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms invoke_liveEnvOcc_le

/-- info: 'Glorious.Formal.step_preserves_stateUseOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_preserves_stateUseOk

/-- info: 'Glorious.Formal.contUnique_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contUnique_preserved

/-- info: 'Glorious.Formal.owned_multi_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owned_multi_step

/-- info: 'Glorious.Formal.owned_core_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owned_core_safety

/-- info: 'Glorious.Formal.stepIO_preserves_stateUseOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stepIO_preserves_stateUseOk

/-- info: 'Glorious.Formal.contUniqueIO_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contUniqueIO_preserved

/-- info: 'Glorious.Formal.ownedIO_multi_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ownedIO_multi_step

/-- info: 'Glorious.Formal.owned_coreIO_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owned_coreIO_safety

/-! ### Phase 2B: Scoped Labels, Cell Liveness & Exclusive/Shared Borrows (`Borrows.lean`) -/

/-- info: 'Glorious.Formal.labelsLive_no_deadLabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms labelsLive_no_deadLabel

/-- info: 'Glorious.Formal.cellsLive_no_deadCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cellsLive_no_deadCell

/-- info: 'Glorious.Formal.exclusive_borrow_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exclusive_borrow_safety

/-- info: 'Glorious.Formal.full_sequential_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms full_sequential_safety

/-- info: 'Glorious.Formal.fullSeqStateOk_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fullSeqStateOk_init

/-- info: 'Glorious.Formal.full_sequential_safety_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms full_sequential_safety_init

/-- info: 'Glorious.Formal.step_preserves_stateRgnOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_preserves_stateRgnOk

/-- info: 'Glorious.Formal.step_preserves_fullSeqStateOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_preserves_fullSeqStateOk

/-- info: 'Glorious.Formal.fullSeqStateOk_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fullSeqStateOk_preserved

/-- info: 'Glorious.Formal.full_sequential_multi_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms full_sequential_multi_step

/-- info: 'Glorious.Formal.full_sequential_run_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms full_sequential_run_safety

/-! ### Phase 3: Standalone Concurrency Capability Model (`Concurrency.lean`) -/

/-- info: 'Glorious.Formal.concStep_preserves_concOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms concStep_preserves_concOk

/-- info: 'Glorious.Formal.threadSafe_data_race_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms threadSafe_data_race_free

/-- info: 'Glorious.Formal.arc_no_linear_leak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms arc_no_linear_leak

/-- info: 'Glorious.Formal.noalias_readonly_sound' does not depend on any axioms -/
#guard_msgs in #print axioms noalias_readonly_sound

/-- info: 'Glorious.Formal.concOk_init_nonempty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms concOk_init_nonempty

/-- info: 'Glorious.Formal.conc_fork_read_join_write_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms conc_fork_read_join_write_witness

/-- info: 'Glorious.Formal.non_parent_cannot_join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms non_parent_cannot_join

/-- info: 'Glorious.Formal.non_parent_cannot_reclaim_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms non_parent_cannot_reclaim_split

/-- info: 'Glorious.Formal.mutexGuard_thread_pinned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mutexGuard_thread_pinned

/-- info: 'Glorious.Formal.label_thread_pinned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms label_thread_pinned

/-- info: 'Glorious.Formal.cont_thread_pinned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cont_thread_pinned

/-! ### Phase 4: Verified Core Evaluator, Hand-Constructed Examples & Stage 2 Validator Model (`Extract.lean`, `Examples.lean`, `Stage2Bridge.lean`) -/

/-- info: 'Glorious.Formal.extractPure_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extractPure_sound

/-- info: 'Glorious.Formal.extractPure_init_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extractPure_init_sound

/-- info: 'Glorious.Formal.extractMutFn_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extractMutFn_sound

/-- info: 'Glorious.Formal.evalMutCell_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evalMutCell_sound

/-- info: 'Glorious.Formal.mutCell_seq_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutCell_seq_sound

/-- info: 'Glorious.Formal.addDoubleProg_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms addDoubleProg_correct

/-- info: 'Glorious.Formal.optionUnwrapOrProg_some_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms optionUnwrapOrProg_some_correct

/-- info: 'Glorious.Formal.optionUnwrapOrProg_none_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms optionUnwrapOrProg_none_correct

/-- info: 'Glorious.Formal.bumpCellProg_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bumpCellProg_correct

/-- info: 'Glorious.Formal.askHandlerProg_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms askHandlerProg_correct

/-- info: 'Glorious.Formal.stage2CoreCheck_refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stage2CoreCheck_refines

/-- info: 'Glorious.Formal.stage2CoreCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stage2CoreCheck_sound

/-- info: 'Glorious.Formal.stage2CoreCheck_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stage2CoreCheck_safety

/-! ## Part 2: Mechanical Non-Vacuity Witnesses -/

/-- **Non-vacuity 1 (`Fault` is not universally true):**
    `Core.init (addDoubleProg 2 3)` does NOT satisfy `Fault`. Directly refutes any
    vacuous definition of `Fault` where every state faults. -/
theorem non_vacuous_init_not_fault :
    ¬ Fault (addDoubleProg 2 3) (Core.init (addDoubleProg 2 3)) := by
  intro hf
  cases hf with
  | prim htm _ _ => simp [Core.init, addDoubleProg] at htm
  | contUsed _ hcal _ _ => simp [Core.init, addDoubleProg, activeContCallee] at hcal
  | deadLabel _ hcal _ _ => simp [Core.init, addDoubleProg, activeLabelCallee] at hcal
  | deadCell htm _ _ => simp [Core.init, addDoubleProg] at htm
  | oom hge => simp [Core.init, memBase] at hge
  | host htm => simp [Core.init, addDoubleProg] at htm

/-- Existential form: there exists a program and state with `¬ Fault p s`. -/
theorem exists_not_fault : ∃ p s, ¬ Fault p s :=
  ⟨addDoubleProg 2 3, Core.init (addDoubleProg 2 3), non_vacuous_init_not_fault⟩

/-- **Non-vacuity 2 (`preservation` fires on a real non-faulting step):**
    `Core.init (addDoubleProg 2 3)` satisfies `StateOk` and `¬ Fault`, steps to a concrete
    `next` state `s1`, and `preservation` produces a genuine `StateOk` witness for `s1`. -/
theorem non_vacuous_preservation :
    ∃ s1 S',
      Core.step (addDoubleProg 2 3) (Core.init (addDoubleProg 2 3)) = .next s1 ∧
      StoreTy.empty.Extends S' ∧
      StateOk addDoubleCtx S' s1 := by
  have hp : ProgramOk addDoubleCtx (addDoubleProg 2 3) :=
    checkProgram_sound (addDoubleProg_checked 2 3)
  have hs0 : StateOk addDoubleCtx StoreTy.empty (Core.init (addDoubleProg 2 3)) :=
    init_ok hp
  let s0Store : Store Frame := (Core.init (addDoubleProg 2 3)).store
  have hstep : Core.step (addDoubleProg 2 3) (Core.init (addDoubleProg 2 3)) =
      .next { tm := .tail (.var 0) [.int 2, .int 3]
              env := [.clo 0 []]
              stack := []
              store := s0Store } := by
    simp [s0Store, Core.step, Core.init, addDoubleProg, Rhs.eval, evalAtoms]
  obtain ⟨S', hext, hs1⟩ := preservation hp rfl hs0 (by simp [Core.init, memBase])
    non_vacuous_init_not_fault hstep
  exact ⟨_, S', hstep, hext, hs1⟩

/-- **Non-vacuity 3 (multi-step execution reaches `.halt` without hitting `Fault`):**
    On `addDoubleProg 2 3`, `checked_core_safety` is NOT vacuously discharged via the early-fault
    disjunct: every step `k < 5` is non-faulting and step `5` halts with `.int 10`. -/
theorem non_vacuous_multi_step_halt :
    (∀ k < 5, ∀ sk, Machine.run (Core.step (addDoubleProg 2 3)) k (Core.init (addDoubleProg 2 3)) = .next sk →
      ¬ Fault (addDoubleProg 2 3) sk) ∧
    Machine.run (Core.step (addDoubleProg 2 3)) 5 (Core.init (addDoubleProg 2 3)) = .halt (.int 10) := by
  let s0Store : Store Frame := (Core.init (addDoubleProg 2 3)).store
  have h0 : Core.step (addDoubleProg 2 3) (Core.init (addDoubleProg 2 3)) =
      .next { tm := .tail (.var 0) [.int 2, .int 3], env := [.clo 0 []], stack := [], store := s0Store } := by
    simp [s0Store, Core.step, Core.init, addDoubleProg, Rhs.eval, evalAtoms]
  have h1 : Core.step (addDoubleProg 2 3)
      { tm := .tail (.var 0) [.int 2, .int 3], env := [.clo 0 []], stack := [], store := s0Store } =
      .next { tm := .let_ (.prim (.int .add 64) [.var 0, .var 1])
                (.let_ (.prim (.int .mul 64) [.var 2, .int 2]) (.ret (.var 3))),
              env := [.int 2, .int 3], stack := [], store := s0Store } := by
    simp [Core.step, addDoubleProg, apply, evalCall, evalAtoms, Atom.eval, callFn, invoke,
      selectClause, Pat.matchVals, Pat.matchVal]
  have h2 : Core.step (addDoubleProg 2 3)
      { tm := .let_ (.prim (.int .add 64) [.var 0, .var 1])
          (.let_ (.prim (.int .mul 64) [.var 2, .int 2]) (.ret (.var 3))),
        env := [.int 2, .int 3], stack := [], store := s0Store } =
      .next { tm := .let_ (.prim (.int .mul 64) [.var 2, .int 2]) (.ret (.var 3)),
              env := [.int 2, .int 3, .int 5], stack := [], store := s0Store } := by
    simp [Core.step, Rhs.eval, evalAtoms, Atom.eval, Prim.eval, IntOp.eval, decodeW, encodeW, fits]
  have h3 : Core.step (addDoubleProg 2 3)
      { tm := .let_ (.prim (.int .mul 64) [.var 2, .int 2]) (.ret (.var 3)),
        env := [.int 2, .int 3, .int 5], stack := [], store := s0Store } =
      .next { tm := .ret (.var 3),
              env := [.int 2, .int 3, .int 5, .int 10], stack := [], store := s0Store } := by
    simp [Core.step, Rhs.eval, evalAtoms, Atom.eval, Prim.eval, IntOp.eval, decodeW, encodeW, fits]
  have h4 : Core.step (addDoubleProg 2 3)
      { tm := .ret (.var 3),
        env := [.int 2, .int 3, .int 5, .int 10], stack := [], store := s0Store } =
      .halt (.int 10) := by
    simp [Core.step, Atom.eval, deliver]
  refine ⟨fun k hk sk hrun => ?_, ?_⟩
  · match k with
    | 0 =>
      simp [Machine.run] at hrun; subst hrun
      exact non_vacuous_init_not_fault
    | 1 =>
      simp [Machine.run, Step.bind, h0] at hrun; subst hrun
      intro hf; cases hf with
      | prim htm _ _ => cases htm
      | contUsed _ hcal hev _ =>
        simp [activeContCallee] at hcal; subst hcal; simp [Atom.eval] at hev
      | deadLabel _ hcal hev _ =>
        simp [activeLabelCallee] at hcal; subst hcal; simp [Atom.eval] at hev
      | deadCell htm _ _ => cases htm
      | oom hge => simp [s0Store, Core.init, memBase] at hge
      | host htm => cases htm
    | 2 =>
      simp [Machine.run, Step.bind, h0, h1] at hrun; subst hrun
      intro hf; cases hf with
      | prim htm hev hnone =>
        cases htm
        simp [evalAtoms, Atom.eval] at hev; subst hev
        simp [Prim.eval, IntOp.eval, decodeW, encodeW, fits] at hnone
      | contUsed _ hcal _ _ => simp [activeContCallee] at hcal
      | deadLabel _ hcal _ _ => simp [activeLabelCallee] at hcal
      | deadCell htm _ _ => cases htm
      | oom hge => simp [s0Store, Core.init, memBase] at hge
      | host htm => cases htm
    | 3 =>
      simp [Machine.run, Step.bind, h0, h1, h2] at hrun; subst hrun
      intro hf; cases hf with
      | prim htm hev hnone =>
        cases htm
        simp [evalAtoms, Atom.eval] at hev; subst hev
        simp [Prim.eval, IntOp.eval, decodeW, encodeW, fits] at hnone
      | contUsed _ hcal _ _ => simp [activeContCallee] at hcal
      | deadLabel _ hcal _ _ => simp [activeLabelCallee] at hcal
      | deadCell htm _ _ => cases htm
      | oom hge => simp [s0Store, Core.init, memBase] at hge
      | host htm => cases htm
    | 4 =>
      simp [Machine.run, Step.bind, h0, h1, h2, h3] at hrun; subst hrun
      intro hf; cases hf with
      | prim htm _ _ => cases htm
      | contUsed _ hcal _ _ => simp [activeContCallee] at hcal
      | deadLabel _ hcal _ _ => simp [activeLabelCallee] at hcal
      | deadCell htm _ _ => cases htm
      | oom hge => simp [s0Store, Core.init, memBase] at hge
      | host htm => cases htm
    | k + 5 => omega
  · simp [Machine.run, Step.bind, h0, h1, h2, h3, h4]

/-- **Non-vacuity 4 (`full_sequential_safety` applies cleanly to real checked programs):**
    Proves that `FullSeqStateOk` and `full_sequential_safety` have satisfiable premises on
    concrete programs (`addDoubleProg`, `bumpCellProg`, `askHandlerProg`) with zero vacuous
    side-conditions. -/
theorem non_vacuous_full_seq_safety :
    (OnlyPrimFault (Core.init (addDoubleProg 2 3)) ∨
      match Core.step (addDoubleProg 2 3) (Core.init (addDoubleProg 2 3)) with
      | .next s' => ∃ S', StoreTy.empty.Extends S' ∧ StateOk addDoubleCtx S' s'
      | .halt v => ∃ S', StoreTy.empty.Extends S' ∧ HasVal addDoubleCtx S' v addDoubleCtx.mainRet
      | .stuck => False) ∧
    (OnlyPrimFault (Core.init (bumpCellProg 10)) ∨
      match Core.step (bumpCellProg 10) (Core.init (bumpCellProg 10)) with
      | .next s' => ∃ S', StoreTy.empty.Extends S' ∧ StateOk bumpCellCtx S' s'
      | .halt v => ∃ S', StoreTy.empty.Extends S' ∧ HasVal bumpCellCtx S' v bumpCellCtx.mainRet
      | .stuck => False) ∧
    (OnlyPrimFault (Core.init (askHandlerProg 42)) ∨
      match Core.step (askHandlerProg 42) (Core.init (askHandlerProg 42)) with
      | .next s' => ∃ S', StoreTy.empty.Extends S' ∧ StateOk askHandlerCtx S' s'
      | .halt v => ∃ S', StoreTy.empty.Extends S' ∧ HasVal askHandlerCtx S' v askHandlerCtx.mainRet
      | .stuck => False) :=
  ⟨full_sequential_safety_init (addDoubleProg_regions 2 3) rfl,
   full_sequential_safety_init (bumpCellProg_regions 10) rfl,
   full_sequential_safety_init (askHandlerProg_regions 42) rfl⟩

/-- **Non-vacuity 5 (multi-step `ContUnique` preservation on an effectful one-shot program):**
    `StateUseOk` holds at `Core.init (askHandlerProg 42)` and `contUnique_preserved` genuinely
    advances it across a concrete step. -/
theorem non_vacuous_owned_step :
    ∃ s1 S',
      Core.step (askHandlerProg 42) (Core.init (askHandlerProg 42)) = .next s1 ∧
      StoreTy.empty.Extends S' ∧
      StateUseOk askHandlerCtx 4 S' s1 := by
  have hp := checkUseProgram_ok (askHandlerProg_use 42)
  have hs0 := stateUseOk_init hp
  have hnf : ¬ Fault (askHandlerProg 42) (Core.init (askHandlerProg 42)) := by
    intro hf
    cases hf with
    | prim htm _ _ => simp [Core.init, askHandlerProg] at htm
    | contUsed _ hcal _ _ => simp [Core.init, askHandlerProg, activeContCallee] at hcal
    | deadLabel _ hcal _ _ => simp [Core.init, askHandlerProg, activeLabelCallee] at hcal
    | deadCell htm _ _ => simp [Core.init, askHandlerProg] at htm
    | oom hge => simp [Core.init, memBase] at hge
    | host htm => simp [Core.init, askHandlerProg] at htm
  let s0Store : Store Frame := (Core.init (askHandlerProg 42)).store
  have hstep : Core.step (askHandlerProg 42) (Core.init (askHandlerProg 42)) =
      .next { tm := .handleTail 0 [(0, 1)] [] (.var 0)
              env := [.clo 2 []]
              stack := []
              store := s0Store } := by
    simp [s0Store, Core.step, Core.init, askHandlerProg, Rhs.eval, evalAtoms]
  obtain ⟨S', hext, hs1⟩ := contUnique_preserved hp rfl hs0 (by simp [Core.init, memBase]) hnf hstep
  exact ⟨_, S', hstep, hext, hs1⟩

/-- **Non-vacuity 6 (mixed `.freeze`/`.sync` conflict is caught as a `DataRace`):**
    If thread 0 holds `.shared 0 .freeze` (enabling plain `.read`) and thread 1 holds
    `.shared 0 .sync` (enabling atomic `.sync`) on the same address `0`, `DataRace` holds
    (refuting any model that ignores mixed plain/atomic races) AND `ConcOk` cannot hold. -/
theorem mixed_freeze_sync_is_race :
    ∃ st : ConcState, DataRace st ∧ ¬ ConcOk st := by
  let st : ConcState :=
    { active := [0, 1]
      perms := fun t =>
        if t == 0 then [.shared 0 .freeze]
        else if t == 1 then [.shared 0 .sync]
        else []
      kind := fun _ => .freeze
      heap := fun _ => none
      nextTid := 2 }
  refine ⟨st, ?_, ?_⟩
  · exact ⟨0, 1, 0, .read, .sync,
      by simp [st], by simp [st], by decide,
      .freezeRead (by simp [st]),
      .syncOp (by simp [st]),
      rfl⟩
  · intro hok
    have hk := hok.kindConsistent 1 (by simp [st]) 0 .sync (by simp [st])
    simp [st] at hk

/-- info: 'Glorious.Formal.Audit.exists_not_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_not_fault

/-- info: 'Glorious.Formal.Audit.non_vacuous_preservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms non_vacuous_preservation

/-- info: 'Glorious.Formal.Audit.non_vacuous_multi_step_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms non_vacuous_multi_step_halt

/-- info: 'Glorious.Formal.Audit.non_vacuous_full_seq_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms non_vacuous_full_seq_safety

/-- info: 'Glorious.Formal.Audit.non_vacuous_owned_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms non_vacuous_owned_step

/-- info: 'Glorious.Formal.Audit.mixed_freeze_sync_is_race' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mixed_freeze_sync_is_race

/-- **Non-vacuity 7 (multi-step `FullSeqStateOk` preservation on `bumpCellProg`):**
    `FullSeqStateOk` holds at `Core.init (bumpCellProg 10)` and `fullSeqStateOk_preserved`
    genuinely advances it across a concrete step, yielding `LabelsLiveFull`, `CellsLiveFull`,
    `ContUnique`, and `BorrowRespected` on the post-step state. -/
theorem non_vacuous_full_seq_multi_step :
    ∃ s1 S',
      Core.step (bumpCellProg 10) (Core.init (bumpCellProg 10)) = .next s1 ∧
      StoreTy.empty.Extends S' ∧
      FullSeqStateOk bumpCellCtx 4 S' s1 ∧
      LabelsLiveFull s1 ∧ CellsLiveFull s1 ∧ BorrowRespected bumpCellCtx S' s1 := by
  have hchk := bumpCellProg_regions 10
  have hs0 := fullSeqStateOk_init hchk
  have hnf : ¬ OnlyPrimFault (Core.init (bumpCellProg 10)) := by
    rintro ⟨_, _, _, _, htm, _, _⟩
    simp [Core.init, bumpCellProg] at htm
  let s0Store : Store Frame := (Core.init (bumpCellProg 10)).store
  have hstep : Core.step (bumpCellProg 10) (Core.init (bumpCellProg 10)) =
      .next { tm := .cell (.int 10) (.var 0) (.ret (.var 1))
              env := [.clo 0 []]
              stack := []
              store := s0Store } := by
    simp [s0Store, Core.step, Core.init, bumpCellProg, Rhs.eval, evalAtoms]
  obtain ⟨S', hext, hs1⟩ := fullSeqStateOk_preserved hchk rfl hs0 (by simp [Core.init, memBase]) hnf hstep
  exact ⟨_, S', hstep, hext, hs1, hs1.labelsLiveFull, hs1.cellsLiveFull, hs1.borrowRespected⟩

/-- **Non-vacuity 8 (safe `Tm.host` I/O program verified under `Core.stepIO`):**
    Concrete program exercising all 4 safe host ops (`1` readInt, `0` writeVal, `21` writeChar,
    `22` flushLine) that passes `checkProgram` and `checkUseProgram`, satisfies `¬ FaultIO`,
    and halts cleanly under `Core.stepIO` with the expected value and `world.output`. -/
def ioEchoCtx : Ctx :=
  { data := #[{ ctors := [⟨0, [.int, .int]⟩], useCap := .dup }]
    ops := #[]
    fns := #[]
    mainRet := .int
    mainEff := [] }

def ioEchoProg : Core.Program :=
  { fns := #[]
    main :=
      .host 1 []
        (.let_ (.place ⟨0, [1]⟩)
          (.host 0 [.var 1]
            (.host 21 [.int 65]
              (.host 22 []
                (.ret (.var 1)))))) }

theorem non_vacuous_host_io :
    checkProgram ioEchoCtx ioEchoProg = true ∧
    checkUseProgram ioEchoCtx 4 ioEchoProg = true ∧
    ¬ FaultIO ioEchoProg (Core.initIO ioEchoProg [42]).state ∧
    Machine.run (Core.stepIO ioEchoProg) 6 (Core.initIO ioEchoProg [42]) =
      .halt { value := .int 42
              world := { input := []
                         output := [.int 42, .data textLineTag [.int 65]]
                         heap := []
                         line := []
                         names := #[] } } := by
  have hchk : checkProgram ioEchoCtx ioEchoProg = true := by
    simp [ioEchoCtx, ioEchoProg, checkProgram, checkCtx, checkDrops, checkTm,
      inferSafeHost, inferRhs, inferPlace, inferAtom, followTy,
      Ctx.ctorByTag, Ctx.ctorByTag.go, Ctx.intPairData?, Ctx.intPairData?.go, Ctx.data?]
  have huse : checkUseProgram ioEchoCtx 4 ioEchoProg = true := by
    rw [checkUseProgram, hchk]
    have hos : checkOneShotCtx ioEchoCtx 4 = true := rfl
    rw [hos]
    simp [ioEchoCtx, ioEchoProg, checkUseTm, checkVarMaxUses, checkBindMinUse,
      checkHostArgUse, inferSafeHost, inferRhs, inferPlace, inferAtom, followTy,
      maxUsesTm, minUsesTm, varCountRhs, varCountPlace, varCountAtoms, varCountAtom,
      Ctx.intPairData?, Ctx.intPairData?.go, Ctx.data?, Ctx.useOf,
      UseClass.mayCopy, UseClass.mustUse, UseClass.meet, UseClass.meetAll,
      List.range_succ]
  refine ⟨hchk, huse, ?_, ?_⟩
  · intro hf
    cases hf with
    | prim htm _ _ => simp [Core.initIO, Core.init, ioEchoProg] at htm
    | oom h => simp [Core.initIO, Core.init, memBase] at h
    | contUsed _ hcal _ _ => simp [Core.initIO, Core.init, ioEchoProg, activeContCallee] at hcal
    | deadLabel _ hcal _ _ => simp [Core.initIO, Core.init, ioEchoProg, activeLabelCallee] at hcal
    | deadCell htm _ _ => simp [Core.initIO, Core.init, ioEchoProg] at htm
  · simp [Machine.run, Step.bind, Core.stepIO, Core.lift, Core.step, Core.initIO, Core.init,
      ioEchoProg, evalAtoms, Atom.eval, Host.call, Rhs.eval, Place.eval, Value.follow, deliver]

/-- info: 'Glorious.Formal.Audit.non_vacuous_full_seq_multi_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms non_vacuous_full_seq_multi_step

/-- info: 'Glorious.Formal.Audit.non_vacuous_host_io' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms non_vacuous_host_io

/-! ## Part 3: LeakFix4 Mechanical Positive & Negative Witnesses -/

/-- Context for LeakFix4 #1 (`let g = m.f` copying a non-`dup` callable out of `&mut`):
    - `fn 0`: a heap-env / linear callable `() -> Int` (`use := .linear, threadSafe := false`).
    - `fn 1`: a cell thunk `(&mut[var 0] (fn [] Int [] .linear false)) -> Int` attempting
      `MemOp.load` to copy the callable out of the mutable cell. -/
def loadCallableCtx : Ctx :=
  { data := #[]
    ops := #[]
    fns := #[
      { params := [], caps := [], ret := .int, eff := [], use := .linear, threadSafe := false },
      { params := [.ref true (.var 0) (.fn [] .int [] .linear false)], caps := [],
        ret := .int, eff := [], use := .dup, threadSafe := true }
    ]
    mainRet := .int
    mainEff := [] }

/-- Concrete Core program trying to `MemOp.load` a linear/heap-env closure out of a `&mut` cell. -/
def loadCallableProg : Core.Program :=
  let cloFn : Core.Fn :=
    { clauses := [{ pats := [], body := .ret (.int 7) }] }
  let loadThunk : Core.Fn :=
    { clauses :=
        [{ pats := [.wild]
           body := .mem .load [.var 0] (.tail (.var 1) []) }] }
  { fns := #[cloFn, loadThunk]
    main :=
      .let_ (.closure 0 [])
        (.let_ (.closure 1 [])
          (.cell (.var 0) (.var 1) (.ret (.var 2)))) }

/-- **LeakFix4 #1 Negative Witness (`leakfix4_load_callable_refused`):**
    `loadCallableProg` is well-typed at Layer 1 (`checkProgram = true`), yet Layer 2A
    (`checkUseProgram = false`) refuses it because `MemOp.load` requires a `UseClass.dup` referent. -/
theorem leakfix4_load_callable_refused :
    checkProgram loadCallableCtx loadCallableProg = true ∧
    checkUseProgram loadCallableCtx 4 loadCallableProg = false := by
  have hchk : checkProgram loadCallableCtx loadCallableProg = true := by
    rw [checkProgram]
    have hctx : checkCtx loadCallableCtx = true := rfl
    rw [hctx]
    simp [loadCallableCtx, loadCallableProg, checkFn, checkFnClauses, checkTm, checkDrops,
      checkPats, checkPat, coversBool, rowIrrefutable, isIrrefutable,
      inferRhs, inferAtoms, inferAtom, inferSafeMem, Ctx.fn?, Row.leBool, List.range_succ]
  have huse : checkUseProgram loadCallableCtx 4 loadCallableProg = false := by
    rw [checkUseProgram, hchk]
    have hos : checkOneShotCtx loadCallableCtx 4 = true := rfl
    rw [hos]
    simp [loadCallableCtx, loadCallableProg, checkUseFnClauses, checkUseTm,
      checkVarMaxUses, checkBindMinUse, checkBindMinUses, checkPats, checkPat,
      maxUsesTm, minUsesTm, varCountMem, varCountAtom, varCountAtoms, patBinds,
      inferSafeMem, inferAtom, Ctx.useOf, UseClass.mayCopy, UseClass.mustUse,
      List.range_succ]
  exact ⟨hchk, huse⟩

/-- Context for LeakFix4 #2 (`is` / `case` over `Result<Int, LinRes>`):
    - `data 0`: `LinRes { MkLin(Int) [tag 1] }` with `useCap := .linear` (`[1, 1]`).
    - `data 1`: `Result { Ok(Int) [tag 2], Err(LinRes) [tag 3] }` (structurally `.linear` via `Err`).
    - `fn 0` (`consumeLin`): `(LinRes) -> Unit`, destructuring and consuming `LinRes`.
    - `fn 1` (`handleResult`): `(Result) -> Int`, matching `Result` with `Tm.caseTail`. -/
def resultLinearCtx : Ctx :=
  { data := #[
      { ctors := [⟨1, [.int]⟩], useCap := .linear },
      { ctors := [⟨2, [.int]⟩, ⟨3, [.data 0]⟩], useCap := .dup }
    ]
    ops := #[]
    fns := #[
      { params := [.data 0], caps := [], ret := .unit, eff := [], use := .dup, threadSafe := true },
      { params := [.data 1], caps := [], ret := .int, eff := [], use := .dup, threadSafe := true }
    ]
    mainRet := .int
    mainEff := [] }

private def consumeLinFn : Core.Fn :=
  { clauses :=
      [{ pats := [.ctor 1 [.bind]]
         body := .let_ (.construct 0 []) (.ret (.var 2)) }] }

private def resultLinearMain : Tm :=
  .let_ (.construct 1 [.int 42])
    (.let_ (.construct 3 [.var 0])
      (.let_ (.closure 1 [])
        (.tail (.var 2) [.var 1])))

/-- Buggy Core program where the `Err(e)` clause binds a `UseClass.linear` payload and forgets
    to consume/drop it. -/
def isClauseDropRefusedProg : Core.Program :=
  let handleResultFn : Core.Fn :=
    { clauses :=
        [{ pats := [.wild]
           body :=
             .caseTail [.var 0]
               [ { pats := [.ctor 2 [.bind]], body := .ret (.var 1) },
                 { pats := [.ctor 3 [.bind]], body := .ret (.int 0) } ] }] }
  { fns := #[consumeLinFn, handleResultFn]
    main := resultLinearMain }

/-- Buggy Core program where an `is` `_` wildcard fallback clause silently drops a
    `UseClass.linear` `Result<Int, LinRes>` scrutinee. -/
def isClauseWildRefusedProg : Core.Program :=
  let handleResultFn : Core.Fn :=
    { clauses :=
        [{ pats := [.wild]
           body :=
             .caseTail [.var 0]
               [ { pats := [.ctor 2 [.bind]], body := .ret (.var 1) },
                 { pats := [.wild], body := .ret (.int 0) } ] }] }
  { fns := #[consumeLinFn, handleResultFn]
    main := resultLinearMain }

/-- Fixed Core program where the `Err(e)` clause properly consumes/drops the `UseClass.linear`
    payload via `consumeLin(e)` before returning `0`. -/
def isClauseHandledProg : Core.Program :=
  let handleResultFn : Core.Fn :=
    { clauses :=
        [{ pats := [.wild]
           body :=
             .caseTail [.var 0]
               [ { pats := [.ctor 2 [.bind]], body := .ret (.var 1) },
                 { pats := [.ctor 3 [.bind]],
                   body :=
                     .let_ (.closure 0 [])
                       (.call (.var 2) [.var 1]
                         (.ret (.int 0))) } ] }] }
  { fns := #[consumeLinFn, handleResultFn]
    main := resultLinearMain }

/-- **LeakFix4 #2 Negative Witness A (`leakfix4_is_clause_drop_refused`):**
    `isClauseDropRefusedProg` is well-typed & exhaustive at Layer 1 (`checkProgram = true`),
    yet Layer 2A (`checkUseProgram = false`) refuses it because the `Err(e)` clause forgets
    to consume/drop its `UseClass.linear` payload `e`. -/
theorem leakfix4_is_clause_drop_refused :
    checkProgram resultLinearCtx isClauseDropRefusedProg = true ∧
    checkUseProgram resultLinearCtx 4 isClauseDropRefusedProg = false := by
  have hchk : checkProgram resultLinearCtx isClauseDropRefusedProg = true := by
    simp [resultLinearCtx, isClauseDropRefusedProg, consumeLinFn, resultLinearMain,
      checkProgram, checkCtx, checkFn, checkFnClauses, checkTm, checkCaseClauses, checkDrops,
      checkPats, checkPat, coversBool, rowIrrefutable, isIrrefutable,
      inferRhs, inferAtoms, inferAtom, Ctx.ctorByTag, Ctx.ctorByTag.go,
      Ctx.data?, Ctx.fn?, Row.leBool, List.range_succ]
  have huse : checkUseProgram resultLinearCtx 4 isClauseDropRefusedProg = false := by
    rw [checkUseProgram, hchk]
    have hos : checkOneShotCtx resultLinearCtx 4 = true := rfl
    rw [hos]
    simp [resultLinearCtx, isClauseDropRefusedProg, consumeLinFn, resultLinearMain,
      checkUseFnClauses, checkUseTm, checkUseCaseClauses,
      checkVarMaxUses, checkBindMinUse, checkBindMinUses,
      checkPatNoLinearDrop, checkPatsNoLinearDrop, checkPats, checkPat,
      maxUsesTm, maxUsesClauses, minUsesTm, minUsesClauses,
      varCountRhs, varCountAtoms, varCountAtom, patBinds, patsBind,
      inferRhs, inferAtoms, inferAtom, Ctx.ctorByTag, Ctx.ctorByTag.go,
      Ctx.data?, Ctx.fn?, Ctx.useOf,
      UseClass.mayCopy, UseClass.mustUse, UseClass.meet, UseClass.meetAll,
      List.range_succ]
  exact ⟨hchk, huse⟩

/-- **LeakFix4 #2 Negative Witness B (`leakfix4_is_wild_drop_refused`):**
    `isClauseWildRefusedProg` is well-typed & exhaustive at Layer 1 (`checkProgram = true`),
    yet Layer 2A (`checkUseProgram = false`) refuses it because the `_` fallback clause
    silently discards the `UseClass.linear` `Result` value. -/
theorem leakfix4_is_wild_drop_refused :
    checkProgram resultLinearCtx isClauseWildRefusedProg = true ∧
    checkUseProgram resultLinearCtx 4 isClauseWildRefusedProg = false := by
  have hchk : checkProgram resultLinearCtx isClauseWildRefusedProg = true := by
    simp [resultLinearCtx, isClauseWildRefusedProg, consumeLinFn, resultLinearMain,
      checkProgram, checkCtx, checkFn, checkFnClauses, checkTm, checkCaseClauses, checkDrops,
      checkPats, checkPat, coversBool, rowIrrefutable, isIrrefutable,
      inferRhs, inferAtoms, inferAtom, Ctx.ctorByTag, Ctx.ctorByTag.go,
      Ctx.data?, Ctx.fn?, Row.leBool, List.range_succ]
  have huse : checkUseProgram resultLinearCtx 4 isClauseWildRefusedProg = false := by
    rw [checkUseProgram, hchk]
    have hos : checkOneShotCtx resultLinearCtx 4 = true := rfl
    rw [hos]
    simp [resultLinearCtx, isClauseWildRefusedProg, consumeLinFn, resultLinearMain,
      checkUseFnClauses, checkUseTm, checkUseCaseClauses,
      checkVarMaxUses, checkBindMinUse, checkBindMinUses,
      checkPatNoLinearDrop, checkPatsNoLinearDrop, checkPats, checkPat,
      maxUsesTm, maxUsesClauses, minUsesTm, minUsesClauses,
      varCountRhs, varCountAtoms, varCountAtom, patBinds, patsBind,
      inferRhs, inferAtoms, inferAtom, Ctx.ctorByTag, Ctx.ctorByTag.go,
      Ctx.data?, Ctx.fn?, Ctx.useOf,
      UseClass.mayCopy, UseClass.mayDrop, UseClass.mustUse, UseClass.meet, UseClass.meetAll,
      List.range_succ]
  exact ⟨hchk, huse⟩

/-- **LeakFix4 #2 Positive Witness (`leakfix4_is_clause_handled_accepted`):**
    When the `Err(e)` clause properly consumes/drops its `UseClass.linear` payload `e`,
    BOTH Layer 1 (`checkProgram = true`) and Layer 2A (`checkUseProgram = true`) accept it! -/
theorem leakfix4_is_clause_handled_accepted :
    checkProgram resultLinearCtx isClauseHandledProg = true ∧
    checkUseProgram resultLinearCtx 4 isClauseHandledProg = true := by
  have hchk : checkProgram resultLinearCtx isClauseHandledProg = true := by
    simp [resultLinearCtx, isClauseHandledProg, consumeLinFn, resultLinearMain,
      checkProgram, checkCtx, checkFn, checkFnClauses, checkTm, checkCaseClauses, checkDrops,
      checkPats, checkPat, coversBool, rowIrrefutable, isIrrefutable,
      inferRhs, inferAtoms, inferAtom, Ctx.ctorByTag, Ctx.ctorByTag.go,
      Ctx.data?, Ctx.fn?, Row.leBool, List.range_succ]
  have huse : checkUseProgram resultLinearCtx 4 isClauseHandledProg = true := by
    rw [checkUseProgram, hchk]
    have hos : checkOneShotCtx resultLinearCtx 4 = true := rfl
    rw [hos]
    simp [resultLinearCtx, isClauseHandledProg, consumeLinFn, resultLinearMain,
      checkUseFnClauses, checkUseTm, checkUseCaseClauses,
      checkVarMaxUses, checkBindMinUse, checkBindMinUses,
      checkPatNoLinearDrop, checkPatsNoLinearDrop, checkPats, checkPat,
      maxUsesTm, maxUsesClauses, minUsesTm, minUsesClauses,
      varCountRhs, varCountAtoms, varCountAtom, patBinds, patsBind,
      inferRhs, inferAtoms, inferAtom, Ctx.ctorByTag, Ctx.ctorByTag.go,
      Ctx.data?, Ctx.fn?, Ctx.useOf,
      UseClass.mayCopy, UseClass.mustUse, UseClass.meet, UseClass.meetAll,
      List.range_succ]
  exact ⟨hchk, huse⟩

/-- info: 'Glorious.Formal.Audit.leakfix4_load_callable_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms leakfix4_load_callable_refused

/-- info: 'Glorious.Formal.Audit.leakfix4_is_clause_drop_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leakfix4_is_clause_drop_refused

/-- info: 'Glorious.Formal.Audit.leakfix4_is_wild_drop_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leakfix4_is_wild_drop_refused

/-- info: 'Glorious.Formal.Audit.leakfix4_is_clause_handled_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leakfix4_is_clause_handled_accepted

/-! ## Part 4: Byte-Laid `Tm.cellL` / `Tm.cellTailL` Axiom Audit & Non-Vacuity Witnesses -/

/-- info: 'Glorious.Formal.lay_read_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lay_read_ok

/-- info: 'Glorious.Formal.lay_write_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lay_write_ok

/-- info: 'Glorious.Formal.followLay_write_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms followLay_write_preserves

/-- info: 'Glorious.Formal.StoreOk.allocLaid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StoreOk.allocLaid

/-- info: 'Glorious.Formal.StoreOk.releaseLaid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StoreOk.releaseLaid

/-- info: 'Glorious.Formal.extractLaid_deliver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extractLaid_deliver

/-- info: 'Glorious.Formal.extractLaid_init_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extractLaid_init_sound

/-- info: 'Glorious.Formal.bumpCellLProg_regions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bumpCellLProg_regions

/-- info: 'Glorious.Formal.bumpCellLProg_10_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bumpCellLProg_10_extract

/-- info: 'Glorious.Formal.pairCellTailLProg_regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pairCellTailLProg_regions

/-- info: 'Glorious.Formal.pairCellTailLProg_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pairCellTailLProg_extract

/-- **Non-vacuity 9 (`Tm.cellL` + `loadL` + `storeL` end-to-end witness):**
    `bumpCellLProg 10` passes `checkProgram = true ∧ checkUseProgram = true ∧ checkRegionsProgram = true`,
    steps from `Core.init` into `Tm.cellL`, genuinely steps `Tm.cellL` itself (allocating the
    byte-laid cell and entering `bumpFn` with `FullSeqStateOk`, `LabelsLiveFull`, `CellsLiveFull`,
    `BorrowRespected`, and `ContUnique` preserved), and runs to `.halt (.int 11)`! -/
theorem non_vacuous_cellL_full_seq :
    checkProgram bumpCellLCtx (bumpCellLProg 10) = true ∧
    checkUseProgram bumpCellLCtx 4 (bumpCellLProg 10) = true ∧
    checkRegionsProgram bumpCellLCtx 4 (bumpCellLProg 10) = true ∧
    (∃ s1 s2 S1 S2,
      Core.step (bumpCellLProg 10) (Core.init (bumpCellLProg 10)) = .next s1 ∧
      s1.tm = .cellL i64Laid (.int 10) (.var 0) (.ret (.var 1)) ∧
      Core.step (bumpCellLProg 10) s1 = .next s2 ∧
      StoreTy.empty.Extends S1 ∧ S1.Extends S2 ∧
      FullSeqStateOk bumpCellLCtx 4 S2 s2 ∧
      ContUnique s2 ∧ LabelsLiveFull s2 ∧ CellsLiveFull s2 ∧ BorrowRespected bumpCellLCtx S2 s2) ∧
    (∃ k : Nat, Machine.run (Core.step (bumpCellLProg 10)) k (Core.init (bumpCellLProg 10)) = .halt (.int 11)) := by
  have hrgn := bumpCellLProg_regions 10
  have huse : checkUseProgram bumpCellLCtx 4 (bumpCellLProg 10) = true := by
    simp only [checkRegionsProgram, Bool.and_eq_true] at hrgn; exact hrgn.1.1.1
  have hchk : checkProgram bumpCellLCtx (bumpCellLProg 10) = true := by
    simp only [checkUseProgram, Bool.and_eq_true] at huse; exact huse.1.1.1
  have hs0 := fullSeqStateOk_init hrgn
  have hnf0 : ¬ OnlyPrimFault (Core.init (bumpCellLProg 10)) := by
    rintro ⟨_, _, _, _, htm, _, _⟩
    simp [Core.init, bumpCellLProg] at htm
  let s1 : Core.State :=
    { tm := .cellL i64Laid (.int 10) (.var 0) (.ret (.var 1))
      env := [.clo 0 []]
      stack := []
      store := (Core.init (bumpCellLProg 10)).store }
  have hstep1 : Core.step (bumpCellLProg 10) (Core.init (bumpCellLProg 10)) = .next s1 := by
    simp [s1, Core.step, Core.init, bumpCellLProg, Rhs.eval, evalAtoms]
  obtain ⟨S1, hext1, hs1⟩ :=
    fullSeqStateOk_preserved hrgn rfl hs0 (by simp [Core.init, memBase]) hnf0 hstep1
  have hnf1 : ¬ OnlyPrimFault s1 := by
    rintro ⟨_, _, _, _, htm, _, _⟩
    simp [s1] at htm
  have hstep1_res := step_preserves_fullSeqStateOk hrgn rfl hs1 (by simp [s1, Core.init, memBase])
  rcases hstep1_res with hprim | hres
  · exact absurd hprim hnf1
  · cases hstep2 : Core.step (bumpCellLProg 10) s1 with
    | stuck => rw [hstep2] at hres; exact False.elim hres
    | halt v =>
      -- `Tm.cellL` invokes `bumpFn` (which starts with `Tm.mem (.loadL ...)`), so it takes `.next`, never `.halt`!
      exfalso
      simp only [Core.step, s1, Atom.eval] at hstep2
      cases hall : (Core.init (bumpCellLProg 10)).store.allocLaid i64Laid (.int 10) with
      | none => rw [hall] at hstep2; simp at hstep2
      | some res =>
        rcases res with ⟨a, st'⟩
        rw [hall] at hstep2
        simp [evalScope, Atom.eval, apply, callFn, invoke, bumpCellLProg, selectClause,
          Pat.matchVals, Pat.matchVal] at hstep2
    | next s2 =>
      rw [hstep2] at hres
      obtain ⟨S2, hext2, hs2⟩ := hres
      exact ⟨hchk, huse, hrgn,
        ⟨s1, s2, S1, S2, hstep1, rfl, hstep2, hext1, hext2, hs2,
          hs2.contUnique, hs2.labelsLiveFull, hs2.cellsLiveFull, hs2.borrowRespected⟩,
        bumpCellLProg_10_extract⟩

/-- **Non-vacuity 10 (`Tm.cellTailL` + `focusL` + `swapL` + `loadL` + `tagL` end-to-end witness):**
    `pairCellTailLProg` passes `checkProgram = true ∧ checkUseProgram = true ∧ checkRegionsProgram = true`,
    steps from `Core.init` into `Tm.cellTailL`, genuinely steps `Tm.cellTailL` itself (allocating the
    16-byte `Pair` struct and entering `pairFn` with `FullSeqStateOk`, `LabelsLiveFull`, `CellsLiveFull`,
    `BorrowRespected`, and `ContUnique` preserved), and runs to `.halt (.int 42)`! -/
theorem non_vacuous_cellTailL_full_seq :
    checkProgram pairCellTailLCtx pairCellTailLProg = true ∧
    checkUseProgram pairCellTailLCtx 4 pairCellTailLProg = true ∧
    checkRegionsProgram pairCellTailLCtx 4 pairCellTailLProg = true ∧
    (∃ s1 s2 s3 S1 S2 S3,
      Core.step pairCellTailLProg (Core.init pairCellTailLProg) = .next s1 ∧
      Core.step pairCellTailLProg s1 = .next s2 ∧
      s2.tm = .cellTailL pairLaid (.var 0) (.var 1) ∧
      Core.step pairCellTailLProg s2 = .next s3 ∧
      StoreTy.empty.Extends S1 ∧ S1.Extends S2 ∧ S2.Extends S3 ∧
      FullSeqStateOk pairCellTailLCtx 4 S3 s3 ∧
      ContUnique s3 ∧ LabelsLiveFull s3 ∧ CellsLiveFull s3 ∧ BorrowRespected pairCellTailLCtx S3 s3) ∧
    (∃ k : Nat, Machine.run (Core.step pairCellTailLProg) k (Core.init pairCellTailLProg) = .halt (.int 42)) := by
  have hrgn := pairCellTailLProg_regions
  have huse : checkUseProgram pairCellTailLCtx 4 pairCellTailLProg = true := by
    simp only [checkRegionsProgram, Bool.and_eq_true] at hrgn; exact hrgn.1.1.1
  have hchk : checkProgram pairCellTailLCtx pairCellTailLProg = true := by
    simp only [checkUseProgram, Bool.and_eq_true] at huse; exact huse.1.1.1
  have hs0 := fullSeqStateOk_init hrgn
  have hnf0 : ¬ OnlyPrimFault (Core.init pairCellTailLProg) := by
    rintro ⟨_, _, _, _, htm, _, _⟩
    simp [Core.init, pairCellTailLProg] at htm
  let s1 : Core.State :=
    { tm := .let_ (.closure 0 []) (.cellTailL pairLaid (.var 0) (.var 1))
      env := [.data 1 [.int 10, .int 20]]
      stack := []
      store := (Core.init pairCellTailLProg).store }
  have hstep1 : Core.step pairCellTailLProg (Core.init pairCellTailLProg) = .next s1 := by
    simp [s1, Core.step, Core.init, pairCellTailLProg, Rhs.eval, evalAtoms, Atom.eval]
  obtain ⟨S1, hext1, hs1⟩ :=
    fullSeqStateOk_preserved hrgn rfl hs0 (by simp [Core.init, memBase]) hnf0 hstep1
  have hnf1 : ¬ OnlyPrimFault s1 := by
    rintro ⟨_, _, _, _, htm, _, _⟩
    simp [s1] at htm
  let s2 : Core.State :=
    { tm := .cellTailL pairLaid (.var 0) (.var 1)
      env := [.data 1 [.int 10, .int 20], .clo 0 []]
      stack := []
      store := (Core.init pairCellTailLProg).store }
  have hstep2 : Core.step pairCellTailLProg s1 = .next s2 := by
    simp [s1, s2, Core.step, Rhs.eval, evalAtoms]
  obtain ⟨S2, hext2, hs2⟩ :=
    fullSeqStateOk_preserved hrgn rfl hs1 (by simp [s1, Core.init, memBase]) hnf1 hstep2
  have hnf2 : ¬ OnlyPrimFault s2 := by
    rintro ⟨_, _, _, _, htm, _, _⟩
    simp [s2] at htm
  have hstep2_res := step_preserves_fullSeqStateOk hrgn rfl hs2 (by simp [s2, Core.init, memBase])
  rcases hstep2_res with hprim | hres
  · exact absurd hprim hnf2
  · cases hstep3 : Core.step pairCellTailLProg s2 with
    | stuck => rw [hstep3] at hres; exact False.elim hres
    | halt v =>
      exfalso
      simp only [Core.step, s2, Atom.eval, List.getElem?_cons_zero] at hstep3
      cases hall : (Core.init pairCellTailLProg).store.allocLaid pairLaid (.data 1 [.int 10, .int 20]) with
      | none => rw [hall] at hstep3; simp at hstep3
      | some res =>
        rcases res with ⟨a, st'⟩
        rw [hall] at hstep3
        simp [evalScope, Atom.eval, apply, callFn, invoke, pairCellTailLProg, selectClause,
          Pat.matchVals, Pat.matchVal] at hstep3
    | next s3 =>
      rw [hstep3] at hres
      obtain ⟨S3, hext3, hs3⟩ := hres
      exact ⟨hchk, huse, hrgn,
        ⟨s1, s2, s3, S1, S2, S3, hstep1, hstep2, rfl, hstep3, hext1, hext2, hext3, hs3,
          hs3.contUnique, hs3.labelsLiveFull, hs3.cellsLiveFull, hs3.borrowRespected⟩,
        pairCellTailLProg_extract⟩

/-- info: 'Glorious.Formal.Audit.non_vacuous_cellL_full_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms non_vacuous_cellL_full_seq

/-- info: 'Glorious.Formal.Audit.non_vacuous_cellTailL_full_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms non_vacuous_cellTailL_full_seq

end Glorious.Formal.Audit
