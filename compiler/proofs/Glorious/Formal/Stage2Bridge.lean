module

public import Glorious.Formal.Examples

/-!
# Phase 4: Stage 2 Core Validator Refinement Bridge (`Stage2Bridge`)

Defines `stage2CoreCheck`, a **Lean executable specification/model** of Stage 2's standalone
Glorious validator (`compiler/stage2/formal/core_check.glorious`), and proves that this Lean model
refines `checkProgram` and implies whole-program soundness and safety.

Note: `stage2CoreCheck_refines` proves refinement of this Lean specification relative to
`checkProgram`; it is **not** a formal equivalence proof against the `.glorious` source file
`compiler/stage2/formal/core_check.glorious` itself.

- `checkThreadSafeCaps`: verifies every closure marked `sig.threadSafe = true` only captures
  `ThreadSafe` types (`docs/parallelism-design.md` §1).
- `stage2CoreCheck`: conservative, strict whole-program validator specification combining:
  1. `checkCtx` (global constructor uniqueness, tag 0 reserved for `()`),
  2. `checkOneShotCtx` (one-shot resumptive ops, `dup` aggregate/closure discipline),
  3. `checkThreadSafeCaps` (`ThreadSafe` closure captures),
  4. `checkFn` for every top-level function,
  5. `checkDrops` for closure drop destructors, and
  6. `checkTm` for `p.main`.

Main Theorems (zero `sorry`):
- `stage2CoreCheck_refines`: `stage2CoreCheck ctx p = true → checkProgram ctx p = true`
- `stage2CoreCheck_oneShot`: `stage2CoreCheck ctx p = true → ctx.OneShotUseOk ctx.fuel`
- `stage2CoreCheck_threadSafeCaps`: `stage2CoreCheck ctx p = true → ctx.ThreadSafeCapsOk ctx.fuel`
- `stage2CoreCheck_sound`: `stage2CoreCheck ctx p = true → ProgramOk ctx p`
- `stage2CoreCheck_safety`: `stage2CoreCheck ctx p = true → ctx.mainEff = [] → n < memBase →`
  multi-step `core_init_safety`.
-/

@[expose] public section

namespace Glorious.Formal

open Glorious Core

/-! ## `ThreadSafe` closure capture invariant (`ThreadSafeCapsOk`) -/

/-- Declarative `ThreadSafe` closure-capture well-formedness:
    every function signature marked `sig.threadSafe = true` captures only `ThreadSafe` types. -/
def Ctx.ThreadSafeCapsOk (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ fn sig ct,
    ctx.fn? fn = some sig →
    sig.threadSafe = true →
    ct ∈ sig.caps →
    ctx.threadSafeOf fuel ct = true

/-- Decidable Lean specification modeling `check_thread_safe_caps` in `compiler/stage2/formal/core_check.glorious`. -/
def checkThreadSafeCaps (ctx : Ctx) (fuel : Nat) : Bool :=
  ctx.fns.toList.all fun sig =>
    if sig.threadSafe then sig.caps.all (fun ct => ctx.threadSafeOf fuel ct) else true

/-- Soundness of `checkThreadSafeCaps`. -/
theorem checkThreadSafeCaps_sound {ctx : Ctx} {fuel : Nat}
    (h : checkThreadSafeCaps ctx fuel = true) : ctx.ThreadSafeCapsOk fuel := by
  intro fn sig ct hfn hts hct
  unfold checkThreadSafeCaps at h
  rw [List.all_eq_true] at h
  unfold Ctx.fn? at hfn
  have hmem : sig ∈ ctx.fns.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn)
  have h1 := h sig hmem
  simp only [hts, ↓reduceIte, List.all_eq_true] at h1
  exact h1 ct hct

/-! ## Stage 2 Core Validator Executable Specification (`stage2CoreCheck`) -/

/-- Lean executable specification modeling `check_program` in `compiler/stage2/formal/core_check.glorious`.
    Strengthens Layer-1 `checkProgram` with `checkOneShotCtx` and `checkThreadSafeCaps`.
    This is a Lean-side specification; formal equivalence with the `.glorious` source file itself
    is not proved here. -/
def stage2CoreCheck (ctx : Ctx) (p : Core.Program) : Bool :=
  checkCtx ctx &&
  checkOneShotCtx ctx ctx.fuel &&
  checkThreadSafeCaps ctx ctx.fuel &&
  p.fns.size == ctx.fns.size &&
  (List.range p.fns.size).all (fun i =>
    match p.fns[i]?, ctx.fns[i]? with
    | some F, some sig => checkFn ctx F sig
    | _, _ => false) &&
  checkDrops ctx p.drops &&
  checkTm ctx [] p.main ctx.mainRet ctx.mainEff

/-! ## Refinement, Soundness, and End-to-End Safety Theorems -/

/-- **Model Refinement Theorem (`stage2CoreCheck_refines`)**:
    Every program accepted by the Lean validator specification `stage2CoreCheck` is accepted by
    the Layer-1 reference validator `checkProgram`. -/
theorem stage2CoreCheck_refines {ctx : Ctx} {p : Core.Program}
    (h : stage2CoreCheck ctx p = true) : checkProgram ctx p = true := by
  simp only [stage2CoreCheck, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hctx, _⟩, _⟩, hlen⟩, hfns⟩, hdrops⟩, hmain⟩
  simp only [checkProgram, Bool.and_eq_true]
  exact ⟨⟨⟨⟨hctx, hlen⟩, hfns⟩, hdrops⟩, hmain⟩

/-- The `stage2CoreCheck` specification guarantees `Ctx.OneShotUseOk` (one-shot resumptions & `dup` discipline). -/
theorem stage2CoreCheck_oneShot {ctx : Ctx} {p : Core.Program}
    (h : stage2CoreCheck ctx p = true) : ctx.OneShotUseOk ctx.fuel := by
  simp only [stage2CoreCheck, Bool.and_eq_true] at h
  exact checkOneShotCtx_sound h.1.1.1.1.1.2

/-- The `stage2CoreCheck` specification guarantees `Ctx.ThreadSafeCapsOk` (`ThreadSafe` closure captures). -/
theorem stage2CoreCheck_threadSafeCaps {ctx : Ctx} {p : Core.Program}
    (h : stage2CoreCheck ctx p = true) : ctx.ThreadSafeCapsOk ctx.fuel := by
  simp only [stage2CoreCheck, Bool.and_eq_true] at h
  exact checkThreadSafeCaps_sound h.1.1.1.1.2

/-- **Soundness Theorem (`stage2CoreCheck_sound`)**:
    Every program accepted by `stage2CoreCheck` satisfies declarative whole-program typing `ProgramOk`. -/
theorem stage2CoreCheck_sound {ctx : Ctx} {p : Core.Program}
    (h : stage2CoreCheck ctx p = true) : ProgramOk ctx p :=
  checkProgram_sound (stage2CoreCheck_refines h)

/-- **End-to-End Safety Theorem (`stage2CoreCheck_safety`)**:
    Any program accepted by the Lean specification `stage2CoreCheck` (with pure `main`,
    `ctx.mainEff = []`, and `n < memBase`) satisfies multi-step `core_init_safety`. -/
theorem stage2CoreCheck_safety {ctx : Ctx} {p : Core.Program} {n : Nat}
    (h : stage2CoreCheck ctx p = true) (hmainEff : ctx.mainEff = []) (hn : n < memBase) :
    (∃ k < n, ∃ sBad SBad,
        Machine.run (Core.step p) k (Core.init p) = .next sBad ∧ StateOk ctx SBad sBad ∧ Fault p sBad) ∨
    match Machine.run (Core.step p) n (Core.init p) with
    | .next s' => ∃ S', StateOk ctx S' s'
    | .halt v => ∃ S', HasVal ctx S' v ctx.mainRet
    | .stuck => False :=
  checked_core_safety (stage2CoreCheck_refines h) hmainEff hn

/-! ## Hand-Constructed Examples Verified Through `stage2CoreCheck` -/

/-- Helper: lift `checkProgram`, `checkOneShotCtx`, and `checkThreadSafeCaps` to `stage2CoreCheck`. -/
theorem stage2CoreCheck_of_checkProgram {ctx : Ctx} {p : Core.Program}
    (h1 : checkProgram ctx p = true)
    (h2 : checkOneShotCtx ctx ctx.fuel = true)
    (h3 : checkThreadSafeCaps ctx ctx.fuel = true) :
    stage2CoreCheck ctx p = true := by
  simp only [checkProgram, Bool.and_eq_true] at h1
  rcases h1 with ⟨⟨⟨⟨hctx, hlen⟩, hfns⟩, hdrops⟩, hmain⟩
  simp only [stage2CoreCheck, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hctx, h2⟩, h3⟩, hlen⟩, hfns⟩, hdrops⟩, hmain⟩

theorem stage2_addDoubleProg_ok (a b : Int) :
    stage2CoreCheck addDoubleCtx (addDoubleProg a b) = true :=
  stage2CoreCheck_of_checkProgram (addDoubleProg_checked a b) rfl rfl

theorem stage2_optionUnwrapOrProg_ok (opt : Option Int) (d : Int) :
    stage2CoreCheck optionCtx (optionUnwrapOrProg opt d) = true :=
  stage2CoreCheck_of_checkProgram (optionUnwrapOrProg_checked opt d) rfl rfl

theorem stage2_bumpCellProg_ok (initVal : Int) :
    stage2CoreCheck bumpCellCtx (bumpCellProg initVal) = true := by
  have hreg := bumpCellProg_regions initVal
  simp only [checkRegionsProgram, Bool.and_eq_true] at hreg
  exact stage2CoreCheck_of_checkProgram (checkUseProgram_implies_checkProgram hreg.1.1.1).1 rfl rfl

theorem stage2_askHandlerProg_ok (answer : Int) :
    stage2CoreCheck askHandlerCtx (askHandlerProg answer) = true :=
  stage2CoreCheck_of_checkProgram
    (checkUseProgram_implies_checkProgram (askHandlerProg_use answer)).1 rfl rfl

end Glorious.Formal
