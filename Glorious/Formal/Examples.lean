module

public import Glorious.Formal.Extract

/-!
# Phase 4: Worked End-to-End Verified Glorious Core Programs

Four concrete, self-contained, **hand-constructed Core AST programs** (not compiler-emitted output),
used as end-to-end verification tests for `checkProgram`, `checkUseProgram`, `checkRegionsProgram`,
`extractPure`, `extractMutFn` / `extractMutCell`, and direct `Core.step` execution:

1. **Checked arithmetic (`addDoubleProg`)**: computes `(a + b) * 2` with 64-bit checked arithmetic.
2. **ADT pattern match (`optionUnwrapOrProg`)**: exhaustive match over `OptionInt` (`None` / `Some(Int)`).
3. **Mutable cell update (`bumpCellProg`)**: `Tm.cell` allocation, `load`, checked increment, `store`,
   re-`load`, verified with `checkRegionsProgram` (Layers 1 + 2A + 2B), `extractMutCell` (via
   `extractMutFn`), and `extractPure_init_sound`.
4. **One-shot effect handler (`askHandlerProg`)**: resumptive `ask` operation with `UseClass.affine`
   one-shot continuation, verified with `checkUseProgram`, `checkRegionsProgram`, and direct
   `Core.step` stepping.
-/

@[expose] public section

namespace Glorious.Formal

open Glorious Core

/-! ## Helper for checked 64-bit integer arithmetic -/

theorem fits64_of_bounds {n : Int}
    (hlo : -(2 ^ 63 : Int) ≤ n) (hhi : n < (2 ^ 63 : Int)) :
    fits n 64 = true := by
  have hpos : (64 : Int) > 0 := by decide
  simp only [fits, hpos, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hlo, hhi⟩

private theorem range2_all (f : Nat → Bool) : (List.range 2).all f = (f 0 && f 1) := by
  simp [List.range_succ]
private theorem range3_all (f : Nat → Bool) : (List.range 3).all f = (f 0 && f 1 && f 2) := by
  simp [List.range_succ, Bool.and_assoc]
private theorem range4_all (f : Nat → Bool) : (List.range 4).all f = (f 0 && f 1 && f 2 && f 3) := by
  simp [List.range_succ, Bool.and_assoc]
private theorem range5_all (f : Nat → Bool) : (List.range 5).all f = (f 0 && f 1 && f 2 && f 3 && f 4) := by
  simp [List.range_succ, Bool.and_assoc]

theorem intOp_add64_of_bounds {x y : Int}
    (hlo : -(2 ^ 63 : Int) ≤ x + y) (hhi : x + y < (2 ^ 63 : Int)) :
    IntOp.eval 64 .add x y = some (.int (x + y)) := by
  simp [IntOp.eval, decodeW, encodeW, fits64_of_bounds hlo hhi]

theorem intOp_mul64_of_bounds {x y : Int}
    (hlo : -(2 ^ 63 : Int) ≤ x * y) (hhi : x * y < (2 ^ 63 : Int)) :
    IntOp.eval 64 .mul x y = some (.int (x * y)) := by
  simp [IntOp.eval, decodeW, encodeW, fits64_of_bounds hlo hhi]

/-! ## Example 1: Checked Arithmetic (`addDoubleProg`) -/

/-- Context for `addDoubleProg`: one pure function `fn(Int, Int) -> Int`. -/
def addDoubleCtx : Ctx :=
  { data := #[]
    ops := #[]
    fns := #[{ params := [.int, .int], caps := [], ret := .int, eff := [], use := .dup, threadSafe := true }]
    mainRet := .int
    mainEff := [] }

/-- Hand-constructed Core AST program computing `(a + b) * 2` via checked 64-bit addition and multiplication. -/
def addDoubleProg (a b : Int) : Core.Program :=
  let addDoubleFn : Core.Fn :=
    { clauses :=
        [{ pats := [.wild, .wild]
           body :=
             .let_ (.prim (.int .add 64) [.var 0, .var 1])
               (.let_ (.prim (.int .mul 64) [.var 2, .int 2])
                 (.ret (.var 3))) }] }
  { fns := #[addDoubleFn]
    main := .let_ (.closure 0 []) (.tail (.var 0) [.int a, .int b]) }

/-- Static Layer-1 validation of `addDoubleProg` for ALL `a, b : Int`. -/
theorem addDoubleProg_checked (a b : Int) :
    checkProgram addDoubleCtx (addDoubleProg a b) = true := by
  simp [addDoubleCtx, addDoubleProg, checkProgram, checkCtx, checkFn, checkFnClauses,
    checkTm, checkDrops, checkPats, checkPat, coversBool, rowIrrefutable, isIrrefutable,
    inferRhs, inferAtoms, inferAtom, primSig, Ctx.fn?, Row.leBool]

/-- Full sequential validation (Layers 1 + 2A + 2B) of `addDoubleProg`. -/
theorem addDoubleProg_regions (a b : Int) :
    checkRegionsProgram addDoubleCtx 4 (addDoubleProg a b) = true := by
  rw [checkRegionsProgram, checkUseProgram, addDoubleProg_checked a b]
  have hos : checkOneShotCtx addDoubleCtx 4 = true := rfl
  rw [hos]
  simp [addDoubleCtx, addDoubleProg, checkUseFnClauses, checkRegionsFnClauses,
    checkUseTm, checkRegionsTm, checkVarMaxUses, checkBindMinUse, checkBindMinUses,
    checkPatNoLinearDrop, checkPats, checkPat,
    inferRhs, inferAtoms, inferAtom, primSig, Ctx.fn?, Ctx.useOf,
    UseClass.mayCopy, UseClass.mustUse, range2_all, range3_all, range4_all]

/-- Functional correctness of `addDoubleProg` via `extractPure_init_sound`:
    for bounded 64-bit inputs `a, b`, `Core.init (addDoubleProg a b)` halts with `.int ((a + b) * 2)`. -/
theorem addDoubleProg_correct (a b : Int)
    (ha : -1000000000 ≤ a ∧ a ≤ 1000000000)
    (hb : -1000000000 ≤ b ∧ b ≤ 1000000000) :
    ∃ k : Nat, Machine.run (Core.step (addDoubleProg a b)) k (Core.init (addDoubleProg a b)) =
      .halt (.int ((a + b) * 2)) := by
  have hadd : IntOp.eval 64 .add a b = some (.int (a + b)) :=
    intOp_add64_of_bounds (by omega) (by omega)
  have hmul : IntOp.eval 64 .mul (a + b) 2 = some (.int ((a + b) * 2)) :=
    intOp_mul64_of_bounds (by omega) (by omega)
  apply extractPure_init_sound (fuel := 10)
  simp [extractPure, extractPureAt, addDoubleProg, Rhs.eval, evalAtoms, Atom.eval,
    evalCall, invoke, selectClause, Pat.matchVals, Pat.matchVal, Prim.eval, hadd, hmul]

/-! ## Example 2: ADT Pattern Match (`optionUnwrapOrProg`) -/

/-- Context for `optionUnwrapOrProg`:
    `data 0` is `enum OptionInt { None [tag 1], Some(Int) [tag 2] }`,
    `fn 0` is `unwrapOr : (OptionInt, Int) -> Int`. -/
def optionCtx : Ctx :=
  { data := #[{ ctors := [⟨1, []⟩, ⟨2, [.int]⟩], useCap := .dup }]
    ops := #[]
    fns := #[{ params := [.data 0, .int], caps := [], ret := .int, eff := [], use := .dup, threadSafe := true }]
    mainRet := .int
    mainEff := [] }

/-- Hand-constructed Core AST program constructing `OptionInt` (`None` or `Some(x)`) and calling exhaustive `unwrapOr`. -/
def optionUnwrapOrProg (opt : Option Int) (d : Int) : Core.Program :=
  let unwrapOrFn : Core.Fn :=
    { clauses :=
        [{ pats := [.wild, .wild]
           body :=
             .caseTail [.var 0]
               [ { pats := [.ctor 1 []], body := .ret (.var 1) },
                 { pats := [.ctor 2 [.bind]], body := .ret (.var 2) } ] }] }
  let buildRhs : Rhs :=
    match opt with
    | none => .construct 1 []
    | some x => .construct 2 [.int x]
  { fns := #[unwrapOrFn]
    main :=
      .let_ buildRhs
        (.let_ (.closure 0 [])
          (.tail (.var 1) [.var 0, .int d])) }

/-- Static Layer-1 validation of `optionUnwrapOrProg` (including exhaustive ADT coverage). -/
theorem optionUnwrapOrProg_checked (opt : Option Int) (d : Int) :
    checkProgram optionCtx (optionUnwrapOrProg opt d) = true := by
  cases opt <;>
    simp [optionCtx, optionUnwrapOrProg, checkProgram, checkCtx, checkFn, checkFnClauses,
      checkTm, checkCaseClauses, checkDrops, checkPats, checkPat, coversBool, rowIrrefutable,
      isIrrefutable, inferRhs, inferAtoms, inferAtom, Ctx.ctorByTag, Ctx.ctorByTag.go,
      Ctx.data?, Ctx.fn?, Row.leBool]

/-- Full sequential validation (Layers 1 + 2A + 2B) of `optionUnwrapOrProg`. -/
theorem optionUnwrapOrProg_regions (opt : Option Int) (d : Int) :
    checkRegionsProgram optionCtx 4 (optionUnwrapOrProg opt d) = true := by
  rw [checkRegionsProgram, checkUseProgram, optionUnwrapOrProg_checked opt d]
  have hos : checkOneShotCtx optionCtx 4 = true := rfl
  rw [hos]
  cases opt <;>
    simp [optionCtx, optionUnwrapOrProg, checkUseFnClauses, checkRegionsFnClauses,
      checkUseTm, checkUseCaseClauses, checkRegionsTm, checkRegionsCaseClauses,
      checkVarMaxUses, checkBindMinUse, checkBindMinUses,
      checkPatNoLinearDrop, checkPatsNoLinearDrop, checkPats, checkPat, inferRhs, inferAtoms, inferAtom,
      Ctx.ctorByTag, Ctx.ctorByTag.go, Ctx.data?, Ctx.fn?, Ctx.useOf,
      UseClass.mayCopy, UseClass.mustUse, UseClass.meet, UseClass.meetAll,
      range2_all, range3_all]

/-- Functional correctness on `Some(x)`: halts with `.int x` via `extractPure_init_sound`. -/
theorem optionUnwrapOrProg_some_correct (x d : Int) :
    ∃ k : Nat, Machine.run (Core.step (optionUnwrapOrProg (some x) d)) k
      (Core.init (optionUnwrapOrProg (some x) d)) = .halt (.int x) := by
  apply extractPure_init_sound (fuel := 10)
  simp [extractPure, extractPureAt, optionUnwrapOrProg, Rhs.eval, evalAtoms, Atom.eval,
    evalCall, invoke, selectClause, Pat.matchVals, Pat.matchVal]

/-- Functional correctness on `None`: halts with default `.int d` via `extractPure_init_sound`. -/
theorem optionUnwrapOrProg_none_correct (d : Int) :
    ∃ k : Nat, Machine.run (Core.step (optionUnwrapOrProg none d)) k
      (Core.init (optionUnwrapOrProg none d)) = .halt (.int d) := by
  apply extractPure_init_sound (fuel := 10)
  simp [extractPure, extractPureAt, optionUnwrapOrProg, Rhs.eval, evalAtoms, Atom.eval,
    evalCall, invoke, selectClause, Pat.matchVals, Pat.matchVal]

/-! ## Example 3: Mutable Cell Update (`bumpCellProg`) -/

/-- Context for `bumpCellProg`:
    `fn 0` takes `&mut[var 0] Int`, loads, increments, stores, reloads, and returns `Int`. -/
def bumpCellCtx : Ctx :=
  { data := #[]
    ops := #[]
    fns := #[{ params := [.ref true (.var 0) .int], caps := [], ret := .int, eff := [],
               use := .dup, threadSafe := true }]
    mainRet := .int
    mainEff := [] }

/-- Hand-constructed Core AST program allocating a scoped cell via `Tm.cell`, loading its integer,
    incrementing by 1, storing the incremented value back, reloading, and returning the updated value. -/
def bumpCellProg (initVal : Int) : Core.Program :=
  let bumpFn : Core.Fn :=
    { clauses :=
        [{ pats := [.wild]
           body :=
             .mem .load [.var 0]
               (.let_ (.prim (.int .add 64) [.var 1, .int 1])
                 (.mem .store [.var 0, .var 2]
                   (.mem .load [.var 0]
                     (.ret (.var 4))))) }] }
  { fns := #[bumpFn]
    main :=
      .let_ (.closure 0 [])
        (.cell (.int initVal) (.var 0) (.ret (.var 1))) }

/-- Full sequential validation (Layers 1 + 2A + 2B) of `bumpCellProg`:
    verifies typing, quantitative ownership, and cell region non-escape! -/
theorem bumpCellProg_regions (initVal : Int) :
    checkRegionsProgram bumpCellCtx 4 (bumpCellProg initVal) = true := by
  have hchk : checkProgram bumpCellCtx (bumpCellProg initVal) = true := by
    simp [bumpCellCtx, bumpCellProg, checkProgram, checkCtx, checkFn, checkFnClauses,
      checkTm, checkDrops, checkPats, checkPat, coversBool, rowIrrefutable, isIrrefutable,
      inferRhs, inferAtoms, inferAtom, inferSafeMem, primSig, Ctx.fn?, Row.leBool]
  have hos : checkOneShotCtx bumpCellCtx 4 = true := rfl
  rw [checkRegionsProgram, checkUseProgram, hchk, hos]
  simp [bumpCellCtx, bumpCellProg, checkUseFnClauses, checkRegionsFnClauses,
    checkUseTm, checkRegionsTm, checkVarMaxUses, checkBindMinUse, checkBindMinUses,
    checkPatNoLinearDrop, checkPats, checkPat,
    maxUsesTm, varCountMem, varCountRhs, varCountAtoms, varCountAtom, patBinds,
    envHasRgnExcept, effHasRgn, FTy.hasRgn, inferRhs, inferAtoms, inferAtom,
    inferSafeMem, primSig, Ctx.fn?, Ctx.useOf, UseClass.mayCopy, UseClass.mayDrop,
    UseClass.mustUse, range2_all, range3_all, range4_all, range5_all]

/-- Single-cell `&mut` state-passing evaluation of `bumpFn` via `extractMutCell` (which wraps `extractMutFn`):
    evaluates `fn(&mut Int) -> Int` to the state-transforming result `s ↦ (s + 1, s + 1)`. -/
theorem bumpCell_extractMutCell (initVal : Int)
    (hb : -1000000000 ≤ initVal ∧ initVal ≤ 1000000000) :
    extractMutCell (bumpCellProg initVal) 10 0 (.int initVal) =
      some (.int (initVal + 1), .int (initVal + 1)) := by
  have hadd : IntOp.eval 64 .add initVal 1 = some (.int (initVal + 1)) :=
    intOp_add64_of_bounds (by omega) (by omega)
  simp [extractMutCell, extractMutFn, extractCell, bumpCellProg, invoke, selectClause,
    Pat.matchVals, Pat.matchVal, Atom.eval, Value.part, Rhs.eval, evalAtoms, Prim.eval,
    Value.putPart, hadd]

/-- Functional correctness of `bumpCellProg` via `extractPure_init_sound`:
    halts with `.int (initVal + 1)` for all bounded `initVal`. -/
theorem bumpCellProg_correct (initVal : Int)
    (hb : -1000000000 ≤ initVal ∧ initVal ≤ 1000000000) :
    ∃ k : Nat, Machine.run (Core.step (bumpCellProg initVal)) k (Core.init (bumpCellProg initVal)) =
      .halt (.int (initVal + 1)) := by
  have hadd : IntOp.eval 64 .add initVal 1 = some (.int (initVal + 1)) :=
    intOp_add64_of_bounds (by omega) (by omega)
  apply extractPure_init_sound (fuel := 10)
  simp [extractPure, extractPureAt, extractCell, bumpCellProg, Rhs.eval, evalAtoms, Atom.eval,
    evalScope, invoke, selectClause, Pat.matchVals, Pat.matchVal, Value.part, Prim.eval,
    Value.putPart, hadd]

/-! ## Example 4: One-Shot Effect Handler (`askHandlerProg`) -/

/-- Context for `askHandlerProg`:
    - `op 0` (`ask`): `() -> Int`, resumptive with one-shot `UseClass.affine` continuation.
    - `fn 0` (`retFn`): normal completion `(Int) -> Int`.
    - `fn 1` (`askArm`): handler arm receiving one-shot continuation `(fn [Int] Int [] affine false) -> Int`.
    - `fn 2` (`bodyThunk`): effectful thunk `() -> Int / {0}` performing `ask()` and adding 1. -/
def askHandlerCtx : Ctx :=
  { data := #[]
    ops := #[{ params := [], resume := some (.int, .affine) }]
    fns := #[
      { params := [.int], caps := [], ret := .int, eff := [], use := .dup, threadSafe := true },
      { params := [.fn [.int] .int [] .affine false], caps := [], ret := .int, eff := [],
        use := .dup, threadSafe := true },
      { params := [], caps := [], ret := .int, eff := [0], use := .dup, threadSafe := true }
    ]
    mainRet := .int
    mainEff := [] }

/-- Hand-constructed Core AST program handling a one-shot resumptive `ask` operation (resuming with `answer`)
    around a computation that performs `ask()` and adds `1`. -/
def askHandlerProg (answer : Int) : Core.Program :=
  let retFn : Core.Fn :=
    { clauses := [{ pats := [.wild], body := .ret (.var 0) }] }
  let askArm : Core.Fn :=
    { clauses := [{ pats := [.wild], body := .tail (.var 0) [.int answer] }] }
  let bodyThunk : Core.Fn :=
    { clauses :=
        [{ pats := []
           body :=
             .perform 0 []
               (.let_ (.prim (.int .add 64) [.var 0, .int 1])
                 (.ret (.var 1))) }] }
  { fns := #[retFn, askArm, bodyThunk]
    main := .let_ (.closure 2 []) (.handleTail 0 [(0, 1)] [] (.var 0)) }

/-- Layer 1 + 2A validation of `askHandlerProg` (verifying one-shot affine continuation discipline!). -/
theorem askHandlerProg_use (answer : Int) :
    checkUseProgram askHandlerCtx 4 (askHandlerProg answer) = true := by
  have hchk : checkProgram askHandlerCtx (askHandlerProg answer) = true := by
    rw [checkProgram]
    have hctx : checkCtx askHandlerCtx = true := rfl
    rw [hctx]
    simp [askHandlerCtx, askHandlerProg, checkFn, checkFnClauses, checkTm, checkDrops,
      checkPats, checkPat, coversBool, rowIrrefutable, isIrrefutable, checkHandlerOps,
      inferRhs, inferAtoms, inferAtom, primSig, Ctx.fn?, Ctx.op?, Row.leBool, Row.remove,
      range3_all]
  have hos : checkOneShotCtx askHandlerCtx 4 = true := rfl
  rw [checkUseProgram, hchk, hos]
  simp [askHandlerCtx, askHandlerProg, checkUseFnClauses, checkUseTm,
    checkVarMaxUses, checkBindMinUse, checkBindMinUses,
    checkPatNoLinearDrop,
    checkPats, checkPat, maxUsesTm, varCountAtom, varCountAtoms, patBinds,
    inferRhs, inferAtoms, inferAtom, primSig, Ctx.fn?, Ctx.op?, Ctx.useOf,
    UseClass.mayCopy, UseClass.mustUse, range2_all, range3_all]

/-- Full sequential validation (Layers 1 + 2A + 2B) of `askHandlerProg`. -/
theorem askHandlerProg_regions (answer : Int) :
    checkRegionsProgram askHandlerCtx 4 (askHandlerProg answer) = true := by
  rw [checkRegionsProgram, askHandlerProg_use answer]
  simp [askHandlerCtx, askHandlerProg, checkRegionsFnClauses, checkRegionsTm,
    checkPats, checkPat, inferRhs, inferAtoms, inferAtom, primSig, Ctx.fn?, Ctx.op?,
    range3_all]

/-- Functional correctness of `askHandlerProg`:
    runs in 7 exact CEK steps and halts with `.int (answer + 1)` for all bounded `answer`. -/
theorem askHandlerProg_correct (answer : Int)
    (hb : -1000000000 ≤ answer ∧ answer ≤ 1000000000) :
    Machine.run (Core.step (askHandlerProg answer)) 7 (Core.init (askHandlerProg answer)) =
      .halt (.int (answer + 1)) := by
  have hadd : IntOp.eval 64 .add answer 1 = some (.int (answer + 1)) :=
    intOp_add64_of_bounds (by omega) (by omega)
  simp [Machine.run, Step.bind, Core.init, Core.step, askHandlerProg,
    Rhs.eval, evalAtoms, Atom.eval, evalCall, apply, callFn, invoke, selectClause,
    Pat.matchVals, Pat.matchVal, findHandler, handles, Frame.asHandler, List.lookup,
    takeCont, deliver, Prim.eval, hadd]

/-- Concrete instantiation: `askHandlerProg 41` halts with `42`. -/
theorem askHandlerProg_41_halts :
    Machine.run (Core.step (askHandlerProg 41)) 7 (Core.init (askHandlerProg 41)) = .halt (.int 42) :=
  rfl

end Glorious.Formal
