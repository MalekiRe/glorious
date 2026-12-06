module

public import Glorious.Formal.Concurrency

/-!
# Phase 4: Verified Fuel-Bounded Functional Evaluator & Single-Cell `&mut` State-Passing Semantics

This module provides a verified, fuel-bounded functional evaluator and single-cell `&mut`
state-passing semantics for Glorious Core (`Tm`) in Lean 4, proven sound against the CEK
operational semantics (`Glorious.Core.step` / `Machine.run`). (It evaluates Core terms directly
in Lean 4 rather than generating Lean 4 source definitions.)

1. **Multi-step machine algebra (`step_bind_assoc`, `machine_run_add`, `machine_run_trans_next`)**:
   Composable reasoning lemmas over `Glorious.Machine.run`.

2. **Single-cell state-passing evaluator (`extractCell`, `extractCell_deliver`)**:
   Fuel-bounded functional semantics for a single mutable memory cell (`Tm.mem` with
   `load`, `store`, `swap`, `tag`, `focus`, plus `ret`, `let_`, `call`, `tail`, `case`, `caseTail`)
   as a pure Lean state-transforming function `cellVal ↦ Option (retVal × finalCellVal)`,
   proven sound against `Core.step` / `Machine.run`.

3. **Pure & scoped-cell evaluator (`extractPureAt`, `extractPure`, `extractPure_sound`)**:
   Evaluates pure Core terms (`ret`, `let_`, `case`, `caseTail`, `call`, `tail`) and locally
   scoped mutable cells (`cell`, `cellTail`) by delegating cell bodies to `extractCell`.
   Proves `extractPure_sound` and `extractPure_init_sound`: whenever `extractPure` returns
   `some v`, `Machine.run (Core.step p)` halts with `.halt v`.

4. **Single-cell `&mut` state-passing semantics (`extractMutFn`, `extractMutCell`,
   `evalMutCell_sound`, `mutCell_seq_sound`)**:
   Evaluates a single-cell mutable borrow function `fn(&mut T) -> R` as a fuel-bounded pure
   state transformer `s ↦ Option (ret × s')` (return value paired with updated cell state),
   proven sound against `Core.step` / `Machine.run`, and proves sequential composition
   (`mutCell_seq_sound`).
-/

@[expose] public section

namespace Glorious.Formal

open Glorious Core

/-! ## Multi-step machine composition lemmas -/

theorem step_bind_next {σ ν : Type} (r : Step σ ν) :
    r.bind Step.next = r := by
  cases r <;> rfl

theorem step_bind_assoc {σ ν : Type} (r : Step σ ν) (f g : σ → Step σ ν) :
    (r.bind f).bind g = r.bind (fun s => (f s).bind g) := by
  cases r <;> rfl

theorem machine_run_zero {σ ν : Type} (step : σ → Step σ ν) (s : σ) :
    Machine.run step 0 s = .next s := rfl

theorem machine_run_succ {σ ν : Type} (step : σ → Step σ ν) (n : Nat) (s : σ) :
    Machine.run step (n + 1) s = (step s).bind (Machine.run step n) := rfl

theorem machine_run_add {σ ν : Type} (step : σ → Step σ ν) :
    ∀ (m n : Nat) (s : σ),
      Machine.run step (m + n) s = (Machine.run step m s).bind (Machine.run step n)
  | 0, n, s => by simp [Machine.run, Step.bind]
  | m + 1, n, s => by
    have heq : m + 1 + n = (m + n) + 1 := by omega
    rw [heq, machine_run_succ, machine_run_succ, step_bind_assoc]
    congr 1
    funext s'
    exact machine_run_add step m n s'

theorem machine_run_trans_next {σ ν : Type} {step : σ → Step σ ν} {m n : Nat}
    {s s' : σ} {r : Step σ ν}
    (h1 : Machine.run step m s = .next s')
    (h2 : Machine.run step n s' = r) :
    Machine.run step (m + n) s = r := by
  rw [machine_run_add, h1]
  exact h2

theorem machine_run_one_next {σ ν : Type} {step : σ → Step σ ν} {n : Nat}
    {s s' : σ} {r : Step σ ν}
    (h1 : step s = .next s')
    (h2 : Machine.run step n s' = r) :
    Machine.run step (n + 1) s = r := by
  rw [machine_run_succ, h1]
  exact h2

theorem machine_run_one {σ ν : Type} (step : σ → Step σ ν) (s : σ) :
    Machine.run step 1 s = step s := by
  rw [machine_run_succ]
  exact step_bind_next (step s)

/-! ## Store helper lemmas for single-cell operations -/

theorem store_release_cells_size {φ : Type} (store : Store φ) (a : Nat) :
    (store.release a).cells.size = store.cells.size := by
  cases store with | mk conts labels cells mem held =>
  simp only [Store.release]
  split
  · split <;> rfl
  · simp

theorem store_alloc_cells_size {φ : Type} (store : Store φ) (v : Value) :
    (store.alloc v).cells.size = store.cells.size + 1 := by
  simp [Store.alloc]

theorem store_alloc_getElem?_self {φ : Type} (store : Store φ) (v : Value) :
    (store.alloc v).cells[store.cells.size]? = some (some v) := by
  simp [Store.alloc]

theorem store_memOp_load_cell {φ : Type} {store : Store φ} {addr b : Nat}
    {path : List PathStep} {cellVal r : Value}
    (hcell : store.cells[addr]? = some (some cellVal))
    (hpart : cellVal.part path = some r) :
    store.memOp .load [.ref addr b path] = some (r, store) := by
  have hlt : addr < store.cells.size := (Array.getElem?_eq_some_iff.mp hcell).1
  cases store with | mk conts labels cells mem held =>
  simp only at hcell hlt
  unfold Store.memOp
  simp only [decide_eq_true_eq, hlt, ↓reduceIte, MemOp.eval, hcell, hpart, Option.map_some]

theorem store_memOp_store_cell {φ : Type} {store : Store φ} {addr b : Nat}
    {path : List PathStep} {cellVal w cellVal' : Value}
    (hcell : store.cells[addr]? = some (some cellVal))
    (hput : cellVal.putPart path w = some cellVal') :
    store.memOp .store [.ref addr b path, w] =
      some (.unit, { store with cells := store.cells.setIfInBounds addr (some cellVal') }) := by
  have hlt : addr < store.cells.size := (Array.getElem?_eq_some_iff.mp hcell).1
  cases store with | mk conts labels cells mem held =>
  simp only at hcell hlt
  unfold Store.memOp
  simp only [decide_eq_true_eq, hlt, ↓reduceIte, MemOp.eval, hcell, hput, Option.map_some]

theorem store_memOp_swap_cell {φ : Type} {store : Store φ} {addr b : Nat}
    {path : List PathStep} {cellVal w old cellVal' : Value}
    (hcell : store.cells[addr]? = some (some cellVal))
    (hpart : cellVal.part path = some old)
    (hput : cellVal.putPart path w = some cellVal') :
    store.memOp .swap [.ref addr b path, w] =
      some (old, { store with cells := store.cells.setIfInBounds addr (some cellVal') }) := by
  have hlt : addr < store.cells.size := (Array.getElem?_eq_some_iff.mp hcell).1
  cases store with | mk conts labels cells mem held =>
  simp only at hcell hlt
  unfold Store.memOp
  simp only [decide_eq_true_eq, hlt, ↓reduceIte, MemOp.eval, hcell, hpart, hput]

theorem store_memOp_tag_cell {φ : Type} {store : Store φ} {addr b : Nat}
    {path : List PathStep} {cellVal w : Value}
    (hcell : store.cells[addr]? = some (some cellVal))
    (hpart : cellVal.part path = some w) :
    store.memOp .tag [.ref addr b path] = some (.int (tagAt w []), store) := by
  have hlt : addr < store.cells.size := (Array.getElem?_eq_some_iff.mp hcell).1
  cases store with | mk conts labels cells mem held =>
  simp only at hcell hlt
  unfold Store.memOp
  simp only [decide_eq_true_eq, hlt, ↓reduceIte, MemOp.eval, hcell, hpart, Option.map_some]

theorem store_memOp_focus_cell {φ : Type} {store : Store φ} {addr b : Nat}
    {path : List PathStep} {i : Int} (hnn : 0 ≤ i) :
    store.memOp .focus [.ref addr b path, .int i] =
      some (.ref addr b (path ++ [⟨none, i.toNat⟩]), store) := by
  cases store with | mk conts labels cells mem held =>
  unfold Store.memOp
  simp [MemOp.eval, hnn]

theorem array_getElem?_setIfInBounds_self {α : Type} {arr : Array α} {i : Nat} {v : α}
    (hlt : i < arr.size) :
    (arr.setIfInBounds i v)[i]? = some v := by
  have hlt' : i < (arr.setIfInBounds i v).size := by simpa using hlt
  rw [Array.getElem?_eq_getElem hlt']
  simp

/-! ## Single-cell state-passing evaluator (`extractCell`) -/

/-- Fuel-bounded functional evaluator for a single-cell Core term, threading the value of cell `addr`.
    Returns `some (retVal, finalCellVal)` — the return value paired with the updated cell state. -/
def extractCell (p : Core.Program) :
    Nat → Nat → Env → Value → Tm → Option (Value × Value)
  | 0, _, _, _, _ => none
  | fuel + 1, addr, env, cellVal, tm =>
    match tm with
    | .ret a => (a.eval env).map (·, cellVal)
    | .let_ rhs body =>
      match rhs.eval env with
      | some v => extractCell p fuel addr (env ++ [v]) cellVal body
      | none => none
    | .call f args body =>
      match evalCall env f args with
      | some (.fn fn caps vs) =>
        match invoke p fn caps vs with
        | some (fb, ρ) =>
          match extractCell p fuel addr ρ cellVal fb with
          | some (v1, cellVal1) => extractCell p fuel addr (env ++ [v1]) cellVal1 body
          | none => none
        | none => none
      | _ => none
    | .tail f args =>
      match evalCall env f args with
      | some (.fn fn caps vs) =>
        match invoke p fn caps vs with
        | some (fb, ρ) => extractCell p fuel addr ρ cellVal fb
        | none => none
      | _ => none
    | .case args clauses body =>
      match evalAtoms env args with
      | some vs =>
        match selectClause clauses vs with
        | some (cb, bs) =>
          match extractCell p fuel addr (env ++ bs) cellVal cb with
          | some (v1, cellVal1) => extractCell p fuel addr (env ++ [v1]) cellVal1 body
          | none => none
        | none => none
      | none => none
    | .caseTail args clauses =>
      match evalAtoms env args with
      | some vs =>
        match selectClause clauses vs with
        | some (cb, bs) => extractCell p fuel addr (env ++ bs) cellVal cb
        | none => none
      | none => none
    | .mem .load [a] body =>
      match a.eval env with
      | some (.ref addr' _ path) =>
        if addr' == addr then
          match cellVal.part path with
          | some r => extractCell p fuel addr (env ++ [r]) cellVal body
          | none => none
        else none
      | _ => none
    | .mem .store [a, w] body =>
      match a.eval env, w.eval env with
      | some (.ref addr' _ path), some wv =>
        if addr' == addr then
          match cellVal.putPart path wv with
          | some cellVal' => extractCell p fuel addr (env ++ [.unit]) cellVal' body
          | none => none
        else none
      | _, _ => none
    | .mem .swap [a, w] body =>
      match a.eval env, w.eval env with
      | some (.ref addr' _ path), some wv =>
        if addr' == addr then
          match cellVal.part path, cellVal.putPart path wv with
          | some old, some cellVal' => extractCell p fuel addr (env ++ [old]) cellVal' body
          | _, _ => none
        else none
      | _, _ => none
    | .mem .tag [a] body =>
      match a.eval env with
      | some (.ref addr' _ path) =>
        if addr' == addr then
          match cellVal.part path with
          | some wv => extractCell p fuel addr (env ++ [.int (tagAt wv [])]) cellVal body
          | none => none
        else none
      | _ => none
    | .mem .focus [a, .int i] body =>
      if 0 ≤ i then
        match a.eval env with
        | some (.ref addr' b path) =>
          if addr' == addr then
            extractCell p fuel addr (env ++ [.ref addr' b (path ++ [⟨none, i.toNat⟩])]) cellVal body
          else none
        | _ => none
      else none
    | _ => none

/-- Soundness of `extractCell` for arbitrary continuations (`stack`) and stores holding `cellVal`
    at `addr`: stepping the CEK machine delivers `retVal` to `stack` in a store whose `cells.size`
    is preserved and whose cell `addr` holds `finalCellVal`. -/
theorem extractCell_deliver (p : Core.Program) :
    ∀ (fuel : Nat) (addr : Nat) (env : Env) (cellVal : Value) (tm : Tm)
      (retVal finalCellVal : Value) (stack : List Frame) (store : Store Frame),
      extractCell p fuel addr env cellVal tm = some (retVal, finalCellVal) →
      store.cells[addr]? = some (some cellVal) →
      ∃ (k : Nat) (store' : Store Frame),
        store'.cells.size = store.cells.size ∧
        store'.cells[addr]? = some (some finalCellVal) ∧
        Machine.run (Core.step p) k ⟨tm, env, stack, store⟩ = deliver p retVal stack store'
  | 0, _, _, _, _, _, _, _, _, h, _ => by simp [extractCell] at h
  | fuel + 1, addr, env, cellVal, tm, retVal, finalCellVal, stack, store, h, hcell => by
    cases tm with
    | ret a =>
      simp only [extractCell] at h
      cases ha : a.eval env with
      | none => simp [ha] at h
      | some v =>
        simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨1, store, rfl, hcell, ?_⟩
        rw [machine_run_one]
        simp [Core.step, ha]
    | let_ rhs body =>
      simp only [extractCell] at h
      cases hr : rhs.eval env with
      | none => simp [hr] at h
      | some v =>
        simp only [hr] at h
        obtain ⟨k, store', hsize, hcell', hrun⟩ :=
          extractCell_deliver p fuel addr (env ++ [v]) cellVal body retVal finalCellVal stack store h hcell
        refine ⟨k + 1, store', hsize, hcell', ?_⟩
        exact machine_run_one_next (by simp [Core.step, hr]) hrun
    | call f args body =>
      simp only [extractCell] at h
      cases hcall : evalCall env f args with
      | none => simp [hcall] at h
      | some c =>
        cases c with
        | fn fn caps vs =>
          simp only [hcall] at h
          cases hinv : invoke p fn caps vs with
          | none => simp [hinv] at h
          | some res =>
            rcases res with ⟨fb, ρ⟩
            simp only [hinv] at h
            cases hsub : extractCell p fuel addr ρ cellVal fb with
            | none => simp [hsub] at h
            | some r1 =>
              rcases r1 with ⟨v1, cellVal1⟩
              simp only [hsub] at h
              obtain ⟨k1, store1, hsize1, hcell1, hrun1⟩ :=
                extractCell_deliver p fuel addr ρ cellVal fb v1 cellVal1
                  (.call env body :: stack) store hsub hcell
              obtain ⟨k2, store2, hsize2, hcell2, hrun2⟩ :=
                extractCell_deliver p fuel addr (env ++ [v1]) cellVal1 body retVal finalCellVal
                  stack store1 h hcell1
              refine ⟨1 + k1 + k2, store2, hsize2.trans hsize1, hcell2, ?_⟩
              have hstep0 : Core.step p ⟨.call f args body, env, stack, store⟩ =
                  .next ⟨fb, ρ, .call env body :: stack, store⟩ := by
                simp [Core.step, hcall, apply, callFn, hinv]
              have hmid : Machine.run (Core.step p) (k1 + 1) ⟨.call f args body, env, stack, store⟩ =
                  .next ⟨body, env ++ [v1], stack, store1⟩ := by
                have hd : deliver p v1 (.call env body :: stack) store1 =
                    .next ⟨body, env ++ [v1], stack, store1⟩ := rfl
                exact machine_run_one_next hstep0 (hrun1.trans hd)
              have hk : 1 + k1 + k2 = (k1 + 1) + k2 := by omega
              rw [hk]
              exact machine_run_trans_next hmid hrun2
        | cont _ _ | label _ _ => simp [hcall] at h
    | tail f args =>
      simp only [extractCell] at h
      cases hcall : evalCall env f args with
      | none => simp [hcall] at h
      | some c =>
        cases c with
        | fn fn caps vs =>
          simp only [hcall] at h
          cases hinv : invoke p fn caps vs with
          | none => simp [hinv] at h
          | some res =>
            rcases res with ⟨fb, ρ⟩
            simp only [hinv] at h
            obtain ⟨k, store', hsize, hcell', hrun⟩ :=
              extractCell_deliver p fuel addr ρ cellVal fb retVal finalCellVal stack store h hcell
            refine ⟨k + 1, store', hsize, hcell', ?_⟩
            exact machine_run_one_next (by simp [Core.step, hcall, apply, callFn, hinv]) hrun
        | cont _ _ | label _ _ => simp [hcall] at h
    | case args clauses body =>
      simp only [extractCell] at h
      cases ha : evalAtoms env args with
      | none => simp [ha] at h
      | some vs =>
        simp only [ha] at h
        cases hsel : selectClause clauses vs with
        | none => simp [hsel] at h
        | some res =>
          rcases res with ⟨cb, bs⟩
          simp only [hsel] at h
          cases hsub : extractCell p fuel addr (env ++ bs) cellVal cb with
          | none => simp [hsub] at h
          | some r1 =>
            rcases r1 with ⟨v1, cellVal1⟩
            simp only [hsub] at h
            obtain ⟨k1, store1, hsize1, hcell1, hrun1⟩ :=
              extractCell_deliver p fuel addr (env ++ bs) cellVal cb v1 cellVal1
                (.call env body :: stack) store hsub hcell
            obtain ⟨k2, store2, hsize2, hcell2, hrun2⟩ :=
              extractCell_deliver p fuel addr (env ++ [v1]) cellVal1 body retVal finalCellVal
                stack store1 h hcell1
            refine ⟨1 + k1 + k2, store2, hsize2.trans hsize1, hcell2, ?_⟩
            have hstep0 : Core.step p ⟨.case args clauses body, env, stack, store⟩ =
                .next ⟨cb, env ++ bs, .call env body :: stack, store⟩ := by
              simp [Core.step, ha, hsel]
            have hmid : Machine.run (Core.step p) (k1 + 1) ⟨.case args clauses body, env, stack, store⟩ =
                .next ⟨body, env ++ [v1], stack, store1⟩ := by
              have hd : deliver p v1 (.call env body :: stack) store1 =
                  .next ⟨body, env ++ [v1], stack, store1⟩ := rfl
              exact machine_run_one_next hstep0 (hrun1.trans hd)
            have hk : 1 + k1 + k2 = (k1 + 1) + k2 := by omega
            rw [hk]
            exact machine_run_trans_next hmid hrun2
    | caseTail args clauses =>
      simp only [extractCell] at h
      cases ha : evalAtoms env args with
      | none => simp [ha] at h
      | some vs =>
        simp only [ha] at h
        cases hsel : selectClause clauses vs with
        | none => simp [hsel] at h
        | some res =>
          rcases res with ⟨cb, bs⟩
          simp only [hsel] at h
          obtain ⟨k, store', hsize, hcell', hrun⟩ :=
            extractCell_deliver p fuel addr (env ++ bs) cellVal cb retVal finalCellVal stack store h hcell
          refine ⟨k + 1, store', hsize, hcell', ?_⟩
          exact machine_run_one_next (by simp [Core.step, ha, hsel]) hrun
    | mem op args body =>
      cases op with
      | load =>
        cases args with
        | cons a rest =>
          cases rest with
          | nil =>
            simp only [extractCell] at h
            cases ha : a.eval env with
            | none => simp [ha] at h
            | some v =>
              cases v with
              | ref addr' b path =>
                simp only [ha] at h
                split at h
                · next heq =>
                  simp only [beq_iff_eq] at heq; subst addr'
                  cases hp : cellVal.part path with
                  | none => simp [hp] at h
                  | some r =>
                    simp only [hp] at h
                    obtain ⟨k, store', hsize, hcell', hrun⟩ :=
                      extractCell_deliver p fuel addr (env ++ [r]) cellVal body
                        retVal finalCellVal stack store h hcell
                    refine ⟨k + 1, store', hsize, hcell', ?_⟩
                    have hm : store.memOp .load [.ref addr b path] = some (r, store) :=
                      store_memOp_load_cell hcell hp
                    exact machine_run_one_next (by simp [Core.step, evalAtoms, ha, hm]) hrun
                · cases h
              | _ => simp [ha] at h
          | cons _ _ => simp [extractCell] at h
        | nil => simp [extractCell] at h
      | store =>
        cases args with
        | cons a rest =>
          cases rest with
          | cons w rest2 =>
            cases rest2 with
            | nil =>
              simp only [extractCell] at h
              cases ha : a.eval env with
              | none => simp [ha] at h
              | some va =>
                cases va with
                | ref addr' b path =>
                  cases hw : w.eval env with
                  | none => simp [ha, hw] at h
                  | some wv =>
                    simp only [ha, hw] at h
                    split at h
                    · next heq =>
                      simp only [beq_iff_eq] at heq; subst addr'
                      cases hput : cellVal.putPart path wv with
                      | none => simp [hput] at h
                      | some cellVal' =>
                        simp only [hput] at h
                        have hlt : addr < store.cells.size := (Array.getElem?_eq_some_iff.mp hcell).1
                        let store1 : Store Frame :=
                          { store with cells := store.cells.setIfInBounds addr (some cellVal') }
                        have hcell1 : store1.cells[addr]? = some (some cellVal') :=
                          array_getElem?_setIfInBounds_self hlt
                        have hsize1 : store1.cells.size = store.cells.size := by
                          simp [store1]
                        obtain ⟨k, store', hsize, hcell', hrun⟩ :=
                          extractCell_deliver p fuel addr (env ++ [.unit]) cellVal' body
                            retVal finalCellVal stack store1 h hcell1
                        refine ⟨k + 1, store', hsize.trans hsize1, hcell', ?_⟩
                        have hm : store.memOp .store [.ref addr b path, wv] = some (.unit, store1) :=
                          store_memOp_store_cell hcell hput
                        exact machine_run_one_next (by simp [Core.step, evalAtoms, ha, hw, hm]) hrun
                    · cases h
                | _ => simp [ha] at h
            | cons _ _ => simp [extractCell] at h
          | nil => simp [extractCell] at h
        | nil => simp [extractCell] at h
      | swap =>
        cases args with
        | cons a rest =>
          cases rest with
          | cons w rest2 =>
            cases rest2 with
            | nil =>
              simp only [extractCell] at h
              cases ha : a.eval env with
              | none => simp [ha] at h
              | some va =>
                cases va with
                | ref addr' b path =>
                  cases hw : w.eval env with
                  | none => simp [ha, hw] at h
                  | some wv =>
                    simp only [ha, hw] at h
                    split at h
                    · next heq =>
                      simp only [beq_iff_eq] at heq; subst addr'
                      cases hpart : cellVal.part path with
                      | none => simp [hpart] at h
                      | some old =>
                        cases hput : cellVal.putPart path wv with
                        | none => simp [hpart, hput] at h
                        | some cellVal' =>
                          simp only [hpart, hput] at h
                          have hlt : addr < store.cells.size := (Array.getElem?_eq_some_iff.mp hcell).1
                          let store1 : Store Frame :=
                            { store with cells := store.cells.setIfInBounds addr (some cellVal') }
                          have hcell1 : store1.cells[addr]? = some (some cellVal') :=
                            array_getElem?_setIfInBounds_self hlt
                          have hsize1 : store1.cells.size = store.cells.size := by
                            simp [store1]
                          obtain ⟨k, store', hsize, hcell', hrun⟩ :=
                            extractCell_deliver p fuel addr (env ++ [old]) cellVal' body
                              retVal finalCellVal stack store1 h hcell1
                          refine ⟨k + 1, store', hsize.trans hsize1, hcell', ?_⟩
                          have hm : store.memOp .swap [.ref addr b path, wv] = some (old, store1) :=
                            store_memOp_swap_cell hcell hpart hput
                          exact machine_run_one_next (by simp [Core.step, evalAtoms, ha, hw, hm]) hrun
                    · cases h
                | _ => simp [ha] at h
            | cons _ _ => simp [extractCell] at h
          | nil => simp [extractCell] at h
        | nil => simp [extractCell] at h
      | tag =>
        cases args with
        | cons a rest =>
          cases rest with
          | nil =>
            simp only [extractCell] at h
            cases ha : a.eval env with
            | none => simp [ha] at h
            | some v =>
              cases v with
              | ref addr' b path =>
                simp only [ha] at h
                split at h
                · next heq =>
                  simp only [beq_iff_eq] at heq; subst addr'
                  cases hp : cellVal.part path with
                  | none => simp [hp] at h
                  | some wv =>
                    simp only [hp] at h
                    obtain ⟨k, store', hsize, hcell', hrun⟩ :=
                      extractCell_deliver p fuel addr (env ++ [.int (tagAt wv [])]) cellVal body
                        retVal finalCellVal stack store h hcell
                    refine ⟨k + 1, store', hsize, hcell', ?_⟩
                    have hm : store.memOp .tag [.ref addr b path] = some (.int (tagAt wv []), store) :=
                      store_memOp_tag_cell hcell hp
                    exact machine_run_one_next (by simp [Core.step, evalAtoms, ha, hm]) hrun
                · cases h
              | _ => simp [ha] at h
          | cons _ _ => simp [extractCell] at h
        | nil => simp [extractCell] at h
      | focus =>
        cases args with
        | cons a rest =>
          cases rest with
          | cons idx rest2 =>
            cases rest2 with
            | nil =>
              cases idx with
              | int i =>
                simp only [extractCell] at h
                split at h
                · next hnn =>
                  cases ha : a.eval env with
                  | none => simp [ha] at h
                  | some va =>
                    cases va with
                    | ref addr' b path =>
                      simp only [ha] at h
                      split at h
                      · next heq =>
                        simp only [beq_iff_eq] at heq; subst addr'
                        obtain ⟨k, store', hsize, hcell', hrun⟩ :=
                          extractCell_deliver p fuel addr
                            (env ++ [.ref addr b (path ++ [⟨none, i.toNat⟩])]) cellVal body
                            retVal finalCellVal stack store h hcell
                        refine ⟨k + 1, store', hsize, hcell', ?_⟩
                        have hm : store.memOp .focus [.ref addr b path, .int i] =
                            some (.ref addr b (path ++ [⟨none, i.toNat⟩]), store) :=
                          store_memOp_focus_cell hnn
                        exact machine_run_one_next
                          (by simp only [Core.step, evalAtoms, ha]; simp [Atom.eval, hm]) hrun
                      · cases h
                    | _ => simp [ha] at h
                · cases h
              | var _ => simp [extractCell] at h
            | cons _ _ => simp [extractCell] at h
          | nil => simp [extractCell] at h
        | nil => simp [extractCell] at h
      | alloc | free | offset | realloc | readBits | writeBits | copy
      | allocUnset | reallocUnset | differ | sizeOf | alignOf | deref
      | staticAt | addressOf | loadL _ | storeL _ | swapL _ | tagL _ | focusL _ | atomic _ | atomicL _ _ =>
        simp [extractCell] at h
    | _ => simp [extractCell] at h

/-! ## Pure and locally scoped single-cell evaluator (`extractPureAt`, `extractPure`) -/

/-- Fuel-bounded functional evaluator for a pure or locally-scoped single-cell Core term starting
    from cell counter `nextAddr`, returning `(value, nextAddr')`. -/
def extractPureAt (p : Core.Program) : Nat → Nat → Env → Tm → Option (Value × Nat)
  | 0, _, _, _ => none
  | fuel + 1, nextAddr, env, tm =>
    match tm with
    | .ret a => (a.eval env).map (·, nextAddr)
    | .let_ rhs body =>
      match rhs.eval env with
      | some v => extractPureAt p fuel nextAddr (env ++ [v]) body
      | none => none
    | .call f args body =>
      match evalCall env f args with
      | some (.fn fn caps vs) =>
        match invoke p fn caps vs with
        | some (fb, ρ) =>
          match extractPureAt p fuel nextAddr ρ fb with
          | some (v1, nextAddr1) => extractPureAt p fuel nextAddr1 (env ++ [v1]) body
          | none => none
        | none => none
      | _ => none
    | .tail f args =>
      match evalCall env f args with
      | some (.fn fn caps vs) =>
        match invoke p fn caps vs with
        | some (fb, ρ) => extractPureAt p fuel nextAddr ρ fb
        | none => none
      | _ => none
    | .case args clauses body =>
      match evalAtoms env args with
      | some vs =>
        match selectClause clauses vs with
        | some (cb, bs) =>
          match extractPureAt p fuel nextAddr (env ++ bs) cb with
          | some (v1, nextAddr1) => extractPureAt p fuel nextAddr1 (env ++ [v1]) body
          | none => none
        | none => none
      | none => none
    | .caseTail args clauses =>
      match evalAtoms env args with
      | some vs =>
        match selectClause clauses vs with
        | some (cb, bs) => extractPureAt p fuel nextAddr (env ++ bs) cb
        | none => none
      | none => none
    | .cell init thunk body =>
      match init.eval env, evalScope env thunk (.ref nextAddr 0 []) with
      | some v0, some (.fn fn caps vs) =>
        match invoke p fn caps vs with
        | some (tb, ρ) =>
          match extractCell p fuel nextAddr ρ v0 tb with
          | some (vRet, _) => extractPureAt p fuel (nextAddr + 1) (env ++ [vRet]) body
          | none => none
        | none => none
      | _, _ => none
    | .cellTail init thunk =>
      match init.eval env, evalScope env thunk (.ref nextAddr 0 []) with
      | some v0, some (.fn fn caps vs) =>
        match invoke p fn caps vs with
        | some (tb, ρ) =>
          match extractCell p fuel nextAddr ρ v0 tb with
          | some (vRet, _) => some (vRet, nextAddr + 1)
          | none => none
        | none => none
      | _, _ => none
    | _ => none

/-- Top-level fuel-bounded functional evaluator for pure and locally scoped single-cell Core terms. -/
def extractPure (p : Core.Program) (fuel : Nat) (env : Env) (tm : Tm) : Option Value :=
  (extractPureAt p fuel 0 env tm).map Prod.fst

/-- Stack-polymorphic soundness of `extractPureAt`: whenever `extractPureAt` succeeds with
    `(v, nextAddr')` and `store.cells.size = nextAddr`, the CEK machine delivers `v` to `stack`
    in some `k` steps with `store'.cells.size = nextAddr'`. -/
theorem extractPureAt_deliver (p : Core.Program) :
    ∀ (fuel : Nat) (nextAddr : Nat) (env : Env) (tm : Tm)
      (v : Value) (nextAddr' : Nat) (stack : List Frame) (store : Store Frame),
      extractPureAt p fuel nextAddr env tm = some (v, nextAddr') →
      store.cells.size = nextAddr →
      ∃ (k : Nat) (store' : Store Frame),
        store'.cells.size = nextAddr' ∧
        Machine.run (Core.step p) k ⟨tm, env, stack, store⟩ = deliver p v stack store'
  | 0, _, _, _, _, _, _, _, h, _ => by simp [extractPureAt] at h
  | fuel + 1, nextAddr, env, tm, v, nextAddr', stack, store, h, hsize => by
    cases tm with
    | ret a =>
      simp only [extractPureAt] at h
      cases ha : a.eval env with
      | none => simp [ha] at h
      | some va =>
        simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨1, store, hsize, ?_⟩
        rw [machine_run_one]
        simp [Core.step, ha]
    | let_ rhs body =>
      simp only [extractPureAt] at h
      cases hr : rhs.eval env with
      | none => simp [hr] at h
      | some vr =>
        simp only [hr] at h
        obtain ⟨k, store', hsize', hrun⟩ :=
          extractPureAt_deliver p fuel nextAddr (env ++ [vr]) body v nextAddr' stack store h hsize
        refine ⟨k + 1, store', hsize', ?_⟩
        exact machine_run_one_next (by simp [Core.step, hr]) hrun
    | call f args body =>
      simp only [extractPureAt] at h
      cases hcall : evalCall env f args with
      | none => simp [hcall] at h
      | some c =>
        cases c with
        | fn fn caps vs =>
          simp only [hcall] at h
          cases hinv : invoke p fn caps vs with
          | none => simp [hinv] at h
          | some res =>
            rcases res with ⟨fb, ρ⟩
            simp only [hinv] at h
            cases hsub : extractPureAt p fuel nextAddr ρ fb with
            | none => simp [hsub] at h
            | some r1 =>
              rcases r1 with ⟨v1, nextAddr1⟩
              simp only [hsub] at h
              obtain ⟨k1, store1, hsize1, hrun1⟩ :=
                extractPureAt_deliver p fuel nextAddr ρ fb v1 nextAddr1
                  (.call env body :: stack) store hsub hsize
              obtain ⟨k2, store2, hsize2, hrun2⟩ :=
                extractPureAt_deliver p fuel nextAddr1 (env ++ [v1]) body v nextAddr'
                  stack store1 h hsize1
              refine ⟨1 + k1 + k2, store2, hsize2, ?_⟩
              have hstep0 : Core.step p ⟨.call f args body, env, stack, store⟩ =
                  .next ⟨fb, ρ, .call env body :: stack, store⟩ := by
                simp [Core.step, hcall, apply, callFn, hinv]
              have hmid : Machine.run (Core.step p) (k1 + 1) ⟨.call f args body, env, stack, store⟩ =
                  .next ⟨body, env ++ [v1], stack, store1⟩ := by
                have hd : deliver p v1 (.call env body :: stack) store1 =
                    .next ⟨body, env ++ [v1], stack, store1⟩ := rfl
                exact machine_run_one_next hstep0 (hrun1.trans hd)
              have hk : 1 + k1 + k2 = (k1 + 1) + k2 := by omega
              rw [hk]
              exact machine_run_trans_next hmid hrun2
        | cont _ _ | label _ _ => simp [hcall] at h
    | tail f args =>
      simp only [extractPureAt] at h
      cases hcall : evalCall env f args with
      | none => simp [hcall] at h
      | some c =>
        cases c with
        | fn fn caps vs =>
          simp only [hcall] at h
          cases hinv : invoke p fn caps vs with
          | none => simp [hinv] at h
          | some res =>
            rcases res with ⟨fb, ρ⟩
            simp only [hinv] at h
            obtain ⟨k, store', hsize', hrun⟩ :=
              extractPureAt_deliver p fuel nextAddr ρ fb v nextAddr' stack store h hsize
            refine ⟨k + 1, store', hsize', ?_⟩
            exact machine_run_one_next (by simp [Core.step, hcall, apply, callFn, hinv]) hrun
        | cont _ _ | label _ _ => simp [hcall] at h
    | case args clauses body =>
      simp only [extractPureAt] at h
      cases ha : evalAtoms env args with
      | none => simp [ha] at h
      | some vs =>
        simp only [ha] at h
        cases hsel : selectClause clauses vs with
        | none => simp [hsel] at h
        | some res =>
          rcases res with ⟨cb, bs⟩
          simp only [hsel] at h
          cases hsub : extractPureAt p fuel nextAddr (env ++ bs) cb with
          | none => simp [hsub] at h
          | some r1 =>
            rcases r1 with ⟨v1, nextAddr1⟩
            simp only [hsub] at h
            obtain ⟨k1, store1, hsize1, hrun1⟩ :=
              extractPureAt_deliver p fuel nextAddr (env ++ bs) cb v1 nextAddr1
                (.call env body :: stack) store hsub hsize
            obtain ⟨k2, store2, hsize2, hrun2⟩ :=
              extractPureAt_deliver p fuel nextAddr1 (env ++ [v1]) body v nextAddr'
                stack store1 h hsize1
            refine ⟨1 + k1 + k2, store2, hsize2, ?_⟩
            have hstep0 : Core.step p ⟨.case args clauses body, env, stack, store⟩ =
                .next ⟨cb, env ++ bs, .call env body :: stack, store⟩ := by
              simp [Core.step, ha, hsel]
            have hmid : Machine.run (Core.step p) (k1 + 1) ⟨.case args clauses body, env, stack, store⟩ =
                .next ⟨body, env ++ [v1], stack, store1⟩ := by
              have hd : deliver p v1 (.call env body :: stack) store1 =
                  .next ⟨body, env ++ [v1], stack, store1⟩ := rfl
              exact machine_run_one_next hstep0 (hrun1.trans hd)
            have hk : 1 + k1 + k2 = (k1 + 1) + k2 := by omega
            rw [hk]
            exact machine_run_trans_next hmid hrun2
    | caseTail args clauses =>
      simp only [extractPureAt] at h
      cases ha : evalAtoms env args with
      | none => simp [ha] at h
      | some vs =>
        simp only [ha] at h
        cases hsel : selectClause clauses vs with
        | none => simp [hsel] at h
        | some res =>
          rcases res with ⟨cb, bs⟩
          simp only [hsel] at h
          obtain ⟨k, store', hsize', hrun⟩ :=
            extractPureAt_deliver p fuel nextAddr (env ++ bs) cb v nextAddr' stack store h hsize
          refine ⟨k + 1, store', hsize', ?_⟩
          exact machine_run_one_next (by simp [Core.step, ha, hsel]) hrun
    | cell init thunk body =>
      simp only [extractPureAt] at h
      cases hi : init.eval env with
      | none => simp [hi] at h
      | some v0 =>
        cases hs : evalScope env thunk (.ref nextAddr 0 []) with
        | none => simp [hi, hs] at h
        | some c =>
          cases c with
          | fn fn caps vs =>
            simp only [hi, hs] at h
            cases hinv : invoke p fn caps vs with
            | none => simp [hinv] at h
            | some res =>
              rcases res with ⟨tb, ρ⟩
              simp only [hinv] at h
              cases hcellExt : extractCell p fuel nextAddr ρ v0 tb with
              | none => simp [hcellExt] at h
              | some r1 =>
                rcases r1 with ⟨vRet, vFinal⟩
                simp only [hcellExt] at h
                have hcell1 : (store.alloc v0).cells[nextAddr]? = some (some v0) := by
                  rw [← hsize]; exact store_alloc_getElem?_self store v0
                obtain ⟨k1, store1, hsize1, _, hrun1⟩ :=
                  extractCell_deliver p fuel nextAddr ρ v0 tb vRet vFinal
                    (.cell nextAddr :: .call env body :: stack) (store.alloc v0) hcellExt hcell1
                have hsizeRel : (store1.release nextAddr).cells.size = nextAddr + 1 := by
                  rw [store_release_cells_size, hsize1, store_alloc_cells_size, hsize]
                obtain ⟨k2, store2, hsize2, hrun2⟩ :=
                  extractPureAt_deliver p fuel (nextAddr + 1) (env ++ [vRet]) body v nextAddr'
                    stack (store1.release nextAddr) h hsizeRel
                refine ⟨1 + k1 + k2, store2, hsize2, ?_⟩
                have hstep0 : Core.step p ⟨.cell init thunk body, env, stack, store⟩ =
                    .next ⟨tb, ρ, .cell nextAddr :: .call env body :: stack, store.alloc v0⟩ := by
                  simp [Core.step, hi, hsize, hs, apply, callFn, hinv]
                have hmid : Machine.run (Core.step p) (k1 + 1) ⟨.cell init thunk body, env, stack, store⟩ =
                    .next ⟨body, env ++ [vRet], stack, store1.release nextAddr⟩ := by
                  have hd : deliver p vRet (.cell nextAddr :: .call env body :: stack) store1 =
                      .next ⟨body, env ++ [vRet], stack, store1.release nextAddr⟩ := rfl
                  exact machine_run_one_next hstep0 (hrun1.trans hd)
                have hk : 1 + k1 + k2 = (k1 + 1) + k2 := by omega
                rw [hk]
                exact machine_run_trans_next hmid hrun2
          | cont _ _ | label _ _ => simp [hi, hs] at h
    | cellTail init thunk =>
      simp only [extractPureAt] at h
      cases hi : init.eval env with
      | none => simp [hi] at h
      | some v0 =>
        cases hs : evalScope env thunk (.ref nextAddr 0 []) with
        | none => simp [hi, hs] at h
        | some c =>
          cases c with
          | fn fn caps vs =>
            simp only [hi, hs] at h
            cases hinv : invoke p fn caps vs with
            | none => simp [hinv] at h
            | some res =>
              rcases res with ⟨tb, ρ⟩
              simp only [hinv] at h
              cases hcellExt : extractCell p fuel nextAddr ρ v0 tb with
              | none => simp [hcellExt] at h
              | some r1 =>
                rcases r1 with ⟨vRet, vFinal⟩
                simp only [hcellExt, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have hcell1 : (store.alloc v0).cells[nextAddr]? = some (some v0) := by
                  rw [← hsize]; exact store_alloc_getElem?_self store v0
                obtain ⟨k1, store1, hsize1, _, hrun1⟩ :=
                  extractCell_deliver p fuel nextAddr ρ v0 tb vRet vFinal
                    (.cell nextAddr :: stack) (store.alloc v0) hcellExt hcell1
                have hsizeRel : (store1.release nextAddr).cells.size = nextAddr + 1 := by
                  rw [store_release_cells_size, hsize1, store_alloc_cells_size, hsize]
                refine ⟨k1 + 1, store1.release nextAddr, hsizeRel, ?_⟩
                have hstep0 : Core.step p ⟨.cellTail init thunk, env, stack, store⟩ =
                    .next ⟨tb, ρ, .cell nextAddr :: stack, store.alloc v0⟩ := by
                  simp [Core.step, hi, hsize, hs, apply, callFn, hinv]
                have hd : deliver p vRet (.cell nextAddr :: stack) store1 =
                    deliver p vRet stack (store1.release nextAddr) := rfl
                exact machine_run_one_next hstep0 (hrun1.trans hd)
          | cont _ _ | label _ _ => simp [hi, hs] at h
    | _ => simp [extractPureAt] at h

/-- **Main Functional Evaluator Soundness Theorem (`extractPure_sound`)**:
    Whenever `extractPure p fuel env tm = some v`, starting from any store with empty cell heap
    (`store.cells.size = 0`) and empty stack `[]`, there exists `k : Nat` such that
    `Machine.run (Core.step p) k ⟨tm, env, [], store⟩ = .halt v`. -/
theorem extractPure_sound {p : Core.Program} {fuel : Nat} {env : Env} {tm : Tm} {v : Value}
    {store : Store Frame}
    (hcells : store.cells.size = 0)
    (hext : extractPure p fuel env tm = some v) :
    ∃ k : Nat, Machine.run (Core.step p) k ⟨tm, env, [], store⟩ = .halt v := by
  unfold extractPure at hext
  cases h : extractPureAt p fuel 0 env tm with
  | none => simp [h] at hext
  | some res =>
    rcases res with ⟨v', nextAddr'⟩
    simp only [h, Option.map_some, Option.some.injEq] at hext
    subst hext
    obtain ⟨k, _, _, hrun⟩ := extractPureAt_deliver p fuel 0 env tm v' nextAddr' [] store h hcells
    exact ⟨k, hrun⟩

/-- Whole-program corollary for `Core.init p`: if `extractPure p fuel [] p.main = some v`,
    then `Core.init p` halts with `.halt v`. -/
theorem extractPure_init_sound {p : Core.Program} {fuel : Nat} {v : Value}
    (hext : extractPure p fuel [] p.main = some v) :
    ∃ k : Nat, Machine.run (Core.step p) k (Core.init p) = .halt v :=
  extractPure_sound (store := (Core.init p).store) rfl hext

/-! ## Single-Cell `&mut` State-Passing Semantics (`extractMutFn`, `extractMutCell`) -/

/-- Fuel-bounded state-passing evaluator for a Glorious Core function `fn` taking a single
    `&mut T` cell reference (first parameter) plus `extraArgs`:
    `s ↦ some (ret, s')`, where `ret` is the return value and `s'` is the updated cell state
    at the end of the call. -/
def extractMutFn (p : Core.Program) (fuel : Nat) (fn : Nat)
    (caps extraArgs : List Value) (addr : Nat) (s : Value) : Option (Value × Value) :=
  match invoke p fn caps (.ref addr 0 [] :: extraArgs) with
  | some (body, ρ) => extractCell p fuel addr ρ s body
  | none => none

/-- Soundness of `extractMutFn` against `Core.step` / `Machine.run`:
    calling `fn` on a live cell `addr` holding `s` finishes in `k` steps, delivering `ret`
    to `stack` while updating cell `addr` in the store to `s'`. -/
theorem extractMutFn_sound {p : Core.Program} {fuel fn addr : Nat}
    {caps extraArgs : List Value} {s ret s' : Value}
    {stack : List Frame} {store : Store Frame}
    (hext : extractMutFn p fuel fn caps extraArgs addr s = some (ret, s'))
    (hcell : store.cells[addr]? = some (some s)) :
    ∃ (k : Nat) (store' : Store Frame) (body : Tm) (ρ : Env),
      invoke p fn caps (.ref addr 0 [] :: extraArgs) = some (body, ρ) ∧
      store'.cells.size = store.cells.size ∧
      store'.cells[addr]? = some (some s') ∧
      Machine.run (Core.step p) k ⟨body, ρ, stack, store⟩ = deliver p ret stack store' := by
  unfold extractMutFn at hext
  cases hinv : invoke p fn caps (.ref addr 0 [] :: extraArgs) with
  | none => simp [hinv] at hext
  | some res =>
    rcases res with ⟨body, ρ⟩
    simp only [hinv] at hext
    obtain ⟨k, store', hsize, hcell', hrun⟩ :=
      extractCell_deliver p fuel addr ρ s body ret s' stack store hext hcell
    exact ⟨k, store', body, ρ, rfl, hsize, hcell', hrun⟩

/-- Single-cell specialization of `extractMutFn` for a zero-capture, single-`&mut` Core function
    at cell address `0`: evaluates `fn(&mut T) -> R` as a fuel-bounded pure state transformer
    `s ↦ some (ret, s')`. -/
def extractMutCell (p : Core.Program) (fuel : Nat) (fn : Nat) (s : Value) : Option (Value × Value) :=
  extractMutFn p fuel fn [] [] 0 s

/-- Build a standalone Core program that allocates a single cell initialized with `initInt`,
    runs a single-`&mut` Core function `fn` (with no captures) on that cell, and returns its result. -/
def mkMutCellProgram (fns : Array Core.Fn) (fn : Nat) (initInt : Int) : Core.Program :=
  { fns := fns
    main := .let_ (.closure fn []) (.cellTail (.int initInt) (.var 0)) }

/-- **Single-Cell `&mut` Evaluator Soundness (`evalMutCell_sound`)**:
    Whenever `extractMutCell p fuel fn (.int initInt) = some (ret, s')`:
    1. Running `fn` on any store with a live cell at address `0` holding `.int initInt`
       updates cell `0` to `s'` and halts with `.halt ret`.
    2. Running the full scoped program `mkMutCellProgram p.fns fn initInt` from `Core.init`
       halts with `.halt ret`. -/
theorem evalMutCell_sound {p : Core.Program} {fuel fn : Nat} {initInt : Int} {ret s' : Value}
    (hext : extractMutCell p fuel fn (.int initInt) = some (ret, s')) :
    (∀ (store : Store Frame),
      store.cells[0]? = some (some (.int initInt)) →
      ∃ (k : Nat) (store' : Store Frame) (body : Tm) (ρ : Env),
        invoke p fn [] [.ref 0 0 []] = some (body, ρ) ∧
        store'.cells[0]? = some (some s') ∧
        Machine.run (Core.step p) k ⟨body, ρ, [], store⟩ = .halt ret) ∧
    (∃ k : Nat,
      Machine.run (Core.step (mkMutCellProgram p.fns fn initInt)) k
        (Core.init (mkMutCellProgram p.fns fn initInt)) = .halt ret) := by
  refine ⟨?_, ?_⟩
  · intro store hcell
    obtain ⟨k, store', body, ρ, hinv, _, hcell', hrun⟩ :=
      extractMutFn_sound (stack := []) hext hcell
    exact ⟨k, store', body, ρ, hinv, hcell', hrun⟩
  · -- Evaluate the scoped `mkMutCellProgram` via `extractPure_init_sound`.
    unfold extractMutCell extractMutFn at hext
    cases hinv : invoke p fn [] [.ref 0 0 []] with
    | none => simp [hinv] at hext
    | some res =>
      rcases res with ⟨body, ρ⟩
      simp only [hinv] at hext
      let q := mkMutCellProgram p.fns fn initInt
      have hinvQ : invoke q fn [] [.ref 0 0 []] = some (body, ρ) := hinv
      have hcellQ : extractCell q fuel 0 ρ (.int initInt) body = some (ret, s') := by
        -- `extractCell` depends only on `p.fns`, which is identical in `q`!
        have heqFns : ∀ (n : Nat), extractCell p n = extractCell q n := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
            have hinvEq : invoke p = invoke q := by funext g cs vs; rfl
            funext a e cv t
            unfold extractCell
            simp only [ih, hinvEq]
        rw [← heqFns fuel]; exact hext
      apply extractPure_init_sound (p := q) (fuel := fuel + 2)
      have hmain : q.main = .let_ (.closure fn []) (.cellTail (.int initInt) (.var 0)) := rfl
      rw [hmain]
      simp [extractPure, extractPureAt, Rhs.eval, evalAtoms, Atom.eval, evalScope, hinvQ, hcellQ]

/-- **Sequential Composition of Single-Cell `&mut` State Transformers (`mutCell_seq_sound`)**:
    Running `fn1` then `fn2` sequentially on a single cell at address `addr` composes their
    state-passing evaluations `s ↦ (r1, s1)` and `s1 ↦ (r2, s2)`. -/
theorem mutCell_seq_sound {p : Core.Program} {fuel fn1 fn2 addr : Nat}
    {s r1 s1 r2 s2 : Value} {store : Store Frame}
    (h1 : extractMutFn p fuel fn1 [] [] addr s = some (r1, s1))
    (h2 : extractMutFn p fuel fn2 [] [] addr s1 = some (r2, s2))
    (hcell : store.cells[addr]? = some (some s)) :
    ∃ (k : Nat) (store' : Store Frame),
      store'.cells[addr]? = some (some s2) ∧
      Machine.run (Core.step p) k
        ⟨.let_ (.closure fn1 [])
          (.call (.var 1) [.var 0]
            (.let_ (.closure fn2 [])
              (.tail (.var 3) [.var 0]))),
          [.ref addr 0 []], [], store⟩ = .halt r2 := by
  obtain ⟨k1, store1, body1, ρ1, hinv1, _, hcell1, hrun1⟩ :=
    extractMutFn_sound (stack := [.call [.ref addr 0 [], .clo fn1 []]
      (.let_ (.closure fn2 []) (.tail (.var 3) [.var 0]))]) h1 hcell
  obtain ⟨k2, store2, body2, ρ2, hinv2, _, hcell2, hrun2⟩ :=
    extractMutFn_sound (stack := []) h2 hcell1
  refine ⟨1 + 1 + k1 + 1 + 1 + k2, store2, hcell2, ?_⟩
  have hs0 : Core.step p
      ⟨.let_ (.closure fn1 []) (.call (.var 1) [.var 0] (.let_ (.closure fn2 []) (.tail (.var 3) [.var 0]))),
        [.ref addr 0 []], [], store⟩ =
      .next ⟨.call (.var 1) [.var 0] (.let_ (.closure fn2 []) (.tail (.var 3) [.var 0])),
        [.ref addr 0 [], .clo fn1 []], [], store⟩ := by
    simp [Core.step, Rhs.eval, evalAtoms]
  have hs1 : Core.step p
      ⟨.call (.var 1) [.var 0] (.let_ (.closure fn2 []) (.tail (.var 3) [.var 0])),
        [.ref addr 0 [], .clo fn1 []], [], store⟩ =
      .next ⟨body1, ρ1,
        [.call [.ref addr 0 [], .clo fn1 []] (.let_ (.closure fn2 []) (.tail (.var 3) [.var 0]))],
        store⟩ := by
    simp [Core.step, evalCall, Atom.eval, evalAtoms, apply, callFn, hinv1]
  have hs2 : Core.step p
      ⟨.let_ (.closure fn2 []) (.tail (.var 3) [.var 0]),
        [.ref addr 0 [], .clo fn1 [], r1], [], store1⟩ =
      .next ⟨.tail (.var 3) [.var 0],
        [.ref addr 0 [], .clo fn1 [], r1, .clo fn2 []], [], store1⟩ := by
    simp [Core.step, Rhs.eval, evalAtoms]
  have hs3 : Core.step p
      ⟨.tail (.var 3) [.var 0],
        [.ref addr 0 [], .clo fn1 [], r1, .clo fn2 []], [], store1⟩ =
      .next ⟨body2, ρ2, [], store1⟩ := by
    simp [Core.step, evalCall, Atom.eval, evalAtoms, apply, callFn, hinv2]
  have htail : Machine.run (Core.step p) (k2 + 1 + 1)
      ⟨.let_ (.closure fn2 []) (.tail (.var 3) [.var 0]),
        [.ref addr 0 [], .clo fn1 [], r1], [], store1⟩ = .halt r2 :=
    machine_run_one_next hs2 (machine_run_one_next hs3 hrun2)
  have hmid : Machine.run (Core.step p) (k1 + 1 + 1)
      ⟨.let_ (.closure fn1 []) (.call (.var 1) [.var 0] (.let_ (.closure fn2 []) (.tail (.var 3) [.var 0]))),
        [.ref addr 0 []], [], store⟩ =
      .next ⟨.let_ (.closure fn2 []) (.tail (.var 3) [.var 0]),
        [.ref addr 0 [], .clo fn1 [], r1], [], store1⟩ := by
    have hd : deliver p r1
        [.call [.ref addr 0 [], .clo fn1 []] (.let_ (.closure fn2 []) (.tail (.var 3) [.var 0]))] store1 =
        .next ⟨.let_ (.closure fn2 []) (.tail (.var 3) [.var 0]),
          [.ref addr 0 [], .clo fn1 [], r1], [], store1⟩ := rfl
    exact machine_run_one_next hs0 (machine_run_one_next hs1 (hrun1.trans hd))
  have hk : 1 + 1 + k1 + 1 + 1 + k2 = (k1 + 1 + 1) + (k2 + 1 + 1) := by omega
  rw [hk]
  exact machine_run_trans_next hmid htail

/-! ## Byte-Laid Memory Evaluator (`extractLaid`, `Tm.cellL`, `Tm.cellTailL`, laid-out `MemOp`) -/

/-- Helper: laid-out `MemOp` evaluation on `store` depends only on `store.mem` and `store.held`. -/
private theorem store_memOp_laid_eq {store : Store Frame} {op : MemOp} {vs : List Value}
    {r : Value} {mem' : Memory} {held' : Held}
    (hop : (∃ l, op = .loadL l) ∨ (∃ l, op = .storeL l) ∨ (∃ l, op = .swapL l) ∨
      (∃ l, op = .tagL l) ∨ (∃ l, op = .focusL l))
    (hvs : ∀ a rest, vs ≠ .int a :: rest)
    (heval : MemOp.evalLaid store.mem store.held op vs = some (r, mem', held')) :
    store.memOp op vs = some (r, { store with mem := mem', held := held' }) := by
  cases store with | mk conts labels cells mem held =>
  rcases hop with ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
  · unfold Store.memOp; dsimp only
    cases vs with
    | nil => simp [heval]
    | cons v0 rest =>
      cases v0 with
      | int a => exact absurd rfl (hvs a rest)
      | _ => simp [heval]

/-- Helper: `Store.release a` for `memBase ≤ a` updates only `store.mem`. -/
private theorem store_release_laid_eq {store : Store Frame} {a : Nat} (hge : memBase ≤ a) :
    store.release a =
      { store with mem := if store.mem.blocks.contains a then (store.mem.free a).getD {} else store.mem } := by
  cases store with | mk conts labels cells mem held =>
  simp only [Store.release, hge, ↓reduceIte]
  split <;> rfl

/-- Helper: `Store.allocLaid` depends only on `store.mem` and `store.held`. -/
private theorem store_allocLaid_eq {store : Store Frame} {l : Laid} {v : Value}
    {a : Nat} {mem1 mem2 : Memory} {held2 : Held}
    (halloc : store.mem.alloc l.size l.align = (a, mem1))
    (hwrite : l.lay.write mem1 store.held a v = some (mem2, held2)) :
    store.allocLaid l v = some (a, { store with mem := mem2, held := held2 }) := by
  cases store with | mk conts labels cells mem held =>
  simp [Store.allocLaid, halloc, hwrite]

/-- Predicate for the 5 laid-out memory operations handled by `extractLaid`. -/
def isLaidMemOp : MemOp → Bool
  | .loadL _ | .storeL _ | .swapL _ | .tagL _ | .focusL _ => true
  | _ => false

/-- Fuel-bounded functional evaluator supporting byte-laid stack cells (`Tm.cellL`, `Tm.cellTailL`)
    and laid-out memory operations (`loadL`, `storeL`, `swapL`, `tagL`, `focusL`), threading
    `(mem, held)` directly. -/
def extractLaid (p : Core.Program) :
    Nat → Env → Memory → Held → Tm → Option (Value × Memory × Held)
  | 0, _, _, _, _ => none
  | fuel + 1, env, mem, held, tm =>
    match tm with
    | .ret a => (a.eval env).map (·, mem, held)
    | .let_ rhs body =>
      match rhs.eval env with
      | some v => extractLaid p fuel (env ++ [v]) mem held body
      | none => none
    | .call f args body =>
      match evalCall env f args with
      | some (.fn fn caps vs) =>
        match invoke p fn caps vs with
        | some (fb, ρ) =>
          match extractLaid p fuel ρ mem held fb with
          | some (v1, mem1, held1) => extractLaid p fuel (env ++ [v1]) mem1 held1 body
          | none => none
        | none => none
      | _ => none
    | .tail f args =>
      match evalCall env f args with
      | some (.fn fn caps vs) =>
        match invoke p fn caps vs with
        | some (fb, ρ) => extractLaid p fuel ρ mem held fb
        | none => none
      | _ => none
    | .case args clauses body =>
      match evalAtoms env args with
      | some vs =>
        match selectClause clauses vs with
        | some (cb, bs) =>
          match extractLaid p fuel (env ++ bs) mem held cb with
          | some (v1, mem1, held1) => extractLaid p fuel (env ++ [v1]) mem1 held1 body
          | none => none
        | none => none
      | none => none
    | .caseTail args clauses =>
      match evalAtoms env args with
      | some vs =>
        match selectClause clauses vs with
        | some (cb, bs) => extractLaid p fuel (env ++ bs) mem held cb
        | none => none
      | none => none
    | .mem op args body =>
      if isLaidMemOp op then
        match evalAtoms env args with
        | some vs =>
          match vs with
          | .int _ :: _ => none
          | _ =>
            match MemOp.evalLaid mem held op vs with
            | some (r, mem1, held1) => extractLaid p fuel (env ++ [r]) mem1 held1 body
            | none => none
        | none => none
      else none
    | .cellL l init thunk body =>
      match init.eval env with
      | some v0 =>
        let (a, mem1) := mem.alloc l.size l.align
        if memBase ≤ a then
          match l.lay.write mem1 held a v0 with
          | some (mem2, held2) =>
            match evalScope env thunk (.ref a 0 []) with
            | some (.fn fn caps vs) =>
              match invoke p fn caps vs with
              | some (tb, ρ) =>
                match extractLaid p fuel ρ mem2 held2 tb with
                | some (vRet, mem3, held3) =>
                  let mem4 := if mem3.blocks.contains a then (mem3.free a).getD {} else mem3
                  extractLaid p fuel (env ++ [vRet]) mem4 held3 body
                | none => none
              | none => none
            | _ => none
          | none => none
        else none
      | none => none
    | .cellTailL l init thunk =>
      match init.eval env with
      | some v0 =>
        let (a, mem1) := mem.alloc l.size l.align
        if memBase ≤ a then
          match l.lay.write mem1 held a v0 with
          | some (mem2, held2) =>
            match evalScope env thunk (.ref a 0 []) with
            | some (.fn fn caps vs) =>
              match invoke p fn caps vs with
              | some (tb, ρ) =>
                match extractLaid p fuel ρ mem2 held2 tb with
                | some (vRet, mem3, held3) =>
                  let mem4 := if mem3.blocks.contains a then (mem3.free a).getD {} else mem3
                  some (vRet, mem4, held3)
                | none => none
              | none => none
            | _ => none
          | none => none
        else none
      | none => none
    | _ => none

/-- Stack-polymorphic soundness of `extractLaid` against `Core.step` / `Machine.run`:
    whenever `extractLaid` succeeds with `(v, mem', held')`, the CEK machine delivers `v` to
    `stack` in some `k` steps with `{ store with mem := mem', held := held' }`. -/
theorem extractLaid_deliver (p : Core.Program) :
    ∀ (fuel : Nat) (env : Env) (mem : Memory) (held : Held) (tm : Tm)
      (v : Value) (mem' : Memory) (held' : Held) (stack : List Frame) (store : Store Frame),
      extractLaid p fuel env mem held tm = some (v, mem', held') →
      store.mem = mem → store.held = held →
      ∃ k : Nat,
        Machine.run (Core.step p) k ⟨tm, env, stack, store⟩ =
          deliver p v stack { store with mem := mem', held := held' }
  | 0, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [extractLaid] at h
  | fuel + 1, env, mem, held, tm, v, mem', held', stack, store, h, hmem, hheld => by
    cases tm with
    | ret a =>
      simp only [extractLaid] at h
      cases ha : a.eval env with
      | none => simp [ha] at h
      | some va =>
        simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        refine ⟨1, ?_⟩
        rw [machine_run_one]
        cases store; subst hmem; subst hheld
        simp [Core.step, ha]
    | let_ rhs body =>
      simp only [extractLaid] at h
      cases hr : rhs.eval env with
      | none => simp [hr] at h
      | some vr =>
        simp only [hr] at h
        obtain ⟨k, hrun⟩ := extractLaid_deliver p fuel (env ++ [vr]) mem held body v mem' held' stack store h hmem hheld
        exact ⟨k + 1, machine_run_one_next (by simp [Core.step, hr]) hrun⟩
    | call f args body =>
      simp only [extractLaid] at h
      cases hcall : evalCall env f args with
      | none => simp [hcall] at h
      | some c =>
        cases c with
        | fn fn caps vs =>
          simp only [hcall] at h
          cases hinv : invoke p fn caps vs with
          | none => simp [hinv] at h
          | some res =>
            rcases res with ⟨fb, ρ⟩
            simp only [hinv] at h
            cases h1 : extractLaid p fuel ρ mem held fb with
            | none => simp [h1] at h
            | some res1 =>
              rcases res1 with ⟨v1, mem1, held1⟩
              simp only [h1] at h
              obtain ⟨k1, hrun1⟩ :=
                extractLaid_deliver p fuel ρ mem held fb v1 mem1 held1 (.call env body :: stack) store h1 hmem hheld
              obtain ⟨k2, hrun2⟩ :=
                extractLaid_deliver p fuel (env ++ [v1]) mem1 held1 body v mem' held' stack
                  { store with mem := mem1, held := held1 } h rfl rfl
              have hstep0 : Core.step p ⟨.call f args body, env, stack, store⟩ =
                  .next ⟨fb, ρ, .call env body :: stack, store⟩ := by
                simp [Core.step, hcall, apply, callFn, hinv]
              have hd : deliver p v1 (.call env body :: stack) { store with mem := mem1, held := held1 } =
                  .next ⟨body, env ++ [v1], stack, { store with mem := mem1, held := held1 }⟩ := rfl
              exact ⟨1 + k1 + k2, by
                rw [show 1 + k1 + k2 = (k1 + 1) + k2 by omega]
                exact machine_run_trans_next (machine_run_one_next hstep0 (hrun1.trans hd)) hrun2⟩
        | cont _ _ | label _ _ => simp [hcall] at h
    | tail f args =>
      simp only [extractLaid] at h
      cases hcall : evalCall env f args with
      | none => simp [hcall] at h
      | some c =>
        cases c with
        | fn fn caps vs =>
          simp only [hcall] at h
          cases hinv : invoke p fn caps vs with
          | none => simp [hinv] at h
          | some res =>
            rcases res with ⟨fb, ρ⟩
            simp only [hinv] at h
            obtain ⟨k, hrun⟩ := extractLaid_deliver p fuel ρ mem held fb v mem' held' stack store h hmem hheld
            have hstep0 : Core.step p ⟨.tail f args, env, stack, store⟩ = .next ⟨fb, ρ, stack, store⟩ := by
              simp [Core.step, hcall, apply, callFn, hinv]
            exact ⟨k + 1, machine_run_one_next hstep0 hrun⟩
        | cont _ _ | label _ _ => simp [hcall] at h
    | case args clauses body =>
      simp only [extractLaid] at h
      cases ha : evalAtoms env args with
      | none => simp [ha] at h
      | some vs =>
        simp only [ha] at h
        cases hsel : selectClause clauses vs with
        | none => simp [hsel] at h
        | some res =>
          rcases res with ⟨cb, bs⟩
          simp only [hsel] at h
          cases h1 : extractLaid p fuel (env ++ bs) mem held cb with
          | none => simp [h1] at h
          | some res1 =>
            rcases res1 with ⟨v1, mem1, held1⟩
            simp only [h1] at h
            obtain ⟨k1, hrun1⟩ :=
              extractLaid_deliver p fuel (env ++ bs) mem held cb v1 mem1 held1 (.call env body :: stack) store h1 hmem hheld
            obtain ⟨k2, hrun2⟩ :=
              extractLaid_deliver p fuel (env ++ [v1]) mem1 held1 body v mem' held' stack
                { store with mem := mem1, held := held1 } h rfl rfl
            have hstep0 : Core.step p ⟨.case args clauses body, env, stack, store⟩ =
                .next ⟨cb, env ++ bs, .call env body :: stack, store⟩ := by
              simp [Core.step, ha, hsel]
            have hd : deliver p v1 (.call env body :: stack) { store with mem := mem1, held := held1 } =
                .next ⟨body, env ++ [v1], stack, { store with mem := mem1, held := held1 }⟩ := rfl
            exact ⟨1 + k1 + k2, by
              rw [show 1 + k1 + k2 = (k1 + 1) + k2 by omega]
              exact machine_run_trans_next (machine_run_one_next hstep0 (hrun1.trans hd)) hrun2⟩
    | caseTail args clauses =>
      simp only [extractLaid] at h
      cases ha : evalAtoms env args with
      | none => simp [ha] at h
      | some vs =>
        simp only [ha] at h
        cases hsel : selectClause clauses vs with
        | none => simp [hsel] at h
        | some res =>
          rcases res with ⟨cb, bs⟩
          simp only [hsel] at h
          obtain ⟨k, hrun⟩ := extractLaid_deliver p fuel (env ++ bs) mem held cb v mem' held' stack store h hmem hheld
          have hstep0 : Core.step p ⟨.caseTail args clauses, env, stack, store⟩ =
              .next ⟨cb, env ++ bs, stack, store⟩ := by
            simp [Core.step, ha, hsel]
          exact ⟨k + 1, machine_run_one_next hstep0 hrun⟩
    | mem op args body =>
      simp only [extractLaid] at h
      cases his : isLaidMemOp op with
      | false => simp [his] at h
      | true =>
        simp only [his, ↓reduceIte] at h
        have hopCases : (∃ l, op = .loadL l) ∨ (∃ l, op = .storeL l) ∨ (∃ l, op = .swapL l) ∨
            (∃ l, op = .tagL l) ∨ (∃ l, op = .focusL l) := by
          cases op <;> simp [isLaidMemOp] at his
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr (Or.inl ⟨_, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))
        cases ha : evalAtoms env args with
        | none => simp [ha] at h
        | some vs =>
          simp only [ha] at h
          have hnotInt : ∀ a rest, vs ≠ .int a :: rest := by
            intro a rest heq; rw [heq] at h; simp at h
          split at h
          · cases h
          · cases hev : MemOp.evalLaid mem held op vs with
            | none => simp [hev] at h
            | some res =>
              rcases res with ⟨r, mem1, held1⟩
              simp only [hev] at h
              have hmOp := store_memOp_laid_eq hopCases hnotInt (by rw [hmem, hheld]; exact hev)
              obtain ⟨k, hrun⟩ :=
                extractLaid_deliver p fuel (env ++ [r]) mem1 held1 body v mem' held' stack
                  { store with mem := mem1, held := held1 } h rfl rfl
              exact ⟨k + 1, machine_run_one_next (by simp [Core.step, ha, hmOp]) hrun⟩
    | cellL l init thunk body =>
      simp only [extractLaid] at h
      cases hi : init.eval env with
      | none => simp [hi] at h
      | some v0 =>
        simp only [hi] at h
        cases halloc : mem.alloc l.size l.align with
        | mk a mem1 =>
          simp only [halloc] at h
          split at h
          · next hge =>
            cases hw : l.lay.write mem1 held a v0 with
            | none => simp [hw] at h
            | some resW =>
              rcases resW with ⟨mem2, held2⟩
              simp only [hw] at h
              cases hs : evalScope env thunk (.ref a 0 []) with
              | none => simp [hs] at h
              | some c =>
                cases c with
                | fn fn caps vs =>
                  simp only [hs] at h
                  cases hinv : invoke p fn caps vs with
                  | none => simp [hinv] at h
                  | some resI =>
                    rcases resI with ⟨tb, ρ⟩
                    simp only [hinv] at h
                    cases h1 : extractLaid p fuel ρ mem2 held2 tb with
                    | none => simp [h1] at h
                    | some res1 =>
                      rcases res1 with ⟨vRet, mem3, held3⟩
                      simp only [h1] at h
                      let store2 : Store Frame := { store with mem := mem2, held := held2 }
                      let store3 : Store Frame := { store with mem := mem3, held := held3 }
                      let mem4 := if mem3.blocks.contains a then (mem3.free a).getD {} else mem3
                      let store4 : Store Frame := { store with mem := mem4, held := held3 }
                      obtain ⟨k1, hrun1⟩ :=
                        extractLaid_deliver p fuel ρ mem2 held2 tb vRet mem3 held3
                          (.cell a :: .call env body :: stack) store2 h1 rfl rfl
                      obtain ⟨k2, hrun2⟩ :=
                        extractLaid_deliver p fuel (env ++ [vRet]) mem4 held3 body v mem' held' stack
                          store4 h rfl rfl
                      have hallStore : store.allocLaid l v0 = some (a, store2) :=
                        store_allocLaid_eq (by rw [hmem]; exact halloc) (by rw [hheld]; exact hw)
                      have hstep0 : Core.step p ⟨.cellL l init thunk body, env, stack, store⟩ =
                          .next ⟨tb, ρ, .cell a :: .call env body :: stack, store2⟩ := by
                        simp [Core.step, hi, hallStore, hs, apply, callFn, hinv]
                      have hrelEq : store3.release a = store4 := store_release_laid_eq hge
                      have hd : deliver p vRet (.cell a :: .call env body :: stack) store3 =
                          .next ⟨body, env ++ [vRet], stack, store4⟩ := by
                        simp [deliver, hrelEq]
                      exact ⟨1 + k1 + k2, by
                        rw [show 1 + k1 + k2 = (k1 + 1) + k2 by omega]
                        exact machine_run_trans_next (machine_run_one_next hstep0 (hrun1.trans hd)) hrun2⟩
                | cont _ _ | label _ _ => simp [hs] at h
          · cases h
    | cellTailL l init thunk =>
      simp only [extractLaid] at h
      cases hi : init.eval env with
      | none => simp [hi] at h
      | some v0 =>
        simp only [hi] at h
        cases halloc : mem.alloc l.size l.align with
        | mk a mem1 =>
          simp only [halloc] at h
          split at h
          · next hge =>
            cases hw : l.lay.write mem1 held a v0 with
            | none => simp [hw] at h
            | some resW =>
              rcases resW with ⟨mem2, held2⟩
              simp only [hw] at h
              cases hs : evalScope env thunk (.ref a 0 []) with
              | none => simp [hs] at h
              | some c =>
                cases c with
                | fn fn caps vs =>
                  simp only [hs] at h
                  cases hinv : invoke p fn caps vs with
                  | none => simp [hinv] at h
                  | some resI =>
                    rcases resI with ⟨tb, ρ⟩
                    simp only [hinv] at h
                    cases h1 : extractLaid p fuel ρ mem2 held2 tb with
                    | none => simp [h1] at h
                    | some res1 =>
                      rcases res1 with ⟨vRet, mem3, held3⟩
                      simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl, rfl⟩
                      let store2 : Store Frame := { store with mem := mem2, held := held2 }
                      let store3 : Store Frame := { store with mem := mem3, held := held3 }
                      obtain ⟨k1, hrun1⟩ :=
                        extractLaid_deliver p fuel ρ mem2 held2 tb vRet mem3 held3
                          (.cell a :: stack) store2 h1 rfl rfl
                      have hallStore : store.allocLaid l v0 = some (a, store2) :=
                        store_allocLaid_eq (by rw [hmem]; exact halloc) (by rw [hheld]; exact hw)
                      have hstep0 : Core.step p ⟨.cellTailL l init thunk, env, stack, store⟩ =
                          .next ⟨tb, ρ, .cell a :: stack, store2⟩ := by
                        simp [Core.step, hi, hallStore, hs, apply, callFn, hinv]
                      have hrelEq : store3.release a =
                          { store with mem := if mem3.blocks.contains a then (mem3.free a).getD {} else mem3,
                                       held := held3 } := store_release_laid_eq hge
                      have hd : deliver p vRet (.cell a :: stack) store3 =
                          deliver p vRet stack { store with
                            mem := if mem3.blocks.contains a then (mem3.free a).getD {} else mem3,
                            held := held3 } := by
                        simp [deliver, hrelEq]
                      exact ⟨k1 + 1, machine_run_one_next hstep0 (hrun1.trans hd)⟩
                | cont _ _ | label _ _ => simp [hs] at h
          · cases h
    | _ => simp [extractLaid] at h

/-- Whole-program corollary for `Core.init p`: if `extractLaid` succeeds from `Core.init p`'s
    initial memory and held table, then `Core.init p` halts with `.halt v`. -/
theorem extractLaid_init_sound {p : Core.Program} {fuel : Nat} {v : Value}
    {mem' : Memory} {held' : Held}
    (hext : extractLaid p fuel [] (Core.init p).store.mem (Core.init p).store.held p.main =
      some (v, mem', held')) :
    ∃ k : Nat, Machine.run (Core.step p) k (Core.init p) = .halt v := by
  obtain ⟨k, hrun⟩ := extractLaid_deliver p fuel [] (Core.init p).store.mem (Core.init p).store.held
    p.main v mem' held' [] (Core.init p).store hext rfl rfl
  exact ⟨k, hrun⟩

end Glorious.Formal
