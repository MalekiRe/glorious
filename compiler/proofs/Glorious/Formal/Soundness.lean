module

public import Glorious.Formal.Layout

/-!
# Layer 1 Soundness: Type, Effect, Coverage, and Cleanup Safety (F1, F2, F9, F10)

Proves Progress, Preservation, and Multi-Step Safety directly over `Glorious.Core.step`
and `Glorious.Machine.run`.

Every well-typed Core program (`ProgramOk ctx p` with `ctx.mainEff = []`) never gets stuck
from type confusion (F1), unhandled effects (F2), non-exhaustive pattern clauses (F10),
or bad cleanup frames (F9). The only possible `.stuck` causes remaining at Layer 1 are
explicitly classified in `Fault`:
- `Fault.prim`: defined arithmetic/conversion/float stops (overflow, div-by-zero, shift, `below`)
- `Fault.oom`: exhausting `memBase` cell addresses
- `Fault.contUsed`: re-using an already-consumed continuation (eliminated in `Ownership.lean`, F3)
- `Fault.deadLabel`: applying an expired label (eliminated in `Borrows.lean`, F4)
- `Fault.deadCell`: accessing a released cell or mismatched path (eliminated in `Borrows.lean`, F5)
-/

@[expose] public section

namespace Glorious.Formal

open Glorious Core

/-! ## Classified Layer-1 faults -/

/-- The atom in `tm` that `Core.step` evaluates as a continuation callee/target in the next step. -/
def activeContCallee : Tm → Option Atom
  | .call f _ _ | .tail f _ | .label f _ | .labelTail f
  | .cancel f _ | .cell _ f _ | .cellTail _ f
  | .cellL _ _ f _ | .cellTailL _ _ f | .lend _ _ f _ _ _ => some f
  | _ => none

/-- The atom in `tm` that `Core.step` evaluates as a label jump target in the next step. -/
def activeLabelCallee : Tm → Option Atom
  | .call f _ _ | .tail f _ => some f
  | _ => none

/-- The only ways a Layer-1 well-typed Core state may step to `.stuck`.
    Every constructor is tied to the actual term `s.tm` about to execute in the next step,
    so non-faulting states satisfy `¬ Fault p s`. -/
inductive Fault (p : Core.Program) (s : Core.State) : Prop where
  /-- Defined primitive stop (checked integer overflow, div/rem by zero, shift, `below`, float trap). -/
  | prim {prim : Prim} {args : List Atom} {body : Tm} {vs : List Value} :
      s.tm = .let_ (.prim prim args) body →
      evalAtoms s.env args = some vs →
      prim.eval vs = none →
      Fault p s
  /-- Memory address space exhausted (`cells.size + 1 ≥ memBase`). -/
  | oom :
      memBase ≤ s.store.cells.size + 1 →
      Fault p s
  /-- Attempting to resume or cancel an already-consumed one-shot continuation in the current step. -/
  | contUsed {f : Atom} (id : Nat) :
      activeContCallee s.tm = some f →
      f.eval s.env = some (.cont id) →
      takeCont s.store.conts id = none →
      Fault p s
  /-- Attempting to jump to an expired label in the current step. -/
  | deadLabel {f : Atom} (id : Nat) :
      activeLabelCallee s.tm = some f →
      f.eval s.env = some (.label id) →
      findLabel Frame.asLabel id s.stack = none →
      Fault p s
  /-- Accessing a released memory cell (`cells[a]? = some none` or freed laid-out block; ruled out in Layer 2). -/
  | deadCell {op : MemOp} {args : List Atom} {body : Tm} {a b : Nat} {path : List PathStep} {rest : List Value} :
      s.tm = .mem op args body →
      evalAtoms s.env args = some (.ref a b path :: rest) →
      (s.store.cells[a]? = some none ∨
        (memBase ≤ a ∧ s.store.memOp op (.ref a b path :: rest) = none)) →
      Fault p s
  /-- Pure `Core.step` encountered a host I/O call (handled cleanly by `Core.stepIO`; excluded from `FaultIO`). -/
  | host {id : Nat} {args : List Atom} {body : Tm} :
      s.tm = .host id args body →
      Fault p s

/-- The only ways a Layer-1 well-typed Core state may fault under `Core.stepIO`.
    Unlike pure `Fault`, safe host I/O calls (`Tm.host`) step cleanly under `Core.stepIO`
    and are NOT faults here! -/
inductive FaultIO (p : Core.Program) (s : Core.State) : Prop where
  /-- Defined primitive stop (checked integer overflow, div/rem by zero, shift, `below`, float trap). -/
  | prim {prim : Prim} {args : List Atom} {body : Tm} {vs : List Value} :
      s.tm = .let_ (.prim prim args) body →
      evalAtoms s.env args = some vs →
      prim.eval vs = none →
      FaultIO p s
  /-- Memory address space exhausted (`cells.size + 1 ≥ memBase`). -/
  | oom :
      memBase ≤ s.store.cells.size + 1 →
      FaultIO p s
  /-- Attempting to resume or cancel an already-consumed one-shot continuation in the current step. -/
  | contUsed {f : Atom} (id : Nat) :
      activeContCallee s.tm = some f →
      f.eval s.env = some (.cont id) →
      takeCont s.store.conts id = none →
      FaultIO p s
  /-- Attempting to jump to an expired label in the current step. -/
  | deadLabel {f : Atom} (id : Nat) :
      activeLabelCallee s.tm = some f →
      f.eval s.env = some (.label id) →
      findLabel Frame.asLabel id s.stack = none →
      FaultIO p s
  /-- Accessing a released memory cell (`cells[a]? = some none` or freed laid-out block; ruled out in Layer 2). -/
  | deadCell {op : MemOp} {args : List Atom} {body : Tm} {a b : Nat} {path : List PathStep} {rest : List Value} :
      s.tm = .mem op args body →
      evalAtoms s.env args = some (.ref a b path :: rest) →
      (s.store.cells[a]? = some none ∨
        (memBase ≤ a ∧ s.store.memOp op (.ref a b path :: rest) = none)) →
      FaultIO p s

theorem FaultIO.toFault {p : Core.Program} {s : Core.State} (hf : FaultIO p s) : Fault p s := by
  cases hf with
  | prim h1 h2 h3 => exact .prim h1 h2 h3
  | oom h => exact .oom h
  | contUsed id h1 h2 h3 => exact .contUsed id h1 h2 h3
  | deadLabel id h1 h2 h3 => exact .deadLabel id h1 h2 h3
  | deadCell h1 h2 h3 => exact .deadCell h1 h2 h3

theorem Fault.toFaultIO_of_not_host {p : Core.Program} {s : Core.State}
    (hf : Fault p s) (hnot : ∀ id args body, s.tm ≠ .host id args body) :
    FaultIO p s := by
  cases hf with
  | prim h1 h2 h3 => exact .prim h1 h2 h3
  | oom h => exact .oom h
  | contUsed id h1 h2 h3 => exact .contUsed id h1 h2 h3
  | deadLabel id h1 h2 h3 => exact .deadLabel id h1 h2 h3
  | deadCell h1 h2 h3 => exact .deadCell h1 h2 h3
  | host htm => exact absurd htm (hnot _ _ _)

/-! ## `IdsUnique` preservation helpers -/

theorem contsIds_append_some (cs : Conts Frame) (seg : List Frame) :
    contsIds (cs ++ [some seg]) = contsIds cs ++ stackIds seg := by
  induction cs with
  | nil => simp [contsIds]
  | cons c rest ih =>
    cases c with
    | none => simp [contsIds, ih]
    | some s => simp [contsIds, ih, List.append_assoc]

theorem takeCont_ids_perm :
    ∀ {cs : Conts Frame} {id : Nat} {seg : List Frame} {cs' : Conts Frame},
      takeCont cs id = some (seg, cs') →
      (contsIds cs).Perm (stackIds seg ++ contsIds cs')
  | [], _, _, _, h => by simp [takeCont] at h
  | c :: cs, 0, seg, cs', h => by
    simp only [takeCont] at h
    cases c with
    | none => cases h
    | some s =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [contsIds]
  | c :: cs, id + 1, seg, cs', h => by
    simp only [takeCont] at h
    cases ht : takeCont cs id with
    | none => rw [ht] at h; cases h
    | some res =>
      rcases res with ⟨x, rest⟩
      rw [ht] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := takeCont_ids_perm ht
      cases c with
      | none => simpa [contsIds] using ih
      | some s =>
        simp only [contsIds]
        have h1 : (stackIds s ++ contsIds cs).Perm (stackIds s ++ (stackIds x ++ contsIds rest)) :=
          List.Perm.append_left _ ih
        have h2 : (stackIds s ++ (stackIds x ++ contsIds rest)).Perm
            ((stackIds x ++ stackIds s) ++ contsIds rest) := by
          rw [← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
        have h3 : ((stackIds x ++ stackIds s) ++ contsIds rest).Perm
            (stackIds x ++ (stackIds s ++ contsIds rest)) := by
          rw [List.append_assoc]
        exact h1.trans (h2.trans h3)

theorem IdsUnique.pushNonId {fr : Frame} {stack : List Frame} {conts : Conts Frame} {b : Nat}
    (hnone : frameId fr = none) (h : IdsUnique stack conts b) :
    IdsUnique (fr :: stack) conts b := by
  have heq : stackIds (fr :: stack) = stackIds stack := by simp [stackIds, hnone]
  exact ⟨by rw [heq]; exact h.allBelow, by rw [heq]; exact h.nodup⟩

theorem IdsUnique.pop {fr : Frame} {stack : List Frame} {conts : Conts Frame} {b : Nat}
    (h : IdsUnique (fr :: stack) conts b) :
    IdsUnique stack conts b := by
  cases hfr : frameId fr with
  | none =>
    have heq : stackIds (fr :: stack) = stackIds stack := by simp [stackIds, hfr]
    exact ⟨by rw [← heq]; exact h.allBelow, by rw [← heq]; exact h.nodup⟩
  | some id =>
    have heq : stackIds (fr :: stack) = id :: stackIds stack := by simp [stackIds, hfr]
    have hbelow := h.allBelow
    have hnodup := h.nodup
    rw [heq, List.cons_append] at hbelow hnodup
    exact ⟨fun x hx => hbelow x (List.mem_cons_of_mem id hx), (List.nodup_cons.mp hnodup).2⟩

theorem IdsUnique.dropPrefix {a b : List Frame} {conts : Conts Frame} {bound : Nat}
    (h : IdsUnique (a ++ b) conts bound) : IdsUnique b conts bound := by
  induction a with
  | nil => exact h
  | cons _ _ ih => exact ih h.pop

theorem IdsUnique.bumpBound {stack : List Frame} {conts : Conts Frame} {b : Nat}
    (h : IdsUnique stack conts b) :
    IdsUnique stack conts (b + 1) :=
  ⟨fun id hid => Nat.lt_succ_of_lt (h.allBelow id hid), h.nodup⟩

theorem IdsUnique.pushFresh {fr : Frame} {stack : List Frame} {conts : Conts Frame} {b : Nat}
    (hfid : frameId fr = some b) (h : IdsUnique stack conts b) :
    IdsUnique (fr :: stack) conts (b + 1) := by
  have heq : stackIds (fr :: stack) = b :: stackIds stack := by simp [stackIds, hfid]
  refine ⟨?_, ?_⟩
  · intro id hid
    rw [heq, List.cons_append] at hid
    cases hid with
    | head => exact Nat.lt_succ_self b
    | tail _ hid' => exact Nat.lt_succ_of_lt (h.allBelow id hid')
  · rw [heq, List.cons_append, List.nodup_cons]
    refine ⟨?_, h.nodup⟩
    intro hmem
    exact Nat.lt_irrefl b (h.allBelow b hmem)

theorem IdsUnique.moveToCont {above below : List Frame} {fr : Frame}
    {id : Nat} {h : Handler} {ρ : Env} {body : Tm}
    {conts : Conts Frame} {bound : Nat}
    (hfr : frameId fr = some id)
    (hids : IdsUnique (above ++ fr :: below) conts bound) :
    IdsUnique below (conts ++ [some (.call ρ body :: above ++ [.handler id h])]) bound := by
  have hperm :
      (stackIds below ++ contsIds (conts ++ [some (.call ρ body :: above ++ [.handler id h])])).Perm
      (stackIds (above ++ fr :: below) ++ contsIds conts) := by
    rw [contsIds_append_some]
    have hs1 : stackIds (.call ρ body :: above ++ [.handler id h]) = stackIds above ++ [id] := by
      simp only [stackIds, List.filterMap_cons, frameId, List.filterMap_append, List.filterMap_nil]
    have hs2 : stackIds (above ++ fr :: below) = stackIds above ++ id :: stackIds below := by
      simp [stackIds, List.filterMap_append, hfr]
    rw [hs1, hs2]
    have h1 : (stackIds below ++ (contsIds conts ++ (stackIds above ++ [id]))).Perm
        ((stackIds above ++ [id]) ++ (stackIds below ++ contsIds conts)) := by
      rw [← List.append_assoc]
      exact List.perm_append_comm
    have h2 : ((stackIds above ++ [id]) ++ (stackIds below ++ contsIds conts)).Perm
        ((stackIds above ++ id :: stackIds below) ++ contsIds conts) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact List.Perm.refl _
    exact h1.trans h2
  exact ⟨fun x hx => hids.allBelow x (hperm.subset hx), hids.nodup.perm hperm.symm⟩

theorem IdsUnique.takeFromCont {seg stack : List Frame} {conts conts' : Conts Frame}
    {id bound : Nat}
    (htake : takeCont conts id = some (seg, conts'))
    (hids : IdsUnique stack conts bound) :
    IdsUnique (seg ++ stack) conts' bound := by
  have hperm0 := takeCont_ids_perm htake
  have hperm :
      (stackIds (seg ++ stack) ++ contsIds conts').Perm (stackIds stack ++ contsIds conts) := by
    rw [stackIds_append]
    have h1 : ((stackIds seg ++ stackIds stack) ++ contsIds conts').Perm
        ((stackIds stack ++ stackIds seg) ++ contsIds conts') :=
      List.Perm.append_right _ List.perm_append_comm
    have h2 : ((stackIds stack ++ stackIds seg) ++ contsIds conts').Perm
        (stackIds stack ++ contsIds conts) := by
      rw [List.append_assoc]
      exact List.Perm.append_left _ hperm0.symm
    exact h1.trans h2
  exact ⟨fun x hx => hids.allBelow x (hperm.subset hx), hids.nodup.perm hperm.symm⟩

theorem IdsUnique.cancelCont {seg stack : List Frame} {conts conts' : Conts Frame}
    {id bound : Nat} {v : Value} {ρ : Env} {body : Tm}
    (htake : takeCont conts id = some (seg, conts'))
    (hids : IdsUnique stack conts bound) :
    IdsUnique (seg ++ .yield v :: .label bound :: .call ρ body :: stack) conts' (bound + 1) := by
  have h1 := hids.takeFromCont htake
  have hperm :
      (stackIds (seg ++ .yield v :: .label bound :: .call ρ body :: stack) ++ contsIds conts').Perm
      (bound :: (stackIds (seg ++ stack) ++ contsIds conts')) := by
    simp only [stackIds, List.filterMap_append, List.filterMap_cons, frameId]
    have hp1 : (seg.filterMap frameId ++ bound :: stack.filterMap frameId).Perm
        (bound :: (seg.filterMap frameId ++ stack.filterMap frameId)) :=
      List.perm_middle
    exact List.Perm.append_right _ hp1
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx' := hperm.subset hx
    cases hx' with
    | head => exact Nat.lt_succ_self bound
    | tail _ hm => exact Nat.lt_succ_of_lt (h1.allBelow x hm)
  · apply List.Perm.nodup hperm.symm
    rw [List.nodup_cons]
    refine ⟨fun hm => Nat.lt_irrefl bound (h1.allBelow bound hm), h1.nodup⟩

/-! ## Evaluation lemmas -/

theorem atom_eval_ok {ctx : Ctx} {S : StoreTy} {env : Env} {Γ : TEnv} {a : Atom} {t : FTy}
    (henv : HasVals ctx S env Γ) (ha : HasAtom Γ a t) :
    ∃ v, a.eval env = some v ∧ HasVal ctx S v t := by
  cases ha with
  | var hi =>
    obtain ⟨v, hv, hvt⟩ := henv.getElem? hi
    exact ⟨v, hv, hvt⟩
  | int n => exact ⟨.int n, rfl, .int n⟩

theorem atoms_eval_ok {ctx : Ctx} {S : StoreTy} {env : Env} {Γ : TEnv} :
    ∀ {args : List Atom} {ts : List FTy},
      HasVals ctx S env Γ → HasAtoms Γ args ts →
      ∃ vs, evalAtoms env args = some vs ∧ HasVals ctx S vs ts
  | _, _, _, .nil => ⟨[], rfl, .nil⟩
  | _, _, henv, .cons ha has => by
    obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv ha
    obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv has
    exact ⟨v :: vs, by simp [evalAtoms, hv, hvs], .cons hvt hvst⟩

theorem follow_ok {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) :
    ∀ {path : List Nat} {v : Value} {t0 t : FTy},
      HasVal ctx S v t0 → followTy ctx t0 path = some t →
      ∃ w, v.follow path = some w ∧ HasVal ctx S w t
  | [], v, t0, t, hv, h => by
    simp only [followTy, Option.some.injEq] at h
    subst h
    exact ⟨v, rfl, hv⟩
  | i :: path, v, t0, t, hv, h => by
    cases hv with
    | data hctor hvs =>
      rename_i tag id vs fields
      simp only [followTy] at h
      obtain ⟨d, hd, hmem⟩ := hctx.ctorByTag_sound _ _ _ hctor
      simp only [hd] at h
      cases hctors : d.ctors with
      | nil => rw [hctors] at hmem; cases hmem
      | cons c rest =>
        cases rest with
        | cons _ _ => simp [hctors] at h
        | nil =>
          simp only [hctors] at h hmem
          have heq : ⟨tag, fields⟩ = c := List.mem_singleton.mp hmem
          cases heq
          cases hfield : fields[i]? with
          | none => simp [hfield] at h
          | some ft =>
            simp only [hfield] at h
            obtain ⟨fv, hfv, hfvt⟩ := hvs.getElem? hfield
            obtain ⟨w, hw, hwt⟩ := follow_ok hctx hfvt h
            exact ⟨w, by simp [Value.follow, hfv, hw], hwt⟩
    | int _ | unit | clo _ _ | cont _ | label _ | ref _ _ _ | refL _ _ _ =>
      simp [followTy] at h

theorem place_eval_ok {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok)
    {env : Env} {Γ : TEnv} {pl : Place} {t : FTy}
    (henv : HasVals ctx S env Γ) (hpl : HasPlace ctx Γ pl t) :
    ∃ v, pl.eval env = some v ∧ HasVal ctx S v t := by
  cases hpl with
  | mk hvar hfol =>
    obtain ⟨v0, hv0, hv0t⟩ := henv.getElem? hvar
    obtain ⟨w, hw, hwt⟩ := follow_ok hctx hv0t hfol
    exact ⟨w, by simp [Place.eval, hv0, hw], hwt⟩

theorem part_ok {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) :
    ∀ {path : List PathStep} {v w : Value} {t0 t : FTy},
      HasVal ctx S v t0 → partTy ctx t0 path = some t → v.part path = some w →
      HasVal ctx S w t
  | [], v, w, t0, t, hv, hpt, hp => by
    simp only [partTy, Option.some.injEq] at hpt
    simp only [Value.part, Option.some.injEq] at hp
    subst hpt; subst hp; exact hv
  | s :: path, v, w, t0, t, hv, hpt, hp => by
    cases hv with
    | data hctor hvs =>
      rename_i tag id vs fields
      simp only [Value.part] at hp
      cases hfits : s.fits tag with
      | false => simp [hfits] at hp
      | true =>
        simp only [hfits] at hp
        cases hfv : vs[s.field]? with
        | none => simp [hfv] at hp
        | some fv =>
          simp only [hfv] at hp
          simp only [partTy] at hpt
          obtain ⟨d, hd, hmem⟩ := hctx.ctorByTag_sound _ _ _ hctor
          simp only [hd] at hpt
          cases hstag : s.tag with
          | none =>
            simp only [hstag] at hpt
            cases hctors : d.ctors with
            | nil => rw [hctors] at hmem; cases hmem
            | cons c rest =>
              cases rest with
              | cons _ _ => simp [hctors] at hpt
              | nil =>
                simp only [hctors] at hpt hmem
                have heq : ⟨tag, fields⟩ = c := List.mem_singleton.mp hmem
                cases heq
                cases hft : fields[s.field]? with
                | none => simp [hft] at hpt
                | some ft =>
                  simp only [hft, Option.bind_some] at hpt
                  obtain ⟨fv', hfv', hfvt⟩ := hvs.getElem? hft
                  rw [hfv'] at hfv; cases hfv
                  exact part_ok hctx hfvt hpt hp
          | some stag =>
            simp only [hstag] at hpt
            simp only [PathStep.fits, hstag, beq_iff_eq] at hfits
            subst hfits
            cases hfind : d.ctors.find? (·.tag == stag) with
            | none => simp [hfind] at hpt
            | some c =>
              simp only [hfind] at hpt
              have hc_mem : c ∈ d.ctors := List.mem_of_find?_eq_some hfind
              have hc_tag : c.tag = stag := by
                have := List.find?_some hfind
                simpa using this
              have hctor2 := hctx.ctorByTag_complete _ _ _ hd hc_mem
              rw [hc_tag, hctor] at hctor2
              simp only [Option.some.injEq, Prod.mk.injEq] at hctor2
              rcases hctor2 with ⟨_, hfeq⟩
              cases hft : c.fields[s.field]? with
              | none => simp [hft] at hpt
              | some ft =>
                simp only [hft, Option.bind_some] at hpt
                rw [← hfeq] at hft
                obtain ⟨fv', hfv', hfvt⟩ := hvs.getElem? hft
                rw [hfv'] at hfv; cases hfv
                exact part_ok hctx hfvt hpt hp
    | int _ | unit | clo _ _ | cont _ | label _ | ref _ _ _ | refL _ _ _ =>
      simp [Value.part] at hp

theorem HasVals.set {ctx : Ctx} {S : StoreTy} :
    ∀ {vs : List Value} {ts : List FTy} {i : Nat} {v : Value} {t : FTy},
      HasVals ctx S vs ts → ts[i]? = some t → HasVal ctx S v t →
      HasVals ctx S (vs.set i v) ts
  | _, _, _, _, _, .nil, h, _ => by simp at h
  | _ :: _, t' :: _, 0, v, t, .cons _ hvs, h, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact .cons hv hvs
  | _ :: _, _ :: _, i + 1, v, t, .cons hv0 hvs, h, hv => by
    simp only [List.getElem?_cons_succ] at h
    exact .cons hv0 (hvs.set h hv)

theorem putPart_ok {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) :
    ∀ {path : List PathStep} {v w v' : Value} {t0 t : FTy},
      HasVal ctx S v t0 → partTy ctx t0 path = some t →
      HasVal ctx S w t → v.putPart path w = some v' →
      HasVal ctx S v' t0
  | [], _, w, v', t0, t, _, hpt, hw, hp => by
    simp only [partTy, Option.some.injEq] at hpt
    simp only [Value.putPart, Option.some.injEq] at hp
    subst hpt; subst hp; exact hw
  | s :: path, v, w, v', t0, t, hv, hpt, hw, hp => by
    cases hv with
    | data hctor hvs =>
      rename_i tag id vs fields
      simp only [Value.putPart] at hp
      cases hfits : s.fits tag with
      | false => simp [hfits] at hp
      | true =>
        simp only [hfits] at hp
        cases hfv : vs[s.field]? with
        | none => simp [hfv] at hp
        | some fv =>
          simp only [hfv] at hp
          cases hput : fv.putPart path w with
          | none => simp [hput] at hp
          | some fvNew =>
            simp only [hput, Option.some.injEq] at hp
            subst hp
            simp only [partTy] at hpt
            obtain ⟨d, hd, hmem⟩ := hctx.ctorByTag_sound _ _ _ hctor
            simp only [hd] at hpt
            cases hstag : s.tag with
            | none =>
              simp only [hstag] at hpt
              cases hctors : d.ctors with
              | nil => rw [hctors] at hmem; cases hmem
              | cons c rest =>
                cases rest with
                | cons _ _ => simp [hctors] at hpt
                | nil =>
                  simp only [hctors] at hpt hmem
                  have heq : ⟨tag, fields⟩ = c := List.mem_singleton.mp hmem
                  cases heq
                  cases hft : fields[s.field]? with
                  | none => simp [hft] at hpt
                  | some ft =>
                    simp only [hft, Option.bind_some] at hpt
                    obtain ⟨fv', hfv', hfvt⟩ := hvs.getElem? hft
                    rw [hfv'] at hfv; cases hfv
                    have hfnew := putPart_ok hctx hfvt hpt hw hput
                    exact .data hctor (hvs.set hft hfnew)
            | some stag =>
              simp only [hstag] at hpt
              simp only [PathStep.fits, hstag, beq_iff_eq] at hfits
              subst hfits
              cases hfind : d.ctors.find? (·.tag == stag) with
              | none => simp [hfind] at hpt
              | some c =>
                simp only [hfind] at hpt
                have hc_mem : c ∈ d.ctors := List.mem_of_find?_eq_some hfind
                have hc_tag : c.tag = stag := by
                  have := List.find?_some hfind
                  simpa using this
                have hctor2 := hctx.ctorByTag_complete _ _ _ hd hc_mem
                rw [hc_tag, hctor] at hctor2
                simp only [Option.some.injEq, Prod.mk.injEq] at hctor2
                rcases hctor2 with ⟨_, hfeq⟩
                cases hft : c.fields[s.field]? with
                | none => simp [hft] at hpt
                | some ft =>
                  simp only [hft, Option.bind_some] at hpt
                  rw [← hfeq] at hft
                  obtain ⟨fv', hfv', hfvt⟩ := hvs.getElem? hft
                  rw [hfv'] at hfv; cases hfv
                  have hfnew := putPart_ok hctx hfvt hpt hw hput
                  exact .data hctor (hvs.set hft hfnew)
    | int _ | unit | clo _ _ | cont _ | label _ | ref _ _ _ | refL _ _ _ =>
      simp [Value.putPart] at hp

theorem partTy_append {ctx : Ctx} :
    ∀ {p1 p2 : List PathStep} {t0 t1 t2 : FTy},
      partTy ctx t0 p1 = some t1 → partTy ctx t1 p2 = some t2 →
      partTy ctx t0 (p1 ++ p2) = some t2
  | [], p2, t0, t1, t2, h1, h2 => by
    simp only [partTy, Option.some.injEq] at h1; subst h1; exact h2
  | s :: p1, p2, t0, t1, t2, h1, h2 => by
    cases t0 with
    | data id =>
      simp only [List.cons_append, partTy] at h1 ⊢
      cases hd : ctx.data? id with
      | none => simp [hd] at h1
      | some d =>
        simp only [hd] at h1 ⊢
        cases hstag : s.tag with
        | none =>
          simp only [hstag] at h1 ⊢
          cases hcs : d.ctors with
          | nil => simp [hcs] at h1
          | cons c rest =>
            cases rest with
            | cons _ _ => simp [hcs] at h1
            | nil =>
              simp only [hcs] at h1 ⊢
              cases hf : c.fields[s.field]? with
              | none => simp [hf] at h1
              | some ft =>
                simp only [hf, Option.bind_some] at h1 ⊢
                exact partTy_append h1 h2
        | some tag =>
          simp only [hstag] at h1 ⊢
          cases hfind : d.ctors.find? (·.tag == tag) with
          | none => simp [hfind] at h1
          | some c =>
            simp only [hfind] at h1 ⊢
            cases hf : c.fields[s.field]? with
            | none => simp [hf] at h1
            | some ft =>
              simp only [hf, Option.bind_some] at h1 ⊢
              exact partTy_append h1 h2
    | int | unit | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never =>
      simp [partTy] at h1

theorem encodeW_is_int {w r : Int} {v : Value} (h : encodeW w r = some v) : ∃ n, v = .int n := by
  unfold encodeW at h
  dsimp only at h
  by_cases hf : fits r (if w == 0 then 64 else w) = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h
    exact ⟨_, h.symm⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    cases h

theorem checked_is_int {r : Int} {v : Value} (h : checked r = some v) : ∃ n, v = .int n := by
  by_cases hc : -9223372036854775808 ≤ r ∧ r ≤ 9223372036854775807
  · simp only [checked, hc, and_self, ↓reduceIte, Option.some.injEq] at h
    exact ⟨_, h.symm⟩
  · simp [checked, hc] at h

theorem checkedOpt_is_int {r : Option Int} {v : Value} (h : checkedOpt r = some v) : ∃ n, v = .int n := by
  cases r with
  | none => cases h
  | some n => exact checked_is_int h

theorem prim_eval_int_val {prim : Prim} {ps : List FTy} {r : FTy}
    {vs : List Value} {v : Value}
    (hsig : primSig prim = some (ps, r))
    (heval : prim.eval vs = some v) :
    r = .int ∧ ∃ n, v = .int n := by
  have hr : r = .int := by
    cases prim <;> simp [primSig] at hsig <;> exact hsig.2.symm
  refine ⟨hr, ?_⟩
  cases prim with
  | cast _ _ =>
    match vs with
    | [.int a] => simp [Prim.eval] at heval; exact ⟨a, heval.symm⟩
    | [] | _ :: _ :: _ | [.data _ _] | [.clo _ _] | [.cont _] | [.label _] | [.ref _ _ _] =>
      simp [Prim.eval] at heval
  | int op w =>
    match vs with
    | [.int a, .int b] =>
      cases op with
      | add | sub | mul =>
        simp only [Prim.eval, IntOp.eval] at heval; exact encodeW_is_int heval
      | div | rem =>
        simp only [Prim.eval, IntOp.eval] at heval
        by_cases hy : decodeW w b = 0
        · simp [hy] at heval
        · simp only [hy, ↓reduceIte] at heval; exact encodeW_is_int heval
      | lt | eq => simp only [Prim.eval, IntOp.eval] at heval; cases heval; exact ⟨_, rfl⟩
      | and | or | xor =>
        simp only [Prim.eval, IntOp.eval] at heval; exact encodeW_is_int heval
      | shl =>
        simp only [Prim.eval, IntOp.eval] at heval
        by_cases hc : 0 ≤ decodeW w b ∧ decodeW w b < (if w == 0 then 64 else w.natAbs)
        · simp only [hc, and_self, ↓reduceIte] at heval; exact encodeW_is_int heval
        · simp only [hc, ↓reduceIte] at heval; cases heval
      | shr =>
        simp only [Prim.eval, IntOp.eval] at heval
        by_cases hc : 0 ≤ decodeW w b
        · simp only [hc, ↓reduceIte] at heval; exact encodeW_is_int heval
        · simp only [hc, ↓reduceIte] at heval; cases heval
      | below =>
        simp only [Prim.eval, IntOp.eval] at heval
        by_cases hc : 0 ≤ decodeW w a ∧ decodeW w a < decodeW w b
        · simp only [hc, and_self, ↓reduceIte] at heval; exact encodeW_is_int heval
        · simp only [hc, ↓reduceIte] at heval; cases heval
      | wadd | wmul =>
        simp only [Prim.eval, IntOp.eval] at heval; exact encodeW_is_int heval
    | [] | [_] | _ :: _ :: _ :: _
    | [.int _, .data _ _] | [.int _, .clo _ _] | [.int _, .cont _] | [.int _, .label _] | [.int _, .ref _ _ _]
    | [.data _ _, _] | [.clo _ _, _] | [.cont _, _] | [.label _, _] | [.ref _ _ _, _] =>
      simp [Prim.eval] at heval
  | conv src dst =>
    match vs with
    | [.int a] => exact encodeW_is_int heval
    | [] | _ :: _ :: _ | [.data _ _] | [.clo _ _] | [.cont _] | [.label _] | [.ref _ _ _] =>
      simp [Prim.eval] at heval
  | floatAs kind src dst =>
    match vs with
    | [.int a] =>
      simp only [Prim.eval, floatAsEval] at heval
      cases kind with
      | zero => simp only at heval; cases heval; exact ⟨_, rfl⟩
      | succ k =>
        cases k with
        | zero => exact encodeW_is_int heval
        | succ _ =>
          by_cases h1 : ((if src == 0 then 64 else src) == (if dst == 0 then 64 else dst)) = true
          · simp only [h1, ↓reduceIte, Option.some.injEq] at heval; exact ⟨_, heval.symm⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at heval
            by_cases h2 : ((if dst == 0 then 64 else dst) == 64) = true
            · simp only [h2, ↓reduceIte] at heval; exact checked_is_int heval
            · simp only [h2, Bool.false_eq_true, ↓reduceIte] at heval; exact checked_is_int heval
    | [] | _ :: _ :: _ | [.data _ _] | [.clo _ _] | [.cont _] | [.label _] | [.ref _ _ _] =>
      simp [Prim.eval] at heval
  | f64Add | f64Sub | f64Mul | f64Div | f64Lt | f64Eq
  | f64OfInt | f64Narrow | f64Widen | f64OfDecimal | f64Sqrt =>
    match vs with
    | [.int a, .int b] => exact checked_is_int heval
    | [] | [_] | _ :: _ :: _ :: _
    | [.int _, .data _ _] | [.int _, .clo _ _] | [.int _, .cont _] | [.int _, .label _] | [.int _, .ref _ _ _]
    | [.data _ _, _] | [.clo _ _, _] | [.cont _, _] | [.label _, _] | [.ref _ _ _, _] =>
      simp [Prim.eval] at heval
  | f64ToInt | f64Digits | f64Exp10 | f64Round =>
    match vs with
    | [.int a, .int b] => exact checkedOpt_is_int heval
    | [] | [_] | _ :: _ :: _ :: _
    | [.int _, .data _ _] | [.int _, .clo _ _] | [.int _, .cont _] | [.int _, .label _] | [.int _, .ref _ _ _]
    | [.data _ _, _] | [.clo _ _, _] | [.cont _, _] | [.label _, _] | [.ref _ _ _, _] =>
      simp [Prim.eval] at heval
  | fixed _ => simp [primSig] at hsig

/-! ## Pattern matching & exhaustiveness lemmas (F10) -/

mutual

theorem pat_match_ok {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) :
    ∀ {pat : Pat} {t : FTy} {bs : List FTy} {v : Value} {vs : List Value},
      HasPat ctx pat t bs → HasVal ctx S v t → pat.matchVal v = some vs →
      HasVals ctx S vs bs
  | _, _, _, _, _, .wild _, _, h => by
    simp only [Pat.matchVal, Option.some.injEq] at h; subst h; exact .nil
  | _, _, _, _, _, .bind _, hv, h => by
    simp only [Pat.matchVal, Option.some.injEq] at h; subst h; exact .cons hv .nil
  | _, _, _, _, _, .int n, .int m, h => by
    simp only [Pat.matchVal] at h
    split at h <;> cases h; exact .nil
  | _, _, _, _, _, .unit, .unit, h => by
    simp only [Pat.matchVal, Pat.matchVals, ↓reduceIte, Option.some.injEq] at h
    subst h; exact .nil
  | _, _, _, _, _, .ctor hctor hpats, .data hctor' hvals, h => by
    simp only [Pat.matchVal] at h
    split at h
    · next htag =>
      subst htag
      rw [hctor] at hctor'
      simp only [Option.some.injEq, Prod.mk.injEq] at hctor'
      rcases hctor' with ⟨_, hfields⟩
      subst hfields
      exact pats_match_ok hctx hpats hvals h
    · cases h

theorem pats_match_ok {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) :
    ∀ {pats : List Pat} {ts bs : List FTy} {vs ws : List Value},
      HasPats ctx pats ts bs → HasVals ctx S vs ts → Pat.matchVals pats vs = some ws →
      HasVals ctx S ws bs
  | _, _, _, _, _, .nil, .nil, h => by
    simp only [Pat.matchVals, Option.some.injEq] at h; subst h; exact .nil
  | _, _, _, _, _, .cons hp hps, .cons hv hvs, h => by
    simp only [Pat.matchVals] at h
    cases hm1 : Pat.matchVal _ _ with
    | none => rw [hm1] at h; cases h
    | some b =>
      cases hm2 : Pat.matchVals _ _ with
      | none => rw [hm1, hm2] at h; cases h
      | some bs' =>
        rw [hm1, hm2] at h
        simp only [Option.some.injEq] at h
        subst h
        exact (pat_match_ok hctx hp hv hm1).append (pats_match_ok hctx hps hvs hm2)

end

theorem HasPats.length_eq {ctx : Ctx} :
    ∀ {pats : List Pat} {ts bs : List FTy}, HasPats ctx pats ts bs → pats.length = ts.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ hps => congrArg Nat.succ hps.length_eq

theorem irrefutable_match {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) :
    ∀ {pat : Pat} {t : FTy} {bs : List FTy} {v : Value},
      isIrrefutable pat = true → HasPat ctx pat t bs → HasVal ctx S v t →
      ∃ vs, pat.matchVal v = some vs
  | .wild, _, _, _, _, _, _ => ⟨[], rfl⟩
  | .bind, _, _, v, _, _, _ => ⟨[v], rfl⟩
  | .ctor 0 [], _, _, _, _, .unit, .unit => ⟨[], rfl⟩
  | .ctor 0 [], _, _, _, _, .ctor hctor hpats, _ => by
    obtain ⟨d, hd, hmem⟩ := hctx.ctorByTag_sound _ _ _ hctor
    cases hpats
    exact absurd rfl (hctx.noUnitTag _ d _ hd hmem rfl)
  | .int _, _, _, _, h, _, _ => by simp [isIrrefutable] at h
  | .ctor (_ + 1) _, _, _, _, h, _, _ => by simp [isIrrefutable] at h
  | .ctor 0 (_ :: _), _, _, _, h, _, _ => by simp [isIrrefutable] at h

theorem rowIrrefutable_match {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) :
    ∀ {pats : List Pat} {ts bs : List FTy} {vs : List Value},
      rowIrrefutable pats = true → HasPats ctx pats ts bs → HasVals ctx S vs ts →
      ∃ ws, Pat.matchVals pats vs = some ws
  | [], [], _, [], _, .nil, .nil => ⟨[], rfl⟩
  | p :: ps, t :: ts, _, v :: vs, hirr, .cons hp hps, .cons hv hvs => by
    simp only [rowIrrefutable, List.all_cons, Bool.and_eq_true] at hirr
    obtain ⟨b, hb⟩ := irrefutable_match hctx hirr.1 hp hv
    obtain ⟨bs', hbs'⟩ := rowIrrefutable_match hctx hirr.2 hps hvs
    exact ⟨b ++ bs', by simp [Pat.matchVals, hb, hbs']⟩

theorem selectClause_of_member {clauses : List Clause} {vs : List Value}
    (hlen : ∀ c ∈ clauses, c.pats.length = vs.length)
    (hmatch : ∃ c ∈ clauses, ∃ ws, Pat.matchVals c.pats vs = some ws) :
    ∃ body ws, selectClause clauses vs = some (body, ws) := by
  induction clauses with
  | nil => rcases hmatch with ⟨_, hmem, _⟩; cases hmem
  | cons c cs ih =>
    have hcLen : c.pats.length = vs.length := hlen c List.mem_cons_self
    simp only [selectClause, hcLen, ↓reduceIte]
    cases hm : Pat.matchVals c.pats vs with
    | some ws => exact ⟨c.body, ws, rfl⟩
    | none =>
      apply ih (fun c' hc' => hlen c' (List.mem_cons_of_mem c hc'))
      rcases hmatch with ⟨c', hc', ws, hws⟩
      cases hc' with
      | head => rw [hm] at hws; cases hws
      | tail _ hmem => exact ⟨c', hmem, ws, hws⟩

theorem covers_selectClause {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok)
    {argTys : List FTy} {clauses : List Clause} {vs : List Value}
    (hcov : coversBool ctx argTys clauses = true)
    (hvs : HasVals ctx S vs argTys)
    (hpat : ∀ c ∈ clauses, ∃ bs, HasPats ctx c.pats argTys bs) :
    ∃ body ws, selectClause clauses vs = some (body, ws) := by
  have hlen : ∀ c ∈ clauses, c.pats.length = vs.length := fun c hc => by
    obtain ⟨_, hps⟩ := hpat c hc
    rw [hps.length_eq, hvs.length_eq]
  apply selectClause_of_member hlen
  unfold coversBool at hcov
  split at hcov
  · next hany =>
    rw [List.any_eq_true] at hany
    rcases hany with ⟨c, hc, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨_, hps⟩ := hpat c hc
    obtain ⟨ws, hws⟩ := rowIrrefutable_match hctx hcond.2 hps hvs
    exact ⟨c, hc, ws, hws⟩
  · cases argTys with
    | nil => simp at hcov
    | cons t rest =>
      cases rest with
      | cons _ _ => simp at hcov
      | nil =>
        cases t with
        | never =>
          cases hvs with
          | cons hv _ => cases hv
        | data id =>
          cases hvs with
          | cons hv hnil =>
            cases hnil
            cases hv with
            | data hctor hfields =>
              obtain ⟨d, hd, hmem⟩ := hctx.ctorByTag_sound _ _ _ hctor
              simp only [hd, List.all_eq_true] at hcov
              have hcl := hcov ⟨_, _⟩ hmem
              rw [List.any_eq_true] at hcl
              rcases hcl with ⟨c, hc, hcmatch⟩
              cases hcp : c.pats with
              | nil => rw [hcp] at hcmatch; simp at hcmatch
              | cons p restp =>
                cases restp with
                | cons _ _ => rw [hcp] at hcmatch; simp at hcmatch
                | nil =>
                  cases p with
                  | ctor tag sub =>
                    rw [hcp] at hcmatch
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcmatch
                    rcases hcmatch with ⟨⟨htag, _⟩, hirr⟩
                    subst htag
                    obtain ⟨_, hps⟩ := hpat c hc
                    rw [hcp] at hps
                    cases hps with
                    | cons hp hpnil =>
                      cases hp with
                      | ctor hctor2 hsub =>
                        rw [hctor] at hctor2
                        simp only [Option.some.injEq, Prod.mk.injEq] at hctor2
                        rcases hctor2 with ⟨_, hfeq⟩
                        subst hfeq
                        obtain ⟨ws, hws⟩ := rowIrrefutable_match hctx hirr hsub hfields
                        exact ⟨c, hc, ws, by simp [hcp, Pat.matchVals, Pat.matchVal, hws]⟩
                  | wild | bind | int _ => rw [hcp] at hcmatch; simp at hcmatch
        | int | unit | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ => simp at hcov

theorem selectClause_typed_fn {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) {sig : FnSig} :
    ∀ {clauses : List Clause} {vs : List Value} {body : Tm} {ws : List Value},
      HasFnClauses ctx sig clauses →
      HasVals ctx S vs sig.params →
      selectClause clauses vs = some (body, ws) →
      ∃ bs, HasVals ctx S ws bs ∧ HasTm ctx (sig.params ++ sig.caps ++ bs) body sig.ret sig.eff
  | [], _, _, _, _, _, hsel => by simp [selectClause] at hsel
  | c :: cs, vs, body, ws, .cons hp hbody hrest, hvs, hsel => by
    simp only [selectClause] at hsel
    split at hsel
    · cases hm : Pat.matchVals c.pats vs with
      | some ws' =>
        rw [hm] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        rcases hsel with ⟨rfl, rfl⟩
        exact ⟨_, pats_match_ok hctx hp hvs hm, hbody⟩
      | none =>
        rw [hm] at hsel
        exact selectClause_typed_fn hctx hrest hvs hsel
    · cases hsel

theorem selectClause_typed_case {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok)
    {Γ : TEnv} {argTys : List FTy} {ret : FTy} {eff : Row} :
    ∀ {clauses : List Clause} {vs : List Value} {body : Tm} {ws : List Value},
      HasCaseClauses ctx Γ argTys clauses ret eff →
      HasVals ctx S vs argTys →
      selectClause clauses vs = some (body, ws) →
      ∃ bs, HasVals ctx S ws bs ∧ HasTm ctx (Γ ++ bs) body ret eff
  | [], _, _, _, _, _, hsel => by simp [selectClause] at hsel
  | c :: cs, vs, body, ws, .cons hp hbody hrest, hvs, hsel => by
    simp only [selectClause] at hsel
    split at hsel
    · cases hm : Pat.matchVals c.pats vs with
      | some ws' =>
        rw [hm] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        rcases hsel with ⟨rfl, rfl⟩
        exact ⟨_, pats_match_ok hctx hp hvs hm, hbody⟩
      | none =>
        rw [hm] at hsel
        exact selectClause_typed_case hctx hrest hvs hsel
    · cases hsel

theorem HasFnClauses.hasPats {ctx : Ctx} {sig : FnSig} :
    ∀ {clauses : List Clause}, HasFnClauses ctx sig clauses →
      ∀ c ∈ clauses, ∃ bs, HasPats ctx c.pats sig.params bs
  | _, .nil, _, h => nomatch h
  | _, .cons hp _ _, _, .head _ => ⟨_, hp⟩
  | _, .cons _ _ hrest, c, .tail _ h => hrest.hasPats c h

theorem HasCaseClauses.hasPats {ctx : Ctx} {Γ : TEnv} {argTys : List FTy} {ret : FTy} {eff : Row} :
    ∀ {clauses : List Clause}, HasCaseClauses ctx Γ argTys clauses ret eff →
      ∀ c ∈ clauses, ∃ bs, HasPats ctx c.pats argTys bs
  | _, .nil, _, h => nomatch h
  | _, .cons hp _ _, _, .head _ => ⟨_, hp⟩
  | _, .cons _ _ hrest, c, .tail _ h => hrest.hasPats c h

theorem callFn_ok {ctx : Ctx} {p : Core.Program} {S : StoreTy}
    (hp : ProgramOk ctx p)
    {fn : Nat} {caps vs : List Value} {sig : FnSig}
    {stack : List Frame} {store : Store Frame}
    (hfn : ctx.fn? fn = some sig)
    (hcaps : HasVals ctx S caps sig.caps)
    (hvs : HasVals ctx S vs sig.params)
    (hst : StackOk ctx S stack sig.ret sig.eff ctx.mainRet ctx.mainEff)
    (hstore : StoreOk ctx S store)
    (hids : IdsUnique stack store.conts store.labels) :
    ∃ s', callFn p fn caps vs stack store = .next s' ∧ StateOk ctx S s' := by
  have hlt_ctx : fn < ctx.fns.size := by
    unfold Ctx.fn? at hfn
    exact (Array.getElem?_eq_some_iff.mp hfn).1
  have hlt_p : fn < p.fns.size := hp.sameLen ▸ hlt_ctx
  have hsig_eq : ctx.fns[fn] = sig := by
    unfold Ctx.fn? at hfn
    exact (Array.getElem?_eq_some_iff.mp hfn).2
  have hF : HasFn ctx p.fns[fn] sig := hsig_eq ▸ hp.fnsOk fn hlt_p hlt_ctx
  obtain ⟨body, ws, hsel⟩ :=
    covers_selectClause hp.ctxOk hF.covers hvs hF.clauses.hasPats
  obtain ⟨bs, hws, hbody⟩ :=
    selectClause_typed_fn hp.ctxOk hF.clauses hvs hsel
  have hinv : invoke p fn caps vs = some (body, vs ++ caps ++ ws) := by
    simp [invoke, hlt_p, hsel]
  refine ⟨⟨body, vs ++ caps ++ ws, stack, store⟩, by simp [callFn, hinv], ?_⟩
  exact .mk ((hvs.append hcaps).append hws) hbody hst hstore hids

/-! ## Store operations preserving `StoreOk` -/

theorem StoreOk.mono {ctx : Ctx} {S S' : StoreTy} {store : Store Frame}
    (hext : S.Extends S')
    (hcFresh : ∀ id, store.conts.length ≤ id → S'.conts id = none)
    (hlFresh : ∀ id, store.labels ≤ id → S'.labels id = none)
    (hcellFresh : ∀ a, store.cells.size ≤ a → S'.cells a = none)
    (hlaidEq : S'.laid = S.laid)
    (h : StoreOk ctx S store) : StoreOk ctx S' store :=
  { contsFresh := hcFresh
    contsOk := fun id seg hseg => by
      obtain ⟨a, r, se, e, u, hs, hst⟩ := h.contsOk id seg hseg
      exact ⟨a, r, se, e, u, hext.conts _ _ hs, hst.mono hext⟩
    labelsFresh := hlFresh
    cellsFresh := hcellFresh
    cellsBound := h.cellsBound
    heldEmpty := h.heldEmpty
    memAboveBase := h.memAboveBase
    memWf := h.memWf
    laidFresh := by rw [hlaidEq]; exact h.laidFresh
    laidMeta := by rw [hlaidEq]; exact h.laidMeta
    laidDisjoint := by rw [hlaidEq]; exact h.laidDisjoint
    laidDisjointBlocks := by rw [hlaidEq]; exact h.laidDisjointBlocks
    laidOk := by rw [hlaidEq]; exact h.laidOk
    cellsOk := fun a v hv => by
      obtain ⟨t, ht, hvt⟩ := h.cellsOk a v hv
      exact ⟨t, hext.cells _ _ ht, hvt.mono hext⟩ }

theorem StoreOk.bumpLabel {ctx : Ctx} {S : StoreTy} {store : Store Frame}
    (h : StoreOk ctx S store) :
    StoreOk ctx S { store with labels := store.labels + 1 } :=
  { contsFresh := h.contsFresh
    contsOk := h.contsOk
    labelsFresh := fun id hid => h.labelsFresh id (by dsimp at hid; omega)
    cellsFresh := h.cellsFresh
    cellsBound := h.cellsBound
    heldEmpty := h.heldEmpty
    memAboveBase := h.memAboveBase
    memWf := h.memWf
    laidFresh := h.laidFresh
    laidMeta := h.laidMeta
    laidDisjoint := h.laidDisjoint
    laidDisjointBlocks := h.laidDisjointBlocks
    laidOk := h.laidOk
    cellsOk := h.cellsOk }

theorem StoreOk.addLabelStore {ctx : Ctx} {S : StoreTy} {store : Store Frame} {t : FTy}
    (h : StoreOk ctx S store) :
    StoreTy.Extends S (S.addLabel store.labels t) ∧
    StoreOk ctx (S.addLabel store.labels t) { store with labels := store.labels + 1 } := by
  have hfresh := h.labelsFresh store.labels (Nat.le_refl _)
  have hext := StoreTy.extends_addLabel (t := t) hfresh
  refine ⟨hext, ?_⟩
  refine StoreOk.mono hext h.contsFresh ?_ h.cellsFresh rfl h.bumpLabel
  intro id hid
  dsimp at hid
  simp only [StoreTy.addLabel]
  split
  · next heq => omega
  · exact h.labelsFresh id (by omega)

theorem StoreOk.allocCell {ctx : Ctx} {S : StoreTy} {store : Store Frame} {v : Value} {t : FTy}
    (h : StoreOk ctx S store) (hv : HasVal ctx S v t) (hbound : store.cells.size + 1 < memBase) :
    StoreTy.Extends S (S.addCell store.cells.size t) ∧
    StoreOk ctx (S.addCell store.cells.size t) (store.alloc v) := by
  have hfresh := h.cellsFresh store.cells.size (Nat.le_refl _)
  have hext := StoreTy.extends_addCell (t := t) hfresh
  refine ⟨hext, ?_⟩
  refine
    { contsFresh := h.contsFresh
      contsOk := fun id seg hseg => by
        obtain ⟨a, r, se, e, u, hs, hst⟩ := h.contsOk id seg hseg
        exact ⟨a, r, se, e, u, hs, hst.mono hext⟩
      labelsFresh := h.labelsFresh
      cellsFresh := fun a ha => by
        simp only [Store.alloc, Array.size_push] at ha
        simp only [StoreTy.addCell]
        split
        · next heq => omega
        · exact h.cellsFresh a (by omega)
      cellsBound := by simpa [Store.alloc] using hbound
      heldEmpty := h.heldEmpty
      memAboveBase := h.memAboveBase
      memWf := h.memWf
      laidFresh := h.laidFresh
      laidMeta := h.laidMeta
      laidDisjoint := h.laidDisjoint
      laidDisjointBlocks := h.laidDisjointBlocks
      laidOk := h.laidOk
      cellsOk := fun a w hw => by
        simp only [Store.alloc, Array.getElem?_push] at hw
        split at hw
        · next heq =>
          simp only [Option.some.injEq] at hw
          subst hw; subst heq
          exact ⟨t, by simp [StoreTy.addCell], hv.mono hext⟩
        · obtain ⟨t', ht', hwt⟩ := h.cellsOk a w hw
          exact ⟨t', hext.cells _ _ ht', hwt.mono hext⟩ }

theorem StoreOk.allocLaid {ctx : Ctx} {S : StoreTy} {store : Store Frame} {l : Laid} {v : Value} {t : FTy}
    (hctx : ctx.Ok) (h : StoreOk ctx S store) (hcl : checkLaid ctx l t = true) (hv : HasVal ctx S v t) :
    ∃ a store',
      store.allocLaid l v = some (a, store') ∧
      memBase ≤ a ∧
      S.laid a = none ∧
      store.mem.next ≤ a ∧
      store'.mem.next = a + max l.size 1 ∧
      store'.mem.blocks[a]? = some l.size ∧
      (∀ a0, a0 ≠ a → store'.mem.blocks[a0]? = store.mem.blocks[a0]?) ∧
      store'.conts = store.conts ∧
      store'.labels = store.labels ∧
      store'.cells = store.cells ∧
      StoreTy.Extends S (S.addLaid a l t) ∧
      StoreOk ctx (S.addLaid a l t) store' := by
  cases store with | mk conts labels cells mem held =>
  have hcl' := hcl
  simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl'
  rcases hcl' with ⟨hchk, hspanLe⟩
  have hall := Memory.alloc_wellFormed (size := l.size) (align := l.align) h.memWf
  cases ha : mem.alloc l.size l.align with
  | mk a mem1 =>
    rw [ha] at hall
    rcases hall with ⟨hwf1, hgeNext, hnext1, hblkSelf1, hblkNe1, hbytesPres1, hlive1⟩
    have hgeBase : memBase ≤ a := Nat.le_trans h.memWf.nextGeBase hgeNext
    have hfresh : S.laid a = none := h.laidFresh a (Or.inr hgeNext)
    have hext := StoreTy.extends_addLaid (l := l) (t := t) hfresh
    have hliveSpan : bytesLive mem1 a (laySpan l.lay) :=
      bytesLive_sub hlive1 (Nat.le_refl a) (by omega)
    obtain ⟨mem2, hw2, hblk2, hnext2, _, hcont2, hpres2, hmv2⟩ :=
      lay_write_ok hctx l.lay held hchk hliveSpan hv
    have hwf2 : MemWellFormed mem2 := by
      refine ⟨by rw [hnext2]; exact hwf1.nextGeBase,
        fun a0 sz0 h0 => by rw [hblk2] at h0; rw [hnext2]; exact hwf1.blockBounds a0 sz0 h0,
        fun a1 s1 a2 s2 h1 h2 hne => by
          rw [hblk2] at h1 h2; exact hwf1.blocksDisjoint a1 s1 a2 s2 h1 h2 hne,
        fun a0 sz0 h0 => by
          rw [hblk2] at h0
          exact bytesLive_of_contains_eq (hwf1.blockBytesLive a0 sz0 h0) hcont2,
        fun b hb => by
          rw [hcont2] at hb
          obtain ⟨a0, sz0, h0, hlo, hhi⟩ := hwf1.bytesInBlocks b hb
          exact ⟨a0, sz0, by rwa [hblk2], hlo, hhi⟩⟩
    let store' : Store Frame := ⟨conts, labels, cells, mem2, held⟩
    have hallocEq : Store.allocLaid ⟨conts, labels, cells, mem, held⟩ l v = some (a, store') := by
      simp [Store.allocLaid, ha, hw2, store']
    have hblkSelf2 : mem2.blocks[a]? = some l.size := by rw [hblk2]; exact hblkSelf1
    have hblkNe2 : ∀ a0, a0 ≠ a → mem2.blocks[a0]? = mem.blocks[a0]? := fun a0 hne => by
      rw [hblk2]; exact hblkNe1 a0 hne
    refine ⟨a, store', hallocEq, hgeBase, hfresh, hgeNext, by rw [hnext2]; exact hnext1,
      hblkSelf2, hblkNe2, rfl, rfl, rfl, hext, ?_⟩
    refine
      { contsFresh := h.contsFresh
        contsOk := fun id seg hseg => by
          obtain ⟨ar, r, se, e, u, hs, hst⟩ := h.contsOk id seg hseg
          exact ⟨ar, r, se, e, u, hext.conts _ _ hs, hst.mono hext⟩
        labelsFresh := h.labelsFresh
        cellsFresh := h.cellsFresh
        cellsBound := h.cellsBound
        heldEmpty := h.heldEmpty
        memAboveBase := hwf2.aboveBase
        memWf := hwf2
        laidFresh := fun a0 ha0 => by
          simp only [StoreTy.addLaid]
          split
          · next heq => subst heq; rw [hnext2, hnext1] at ha0; omega
          · next hne =>
            apply h.laidFresh a0
            rcases ha0 with hlt | hge
            · exact Or.inl hlt
            · rw [hnext2, hnext1] at hge; exact Or.inr (by omega)
        laidMeta := fun a0 l0 t0 h0 => by
          simp only [StoreTy.addLaid] at h0
          split at h0
          · next heq =>
            subst heq
            simp only [Option.some.injEq, Prod.mk.injEq] at h0
            rcases h0 with ⟨rfl, rfl⟩
            refine ⟨hcl, hgeBase, by rw [hnext2, hnext1]; exact Nat.le_refl _, fun sz hsz => ?_⟩
            rw [hblkSelf2] at hsz; cases hsz; rfl
          · next hne =>
            have ⟨hcl0, hge0, hle0, hsz0⟩ := h.laidMeta a0 l0 t0 h0
            refine ⟨hcl0, hge0, by rw [hnext2, hnext1]; omega, fun sz hsz => ?_⟩
            rw [hblkNe2 a0 hne] at hsz
            exact hsz0 sz hsz
        laidDisjoint := fun a1 l1 t1 a2 l2 t2 h1 h2 hne => by
          simp only [StoreTy.addLaid] at h1 h2
          by_cases ha1 : a1 = a
          · subst ha1
            simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩
            have hne2 : a2 ≠ a1 := Ne.symm hne
            simp only [hne2, ↓reduceIte] at h2
            have ⟨_, _, hle2, _⟩ := h.laidMeta a2 l2 t2 h2
            exact Or.inr (by omega)
          · simp only [ha1, ↓reduceIte] at h1
            by_cases ha2 : a2 = a
            · subst ha2
              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2
              rcases h2 with ⟨rfl, rfl⟩
              have ⟨_, _, hle1, _⟩ := h.laidMeta a1 l1 t1 h1
              exact Or.inl (by omega)
            · simp only [ha2, ↓reduceIte] at h2
              exact h.laidDisjoint a1 l1 t1 a2 l2 t2 h1 h2 hne
        laidDisjointBlocks := fun a1 l1 t1 a2 sz2 h1 h2 hne => by
          simp only [StoreTy.addLaid] at h1
          by_cases ha1 : a1 = a
          · subst ha1
            simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩
            rw [hblkNe2 a2 (Ne.symm hne)] at h2
            have ⟨_, hle2⟩ := h.memWf.blockBounds a2 sz2 h2
            exact Or.inr (by omega)
          · simp only [ha1, ↓reduceIte] at h1
            by_cases ha2 : a2 = a
            · subst ha2
              rw [hblkSelf2] at h2; cases h2
              have ⟨_, _, hle1, _⟩ := h.laidMeta a1 l1 t1 h1
              exact Or.inl (by omega)
            · rw [hblkNe2 a2 ha2] at h2
              exact h.laidDisjointBlocks a1 l1 t1 a2 sz2 h1 h2 hne
        laidOk := fun a0 l0 t0 h0 hblk0 => by
          simp only [StoreTy.addLaid] at h0
          split at h0
          · next heq =>
            subst heq
            simp only [Option.some.injEq, Prod.mk.injEq] at h0
            rcases h0 with ⟨rfl, rfl⟩
            exact hmv2
          · next hne =>
            rw [hblkNe2 a0 hne] at hblk0
            have ⟨hcl0, _, hle0, _⟩ := h.laidMeta a0 l0 t0 h0
            have hle0' : a0 + max l0.size 1 ≤ mem.next := hle0
            simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl0
            have hmv0 := h.laidOk a0 l0 t0 h0 hblk0
            apply hmv0.frame
            intro i hi
            have hlt : a0 + i < mem.next := by omega
            rw [hpres2 (a0 + i) (Or.inl (by omega)), hbytesPres1 (a0 + i) hlt]
        cellsOk := fun k w hw => by
          obtain ⟨t', ht', hwt⟩ := h.cellsOk k w hw
          exact ⟨t', hext.cells _ _ ht', hwt.mono hext⟩ }

theorem StoreOk.release {ctx : Ctx} {S : StoreTy} {store : Store Frame} {a : Nat} {t : FTy}
    (h : StoreOk ctx S store) (hcell : S.cells a = some t) :
    StoreOk ctx S (store.release a) := by
  have halt : a < store.cells.size :=
    match Nat.lt_or_ge a store.cells.size with
    | .inl hlt => hlt
    | .inr hge => by
      have := h.cellsFresh a hge
      rw [this] at hcell; cases hcell
  have hltBase : a < memBase := Nat.lt_trans halt h.cellsBound
  have hnotGe : ¬ memBase ≤ a := Nat.not_le.mpr hltBase
  have hrel : store.release a = { store with cells := store.cells.setIfInBounds a none } := by
    cases store
    simp [Store.release, hnotGe]
  rw [hrel]
  refine
    { contsFresh := h.contsFresh
      contsOk := h.contsOk
      labelsFresh := h.labelsFresh
      cellsFresh := fun k hk => h.cellsFresh k (by simpa using hk)
      cellsBound := by simpa using h.cellsBound
      heldEmpty := h.heldEmpty
      memAboveBase := h.memAboveBase
      memWf := h.memWf
      laidFresh := h.laidFresh
      laidMeta := h.laidMeta
      laidDisjoint := h.laidDisjoint
      laidDisjointBlocks := h.laidDisjointBlocks
      laidOk := h.laidOk
      cellsOk := fun k v hk => ?_ }
  by_cases hka : k = a
  · subst hka
    simp [halt] at hk
  · have hak : a ≠ k := Ne.symm hka
    have hk' : store.cells[k]? = some (some v) := by
      simpa [hak] using hk
    exact h.cellsOk k v hk'

theorem StoreOk.releaseLaid {ctx : Ctx} {S : StoreTy} {store : Store Frame} {a : Nat} {l : Laid} {t : FTy}
    (h : StoreOk ctx S store) (hlaid : S.laid a = some (l, t)) :
    StoreOk ctx S (store.release a) := by
  have ⟨_, hgeBase, _, hszEq⟩ := h.laidMeta a l t hlaid
  cases store with | mk conts labels cells mem held =>
  dsimp only at hgeBase hszEq h
  simp only [Store.release, hgeBase, ↓reduceIte]
  cases hcont : mem.blocks.contains a with
  | false => exact h
  | true =>
    have hm : a ∈ mem.blocks := Std.HashMap.mem_iff_contains.mpr hcont
    have hblk : mem.blocks[a]? = some (mem.blocks[a]) := Std.HashMap.getElem?_eq_some_getElem hm
    have hszA : mem.blocks[a] = l.size := hszEq _ hblk
    rw [hszA] at hblk
    obtain ⟨mem', hfree, hwf', hnext', hblkSelf', hblkNe', hpres', _⟩ :=
      Memory.free_wellFormed h.memWf hblk
    simp only [hfree, Option.getD_some, ↓reduceIte]
    refine
      { contsFresh := h.contsFresh
        contsOk := h.contsOk
        labelsFresh := h.labelsFresh
        cellsFresh := h.cellsFresh
        cellsBound := h.cellsBound
        heldEmpty := h.heldEmpty
        memAboveBase := hwf'.aboveBase
        memWf := hwf'
        laidFresh := fun x hx => h.laidFresh x (by
          rcases hx with hlt | hge
          · exact Or.inl hlt
          · exact Or.inr (by rw [← hnext']; exact hge))
        laidMeta := fun a0 l0 t0 h0 => by
          have ⟨hcl0, hge0, hle0, hsz0⟩ := h.laidMeta a0 l0 t0 h0
          refine ⟨hcl0, hge0, by rw [hnext']; exact hle0, fun sz hsz => ?_⟩
          by_cases heq : a0 = a
          · subst heq
            have hsz' : mem'.blocks[a0]? = some sz := hsz
            rw [hblkSelf'] at hsz'; cases hsz'
          · have hsz' : mem'.blocks[a0]? = some sz := hsz
            rw [hblkNe' a0 heq] at hsz'; exact hsz0 sz hsz'
        laidDisjoint := h.laidDisjoint
        laidDisjointBlocks := fun a1 l1 t1 a2 sz2 h1 h2 hne => by
          have h2' : mem'.blocks[a2]? = some sz2 := h2
          by_cases ha2 : a2 = a
          · subst ha2; rw [hblkSelf'] at h2'; cases h2'
          · rw [hblkNe' a2 ha2] at h2'
            exact h.laidDisjointBlocks a1 l1 t1 a2 sz2 h1 h2' hne
        laidOk := fun a0 l0 t0 h0 hblk0 => by
          have hblk0' : mem'.blocks[a0]? = some l0.size := hblk0
          by_cases heq : a0 = a
          · subst heq; rw [hblkSelf'] at hblk0'; cases hblk0'
          · rw [hblkNe' a0 heq] at hblk0'
            have ⟨hcl0, _, _, _⟩ := h.laidMeta a0 l0 t0 h0
            simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl0
            have hdisj := h.laidDisjoint a0 l0 t0 a l t h0 hlaid heq
            have hmv0 := h.laidOk a0 l0 t0 h0 hblk0'
            apply hmv0.frame
            intro i hi
            apply hpres' (a0 + i)
            rcases hdisj with h1 | h2 <;> omega
        cellsOk := h.cellsOk }

theorem StoreOk.releaseAny {ctx : Ctx} {S : StoreTy} {store : Store Frame} {a : Nat}
    (h : StoreOk ctx S store)
    (hcell : (∃ t, S.cells a = some t) ∨ (∃ l t, S.laid a = some (l, t))) :
    StoreOk ctx S (store.release a) := by
  rcases hcell with ⟨t, hc⟩ | ⟨l, t, hl⟩
  · exact h.release hc
  · exact h.releaseLaid hl

theorem takeCont_ok {α : Type} :
    ∀ {cs : List (Option α)} {id : Nat} {seg : α} {cs' : List (Option α)},
      takeCont cs id = some (seg, cs') →
      cs[id]? = some (some seg) ∧
      cs'.length = cs.length ∧
      ∀ (k : Nat) (x : α), cs'[k]? = some (some x) → cs[k]? = some (some x)
  | [], _, _, _, h => by simp [takeCont] at h
  | c :: cs, 0, seg, cs', h => by
    simp only [takeCont] at h
    cases c with
    | none => cases h
    | some x =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, fun k y hy => ?_⟩
      cases k with
      | zero => simp at hy
      | succ k => simpa using hy
  | c :: cs, id + 1, seg, cs', h => by
    simp only [takeCont] at h
    cases ht : takeCont cs id with
    | none => rw [ht] at h; cases h
    | some res =>
      rcases res with ⟨x, rest⟩
      rw [ht] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hget, hlen, hsub⟩ := takeCont_ok ht
      refine ⟨by simpa using hget, by simp [hlen], fun k y hy => ?_⟩
      cases k with
      | zero => simpa using hy
      | succ k => exact hsub k y (by simpa using hy)

theorem StoreOk.takeContStore {ctx : Ctx} {S : StoreTy} {store : Store Frame}
    {id : Nat} {seg : List Frame} {conts' : Conts Frame}
    (h : StoreOk ctx S store)
    (htake : takeCont store.conts id = some (seg, conts')) :
    (∃ argTy retTy segEff eff u,
      S.conts id = some (argTy, retTy, eff, u) ∧
      StackOk ctx S seg argTy segEff retTy eff) ∧
    StoreOk ctx S { store with conts := conts' } := by
  obtain ⟨hget, hlen, hsub⟩ := takeCont_ok htake
  refine ⟨h.contsOk id seg hget, ?_⟩
  exact
    { contsFresh := fun k hk => h.contsFresh k (by dsimp at hk; omega)
      contsOk := fun k s' hs' => h.contsOk k s' (hsub k s' hs')
      labelsFresh := h.labelsFresh
      cellsFresh := h.cellsFresh
      cellsBound := h.cellsBound
      heldEmpty := h.heldEmpty
      memAboveBase := h.memAboveBase
      memWf := h.memWf
      laidFresh := h.laidFresh
      laidMeta := h.laidMeta
      laidDisjoint := h.laidDisjoint
      laidDisjointBlocks := h.laidDisjointBlocks
      laidOk := h.laidOk
      cellsOk := h.cellsOk }

theorem StoreOk.pushCont {ctx : Ctx} {S : StoreTy} {store : Store Frame}
    {seg : List Frame} {argTy retTy : FTy} {segEff eff : Row} {u : UseClass}
    (h : StoreOk ctx S store)
    (hseg : StackOk ctx S seg argTy segEff retTy eff) :
    StoreTy.Extends S (S.addCont store.conts.length (argTy, retTy, eff, u)) ∧
    StoreOk ctx (S.addCont store.conts.length (argTy, retTy, eff, u))
      { store with conts := store.conts ++ [some seg] } := by
  have hfresh := h.contsFresh store.conts.length (Nat.le_refl _)
  have hext := StoreTy.extends_addCont (sig := (argTy, retTy, eff, u)) hfresh
  refine ⟨hext, ?_⟩
  refine
    { contsFresh := fun id hid => by
        simp only [List.length_append, List.length_singleton] at hid
        simp only [StoreTy.addCont]
        split
        · next heq => omega
        · exact h.contsFresh id (by omega)
      contsOk := fun id seg' hget => by
        by_cases hlt : id < store.conts.length
        · rw [List.getElem?_append_left hlt] at hget
          obtain ⟨a, r, se, e, u', hs, hst⟩ := h.contsOk id seg' hget
          exact ⟨a, r, se, e, u', hext.conts _ _ hs, hst.mono hext⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget
          cases hdiff : id - store.conts.length with
          | zero =>
            rw [hdiff] at hget
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            have heq : id = store.conts.length := by omega
            subst heq
            exact ⟨argTy, retTy, segEff, eff, u, by simp [StoreTy.addCont], hseg.mono hext⟩
          | succ k =>
            rw [hdiff] at hget
            simp at hget
      labelsFresh := h.labelsFresh
      cellsFresh := h.cellsFresh
      cellsBound := h.cellsBound
      heldEmpty := h.heldEmpty
      memAboveBase := h.memAboveBase
      memWf := h.memWf
      laidFresh := h.laidFresh
      laidMeta := h.laidMeta
      laidDisjoint := h.laidDisjoint
      laidDisjointBlocks := h.laidDisjointBlocks
      laidOk := h.laidOk
      cellsOk := fun a v hv => by
        obtain ⟨t, ht, hvt⟩ := h.cellsOk a v hv
        exact ⟨t, ht, hvt.mono hext⟩ }

/-! ## Handler lookup, `deliver`, `leave`, and `apply` -/

theorem lookup_none_not_mem_map {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {k : α}, xs.lookup k = none → k ∉ xs.map (·.1)
  | [], _, _ => by simp
  | (a, b) :: xs, k, h => by
    simp only [List.lookup] at h
    cases hka : (k == a) with
    | true => rw [hka] at h; cases h
    | false =>
      rw [hka] at h
      have hne : k ≠ a := by intro heq; subst heq; simp at hka
      simp [hne, lookup_none_not_mem_map h]

theorem lookup_some_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {k : α} {v : β}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: xs, k, v, h => by
    simp only [List.lookup] at h
    cases hka : (k == a) with
    | true =>
      rw [hka] at h
      simp only [Option.some.injEq] at h
      have heq : k = a := beq_iff_eq.mp hka
      subst heq; subst h
      exact List.mem_cons_self
    | false =>
      rw [hka] at h
      exact List.mem_cons_of_mem _ (lookup_some_mem h)

theorem nodup_ne_of_head {id dId : Nat} {rest : List Frame}
    (hnodup : (id :: stackIds rest).Nodup) (hmem : dId ∈ stackIds rest) :
    id ≠ dId := by
  have hnot := (List.nodup_cons.mp hnodup).1
  intro heq; subst heq; exact hnot hmem

/-- Searching a well-typed stack with distinct frame IDs for an operation in `inEff \ outEff`
    always succeeds and splits the stack cleanly around the matching handler frame. -/
theorem findHandler_spec {ctx : Ctx} {S : StoreTy} {op : Nat} :
    ∀ {stack : List Frame} {inTy outTy : FTy} {inEff outEff : Row},
      StackOk ctx S stack inTy inEff outTy outEff →
      (stackIds stack).Nodup →
      op ∈ inEff → op ∉ outEff →
      ∃ d fr hIn hOut hEff midEff,
        findHandler Frame.asHandler op stack = some d ∧
        stack = d.above ++ fr :: d.below ∧
        frameId fr = some d.id ∧
        fr.isTarget (.handler d.id) = true ∧
        (∀ f ∈ d.above, f.isTarget (.handler d.id) = false) ∧
        HandlerOk ctx S d.handler hIn hOut midEff ∧
        Row.le (Row.remove hEff (handledOps d.handler)) midEff ∧
        (op, d.arm) ∈ d.handler.ops ∧
        StackOk ctx S d.above inTy inEff hIn hEff ∧
        StackOk ctx S d.below hOut midEff outTy outEff := by
  intro stack inTy outTy inEff outEff hst hnodup hop hnotOut
  induction hst with
  | nil hle => exact absurd (hle op hop) hnotOut
  | call hle hρ hbody hrest ih =>
    rename_i ρ' _ body' stack' _ _ _ _ _ _
    have hnd' : (stackIds stack').Nodup := by simpa [stackIds, List.filterMap, frameId] using hnodup
    obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsplit, hfid, htar, hno, hh, hrow, harm, habove, hbelow⟩ :=
      ih hnd' (hle op hop) hnotOut
    refine ⟨⟨.call ρ' body' :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
      by simp [findHandler, handles, Frame.asHandler, hfind],
      by simp [hsplit], hfid, htar, ?_, hh, hrow, harm,
      .call hle hρ hbody habove, hbelow⟩
    intro f hf; cases hf with | head => rfl | tail _ hf' => exact hno f hf'
  | handler hh hrow hrest ih =>
    rename_i id h stack' inTy' hOut' outTy' inEff' midEff' outEff'
    cases hlook : h.ops.lookup op with
    | some arm =>
      refine ⟨⟨[], id, h, arm, stack'⟩, .handler id h, inTy', hOut', inEff', midEff',
        by simp [findHandler, handles, Frame.asHandler, hlook],
        rfl, rfl, by simp [Frame.isTarget], (fun _ hf => nomatch hf),
        hh, hrow, lookup_some_mem hlook, .nil (Row.le_refl _), hrest⟩
    | none =>
      have hnotMem : op ∉ handledOps h := lookup_none_not_mem_map hlook
      have hopMid : op ∈ midEff' := hrow op (Row.mem_remove.mpr ⟨hop, hnotMem⟩)
      have hndCons : (id :: stackIds stack').Nodup := by simpa [stackIds, frameId] using hnodup
      have hnd' : (stackIds stack').Nodup := (List.nodup_cons.mp hndCons).2
      obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsplit, hfid, htar, hno, hh2, hrow2, harm, habove, hbelow⟩ :=
        ih hnd' hopMid hnotOut
      have hmemD : d.id ∈ stackIds stack' := by
        rw [hsplit]
        exact mem_stackIds_of_isTarget (by simp) (Or.inl htar)
      have hne : id ≠ d.id := nodup_ne_of_head hndCons hmemD
      refine ⟨⟨.handler id h :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
        by simp [findHandler, handles, Frame.asHandler, hlook, hfind],
        by simp [hsplit], hfid, htar, ?_, hh2, hrow2, harm,
        .handler hh hrow habove, hbelow⟩
      intro f hf; cases hf with
      | head => simp [Frame.isTarget, hne]
      | tail _ hf' => exact hno f hf'
  | label hl hrest ih =>
    rename_i id stack' _ _ _ _
    have hndCons : (id :: stackIds stack').Nodup := by simpa [stackIds, frameId] using hnodup
    obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsplit, hfid, htar, hno, hh, hrow, harm, habove, hbelow⟩ :=
      ih (List.nodup_cons.mp hndCons).2 hop hnotOut
    refine ⟨⟨.label id :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
      by simp [findHandler, handles, Frame.asHandler, hfind],
      by simp [hsplit], hfid, htar, ?_, hh, hrow, harm,
      .label hl habove, hbelow⟩
    intro f hf; cases hf with | head => rfl | tail _ hf' => exact hno f hf'
  | guard hfn hc hp he hrest ih =>
    rename_i fn caps _ stack' _ _ _ _
    have hnd' : (stackIds stack').Nodup := by simpa [stackIds, List.filterMap, frameId] using hnodup
    obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsplit, hfid, htar, hno, hh, hrow, harm, habove, hbelow⟩ :=
      ih hnd' hop hnotOut
    refine ⟨⟨.guard fn caps :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
      by simp [findHandler, handles, Frame.asHandler, hfind],
      by simp [hsplit], hfid, htar, ?_, hh, hrow, harm,
      .guard hfn hc hp he habove, hbelow⟩
    intro f hf; cases hf with | head => rfl | tail _ hf' => exact hno f hf'
  | cell hc hrest ih =>
    rename_i a _ stack' _ _ _ _
    have hnd' : (stackIds stack').Nodup := by simpa [stackIds, List.filterMap, frameId] using hnodup
    obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsplit, hfid, htar, hno, hh, hrow, harm, habove, hbelow⟩ :=
      ih hnd' hop hnotOut
    refine ⟨⟨.cell a :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
      by simp [findHandler, handles, Frame.asHandler, hfind],
      by simp [hsplit], hfid, htar, ?_, hh, hrow, harm,
      .cell hc habove, hbelow⟩
    intro f hf; cases hf with | head => rfl | tail _ hf' => exact hno f hf'
  | cellL hl hrest ih =>
    rename_i a _ _ stack' _ _ _ _
    have hnd' : (stackIds stack').Nodup := by simpa [stackIds, List.filterMap, frameId] using hnodup
    obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsplit, hfid, htar, hno, hh, hrow, harm, habove, hbelow⟩ :=
      ih hnd' hop hnotOut
    refine ⟨⟨.cell a :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
      by simp [findHandler, handles, Frame.asHandler, hfind],
      by simp [hsplit], hfid, htar, ?_, hh, hrow, harm,
      .cellL hl habove, hbelow⟩
    intro f hf; cases hf with | head => rfl | tail _ hf' => exact hno f hf'
  | lend hc hrest ih =>
    rename_i uniq a b _ stack' _ _ _ _
    have hnd' : (stackIds stack').Nodup := by simpa [stackIds, List.filterMap, frameId] using hnodup
    obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsplit, hfid, htar, hno, hh, hrow, harm, habove, hbelow⟩ :=
      ih hnd' hop hnotOut
    refine ⟨⟨.lend uniq a b :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
      by simp [findHandler, handles, Frame.asHandler, hfind],
      by simp [hsplit], hfid, htar, ?_, hh, hrow, harm,
      .lend hc habove, hbelow⟩
    intro f hf; cases hf with | head => rfl | tail _ hf' => exact hno f hf'
  | yield hv hrest ih =>
    rename_i v _ _ _ stack' _ _
    have hnd' : (stackIds stack').Nodup := by simpa [stackIds, List.filterMap, frameId] using hnodup
    obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsplit, hfid, htar, hno, hh, hrow, harm, habove, hbelow⟩ :=
      ih hnd' hop hnotOut
    refine ⟨⟨.yield v :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
      by simp [findHandler, handles, Frame.asHandler, hfind],
      by simp [hsplit], hfid, htar, ?_, hh, hrow, harm,
      .yield hv habove, hbelow⟩
    intro f hf; cases hf with | head => rfl | tail _ hf' => exact hno f hf'
  | exit hle _ _ _ _ _ _ =>
    exact absurd (hle op hop) (by simp)
  | loop hh hrow1 hrow2 hρ hbody hrest ih =>
    rename_i id h ρ' Γ' body' stack' bodyRet' hOut' outTy' inEff' bodyEff' midEff' outEff'
    cases hlook : h.ops.lookup op with
    | some arm =>
      refine ⟨⟨[], id, h, arm, stack'⟩, .loop id h ρ' body', bodyRet', hOut', inEff', midEff',
        by simp [findHandler, handles, Frame.asHandler, hlook],
        rfl, rfl, by simp [Frame.isTarget], (fun _ hf => nomatch hf),
        hh, hrow1, lookup_some_mem hlook, .nil (Row.le_refl _), hrest⟩
    | none =>
      have hnotMem : op ∉ handledOps h := lookup_none_not_mem_map hlook
      have hopMid : op ∈ midEff' := hrow1 op (Row.mem_remove.mpr ⟨hop, hnotMem⟩)
      have hndCons : (id :: stackIds stack').Nodup := by simpa [stackIds, frameId] using hnodup
      have hnd' : (stackIds stack').Nodup := (List.nodup_cons.mp hndCons).2
      obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsplit, hfid, htar, hno, hh2, hrow2', harm, habove, hbelow⟩ :=
        ih hnd' hopMid hnotOut
      have hmemD : d.id ∈ stackIds stack' := by
        rw [hsplit]
        exact mem_stackIds_of_isTarget (by simp) (Or.inl htar)
      have hne : id ≠ d.id := nodup_ne_of_head hndCons hmemD
      refine ⟨⟨.loop id h ρ' body' :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
        by simp [findHandler, handles, Frame.asHandler, hlook, hfind],
        by simp [hsplit], hfid, htar, ?_, hh2, hrow2', harm,
        .loop hh hrow1 hrow2 hρ hbody habove, hbelow⟩
      intro f hf; cases hf with
      | head => simp [Frame.isTarget, hne]
      | tail _ hf' => exact hno f hf'

/-- Splitting a typed stack around `findLabel Frame.asLabel id stack = some (above, below)`. -/
theorem findLabel_spec {ctx : Ctx} {S : StoreTy} {id : Nat} :
    ∀ {stack above below : List Frame} {inTy outTy : FTy} {inEff outEff : Row} {τ : FTy},
      StackOk ctx S stack inTy inEff outTy outEff →
      S.labels id = some τ →
      findLabel Frame.asLabel id stack = some (above, below) →
      ∃ labEff,
        stack = above ++ .label id :: below ∧
        (∀ f ∈ above, f.isTarget (.label id) = false) ∧
        StackOk ctx S below τ labEff outTy outEff := by
  intro stack above below inTy outTy inEff outEff τ hst hlab hfind
  induction hst generalizing above below with
  | nil _ => simp [findLabel] at hfind
  | call _ _ _ hrest ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some res =>
      rcases res with ⟨ab, bel⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨eff, hsp, hno, hbel⟩ := ih hf
      refine ⟨eff, by simp [hsp], ?_, hbel⟩
      intro f hm; cases hm with | head => rfl | tail _ hm' => exact hno f hm'
  | handler _ _ hrest ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some res =>
      rcases res with ⟨ab, bel⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨eff, hsp, hno, hbel⟩ := ih hf
      refine ⟨eff, by simp [hsp], ?_, hbel⟩
      intro f hm; cases hm with | head => rfl | tail _ hm' => exact hno f hm'
  | label hl hrest ih =>
    rename_i id' stack' t' _ eff' _
    simp only [findLabel, Frame.asLabel] at hfind
    by_cases heq : id' = id
    · subst heq
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl⟩
      rw [hlab] at hl; simp only [Option.some.injEq] at hl; subst hl
      exact ⟨eff', rfl, (fun _ h => nomatch h), hrest⟩
    · simp only [Option.some.injEq, heq, ↓reduceIte] at hfind
      cases hf : findLabel Frame.asLabel id stack' with
      | none => rw [hf] at hfind; simp at hfind
      | some res =>
        rcases res with ⟨ab, bel⟩
        rw [hf] at hfind; simp at hfind
        rcases hfind with ⟨rfl, rfl⟩
        obtain ⟨eff, hsp, hno, hbel⟩ := ih hf
        refine ⟨eff, by simp [hsp], ?_, hbel⟩
        intro f hm; cases hm with
        | head => simp [Frame.isTarget, heq]
        | tail _ hm' => exact hno f hm'
  | guard _ _ _ _ hrest ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some res =>
      rcases res with ⟨ab, bel⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨eff, hsp, hno, hbel⟩ := ih hf
      refine ⟨eff, by simp [hsp], ?_, hbel⟩
      intro f hm; cases hm with | head => rfl | tail _ hm' => exact hno f hm'
  | cell _ hrest ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some res =>
      rcases res with ⟨ab, bel⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨eff, hsp, hno, hbel⟩ := ih hf
      refine ⟨eff, by simp [hsp], ?_, hbel⟩
      intro f hm; cases hm with | head => rfl | tail _ hm' => exact hno f hm'
  | cellL _ hrest ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some res =>
      rcases res with ⟨ab, bel⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨eff, hsp, hno, hbel⟩ := ih hf
      refine ⟨eff, by simp [hsp], ?_, hbel⟩
      intro f hm; cases hm with | head => rfl | tail _ hm' => exact hno f hm'
  | lend _ hrest ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some res =>
      rcases res with ⟨ab, bel⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨eff, hsp, hno, hbel⟩ := ih hf
      refine ⟨eff, by simp [hsp], ?_, hbel⟩
      intro f hm; cases hm with | head => rfl | tail _ hm' => exact hno f hm'
  | yield _ hrest ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some res =>
      rcases res with ⟨ab, bel⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨eff, hsp, hno, hbel⟩ := ih hf
      refine ⟨eff, by simp [hsp], ?_, hbel⟩
      intro f hm; cases hm with | head => rfl | tail _ hm' => exact hno f hm'
  | exit _ _ _ _ _ _ _ ih_stack _ =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some res =>
      rcases res with ⟨ab, bel⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨eff, hsp, hno, hbel⟩ := ih_stack hf
      refine ⟨eff, by simp [hsp], ?_, hbel⟩
      intro f hm; cases hm with | head => rfl | tail _ hm' => exact hno f hm'
  | loop _ _ _ _ _ hrest ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some res =>
      rcases res with ⟨ab, bel⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨eff, hsp, hno, hbel⟩ := ih hf
      refine ⟨eff, by simp [hsp], ?_, hbel⟩
      intro f hm; cases hm with | head => rfl | tail _ hm' => exact hno f hm'

/-! ## `deliver` and `leave` preservation (never `.stuck`!) -/

/-- `Store.release` preserves `conts` and `labels`. -/
theorem Store.release_conts_labels {store : Store Frame} {a : Nat} :
    (store.release a).conts = store.conts ∧ (store.release a).labels = store.labels := by
  cases store
  simp only [Store.release]
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Popping the head of any `StackOk` stack leaves a `StackOk` tail, and gives guard/cell info. -/
theorem StackOk.popInfo {ctx : Ctx} {S : StoreTy}
    {fr : Frame} {rest : List Frame} {inTy outTy : FTy} {inEff outEff : Row}
    (h : StackOk ctx S (fr :: rest) inTy inEff outTy outEff) :
    (∃ rIn rEff, StackOk ctx S rest rIn rEff outTy outEff) ∧
    (∀ fn caps, fr = .guard fn caps →
      ∃ sig, ctx.fn? fn = some sig ∧ HasVals ctx S caps sig.caps ∧ sig.params = [] ∧ sig.eff = []) ∧
    (∀ a, fr = .cell a → (∃ t, S.cells a = some t) ∨ (∃ l t, S.laid a = some (l, t))) := by
  cases h with
  | call _ _ _ hst => exact ⟨⟨_, _, hst⟩, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  | handler _ _ hst => exact ⟨⟨_, _, hst⟩, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  | label _ hst => exact ⟨⟨_, _, hst⟩, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  | guard hfn hc hp he hst =>
    exact ⟨⟨_, _, hst⟩, (fun _ _ heq => by cases heq; exact ⟨_, hfn, hc, hp, he⟩), (fun _ h => by cases h)⟩
  | cell hc hst =>
    exact ⟨⟨_, _, hst⟩, (fun _ _ h => by cases h), (fun _ heq => by cases heq; exact Or.inl ⟨_, hc⟩)⟩
  | cellL hl hst =>
    exact ⟨⟨_, _, hst⟩, (fun _ _ h => by cases h), (fun _ heq => by cases heq; exact Or.inr ⟨_, _, hl⟩)⟩
  | lend _ hst => exact ⟨⟨_, _, hst⟩, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  | yield _ hst => exact ⟨⟨_, _, hst⟩, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  | exit _ hst _ _ _ _ _ => exact ⟨⟨_, _, hst⟩, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  | loop _ _ _ _ _ hst => exact ⟨⟨_, _, hst⟩, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩

/-- Outcome of a non-stuck step from a typed stack/store. -/
def SafeStep (ctx : Ctx) (S : StoreTy) (r : Step Core.State Value) : Prop :=
  match r with
  | .next s' => StateOk ctx S s'
  | .halt v => HasVal ctx S v ctx.mainRet
  | .stuck => False

theorem deliver_leave_ok {ctx : Ctx} {p : Core.Program} {S : StoreTy} (hp : ProgramOk ctx p) :
    (∀ {stack : List Frame} {v : Value} {inTy : FTy} {inEff : Row} {store : Store Frame},
      HasVal ctx S v inTy →
      StackOk ctx S stack inTy inEff ctx.mainRet ctx.mainEff →
      StoreOk ctx S store →
      IdsUnique stack store.conts store.labels →
      SafeStep ctx S (deliver p v stack store)) := by
  intro stack
  -- We prove `deliver` by structural induction on `stack`, using an inline helper for `leave`!
  have hleave :
      ∀ (above below : List Frame) (fr : Frame) (target : Target) (after : After)
        (sIn targetTy : FTy) (sEff targetEff : Row) (store : Store Frame),
        StackOk ctx S (above ++ fr :: below) sIn sEff ctx.mainRet ctx.mainEff →
        (∀ f ∈ above, f.isTarget target = false) →
        fr.isTarget target = true →
        AfterOk ctx S after targetTy targetEff →
        StackOk ctx S below targetTy targetEff ctx.mainRet ctx.mainEff →
        StoreOk ctx S store →
        IdsUnique (above ++ fr :: below) store.conts store.labels →
        (∀ {v : Value} {store' : Store Frame},
          HasVal ctx S v targetTy →
          StoreOk ctx S store' →
          IdsUnique below store'.conts store'.labels →
          SafeStep ctx S (deliver p v below store')) →
        SafeStep ctx S (leave p target after (above ++ fr :: below) store) := by
    intro above
    induction above with
    | nil =>
      intro below fr target after sIn targetTy sEff targetEff store _ _ htar hafter hbelow hstore hids hdelBelow
      simp only [List.nil_append, leave, htar, ↓reduceIte]
      cases hafter with
      | yield hv => exact hdelBelow hv hstore hids.pop
      | invoke hfn hcaps hargs heff =>
        obtain ⟨s', hs', hok⟩ := callFn_ok hp hfn hcaps hargs (hbelow.weakenEff heff) hstore hids.pop
        simpa [SafeStep, hs'] using hok
    | cons f rest ih =>
      intro below fr target after sIn targetTy sEff targetEff store hst hno htar hafter hbelow hstore hids hdelBelow
      have hfNo : f.isTarget target = false := hno f List.mem_cons_self
      have hrestNo : ∀ g ∈ rest, g.isTarget target = false := fun g hg => hno g (List.mem_cons_of_mem f hg)
      obtain ⟨⟨rIn, rEff, hrestOk⟩, hguardInfo, hcellInfo⟩ := hst.popInfo
      simp only [List.cons_append, leave, hfNo, Bool.false_eq_true, ↓reduceIte]
      cases f with
      | guard fn caps =>
        obtain ⟨sig, hfn, hcaps, hparams, heff⟩ := hguardInfo fn caps rfl
        have hnil : HasVals ctx S [] sig.params := by rw [hparams]; exact .nil
        have hexitStack : StackOk ctx S (.exit target after :: (rest ++ fr :: below))
            sig.ret sig.eff ctx.mainRet ctx.mainEff :=
          .exit (by rw [heff]; exact Row.le_refl []) hrestOk rfl hrestNo htar hafter hbelow
        obtain ⟨s', hs', hok⟩ := callFn_ok hp hfn hcaps hnil hexitStack hstore (hids.pop.pushNonId rfl)
        simpa [SafeStep, hs'] using hok
      | cell a =>
        have hcell := hcellInfo a rfl
        have ⟨hrc, hrl⟩ := Store.release_conts_labels (store := store) (a := a)
        exact ih below fr target after rIn targetTy rEff targetEff (store.release a)
          hrestOk hrestNo htar hafter hbelow (hstore.releaseAny hcell) (by rw [hrc, hrl]; exact hids.pop) hdelBelow
      | call _ _ | handler _ _ | label _ | lend _ _ _ | yield _ | exit _ _ | loop _ _ _ _ =>
        exact ih below fr target after rIn targetTy rEff targetEff store
          hrestOk hrestNo htar hafter hbelow hstore hids.pop hdelBelow
  -- Now prove `deliver` by strong induction on `stack.length` so `exit` can invoke `deliver` on `below`!
  suffices hstrong : ∀ (n : Nat) (st : List Frame), st.length ≤ n →
      ∀ {v : Value} {inTy : FTy} {inEff : Row} {store : Store Frame},
        HasVal ctx S v inTy →
        StackOk ctx S st inTy inEff ctx.mainRet ctx.mainEff →
        StoreOk ctx S store →
        IdsUnique st store.conts store.labels →
        SafeStep ctx S (deliver p v st store) by
    intro v inTy inEff store hv hst hstore hids
    exact hstrong stack.length stack (Nat.le_refl _) hv hst hstore hids
  intro n
  induction n with
  | zero =>
    intro stack hlen v inTy inEff store hv hst _ _
    have hnil : stack = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    cases hst with
    | nil _ => simpa [deliver, SafeStep] using hv
  | succ n ih =>
    intro stack hlen v inTy inEff store hv hst hstore hids
    cases hst with
    | nil _ => simpa [deliver, SafeStep] using hv
    | call _ hρ hbody hrest =>
      simp only [deliver, SafeStep]
      exact .mk (hρ.append (.cons hv .nil)) hbody hrest hstore hids.pop
    | handler hh _ hrest =>
      cases hh with
      | mk hcaps hret hrc hrp hro hre _ =>
        have hargs := hrp.symm ▸ HasVals.cons hv HasVals.nil
        have hcaps' := hrc.symm ▸ hcaps
        have hst' := hrest.weakenEff hre
        rw [← hro] at hst'
        obtain ⟨s', hs', hok⟩ := callFn_ok hp hret hcaps' hargs hst' hstore hids.pop
        simpa [deliver, SafeStep, hs'] using hok
    | label _ hrest =>
      simp only [deliver]
      exact ih _ (by simp at hlen; omega) hv hrest hstore hids.pop
    | guard hfn hcaps hparams heff hrest =>
      rename_i _ _ sig _
      have hnil := hparams.symm ▸ (HasVals.nil : HasVals ctx S [] [])
      have hle0 : Row.le sig.eff inEff := heff.symm ▸ Row.le_nil inEff
      have hst' := StackOk.yield (anyTy := sig.ret) hv (hrest.weakenEff hle0)
      obtain ⟨s', hs', hok⟩ := callFn_ok hp hfn hcaps hnil hst' hstore (hids.pop.pushNonId rfl)
      simpa [deliver, SafeStep, hs'] using hok
    | cell hc hrest =>
      rename_i a _ _
      simp only [deliver]
      have ⟨hrc, hrl⟩ := Store.release_conts_labels (store := store) (a := a)
      exact ih _ (by simp at hlen; omega) hv hrest (hstore.release hc) (by rw [hrc, hrl]; exact hids.pop)
    | cellL hl hrest =>
      rename_i a _ _ _
      simp only [deliver]
      have ⟨hrc, hrl⟩ := Store.release_conts_labels (store := store) (a := a)
      exact ih _ (by simp at hlen; omega) hv hrest (hstore.releaseLaid hl) (by rw [hrc, hrl]; exact hids.pop)
    | lend _ hrest =>
      simp only [deliver]
      exact ih _ (by simp at hlen; omega) hv hrest hstore hids.pop
    | yield hw hrest =>
      simp only [deliver]
      exact ih _ (by simp at hlen; omega) hw hrest hstore hids.pop
    | exit _ hstack hsplit hno htar hafter hbelow =>
      rename_i below _ _ _ _
      subst hsplit
      simp only [deliver]
      have hlenBelow : below.length ≤ n := by
        simp only [List.length_cons, List.length_append] at hlen
        omega
      exact hleave _ _ _ _ _ _ _ _ _ store
        hstack hno htar hafter hbelow hstore hids.pop
        (fun {v'} {store'} hv' hstore' hids' => ih below hlenBelow hv' hbelow hstore' hids')
    | loop hh hrow1 hrow2 hρ hbody hrest =>
      simp only [deliver, SafeStep]
      exact .mk hρ hbody (.loop hh hrow2 hrow2 hρ hbody hrest) hstore hids

/-- Standalone `leave` preservation theorem reusing `deliver_leave_ok`. -/
theorem leave_ok {ctx : Ctx} {p : Core.Program} {S : StoreTy} (hp : ProgramOk ctx p)
    {above below : List Frame} {fr : Frame} {target : Target} {after : After}
    {sIn targetTy : FTy} {sEff targetEff : Row} {store : Store Frame}
    (hst : StackOk ctx S (above ++ fr :: below) sIn sEff ctx.mainRet ctx.mainEff)
    (hno : ∀ f ∈ above, f.isTarget target = false)
    (htar : fr.isTarget target = true)
    (hafter : AfterOk ctx S after targetTy targetEff)
    (hbelow : StackOk ctx S below targetTy targetEff ctx.mainRet ctx.mainEff)
    (hstore : StoreOk ctx S store)
    (hids : IdsUnique (above ++ fr :: below) store.conts store.labels) :
    SafeStep ctx S (leave p target after (above ++ fr :: below) store) := by
  induction above generalizing sIn sEff store with
  | nil =>
    simp only [List.nil_append, leave, htar, ↓reduceIte]
    cases hafter with
    | yield hv => exact deliver_leave_ok hp hv hbelow hstore hids.pop
    | invoke hfn hcaps hargs heff =>
      obtain ⟨s', hs', hok⟩ := callFn_ok hp hfn hcaps hargs (hbelow.weakenEff heff) hstore hids.pop
      simpa [SafeStep, hs'] using hok
  | cons f rest ih =>
    have hfNo : f.isTarget target = false := hno f List.mem_cons_self
    have hrestNo : ∀ g ∈ rest, g.isTarget target = false := fun g hg => hno g (List.mem_cons_of_mem f hg)
    obtain ⟨⟨rIn, rEff, hrestOk⟩, hguardInfo, hcellInfo⟩ := hst.popInfo
    simp only [List.cons_append, leave, hfNo, Bool.false_eq_true, ↓reduceIte]
    cases f with
    | guard fn caps =>
      obtain ⟨sig, hfn, hcaps, hparams, heff⟩ := hguardInfo fn caps rfl
      have hnil : HasVals ctx S [] sig.params := by rw [hparams]; exact .nil
      have hexitStack : StackOk ctx S (.exit target after :: (rest ++ fr :: below))
          sig.ret sig.eff ctx.mainRet ctx.mainEff :=
        .exit (by rw [heff]; exact Row.le_refl []) hrestOk rfl hrestNo htar hafter hbelow
      obtain ⟨s', hs', hok⟩ := callFn_ok hp hfn hcaps hnil hexitStack hstore (hids.pop.pushNonId rfl)
      simpa [SafeStep, hs'] using hok
    | cell a =>
      have hcell := hcellInfo a rfl
      have ⟨hrc, hrl⟩ := Store.release_conts_labels (store := store) (a := a)
      exact ih hrestOk hrestNo (hstore.releaseAny hcell) (by rw [hrc, hrl]; exact hids.pop)
    | call _ _ | handler _ _ | label _ | lend _ _ _ | yield _ | exit _ _ | loop _ _ _ _ =>
      exact ih hrestOk hrestNo hstore hids.pop

/-! ## `apply` helper (covers `call`, `tail`, `handle`, `label`, `guard`, `cell`, `lend`) -/

/-- Applying a typed callable value `fv : .fn ps r feff u ts` to typed arguments `vs : ps`. -/
theorem apply_fnVal_ok {ctx : Ctx} {p : Core.Program} {S : StoreTy} (hp : ProgramOk ctx p)
    {fv : Value} {vs : List Value} {ps : List FTy} {r : FTy} {feff : Row} {u : UseClass} {ts : Bool}
    {stack : List Frame} {store : Store Frame}
    (hfv : HasVal ctx S fv (.fn ps r feff u ts))
    (hvs : HasVals ctx S vs ps)
    (hst : StackOk ctx S stack r feff ctx.mainRet ctx.mainEff)
    (hstore : StoreOk ctx S store)
    (hids : IdsUnique stack store.conts store.labels) :
    match fv with
    | .clo fn caps => SafeStep ctx S (apply p (.fn fn caps vs) stack store)
    | .cont id =>
      match vs with
      | [v] =>
        (takeCont store.conts id = none) ∨
        SafeStep ctx S (apply p (.cont id v) stack store)
      | _ => False
    | _ => False := by
  cases hfv with
  | clo hfn hcaps =>
    simp only [apply]
    obtain ⟨s', hs', hok⟩ := callFn_ok hp hfn hcaps hvs hst hstore hids
    simpa [SafeStep, hs'] using hok
  | cont hcont =>
    cases hvs with
    | cons hv hnil =>
      cases hnil
      simp only [apply]
      cases htake : takeCont store.conts _ with
      | none => exact Or.inl rfl
      | some res =>
        rcases res with ⟨seg, conts'⟩
        right
        obtain ⟨⟨argTy, retTy, segEff, eff', u', hsc, hseg⟩, hstore'⟩ := hstore.takeContStore htake
        rw [hcont] at hsc
        simp only [Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨rfl, rfl, rfl, _⟩
        exact deliver_leave_ok hp hv (hseg.append hst) hstore' (hids.takeFromCont htake)

/-- Applying a typed label value `fv : .label rg τ` to `v : τ`. -/
theorem apply_labelVal_ok {ctx : Ctx} {p : Core.Program} {S : StoreTy} (hp : ProgramOk ctx p)
    {fv v : Value} {rg : Rgn} {τ : FTy} {anyTy : FTy} {anyEff : Row}
    {stack : List Frame} {store : Store Frame}
    (hfv : HasVal ctx S fv (.label rg τ))
    (hv : HasVal ctx S v τ)
    (hst : StackOk ctx S stack anyTy anyEff ctx.mainRet ctx.mainEff)
    (hstore : StoreOk ctx S store)
    (hids : IdsUnique stack store.conts store.labels) :
    match fv with
    | .label id =>
      (findLabel Frame.asLabel id stack = none) ∨
      SafeStep ctx S (apply p (.label id v) stack store)
    | _ => False := by
  cases hfv with
  | label hlab =>
    rename_i id
    simp only [apply]
    cases hf : findLabel Frame.asLabel id stack with
    | none => exact Or.inl rfl
    | some res =>
      rcases res with ⟨above, below⟩
      right
      obtain ⟨labEff, hsplit, hno, hbelow⟩ := findLabel_spec hst hlab hf
      rw [hsplit] at hst hids ⊢
      exact leave_ok hp hst hno (by simp [Frame.isTarget]) (.yield hv) hbelow hstore hids

/-! ## Master Single-Step Soundness (`step_safe`) -/

/-- The complete Layer-1 step outcome for a `StateOk` state:
    either it steps cleanly to `StateOk` with a monotone store extension `S'`,
    or it halts with a typed value of `ctx.mainRet`,
    or it hits one of the explicitly classified `Fault`s. -/
def StepSafe (ctx : Ctx) (p : Core.Program) (S : StoreTy) (s : Core.State) : Prop :=
  Fault p s ∨
  match Core.step p s with
  | .next s' => ∃ S', S.Extends S' ∧ StateOk ctx S' s'
  | .halt v => ∃ S', S.Extends S' ∧ HasVal ctx S' v ctx.mainRet
  | .stuck => Fault p s

theorem SafeStep.toStepSafe {ctx : Ctx} {p : Core.Program} {S S' : StoreTy} {s : Core.State}
    {r : Step Core.State Value} (heq : Core.step p s = r) (hext : S.Extends S')
    (h : SafeStep ctx S' r) : StepSafe ctx p S s := by
  right
  rw [heq]
  cases r with
  | next s' => exact ⟨S', hext, h⟩
  | halt v => exact ⟨S', hext, h⟩
  | stuck => exact False.elim h

/-- When `a < memBase` and `m.bytes` has no bytes below `memBase`, `m.write a 8 v = none`. -/
theorem Memory.write8_none_below {m : Memory} {a v : Nat}
    (hmem : ∀ k, k < memBase → m.bytes.contains k = false) (ha : a < memBase) :
    m.write a 8 v = none := by
  cases m with
  | mk bytes blocks next statics =>
    simp only [Memory.write, List.range, List.range.loop, List.foldlM_cons, Nat.add_zero]
    have h0 : bytes.contains a = false := hmem a ha
    simp [h0]

/-- Extending an environment with an extra local preserves evaluation of existing atoms. -/
theorem atom_eval_append {env : Env} {w : Value} {a : Atom} {v : Value}
    (h : a.eval env = some v) : a.eval (env ++ [w]) = some v := by
  cases a with
  | int n => exact h
  | var i =>
    simp only [Atom.eval] at h ⊢
    have hlt : i < env.length := (List.getElem?_eq_some_iff.mp h).1
    rw [List.getElem?_append_left hlt]
    exact h

theorem evalAtoms_append {env : Env} {w : Value} :
    ∀ {args : List Atom} {vs : List Value},
      evalAtoms env args = some vs → evalAtoms (env ++ [w]) args = some vs
  | [], _, h => h
  | a :: as, _, h => by
    simp only [evalAtoms] at h ⊢
    cases ha : a.eval env with
    | none => rw [ha] at h; cases h
    | some v =>
      cases has : evalAtoms env as with
      | none => rw [ha, has] at h; cases h
      | some vs =>
        rw [ha, has] at h
        rw [atom_eval_append ha, evalAtoms_append has]
        exact h

theorem evalAtoms_concat {env : Env} :
    ∀ {a1 a2 : List Atom} {v1 v2 : List Value},
      evalAtoms env a1 = some v1 → evalAtoms env a2 = some v2 →
      evalAtoms env (a1 ++ a2) = some (v1 ++ v2)
  | [], _, _, _, h1, h2 => by
    simp only [evalAtoms, Option.some.injEq] at h1; subst h1; exact h2
  | a :: a1, a2, _, v2, h1, h2 => by
    simp only [evalAtoms] at h1
    cases ha : a.eval env with
    | none => rw [ha] at h1; cases h1
    | some v =>
      cases has : evalAtoms env a1 with
      | none => rw [ha, has] at h1; cases h1
      | some vs1 =>
        rw [ha, has] at h1
        simp only [Option.some.injEq] at h1; subst h1
        simp [evalAtoms, ha, evalAtoms_concat has h2]

/-- Single-constructor projection paths (`s.tag = none`) always succeed on typed values. -/
theorem part_total {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) :
    ∀ {path : List PathStep} {v : Value} {t0 t : FTy},
      HasVal ctx S v t0 → partTy ctx t0 path = some t →
      (∀ s ∈ path, s.tag = none) →
      ∃ w, v.part path = some w ∧ HasVal ctx S w t
  | [], v, t0, t, hv, hpt, _ => by
    simp only [partTy, Option.some.injEq] at hpt; subst hpt
    exact ⟨v, rfl, hv⟩
  | s :: path, v, t0, t, hv, hpt, hnone => by
    have hstag : s.tag = none := hnone s (List.Mem.head _)
    have hrest : ∀ s' ∈ path, s'.tag = none := fun s' hs' => hnone s' (List.Mem.tail _ hs')
    cases hv with
    | data hctor hvs =>
      rename_i tag id vs fields
      simp only [partTy] at hpt
      obtain ⟨d, hd, hmem⟩ := hctx.ctorByTag_sound _ _ _ hctor
      simp only [hd, hstag] at hpt
      cases hctors : d.ctors with
      | nil => rw [hctors] at hmem; cases hmem
      | cons c rest =>
        cases rest with
        | cons _ _ => simp [hctors] at hpt
        | nil =>
          simp only [hctors] at hpt hmem
          have heq : ⟨tag, fields⟩ = c := List.mem_singleton.mp hmem
          cases heq
          cases hft : fields[s.field]? with
          | none => simp [hft] at hpt
          | some ft =>
            simp only [hft, Option.bind_some] at hpt
            obtain ⟨fv, hfv, hfvt⟩ := hvs.getElem? hft
            obtain ⟨w, hw, hwt⟩ := part_total hctx hfvt hpt hrest
            exact ⟨w, by simp [Value.part, PathStep.fits, hstag, hfv, hw], hwt⟩
    | int _ | unit | clo _ _ | cont _ | label _ | ref _ _ _ | refL _ _ _ =>
      simp [partTy] at hpt

/-- Updating along a single-constructor projection path always succeeds on typed values. -/
theorem putPart_total {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) :
    ∀ {path : List PathStep} {v w : Value} {t0 t : FTy},
      HasVal ctx S v t0 → partTy ctx t0 path = some t →
      (∀ s ∈ path, s.tag = none) → HasVal ctx S w t →
      ∃ v', v.putPart path w = some v' ∧ HasVal ctx S v' t0
  | [], _, w, t0, t, _, hpt, _, hw => by
    simp only [partTy, Option.some.injEq] at hpt; subst hpt
    exact ⟨w, rfl, hw⟩
  | s :: path, v, w, t0, t, hv, hpt, hnone, hw => by
    have hstag : s.tag = none := hnone s (List.Mem.head _)
    have hrest : ∀ s' ∈ path, s'.tag = none := fun s' hs' => hnone s' (List.Mem.tail _ hs')
    cases hv with
    | data hctor hvs =>
      rename_i tag id vs fields
      simp only [partTy] at hpt
      obtain ⟨d, hd, hmem⟩ := hctx.ctorByTag_sound _ _ _ hctor
      simp only [hd, hstag] at hpt
      cases hctors : d.ctors with
      | nil => rw [hctors] at hmem; cases hmem
      | cons c rest =>
        cases rest with
        | cons _ _ => simp [hctors] at hpt
        | nil =>
          simp only [hctors] at hpt hmem
          have heq : ⟨tag, fields⟩ = c := List.mem_singleton.mp hmem
          cases heq
          cases hft : fields[s.field]? with
          | none => simp [hft] at hpt
          | some ft =>
            simp only [hft, Option.bind_some] at hpt
            obtain ⟨fv, hfv, hfvt⟩ := hvs.getElem? hft
            obtain ⟨fv', hfv', hfv't⟩ := putPart_total hctx hfvt hpt hrest hw
            exact ⟨.data tag (vs.set s.field fv'),
              by simp [Value.putPart, PathStep.fits, hstag, hfv, hfv'],
              .data hctor (hvs.set hft hfv't)⟩
    | int _ | unit | clo _ _ | cont _ | label _ | ref _ _ _ | refL _ _ _ =>
      simp [partTy] at hpt

private theorem memValOk_of_laySpan_zero {ctx : Ctx} {mem : Memory} :
    ∀ {addr : Nat} {l : Lay} {t : FTy},
      checkLay ctx l t = true → laySpan l = 0 → MemValOk ctx mem addr l t := by
  intro addr l
  match l with
  | .int n signed =>
    intro t hchk h0
    cases t with
    | int =>
      simp only [laySpan] at h0; subst h0
      exact .int (fun i hi => by omega)
    | unit | data _ | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never =>
      simp [checkLay] at hchk
  | .fields tag fs =>
    intro t hchk h0
    cases t with
    | unit =>
      simp only [checkLay, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hchk
      rcases hchk with ⟨rfl, rfl⟩; exact .unit
    | data id =>
      simp only [checkLay] at hchk
      cases hd : ctx.data? id with
      | none => simp [hd] at hchk
      | some d =>
        simp only [hd] at hchk
        cases hcs : d.ctors with
        | nil => simp [hcs] at hchk
        | cons c rest =>
          cases rest with
          | cons _ _ => simp [hcs] at hchk
          | nil =>
            simp only [hcs, Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨hctag, _⟩, hfsChk⟩
            simp only [laySpan] at h0
            have hmvFs : ∀ (fs0 : List (Nat × Lay)) (ts0 : List FTy),
                sizeOf fs0 ≤ sizeOf fs →
                checkLayFields ctx fs0 ts0 = true → laySpanFields fs0 = 0 →
                MemValOkFields ctx mem addr fs0 ts0 := by
              intro fs0
              induction fs0 with
              | nil =>
                intro ts0 _ hfc _
                cases ts0 with
                | nil => exact .nil
                | cons _ _ => simp [checkLayFields] at hfc
              | cons p rest0 ih =>
                rcases p with ⟨at_, fl⟩
                intro ts0 hsz hfc hsp0
                cases ts0 with
                | nil => simp [checkLayFields] at hfc
                | cons ft ts' =>
                  simp only [checkLayFields, Bool.and_eq_true] at hfc
                  simp only [laySpanFields] at hsp0
                  have hfl0 : laySpan fl = 0 := by omega
                  have hrest0 : laySpanFields rest0 = 0 := by omega
                  have _hlt : sizeOf fl < sizeOf (Lay.fields tag fs) := by
                    simp at hsz ⊢; omega
                  exact .cons (memValOk_of_laySpan_zero hfc.1 hfl0)
                    (ih ts' (by simp at hsz ⊢; omega) hfc.2 hrest0)
            exact .fields hd hcs hctag (hmvFs fs c.fields (Nat.le_refl _) hfsChk h0)
    | int | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never =>
      simp [checkLay] at hchk
  | .tagged cs =>
    intro t _ h0
    have h1 := laySpanTagged_ge_one cs
    simp only [laySpan] at h0
    omega
  | .addr | .pointer | .boxed _ | .callable | .held | .nothing =>
    intro t hchk _; simp [checkLay] at hchk
termination_by _ l => sizeOf l
decreasing_by exact _hlt

theorem StoreOk.laid_dead_bytes_blocks {ctx : Ctx} {S : StoreTy} {store : Store Frame}
    {base off : Nat} {l : Laid} {cellTy : FTy}
    (hstore : StoreOk ctx S store)
    (hlaid : S.laid base = some (l, cellTy))
    (hnone : store.mem.blocks[base]? = none)
    (hoff : off < max l.size 1) :
    memBase ≤ base + off ∧
    store.mem.bytes.contains (base + off) = false ∧
    store.mem.blocks.contains (base + off) = false := by
  have ⟨_, hgeBase, _, _⟩ := hstore.laidMeta base l cellTy hlaid
  refine ⟨by omega, ?_, ?_⟩
  · cases hc : store.mem.bytes.contains (base + off) with
    | false => rfl
    | true =>
      obtain ⟨a2, sz2, hblk2, hlo, hhi⟩ := hstore.memWf.bytesInBlocks (base + off) hc
      have hne : base ≠ a2 := by intro heq; subst heq; rw [hnone] at hblk2; cases hblk2
      have hdisj := hstore.laidDisjointBlocks base l cellTy a2 sz2 hlaid hblk2 hne
      rcases hdisj with h1 | h2 <;> omega
  · cases hc : store.mem.blocks.contains (base + off) with
    | false => rfl
    | true =>
      have hm : base + off ∈ store.mem.blocks := Std.HashMap.mem_iff_contains.mpr hc
      have hblk2 : store.mem.blocks[base + off]? = some (store.mem.blocks[base + off]) :=
        Std.HashMap.getElem?_eq_some_getElem hm
      have hne : base ≠ base + off := by
        intro heq
        have h0 : off = 0 := by omega
        subst h0; simp [hnone] at hblk2
      have hdisj := hstore.laidDisjointBlocks base l cellTy (base + off) _ hlaid hblk2 hne
      rcases hdisj with h1 | h2 <;> omega

theorem StoreOk.updateLaidMem {ctx : Ctx} {S : StoreTy} {store : Store Frame}
    {base off : Nat} {l : Laid} {cellTy t : FTy} {lay : Lay} {fpath : List Nat}
    {mem' : Memory}
    (hstore : StoreOk ctx S store)
    (hlaid : S.laid base = some (l, cellTy))
    (hfol : followLay ctx l.lay cellTy fpath = some (off, lay, t))
    (hblkEq : mem'.blocks = store.mem.blocks)
    (hnextEq : mem'.next = store.mem.next)
    (hcontEq : ∀ b, mem'.bytes.contains b = store.mem.bytes.contains b)
    (hpres : ∀ b, (b < base + off ∨ base + off + laySpan lay ≤ b) → mem'.bytes[b]? = store.mem.bytes[b]?)
    (hmvNew : MemValOk ctx mem' (base + off) lay t) :
    StoreOk ctx S { store with mem := mem' } := by
  have ⟨hcl, _, _, _⟩ := hstore.laidMeta base l cellTy hlaid
  simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl
  have ⟨_, hsubSpan⟩ := followLay_checkLay hcl.1 hfol
  have hwf' : MemWellFormed mem' :=
    ⟨by rw [hnextEq]; exact hstore.memWf.nextGeBase,
     fun a sz h => by rw [hblkEq] at h; rw [hnextEq]; exact hstore.memWf.blockBounds a sz h,
     fun a1 s1 a2 s2 h1 h2 hne => by
       rw [hblkEq] at h1 h2; exact hstore.memWf.blocksDisjoint a1 s1 a2 s2 h1 h2 hne,
     fun a sz h => by
       rw [hblkEq] at h; exact bytesLive_of_contains_eq (hstore.memWf.blockBytesLive a sz h) hcontEq,
     fun b hb => by
       rw [hcontEq] at hb
       obtain ⟨a, sz, hblk, hlo, hhi⟩ := hstore.memWf.bytesInBlocks b hb
       exact ⟨a, sz, by rwa [hblkEq], hlo, hhi⟩⟩
  refine
    { contsFresh := hstore.contsFresh
      contsOk := hstore.contsOk
      labelsFresh := hstore.labelsFresh
      cellsFresh := hstore.cellsFresh
      cellsBound := hstore.cellsBound
      heldEmpty := hstore.heldEmpty
      memAboveBase := hwf'.aboveBase
      memWf := hwf'
      laidFresh := by rw [hnextEq]; exact hstore.laidFresh
      laidMeta := fun a0 l0 t0 h0 => by
        have ⟨hc0, hg0, hl0, hs0⟩ := hstore.laidMeta a0 l0 t0 h0
        exact ⟨hc0, hg0, by rw [hnextEq]; exact hl0, fun sz hsz => hs0 sz (by rwa [← hblkEq])⟩
      laidDisjoint := hstore.laidDisjoint
      laidDisjointBlocks := fun a1 l1 t1 a2 sz2 h1 h2 hne =>
        hstore.laidDisjointBlocks a1 l1 t1 a2 sz2 h1 (by rwa [← hblkEq]) hne
      laidOk := fun a0 l0 t0 h0 hblk0 => by
        rw [hblkEq] at hblk0
        by_cases heq : a0 = base
        · subst heq
          rw [hlaid] at h0; cases h0
          exact followLay_write_preserves hcl.1 (hstore.laidOk a0 l cellTy hlaid hblk0) hfol hpres hmvNew
        · have ⟨hcl0, _, _, _⟩ := hstore.laidMeta a0 l0 t0 h0
          simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl0
          have hdisj := hstore.laidDisjoint a0 l0 t0 base l cellTy h0 hlaid heq
          apply (hstore.laidOk a0 l0 t0 h0 hblk0).frame
          intro i hi
          apply hpres (a0 + i)
          rcases hdisj with h1 | h2 <;> omega
      cellsOk := hstore.cellsOk }

/-- Helper: `Store.memOp` on safe memory ops (`load`, `store`, `swap`, `tag`, `focus`,
    and laid-out `loadL`, `storeL`, `swapL`, `tagL`, `focusL`)
    either accesses a freed cell or succeeds cleanly, preserving `StoreOk` and `HasVal`. -/
theorem safeMemOp_ok {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok)
    {store : Store Frame} {op : MemOp} {vs : List Value} {env : Env} {Γ : TEnv}
    {args : List Atom} {t : FTy}
    (hstore : StoreOk ctx S store)
    (henv : HasVals ctx S env Γ)
    (hmem : HasSafeMem ctx Γ op args t)
    (heval : evalAtoms env args = some vs) :
    (∃ a b p rest, vs = .ref a b p :: rest ∧
      (store.cells[a]? = some none ∨
        (memBase ≤ a ∧ store.memOp op (.ref a b p :: rest) = none))) ∨
    ∃ r store', store.memOp op vs = some (r, store') ∧
      HasVal ctx S r t ∧ StoreOk ctx S store' ∧
      store'.conts = store.conts ∧ store'.labels = store.labels ∧
      store'.cells.size = store.cells.size := by
  have hcellLt : ∀ {a : Nat} {ct : FTy}, S.cells a = some ct → a < store.cells.size := fun {a} {ct} hc =>
    match Nat.lt_or_ge a store.cells.size with
    | .inl hlt => hlt
    | .inr hge => by
      have := hstore.cellsFresh a hge
      rw [this] at hc; cases hc
  cases hmem with
  | load ha =>
    obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv ha
    simp only [evalAtoms, hv, Option.some.injEq] at heval; subst heval
    cases hvt with
    | ref hcell hpart hnone =>
      rename_i a b p _
      have halt : a < store.cells.size := hcellLt hcell
      cases hget : store.cells[a]? with
      | none => exact absurd (Array.getElem?_eq_none_iff.mp hget) (Nat.not_le.mpr halt)
      | some ov =>
        cases ov with
        | none => exact Or.inl ⟨a, b, p, [], rfl, Or.inl hget⟩
        | some cv =>
          obtain ⟨ct', hct', hcv⟩ := hstore.cellsOk a cv hget
          rw [hcell] at hct'; cases hct'
          obtain ⟨w, hw, hwt⟩ := part_total hctx hcv hpart hnone
          right
          refine ⟨w, store, ?_, hwt, hstore, rfl, rfl, rfl⟩
          cases store with | mk conts labels cells mem held =>
          unfold Store.memOp; dsimp only
          simp only [decide_eq_true halt, ↓reduceIte, MemOp.eval, hget, hw, Option.map_some]
  | store ha hvArg =>
    obtain ⟨v1, hv1, hv1t⟩ := atom_eval_ok henv ha
    obtain ⟨v2, hv2, hv2t⟩ := atom_eval_ok henv hvArg
    simp only [evalAtoms, hv1, hv2, Option.some.injEq] at heval; subst heval
    cases hv1t with
    | ref hcell hpart hnone =>
      rename_i a b p _
      have halt : a < store.cells.size := hcellLt hcell
      cases hget : store.cells[a]? with
      | none => exact absurd (Array.getElem?_eq_none_iff.mp hget) (Nat.not_le.mpr halt)
      | some ov =>
        cases ov with
        | none => exact Or.inl ⟨a, b, p, [v2], rfl, Or.inl hget⟩
        | some cv =>
          obtain ⟨ct', hct', hcv⟩ := hstore.cellsOk a cv hget
          rw [hcell] at hct'; cases hct'
          obtain ⟨cv', hput, hcv'⟩ := putPart_total hctx hcv hpart hnone hv2t
          right
          cases store with | mk conts labels cells mem held =>
          refine ⟨.unit, ⟨conts, labels, cells.setIfInBounds a (some cv'), mem, held⟩, ?_, .unit, ?_, rfl, rfl, by simp⟩
          · unfold Store.memOp; dsimp only
            simp only [decide_eq_true halt, ↓reduceIte, MemOp.eval, hget, hput, Option.map_some]
          · exact
              { contsFresh := hstore.contsFresh
                contsOk := hstore.contsOk
                labelsFresh := hstore.labelsFresh
                cellsFresh := fun k hk => hstore.cellsFresh k (by simpa using hk)
                cellsBound := by simpa using hstore.cellsBound
                heldEmpty := hstore.heldEmpty
                memAboveBase := hstore.memAboveBase
                memWf := hstore.memWf
                laidFresh := hstore.laidFresh
                laidMeta := hstore.laidMeta
                laidDisjoint := hstore.laidDisjoint
                laidDisjointBlocks := hstore.laidDisjointBlocks
                laidOk := hstore.laidOk
                cellsOk := fun k w hk => by
                  by_cases hka : k = a
                  · subst hka
                    simp [halt] at hk
                    subst hk
                    exact ⟨_, hcell, hcv'⟩
                  · have hak : a ≠ k := Ne.symm hka
                    exact hstore.cellsOk k w (by simpa [hak] using hk) }
  | swap ha hvArg =>
    obtain ⟨v1, hv1, hv1t⟩ := atom_eval_ok henv ha
    obtain ⟨v2, hv2, hv2t⟩ := atom_eval_ok henv hvArg
    simp only [evalAtoms, hv1, hv2, Option.some.injEq] at heval; subst heval
    cases hv1t with
    | ref hcell hpart hnone =>
      rename_i a b p _
      have halt : a < store.cells.size := hcellLt hcell
      cases hget : store.cells[a]? with
      | none => exact absurd (Array.getElem?_eq_none_iff.mp hget) (Nat.not_le.mpr halt)
      | some ov =>
        cases ov with
        | none => exact Or.inl ⟨a, b, p, [v2], rfl, Or.inl hget⟩
        | some cv =>
          obtain ⟨ct', hct', hcv⟩ := hstore.cellsOk a cv hget
          rw [hcell] at hct'; cases hct'
          obtain ⟨old, hvp, hold⟩ := part_total hctx hcv hpart hnone
          obtain ⟨cv', hput, hcv'⟩ := putPart_total hctx hcv hpart hnone hv2t
          right
          cases store with | mk conts labels cells mem held =>
          refine ⟨old, ⟨conts, labels, cells.setIfInBounds a (some cv'), mem, held⟩, ?_, hold, ?_, rfl, rfl, by simp⟩
          · unfold Store.memOp; dsimp only
            simp only [decide_eq_true halt, ↓reduceIte, MemOp.eval, hget, hvp, hput]
          · exact
              { contsFresh := hstore.contsFresh
                contsOk := hstore.contsOk
                labelsFresh := hstore.labelsFresh
                cellsFresh := fun k hk => hstore.cellsFresh k (by simpa using hk)
                cellsBound := by simpa using hstore.cellsBound
                heldEmpty := hstore.heldEmpty
                memAboveBase := hstore.memAboveBase
                memWf := hstore.memWf
                laidFresh := hstore.laidFresh
                laidMeta := hstore.laidMeta
                laidDisjoint := hstore.laidDisjoint
                laidDisjointBlocks := hstore.laidDisjointBlocks
                laidOk := hstore.laidOk
                cellsOk := fun k w hk => by
                  by_cases hka : k = a
                  · subst hka
                    simp [halt] at hk
                    subst hk
                    exact ⟨_, hcell, hcv'⟩
                  · have hak : a ≠ k := Ne.symm hka
                    exact hstore.cellsOk k w (by simpa [hak] using hk) }
  | tag ha =>
    obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv ha
    simp only [evalAtoms, hv, Option.some.injEq] at heval; subst heval
    cases hvt with
    | ref hcell hpart hnone =>
      rename_i a b p _
      have halt : a < store.cells.size := hcellLt hcell
      cases hget : store.cells[a]? with
      | none => exact absurd (Array.getElem?_eq_none_iff.mp hget) (Nat.not_le.mpr halt)
      | some ov =>
        cases ov with
        | none => exact Or.inl ⟨a, b, p, [], rfl, Or.inl hget⟩
        | some cv =>
          obtain ⟨ct', hct', hcv⟩ := hstore.cellsOk a cv hget
          rw [hcell] at hct'; cases hct'
          obtain ⟨w, hw, _⟩ := part_total hctx hcv hpart hnone
          right
          refine ⟨.int (tagAt w []), store, ?_, .int _, hstore, rfl, rfl, rfl⟩
          cases store with | mk conts labels cells mem held =>
          unfold Store.memOp; dsimp only
          simp only [decide_eq_true halt, ↓reduceIte, MemOp.eval, hget, hw, Option.map_some]
  | focusSingle ha hd hctors hfield =>
    rename_i _ _ _ id _ _ i ft
    obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv ha
    simp only [evalAtoms, hv] at heval
    simp only [Atom.eval, Option.some.injEq] at heval; subst heval
    cases hvt with
    | ref hcell hpart hnone =>
      rename_i a b p _
      right
      have hstep : partTy ctx (.data id) [⟨none, i⟩] = some ft := by
        simp [partTy, hd, hctors, hfield]
      have hnone' : ∀ s ∈ p ++ [⟨none, i⟩], s.tag = none := by
        intro s hs
        rw [List.mem_append, List.mem_singleton] at hs
        rcases hs with h1 | rfl
        · exact hnone s h1
        · rfl
      refine ⟨.ref a b (p ++ [⟨none, i⟩]), store, ?_, .ref hcell (partTy_append hpart hstep) hnone', hstore, rfl, rfl, rfl⟩
      cases store with | mk conts labels cells mem held =>
      unfold Store.memOp; dsimp only
      simp only [↓reduceIte, MemOp.eval, Int.natCast_nonneg, Int.toNat_natCast]
  | loadL ha =>
    rename_i _ _ _ lay
    obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv ha
    simp only [evalAtoms, hv, Option.some.injEq] at heval; subst heval
    cases hvt with
    | refL hlaid hcl hfol =>
      rename_i base off b l cellTy fpath
      have hcl' := hcl
      simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl'
      have ⟨hlayChk, hspanLe⟩ := followLay_checkLay hcl'.1 hfol
      have ⟨_, _, _, hszEq⟩ := hstore.laidMeta base l cellTy hlaid
      cases hblk : store.mem.blocks[base]? with
      | none =>
        cases hhb : layHasBytes lay with
        | false =>
          have hmv : MemValOk ctx store.mem (base + off) lay t :=
            memValOk_of_layHasBytes_false hlayChk hhb
          obtain ⟨w, hw, hwt⟩ := lay_read_ok (S := S) hctx store.held hlayChk hmv
          right
          refine ⟨w, store, ?_, hwt, hstore, rfl, rfl, rfl⟩
          cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hw]
        | true =>
          have hpos := layHasBytes_span_pos lay hhb
          have hgeBase : memBase ≤ base + off := (hstore.laid_dead_bytes_blocks hlaid hblk (by omega)).1
          have hdead : ∀ k, base + off ≤ k → k < base + off + laySpan lay →
              store.mem.bytes.contains k = false := fun k hlo hhi => by
            have hk := (hstore.laid_dead_bytes_blocks (off := k - base) hlaid hblk (by omega)).2.1
            have heq : base + (k - base) = k := by omega
            rwa [heq] at hk
          have hrNone := lay_read_none_of_bytesDead lay store.held hlayChk hhb hdead
          exact Or.inl ⟨base + off, b, [], [], rfl, Or.inr ⟨hgeBase, by
            cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hrNone]⟩⟩
      | some sz =>
        have hsz : sz = l.size := hszEq sz hblk
        subst hsz
        have hmv := followLay_memValOk (hstore.laidOk base l cellTy hlaid hblk) hfol
        obtain ⟨w, hw, hwt⟩ := lay_read_ok (S := S) hctx store.held hlayChk hmv
        right
        refine ⟨w, store, ?_, hwt, hstore, rfl, rfl, rfl⟩
        cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hw]
  | storeL ha hvArg =>
    rename_i _ _ _ lay tInner
    obtain ⟨v1, hv1, hv1t⟩ := atom_eval_ok henv ha
    obtain ⟨v2, hv2, hv2t⟩ := atom_eval_ok henv hvArg
    simp only [evalAtoms, hv1, hv2, Option.some.injEq] at heval; subst heval
    cases hv1t with
    | refL hlaid hcl hfol =>
      rename_i base off b l cellTy fpath
      have hcl' := hcl
      simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl'
      have ⟨hlayChk, hspanLe⟩ := followLay_checkLay hcl'.1 hfol
      have ⟨_, _, _, hszEq⟩ := hstore.laidMeta base l cellTy hlaid
      cases hblk : store.mem.blocks[base]? with
      | none =>
        cases hhb : layHasBytes lay with
        | false =>
          have hw := lay_write_of_layHasBytes_false hctx lay (mem := store.mem) store.held (addr := base + off) hlayChk hv2t hhb
          right
          refine ⟨.unit, store, ?_, .unit, hstore, rfl, rfl, rfl⟩
          cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hw]
        | true =>
          have hpos := layHasBytes_span_pos lay hhb
          have hgeBase : memBase ≤ base + off := (hstore.laid_dead_bytes_blocks hlaid hblk (by omega)).1
          have hdead : ∀ k, base + off ≤ k → k < base + off + laySpan lay →
              store.mem.bytes.contains k = false := fun k hlo hhi => by
            have hk := (hstore.laid_dead_bytes_blocks (off := k - base) hlaid hblk (by omega)).2.1
            have heq : base + (k - base) = k := by omega
            rwa [heq] at hk
          have hwNone := lay_write_none_of_bytesDead hctx lay store.held hlayChk hv2t hhb hdead
          exact Or.inl ⟨base + off, b, [], [v2], rfl, Or.inr ⟨hgeBase, by
            cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hwNone]⟩⟩
      | some sz =>
        have hsz : sz = l.size := hszEq sz hblk
        subst hsz
        have hlive : bytesLive store.mem (base + off) (laySpan lay) :=
          bytesLive_sub (hstore.memWf.blockBytesLive base l.size hblk) (by omega) (by omega)
        obtain ⟨mem', hw, hblkEq, hnextEq, _, hcontEq, hpres, hmvNew⟩ :=
          lay_write_ok hctx lay store.held hlayChk hlive hv2t
        right
        refine ⟨.unit, { store with mem := mem' }, ?_, .unit,
          hstore.updateLaidMem hlaid hfol hblkEq hnextEq hcontEq hpres hmvNew, rfl, rfl, rfl⟩
        cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hw]
  | swapL ha hvArg =>
    rename_i _ _ _ lay
    obtain ⟨v1, hv1, hv1t⟩ := atom_eval_ok henv ha
    obtain ⟨v2, hv2, hv2t⟩ := atom_eval_ok henv hvArg
    simp only [evalAtoms, hv1, hv2, Option.some.injEq] at heval; subst heval
    cases hv1t with
    | refL hlaid hcl hfol =>
      rename_i base off b l cellTy fpath
      have hcl' := hcl
      simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl'
      have ⟨hlayChk, hspanLe⟩ := followLay_checkLay hcl'.1 hfol
      have ⟨_, _, _, hszEq⟩ := hstore.laidMeta base l cellTy hlaid
      cases hblk : store.mem.blocks[base]? with
      | none =>
        cases hhb : layHasBytes lay with
        | false =>
          have hmv := memValOk_of_layHasBytes_false (mem := store.mem) (addr := base + off) hlayChk hhb
          obtain ⟨old, hread, hold⟩ := lay_read_ok (S := S) hctx store.held hlayChk hmv
          have hw := lay_write_of_layHasBytes_false hctx lay (mem := store.mem) store.held (addr := base + off) hlayChk hv2t hhb
          right
          refine ⟨old, store, ?_, hold, hstore, rfl, rfl, rfl⟩
          cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hread, hw]
        | true =>
          have hpos := layHasBytes_span_pos lay hhb
          have hgeBase : memBase ≤ base + off := (hstore.laid_dead_bytes_blocks hlaid hblk (by omega)).1
          have hdead : ∀ k, base + off ≤ k → k < base + off + laySpan lay →
              store.mem.bytes.contains k = false := fun k hlo hhi => by
            have hk := (hstore.laid_dead_bytes_blocks (off := k - base) hlaid hblk (by omega)).2.1
            have heq : base + (k - base) = k := by omega
            rwa [heq] at hk
          have hrNone := lay_read_none_of_bytesDead lay store.held hlayChk hhb hdead
          exact Or.inl ⟨base + off, b, [], [v2], rfl, Or.inr ⟨hgeBase, by
            cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hrNone]⟩⟩
      | some sz =>
        have hsz : sz = l.size := hszEq sz hblk
        subst hsz
        have hmv := followLay_memValOk (hstore.laidOk base l cellTy hlaid hblk) hfol
        obtain ⟨old, hread, hold⟩ := lay_read_ok (S := S) hctx store.held hlayChk hmv
        have hlive : bytesLive store.mem (base + off) (laySpan lay) :=
          bytesLive_sub (hstore.memWf.blockBytesLive base l.size hblk) (by omega) (by omega)
        obtain ⟨mem', hw, hblkEq, hnextEq, _, hcontEq, hpres, hmvNew⟩ :=
          lay_write_ok hctx lay store.held hlayChk hlive hv2t
        right
        refine ⟨old, { store with mem := mem' }, ?_, hold,
          hstore.updateLaidMem hlaid hfol hblkEq hnextEq hcontEq hpres hmvNew, rfl, rfl, rfl⟩
        cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hread, hw]
  | tagL ha hpath =>
    rename_i _ pathAtoms _ _ lay _
    obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv ha
    obtain ⟨pvs, hpvs, _⟩ := atoms_eval_ok henv hpath
    simp only [evalAtoms, hv, hpvs, Option.some.injEq] at heval; subst heval
    cases hvt with
    | refL hlaid hcl hfol =>
      rename_i base off b l cellTy fpath
      have hcl' := hcl
      simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl'
      have ⟨hlayChk, _⟩ := followLay_checkLay hcl'.1 hfol
      have hnh : layNoHeld lay = true := checkLay_noHeld hlayChk
      right
      cases hp : Lay.path store.mem (base + off) lay pvs with
      | none =>
        refine ⟨.int (-1), store, ?_, .int _, hstore, rfl, rfl, rfl⟩
        cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hp]
      | some res =>
        rcases res with ⟨a', l', rest⟩
        have hnotHeld : l'.isHeld = false := layNoHeld_not_isHeld (lay_path_noHeld hnh hp)
        refine ⟨.int ((l'.tagAt store.mem a').map Int.ofNat |>.getD (-1)), store, ?_, .int _, hstore, rfl, rfl, rfl⟩
        cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hp, hnotHeld]
  | focusLSingle ha hd hctors htag hfsi hfi =>
    rename_i _ _ _ tag id fs d c i at_ fl ft
    obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv ha
    simp only [evalAtoms, hv] at heval
    simp only [Atom.eval, Option.some.injEq] at heval; subst heval
    cases hvt with
    | refL hlaid hcl hfol =>
      rename_i base off b l cellTy fpath
      right
      have hstep : followLay ctx (.fields tag fs) (.data id) [i] = some (at_, fl, ft) := by
        simp [followLay, hd, hctors, htag, hfsi, hfi]
      have hfol' := followLay_append hfol hstep
      refine ⟨.ref (base + (off + at_)) b [], store, ?_, .refL hlaid hcl hfol', hstore, rfl, rfl, rfl⟩
      cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hfsi, Nat.add_assoc]

theorem HasSafeMem.eval_args {ctx : Ctx} {S : StoreTy} {env : Env} {Γ : TEnv}
    {op : MemOp} {args : List Atom} {t : FTy}
    (henv : HasVals ctx S env Γ) (hmem : HasSafeMem ctx Γ op args t) :
    ∃ vs, evalAtoms env args = some vs := by
  cases hmem with
  | load ha | loadL ha =>
    obtain ⟨v, hv, _⟩ := atom_eval_ok henv ha
    exact ⟨[v], by simp [evalAtoms, hv]⟩
  | store ha hvArg | swap ha hvArg | storeL ha hvArg | swapL ha hvArg =>
    obtain ⟨v1, hv1, _⟩ := atom_eval_ok henv ha
    obtain ⟨v2, hv2, _⟩ := atom_eval_ok henv hvArg
    exact ⟨[v1, v2], by simp [evalAtoms, hv1, hv2]⟩
  | tag ha =>
    obtain ⟨v, hv, _⟩ := atom_eval_ok henv ha
    exact ⟨[v], by simp [evalAtoms, hv]⟩
  | tagL ha hpath =>
    obtain ⟨v, hv, _⟩ := atom_eval_ok henv ha
    obtain ⟨pvs, hpvs, _⟩ := atoms_eval_ok henv hpath
    exact ⟨v :: pvs, by simp [evalAtoms, hv, hpvs]⟩
  | focusSingle ha _ _ _ | focusLSingle ha _ _ _ _ _ =>
    obtain ⟨v, hv, _⟩ := atom_eval_ok henv ha
    exact ⟨_, by simp only [evalAtoms, hv]; simp [Atom.eval]; rfl⟩

theorem MemOp.eval_cells_size {cells cells1 : Cells} {op : MemOp} {vs : List Value} {r0 : Value}
    (he : op.eval cells vs = some (r0, cells1)) :
    cells1.size = cells.size := by
  cases op with
  | load =>
    match vs with
    | [.ref a _ p] =>
      simp only [MemOp.eval] at he
      cases h1 : cells[a]? with
      | none => simp [h1] at he
      | some ov =>
        cases ov with
        | none => simp [h1] at he
        | some cv =>
          cases h2 : cv.part p with
          | none => simp [h1, h2] at he
          | some _ => simp [h1, h2] at he; rw [← he.2]
    | [] | _ :: _ :: _ | [.int _] | [.data _ _] | [.clo _ _] | [.cont _] | [.label _] =>
      simp [MemOp.eval] at he
  | store =>
    match vs with
    | [.ref a _ p, w] =>
      simp only [MemOp.eval] at he
      cases h1 : cells[a]? with
      | none => simp [h1] at he
      | some ov =>
        cases ov with
        | none => simp [h1] at he
        | some cv =>
          cases h2 : cv.putPart p w with
          | none => simp [h1, h2] at he
          | some _ => simp [h1, h2] at he; rw [← he.2]; simp
    | [] | [_] | _ :: _ :: _ :: _
    | [.int _, _] | [.data _ _, _] | [.clo _ _, _] | [.cont _, _] | [.label _, _] =>
      simp [MemOp.eval] at he
  | swap =>
    match vs with
    | [.ref a _ p, w] =>
      simp only [MemOp.eval] at he
      cases h1 : cells[a]? with
      | none => simp [h1] at he
      | some ov =>
        cases ov with
        | none => simp [h1] at he
        | some cv =>
          cases h2 : cv.part p with
          | none => simp [h1, h2] at he
          | some _ =>
            cases h3 : cv.putPart p w with
            | none => simp [h1, h2, h3] at he
            | some _ => simp [h1, h2, h3] at he; rw [← he.2]; simp
    | [] | [_] | _ :: _ :: _ :: _
    | [.int _, _] | [.data _ _, _] | [.clo _ _, _] | [.cont _, _] | [.label _, _] =>
      simp [MemOp.eval] at he
  | tag =>
    match vs with
    | .ref a _ p :: path =>
      simp only [MemOp.eval] at he
      cases h1 : cells[a]? with
      | none => simp [h1] at he
      | some ov =>
        cases ov with
        | none => simp [h1] at he
        | some cv =>
          cases h2 : cv.part p with
          | none => simp [h1, h2] at he
          | some _ => simp [h1, h2] at he; rw [← he.2]
    | [] | .int _ :: _ | .data _ _ :: _ | .clo _ _ :: _ | .cont _ :: _ | .label _ :: _ =>
      simp [MemOp.eval] at he
  | focus =>
    match vs with
    | [.ref a b p, .int i] =>
      simp only [MemOp.eval] at he
      split at he
      · cases he; rfl
      · cases he
    | [.ref a b p, .int i, .int built] =>
      cases built with
      | ofNat n =>
        simp [MemOp.eval] at he
        exact he.2.2.symm ▸ rfl
      | negSucc n =>
        cases n with
        | zero =>
          simp [MemOp.eval] at he
          exact he.2.2.symm ▸ rfl
        | succ m =>
          simp [MemOp.eval] at he
    | [] | [_] | _ :: _ :: _ :: _ :: _
    | [.int _, _] | [.data _ _, _] | [.clo _ _, _] | [.cont _, _] | [.label _, _]
    | [.ref _ _ _, .data _ _] | [.ref _ _ _, .clo _ _] | [.ref _ _ _, .cont _] | [.ref _ _ _, .label _] | [.ref _ _ _, .ref _ _ _]
    | [.int _, _, _] | [.data _ _, _, _] | [.clo _ _, _, _] | [.cont _, _, _] | [.label _, _, _]
    | [.ref _ _ _, .data _ _, _] | [.ref _ _ _, .clo _ _, _] | [.ref _ _ _, .cont _, _] | [.ref _ _ _, .label _, _] | [.ref _ _ _, .ref _ _ _, _]
    | [.ref _ _ _, .int _, .data _ _] | [.ref _ _ _, .int _, .clo _ _] | [.ref _ _ _, .int _, .cont _] | [.ref _ _ _, .int _, .label _] | [.ref _ _ _, .int _, .ref _ _ _] =>
      simp [MemOp.eval] at he
  | staticAt | alloc | free | realloc | offset | readBits | writeBits
  | copy | allocUnset | reallocUnset | differ | sizeOf | alignOf | deref | addressOf
  | loadL _ | storeL _ | swapL _ | tagL _ | focusL _ | atomic _ | atomicL _ _ =>
    simp [MemOp.eval] at he

theorem Store.memOp_cells_size {φ : Type} {store store' : Store φ}
    {op : MemOp} {vs : List Value} {r : Value}
    (h : store.memOp op vs = some (r, store')) :
    store'.cells.size = store.cells.size := by
  cases store with | mk conts labels cells mem held =>
  unfold Store.memOp at h
  dsimp only at h
  split at h
  · next r1 c1 heq =>
    cases h
    have hif : ∀ (b : Bool) {x : Option (Value × Cells)},
        (if b = true then x else none) = some (r, c1) → x = some (r, c1) := by
      intro b _ hb; cases b <;> simp at hb; exact hb
    exact MemOp.eval_cells_size (hif _ heq)
  · split at h
    all_goals
      try (
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨⟨_, _⟩, _, heq⟩
        cases heq; rfl)
    · split at h
      · cases h; rfl
      · cases h; rfl
      · split at h
        · cases h; rfl
        · cases h
      · simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨⟨_, _, _⟩, _, heq⟩
        cases heq; rfl

theorem HasVal.fn_nil_is_clo {ctx : Ctx} {S : StoreTy} {v : Value} {r : FTy} {e : Row} {u : UseClass} {ts : Bool}
    (h : HasVal ctx S v (.fn [] r e u ts)) :
    ∃ fn caps sig, v = .clo fn caps ∧ ctx.fn? fn = some sig ∧ HasVals ctx S caps sig.caps ∧
      sig.params = [] ∧ sig.ret = r ∧ sig.eff = e := by
  have hgen : ∀ {ty : FTy}, HasVal ctx S v ty → ty = .fn [] r e u ts →
      ∃ fn caps sig, v = .clo fn caps ∧ ctx.fn? fn = some sig ∧ HasVals ctx S caps sig.caps ∧
        sig.params = [] ∧ sig.ret = r ∧ sig.eff = e := by
    intro ty hv heq
    cases hv with
    | clo hfn hcaps =>
      simp only [FTy.fn.injEq] at heq
      rcases heq with ⟨h1, h2, h3, _, _⟩
      exact ⟨_, _, _, rfl, hfn, hcaps, h1, h2, h3⟩
    | cont _ => cases heq
    | int _ | unit | data _ _ | label _ | ref _ _ _ | refL _ _ _ => cases heq
  exact hgen h rfl

theorem HasVal.fn_singleton_cases {ctx : Ctx} {S : StoreTy} {v : Value} {a r : FTy} {e : Row} {u : UseClass} {ts : Bool}
    (h : HasVal ctx S v (.fn [a] r e u ts)) :
    (∃ fn caps, v = .clo fn caps) ∨ (∃ id, v = .cont id) := by
  have hgen : ∀ {ty : FTy}, HasVal ctx S v ty → ty = .fn [a] r e u ts →
      (∃ fn caps, v = .clo fn caps) ∨ (∃ id, v = .cont id) := by
    intro ty hv heq
    cases hv with
    | clo _ _ => exact Or.inl ⟨_, _, rfl⟩
    | cont _ => exact Or.inr ⟨_, rfl⟩
    | int _ | unit | data _ _ | label _ | ref _ _ _ | refL _ _ _ => cases heq
  exact hgen h rfl

/-- Cell count grows by at most 1 per step of `Core.step`. -/
theorem deliver_cells_le {p : Core.Program} :
    ∀ {v : Value} {stack : List Frame} {store : Store Frame} {s' : Core.State},
      deliver p v stack store = .next s' →
      s'.store.cells.size ≤ store.cells.size := by
  intro v stack
  have hleave : ∀ {target : Target} {after : After} {st : List Frame} {store : Store Frame} {s' : Core.State},
      leave p target after st store = .next s' →
      (∀ {v0 : Value} {st0 : List Frame} {str0 : Store Frame} {s0' : Core.State},
        st0.length < st.length → deliver p v0 st0 str0 = .next s0' → s0'.store.cells.size ≤ str0.cells.size) →
      s'.store.cells.size ≤ store.cells.size := by
    intro target after st
    induction st with
    | nil => intro _ _ h _; simp [leave] at h
    | cons fr rest ih =>
      intro store s' h hdel
      simp only [leave] at h
      split at h
      · cases after with
        | yield w => exact hdel (Nat.lt_succ_self _) h
        | invoke fn caps args =>
          simp only [callFn] at h
          cases hinv : invoke p fn caps args with
          | none => simp only [hinv] at h; cases h
          | some res => simp only [hinv] at h; cases h; exact Nat.le_refl _
      · cases fr with
        | guard fn caps =>
          simp only [callFn] at h
          cases hinv : invoke p fn caps [] with
          | none => simp only [hinv] at h; cases h
          | some res => simp only [hinv] at h; cases h; exact Nat.le_refl _
        | cell a =>
          have hrel : (store.release a).cells.size = store.cells.size := by
            cases store; simp only [Store.release]; split <;> (try split) <;> simp
          have hle := ih h (fun hlt hd => hdel (Nat.lt_trans hlt (Nat.lt_succ_self _)) hd)
          omega
        | call _ _ | handler _ _ | label _ | lend _ _ _ | yield _ | exit _ _ | loop _ _ _ _ =>
          exact ih h (fun hlt hd => hdel (Nat.lt_trans hlt (Nat.lt_succ_self _)) hd)
  suffices hstrong : ∀ n (st : List Frame), st.length ≤ n →
      ∀ {v : Value} {store : Store Frame} {s' : Core.State},
        deliver p v st store = .next s' → s'.store.cells.size ≤ store.cells.size by
    intro store s' h
    exact hstrong stack.length stack (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro st hlen _ _ _ h
    have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil; simp [deliver] at h
  | succ n ih =>
    intro st hlen v store s' h
    cases st with
    | nil => simp [deliver] at h
    | cons fr rest =>
      have hrestLen : rest.length ≤ n := by simp at hlen; omega
      cases fr with
      | call _ _ => simp [deliver] at h; cases h; exact Nat.le_refl _
      | handler _ hdl =>
        simp only [deliver, callFn] at h
        cases hinv : invoke p hdl.ret hdl.caps [v] with
        | none => rw [hinv] at h; cases h
        | some _ => rw [hinv] at h; cases h; exact Nat.le_refl _
      | label _ => exact ih rest hrestLen h
      | guard fn caps =>
        simp only [deliver, callFn] at h
        cases hinv : invoke p fn caps [] with
        | none => rw [hinv] at h; cases h
        | some _ => rw [hinv] at h; cases h; exact Nat.le_refl _
      | cell a =>
        have hrel : (store.release a).cells.size = store.cells.size := by
          cases store; simp only [Store.release]; split <;> (try split) <;> simp
        have hle := ih rest hrestLen h
        omega
      | lend _ _ _ => exact ih rest hrestLen h
      | yield _ => exact ih rest hrestLen h
      | exit target after =>
        exact hleave h (fun hlt hd => ih _ (by omega) hd)
      | loop _ _ _ _ => simp [deliver] at h; cases h; exact Nat.le_refl _

/-- Master Single-Step Soundness Theorem (Layer 1):
    Every well-typed state with room in the cell table (`cells.size + 1 < memBase`) either:
    - steps cleanly to a well-typed state under a monotone store extension `S'`,
    - halts with a typed value of `ctx.mainRet`, or
    - hits one of the explicitly classified `Fault`s. -/
theorem step_safe {ctx : Ctx} {p : Core.Program} {S : StoreTy} {s : Core.State}
    (hp : ProgramOk ctx p) (hmainEff : ctx.mainEff = [])
    (hs : StateOk ctx S s) (hroom : s.store.cells.size + 1 < memBase) :
    StepSafe ctx p S s := by
  cases s with | mk tm env stack store =>
  dsimp only at hs hroom
  cases hs with
  | mk henv htm hstack hstore hids =>
    rename_i Γ tmTy tmEff
    dsimp only at henv htm hstack hstore hids
    cases htm with
    | ret ha =>
      obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv ha
      exact SafeStep.toStepSafe (by simp [Core.step, hv]) (StoreTy.Extends.refl S)
        (deliver_leave_ok hp hvt hstack hstore hids)
    | let_ hrhs hbody =>
      cases hrhs with
      | atom ha =>
        obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv ha
        right; simp only [Core.step, Rhs.eval, hv]
        exact ⟨S, StoreTy.Extends.refl S, .mk (henv.append (.cons hvt .nil)) hbody hstack hstore hids⟩
      | place hpl =>
        obtain ⟨v, hv, hvt⟩ := place_eval_ok hp.ctxOk henv hpl
        right; simp only [Core.step, Rhs.eval, hv]
        exact ⟨S, StoreTy.Extends.refl S, .mk (henv.append (.cons hvt .nil)) hbody hstack hstore hids⟩
      | prim hsig hargs =>
        rename_i pOp _ _
        obtain ⟨vs, hvs, _⟩ := atoms_eval_ok henv hargs
        right; simp only [Core.step, Rhs.eval, hvs]
        cases hpe : pOp.eval vs with
        | none => exact .prim rfl hvs hpe
        | some v =>
          obtain ⟨rfl, n, rfl⟩ := prim_eval_int_val hsig hpe
          exact ⟨S, StoreTy.Extends.refl S, .mk (henv.append (.cons (.int n) .nil)) hbody hstack hstore hids⟩
      | unit =>
        right; simp only [Core.step, Rhs.eval, evalAtoms]
        exact ⟨S, StoreTy.Extends.refl S, .mk (henv.append (.cons .unit .nil)) hbody hstack hstore hids⟩
      | construct hctor hargs =>
        obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv hargs
        right; simp only [Core.step, Rhs.eval, hvs]
        exact ⟨S, StoreTy.Extends.refl S, .mk (henv.append (.cons (.data hctor hvst) .nil)) hbody hstack hstore hids⟩
      | closure hfn hcaps =>
        obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv hcaps
        right; simp only [Core.step, Rhs.eval, hvs]
        exact ⟨S, StoreTy.Extends.refl S, .mk (henv.append (.cons (.clo hfn hvst) .nil)) hbody hstack hstore hids⟩
    | call hf hargs hle hbody =>
      obtain ⟨fv, hfv, hfvt⟩ := atom_eval_ok henv hf
      obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv hargs
      have hst' := StackOk.call hle henv hbody hstack
      have happ := apply_fnVal_ok hp hfvt hvst hst' hstore (hids.pushNonId rfl)
      cases hfvt with
      | clo _ _ =>
        exact SafeStep.toStepSafe (by simp [Core.step, evalCall, hfv, hvs]) (StoreTy.Extends.refl S) happ
      | cont _ =>
        cases hvst with
        | cons _ hnil =>
          cases hnil
          rcases happ with hnone | hok
          · left; exact .contUsed _ rfl hfv hnone
          · exact SafeStep.toStepSafe (by simp [Core.step, evalCall, hfv, hvs]) (StoreTy.Extends.refl S) hok
    | callLabel hf ha hbody =>
      obtain ⟨fv, hfv, hfvt⟩ := atom_eval_ok henv hf
      obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv ha
      have hst' := StackOk.call (Row.le_refl _) henv hbody hstack
      have happ := apply_labelVal_ok hp hfvt hvt hst' hstore (hids.pushNonId rfl)
      cases hfvt with
      | label hlab =>
        rename_i lid
        rcases happ with hnone | hok
        · left
          refine .deadLabel lid rfl hfv ?_
          cases hfl : findLabel Frame.asLabel lid stack with
          | none => rfl
          | some _ => simp [findLabel, Frame.asLabel, hfl] at hnone
        · exact SafeStep.toStepSafe (by simp [Core.step, evalCall, evalAtoms, hfv, hv]) (StoreTy.Extends.refl S) hok
    | tail hf hargs hle =>
      obtain ⟨fv, hfv, hfvt⟩ := atom_eval_ok henv hf
      obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv hargs
      have happ := apply_fnVal_ok hp hfvt hvst (hstack.weakenEff hle) hstore hids
      cases hfvt with
      | clo _ _ =>
        exact SafeStep.toStepSafe (by simp [Core.step, evalCall, hfv, hvs]) (StoreTy.Extends.refl S) happ
      | cont _ =>
        cases hvst with
        | cons _ hnil =>
          cases hnil
          rcases happ with hnone | hok
          · left; exact .contUsed _ rfl hfv hnone
          · exact SafeStep.toStepSafe (by simp [Core.step, evalCall, hfv, hvs]) (StoreTy.Extends.refl S) hok
    | tailLabel hf ha =>
      obtain ⟨fv, hfv, hfvt⟩ := atom_eval_ok henv hf
      obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv ha
      have happ := apply_labelVal_ok hp hfvt hvt hstack hstore hids
      cases hfvt with
      | label _ =>
        rcases happ with hnone | hok
        · left; exact .deadLabel _ rfl hfv hnone
        · exact SafeStep.toStepSafe (by simp [Core.step, evalCall, evalAtoms, hfv, hv]) (StoreTy.Extends.refl S) hok
    | handle hcaps hthunk hret hrc hrp hro hre hrow hops hbody =>
      obtain ⟨cvs, hcvs, hcvst⟩ := atoms_eval_ok henv hcaps
      obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv hthunk
      have hHok : HandlerOk ctx S ⟨_, _, cvs⟩ _ _ _ := .mk hcvst hret hrc hrp hro hre hops
      have hst' := StackOk.handler (id := store.labels) hHok hrow (.call (Row.le_refl _) henv hbody hstack)
      have happ := apply_fnVal_ok hp htvt .nil hst' hstore.bumpLabel ((hids.pushNonId rfl).pushFresh rfl)
      obtain ⟨fn, caps, _, rfl, _, _, _, _, _⟩ := htvt.fn_nil_is_clo
      exact SafeStep.toStepSafe (by simp [Core.step, evalCall, evalAtoms, hcvs, htv]) (StoreTy.Extends.refl S) happ
    | handleTail hcaps hthunk hret hrc hrp hro hre hrow hops =>
      obtain ⟨cvs, hcvs, hcvst⟩ := atoms_eval_ok henv hcaps
      obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv hthunk
      have hHok : HandlerOk ctx S ⟨_, _, cvs⟩ _ _ _ := .mk hcvst hret hrc hrp hro hre hops
      have hst' := StackOk.handler (id := store.labels) hHok hrow hstack
      have happ := apply_fnVal_ok hp htvt .nil hst' hstore.bumpLabel (hids.pushFresh rfl)
      obtain ⟨fn, caps, _, rfl, _, _, _, _, _⟩ := htvt.fn_nil_is_clo
      exact SafeStep.toStepSafe (by simp [Core.step, evalCall, evalAtoms, hcvs, htv]) (StoreTy.Extends.refl S) happ
    | raise hopSig hterm hopIn hargs =>
      rename_i op _ _
      obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv hargs
      have hndStack : (stackIds stack).Nodup := (List.nodup_append.mp hids.nodup).1
      have hnotOut : op ∉ ctx.mainEff := by rw [hmainEff]; simp
      obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsplit, _, htar, hno, hh, _, harm, _, hbelow⟩ :=
        findHandler_spec hstack hndStack hopIn hnotOut
      cases hh with
      | mk hcaps _ _ _ _ _ hopsOk =>
        obtain ⟨opSig', armSig, hopSig', harmFn, harmCaps, harmRet, harmEff, harmParams⟩ :=
          hopsOk _ d.arm harm
        rw [hopSig] at hopSig'; cases hopSig'
        rw [hterm] at harmParams
        have hargs' : HasVals ctx S vs armSig.params := by rw [harmParams]; exact hvst
        have hcaps' : HasVals ctx S d.handler.caps armSig.caps := by rw [harmCaps]; exact hcaps
        have hafter : AfterOk ctx S (.invoke d.arm d.handler.caps vs) hOut midEff := by
          rw [← harmRet]; exact .invoke harmFn hcaps' hargs' harmEff
        rw [hsplit] at hstack hids
        have hlv := leave_ok hp hstack hno htar hafter hbelow hstore hids
        exact SafeStep.toStepSafe (by simp only [Core.step, hvs, hfind]; rw [hsplit]) (StoreTy.Extends.refl S) hlv
    | perform hopSig hres hopIn hargs hbody =>
      rename_i op _ body' _ resTy resUse
      obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv hargs
      have hndStack : (stackIds stack).Nodup := (List.nodup_append.mp hids.nodup).1
      have hnotOut : op ∉ ctx.mainEff := by rw [hmainEff]; simp
      obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsplit, hfid, _, _, hh, hrow, harm, habove, hbelow⟩ :=
        findHandler_spec hstack hndStack hopIn hnotOut
      have hseg : StackOk ctx S (.call env body' :: d.above ++ [.handler d.id d.handler]) resTy tmEff hOut midEff :=
        .call (Row.le_refl _) henv hbody (habove.append (.handler hh hrow (.nil (Row.le_refl _))))
      obtain ⟨hext, hstore'⟩ := hstore.pushCont (u := resUse) hseg
      cases hh with
      | mk hcaps _ _ _ _ _ hopsOk =>
        obtain ⟨opSig', armSig, hopSig', harmFn, harmCaps, harmRet, harmEff, harmParams⟩ :=
          hopsOk _ d.arm harm
        rw [hopSig] at hopSig'; cases hopSig'
        rw [hres] at harmParams
        have hcontVal : HasVal ctx (S.addCont store.conts.length (resTy, hOut, midEff, resUse))
            (.cont store.conts.length) (.fn [resTy] hOut midEff resUse false) :=
          .cont (by simp [StoreTy.addCont])
        have hargs' : HasVals ctx (S.addCont store.conts.length (resTy, hOut, midEff, resUse))
            (vs ++ [.cont store.conts.length]) armSig.params := by
          rw [harmParams]; exact (hvst.mono hext).append (.cons hcontVal .nil)
        have hcaps' : HasVals ctx (S.addCont store.conts.length (resTy, hOut, midEff, resUse))
            d.handler.caps armSig.caps := by
          rw [harmCaps]; exact hcaps.mono hext
        have hbelow' : StackOk ctx (S.addCont store.conts.length (resTy, hOut, midEff, resUse))
            d.below armSig.ret armSig.eff ctx.mainRet ctx.mainEff := by
          rw [harmRet]; exact (hbelow.mono hext).weakenEff harmEff
        rw [hsplit] at hids
        have hids' := hids.moveToCont (h := d.handler) (ρ := env) (body := body') hfid
        obtain ⟨s', hs', hok⟩ := callFn_ok hp harmFn hcaps' hargs' hbelow' hstore' hids'
        right; simp only [Core.step, hvs, hfind]
        rw [hs']
        exact ⟨_, hext, hok⟩
    | label hthunk hle hbody =>
      rename_i _ _ rg τ _ _ _
      obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv hthunk
      obtain ⟨hext, hstore'⟩ := hstore.addLabelStore (t := τ)
      have hlabVal : HasVal ctx (S.addLabel store.labels τ) (.label store.labels) (.label rg τ) :=
        .label (by simp [StoreTy.addLabel])
      have hst' := StackOk.label (id := store.labels) (by simp [StoreTy.addLabel])
        (.call hle (henv.mono hext) hbody (hstack.mono hext))
      have happ := apply_fnVal_ok hp (htvt.mono hext) (.cons hlabVal .nil) hst' hstore' ((hids.pushNonId rfl).pushFresh rfl)
      rcases htvt.fn_singleton_cases with ⟨fn, caps, rfl⟩ | ⟨cid, rfl⟩
      · exact SafeStep.toStepSafe (by simp [Core.step, evalScope, htv]) hext happ
      · rcases happ with hnone | hok
        · left; exact .contUsed cid rfl htv hnone
        · exact SafeStep.toStepSafe (by simp [Core.step, evalScope, htv]) hext hok
    | labelTail hthunk hle =>
      rename_i _ rg _ _ _
      obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv hthunk
      obtain ⟨hext, hstore'⟩ := hstore.addLabelStore (t := tmTy)
      have hlabVal : HasVal ctx (S.addLabel store.labels tmTy) (.label store.labels) (.label rg tmTy) :=
        .label (by simp [StoreTy.addLabel])
      have hst' := StackOk.label (id := store.labels) (by simp [StoreTy.addLabel])
        ((hstack.mono hext).weakenEff hle)
      have happ := apply_fnVal_ok hp (htvt.mono hext) (.cons hlabVal .nil) hst' hstore' (hids.pushFresh rfl)
      rcases htvt.fn_singleton_cases with ⟨fn, caps, rfl⟩ | ⟨cid, rfl⟩
      · exact SafeStep.toStepSafe (by simp [Core.step, evalScope, htv]) hext happ
      · rcases happ with hnone | hok
        · left; exact .contUsed cid rfl htv hnone
        · exact SafeStep.toStepSafe (by simp [Core.step, evalScope, htv]) hext hok
    | guard hclean hthunk hle hbody =>
      obtain ⟨cv, hcv, hcvt⟩ := atom_eval_ok henv hclean
      obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv hthunk
      obtain ⟨cfn, ccaps, csig, rfl, hcfn, hccaps, hcps, _, hceff⟩ := hcvt.fn_nil_is_clo
      obtain ⟨tfn, tcaps, _, rfl, _, _, _, _, _⟩ := htvt.fn_nil_is_clo
      have hst' := StackOk.guard hcfn hccaps hcps hceff (.call hle henv hbody hstack)
      have happ := apply_fnVal_ok hp htvt .nil hst' hstore ((hids.pushNonId rfl).pushNonId rfl)
      exact SafeStep.toStepSafe (by simp [Core.step, evalClosure, evalCall, evalAtoms, hcv, htv])
        (StoreTy.Extends.refl S) happ
    | guardTail hclean hthunk hle =>
      obtain ⟨cv, hcv, hcvt⟩ := atom_eval_ok henv hclean
      obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv hthunk
      obtain ⟨cfn, ccaps, csig, rfl, hcfn, hccaps, hcps, _, hceff⟩ := hcvt.fn_nil_is_clo
      obtain ⟨tfn, tcaps, _, rfl, _, _, _, _, _⟩ := htvt.fn_nil_is_clo
      have hst' := StackOk.guard hcfn hccaps hcps hceff (hstack.weakenEff hle)
      have happ := apply_fnVal_ok hp htvt .nil hst' hstore (hids.pushNonId rfl)
      exact SafeStep.toStepSafe (by simp [Core.step, evalClosure, evalCall, evalAtoms, hcv, htv])
        (StoreTy.Extends.refl S) happ
    | cancel hk hkeff hbody =>
      rename_i _ body' _ _ _ _ _
      obtain ⟨kv, hkv, hkvt⟩ := atom_eval_ok henv hk
      cases hkvt with
      | clo hfn hcaps =>
        rename_i fn' caps' _
        cases hdrop : p.drops.lookup fn' with
        | some d =>
          have hmem : (fn', d) ∈ p.drops := lookup_some_mem hdrop
          obtain ⟨fsig, dsig, hfsig, hdsig, hdp, hdc, hdr, hde⟩ := hp.dropsOk fn' d hmem
          rw [hfn] at hfsig; cases hfsig
          have hcaps' : HasVals ctx S caps' dsig.params := by rw [hdp]; exact hcaps
          have hnil' : HasVals ctx S [] dsig.caps := by rw [hdc]; exact .nil
          have hst' : StackOk ctx S (.call env body' :: stack) dsig.ret dsig.eff ctx.mainRet ctx.mainEff := by
            rw [hdr, hde]; exact .call (Row.le_nil _) henv hbody hstack
          obtain ⟨s', hs', hok⟩ := callFn_ok hp hdsig hnil' hcaps' hst' hstore (hids.pushNonId rfl)
          right; simp only [Core.step, dropOf, hkv, hdrop, Option.map_some]
          rw [hs']
          exact ⟨S, StoreTy.Extends.refl S, hok⟩
        | none =>
          right; simp only [Core.step, dropOf, hkv, hdrop, Option.map_none, evalCont]
          exact ⟨S, StoreTy.Extends.refl S, .mk (henv.append (.cons .unit .nil)) hbody hstack hstore hids⟩
      | cont hcont =>
        rename_i cid _
        cases htake : takeCont store.conts cid with
        | none => left; exact .contUsed cid rfl hkv htake
        | some res =>
          rcases res with ⟨seg, conts'⟩
          obtain ⟨⟨argTy, retTy, segEff, eff', u', hcid', hseg⟩, hstore1⟩ := hstore.takeContStore htake
          rw [hcont] at hcid'
          simp only [Option.some.injEq, Prod.mk.injEq] at hcid'
          rcases hcid' with ⟨_, _, rfl, _⟩
          obtain ⟨hext, hstore2⟩ := hstore1.addLabelStore (t := .unit)
          have hbelow := StackOk.call hkeff (henv.mono hext) hbody (hstack.mono hext)
          have htail : StackOk ctx (S.addLabel store.labels .unit) (.yield .unit :: .label store.labels :: .call env body' :: stack) retTy _ ctx.mainRet ctx.mainEff :=
            .yield .unit (.label (by simp [StoreTy.addLabel]) hbelow)
          have hfull : StackOk ctx (S.addLabel store.labels .unit) ((seg ++ [.yield .unit]) ++ .label store.labels :: .call env body' :: stack) argTy segEff ctx.mainRet ctx.mainEff := by
            rw [List.append_assoc]
            exact (hseg.mono hext).append htail
          have hno : ∀ f ∈ seg ++ [.yield .unit], f.isTarget (.label store.labels) = false := by
            intro f hf
            rw [List.mem_append, List.mem_singleton] at hf
            rcases hf with hsegMem | rfl
            · cases htar : f.isTarget (.label store.labels) with
              | false => rfl
              | true =>
                have hmemSeg : store.labels ∈ stackIds seg := mem_stackIds_of_isTarget hsegMem (Or.inr htar)
                have hperm := takeCont_ids_perm htake
                have hmemConts : store.labels ∈ contsIds store.conts := hperm.symm.subset (List.mem_append_left _ hmemSeg)
                have hlt := hids.allBelow store.labels (List.mem_append_right _ hmemConts)
                exact absurd hlt (Nat.lt_irrefl _)
            · rfl
          have hids' : IdsUnique ((seg ++ [.yield .unit]) ++ .label store.labels :: .call env body' :: stack) conts' (store.labels + 1) := by
            simpa [List.append_assoc] using hids.cancelCont (v := .unit) (ρ := env) (body := body') htake
          have hlv := leave_ok hp hfull hno (by simp [Frame.isTarget]) (.yield .unit) hbelow hstore2 hids'
          simpa [List.append_assoc] using SafeStep.toStepSafe (by simp [Core.step, dropOf, hkv, evalCont, htake, List.append_assoc, Value.unit]) hext hlv
    | cell hinit hthunk hle hbody =>
      rename_i _ _ _ rg tInit _ _ _ _
      obtain ⟨iv, hiv, hivt⟩ := atom_eval_ok henv hinit
      obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv hthunk
      obtain ⟨hext, hstore'⟩ := hstore.allocCell hivt hroom
      have hrefVal : HasVal ctx (S.addCell store.cells.size tInit) (.ref store.cells.size 0 []) (.ref true rg tInit) :=
        .ref (by simp [StoreTy.addCell]) rfl (fun _ h => nomatch h)
      have hst' := StackOk.cell (a := store.cells.size) (cellTy := tInit) (by simp [StoreTy.addCell])
        (.call hle (henv.mono hext) hbody (hstack.mono hext))
      have happ := apply_fnVal_ok hp (htvt.mono hext) (.cons hrefVal .nil) hst' hstore' ((hids.pushNonId rfl).pushNonId rfl)
      rcases htvt.fn_singleton_cases with ⟨fn, caps, rfl⟩ | ⟨cid, rfl⟩
      · exact SafeStep.toStepSafe (by simp [Core.step, evalScope, hiv, htv]) hext happ
      · rcases happ with hnone | hok
        · left; exact .contUsed cid rfl htv hnone
        · exact SafeStep.toStepSafe (by simp [Core.step, evalScope, hiv, htv]) hext hok
    | cellTail hinit hthunk hle =>
      rename_i _ _ rg tInit _ _ _
      obtain ⟨iv, hiv, hivt⟩ := atom_eval_ok henv hinit
      obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv hthunk
      obtain ⟨hext, hstore'⟩ := hstore.allocCell hivt hroom
      have hrefVal : HasVal ctx (S.addCell store.cells.size tInit) (.ref store.cells.size 0 []) (.ref true rg tInit) :=
        .ref (by simp [StoreTy.addCell]) rfl (fun _ h => nomatch h)
      have hst' := StackOk.cell (a := store.cells.size) (cellTy := tInit) (by simp [StoreTy.addCell])
        ((hstack.mono hext).weakenEff hle)
      have happ := apply_fnVal_ok hp (htvt.mono hext) (.cons hrefVal .nil) hst' hstore' (hids.pushNonId rfl)
      rcases htvt.fn_singleton_cases with ⟨fn, caps, rfl⟩ | ⟨cid, rfl⟩
      · exact SafeStep.toStepSafe (by simp [Core.step, evalScope, hiv, htv]) hext happ
      · rcases happ with hnone | hok
        · left; exact .contUsed cid rfl htv hnone
        · exact SafeStep.toStepSafe (by simp [Core.step, evalScope, hiv, htv]) hext hok
    | cellL hcl hinit hthunk hle hbody =>
      rename_i l _ _ _ rg tInit _ _ _ _
      obtain ⟨iv, hiv, hivt⟩ := atom_eval_ok henv hinit
      obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv hthunk
      obtain ⟨a, store', halloc, _, _, _, _, _, _, hconts, hlabels, _, hext, hstore'⟩ :=
        hstore.allocLaid hp.ctxOk hcl hivt
      have hrefVal : HasVal ctx (S.addLaid a l tInit) (.ref a 0 []) (.refL true rg l.lay tInit) := by
        simpa using (HasVal.refL (base := a) (off := 0) (b := 0) (l := l) (cellTy := tInit)
          (lay := l.lay) (t := tInit) (fpath := []) (uniq := true) (rg := rg)
          (by simp [StoreTy.addLaid]) hcl rfl)
      have hst' := StackOk.cellL (a := a) (l := l) (cellTy := tInit) (by simp [StoreTy.addLaid])
        (.call hle (henv.mono hext) hbody (hstack.mono hext))
      have happ := apply_fnVal_ok hp (htvt.mono hext) (.cons hrefVal .nil) hst' hstore'
        (by rw [hconts, hlabels]; exact (hids.pushNonId rfl).pushNonId rfl)
      rcases htvt.fn_singleton_cases with ⟨fn, caps, rfl⟩ | ⟨cid, rfl⟩
      · exact SafeStep.toStepSafe (by simp [Core.step, evalScope, hiv, halloc, htv]) hext happ
      · rcases happ with hnone | hok
        · rw [hconts] at hnone
          left; exact .contUsed cid rfl htv hnone
        · exact SafeStep.toStepSafe (by simp [Core.step, evalScope, hiv, halloc, htv]) hext hok
    | cellTailL hcl hinit hthunk hle =>
      rename_i l _ _ rg tInit _ _ _
      obtain ⟨iv, hiv, hivt⟩ := atom_eval_ok henv hinit
      obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv hthunk
      obtain ⟨a, store', halloc, _, _, _, _, _, _, hconts, hlabels, _, hext, hstore'⟩ :=
        hstore.allocLaid hp.ctxOk hcl hivt
      have hrefVal : HasVal ctx (S.addLaid a l tInit) (.ref a 0 []) (.refL true rg l.lay tInit) := by
        simpa using (HasVal.refL (base := a) (off := 0) (b := 0) (l := l) (cellTy := tInit)
          (lay := l.lay) (t := tInit) (fpath := []) (uniq := true) (rg := rg)
          (by simp [StoreTy.addLaid]) hcl rfl)
      have hst' := StackOk.cellL (a := a) (l := l) (cellTy := tInit) (by simp [StoreTy.addLaid])
        ((hstack.mono hext).weakenEff hle)
      have happ := apply_fnVal_ok hp (htvt.mono hext) (.cons hrefVal .nil) hst' hstore'
        (by rw [hconts, hlabels]; exact hids.pushNonId rfl)
      rcases htvt.fn_singleton_cases with ⟨fn, caps, rfl⟩ | ⟨cid, rfl⟩
      · exact SafeStep.toStepSafe (by simp [Core.step, evalScope, hiv, halloc, htv]) hext happ
      · rcases happ with hnone | hok
        · rw [hconts] at hnone
          left; exact .contUsed cid rfl htv hnone
        · exact SafeStep.toStepSafe (by simp [Core.step, evalScope, hiv, halloc, htv]) hext hok
    | lend href _ hpre hpost hthunk hle hbody =>
      rename_i uniq' _ _ pre' post' _ _ rg' _ inner' tRet' preTys' postTys' teff' u' ts' _
      obtain ⟨rv, hrv, hrvt⟩ := atom_eval_ok henv href
      obtain ⟨pvs, hpvs, hpvst⟩ := atoms_eval_ok henv hpre
      obtain ⟨qvs, hqvs, hqvst⟩ := atoms_eval_ok henv hpost
      obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv hthunk
      cases hrvt with
      | ref hcell hpart hnone =>
        rename_i a b path _
        let newRef : Value := .ref a (store.labels + 1) path
        have htv' : _ = some tv := atom_eval_append (w := newRef) htv
        have hpvs' : evalAtoms (env ++ [newRef]) pre' = some pvs := evalAtoms_append hpvs
        have hqvs' : evalAtoms (env ++ [newRef]) post' = some qvs := evalAtoms_append hqvs
        have hnewAt : (Atom.var env.length).eval (env ++ [newRef]) = some newRef := by
          simp [Atom.eval]
        have hallArgs : evalAtoms (env ++ [newRef]) (pre' ++ .var env.length :: post') = some (pvs ++ newRef :: qvs) :=
          evalAtoms_concat hpvs' (by simp [evalAtoms, hnewAt, hqvs'])
        have hnewVal : HasVal ctx S newRef (.ref uniq' rg' inner') := .ref hcell hpart hnone
        have hargsTy : HasVals ctx S (pvs ++ newRef :: qvs) (preTys' ++ .ref uniq' rg' inner' :: postTys') :=
          hpvst.append (.cons hnewVal hqvst)
        have hst' := StackOk.lend (uniq := uniq') (b := store.labels + 1) hcell (.call hle henv hbody hstack)
        have happ := apply_fnVal_ok hp htvt hargsTy hst' hstore.bumpLabel (((hids.pushNonId rfl).pushNonId rfl).bumpBound)
        have htvCases : (∃ fn caps, tv = .clo fn caps) ∨ (∃ id, tv = .cont id ∧ pvs = [] ∧ qvs = []) := by
          have hgen : ∀ {ty : FTy}, HasVal ctx S tv ty →
              ty = .fn (preTys' ++ .ref uniq' rg' inner' :: postTys') tRet' teff' u' ts' →
              (∃ fn caps, tv = .clo fn caps) ∨ (∃ id, tv = .cont id ∧ pvs = [] ∧ qvs = []) := by
            intro ty hv heq
            cases hv with
            | clo _ _ => exact Or.inl ⟨_, _, rfl⟩
            | cont _ =>
              simp only [FTy.fn.injEq] at heq
              rcases heq with ⟨hpEq, _, _, _, _⟩
              cases preTys' with
              | cons _ _ => simp at hpEq
              | nil =>
                cases postTys' with
                | cons _ _ => simp at hpEq
                | nil =>
                  cases hpvst; cases hqvst
                  exact Or.inr ⟨_, rfl, rfl, rfl⟩
            | int _ | unit | data _ _ | label _ | ref _ _ _ | refL _ _ _ => cases heq
          exact hgen htvt rfl
        rcases htvCases with ⟨fn, caps, rfl⟩ | ⟨cid, rfl, rfl, rfl⟩
        · dsimp only [newRef] at htv' hallArgs
          exact SafeStep.toStepSafe
            (by simp [Core.step, evalLend, evalCall, hrv, htv', hallArgs, newRef])
            (StoreTy.Extends.refl S) happ
        · rcases happ with hnone | hok
          · left; exact .contUsed cid rfl htv hnone
          · dsimp only [newRef] at htv' hallArgs
            exact SafeStep.toStepSafe
              (by simp [Core.step, evalLend, evalCall, hrv, htv', hallArgs, newRef])
              (StoreTy.Extends.refl S) hok
    | mem hmem hbody =>
      rename_i op args _ _
      obtain ⟨vs, hvs⟩ := hmem.eval_args henv
      rcases safeMemOp_ok hp.ctxOk hstore henv hmem hvs with
        ⟨a, b, path, rest, rfl, hdead⟩ | ⟨r, store', hm, hrt, hstore', hconts, hlabels, _⟩
      · left; exact .deadCell rfl hvs hdead
      · right; simp only [Core.step, hvs, hm]
        exact ⟨S, StoreTy.Extends.refl S,
          .mk (henv.append (.cons hrt .nil)) hbody hstack hstore'
            (by rw [hconts, hlabels]; exact hids)⟩
    | host _ _ =>
      left; exact .host rfl
    | case hargs hcov hclauses hbody =>
      obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv hargs
      obtain ⟨cb, ws, hsel⟩ := covers_selectClause hp.ctxOk hcov hvst hclauses.hasPats
      obtain ⟨bs, hws, hcb⟩ := selectClause_typed_case hp.ctxOk hclauses hvst hsel
      right; simp only [Core.step, hvs, hsel]
      exact ⟨S, StoreTy.Extends.refl S,
        .mk (henv.append hws) hcb (.call (Row.le_refl _) henv hbody hstack) hstore (hids.pushNonId rfl)⟩
    | caseTail hargs hcov hclauses =>
      obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv hargs
      obtain ⟨cb, ws, hsel⟩ := covers_selectClause hp.ctxOk hcov hvst hclauses.hasPats
      obtain ⟨bs, hws, hcb⟩ := selectClause_typed_case hp.ctxOk hclauses hvst hsel
      right; simp only [Core.step, hvs, hsel]
      exact ⟨S, StoreTy.Extends.refl S, .mk (henv.append hws) hcb hstack hstore hids⟩
    | «repeat» hcaps hret hrc hrp hro hre hrow hops hbody =>
      obtain ⟨cvs, hcvs, hcvst⟩ := atoms_eval_ok henv hcaps
      have hHok : HandlerOk ctx S ⟨_, _, cvs⟩ _ _ _ := .mk hcvst hret hrc hrp hro hre hops
      have hst' := StackOk.loop (id := store.labels) hHok hrow hrow henv hbody hstack
      right; simp only [Core.step, hcvs]
      exact ⟨S, StoreTy.Extends.refl S, .mk henv hbody hst' hstore.bumpLabel (hids.pushFresh rfl)⟩

/-! ## Preservation, Progress, Initial State, and Multi-Step Type Safety -/

/-- Preservation: every non-faulting step from a well-typed state (with cell room) yields a well-typed state. -/
theorem preservation {ctx : Ctx} {p : Core.Program} {S : StoreTy} {s s' : Core.State}
    (hp : ProgramOk ctx p) (hmainEff : ctx.mainEff = [])
    (hs : StateOk ctx S s) (hroom : s.store.cells.size + 1 < memBase)
    (hnofault : ¬ Fault p s)
    (hstep : Core.step p s = .next s') :
    ∃ S', S.Extends S' ∧ StateOk ctx S' s' := by
  rcases step_safe hp hmainEff hs hroom with hf | h
  · exact absurd hf hnofault
  · rw [hstep] at h; exact h

/-- Progress: a well-typed state only gets stuck at an explicitly classified `Fault`. -/
theorem progress {ctx : Ctx} {p : Core.Program} {S : StoreTy} {s : Core.State}
    (hp : ProgramOk ctx p) (hmainEff : ctx.mainEff = [])
    (hs : StateOk ctx S s) (hroom : s.store.cells.size + 1 < memBase)
    (hstep : Core.step p s = .stuck) :
    Fault p s := by
  rcases step_safe hp hmainEff hs hroom with hf | h
  · exact hf
  · rw [hstep] at h; exact h

/-- Halting states produce a value of `ctx.mainRet`. -/
theorem halt_typed {ctx : Ctx} {p : Core.Program} {S : StoreTy} {s : Core.State} {v : Value}
    (hp : ProgramOk ctx p) (hmainEff : ctx.mainEff = [])
    (hs : StateOk ctx S s) (hroom : s.store.cells.size + 1 < memBase)
    (hnofault : ¬ Fault p s)
    (hstep : Core.step p s = .halt v) :
    ∃ S', S.Extends S' ∧ HasVal ctx S' v ctx.mainRet := by
  rcases step_safe hp hmainEff hs hroom with hf | h
  · exact absurd hf hnofault
  · rw [hstep] at h; exact h

/-- Every step of `Core.step` increases `cells.size` by at most 1. -/
theorem step_cells_le {p : Core.Program} {s s' : Core.State}
    (h : Core.step p s = .next s') :
    s'.store.cells.size ≤ s.store.cells.size + 1 := by
  have happly : ∀ {c : Callee} {st : List Frame} {store : Store Frame},
      apply p c st store = .next s' → s'.store.cells.size ≤ store.cells.size := by
    intro c st store ha
    cases c with
    | fn fn caps vs =>
      simp only [apply, callFn] at ha
      cases hi : invoke p fn caps vs with
      | none => rw [hi] at ha; cases ha
      | some _ => rw [hi] at ha; cases ha; exact Nat.le_refl _
    | cont id v =>
      simp only [apply] at ha
      cases ht : takeCont store.conts id with
      | none => simp only [ht] at ha; cases ha
      | some res =>
        simp only [ht] at ha
        have hle := deliver_cells_le ha
        simpa using hle
    | label id v =>
      simp only [apply] at ha
      cases hf : findLabel Frame.asLabel id st with
      | none => simp only [hf] at ha; cases ha
      | some _ =>
        simp only [hf] at ha
        exact deliver_cells_le (stack := .exit (.label id) (.yield v) :: st) (v := .unit) (by simpa [deliver] using ha)
  cases s with | mk tm env stack store =>
  simp only [Core.step] at h
  cases tm with
  | ret a =>
    cases ha : a.eval env with
    | none => simp only [ha] at h; cases h
    | some v => simp only [ha] at h; exact Nat.le_succ_of_le (deliver_cells_le h)
  | let_ rhs body =>
    cases hr : rhs.eval env with
    | none => simp only [hr] at h; cases h
    | some v => simp only [hr] at h; cases h; exact Nat.le_succ _
  | call f args body =>
    cases hc : evalCall env f args with
    | none => simp only [hc] at h; cases h
    | some c => simp only [hc] at h; exact Nat.le_succ_of_le (happly h)
  | tail f args =>
    cases hc : evalCall env f args with
    | none => simp only [hc] at h; cases h
    | some c => simp only [hc] at h; exact Nat.le_succ_of_le (happly h)
  | handle ret ops caps thunk body =>
    cases h1 : evalAtoms env caps <;> cases h2 : evalCall env thunk [] <;> simp [h1, h2] at h
    have hle := happly h
    exact Nat.le_succ_of_le (by simpa using hle)
  | handleTail ret ops caps thunk =>
    cases h1 : evalAtoms env caps <;> cases h2 : evalCall env thunk [] <;> simp [h1, h2] at h
    have hle := happly h
    exact Nat.le_succ_of_le (by simpa using hle)
  | raise op args =>
    cases h1 : evalAtoms env args with
    | none => simp only [h1] at h; cases h
    | some vs =>
      simp only [h1] at h
      cases h2 : findHandler Frame.asHandler op stack with
      | none => simp only [h2] at h; cases h
      | some d =>
        simp only [h2] at h
        have hle := deliver_cells_le (stack := .exit (.handler d.id) (.invoke d.arm d.handler.caps vs) :: stack)
          (v := .unit) (by simpa [deliver] using h)
        exact Nat.le_succ_of_le hle
  | perform op args body =>
    cases h1 : evalAtoms env args with
    | none => simp only [h1] at h; cases h
    | some vs =>
      simp only [h1] at h
      cases h2 : findHandler Frame.asHandler op stack with
      | none => simp only [h2] at h; cases h
      | some d =>
        simp only [h2, callFn] at h
        cases hi : invoke p d.arm d.handler.caps (vs ++ [.cont store.conts.length]) with
        | none => simp only [hi] at h; cases h
        | some _ => simp only [hi] at h; cases h; exact Nat.le_succ _
  | label thunk body =>
    cases hc : evalScope env thunk (.label store.labels) with
    | none => simp only [hc] at h; cases h
    | some c =>
      simp only [hc] at h
      have hle := happly h
      exact Nat.le_succ_of_le (by simpa using hle)
  | labelTail thunk =>
    cases hc : evalScope env thunk (.label store.labels) with
    | none => simp only [hc] at h; cases h
    | some c =>
      simp only [hc] at h
      have hle := happly h
      exact Nat.le_succ_of_le (by simpa using hle)
  | guard cl thunk body =>
    cases h1 : evalClosure env cl <;> cases h2 : evalCall env thunk [] <;> simp [h1, h2] at h
    exact Nat.le_succ_of_le (happly h)
  | guardTail cl thunk =>
    cases h1 : evalClosure env cl <;> cases h2 : evalCall env thunk [] <;> simp [h1, h2] at h
    exact Nat.le_succ_of_le (happly h)
  | cancel k body =>
    cases hd : dropOf p.drops env k with
    | some res =>
      simp only [hd, callFn] at h
      cases hi : invoke p res.1 [] res.2 with
      | none => simp only [hi] at h; cases h
      | some _ => simp only [hi] at h; cases h; exact Nat.le_succ _
    | none =>
      simp only [hd] at h
      cases hec : evalCont env k with
      | none => simp only [hec] at h; cases h
      | some opt =>
        simp only [hec] at h
        cases opt with
        | none => cases h; exact Nat.le_succ _
        | some id =>
          cases ht : takeCont store.conts id with
          | none => simp only [ht] at h; cases h
          | some res =>
            simp only [ht] at h
            have hle := deliver_cells_le
              (stack := .exit (.label store.labels) (.yield .unit) ::
                (res.1 ++ .yield .unit :: .label store.labels :: .call env body :: stack))
              (v := .unit) (by simpa [deliver] using h)
            exact Nat.le_succ_of_le hle
  | cell init thunk body =>
    cases h1 : init.eval env <;> cases h2 : evalScope env thunk (.ref store.cells.size 0 []) <;> simp [h1, h2] at h
    have hle := happly h
    simpa [Store.alloc] using hle
  | cellTail init thunk =>
    cases h1 : init.eval env <;> cases h2 : evalScope env thunk (.ref store.cells.size 0 []) <;> simp [h1, h2] at h
    have hle := happly h
    simpa [Store.alloc] using hle
  | cellL l init thunk body =>
    cases h1 : init.eval env with
    | none => simp only [h1] at h; cases h
    | some v =>
      simp only [h1] at h
      cases h2 : store.allocLaid l v with
      | none => simp only [h2] at h; cases h
      | some res =>
        simp only [h2] at h
        cases h3 : evalScope env thunk (.ref res.1 0 []) with
        | none => simp only [h3] at h; cases h
        | some c =>
          simp only [h3] at h
          have hle := happly h
          unfold Store.allocLaid at h2
          cases store; simp only [bind, Option.bind] at h2
          split at h2
          · cases h2
          · cases h2; exact Nat.le_succ_of_le (by simpa using hle)
  | cellTailL l init thunk =>
    cases h1 : init.eval env with
    | none => simp only [h1] at h; cases h
    | some v =>
      simp only [h1] at h
      cases h2 : store.allocLaid l v with
      | none => simp only [h2] at h; cases h
      | some res =>
        simp only [h2] at h
        cases h3 : evalScope env thunk (.ref res.1 0 []) with
        | none => simp only [h3] at h; cases h
        | some c =>
          simp only [h3] at h
          have hle := happly h
          unfold Store.allocLaid at h2
          cases store; simp only [bind, Option.bind] at h2
          split at h2
          · cases h2
          · cases h2; exact Nat.le_succ_of_le (by simpa using hle)
  | lend uniq r thunk pre post body =>
    cases hl : evalLend env r thunk pre post (store.labels + 1) with
    | none => simp only [hl] at h; cases h
    | some res =>
      simp only [hl] at h
      have hle := happly h
      exact Nat.le_succ_of_le (by simpa using hle)
  | mem op args body =>
    cases h1 : evalAtoms env args with
    | none => simp only [h1] at h; cases h
    | some vs =>
      simp only [h1] at h
      cases h2 : store.memOp op vs with
      | none => simp only [h2] at h; cases h
      | some res =>
        simp only [h2] at h; cases h
        have hsz := Store.memOp_cells_size h2
        dsimp only at hsz ⊢
        omega
  | host _ _ _ => cases h
  | «repeat» _ _ caps _ =>
    cases h1 : evalAtoms env caps with
    | none => simp only [h1] at h; cases h
    | some _ => simp only [h1] at h; cases h; exact Nat.le_succ _
  | case args clauses body =>
    cases h1 : evalAtoms env args with
    | none => simp only [h1] at h; cases h
    | some vs =>
      simp only [h1] at h
      cases h2 : selectClause clauses vs with
      | none => simp only [h2] at h; cases h
      | some _ => simp only [h2] at h; cases h; exact Nat.le_succ _
  | caseTail args clauses =>
    cases h1 : evalAtoms env args with
    | none => simp only [h1] at h; cases h
    | some vs =>
      simp only [h1] at h
      cases h2 : selectClause clauses vs with
      | none => simp only [h2] at h; cases h
      | some _ => simp only [h2] at h; cases h; exact Nat.le_succ _

/-- `Memory.withStatics` only inserts byte addresses `≥ memBase`. -/
theorem Memory.alloc_aboveBase {m : Memory} {size align : Nat}
    (hnext : memBase ≤ m.next)
    (hbytes : ∀ a, a < memBase → m.bytes.contains a = false) :
    memBase ≤ (m.alloc size align).2.next ∧
    (∀ a, a < memBase → (m.alloc size align).2.bytes.contains a = false) := by
  cases m with | mk bytes blocks next statics =>
  simp only [Memory.alloc] at *
  have halign : 1 ≤ max align 1 := Nat.le_max_right _ _
  have haddr : memBase ≤ (next + max align 1 - 1) / max align 1 * max align 1 := by
    have hdiv : next ≤ (next + max align 1 - 1) / max align 1 * max align 1 := by
      have hpos : 0 < max align 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one halign
      have hmod := Nat.div_add_mod (next + max align 1 - 1) (max align 1)
      have hmul := Nat.mul_comm ((next + max align 1 - 1) / max align 1) (max align 1)
      have hlt := Nat.mod_lt (next + max align 1 - 1) hpos
      omega
    exact Nat.le_trans hnext hdiv
  refine ⟨by omega, ?_⟩
  have hfold : ∀ (xs : List Nat) (b : Std.HashMap Nat UInt8),
      (∀ a, a < memBase → b.contains a = false) →
      ∀ a, a < memBase →
        (xs.foldl (fun b i => b.insert ((next + max align 1 - 1) / max align 1 * max align 1 + i) 0) b).contains a = false := by
    intro xs
    induction xs with
    | nil => intro b hb a ha; exact hb a ha
    | cons i rest ih =>
      intro b hb a ha
      apply ih
      · intro k hk
        have hne : (next + max align 1 - 1) / max align 1 * max align 1 + i ≠ k := by omega
        simp [Std.HashMap.contains_insert, hne, hb k hk]
      · exact ha
  exact hfold (List.range size) bytes hbytes

theorem Memory.write_preserves_aboveBase {m m' : Memory} {addr n v : Nat}
    (hnext : memBase ≤ m.next)
    (hbytes : ∀ a, a < memBase → m.bytes.contains a = false)
    (hw : m.write addr n v = some m') :
    memBase ≤ m'.next ∧ (∀ a, a < memBase → m'.bytes.contains a = false) := by
  cases m with | mk bytes blocks next statics =>
  simp only [Memory.write] at hw
  have hfold : ∀ (xs : List Nat) (b b' : Std.HashMap Nat UInt8) (r r' : Nat),
      (∀ a, a < memBase → b.contains a = false) →
      xs.foldlM (fun ((b, r) : Std.HashMap Nat UInt8 × Nat) i =>
        if b.contains (addr + i) then some (b.insert (addr + i) r.toUInt8, r / 256) else none) (b, r) = some (b', r') →
      ∀ a, a < memBase → b'.contains a = false := by
    intro xs
    induction xs with
    | nil => intro b b' r r' hb h; cases h; exact hb
    | cons i rest ih =>
      intro b b' r r' hb h
      simp only [List.foldlM_cons] at h
      split at h
      · next hcont =>
        apply ih _ _ _ _ ?_ h
        intro k hk
        by_cases heq : addr + i = k
        · subst heq; rw [hb _ hk] at hcont; cases hcont
        · simp [Std.HashMap.contains_insert, heq, hb k hk]
      · cases h
  cases hf : (List.range n).foldlM (fun ((b, r) : Std.HashMap Nat UInt8 × Nat) i =>
      if b.contains (addr + i) then some (b.insert (addr + i) r.toUInt8, r / 256) else none) (bytes, v) with
  | none => rw [hf] at hw; cases hw
  | some res =>
    rw [hf] at hw; cases hw
    exact ⟨hnext, hfold (List.range n) bytes res.1 v res.2 hbytes hf⟩

theorem Memory.withStatics_aboveBase (blocks : List (List Nat)) :
    ∀ a, a < memBase → (Memory.withStatics blocks).bytes.contains a = false := by
  have hmain : ∀ (bs : List (List Nat)) (m : Memory),
      memBase ≤ m.next →
      (∀ a, a < memBase → m.bytes.contains a = false) →
      memBase ≤ (bs.foldl (fun m b =>
        let (addr, m) := m.alloc b.length 1
        let m := b.zipIdx.foldl (fun m (x, i) => (m.write (addr + i) 1 x).getD m) m
        { m with statics := m.statics.push addr }) m).next ∧
      ∀ a, a < memBase → (bs.foldl (fun m b =>
        let (addr, m) := m.alloc b.length 1
        let m := b.zipIdx.foldl (fun m (x, i) => (m.write (addr + i) 1 x).getD m) m
        { m with statics := m.statics.push addr }) m).bytes.contains a = false := by
    intro bs
    induction bs with
    | nil => intro m hn hb; exact ⟨hn, hb⟩
    | cons b rest ih =>
      intro m hn hb
      simp only [List.foldl_cons]
      obtain ⟨hn1, hb1⟩ := Memory.alloc_aboveBase (size := b.length) (align := 1) hn hb
      have hwFoldGen : ∀ (addr : Nat) (zs : List (Nat × Nat)) (m0 : Memory),
          memBase ≤ m0.next →
          (∀ a, a < memBase → m0.bytes.contains a = false) →
          memBase ≤ (zs.foldl (fun m (x, i) => (m.write (addr + i) 1 x).getD m) m0).next ∧
          ∀ a, a < memBase → (zs.foldl (fun m (x, i) => (m.write (addr + i) 1 x).getD m) m0).bytes.contains a = false := by
        intro addr zs
        induction zs with
        | nil => intro m0 hn0 hb0; exact ⟨hn0, hb0⟩
        | cons p zs' ihz =>
          intro m0 hn0 hb0
          simp only [List.foldl_cons]
          cases hw : m0.write (addr + p.2) 1 p.1 with
          | none => exact ihz m0 hn0 hb0
          | some m1 =>
            obtain ⟨hn2, hb2⟩ := Memory.write_preserves_aboveBase hn0 hb0 hw
            exact ihz m1 hn2 hb2
      obtain ⟨hn2, hb2⟩ := hwFoldGen (m.alloc b.length 1).1 b.zipIdx (m.alloc b.length 1).2 hn1 hb1
      exact ih _ hn2 hb2
  exact (hmain blocks {} (Nat.le_refl _) (fun _ _ => by simp)).2

/-- Initial state of a well-typed program is `StateOk`. -/
theorem init_ok {ctx : Ctx} {p : Core.Program} (hp : ProgramOk ctx p) :
    StateOk ctx StoreTy.empty (Core.init p) := by
  refine .mk .nil hp.mainOk (.nil (Row.le_refl _)) ?_
    ⟨fun _ h => by simp [Core.init, stackIds, contsIds] at h, by simp [Core.init, stackIds, contsIds]⟩
  exact
    { contsFresh := fun _ _ => rfl
      contsOk := fun _ _ h => by simp [Core.init] at h
      labelsFresh := fun _ _ => rfl
      cellsFresh := fun _ _ => rfl
      cellsBound := by simp [Core.init, memBase]
      heldEmpty := fun _ => by simp [Core.init]
      memAboveBase := Memory.withStatics_aboveBase p.statics
      memWf := Memory.withStatics_wellFormed p.statics
      laidFresh := fun _ _ => rfl
      laidMeta := fun _ _ _ h => by simp [StoreTy.empty] at h
      laidDisjoint := fun _ _ _ _ _ _ h => by simp [StoreTy.empty] at h
      laidDisjointBlocks := fun _ _ _ _ _ h => by simp [StoreTy.empty] at h
      laidOk := fun _ _ _ h => by simp [StoreTy.empty] at h
      cellsOk := fun _ _ h => by simp [Core.init] at h }

/-- Multi-step Layer-1 Type Safety:
    For any well-typed Core program (`ProgramOk ctx p` with `ctx.mainEff = []`) and any step bound
    `n < memBase` (~1.1 trillion steps):
    - If `Machine.run (Core.step p) n (Core.init p) = .next s'`, then `∃ S', StateOk ctx S' s'`.
    - If `Machine.run (Core.step p) n (Core.init p) = .halt v`, then `∃ S', HasVal ctx S' v ctx.mainRet`.
    - If `Machine.run (Core.step p) n (Core.init p) = .stuck`, then there is a step `k < n`
      reaching a well-typed state `s` where `Fault p s` holds. -/
theorem core_type_safety {ctx : Ctx} {p : Core.Program}
    (hp : ProgramOk ctx p) (hmainEff : ctx.mainEff = []) :
    ∀ (n : Nat) (s : Core.State) (S : StoreTy),
      StateOk ctx S s →
      s.store.cells.size + n < memBase →
      (∃ k < n, ∃ sBad SBad,
          Machine.run (Core.step p) k s = .next sBad ∧ StateOk ctx SBad sBad ∧ Fault p sBad) ∨
      match Machine.run (Core.step p) n s with
      | .next s' => ∃ S', S.Extends S' ∧ StateOk ctx S' s'
      | .halt v => ∃ S', S.Extends S' ∧ HasVal ctx S' v ctx.mainRet
      | .stuck => False := by
  intro n
  induction n with
  | zero =>
    intro s S hs _
    exact Or.inr ⟨S, StoreTy.Extends.refl S, hs⟩
  | succ n ih =>
    intro s S hs hroom
    have hstepRoom : s.store.cells.size + 1 < memBase := by omega
    rcases step_safe hp hmainEff hs hstepRoom with hfault | hsafe
    · exact Or.inl ⟨0, Nat.zero_lt_succ n, s, S, rfl, hs, hfault⟩
    · cases hst : Core.step p s with
      | halt v =>
        rw [hst] at hsafe
        exact Or.inr (by simp [Machine.run, Step.bind, hst]; exact hsafe)
      | stuck =>
        rw [hst] at hsafe
        exact Or.inl ⟨0, Nat.zero_lt_succ n, s, S, rfl, hs, hsafe⟩
      | next s1 =>
        rw [hst] at hsafe
        rcases hsafe with ⟨S1, hext1, hs1⟩
        have hcells1 : s1.store.cells.size ≤ s.store.cells.size + 1 := step_cells_le hst
        have hroom1 : s1.store.cells.size + n < memBase := by omega
        rcases ih s1 S1 hs1 hroom1 with ⟨k, hk, sBad, SBad, hrunK, hsBad, hfault⟩ | hrec
        · refine Or.inl ⟨k + 1, Nat.succ_lt_succ hk, sBad, SBad, ?_, hsBad, hfault⟩
          simp [Machine.run, Step.bind, hst, hrunK]
        · right
          simp only [Machine.run, Step.bind, hst]
          cases hrun : Machine.run (Core.step p) n s1 with
          | next s' =>
            simp only [hrun] at hrec ⊢
            rcases hrec with ⟨S', hext2, hs'⟩
            exact ⟨S', hext1.trans hext2, hs'⟩
          | halt v =>
            simp only [hrun] at hrec ⊢
            rcases hrec with ⟨S', hext2, hv⟩
            exact ⟨S', hext1.trans hext2, hv⟩
          | stuck =>
            simp only [hrun] at hrec

/-- Corollary from `Core.init p`. -/
theorem core_init_safety {ctx : Ctx} {p : Core.Program} {n : Nat}
    (hp : ProgramOk ctx p) (hmainEff : ctx.mainEff = []) (hn : n < memBase) :
    (∃ k < n, ∃ sBad SBad,
        Machine.run (Core.step p) k (Core.init p) = .next sBad ∧ StateOk ctx SBad sBad ∧ Fault p sBad) ∨
    match Machine.run (Core.step p) n (Core.init p) with
    | .next s' => ∃ S', StateOk ctx S' s'
    | .halt v => ∃ S', HasVal ctx S' v ctx.mainRet
    | .stuck => False := by
  rcases core_type_safety hp hmainEff n (Core.init p) StoreTy.empty (init_ok hp) (by simpa [Core.init] using hn) with
    hf | h
  · exact Or.inl hf
  · right
    cases hrun : Machine.run (Core.step p) n (Core.init p) with
    | next s' => simp only [hrun] at h; rcases h with ⟨S', _, hs'⟩; exact ⟨S', hs'⟩
    | halt v => simp only [hrun] at h; rcases h with ⟨S', _, hv⟩; exact ⟨S', hv⟩
    | stuck => simp only [hrun] at h

/-! ## Host I/O Soundness (`Core.stepIO`) -/

/-- Every well-typed safe host I/O call (`HasSafeHost`: ops `0`, `1`, `21`, `22`) evaluates its
    arguments cleanly and succeeds in `Host.call` for ANY `World`, returning a typed value. -/
theorem safeHost_ok {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok)
    {env : Env} {Γ : TEnv} {id : Nat} {args : List Atom} {t : FTy} (w : World)
    (henv : HasVals ctx S env Γ)
    (hhost : HasSafeHost ctx Γ id args t) :
    ∃ vs r w',
      evalAtoms env args = some vs ∧
      Host.call w id vs = some (r, w') ∧
      HasVal ctx S r t := by
  cases hhost with
  | writeVal ha =>
    obtain ⟨v, hv, _⟩ := atom_eval_ok henv ha
    exact ⟨[v], .data 0 [], { w with output := w.output ++ [v] },
      by simp [evalAtoms, hv], by simp [Host.call], .unit⟩
  | readInt hd hctors =>
    rename_i pairId d
    have hctor : ctx.ctorByTag 0 = some (pairId, [.int, .int]) :=
      hctx.ctorByTag_complete pairId d ⟨0, [.int, .int]⟩ hd (by simp [hctors])
    cases hin : w.input with
    | nil =>
      exact ⟨[], .data 0 [.int 0, .int 0], w,
        rfl, by simp [Host.call, hin], .data hctor (.cons (.int 0) (.cons (.int 0) .nil))⟩
    | cons n rest =>
      exact ⟨[], .data 0 [.int 1, .int n], { w with input := rest },
        rfl, by simp [Host.call, hin], .data hctor (.cons (.int 1) (.cons (.int n) .nil))⟩
  | writeChar ha =>
    obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv ha
    cases hvt with
    | int c =>
      exact ⟨[.int c], .data 0 [], { w with line := w.line ++ [c] },
        by simp [evalAtoms, hv], by simp [Host.call], .unit⟩
  | flushLine =>
    exact ⟨[], .data 0 [],
      { w with output := w.output ++ [.data textLineTag (w.line.map Value.int)], line := [] },
      rfl, by simp [Host.call], .unit⟩

/-- Layer-1 single-step IO safety outcome for `Core.stepIO`. -/
def StepSafeIO (ctx : Ctx) (p : Core.Program) (S : StoreTy) (c : Core.Config) : Prop :=
  FaultIO p c.state ∨
  match Core.stepIO p c with
  | .next c' => ∃ S', S.Extends S' ∧ StateOk ctx S' c'.state
  | .halt res => ∃ S', S.Extends S' ∧ HasVal ctx S' res.value ctx.mainRet
  | .stuck => FaultIO p c.state

/-- When `c.state.tm` is not `.host`, `Core.stepIO` reduces to `Core.lift c.world (Core.step p c.state)`. -/
theorem stepIO_eq_lift_of_not_host {p : Core.Program} {c : Core.Config}
    (hnot : ∀ id args body, c.state.tm ≠ .host id args body) :
    Core.stepIO p c = Core.lift c.world (Core.step p c.state) := by
  cases c with | mk s w =>
  cases s with | mk tm env stack store =>
  cases tm with
  | host id args body => exact absurd rfl (hnot id args body)
  | ret _ | let_ _ _ | call _ _ _ | tail _ _ | handle _ _ _ _ _ | raise _ _
  | perform _ _ _ | label _ _ | handleTail _ _ _ _ | labelTail _
  | guard _ _ _ | guardTail _ _ | cancel _ _ | cell _ _ _ | cellTail _ _
  | cellL _ _ _ _ | cellTailL _ _ _ | lend _ _ _ _ _ _ | mem _ _ _
  | «repeat» _ _ _ _ | case _ _ _ | caseTail _ _ => rfl

/-- **Master Single-Step IO Soundness Theorem (`stepIO_safe`):**
    Under `Core.stepIO`, safe host I/O calls (`Tm.host` with `HasSafeHost`) step cleanly without
    faulting, and all non-host steps inherit `step_safe` with `FaultIO` (excluding `Fault.host`). -/
theorem stepIO_safe {ctx : Ctx} {p : Core.Program} {S : StoreTy} {c : Core.Config}
    (hp : ProgramOk ctx p) (hmainEff : ctx.mainEff = [])
    (hs : StateOk ctx S c.state) (hroom : c.state.store.cells.size + 1 < memBase) :
    StepSafeIO ctx p S c := by
  by_cases hhostTm : ∃ id args body, c.state.tm = .host id args body
  · rcases hhostTm with ⟨id, args, body, htm⟩
    cases c with | mk s w =>
    cases s with | mk tm env stack store =>
    dsimp only at htm hs hroom
    subst htm
    cases hs with
    | mk henv htmOk hstack hstore hids =>
      dsimp only at henv htmOk hstack hstore hids
      cases htmOk with
      | host hhost hbody =>
        obtain ⟨vs, r, w', hvs, hcall, hrt⟩ := safeHost_ok hp.ctxOk w henv hhost
        right
        simp only [Core.stepIO, hvs, hcall]
        exact ⟨S, StoreTy.Extends.refl S,
          .mk (henv.append (.cons hrt .nil)) hbody hstack hstore hids⟩
  · have hnotHost : ∀ id args body, c.state.tm ≠ .host id args body := by
      intro id args body heq
      exact hhostTm ⟨id, args, body, heq⟩
    have hstepEq := stepIO_eq_lift_of_not_host (p := p) hnotHost
    rcases step_safe hp hmainEff hs hroom with hf | hsafe
    · exact Or.inl (hf.toFaultIO_of_not_host hnotHost)
    · right
      rw [hstepEq]
      cases hst : Core.step p c.state with
      | next s' => rw [hst] at hsafe; simpa [Core.lift] using hsafe
      | halt v => rw [hst] at hsafe; simpa [Core.lift] using hsafe
      | stuck => rw [hst] at hsafe; exact hsafe.toFaultIO_of_not_host hnotHost

/-- Preservation for `Core.stepIO`: every non-`FaultIO` step preserves `StateOk`. -/
theorem preservationIO {ctx : Ctx} {p : Core.Program} {S : StoreTy} {c c' : Core.Config}
    (hp : ProgramOk ctx p) (hmainEff : ctx.mainEff = [])
    (hs : StateOk ctx S c.state) (hroom : c.state.store.cells.size + 1 < memBase)
    (hnofault : ¬ FaultIO p c.state)
    (hstep : Core.stepIO p c = .next c') :
    ∃ S', S.Extends S' ∧ StateOk ctx S' c'.state := by
  rcases stepIO_safe hp hmainEff hs hroom with hf | h
  · exact absurd hf hnofault
  · rw [hstep] at h; exact h

/-- Progress for `Core.stepIO`: a well-typed configuration only gets stuck at `FaultIO` (never `Fault.host`). -/
theorem progressIO {ctx : Ctx} {p : Core.Program} {S : StoreTy} {c : Core.Config}
    (hp : ProgramOk ctx p) (hmainEff : ctx.mainEff = [])
    (hs : StateOk ctx S c.state) (hroom : c.state.store.cells.size + 1 < memBase)
    (hstep : Core.stepIO p c = .stuck) :
    FaultIO p c.state := by
  rcases stepIO_safe hp hmainEff hs hroom with hf | h
  · exact hf
  · rw [hstep] at h; exact h

/-- Halting `Core.stepIO` steps produce a value of `ctx.mainRet`. -/
theorem haltIO_typed {ctx : Ctx} {p : Core.Program} {S : StoreTy} {c : Core.Config} {res : Result}
    (hp : ProgramOk ctx p) (hmainEff : ctx.mainEff = [])
    (hs : StateOk ctx S c.state) (hroom : c.state.store.cells.size + 1 < memBase)
    (hnofault : ¬ FaultIO p c.state)
    (hstep : Core.stepIO p c = .halt res) :
    ∃ S', S.Extends S' ∧ HasVal ctx S' res.value ctx.mainRet := by
  rcases stepIO_safe hp hmainEff hs hroom with hf | h
  · exact absurd hf hnofault
  · rw [hstep] at h; exact h

/-- Every step of `Core.stepIO` increases `cells.size` by at most 1. -/
theorem stepIO_cells_le {p : Core.Program} {c c' : Core.Config}
    (h : Core.stepIO p c = .next c') :
    c'.state.store.cells.size ≤ c.state.store.cells.size + 1 := by
  by_cases hhostTm : ∃ id args body, c.state.tm = .host id args body
  · rcases hhostTm with ⟨id, args, body, htm⟩
    cases c with | mk s w =>
    cases s with | mk tm env stack store =>
    dsimp only at htm
    subst htm
    simp only [Core.stepIO] at h
    cases ha : evalAtoms env args with
    | none => simp only [ha] at h; cases h
    | some vs =>
      simp only [ha] at h
      cases hc : Host.call w id vs with
      | none => simp only [hc] at h; cases h
      | some res => simp only [hc] at h; cases h; exact Nat.le_succ _
  · have hnotHost : ∀ id args body, c.state.tm ≠ .host id args body := by
      intro id args body heq
      exact hhostTm ⟨id, args, body, heq⟩
    rw [stepIO_eq_lift_of_not_host hnotHost] at h
    cases hst : Core.step p c.state with
    | next s1 =>
      rw [hst] at h; simp only [Core.lift, Step.next.injEq] at h; subst h
      exact step_cells_le hst
    | halt _ => rw [hst] at h; simp [Core.lift] at h
    | stuck => rw [hst] at h; simp [Core.lift] at h

/-- **Multi-Step Layer-1 IO Type Safety (`coreIO_type_safety`):**
    Under `Core.stepIO`, any well-typed Core program (including safe `Tm.host` I/O ops `0`, `1`,
    `21`, `22`) runs for any `n` steps with `cells.size + n < memBase` without ever faulting on
    `Tm.host` — the only possible early faults are `FaultIO` (`prim`, `oom`, `contUsed`,
    `deadLabel`, `deadCell`). -/
theorem coreIO_type_safety {ctx : Ctx} {p : Core.Program}
    (hp : ProgramOk ctx p) (hmainEff : ctx.mainEff = []) :
    ∀ (n : Nat) (c : Core.Config) (S : StoreTy),
      StateOk ctx S c.state →
      c.state.store.cells.size + n < memBase →
      (∃ k < n, ∃ cBad SBad,
          Machine.run (Core.stepIO p) k c = .next cBad ∧
          StateOk ctx SBad cBad.state ∧ FaultIO p cBad.state) ∨
      match Machine.run (Core.stepIO p) n c with
      | .next c' => ∃ S', S.Extends S' ∧ StateOk ctx S' c'.state
      | .halt res => ∃ S', S.Extends S' ∧ HasVal ctx S' res.value ctx.mainRet
      | .stuck => False := by
  intro n
  induction n with
  | zero =>
    intro c S hs _
    exact Or.inr ⟨S, StoreTy.Extends.refl S, hs⟩
  | succ n ih =>
    intro c S hs hroom
    have hstepRoom : c.state.store.cells.size + 1 < memBase := by omega
    rcases stepIO_safe hp hmainEff hs hstepRoom with hfault | hsafe
    · exact Or.inl ⟨0, Nat.zero_lt_succ n, c, S, rfl, hs, hfault⟩
    · cases hst : Core.stepIO p c with
      | halt res =>
        rw [hst] at hsafe
        exact Or.inr (by simp [Machine.run, Step.bind, hst]; exact hsafe)
      | stuck =>
        rw [hst] at hsafe
        exact Or.inl ⟨0, Nat.zero_lt_succ n, c, S, rfl, hs, hsafe⟩
      | next c1 =>
        rw [hst] at hsafe
        rcases hsafe with ⟨S1, hext1, hs1⟩
        have hcells1 : c1.state.store.cells.size ≤ c.state.store.cells.size + 1 := stepIO_cells_le hst
        have hroom1 : c1.state.store.cells.size + n < memBase := by omega
        rcases ih c1 S1 hs1 hroom1 with ⟨k, hk, cBad, SBad, hrunK, hsBad, hfault⟩ | hrec
        · refine Or.inl ⟨k + 1, Nat.succ_lt_succ hk, cBad, SBad, ?_, hsBad, hfault⟩
          simp [Machine.run, Step.bind, hst, hrunK]
        · right
          simp only [Machine.run, Step.bind, hst]
          cases hrun : Machine.run (Core.stepIO p) n c1 with
          | next c' =>
            simp only [hrun] at hrec ⊢
            rcases hrec with ⟨S', hext2, hs'⟩
            exact ⟨S', hext1.trans hext2, hs'⟩
          | halt res =>
            simp only [hrun] at hrec ⊢
            rcases hrec with ⟨S', hext2, hv⟩
            exact ⟨S', hext1.trans hext2, hv⟩
          | stuck =>
            simp only [hrun] at hrec

/-- Corollary from `Core.initIO p input`. -/
theorem coreIO_init_safety {ctx : Ctx} {p : Core.Program} {input : List Int} {n : Nat}
    (hp : ProgramOk ctx p) (hmainEff : ctx.mainEff = []) (hn : n < memBase) :
    (∃ k < n, ∃ cBad SBad,
        Machine.run (Core.stepIO p) k (Core.initIO p input) = .next cBad ∧
        StateOk ctx SBad cBad.state ∧ FaultIO p cBad.state) ∨
    match Machine.run (Core.stepIO p) n (Core.initIO p input) with
    | .next c' => ∃ S', StateOk ctx S' c'.state
    | .halt res => ∃ S', HasVal ctx S' res.value ctx.mainRet
    | .stuck => False := by
  rcases coreIO_type_safety hp hmainEff n (Core.initIO p input) StoreTy.empty (init_ok hp)
      (by simpa [Core.initIO, Core.init] using hn) with hf | h
  · exact Or.inl hf
  · right
    cases hrun : Machine.run (Core.stepIO p) n (Core.initIO p input) with
    | next c' => simp only [hrun] at h; rcases h with ⟨S', _, hs'⟩; exact ⟨S', hs'⟩
    | halt res => simp only [hrun] at h; rcases h with ⟨S', _, hv⟩; exact ⟨S', hv⟩
    | stuck => simp only [hrun] at h

end Glorious.Formal

