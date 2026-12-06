module

public import Glorious.Formal.Ownership

/-!
# Phase 2B: Scoped Labels, Cell Liveness, and Exclusive/Shared Borrows (F4, F5, F6)

Builds on `Ownership.lean` (Layer 2A) and `Soundness.lean` (Layer 1) to formalize full
**multi-step** sequential safety for Glorious Core across all 18 checked Core forms:

1. **Static region non-escape & borrow checking (`checkRegionsCtx`, `checkRegionsTm`,
   `checkRegionsProgram`)**:
   - Context region discipline (`checkRegionsCtx`): nominal data fields, closure captures,
     and resumptive operation resume types carry no hidden regions.
   - Label regions `rg` do not escape `Tm.label` / `Tm.labelTail` (F4).
   - Cell regions `rg` do not escape `Tm.cell` / `Tm.cellTail` (F5).
   - Loan regions `rg'` do not escape `Tm.lend`, and borrowing a mutable reference (`origUniq = true`,
     whether exclusively or shared) forbids aliasing the parent region `rg` in `pre`/`post`/`tRet`/`teff` (F6).
   - Resumptive `Tm.repeat` handlers do not capture outer regions into one-shot continuations.
2. **Region-branded semantic runtime typing (`HasValR`, `RValid`, `StackOkR`, `StoreOkR`,
   `CellsUnique`, `CellsMatchStore`, `StateRgnOk`)**:
   - Maps each in-scope static `Rgn` to its live runtime `ScopeId` (`.lab id` or
     `.cellRef addr borrow uniq`), alongside a monotone `ScopeStore` recording the enclosing
     region context of each allocated label and cell.
   - Directly implies full-state liveness and borrow invariants covering `s.env`, all frames
     on `s.stack`, all live continuation segments in `s.store.conts`, and all live cell values
     in `s.store.cells`:
     - `LabelsLiveFull` ⇒ `LabelsLive` ⇒ eliminates `Fault.deadLabel` (F4).
     - `CellsLiveFull` ⇒ `CellsLive` ⇒ eliminates `Fault.deadCell` (F5).
     - `BorrowRespected` ⇒ `exclusive_borrow_safety` (F6).
3. **Full Multi-Step Sequential Safety (`step_preserves_fullSeqStateOk`, `fullSeqStateOk_preserved`,
   `full_sequential_multi_step`, `full_sequential_safety`, `full_sequential_run_safety`,
   `full_sequential_safety_init`)**:
   Combining Layer 1 (`StateOk`) + Layer 2A (`StateUseOk` / `ContUnique`) + Layer 2B (`StateRgnOk`),
   every reachable state along `Machine.run (Core.step p) n (Core.init p)` (for `n < memBase`)
   satisfies `FullSeqStateOk`, completely eliminating `Fault.contUsed`, `Fault.deadLabel`,
   `Fault.deadCell`, and `Fault.oom` across ALL steps `k < n` — leaving `OnlyPrimFault` as the
   sole possible early trap.
-/

@[expose] public section

namespace Glorious.Formal

open Glorious Core

/-! ## Extracting label IDs and cell references from runtime values and machine states -/

mutual

/-- Collect all `.label id` values occurring inside `v`. -/
def valLabels : Value → List Nat
  | .label id => [id]
  | .data _ vs => valsLabels vs
  | .clo _ caps => valsLabels caps
  | .int _ | .cont _ | .ref _ _ _ => []

/-- Collect all `.label id` values occurring across a list of values. -/
def valsLabels : List Value → List Nat
  | [] => []
  | v :: vs => valLabels v ++ valsLabels vs

end

mutual

/-- Collect all `(addr, borrow)` pairs from `.ref addr borrow path` occurring inside `v`. -/
def valRefs : Value → List (Nat × Nat)
  | .ref a b _ => [(a, b)]
  | .data _ vs => valsRefs vs
  | .clo _ caps => valsRefs caps
  | .int _ | .cont _ | .label _ => []

/-- Collect all `(addr, borrow)` pairs across a list of values. -/
def valsRefs : List Value → List (Nat × Nat)
  | [] => []
  | v :: vs => valRefs v ++ valsRefs vs

end

theorem valsLabels_append : ∀ (xs ys : List Value), valsLabels (xs ++ ys) = valsLabels xs ++ valsLabels ys
  | [], _ => rfl
  | x :: xs, ys => by simp [valsLabels, valsLabels_append xs ys, List.append_assoc]

theorem valsRefs_append : ∀ (xs ys : List Value), valsRefs (xs ++ ys) = valsRefs xs ++ valsRefs ys
  | [], _ => rfl
  | x :: xs, ys => by simp [valsRefs, valsRefs_append xs ys, List.append_assoc]

theorem mem_valsLabels_of_getElem? {vs : List Value} {i : Nat} {v : Value} {id : Nat}
    (hget : vs[i]? = some v) (hmem : id ∈ valLabels v) : id ∈ valsLabels vs := by
  induction vs generalizing i with
  | nil => simp at hget
  | cons v0 rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact List.mem_append_left _ hmem
    | succ i =>
      simp only [List.getElem?_cons_succ] at hget
      exact List.mem_append_right _ (ih hget)

theorem mem_valsRefs_of_getElem? {vs : List Value} {i : Nat} {v : Value} {ab : Nat × Nat}
    (hget : vs[i]? = some v) (hmem : ab ∈ valRefs v) : ab ∈ valsRefs vs := by
  induction vs generalizing i with
  | nil => simp at hget
  | cons v0 rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact List.mem_append_left _ hmem
    | succ i =>
      simp only [List.getElem?_cons_succ] at hget
      exact List.mem_append_right _ (ih hget)

theorem valLabels_evalAtom_subset {env : Env} {a : Atom} {v : Value} {id : Nat}
    (ha : a.eval env = some v) (hmem : id ∈ valLabels v) : id ∈ valsLabels env := by
  cases a with
  | int _ => simp [Atom.eval] at ha; subst ha; cases hmem
  | var i => exact mem_valsLabels_of_getElem? ha hmem

theorem valRefs_evalAtom_subset {env : Env} {a : Atom} {v : Value} {ab : Nat × Nat}
    (ha : a.eval env = some v) (hmem : ab ∈ valRefs v) : ab ∈ valsRefs env := by
  cases a with
  | int _ => simp [Atom.eval] at ha; subst ha; cases hmem
  | var i => exact mem_valsRefs_of_getElem? ha hmem

theorem evalAtom_of_evalAtoms_cons {env : Env} {a0 : Atom} {as : List Atom}
    {v0 : Value} {rest : List Value}
    (h : evalAtoms env (a0 :: as) = some (v0 :: rest)) :
    a0.eval env = some v0 := by
  simp only [evalAtoms] at h
  cases ha0 : a0.eval env with
  | none => simp [ha0] at h
  | some w0 =>
    cases has : evalAtoms env as with
    | none => simp [ha0, has] at h
    | some ws =>
      simp only [ha0, has, Option.some.injEq, List.cons.injEq] at h
      rcases h with ⟨rfl, _⟩
      rfl

theorem valRefs_evalAtoms_head {env : Env} {args : List Atom} {a b : Nat} {path : List PathStep} {rest : List Value}
    (h : evalAtoms env args = some (.ref a b path :: rest)) : (a, b) ∈ valsRefs env := by
  cases args with
  | nil => simp [evalAtoms] at h
  | cons _ _ =>
    exact valRefs_evalAtom_subset (evalAtom_of_evalAtoms_cons h) (by simp [valRefs])

/-- Collect all `.label id` values occurring inside an `After` action. -/
def afterLabels : After → List Nat
  | .yield v => valLabels v
  | .invoke _ caps args => valsLabels caps ++ valsLabels args

/-- Collect all `.label id` values occurring inside a stack `Frame`. -/
def frameLabels : Frame → List Nat
  | .call ρ _ => valsLabels ρ
  | .handler _ h => valsLabels h.caps
  | .guard _ caps => valsLabels caps
  | .yield v => valLabels v
  | .exit _ after => afterLabels after
  | .loop _ h ρ _ => valsLabels h.caps ++ valsLabels ρ
  | .label _ | .cell _ | .lend _ _ _ => []

/-- Collect all `.label id` values occurring across a stack of frames. -/
def stackValLabels : List Frame → List Nat
  | [] => []
  | fr :: rest => frameLabels fr ++ stackValLabels rest

/-- Collect all `(addr, borrow)` pairs occurring inside an `After` action. -/
def afterRefs : After → List (Nat × Nat)
  | .yield v => valRefs v
  | .invoke _ caps args => valsRefs caps ++ valsRefs args

/-- Collect all `(addr, borrow)` pairs occurring inside a stack `Frame`. -/
def frameRefs : Frame → List (Nat × Nat)
  | .call ρ _ => valsRefs ρ
  | .handler _ h => valsRefs h.caps
  | .guard _ caps => valsRefs caps
  | .yield v => valRefs v
  | .exit _ after => afterRefs after
  | .loop _ h ρ _ => valsRefs h.caps ++ valsRefs ρ
  | .label _ | .cell _ | .lend _ _ _ => []

/-- Collect all `(addr, borrow)` pairs occurring across a stack of frames. -/
def stackValRefs : List Frame → List (Nat × Nat)
  | [] => []
  | fr :: rest => frameRefs fr ++ stackValRefs rest

/-! ## Live stack/conts labels, live stack/conts cells, and active borrows -/

/-- All label IDs with a live `Frame.label id` on `stack`. -/
def stackLiveLabels : List Frame → List Nat
  | [] => []
  | .label id :: rest => id :: stackLiveLabels rest
  | _ :: rest => stackLiveLabels rest

/-- All cell addresses with a live `Frame.cell a` on `stack`. -/
def stackLiveCells : List Frame → List Nat
  | [] => []
  | .cell a :: rest => a :: stackLiveCells rest
  | _ :: rest => stackLiveCells rest

/-- Active borrow frames `(uniq, addr, borrow)` from innermost (top of stack) to outermost. -/
def activeLends : List Frame → List (Bool × Nat × Nat)
  | [] => []
  | .lend uniq a b :: rest => (uniq, a, b) :: activeLends rest
  | _ :: rest => activeLends rest

/-- All label IDs owned by `Frame.label id` inside live continuation segments in `conts`. -/
def contsLiveLabels : Conts Frame → List Nat
  | [] => []
  | none :: rest => contsLiveLabels rest
  | some seg :: rest => stackLiveLabels seg ++ contsLiveLabels rest

/-- All cell addresses owned by `Frame.cell a` inside live continuation segments in `conts`. -/
def contsLiveCells : Conts Frame → List Nat
  | [] => []
  | none :: rest => contsLiveCells rest
  | some seg :: rest => stackLiveCells seg ++ contsLiveCells rest

theorem stackLiveLabels_append :
    ∀ (s1 s2 : List Frame), stackLiveLabels (s1 ++ s2) = stackLiveLabels s1 ++ stackLiveLabels s2
  | [], _ => rfl
  | fr :: s1, s2 => by
    cases fr <;> simp [stackLiveLabels, stackLiveLabels_append s1 s2]

theorem stackLiveCells_append :
    ∀ (s1 s2 : List Frame), stackLiveCells (s1 ++ s2) = stackLiveCells s1 ++ stackLiveCells s2
  | [], _ => rfl
  | fr :: s1, s2 => by
    cases fr <;> simp [stackLiveCells, stackLiveCells_append s1 s2]

theorem activeLends_append :
    ∀ (s1 s2 : List Frame), activeLends (s1 ++ s2) = activeLends s1 ++ activeLends s2
  | [], _ => rfl
  | fr :: s1, s2 => by
    cases fr <;> simp [activeLends, activeLends_append s1 s2]

theorem contsLiveLabels_append_some (cs : Conts Frame) (seg : List Frame) :
    contsLiveLabels (cs ++ [some seg]) = contsLiveLabels cs ++ stackLiveLabels seg := by
  induction cs with
  | nil => simp [contsLiveLabels]
  | cons c rest ih =>
    cases c with
    | none => simp [contsLiveLabels, ih]
    | some s => simp [contsLiveLabels, ih, List.append_assoc]

theorem contsLiveCells_append_some (cs : Conts Frame) (seg : List Frame) :
    contsLiveCells (cs ++ [some seg]) = contsLiveCells cs ++ stackLiveCells seg := by
  induction cs with
  | nil => simp [contsLiveCells]
  | cons c rest ih =>
    cases c with
    | none => simp [contsLiveCells, ih]
    | some s => simp [contsLiveCells, ih, List.append_assoc]

theorem mem_stackLiveLabels_of_conts_getElem? :
    ∀ {cs : Conts Frame} {cid : Nat} {seg : List Frame} {id : Nat},
      cs[cid]? = some (some seg) →
      id ∈ stackLiveLabels seg →
      id ∈ contsLiveLabels cs
  | [], _, _, _, h, _ => by simp at h
  | none :: _, 0, _, _, h, _ => by simp at h
  | some s :: _, 0, seg, _, h, hmem => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact List.mem_append_left _ hmem
  | none :: rest, cid + 1, seg, _, h, hmem =>
    mem_stackLiveLabels_of_conts_getElem? (cs := rest) (by simpa using h) hmem
  | some _ :: rest, cid + 1, seg, _, h, hmem =>
    List.mem_append_right _ (mem_stackLiveLabels_of_conts_getElem? (cs := rest) (by simpa using h) hmem)

theorem mem_stackLiveCells_of_conts_getElem? :
    ∀ {cs : Conts Frame} {cid : Nat} {seg : List Frame} {a : Nat},
      cs[cid]? = some (some seg) →
      a ∈ stackLiveCells seg →
      a ∈ contsLiveCells cs
  | [], _, _, _, h, _ => by simp at h
  | none :: _, 0, _, _, h, _ => by simp at h
  | some s :: _, 0, seg, _, h, hmem => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact List.mem_append_left _ hmem
  | none :: rest, cid + 1, seg, _, h, hmem =>
    mem_stackLiveCells_of_conts_getElem? (cs := rest) (by simpa using h) hmem
  | some _ :: rest, cid + 1, seg, _, h, hmem =>
    List.mem_append_right _ (mem_stackLiveCells_of_conts_getElem? (cs := rest) (by simpa using h) hmem)

theorem exists_cont_of_mem_contsLiveCells :
    ∀ {cs : Conts Frame} {a : Nat},
      a ∈ contsLiveCells cs → ∃ (cid : Nat) (seg : List Frame), cs[cid]? = some (some seg) ∧ a ∈ stackLiveCells seg
  | [], _, h => nomatch h
  | none :: rest, a, h => by
    obtain ⟨cid, seg, hget, hmem⟩ := exists_cont_of_mem_contsLiveCells (cs := rest) h
    exact ⟨cid + 1, seg, by simpa using hget, hmem⟩
  | some seg0 :: rest, a, h => by
    simp only [contsLiveCells, List.mem_append] at h
    rcases h with h0 | hrest
    · exact ⟨0, seg0, rfl, h0⟩
    · obtain ⟨cid, seg, hget, hmem⟩ := exists_cont_of_mem_contsLiveCells (cs := rest) hrest
      exact ⟨cid + 1, seg, by simpa using hget, hmem⟩

/-- Key bridge lemma (F4): if `id ∈ stackLiveLabels stack`, then `findLabel` ALWAYS succeeds! -/
theorem findLabel_ne_none_of_mem :
    ∀ {stack : List Frame} {id : Nat},
      id ∈ stackLiveLabels stack → findLabel Frame.asLabel id stack ≠ none
  | [], _, h => nomatch h
  | fr :: rest, id, h => by
    cases fr with
    | label id' =>
      simp only [findLabel, Frame.asLabel]
      by_cases heq : id' = id
      · subst heq; simp
      · simp only [Option.some.injEq, heq, ↓reduceIte]
        simp only [stackLiveLabels, List.mem_cons] at h
        rcases h with rfl | hrest
        · exact absurd rfl heq
        · have ih := findLabel_ne_none_of_mem hrest
          cases hf : findLabel Frame.asLabel id rest with
          | none => exact absurd hf ih
          | some _ => simp
    | call _ _ | handler _ _ | guard _ _ | cell _ | lend _ _ _ | yield _ | exit _ _ | loop _ _ _ _ =>
      simp only [stackLiveLabels] at h
      have ih := findLabel_ne_none_of_mem h
      simp only [findLabel, Frame.asLabel]
      cases hf : findLabel Frame.asLabel id rest with
      | none => exact absurd hf ih
      | some _ => simp

/-! ## Static Region Non-Escape & Borrow Checker (`checkRegionsCtx`, `checkRegionsTm`, `checkRegionsProgram`) -/

mutual

/-- Does ANY region (`ref` or `label`) appear anywhere inside this type? -/
def FTy.hasAnyRgn : FTy → Bool
  | .int | .unit | .data _ | .never => false
  | .fn params ret _ _ _ => FTy.listHasAnyRgn params || ret.hasAnyRgn
  | .ref _ _ _ => true
  | .refL _ _ _ _ => true
  | .label _ _ => true

/-- Does ANY region appear anywhere inside a list of types? -/
def FTy.listHasAnyRgn : List FTy → Bool
  | [] => false
  | t :: ts => t.hasAnyRgn || FTy.listHasAnyRgn ts

end

@[simp] theorem FTy.hasAnyRgn_int : FTy.hasAnyRgn .int = false := rfl
@[simp] theorem FTy.hasAnyRgn_unit : FTy.hasAnyRgn .unit = false := rfl
@[simp] theorem FTy.hasAnyRgn_data (id : Nat) : FTy.hasAnyRgn (.data id) = false := rfl
@[simp] theorem FTy.hasAnyRgn_never : FTy.hasAnyRgn .never = false := rfl
@[simp] theorem FTy.hasAnyRgn_fn (ps : List FTy) (r : FTy) (e : Row) (u : UseClass) (ts : Bool) :
    FTy.hasAnyRgn (.fn ps r e u ts) = (FTy.listHasAnyRgn ps || r.hasAnyRgn) := rfl
@[simp] theorem FTy.hasAnyRgn_ref (u : Bool) (rg : Rgn) (t : FTy) :
    FTy.hasAnyRgn (.ref u rg t) = true := rfl
@[simp] theorem FTy.hasAnyRgn_refL (u : Bool) (rg : Rgn) (l : Lay) (t : FTy) :
    FTy.hasAnyRgn (.refL u rg l t) = true := rfl
@[simp] theorem FTy.hasAnyRgn_label (rg : Rgn) (t : FTy) :
    FTy.hasAnyRgn (.label rg t) = true := rfl
@[simp] theorem FTy.listHasAnyRgn_nil : FTy.listHasAnyRgn [] = false := rfl
@[simp] theorem FTy.listHasAnyRgn_cons (t : FTy) (ts : List FTy) :
    FTy.listHasAnyRgn (t :: ts) = (t.hasAnyRgn || FTy.listHasAnyRgn ts) := rfl

mutual

theorem FTy.hasRgn_false_of_hasAnyRgn_false :
    ∀ {t : FTy}, t.hasAnyRgn = false → ∀ rg, t.hasRgn rg = false
  | .int, _, _ => rfl
  | .unit, _, _ => rfl
  | .data _, _, _ => rfl
  | .never, _, _ => rfl
  | .fn ps r _ _ _, h, rg => by
    simp only [hasAnyRgn, Bool.or_eq_false_iff] at h
    simp [hasRgn, listHasRgn_false_of_listHasAnyRgn_false h.1 rg,
      hasRgn_false_of_hasAnyRgn_false h.2 rg]
  | .ref _ _ _, h, _ => by simp at h
  | .refL _ _ _ _, h, _ => by simp at h
  | .label _ _, h, _ => by simp at h

theorem FTy.listHasRgn_false_of_listHasAnyRgn_false :
    ∀ {ts : List FTy}, FTy.listHasAnyRgn ts = false → ∀ rg, FTy.listHasRgn rg ts = false
  | [], _, _ => rfl
  | t :: ts, h, rg => by
    simp only [listHasAnyRgn, Bool.or_eq_false_iff] at h
    simp [listHasRgn, hasRgn_false_of_hasAnyRgn_false h.1 rg,
      listHasRgn_false_of_listHasAnyRgn_false h.2 rg]

end

theorem FTy.hasAnyRgn_false_of_mem_list {ts : List FTy} {t : FTy}
    (h : FTy.listHasAnyRgn ts = false) (hmem : t ∈ ts) : t.hasAnyRgn = false := by
  induction ts with
  | nil => nomatch hmem
  | cons x xs ih =>
    simp only [listHasAnyRgn, Bool.or_eq_false_iff] at h
    cases hmem with
    | head => exact h.1
    | tail _ h' => exact ih h.2 h'

theorem FTy.hasRgn_false_of_mem_list {rg : Rgn} {ts : List FTy} {t : FTy}
    (h : FTy.listHasRgn rg ts = false) (hmem : t ∈ ts) : t.hasRgn rg = false := by
  induction ts with
  | nil => nomatch hmem
  | cons x xs ih =>
    simp only [listHasRgn, Bool.or_eq_false_iff] at h
    cases hmem with
    | head => exact h.1
    | tail _ h' => exact ih h.2 h'

theorem FTy.listHasRgn_append (rg : Rgn) :
    ∀ (xs ys : List FTy), FTy.listHasRgn rg (xs ++ ys) = (FTy.listHasRgn rg xs || FTy.listHasRgn rg ys)
  | [], _ => by simp [listHasRgn]
  | x :: xs, ys => by simp [listHasRgn, listHasRgn_append rg xs ys, Bool.or_assoc]

/-- Decidable context-level region well-formedness:
    1. Nominal data fields in `ctx.data` contain no regions (`FTy.data` carries no region parameters).
    2. Closure captures in `ctx.fns` contain no regions (`FTy.fn` erases capture types).
    3. Resumptive operation resume types in `ctx.ops` contain no regions (resumptions are region-closed). -/
@[simp] def checkRegionsCtx (ctx : Ctx) : Bool :=
  ctx.data.toList.all (fun d => d.ctors.all (fun c => !FTy.listHasAnyRgn c.fields)) &&
  ctx.fns.toList.all (fun sig => !FTy.listHasAnyRgn sig.caps) &&
  ctx.ops.toList.all (fun opSig =>
    match opSig.resume with
    | none => true
    | some (resTy, _) => !resTy.hasAnyRgn)

/-- Declarative context-level region well-formedness. -/
structure Ctx.RegionsOk (ctx : Ctx) : Prop where
  dataNoRgn : ∀ id d c ft,
      ctx.data? id = some d → c ∈ d.ctors → ft ∈ c.fields → ft.hasAnyRgn = false
  capsNoRgn : ∀ fn sig,
      ctx.fn? fn = some sig → FTy.listHasAnyRgn sig.caps = false
  resumeNoRgn : ∀ op opSig resTy resUse,
      ctx.op? op = some opSig → opSig.resume = some (resTy, resUse) → resTy.hasAnyRgn = false

theorem checkRegionsCtx_sound {ctx : Ctx} (h : checkRegionsCtx ctx = true) : ctx.RegionsOk := by
  simp only [checkRegionsCtx, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨hdata, hcaps⟩, hres⟩
  refine ⟨?_, ?_, ?_⟩
  · intro id d c ft hd hc hft
    have hdMem : d ∈ ctx.data.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd)
    have h1 := hdata d hdMem c hc
    exact FTy.hasAnyRgn_false_of_mem_list h1 hft
  · intro fn sig hfn
    have hMem : sig ∈ ctx.fns.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn)
    exact hcaps sig hMem
  · intro op opSig resTy resUse hop hresume
    have hMem : opSig ∈ ctx.ops.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hop)
    have h1 := hres opSig hMem
    simpa [hresume] using h1

/-- Does region `rg` appear in any binding of `Γ` EXCEPT the atom `skip` (e.g. the scope's own `thunk`)? -/
def envHasRgnExcept (rg : Rgn) (skip : Atom) (Γ : TEnv) : Bool :=
  (List.range Γ.length).any fun j =>
    match skip with
    | .var k => if j == k then false else match Γ[j]? with | some t => t.hasRgn rg | none => false
    | .int _ => match Γ[j]? with | some t => t.hasRgn rg | none => false

theorem envHasRgnExcept_false_getElem? {rg : Rgn} {skip : Atom} {Γ : TEnv}
    (h : envHasRgnExcept rg skip Γ = false) {j : Nat} {t : FTy}
    (hget : Γ[j]? = some t) (hne : skip ≠ .var j) : t.hasRgn rg = false := by
  simp only [envHasRgnExcept, List.any_eq_false] at h
  have hlt : j < Γ.length := (List.getElem?_eq_some_iff.mp hget).1
  have h1 := h j (List.mem_range.mpr hlt)
  cases skip with
  | int _ => simpa [hget] using h1
  | var k =>
    have hjk : j ≠ k := fun heq => hne (by rw [heq])
    simpa [hjk, hget] using h1

/-- Does region `rg` appear in any operation signature in effect row `eff`? -/
def effHasRgn (ctx : Ctx) (rg : Rgn) (eff : Row) : Bool :=
  eff.any fun op =>
    match ctx.op? op with
    | none => true
    | some opSig =>
      FTy.listHasRgn rg opSig.params ||
      match opSig.resume with
      | none => false
      | some (resTy, _) => resTy.hasRgn rg

theorem effHasRgn_false_op {ctx : Ctx} {rg : Rgn} {eff : Row}
    (h : effHasRgn ctx rg eff = false) {op : Nat} {opSig : OpSig}
    (hmem : op ∈ eff) (hop : ctx.op? op = some opSig) :
    FTy.listHasRgn rg opSig.params = false := by
  simp only [effHasRgn, List.any_eq_false] at h
  have h1 := h op hmem
  simp only [hop, Bool.or_eq_true, not_or, Bool.not_eq_true] at h1
  exact h1.1

mutual

/-- Decidable region non-escape and borrow-scoping check over Core terms:
    - `Tm.label` / `Tm.labelTail`: label region `rg` does not escape into `Γ`, result `τ`, or `teff` (F4).
    - `Tm.cell` / `Tm.cellTail`: cell region `rg` does not escape into `Γ`, result `tRet`, or `teff` (F5).
    - `Tm.lend`: loan region `rg'` does not escape into `Γ`, `pre`, `post`, `tRet`, or `teff`;
      for loans from a mutable reference (`origUniq = true`, whether exclusive or shared), parent
      region `rg` does not alias `pre`/`post`/`tRet`/`teff` (F6).
    - `Tm.repeat`: resumptive loop handlers do not capture outer regions into one-shot continuations. -/
def checkRegionsTm (ctx : Ctx) (Γ : TEnv) (tm : Tm) : Bool :=
  match tm with
  | .ret _ | .tail _ _ | .handleTail _ _ _ _ | .raise _ _ => true
  | .let_ rhs body =>
    match inferRhs ctx Γ rhs with
    | some t => checkRegionsTm ctx (Γ ++ [t]) body
    | none => false
  | .call f _ body =>
    match inferAtom Γ f with
    | some (.fn _ r _ _ _) => checkRegionsTm ctx (Γ ++ [r]) body
    | some (.label _ _) => checkRegionsTm ctx (Γ ++ [.never]) body
    | _ => false
  | .handle retFn _ _ _ body =>
    match ctx.fn? retFn with
    | some sig => checkRegionsTm ctx (Γ ++ [sig.ret]) body
    | none => false
  | .perform op _ body =>
    match ctx.op? op with
    | some opSig =>
      match opSig.resume with
      | some (resTy, _) => checkRegionsTm ctx (Γ ++ [resTy]) body
      | none => false
    | none => false
  | .label thunk body =>
    match inferAtom Γ thunk with
    | some (.fn [.label rg τ] _ teff _ _) =>
      !envHasRgnExcept rg thunk Γ && !τ.hasRgn rg && !effHasRgn ctx rg teff &&
      checkRegionsTm ctx (Γ ++ [τ]) body
    | _ => false
  | .labelTail thunk =>
    match inferAtom Γ thunk with
    | some (.fn [.label rg τ] _ teff _ _) =>
      !envHasRgnExcept rg thunk Γ && !τ.hasRgn rg && !effHasRgn ctx rg teff
    | _ => false
  | .guard _ thunk body =>
    match inferAtom Γ thunk with
    | some (.fn [] tRet _ _ _) => checkRegionsTm ctx (Γ ++ [tRet]) body
    | _ => false
  | .guardTail _ _ => true
  | .cancel _ body => checkRegionsTm ctx (Γ ++ [.unit]) body
  | .cell _ thunk body =>
    match inferAtom Γ thunk with
    | some (.fn [.ref true rg _] tRet teff _ _) =>
      !envHasRgnExcept rg thunk Γ && !tRet.hasRgn rg && !effHasRgn ctx rg teff &&
      checkRegionsTm ctx (Γ ++ [tRet]) body
    | _ => false
  | .cellTail _ thunk =>
    match inferAtom Γ thunk with
    | some (.fn [.ref true rg _] tRet teff _ _) =>
      !envHasRgnExcept rg thunk Γ && !tRet.hasRgn rg && !effHasRgn ctx rg teff
    | _ => false
  | .lend _ r thunk pre post body =>
    match inferAtom Γ r, inferAtoms Γ pre, inferAtoms Γ post, inferAtom Γ thunk with
    | some (.ref origUniq rg _), some preTys, some postTys, some (.fn ps tRet teff _ _) =>
      match ps.drop preTys.length with
      | .ref _ rg' _ :: _ =>
        let noEscape :=
          !envHasRgnExcept rg' thunk Γ && !FTy.listHasRgn rg' preTys && !FTy.listHasRgn rg' postTys &&
          !tRet.hasRgn rg' && !effHasRgn ctx rg' teff
        let noMutAlias :=
          !origUniq ||
          (!FTy.listHasRgn rg preTys && !FTy.listHasRgn rg postTys &&
           !tRet.hasRgn rg && !effHasRgn ctx rg teff)
        noEscape && noMutAlias && checkRegionsTm ctx (Γ ++ [tRet]) body
      | _ => false
    | _, _, _, _ => false
  | .mem op args body =>
    match inferSafeMem ctx Γ op args with
    | some t => checkRegionsTm ctx (Γ ++ [t]) body
    | none => false
  | .case args clauses body =>
    match inferAtoms Γ args with
    | some argTys =>
      let cRet := match clauses with
        | ⟨pats, cbody, _, _, _⟩ :: _ =>
          match checkPats ctx pats argTys with
          | some bs => (guessTmRet ctx (Γ ++ bs) cbody).getD .unit
          | none => .unit
        | [] => .never
      checkRegionsCaseClauses ctx Γ argTys clauses &&
      checkRegionsTm ctx (Γ ++ [cRet]) body
    | none => false
  | .caseTail args clauses =>
    match inferAtoms Γ args with
    | some argTys => checkRegionsCaseClauses ctx Γ argTys clauses
    | none => false
  | .repeat _ ops _ body =>
    let hasResumptive := ops.any fun (op, _) =>
      match ctx.op? op with
      | some opSig => opSig.resume.isSome
      | none => true
    (!hasResumptive || !FTy.listHasAnyRgn Γ) && checkRegionsTm ctx Γ body
  | .cellL _ _ thunk body =>
    match inferAtom Γ thunk with
    | some (.fn [.refL true rg _ _] tRet teff _ _) =>
      !envHasRgnExcept rg thunk Γ && !tRet.hasRgn rg && !effHasRgn ctx rg teff &&
      checkRegionsTm ctx (Γ ++ [tRet]) body
    | _ => false
  | .cellTailL _ _ thunk =>
    match inferAtom Γ thunk with
    | some (.fn [.refL true rg _ _] tRet teff _ _) =>
      !envHasRgnExcept rg thunk Γ && !tRet.hasRgn rg && !effHasRgn ctx rg teff
    | _ => false
  | .host _ _ _ => false
termination_by sizeOf tm

def checkRegionsCaseClauses (ctx : Ctx) (Γ : TEnv) (argTys : List FTy)
    (clauses : List Clause) : Bool :=
  match clauses with
  | [] => true
  | ⟨pats, cbody, _, _, _⟩ :: cs =>
    (match checkPats ctx pats argTys with
    | some bs => checkRegionsTm ctx (Γ ++ bs) cbody
    | none => false) &&
    checkRegionsCaseClauses ctx Γ argTys cs
termination_by sizeOf clauses

end

def checkRegionsFnClauses (ctx : Ctx) (sig : FnSig) : List Clause → Bool
  | [] => true
  | c :: cs =>
    (match checkPats ctx c.pats sig.params with
    | some bs => checkRegionsTm ctx (sig.params ++ sig.caps ++ bs) c.body
    | none => false) &&
    checkRegionsFnClauses ctx sig cs

/-- Complete decidable sequential validator: Layer 1 (`checkProgram`) + Layer 2A (`checkUseProgram`)
    + Layer 2B (`checkRegionsCtx` & `checkRegionsTm`). -/
def checkRegionsProgram (ctx : Ctx) (fuel : Nat) (p : Core.Program) : Bool :=
  checkUseProgram ctx fuel p &&
  checkRegionsCtx ctx &&
  (List.range p.fns.size).all (fun i =>
    match p.fns[i]?, ctx.fns[i]? with
    | some F, some sig => checkRegionsFnClauses ctx sig F.clauses
    | _, _ => false) &&
  checkRegionsTm ctx [] p.main

/-- Bundled static well-formedness of a `checkRegionsProgram`-accepted program (Layer 1 + Layer 2B). -/
structure ProgramRegionsOk (ctx : Ctx) (p : Core.Program) : Prop where
  prog : ProgramOk ctx p
  rgnCtx : ctx.RegionsOk
  fnsCheck : ∀ i (hi : i < p.fns.size) (hi' : i < ctx.fns.size),
      checkFn ctx p.fns[i] ctx.fns[i] = true
  fnsRgn : ∀ i (hi : i < p.fns.size) (hi' : i < ctx.fns.size),
      checkRegionsFnClauses ctx ctx.fns[i] p.fns[i].clauses = true
  mainCheck : checkTm ctx [] p.main ctx.mainRet ctx.mainEff = true
  mainRgn : checkRegionsTm ctx [] p.main = true

theorem checkRegionsProgram_ok {ctx : Ctx} {fuel : Nat} {p : Core.Program}
    (h : checkRegionsProgram ctx fuel p = true) :
    ProgramUseOk ctx fuel p ∧ ProgramRegionsOk ctx p := by
  simp only [checkRegionsProgram, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨huse, hrgnCtx⟩, hfnsRgn⟩, hmainRgn⟩
  have hpu := checkUseProgram_ok huse
  refine ⟨hpu, ⟨hpu.prog, checkRegionsCtx_sound hrgnCtx, hpu.fnsCheck, ?_, hpu.mainCheck, hmainRgn⟩⟩
  intro i hi hi'
  have h1 := hfnsRgn i (List.mem_range.mpr hi)
  simp only [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi'] at h1
  exact h1

/-! ## Region-Branded Runtime Typing (`ScopeId`, `RgnEnv`, `ScopeStore`, `HasValR`, `RValid`) -/

/-- Concrete runtime scope identity bound to a static region variable `rg : Rgn`. -/
inductive ScopeId where
  | lab (id : Nat)
  | cellRef (addr : Nat) (borrow : Nat) (uniq : Bool)
  deriving DecidableEq, Repr

/-- Per-activation mapping from static `Rgn` brands to live runtime `ScopeId`s. -/
abbrev RgnEnv := Rgn → Option ScopeId

namespace RgnEnv

/-- The empty region environment (no labels or cells in scope). -/
def empty : RgnEnv := fun _ => none

/-- Bind static region `rg` to concrete runtime scope `s`. -/
def set (R : RgnEnv) (rg : Rgn) (s : ScopeId) : RgnEnv :=
  fun r => if r == rg then some s else R r

/-- Region environment inside `Tm.lend`: binds fresh loan region `rg'` to `(a, b, uniq)`,
    and hides the parent region `rg` whenever lending from a mutable reference (`origUniq = true`). -/
def lend (R : RgnEnv) (origUniq uniq : Bool) (rg rg' : Rgn) (a b : Nat) : RgnEnv :=
  fun r =>
    if r == rg' then some (.cellRef a b uniq)
    else if origUniq && (r == rg) then none
    else R r

/-- Two region environments agree on every region satisfying `P`. -/
def AgreeOn (R1 R2 : RgnEnv) (P : Rgn → Prop) : Prop :=
  ∀ r, P r → R1 r = R2 r

theorem AgreeOn.symm {R1 R2 : RgnEnv} {P : Rgn → Prop} (h : R1.AgreeOn R2 P) : R2.AgreeOn R1 P :=
  fun r hr => (h r hr).symm

theorem AgreeOn.trans {R1 R2 R3 : RgnEnv} {P : Rgn → Prop}
    (h1 : R1.AgreeOn R2 P) (h2 : R2.AgreeOn R3 P) : R1.AgreeOn R3 P :=
  fun r hr => (h1 r hr).trans (h2 r hr)

theorem AgreeOn.mono {R1 R2 : RgnEnv} {P Q : Rgn → Prop}
    (h : R1.AgreeOn R2 Q) (hPQ : ∀ r, P r → Q r) : R1.AgreeOn R2 P :=
  fun r hr => h r (hPQ r hr)

theorem AgreeOn.refl (R : RgnEnv) (P : Rgn → Prop) : R.AgreeOn R P :=
  fun _ _ => rfl

theorem set_agreeOn {R : RgnEnv} {rg : Rgn} {s : ScopeId} {P : Rgn → Prop}
    (hnot : ¬ P rg) : (R.set rg s).AgreeOn R P := by
  intro r hr
  have hne : r ≠ rg := fun heq => hnot (heq ▸ hr)
  simp [set, hne]

theorem lend_agreeOn {R : RgnEnv} {origUniq uniq : Bool} {rg rg' : Rgn} {a b : Nat} {P : Rgn → Prop}
    (hnot' : ¬ P rg') (hnotOrig : origUniq = true → ¬ P rg) :
    (R.lend origUniq uniq rg rg' a b).AgreeOn R P := by
  intro r hr
  have hne' : r ≠ rg' := fun heq => hnot' (heq ▸ hr)
  simp only [lend, beq_eq_false_iff_ne.mpr hne', Bool.false_eq_true, ↓reduceIte]
  cases horig : origUniq with
  | false => simp
  | true =>
    have hne : r ≠ rg := fun heq => hnotOrig horig (heq ▸ hr)
    simp [hne]

end RgnEnv

/-- Permanent monotone assignment of enclosing `RgnEnv`s to every allocated label and cell:
    - `labelEnv id`: the `RgnEnv` active immediately below `Frame.label id`.
    - `cellEnv a`: the `RgnEnv` active immediately below `Frame.cell a`. -/
structure ScopeStore where
  labelEnv : Nat → RgnEnv
  cellEnv : Nat → RgnEnv

namespace ScopeStore

def empty : ScopeStore := ⟨fun _ => RgnEnv.empty, fun _ => RgnEnv.empty⟩

def addLabel (Ω : ScopeStore) (id : Nat) (R : RgnEnv) : ScopeStore :=
  { Ω with labelEnv := fun k => if k = id then R else Ω.labelEnv k }

def addCell (Ω : ScopeStore) (a : Nat) (R : RgnEnv) : ScopeStore :=
  { Ω with cellEnv := fun k => if k = a then R else Ω.cellEnv k }

/-- `Ω'` extends `Ω` relative to `S` if every already-allocated label and cell keeps its enclosing `RgnEnv`. -/
structure Extends (S : StoreTy) (Ω Ω' : ScopeStore) : Prop where
  labels : ∀ id t, S.labels id = some t → Ω'.labelEnv id = Ω.labelEnv id
  cells : ∀ a t, S.cells a = some t → Ω'.cellEnv a = Ω.cellEnv a

theorem Extends.refl (S : StoreTy) (Ω : ScopeStore) : Extends S Ω Ω :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Extends.trans {S1 S2 : StoreTy} {Ω1 Ω2 Ω3 : ScopeStore}
    (hextS : S1.Extends S2) (h1 : Extends S1 Ω1 Ω2) (h2 : Extends S2 Ω2 Ω3) :
    Extends S1 Ω1 Ω3 :=
  ⟨fun id t hl => (h2.labels id t (hextS.labels id t hl)).trans (h1.labels id t hl),
   fun a t hc => (h2.cells a t (hextS.cells a t hc)).trans (h1.cells a t hc)⟩

theorem extends_addLabel {S : StoreTy} {Ω : ScopeStore} {id : Nat} {R : RgnEnv}
    (hfresh : S.labels id = none) : Extends S Ω (Ω.addLabel id R) := by
  refine ⟨fun k t hk => ?_, fun _ _ _ => rfl⟩
  simp only [addLabel]
  split
  · next heq => subst heq; rw [hfresh] at hk; cases hk
  · rfl

theorem extends_addCell {S : StoreTy} {Ω : ScopeStore} {a : Nat} {R : RgnEnv}
    (hfresh : S.cells a = none) : Extends S Ω (Ω.addCell a R) := by
  refine ⟨fun _ _ _ => rfl, fun k t hk => ?_⟩
  simp only [addCell]
  split
  · next heq => subst heq; rw [hfresh] at hk; cases hk
  · rfl

end ScopeStore

mutual

/-- Region-branded runtime value typing: strengthens `HasVal` by pinning every `.label id` and
    `.ref a b path` to its owning static region `rg` in `R` and ensuring agreement with the
    enclosing `ScopeStore` context `Ω`. -/
inductive HasValR (ctx : Ctx) (S : StoreTy) (Ω : ScopeStore) : RgnEnv → Value → FTy → Prop where
  | int {R : RgnEnv} (n : Int) : HasValR ctx S Ω R (.int n) .int
  | unit {R : RgnEnv} : HasValR ctx S Ω R (.data 0 []) .unit
  | data {R : RgnEnv} {tag id : Nat} {vs : List Value} {fields : List FTy} :
      ctx.ctorByTag tag = some (id, fields) →
      HasValsR ctx S Ω R vs fields →
      HasValR ctx S Ω R (.data tag vs) (.data id)
  | clo {R : RgnEnv} {fn : Nat} {caps : List Value} {sig : FnSig} :
      ctx.fn? fn = some sig →
      HasValsR ctx S Ω RgnEnv.empty caps sig.caps →
      HasValR ctx S Ω R (.clo fn caps) (.fn sig.params sig.ret sig.eff sig.use sig.threadSafe)
  | cont {R : RgnEnv} {id : Nat} {argTy retTy : FTy} {eff : Row} {u : UseClass} :
      S.conts id = some (argTy, retTy, eff, u) →
      HasValR ctx S Ω R (.cont id) (.fn [argTy] retTy eff u false)
  | label {R : RgnEnv} {id : Nat} {rg : Rgn} {τ : FTy} :
      S.labels id = some τ →
      R rg = some (.lab id) →
      R.AgreeOn (Ω.labelEnv id) (fun r => τ.hasRgn r = true) →
      HasValR ctx S Ω R (.label id) (.label rg τ)
  | ref {R : RgnEnv} {a b : Nat} {path : List PathStep} {uniq : Bool} {rg : Rgn} {cellTy t : FTy} :
      S.cells a = some cellTy →
      partTy ctx cellTy path = some t →
      (∀ s ∈ path, s.tag = none) →
      R rg = some (.cellRef a b uniq) →
      R.AgreeOn (Ω.cellEnv a) (fun r => t.hasRgn r = true) →
      HasValR ctx S Ω R (.ref a b path) (.ref uniq rg t)
  | refL {R : RgnEnv} {base off b : Nat} {uniq : Bool} {rg : Rgn} {l : Laid} {cellTy : FTy}
      {fpath : List Nat} {lay : Lay} {t : FTy} :
      S.laid base = some (l, cellTy) →
      checkLaid ctx l cellTy = true →
      followLay ctx l.lay cellTy fpath = some (off, lay, t) →
      R rg = some (.cellRef base b uniq) →
      HasValR ctx S Ω R (.ref (base + off) b []) (.refL uniq rg lay t)

inductive HasValsR (ctx : Ctx) (S : StoreTy) (Ω : ScopeStore) :
    RgnEnv → List Value → List FTy → Prop where
  | nil {R : RgnEnv} : HasValsR ctx S Ω R [] []
  | cons {R : RgnEnv} {v : Value} {vs : List Value} {t : FTy} {ts : List FTy} :
      HasValR ctx S Ω R v t → HasValsR ctx S Ω R vs ts →
      HasValsR ctx S Ω R (v :: vs) (t :: ts)

end

mutual

theorem HasValR.toHasVal {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv} :
    ∀ {v : Value} {t : FTy}, HasValR ctx S Ω R v t → HasVal ctx S v t
  | _, _, .int n => .int n
  | _, _, .unit => .unit
  | _, _, .data hctor hvs => .data hctor hvs.toHasVals
  | _, _, .clo hfn hcaps => .clo hfn hcaps.toHasVals
  | _, _, .cont hc => .cont hc
  | _, _, .label hl _ _ => .label hl
  | _, _, .ref hc hp hn _ _ => .ref hc hp hn
  | _, _, .refL hl hcl hfol _ => .refL hl hcl hfol

theorem HasValsR.toHasVals {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv} :
    ∀ {vs : List Value} {ts : List FTy}, HasValsR ctx S Ω R vs ts → HasVals ctx S vs ts
  | _, _, .nil => .nil
  | _, _, .cons hv hvs => .cons hv.toHasVal hvs.toHasVals

end

mutual

theorem HasValR.mono {ctx : Ctx} {S S' : StoreTy} {Ω Ω' : ScopeStore}
    (hextS : S.Extends S') (hextΩ : Ω.Extends S Ω') {R : RgnEnv} :
    ∀ {v : Value} {t : FTy}, HasValR ctx S Ω R v t → HasValR ctx S' Ω' R v t
  | _, _, .int n => .int n
  | _, _, .unit => .unit
  | _, _, .data hctor hvs => .data hctor (hvs.mono hextS hextΩ)
  | _, _, .clo hfn hcaps => .clo hfn (hcaps.mono hextS hextΩ)
  | _, _, .cont hc => .cont (hextS.conts _ _ hc)
  | _, _, .label hl hR hag =>
      .label (hextS.labels _ _ hl) hR (by rw [hextΩ.labels _ _ hl]; exact hag)
  | _, _, .ref hc hp hn hR hag =>
      .ref (hextS.cells _ _ hc) hp hn hR (by rw [hextΩ.cells _ _ hc]; exact hag)
  | _, _, .refL hl hcl hfol hR =>
      .refL (hextS.laid _ _ hl) hcl hfol hR

theorem HasValsR.mono {ctx : Ctx} {S S' : StoreTy} {Ω Ω' : ScopeStore}
    (hextS : S.Extends S') (hextΩ : Ω.Extends S Ω') {R : RgnEnv} :
    ∀ {vs : List Value} {ts : List FTy}, HasValsR ctx S Ω R vs ts → HasValsR ctx S' Ω' R vs ts
  | _, _, .nil => .nil
  | _, _, .cons hv hvs => .cons (hv.mono hextS hextΩ) (hvs.mono hextS hextΩ)

end

mutual

/-- Values typed in `RgnEnv.empty` contain zero labels and zero references, so they weaken
    unconditionally to ANY `R'`. -/
theorem HasValR.of_empty {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} (R' : RgnEnv) :
    ∀ {v : Value} {t : FTy}, HasValR ctx S Ω RgnEnv.empty v t → HasValR ctx S Ω R' v t
  | _, _, .int n => .int n
  | _, _, .unit => .unit
  | _, _, .data hctor hvs => .data hctor (hvs.of_empty R')
  | _, _, .clo hfn hcaps => .clo hfn hcaps
  | _, _, .cont hc => .cont hc
  | _, _, .label _ hR _ => by cases hR
  | _, _, .ref _ _ _ hR _ => by cases hR
  | _, _, .refL _ _ _ hR => by cases hR

theorem HasValsR.of_empty {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} (R' : RgnEnv) :
    ∀ {vs : List Value} {ts : List FTy}, HasValsR ctx S Ω RgnEnv.empty vs ts → HasValsR ctx S Ω R' vs ts
  | _, _, .nil => .nil
  | _, _, .cons hv hvs => .cons (hv.of_empty R') (hvs.of_empty R')

end

mutual

/-- Core region-congruence lemma: if `R1` and `R2` agree on all regions appearing in `t`,
    then `HasValR ctx S Ω R1 v t → HasValR ctx S Ω R2 v t`. -/
theorem HasValR.congr {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore}
    (hctx : ctx.Ok) (hrgn : ctx.RegionsOk) {R1 R2 : RgnEnv} :
    ∀ {v : Value} {t : FTy},
      HasValR ctx S Ω R1 v t →
      R1.AgreeOn R2 (fun r => t.hasRgn r = true) →
      HasValR ctx S Ω R2 v t
  | _, _, .int n, _ => .int n
  | _, _, .unit, _ => .unit
  | _, _, .data (fields := fields) hctor hvs, _ => by
    obtain ⟨d, hd, hmem⟩ := hctx.ctorByTag_sound _ _ _ hctor
    refine .data hctor (hvs.congr hctx hrgn fun r hr => ?_)
    have hno : FTy.listHasAnyRgn fields = false := by
      have hgen : ∀ (fs : List FTy), (∀ ft ∈ fs, ft.hasAnyRgn = false) → FTy.listHasAnyRgn fs = false := by
        intro fs hf
        induction fs with
        | nil => rfl
        | cons x xs ih =>
          simp [FTy.listHasAnyRgn, hf x (List.Mem.head _), ih (fun y hy => hf y (List.Mem.tail _ hy))]
      exact hgen fields (fun ft hft => hrgn.dataNoRgn _ d _ ft hd hmem hft)
    dsimp only at hr
    rw [FTy.listHasRgn_false_of_listHasAnyRgn_false hno r] at hr
    cases hr
  | _, _, .clo hfn hcaps, _ => .clo hfn hcaps
  | _, _, .cont hc, _ => .cont hc
  | _, _, .label hl hR hag, h12 => by
    rename_i id rg τ
    have hrg : R1 rg = R2 rg := h12 rg (by simp [FTy.hasRgn])
    refine .label hl (hrg ▸ hR) (RgnEnv.AgreeOn.trans ?_ hag)
    exact (h12.mono (fun r hr => by simp [FTy.hasRgn, hr])).symm
  | _, _, .ref hc hp hn hR hag, h12 => by
    rename_i a b path uniq rg cellTy inner
    have hrg : R1 rg = R2 rg := h12 rg (by simp [FTy.hasRgn])
    refine .ref hc hp hn (hrg ▸ hR) (RgnEnv.AgreeOn.trans ?_ hag)
    exact (h12.mono (fun r hr => by simp [FTy.hasRgn, hr])).symm
  | _, _, .refL hl hcl hfol hR, h12 => by
    rename_i base off b uniq rg l cellTy fpath lay inner
    have hrg : R1 rg = R2 rg := h12 rg (by simp [FTy.hasRgn])
    exact .refL hl hcl hfol (hrg ▸ hR)

theorem HasValsR.congr {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore}
    (hctx : ctx.Ok) (hrgn : ctx.RegionsOk) {R1 R2 : RgnEnv} :
    ∀ {vs : List Value} {ts : List FTy},
      HasValsR ctx S Ω R1 vs ts →
      R1.AgreeOn R2 (fun r => FTy.listHasRgn r ts = true) →
      HasValsR ctx S Ω R2 vs ts
  | _, _, .nil, _ => .nil
  | _, _, .cons hv hvs, h12 =>
      .cons (hv.congr hctx hrgn (h12.mono (fun r hr => by simp [FTy.listHasRgn, hr])))
        (hvs.congr hctx hrgn (h12.mono (fun r hr => by simp [FTy.listHasRgn, hr])))

end

theorem HasValR.to_empty_of_noRgn {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore}
    (hctx : ctx.Ok) (hrgn : ctx.RegionsOk) {R : RgnEnv} {v : Value} {t : FTy}
    (hv : HasValR ctx S Ω R v t) (hno : t.hasAnyRgn = false) :
    HasValR ctx S Ω RgnEnv.empty v t :=
  hv.congr hctx hrgn (fun r hr => by dsimp only at hr; rw [FTy.hasRgn_false_of_hasAnyRgn_false hno r] at hr; cases hr)

theorem HasValsR.to_empty_of_noRgn {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore}
    (hctx : ctx.Ok) (hrgn : ctx.RegionsOk) {R : RgnEnv} {vs : List Value} {ts : List FTy}
    (hvs : HasValsR ctx S Ω R vs ts) (hno : FTy.listHasAnyRgn ts = false) :
    HasValsR ctx S Ω RgnEnv.empty vs ts :=
  hvs.congr hctx hrgn (fun r hr => by dsimp only at hr; rw [FTy.listHasRgn_false_of_listHasAnyRgn_false hno r] at hr; cases hr)

theorem HasValsR.length_eq {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv} :
    ∀ {vs : List Value} {ts : List FTy}, HasValsR ctx S Ω R vs ts → vs.length = ts.length
  | _, _, .nil => rfl
  | _, _, .cons _ hvs => congrArg Nat.succ hvs.length_eq

theorem HasValsR.append {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv} :
    ∀ {vs1 vs2 : List Value} {ts1 ts2 : List FTy},
      HasValsR ctx S Ω R vs1 ts1 → HasValsR ctx S Ω R vs2 ts2 →
      HasValsR ctx S Ω R (vs1 ++ vs2) (ts1 ++ ts2)
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons hv h1, h2 => .cons hv (h1.append h2)

theorem HasValsR.getElem? {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv} :
    ∀ {vs : List Value} {ts : List FTy} {i : Nat} {t : FTy},
      HasValsR ctx S Ω R vs ts → ts[i]? = some t →
      ∃ v, vs[i]? = some v ∧ HasValR ctx S Ω R v t
  | _, _, _, _, .nil, h => by simp at h
  | v :: _, _ :: _, 0, _, .cons hv _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨v, rfl, hv⟩
  | _ :: _, _ :: _, i + 1, _, .cons _ hvs, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨v, hv, hvt⟩ := hvs.getElem? h
    exact ⟨v, by simp [hv], hvt⟩

theorem HasValsR.getElem?_both {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv} :
    ∀ {vs : List Value} {ts : List FTy} {i : Nat} {v : Value} {t : FTy},
      HasValsR ctx S Ω R vs ts → vs[i]? = some v → ts[i]? = some t →
      HasValR ctx S Ω R v t
  | _, _, _, _, _, .nil, h, _ => by simp at h
  | _ :: _, _ :: _, 0, _, _, .cons hv _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2; exact hv
  | _ :: _, _ :: _, i + 1, _, _, .cons _ hvs, h1, h2 =>
    hvs.getElem?_both (by simpa using h1) (by simpa using h2)

theorem HasValsR.set {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv} :
    ∀ {vs : List Value} {ts : List FTy} {i : Nat} {v : Value} {t : FTy},
      HasValsR ctx S Ω R vs ts → ts[i]? = some t → HasValR ctx S Ω R v t →
      HasValsR ctx S Ω R (vs.set i v) ts
  | _, _, _, _, _, .nil, h, _ => by simp at h
  | _ :: _, _ :: _, 0, _, _, .cons _ hvs, h, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact .cons hv hvs
  | _ :: _, _ :: _, i + 1, _, _, .cons hv0 hvs, h, hv =>
    .cons hv0 (hvs.set (by simpa using h) hv)

mutual

/-- Every `.label id` occurring in a `HasValR`-typed value is mapped by `R`. -/
theorem HasValR.labels_in_R {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv} :
    ∀ {v : Value} {t : FTy},
      HasValR ctx S Ω R v t →
      ∀ id ∈ valLabels v, ∃ rg, R rg = some (.lab id)
  | _, _, .int _, _, h => nomatch h
  | _, _, .unit, _, h => by simp [valLabels, valsLabels] at h
  | _, _, .data _ hvs, id, h => hvs.labels_in_R id h
  | _, _, .clo _ hcaps, id, h => by
    obtain ⟨rg, hR⟩ := hcaps.labels_in_R id h
    cases hR
  | _, _, .cont _, _, h => nomatch h
  | _, _, .label _ hR _, id, h => by
    simp only [valLabels, List.mem_singleton] at h
    subst h; exact ⟨_, hR⟩
  | _, _, .ref _ _ _ _ _, _, h => nomatch h
  | _, _, .refL _ _ _ _, _, h => nomatch h

theorem HasValsR.labels_in_R {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv} :
    ∀ {vs : List Value} {ts : List FTy},
      HasValsR ctx S Ω R vs ts →
      ∀ id ∈ valsLabels vs, ∃ rg, R rg = some (.lab id)
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons hv hvs, id, h => by
    simp only [valsLabels, List.mem_append] at h
    rcases h with h1 | h2
    · exact hv.labels_in_R id h1
    · exact hvs.labels_in_R id h2

end

/-- Every `.ref a b _` occurring in a `HasValR`-typed value is mapped by `R`
    (either directly for unlaid cells, or via its enclosing laid-out block base + field offset). -/
def RefInR (ctx : Ctx) (S : StoreTy) (R : RgnEnv) (a b : Nat) : Prop :=
  (∃ rg u, R rg = some (.cellRef a b u)) ∨
  (∃ base off l cellTy fpath lay t rg u,
    a = base + off ∧ S.laid base = some (l, cellTy) ∧
    checkLaid ctx l cellTy = true ∧
    followLay ctx l.lay cellTy fpath = some (off, lay, t) ∧
    R rg = some (.cellRef base b u))

mutual

/-- Every `.ref a b _` occurring in a `HasValR`-typed value is accounted for by `RefInR`. -/
theorem HasValR.refs_in_R {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv} :
    ∀ {v : Value} {t : FTy},
      HasValR ctx S Ω R v t →
      ∀ a b, (a, b) ∈ valRefs v → RefInR ctx S R a b
  | _, _, .int _, _, _, h => nomatch h
  | _, _, .unit, _, _, h => by simp [valRefs, valsRefs] at h
  | _, _, .data _ hvs, a, b, h => hvs.refs_in_R a b h
  | _, _, .clo _ hcaps, a, b, h => by
    rcases hcaps.refs_in_R a b h with ⟨_, _, hR⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hR⟩ <;> cases hR
  | _, _, .cont _, _, _, h => nomatch h
  | _, _, .label _ _ _, _, _, h => nomatch h
  | _, _, .ref _ _ _ hR _, a, b, h => by
    simp only [valRefs, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact Or.inl ⟨_, _, hR⟩
  | _, _, .refL hl hcl hfol hR, a, b, h => by
    simp only [valRefs, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact Or.inr ⟨_, _, _, _, _, _, _, _, _, rfl, hl, hcl, hfol, hR⟩

theorem HasValsR.refs_in_R {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv} :
    ∀ {vs : List Value} {ts : List FTy},
      HasValsR ctx S Ω R vs ts →
      ∀ a b, (a, b) ∈ valsRefs vs → RefInR ctx S R a b
  | _, _, .nil, _, _, h => nomatch h
  | _, _, .cons hv hvs, a, b, h => by
    simp only [valsRefs, List.mem_append] at h
    rcases h with h1 | h2
    · exact hv.refs_in_R a b h1
    · exact hvs.refs_in_R a b h2

end

/-! ## `RValid`: Stack Liveness and Borrow Discipline for `RgnEnv` -/

/-- `RValid R stack`: every runtime resource mapped by `R` is live on `stack`,
    and every active borrow on `stack` is respected by `R`. -/
structure RValid (R : RgnEnv) (stack : List Frame) : Prop where
  labelsLive : ∀ rg id, R rg = some (.lab id) → id ∈ stackLiveLabels stack
  cellsLive : ∀ rg a b u, R rg = some (.cellRef a b u) → a ∈ stackLiveCells stack
  exclIso : ∀ a bLoan, (activeLends stack).find? (fun e => e.2.1 == a) = some (true, a, bLoan) →
      ∀ rg b u, R rg = some (.cellRef a b u) → b = bLoan
  sharedNoMut : ∀ a bLoan, (activeLends stack).find? (fun e => e.2.1 == a) = some (false, a, bLoan) →
      ∀ rg b u, R rg = some (.cellRef a b u) → u = false
  mutUnique : ∀ rg1 rg2 a b1 b2 u2,
      R rg1 = some (.cellRef a b1 true) →
      R rg2 = some (.cellRef a b2 u2) →
      rg1 = rg2

theorem RValid.empty (stack : List Frame) : RValid RgnEnv.empty stack :=
  ⟨(fun _ _ h => nomatch h),
   (fun _ _ _ _ h => nomatch h),
   (fun _ _ _ _ _ _ h => nomatch h),
   (fun _ _ _ _ _ _ h => nomatch h),
   (fun _ _ _ _ _ _ h _ => nomatch h)⟩

theorem RValid.pushNonScope {R : RgnEnv} {fr : Frame} {stack : List Frame}
    (hl : stackLiveLabels (fr :: stack) = stackLiveLabels stack)
    (hc : stackLiveCells (fr :: stack) = stackLiveCells stack)
    (ha : activeLends (fr :: stack) = activeLends stack)
    (h : RValid R stack) : RValid R (fr :: stack) :=
  ⟨fun rg id hR => by rw [hl]; exact h.labelsLive rg id hR,
   fun rg a b u hR => by rw [hc]; exact h.cellsLive rg a b u hR,
   fun a bLoan hf rg b u hR => by rw [ha] at hf; exact h.exclIso a bLoan hf rg b u hR,
   fun a bLoan hf rg b u hR => by rw [ha] at hf; exact h.sharedNoMut a bLoan hf rg b u hR,
   h.mutUnique⟩

theorem RValid.pushLabel {R : RgnEnv} {rg : Rgn} {id : Nat} {stack : List Frame}
    (h : RValid R stack) : RValid (R.set rg (.lab id)) (.label id :: stack) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r id' hR
    simp only [RgnEnv.set] at hR
    split at hR
    · cases hR; exact List.Mem.head _
    · exact List.Mem.tail _ (h.labelsLive r id' hR)
  · intro r a b u hR
    simp only [RgnEnv.set] at hR
    split at hR
    · cases hR
    · exact h.cellsLive r a b u hR
  · intro a bLoan hf r b u hR
    simp only [RgnEnv.set] at hR
    split at hR
    · cases hR
    · exact h.exclIso a bLoan hf r b u hR
  · intro a bLoan hf r b u hR
    simp only [RgnEnv.set] at hR
    split at hR
    · cases hR
    · exact h.sharedNoMut a bLoan hf r b u hR
  · intro r1 r2 a b1 b2 u2 h1 h2
    simp only [RgnEnv.set] at h1 h2
    split at h1
    · cases h1
    · split at h2
      · cases h2
      · exact h.mutUnique r1 r2 a b1 b2 u2 h1 h2

theorem RValid.pushLabelSame {R : RgnEnv} {id : Nat} {stack : List Frame}
    (h : RValid R stack) : RValid R (.label id :: stack) :=
  ⟨fun rg id' hR => List.Mem.tail _ (h.labelsLive rg id' hR),
   h.cellsLive, h.exclIso, h.sharedNoMut, h.mutUnique⟩

theorem RValid.pushCell {R : RgnEnv} {rg : Rgn} {a : Nat} {stack : List Frame}
    (hfresh : a ∉ stackLiveCells stack)
    (hlends : ∀ u a' b', (u, a', b') ∈ activeLends stack → a' ∈ stackLiveCells stack)
    (h : RValid R stack) :
    RValid (R.set rg (.cellRef a 0 true)) (.cell a :: stack) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r id hR
    simp only [RgnEnv.set] at hR
    split at hR
    · cases hR
    · exact h.labelsLive r id hR
  · intro r a' b u hR
    simp only [RgnEnv.set] at hR
    split at hR
    · cases hR; exact List.Mem.head _
    · exact List.Mem.tail _ (h.cellsLive r a' b u hR)
  · intro a' bLoan hf r b u hR
    simp only [activeLends] at hf
    have hmemL := List.mem_of_find?_eq_some hf
    have ha'In : a' ∈ stackLiveCells stack := hlends true a' bLoan hmemL
    simp only [RgnEnv.set] at hR
    split at hR
    · cases hR; exact absurd ha'In hfresh
    · exact h.exclIso a' bLoan hf r b u hR
  · intro a' bLoan hf r b u hR
    simp only [activeLends] at hf
    have hmemL := List.mem_of_find?_eq_some hf
    have ha'In : a' ∈ stackLiveCells stack := hlends false a' bLoan hmemL
    simp only [RgnEnv.set] at hR
    split at hR
    · cases hR; exact absurd ha'In hfresh
    · exact h.sharedNoMut a' bLoan hf r b u hR
  · intro r1 r2 a' b1 b2 u2 h1 h2
    simp only [RgnEnv.set] at h1 h2
    split at h1
    · next heq1 =>
      cases h1
      split at h2
      · next heq2 => exact (beq_iff_eq.mp heq1).trans (beq_iff_eq.mp heq2).symm
      · exact absurd (h.cellsLive r2 a b2 u2 h2) hfresh
    · split at h2
      · cases h2; exact absurd (h.cellsLive r1 a b1 true h1) hfresh
      · exact h.mutUnique r1 r2 a' b1 b2 u2 h1 h2

theorem RValid.pushLend {R : RgnEnv} {origUniq uniq : Bool} {rg rg' : Rgn} {a b0 bNew : Nat}
    {stack : List Frame}
    (hparent : R rg = some (.cellRef a b0 origUniq))
    (huniq : uniq = true → origUniq = true)
    (h : RValid R stack) :
    RValid (R.lend origUniq uniq rg rg' a bNew) (.lend uniq a bNew :: stack) := by
  have haLive : a ∈ stackLiveCells stack := h.cellsLive rg a b0 origUniq hparent
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r id hR
    simp only [RgnEnv.lend] at hR
    split at hR
    · cases hR
    · split at hR
      · cases hR
      · exact h.labelsLive r id hR
  · intro r a' b u hR
    simp only [RgnEnv.lend] at hR
    split at hR
    · cases hR; exact haLive
    · split at hR
      · cases hR
      · exact h.cellsLive r a' b u hR
  · intro a' bLoan hf r b u hR
    simp only [activeLends, List.find?_cons] at hf
    by_cases haEq : a = a'
    · subst haEq
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hf
      rcases hf with ⟨rfl, _, rfl⟩
      have horig : origUniq = true := huniq rfl
      simp only [RgnEnv.lend] at hR
      split at hR
      · cases hR; rfl
      · next hne' =>
        split at hR
        · cases hR
        · next hne =>
          have hrrg : r = rg := (h.mutUnique rg r a b0 b u (horig ▸ hparent) hR).symm
          subst hrrg
          simp [horig] at hne
    · have hneB : (a == a') = false := beq_eq_false_iff_ne.mpr haEq
      simp only [hneB] at hf
      simp only [RgnEnv.lend] at hR
      split at hR
      · cases hR; exact absurd rfl haEq
      · split at hR
        · cases hR
        · exact h.exclIso a' bLoan hf r b u hR
  · intro a' bLoan hf r b u hR
    simp only [activeLends, List.find?_cons] at hf
    by_cases haEq : a = a'
    · subst haEq
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hf
      rcases hf with ⟨rfl, _, rfl⟩
      simp only [RgnEnv.lend] at hR
      split at hR
      · cases hR; rfl
      · split at hR
        · cases hR
        · next hnot =>
          cases horig : origUniq with
          | true =>
            have hrrg : r = rg := (h.mutUnique rg r a b0 b u (horig ▸ hparent) hR).symm
            subst hrrg
            simp [horig] at hnot
          | false =>
            cases hu : u with
            | false => rfl
            | true =>
              rw [hu] at hR
              have hrrg : r = rg := h.mutUnique r rg a b b0 false hR (horig ▸ hparent)
              subst hrrg
              rw [horig] at hparent
              rw [hparent] at hR
              cases hR
    · have hneB : (a == a') = false := beq_eq_false_iff_ne.mpr haEq
      simp only [hneB] at hf
      simp only [RgnEnv.lend] at hR
      split at hR
      · cases hR; exact absurd rfl haEq
      · split at hR
        · cases hR
        · exact h.sharedNoMut a' bLoan hf r b u hR
  · intro r1 r2 a' b1 b2 u2 h1 h2
    simp only [RgnEnv.lend] at h1 h2
    split at h1
    · next heq1 =>
      cases h1
      have horig : origUniq = true := huniq rfl
      split at h2
      · next heq2 => exact (beq_iff_eq.mp heq1).trans (beq_iff_eq.mp heq2).symm
      · split at h2
        · cases h2
        · next hnot =>
          have hrrg : r2 = rg := (h.mutUnique rg r2 a b0 b2 u2 (horig ▸ hparent) h2).symm
          subst hrrg
          simp [horig] at hnot
    · split at h1
      · cases h1
      · next hnot1 =>
        split at h2
        · cases h2
          cases horig : origUniq with
          | true =>
            have hrrg : r1 = rg := (h.mutUnique rg r1 a b0 b1 true (horig ▸ hparent) h1).symm
            subst hrrg
            simp [horig] at hnot1
          | false =>
            have hrrg : r1 = rg := h.mutUnique r1 rg a b1 b0 false h1 (horig ▸ hparent)
            subst hrrg
            rw [horig] at hparent
            rw [hparent] at h1
            cases h1
        · split at h2
          · cases h2
          · exact h.mutUnique r1 r2 a' b1 b2 u2 h1 h2

/-! ## `CellsUnique` and `CellsMatchStore` -/

/-- Every `Frame.cell a` across `stack` and live `conts` is strictly below its arena bound
    (`a < cellsBound` for unlaid cells `< memBase`, `a < memBound` for laid-out cells `≥ memBase`)
    and unique (`Nodup`). -/
structure CellsUnique (stack : List Frame) (conts : Conts Frame) (cellsBound memBound : Nat) : Prop where
  allBelow : ∀ a ∈ stackLiveCells stack ++ contsLiveCells conts,
    (a < memBase → a < cellsBound) ∧ (memBase ≤ a → a < memBound)
  nodup : (stackLiveCells stack ++ contsLiveCells conts).Nodup

theorem CellsUnique.stack_nodup {stack : List Frame} {conts : Conts Frame} {cb mb : Nat}
    (h : CellsUnique stack conts cb mb) : (stackLiveCells stack).Nodup :=
  (List.nodup_append.mp h.nodup).1

theorem CellsUnique.cont_nodup {stack : List Frame} {conts : Conts Frame} {cb mb : Nat}
    (h : CellsUnique stack conts cb mb) {cid : Nat} {seg : List Frame}
    (hget : conts[cid]? = some (some seg)) : (stackLiveCells seg).Nodup := by
  have hcn : (contsLiveCells conts).Nodup := (List.nodup_append.mp h.nodup).2.1
  have hgen : ∀ {cs : Conts Frame} {k : Nat} {s : List Frame},
      (contsLiveCells cs).Nodup → cs[k]? = some (some s) → (stackLiveCells s).Nodup := by
    intro cs
    induction cs with
    | nil => intro _ _ _ hg; simp at hg
    | cons c rest ih =>
      intro k s hnd hg
      cases c with
      | none =>
        cases k with
        | zero => simp at hg
        | succ k' => exact ih hnd (by simpa using hg)
      | some s0 =>
        have hsp := List.nodup_append.mp hnd
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
          subst hg; exact hsp.1
        | succ k' => exact ih hsp.2.1 (by simpa using hg)
  exact hgen hcn hget

theorem takeCont_cells_perm :
    ∀ {cs : Conts Frame} {id : Nat} {seg : List Frame} {cs' : Conts Frame},
      takeCont cs id = some (seg, cs') →
      (contsLiveCells cs).Perm (stackLiveCells seg ++ contsLiveCells cs')
  | [], _, _, _, h => by simp [takeCont] at h
  | c :: cs, 0, seg, cs', h => by
    simp only [takeCont] at h
    cases c with
    | none => cases h
    | some s =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [contsLiveCells]
  | c :: cs, id + 1, seg, cs', h => by
    simp only [takeCont] at h
    cases ht : takeCont cs id with
    | none => rw [ht] at h; cases h
    | some res =>
      rcases res with ⟨x, rest⟩
      rw [ht] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := takeCont_cells_perm ht
      cases c with
      | none => simpa [contsLiveCells] using ih
      | some s =>
        simp only [contsLiveCells]
        have h1 : (stackLiveCells s ++ contsLiveCells cs).Perm
            (stackLiveCells s ++ (stackLiveCells x ++ contsLiveCells rest)) :=
          List.Perm.append_left _ ih
        have h2 : (stackLiveCells s ++ (stackLiveCells x ++ contsLiveCells rest)).Perm
            ((stackLiveCells x ++ stackLiveCells s) ++ contsLiveCells rest) := by
          rw [← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
        have h3 : ((stackLiveCells x ++ stackLiveCells s) ++ contsLiveCells rest).Perm
            (stackLiveCells x ++ (stackLiveCells s ++ contsLiveCells rest)) := by
          rw [List.append_assoc]
        exact h1.trans (h2.trans h3)

theorem CellsUnique.pushNonCell {fr : Frame} {stack : List Frame} {conts : Conts Frame} {cb mb : Nat}
    (hnc : stackLiveCells (fr :: stack) = stackLiveCells stack)
    (h : CellsUnique stack conts cb mb) :
    CellsUnique (fr :: stack) conts cb mb :=
  ⟨by rw [hnc]; exact h.allBelow, by rw [hnc]; exact h.nodup⟩

theorem CellsUnique.pop {fr : Frame} {stack : List Frame} {conts : Conts Frame} {cb mb : Nat}
    (h : CellsUnique (fr :: stack) conts cb mb) :
    CellsUnique stack conts cb mb := by
  cases fr with
  | cell a =>
    have hbelow := h.allBelow
    have hnodup := h.nodup
    simp only [stackLiveCells, List.cons_append] at hbelow hnodup
    exact ⟨fun x hx => hbelow x (List.mem_cons_of_mem a hx), (List.nodup_cons.mp hnodup).2⟩
  | call _ _ | handler _ _ | label _ | guard _ _ | lend _ _ _ | yield _ | exit _ _ | loop _ _ _ _ =>
    exact ⟨h.allBelow, h.nodup⟩

theorem CellsUnique.pushFreshCell {stack : List Frame} {conts : Conts Frame} {cb mb : Nat}
    (hcb : cb < memBase)
    (h : CellsUnique stack conts cb mb) :
    CellsUnique (.cell cb :: stack) conts (cb + 1) mb := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [stackLiveCells, List.cons_append] at hx
    cases hx with
    | head => exact ⟨fun _ => Nat.lt_succ_self cb, fun hge => absurd hcb (Nat.not_lt.mpr hge)⟩
    | tail _ hx' =>
      have ⟨h1, h2⟩ := h.allBelow x hx'
      exact ⟨fun hlt => Nat.lt_succ_of_lt (h1 hlt), h2⟩
  · simp only [stackLiveCells, List.cons_append, List.nodup_cons]
    refine ⟨?_, h.nodup⟩
    intro hm
    exact Nat.lt_irrefl cb ((h.allBelow cb hm).1 hcb)

theorem CellsUnique.pushFreshLaid {stack : List Frame} {conts : Conts Frame} {cb mb mb' a : Nat}
    (hge : memBase ≤ a) (hfresh : mb ≤ a) (hlt : a < mb')
    (h : CellsUnique stack conts cb mb) :
    CellsUnique (.cell a :: stack) conts cb mb' := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [stackLiveCells, List.cons_append] at hx
    cases hx with
    | head => exact ⟨fun hlt' => absurd hge (Nat.not_le.mpr hlt'), fun _ => hlt⟩
    | tail _ hx' =>
      have ⟨h1, h2⟩ := h.allBelow x hx'
      exact ⟨h1, fun hge' => Nat.lt_of_lt_of_le (h2 hge') (by omega)⟩
  · simp only [stackLiveCells, List.cons_append, List.nodup_cons]
    refine ⟨?_, h.nodup⟩
    intro hm
    have := (h.allBelow a hm).2 hge
    omega

theorem CellsUnique.moveToCont {above below : List Frame} {fr : Frame}
    {id : Nat} {h : Handler} {ρ : Env} {body : Tm}
    {conts : Conts Frame} {cb mb : Nat}
    (hnc : stackLiveCells [fr] = [])
    (hcu : CellsUnique (above ++ fr :: below) conts cb mb) :
    CellsUnique below (conts ++ [some (.call ρ body :: above ++ [.handler id h])]) cb mb := by
  have hfr : stackLiveCells (fr :: below) = stackLiveCells below := by
    cases fr <;> simp [stackLiveCells] at hnc ⊢
  have hperm :
      (stackLiveCells below ++ contsLiveCells (conts ++ [some (.call ρ body :: above ++ [.handler id h])])).Perm
      (stackLiveCells (above ++ fr :: below) ++ contsLiveCells conts) := by
    rw [contsLiveCells_append_some]
    have hs1 : stackLiveCells (.call ρ body :: above ++ [.handler id h]) = stackLiveCells above := by
      simp [stackLiveCells, stackLiveCells_append]
    have hs2 : stackLiveCells (above ++ fr :: below) = stackLiveCells above ++ stackLiveCells below := by
      rw [stackLiveCells_append, hfr]
    rw [hs1, hs2]
    have h1 : (stackLiveCells below ++ (contsLiveCells conts ++ stackLiveCells above)).Perm
        (stackLiveCells above ++ (stackLiveCells below ++ contsLiveCells conts)) := by
      rw [← List.append_assoc]
      exact List.perm_append_comm
    simpa [List.append_assoc] using h1
  exact ⟨fun x hx => hcu.allBelow x (hperm.subset hx), hcu.nodup.perm hperm.symm⟩

theorem CellsUnique.takeFromCont {seg stack : List Frame} {conts conts' : Conts Frame}
    {id cb mb : Nat}
    (htake : takeCont conts id = some (seg, conts'))
    (hcu : CellsUnique stack conts cb mb) :
    CellsUnique (seg ++ stack) conts' cb mb := by
  have hperm0 := takeCont_cells_perm htake
  have hperm :
      (stackLiveCells (seg ++ stack) ++ contsLiveCells conts').Perm
      (stackLiveCells stack ++ contsLiveCells conts) := by
    rw [stackLiveCells_append]
    have h1 : ((stackLiveCells seg ++ stackLiveCells stack) ++ contsLiveCells conts').Perm
        ((stackLiveCells stack ++ stackLiveCells seg) ++ contsLiveCells conts') :=
      List.Perm.append_right _ List.perm_append_comm
    have h2 : ((stackLiveCells stack ++ stackLiveCells seg) ++ contsLiveCells conts').Perm
        (stackLiveCells stack ++ contsLiveCells conts) := by
      rw [List.append_assoc]
      exact List.Perm.append_left _ hperm0.symm
    exact h1.trans h2
  exact ⟨fun x hx => hcu.allBelow x (hperm.subset hx), hcu.nodup.perm hperm.symm⟩

theorem CellsUnique.cancelCont {seg stack : List Frame} {conts conts' : Conts Frame}
    {id cb mb lbl : Nat} {v : Value} {ρ : Env} {body : Tm}
    (htake : takeCont conts id = some (seg, conts'))
    (hcu : CellsUnique stack conts cb mb) :
    CellsUnique (seg ++ .yield v :: .label lbl :: .call ρ body :: stack) conts' cb mb := by
  have h1 := hcu.takeFromCont htake
  have heq : stackLiveCells (seg ++ .yield v :: .label lbl :: .call ρ body :: stack) =
      stackLiveCells (seg ++ stack) := by
    simp [stackLiveCells_append, stackLiveCells]
  exact ⟨by rw [heq]; exact h1.allBelow, by rw [heq]; exact h1.nodup⟩

/-- Exact bijection between live `Frame.cell a` frames (on `stack` or in `conts`) and
    live cell slots (unlaid `some (some cv)` in `cells` for `a < memBase`, or laid-out
    `blocks[a]? = some l.size` with `laid a = some (l, t)` for `memBase ≤ a`). -/
def CellsMatchStore (stack : List Frame) (conts : Conts Frame) (cells : Cells)
    (blocks : Std.HashMap Nat Nat) (laid : Nat → Option (Laid × FTy)) : Prop :=
  ∀ a, (a ∈ stackLiveCells stack ++ contsLiveCells conts) ↔
    ((a < memBase ∧ ∃ cv, cells[a]? = some (some cv)) ∨
     (memBase ≤ a ∧ ∃ l t, laid a = some (l, t) ∧ blocks[a]? = some l.size))

theorem CellsMatchStore.pushNonCell {fr : Frame} {stack : List Frame} {conts : Conts Frame}
    {cells : Cells} {blocks : Std.HashMap Nat Nat} {laid : Nat → Option (Laid × FTy)}
    (hnc : stackLiveCells (fr :: stack) = stackLiveCells stack)
    (h : CellsMatchStore stack conts cells blocks laid) :
    CellsMatchStore (fr :: stack) conts cells blocks laid := by
  intro a; rw [hnc]; exact h a

theorem CellsMatchStore.popNonCell {fr : Frame} {stack : List Frame} {conts : Conts Frame}
    {cells : Cells} {blocks : Std.HashMap Nat Nat} {laid : Nat → Option (Laid × FTy)}
    (hnc : stackLiveCells (fr :: stack) = stackLiveCells stack)
    (h : CellsMatchStore (fr :: stack) conts cells blocks laid) :
    CellsMatchStore stack conts cells blocks laid := by
  intro a; rw [← hnc]; exact h a

theorem CellsMatchStore.allocCell {stack : List Frame} {conts : Conts Frame} {cells : Cells}
    {blocks : Std.HashMap Nat Nat} {laid : Nat → Option (Laid × FTy)} {mb : Nat} {v : Value}
    (hbound : cells.size < memBase)
    (hcu : CellsUnique stack conts cells.size mb)
    (h : CellsMatchStore stack conts cells blocks laid) :
    CellsMatchStore (.cell cells.size :: stack) conts (cells.push (some v)) blocks laid := by
  intro a
  simp only [stackLiveCells, List.cons_append, List.mem_cons]
  by_cases ha : a = cells.size
  · subst ha
    constructor
    · intro _; exact Or.inl ⟨hbound, v, by simp⟩
    · intro _; exact Or.inl rfl
  · constructor
    · intro hmem
      rcases hmem with rfl | hrest
      · exact absurd rfl ha
      · rcases (h a).mp hrest with ⟨hltB, cv, hcv⟩ | hlaid
        · have hlt : a < cells.size := (hcu.allBelow a hrest).1 hltB
          exact Or.inl ⟨hltB, cv, by rw [Array.getElem?_push_lt hlt]; simpa [Array.getElem?_eq_getElem hlt] using hcv⟩
        · exact Or.inr hlaid
    · intro hstore
      rcases hstore with ⟨hltB, cv, hcv⟩ | hlaid
      · have hlt : a < (cells.push (some v)).size := (Array.getElem?_eq_some_iff.mp hcv).1
        simp only [Array.size_push] at hlt
        have hlt' : a < cells.size := by omega
        rw [Array.getElem?_push_lt hlt'] at hcv
        have hcv' : cells[a]? = some (some cv) := by rw [Array.getElem?_eq_getElem hlt']; exact hcv
        exact Or.inr ((h a).mpr (Or.inl ⟨hltB, cv, hcv'⟩))
      · exact Or.inr ((h a).mpr (Or.inr hlaid))

theorem CellsMatchStore.allocLaid {stack : List Frame} {conts : Conts Frame} {cells : Cells}
    {blocks blocks' : Std.HashMap Nat Nat} {S : StoreTy} {a0 : Nat} {l0 : Laid} {t0 : FTy}
    (hge : memBase ≤ a0)
    (hblkSelf : blocks'[a0]? = some l0.size)
    (hblkNe : ∀ a, a ≠ a0 → blocks'[a]? = blocks[a]?)
    (h : CellsMatchStore stack conts cells blocks S.laid) :
    CellsMatchStore (.cell a0 :: stack) conts cells blocks' (S.addLaid a0 l0 t0).laid := by
  intro a
  simp only [stackLiveCells, List.cons_append, List.mem_cons]
  by_cases ha : a = a0
  · subst ha
    constructor
    · intro _; exact Or.inr ⟨hge, l0, t0, by simp [StoreTy.addLaid], hblkSelf⟩
    · intro _; exact Or.inl rfl
  · have hlaidEq : (S.addLaid a0 l0 t0).laid a = S.laid a := by
      simp [StoreTy.addLaid, ha]
    have hblkEq := hblkNe a ha
    constructor
    · intro hmem
      rcases hmem with rfl | hrest
      · exact absurd rfl ha
      · rcases (h a).mp hrest with hcell | ⟨hge', l, t, hl, hb⟩
        · exact Or.inl hcell
        · exact Or.inr ⟨hge', l, t, by rw [hlaidEq]; exact hl, by rw [hblkEq]; exact hb⟩
    · intro hstore
      rcases hstore with hcell | ⟨hge', l, t, hl, hb⟩
      · exact Or.inr ((h a).mpr (Or.inl hcell))
      · rw [hlaidEq] at hl; rw [hblkEq] at hb
        exact Or.inr ((h a).mpr (Or.inr ⟨hge', l, t, hl, hb⟩))

theorem CellsMatchStore.releaseCell {a0 : Nat} {stack : List Frame} {conts : Conts Frame}
    {store : Store Frame} {laid : Nat → Option (Laid × FTy)}
    (hbound : store.cells.size < memBase)
    (ha0LtBase : a0 < memBase)
    (hcu : CellsUnique (.cell a0 :: stack) conts store.cells.size store.mem.next)
    (h : CellsMatchStore (.cell a0 :: stack) conts store.cells store.mem.blocks laid) :
    CellsMatchStore stack conts (store.release a0).cells (store.release a0).mem.blocks laid := by
  have ha0Lt : a0 < store.cells.size := (hcu.allBelow a0 (by simp [stackLiveCells])).1 ha0LtBase
  have ha0Base : ¬ memBase ≤ a0 := by omega
  have hrelCells : (store.release a0).cells = store.cells.setIfInBounds a0 none := by
    cases store; simp [Store.release, ha0Base]
  have hrelBlocks : (store.release a0).mem.blocks = store.mem.blocks := by
    cases store; simp [Store.release, ha0Base]
  rw [hrelCells, hrelBlocks]
  have hnodup := hcu.nodup
  simp only [stackLiveCells, List.cons_append, List.nodup_cons] at hnodup
  intro a
  by_cases ha : a = a0
  · subst ha
    constructor
    · intro hm; exact absurd hm hnodup.1
    · intro hst
      rcases hst with ⟨_, cv, hcv⟩ | ⟨hge, _⟩
      · rw [Array.getElem?_setIfInBounds_self] at hcv
        simp [ha0Lt] at hcv
      · omega
  · constructor
    · intro hm
      rcases (h a).mp (by simp [stackLiveCells, hm]) with ⟨hltB, cv, hcv⟩ | hlaid
      · exact Or.inl ⟨hltB, cv, by rw [Array.getElem?_setIfInBounds_ne (Ne.symm ha)]; exact hcv⟩
      · exact Or.inr hlaid
    · intro hst
      have hm : a ∈ stackLiveCells (.cell a0 :: stack) ++ contsLiveCells conts := by
        apply (h a).mpr
        rcases hst with ⟨hltB, cv, hcv⟩ | hlaid
        · rw [Array.getElem?_setIfInBounds_ne (Ne.symm ha)] at hcv
          exact Or.inl ⟨hltB, cv, hcv⟩
        · exact Or.inr hlaid
      simp only [stackLiveCells, List.cons_append, List.mem_cons] at hm
      rcases hm with rfl | hrest
      · exact absurd rfl ha
      · exact hrest

theorem CellsMatchStore.releaseLaid {ctx : Ctx} {S : StoreTy} {a0 : Nat} {l0 : Laid} {t0 : FTy}
    {stack : List Frame} {conts : Conts Frame} {store : Store Frame}
    (hstore : StoreOk ctx S store)
    (hlaid : S.laid a0 = some (l0, t0))
    (hcu : CellsUnique (.cell a0 :: stack) conts store.cells.size store.mem.next)
    (h : CellsMatchStore (.cell a0 :: stack) conts store.cells store.mem.blocks S.laid) :
    CellsMatchStore stack conts (store.release a0).cells (store.release a0).mem.blocks S.laid := by
  have ⟨_, hgeBase, _, hszEq⟩ := hstore.laidMeta a0 l0 t0 hlaid
  have hmemA0 := (h a0).mp (by simp [stackLiveCells])
  have hblkA0 : store.mem.blocks[a0]? = some l0.size := by
    rcases hmemA0 with ⟨hlt, _⟩ | ⟨_, l', t', hl', hb'⟩
    · omega
    · rw [hlaid] at hl'; cases hl'; exact hb'
  have hcontA0 : store.mem.blocks.contains a0 = true :=
    Std.HashMap.mem_iff_contains.mp (Std.HashMap.getElem?_eq_some_iff.mp hblkA0).1
  obtain ⟨mem', hfree, _, _, hblkSelf', hblkNe', _, _⟩ :=
    Memory.free_wellFormed hstore.memWf hblkA0
  have hrelCells : (store.release a0).cells = store.cells := by
    cases store; simp only [Store.release, hgeBase, ↓reduceIte, hcontA0, hfree, Option.getD_some]
  have hrelBlocks : (store.release a0).mem.blocks = mem'.blocks := by
    cases store; simp only [Store.release, hgeBase, ↓reduceIte, hcontA0, hfree, Option.getD_some]
  rw [hrelCells, hrelBlocks]
  have hnodup := hcu.nodup
  simp only [stackLiveCells, List.cons_append, List.nodup_cons] at hnodup
  intro a
  by_cases ha : a = a0
  · subst ha
    constructor
    · intro hm; exact absurd hm hnodup.1
    · intro hst
      rcases hst with ⟨hlt, _⟩ | ⟨_, _, _, _, hb⟩
      · omega
      · rw [hblkSelf'] at hb; cases hb
  · constructor
    · intro hm
      rcases (h a).mp (by simp [stackLiveCells, hm]) with hcell | ⟨hge', l, t, hl, hb⟩
      · exact Or.inl hcell
      · exact Or.inr ⟨hge', l, t, hl, by rw [hblkNe' a ha]; exact hb⟩
    · intro hst
      have hm : a ∈ stackLiveCells (.cell a0 :: stack) ++ contsLiveCells conts := by
        apply (h a).mpr
        rcases hst with hcell | ⟨hge', l, t, hl, hb⟩
        · exact Or.inl hcell
        · rw [hblkNe' a ha] at hb
          exact Or.inr ⟨hge', l, t, hl, hb⟩
      simp only [stackLiveCells, List.cons_append, List.mem_cons] at hm
      rcases hm with rfl | hrest
      · exact absurd rfl ha
      · exact hrest

theorem CellsMatchStore.setCell {a0 : Nat} {stack : List Frame} {conts : Conts Frame}
    {cells : Cells} {blocks : Std.HashMap Nat Nat} {laid : Nat → Option (Laid × FTy)} {cv0 cv1 : Value}
    (hbound : cells.size < memBase)
    (hlive : cells[a0]? = some (some cv0))
    (h : CellsMatchStore stack conts cells blocks laid) :
    CellsMatchStore stack conts (cells.setIfInBounds a0 (some cv1)) blocks laid := by
  have ha0Lt : a0 < cells.size := (Array.getElem?_eq_some_iff.mp hlive).1
  have ha0Base : a0 < memBase := Nat.lt_trans ha0Lt hbound
  intro a
  by_cases ha : a = a0
  · subst ha
    constructor
    · intro _; exact Or.inl ⟨ha0Base, cv1, by rw [Array.getElem?_setIfInBounds_self]; simp [ha0Lt]⟩
    · intro _; exact (h a).mpr (Or.inl ⟨ha0Base, cv0, hlive⟩)
  · constructor
    · intro hm
      rcases (h a).mp hm with ⟨hltB, cv, hcv⟩ | hlaid
      · exact Or.inl ⟨hltB, cv, by rw [Array.getElem?_setIfInBounds_ne (Ne.symm ha)]; exact hcv⟩
      · exact Or.inr hlaid
    · intro hst
      apply (h a).mpr
      rcases hst with ⟨hltB, cv, hcv⟩ | hlaid
      · rw [Array.getElem?_setIfInBounds_ne (Ne.symm ha)] at hcv
        exact Or.inl ⟨hltB, cv, hcv⟩
      · exact Or.inr hlaid

theorem CellsMatchStore.moveToCont {above below : List Frame} {fr : Frame}
    {id : Nat} {hH : Handler} {ρ : Env} {body : Tm}
    {conts : Conts Frame} {cells : Cells} {blocks : Std.HashMap Nat Nat}
    {laid : Nat → Option (Laid × FTy)}
    (hnc : stackLiveCells [fr] = [])
    (h : CellsMatchStore (above ++ fr :: below) conts cells blocks laid) :
    CellsMatchStore below (conts ++ [some (.call ρ body :: above ++ [.handler id hH])]) cells blocks laid := by
  have hfr : stackLiveCells (fr :: below) = stackLiveCells below := by
    cases fr <;> simp [stackLiveCells] at hnc ⊢
  intro a
  have hiff : a ∈ stackLiveCells below ++ contsLiveCells (conts ++ [some (.call ρ body :: above ++ [.handler id hH])]) ↔
      a ∈ stackLiveCells (above ++ fr :: below) ++ contsLiveCells conts := by
    rw [contsLiveCells_append_some]
    have hs1 : stackLiveCells (.call ρ body :: above ++ [.handler id hH]) = stackLiveCells above := by
      simp [stackLiveCells, stackLiveCells_append]
    have hs2 : stackLiveCells (above ++ fr :: below) = stackLiveCells above ++ stackLiveCells below := by
      rw [stackLiveCells_append, hfr]
    rw [hs1, hs2]
    simp only [List.mem_append]
    exact ⟨fun hm => by rcases hm with hb | hc | ha; exact Or.inl (Or.inr hb); exact Or.inr hc; exact Or.inl (Or.inl ha),
           fun hm => by rcases hm with (ha | hb) | hc; exact Or.inr (Or.inr ha); exact Or.inl hb; exact Or.inr (Or.inl hc)⟩
  exact hiff.trans (h a)

theorem CellsMatchStore.takeFromCont {seg stack : List Frame} {conts conts' : Conts Frame}
    {id : Nat} {cells : Cells} {blocks : Std.HashMap Nat Nat} {laid : Nat → Option (Laid × FTy)}
    (htake : takeCont conts id = some (seg, conts'))
    (h : CellsMatchStore stack conts cells blocks laid) :
    CellsMatchStore (seg ++ stack) conts' cells blocks laid := by
  have hperm0 := takeCont_cells_perm htake
  intro a
  have hiff : a ∈ stackLiveCells (seg ++ stack) ++ contsLiveCells conts' ↔
      a ∈ stackLiveCells stack ++ contsLiveCells conts := by
    rw [stackLiveCells_append]
    simp only [List.mem_append]
    have hp := hperm0.mem_iff (a := a)
    simp only [List.mem_append] at hp
    exact ⟨fun hm => by rcases hm with (hs | hst) | hc'; exact Or.inr (hp.mpr (Or.inl hs)); exact Or.inl hst; exact Or.inr (hp.mpr (Or.inr hc')),
           fun hm => by rcases hm with hst | hc; exact Or.inl (Or.inr hst); rcases hp.mp hc with hs | hc'; exact Or.inl (Or.inl hs); exact Or.inr hc'⟩
  exact hiff.trans (h a)

theorem CellsMatchStore.cancelCont {seg stack : List Frame} {conts conts' : Conts Frame}
    {id lbl : Nat} {v : Value} {ρ : Env} {body : Tm} {cells : Cells}
    {blocks : Std.HashMap Nat Nat} {laid : Nat → Option (Laid × FTy)}
    (htake : takeCont conts id = some (seg, conts'))
    (h : CellsMatchStore stack conts cells blocks laid) :
    CellsMatchStore (seg ++ .yield v :: .label lbl :: .call ρ body :: stack) conts' cells blocks laid := by
  have h1 := h.takeFromCont htake
  have heq : stackLiveCells (seg ++ .yield v :: .label lbl :: .call ρ body :: stack) =
      stackLiveCells (seg ++ stack) := by
    simp [stackLiveCells_append, stackLiveCells]
  intro a; rw [heq]; exact h1 a

/-! ## Region-Branded Handler, After, Stack, Store, and Machine State Invariants -/

/-- Region-branded handler typing (captures are always region-free via `Ctx.RegionsOk`). -/
inductive HandlerOkR (ctx : Ctx) (S : StoreTy) (Ω : ScopeStore) (h : Handler)
    (inTy outTy : FTy) (outEff : Row) : Prop where
  | mk {capTys : List FTy} {retSig : FnSig}
      (capsOk : HasValsR ctx S Ω RgnEnv.empty h.caps capTys)
      (retFnOk : ctx.fn? h.ret = some retSig)
      (retCaps : retSig.caps = capTys)
      (retParams : retSig.params = [inTy])
      (retOut : retSig.ret = outTy)
      (retEff : Row.le retSig.eff outEff)
      (opsOk : ∀ op arm, (op, arm) ∈ h.ops →
        ∃ opSig armSig,
          ctx.op? op = some opSig ∧
          ctx.fn? arm = some armSig ∧
          armSig.caps = capTys ∧
          armSig.ret = outTy ∧
          Row.le armSig.eff outEff ∧
          match opSig.resume with
          | none => armSig.params = opSig.params
          | some (resTy, resUse) =>
            armSig.params = opSig.params ++ [.fn [resTy] outTy outEff resUse false]) :
      HandlerOkR ctx S Ω h inTy outTy outEff

theorem HandlerOkR.toHandlerOk {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore}
    {h : Handler} {inTy outTy : FTy} {outEff : Row}
    (hok : HandlerOkR ctx S Ω h inTy outTy outEff) :
    HandlerOk ctx S h inTy outTy outEff := by
  cases hok with
  | mk hc hr hrc hrp hro hre hops =>
    exact .mk hc.toHasVals hr hrc hrp hro hre hops

theorem HandlerOkR.mono {ctx : Ctx} {S S' : StoreTy} {Ω Ω' : ScopeStore}
    (hextS : S.Extends S') (hextΩ : Ω.Extends S Ω')
    {h : Handler} {inTy outTy : FTy} {outEff : Row}
    (hok : HandlerOkR ctx S Ω h inTy outTy outEff) :
    HandlerOkR ctx S' Ω' h inTy outTy outEff := by
  cases hok with
  | mk hc hr hrc hrp hro hre hops =>
    exact .mk (hc.mono hextS hextΩ) hr hrc hrp hro hre hops

/-- Region-branded `After` typing relative to the target's enclosing `RgnEnv`. -/
inductive AfterOkR (ctx : Ctx) (S : StoreTy) (Ω : ScopeStore) (R : RgnEnv) :
    After → FTy → Row → Prop where
  | yield {v : Value} {t : FTy} {eff : Row} :
      HasValR ctx S Ω R v t →
      AfterOkR ctx S Ω R (.yield v) t eff
  | invoke {fn : Nat} {caps args : List Value} {sig : FnSig} {eff : Row} :
      ctx.fn? fn = some sig →
      HasValsR ctx S Ω RgnEnv.empty caps sig.caps →
      HasValsR ctx S Ω R args sig.params →
      Row.le sig.eff eff →
      AfterOkR ctx S Ω R (.invoke fn caps args) sig.ret eff

theorem AfterOkR.toAfterOk {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    {a : After} {t : FTy} {eff : Row} (h : AfterOkR ctx S Ω R a t eff) :
    AfterOk ctx S a t eff := by
  cases h with
  | yield hv => exact .yield hv.toHasVal
  | invoke hfn hc ha he => exact .invoke hfn hc.toHasVals ha.toHasVals he

theorem AfterOkR.mono {ctx : Ctx} {S S' : StoreTy} {Ω Ω' : ScopeStore}
    (hextS : S.Extends S') (hextΩ : Ω.Extends S Ω') {R : RgnEnv}
    {a : After} {t : FTy} {eff : Row} (h : AfterOkR ctx S Ω R a t eff) :
    AfterOkR ctx S' Ω' R a t eff := by
  cases h with
  | yield hv => exact .yield (hv.mono hextS hextΩ)
  | invoke hfn hc ha he => exact .invoke hfn (hc.mono hextS hextΩ) (ha.mono hextS hextΩ) he

/-- Region-branded stack typing: `StackOkR ctx S Ω R_in stack inTy inEff R_out outTy outEff`
    tracks how static-to-runtime region environments transform across every scope frame
    (`.label`, `.cell`, `.lend`, `.handler`, `.loop`), while guaranteeing non-escape on normal
    returns and effect operations. -/
inductive StackOkR (ctx : Ctx) (S : StoreTy) (Ω : ScopeStore) :
    RgnEnv → List Frame → FTy → Row → RgnEnv → FTy → Row → Prop where
  | nil {R : RgnEnv} {t : FTy} {e1 e2 : Row} :
      Row.le e1 e2 →
      StackOkR ctx S Ω R [] t e1 R t e2
  | call {R R_out : RgnEnv} {ρ : Env} {Γ : TEnv} {body : Tm} {stack : List Frame}
      {inTy midTy outTy : FTy} {inEff midEff outEff : Row} :
      Row.le inEff midEff →
      HasValsR ctx S Ω R ρ Γ →
      checkTm ctx (Γ ++ [inTy]) body midTy midEff = true →
      checkRegionsTm ctx (Γ ++ [inTy]) body = true →
      StackOkR ctx S Ω R stack midTy midEff R_out outTy outEff →
      StackOkR ctx S Ω R (.call ρ body :: stack) inTy inEff R_out outTy outEff
  | handler {R_mid R_out : RgnEnv} {id : Nat} {h : Handler} {stack : List Frame}
      {inTy hOut outTy : FTy} {inEff midEff outEff : Row} :
      HandlerOkR ctx S Ω h inTy hOut midEff →
      Row.le (Row.remove inEff (handledOps h)) midEff →
      StackOkR ctx S Ω R_mid stack hOut midEff R_out outTy outEff →
      StackOkR ctx S Ω RgnEnv.empty (.handler id h :: stack) inTy inEff R_out outTy outEff
  | label {R_in R_mid R_out : RgnEnv} {id : Nat} {stack : List Frame}
      {inTy outTy : FTy} {inEff outEff : Row} :
      S.labels id = some inTy →
      Ω.labelEnv id = R_mid →
      R_in.AgreeOn R_mid (fun r => inTy.hasRgn r = true) →
      (∀ op ∈ inEff, ∀ opSig, ctx.op? op = some opSig →
        R_in.AgreeOn R_mid (fun r => FTy.listHasRgn r opSig.params = true)) →
      (∀ rest, RValid R_mid rest → RValid R_in (.label id :: rest)) →
      StackOkR ctx S Ω R_mid stack inTy inEff R_out outTy outEff →
      StackOkR ctx S Ω R_in (.label id :: stack) inTy inEff R_out outTy outEff
  | guard {R R_out : RgnEnv} {fn : Nat} {caps : List Value} {sig : FnSig} {stack : List Frame}
      {inTy outTy : FTy} {inEff outEff : Row} :
      ctx.fn? fn = some sig →
      HasValsR ctx S Ω RgnEnv.empty caps sig.caps →
      sig.params = [] →
      sig.eff = [] →
      StackOkR ctx S Ω R stack inTy inEff R_out outTy outEff →
      StackOkR ctx S Ω R (.guard fn caps :: stack) inTy inEff R_out outTy outEff
  | cell {R_in R_mid R_out : RgnEnv} {a : Nat} {cellTy : FTy} {stack : List Frame}
      {inTy outTy : FTy} {inEff outEff : Row} :
      S.cells a = some cellTy →
      Ω.cellEnv a = R_mid →
      R_in.AgreeOn R_mid (fun r => inTy.hasRgn r = true) →
      (∀ op ∈ inEff, ∀ opSig, ctx.op? op = some opSig →
        R_in.AgreeOn R_mid (fun r => FTy.listHasRgn r opSig.params = true)) →
      (∀ rest, a ∉ stackLiveCells rest →
        (∀ u a' b', (u, a', b') ∈ activeLends rest → a' ∈ stackLiveCells rest) →
        RValid R_mid rest → RValid R_in (.cell a :: rest)) →
      StackOkR ctx S Ω R_mid stack inTy inEff R_out outTy outEff →
      StackOkR ctx S Ω R_in (.cell a :: stack) inTy inEff R_out outTy outEff
  | cellL {R_in R_mid R_out : RgnEnv} {a : Nat} {l : Laid} {cellTy : FTy} {stack : List Frame}
      {inTy outTy : FTy} {inEff outEff : Row} :
      S.laid a = some (l, cellTy) →
      R_in.AgreeOn R_mid (fun r => inTy.hasRgn r = true) →
      (∀ op ∈ inEff, ∀ opSig, ctx.op? op = some opSig →
        R_in.AgreeOn R_mid (fun r => FTy.listHasRgn r opSig.params = true)) →
      (∀ rest, a ∉ stackLiveCells rest →
        (∀ u a' b', (u, a', b') ∈ activeLends rest → a' ∈ stackLiveCells rest) →
        RValid R_mid rest → RValid R_in (.cell a :: rest)) →
      StackOkR ctx S Ω R_mid stack inTy inEff R_out outTy outEff →
      StackOkR ctx S Ω R_in (.cell a :: stack) inTy inEff R_out outTy outEff
  | lend {R_in R_mid R_out : RgnEnv} {uniq : Bool} {a b : Nat} {cellTy : FTy} {stack : List Frame}
      {inTy outTy : FTy} {inEff outEff : Row} :
      S.cells a = some cellTy →
      (∃ rg b0 origUniq, R_mid rg = some (.cellRef a b0 origUniq)) →
      R_in.AgreeOn R_mid (fun r => inTy.hasRgn r = true) →
      (∀ op ∈ inEff, ∀ opSig, ctx.op? op = some opSig →
        R_in.AgreeOn R_mid (fun r => FTy.listHasRgn r opSig.params = true)) →
      (∀ rest, RValid R_mid rest → RValid R_in (.lend uniq a b :: rest)) →
      StackOkR ctx S Ω R_mid stack inTy inEff R_out outTy outEff →
      StackOkR ctx S Ω R_in (.lend uniq a b :: stack) inTy inEff R_out outTy outEff
  | yield {R_mid R_out : RgnEnv} {v : Value} {anyTy vTy outTy : FTy} {stack : List Frame}
      {inEff outEff : Row} :
      HasValR ctx S Ω R_mid v vTy →
      StackOkR ctx S Ω R_mid stack vTy inEff R_out outTy outEff →
      StackOkR ctx S Ω RgnEnv.empty (.yield v :: stack) anyTy inEff R_out outTy outEff
  | exit {R_s R_below R_out : RgnEnv} {target : Target} {after : After}
      {anyTy sIn targetTy outTy : FTy} {stack above below : List Frame} {fr : Frame}
      {inEff sEff targetEff outEff : Row} :
      Row.le inEff [] →
      StackOkR ctx S Ω R_s stack sIn sEff R_out outTy outEff →
      stack = above ++ fr :: below →
      (∀ f ∈ above, f.isTarget target = false) →
      fr.isTarget target = true →
      AfterOkR ctx S Ω R_below after targetTy targetEff →
      StackOkR ctx S Ω R_below below targetTy targetEff R_out outTy outEff →
      StackOkR ctx S Ω RgnEnv.empty (.exit target after :: stack) anyTy inEff R_out outTy outEff
  | loop {R_in R_mid R_out : RgnEnv} {id : Nat} {h : Handler} {ρ : Env} {Γ : TEnv}
      {body : Tm} {stack : List Frame}
      {bodyRet hOut outTy : FTy} {inEff bodyEff midEff outEff : Row} :
      HandlerOkR ctx S Ω h bodyRet hOut midEff →
      Row.le (Row.remove inEff (handledOps h)) midEff →
      Row.le (Row.remove bodyEff (handledOps h)) midEff →
      (R_in = R_mid ∨ R_in = RgnEnv.empty) →
      (∀ op arm, (op, arm) ∈ h.ops → ∀ opSig resTy resUse,
        ctx.op? op = some opSig → opSig.resume = some (resTy, resUse) → R_in = RgnEnv.empty) →
      HasValsR ctx S Ω R_in ρ Γ →
      checkTm ctx Γ body bodyRet bodyEff = true →
      checkRegionsTm ctx Γ body = true →
      StackOkR ctx S Ω R_mid stack hOut midEff R_out outTy outEff →
      StackOkR ctx S Ω R_in (.loop id h ρ body :: stack) bodyRet inEff R_out outTy outEff

theorem StackOkR.toStackOk {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} :
    ∀ {R_in R_out : RgnEnv} {st : List Frame} {inTy outTy : FTy} {inEff outEff : Row},
      StackOkR ctx S Ω R_in st inTy inEff R_out outTy outEff →
      StackOk ctx S st inTy inEff outTy outEff
  | _, _, _, _, _, _, _, .nil h => .nil h
  | _, _, _, _, _, _, _, .call hle hρ hchk _ hst => .call hle hρ.toHasVals (checkTm_sound hchk) hst.toStackOk
  | _, _, _, _, _, _, _, .handler hh hrow hst => .handler hh.toHandlerOk hrow hst.toStackOk
  | _, _, _, _, _, _, _, .label hl _ _ _ _ hst => .label hl hst.toStackOk
  | _, _, _, _, _, _, _, .guard hfn hc hp he hst => .guard hfn hc.toHasVals hp he hst.toStackOk
  | _, _, _, _, _, _, _, .cell hc _ _ _ _ hst => .cell hc hst.toStackOk
  | _, _, _, _, _, _, _, .cellL hl _ _ _ hst => .cellL hl hst.toStackOk
  | _, _, _, _, _, _, _, .lend hc _ _ _ _ hst => .lend hc hst.toStackOk
  | _, _, _, _, _, _, _, .yield hv hst => .yield hv.toHasVal hst.toStackOk
  | _, _, _, _, _, _, _, .exit hle hst hsp hno htar hafter hbelow =>
      .exit hle hst.toStackOk hsp hno htar hafter.toAfterOk hbelow.toStackOk
  | _, _, _, _, _, _, _, .loop hh hr1 hr2 _ _ hρ hchk _ hst =>
      .loop hh.toHandlerOk hr1 hr2 hρ.toHasVals (checkTm_sound hchk) hst.toStackOk

theorem StackOkR.mono {ctx : Ctx} {S S' : StoreTy} {Ω Ω' : ScopeStore}
    (hextS : S.Extends S') (hextΩ : Ω.Extends S Ω') :
    ∀ {R_in R_out : RgnEnv} {st : List Frame} {inTy outTy : FTy} {inEff outEff : Row},
      StackOkR ctx S Ω R_in st inTy inEff R_out outTy outEff →
      StackOkR ctx S' Ω' R_in st inTy inEff R_out outTy outEff
  | _, _, _, _, _, _, _, .nil h => .nil h
  | _, _, _, _, _, _, _, .call hle hρ hchk hrgn hst =>
      .call hle (hρ.mono hextS hextΩ) hchk hrgn (hst.mono hextS hextΩ)
  | _, _, _, _, _, _, _, .handler hh hrow hst =>
      .handler (hh.mono hextS hextΩ) hrow (hst.mono hextS hextΩ)
  | _, _, _, _, _, _, _, .label hl hΩ hag heff hrv hst =>
      .label (hextS.labels _ _ hl) (by rw [hextΩ.labels _ _ hl]; exact hΩ) hag heff hrv (hst.mono hextS hextΩ)
  | _, _, _, _, _, _, _, .guard hfn hc hp he hst =>
      .guard hfn (hc.mono hextS hextΩ) hp he (hst.mono hextS hextΩ)
  | _, _, _, _, _, _, _, .cell hc hΩ hag heff hrv hst =>
      .cell (hextS.cells _ _ hc) (by rw [hextΩ.cells _ _ hc]; exact hΩ) hag heff hrv (hst.mono hextS hextΩ)
  | _, _, _, _, _, _, _, .cellL hl hag heff hrv hst =>
      .cellL (hextS.laid _ _ hl) hag heff hrv (hst.mono hextS hextΩ)
  | _, _, _, _, _, _, _, .lend hc hpar hag heff hrv hst =>
      .lend (hextS.cells _ _ hc) hpar hag heff hrv (hst.mono hextS hextΩ)
  | _, _, _, _, _, _, _, .yield hv hst =>
      .yield (hv.mono hextS hextΩ) (hst.mono hextS hextΩ)
  | _, _, _, _, _, _, _, .exit hle hst hsp hno htar hafter hbelow =>
      .exit hle (hst.mono hextS hextΩ) hsp hno htar (hafter.mono hextS hextΩ) (hbelow.mono hextS hextΩ)
  | _, _, _, _, _, _, _, .loop hh hr1 hr2 hEq hres hρ hchk hrgn hst =>
      .loop (hh.mono hextS hextΩ) hr1 hr2 hEq hres (hρ.mono hextS hextΩ) hchk hrgn (hst.mono hextS hextΩ)

theorem StackOkR.weakenEff {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} :
    ∀ {R_in R_out : RgnEnv} {st : List Frame} {inTy outTy : FTy} {e1 e2 outEff : Row},
      Row.le e1 e2 →
      StackOkR ctx S Ω R_in st inTy e2 R_out outTy outEff →
      StackOkR ctx S Ω R_in st inTy e1 R_out outTy outEff
  | _, _, _, _, _, _, _, _, hle, .nil h => .nil (Row.le_trans hle h)
  | _, _, _, _, _, _, _, _, hle, .call h hρ hchk hrgn hst =>
      .call (Row.le_trans hle h) hρ hchk hrgn hst
  | _, _, _, _, _, _, _, _, hle, .handler hh hrow hst =>
      .handler hh (fun op hop => by
        rw [Row.mem_remove] at hop
        exact hrow op (Row.mem_remove.mpr ⟨hle op hop.1, hop.2⟩)) hst
  | _, _, _, _, _, _, _, _, hle, .label hl hΩ hag heff hrv hst =>
      .label hl hΩ hag (fun op hop => heff op (hle op hop)) hrv (hst.weakenEff hle)
  | _, _, _, _, _, _, _, _, hle, .guard hfn hc hp he hst =>
      .guard hfn hc hp he (hst.weakenEff hle)
  | _, _, _, _, _, _, _, _, hle, .cell hc hΩ hag heff hrv hst =>
      .cell hc hΩ hag (fun op hop => heff op (hle op hop)) hrv (hst.weakenEff hle)
  | _, _, _, _, _, _, _, _, hle, .cellL hl hag heff hrv hst =>
      .cellL hl hag (fun op hop => heff op (hle op hop)) hrv (hst.weakenEff hle)
  | _, _, _, _, _, _, _, _, hle, .lend hc hpar hag heff hrv hst =>
      .lend hc hpar hag (fun op hop => heff op (hle op hop)) hrv (hst.weakenEff hle)
  | _, _, _, _, _, _, _, _, hle, .yield hv hst => .yield hv (hst.weakenEff hle)
  | _, _, _, _, _, _, _, _, hle, .exit h hst hsp hno htar hafter hbelow =>
      .exit (Row.le_trans hle h) hst hsp hno htar hafter hbelow
  | _, _, _, _, _, _, _, _, hle, .loop hh hr1 hr2 hEq hres hρ hchk hrgn hst =>
      .loop hh (fun op hop => by
        rw [Row.mem_remove] at hop
        exact hr1 op (Row.mem_remove.mpr ⟨hle op hop.1, hop.2⟩)) hr2 hEq hres hρ hchk hrgn hst

theorem StackOkR.append {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} :
    ∀ {R_in R_mid R_out : RgnEnv} {seg st : List Frame} {inTy midTy outTy : FTy}
      {inEff midEff outEff : Row},
      StackOkR ctx S Ω R_in seg inTy inEff R_mid midTy midEff →
      StackOkR ctx S Ω R_mid st midTy midEff R_out outTy outEff →
      StackOkR ctx S Ω R_in (seg ++ st) inTy inEff R_out outTy outEff
  | _, _, _, _, _, _, _, _, _, _, _, .nil hle, hst => hst.weakenEff hle
  | _, _, _, _, _, _, _, _, _, _, _, .call hle hρ hchk hrgn hseg, hst =>
      .call hle hρ hchk hrgn (hseg.append hst)
  | _, _, _, _, _, _, _, _, _, _, _, .handler hh hrow hseg, hst =>
      .handler hh hrow (hseg.append hst)
  | _, _, _, _, _, _, _, _, _, _, _, .label hl hΩ hag heff hrv hseg, hst =>
      .label hl hΩ hag heff hrv (hseg.append hst)
  | _, _, _, _, _, _, _, _, _, _, _, .guard hfn hc hp he hseg, hst =>
      .guard hfn hc hp he (hseg.append hst)
  | _, _, _, _, _, _, _, _, _, _, _, .cell hc hΩ hag heff hrv hseg, hst =>
      .cell hc hΩ hag heff hrv (hseg.append hst)
  | _, _, _, _, _, _, _, _, _, _, _, .cellL hl hag heff hrv hseg, hst =>
      .cellL hl hag heff hrv (hseg.append hst)
  | _, _, _, _, _, _, _, _, _, _, _, .lend hc hpar hag heff hrv hseg, hst =>
      .lend hc hpar hag heff hrv (hseg.append hst)
  | _, _, _, _, _, _, _, _, _, _, _, .yield hv hseg, hst =>
      .yield hv (hseg.append hst)
  | _, _, _, _, _, _, _, _, _, _, _, .exit hle hseg hsp hno htar hafter hbelow, hst =>
      .exit hle (hseg.append hst) (by rw [hsp]; simp [List.append_assoc]) hno htar hafter (hbelow.append hst)
  | _, _, _, _, _, _, _, _, _, _, _, .loop hh hr1 hr2 hEq hres hρ hchk hrgn hseg, hst =>
      .loop hh hr1 hr2 hEq hres hρ hchk hrgn (hseg.append hst)

/-- Core stack liveness/borrow derivation: any `StackOkR` with `R_out = RgnEnv.empty` and
    distinct cell frames automatically satisfies BOTH `RValid R_in st` AND `lends_in_cells`! -/
theorem StackOkR.rvalid_and_lends {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} :
    ∀ {R_in : RgnEnv} {st : List Frame} {inTy outTy : FTy} {inEff outEff : Row},
      StackOkR ctx S Ω R_in st inTy inEff RgnEnv.empty outTy outEff →
      (stackLiveCells st).Nodup →
      RValid R_in st ∧ (∀ u a b, (u, a, b) ∈ activeLends st → a ∈ stackLiveCells st)
  | _, _, _, _, _, _, .nil _, _ =>
      ⟨RValid.empty [], fun _ _ _ h => nomatch h⟩
  | _, _, _, _, _, _, .call _ _ _ _ hst, hnd => by
    obtain ⟨hrv, hl⟩ := hst.rvalid_and_lends hnd
    exact ⟨hrv.pushNonScope rfl rfl rfl, hl⟩
  | _, _, _, _, _, _, .handler _ _ hst, hnd => by
    obtain ⟨_, hl⟩ := hst.rvalid_and_lends hnd
    exact ⟨RValid.empty _, hl⟩
  | _, _, _, _, _, _, .label _ _ _ _ hrvStep hst, hnd => by
    obtain ⟨hrv, hl⟩ := hst.rvalid_and_lends hnd
    exact ⟨hrvStep _ hrv, hl⟩
  | _, _, _, _, _, _, .guard _ _ _ _ hst, hnd => by
    obtain ⟨hrv, hl⟩ := hst.rvalid_and_lends hnd
    exact ⟨hrv.pushNonScope rfl rfl rfl, hl⟩
  | _, _, _, _, _, _, .cell _ _ _ _ hrvStep hst, hnd => by
    simp only [stackLiveCells, List.nodup_cons] at hnd
    obtain ⟨hrv, hl⟩ := hst.rvalid_and_lends hnd.2
    exact ⟨hrvStep _ hnd.1 hl hrv, fun u a' b' hm => List.Mem.tail _ (hl u a' b' hm)⟩
  | _, _, _, _, _, _, .cellL _ _ _ hrvStep hst, hnd => by
    simp only [stackLiveCells, List.nodup_cons] at hnd
    obtain ⟨hrv, hl⟩ := hst.rvalid_and_lends hnd.2
    exact ⟨hrvStep _ hnd.1 hl hrv, fun u a' b' hm => List.Mem.tail _ (hl u a' b' hm)⟩
  | _, _, _, _, _, _, .lend _ hpar _ _ hrvStep hst, hnd => by
    obtain ⟨hrv, hl⟩ := hst.rvalid_and_lends hnd
    refine ⟨hrvStep _ hrv, fun u' a' b' hm => ?_⟩
    simp only [activeLends, List.mem_cons] at hm
    rcases hm with hEq | hm'
    · cases hEq
      rcases hpar with ⟨rg, b0, origU, hR⟩
      exact hrv.cellsLive rg _ b0 origU hR
    · exact hl u' a' b' hm'
  | _, _, _, _, _, _, .yield _ hst, hnd => by
    obtain ⟨_, hl⟩ := hst.rvalid_and_lends hnd
    exact ⟨RValid.empty _, hl⟩
  | _, _, _, _, _, _, .exit _ hst _ _ _ _ _, hnd => by
    obtain ⟨_, hl⟩ := hst.rvalid_and_lends hnd
    exact ⟨RValid.empty _, hl⟩
  | _, _, _, _, _, _, .loop _ _ _ hEq _ _ _ _ hst, hnd => by
    obtain ⟨hrv, hl⟩ := hst.rvalid_and_lends hnd
    rcases hEq with rfl | rfl
    · exact ⟨hrv.pushNonScope rfl rfl rfl, hl⟩
    · exact ⟨RValid.empty _, hl⟩

theorem StackOkR.rvalid {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore}
    {R_in : RgnEnv} {st : List Frame} {inTy outTy : FTy} {inEff outEff : Row}
    (hst : StackOkR ctx S Ω R_in st inTy inEff RgnEnv.empty outTy outEff)
    (hnd : (stackLiveCells st).Nodup) : RValid R_in st :=
  (hst.rvalid_and_lends hnd).1

theorem StackOkR.lends_in_cells {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore}
    {R_in : RgnEnv} {st : List Frame} {inTy outTy : FTy} {inEff outEff : Row}
    (hst : StackOkR ctx S Ω R_in st inTy inEff RgnEnv.empty outTy outEff)
    (hnd : (stackLiveCells st).Nodup) :
    ∀ u a b, (u, a, b) ∈ activeLends st → a ∈ stackLiveCells st :=
  (hst.rvalid_and_lends hnd).2

/-- Reference address `a` is backed by a live `Frame.cell` on `st` (either directly for an unlaid
    cell, or via an enclosing laid-out block base + static field offset). -/
def RefLiveOn (ctx : Ctx) (S : StoreTy) (st : List Frame) (a : Nat) : Prop :=
  a ∈ stackLiveCells st ∨
  (∃ base off l cellTy fpath lay t,
    a = base + off ∧ S.laid base = some (l, cellTy) ∧
    checkLaid ctx l cellTy = true ∧
    followLay ctx l.lay cellTy fpath = some (off, lay, t) ∧
    base ∈ stackLiveCells st)

private theorem RefInR.toRefLiveOn {ctx : Ctx} {S : StoreTy} {R : RgnEnv} {st : List Frame} {a b : Nat}
    (hr : RefInR ctx S R a b) (hrv : RValid R st) : RefLiveOn ctx S st a := by
  rcases hr with ⟨rg, u, hR⟩ | ⟨base, off, l, cellTy, fpath, lay, t, rg, u, hEq, hl, hcl, hfol, hR⟩
  · exact Or.inl (hrv.cellsLive rg a b u hR)
  · exact Or.inr ⟨base, off, l, cellTy, fpath, lay, t, hEq, hl, hcl, hfol, hrv.cellsLive rg base b u hR⟩

private theorem RefLiveOn.mono_stack {ctx : Ctx} {S : StoreTy} {st1 st2 : List Frame} {a : Nat}
    (h : RefLiveOn ctx S st1 a) (hsub : ∀ x, x ∈ stackLiveCells st1 → x ∈ stackLiveCells st2) :
    RefLiveOn ctx S st2 a := by
  rcases h with h1 | ⟨base, off, l, cellTy, fpath, lay, t, hEq, hl, hcl, hfol, hbase⟩
  · exact Or.inl (hsub a h1)
  · exact Or.inr ⟨base, off, l, cellTy, fpath, lay, t, hEq, hl, hcl, hfol, hsub base hbase⟩

/-- Every `.label id` and `.ref a b _` stored in ANY frame of a `StackOkR` stack refers to a
    live `Frame.label id` / `Frame.cell` on that same stack! -/
theorem StackOkR.frame_vals_live {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} :
    ∀ {R_in : RgnEnv} {st : List Frame} {inTy outTy : FTy} {inEff outEff : Row},
      StackOkR ctx S Ω R_in st inTy inEff RgnEnv.empty outTy outEff →
      (stackLiveCells st).Nodup →
      (∀ id ∈ stackValLabels st, id ∈ stackLiveLabels st) ∧
      (∀ a b, (a, b) ∈ stackValRefs st → RefLiveOn ctx S st a)
  | _, _, _, _, _, _, .nil _, _ =>
      ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  | _, _, _, _, _, _, .call _ hρ _ _ hst, hnd => by
    have hrv := hst.rvalid hnd
    obtain ⟨ihl, ihc⟩ := hst.frame_vals_live hnd
    refine ⟨fun id hm => ?_, fun a b hm => ?_⟩
    · simp only [stackValLabels, frameLabels, List.mem_append] at hm
      rcases hm with h1 | h2
      · obtain ⟨rg, hR⟩ := hρ.labels_in_R id h1
        exact hrv.labelsLive rg id hR
      · exact ihl id h2
    · simp only [stackValRefs, frameRefs, List.mem_append] at hm
      rcases hm with h1 | h2
      · exact (hρ.refs_in_R a b h1).toRefLiveOn (hrv.pushNonScope rfl rfl rfl)
      · exact ihc a b h2
  | _, _, _, _, _, _, .handler hh _ hst, hnd => by
    obtain ⟨ihl, ihc⟩ := hst.frame_vals_live hnd
    cases hh with
    | mk hcaps _ _ _ _ _ _ =>
      refine ⟨fun id hm => ?_, fun a b hm => ?_⟩
      · simp only [stackValLabels, frameLabels, List.mem_append] at hm
        rcases hm with h1 | h2
        · obtain ⟨_, hR⟩ := hcaps.labels_in_R id h1; cases hR
        · exact ihl id h2
      · simp only [stackValRefs, frameRefs, List.mem_append] at hm
        rcases hm with h1 | h2
        · rcases hcaps.refs_in_R a b h1 with ⟨_, _, hR⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hR⟩ <;> cases hR
        · exact ihc a b h2
  | _, _, _, _, _, _, .label _ _ _ _ _ hst, hnd => by
    obtain ⟨ihl, ihc⟩ := hst.frame_vals_live hnd
    exact ⟨fun id hm => List.Mem.tail _ (ihl id (by simpa [stackValLabels, frameLabels] using hm)),
           fun a b hm => ihc a b (by simpa [stackValRefs, frameRefs] using hm)⟩
  | _, _, _, _, _, _, .guard _ hcaps _ _ hst, hnd => by
    obtain ⟨ihl, ihc⟩ := hst.frame_vals_live hnd
    refine ⟨fun id hm => ?_, fun a b hm => ?_⟩
    · simp only [stackValLabels, frameLabels, List.mem_append] at hm
      rcases hm with h1 | h2
      · obtain ⟨_, hR⟩ := hcaps.labels_in_R id h1; cases hR
      · exact ihl id h2
    · simp only [stackValRefs, frameRefs, List.mem_append] at hm
      rcases hm with h1 | h2
      · rcases hcaps.refs_in_R a b h1 with ⟨_, _, hR⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hR⟩ <;> cases hR
      · exact ihc a b h2
  | _, _, _, _, _, _, .cell _ _ _ _ _ hst, hnd => by
    simp only [stackLiveCells, List.nodup_cons] at hnd
    obtain ⟨ihl, ihc⟩ := hst.frame_vals_live hnd.2
    exact ⟨fun id hm => ihl id (by simpa [stackValLabels, frameLabels] using hm),
           fun a b hm => (ihc a b (by simpa [stackValRefs, frameRefs] using hm)).mono_stack
             (fun _ hx => List.Mem.tail _ hx)⟩
  | _, _, _, _, _, _, .cellL _ _ _ _ hst, hnd => by
    simp only [stackLiveCells, List.nodup_cons] at hnd
    obtain ⟨ihl, ihc⟩ := hst.frame_vals_live hnd.2
    exact ⟨fun id hm => ihl id (by simpa [stackValLabels, frameLabels] using hm),
           fun a b hm => (ihc a b (by simpa [stackValRefs, frameRefs] using hm)).mono_stack
             (fun _ hx => List.Mem.tail _ hx)⟩
  | _, _, _, _, _, _, .lend _ _ _ _ _ hst, hnd => by
    obtain ⟨ihl, ihc⟩ := hst.frame_vals_live hnd
    exact ⟨fun id hm => ihl id (by simpa [stackValLabels, frameLabels] using hm),
           fun a b hm => ihc a b (by simpa [stackValRefs, frameRefs] using hm)⟩
  | _, _, _, _, _, _, .yield hv hst, hnd => by
    have hrv := hst.rvalid hnd
    obtain ⟨ihl, ihc⟩ := hst.frame_vals_live hnd
    refine ⟨fun id hm => ?_, fun a b hm => ?_⟩
    · simp only [stackValLabels, frameLabels, List.mem_append] at hm
      rcases hm with h1 | h2
      · obtain ⟨rg, hR⟩ := hv.labels_in_R id h1
        exact hrv.labelsLive rg id hR
      · exact ihl id h2
    · simp only [stackValRefs, frameRefs, List.mem_append] at hm
      rcases hm with h1 | h2
      · exact (hv.refs_in_R a b h1).toRefLiveOn (hrv.pushNonScope rfl rfl rfl)
      · exact ihc a b h2
  | _, _, _, _, _, _, .exit (stack := stack) (below := below) (fr := fr) _ hst hsp _ _ hafter hbelow, hnd => by
    obtain ⟨ihl, ihc⟩ := hst.frame_vals_live hnd
    have hndBelow : (stackLiveCells below).Nodup := by
      have hnd' : (stackLiveCells stack).Nodup := hnd
      rw [hsp, stackLiveCells_append] at hnd'
      have h2 := (List.nodup_append.mp hnd').2.1
      cases fr <;> simp [stackLiveCells] at h2 ⊢ <;> first | exact h2 | exact h2.2
    have hrvBelow := hbelow.rvalid hndBelow
    have hsubL : ∀ id, id ∈ stackLiveLabels below → id ∈ stackLiveLabels stack := by
      intro id hid
      rw [hsp, stackLiveLabels_append]
      apply List.mem_append_right
      cases fr <;> simp [stackLiveLabels, hid]
    have hsubC : ∀ a, a ∈ stackLiveCells below → a ∈ stackLiveCells stack := by
      intro a ha
      rw [hsp, stackLiveCells_append]
      apply List.mem_append_right
      cases fr <;> simp [stackLiveCells, ha]
    refine ⟨fun id hm => ?_, fun a b hm => ?_⟩
    · simp only [stackValLabels, frameLabels, List.mem_append] at hm
      rcases hm with h1 | h2
      · cases hafter with
        | yield hv =>
          obtain ⟨rg, hR⟩ := hv.labels_in_R id h1
          exact hsubL id (hrvBelow.labelsLive rg id hR)
        | invoke _ hc ha _ =>
          simp only [afterLabels, List.mem_append] at h1
          rcases h1 with h1a | h1b
          · obtain ⟨_, hR⟩ := hc.labels_in_R id h1a; cases hR
          · obtain ⟨rg, hR⟩ := ha.labels_in_R id h1b
            exact hsubL id (hrvBelow.labelsLive rg id hR)
      · exact ihl id h2
    · simp only [stackValRefs, frameRefs, List.mem_append] at hm
      rcases hm with h1 | h2
      · cases hafter with
        | yield hv =>
          exact ((hv.refs_in_R a b h1).toRefLiveOn hrvBelow).mono_stack hsubC
        | invoke _ hc ha _ =>
          simp only [afterRefs, List.mem_append] at h1
          rcases h1 with h1a | h1b
          · rcases hc.refs_in_R a b h1a with ⟨_, _, hR⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hR⟩ <;> cases hR
          · exact ((ha.refs_in_R a b h1b).toRefLiveOn hrvBelow).mono_stack hsubC
      · exact ihc a b h2
  | _, _, _, _, _, _, .loop hh _ _ hEq _ hρ _ _ hst, hnd => by
    have hrv := hst.rvalid hnd
    obtain ⟨ihl, ihc⟩ := hst.frame_vals_live hnd
    cases hh with
    | mk hcaps _ _ _ _ _ _ =>
      refine ⟨fun id hm => ?_, fun a b hm => ?_⟩
      · simp only [stackValLabels, frameLabels, List.mem_append] at hm
        rcases hm with (h1 | h2) | h3
        · obtain ⟨_, hR⟩ := hcaps.labels_in_R id h1; cases hR
        · rcases hEq with rfl | rfl
          · obtain ⟨rg, hR⟩ := hρ.labels_in_R id h2
            exact hrv.labelsLive rg id hR
          · obtain ⟨_, hR⟩ := hρ.labels_in_R id h2; cases hR
        · exact ihl id h3
      · simp only [stackValRefs, frameRefs, List.mem_append] at hm
        rcases hm with (h1 | h2) | h3
        · rcases hcaps.refs_in_R a b h1 with ⟨_, _, hR⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hR⟩ <;> cases hR
        · rcases hEq with rfl | rfl
          · exact (hρ.refs_in_R a b h2).toRefLiveOn (hrv.pushNonScope rfl rfl rfl)
          · rcases hρ.refs_in_R a b h2 with ⟨_, _, hR⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hR⟩ <;> cases hR
        · exact ihc a b h3

/-- For any unlaid cell `a` (`S.cells a = some _`) owned by `Frame.cell a` on a `StackOkR` stack,
    every label and cell mapped by `Ω.cellEnv a` lives strictly below `Frame.cell a`. -/
theorem StackOkR.cellEnv_live {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} :
    ∀ {R_in : RgnEnv} {st : List Frame} {inTy outTy : FTy} {inEff outEff : Row},
      StackOkR ctx S Ω R_in st inTy inEff RgnEnv.empty outTy outEff →
      (stackLiveCells st).Nodup →
      ∀ a ∈ stackLiveCells st,
        (∀ l t, S.laid a = some (l, t) → False) →
        (∀ rg id, Ω.cellEnv a rg = some (.lab id) → id ∈ stackLiveLabels st) ∧
        (∀ rg a' b' u', Ω.cellEnv a rg = some (.cellRef a' b' u') → a' ∈ stackLiveCells st ∧ a' ≠ a)
  | _, _, _, _, _, _, .nil _, _, _, h, _ => nomatch h
  | _, _, _, _, _, _, .call _ _ _ _ hst, hnd, a, hm, hnotL => hst.cellEnv_live hnd a hm hnotL
  | _, _, _, _, _, _, .handler _ _ hst, hnd, a, hm, hnotL => hst.cellEnv_live hnd a hm hnotL
  | _, _, _, _, _, _, .label _ _ _ _ _ hst, hnd, a, hm, hnotL => by
    obtain ⟨hl, hc⟩ := hst.cellEnv_live hnd a hm hnotL
    exact ⟨fun rg id hR => List.Mem.tail _ (hl rg id hR), hc⟩
  | _, _, _, _, _, _, .guard _ _ _ _ hst, hnd, a, hm, hnotL => hst.cellEnv_live hnd a hm hnotL
  | _, _, _, _, _, _, .cell _ hΩ _ _ _ hst, hnd, a, hm, hnotL => by
    simp only [stackLiveCells, List.nodup_cons, List.mem_cons] at hnd hm
    rcases hm with rfl | hm'
    · have hrv := hst.rvalid hnd.2
      rw [hΩ]
      exact ⟨fun rg id hR => hrv.labelsLive rg id hR,
             fun rg a' b' u' hR =>
               let hin := hrv.cellsLive rg a' b' u' hR
               ⟨List.Mem.tail _ hin, fun heq => hnd.1 (heq ▸ hin)⟩⟩
    · obtain ⟨hl, hc⟩ := hst.cellEnv_live hnd.2 a hm' hnotL
      exact ⟨hl, fun rg a' b' u' hR =>
        let ⟨hin, hne⟩ := hc rg a' b' u' hR
        ⟨List.Mem.tail _ hin, hne⟩⟩
  | _, _, _, _, _, _, .cellL hl _ _ _ hst, hnd, a, hm, hnotL => by
    simp only [stackLiveCells, List.nodup_cons, List.mem_cons] at hnd hm
    rcases hm with rfl | hm'
    · exact False.elim (hnotL _ _ hl)
    · obtain ⟨hlab, hc⟩ := hst.cellEnv_live hnd.2 a hm' hnotL
      exact ⟨hlab, fun rg a' b' u' hR =>
        let ⟨hin, hne⟩ := hc rg a' b' u' hR
        ⟨List.Mem.tail _ hin, hne⟩⟩
  | _, _, _, _, _, _, .lend _ _ _ _ _ hst, hnd, a, hm, hnotL => hst.cellEnv_live hnd a hm hnotL
  | _, _, _, _, _, _, .yield _ hst, hnd, a, hm, hnotL => hst.cellEnv_live hnd a hm hnotL
  | _, _, _, _, _, _, .exit _ hst _ _ _ _ _, hnd, a, hm, hnotL => hst.cellEnv_live hnd a hm hnotL
  | _, _, _, _, _, _, .loop _ _ _ _ _ _ _ _ hst, hnd, a, hm, hnotL => hst.cellEnv_live hnd a hm hnotL

/-- Region-branded store typing invariant. -/
structure StoreOkR (ctx : Ctx) (S : StoreTy) (Ω : ScopeStore) (store : Store Frame) : Prop where
  base : StoreOk ctx S store
  contsOkR : ∀ id seg, store.conts[id]? = some (some seg) →
      ∃ argTy retTy segEff eff u R_seg,
        S.conts id = some (argTy, retTy, eff, u) ∧
        argTy.hasAnyRgn = false ∧
        (∀ R_res, StackOkR ctx S Ω R_seg seg argTy segEff R_res retTy eff)
  cellsOkR : ∀ a v, store.cells[a]? = some (some v) →
      ∃ t, S.cells a = some t ∧ HasValR ctx S Ω (Ω.cellEnv a) v t

theorem StoreOkR.bumpLabel {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {store : Store Frame}
    (h : StoreOkR ctx S Ω store) :
    StoreOkR ctx S Ω { store with labels := store.labels + 1 } :=
  ⟨h.base.bumpLabel, h.contsOkR, h.cellsOkR⟩

theorem StoreOkR.addLabelStore {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {store : Store Frame}
    {t : FTy} {R_below : RgnEnv} (h : StoreOkR ctx S Ω store) :
    S.Extends (S.addLabel store.labels t) ∧
    Ω.Extends S (Ω.addLabel store.labels R_below) ∧
    StoreOkR ctx (S.addLabel store.labels t) (Ω.addLabel store.labels R_below)
      { store with labels := store.labels + 1 } := by
  have hfresh : S.labels store.labels = none := h.base.labelsFresh store.labels (Nat.le_refl _)
  obtain ⟨hextS, hbase⟩ := h.base.addLabelStore (t := t)
  have hextΩ : Ω.Extends S (Ω.addLabel store.labels R_below) := ScopeStore.extends_addLabel hfresh
  refine ⟨hextS, hextΩ, hbase, ?_, ?_⟩
  · intro id seg hget
    obtain ⟨argTy, retTy, segEff, eff, u, R_seg, hcid, hargNo, hseg⟩ := h.contsOkR id seg hget
    exact ⟨argTy, retTy, segEff, eff, u, R_seg, hextS.conts _ _ hcid, hargNo,
      fun R_res => (hseg R_res).mono hextS hextΩ⟩
  · intro a v hget
    obtain ⟨ct, hc, hv⟩ := h.cellsOkR a v hget
    exact ⟨ct, hextS.cells _ _ hc, hv.mono hextS hextΩ⟩

theorem StoreOkR.pushCont {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {store : Store Frame}
    {seg : List Frame} {argTy retTy : FTy} {segEff eff : Row} {u : UseClass} {R_seg : RgnEnv}
    (h : StoreOkR ctx S Ω store)
    (hargNo : argTy.hasAnyRgn = false)
    (hseg : ∀ R_res, StackOkR ctx S Ω R_seg seg argTy segEff R_res retTy eff) :
    S.Extends (S.addCont store.conts.length (argTy, retTy, eff, u)) ∧
    StoreOkR ctx (S.addCont store.conts.length (argTy, retTy, eff, u)) Ω
      { store with conts := store.conts ++ [some seg] } := by
  obtain ⟨hextS, hbase⟩ := h.base.pushCont (u := u) (hseg RgnEnv.empty).toStackOk
  have hextΩ := ScopeStore.Extends.refl S Ω
  refine ⟨hextS, hbase, ?_, ?_⟩
  · intro id s0 hget
    by_cases hlt : id < store.conts.length
    · rw [List.getElem?_append_left hlt] at hget
      obtain ⟨a, r, se, e, u', Rs, hcid, haNo, hs0⟩ := h.contsOkR id s0 hget
      exact ⟨a, r, se, e, u', Rs, hextS.conts _ _ hcid, haNo, fun R_res => (hs0 R_res).mono hextS hextΩ⟩
    · have hge : store.conts.length ≤ id := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge] at hget
      cases hd : id - store.conts.length with
      | zero =>
        rw [hd] at hget; simp at hget; subst hget
        have hid : id = store.conts.length := by omega
        subst hid
        exact ⟨argTy, retTy, segEff, eff, u, R_seg, by simp [StoreTy.addCont], hargNo,
          fun R_res => (hseg R_res).mono hextS hextΩ⟩
      | succ _ => rw [hd] at hget; simp at hget
  · intro a v hget
    obtain ⟨ct, hc, hv⟩ := h.cellsOkR a v hget
    exact ⟨ct, hextS.cells _ _ hc, hv.mono hextS hextΩ⟩

theorem StoreOkR.takeContStore {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {store : Store Frame}
    {id : Nat} {seg : List Frame} {conts' : Conts Frame}
    (h : StoreOkR ctx S Ω store)
    (htake : takeCont store.conts id = some (seg, conts')) :
    (∃ argTy retTy segEff eff u R_seg,
      S.conts id = some (argTy, retTy, eff, u) ∧
      argTy.hasAnyRgn = false ∧
      (∀ R_res, StackOkR ctx S Ω R_seg seg argTy segEff R_res retTy eff)) ∧
    StoreOkR ctx S Ω { store with conts := conts' } := by
  obtain ⟨_, hbase'⟩ := h.base.takeContStore htake
  refine ⟨h.contsOkR id seg (takeCont_getElem?_self htake), hbase', ?_, h.cellsOkR⟩
  intro k s0 hk
  by_cases hkid : k = id
  · subst hkid
    have hnone : conts'[k]? = some none := by
      have hgen : ∀ {cs cs' : Conts Frame} {i : Nat} {sg : List Frame},
          takeCont cs i = some (sg, cs') → cs'[i]? = some none := by
        intro cs
        induction cs with
        | nil => intro _ _ _ ht; simp [takeCont] at ht
        | cons c rest ih =>
          intro cs' i sg ht
          cases i with
          | zero =>
            cases c with
            | none => simp [takeCont] at ht
            | some _ => simp [takeCont] at ht; rcases ht with ⟨_, rfl⟩; rfl
          | succ i' =>
            simp only [takeCont] at ht
            cases hsub : takeCont rest i' with
            | none => simp [hsub] at ht
            | some res =>
              rcases res with ⟨_, r'⟩
              simp only [hsub, Option.some.injEq, Prod.mk.injEq] at ht
              rcases ht with ⟨_, rfl⟩
              simp only [List.getElem?_cons_succ]
              exact ih hsub
      exact hgen htake
    rw [hnone] at hk; cases hk
  · rw [takeCont_getElem?_ne htake hkid] at hk
    exact h.contsOkR k s0 hk

theorem StoreOkR.releaseCell {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {store : Store Frame}
    {a : Nat} {t : FTy}
    (h : StoreOkR ctx S Ω store) (hcell : S.cells a = some t) :
    StoreOkR ctx S Ω (store.release a) := by
  have hconts : (store.release a).conts = store.conts := by
    cases store; simp only [Store.release]; split <;> (try split) <;> rfl
  refine ⟨h.base.release hcell, by rw [hconts]; exact h.contsOkR, ?_⟩
  intro k v hk
  cases store with | mk conts labels cells mem held =>
  simp only [Store.release] at hk
  split at hk
  · split at hk <;> exact h.cellsOkR k v hk
  · by_cases hka : k = a
    · subst hka
      rw [Array.getElem?_setIfInBounds_self] at hk
      split at hk <;> cases hk
    · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hka)] at hk
      exact h.cellsOkR k v hk

theorem StoreOkR.releaseLaid {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {store : Store Frame}
    {a : Nat} {l : Laid} {t : FTy}
    (h : StoreOkR ctx S Ω store) (hlaid : S.laid a = some (l, t)) :
    StoreOkR ctx S Ω (store.release a) := by
  have ⟨_, hgeBase, _, _⟩ := h.base.laidMeta a l t hlaid
  have hconts : (store.release a).conts = store.conts := by
    cases store; simp only [Store.release]; split <;> (try split) <;> rfl
  have hcells : (store.release a).cells = store.cells := by
    cases store; simp only [Store.release, hgeBase, ↓reduceIte]; split <;> rfl
  refine ⟨h.base.releaseLaid hlaid, by rw [hconts]; exact h.contsOkR, by rw [hcells]; exact h.cellsOkR⟩

theorem StoreOkR.allocLaid {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {store : Store Frame}
    {l : Laid} {v : Value} {t : FTy} {R_below : RgnEnv}
    (hctx : ctx.Ok) (h : StoreOkR ctx S Ω store)
    (hcl : checkLaid ctx l t = true) (hv : HasValR ctx S Ω R_below v t) :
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
      S.Extends (S.addLaid a l t) ∧
      StoreOkR ctx (S.addLaid a l t) Ω store' := by
  obtain ⟨a, store', hall, hge, hfresh, hleNext, hnext', hblkSelf, hblkNe, hconts, hlabels, hcells, hextS, hbase⟩ :=
    h.base.allocLaid hctx hcl hv.toHasVal
  have hextΩ : Ω.Extends S Ω := ScopeStore.Extends.refl S Ω
  refine ⟨a, store', hall, hge, hfresh, hleNext, hnext', hblkSelf, hblkNe, hconts, hlabels, hcells, hextS,
    hbase, ?_, ?_⟩
  · rw [hconts]
    intro id seg hget
    obtain ⟨a0, r, se, e, u, Rs, hcid, haNo, hseg⟩ := h.contsOkR id seg hget
    exact ⟨a0, r, se, e, u, Rs, hextS.conts _ _ hcid, haNo, fun R_res => (hseg R_res).mono hextS hextΩ⟩
  · rw [hcells]
    intro k w hk
    obtain ⟨ct, hc, hwk⟩ := h.cellsOkR k w hk
    exact ⟨ct, hextS.cells _ _ hc, hwk.mono hextS hextΩ⟩

theorem StoreOkR.allocCell {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {store : Store Frame}
    {v : Value} {t : FTy} {R_below : RgnEnv}
    (h : StoreOkR ctx S Ω store)
    (hv : HasValR ctx S Ω R_below v t)
    (hroom : store.cells.size + 1 < memBase) :
    S.Extends (S.addCell store.cells.size t) ∧
    Ω.Extends S (Ω.addCell store.cells.size R_below) ∧
    StoreOkR ctx (S.addCell store.cells.size t) (Ω.addCell store.cells.size R_below)
      (store.alloc v) := by
  have hfresh : S.cells store.cells.size = none := h.base.cellsFresh store.cells.size (Nat.le_refl _)
  obtain ⟨hextS, hbase⟩ := h.base.allocCell hv.toHasVal hroom
  have hextΩ : Ω.Extends S (Ω.addCell store.cells.size R_below) := ScopeStore.extends_addCell hfresh
  have hconts : (store.alloc v).conts = store.conts := by cases store; rfl
  have hcells : (store.alloc v).cells = store.cells.push (some v) := by cases store; rfl
  refine ⟨hextS, hextΩ, hbase, ?_, ?_⟩
  · rw [hconts]
    intro id seg hget
    obtain ⟨a, r, se, e, u, Rs, hcid, haNo, hseg⟩ := h.contsOkR id seg hget
    exact ⟨a, r, se, e, u, Rs, hextS.conts _ _ hcid, haNo, fun R_res => (hseg R_res).mono hextS hextΩ⟩
  · rw [hcells]
    intro k w hk
    by_cases hlt : k < store.cells.size
    · rw [Array.getElem?_push_lt hlt] at hk
      have hk' : store.cells[k]? = some (some w) := by rw [Array.getElem?_eq_getElem hlt]; exact hk
      obtain ⟨ct, hc, hwk⟩ := h.cellsOkR k w hk'
      exact ⟨ct, hextS.cells _ _ hc, by rw [hextΩ.cells _ _ hc]; exact hwk.mono hextS hextΩ⟩
    · have hlt' : k < (store.cells.push (some v)).size := (Array.getElem?_eq_some_iff.mp hk).1
      simp only [Array.size_push] at hlt'
      have hkeq : k = store.cells.size := by omega
      subst hkeq
      simp only [Array.getElem?_push_size, Option.some.injEq] at hk
      subst hk
      exact ⟨t, by simp [StoreTy.addCell], by simp [ScopeStore.addCell]; exact hv.mono hextS hextΩ⟩

/-- Complete Layer-1 + Layer-2B region-branded runtime invariant preserved by EVERY step. -/
structure StateRgnOk (ctx : Ctx) (S : StoreTy) (Ω : ScopeStore) (s : Core.State) : Prop where
  env_tm : ∃ Γ t eff R,
      HasValsR ctx S Ω R s.env Γ ∧
      checkTm ctx Γ s.tm t eff = true ∧
      checkRegionsTm ctx Γ s.tm = true ∧
      StackOkR ctx S Ω R s.stack t eff RgnEnv.empty ctx.mainRet ctx.mainEff
  storeOk : StoreOkR ctx S Ω s.store
  ids : IdsUnique s.stack s.store.conts s.store.labels
  cellsUnique : CellsUnique s.stack s.store.conts s.store.cells.size s.store.mem.next
  cellsMatch : CellsMatchStore s.stack s.store.conts s.store.cells s.store.mem.blocks S.laid

theorem StateRgnOk.toStateOk {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {s : Core.State}
    (h : StateRgnOk ctx S Ω s) : StateOk ctx S s := by
  obtain ⟨Γ, t, eff, R, henv, hchk, _, hst⟩ := h.env_tm
  exact .mk henv.toHasVals (checkTm_sound hchk) hst.toStackOk h.storeOk.base h.ids

theorem stateRgnOk_init {ctx : Ctx} {p : Core.Program}
    (hp : ProgramRegionsOk ctx p) :
    StateRgnOk ctx StoreTy.empty ScopeStore.empty (Core.init p) := by
  have hinit := init_ok hp.prog
  cases hinit with
  | mk _ _ _ hstore hids =>
    exact
      { env_tm := ⟨[], ctx.mainRet, ctx.mainEff, RgnEnv.empty, .nil, hp.mainCheck, hp.mainRgn,
          .nil (Row.le_refl _)⟩
        storeOk := ⟨hstore, fun _ _ h => by simp [Core.init] at h, fun _ _ h => by simp [Core.init] at h⟩
        ids := hids
        cellsUnique := ⟨fun _ h => by simp [Core.init, stackLiveCells, contsLiveCells] at h,
                        by simp [Core.init, stackLiveCells, contsLiveCells]⟩
        cellsMatch := fun a => by
          simp [Core.init, stackLiveCells, contsLiveCells, StoreTy.empty] }

/-! ## Runtime Liveness & Borrow Invariants (`LabelsLive`, `LabelsLiveFull`, `CellsLive`, `CellsLiveFull`, `BorrowRespected`) -/

/-- **F4 Runtime Invariant (`LabelsLive`):**
    Every `.label id` occurring in the current environment has a live `Frame.label id` on `s.stack`. -/
def LabelsLive (s : Core.State) : Prop :=
  ∀ id ∈ valsLabels s.env, id ∈ stackLiveLabels s.stack

/-- **F4 Full-State Runtime Invariant (`LabelsLiveFull`):**
    Covers ALL runtime values across the entire CEK state (`s.env`, all frames on `s.stack`,
    all live continuation segments in `s.store.conts`, and all live cells in `s.store.cells`). -/
structure LabelsLiveFull (s : Core.State) : Prop where
  envLive : ∀ id ∈ valsLabels s.env, id ∈ stackLiveLabels s.stack
  stackLive : ∀ id ∈ stackValLabels s.stack, id ∈ stackLiveLabels s.stack
  contsLive : ∀ (cid : Nat) (seg : List Frame), s.store.conts[cid]? = some (some seg) →
      ∀ id ∈ stackValLabels seg, id ∈ stackLiveLabels seg
  cellsLive : ∀ (a : Nat) (cv : Value), s.store.cells[a]? = some (some cv) →
      ∀ id ∈ valLabels cv, id ∈ stackLiveLabels s.stack ++ contsLiveLabels s.store.conts

theorem LabelsLiveFull.toLabelsLive {s : Core.State} (h : LabelsLiveFull s) : LabelsLive s :=
  h.envLive

/-- A reference address `a` is live in `store`: either an unlaid live cell `< memBase`
    in `store.cells`, or a laid-out address `≥ memBase` inside a live block in `store.mem.blocks`. -/
def CellAddrLive (store : Store Frame) (a : Nat) : Prop :=
  (a < memBase ∧ ∃ cv, store.cells[a]? = some (some cv)) ∨
  (memBase ≤ a ∧ store.cells[a]? = none ∧
    ∃ base sz, store.mem.blocks[base]? = some sz ∧ base ≤ a ∧ a ≤ base + sz)

/-- **F5 Runtime Invariant (`CellsLive`):**
    Every `.ref a b path` occurring in the current environment points to a live cell in `s.store`. -/
def CellsLive (s : Core.State) : Prop :=
  ∀ a b, (a, b) ∈ valsRefs s.env → CellAddrLive s.store a

/-- **F5 Full-State Runtime Invariant (`CellsLiveFull`):**
    Covers ALL runtime values across the entire CEK state (`s.env`, all frames on `s.stack`,
    all live continuation segments in `s.store.conts`, and all live cells in `s.store.cells`). -/
structure CellsLiveFull (s : Core.State) : Prop where
  envLive : ∀ a b, (a, b) ∈ valsRefs s.env → CellAddrLive s.store a
  stackLive : ∀ a b, (a, b) ∈ stackValRefs s.stack → CellAddrLive s.store a
  contsLive : ∀ (cid : Nat) (seg : List Frame), s.store.conts[cid]? = some (some seg) →
      ∀ a b, (a, b) ∈ stackValRefs seg → CellAddrLive s.store a
  cellsLive : ∀ (a0 : Nat) (cv0 : Value), s.store.cells[a0]? = some (some cv0) →
      ∀ a b, (a, b) ∈ valRefs cv0 → CellAddrLive s.store a

theorem CellsLiveFull.toCellsLive {s : Core.State} (h : CellsLiveFull s) : CellsLive s :=
  h.envLive

/-- **F6 Structural Runtime Invariant (`BorrowRespected`):**
    1. Every active `Frame.lend uniq a b` targets a live cell in `s.store.cells`.
    2. Exclusive loan isolation: if the innermost active loan on cell `a` is exclusive
       `(true, a, bLoan)`, then every `.ref a b _` in `s.env` has `b = bLoan`.
    3. Shared loan immutability: there exists a well-typed typing `(Γ, t, eff)` of `(s.env, s.tm)`
       under which, whenever the innermost active loan on cell `a` is shared `(false, a, _)`,
       no local variable in `s.env` holds a mutable (`uniq = true`) reference to cell `a`. -/
structure BorrowRespected (ctx : Ctx) (S : StoreTy) (s : Core.State) : Prop where
  lendsLive : ∀ uniq a b, (uniq, a, b) ∈ activeLends s.stack →
      ∃ cv, s.store.cells[a]? = some (some cv)
  exclIsolated : ∀ a bLoan,
      (activeLends s.stack).find? (fun e => e.2.1 == a) = some (true, a, bLoan) →
      ∀ b, (a, b) ∈ valsRefs s.env → b = bLoan
  sharedNoMut : ∃ Γ t eff,
      HasVals ctx S s.env Γ ∧ HasTm ctx Γ s.tm t eff ∧
      (∀ a bLoan, (activeLends s.stack).find? (fun e => e.2.1 == a) = some (false, a, bLoan) →
        ∀ (i : Nat) b path uniq rg inner,
          s.env[i]? = some (Value.ref a b path) →
          Γ[i]? = some (FTy.ref uniq rg inner) →
          uniq = false)

private theorem refLiveOn_to_cellAddrLive {ctx : Ctx} {S : StoreTy} {store : Store Frame}
    {stack : List Frame} {a : Nat}
    (hstore : StoreOk ctx S store)
    (hmatch : CellsMatchStore stack store.conts store.cells store.mem.blocks S.laid)
    (hsub : ∀ x, x ∈ stackLiveCells stack → x ∈ stackLiveCells stack ++ contsLiveCells store.conts)
    (hrl : RefLiveOn ctx S stack a) : CellAddrLive store a := by
  rcases hrl with hmem | ⟨base, off, l, cellTy, fpath, lay, t, rfl, hlaid, hcl, hfol, hbase⟩
  · rcases (hmatch a).mp (hsub a hmem) with ⟨hlt, cv, hcv⟩ | ⟨hge, l, t, hlaid, hblk⟩
    · exact Or.inl ⟨hlt, cv, hcv⟩
    · have hnone : store.cells[a]? = none :=
        Array.getElem?_eq_none (by have := hstore.cellsBound; omega)
      exact Or.inr ⟨hge, hnone, a, l.size, hblk, Nat.le_refl _, by omega⟩
  · have ⟨_, hgeBase, _, _⟩ := hstore.laidMeta base l cellTy hlaid
    have hcl' := hcl
    simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl'
    have ⟨_, hspanLe⟩ := followLay_checkLay hcl'.1 hfol
    rcases (hmatch base).mp (hsub base hbase) with ⟨hlt, _⟩ | ⟨_, l', t', hl', hblk⟩
    · omega
    · rw [hlaid] at hl'; cases hl'
      have hnone : store.cells[base + off]? = none :=
        Array.getElem?_eq_none (by have := hstore.cellsBound; omega)
      exact Or.inr ⟨by omega, hnone, base, l.size, hblk, by omega, by omega⟩

private theorem refLiveOn_cont_to_cellAddrLive {ctx : Ctx} {S : StoreTy} {store : Store Frame}
    {stack seg : List Frame} {cid a : Nat}
    (hstore : StoreOk ctx S store)
    (hmatch : CellsMatchStore stack store.conts store.cells store.mem.blocks S.laid)
    (hget : store.conts[cid]? = some (some seg))
    (hrl : RefLiveOn ctx S seg a) : CellAddrLive store a := by
  have hsub : ∀ x, x ∈ stackLiveCells seg → x ∈ stackLiveCells stack ++ contsLiveCells store.conts :=
    fun x hx => List.mem_append_right _ (mem_stackLiveCells_of_conts_getElem? hget hx)
  rcases hrl with hmem | ⟨base, off, l, cellTy, fpath, lay, t, rfl, hlaid, hcl, hfol, hbase⟩
  · rcases (hmatch a).mp (hsub a hmem) with ⟨hlt, cv, hcv⟩ | ⟨hge, l, t, hlaid, hblk⟩
    · exact Or.inl ⟨hlt, cv, hcv⟩
    · have hnone : store.cells[a]? = none :=
        Array.getElem?_eq_none (by have := hstore.cellsBound; omega)
      exact Or.inr ⟨hge, hnone, a, l.size, hblk, Nat.le_refl _, by omega⟩
  · have ⟨_, hgeBase, _, _⟩ := hstore.laidMeta base l cellTy hlaid
    have hcl' := hcl
    simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl'
    have ⟨_, hspanLe⟩ := followLay_checkLay hcl'.1 hfol
    rcases (hmatch base).mp (hsub base hbase) with ⟨hlt, _⟩ | ⟨_, l', t', hl', hblk⟩
    · omega
    · rw [hlaid] at hl'; cases hl'
      have hnone : store.cells[base + off]? = none :=
        Array.getElem?_eq_none (by have := hstore.cellsBound; omega)
      exact Or.inr ⟨by omega, hnone, base, l.size, hblk, by omega, by omega⟩

/-- `StateRgnOk` implies full-state label liveness (`LabelsLiveFull`). -/
theorem StateRgnOk.labelsLiveFull {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {s : Core.State}
    (h : StateRgnOk ctx S Ω s) : LabelsLiveFull s := by
  obtain ⟨Γ, t, eff, R, henv, _, _, hst⟩ := h.env_tm
  have hnd := h.cellsUnique.stack_nodup
  have hrv := hst.rvalid hnd
  refine ⟨?_, (hst.frame_vals_live hnd).1, ?_, ?_⟩
  · intro id hm
    obtain ⟨rg, hR⟩ := henv.labels_in_R id hm
    exact hrv.labelsLive rg id hR
  · intro cid seg hget id hm
    obtain ⟨_, _, _, _, _, _, _, _, hseg⟩ := h.storeOk.contsOkR cid seg hget
    exact ((hseg RgnEnv.empty).frame_vals_live (h.cellsUnique.cont_nodup hget)).1 id hm
  · intro a cv hget id hm
    obtain ⟨_, _, hcvR⟩ := h.storeOk.cellsOkR a cv hget
    obtain ⟨rg, hR⟩ := hcvR.labels_in_R id hm
    have haLt : a < memBase :=
      Nat.lt_trans (Array.getElem?_eq_some_iff.mp hget).1 h.storeOk.base.cellsBound
    have hnotL : ∀ l t, S.laid a = some (l, t) → False := fun l t hl => by
      have := (h.storeOk.base.laidMeta a l t hl).2.1; omega
    have haIn : a ∈ stackLiveCells s.stack ++ contsLiveCells s.store.conts :=
      (h.cellsMatch a).mpr (Or.inl ⟨haLt, cv, hget⟩)
    rw [List.mem_append] at haIn
    rcases haIn with haStack | haConts
    · exact List.mem_append_left _ ((hst.cellEnv_live hnd a haStack hnotL).1 rg id hR)
    · obtain ⟨cid, seg, hsegGet, haSeg⟩ := exists_cont_of_mem_contsLiveCells haConts
      obtain ⟨_, _, _, _, _, _, _, _, hseg⟩ := h.storeOk.contsOkR cid seg hsegGet
      have hidSeg := ((hseg RgnEnv.empty).cellEnv_live (h.cellsUnique.cont_nodup hsegGet) a haSeg hnotL).1 rg id hR
      exact List.mem_append_right _ (mem_stackLiveLabels_of_conts_getElem? hsegGet hidSeg)

/-- `StateRgnOk` implies full-state cell liveness (`CellsLiveFull`). -/
theorem StateRgnOk.cellsLiveFull {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {s : Core.State}
    (h : StateRgnOk ctx S Ω s) : CellsLiveFull s := by
  obtain ⟨Γ, t, eff, R, henv, _, _, hst⟩ := h.env_tm
  have hnd := h.cellsUnique.stack_nodup
  have hrv := hst.rvalid hnd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hm
    exact refLiveOn_to_cellAddrLive h.storeOk.base h.cellsMatch (fun _ hx => List.mem_append_left _ hx)
      ((henv.refs_in_R a b hm).toRefLiveOn hrv)
  · intro a b hm
    exact refLiveOn_to_cellAddrLive h.storeOk.base h.cellsMatch (fun _ hx => List.mem_append_left _ hx)
      ((hst.frame_vals_live hnd).2 a b hm)
  · intro cid seg hget a b hm
    obtain ⟨_, _, _, _, _, _, _, _, hseg⟩ := h.storeOk.contsOkR cid seg hget
    exact refLiveOn_cont_to_cellAddrLive h.storeOk.base h.cellsMatch hget
      (((hseg RgnEnv.empty).frame_vals_live (h.cellsUnique.cont_nodup hget)).2 a b hm)
  · intro a0 cv0 hget a b hm
    obtain ⟨_, _, hcvR⟩ := h.storeOk.cellsOkR a0 cv0 hget
    have ha0Lt : a0 < memBase :=
      Nat.lt_trans (Array.getElem?_eq_some_iff.mp hget).1 h.storeOk.base.cellsBound
    have hnotL : ∀ l t, S.laid a0 = some (l, t) → False := fun l t hl => by
      have := (h.storeOk.base.laidMeta a0 l t hl).2.1; omega
    have ha0In := (h.cellsMatch a0).mpr (Or.inl ⟨ha0Lt, cv0, hget⟩)
    rw [List.mem_append] at ha0In
    rcases ha0In with ha0Stack | ha0Conts
    · have hlive0 := (hst.cellEnv_live hnd a0 ha0Stack hnotL).2
      have hrl : RefLiveOn ctx S s.stack a := by
        rcases hcvR.refs_in_R a b hm with ⟨rg, u, hR⟩ | ⟨base, off, l, cellTy, fpath, lay, t, rg, u, hEq, hl, hcl, hfol, hR⟩
        · exact Or.inl (hlive0 rg a b u hR).1
        · exact Or.inr ⟨base, off, l, cellTy, fpath, lay, t, hEq, hl, hcl, hfol, (hlive0 rg base b u hR).1⟩
      exact refLiveOn_to_cellAddrLive h.storeOk.base h.cellsMatch (fun _ hx => List.mem_append_left _ hx) hrl
    · obtain ⟨cid, seg, hsegGet, ha0Seg⟩ := exists_cont_of_mem_contsLiveCells ha0Conts
      obtain ⟨_, _, _, _, _, _, _, _, hseg⟩ := h.storeOk.contsOkR cid seg hsegGet
      have hlive0 := ((hseg RgnEnv.empty).cellEnv_live (h.cellsUnique.cont_nodup hsegGet) a0 ha0Seg hnotL).2
      have hrl : RefLiveOn ctx S seg a := by
        rcases hcvR.refs_in_R a b hm with ⟨rg, u, hR⟩ | ⟨base, off, l, cellTy, fpath, lay, t, rg, u, hEq, hl, hcl, hfol, hR⟩
        · exact Or.inl (hlive0 rg a b u hR).1
        · exact Or.inr ⟨base, off, l, cellTy, fpath, lay, t, hEq, hl, hcl, hfol, (hlive0 rg base b u hR).1⟩
      exact refLiveOn_cont_to_cellAddrLive h.storeOk.base h.cellsMatch hsegGet hrl

private theorem StackOkR.lends_in_unlaid {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} :
    ∀ {R_in R_out : RgnEnv} {st : List Frame} {inTy outTy : FTy} {inEff outEff : Row},
      StackOkR ctx S Ω R_in st inTy inEff R_out outTy outEff →
      ∀ u a b, (u, a, b) ∈ activeLends st → ∃ ct, S.cells a = some ct
  | _, _, _, _, _, _, _, .nil _, _, _, _, h => nomatch h
  | _, _, _, _, _, _, _, .call _ _ _ _ hst, u, a, b, hm => hst.lends_in_unlaid u a b hm
  | _, _, _, _, _, _, _, .handler _ _ hst, u, a, b, hm => hst.lends_in_unlaid u a b hm
  | _, _, _, _, _, _, _, .label _ _ _ _ _ hst, u, a, b, hm => hst.lends_in_unlaid u a b hm
  | _, _, _, _, _, _, _, .guard _ _ _ _ hst, u, a, b, hm => hst.lends_in_unlaid u a b hm
  | _, _, _, _, _, _, _, .cell _ _ _ _ _ hst, u, a, b, hm => hst.lends_in_unlaid u a b hm
  | _, _, _, _, _, _, _, .cellL _ _ _ _ hst, u, a, b, hm => hst.lends_in_unlaid u a b hm
  | _, _, _, _, _, _, _, .lend hc _ _ _ _ hst, u, a, b, hm => by
    simp only [activeLends, List.mem_cons] at hm
    rcases hm with hEq | hm'
    · cases hEq; exact ⟨_, hc⟩
    · exact hst.lends_in_unlaid u a b hm'
  | _, _, _, _, _, _, _, .yield _ hst, u, a, b, hm => hst.lends_in_unlaid u a b hm
  | _, _, _, _, _, _, _, .exit _ hst _ _ _ _ _, u, a, b, hm => hst.lends_in_unlaid u a b hm
  | _, _, _, _, _, _, _, .loop _ _ _ _ _ _ _ _ hst, u, a, b, hm => hst.lends_in_unlaid u a b hm

/-- `StateRgnOk` implies `BorrowRespected` (F6). -/
theorem StateRgnOk.borrowRespected {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {s : Core.State}
    (h : StateRgnOk ctx S Ω s) : BorrowRespected ctx S s := by
  obtain ⟨Γ, t, eff, R, henv, hchk, _, hst⟩ := h.env_tm
  have hnd := h.cellsUnique.stack_nodup
  have hrv := hst.rvalid hnd
  have hlends := hst.lends_in_cells hnd
  have hcellLtBase : ∀ a ct, S.cells a = some ct → a < memBase := fun a ct hc => by
    have halt : a < s.store.cells.size :=
      match Nat.lt_or_ge a s.store.cells.size with
      | .inl hlt => hlt
      | .inr hge => by have := h.storeOk.base.cellsFresh a hge; rw [this] at hc; cases hc
    exact Nat.lt_trans halt h.storeOk.base.cellsBound
  refine ⟨?_, ?_, Γ, t, eff, henv.toHasVals, checkTm_sound hchk, ?_⟩
  · intro u a b hm
    obtain ⟨ct, hct⟩ := hst.lends_in_unlaid u a b hm
    have hlt := hcellLtBase a ct hct
    rcases (h.cellsMatch a).mp (List.mem_append_left _ (hlends u a b hm)) with ⟨_, cv, hcv⟩ | ⟨hge, _⟩
    · exact ⟨cv, hcv⟩
    · omega
  · intro a bLoan hfind b hm
    have hmemLend : (true, a, bLoan) ∈ activeLends s.stack := List.mem_of_find?_eq_some hfind
    obtain ⟨ct, hct⟩ := hst.lends_in_unlaid true a bLoan hmemLend
    have hlt := hcellLtBase a ct hct
    rcases henv.refs_in_R a b hm with ⟨rg, u, hR⟩ | ⟨base, off, l, cellTy, _, _, _, _, _, hEq, hl, _, _, _⟩
    · exact hrv.exclIso a bLoan hfind rg b u hR
    · have hgeBase := (h.storeOk.base.laidMeta base l cellTy hl).2.1
      omega
  · intro a bLoan hfind i b path uniq rg inner hgetE hgetG
    have hvalR := henv.getElem?_both hgetE hgetG
    cases hvalR with
    | ref _ _ _ hR _ => exact hrv.sharedNoMut a bLoan hfind rg b uniq hR

/-- Initial states trivially satisfy `LabelsLive`, `CellsLive`, and `BorrowRespected`. -/
theorem labelsLive_init (p : Core.Program) : LabelsLive (Core.init p) := by
  intro id h; simp [Core.init, valsLabels] at h

theorem cellsLive_init (p : Core.Program) : CellsLive (Core.init p) := by
  intro a b h; simp [Core.init, valsRefs] at h

theorem borrowRespected_init {ctx : Ctx} {p : Core.Program} (hp : ProgramOk ctx p) :
    BorrowRespected ctx StoreTy.empty (Core.init p) :=
  ⟨fun _ _ _ h => by simp [Core.init, activeLends] at h,
   fun _ _ hfind => by simp [Core.init, activeLends] at hfind,
   [], ctx.mainRet, ctx.mainEff, .nil, hp.mainOk,
   fun _ _ hfind => by simp [Core.init, activeLends] at hfind⟩

/-! ## Single-Step Fault Elimination Theorems (F4, F5, F6) -/

/-- **F4 Elimination (`labelsLive_no_deadLabel`):**
    If `LabelsLive s` holds and an atom in `s.env` evaluates to `.label id`,
    then `findLabel Frame.asLabel id s.stack ≠ none` (so `Fault.deadLabel` cannot occur). -/
theorem labelsLive_no_deadLabel {s : Core.State} {a : Atom} {id : Nat}
    (hlive : LabelsLive s) (ha : a.eval s.env = some (.label id)) :
    findLabel Frame.asLabel id s.stack ≠ none := by
  have hmem : id ∈ valsLabels s.env := valLabels_evalAtom_subset ha (by simp [valLabels])
  exact findLabel_ne_none_of_mem (hlive id hmem)

/-- **F5 Elimination (`cellsLive_no_deadCell`):**
    If `CellsLive s` holds and `evalAtoms s.env args = some (.ref a b path :: rest)`,
    then `s.store.cells[a]? ≠ some none` (so unlaid `Fault.deadCell` cannot occur). -/
theorem cellsLive_no_deadCell {s : Core.State} {args : List Atom}
    {a b : Nat} {path : List PathStep} {rest : List Value}
    (hlive : CellsLive s) (heval : evalAtoms s.env args = some (.ref a b path :: rest)) :
    s.store.cells[a]? ≠ some none := by
  have hmem : (a, b) ∈ valsRefs s.env := valRefs_evalAtoms_head heval
  rcases hlive a b hmem with ⟨_, cv, hcv⟩ | ⟨_, hnone, _⟩
  · intro hdead; rw [hcv] at hdead; cases hdead
  · intro hdead; rw [hnone] at hdead; cases hdead

/-- **F6 Exclusive/Shared Borrow Safety (`exclusive_borrow_safety`):**
    Derived from `StateOk ctx S s` and `BorrowRespected ctx S s`:
    1. While an exclusive loan `(true, a, bLoan)` is innermost on cell `a`, any memory access to `a`
       MUST use borrow `bLoan`.
    2. While a shared loan `(false, a, _)` is innermost on cell `a`, no well-typed `.mem` op can
       be `store` or `swap` on `a`. -/
theorem exclusive_borrow_safety {ctx : Ctx} {S : StoreTy} {s : Core.State}
    {op : MemOp} {args : List Atom} {body : Tm}
    {a b : Nat} {path : List PathStep} {rest : List Value}
    (_hs : StateOk ctx S s)
    (hbr : BorrowRespected ctx S s)
    (htm : s.tm = .mem op args body)
    (heval : evalAtoms s.env args = some (.ref a b path :: rest)) :
    (∀ bLoan, (activeLends s.stack).find? (fun e => e.2.1 == a) = some (true, a, bLoan) → b = bLoan) ∧
    (∀ bLoan, (activeLends s.stack).find? (fun e => e.2.1 == a) = some (false, a, bLoan) →
      op ≠ .store ∧ op ≠ .swap) := by
  refine ⟨fun bLoan hfind => ?_, fun bLoan hfind => ?_⟩
  · exact hbr.exclIsolated a bLoan hfind b (valRefs_evalAtoms_head heval)
  · obtain ⟨Γ, tmTy, tmEff, _, htmOk, hshared⟩ := hbr.sharedNoMut
    have htmMem : HasTm ctx Γ (.mem op args body) tmTy tmEff := htm ▸ htmOk
    cases htmMem with
    | mem hmem _ =>
      cases hmem with
      | load _ | tag _ | focusSingle _ _ _ _
      | loadL _ | storeL _ _ | swapL _ _ | tagL _ _ | focusLSingle _ _ _ _ _ _ =>
        exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
      | store ha _ =>
        cases ha with
        | var hvar =>
          have hget := evalAtom_of_evalAtoms_cons heval
          simp only [Atom.eval] at hget
          have hfalse := hshared a bLoan hfind _ b path true _ _ hget hvar
          cases hfalse
      | swap ha _ =>
        cases ha with
        | var hvar =>
          have hget := evalAtom_of_evalAtoms_cons heval
          simp only [Atom.eval] at hget
          have hfalse := hshared a bLoan hfind _ b path true _ _ hget hvar
          cases hfalse

/-! ## Region-Branded Evaluation, Pattern Matching, Memory Ops, `callFn`, `deliver`, `leave`, `apply` -/

theorem atom_eval_okR {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    {env : Env} {Γ : TEnv} {a : Atom} {t : FTy}
    (henv : HasValsR ctx S Ω R env Γ) (ha : HasAtom Γ a t) :
    ∃ v, a.eval env = some v ∧ HasValR ctx S Ω R v t := by
  cases ha with
  | var hi =>
    obtain ⟨v, hv, hvt⟩ := henv.getElem? hi
    exact ⟨v, hv, hvt⟩
  | int n => exact ⟨.int n, rfl, .int n⟩

theorem atoms_eval_okR {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    {env : Env} {Γ : TEnv} (henv : HasValsR ctx S Ω R env Γ) :
    ∀ {args : List Atom} {ts : List FTy},
      HasAtoms Γ args ts →
      ∃ vs, evalAtoms env args = some vs ∧ HasValsR ctx S Ω R vs ts
  | _, _, .nil => ⟨[], rfl, .nil⟩
  | _, _, .cons ha has => by
    obtain ⟨v, hv, hvt⟩ := atom_eval_okR henv ha
    obtain ⟨vs, hvs, hvst⟩ := atoms_eval_okR henv has
    exact ⟨v :: vs, by simp [evalAtoms, hv, hvs], .cons hvt hvst⟩

theorem follow_okR {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    (hctx : ctx.Ok) :
    ∀ {path : List Nat} {v : Value} {t0 t : FTy},
      HasValR ctx S Ω R v t0 →
      followTy ctx t0 path = some t →
      ∃ w, v.follow path = some w ∧ HasValR ctx S Ω R w t
  | [], v, _, _, hv, hf => by
    simp [followTy] at hf; subst hf
    exact ⟨v, rfl, hv⟩
  | i :: path, v, t0, t, hv, hf => by
    cases t0 with
    | data id =>
      simp only [followTy] at hf
      cases hd : ctx.data? id with
      | none => simp [hd] at hf
      | some d =>
        simp only [hd] at hf
        cases hc : d.ctors with
        | nil => simp [hc] at hf
        | cons c rest =>
          cases rest with
          | cons _ _ => simp [hc] at hf
          | nil =>
            simp only [hc] at hf
            cases hfi : c.fields[i]? with
            | none => simp [hfi] at hf
            | some ft =>
              simp only [hfi] at hf
              cases hv with
              | data hctor hvs =>
                obtain ⟨d', hd', hcMem⟩ := hctx.ctorByTag_sound _ _ _ hctor
                rw [hd] at hd'; cases hd'
                rw [hc, List.mem_singleton] at hcMem
                cases hcMem
                obtain ⟨fv, hfv, hfvt⟩ := hvs.getElem? hfi
                obtain ⟨w, hw, hwt⟩ := follow_okR hctx hfvt hf
                exact ⟨w, by simp [Value.follow, hfv, hw], hwt⟩
    | int | unit | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [followTy] at hf

theorem rhs_eval_okR {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    (hctx : ctx.Ok) (hrgn : ctx.RegionsOk)
    {env : Env} {Γ : TEnv} {rhs : Rhs} {t : FTy}
    (henv : HasValsR ctx S Ω R env Γ) (hrhs : HasRhs ctx Γ rhs t) :
    (∃ p args vs, rhs = .prim p args ∧ evalAtoms env args = some vs ∧ p.eval vs = none) ∨
    (∃ v, rhs.eval env = some v ∧ HasValR ctx S Ω R v t) := by
  cases hrhs with
  | atom ha =>
    obtain ⟨v, hv, hvt⟩ := atom_eval_okR henv ha
    exact Or.inr ⟨v, hv, hvt⟩
  | place hpl =>
    cases hpl with
    | mk hget hfol =>
      obtain ⟨v0, hv0, hv0t⟩ := henv.getElem? hget
      obtain ⟨w, hw, hwt⟩ := follow_okR hctx hv0t hfol
      exact Or.inr ⟨w, by simp [Rhs.eval, Place.eval, hv0, hw], hwt⟩
  | prim hsig hargs =>
    obtain ⟨vs, hvs, _⟩ := atoms_eval_okR henv hargs
    cases hp : _root_.Glorious.Prim.eval _ vs with
    | none => exact Or.inl ⟨_, _, vs, rfl, hvs, hp⟩
    | some v =>
      obtain ⟨rEq, n, rfl⟩ := prim_eval_int_val hsig hp
      subst rEq
      exact Or.inr ⟨.int n, by simp [Rhs.eval, hvs, hp], .int n⟩
  | unit => exact Or.inr ⟨.data 0 [], by simp [Rhs.eval, evalAtoms], .unit⟩
  | construct hctor hargs =>
    obtain ⟨vs, hvs, hvst⟩ := atoms_eval_okR henv hargs
    exact Or.inr ⟨.data _ vs, by simp [Rhs.eval, hvs], .data hctor hvst⟩
  | closure hfn hcaps =>
    obtain ⟨vs, hvs, hvst⟩ := atoms_eval_okR henv hcaps
    have hcapsEmpty := hvst.to_empty_of_noRgn hctx hrgn (hrgn.capsNoRgn _ _ hfn)
    exact Or.inr ⟨.clo _ vs, by simp [Rhs.eval, hvs], .clo hfn hcapsEmpty⟩

mutual

theorem pat_match_okR {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    (hctx : ctx.Ok) :
    ∀ {p : Pat} {v : Value} {t : FTy} {bs : List FTy} {ws : List Value},
      HasPat ctx p t bs → HasValR ctx S Ω R v t → p.matchVal v = some ws →
      HasValsR ctx S Ω R ws bs
  | _, _, _, _, _, .wild _, _, hm => by simp [Pat.matchVal] at hm; subst hm; exact .nil
  | _, _, _, _, _, .bind _, hv, hm => by simp [Pat.matchVal] at hm; subst hm; exact .cons hv .nil
  | _, _, _, _, _, .int _, hv, hm => by
    cases hv with
    | int _ => simp only [Pat.matchVal] at hm; split at hm <;> simp_all; exact .nil
  | _, _, _, _, _, .unit, hv, hm => by
    cases hv with
    | unit => simp [Pat.matchVal, Pat.matchVals] at hm; subst hm; exact .nil
  | _, _, _, _, _, .ctor hctor hps, hv, hm => by
    cases hv with
    | data hctor' hvs =>
      simp only [Pat.matchVal] at hm
      split at hm
      · next htag =>
        subst htag
        rw [hctor] at hctor'
        simp only [Option.some.injEq, Prod.mk.injEq] at hctor'
        rcases hctor' with ⟨_, rfl⟩
        exact pats_match_okR hctx hps hvs hm
      · cases hm

theorem pats_match_okR {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    (hctx : ctx.Ok) :
    ∀ {ps : List Pat} {vs : List Value} {ts bs : List FTy} {ws : List Value},
      HasPats ctx ps ts bs → HasValsR ctx S Ω R vs ts → Pat.matchVals ps vs = some ws →
      HasValsR ctx S Ω R ws bs
  | _, _, _, _, _, .nil, .nil, hm => by simp [Pat.matchVals] at hm; subst hm; exact .nil
  | p :: ps, v :: vs, _, _, _, .cons hp hps, .cons hv hvs, hm => by
    simp only [Pat.matchVals] at hm
    cases h1 : p.matchVal v with
    | none => simp [h1] at hm
    | some w1 =>
      cases h2 : Pat.matchVals ps vs with
      | none => simp [h1, h2] at hm
      | some w2 =>
        simp only [h1, h2, Option.some.injEq] at hm
        subst hm
        exact (pat_match_okR hctx hp hv h1).append (pats_match_okR hctx hps hvs h2)

end

theorem part_okR {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    (hctx : ctx.Ok) :
    ∀ {path : List PathStep} {v : Value} {t0 t : FTy},
      HasValR ctx S Ω R v t0 →
      partTy ctx t0 path = some t →
      (∀ s ∈ path, s.tag = none) →
      ∃ w, v.part path = some w ∧ HasValR ctx S Ω R w t
  | [], v, _, _, hv, hp, _ => by
    simp [partTy] at hp; subst hp
    exact ⟨v, rfl, hv⟩
  | s :: path, v, t0, t, hv, hp, hnone => by
    have hsNone : s.tag = none := hnone s (List.Mem.head _)
    have hrestNone : ∀ s' ∈ path, s'.tag = none := fun s' hm => hnone s' (List.Mem.tail _ hm)
    cases t0 with
    | data id =>
      simp only [partTy, hsNone] at hp
      cases hd : ctx.data? id with
      | none => simp [hd] at hp
      | some d =>
        simp only [hd] at hp
        cases hc : d.ctors with
        | nil => simp [hc] at hp
        | cons c rest =>
          cases rest with
          | cons _ _ => simp [hc] at hp
          | nil =>
            simp only [hc] at hp
            cases hfi : c.fields[s.field]? with
            | none => simp [hfi] at hp
            | some ft =>
              simp only [hfi, Option.bind_some] at hp
              cases hv with
              | data hctor hvs =>
                obtain ⟨d', hd', hcMem⟩ := hctx.ctorByTag_sound _ _ _ hctor
                rw [hd] at hd'; cases hd'
                rw [hc, List.mem_singleton] at hcMem
                cases hcMem
                obtain ⟨fv, hfv, hfvt⟩ := hvs.getElem? hfi
                obtain ⟨w, hw, hwt⟩ := part_okR hctx hfvt hp hrestNone
                exact ⟨w, by simp [Value.part, PathStep.fits, hsNone, hfv, hw], hwt⟩
    | int | unit | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [partTy] at hp

theorem putPart_okR {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    (hctx : ctx.Ok) :
    ∀ {path : List PathStep} {v w : Value} {t0 t : FTy},
      HasValR ctx S Ω R v t0 →
      partTy ctx t0 path = some t →
      (∀ s ∈ path, s.tag = none) →
      HasValR ctx S Ω R w t →
      ∃ v', v.putPart path w = some v' ∧ HasValR ctx S Ω R v' t0
  | [], _, w, _, _, _, hp, _, hw => by
    simp [partTy] at hp; subst hp
    exact ⟨w, rfl, hw⟩
  | s :: path, v, w, t0, t, hv, hp, hnone, hw => by
    have hsNone : s.tag = none := hnone s (List.Mem.head _)
    have hrestNone : ∀ s' ∈ path, s'.tag = none := fun s' hm => hnone s' (List.Mem.tail _ hm)
    cases t0 with
    | data id =>
      simp only [partTy, hsNone] at hp
      cases hd : ctx.data? id with
      | none => simp [hd] at hp
      | some d =>
        simp only [hd] at hp
        cases hc : d.ctors with
        | nil => simp [hc] at hp
        | cons c rest =>
          cases rest with
          | cons _ _ => simp [hc] at hp
          | nil =>
            simp only [hc] at hp
            cases hfi : c.fields[s.field]? with
            | none => simp [hfi] at hp
            | some ft =>
              simp only [hfi, Option.bind_some] at hp
              cases hv with
              | data hctor hvs =>
                obtain ⟨d', hd', hcMem⟩ := hctx.ctorByTag_sound _ _ _ hctor
                rw [hd] at hd'; cases hd'
                rw [hc, List.mem_singleton] at hcMem
                cases hcMem
                obtain ⟨fv, hfv, hfvt⟩ := hvs.getElem? hfi
                obtain ⟨fv', hfv', hfv't⟩ := putPart_okR hctx hfvt hp hrestNone hw
                exact ⟨.data _ (_root_.List.set _ s.field fv'),
                  by simp [Value.putPart, PathStep.fits, hsNone, hfv, hfv'],
                  .data hctor (hvs.set hfi hfv't)⟩
    | int | unit | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [partTy] at hp

theorem partTy_append_single {ctx : Ctx} {t0 : FTy} {path : List PathStep} {id : Nat}
    {d : DataDecl} {c : CtorDecl} {i : Nat} {ft : FTy}
    (hp : partTy ctx t0 path = some (.data id))
    (hd : ctx.data? id = some d) (hctors : d.ctors = [c]) (hf : c.fields[i]? = some ft) :
    partTy ctx t0 (path ++ [⟨none, i⟩]) = some ft := by
  induction path generalizing t0 with
  | nil =>
    simp only [partTy, Option.some.injEq] at hp
    subst hp
    simp [partTy, hd, hctors, hf]
  | cons s rest ih =>
    cases t0 with
    | data id0 =>
      simp only [List.cons_append, partTy] at hp ⊢
      cases hd0 : ctx.data? id0 with
      | none => simp [hd0] at hp
      | some d0 =>
        simp only [hd0] at hp ⊢
        cases htag : s.tag with
        | none =>
          simp only [htag] at hp ⊢
          cases hc0 : d0.ctors with
          | nil => simp [hc0] at hp
          | cons c0 r0 =>
            cases r0 with
            | cons _ _ => simp [hc0] at hp
            | nil =>
              simp only [hc0] at hp ⊢
              cases hfi0 : c0.fields[s.field]? with
              | none => simp [hfi0] at hp
              | some ft0 =>
                simp only [hfi0, Option.bind_some] at hp ⊢
                exact ih hp
        | some tag =>
          simp only [htag] at hp ⊢
          cases hfind : d0.ctors.find? (·.tag == tag) with
          | none => simp [hfind] at hp
          | some c0 =>
            simp only [hfind] at hp ⊢
            cases hfi0 : c0.fields[s.field]? with
            | none => simp [hfi0] at hp
            | some ft0 =>
              simp only [hfi0, Option.bind_some] at hp ⊢
              exact ih hp
    | int | unit | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [partTy] at hp

mutual

/-- Every `HasVal` value of a pure-byte `checkLay`-valid type lifts unconditionally to `HasValR`
    in ANY `RgnEnv` (pure-byte types contain no regions, closures, labels, or references). -/
theorem checkLay_hasVal_to_hasValR {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    (hctx : ctx.Ok) :
    ∀ {l : Lay} {v : Value} {t : FTy},
      checkLay ctx l t = true → HasVal ctx S v t → HasValR ctx S Ω R v t
  | .int _ _, _, t, hchk, hv => by
    cases t with
    | int => cases hv with | int n => exact .int n
    | _ => simp [checkLay] at hchk
  | .fields tag fs, _, t, hchk, hv => by
    cases t with
    | unit => cases hv with | unit => exact .unit
    | data id =>
      simp only [checkLay] at hchk
      cases hd : ctx.data? id with
      | none => simp [hd] at hchk
      | some d =>
        simp only [hd] at hchk
        cases hct : d.ctors with
        | nil => simp [hct] at hchk
        | cons c rest =>
          cases rest with
          | cons _ _ => simp [hct] at hchk
          | nil =>
            rcases c with ⟨ctag, fts⟩
            simp only [hct, Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨rfl, _⟩, hcf⟩
            cases hv with
            | data hctor hvs =>
              obtain ⟨d', hd', hmem⟩ := hctx.ctorByTag_sound _ _ _ hctor
              rw [hd] at hd'; cases hd'
              rw [hct, List.mem_singleton] at hmem
              cases hmem
              exact .data hctor (checkLayFields_hasVals_to_hasValsR hctx hcf hvs)
    | _ => simp [checkLay] at hchk
  | .tagged cs, _, t, hchk, hv => by
    cases t with
    | data id =>
      simp only [checkLay] at hchk
      cases hd : ctx.data? id with
      | none => simp [hd] at hchk
      | some d =>
        simp only [hd, Bool.and_eq_true] at hchk
        rcases hchk with ⟨⟨⟨_, _⟩, hall⟩, hct⟩
        cases hv with
        | data hctor hvs =>
          rename_i tag vs fts
          obtain ⟨d', hd', hmem⟩ := hctx.ctorByTag_sound _ _ _ hctor
          rw [hd] at hd'; cases hd'
          have his : (cs.lookup tag).isSome = true := List.all_eq_true.mp hall ⟨tag, fts⟩ hmem
          cases hlk : cs.lookup tag with
          | none => rw [hlk] at his; simp at his
          | some fs =>
            exact checkLayTagged_hasVals_to_hasValR hctx hct hlk hctor hvs
    | _ => simp [checkLay] at hchk
  | .addr, _, _, hchk, _ | .pointer, _, _, hchk, _ | .boxed _, _, _, hchk, _
  | .callable, _, _, hchk, _ | .held, _, _, hchk, _ | .nothing, _, _, hchk, _ => by
    simp [checkLay] at hchk
termination_by l _ _ _ _ => sizeOf l

theorem checkLayFields_hasVals_to_hasValsR {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    (hctx : ctx.Ok) :
    ∀ {fs : List (Nat × Lay)} {vs : List Value} {ts : List FTy},
      checkLayFields ctx fs ts = true → HasVals ctx S vs ts → HasValsR ctx S Ω R vs ts
  | [], [], [], _, .nil => .nil
  | (_, l) :: fs, v :: vs, t :: ts, hchk, .cons hv hvs => by
    simp only [checkLayFields, Bool.and_eq_true] at hchk
    exact .cons (checkLay_hasVal_to_hasValR hctx hchk.1 hv)
      (checkLayFields_hasVals_to_hasValsR hctx hchk.2 hvs)
  | [], _ :: _, _, hchk, .cons _ _ => by simp [checkLayFields] at hchk
  | _ :: _, [], _, hchk, .nil => by simp [checkLayFields] at hchk
termination_by fs _ _ _ _ => sizeOf fs

theorem checkLayTagged_hasVals_to_hasValR {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    (hctx : ctx.Ok) :
    ∀ {id : Nat} {cs : List (Nat × List (Nat × Lay))}
      {tag : Nat} {fs : List (Nat × Lay)} {vs : List Value} {fts : List FTy},
      checkLayTagged ctx id cs = true →
      cs.lookup tag = some fs →
      ctx.ctorByTag tag = some (id, fts) →
      HasVals ctx S vs fts →
      HasValR ctx S Ω R (.data tag vs) (.data id)
  | _, [], _, _, _, _, _, hlk, _, _ => by simp [List.lookup] at hlk
  | id, (ctag, cfs) :: cs, tag, fs, vs, fts, hchk, hlk, hctor, hvs => by
    simp only [checkLayTagged, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hhead, hrest⟩
    simp only [List.lookup] at hlk
    cases heq : (tag == ctag) with
    | true =>
      rw [heq] at hlk
      simp only [Option.some.injEq] at hlk
      subst hlk
      have htagEq : tag = ctag := beq_iff_eq.mp heq
      subst htagEq
      rw [hctor] at hhead
      simp only [Bool.and_eq_true] at hhead
      exact .data hctor (checkLayFields_hasVals_to_hasValsR hctx hhead.2 hvs)
    | false =>
      rw [heq] at hlk
      exact checkLayTagged_hasVals_to_hasValR hctx hrest hlk hctor hvs
termination_by _ cs _ _ _ _ _ _ _ _ => sizeOf cs

end

/-- Safe memory operations on a `StateRgnOk` state NEVER hit `Fault.deadCell` and preserve
    `HasValR`, `StoreOkR`, and `CellsMatchStore`! -/
theorem safeMemOp_okR {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    (hctx : ctx.Ok) (hrgn : ctx.RegionsOk)
    {env : Env} {Γ : TEnv} {stack : List Frame} {store : Store Frame}
    {op : MemOp} {args : List Atom} {t : FTy}
    (henv : HasValsR ctx S Ω R env Γ)
    (hrv : RValid R stack)
    (hstore : StoreOkR ctx S Ω store)
    (hmatch : CellsMatchStore stack store.conts store.cells store.mem.blocks S.laid)
    (hmem : HasSafeMem ctx Γ op args t) :
    ∃ vs r store',
      evalAtoms env args = some vs ∧
      store.memOp op vs = some (r, store') ∧
      HasValR ctx S Ω R r t ∧
      StoreOkR ctx S Ω store' ∧
      store'.conts = store.conts ∧
      store'.labels = store.labels ∧
      store'.cells.size = store.cells.size ∧
      store'.mem.next = store.mem.next ∧
      CellsMatchStore stack store'.conts store'.cells store'.mem.blocks S.laid := by
  have hcellLive : ∀ {a : Nat} {ct : FTy},
      S.cells a = some ct → a ∈ stackLiveCells stack → ∃ cv, store.cells[a]? = some (some cv) := by
    intro a ct hcell haLive
    have halt : a < store.cells.size :=
      match Nat.lt_or_ge a store.cells.size with
      | .inl hlt => hlt
      | .inr hge => by have := hstore.base.cellsFresh a hge; rw [this] at hcell; cases hcell
    have hltBase : a < memBase := Nat.lt_trans halt hstore.base.cellsBound
    rcases (hmatch a).mp (List.mem_append_left _ haLive) with ⟨_, cv, hcv⟩ | ⟨hge, _⟩
    · exact ⟨cv, hcv⟩
    · omega
  have hlaidLive : ∀ {base : Nat} {l : Laid} {ct : FTy},
      S.laid base = some (l, ct) → base ∈ stackLiveCells stack → store.mem.blocks[base]? = some l.size := by
    intro base l ct hlaid hbaseLive
    have ⟨_, hgeBase, _, _⟩ := hstore.base.laidMeta base l ct hlaid
    rcases (hmatch base).mp (List.mem_append_left _ hbaseLive) with ⟨hlt, _⟩ | ⟨_, l', t', hl', hb⟩
    · omega
    · rw [hlaid] at hl'; cases hl'; exact hb
  cases hmem with
  | load ha =>
    obtain ⟨av, hav, havt⟩ := atom_eval_okR henv ha
    cases havt with
    | @ref _ a b path _ _ cellTy _ hcell hpart hnone hR hag =>
      have haLive : a ∈ stackLiveCells stack := hrv.cellsLive _ a b _ hR
      obtain ⟨cv, hcv⟩ := hcellLive hcell haLive
      have haLt : a < store.cells.size := (Array.getElem?_eq_some_iff.mp hcv).1
      obtain ⟨ct, hct, hcvR⟩ := hstore.cellsOkR a cv hcv
      rw [hcell] at hct; cases hct
      obtain ⟨w, hw, hwt⟩ := part_okR hctx hcvR hpart hnone
      have hwtR : HasValR ctx S Ω R w t := hwt.congr hctx hrgn hag.symm
      refine ⟨[.ref a b path], w, store, by simp [evalAtoms, hav], ?_, hwtR, hstore, rfl, rfl, rfl, rfl, hmatch⟩
      cases store with | mk conts labels cells mem held =>
      have hcv' : cells[a] = some cv := by
        rw [Array.getElem?_eq_getElem haLt] at hcv
        exact Option.some.inj hcv
      unfold Store.memOp; simp [haLt, MemOp.eval, hcv', hw]
  | store ha hv =>
    obtain ⟨av, hav, havt⟩ := atom_eval_okR henv ha
    obtain ⟨wv, hwv, hwvt⟩ := atom_eval_okR henv hv
    cases havt with
    | @ref _ a b path _ _ cellTy _ hcell hpart hnone hR hag =>
      have haLive : a ∈ stackLiveCells stack := hrv.cellsLive _ a b _ hR
      obtain ⟨cv, hcv⟩ := hcellLive hcell haLive
      have haLt : a < store.cells.size := (Array.getElem?_eq_some_iff.mp hcv).1
      obtain ⟨ct, hct, hcvR⟩ := hstore.cellsOkR a cv hcv
      rw [hcell] at hct; cases hct
      have hwvtCell : HasValR ctx S Ω (Ω.cellEnv a) wv _ := hwvt.congr hctx hrgn hag
      obtain ⟨cv', hput, hcv'R⟩ := putPart_okR hctx hcvR hpart hnone hwvtCell
      let store' : Store Frame := { store with cells := store.cells.setIfInBounds a (some cv') }
      have hbase' : StoreOk ctx S store' := by
        refine ⟨hstore.base.contsFresh, hstore.base.contsOk, hstore.base.labelsFresh,
          by simpa [store'] using hstore.base.cellsFresh,
          by simpa [store'] using hstore.base.cellsBound,
          hstore.base.heldEmpty, hstore.base.memAboveBase, hstore.base.memWf,
          hstore.base.laidFresh, hstore.base.laidMeta, hstore.base.laidDisjoint,
          hstore.base.laidDisjointBlocks, hstore.base.laidOk, fun k w hk => ?_⟩
        simp only [store'] at hk
        by_cases hka : k = a
        · subst hka
          rw [Array.getElem?_setIfInBounds_self] at hk
          simp only [haLt, ↓reduceIte, Option.some.injEq] at hk
          subst hk
          exact ⟨cellTy, hcell, hcv'R.toHasVal⟩
        · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hka)] at hk
          exact hstore.base.cellsOk k w hk
      have hstore' : StoreOkR ctx S Ω store' := by
        refine ⟨hbase', hstore.contsOkR, fun k w hk => ?_⟩
        simp only [store'] at hk
        by_cases hka : k = a
        · subst hka
          rw [Array.getElem?_setIfInBounds_self] at hk
          simp only [haLt, ↓reduceIte, Option.some.injEq] at hk
          subst hk
          exact ⟨cellTy, hcell, hcv'R⟩
        · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hka)] at hk
          exact hstore.cellsOkR k w hk
      refine ⟨[.ref a b path, wv], .unit, store', by simp [evalAtoms, hav, hwv], ?_,
        .unit, hstore', rfl, rfl, by simp [store'], rfl, hmatch.setCell hstore.base.cellsBound hcv⟩
      cases store with | mk conts labels cells mem held =>
      have hcv' : cells[a] = some cv := by
        rw [Array.getElem?_eq_getElem haLt] at hcv
        exact Option.some.inj hcv
      unfold Store.memOp; simp [store', haLt, MemOp.eval, hcv', hput]
  | swap ha hv =>
    obtain ⟨av, hav, havt⟩ := atom_eval_okR henv ha
    obtain ⟨wv, hwv, hwvt⟩ := atom_eval_okR henv hv
    cases havt with
    | @ref _ a b path _ _ cellTy _ hcell hpart hnone hR hag =>
      have haLive : a ∈ stackLiveCells stack := hrv.cellsLive _ a b _ hR
      obtain ⟨cv, hcv⟩ := hcellLive hcell haLive
      have haLt : a < store.cells.size := (Array.getElem?_eq_some_iff.mp hcv).1
      obtain ⟨ct, hct, hcvR⟩ := hstore.cellsOkR a cv hcv
      rw [hcell] at hct; cases hct
      obtain ⟨old, hold, holdR⟩ := part_okR hctx hcvR hpart hnone
      have holdR' : HasValR ctx S Ω R old t := holdR.congr hctx hrgn hag.symm
      have hwvtCell : HasValR ctx S Ω (Ω.cellEnv a) wv t := hwvt.congr hctx hrgn hag
      obtain ⟨cv', hput, hcv'R⟩ := putPart_okR hctx hcvR hpart hnone hwvtCell
      let store' : Store Frame := { store with cells := store.cells.setIfInBounds a (some cv') }
      have hbase' : StoreOk ctx S store' := by
        refine ⟨hstore.base.contsFresh, hstore.base.contsOk, hstore.base.labelsFresh,
          by simpa [store'] using hstore.base.cellsFresh,
          by simpa [store'] using hstore.base.cellsBound,
          hstore.base.heldEmpty, hstore.base.memAboveBase, hstore.base.memWf,
          hstore.base.laidFresh, hstore.base.laidMeta, hstore.base.laidDisjoint,
          hstore.base.laidDisjointBlocks, hstore.base.laidOk, fun k w hk => ?_⟩
        simp only [store'] at hk
        by_cases hka : k = a
        · subst hka
          rw [Array.getElem?_setIfInBounds_self] at hk
          simp only [haLt, ↓reduceIte, Option.some.injEq] at hk
          subst hk
          exact ⟨cellTy, hcell, hcv'R.toHasVal⟩
        · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hka)] at hk
          exact hstore.base.cellsOk k w hk
      have hstore' : StoreOkR ctx S Ω store' := by
        refine ⟨hbase', hstore.contsOkR, fun k w hk => ?_⟩
        simp only [store'] at hk
        by_cases hka : k = a
        · subst hka
          rw [Array.getElem?_setIfInBounds_self] at hk
          simp only [haLt, ↓reduceIte, Option.some.injEq] at hk
          subst hk
          exact ⟨cellTy, hcell, hcv'R⟩
        · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hka)] at hk
          exact hstore.cellsOkR k w hk
      refine ⟨[.ref a b path, wv], old, store', by simp [evalAtoms, hav, hwv], ?_,
        holdR', hstore', rfl, rfl, by simp [store'], rfl, hmatch.setCell hstore.base.cellsBound hcv⟩
      cases store with | mk conts labels cells mem held =>
      have hcv' : cells[a] = some cv := by
        rw [Array.getElem?_eq_getElem haLt] at hcv
        exact Option.some.inj hcv
      unfold Store.memOp; simp [store', haLt, MemOp.eval, hcv', hold, hput]
  | tag ha =>
    obtain ⟨av, hav, havt⟩ := atom_eval_okR henv ha
    cases havt with
    | @ref _ a b path _ _ cellTy _ hcell hpart hnone hR _ =>
      have haLive : a ∈ stackLiveCells stack := hrv.cellsLive _ a b _ hR
      obtain ⟨cv, hcv⟩ := hcellLive hcell haLive
      have haLt : a < store.cells.size := (Array.getElem?_eq_some_iff.mp hcv).1
      obtain ⟨ct, hct, hcvR⟩ := hstore.cellsOkR a cv hcv
      rw [hcell] at hct; cases hct
      obtain ⟨w, hw, _⟩ := part_okR hctx hcvR hpart hnone
      refine ⟨[.ref a b path], .int (tagAt w []), store, by simp [evalAtoms, hav], ?_,
        .int _, hstore, rfl, rfl, rfl, rfl, hmatch⟩
      cases store with | mk conts labels cells mem held =>
      have hcv' : cells[a] = some cv := by
        rw [Array.getElem?_eq_getElem haLt] at hcv
        exact Option.some.inj hcv
      unfold Store.memOp; simp [haLt, MemOp.eval, hcv', hw]
  | @focusSingle _ _ _ id d c i ft ha hd hctors hfield =>
    obtain ⟨av, hav, havt⟩ := atom_eval_okR henv ha
    cases havt with
    | @ref _ a b path _ _ _ _ hcell hpart hnone hR _ =>
      have hpart' := partTy_append_single hpart hd hctors hfield
      have hnone' : ∀ s ∈ path ++ [⟨none, i⟩], s.tag = none := by
        intro s hm
        rw [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm1 | rfl
        · exact hnone s hm1
        · rfl
      have hftNo : ft.hasAnyRgn = false :=
        hrgn.dataNoRgn id d c ft hd (by rw [hctors]; exact List.Mem.head _) (List.mem_of_getElem? hfield)
      have hag' : R.AgreeOn (Ω.cellEnv a) (fun r => ft.hasRgn r = true) :=
        fun r hr => by dsimp only at hr; rw [FTy.hasRgn_false_of_hasAnyRgn_false hftNo r] at hr; cases hr
      refine ⟨[.ref a b path, .int i], .ref a b (path ++ [⟨none, i⟩]), store,
        by simp only [evalAtoms, hav]; rfl, ?_, .ref hcell hpart' hnone' hR hag',
        hstore, rfl, rfl, rfl, rfl, hmatch⟩
      cases store; unfold Store.memOp; simp [MemOp.eval]
  | loadL ha =>
    rename_i _ _ _ lay
    obtain ⟨av, hav, havt⟩ := atom_eval_okR henv ha
    cases havt with
    | refL hlaid hcl hfol hR =>
      rename_i base off b l cellTy fpath
      have hcl' := hcl
      simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl'
      have ⟨hlayChk, _⟩ := followLay_checkLay hcl'.1 hfol
      have hblk := hlaidLive hlaid (hrv.cellsLive _ base b _ hR)
      have hmv := followLay_memValOk (hstore.base.laidOk base l cellTy hlaid hblk) hfol
      obtain ⟨w, hw, hwt⟩ := lay_read_ok (S := S) hctx store.held hlayChk hmv
      refine ⟨[.ref (base + off) b []], w, store, by simp [evalAtoms, hav], ?_,
        checkLay_hasVal_to_hasValR hctx hlayChk hwt, hstore, rfl, rfl, rfl, rfl, hmatch⟩
      cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hw]
  | storeL ha hvArg =>
    rename_i _ _ _ lay tInner
    obtain ⟨av, hav, havt⟩ := atom_eval_okR henv ha
    obtain ⟨wv, hwv, hwvt⟩ := atom_eval_okR henv hvArg
    cases havt with
    | refL hlaid hcl hfol hR =>
      rename_i base off b l cellTy fpath
      have hcl' := hcl
      simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl'
      have ⟨hlayChk, hspanLe⟩ := followLay_checkLay hcl'.1 hfol
      have hblk := hlaidLive hlaid (hrv.cellsLive _ base b _ hR)
      have hlive : bytesLive store.mem (base + off) (laySpan lay) :=
        bytesLive_sub (hstore.base.memWf.blockBytesLive base l.size hblk) (by omega) (by omega)
      obtain ⟨mem', hw, hblkEq, hnextEq, _, hcontEq, hpres, hmvNew⟩ :=
        lay_write_ok hctx lay store.held hlayChk hlive hwvt.toHasVal
      have hbase' := hstore.base.updateLaidMem hlaid hfol hblkEq hnextEq hcontEq hpres hmvNew
      have hstore' : StoreOkR ctx S Ω { store with mem := mem' } := ⟨hbase', hstore.contsOkR, hstore.cellsOkR⟩
      refine ⟨[.ref (base + off) b [], wv], .unit, { store with mem := mem' },
        by simp [evalAtoms, hav, hwv], ?_, .unit, hstore', rfl, rfl, rfl, hnextEq,
        by rw [hblkEq]; exact hmatch⟩
      cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hw]
  | swapL ha hvArg =>
    rename_i _ _ _ lay
    obtain ⟨av, hav, havt⟩ := atom_eval_okR henv ha
    obtain ⟨wv, hwv, hwvt⟩ := atom_eval_okR henv hvArg
    cases havt with
    | refL hlaid hcl hfol hR =>
      rename_i base off b l cellTy fpath
      have hcl' := hcl
      simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl'
      have ⟨hlayChk, hspanLe⟩ := followLay_checkLay hcl'.1 hfol
      have hblk := hlaidLive hlaid (hrv.cellsLive _ base b _ hR)
      have hmv := followLay_memValOk (hstore.base.laidOk base l cellTy hlaid hblk) hfol
      obtain ⟨old, hread, hold⟩ := lay_read_ok (S := S) hctx store.held hlayChk hmv
      have hlive : bytesLive store.mem (base + off) (laySpan lay) :=
        bytesLive_sub (hstore.base.memWf.blockBytesLive base l.size hblk) (by omega) (by omega)
      obtain ⟨mem', hw, hblkEq, hnextEq, _, hcontEq, hpres, hmvNew⟩ :=
        lay_write_ok hctx lay store.held hlayChk hlive hwvt.toHasVal
      have hbase' := hstore.base.updateLaidMem hlaid hfol hblkEq hnextEq hcontEq hpres hmvNew
      have hstore' : StoreOkR ctx S Ω { store with mem := mem' } := ⟨hbase', hstore.contsOkR, hstore.cellsOkR⟩
      refine ⟨[.ref (base + off) b [], wv], old, { store with mem := mem' },
        by simp [evalAtoms, hav, hwv], ?_, checkLay_hasVal_to_hasValR hctx hlayChk hold, hstore',
        rfl, rfl, rfl, hnextEq, by rw [hblkEq]; exact hmatch⟩
      cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hread, hw]
  | tagL ha hpath =>
    rename_i _ pathAtoms _ _ lay _
    obtain ⟨av, hav, havt⟩ := atom_eval_okR henv ha
    obtain ⟨pvs, hpvs, _⟩ := atoms_eval_okR henv hpath
    cases havt with
    | refL hlaid hcl hfol hR =>
      rename_i base off b l cellTy fpath
      have hcl' := hcl
      simp only [checkLaid, Bool.and_eq_true, decide_eq_true_eq] at hcl'
      have ⟨hlayChk, _⟩ := followLay_checkLay hcl'.1 hfol
      have hnh : layNoHeld lay = true := checkLay_noHeld hlayChk
      cases hp : Lay.path store.mem (base + off) lay pvs with
      | none =>
        refine ⟨.ref (base + off) b [] :: pvs, .int (-1), store, by simp [evalAtoms, hav, hpvs], ?_,
          .int _, hstore, rfl, rfl, rfl, rfl, hmatch⟩
        cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hp]
      | some res =>
        rcases res with ⟨a', l', rest⟩
        have hnotHeld : l'.isHeld = false := layNoHeld_not_isHeld (lay_path_noHeld hnh hp)
        refine ⟨.ref (base + off) b [] :: pvs, .int ((l'.tagAt store.mem a').map Int.ofNat |>.getD (-1)),
          store, by simp [evalAtoms, hav, hpvs], ?_, .int _, hstore, rfl, rfl, rfl, rfl, hmatch⟩
        cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hp, hnotHeld]
  | focusLSingle ha hd hctors htag hfsi hfi =>
    rename_i _ _ _ tag id fs d c i at_ fl ft
    obtain ⟨av, hav, havt⟩ := atom_eval_okR henv ha
    cases havt with
    | refL hlaid hcl hfol hR =>
      rename_i base off b l cellTy fpath
      have hstep : followLay ctx (.fields tag fs) (.data id) [i] = some (at_, fl, ft) := by
        simp [followLay, hd, hctors, htag, hfsi, hfi]
      have hfol' := followLay_append hfol hstep
      refine ⟨[.ref (base + off) b [], .int i], .ref (base + (off + at_)) b [], store,
        by simp only [evalAtoms, hav]; rfl, ?_, .refL hlaid hcl hfol' hR,
        hstore, rfl, rfl, rfl, rfl, hmatch⟩
      cases store; unfold Store.memOp; dsimp only; simp [MemOp.evalLaid, hfsi, Nat.add_assoc]

theorem selectClause_fn_rgn {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    {sig : FnSig} {vs : List Value}
    (hctx : ctx.Ok) (hvs : HasValsR ctx S Ω R vs sig.params) :
    ∀ {cs : List Clause} {body : Tm} {ws : List Value},
      checkFnClauses ctx sig cs = true →
      checkRegionsFnClauses ctx sig cs = true →
      selectClause cs vs = some (body, ws) →
      ∃ bs, HasValsR ctx S Ω R ws bs ∧
        checkTm ctx (sig.params ++ sig.caps ++ bs) body sig.ret sig.eff = true ∧
        checkRegionsTm ctx (sig.params ++ sig.caps ++ bs) body = true
  | [], _, _, _, _, hsel => by simp [selectClause] at hsel
  | c :: cs, body, ws, hchk, hrgn, hsel => by
    simp only [checkFnClauses] at hchk
    simp only [checkRegionsFnClauses, Bool.and_eq_true] at hrgn
    cases hcp : checkPats ctx c.pats sig.params with
    | none => simp only [hcp] at hchk; cases hchk
    | some bs =>
      simp only [hcp, Bool.and_eq_true] at hchk hrgn
      simp only [selectClause] at hsel
      split at hsel
      · cases hm : Pat.matchVals c.pats vs with
        | some ws' =>
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          exact ⟨bs, pats_match_okR hctx (checkPats_sound hcp) hvs hm, hchk.1, hrgn.1⟩
        | none =>
          simp only [hm] at hsel
          exact selectClause_fn_rgn hctx hvs hchk.2 hrgn.2 hsel
      · cases hsel

theorem selectClause_case_rgn {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    {Γ argTys : List FTy} {ret : FTy} {eff : Row} {vs : List Value}
    (hctx : ctx.Ok) (hvs : HasValsR ctx S Ω R vs argTys) :
    ∀ {cs : List Clause} {cb : Tm} {ws : List Value},
      checkCaseClauses ctx Γ argTys cs ret eff = true →
      checkRegionsCaseClauses ctx Γ argTys cs = true →
      selectClause cs vs = some (cb, ws) →
      ∃ bs, HasValsR ctx S Ω R ws bs ∧
        checkTm ctx (Γ ++ bs) cb ret eff = true ∧
        checkRegionsTm ctx (Γ ++ bs) cb = true
  | [], _, _, _, _, hsel => by simp [selectClause] at hsel
  | c :: cs, cb, ws, hchk, hrgn, hsel => by
    cases c with | mk pats cbody lays plain spots =>
    simp only [checkCaseClauses] at hchk
    simp only [checkRegionsCaseClauses, Bool.and_eq_true] at hrgn
    cases hcp : checkPats ctx pats argTys with
    | none => simp only [hcp] at hchk; cases hchk
    | some bs =>
      simp only [hcp, Bool.and_eq_true] at hchk hrgn
      simp only [selectClause] at hsel
      split at hsel
      · cases hm : Pat.matchVals pats vs with
        | some ws' =>
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          exact ⟨bs, pats_match_okR hctx (checkPats_sound hcp) hvs hm, hchk.1, hrgn.1⟩
        | none =>
          simp only [hm] at hsel
          exact selectClause_case_rgn hctx hvs hchk.2 hrgn.2 hsel
      · cases hsel

/-- Region-branded preservation for `callFn`. -/
theorem callFn_rgn_ok {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv} {p : Core.Program}
    (hp : ProgramRegionsOk ctx p)
    {fn : Nat} {sig : FnSig} {caps vs : List Value} {stack : List Frame} {store : Store Frame}
    (hfn : ctx.fn? fn = some sig)
    (hcaps : HasValsR ctx S Ω RgnEnv.empty caps sig.caps)
    (hvs : HasValsR ctx S Ω R vs sig.params)
    (hstack : StackOkR ctx S Ω R stack sig.ret sig.eff RgnEnv.empty ctx.mainRet ctx.mainEff)
    (hstore : StoreOkR ctx S Ω store)
    (hids : IdsUnique stack store.conts store.labels)
    (hcu : CellsUnique stack store.conts store.cells.size store.mem.next)
    (hmatch : CellsMatchStore stack store.conts store.cells store.mem.blocks S.laid) :
    ∃ s', callFn p fn caps vs stack store = .next s' ∧ StateRgnOk ctx S Ω s' := by
  have hlt : fn < ctx.fns.size := (Array.getElem?_eq_some_iff.mp hfn).1
  have hltp : fn < p.fns.size := hp.prog.sameLen.symm ▸ hlt
  have hsigEq : ctx.fns[fn] = sig := by
    have hget : ctx.fns[fn]? = some ctx.fns[fn] := Array.getElem?_eq_getElem hlt
    change ctx.fns[fn]? = some sig at hfn
    rw [hfn] at hget; exact Option.some.inj hget.symm
  have hFchk : checkFn ctx p.fns[fn] sig = true := hsigEq ▸ hp.fnsCheck fn hltp hlt
  have hFrgn : checkRegionsFnClauses ctx sig p.fns[fn].clauses = true := hsigEq ▸ hp.fnsRgn fn hltp hlt
  have hFty : HasFn ctx p.fns[fn] sig := checkFn_sound hFchk
  have hFchkCl : checkFnClauses ctx sig p.fns[fn].clauses = true := by
    simp only [checkFn, Bool.and_eq_true] at hFchk; exact hFchk.2
  obtain ⟨body, ws, hsel⟩ := covers_selectClause hp.prog.ctxOk hFty.covers hvs.toHasVals hFty.clauses.hasPats
  have hinv : invoke p fn caps vs = some (body, vs ++ caps ++ ws) := by
    simp [invoke, Array.getElem?_eq_getElem hltp, hsel]
  obtain ⟨bs, hwsR, hbodyChk, hbodyRgn⟩ := selectClause_fn_rgn hp.prog.ctxOk hvs hFchkCl hFrgn hsel
  have hρR : HasValsR ctx S Ω R (vs ++ caps ++ ws) (sig.params ++ sig.caps ++ bs) :=
    (hvs.append (hcaps.of_empty R)).append hwsR
  exact ⟨⟨body, vs ++ caps ++ ws, stack, store⟩, by simp [callFn, hinv],
    ⟨⟨sig.params ++ sig.caps ++ bs, sig.ret, sig.eff, R, hρR, hbodyChk, hbodyRgn, hstack⟩,
     hstore, hids, hcu, hmatch⟩⟩

/-- Combined `deliver` and `leave` preservation for `StateRgnOk` (by strong induction on `stack.length`). -/
theorem deliver_leave_rgn_ok {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {p : Core.Program}
    (hp : ProgramRegionsOk ctx p) :
    ∀ n (stack : List Frame), stack.length ≤ n →
      (∀ {R : RgnEnv} {v : Value} {inTy : FTy} {inEff : Row} {store : Store Frame},
        HasValR ctx S Ω R v inTy →
        StackOkR ctx S Ω R stack inTy inEff RgnEnv.empty ctx.mainRet ctx.mainEff →
        StoreOkR ctx S Ω store →
        IdsUnique stack store.conts store.labels →
        CellsUnique stack store.conts store.cells.size store.mem.next →
        CellsMatchStore stack store.conts store.cells store.mem.blocks S.laid →
        match deliver p v stack store with
        | .next s' => StateRgnOk ctx S Ω s'
        | .halt w => HasVal ctx S w ctx.mainRet
        | .stuck => False) ∧
      (∀ {R_s R_below : RgnEnv} {target : Target} {after : After} {sIn targetTy : FTy}
          {sEff targetEff : Row} {above below : List Frame} {fr : Frame} {store : Store Frame},
        stack = above ++ fr :: below →
        StackOkR ctx S Ω R_s stack sIn sEff RgnEnv.empty ctx.mainRet ctx.mainEff →
        (∀ f ∈ above, f.isTarget target = false) →
        fr.isTarget target = true →
        AfterOkR ctx S Ω R_below after targetTy targetEff →
        StackOkR ctx S Ω R_below below targetTy targetEff RgnEnv.empty ctx.mainRet ctx.mainEff →
        StoreOkR ctx S Ω store →
        IdsUnique stack store.conts store.labels →
        CellsUnique stack store.conts store.cells.size store.mem.next →
        CellsMatchStore stack store.conts store.cells store.mem.blocks S.laid →
        match leave p target after stack store with
        | .next s' => StateRgnOk ctx S Ω s'
        | .halt w => HasVal ctx S w ctx.mainRet
        | .stuck => False) := by
  intro n
  induction n with
  | zero =>
    intro stack hlen
    have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    constructor
    · intro R v inTy inEff store hv hst _ _ _ _
      cases hst with
      | nil _ => exact hv.toHasVal
    · intro _ _ _ _ _ _ _ _ above below fr _ hsp
      cases above <;> simp at hsp
  | succ n ih =>
    intro stack hlen
    have hdel : ∀ {R : RgnEnv} {v : Value} {inTy : FTy} {inEff : Row} {store : Store Frame},
        HasValR ctx S Ω R v inTy →
        StackOkR ctx S Ω R stack inTy inEff RgnEnv.empty ctx.mainRet ctx.mainEff →
        StoreOkR ctx S Ω store →
        IdsUnique stack store.conts store.labels →
        CellsUnique stack store.conts store.cells.size store.mem.next →
        CellsMatchStore stack store.conts store.cells store.mem.blocks S.laid →
        match deliver p v stack store with
        | .next s' => StateRgnOk ctx S Ω s'
        | .halt w => HasVal ctx S w ctx.mainRet
        | .stuck => False := by
      intro R v inTy inEff store hv hst hstore hids hcu hmatch
      cases hst with
      | nil _ => exact hv.toHasVal
      | call hle hρ hchk hrgn hrest =>
        rename_i ρ Γ body rest midTy midEff
        simp only [deliver]
        exact ⟨⟨Γ ++ [inTy], midTy, midEff, R, hρ.append (.cons hv .nil), hchk, hrgn, hrest⟩,
          hstore, hids.pop, hcu.pop, hmatch.popNonCell rfl⟩
      | handler hh hrow hrest =>
        rename_i R_mid id h rest hOut midEff
        cases hh with
        | mk hcaps hret hrc hrp hro hre _ =>
          simp only [deliver]
          obtain ⟨s', hs', hok⟩ := callFn_rgn_ok hp hret
            (by rw [hrc]; exact hcaps)
            (by rw [hrp]; exact .cons (hv.of_empty R_mid) .nil)
            (by rw [hro]; exact hrest.weakenEff hre)
            hstore hids.pop hcu.pop (hmatch.popNonCell rfl)
          rw [hs']; exact hok
      | label _ _ hag _ _ hrest =>
        simp only [deliver]
        exact (ih _ (by simp at hlen; omega)).1 (hv.congr hp.prog.ctxOk hp.rgnCtx hag)
          hrest hstore hids.pop hcu.pop (hmatch.popNonCell rfl)
      | guard hfn hcaps hp0 he0 hrest =>
        rename_i fn caps sig rest
        simp only [deliver]
        have hnil : HasValsR ctx S Ω RgnEnv.empty [] sig.params := by rw [hp0]; exact .nil
        have hst' : StackOkR ctx S Ω RgnEnv.empty (.yield v :: rest) sig.ret sig.eff
            RgnEnv.empty ctx.mainRet ctx.mainEff :=
          .yield hv (hrest.weakenEff (by rw [he0]; exact Row.le_nil _))
        obtain ⟨s', hs', hok⟩ := callFn_rgn_ok hp hfn hcaps hnil hst' hstore
          (hids.pop.pushNonId rfl) (hcu.pop.pushNonCell rfl) ((hmatch.popNonCell rfl).pushNonCell rfl)
        rw [hs']; exact hok
      | @cell _ _ _ a _ rest _ _ _ _ hcell _ hag _ _ hrest =>
        simp only [deliver]
        have haLt : a < store.cells.size :=
          match Nat.lt_or_ge a store.cells.size with
          | .inl hlt => hlt
          | .inr hge => by have := hstore.base.cellsFresh a hge; rw [this] at hcell; cases hcell
        have haLtBase : a < memBase := Nat.lt_trans haLt hstore.base.cellsBound
        have hconts : (store.release a).conts = store.conts := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        have hlabels : (store.release a).labels = store.labels := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        have hcellsSz : (store.release a).cells.size = store.cells.size := by
          cases store; simp only [Store.release]; split <;> (try split) <;> simp
        have hnextEq : (store.release a).mem.next = store.mem.next := by
          have hnotGe : ¬ memBase ≤ a := by omega
          cases store; simp [Store.release, hnotGe]
        exact (ih _ (by simp at hlen; omega)).1 (hv.congr hp.prog.ctxOk hp.rgnCtx hag)
          hrest (hstore.releaseCell hcell)
          (by rw [hconts, hlabels]; exact hids.pop)
          (by rw [hconts, hcellsSz, hnextEq]; exact hcu.pop)
          (by rw [hconts]; exact hmatch.releaseCell hstore.base.cellsBound haLtBase hcu)
      | @cellL _ _ _ a l cellTy rest _ _ _ _ hlaid hag _ _ hrest =>
        simp only [deliver]
        have ⟨_, hgeBase, _, _⟩ := hstore.base.laidMeta a l cellTy hlaid
        have hconts : (store.release a).conts = store.conts := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        have hlabels : (store.release a).labels = store.labels := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        have hcellsSz : (store.release a).cells.size = store.cells.size := by
          cases store; simp only [Store.release]; split <;> (try split) <;> simp
        have hnextEq : (store.release a).mem.next = store.mem.next := by
          cases store with | mk conts labels cells mem held =>
          simp only [Store.release, hgeBase, ↓reduceIte]
          cases hc : mem.blocks.contains a with
          | false => simp
          | true =>
            have hm : a ∈ mem.blocks := Std.HashMap.mem_iff_contains.mpr hc
            have hblk : mem.blocks[a]? = some (mem.blocks[a]) := Std.HashMap.getElem?_eq_some_getElem hm
            obtain ⟨mem', hfree, _, hnext', _, _, _, _⟩ := Memory.free_wellFormed hstore.base.memWf hblk
            simp [hfree, hnext']
        exact (ih _ (by simp at hlen; omega)).1 (hv.congr hp.prog.ctxOk hp.rgnCtx hag)
          hrest (hstore.releaseLaid hlaid)
          (by rw [hconts, hlabels]; exact hids.pop)
          (by rw [hconts, hcellsSz, hnextEq]; exact hcu.pop)
          (by rw [hconts]; exact hmatch.releaseLaid hstore.base hlaid hcu)
      | lend _ _ hag _ _ hrest =>
        simp only [deliver]
        exact (ih _ (by simp at hlen; omega)).1 (hv.congr hp.prog.ctxOk hp.rgnCtx hag)
          hrest hstore hids.pop hcu.pop (hmatch.popNonCell rfl)
      | yield hv0 hrest =>
        simp only [deliver]
        exact (ih _ (by simp at hlen; omega)).1 hv0 hrest hstore hids.pop hcu.pop (hmatch.popNonCell rfl)
      | exit _ hst0 hsp hno htar hafter hbelow =>
        simp only [deliver]
        exact (ih _ (by simp at hlen; omega)).2 hsp hst0 hno htar hafter hbelow hstore
          hids.pop hcu.pop (hmatch.popNonCell rfl)
      | loop hh hr1 hr2 hEq hres hρ hchk hrgn hrest =>
        rename_i R_mid id h ρ Γ body rest hOut bodyEff midEff
        simp only [deliver]
        exact ⟨⟨Γ, inTy, bodyEff, R, hρ, hchk, hrgn,
          .loop hh hr2 hr2 hEq hres hρ hchk hrgn hrest⟩,
          hstore, hids, hcu, hmatch⟩
    refine ⟨hdel, ?_⟩
    intro R_s R_below target after sIn targetTy sEff targetEff above below fr store hsp hst hno htar hafter hbelow hstore hids hcu hmatch
    cases above with
    | nil =>
      simp only [List.nil_append] at hsp
      subst hsp
      simp only [leave, htar, ↓reduceIte]
      have hnc : stackLiveCells (fr :: below) = stackLiveCells below := by
        cases fr <;> cases target <;> simp [Frame.isTarget, stackLiveCells] at htar ⊢
      cases hafter with
      | yield hv =>
        exact (ih _ (by simp at hlen; omega)).1 hv hbelow hstore hids.pop hcu.pop (hmatch.popNonCell hnc)
      | invoke hfn hc ha hle =>
        obtain ⟨s', hs', hok⟩ := callFn_rgn_ok hp hfn hc ha (hbelow.weakenEff hle) hstore
          hids.pop hcu.pop (hmatch.popNonCell hnc)
        dsimp only; rw [hs']; exact hok
    | cons f0 above' =>
      simp only [List.cons_append] at hsp
      subst hsp
      have hlen' : (above' ++ fr :: below).length ≤ n := by
        simp only [List.length_cons] at hlen; omega
      have hf0False : f0.isTarget target = false := hno f0 (List.Mem.head _)
      have hno' : ∀ f ∈ above', f.isTarget target = false := fun f hf => hno f (List.Mem.tail _ hf)
      simp only [leave, hf0False, Bool.false_eq_true, ↓reduceIte]
      cases hst with
      | call _ _ _ _ hrest =>
        exact (ih _ hlen').2 rfl hrest hno' htar hafter hbelow hstore
          hids.pop hcu.pop (hmatch.popNonCell rfl)
      | handler _ _ hrest =>
        exact (ih _ hlen').2 rfl hrest hno' htar hafter hbelow hstore
          hids.pop hcu.pop (hmatch.popNonCell rfl)
      | label _ _ _ _ _ hrest =>
        exact (ih _ hlen').2 rfl hrest hno' htar hafter hbelow hstore
          hids.pop hcu.pop (hmatch.popNonCell rfl)
      | @guard _ _ fn caps sig _ _ _ _ _ hfn hcaps hp0 he0 hrest =>
        have hnil : HasValsR ctx S Ω RgnEnv.empty [] sig.params := by rw [hp0]; exact .nil
        have hst' : StackOkR ctx S Ω RgnEnv.empty (.exit target after :: (above' ++ fr :: below))
            sig.ret sig.eff RgnEnv.empty ctx.mainRet ctx.mainEff :=
          .exit (by rw [he0]; exact Row.le_refl _) hrest rfl hno' htar hafter hbelow
        obtain ⟨s', hs', hok⟩ := callFn_rgn_ok hp hfn hcaps hnil hst' hstore
          (hids.pop.pushNonId rfl) (hcu.pop.pushNonCell rfl) ((hmatch.popNonCell rfl).pushNonCell rfl)
        dsimp only; rw [hs']; exact hok
      | @cell _ _ _ a _ _ _ _ _ _ hcell _ _ _ _ hrest =>
        have haLt : a < store.cells.size :=
          match Nat.lt_or_ge a store.cells.size with
          | .inl hlt => hlt
          | .inr hge => by have := hstore.base.cellsFresh a hge; rw [this] at hcell; cases hcell
        have haLtBase : a < memBase := Nat.lt_trans haLt hstore.base.cellsBound
        have hconts : (store.release a).conts = store.conts := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        have hlabels : (store.release a).labels = store.labels := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        have hcellsSz : (store.release a).cells.size = store.cells.size := by
          cases store; simp only [Store.release]; split <;> (try split) <;> simp
        have hnextEq : (store.release a).mem.next = store.mem.next := by
          have hnotGe : ¬ memBase ≤ a := by omega
          cases store; simp [Store.release, hnotGe]
        exact (ih _ hlen').2 rfl hrest hno' htar hafter hbelow
          (hstore.releaseCell hcell)
          (by rw [hconts, hlabels]; exact hids.pop)
          (by rw [hconts, hcellsSz, hnextEq]; exact hcu.pop)
          (by rw [hconts]; exact hmatch.releaseCell hstore.base.cellsBound haLtBase hcu)
      | @cellL _ _ _ a l cellTy _ _ _ _ _ hlaid _ _ _ hrest =>
        have ⟨_, hgeBase, _, _⟩ := hstore.base.laidMeta a l cellTy hlaid
        have hconts : (store.release a).conts = store.conts := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        have hlabels : (store.release a).labels = store.labels := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        have hcellsSz : (store.release a).cells.size = store.cells.size := by
          cases store; simp only [Store.release]; split <;> (try split) <;> simp
        have hnextEq : (store.release a).mem.next = store.mem.next := by
          cases store with | mk conts labels cells mem held =>
          simp only [Store.release, hgeBase, ↓reduceIte]
          cases hc : mem.blocks.contains a with
          | false => simp
          | true =>
            have hm : a ∈ mem.blocks := Std.HashMap.mem_iff_contains.mpr hc
            have hblk : mem.blocks[a]? = some (mem.blocks[a]) := Std.HashMap.getElem?_eq_some_getElem hm
            obtain ⟨mem', hfree, _, hnext', _, _, _, _⟩ := Memory.free_wellFormed hstore.base.memWf hblk
            simp [hfree, hnext']
        exact (ih _ hlen').2 rfl hrest hno' htar hafter hbelow
          (hstore.releaseLaid hlaid)
          (by rw [hconts, hlabels]; exact hids.pop)
          (by rw [hconts, hcellsSz, hnextEq]; exact hcu.pop)
          (by rw [hconts]; exact hmatch.releaseLaid hstore.base hlaid hcu)
      | lend _ _ _ _ _ hrest =>
        exact (ih _ hlen').2 rfl hrest hno' htar hafter hbelow hstore
          hids.pop hcu.pop (hmatch.popNonCell rfl)
      | yield _ hrest =>
        exact (ih _ hlen').2 rfl hrest hno' htar hafter hbelow hstore
          hids.pop hcu.pop (hmatch.popNonCell rfl)
      | exit _ hrest _ _ _ _ _ =>
        exact (ih _ hlen').2 rfl hrest hno' htar hafter hbelow hstore
          hids.pop hcu.pop (hmatch.popNonCell rfl)
      | loop _ _ _ _ _ _ _ _ hrest =>
        exact (ih _ hlen').2 rfl hrest hno' htar hafter hbelow hstore
          hids.pop hcu.pop (hmatch.popNonCell rfl)

/-- Splitting a `StackOkR` stack at a live `Frame.label id` found by `findLabel`. -/
theorem findLabel_splitR {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} :
    ∀ {R : RgnEnv} {stack : List Frame} {inTy outTy : FTy} {inEff outEff : Row}
      {id : Nat} {above below : List Frame},
      StackOkR ctx S Ω R stack inTy inEff RgnEnv.empty outTy outEff →
      findLabel Frame.asLabel id stack = some (above, below) →
      ∃ τ tEff,
        stack = above ++ .label id :: below ∧
        (∀ f ∈ above, f.isTarget (.label id) = false) ∧
        S.labels id = some τ ∧
        StackOkR ctx S Ω (Ω.labelEnv id) below τ tEff RgnEnv.empty outTy outEff
  | _, [], _, _, _, _, _, _, _, _, h => by simp [findLabel] at h
  | _, fr :: rest, _, _, _, _, id, above, below, hst, hfind => by
    cases hst with
    | @label _ _ _ id' _ _ _ _ _ hl hΩ _ _ _ hrest =>
      simp only [findLabel, Frame.asLabel] at hfind
      by_cases heq : id' = id
      · subst heq
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfind
        rcases hfind with ⟨rfl, rfl⟩
        exact ⟨_, _, rfl, (fun _ h => nomatch h), hl, hΩ ▸ hrest⟩
      · simp only [Option.some.injEq, heq, ↓reduceIte] at hfind
        cases hf : findLabel Frame.asLabel id rest with
        | none => simp [hf] at hfind
        | some res =>
          rcases res with ⟨ab, bl⟩
          simp only [hf] at hfind
          cases hfind
          obtain ⟨τ, tEff, hsp, hno, hl', hbl⟩ := findLabel_splitR hrest hf
          refine ⟨τ, tEff, by simp [hsp], fun f hm => ?_, hl', hbl⟩
          cases hm with
          | head => simp [Frame.isTarget, heq]
          | tail _ hm' => exact hno f hm'
    | call _ _ _ _ hrest | handler _ _ hrest | guard _ _ _ _ hrest | cell _ _ _ _ _ hrest
    | cellL _ _ _ _ hrest | lend _ _ _ _ _ hrest | yield _ hrest | exit _ hrest _ _ _ _ _ | loop _ _ _ _ _ _ _ _ hrest =>
      simp only [findLabel, Frame.asLabel] at hfind
      cases hf : findLabel Frame.asLabel id rest with
      | none => simp [hf] at hfind
      | some res =>
        rcases res with ⟨ab, bl⟩
        simp only [hf] at hfind
        cases hfind
        obtain ⟨τ, tEff, hsp, hno, hl', hbl⟩ := findLabel_splitR hrest hf
        refine ⟨τ, tEff, by simp [hsp], fun f hm => ?_, hl', hbl⟩
        cases hm with
        | head => simp [Frame.isTarget]
        | tail _ hm' => exact hno f hm'

private theorem list_lookup_none_not_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {k : α} {v : β}, xs.lookup k = none → (k, v) ∉ xs
  | [], _, _, _, h => nomatch h
  | (k', v') :: xs, k, v, hlu, hm => by
    simp only [List.lookup] at hlu
    cases heq : (k == k') with
    | true => simp [heq] at hlu
    | false =>
      simp only [heq] at hlu
      cases hm with
      | head => simp at heq
      | tail _ hm' => exact list_lookup_none_not_mem hlu hm'

/-- Splitting a `StackOkR` stack at the nearest handler for `op` (`findHandler`),
    transporting `vs : opSig.params` down to `R_below` AND building the region-self-contained
    captured continuation segment (for resumptive `perform`). -/
theorem findHandler_splitR {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore}
    (hctx : ctx.Ok) (hrgn : ctx.RegionsOk) :
    ∀ {R : RgnEnv} {stack : List Frame} {inTy outTy : FTy} {inEff outEff : Row}
      {op : Nat} {opSig : OpSig} {vs : List Value} {d : Dispatch Frame},
      StackOkR ctx S Ω R stack inTy inEff RgnEnv.empty outTy outEff →
      op ∈ inEff →
      ctx.op? op = some opSig →
      HasValsR ctx S Ω R vs opSig.params →
      findHandler Frame.asHandler op stack = some d →
      ∃ fr R_below hIn hOut midEff,
        stack = d.above ++ fr :: d.below ∧
        frameId fr = some d.id ∧
        stackLiveCells [fr] = [] ∧
        fr.isTarget (.handler d.id) = true ∧
        HandlerOkR ctx S Ω d.handler hIn hOut midEff ∧
        (op, d.arm) ∈ d.handler.ops ∧
        HasValsR ctx S Ω R_below vs opSig.params ∧
        StackOkR ctx S Ω R_below d.below hOut midEff RgnEnv.empty outTy outEff ∧
        (∀ resTy resUse, opSig.resume = some (resTy, resUse) →
          ∀ R_res, StackOkR ctx S Ω R (d.above ++ [.handler d.id d.handler]) inTy inEff R_res hOut midEff)
  | _, [], _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [findHandler] at h
  | _, f0 :: rest, _, _, _, _, op, opSig, vs, d, hst, hop, hopSig, hvs, hfind => by
    cases hst with
    | call hle hρ hchk hrgnT hrest =>
      simp only [findHandler, handles, Frame.asHandler] at hfind
      cases hf : findHandler Frame.asHandler op rest with
      | none => simp [hf] at hfind
      | some d' =>
        simp only [hf, Option.some.injEq] at hfind
        subst hfind
        obtain ⟨fr, Rb, hIn, hOut, midEff, hsp, hfid, hnc, htar, hh, hmemOp, hvsB, hbl, hseg⟩ :=
          findHandler_splitR hctx hrgn hrest (hle op hop) hopSig hvs hf
        exact ⟨fr, Rb, hIn, hOut, midEff, by simp [hsp], hfid, hnc, htar, hh, hmemOp, hvsB, hbl,
          fun rT rU hr R_res => .call hle hρ hchk hrgnT (hseg rT rU hr R_res)⟩
    | handler hh hrow hrest =>
      rename_i R_mid id h hOut midEff
      simp only [findHandler, handles, Frame.asHandler] at hfind
      cases hlu : h.ops.lookup op with
      | some arm =>
        simp only [hlu, Option.some.injEq] at hfind
        subst hfind
        exact ⟨.handler id h, R_mid, _, hOut, midEff, rfl, rfl, rfl, by simp [Frame.isTarget],
          hh, lookup_some_mem hlu, hvs.of_empty R_mid, hrest,
          fun _ _ _ R_res => .handler hh hrow (.nil (Row.le_refl _))⟩
      | none =>
        simp only [hlu] at hfind
        have hnotIn : op ∉ handledOps h := by
          intro hm
          simp only [handledOps, List.mem_map] at hm
          rcases hm with ⟨⟨op', arm'⟩, hmem, heq⟩
          dsimp only at heq; subst heq
          exact list_lookup_none_not_mem hlu hmem
        have hop' : op ∈ midEff := hrow op (Row.mem_remove.mpr ⟨hop, hnotIn⟩)
        cases hf : findHandler Frame.asHandler op rest with
        | none => simp [hf] at hfind
        | some d' =>
          simp only [hf, Option.some.injEq] at hfind
          subst hfind
          obtain ⟨fr, Rb, hIn', hOut', midEff', hsp, hfid, hnc, htar, hh', hmemOp, hvsB, hbl, hseg⟩ :=
            findHandler_splitR hctx hrgn hrest hop' hopSig (hvs.of_empty R_mid) hf
          exact ⟨fr, Rb, hIn', hOut', midEff', by simp [hsp], hfid, hnc, htar, hh', hmemOp, hvsB, hbl,
            fun rT rU hr R_res => .handler hh hrow (hseg rT rU hr R_res)⟩
    | label hl hΩ hag heff hrv hrest =>
      simp only [findHandler, handles, Frame.asHandler] at hfind
      cases hf : findHandler Frame.asHandler op rest with
      | none => simp [hf] at hfind
      | some d' =>
        simp only [hf, Option.some.injEq] at hfind
        subst hfind
        have hvsM := hvs.congr hctx hrgn (heff op hop opSig hopSig)
        obtain ⟨fr, Rb, hIn, hOut, midEff, hsp, hfid, hnc, htar, hh, hmemOp, hvsB, hbl, hseg⟩ :=
          findHandler_splitR hctx hrgn hrest hop hopSig hvsM hf
        exact ⟨fr, Rb, hIn, hOut, midEff, by simp [hsp], hfid, hnc, htar, hh, hmemOp, hvsB, hbl,
          fun rT rU hr R_res => .label hl hΩ hag heff hrv (hseg rT rU hr R_res)⟩
    | guard hfn hc hp0 he0 hrest =>
      simp only [findHandler, handles, Frame.asHandler] at hfind
      cases hf : findHandler Frame.asHandler op rest with
      | none => simp [hf] at hfind
      | some d' =>
        simp only [hf, Option.some.injEq] at hfind
        subst hfind
        obtain ⟨fr, Rb, hIn, hOut, midEff, hsp, hfid, hnc, htar, hh, hmemOp, hvsB, hbl, hseg⟩ :=
          findHandler_splitR hctx hrgn hrest hop hopSig hvs hf
        exact ⟨fr, Rb, hIn, hOut, midEff, by simp [hsp], hfid, hnc, htar, hh, hmemOp, hvsB, hbl,
          fun rT rU hr R_res => .guard hfn hc hp0 he0 (hseg rT rU hr R_res)⟩
    | cell hc hΩ hag heff hrv hrest =>
      simp only [findHandler, handles, Frame.asHandler] at hfind
      cases hf : findHandler Frame.asHandler op rest with
      | none => simp [hf] at hfind
      | some d' =>
        simp only [hf, Option.some.injEq] at hfind
        subst hfind
        have hvsM := hvs.congr hctx hrgn (heff op hop opSig hopSig)
        obtain ⟨fr, Rb, hIn, hOut, midEff, hsp, hfid, hnc, htar, hh, hmemOp, hvsB, hbl, hseg⟩ :=
          findHandler_splitR hctx hrgn hrest hop hopSig hvsM hf
        exact ⟨fr, Rb, hIn, hOut, midEff, by simp [hsp], hfid, hnc, htar, hh, hmemOp, hvsB, hbl,
          fun rT rU hr R_res => .cell hc hΩ hag heff hrv (hseg rT rU hr R_res)⟩
    | cellL hl hag heff hrv hrest =>
      simp only [findHandler, handles, Frame.asHandler] at hfind
      cases hf : findHandler Frame.asHandler op rest with
      | none => simp [hf] at hfind
      | some d' =>
        simp only [hf, Option.some.injEq] at hfind
        subst hfind
        have hvsM := hvs.congr hctx hrgn (heff op hop opSig hopSig)
        obtain ⟨fr, Rb, hIn, hOut, midEff, hsp, hfid, hnc, htar, hh, hmemOp, hvsB, hbl, hseg⟩ :=
          findHandler_splitR hctx hrgn hrest hop hopSig hvsM hf
        exact ⟨fr, Rb, hIn, hOut, midEff, by simp [hsp], hfid, hnc, htar, hh, hmemOp, hvsB, hbl,
          fun rT rU hr R_res => .cellL hl hag heff hrv (hseg rT rU hr R_res)⟩
    | lend hc hpar hag heff hrv hrest =>
      simp only [findHandler, handles, Frame.asHandler] at hfind
      cases hf : findHandler Frame.asHandler op rest with
      | none => simp [hf] at hfind
      | some d' =>
        simp only [hf, Option.some.injEq] at hfind
        subst hfind
        have hvsM := hvs.congr hctx hrgn (heff op hop opSig hopSig)
        obtain ⟨fr, Rb, hIn, hOut, midEff, hsp, hfid, hnc, htar, hh, hmemOp, hvsB, hbl, hseg⟩ :=
          findHandler_splitR hctx hrgn hrest hop hopSig hvsM hf
        exact ⟨fr, Rb, hIn, hOut, midEff, by simp [hsp], hfid, hnc, htar, hh, hmemOp, hvsB, hbl,
          fun rT rU hr R_res => .lend hc hpar hag heff hrv (hseg rT rU hr R_res)⟩
    | @yield R_mid _ _ _ _ _ _ _ _ hv hrest =>
      simp only [findHandler, handles, Frame.asHandler] at hfind
      cases hf : findHandler Frame.asHandler op rest with
      | none => simp [hf] at hfind
      | some d' =>
        simp only [hf, Option.some.injEq] at hfind
        subst hfind
        obtain ⟨fr, Rb, hIn, hOut, midEff, hsp, hfid, hnc, htar, hh, hmemOp, hvsB, hbl, hseg⟩ :=
          findHandler_splitR hctx hrgn hrest hop hopSig (hvs.of_empty R_mid) hf
        exact ⟨fr, Rb, hIn, hOut, midEff, by simp [hsp], hfid, hnc, htar, hh, hmemOp, hvsB, hbl,
          fun rT rU hr R_res => .yield hv (hseg rT rU hr R_res)⟩
    | exit hle _ _ _ _ _ _ =>
      exact absurd (hle op hop) (by simp)
    | loop hh hr1 hr2 hEq hres hρ hchk hrgnT hrest =>
      rename_i R_mid id h ρ Γ body hOut bodyEff midEff
      simp only [findHandler, handles, Frame.asHandler] at hfind
      cases hlu : h.ops.lookup op with
      | some arm =>
        simp only [hlu, Option.some.injEq] at hfind
        subst hfind
        have hmemOp := lookup_some_mem hlu
        have hvsB : HasValsR ctx S Ω R_mid vs opSig.params := by
          rcases hEq with rfl | rfl
          · exact hvs
          · exact hvs.of_empty R_mid
        exact ⟨.loop id h ρ body, R_mid, _, hOut, midEff, rfl, rfl, rfl, by simp [Frame.isTarget],
          hh, hmemOp, hvsB, hrest,
          fun rT rU hr R_res => by
            have hEmpty := hres op arm hmemOp opSig rT rU hopSig hr
            subst hEmpty
            exact .handler hh hr1 (.nil (Row.le_refl _))⟩
      | none =>
        simp only [hlu] at hfind
        have hnotIn : op ∉ handledOps h := by
          intro hm
          simp only [handledOps, List.mem_map] at hm
          rcases hm with ⟨⟨op', arm'⟩, hmem, heq⟩
          dsimp only at heq; subst heq
          exact list_lookup_none_not_mem hlu hmem
        have hop' : op ∈ midEff := hr1 op (Row.mem_remove.mpr ⟨hop, hnotIn⟩)
        have hvsM : HasValsR ctx S Ω R_mid vs opSig.params := by
          rcases hEq with rfl | rfl
          · exact hvs
          · exact hvs.of_empty R_mid
        cases hf : findHandler Frame.asHandler op rest with
        | none => simp [hf] at hfind
        | some d' =>
          simp only [hf, Option.some.injEq] at hfind
          subst hfind
          obtain ⟨fr, Rb, hIn', hOut', midEff', hsp, hfid, hnc, htar, hh', hmemOp, hvsB, hbl, hseg⟩ :=
            findHandler_splitR hctx hrgn hrest hop' hopSig hvsM hf
          exact ⟨fr, Rb, hIn', hOut', midEff', by simp [hsp], hfid, hnc, htar, hh', hmemOp, hvsB, hbl,
            fun rT rU hr R_res => .loop hh hr1 hr2 hEq hres hρ hchk hrgnT (hseg rT rU hr R_res)⟩

/-- Helper: applying a function-typed value (`HasValR ... (.fn ps r feff u ts)`)
    on a `StackOkR` stack preserves `StateRgnOk` (for both closures and live continuations). -/
theorem apply_fnVal_rgn_ok {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv} {p : Core.Program}
    (hp : ProgramRegionsOk ctx p)
    {fv : Value} {args : List Value} {ps : List FTy} {r : FTy} {feff : Row} {u : UseClass} {ts : Bool}
    {stack : List Frame} {store : Store Frame}
    (hfv : HasValR ctx S Ω R fv (.fn ps r feff u ts))
    (hargs : HasValsR ctx S Ω R args ps)
    (hstack : StackOkR ctx S Ω R stack r feff RgnEnv.empty ctx.mainRet ctx.mainEff)
    (hstore : StoreOkR ctx S Ω store)
    (hids : IdsUnique stack store.conts store.labels)
    (hcu : CellsUnique stack store.conts store.cells.size store.mem.next)
    (hmatch : CellsMatchStore stack store.conts store.cells store.mem.blocks S.laid) :
    match fv with
    | .clo fn fnCaps =>
      match callFn p fn fnCaps args stack store with
      | .next s' => StateRgnOk ctx S Ω s'
      | .halt w => HasVal ctx S w ctx.mainRet
      | .stuck => False
    | .cont cid =>
      (takeCont store.conts cid = none) ∨
      ∃ v seg conts',
        args = [v] ∧
        takeCont store.conts cid = some (seg, conts') ∧
        match deliver p v (seg ++ stack) { store with conts := conts' } with
        | .next s' => StateRgnOk ctx S Ω s'
        | .halt w => HasVal ctx S w ctx.mainRet
        | .stuck => False
    | _ => False := by
  cases hfv with
  | clo hfn hcaps =>
    obtain ⟨s', hs', hok⟩ := callFn_rgn_ok hp hfn hcaps hargs hstack hstore hids hcu hmatch
    dsimp only; rw [hs']; exact hok
  | @cont _ cid _ _ _ _ hcont =>
    cases hargs with
    | cons hv hnil =>
      cases hnil with
      | nil =>
        dsimp only
        cases htake : takeCont store.conts cid with
        | none => exact Or.inl rfl
        | some res =>
          rcases res with ⟨seg, conts'⟩
          obtain ⟨⟨argTy', retTy', segEff', eff', u', R_seg, hcid', hargNo, hseg⟩, hstore'⟩ :=
            hstore.takeContStore htake
          rw [hcont] at hcid'
          simp only [Option.some.injEq, Prod.mk.injEq] at hcid'
          rcases hcid' with ⟨rfl, rfl, rfl, rfl⟩
          right
          refine ⟨_, seg, conts', rfl, rfl, ?_⟩
          have hst' := (hseg R).append hstack
          have hvSeg := (hv.to_empty_of_noRgn hp.prog.ctxOk hp.rgnCtx hargNo).of_empty R_seg
          exact (deliver_leave_rgn_ok hp (seg ++ stack).length (seg ++ stack) (Nat.le_refl _)).1
            hvSeg hst' hstore' (hids.takeFromCont htake) (hcu.takeFromCont htake) (hmatch.takeFromCont htake)

/-! ## Single-Step & Multi-Step Preservation (`step_preserves_stateRgnOk`, `FullSeqStateOk`) -/

/-- The sole remaining runtime fault class once `FullSeqStateOk` holds (with cell room):
    explicitly defined primitive traps (checked integer overflow, div/rem by zero, shift, `below`, float trap). -/
def OnlyPrimFault (s : Core.State) : Prop :=
  ∃ prim args body vs,
    s.tm = .let_ (.prim prim args) body ∧
    evalAtoms s.env args = some vs ∧
    prim.eval vs = none

private theorem stepRgnOk_of_match {ctx : Ctx} {S S' : StoreTy} {Ω Ω' : ScopeStore}
    {stepRes : Step Core.State Value}
    (hextS : S.Extends S') (hextΩ : Ω.Extends S Ω') :
    (match stepRes with
      | .next s' => StateRgnOk ctx S' Ω' s'
      | .halt v => HasVal ctx S' v ctx.mainRet
      | .stuck => False) →
    match stepRes with
    | .next s' => ∃ S'' Ω'', S.Extends S'' ∧ Ω.Extends S Ω'' ∧ StateRgnOk ctx S'' Ω'' s'
    | .halt v => ∃ S'', S.Extends S'' ∧ HasVal ctx S'' v ctx.mainRet
    | .stuck => False := by
  cases stepRes with
  | next s' => intro h; exact ⟨S', Ω', hextS, hextΩ, h⟩
  | halt v => intro h; exact ⟨S', hextS, h⟩
  | stuck => intro h; exact h

private theorem HasValR.fn_nil_clo {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    {v : Value} {r : FTy} {eff : Row} {u : UseClass} {ts : Bool}
    (hv : HasValR ctx S Ω R v (.fn [] r eff u ts)) :
    ∃ fn caps sig, v = .clo fn caps ∧ ctx.fn? fn = some sig ∧
      HasValsR ctx S Ω RgnEnv.empty caps sig.caps ∧
      sig.params = [] ∧ sig.ret = r ∧ sig.eff = eff := by
  have hgen : ∀ {ty : FTy}, HasValR ctx S Ω R v ty → ty = .fn [] r eff u ts →
      ∃ fn caps sig, v = .clo fn caps ∧ ctx.fn? fn = some sig ∧
        HasValsR ctx S Ω RgnEnv.empty caps sig.caps ∧
        sig.params = [] ∧ sig.ret = r ∧ sig.eff = eff := by
    intro ty h heq
    cases h with
    | clo hfn hc =>
      simp only [FTy.fn.injEq] at heq
      rcases heq with ⟨hp, hr, he, _, _⟩
      exact ⟨_, _, _, rfl, hfn, hc, hp, hr, he⟩
    | cont _ => simp at heq
    | int _ | unit | data _ _ | label _ _ _ | ref _ _ _ _ _ | refL _ _ _ _ => cases heq
  exact hgen hv rfl

private theorem HasValR.fn_singleton_cases {ctx : Ctx} {S : StoreTy} {Ω : ScopeStore} {R : RgnEnv}
    {v : Value} {p0 r : FTy} {eff : Row} {u : UseClass} {ts : Bool}
    (hv : HasValR ctx S Ω R v (.fn [p0] r eff u ts)) :
    (∃ fn caps, v = .clo fn caps) ∨ (∃ cid, v = .cont cid) := by
  have hgen : ∀ {ty : FTy}, HasValR ctx S Ω R v ty → ty = .fn [p0] r eff u ts →
      (∃ fn caps, v = .clo fn caps) ∨ (∃ cid, v = .cont cid) := by
    intro ty h heq
    cases h with
    | clo _ _ => exact Or.inl ⟨_, _, rfl⟩
    | cont _ => exact Or.inr ⟨_, rfl⟩
    | int _ | unit | data _ _ | label _ _ _ | ref _ _ _ _ _ | refL _ _ _ _ => cases heq
  exact hgen hv rfl

private theorem HasValR.fn_changeR {ctx : Ctx} {S S' : StoreTy} {Ω Ω' : ScopeStore}
    {R R' : RgnEnv} {v : Value} {ps : List FTy} {r : FTy} {eff : Row} {u : UseClass} {ts : Bool}
    (hextS : S.Extends S') (hextΩ : Ω.Extends S Ω')
    (hv : HasValR ctx S Ω R v (.fn ps r eff u ts)) :
    HasValR ctx S' Ω' R' v (.fn ps r eff u ts) := by
  have hgen : ∀ {ty : FTy}, HasValR ctx S Ω R v ty → ty = .fn ps r eff u ts →
      HasValR ctx S' Ω' R' v (.fn ps r eff u ts) := by
    intro ty h heq
    cases h with
    | clo hfn hc =>
      rw [← heq]; exact .clo hfn (hc.mono hextS hextΩ)
    | cont hc =>
      rw [← heq]; exact .cont (hextS.conts _ _ hc)
    | int _ | unit | data _ _ | label _ _ _ | ref _ _ _ _ _ | refL _ _ _ _ => cases heq
  exact hgen hv rfl

private theorem FTy.ne_fn_ref_self (t r : FTy) (u : Bool) (rg : Rgn) (e : Row) (uc : UseClass) (ts : Bool) :
    t ≠ .fn [.ref u rg t] r e uc ts := by
  intro h
  have hsz := congrArg sizeOf h
  simp only [FTy.fn.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec, FTy.ref.sizeOf_spec] at hsz
  omega

/-- **Core Layer-2B Single-Step Preservation Theorem (`step_preserves_stateRgnOk`):**
    For any `ProgramRegionsOk` program (with `ctx.mainEff = []`), every `StateRgnOk` state
    satisfying `ContUnique s` and `s.store.cells.size + 1 < memBase` either hits `OnlyPrimFault s`
    or takes a clean step preserving `StateRgnOk` (or halts with a well-typed `ctx.mainRet` value).
    In particular, `Fault.contUsed`, `Fault.deadLabel`, and `Fault.deadCell` NEVER occur! -/
theorem step_preserves_stateRgnOk {ctx : Ctx} {p : Core.Program} {S : StoreTy} {Ω : ScopeStore}
    {s : Core.State}
    (hp : ProgramRegionsOk ctx p) (hmainEff : ctx.mainEff = [])
    (hs : StateRgnOk ctx S Ω s)
    (hcuCont : ContUnique s)
    (hroom : s.store.cells.size + 1 < memBase) :
    OnlyPrimFault s ∨
    match Core.step p s with
    | .next s' => ∃ S' Ω', S.Extends S' ∧ Ω.Extends S Ω' ∧ StateRgnOk ctx S' Ω' s'
    | .halt v => ∃ S', S.Extends S' ∧ HasVal ctx S' v ctx.mainRet
    | .stuck => False := by
  rcases hs with ⟨⟨Γ, tmTy, tmEff, R, henv, hchk, hrgn, hstack⟩, hstore, hids, hcu, hmatch⟩
  cases s with | mk tm env stack store =>
  dsimp only at henv hchk hrgn hstack hstore hids hcu hmatch hcuCont hroom ⊢
  have hndStack : (stackLiveCells stack).Nodup := hcu.stack_nodup
  have hrvStack : RValid R stack := hstack.rvalid hndStack
  cases tm with
  | ret a =>
    simp only [checkTm, beq_iff_eq] at hchk
    obtain ⟨v, hv, hvt⟩ := atom_eval_okR henv (inferAtom_sound hchk)
    right
    simp only [Core.step, hv]
    exact stepRgnOk_of_match (StoreTy.Extends.refl S) (ScopeStore.Extends.refl S Ω)
      ((deliver_leave_rgn_ok hp stack.length stack (Nat.le_refl _)).1
        hvt hstack hstore hids hcu hmatch)
  | let_ rhs body =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases hr : inferRhs ctx Γ rhs with
    | none => simp [hr] at hchk
    | some t =>
      simp only [hr] at hchk hrgn
      rcases rhs_eval_okR hp.prog.ctxOk hp.rgnCtx henv (inferRhs_sound hr) with
        ⟨prim, args, vs, rfl, hargs, hnone⟩ | ⟨v, hv, hvt⟩
      · exact Or.inl ⟨prim, args, body, vs, rfl, hargs, hnone⟩
      · right
        simp only [Core.step, hv]
        exact ⟨S, Ω, StoreTy.Extends.refl S, ScopeStore.Extends.refl S Ω,
          ⟨⟨Γ ++ [t], tmTy, tmEff, R, henv.append (.cons hvt .nil), hchk, hrgn, hstack⟩,
           hstore, hids, hcu, hmatch⟩⟩
  | call f args body =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases hf : inferAtom Γ f with
    | none => simp [hf] at hchk
    | some fty =>
      cases fty with
      | fn ps r feff u ts =>
        simp only [hf, Bool.and_eq_true, beq_iff_eq] at hchk hrgn
        rcases hchk with ⟨⟨hargsInf, hle⟩, hbodyChk⟩
        obtain ⟨fv, hfv, hfvt⟩ := atom_eval_okR henv (inferAtom_sound hf)
        obtain ⟨vs, hvs, hvst⟩ := atoms_eval_okR henv (inferAtoms_sound hargsInf)
        have hst' := StackOkR.call ((Row.leBool_iff _ _).mp hle) henv hbodyChk hrgn hstack
        have happ := apply_fnVal_rgn_ok hp hfvt hvst hst' hstore
          (hids.pushNonId rfl) (hcu.pushNonCell rfl) (hmatch.pushNonCell rfl)
        cases hfvt with
        | clo _ _ =>
          right; simp only [Core.step, evalCall, apply, hfv, hvs]
          exact stepRgnOk_of_match (StoreTy.Extends.refl S) (ScopeStore.Extends.refl S Ω) happ
        | cont _ =>
          dsimp only at happ
          rcases happ with hnone | ⟨v, seg, conts', rfl, htake, hdel⟩
          · exact False.elim (contUnique_no_contUsed hcuCont rfl hfv hnone)
          · right; simp only [Core.step, evalCall, apply, hfv, hvs, htake]
            exact stepRgnOk_of_match (StoreTy.Extends.refl S) (ScopeStore.Extends.refl S Ω) hdel
      | label rg τ =>
        cases args with
        | nil => simp [hf] at hchk
        | cons a rest =>
          cases rest with
          | cons _ _ => simp [hf] at hchk
          | nil =>
            simp only [hf, Bool.and_eq_true, beq_iff_eq] at hchk hrgn
            rcases hchk with ⟨haInf, hbodyChk⟩
            obtain ⟨fv, hfv, hfvt⟩ := atom_eval_okR henv (inferAtom_sound hf)
            obtain ⟨av, hav, havt⟩ := atom_eval_okR henv (inferAtom_sound haInf)
            cases hfvt with
            | @label _ id _ _ hl hR hag =>
              have hliveId : id ∈ stackLiveLabels stack := hrvStack.labelsLive rg id hR
              have hne : findLabel Frame.asLabel id (.call env body :: stack) ≠ none :=
                findLabel_ne_none_of_mem (by simpa [stackLiveLabels] using hliveId)
              cases hfl : findLabel Frame.asLabel id (.call env body :: stack) with
              | none => exact absurd hfl hne
              | some res =>
                rcases res with ⟨above, below⟩
                have hst' : StackOkR ctx S Ω R (.call env body :: stack) .never tmEff
                    RgnEnv.empty ctx.mainRet ctx.mainEff :=
                  .call (Row.le_refl _) henv hbodyChk hrgn hstack
                obtain ⟨τ', tEff, hsp, hno, hl', hbl⟩ := findLabel_splitR hst' hfl
                rw [hl] at hl'; cases hl'
                have havtB : HasValR ctx S Ω (Ω.labelEnv id) av τ :=
                  havt.congr hp.prog.ctxOk hp.rgnCtx hag
                right
                simp only [Core.step, evalCall, apply, hfv, evalAtoms, hav, hfl]
                exact stepRgnOk_of_match (StoreTy.Extends.refl S) (ScopeStore.Extends.refl S Ω)
                  ((deliver_leave_rgn_ok hp (.call env body :: stack).length (.call env body :: stack)
                    (Nat.le_refl _)).2 hsp hst' hno (by simp [Frame.isTarget]) (.yield havtB) hbl
                    hstore (hids.pushNonId rfl) (hcu.pushNonCell rfl) (hmatch.pushNonCell rfl))
      | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | never => simp [hf] at hchk
  | tail f args =>
    simp only [checkTm] at hchk
    cases hf : inferAtom Γ f with
    | none => simp [hf] at hchk
    | some fty =>
      cases fty with
      | fn ps r feff u ts =>
        simp only [hf, Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk with ⟨⟨rfl, hargsInf⟩, hle⟩
        obtain ⟨fv, hfv, hfvt⟩ := atom_eval_okR henv (inferAtom_sound hf)
        obtain ⟨vs, hvs, hvst⟩ := atoms_eval_okR henv (inferAtoms_sound hargsInf)
        have happ := apply_fnVal_rgn_ok hp hfvt hvst
          (hstack.weakenEff ((Row.leBool_iff _ _).mp hle)) hstore hids hcu hmatch
        cases hfvt with
        | clo _ _ =>
          right; simp only [Core.step, evalCall, apply, hfv, hvs]
          exact stepRgnOk_of_match (StoreTy.Extends.refl S) (ScopeStore.Extends.refl S Ω) happ
        | cont _ =>
          dsimp only at happ
          rcases happ with hnone | ⟨v, seg, conts', rfl, htake, hdel⟩
          · exact False.elim (contUnique_no_contUsed hcuCont rfl hfv hnone)
          · right; simp only [Core.step, evalCall, apply, hfv, hvs, htake]
            exact stepRgnOk_of_match (StoreTy.Extends.refl S) (ScopeStore.Extends.refl S Ω) hdel
      | label rg τ =>
        cases args with
        | nil => simp [hf] at hchk
        | cons a rest =>
          cases rest with
          | cons _ _ => simp [hf] at hchk
          | nil =>
            simp only [hf, beq_iff_eq] at hchk
            obtain ⟨fv, hfv, hfvt⟩ := atom_eval_okR henv (inferAtom_sound hf)
            obtain ⟨av, hav, havt⟩ := atom_eval_okR henv (inferAtom_sound hchk)
            cases hfvt with
            | @label _ id _ _ hl hR hag =>
              have hliveId : id ∈ stackLiveLabels stack := hrvStack.labelsLive rg id hR
              have hne : findLabel Frame.asLabel id stack ≠ none :=
                findLabel_ne_none_of_mem hliveId
              cases hfl : findLabel Frame.asLabel id stack with
              | none => exact absurd hfl hne
              | some res =>
                rcases res with ⟨above, below⟩
                obtain ⟨τ', tEff, hsp, hno, hl', hbl⟩ := findLabel_splitR hstack hfl
                rw [hl] at hl'; cases hl'
                have havtB : HasValR ctx S Ω (Ω.labelEnv id) av τ :=
                  havt.congr hp.prog.ctxOk hp.rgnCtx hag
                right
                simp only [Core.step, evalCall, apply, hfv, evalAtoms, hav, hfl]
                exact stepRgnOk_of_match (StoreTy.Extends.refl S) (ScopeStore.Extends.refl S Ω)
                  ((deliver_leave_rgn_ok hp stack.length stack (Nat.le_refl _)).2
                    hsp hstack hno (by simp [Frame.isTarget]) (.yield havtB) hbl
                    hstore hids hcu hmatch)
      | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | never => simp [hf] at hchk
  | handle retFn ops caps thunk body =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases hc : inferAtoms Γ caps with
    | none => simp [hc] at hchk
    | some capTys =>
      cases ht : inferAtom Γ thunk with
      | none => simp [hc, ht] at hchk
      | some tty =>
        cases tty with
        | fn ps thunkRet thunkEff u ts =>
          cases ps with
          | cons _ _ => simp [hc, ht] at hchk
          | nil =>
            cases hr : ctx.fn? retFn with
            | none => simp [hc, ht, hr] at hchk
            | some retSig =>
              simp only [hc, ht, hr, Bool.and_eq_true, beq_iff_eq] at hchk hrgn
              rcases hchk with ⟨⟨⟨⟨⟨hrc, hrp⟩, hre⟩, hrow⟩, hops⟩, hbodyChk⟩
              obtain ⟨cvs, hcvs, hcvst⟩ := atoms_eval_okR henv (inferAtoms_sound hc)
              obtain ⟨tv, htv, htvt⟩ := atom_eval_okR henv (inferAtom_sound ht)
              have hcvsEmpty : HasValsR ctx S Ω RgnEnv.empty cvs capTys :=
                hcvst.to_empty_of_noRgn hp.prog.ctxOk hp.rgnCtx (hrc ▸ hp.rgnCtx.capsNoRgn retFn retSig hr)
              have hHok : HandlerOkR ctx S Ω ⟨retFn, ops, cvs⟩ thunkRet retSig.ret tmEff :=
                .mk hcvsEmpty hr hrc hrp rfl ((Row.leBool_iff _ _).mp hre) (checkHandlerOps_sound hops)
              have hst' : StackOkR ctx S Ω RgnEnv.empty
                  (.handler store.labels ⟨retFn, ops, cvs⟩ :: .call env body :: stack)
                  thunkRet thunkEff RgnEnv.empty ctx.mainRet ctx.mainEff :=
                .handler hHok ((Row.leBool_iff _ _).mp hrow)
                  (.call (Row.le_refl _) henv hbodyChk hrgn hstack)
              obtain ⟨fn, fnCaps, fnSig, rfl, hfn, hfcaps, hfp, hfr, hfe⟩ := htvt.fn_nil_clo
              obtain ⟨s', hs', hok⟩ := callFn_rgn_ok (R := RgnEnv.empty) hp hfn hfcaps
                (by rw [hfp]; exact .nil)
                (by rw [hfr, hfe]; exact hst') hstore.bumpLabel
                ((hids.pushNonId rfl).pushFresh rfl)
                ((hcu.pushNonCell rfl).pushNonCell rfl)
                ((hmatch.pushNonCell rfl).pushNonCell rfl)
              right; simp only [Core.step, evalCall, evalAtoms, apply, hcvs, htv]
              rw [hs']
              exact ⟨S, Ω, StoreTy.Extends.refl S, ScopeStore.Extends.refl S Ω, hok⟩
        | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [hc, ht] at hchk
  | handleTail retFn ops caps thunk =>
    simp only [checkTm] at hchk
    cases hc : inferAtoms Γ caps with
    | none => simp [hc] at hchk
    | some capTys =>
      cases ht : inferAtom Γ thunk with
      | none => simp [hc, ht] at hchk
      | some tty =>
        cases tty with
        | fn ps thunkRet thunkEff u ts =>
          cases ps with
          | cons _ _ => simp [hc, ht] at hchk
          | nil =>
            cases hr : ctx.fn? retFn with
            | none => simp [hc, ht, hr] at hchk
            | some retSig =>
              simp only [hc, ht, hr, Bool.and_eq_true, beq_iff_eq] at hchk
              rcases hchk with ⟨⟨⟨⟨⟨hrc, hrp⟩, hro⟩, hre⟩, hrow⟩, hops⟩
              obtain ⟨cvs, hcvs, hcvst⟩ := atoms_eval_okR henv (inferAtoms_sound hc)
              obtain ⟨tv, htv, htvt⟩ := atom_eval_okR henv (inferAtom_sound ht)
              have hcvsEmpty : HasValsR ctx S Ω RgnEnv.empty cvs capTys :=
                hcvst.to_empty_of_noRgn hp.prog.ctxOk hp.rgnCtx (hrc ▸ hp.rgnCtx.capsNoRgn retFn retSig hr)
              have hHok : HandlerOkR ctx S Ω ⟨retFn, ops, cvs⟩ thunkRet tmTy tmEff :=
                .mk hcvsEmpty hr hrc hrp hro ((Row.leBool_iff _ _).mp hre) (checkHandlerOps_sound hops)
              have hst' : StackOkR ctx S Ω RgnEnv.empty
                  (.handler store.labels ⟨retFn, ops, cvs⟩ :: stack)
                  thunkRet thunkEff RgnEnv.empty ctx.mainRet ctx.mainEff :=
                .handler hHok ((Row.leBool_iff _ _).mp hrow) hstack
              obtain ⟨fn, fnCaps, fnSig, rfl, hfn, hfcaps, hfp, hfr, hfe⟩ := htvt.fn_nil_clo
              obtain ⟨s', hs', hok⟩ := callFn_rgn_ok (R := RgnEnv.empty) hp hfn hfcaps
                (by rw [hfp]; exact .nil)
                (by rw [hfr, hfe]; exact hst') hstore.bumpLabel
                (hids.pushFresh rfl) (hcu.pushNonCell rfl) (hmatch.pushNonCell rfl)
              right; simp only [Core.step, evalCall, evalAtoms, apply, hcvs, htv]
              rw [hs']
              exact ⟨S, Ω, StoreTy.Extends.refl S, ScopeStore.Extends.refl S Ω, hok⟩
        | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [hc, ht] at hchk
  | raise op args =>
    simp only [checkTm] at hchk
    cases hop : ctx.op? op with
    | none => simp [hop] at hchk
    | some opSig =>
      simp only [hop, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hresNone, hopCont⟩, hargsInf⟩
      have hopIn : op ∈ tmEff := by simpa using hopCont
      obtain ⟨vs, hvs, hvst⟩ := atoms_eval_okR henv (inferAtoms_sound hargsInf)
      obtain ⟨d, _, _, _, _, _, hf, _⟩ :=
        findHandler_spec hstack.toStackOk (List.nodup_append.mp hids.nodup).1 hopIn (by rw [hmainEff]; simp)
      obtain ⟨fr, R_below, hIn, hOut, midEff, hsp, hfid, _, htar, hh, hmemOp, hvsB, hbl, _⟩ :=
        findHandler_splitR hp.prog.ctxOk hp.rgnCtx hstack hopIn hop hvst hf
      cases hh with
      | mk hcaps _ _ _ _ _ hops =>
        obtain ⟨opSig', armSig, hop', harm, hac, har, hae, hap⟩ := hops op d.arm hmemOp
        rw [hop] at hop'; cases hop'
        rw [hresNone] at hap
        have hno : ∀ f ∈ d.above, f.isTarget (.handler d.id) = false := by
          intro f hm
          cases ht : f.isTarget (.handler d.id) with
          | false => rfl
          | true =>
            have h1 : d.id ∈ stackIds d.above := mem_stackIds_of_isTarget hm (Or.inl ht)
            have hnd := hids.nodup
            rw [hsp, stackIds_append, List.append_assoc] at hnd
            have hdisj := (List.nodup_append.mp hnd).2.2
            have h2 : d.id ∈ stackIds (fr :: d.below) ++ contsIds store.conts := by
              simp [stackIds, hfid]
            exact False.elim (hdisj d.id h1 d.id h2 rfl)
        have hafter : AfterOkR ctx S Ω R_below (.invoke d.arm d.handler.caps vs) hOut midEff :=
          har ▸ .invoke harm (hac ▸ hcaps) (hap ▸ hvsB) hae
        right; simp only [Core.step, hvs, hf]
        exact stepRgnOk_of_match (StoreTy.Extends.refl S) (ScopeStore.Extends.refl S Ω)
          ((deliver_leave_rgn_ok hp stack.length stack (Nat.le_refl _)).2
            hsp hstack hno htar hafter hbl hstore hids hcu hmatch)
  | perform op args body =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases hop : ctx.op? op with
    | none => simp [hop] at hchk
    | some opSig =>
      cases hres : opSig.resume with
      | none => simp [hop, hres] at hchk
      | some pair =>
        rcases pair with ⟨resTy, resUse⟩
        simp only [hop, hres, Bool.and_eq_true, beq_iff_eq] at hchk hrgn
        rcases hchk with ⟨⟨hopCont, hargsInf⟩, hbodyChk⟩
        have hopIn : op ∈ tmEff := by simpa using hopCont
        obtain ⟨vs, hvs, hvst⟩ := atoms_eval_okR henv (inferAtoms_sound hargsInf)
        obtain ⟨d, _, _, _, _, _, hf, _⟩ :=
          findHandler_spec hstack.toStackOk (List.nodup_append.mp hids.nodup).1 hopIn (by rw [hmainEff]; simp)
        obtain ⟨fr, R_below, hIn, hOut, midEff, hsp, hfid, hnc, _, hh, hmemOp, hvsB, hbl, hsegFn⟩ :=
          findHandler_splitR hp.prog.ctxOk hp.rgnCtx hstack hopIn hop hvst hf
        cases hh with
        | mk hcaps hret hrc hrp hro hre hops =>
          obtain ⟨opSig', armSig, hop', harm, hac, har, hae, hap⟩ := hops op d.arm hmemOp
          rw [hop] at hop'; cases hop'
          rw [hres] at hap
          let seg : List Frame := .call env body :: d.above ++ [.handler d.id d.handler]
          have hsegOk : ∀ R_res, StackOkR ctx S Ω R seg resTy tmEff R_res hOut midEff :=
            fun R_res => .call (Row.le_refl _) henv hbodyChk hrgn (hsegFn resTy resUse hres R_res)
          have hresNo : resTy.hasAnyRgn = false := hp.rgnCtx.resumeNoRgn op opSig resTy resUse hop hres
          obtain ⟨hextS, hstore'⟩ := hstore.pushCont (u := resUse) hresNo hsegOk
          have hextΩ := ScopeStore.Extends.refl S Ω
          have hcontVal : HasValR ctx (S.addCont store.conts.length (resTy, hOut, midEff, resUse)) Ω R_below
              (.cont store.conts.length) (.fn [resTy] hOut midEff resUse false) :=
            .cont (by simp [StoreTy.addCont])
          have hargsArm : HasValsR ctx (S.addCont store.conts.length (resTy, hOut, midEff, resUse)) Ω R_below
              (vs ++ [.cont store.conts.length]) armSig.params := by
            rw [hap]; exact (hvsB.mono hextS hextΩ).append (.cons hcontVal .nil)
          have hids' := IdsUnique.moveToCont (id := d.id) (h := d.handler) (ρ := env) (body := body) hfid (hsp ▸ hids)
          have hcu' := CellsUnique.moveToCont (id := d.id) (h := d.handler) (ρ := env) (body := body) hnc (hsp ▸ hcu)
          have hmatch' := CellsMatchStore.moveToCont (id := d.id) (hH := d.handler) (ρ := env) (body := body) hnc (hsp ▸ hmatch)
          obtain ⟨s', hs', hok⟩ := callFn_rgn_ok hp harm
            (by rw [hac]; exact hcaps.mono hextS hextΩ) hargsArm
            (by rw [har]; exact (hbl.mono hextS hextΩ).weakenEff hae)
            hstore' hids' hcu' hmatch'
          right; simp only [Core.step, hvs, hf]
          change match callFn p d.arm d.handler.caps (vs ++ [.cont store.conts.length]) d.below
              { store with conts := store.conts ++ [some seg] } with
            | .next s' => _ | .halt v => _ | .stuck => _
          rw [hs']
          exact ⟨_, Ω, hextS, hextΩ, hok⟩
  | label thunk body =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases ht : inferAtom Γ thunk with
    | none => simp [ht] at hchk
    | some tty =>
      cases tty with
      | fn ps τ' teff u ts =>
        match ps with
        | [.label rg τ] =>
          simp only [ht, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk hrgn
          rcases hchk with ⟨⟨rfl, hle⟩, hbodyChk⟩
          rcases hrgn with ⟨⟨⟨_, hτNoRg⟩, heffNoRg⟩, hbodyRgn⟩
          obtain ⟨tv, htv, htvt⟩ := atom_eval_okR henv (inferAtom_sound ht)
          obtain ⟨hextS, hextΩ, hstore'⟩ := hstore.addLabelStore (t := τ) (R_below := R)
          let R_in : RgnEnv := R.set rg (.lab store.labels)
          have hagτ : R_in.AgreeOn R (fun r => τ.hasRgn r = true) :=
            RgnEnv.set_agreeOn (by rw [hτNoRg]; simp)
          have hlabVal : HasValR ctx (S.addLabel store.labels τ) (Ω.addLabel store.labels R) R_in
              (.label store.labels) (.label rg τ) :=
            .label (by simp [StoreTy.addLabel]) (by simp [R_in, RgnEnv.set])
              (by simp [ScopeStore.addLabel]; exact hagτ)
          have hst' : StackOkR ctx (S.addLabel store.labels τ) (Ω.addLabel store.labels R) R_in
              (.label store.labels :: .call env body :: stack) τ teff RgnEnv.empty ctx.mainRet ctx.mainEff :=
            .label (by simp [StoreTy.addLabel]) (by simp [ScopeStore.addLabel]) hagτ
              (fun op hop opSig hopSig => RgnEnv.set_agreeOn
                (by rw [effHasRgn_false_op heffNoRg hop hopSig]; simp))
              (fun rest hrv => hrv.pushLabel)
              (.call ((Row.leBool_iff _ _).mp hle) (henv.mono hextS hextΩ) hbodyChk hbodyRgn
                (hstack.mono hextS hextΩ))
          have htvtIn : HasValR ctx (S.addLabel store.labels τ) (Ω.addLabel store.labels R) R_in tv
              (.fn [.label rg τ] τ teff u ts) := htvt.fn_changeR hextS hextΩ
          have happ := apply_fnVal_rgn_ok hp htvtIn (.cons hlabVal .nil) hst' hstore'
            ((hids.pushNonId rfl).pushFresh rfl)
            ((hcu.pushNonCell rfl).pushNonCell rfl)
            ((hmatch.pushNonCell rfl).pushNonCell rfl)
          rcases htvt.fn_singleton_cases with ⟨fn, fnCaps, rfl⟩ | ⟨cid, rfl⟩
          · right; simp only [Core.step, apply, evalScope, htv]
            exact stepRgnOk_of_match hextS hextΩ (by simpa using happ)
          · dsimp only at happ
            rcases happ with hnone | ⟨v, seg, conts', hvEq, htake, hdel⟩
            · exact False.elim (contUnique_no_contUsed hcuCont rfl htv hnone)
            · simp only [List.cons.injEq, and_true] at hvEq; subst hvEq
              right; simp only [Core.step, apply, evalScope, htv, htake]
              exact stepRgnOk_of_match hextS hextΩ hdel
        | [] | _ :: _ :: _ | [.int] | [.unit] | [.data _] | [.fn _ _ _ _ _] | [.ref _ _ _] | [.refL _ _ _ _] | [.never] =>
          simp [ht] at hchk
      | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [ht] at hchk
  | labelTail thunk =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases ht : inferAtom Γ thunk with
    | none => simp [ht] at hchk
    | some tty =>
      cases tty with
      | fn ps τ' teff u ts =>
        match ps with
        | [.label rg τ] =>
          simp only [ht, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk hrgn
          rcases hchk with ⟨⟨rfl, rfl⟩, hle⟩
          rcases hrgn with ⟨⟨_, hτNoRg⟩, heffNoRg⟩
          obtain ⟨tv, htv, htvt⟩ := atom_eval_okR henv (inferAtom_sound ht)
          obtain ⟨hextS, hextΩ, hstore'⟩ := hstore.addLabelStore (t := τ) (R_below := R)
          let R_in : RgnEnv := R.set rg (.lab store.labels)
          have hagτ : R_in.AgreeOn R (fun r => τ.hasRgn r = true) :=
            RgnEnv.set_agreeOn (by rw [hτNoRg]; simp)
          have hlabVal : HasValR ctx (S.addLabel store.labels τ) (Ω.addLabel store.labels R) R_in
              (.label store.labels) (.label rg τ) :=
            .label (by simp [StoreTy.addLabel]) (by simp [R_in, RgnEnv.set])
              (by simp [ScopeStore.addLabel]; exact hagτ)
          have hst' : StackOkR ctx (S.addLabel store.labels τ) (Ω.addLabel store.labels R) R_in
              (.label store.labels :: stack) τ teff RgnEnv.empty ctx.mainRet ctx.mainEff :=
            .label (by simp [StoreTy.addLabel]) (by simp [ScopeStore.addLabel]) hagτ
              (fun op hop opSig hopSig => RgnEnv.set_agreeOn
                (by rw [effHasRgn_false_op heffNoRg hop hopSig]; simp))
              (fun rest hrv => hrv.pushLabel)
              ((hstack.mono hextS hextΩ).weakenEff ((Row.leBool_iff _ _).mp hle))
          have htvtIn : HasValR ctx (S.addLabel store.labels τ) (Ω.addLabel store.labels R) R_in tv
              (.fn [.label rg τ] τ teff u ts) := htvt.fn_changeR hextS hextΩ
          have happ := apply_fnVal_rgn_ok hp htvtIn (.cons hlabVal .nil) hst' hstore'
            (hids.pushFresh rfl) (hcu.pushNonCell rfl) (hmatch.pushNonCell rfl)
          rcases htvt.fn_singleton_cases with ⟨fn, fnCaps, rfl⟩ | ⟨cid, rfl⟩
          · right; simp only [Core.step, apply, evalScope, htv]
            exact stepRgnOk_of_match hextS hextΩ (by simpa using happ)
          · dsimp only at happ
            rcases happ with hnone | ⟨v, seg, conts', hvEq, htake, hdel⟩
            · exact False.elim (contUnique_no_contUsed hcuCont rfl htv hnone)
            · simp only [List.cons.injEq, and_true] at hvEq; subst hvEq
              right; simp only [Core.step, apply, evalScope, htv, htake]
              exact stepRgnOk_of_match hextS hextΩ hdel
        | [] | _ :: _ :: _ | [.int] | [.unit] | [.data _] | [.fn _ _ _ _ _] | [.ref _ _ _] | [.refL _ _ _ _] | [.never] =>
          simp [ht] at hchk
      | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [ht] at hchk
  | guard cleanup thunk body =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases hc : inferAtom Γ cleanup with
    | none => simp [hc] at hchk
    | some cty =>
      cases ht : inferAtom Γ thunk with
      | none => simp [hc, ht] at hchk
      | some tty =>
        cases cty with
        | fn cps cRet ceff cu cts =>
          cases cps with
          | cons _ _ => simp [hc, ht] at hchk
          | nil =>
            cases ceff with
            | cons _ _ => simp [hc, ht] at hchk
            | nil =>
              cases tty with
              | fn tps tRet teff tu tts =>
                cases tps with
                | cons _ _ => simp [hc, ht] at hchk
                | nil =>
                  simp only [hc, ht, Bool.and_eq_true] at hchk hrgn
                  rcases hchk with ⟨hle, hbodyChk⟩
                  obtain ⟨cv, hcv, hcvt⟩ := atom_eval_okR henv (inferAtom_sound hc)
                  obtain ⟨tv, htv, htvt⟩ := atom_eval_okR henv (inferAtom_sound ht)
                  obtain ⟨cfn, ccaps, csig, rfl, hcfn, hccaps, hcp, _, hce⟩ := hcvt.fn_nil_clo
                  obtain ⟨tfn, tcaps, tsig, rfl, htfn, htcaps, htp, htr, hte⟩ := htvt.fn_nil_clo
                  have hst' : StackOkR ctx S Ω R (.guard cfn ccaps :: .call env body :: stack)
                      tRet teff RgnEnv.empty ctx.mainRet ctx.mainEff :=
                    .guard hcfn hccaps hcp hce
                      (.call ((Row.leBool_iff _ _).mp hle) henv hbodyChk hrgn hstack)
                  obtain ⟨s', hs', hok⟩ := callFn_rgn_ok (R := R) hp htfn htcaps
                    (by rw [htp]; exact .nil)
                    (by rw [htr, hte]; exact hst') hstore
                    ((hids.pushNonId rfl).pushNonId rfl)
                    ((hcu.pushNonCell rfl).pushNonCell rfl)
                    ((hmatch.pushNonCell rfl).pushNonCell rfl)
                  right; simp only [Core.step, evalClosure, evalCall, evalAtoms, apply, hcv, htv]
                  rw [hs']
                  exact ⟨S, Ω, StoreTy.Extends.refl S, ScopeStore.Extends.refl S Ω, hok⟩
              | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [hc, ht] at hchk
        | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [hc, ht] at hchk
  | guardTail cleanup thunk =>
    simp only [checkTm] at hchk
    cases hc : inferAtom Γ cleanup with
    | none => simp [hc] at hchk
    | some cty =>
      cases ht : inferAtom Γ thunk with
      | none => simp [hc, ht] at hchk
      | some tty =>
        cases cty with
        | fn cps cRet ceff cu cts =>
          cases cps with
          | cons _ _ => simp [hc, ht] at hchk
          | nil =>
            cases ceff with
            | cons _ _ => simp [hc, ht] at hchk
            | nil =>
              cases tty with
              | fn tps tRet teff tu tts =>
                cases tps with
                | cons _ _ => simp [hc, ht] at hchk
                | nil =>
                  simp only [hc, ht, Bool.and_eq_true, beq_iff_eq] at hchk
                  rcases hchk with ⟨rfl, hle⟩
                  obtain ⟨cv, hcv, hcvt⟩ := atom_eval_okR henv (inferAtom_sound hc)
                  obtain ⟨tv, htv, htvt⟩ := atom_eval_okR henv (inferAtom_sound ht)
                  obtain ⟨cfn, ccaps, csig, rfl, hcfn, hccaps, hcp, _, hce⟩ := hcvt.fn_nil_clo
                  obtain ⟨tfn, tcaps, tsig, rfl, htfn, htcaps, htp, htr, hte⟩ := htvt.fn_nil_clo
                  have hst' : StackOkR ctx S Ω R (.guard cfn ccaps :: stack)
                      tRet teff RgnEnv.empty ctx.mainRet ctx.mainEff :=
                    .guard hcfn hccaps hcp hce (hstack.weakenEff ((Row.leBool_iff _ _).mp hle))
                  obtain ⟨s', hs', hok⟩ := callFn_rgn_ok (R := R) hp htfn htcaps
                    (by rw [htp]; exact .nil)
                    (by rw [htr, hte]; exact hst') hstore
                    (hids.pushNonId rfl) (hcu.pushNonCell rfl) (hmatch.pushNonCell rfl)
                  right; simp only [Core.step, evalClosure, evalCall, evalAtoms, apply, hcv, htv]
                  rw [hs']
                  exact ⟨S, Ω, StoreTy.Extends.refl S, ScopeStore.Extends.refl S Ω, hok⟩
              | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [hc, ht] at hchk
        | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [hc, ht] at hchk
  | cancel k body =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases hk : inferAtom Γ k with
    | none => simp [hk] at hchk
    | some kty =>
      cases kty with
      | fn ps r keff u ts =>
        simp only [hk, Bool.and_eq_true] at hchk
        obtain ⟨kv, hkv, hkvt⟩ := atom_eval_okR henv (inferAtom_sound hk)
        cases hkvt with
        | clo hfn hcaps =>
          rename_i fn' caps' sig'
          cases hdrop : p.drops.lookup fn' with
          | some d =>
            have hmem : (fn', d) ∈ p.drops := lookup_some_mem hdrop
            obtain ⟨fsig, dsig, hfsig, hdsig, hdp, hdc, hdr, hde⟩ := hp.prog.dropsOk fn' d hmem
            rw [hfn] at hfsig; cases hfsig
            have hcaps' : HasValsR ctx S Ω R caps' dsig.params := by rw [hdp]; exact hcaps.of_empty R
            have hnil' : HasValsR ctx S Ω RgnEnv.empty [] dsig.caps := by rw [hdc]; exact .nil
            have hst' : StackOkR ctx S Ω R (.call env body :: stack) dsig.ret dsig.eff
                RgnEnv.empty ctx.mainRet ctx.mainEff := by
              rw [hdr, hde]; exact .call (Row.le_nil _) henv hchk.2 hrgn hstack
            obtain ⟨s', hs', hok⟩ := callFn_rgn_ok hp hdsig hnil' hcaps' hst' hstore
              (hids.pushNonId rfl) (hcu.pushNonCell rfl) (hmatch.pushNonCell rfl)
            right; simp only [Core.step, dropOf, hkv, hdrop, Option.map_some]
            rw [hs']
            exact ⟨S, Ω, StoreTy.Extends.refl S, ScopeStore.Extends.refl S Ω, hok⟩
          | none =>
            right; simp only [Core.step, dropOf, hkv, hdrop, Option.map_none, evalCont]
            exact ⟨S, Ω, StoreTy.Extends.refl S, ScopeStore.Extends.refl S Ω,
              ⟨⟨Γ ++ [.unit], tmTy, tmEff, R, henv.append (.cons .unit .nil), hchk.2, hrgn, hstack⟩,
               hstore, hids, hcu, hmatch⟩⟩
        | @cont _ cid _ _ _ _ hcont =>
          cases htake : takeCont store.conts cid with
          | none => exact False.elim (contUnique_no_contUsed hcuCont rfl hkv htake)
          | some res =>
            rcases res with ⟨seg, conts'⟩
            obtain ⟨⟨argTy, retTy, segEff, eff', u', R_seg, hcid', _, hseg⟩, hstore1⟩ :=
              hstore.takeContStore htake
            rw [hcont] at hcid'
            simp only [Option.some.injEq, Prod.mk.injEq] at hcid'
            rcases hcid' with ⟨_, _, rfl, _⟩
            obtain ⟨hextS, hextΩ, hstore2⟩ := hstore1.addLabelStore (t := .unit) (R_below := R)
            have hbelow := StackOkR.call ((Row.leBool_iff _ _).mp hchk.1)
              (henv.mono hextS hextΩ) hchk.2 hrgn (hstack.mono hextS hextΩ)
            have htail : StackOkR ctx (S.addLabel store.labels .unit) (Ω.addLabel store.labels R)
                RgnEnv.empty (.yield .unit :: .label store.labels :: .call env body :: stack)
                retTy keff RgnEnv.empty ctx.mainRet ctx.mainEff :=
              .yield .unit
                (.label (by simp [StoreTy.addLabel]) (by simp [ScopeStore.addLabel])
                  (RgnEnv.AgreeOn.refl R _) (fun _ _ _ _ => RgnEnv.AgreeOn.refl R _)
                  (fun _ hrv => hrv.pushLabelSame) hbelow)
            have hfull : StackOkR ctx (S.addLabel store.labels .unit) (Ω.addLabel store.labels R)
                R_seg ((seg ++ [.yield .unit]) ++ .label store.labels :: .call env body :: stack)
                argTy segEff RgnEnv.empty ctx.mainRet ctx.mainEff := by
              rw [List.append_assoc]
              exact ((hseg RgnEnv.empty).mono hextS hextΩ).append htail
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
            have hids' : IdsUnique ((seg ++ [.yield .unit]) ++ .label store.labels :: .call env body :: stack)
                conts' (store.labels + 1) := by
              simpa [List.append_assoc] using hids.cancelCont (v := .unit) (ρ := env) (body := body) htake
            have hcu' : CellsUnique ((seg ++ [.yield .unit]) ++ .label store.labels :: .call env body :: stack)
                conts' store.cells.size store.mem.next := by
              simpa [List.append_assoc] using hcu.cancelCont (lbl := store.labels) (v := .unit) (ρ := env) (body := body) htake
            have hmatch' : CellsMatchStore ((seg ++ [.yield .unit]) ++ .label store.labels :: .call env body :: stack)
                conts' store.cells store.mem.blocks S.laid := by
              simpa [List.append_assoc] using hmatch.cancelCont (lbl := store.labels) (v := .unit) (ρ := env) (body := body) htake
            have hlv := (deliver_leave_rgn_ok hp
              ((seg ++ [Frame.yield .unit]) ++ Frame.label store.labels :: Frame.call env body :: stack).length
              ((seg ++ [Frame.yield .unit]) ++ Frame.label store.labels :: Frame.call env body :: stack) (Nat.le_refl _)).2
              rfl hfull hno (by simp [Frame.isTarget]) (.yield .unit) hbelow hstore2 hids' hcu' hmatch'
            right; simp only [Core.step, dropOf, hkv, evalCont, htake, Value.unit]
            rw [List.append_assoc] at hlv
            exact stepRgnOk_of_match hextS hextΩ (by simpa [Value.unit] using hlv)
      | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [hk] at hchk
  | cell init thunk body =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases hi : inferAtom Γ init with
    | none => simp [hi] at hchk
    | some tInit =>
      cases ht : inferAtom Γ thunk with
      | none => simp [hi, ht] at hchk
      | some tty =>
        cases tty with
        | fn ps tRet teff u ts =>
          match ps with
          | [.ref true rg tInit'] =>
            simp only [hi, ht, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk hrgn
            rcases hchk with ⟨⟨rfl, hle⟩, hbodyChk⟩
            rcases hrgn with ⟨⟨⟨henvNoRg, hretNoRg⟩, heffNoRg⟩, hbodyRgn⟩
            obtain ⟨iv, hiv, hivt⟩ := atom_eval_okR henv (inferAtom_sound hi)
            obtain ⟨tv, htv, htvt⟩ := atom_eval_okR henv (inferAtom_sound ht)
            have htInitNoRg : tInit.hasRgn rg = false := by
              cases init with
              | int _ => simp [inferAtom] at hi; subst hi; rfl
              | var j =>
                simp only [inferAtom] at hi
                have hne : thunk ≠ .var j := by
                  intro heq; subst heq
                  simp only [inferAtom] at ht
                  rw [hi, Option.some.injEq] at ht
                  exact FTy.ne_fn_ref_self tInit tRet true rg teff u ts ht
                exact envHasRgnExcept_false_getElem? henvNoRg hi hne
            obtain ⟨hextS, hextΩ, hstore'⟩ := hstore.allocCell (R_below := R) hivt hroom
            let R_in : RgnEnv := R.set rg (.cellRef store.cells.size 0 true)
            have hagInit : R_in.AgreeOn R (fun r => tInit.hasRgn r = true) :=
              RgnEnv.set_agreeOn (by rw [htInitNoRg]; simp)
            have hagRet : R_in.AgreeOn R (fun r => tRet.hasRgn r = true) :=
              RgnEnv.set_agreeOn (by rw [hretNoRg]; simp)
            have hrefVal : HasValR ctx (S.addCell store.cells.size tInit) (Ω.addCell store.cells.size R) R_in
                (.ref store.cells.size 0 []) (.ref true rg tInit) :=
              .ref (by simp [StoreTy.addCell]) rfl (fun _ h => nomatch h)
                (by simp [R_in, RgnEnv.set]) (by simp [ScopeStore.addCell]; exact hagInit)
            have hst' : StackOkR ctx (S.addCell store.cells.size tInit) (Ω.addCell store.cells.size R) R_in
                (.cell store.cells.size :: .call env body :: stack) tRet teff
                RgnEnv.empty ctx.mainRet ctx.mainEff :=
              .cell (cellTy := tInit) (by simp [StoreTy.addCell]) (by simp [ScopeStore.addCell]) hagRet
                (fun op hop opSig hopSig => RgnEnv.set_agreeOn
                  (by rw [effHasRgn_false_op heffNoRg hop hopSig]; simp))
                (fun rest hfr hl hrv => hrv.pushCell hfr hl)
                (.call ((Row.leBool_iff _ _).mp hle) (henv.mono hextS hextΩ) hbodyChk hbodyRgn
                  (hstack.mono hextS hextΩ))
            have htvtIn : HasValR ctx (S.addCell store.cells.size tInit) (Ω.addCell store.cells.size R) R_in tv
                (.fn [.ref true rg tInit] tRet teff u ts) := htvt.fn_changeR hextS hextΩ
            have hcontsEq : (store.alloc iv).conts = store.conts := by cases store; rfl
            have hlabelsEq : (store.alloc iv).labels = store.labels := by cases store; rfl
            have hcellsEq : (store.alloc iv).cells = store.cells.push (some iv) := by cases store; rfl
            have hcu' : CellsUnique (.cell store.cells.size :: .call env body :: stack)
                (store.alloc iv).conts (store.alloc iv).cells.size (store.alloc iv).mem.next := by
              rw [hcontsEq, hcellsEq, Array.size_push]
              exact (hcu.pushNonCell rfl).pushFreshCell hstore.base.cellsBound
            have hmatch' : CellsMatchStore (.cell store.cells.size :: .call env body :: stack)
                (store.alloc iv).conts (store.alloc iv).cells (store.alloc iv).mem.blocks (S.addCell store.cells.size tInit).laid := by
              rw [hcontsEq, hcellsEq]
              exact (hmatch.pushNonCell rfl).allocCell hstore.base.cellsBound (hcu.pushNonCell rfl)
            have happ := apply_fnVal_rgn_ok hp htvtIn (.cons hrefVal .nil) hst' hstore'
              (by rw [hcontsEq, hlabelsEq]; exact (hids.pushNonId rfl).pushNonId rfl) hcu' hmatch'
            rcases htvt.fn_singleton_cases with ⟨fn, fnCaps, rfl⟩ | ⟨cid, rfl⟩
            · right; simp only [Core.step, apply, evalScope, hiv, htv]
              exact stepRgnOk_of_match hextS hextΩ (by simpa using happ)
            · dsimp only at happ
              rcases happ with hnone | ⟨v, seg, conts', hvEq, htake, hdel⟩
              · rw [hcontsEq] at hnone
                exact False.elim (contUnique_no_contUsed hcuCont rfl htv hnone)
              · simp only [List.cons.injEq, and_true] at hvEq; subst hvEq
                right; simp only [Core.step, apply, evalScope, hiv, htv, htake]
                exact stepRgnOk_of_match hextS hextΩ hdel
          | [] | _ :: _ :: _ | [.ref false _ _] | [.refL _ _ _ _] | [.int] | [.unit] | [.data _] | [.fn _ _ _ _ _] | [.label _ _] | [.never] =>
            simp [hi, ht] at hchk
        | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [hi, ht] at hchk
  | cellTail init thunk =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases hi : inferAtom Γ init with
    | none => simp [hi] at hchk
    | some tInit =>
      cases ht : inferAtom Γ thunk with
      | none => simp [hi, ht] at hchk
      | some tty =>
        cases tty with
        | fn ps tRet teff u ts =>
          match ps with
          | [.ref true rg tInit'] =>
            simp only [hi, ht, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk hrgn
            rcases hchk with ⟨⟨rfl, rfl⟩, hle⟩
            rcases hrgn with ⟨⟨henvNoRg, hretNoRg⟩, heffNoRg⟩
            obtain ⟨iv, hiv, hivt⟩ := atom_eval_okR henv (inferAtom_sound hi)
            obtain ⟨tv, htv, htvt⟩ := atom_eval_okR henv (inferAtom_sound ht)
            have htInitNoRg : tInit.hasRgn rg = false := by
              cases init with
              | int _ => simp [inferAtom] at hi; subst hi; rfl
              | var j =>
                simp only [inferAtom] at hi
                have hne : thunk ≠ .var j := by
                  intro heq; subst heq
                  simp only [inferAtom] at ht
                  rw [hi, Option.some.injEq] at ht
                  exact FTy.ne_fn_ref_self tInit tRet true rg teff u ts ht
                exact envHasRgnExcept_false_getElem? henvNoRg hi hne
            obtain ⟨hextS, hextΩ, hstore'⟩ := hstore.allocCell (R_below := R) hivt hroom
            let R_in : RgnEnv := R.set rg (.cellRef store.cells.size 0 true)
            have hagInit : R_in.AgreeOn R (fun r => tInit.hasRgn r = true) :=
              RgnEnv.set_agreeOn (by rw [htInitNoRg]; simp)
            have hagRet : R_in.AgreeOn R (fun r => tRet.hasRgn r = true) :=
              RgnEnv.set_agreeOn (by rw [hretNoRg]; simp)
            have hrefVal : HasValR ctx (S.addCell store.cells.size tInit) (Ω.addCell store.cells.size R) R_in
                (.ref store.cells.size 0 []) (.ref true rg tInit) :=
              .ref (by simp [StoreTy.addCell]) rfl (fun _ h => nomatch h)
                (by simp [R_in, RgnEnv.set]) (by simp [ScopeStore.addCell]; exact hagInit)
            have hst' : StackOkR ctx (S.addCell store.cells.size tInit) (Ω.addCell store.cells.size R) R_in
                (.cell store.cells.size :: stack) tRet teff RgnEnv.empty ctx.mainRet ctx.mainEff :=
              .cell (cellTy := tInit) (by simp [StoreTy.addCell]) (by simp [ScopeStore.addCell]) hagRet
                (fun op hop opSig hopSig => RgnEnv.set_agreeOn
                  (by rw [effHasRgn_false_op heffNoRg hop hopSig]; simp))
                (fun rest hfr hl hrv => hrv.pushCell hfr hl)
                ((hstack.mono hextS hextΩ).weakenEff ((Row.leBool_iff _ _).mp hle))
            have htvtIn : HasValR ctx (S.addCell store.cells.size tInit) (Ω.addCell store.cells.size R) R_in tv
                (.fn [.ref true rg tInit] tRet teff u ts) := htvt.fn_changeR hextS hextΩ
            have hcontsEq : (store.alloc iv).conts = store.conts := by cases store; rfl
            have hlabelsEq : (store.alloc iv).labels = store.labels := by cases store; rfl
            have hcellsEq : (store.alloc iv).cells = store.cells.push (some iv) := by cases store; rfl
            have hcu' : CellsUnique (.cell store.cells.size :: stack)
                (store.alloc iv).conts (store.alloc iv).cells.size (store.alloc iv).mem.next := by
              rw [hcontsEq, hcellsEq, Array.size_push]; exact hcu.pushFreshCell hstore.base.cellsBound
            have hmatch' : CellsMatchStore (.cell store.cells.size :: stack)
                (store.alloc iv).conts (store.alloc iv).cells (store.alloc iv).mem.blocks (S.addCell store.cells.size tInit).laid := by
              rw [hcontsEq, hcellsEq]; exact hmatch.allocCell hstore.base.cellsBound hcu
            have happ := apply_fnVal_rgn_ok hp htvtIn (.cons hrefVal .nil) hst' hstore'
              (by rw [hcontsEq, hlabelsEq]; exact hids.pushNonId rfl) hcu' hmatch'
            rcases htvt.fn_singleton_cases with ⟨fn, fnCaps, rfl⟩ | ⟨cid, rfl⟩
            · right; simp only [Core.step, apply, evalScope, hiv, htv]
              exact stepRgnOk_of_match hextS hextΩ (by simpa using happ)
            · dsimp only at happ
              rcases happ with hnone | ⟨v, seg, conts', hvEq, htake, hdel⟩
              · rw [hcontsEq] at hnone
                exact False.elim (contUnique_no_contUsed hcuCont rfl htv hnone)
              · simp only [List.cons.injEq, and_true] at hvEq; subst hvEq
                right; simp only [Core.step, apply, evalScope, hiv, htv, htake]
                exact stepRgnOk_of_match hextS hextΩ hdel
          | [] | _ :: _ :: _ | [.ref false _ _] | [.refL _ _ _ _] | [.int] | [.unit] | [.data _] | [.fn _ _ _ _ _] | [.label _ _] | [.never] =>
            simp [hi, ht] at hchk
        | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [hi, ht] at hchk
  | lend uniq r thunk pre post body =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases hr : inferAtom Γ r with
    | none => simp [hr] at hchk
    | some rty =>
      cases rty with
      | ref origUniq rg inner =>
        cases hpre : inferAtoms Γ pre with
        | none => simp [hr, hpre] at hchk
        | some preTys =>
          cases hpost : inferAtoms Γ post with
          | none => simp [hr, hpre, hpost] at hchk
          | some postTys =>
            cases ht : inferAtom Γ thunk with
            | none => simp [hr, hpre, hpost, ht] at hchk
            | some tty =>
              cases tty with
              | fn ps tRet teff u ts =>
                simp only [hr, hpre, hpost, ht, Bool.and_eq_true] at hchk hrgn
                rcases hchk with ⟨⟨⟨hu, hps⟩, hle⟩, hbodyChk⟩
                cases hdrop : ps.drop preTys.length with
                | nil => simp [hdrop] at hps
                | cons mid rest =>
                  cases mid with
                  | ref u' rg' inner' =>
                    simp only [hdrop, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hps hrgn
                    rcases hps with ⟨⟨⟨htake, rfl⟩, rfl⟩, rfl⟩
                    rcases hrgn with ⟨⟨⟨⟨⟨⟨henvNoRg', hpreNoRg'⟩, hpostNoRg'⟩, hretNoRg'⟩, heffNoRg'⟩, hnoMut⟩, hbodyRgn⟩
                    have hpsEq : ps = preTys ++ .ref u' rg' inner' :: rest := by
                      rw [← List.take_append_drop preTys.length ps, htake, hdrop]
                    have huImp : u' = true → origUniq = true := by
                      intro hu'; simp [hu'] at hu; exact hu
                    obtain ⟨rv, hrv, hrvt⟩ := atom_eval_okR henv (inferAtom_sound hr)
                    obtain ⟨pvs, hpvs, hpvst⟩ := atoms_eval_okR henv (inferAtoms_sound hpre)
                    obtain ⟨qvs, hqvs, hqvst⟩ := atoms_eval_okR henv (inferAtoms_sound hpost)
                    obtain ⟨tv, htv, htvt⟩ := atom_eval_okR henv (inferAtom_sound ht)
                    cases hrvt with
                    | @ref _ a b path _ _ cellTy _ hcell hpart hnone hR hagInner =>
                      have hinnerNoRg' : inner'.hasRgn rg' = false := by
                        cases r with
                        | int _ => simp [inferAtom] at hr
                        | var j =>
                          simp only [inferAtom] at hr
                          have hne : thunk ≠ .var j := by
                            intro heq; subst heq; simp only [inferAtom] at ht
                            rw [hr] at ht; cases ht
                          have h1 := envHasRgnExcept_false_getElem? henvNoRg' hr hne
                          simp only [FTy.hasRgn, Bool.or_eq_false_iff] at h1
                          exact h1.2
                      have hinnerNoRg : inner'.hasRgn rg = false := by
                        cases hbi : inner'.hasRgn rg with
                        | false => rfl
                        | true =>
                          have hΩeq : Ω.cellEnv a rg = some (.cellRef a b origUniq) :=
                            (hagInner rg hbi).symm.trans hR
                          have haIn : a ∈ stackLiveCells stack := hrvStack.cellsLive rg a b origUniq hR
                          have hnotL : ∀ l t, S.laid a = some (l, t) → False := fun l t hl => by
                            have hge := (hstore.base.laidMeta a l t hl).2.1
                            have halt : a < store.cells.size :=
                              match Nat.lt_or_ge a store.cells.size with
                              | .inl hlt => hlt
                              | .inr hge' => by have := hstore.base.cellsFresh a hge'; rw [this] at hcell; cases hcell
                            have := hstore.base.cellsBound; omega
                          have ⟨_, hne⟩ := (hstack.cellEnv_live hndStack a haIn hnotL).2 rg a b origUniq hΩeq
                          exact absurd rfl hne
                      have hmutPre : origUniq = true → FTy.listHasRgn rg preTys = false := fun h => by
                        rcases hnoMut with hF | ⟨⟨⟨h1, _⟩, _⟩, _⟩
                        · rw [h] at hF; cases hF
                        · exact h1
                      have hmutPost : origUniq = true → FTy.listHasRgn rg rest = false := fun h => by
                        rcases hnoMut with hF | ⟨⟨⟨_, h1⟩, _⟩, _⟩
                        · rw [h] at hF; cases hF
                        · exact h1
                      have hmutRet : origUniq = true → tRet.hasRgn rg = false := fun h => by
                        rcases hnoMut with hF | ⟨⟨_, h1⟩, _⟩
                        · rw [h] at hF; cases hF
                        · exact h1
                      have hmutEff : origUniq = true → effHasRgn ctx rg teff = false := fun h => by
                        rcases hnoMut with hF | ⟨_, h1⟩
                        · rw [h] at hF; cases hF
                        · exact h1
                      let R_in : RgnEnv := R.lend origUniq u' rg rg' a (store.labels + 1)
                      let newRef : Value := .ref a (store.labels + 1) path
                      have htv' : thunk.eval (env ++ [newRef]) = some tv := atom_eval_append (w := newRef) htv
                      have hpvs' : evalAtoms (env ++ [newRef]) pre = some pvs := evalAtoms_append hpvs
                      have hqvs' : evalAtoms (env ++ [newRef]) post = some qvs := evalAtoms_append hqvs
                      have hnewAt : (Atom.var env.length).eval (env ++ [newRef]) = some newRef := by
                        simp [Atom.eval]
                      have hallArgs : evalAtoms (env ++ [newRef]) (pre ++ .var env.length :: post) =
                          some (pvs ++ newRef :: qvs) :=
                        evalAtoms_concat hpvs' (by simp [evalAtoms, hnewAt, hqvs'])
                      have hagPre : R_in.AgreeOn R (fun r => FTy.listHasRgn r preTys = true) :=
                        RgnEnv.lend_agreeOn (by rw [hpreNoRg']; simp) (fun ho => by rw [hmutPre ho]; simp)
                      have hagPost : R_in.AgreeOn R (fun r => FTy.listHasRgn r rest = true) :=
                        RgnEnv.lend_agreeOn (by rw [hpostNoRg']; simp) (fun ho => by rw [hmutPost ho]; simp)
                      have hagRet : R_in.AgreeOn R (fun r => tRet.hasRgn r = true) :=
                        RgnEnv.lend_agreeOn (by rw [hretNoRg']; simp) (fun ho => by rw [hmutRet ho]; simp)
                      have hagIn : R_in.AgreeOn R (fun r => inner'.hasRgn r = true) :=
                        RgnEnv.lend_agreeOn (by rw [hinnerNoRg']; simp) (fun _ => by rw [hinnerNoRg]; simp)
                      have hnewVal : HasValR ctx S Ω R_in newRef (.ref u' rg' inner') :=
                        .ref hcell hpart hnone (by simp [R_in, RgnEnv.lend]) (hagIn.trans hagInner)
                      have hargsTy : HasValsR ctx S Ω R_in (pvs ++ newRef :: qvs) ps := by
                        rw [hpsEq]
                        exact (hpvst.congr hp.prog.ctxOk hp.rgnCtx hagPre.symm).append
                          (.cons hnewVal (hqvst.congr hp.prog.ctxOk hp.rgnCtx hagPost.symm))
                      have hst' : StackOkR ctx S Ω R_in (.lend u' a (store.labels + 1) :: .call env body :: stack)
                          tRet teff RgnEnv.empty ctx.mainRet ctx.mainEff :=
                        .lend hcell ⟨rg, b, origUniq, hR⟩ hagRet
                          (fun op hop opSig hopSig => RgnEnv.lend_agreeOn
                            (by rw [effHasRgn_false_op heffNoRg' hop hopSig]; simp)
                            (fun ho => by rw [effHasRgn_false_op (hmutEff ho) hop hopSig]; simp))
                          (fun rest' hrv' => hrv'.pushLend hR huImp)
                          (.call ((Row.leBool_iff _ _).mp hle) henv hbodyChk hbodyRgn hstack)
                      have htvtIn : HasValR ctx S Ω R_in tv (.fn ps tRet teff u ts) :=
                        htvt.fn_changeR (StoreTy.Extends.refl S) (ScopeStore.Extends.refl S Ω)
                      have happ := apply_fnVal_rgn_ok hp htvtIn hargsTy hst' hstore.bumpLabel
                        (((hids.pushNonId rfl).pushNonId rfl).bumpBound)
                        ((hcu.pushNonCell rfl).pushNonCell rfl)
                        ((hmatch.pushNonCell rfl).pushNonCell rfl)
                      have htvCases : (∃ fn fnCaps, tv = .clo fn fnCaps) ∨
                          (∃ cid, tv = .cont cid ∧ pvs = [] ∧ qvs = []) := by
                        have hgen : ∀ {ty : FTy}, HasValR ctx S Ω R tv ty →
                            ty = .fn (preTys ++ .ref u' rg' inner' :: rest) tRet teff u ts →
                            (∃ fn fnCaps, tv = .clo fn fnCaps) ∨ (∃ cid, tv = .cont cid ∧ pvs = [] ∧ qvs = []) := by
                          intro ty hv heq
                          cases hv with
                          | clo _ _ => exact Or.inl ⟨_, _, rfl⟩
                          | cont _ =>
                            simp only [FTy.fn.injEq] at heq
                            rcases heq with ⟨hpEq, _, _, _, _⟩
                            cases preTys with
                            | cons _ _ => simp at hpEq
                            | nil =>
                              cases rest with
                              | cons _ _ => simp at hpEq
                              | nil =>
                                cases hpvst; cases hqvst
                                exact Or.inr ⟨_, rfl, rfl, rfl⟩
                          | int _ | unit | data _ _ | label _ _ _ | ref _ _ _ _ _ | refL _ _ _ _ => cases heq
                        exact hgen htvt (by rw [← hpsEq])
                      rcases htvCases with ⟨fn, fnCaps, rfl⟩ | ⟨cid, rfl, rfl, rfl⟩
                      · dsimp only [newRef] at htv' hallArgs
                        right; simp only [Core.step, apply, evalLend, evalCall, hrv, htv', hallArgs]
                        exact stepRgnOk_of_match (StoreTy.Extends.refl S) (ScopeStore.Extends.refl S Ω)
                          (by simpa using happ)
                      · dsimp only at happ
                        rcases happ with hnone | ⟨v, seg, conts', hvEq, htake', hdel⟩
                        · exact False.elim (contUnique_no_contUsed hcuCont rfl htv hnone)
                        · simp only [List.nil_append, List.cons.injEq, and_true] at hvEq; subst hvEq
                          dsimp only [newRef] at htv' hallArgs
                          right; simp only [Core.step, apply, evalLend, evalCall, hrv, htv', hallArgs,
                            List.nil_append, htake']
                          exact stepRgnOk_of_match (StoreTy.Extends.refl S) (ScopeStore.Extends.refl S Ω) hdel
                  | int | unit | data _ | fn _ _ _ _ _ | refL _ _ _ _ | label _ _ | never => simp [hdrop] at hps
              | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [hr, hpre, hpost, ht] at hchk
      | int | unit | data _ | fn _ _ _ _ _ | refL _ _ _ _ | label _ _ | never => simp [hr] at hchk
  | mem op args body =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases hm : inferSafeMem ctx Γ op args with
    | none => simp [hm] at hchk
    | some t =>
      simp only [hm] at hchk hrgn
      obtain ⟨vs, r, store', hvs, hmOp, hrt, hstore', hcontsEq, hlabelsEq, hcellsSz, hnextEq, hmatch'⟩ :=
        safeMemOp_okR hp.prog.ctxOk hp.rgnCtx henv hrvStack hstore hmatch (inferSafeMem_sound hm)
      right; simp only [Core.step, hvs, hmOp]
      exact ⟨S, Ω, StoreTy.Extends.refl S, ScopeStore.Extends.refl S Ω,
        ⟨⟨Γ ++ [t], tmTy, tmEff, R, henv.append (.cons hrt .nil), hchk, hrgn, hstack⟩,
         hstore', by rw [hcontsEq, hlabelsEq]; exact hids,
         by rw [hcontsEq, hcellsSz, hnextEq]; exact hcu, hmatch'⟩⟩
  | case args clauses body =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases ha : inferAtoms Γ args with
    | none => simp [ha] at hchk
    | some argTys =>
      simp only [ha] at hchk hrgn
      split at hchk
      · cases hchk
      · next hcov =>
        simp only [Bool.not_eq_true', Bool.and_eq_true] at hchk hrgn hcov
        have hcov' : coversBool ctx argTys clauses = true := by
          cases hc : coversBool ctx argTys clauses <;> simp_all
        obtain ⟨vs, hvs, hvst⟩ := atoms_eval_okR henv (inferAtoms_sound ha)
        obtain ⟨cb, ws, hsel⟩ := covers_selectClause hp.prog.ctxOk hcov' hvst.toHasVals
          (checkCaseClauses_sound hchk.1).hasPats
        obtain ⟨bs, hwsR, hcbChk, hcbRgn⟩ := selectClause_case_rgn hp.prog.ctxOk hvst hchk.1 hrgn.1 hsel
        have hbodyRgn : checkRegionsTm ctx (Γ ++ [match clauses with
            | c :: _ =>
              match checkPats ctx c.pats argTys with
              | some bs => (guessTmRet ctx (Γ ++ bs) c.body).getD .unit
              | none => .unit
            | [] => .never]) body = true := by
          cases clauses with
          | nil => exact hrgn.2
          | cons c cs => cases c; exact hrgn.2
        right; simp only [Core.step, hvs, hsel]
        exact ⟨S, Ω, StoreTy.Extends.refl S, ScopeStore.Extends.refl S Ω,
          ⟨⟨Γ ++ bs, _, tmEff, R, henv.append hwsR, hcbChk, hcbRgn,
            .call (Row.le_refl _) henv hchk.2 hbodyRgn hstack⟩,
           hstore, hids.pushNonId rfl, hcu.pushNonCell rfl, hmatch.pushNonCell rfl⟩⟩
  | caseTail args clauses =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases ha : inferAtoms Γ args with
    | none => simp [ha] at hchk
    | some argTys =>
      simp only [ha, Bool.and_eq_true] at hchk hrgn
      obtain ⟨vs, hvs, hvst⟩ := atoms_eval_okR henv (inferAtoms_sound ha)
      obtain ⟨cb, ws, hsel⟩ := covers_selectClause hp.prog.ctxOk hchk.1 hvst.toHasVals
        (checkCaseClauses_sound hchk.2).hasPats
      obtain ⟨bs, hwsR, hcbChk, hcbRgn⟩ := selectClause_case_rgn hp.prog.ctxOk hvst hchk.2 hrgn hsel
      right; simp only [Core.step, hvs, hsel]
      exact ⟨S, Ω, StoreTy.Extends.refl S, ScopeStore.Extends.refl S Ω,
        ⟨⟨Γ ++ bs, tmTy, tmEff, R, henv.append hwsR, hcbChk, hcbRgn, hstack⟩,
         hstore, hids, hcu, hmatch⟩⟩
  | «repeat» retFn ops caps body =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrgn
    cases h1 : inferAtoms Γ caps with
    | none => simp [h1] at hchk
    | some capTys =>
      cases h2 : ctx.fn? retFn with
      | none => simp [h1, h2] at hchk
      | some retSig =>
        simp only [h1, h2] at hchk
        cases hp0 : retSig.params with
        | nil => simp [hp0] at hchk
        | cons bodyRet rest =>
          cases rest with
          | cons _ _ => simp [hp0] at hchk
          | nil =>
            simp only [hp0, Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨⟨⟨hrc, hro⟩, hre⟩, hops⟩, hbodyChk⟩
            obtain ⟨cvs, hcvs, hcvst⟩ := atoms_eval_okR henv (inferAtoms_sound h1)
            have hcvsEmpty : HasValsR ctx S Ω RgnEnv.empty cvs capTys :=
              hcvst.to_empty_of_noRgn hp.prog.ctxOk hp.rgnCtx (hrc ▸ hp.rgnCtx.capsNoRgn retFn retSig h2)
            have hHok : HandlerOkR ctx S Ω ⟨retFn, ops, cvs⟩ bodyRet tmTy tmEff :=
              .mk hcvsEmpty h2 hrc hp0 hro ((Row.leBool_iff _ _).mp hre) (checkHandlerOps_sound hops)
            have hrow : Row.le (Row.remove (tmEff ++ ops.map (·.1)) (ops.map (·.1))) tmEff := by
              intro op hop
              rw [Row.mem_remove, List.mem_append] at hop
              rcases hop with ⟨ha | hb, hnot⟩
              · exact ha
              · exact absurd hb hnot
            rcases hrgn with ⟨hresCond, hbodyRgn⟩
            rcases hresCond with hnoRes | hΓNoRgn
            · have hnoResOp : ∀ op arm, (op, arm) ∈ ops → ∀ opSig resTy resUse,
                  ctx.op? op = some opSig → opSig.resume = some (resTy, resUse) → R = RgnEnv.empty := by
                intro op arm hmem opSig resTy resUse hopSig hres
                rw [List.any_eq_false] at hnoRes
                have h1 := hnoRes (op, arm) hmem
                simp [hopSig, hres] at h1
              right; simp only [Core.step, hcvs]
              exact ⟨S, Ω, StoreTy.Extends.refl S, ScopeStore.Extends.refl S Ω,
                ⟨⟨Γ, bodyRet, tmEff ++ ops.map (·.1), R, henv, hbodyChk, hbodyRgn,
                  .loop hHok hrow hrow (Or.inl rfl) hnoResOp henv hbodyChk hbodyRgn hstack⟩,
                 hstore.bumpLabel, hids.pushFresh rfl, hcu.pushNonCell rfl, hmatch.pushNonCell rfl⟩⟩
            · have henvEmpty : HasValsR ctx S Ω RgnEnv.empty env Γ :=
                henv.to_empty_of_noRgn hp.prog.ctxOk hp.rgnCtx hΓNoRgn
              right; simp only [Core.step, hcvs]
              exact ⟨S, Ω, StoreTy.Extends.refl S, ScopeStore.Extends.refl S Ω,
                ⟨⟨Γ, bodyRet, tmEff ++ ops.map (·.1), RgnEnv.empty, henvEmpty, hbodyChk, hbodyRgn,
                  .loop hHok hrow hrow (Or.inr rfl) (fun _ _ _ _ _ _ _ _ => rfl)
                    henvEmpty hbodyChk hbodyRgn hstack⟩,
                 hstore.bumpLabel, hids.pushFresh rfl, hcu.pushNonCell rfl, hmatch.pushNonCell rfl⟩⟩
  | cellL l init thunk body =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases hi : inferAtom Γ init with
    | none => simp [hi] at hchk
    | some tInit =>
      cases ht : inferAtom Γ thunk with
      | none => simp [hi, ht] at hchk
      | some tty =>
        cases tty with
        | fn ps tRet teff u ts =>
          match ps with
          | [.refL true rg lay tInit'] =>
            simp only [hi, ht, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk hrgn
            rcases hchk with ⟨⟨⟨⟨hcl, hlayEq⟩, rfl⟩, hle⟩, hbodyChk⟩
            have hlay := (LayEq.eqb_iff _ _).mp hlayEq; subst hlay
            rcases hrgn with ⟨⟨⟨_, hretNoRg⟩, heffNoRg⟩, hbodyRgn⟩
            obtain ⟨iv, hiv, hivt⟩ := atom_eval_okR henv (inferAtom_sound hi)
            obtain ⟨tv, htv, htvt⟩ := atom_eval_okR henv (inferAtom_sound ht)
            obtain ⟨a, store', halloc, hgeBase, _, hleNext, hnext', hblkSelf, hblkNe,
              hcontsEq, hlabelsEq, hcellsEq, hextS, hstore'⟩ :=
              hstore.allocLaid hp.prog.ctxOk hcl hivt
            have hextΩ := ScopeStore.Extends.refl S Ω
            let R_in : RgnEnv := R.set rg (.cellRef a 0 true)
            have hagRet : R_in.AgreeOn R (fun r => tRet.hasRgn r = true) :=
              RgnEnv.set_agreeOn (by rw [hretNoRg]; simp)
            have hrefVal : HasValR ctx (S.addLaid a l tInit) Ω R_in (.ref a 0 []) (.refL true rg l.lay tInit) := by
              simpa [Nat.add_zero] using
                (HasValR.refL (base := a) (off := 0) (fpath := []) (l := l) (cellTy := tInit)
                  (lay := l.lay) (t := tInit) (by simp [StoreTy.addLaid]) hcl (by simp [followLay])
                  (by simp [R_in, RgnEnv.set]))
            have hst' : StackOkR ctx (S.addLaid a l tInit) Ω R_in
                (.cell a :: .call env body :: stack) tRet teff
                RgnEnv.empty ctx.mainRet ctx.mainEff :=
              .cellL (l := l) (cellTy := tInit) (by simp [StoreTy.addLaid]) hagRet
                (fun op hop opSig hopSig => RgnEnv.set_agreeOn
                  (by rw [effHasRgn_false_op heffNoRg hop hopSig]; simp))
                (fun rest hfr hl hrv => hrv.pushCell hfr hl)
                (.call ((Row.leBool_iff _ _).mp hle) (henv.mono hextS hextΩ) hbodyChk hbodyRgn
                  (hstack.mono hextS hextΩ))
            have htvtIn : HasValR ctx (S.addLaid a l tInit) Ω R_in tv
                (.fn [.refL true rg l.lay tInit] tRet teff u ts) := htvt.fn_changeR hextS hextΩ
            have hcu' : CellsUnique (.cell a :: .call env body :: stack)
                store'.conts store'.cells.size store'.mem.next := by
              rw [hcontsEq, hcellsEq, hnext']
              exact (hcu.pushNonCell rfl).pushFreshLaid hgeBase hleNext (by omega)
            have hmatch' : CellsMatchStore (.cell a :: .call env body :: stack)
                store'.conts store'.cells store'.mem.blocks (S.addLaid a l tInit).laid := by
              rw [hcontsEq, hcellsEq]
              exact (hmatch.pushNonCell rfl).allocLaid hgeBase hblkSelf hblkNe
            have happ := apply_fnVal_rgn_ok hp htvtIn (.cons hrefVal .nil) hst' hstore'
              (by rw [hcontsEq, hlabelsEq]; exact (hids.pushNonId rfl).pushNonId rfl) hcu' hmatch'
            rcases htvt.fn_singleton_cases with ⟨fn, fnCaps, rfl⟩ | ⟨cid, rfl⟩
            · right; simp only [Core.step, apply, evalScope, hiv, htv, halloc]
              exact stepRgnOk_of_match hextS hextΩ (by simpa using happ)
            · dsimp only at happ
              rcases happ with hnone | ⟨v, seg, conts', hvEq, htake, hdel⟩
              · rw [hcontsEq] at hnone
                exact False.elim (contUnique_no_contUsed hcuCont rfl htv hnone)
              · simp only [List.cons.injEq, and_true] at hvEq; subst hvEq
                right; simp only [Core.step, apply, evalScope, hiv, htv, halloc, htake]
                exact stepRgnOk_of_match hextS hextΩ hdel
          | [] | _ :: _ :: _ | [.refL false _ _ _] | [.ref _ _ _] | [.int] | [.unit] | [.data _] | [.fn _ _ _ _ _] | [.label _ _] | [.never] =>
            simp [hi, ht] at hchk
        | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [hi, ht] at hchk
  | cellTailL l init thunk =>
    simp only [checkTm] at hchk
    simp only [checkRegionsTm] at hrgn
    cases hi : inferAtom Γ init with
    | none => simp [hi] at hchk
    | some tInit =>
      cases ht : inferAtom Γ thunk with
      | none => simp [hi, ht] at hchk
      | some tty =>
        cases tty with
        | fn ps tRet teff u ts =>
          match ps with
          | [.refL true rg lay tInit'] =>
            simp only [hi, ht, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk hrgn
            rcases hchk with ⟨⟨⟨⟨hcl, hlayEq⟩, rfl⟩, rfl⟩, hle⟩
            have hlay := (LayEq.eqb_iff _ _).mp hlayEq; subst hlay
            rcases hrgn with ⟨⟨_, hretNoRg⟩, heffNoRg⟩
            obtain ⟨iv, hiv, hivt⟩ := atom_eval_okR henv (inferAtom_sound hi)
            obtain ⟨tv, htv, htvt⟩ := atom_eval_okR henv (inferAtom_sound ht)
            obtain ⟨a, store', halloc, hgeBase, _, hleNext, hnext', hblkSelf, hblkNe,
              hcontsEq, hlabelsEq, hcellsEq, hextS, hstore'⟩ :=
              hstore.allocLaid hp.prog.ctxOk hcl hivt
            have hextΩ := ScopeStore.Extends.refl S Ω
            let R_in : RgnEnv := R.set rg (.cellRef a 0 true)
            have hagRet : R_in.AgreeOn R (fun r => tRet.hasRgn r = true) :=
              RgnEnv.set_agreeOn (by rw [hretNoRg]; simp)
            have hrefVal : HasValR ctx (S.addLaid a l tInit) Ω R_in (.ref a 0 []) (.refL true rg l.lay tInit) := by
              simpa [Nat.add_zero] using
                (HasValR.refL (base := a) (off := 0) (fpath := []) (l := l) (cellTy := tInit)
                  (lay := l.lay) (t := tInit) (by simp [StoreTy.addLaid]) hcl (by simp [followLay])
                  (by simp [R_in, RgnEnv.set]))
            have hst' : StackOkR ctx (S.addLaid a l tInit) Ω R_in
                (.cell a :: stack) tRet teff RgnEnv.empty ctx.mainRet ctx.mainEff :=
              .cellL (l := l) (cellTy := tInit) (by simp [StoreTy.addLaid]) hagRet
                (fun op hop opSig hopSig => RgnEnv.set_agreeOn
                  (by rw [effHasRgn_false_op heffNoRg hop hopSig]; simp))
                (fun rest hfr hl hrv => hrv.pushCell hfr hl)
                ((hstack.mono hextS hextΩ).weakenEff ((Row.leBool_iff _ _).mp hle))
            have htvtIn : HasValR ctx (S.addLaid a l tInit) Ω R_in tv
                (.fn [.refL true rg l.lay tInit] tRet teff u ts) := htvt.fn_changeR hextS hextΩ
            have hcu' : CellsUnique (.cell a :: stack)
                store'.conts store'.cells.size store'.mem.next := by
              rw [hcontsEq, hcellsEq, hnext']
              exact hcu.pushFreshLaid hgeBase hleNext (by omega)
            have hmatch' : CellsMatchStore (.cell a :: stack)
                store'.conts store'.cells store'.mem.blocks (S.addLaid a l tInit).laid := by
              rw [hcontsEq, hcellsEq]
              exact hmatch.allocLaid hgeBase hblkSelf hblkNe
            have happ := apply_fnVal_rgn_ok hp htvtIn (.cons hrefVal .nil) hst' hstore'
              (by rw [hcontsEq, hlabelsEq]; exact hids.pushNonId rfl) hcu' hmatch'
            rcases htvt.fn_singleton_cases with ⟨fn, fnCaps, rfl⟩ | ⟨cid, rfl⟩
            · right; simp only [Core.step, apply, evalScope, hiv, htv, halloc]
              exact stepRgnOk_of_match hextS hextΩ (by simpa using happ)
            · dsimp only at happ
              rcases happ with hnone | ⟨v, seg, conts', hvEq, htake, hdel⟩
              · rw [hcontsEq] at hnone
                exact False.elim (contUnique_no_contUsed hcuCont rfl htv hnone)
              · simp only [List.cons.injEq, and_true] at hvEq; subst hvEq
                right; simp only [Core.step, apply, evalScope, hiv, htv, halloc, htake]
                exact stepRgnOk_of_match hextS hextΩ hdel
          | [] | _ :: _ :: _ | [.refL false _ _ _] | [.ref _ _ _] | [.int] | [.unit] | [.data _] | [.fn _ _ _ _ _] | [.label _ _] | [.never] =>
            simp [hi, ht] at hchk
        | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [hi, ht] at hchk
  | host _ _ _ => simp [checkRegionsTm] at hrgn

/-! ## Complete Layer 1 + 2 Runtime Safety Invariant (`FullSeqStateOk`) & Multi-Step Safety Theorems -/

/-- Complete Layer 1 + 2A + 2B runtime safety invariant on a Core machine state,
    genuinely preserved across EVERY non-faulting step of `Core.step`:
    - `rgnOk`: region-branded typing (`StateRgnOk`), implying `StateOk`, `LabelsLiveFull` (F4),
      `CellsLiveFull` (F5), and `BorrowRespected` (F6).
    - `useOk`: quantitative ownership (`StateUseOk`), implying `ContUnique` (F3, F8). -/
structure FullSeqStateOk (ctx : Ctx) (fuel : Nat) (S : StoreTy) (s : Core.State) : Prop where
  rgnOk : ∃ Ω, StateRgnOk ctx S Ω s
  useOk : ∃ S_u, StateUseOk ctx fuel S_u s

theorem FullSeqStateOk.typed {ctx : Ctx} {fuel : Nat} {S : StoreTy} {s : Core.State}
    (h : FullSeqStateOk ctx fuel S s) : StateOk ctx S s := by
  obtain ⟨_, hrgn⟩ := h.rgnOk; exact hrgn.toStateOk

theorem FullSeqStateOk.contUnique {ctx : Ctx} {fuel : Nat} {S : StoreTy} {s : Core.State}
    (h : FullSeqStateOk ctx fuel S s) : ContUnique s := by
  obtain ⟨_, huse⟩ := h.useOk; exact huse.contUnique

theorem FullSeqStateOk.labelsLiveFull {ctx : Ctx} {fuel : Nat} {S : StoreTy} {s : Core.State}
    (h : FullSeqStateOk ctx fuel S s) : LabelsLiveFull s := by
  obtain ⟨_, hrgn⟩ := h.rgnOk; exact hrgn.labelsLiveFull

theorem FullSeqStateOk.labelsLive {ctx : Ctx} {fuel : Nat} {S : StoreTy} {s : Core.State}
    (h : FullSeqStateOk ctx fuel S s) : LabelsLive s :=
  h.labelsLiveFull.toLabelsLive

theorem FullSeqStateOk.cellsLiveFull {ctx : Ctx} {fuel : Nat} {S : StoreTy} {s : Core.State}
    (h : FullSeqStateOk ctx fuel S s) : CellsLiveFull s := by
  obtain ⟨_, hrgn⟩ := h.rgnOk; exact hrgn.cellsLiveFull

theorem FullSeqStateOk.cellsLive {ctx : Ctx} {fuel : Nat} {S : StoreTy} {s : Core.State}
    (h : FullSeqStateOk ctx fuel S s) : CellsLive s :=
  h.cellsLiveFull.toCellsLive

theorem FullSeqStateOk.borrowRespected {ctx : Ctx} {fuel : Nat} {S : StoreTy} {s : Core.State}
    (h : FullSeqStateOk ctx fuel S s) : BorrowRespected ctx S s := by
  obtain ⟨_, hrgn⟩ := h.rgnOk; exact hrgn.borrowRespected

/-- Helper: if `Fault p s` holds on a `FullSeqStateOk` state with cell room (`cells.size + 1 < memBase`),
    then ONLY `OnlyPrimFault s` is possible (`oom`, `contUsed`, `deadLabel`, and `deadCell` are ruled out). -/
theorem full_seq_fault_is_prim {ctx : Ctx} {fuel : Nat} {p : Core.Program} {S : StoreTy} {s : Core.State}
    (hctx : ctx.Ok) (hrgn : ctx.RegionsOk)
    (hs : FullSeqStateOk ctx fuel S s)
    (hroom : s.store.cells.size + 1 < memBase)
    (hfault : Fault p s) :
    OnlyPrimFault s := by
  cases hfault with
  | prim htm hargs hnone => exact ⟨_, _, _, _, htm, hargs, hnone⟩
  | oom hge => exact absurd hge (Nat.not_le.mpr hroom)
  | contUsed _ hcal heval hnone =>
    exact False.elim (contUnique_no_contUsed hs.contUnique hcal heval hnone)
  | deadLabel _ _ heval hnone =>
    exact absurd hnone (labelsLive_no_deadLabel hs.labelsLive heval)
  | deadCell htm heval hdead =>
    rename_i op args body _ _ _ _
    rcases hdead with hdeadCell | ⟨_, hmemNone⟩
    · exact absurd hdeadCell (cellsLive_no_deadCell hs.cellsLive heval)
    · obtain ⟨_, hrgnOk⟩ := hs.rgnOk
      obtain ⟨Γ, t, eff, R, henv, hchk, _, hst⟩ := hrgnOk.env_tm
      rw [htm] at hchk
      simp only [checkTm] at hchk
      cases hm : inferSafeMem ctx Γ op args with
      | none => simp [hm] at hchk
      | some mt =>
        have hrv := hst.rvalid hrgnOk.cellsUnique.stack_nodup
        obtain ⟨vs', r, store', hvs', hmOp, _⟩ :=
          safeMemOp_okR hctx hrgn henv hrv hrgnOk.storeOk hrgnOk.cellsMatch (inferSafeMem_sound hm)
        rw [heval] at hvs'; cases hvs'
        rw [hmemNone] at hmOp; cases hmOp
  | host htm =>
    obtain ⟨_, hrgnOk⟩ := hs.rgnOk
    obtain ⟨_, _, _, _, _, _, hchkRgn, _⟩ := hrgnOk.env_tm
    rw [htm] at hchkRgn
    simp [checkRegionsTm] at hchkRgn

/-- Initial state of any `checkRegionsProgram`-accepted program satisfies `FullSeqStateOk`. -/
theorem fullSeqStateOk_init {ctx : Ctx} {fuel : Nat} {p : Core.Program}
    (hchk : checkRegionsProgram ctx fuel p = true) :
    FullSeqStateOk ctx fuel StoreTy.empty (Core.init p) := by
  obtain ⟨hpu, hpr⟩ := checkRegionsProgram_ok hchk
  exact ⟨⟨ScopeStore.empty, stateRgnOk_init hpr⟩, ⟨StoreTy.empty, stateUseOk_init hpu⟩⟩

/-- **Single-Step Preservation of `FullSeqStateOk` (`step_preserves_fullSeqStateOk`):**
    For any `checkRegionsProgram`-accepted program (with `ctx.mainEff = []`), every `FullSeqStateOk`
    state with cell room either hits `OnlyPrimFault s` or takes a clean step preserving
    `FullSeqStateOk` (hence `StateOk`, `ContUnique`, `LabelsLiveFull`, `CellsLiveFull`,
    `BorrowRespected`) or halts with a well-typed `ctx.mainRet` value. -/
theorem step_preserves_fullSeqStateOk {ctx : Ctx} {fuel : Nat} {p : Core.Program} {S : StoreTy}
    {s : Core.State}
    (hchk : checkRegionsProgram ctx fuel p = true) (hmainEff : ctx.mainEff = [])
    (hs : FullSeqStateOk ctx fuel S s) (hroom : s.store.cells.size + 1 < memBase) :
    OnlyPrimFault s ∨
    match Core.step p s with
    | .next s' => ∃ S', S.Extends S' ∧ FullSeqStateOk ctx fuel S' s'
    | .halt v => ∃ S', S.Extends S' ∧ HasVal ctx S' v ctx.mainRet
    | .stuck => False := by
  by_cases hprim : OnlyPrimFault s
  · exact Or.inl hprim
  · obtain ⟨hpu, hpr⟩ := checkRegionsProgram_ok hchk
    obtain ⟨Ω, hrgn⟩ := hs.rgnOk
    obtain ⟨S_u, huse⟩ := hs.useOk
    have hnf : ¬ Fault p s := fun hf => hprim (full_seq_fault_is_prim hpr.prog.ctxOk hpr.rgnCtx hs hroom hf)
    rcases step_preserves_stateRgnOk hpr hmainEff hrgn huse.contUnique hroom with hp' | hstep
    · exact Or.inl hp'
    · right
      cases hst : Core.step p s with
      | next s' =>
        rw [hst] at hstep
        obtain ⟨S', Ω', hextS, _, hrgn'⟩ := hstep
        obtain ⟨S_u', _, huse'⟩ := contUnique_preserved hpu hmainEff huse hroom hnf hst
        exact ⟨S', hextS, ⟨⟨Ω', hrgn'⟩, ⟨S_u', huse'⟩⟩⟩
      | halt v =>
        rw [hst] at hstep
        exact hstep
      | stuck =>
        rw [hst] at hstep
        exact hstep

/-- **Single-Step Preservation for Non-Faulting Steps (`fullSeqStateOk_preserved`):**
    Every non-faulting step `Core.step p s = .next s'` preserves `FullSeqStateOk`. -/
theorem fullSeqStateOk_preserved {ctx : Ctx} {fuel : Nat} {p : Core.Program} {S : StoreTy}
    {s s' : Core.State}
    (hchk : checkRegionsProgram ctx fuel p = true) (hmainEff : ctx.mainEff = [])
    (hs : FullSeqStateOk ctx fuel S s) (hroom : s.store.cells.size + 1 < memBase)
    (hnf : ¬ OnlyPrimFault s)
    (hstep : Core.step p s = .next s') :
    ∃ S', S.Extends S' ∧ FullSeqStateOk ctx fuel S' s' := by
  rcases step_preserves_fullSeqStateOk hchk hmainEff hs hroom with hprim | hres
  · exact absurd hprim hnf
  · rw [hstep] at hres; exact hres

/-- **Multi-Step Preservation of `FullSeqStateOk` (`full_sequential_multi_step`):**
    Over ANY `n` steps of `Machine.run (Core.step p) n s` (with `s.store.cells.size + n < memBase`),
    either an early state `sBad` (at some `k < n`) hits `OnlyPrimFault sBad` while STILL satisfying
    `FullSeqStateOk`, or after `n` steps the machine is in a `FullSeqStateOk` state or has halted
    with a well-typed `ctx.mainRet` value (NEVER `.stuck`!). -/
theorem full_sequential_multi_step {ctx : Ctx} {fuel : Nat} {p : Core.Program}
    (hchk : checkRegionsProgram ctx fuel p = true) (hmainEff : ctx.mainEff = []) :
    ∀ n {S : StoreTy} {s : Core.State},
      FullSeqStateOk ctx fuel S s →
      s.store.cells.size + n < memBase →
      (∃ k < n, ∃ sBad SBad,
          Machine.run (Core.step p) k s = .next sBad ∧
          FullSeqStateOk ctx fuel SBad sBad ∧
          OnlyPrimFault sBad) ∨
      match Machine.run (Core.step p) n s with
      | .next s' => ∃ S', FullSeqStateOk ctx fuel S' s'
      | .halt v => ∃ S', HasVal ctx S' v ctx.mainRet
      | .stuck => False
  | 0, S, s, hs, _ => Or.inr ⟨S, hs⟩
  | n + 1, S, s, hs, hroom => by
    have hroom1 : s.store.cells.size + 1 < memBase := by omega
    rcases step_preserves_fullSeqStateOk hchk hmainEff hs hroom1 with hprim | hstep
    · exact Or.inl ⟨0, Nat.zero_lt_succ n, s, S, rfl, hs, hprim⟩
    · cases hst : Core.step p s with
      | next s1 =>
        rw [hst] at hstep
        obtain ⟨S1, _, hs1⟩ := hstep
        have hcells : s1.store.cells.size ≤ s.store.cells.size + 1 := step_cells_le hst
        have hroom' : s1.store.cells.size + n < memBase := by omega
        rcases full_sequential_multi_step hchk hmainEff n hs1 hroom' with
          ⟨k, hk, sBad, SBad, hrun, hokBad, hprimBad⟩ | hrest
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, sBad, SBad,
            by simp [Machine.run, Step.bind, hst, hrun], hokBad, hprimBad⟩
        · right; simpa [Machine.run, Step.bind, hst] using hrest
      | halt v =>
        rw [hst] at hstep
        obtain ⟨S1, _, hv1⟩ := hstep
        right; simp [Machine.run, hst]; exact ⟨S1, hv1⟩
      | stuck =>
        rw [hst] at hstep; exact False.elim hstep

/-- **Flagship Multi-Step Full Sequential Safety Theorem (Phases 1 + 2: F1–F10):**
    For any `checkRegionsProgram`-accepted program (with `ctx.mainEff = []`) and any step bound
    `n < memBase`, running from `Core.init p`:
    - Every reachable state satisfies `FullSeqStateOk` — hence `StateOk` (F1, F2, F9, F10),
      `ContUnique` (F3, F8), `LabelsLiveFull` (F4), `CellsLiveFull` (F5), and
      `BorrowRespected` / `exclusive_borrow_safety` (F6).
    - `Fault.contUsed`, `Fault.deadLabel`, `Fault.deadCell`, and `Fault.oom` NEVER occur at any
      step `k < n`.
    - The SOLE possible early trap at any step `k < n` is `OnlyPrimFault` (checked arithmetic
      overflow, div/rem by zero, shift, `below`, float trap). -/
theorem full_sequential_safety {ctx : Ctx} {fuel : Nat} {p : Core.Program} {n : Nat}
    (hchk : checkRegionsProgram ctx fuel p = true) (hmainEff : ctx.mainEff = [])
    (hn : n < memBase) :
    (∃ k < n, ∃ sBad SBad,
        Machine.run (Core.step p) k (Core.init p) = .next sBad ∧
        FullSeqStateOk ctx fuel SBad sBad ∧
        OnlyPrimFault sBad) ∨
    match Machine.run (Core.step p) n (Core.init p) with
    | .next s' => ∃ S', FullSeqStateOk ctx fuel S' s'
    | .halt v => ∃ S', HasVal ctx S' v ctx.mainRet
    | .stuck => False :=
  full_sequential_multi_step hchk hmainEff n (fullSeqStateOk_init hchk) (by simpa [Core.init] using hn)

/-- Explicit invariant-projection corollary of `full_sequential_safety`, spelling out that every
    reachable state along `Machine.run (Core.step p) n (Core.init p)` satisfies `ContUnique`,
    `LabelsLiveFull`, `CellsLiveFull`, and `BorrowRespected`. -/
theorem full_sequential_run_safety {ctx : Ctx} {fuel : Nat} {p : Core.Program} {n : Nat}
    (hchk : checkRegionsProgram ctx fuel p = true) (hmainEff : ctx.mainEff = [])
    (hn : n < memBase) :
    (∃ k < n, ∃ sBad SBad,
        Machine.run (Core.step p) k (Core.init p) = .next sBad ∧
        ContUnique sBad ∧ LabelsLiveFull sBad ∧ CellsLiveFull sBad ∧
        BorrowRespected ctx SBad sBad ∧ OnlyPrimFault sBad) ∨
    match Machine.run (Core.step p) n (Core.init p) with
    | .next s' => ∃ S',
        StateOk ctx S' s' ∧ ContUnique s' ∧ LabelsLiveFull s' ∧
        CellsLiveFull s' ∧ BorrowRespected ctx S' s'
    | .halt v => ∃ S', HasVal ctx S' v ctx.mainRet
    | .stuck => False := by
  rcases full_sequential_safety hchk hmainEff hn with ⟨k, hk, sBad, SBad, hrun, hok, hprim⟩ | hres
  · exact Or.inl ⟨k, hk, sBad, SBad, hrun, hok.contUnique, hok.labelsLiveFull,
      hok.cellsLiveFull, hok.borrowRespected, hprim⟩
  · right
    cases hrun : Machine.run (Core.step p) n (Core.init p) with
    | next s' =>
      rw [hrun] at hres
      obtain ⟨S', hok⟩ := hres
      exact ⟨S', hok.typed, hok.contUnique, hok.labelsLiveFull, hok.cellsLiveFull, hok.borrowRespected⟩
    | halt v => rw [hrun] at hres; exact hres
    | stuck => rw [hrun] at hres; exact hres

/-- First-step specialization of `step_preserves_fullSeqStateOk` at `Core.init p`
    (compatible with `Audit.non_vacuous_full_seq_safety`). -/
theorem full_sequential_safety_init {ctx : Ctx} {fuel : Nat} {p : Core.Program}
    (hchk : checkRegionsProgram ctx fuel p = true) (hmainEff : ctx.mainEff = []) :
    OnlyPrimFault (Core.init p) ∨
    match Core.step p (Core.init p) with
    | .next s' => ∃ S', StoreTy.empty.Extends S' ∧ StateOk ctx S' s'
    | .halt v => ∃ S', StoreTy.empty.Extends S' ∧ HasVal ctx S' v ctx.mainRet
    | .stuck => False := by
  rcases step_preserves_fullSeqStateOk hchk hmainEff (fullSeqStateOk_init hchk)
      (by simp [Core.init, memBase]) with hprim | hstep
  · exact Or.inl hprim
  · right
    cases hst : Core.step p (Core.init p) with
    | next s' =>
      rw [hst] at hstep
      obtain ⟨S', hext, hok⟩ := hstep
      exact ⟨S', hext, hok.typed⟩
    | halt v => rw [hst] at hstep; exact hstep
    | stuck => rw [hst] at hstep; exact hstep

end Glorious.Formal
