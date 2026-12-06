module

public import Glorious.Formal.Check

/-!
# Phase 2A: Quantitative Ownership, One-Shot Resumptions, and Linear Non-Discard (F3, F7, F8)

Builds directly on Layer 1 (`Types`, `Typing`, `Soundness`, `Check`) to formalize:
1. **Continuation occurrence counting (`occVal`, `liveEnvOcc`, `liveStateOcc`)** over Glorious Core's
   environment-based CEK machine (`Glorious.Core.Semantics`).
2. **Quantitative `UseClass` static analysis (`maxUsesTm`, `minUsesTm`, `checkUseProgram`)** enforcing:
   - `dup` (`[0,*]`): arbitrary copying and dropping.
   - `affine` (`[0,1]`, including one-shot resumptions & `Drop` values): at most one use on every path (F3, F8).
   - `linear` (`[1,1]`): exact single use on every path — never duplicated, never dropped by `.wild`,
     unused binding, `cancel`, or `store` overwrite (F7).
3. **`ContUnique` runtime invariant**: every continuation ID appearing in live reachable state
   occurs at most once and is live in `s.store.conts`.
4. **Main Theorems**:
   - `occVal_zero_of_dup`: values of `UseClass.dup` types contain zero one-shot continuations.
   - `contUnique_init`: initial states satisfy `ContUnique`.
   - `contUnique_no_contUsed`: `ContUnique` eliminates `Fault.contUsed` on all calls, tail calls,
     scopes, lends, and cancels (F3, F8).
   - `linear_never_discarded`: every `UseClass.linear` binding is used at least once on every path (F7).
   - `contUnique_preserved` & `owned_core_safety`: multi-step safety without `Fault.contUsed`.
-/

@[expose] public section

namespace Glorious.Formal

open Glorious Core

/-! ## Continuation occurrence counting in values, frames, stacks, continuations, cells -/

mutual

/-- Count occurrences of continuation ID `cid` inside a runtime `Value`. -/
def occVal (cid : Nat) : Value → Nat
  | .int _ => 0
  | .label _ => 0
  | .ref _ _ _ => 0
  | .cont id => if id == cid then 1 else 0
  | .data _ vs => occVals cid vs
  | .clo _ caps => occVals cid caps

/-- Sum of occurrences of `cid` across a list of values. -/
def occVals (cid : Nat) : List Value → Nat
  | [] => 0
  | v :: vs => occVal cid v + occVals cid vs

end

theorem occVals_nil (cid : Nat) : occVals cid [] = 0 := rfl

theorem occVals_cons (cid : Nat) (v : Value) (vs : List Value) :
    occVals cid (v :: vs) = occVal cid v + occVals cid vs := rfl

theorem occVals_append (cid : Nat) :
    ∀ (vs1 vs2 : List Value), occVals cid (vs1 ++ vs2) = occVals cid vs1 + occVals cid vs2
  | [], _ => by simp [occVals]
  | v :: vs1, vs2 => by
    simp only [List.cons_append, occVals, occVals_append cid vs1 vs2, Nat.add_assoc]

theorem occVal_getElem?_le (cid : Nat) :
    ∀ {vs : List Value} {i : Nat} {v : Value},
      vs[i]? = some v → occVal cid v ≤ occVals cid vs
  | [], _, _, h => by simp at h
  | v0 :: _, 0, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact Nat.le_add_right _ _
  | _ :: vs, i + 1, v, h => by
    simp only [List.getElem?_cons_succ] at h
    exact Nat.le_trans (occVal_getElem?_le cid h) (Nat.le_add_left _ _)

theorem occVals_set_le (cid : Nat) :
    ∀ {vs : List Value} {i : Nat} {w : Value},
      occVals cid (vs.set i w) ≤ occVals cid vs + occVal cid w
  | [], _, _ => by simp [occVals]
  | _ :: vs, 0, w => by simp [occVals]; omega
  | v0 :: vs, i + 1, w => by
    simp only [List.set_cons_succ, occVals]
    have ih := occVals_set_le cid (vs := vs) (i := i) (w := w)
    omega

theorem occVal_follow_le (cid : Nat) :
    ∀ {path : List Nat} {v w : Value},
      v.follow path = some w → occVal cid w ≤ occVal cid v
  | [], _, _, h => by simp [Value.follow] at h; subst h; exact Nat.le_refl _
  | idx :: path, v, w, h => by
    cases v with
    | data tag vs =>
      simp only [Value.follow] at h
      cases hf : vs[idx]? with
      | none => simp only [hf] at h; cases h
      | some fv =>
        simp only [hf] at h
        exact Nat.le_trans (occVal_follow_le cid h) (occVal_getElem?_le cid hf)
    | int _ | clo _ _ | cont _ | label _ | ref _ _ _ => simp [Value.follow] at h

theorem occVal_part_le (cid : Nat) :
    ∀ {path : List PathStep} {v w : Value},
      v.part path = some w → occVal cid w ≤ occVal cid v
  | [], _, _, h => by simp [Value.part] at h; subst h; exact Nat.le_refl _
  | s :: path, v, w, h => by
    cases v with
    | data tag vs =>
      simp only [Value.part] at h
      cases hfits : s.fits tag with
      | false => simp only [hfits] at h; cases h
      | true =>
        cases hf : vs[s.field]? with
        | none => simp only [hfits, hf] at h; cases h
        | some fv =>
          simp only [hfits, hf] at h
          exact Nat.le_trans (occVal_part_le cid h) (occVal_getElem?_le cid hf)
    | int _ | clo _ _ | cont _ | label _ | ref _ _ _ => simp [Value.part] at h

theorem occVal_putPart_le (cid : Nat) :
    ∀ {path : List PathStep} {v w v' : Value},
      v.putPart path w = some v' → occVal cid v' ≤ occVal cid v + occVal cid w
  | [], _, _, _, h => by simp [Value.putPart] at h; subst h; exact Nat.le_add_left _ _
  | s :: path, v, w, v', h => by
    cases v with
    | data tag vs =>
      simp only [Value.putPart] at h
      cases hfits : s.fits tag with
      | false => simp only [hfits] at h; cases h
      | true =>
        cases hf : vs[s.field]? with
        | none => simp only [hfits, hf] at h; cases h
        | some fv =>
          simp only [hfits, hf] at h
          cases hp : fv.putPart path w with
          | none => simp only [hp] at h; cases h
          | some fv' =>
            simp only [hp, Option.some.injEq] at h
            subst h
            simp only [occVal]
            have h1 := occVal_putPart_le cid hp
            have hset : ∀ {xs : List Value} {k : Nat} {x y : Value},
                xs[k]? = some x → occVals cid (xs.set k y) + occVal cid x = occVals cid xs + occVal cid y := by
              intro xs
              induction xs with
              | nil => intro k x y hx; simp at hx
              | cons z zs ih =>
                intro k x y hx
                cases k with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
                  subst hx; simp [occVals]; omega
                | succ k =>
                  simp only [List.getElem?_cons_succ] at hx
                  simp only [List.set_cons_succ, occVals]
                  have := ih (y := y) hx
                  omega
            have heq := hset (y := fv') hf
            omega
    | int _ | clo _ _ | cont _ | label _ | ref _ _ _ => simp [Value.putPart] at h

mutual

theorem occVals_matchVal_le (cid : Nat) :
    ∀ {p : Pat} {v : Value} {ws : List Value},
      p.matchVal v = some ws → occVals cid ws ≤ occVal cid v
  | .wild, _, _, h => by simp [Pat.matchVal] at h; subst h; simp [occVals]
  | .bind, _, _, h => by simp [Pat.matchVal] at h; subst h; simp [occVals]
  | .int _, v, _, h => by
    cases v with
    | int _ =>
      simp only [Pat.matchVal] at h
      split at h <;> simp_all [occVals]
    | data _ _ | clo _ _ | cont _ | label _ | ref _ _ _ => simp [Pat.matchVal] at h
  | .ctor tag ps, v, _, h => by
    cases v with
    | data vtag vs =>
      simp only [Pat.matchVal] at h
      split at h
      · exact occVals_matchVals_le cid h
      · cases h
    | int _ | clo _ _ | cont _ | label _ | ref _ _ _ => simp [Pat.matchVal] at h

theorem occVals_matchVals_le (cid : Nat) :
    ∀ {ps : List Pat} {vs ws : List Value},
      Pat.matchVals ps vs = some ws → occVals cid ws ≤ occVals cid vs
  | [], [], _, h => by simp [Pat.matchVals] at h; subst h; exact Nat.le_refl _
  | p :: ps, v :: vs, _, h => by
    simp only [Pat.matchVals] at h
    cases h1 : p.matchVal v with
    | none => simp [h1] at h
    | some w1 =>
      cases h2 : Pat.matchVals ps vs with
      | none => simp [h1, h2] at h
      | some w2 =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        rw [occVals_append, occVals_cons]
        exact Nat.add_le_add (occVals_matchVal_le cid h1) (occVals_matchVals_le cid h2)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [Pat.matchVals] at h

end

/-! ## Quantitative variable usage counts (`maxUsesTm`, `minUsesTm`) -/

/-- Number of syntactic occurrences of variable `i` in an `Atom`. -/
def varCountAtom (i : Nat) : Atom → Nat
  | .var j => if j == i then 1 else 0
  | .int _ => 0

/-- Sum of syntactic occurrences of variable `i` in a list of atoms. -/
def varCountAtoms (i : Nat) : List Atom → Nat
  | [] => 0
  | a :: as => varCountAtom i a + varCountAtoms i as

/-- Syntactic occurrences of variable `i` in a `Place`. -/
def varCountPlace (i : Nat) (pl : Place) : Nat :=
  if pl.var == i then 1 else 0

/-- Syntactic occurrences of variable `i` in an `Rhs`. -/
def varCountRhs (i : Nat) : Rhs → Nat
  | .atom a => varCountAtom i a
  | .place pl => varCountPlace i pl
  | .prim _ args => varCountAtoms i args
  | .construct _ args => varCountAtoms i args
  | .closure _ caps => varCountAtoms i caps

/-- Consuming variable occurrences in a safe memory op: the target reference `a` is reborrowed
    (not moved, and `.ref` never contains continuations), while the value `v` in `store`/`swap` IS moved. -/
def varCountMem (i : Nat) : MemOp → List Atom → Nat
  | .load, [_] => 0
  | .store, [_, v] => varCountAtom i v
  | .swap, [_, v] => varCountAtom i v
  | .tag, [_] => 0
  | .focus, [_, _] => 0
  | .loadL _, [_] => 0
  | .storeL _, [_, v] => varCountAtom i v
  | .swapL _, [_, v] => varCountAtom i v
  | .tagL _, [_] => 0
  | .focusL _, [_, _] => 0
  | _, args => varCountAtoms i args

mutual

/-- Upper bound on the number of times variable `i` may be read along any path of `tm`.
    Variables read inside a `repeat` body are weighted by 2 (forcing them to be `UseClass.dup`). -/
def maxUsesTm (i : Nat) (tm : Tm) : Nat :=
  match tm with
  | .ret a => varCountAtom i a
  | .let_ rhs body => varCountRhs i rhs + maxUsesTm i body
  | .call f args body => varCountAtom i f + varCountAtoms i args + maxUsesTm i body
  | .tail f args => varCountAtom i f + varCountAtoms i args
  | .handle _ _ caps thunk body => varCountAtoms i caps + varCountAtom i thunk + maxUsesTm i body
  | .handleTail _ _ caps thunk => varCountAtoms i caps + varCountAtom i thunk
  | .raise _ args => varCountAtoms i args
  | .perform _ args body => varCountAtoms i args + maxUsesTm i body
  | .label thunk body => varCountAtom i thunk + maxUsesTm i body
  | .labelTail thunk => varCountAtom i thunk
  | .guard cl thunk body => varCountAtom i cl + varCountAtom i thunk + maxUsesTm i body
  | .guardTail cl thunk => varCountAtom i cl + varCountAtom i thunk
  | .cancel k body => varCountAtom i k + maxUsesTm i body
  | .cell init thunk body => varCountAtom i init + varCountAtom i thunk + maxUsesTm i body
  | .cellTail init thunk => varCountAtom i init + varCountAtom i thunk
  | .lend _ r thunk pre post body =>
      varCountAtom i r + varCountAtom i thunk + varCountAtoms i pre + varCountAtoms i post + maxUsesTm i body
  | .mem op args body => varCountMem i op args + maxUsesTm i body
  | .host _ args body => varCountAtoms i args + maxUsesTm i body
  | .case args clauses body => varCountAtoms i args + maxUsesClauses i clauses + maxUsesTm i body
  | .caseTail args clauses => varCountAtoms i args + maxUsesClauses i clauses
  | .repeat _ _ caps body => 2 * (varCountAtoms i caps + maxUsesTm i body)
  | .cellL _ init thunk body => varCountAtom i init + varCountAtom i thunk + maxUsesTm i body
  | .cellTailL _ init thunk => varCountAtom i init + varCountAtom i thunk
termination_by sizeOf tm

/-- Maximum usage of variable `i` across all clauses of a `case`. -/
def maxUsesClauses (i : Nat) (clauses : List Clause) : Nat :=
  match clauses with
  | [] => 0
  | ⟨_, cbody, _, _, _⟩ :: cs => max (maxUsesTm i cbody) (maxUsesClauses i cs)
termination_by sizeOf clauses

end

theorem maxUsesClauses_ge_mem {i : Nat} :
    ∀ {clauses : List Clause} {c : Clause}, c ∈ clauses → maxUsesTm i c.body ≤ maxUsesClauses i clauses
  | [], _, h => nomatch h
  | ⟨_, _, _, _, _⟩ :: _, _, .head _ => by rw [maxUsesClauses]; exact Nat.le_max_left _ _
  | ⟨_, _, _, _, _⟩ :: cs, _, .tail _ h => by
      rw [maxUsesClauses]
      exact Nat.le_trans (maxUsesClauses_ge_mem (clauses := cs) h) (Nat.le_max_right _ _)

mutual

/-- Lower bound on the number of times variable `i` is guaranteed to be consumed on every path of `tm`.
    Used to enforce exact-linear (`UseClass.linear` = `[1,1]`) non-discard (F7):
    note `cancel` does NOT count as consuming a `linear` value. -/
def minUsesTm (i : Nat) (tm : Tm) : Nat :=
  match tm with
  | .ret a => varCountAtom i a
  | .let_ rhs body => varCountRhs i rhs + minUsesTm i body
  | .call f args body => varCountAtom i f + varCountAtoms i args + minUsesTm i body
  | .tail f args => varCountAtom i f + varCountAtoms i args
  | .handle _ _ caps thunk body => varCountAtoms i caps + varCountAtom i thunk + minUsesTm i body
  | .handleTail _ _ caps thunk => varCountAtoms i caps + varCountAtom i thunk
  | .raise _ args => varCountAtoms i args
  | .perform _ args body => varCountAtoms i args + minUsesTm i body
  | .label thunk body => varCountAtom i thunk + minUsesTm i body
  | .labelTail thunk => varCountAtom i thunk
  | .guard cl thunk body => varCountAtom i cl + varCountAtom i thunk + minUsesTm i body
  | .guardTail cl thunk => varCountAtom i cl + varCountAtom i thunk
  | .cancel _ body => minUsesTm i body
  | .cell init thunk body => varCountAtom i init + varCountAtom i thunk + minUsesTm i body
  | .cellTail init thunk => varCountAtom i init + varCountAtom i thunk
  | .lend _ r thunk pre post body =>
      varCountAtom i r + varCountAtom i thunk + varCountAtoms i pre + varCountAtoms i post + minUsesTm i body
  | .mem _ args body => varCountAtoms i args + minUsesTm i body
  | .host _ args body => varCountAtoms i args + minUsesTm i body
  | .case args clauses body => varCountAtoms i args + minUsesClauses i clauses + minUsesTm i body
  | .caseTail args clauses => varCountAtoms i args + minUsesClauses i clauses
  | .repeat _ _ _ _ => 0
  | .cellL _ init thunk body => varCountAtom i init + varCountAtom i thunk + minUsesTm i body
  | .cellTailL _ init thunk => varCountAtom i init + varCountAtom i thunk
termination_by sizeOf tm

/-- Minimum usage of variable `i` across all clauses of a `case`. -/
def minUsesClauses (i : Nat) (clauses : List Clause) : Nat :=
  match clauses with
  | [] => 0
  | [⟨_, cbody, _, _, _⟩] => minUsesTm i cbody
  | ⟨_, cbody, _, _, _⟩ :: c2 :: cs => min (minUsesTm i cbody) (minUsesClauses i (c2 :: cs))
termination_by sizeOf clauses

end

theorem minUsesClauses_le_mem {i : Nat} :
    ∀ {clauses : List Clause} {c : Clause}, c ∈ clauses → minUsesClauses i clauses ≤ minUsesTm i c.body
  | [], _, h => nomatch h
  | [⟨_, _, _, _, _⟩], _, .head _ => by rw [minUsesClauses]; exact Nat.le_refl _
  | [⟨_, _, _, _, _⟩], _, .tail _ h => nomatch h
  | ⟨_, _, _, _, _⟩ :: _ :: _, _, .head _ => by rw [minUsesClauses]; exact Nat.min_le_left _ _
  | ⟨_, _, _, _, _⟩ :: c2 :: cs, _, .tail _ h => by
      rw [minUsesClauses]
      exact Nat.le_trans (Nat.min_le_right _ _) (minUsesClauses_le_mem (clauses := c2 :: cs) h)

/-! ## Weighted live-environment occurrence counting (`sumWeighted`, `liveEnvOcc`) -/

/-- Weighted sum `∑_{i < env.length} w i * occVal cid (env.getD i .unit)`. -/
def sumWeighted (cid : Nat) (env : Env) (w : Nat → Nat) : Nat :=
  (List.range env.length).foldl (fun acc i => acc + w i * occVal cid (env.getD i .unit)) 0

theorem foldl_add_shift {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f xs (init + f x), foldl_add_shift f xs (f x), Nat.add_assoc]

theorem foldl_add_comb {α : Type} (f g : α → Nat) :
    ∀ (xs : List α),
      xs.foldl (fun acc x => acc + (f x + g x)) 0 =
      xs.foldl (fun acc x => acc + f x) 0 + xs.foldl (fun acc x => acc + g x) 0
  | [] => rfl
  | x :: xs => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift (fun y => f y + g y) xs (f x + g x),
        foldl_add_shift f xs (f x), foldl_add_shift g xs (g x),
        foldl_add_comb f g xs]
    omega

theorem foldl_add_mono {α : Type} {f g : α → Nat} :
    ∀ (xs : List α),
      (∀ x ∈ xs, f x ≤ g x) →
      xs.foldl (fun acc x => acc + f x) 0 ≤ xs.foldl (fun acc x => acc + g x) 0
  | [], _ => Nat.le_refl _
  | x :: xs, h => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f xs (f x), foldl_add_shift g xs (g x)]
    have hx := h x (List.Mem.head _)
    have hrest := foldl_add_mono xs (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem foldl_add_zero {α : Type} {f : α → Nat} :
    ∀ (xs : List α),
      (∀ x ∈ xs, f x = 0) →
      xs.foldl (fun acc x => acc + f x) 0 = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [h x (List.Mem.head _), foldl_add_zero xs (fun y hy => h y (List.Mem.tail _ hy))]

theorem foldl_add_single_ge {α : Type} (f : α → Nat) :
    ∀ {xs : List α} {x : α}, x ∈ xs → f x ≤ xs.foldl (fun acc y => acc + f y) 0
  | [], _, h => nomatch h
  | y :: xs, _, .head _ => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f xs (f y)]
    exact Nat.le_add_right _ _
  | y :: xs, _, .tail _ h => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f xs (f y)]
    exact Nat.le_trans (foldl_add_single_ge f h) (Nat.le_add_left _ _)

private theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ ys y, P ys → P (ys ++ [y])) : ∀ xs, P xs := by
  intro xs
  have hrev : ∀ (rs : List α), P rs.reverse := by
    intro rs
    induction rs with
    | nil => exact hnil
    | cons r rs' ih =>
      simp only [List.reverse_cons]
      exact hsnoc rs'.reverse r ih
  simpa [List.reverse_reverse] using hrev xs.reverse

theorem sumWeighted_add (cid : Nat) (env : Env) (w1 w2 : Nat → Nat) :
    sumWeighted cid env (fun i => w1 i + w2 i) =
    sumWeighted cid env w1 + sumWeighted cid env w2 := by
  unfold sumWeighted
  have heq : (fun acc i => acc + (w1 i + w2 i) * occVal cid (env.getD i .unit)) =
      (fun acc i => acc + (w1 i * occVal cid (env.getD i .unit) + w2 i * occVal cid (env.getD i .unit))) := by
    funext acc i; rw [Nat.add_mul]
  rw [heq]
  exact foldl_add_comb (fun i => w1 i * occVal cid (env.getD i .unit))
    (fun i => w2 i * occVal cid (env.getD i .unit)) (List.range env.length)

theorem sumWeighted_mono (cid : Nat) (env : Env) {w1 w2 : Nat → Nat}
    (h : ∀ i < env.length, w1 i ≤ w2 i) :
    sumWeighted cid env w1 ≤ sumWeighted cid env w2 := by
  unfold sumWeighted
  apply foldl_add_mono
  intro i hi
  exact Nat.mul_le_mul_right _ (h i (List.mem_range.mp hi))

theorem sumWeighted_le_occVals (cid : Nat) (env : Env) {w : Nat → Nat}
    (h : ∀ i < env.length, w i * occVal cid (env.getD i .unit) ≤ occVal cid (env.getD i .unit)) :
    sumWeighted cid env w ≤ occVals cid env := by
  have hbound : sumWeighted cid env w ≤
      (List.range env.length).foldl (fun acc i => acc + occVal cid (env.getD i .unit)) 0 := by
    unfold sumWeighted
    apply foldl_add_mono
    intro i hi
    exact h i (List.mem_range.mp hi)
  have hsumEq : ∀ (xs : List Value),
      (List.range xs.length).foldl (fun acc i => acc + occVal cid (xs.getD i .unit)) 0 = occVals cid xs := by
    apply list_snoc_ind
    · rfl
    · intro ys y ih
      simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
        List.foldl_cons, List.foldl_nil, occVals_append, occVals_cons, occVals_nil, Nat.add_zero]
      have hpre : (List.range ys.length).foldl (fun acc i => acc + occVal cid ((ys ++ [y]).getD i .unit)) 0 =
          (List.range ys.length).foldl (fun acc i => acc + occVal cid (ys.getD i .unit)) 0 := by
        have hcongr : ∀ (ks : List Nat) (init : Nat),
            (∀ k ∈ ks, k < ys.length) →
            ks.foldl (fun acc i => acc + occVal cid ((ys ++ [y]).getD i .unit)) init =
            ks.foldl (fun acc i => acc + occVal cid (ys.getD i .unit)) init := by
          intro ks
          induction ks with
          | nil => intro init _; rfl
          | cons k ks' ihk =>
            intro init hlt
            have hk : k < ys.length := hlt k (List.Mem.head _)
            simp only [List.foldl_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
            exact ihk _ (fun j hj => hlt j (List.Mem.tail _ hj))
        exact hcongr (List.range ys.length) 0 (fun k hk => List.mem_range.mp hk)
      rw [hpre, ih]
      simp [List.getD_eq_getElem?_getD]
  exact Nat.le_trans hbound (Nat.le_of_eq (hsumEq env))

theorem sumWeighted_append_singleton (cid : Nat) (env : Env) (v : Value) (w : Nat → Nat) :
    sumWeighted cid (env ++ [v]) w =
    sumWeighted cid env w + w env.length * occVal cid v := by
  unfold sumWeighted
  simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  have hpre : (List.range env.length).foldl (fun acc i => acc + w i * occVal cid ((env ++ [v]).getD i .unit)) 0 =
      (List.range env.length).foldl (fun acc i => acc + w i * occVal cid (env.getD i .unit)) 0 := by
    have hcongr : ∀ (ks : List Nat) (init : Nat),
        (∀ k ∈ ks, k < env.length) →
        ks.foldl (fun acc i => acc + w i * occVal cid ((env ++ [v]).getD i .unit)) init =
        ks.foldl (fun acc i => acc + w i * occVal cid (env.getD i .unit)) init := by
      intro ks
      induction ks with
      | nil => intro init _; rfl
      | cons k ks' ihk =>
        intro init hlt
        have hk : k < env.length := hlt k (List.Mem.head _)
        simp only [List.foldl_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
        exact ihk _ (fun j hj => hlt j (List.Mem.tail _ hj))
    exact hcongr (List.range env.length) 0 (fun k hk => List.mem_range.mp hk)
  rw [hpre]
  simp [List.getD_eq_getElem?_getD]

theorem sumWeighted_append_list (cid : Nat) (env : Env) (ws : List Value) (w : Nat → Nat)
    (hws : ∀ j < ws.length, w (env.length + j) * occVal cid (ws.getD j .unit) ≤ occVal cid (ws.getD j .unit)) :
    sumWeighted cid (env ++ ws) w ≤ sumWeighted cid env w + occVals cid ws := by
  revert hws
  refine list_snoc_ind
    (P := fun ws =>
      (∀ j < ws.length, w (env.length + j) * occVal cid (ws.getD j .unit) ≤ occVal cid (ws.getD j .unit)) →
      sumWeighted cid (env ++ ws) w ≤ sumWeighted cid env w + occVals cid ws)
    ?_ ?_ ws
  · intro _; simp [occVals]
  · intro ys y ih hws
    rw [← List.append_assoc, sumWeighted_append_singleton, occVals_append, occVals_cons, occVals_nil,
      List.length_append]
    have hys : ∀ j < ys.length, w (env.length + j) * occVal cid (ys.getD j .unit) ≤ occVal cid (ys.getD j .unit) := by
      intro j hj
      have h1 := hws j (by simp; omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hj] using h1
    have hy : w (env.length + ys.length) * occVal cid y ≤ occVal cid y := by
      have h1 := hws ys.length (by simp)
      simpa [List.getD_eq_getElem?_getD] using h1
    have hrec := ih hys
    omega

theorem occVal_evalAtom_le (cid : Nat) {env : Env} {a : Atom} {v : Value}
    (h : a.eval env = some v) :
    occVal cid v ≤ sumWeighted cid env (fun i => varCountAtom i a) := by
  cases a with
  | int _ => simp [Atom.eval] at h; subst h; simp [occVal]
  | var j =>
    simp only [Atom.eval] at h
    have hlt : j < env.length := (List.getElem?_eq_some_iff.mp h).1
    have hget : env.getD j .unit = v := by simp [List.getD_eq_getElem?_getD, h]
    unfold sumWeighted
    have hmem : j ∈ List.range env.length := List.mem_range.mpr hlt
    have hge := foldl_add_single_ge (fun i => varCountAtom i (.var j) * occVal cid (env.getD i .unit)) hmem
    have h1 : varCountAtom j (.var j) * occVal cid (env.getD j .unit) = occVal cid v := by
      simp [varCountAtom, h]
    rw [h1] at hge
    exact hge

theorem occVals_evalAtoms_le (cid : Nat) {env : Env} :
    ∀ {args : List Atom} {vs : List Value},
      evalAtoms env args = some vs →
      occVals cid vs ≤ sumWeighted cid env (fun i => varCountAtoms i args)
  | [], _, h => by simp [evalAtoms] at h; subst h; simp [occVals]
  | a :: as, _, h => by
    simp only [evalAtoms] at h
    cases ha : a.eval env with
    | none => simp [ha] at h
    | some v =>
      cases has : evalAtoms env as with
      | none => simp [ha, has] at h
      | some vs =>
        simp only [ha, has, Option.some.injEq] at h
        subst h
        rw [occVals_cons]
        have hsum : sumWeighted cid env (fun i => varCountAtoms i (a :: as)) =
            sumWeighted cid env (fun i => varCountAtom i a) +
            sumWeighted cid env (fun i => varCountAtoms i as) :=
          sumWeighted_add cid env (fun i => varCountAtom i a) (fun i => varCountAtoms i as)
        rw [hsum]
        exact Nat.add_le_add (occVal_evalAtom_le cid ha) (occVals_evalAtoms_le cid has)

theorem occVal_evalRhs_le (cid : Nat) {ctx : Ctx} {Γ : TEnv} {t : FTy}
    {env : Env} {rhs : Rhs} {v : Value}
    (hrhs : HasRhs ctx Γ rhs t)
    (h : rhs.eval env = some v) :
    occVal cid v ≤ sumWeighted cid env (fun i => varCountRhs i rhs) := by
  cases rhs with
  | atom a => exact occVal_evalAtom_le cid h
  | place pl =>
    simp only [Rhs.eval, Place.eval] at h
    cases hv : env[pl.var]? with
    | none => simp only [hv] at h; cases h
    | some v0 =>
      simp only [hv] at h
      have h1 := occVal_follow_le cid h
      have h2 := occVal_evalAtom_le cid (a := .var pl.var) (by simpa [Atom.eval] using hv)
      exact Nat.le_trans h1 h2
  | prim p args =>
    cases hrhs with
    | prim hsig _ =>
      simp only [Rhs.eval] at h
      cases ha : evalAtoms env args with
      | none => simp only [ha] at h; cases h
      | some vs =>
        simp only [ha] at h
        obtain ⟨_, n, rfl⟩ := prim_eval_int_val hsig h
        exact Nat.zero_le _
  | construct tag args =>
    simp only [Rhs.eval] at h
    cases ha : evalAtoms env args with
    | none => simp only [ha] at h; cases h
    | some vs =>
      simp only [ha, Option.some.injEq] at h; subst h
      exact occVals_evalAtoms_le cid ha
  | closure fn caps =>
    simp only [Rhs.eval] at h
    cases ha : evalAtoms env caps with
    | none => simp only [ha] at h; cases h
    | some vs =>
      simp only [ha, Option.some.injEq] at h; subst h
      exact occVals_evalAtoms_le cid ha

/-- Live occurrences of continuation ID `cid` in `(env, tm)`, weighted by `maxUsesTm`. -/
def liveEnvOcc (cid : Nat) (env : Env) (tm : Tm) : Nat :=
  sumWeighted cid env (fun i => maxUsesTm i tm)

/-- Occurrences of `cid` inside an `After` action. -/
def occAfter (cid : Nat) : After → Nat
  | .yield v => occVal cid v
  | .invoke _ caps args => occVals cid caps + occVals cid args

/-- Live occurrences of `cid` in a stack `Frame`. -/
def liveFrameOcc (cid : Nat) : Frame → Nat
  | .call ρ body => liveEnvOcc cid ρ body
  | .handler _ h => occVals cid h.caps
  | .guard _ caps => occVals cid caps
  | .yield v => occVal cid v
  | .exit _ after => occAfter cid after
  | .loop _ h ρ body => occVals cid h.caps + liveEnvOcc cid ρ body
  | .label _ | .cell _ | .lend _ _ _ => 0

/-- Live occurrences of `cid` across a stack. -/
def liveStackOcc (cid : Nat) : List Frame → Nat
  | [] => 0
  | f :: fs => liveFrameOcc cid f + liveStackOcc cid fs

theorem liveStackOcc_append (cid : Nat) :
    ∀ (s1 s2 : List Frame), liveStackOcc cid (s1 ++ s2) = liveStackOcc cid s1 + liveStackOcc cid s2
  | [], _ => by simp [liveStackOcc]
  | f :: s1, s2 => by
    simp only [List.cons_append, liveStackOcc, liveStackOcc_append cid s1 s2, Nat.add_assoc]

/-- Live occurrences of `cid` across all stored continuations. -/
def liveContsOcc (cid : Nat) : Conts Frame → Nat
  | [] => 0
  | none :: cs => liveContsOcc cid cs
  | some seg :: cs => liveStackOcc cid seg + liveContsOcc cid cs

theorem liveContsOcc_append_some (cid : Nat) :
    ∀ (cs : Conts Frame) (seg : List Frame),
      liveContsOcc cid (cs ++ [some seg]) = liveContsOcc cid cs + liveStackOcc cid seg
  | [], _ => by simp [liveContsOcc]
  | none :: cs, seg => by simp [liveContsOcc, liveContsOcc_append_some cid cs seg]
  | some s :: cs, seg => by
    simp only [List.cons_append, liveContsOcc, liveContsOcc_append_some cid cs seg, Nat.add_assoc]

theorem takeCont_liveContsOcc (cid : Nat) :
    ∀ {cs cs' : Conts Frame} {id : Nat} {seg : List Frame},
      takeCont cs id = some (seg, cs') →
      liveContsOcc cid cs = liveStackOcc cid seg + liveContsOcc cid cs'
  | [], _, _, _, h => by simp [takeCont] at h
  | none :: _, _, 0, _, h => by simp [takeCont] at h
  | some s :: cs, cs', 0, seg, h => by
    simp only [takeCont, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [liveContsOcc]
  | c :: cs, cs', id + 1, seg, h => by
    simp only [takeCont] at h
    cases ht : takeCont cs id with
    | none => simp [ht] at h
    | some res =>
      rcases res with ⟨s, rest⟩
      simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := takeCont_liveContsOcc cid ht
      cases c with
      | none => simpa [liveContsOcc] using ih
      | some s0 => simp only [liveContsOcc]; omega

/-- Occurrences of `cid` across all live cells in `Cells`. -/
def occCellsList (cid : Nat) : List (Option Value) → Nat
  | [] => 0
  | none :: rest => occCellsList cid rest
  | some v :: rest => occVal cid v + occCellsList cid rest

def occCells (cid : Nat) (cells : Cells) : Nat :=
  occCellsList cid cells.toList

theorem occCellsList_append (cid : Nat) :
    ∀ (xs ys : List (Option Value)),
      occCellsList cid (xs ++ ys) = occCellsList cid xs + occCellsList cid ys
  | [], _ => by simp [occCellsList]
  | none :: xs, ys => by simp [occCellsList, occCellsList_append cid xs ys]
  | some v :: xs, ys => by
    simp only [List.cons_append, occCellsList, occCellsList_append cid xs ys, Nat.add_assoc]

theorem occCells_push (cid : Nat) (cells : Cells) (v : Value) :
    occCells cid (cells.push (some v)) = occCells cid cells + occVal cid v := by
  simp [occCells, Array.toList_push, occCellsList_append, occCellsList]

theorem occCellsList_set_none_le (cid : Nat) :
    ∀ (xs : List (Option Value)) (i : Nat),
      occCellsList cid (xs.set i none) ≤ occCellsList cid xs
  | [], _ => Nat.le_refl _
  | none :: _, 0 => Nat.le_refl _
  | some _ :: _, 0 => by simp [occCellsList]
  | none :: xs, i + 1 => occCellsList_set_none_le cid xs i
  | some v :: xs, i + 1 => by
    simp only [List.set_cons_succ, occCellsList]
    exact Nat.add_le_add_left (occCellsList_set_none_le cid xs i) _

theorem occCells_release_le (cid : Nat) (store : Store Frame) (a : Nat) :
    occCells cid (store.release a).cells ≤ occCells cid store.cells := by
  cases store with | mk conts labels cells mem held =>
  simp only [Store.release]
  split
  · split <;> exact Nat.le_refl _
  · simp only [occCells, Array.toList_setIfInBounds]
    exact occCellsList_set_none_le cid cells.toList a

theorem occCellsList_getElem_le (cid : Nat) :
    ∀ {xs : List (Option Value)} {a : Nat} {v : Value},
      xs[a]? = some (some v) →
      occCellsList cid (xs.set a none) + occVal cid v = occCellsList cid xs
  | [], _, _, h => by simp at h
  | some v0 :: xs, 0, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [occCellsList]; omega
  | none :: _, 0, _, h => by simp at h
  | none :: xs, a + 1, v, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa [occCellsList] using occCellsList_getElem_le cid h
  | some v0 :: xs, a + 1, v, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set_cons_succ, occCellsList]
    have ih := occCellsList_getElem_le cid h
    omega

theorem occCellsList_set_some (cid : Nat) :
    ∀ {xs : List (Option Value)} {a : Nat} {v w : Value},
      xs[a]? = some (some v) →
      occCellsList cid (xs.set a (some w)) + occVal cid v = occCellsList cid xs + occVal cid w
  | [], _, _, _, h => by simp at h
  | some v0 :: xs, 0, v, w, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [occCellsList]; omega
  | none :: _, 0, _, _, h => by simp at h
  | none :: xs, a + 1, v, w, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa [occCellsList] using occCellsList_set_some cid h
  | some v0 :: xs, a + 1, v, w, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set_cons_succ, occCellsList]
    have ih := occCellsList_set_some cid (w := w) h
    omega

/-- Total live occurrences of continuation ID `cid` across the entire CEK machine state. -/
def liveStateOcc (cid : Nat) (s : Core.State) : Nat :=
  liveEnvOcc cid s.env s.tm + liveStackOcc cid s.stack +
  liveContsOcc cid s.store.conts + occCells cid s.store.cells

/-! ## Structural `UseClass.dup` ⇒ zero one-shot continuations -/

/-- Structural use-class consistency of `ctx`:
    1. Every resumptive effect op in `ctx.ops` is one-shot (`resUse ≠ .dup`, i.e., `mayCopy = false`).
    2. Every `dup` data type's constructors only contain `dup` fields.
    3. Every `dup` function closure's captures are all `dup`. -/
structure Ctx.OneShotUseOk (ctx : Ctx) (fuel : Nat) : Prop where
  oneShotOps : ∀ op opSig resTy resUse,
      ctx.op? op = some opSig → opSig.resume = some (resTy, resUse) →
      resUse.mayCopy = false
  dupDataFields : ∀ id d c ft,
      ctx.data? id = some d → ctx.useOf fuel (.data id) = .dup →
      c ∈ d.ctors → ft ∈ c.fields → ctx.useOf fuel ft = .dup
  dupClosureCaps : ∀ fn sig ct,
      ctx.fn? fn = some sig → sig.use = .dup → ct ∈ sig.caps →
      ctx.useOf fuel ct = .dup

/-- Every `StoreTy` continuation has a one-shot (`mayCopy = false`) `UseClass`. -/
def StoreTy.OneShotConts (S : StoreTy) : Prop :=
  ∀ id argTy retTy eff u, S.conts id = some (argTy, retTy, eff, u) → u.mayCopy = false

theorem StoreTy.oneShotConts_empty : StoreTy.empty.OneShotConts := by
  intro _ _ _ _ _ h; simp [StoreTy.empty] at h

theorem StoreTy.oneShotConts_addCont {S : StoreTy} {id : Nat} {a r : FTy} {e : Row} {u : UseClass}
    (hS : S.OneShotConts) (hu : u.mayCopy = false) :
    (S.addCont id (a, r, e, u)).OneShotConts := by
  intro k a' r' e' u' hk
  simp only [StoreTy.addCont] at hk
  split at hk
  · cases hk; exact hu
  · exact hS k a' r' e' u' hk

theorem StoreTy.oneShotConts_addLabel {S : StoreTy} {id : Nat} {t : FTy}
    (hS : S.OneShotConts) : (S.addLabel id t).OneShotConts := hS

theorem StoreTy.oneShotConts_addCell {S : StoreTy} {a : Nat} {t : FTy}
    (hS : S.OneShotConts) : (S.addCell a t).OneShotConts := hS

theorem StoreTy.oneShotConts_addLaid {S : StoreTy} {a : Nat} {l : Laid} {t : FTy}
    (hS : S.OneShotConts) : (S.addLaid a l t).OneShotConts := hS

mutual

/-- A runtime value of any `UseClass.dup` type contains zero one-shot continuations! -/
theorem HasVal.occVal_zero_of_dup {ctx : Ctx} {S : StoreTy} {fuel : Nat}
    (hctx : ctx.Ok) (huse : ctx.OneShotUseOk fuel) (hS : S.OneShotConts) :
    ∀ {v : Value} {t : FTy},
      HasVal ctx S v t → ctx.useOf fuel t = .dup → ∀ cid, occVal cid v = 0
  | _, _, .int _, _, _ => rfl
  | _, _, .unit, _, _ => rfl
  | _, _, .label _, _, _ => rfl
  | _, _, .ref _ _ _, _, _ => rfl
  | _, _, .refL _ _ _, _, _ => rfl
  | _, _, .cont hcont, hdup, _ => by
    simp only [Ctx.useOf] at hdup
    have hm := hS _ _ _ _ _ hcont
    rw [hdup] at hm
    simp [UseClass.mayCopy] at hm
  | _, _, .data hctor hvs, hdup, cid => by
    obtain ⟨d, hd, hmem⟩ := hctx.ctorByTag_sound _ _ _ hctor
    exact HasVals.occVals_zero_of_dup hctx huse hS hvs
      (fun ft hft => huse.dupDataFields _ d _ ft hd hdup hmem hft) cid
  | _, _, .clo hfn hcaps, hdup, cid => by
    simp only [Ctx.useOf] at hdup
    exact HasVals.occVals_zero_of_dup hctx huse hS hcaps
      (fun ct hct => huse.dupClosureCaps _ _ ct hfn hdup hct) cid

theorem HasVals.occVals_zero_of_dup {ctx : Ctx} {S : StoreTy} {fuel : Nat}
    (hctx : ctx.Ok) (huse : ctx.OneShotUseOk fuel) (hS : S.OneShotConts) :
    ∀ {vs : List Value} {ts : List FTy},
      HasVals ctx S vs ts → (∀ t ∈ ts, ctx.useOf fuel t = .dup) → ∀ cid, occVals cid vs = 0
  | _, _, .nil, _, _ => rfl
  | _, _, .cons hv hvs, hall, cid => by
    simp only [occVals]
    rw [hv.occVal_zero_of_dup hctx huse hS (hall _ (List.Mem.head _)) cid,
        hvs.occVals_zero_of_dup hctx huse hS (fun t ht => hall t (List.Mem.tail _ ht)) cid]

end

mutual

/-- Any value inhabiting a pure-byte `checkLay`-valid layout contains zero continuations
    (its leaves are integers, unit, and recursive data constructors over pure-byte fields). -/
theorem checkLay_occVal_zero {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) :
    ∀ {l : Lay} {v : Value} {t : FTy},
      checkLay ctx l t = true → HasVal ctx S v t → ∀ cid, occVal cid v = 0
  | .int _ _, _, t, hchk, hv, _ => by
    cases t with
    | int => cases hv with | int _ => rfl
    | _ => simp [checkLay] at hchk
  | .fields tag fs, _, t, hchk, hv, cid => by
    cases t with
    | unit =>
      cases hv with | unit => rfl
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
              simpa [occVal] using checkLayFields_occVals_zero hctx hcf hvs cid
    | _ => simp [checkLay] at hchk
  | .tagged cs, _, t, hchk, hv, cid => by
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
            exact checkLayTagged_occVals_zero hctx hct hlk hctor hvs cid
    | _ => simp [checkLay] at hchk
  | .addr, _, _, hchk, _, _ | .pointer, _, _, hchk, _, _ | .held, _, _, hchk, _, _ => by
    simp [checkLay] at hchk
termination_by l _ _ _ _ _ => sizeOf l

theorem checkLayFields_occVals_zero {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) :
    ∀ {fs : List (Nat × Lay)} {vs : List Value} {ts : List FTy},
      checkLayFields ctx fs ts = true → HasVals ctx S vs ts → ∀ cid, occVals cid vs = 0
  | [], [], [], _, _, _ => rfl
  | (_, l) :: fs, v :: vs, t :: ts, hchk, .cons hv hvs, cid => by
    simp only [checkLayFields, Bool.and_eq_true] at hchk
    simp only [occVals]
    rw [checkLay_occVal_zero hctx hchk.1 hv cid, checkLayFields_occVals_zero hctx hchk.2 hvs cid]
  | [], _ :: _, _, hchk, .cons _ _, _ => by simp [checkLayFields] at hchk
  | _ :: _, [], _, hchk, .nil, _ => by simp [checkLayFields] at hchk
termination_by fs _ _ _ _ _ => sizeOf fs

theorem checkLayTagged_occVals_zero {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) :
    ∀ {id : Nat} {cs : List (Nat × List (Nat × Lay))}
      {tag : Nat} {fs : List (Nat × Lay)} {vs : List Value} {fts : List FTy},
      checkLayTagged ctx id cs = true →
      cs.lookup tag = some fs →
      ctx.ctorByTag tag = some (id, fts) →
      HasVals ctx S vs fts →
      ∀ cid, occVal cid (.data tag vs) = 0
  | _, [], _, _, _, _, _, hlk, _, _, _ => by simp [List.lookup] at hlk
  | id, (ctag, cfs) :: cs, tag, fs, vs, fts, hchk, hlk, hctor, hvs, cid => by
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
      simpa [occVal] using checkLayFields_occVals_zero hctx hhead.2 hvs cid
    | false =>
      rw [heq] at hlk
      exact checkLayTagged_occVals_zero hctx hrest hlk hctor hvs cid
termination_by _ cs _ _ _ _ _ _ _ _ _ => sizeOf cs

end

/-! ## Quantitative usage checking (`UseOkTm`, `checkUseProgram`) -/

/-- Decidable upper-bound check: every non-`dup` variable `i < Γ.length` is read at most once
    along any path of `tm` (`maxUsesTm i tm ≤ 1`, F3 / F8). -/
def checkVarMaxUses (ctx : Ctx) (fuel : Nat) (Γ : TEnv) (tm : Tm) : Bool :=
  (List.range Γ.length).all fun i =>
    match Γ[i]? with
    | none => true
    | some t => (ctx.useOf fuel t).mayCopy || decide (maxUsesTm i tm ≤ 1)

/-- Decidable lower-bound check for a single newly introduced binding at index `idx` of type `t`:
    if `t` is `UseClass.linear` (`mustUse = true`), it MUST be consumed on every path of `tm`
    (`1 ≤ minUsesTm idx tm`, F7). -/
def checkBindMinUse (ctx : Ctx) (fuel : Nat) (idx : Nat) (t : FTy) (tm : Tm) : Bool :=
  !(ctx.useOf fuel t).mustUse || decide (1 ≤ minUsesTm idx tm)

/-- Decidable lower-bound check for a newly introduced slice of bindings `bs` starting at index
    `offset` in `tm`: every `UseClass.linear` binding `bs[j]` MUST be consumed on every path
    of `tm` (`1 ≤ minUsesTm (offset + j) tm`, F7). -/
def checkBindMinUses (ctx : Ctx) (fuel : Nat) (offset : Nat) (bs : List FTy) (tm : Tm) : Bool :=
  (List.range bs.length).all fun j =>
    match bs[j]? with
    | none => true
    | some t => checkBindMinUse ctx fuel (offset + j) t tm

/-- Decidable check that every variable `i < Γ.length` respects its `UseClass` in `tm`:
    - non-`dup` (`mayCopy = false`, i.e., `affine` or `linear`): `maxUsesTm i tm ≤ 1` (F3, F8)
    - `linear` (`mustUse = true`): `1 ≤ minUsesTm i tm` (F7) -/
def checkVarUses (ctx : Ctx) (fuel : Nat) (Γ : TEnv) (tm : Tm) : Bool :=
  (List.range Γ.length).all fun i =>
    match Γ[i]? with
    | none => true
    | some t =>
      let u := ctx.useOf fuel t
      (u.mayCopy || decide (maxUsesTm i tm ≤ 1)) &&
      (!u.mustUse || decide (1 ≤ minUsesTm i tm))

mutual
/-- Check that a pattern matching a value of type `t` never silently discards a `UseClass.linear`
    (non-`mayDrop`) value via `.wild` (neither at top level nor inside a constructor pattern). -/
def checkPatNoLinearDrop (ctx : Ctx) (fuel : Nat) : Pat → FTy → Bool
  | .wild, t => (ctx.useOf fuel t).mayDrop
  | .bind, _ => true
  | .int _, _ => true
  | .ctor tag ps, t =>
    match t with
    | .data id =>
      match ctx.ctorByTag tag with
      | some (id', fields) => if id' == id then checkPatsNoLinearDrop ctx fuel ps fields else false
      | none => false
    | .unit => tag == 0 && ps.isEmpty
    | _ => false

/-- Pointwise `checkPatNoLinearDrop` over a list of patterns and scrutinee types. -/
def checkPatsNoLinearDrop (ctx : Ctx) (fuel : Nat) : List Pat → List FTy → Bool
  | [], [] => true
  | p :: ps, t :: ts => checkPatNoLinearDrop ctx fuel p t && checkPatsNoLinearDrop ctx fuel ps ts
  | _, _ => false
end

mutual
/-- Does a pattern bind any variables? -/
def patBinds : Pat → Bool
  | .wild => false
  | .bind => true
  | .int _ => false
  | .ctor _ ps => patsBind ps

/-- Does any pattern in a list bind any variables? -/
def patsBind : List Pat → Bool
  | [] => false
  | p :: ps => patBinds p || patsBind ps
end

-- Recursive usage checking over terms (checking both local uses at each binder AND
-- `load` / `store` / `cancel` / `repeat` / `host` quantitative discipline).

/-- Check quantitative discipline on host I/O arguments:
    op `0` (`write value`) writes to `world.output`, so its argument must be `UseClass.dup`
    (`mayCopy = true`) so `world.output` never captures a one-shot continuation. -/
def checkHostArgUse (ctx : Ctx) (fuel : Nat) (Γ : TEnv) : Nat → List Atom → Bool
  | 0, [a] =>
    match inferAtom Γ a with
    | some argTy => (ctx.useOf fuel argTy).mayCopy
    | none => false
  | _, _ => true

mutual

def checkUseTm (ctx : Ctx) (fuel : Nat) (Γ : TEnv) (tm : Tm) : Bool :=
  match tm with
  | .ret _ => checkVarMaxUses ctx fuel Γ tm
  | .let_ rhs body =>
    checkVarMaxUses ctx fuel Γ tm &&
    match inferRhs ctx Γ rhs with
    | some t => checkBindMinUse ctx fuel Γ.length t body && checkUseTm ctx fuel (Γ ++ [t]) body
    | none => false
  | .call f _ body =>
    checkVarMaxUses ctx fuel Γ tm &&
    match inferAtom Γ f with
    | some (.fn _ r _ _ _) => checkBindMinUse ctx fuel Γ.length r body && checkUseTm ctx fuel (Γ ++ [r]) body
    | some (.label _ _) => checkUseTm ctx fuel (Γ ++ [.never]) body
    | _ => false
  | .tail _ _ => checkVarMaxUses ctx fuel Γ tm
  | .handle retFn _ _ _ body =>
    checkVarMaxUses ctx fuel Γ tm &&
    match ctx.fn? retFn with
    | some sig =>
      sig.caps.all (fun ct => (ctx.useOf fuel ct).mayCopy) &&
      checkBindMinUse ctx fuel Γ.length sig.ret body &&
      checkUseTm ctx fuel (Γ ++ [sig.ret]) body
    | none => false
  | .handleTail retFn _ _ _ =>
    checkVarMaxUses ctx fuel Γ tm &&
    match ctx.fn? retFn with
    | some sig => sig.caps.all (fun ct => (ctx.useOf fuel ct).mayCopy)
    | none => false
  | .raise _ _ => checkVarMaxUses ctx fuel Γ tm
  | .perform op _ body =>
    checkVarMaxUses ctx fuel Γ tm &&
    match ctx.op? op with
    | some opSig =>
      match opSig.resume with
      | some (resTy, resUse) =>
        !resUse.mayCopy &&
        checkBindMinUse ctx fuel Γ.length resTy body &&
        checkUseTm ctx fuel (Γ ++ [resTy]) body
      | none => false
    | none => false
  | .label thunk body =>
    checkVarMaxUses ctx fuel Γ tm &&
    match inferAtom Γ thunk with
    | some (.fn [.label _ τ] _ _ _ _) =>
      checkBindMinUse ctx fuel Γ.length τ body && checkUseTm ctx fuel (Γ ++ [τ]) body
    | _ => false
  | .labelTail _ => checkVarMaxUses ctx fuel Γ tm
  | .guard _ thunk body =>
    checkVarMaxUses ctx fuel Γ tm &&
    match inferAtom Γ thunk with
    | some (.fn [] tRet _ _ _) =>
      checkBindMinUse ctx fuel Γ.length tRet body && checkUseTm ctx fuel (Γ ++ [tRet]) body
    | _ => false
  | .guardTail _ _ => checkVarMaxUses ctx fuel Γ tm
  | .cancel k body =>
    checkVarMaxUses ctx fuel Γ tm &&
    match inferAtom Γ k with
    | some kt => (ctx.useOf fuel kt).mayDrop && checkUseTm ctx fuel (Γ ++ [.unit]) body
    | none => false
  | .cell _ thunk body =>
    checkVarMaxUses ctx fuel Γ tm &&
    match inferAtom Γ thunk with
    | some (.fn [.ref true _ _] tRet _ _ _) =>
      checkBindMinUse ctx fuel Γ.length tRet body && checkUseTm ctx fuel (Γ ++ [tRet]) body
    | _ => false
  | .cellTail _ _ => checkVarMaxUses ctx fuel Γ tm
  | .lend _ _ thunk _ _ body =>
    checkVarMaxUses ctx fuel Γ tm &&
    match inferAtom Γ thunk with
    | some (.fn _ tRet _ _ _) =>
      checkBindMinUse ctx fuel Γ.length tRet body && checkUseTm ctx fuel (Γ ++ [tRet]) body
    | _ => false
  | .mem op args body =>
    checkVarMaxUses ctx fuel Γ tm &&
    match inferSafeMem ctx Γ op args with
    | some t =>
      -- `load` / `loadL` copies out of a cell: only allowed for `mayCopy = true` (`dup`) types!
      -- `store` / `storeL` overwrites a cell: only allowed for `mayDrop = true` (non-`linear`) types!
      let opOk := match op, args with
        | .load, _ | .loadL _, _ => (ctx.useOf fuel t).mayCopy
        | .store, [a, _] =>
          match inferAtom Γ a with
          | some (.ref true _ inner) => (ctx.useOf fuel inner).mayDrop
          | _ => false
        | .storeL _, [a, _] =>
          match inferAtom Γ a with
          | some (.refL true _ _ inner) => (ctx.useOf fuel inner).mayDrop
          | _ => false
        | _, _ => true
      opOk && checkBindMinUse ctx fuel Γ.length t body && checkUseTm ctx fuel (Γ ++ [t]) body
    | none => false
  | .case args clauses body =>
    checkVarMaxUses ctx fuel Γ tm &&
    match inferAtoms Γ args with
    | some argTys =>
      let cRet := match clauses with
        | c :: _ =>
          match checkPats ctx c.pats argTys with
          | some bs => (guessTmRet ctx (Γ ++ bs) c.body).getD .unit
          | none => .unit
        | [] => .never
      checkUseCaseClauses ctx fuel Γ argTys clauses &&
      checkBindMinUse ctx fuel Γ.length cRet body &&
      checkUseTm ctx fuel (Γ ++ [cRet]) body
    | none => false
  | .caseTail args clauses =>
    checkVarMaxUses ctx fuel Γ tm &&
    match inferAtoms Γ args with
    | some argTys => checkUseCaseClauses ctx fuel Γ argTys clauses
    | none => false
  | .repeat _ _ _ body =>
    checkVarMaxUses ctx fuel Γ tm && checkUseTm ctx fuel Γ body
  | .host id args body =>
    checkVarMaxUses ctx fuel Γ tm &&
    match inferSafeHost ctx Γ id args with
    | some t =>
      checkHostArgUse ctx fuel Γ id args &&
      checkBindMinUse ctx fuel Γ.length t body &&
      checkUseTm ctx fuel (Γ ++ [t]) body
    | none => false
  | .cellL _ _ thunk body =>
    checkVarMaxUses ctx fuel Γ tm &&
    match inferAtom Γ thunk with
    | some (.fn [.refL true _ _ _] tRet _ _ _) =>
      checkBindMinUse ctx fuel Γ.length tRet body && checkUseTm ctx fuel (Γ ++ [tRet]) body
    | _ => false
  | .cellTailL _ _ _ => checkVarMaxUses ctx fuel Γ tm
termination_by sizeOf tm

def checkUseCaseClauses (ctx : Ctx) (fuel : Nat) (Γ : TEnv) (argTys : List FTy)
    (clauses : List Clause) : Bool :=
  match clauses with
  | [] => true
  | ⟨pats, cbody, _, _, _⟩ :: cs =>
    checkPatsNoLinearDrop ctx fuel pats argTys &&
    (match checkPats ctx pats argTys with
    | some bs =>
      checkBindMinUses ctx fuel Γ.length bs cbody &&
      checkUseTm ctx fuel (Γ ++ bs) cbody
    | none => false) &&
    checkUseCaseClauses ctx fuel Γ argTys cs
termination_by sizeOf clauses

end

/-- Check that a function clause does not alias raw param `j` with pattern-bound variables when
    `sig.params[j]` is non-`dup`, does not drop `UseClass.linear` values via nested `.wild` or
    unused parameters/captures/bindings, and obeys `checkUseTm`. -/
def checkUseFnClauses (ctx : Ctx) (fuel : Nat) (sig : FnSig) : List Clause → Bool
  | [] => true
  | c :: cs =>
    let noAlias := (List.range sig.params.length).all fun j =>
      match sig.params[j]?, c.pats[j]? with
      | some pt, some pat =>
        (ctx.useOf fuel pt).mayCopy || !patBinds pat || decide (maxUsesTm j c.body == 0)
      | _, _ => true
    let patNoDrop := (List.range sig.params.length).all fun j =>
      match sig.params[j]?, c.pats[j]? with
      | some pt, some (.ctor tag ps) => checkPatNoLinearDrop ctx fuel (.ctor tag ps) pt
      | _, _ => true
    let paramsUsed := (List.range sig.params.length).all fun j =>
      match sig.params[j]?, c.pats[j]? with
      | some pt, some .wild => checkBindMinUse ctx fuel j pt c.body
      | _, _ => true
    let capsUsed := checkBindMinUses ctx fuel sig.params.length sig.caps c.body
    let bodyOk := match checkPats ctx c.pats sig.params with
      | some bs =>
        checkBindMinUses ctx fuel (sig.params.length + sig.caps.length) bs c.body &&
        checkUseTm ctx fuel (sig.params ++ sig.caps ++ bs) c.body
      | none => false
    noAlias && patNoDrop && paramsUsed && capsUsed && bodyOk && checkUseFnClauses ctx fuel sig cs

/-- Decidable check for `Ctx.OneShotUseOk`. -/
def checkOneShotCtx (ctx : Ctx) (fuel : Nat) : Bool :=
  let opsOk := ctx.ops.toList.all fun opSig =>
    match opSig.resume with
    | none => true
    | some (_, u) => !u.mayCopy
  let dataOk := (List.range ctx.data.size).all fun id =>
    match ctx.data? id with
    | none => true
    | some d =>
      if ctx.useOf fuel (.data id) == .dup then
        d.ctors.all fun c => c.fields.all fun ft => ctx.useOf fuel ft == .dup
      else true
  let fnsOk := ctx.fns.toList.all fun sig =>
    if sig.use == .dup then sig.caps.all fun ct => ctx.useOf fuel ct == .dup else true
  opsOk && dataOk && fnsOk

/-- Complete decidable Phase-2A ownership & usage validator for a Core program. -/
def checkUseProgram (ctx : Ctx) (fuel : Nat) (p : Core.Program) : Bool :=
  checkProgram ctx p &&
  checkOneShotCtx ctx fuel &&
  (List.range p.fns.size).all (fun i =>
    match p.fns[i]?, ctx.fns[i]? with
    | some F, some sig => checkUseFnClauses ctx fuel sig F.clauses
    | _, _ => false) &&
  checkUseTm ctx fuel [] p.main

/-! ## Extracting quantitative properties from `checkVarUses` & `checkOneShotCtx` -/

theorem checkOneShotCtx_sound {ctx : Ctx} {fuel : Nat}
    (h : checkOneShotCtx ctx fuel = true) : ctx.OneShotUseOk fuel := by
  simp only [checkOneShotCtx, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨hops, hdata⟩, hfns⟩
  refine ⟨?_, ?_, ?_⟩
  · intro op opSig resTy resUse hop hres
    unfold Ctx.op? at hop
    have hmem : opSig ∈ ctx.ops.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hop)
    have h1 := hops opSig hmem
    rw [hres] at h1
    simpa using h1
  · intro id d c ft hd hdup hc hft
    have hlt : id < ctx.data.size := (Array.getElem?_eq_some_iff.mp hd).1
    have h1 := hdata id (List.mem_range.mpr hlt)
    simp only [hd, hdup, beq_self_eq_true, ↓reduceIte, List.all_eq_true] at h1
    have h2 := h1 c hc ft hft
    simpa using h2
  · intro fn sig ct hfn hdup hct
    unfold Ctx.fn? at hfn
    have hmem : sig ∈ ctx.fns.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn)
    have h1 := hfns sig hmem
    simp only [hdup, beq_self_eq_true, ↓reduceIte, List.all_eq_true] at h1
    have h2 := h1 ct hct
    simpa using h2

/-- F3 / F8 static guarantee: non-`dup` locals are used at most once on every path. -/
theorem checkVarMaxUses_max {ctx : Ctx} {fuel : Nat} {Γ : TEnv} {tm : Tm}
    (h : checkVarMaxUses ctx fuel Γ tm = true)
    {i : Nat} {t : FTy} (hi : Γ[i]? = some t)
    (hnotDup : (ctx.useOf fuel t).mayCopy = false) :
    maxUsesTm i tm ≤ 1 := by
  simp only [checkVarMaxUses, List.all_eq_true] at h
  have hlt : i < Γ.length := (List.getElem?_eq_some_iff.mp hi).1
  have h1 := h i (List.mem_range.mpr hlt)
  simp only [hi, hnotDup, Bool.false_or, decide_eq_true_eq] at h1
  exact h1

/-- F3 / F8 static guarantee from combined `checkVarUses`. -/
theorem checkVarUses_max {ctx : Ctx} {fuel : Nat} {Γ : TEnv} {tm : Tm}
    (h : checkVarUses ctx fuel Γ tm = true)
    {i : Nat} {t : FTy} (hi : Γ[i]? = some t)
    (hnotDup : (ctx.useOf fuel t).mayCopy = false) :
    maxUsesTm i tm ≤ 1 := by
  simp only [checkVarUses, List.all_eq_true] at h
  have hlt : i < Γ.length := (List.getElem?_eq_some_iff.mp hi).1
  have h1 := h i (List.mem_range.mpr hlt)
  simp only [hi, hnotDup, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.1

/-- F7 static guarantee at a single binder site (`checkBindMinUse`). -/
theorem checkBindMinUse_sound {ctx : Ctx} {fuel : Nat} {idx : Nat} {t : FTy} {tm : Tm}
    (h : checkBindMinUse ctx fuel idx t tm = true)
    (hlin : ctx.useOf fuel t = .linear) :
    1 ≤ minUsesTm idx tm := by
  simp only [checkBindMinUse, hlin, UseClass.mustUse, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at h
  exact h

/-- F7 static guarantee over a slice of bindings (`checkBindMinUses`). -/
theorem checkBindMinUses_sound {ctx : Ctx} {fuel : Nat} {offset : Nat} {bs : List FTy} {tm : Tm}
    (h : checkBindMinUses ctx fuel offset bs tm = true)
    {j : Nat} {t : FTy} (hj : bs[j]? = some t)
    (hlin : ctx.useOf fuel t = .linear) :
    1 ≤ minUsesTm (offset + j) tm := by
  simp only [checkBindMinUses, List.all_eq_true] at h
  have hlt : j < bs.length := (List.getElem?_eq_some_iff.mp hj).1
  have h1 := h j (List.mem_range.mpr hlt)
  simp only [hj] at h1
  exact checkBindMinUse_sound h1 hlin

/-- F7 static guarantee: exact-linear (`UseClass.linear` = `[1,1]`) locals are NEVER discarded
    (used at least once on every path, including across all branches of `case`). -/
theorem linear_never_discarded {ctx : Ctx} {fuel : Nat} {Γ : TEnv} {tm : Tm}
    (h : checkVarUses ctx fuel Γ tm = true)
    {i : Nat} {t : FTy} (hi : Γ[i]? = some t)
    (hlin : ctx.useOf fuel t = .linear) :
    1 ≤ minUsesTm i tm ∧ maxUsesTm i tm ≤ 1 := by
  simp only [checkVarUses, List.all_eq_true] at h
  have hlt : i < Γ.length := (List.getElem?_eq_some_iff.mp hi).1
  have h1 := h i (List.mem_range.mpr hlt)
  simp only [hi, hlin, UseClass.mayCopy, UseClass.mustUse, Bool.false_or, Bool.not_true,
    Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.2, h1.1⟩

/-- Every local variable `i < env.length` in a `checkVarMaxUses`-accepted term satisfies
    `maxUsesTm i tm * occVal cid (env.getD i .unit) ≤ occVal cid (env.getD i .unit)`. -/
theorem maxUses_mul_occVal_le {ctx : Ctx} {S : StoreTy} {fuel : Nat}
    (hctx : ctx.Ok) (huse : ctx.OneShotUseOk fuel) (hS : S.OneShotConts)
    {env : Env} {Γ : TEnv} {tm : Tm}
    (henv : HasVals ctx S env Γ) (hvar : checkVarMaxUses ctx fuel Γ tm = true)
    (cid : Nat) :
    ∀ i < env.length, maxUsesTm i tm * occVal cid (env.getD i .unit) ≤ occVal cid (env.getD i .unit) := by
  intro i hi
  have hltΓ : i < Γ.length := henv.length_eq ▸ hi
  cases ht : Γ[i]? with
  | none => exact absurd (List.getElem?_eq_none_iff.mp ht) (Nat.not_le.mpr hltΓ)
  | some t =>
    obtain ⟨v, hv, hvt⟩ := henv.getElem? ht
    have hget : env.getD i .unit = v := by simp [List.getD_eq_getElem?_getD, hv]
    rw [hget]
    cases hu : ctx.useOf fuel t with
    | dup =>
      rw [hvt.occVal_zero_of_dup hctx huse hS hu cid]
      simp
    | affine | linear =>
      have hnotCopy : (ctx.useOf fuel t).mayCopy = false := by rw [hu]; rfl
      have hmax := checkVarMaxUses_max hvar ht hnotCopy
      exact Nat.le_trans (Nat.mul_le_mul_right _ hmax) (by simp)

/-! ## `ContUnique` Runtime Invariant (Eliminating `Fault.contUsed`, F3 & F8) -/

/-- The core Phase-2A runtime invariant:
    every continuation ID `cid` occurring in live reachable machine state appears at most once
    and is currently live (`some (some seg)`) in `s.store.conts`. -/
structure ContUnique (s : Core.State) : Prop where
  atMostOne : ∀ cid, liveStateOcc cid s ≤ 1
  live : ∀ cid, 0 < liveStateOcc cid s → ∃ seg, s.store.conts[cid]? = some (some seg)

/-- `ContUnique` holds trivially for `Core.init p`. -/
theorem contUnique_init (p : Core.Program) : ContUnique (Core.init p) := by
  have hzero : ∀ cid, liveStateOcc cid (Core.init p) = 0 := by
    intro cid
    simp [liveStateOcc, Core.init, liveEnvOcc, sumWeighted, liveStackOcc, liveContsOcc, occCells, occCellsList]
  exact ⟨fun cid => by rw [hzero cid]; exact Nat.zero_le 1,
         fun cid h => by rw [hzero cid] at h; cases h⟩

/-- Helper: if `takeCont cs cid = none`, then `cs[cid]? ≠ some (some seg)`. -/
theorem takeCont_none_getElem? :
    ∀ {cs : Conts Frame} {cid : Nat} {seg : List Frame},
      takeCont cs cid = none → cs[cid]? = some (some seg) → False
  | [], _, _, _, hget => by simp at hget
  | none :: _, 0, _, _, hget => by simp at hget
  | some _ :: _, 0, _, htake, _ => by simp [takeCont] at htake
  | _ :: cs, cid + 1, seg, htake, hget => by
    simp only [takeCont] at htake
    cases ht : takeCont cs cid with
    | some _ => simp [ht] at htake
    | none =>
      simp only [List.getElem?_cons_succ] at hget
      exact takeCont_none_getElem? ht hget

/-- Helper: any live `.cont id` evaluated from `a.eval s.env` with `varCountAtom` counted in `maxUsesTm`
    has `0 < liveStateOcc id s`, hence `takeCont s.store.conts id ≠ none`! -/
theorem contUnique_atom_live {s : Core.State} {a : Atom} {id : Nat}
    (hu : ContUnique s)
    (ha : a.eval s.env = some (.cont id))
    (hcount : ∀ i < s.env.length, varCountAtom i a ≤ maxUsesTm i s.tm) :
    takeCont s.store.conts id ≠ none := by
  have h1 : 1 ≤ sumWeighted id s.env (fun i => varCountAtom i a) := by
    have := occVal_evalAtom_le id ha
    simpa [occVal] using this
  have h2 : sumWeighted id s.env (fun i => varCountAtom i a) ≤ liveEnvOcc id s.env s.tm :=
    sumWeighted_mono id s.env hcount
  have hpos : 0 < liveStateOcc id s := by
    unfold liveStateOcc; omega
  obtain ⟨seg, hseg⟩ := hu.live id hpos
  intro hnone
  exact takeCont_none_getElem? hnone hseg

/-- Helper: for every term form with an active continuation callee `activeContCallee tm = some f`,
    `varCountAtom i f ≤ maxUsesTm i tm`. -/
theorem activeContCallee_varCount_le {tm : Tm} {f : Atom}
    (h : activeContCallee tm = some f) (i : Nat) :
    varCountAtom i f ≤ maxUsesTm i tm := by
  cases tm <;> simp [activeContCallee] at h
  all_goals subst h; simp [maxUsesTm]; try omega

/-- **Key Elimination Lemma (F3 & F8):**
    Whenever a state satisfies `ContUnique s`, `takeCont s.store.conts id` NEVER returns `none`
    for any continuation ID `id` referenced by `s.tm` (in `call`, `tail`, `label`, `labelTail`,
    `cell`, `cellTail`, `lend`, or `cancel`).
    In other words: **`ContUnique` completely eliminates `Fault.contUsed`!** -/
theorem contUnique_no_contUsed_atom {s : Core.State} {id : Nat}
    (hu : ContUnique s)
    (href : ∃ a : Atom, a.eval s.env = some (.cont id) ∧
      ∀ i < s.env.length, varCountAtom i a ≤ maxUsesTm i s.tm) :
    takeCont s.store.conts id ≠ none := by
  rcases href with ⟨a, ha, hcount⟩
  exact contUnique_atom_live hu ha hcount

/-- Direct elimination of the tightened `Fault.contUsed` constructor under `ContUnique s`. -/
theorem contUnique_no_contUsed {s : Core.State} {f : Atom} {id : Nat}
    (hu : ContUnique s)
    (hcal : activeContCallee s.tm = some f)
    (heval : f.eval s.env = some (.cont id))
    (hnone : takeCont s.store.conts id = none) : False :=
  contUnique_atom_live hu heval (fun i _ => activeContCallee_varCount_le hcal i) hnone

/-- Exact conservation of continuation occurrences under `swap` (`part` + `putPart`). -/
theorem occVal_part_putPart_eq (cid : Nat) :
    ∀ {path : List PathStep} {v old w v' : Value},
      v.part path = some old →
      v.putPart path w = some v' →
      occVal cid v' + occVal cid old = occVal cid v + occVal cid w
  | [], _, _, _, _, hp, hput => by
    simp [Value.part] at hp; subst hp
    simp [Value.putPart] at hput; subst hput
    exact Nat.add_comm _ _
  | s :: path, v, old, w, v', hp, hput => by
    cases v with
    | data tag vs =>
      simp only [Value.part] at hp
      simp only [Value.putPart] at hput
      cases hfits : s.fits tag with
      | false => simp only [hfits] at hp; cases hp
      | true =>
        cases hf : vs[s.field]? with
        | none => simp only [hfits, hf] at hp; cases hp
        | some fv =>
          simp only [hfits, hf] at hp hput
          cases hpf : fv.putPart path w with
          | none => simp only [hpf] at hput; cases hput
          | some fv' =>
            simp only [hpf, Option.some.injEq] at hput; subst hput
            simp only [occVal]
            have ih := occVal_part_putPart_eq cid hp hpf
            have hset : ∀ {xs : List Value} {k : Nat} {x y : Value},
                xs[k]? = some x →
                occVals cid (xs.set k y) + occVal cid x = occVals cid xs + occVal cid y := by
              intro xs
              induction xs with
              | nil => intro k x y hx; simp at hx
              | cons z zs ihs =>
                intro k x y hx
                cases k with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
                  subst hx; simp [occVals]; omega
                | succ k =>
                  simp only [List.getElem?_cons_succ] at hx
                  simp only [List.set_cons_succ, occVals]
                  have := ihs (y := y) hx
                  omega
            have heq := hset (y := fv') hf
            omega
    | int _ | clo _ _ | cont _ | label _ | ref _ _ _ => simp [Value.part] at hp

theorem takeCont_getElem?_ne :
    ∀ {cs cs' : Conts Frame} {id k : Nat} {seg : List Frame},
      takeCont cs id = some (seg, cs') →
      k ≠ id →
      cs'[k]? = cs[k]?
  | [], _, _, _, _, h, _ => by simp [takeCont] at h
  | none :: _, _, 0, _, _, h, _ => by simp [takeCont] at h
  | some s :: cs, cs', 0, k, seg, h, hne => by
    simp only [takeCont, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    cases k with
    | zero => exact absurd rfl hne
    | succ k' => rfl
  | c :: cs, cs', id + 1, k, seg, h, hne => by
    simp only [takeCont] at h
    cases ht : takeCont cs id with
    | none => simp [ht] at h
    | some res =>
      rcases res with ⟨s, rest⟩
      simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [List.getElem?_cons_succ]
        exact takeCont_getElem?_ne ht (fun heq => hne (by omega))

theorem takeCont_getElem?_self :
    ∀ {cs cs' : Conts Frame} {id : Nat} {seg : List Frame},
      takeCont cs id = some (seg, cs') →
      cs[id]? = some (some seg)
  | [], _, _, _, h => by simp [takeCont] at h
  | none :: _, _, 0, _, h => by simp [takeCont] at h
  | some s :: cs, cs', 0, seg, h => by
    simp only [takeCont, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | _ :: cs, cs', id + 1, seg, h => by
    simp only [takeCont] at h
    cases ht : takeCont cs id with
    | none => simp [ht] at h
    | some res =>
      rcases res with ⟨s, rest⟩
      simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [List.getElem?_cons_succ]
      exact takeCont_getElem?_self ht

/-! ## Runtime usage well-formedness (`StateUseOk`) and Preservation of `ContUnique` -/

/-- A stack satisfies `StackUseOk` if every suspended `.call ρ body` and `.loop _ _ ρ body` frame
    obeys `checkUseTm` on its body (and `checkVarUses` on its environment). -/
inductive StackUseOk (ctx : Ctx) (fuel : Nat) (S : StoreTy) : List Frame → Prop where
  | nil : StackUseOk ctx fuel S []
  | call {ρ : Env} {Γ : TEnv} {body : Tm} {t : FTy} {rest : List Frame} :
      HasVals ctx S ρ Γ →
      checkUseTm ctx fuel (Γ ++ [t]) body = true →
      StackUseOk ctx fuel S rest →
      StackUseOk ctx fuel S (.call ρ body :: rest)
  | handler {id : Nat} {h : Handler} {rest : List Frame} :
      StackUseOk ctx fuel S rest →
      StackUseOk ctx fuel S (.handler id h :: rest)
  | label {id : Nat} {rest : List Frame} :
      StackUseOk ctx fuel S rest →
      StackUseOk ctx fuel S (.label id :: rest)
  | guard {fn : Nat} {caps : List Value} {rest : List Frame} :
      StackUseOk ctx fuel S rest →
      StackUseOk ctx fuel S (.guard fn caps :: rest)
  | cell {a : Nat} {rest : List Frame} :
      StackUseOk ctx fuel S rest →
      StackUseOk ctx fuel S (.cell a :: rest)
  | lend {uniq : Bool} {a b : Nat} {rest : List Frame} :
      StackUseOk ctx fuel S rest →
      StackUseOk ctx fuel S (.lend uniq a b :: rest)
  | yield {v : Value} {rest : List Frame} :
      StackUseOk ctx fuel S rest →
      StackUseOk ctx fuel S (.yield v :: rest)
  | exit {target : Target} {after : After} {rest : List Frame} :
      StackUseOk ctx fuel S rest →
      StackUseOk ctx fuel S (.exit target after :: rest)
  | loop {id : Nat} {h : Handler} {ρ : Env} {Γ : TEnv} {body : Tm} {rest : List Frame} :
      HasVals ctx S ρ Γ →
      checkUseTm ctx fuel Γ body = true →
      (∀ cid, occVals cid h.caps = 0 ∧ liveEnvOcc cid ρ body = 0) →
      StackUseOk ctx fuel S rest →
      StackUseOk ctx fuel S (.loop id h ρ body :: rest)

theorem StackUseOk.mono {ctx : Ctx} {fuel : Nat} {S S' : StoreTy} (hext : S.Extends S') :
    ∀ {st : List Frame}, StackUseOk ctx fuel S st → StackUseOk ctx fuel S' st
  | _, .nil => .nil
  | _, .call hρ hb hst => .call (hρ.mono hext) hb (hst.mono hext)
  | _, .handler hst => .handler (hst.mono hext)
  | _, .label hst => .label (hst.mono hext)
  | _, .guard hst => .guard (hst.mono hext)
  | _, .cell hst => .cell (hst.mono hext)
  | _, .lend hst => .lend (hst.mono hext)
  | _, .yield hst => .yield (hst.mono hext)
  | _, .exit hst => .exit (hst.mono hext)
  | _, .loop hρ hb hz hst => .loop (hρ.mono hext) hb hz (hst.mono hext)

theorem StackUseOk.append {ctx : Ctx} {fuel : Nat} {S : StoreTy} :
    ∀ {s1 s2 : List Frame},
      StackUseOk ctx fuel S s1 → StackUseOk ctx fuel S s2 → StackUseOk ctx fuel S (s1 ++ s2)
  | _, _, .nil, h2 => h2
  | _, _, .call hρ hb h1, h2 => .call hρ hb (h1.append h2)
  | _, _, .handler h1, h2 => .handler (h1.append h2)
  | _, _, .label h1, h2 => .label (h1.append h2)
  | _, _, .guard h1, h2 => .guard (h1.append h2)
  | _, _, .cell h1, h2 => .cell (h1.append h2)
  | _, _, .lend h1, h2 => .lend (h1.append h2)
  | _, _, .yield h1, h2 => .yield (h1.append h2)
  | _, _, .exit h1, h2 => .exit (h1.append h2)
  | _, _, .loop hρ hb hz h1, h2 => .loop hρ hb hz (h1.append h2)

/-- Helper: `checkUseTm` implies `checkVarMaxUses` at the root term. -/
theorem checkUseTm_varUses {ctx : Ctx} {fuel : Nat} {Γ : TEnv} {tm : Tm}
    (h : checkUseTm ctx fuel Γ tm = true) : checkVarMaxUses ctx fuel Γ tm = true := by
  cases tm with
  | ret _ | tail _ _ | raise _ _ | labelTail _ | guardTail _ _ | cellTail _ _ | cellTailL _ _ _ =>
    simpa [checkUseTm] using h
  | let_ _ _ | call _ _ _ | handle _ _ _ _ _ | handleTail _ _ _ _ | perform _ _ _ | label _ _
  | guard _ _ _ | cancel _ _ | cell _ _ _ | cellL _ _ _ _ | lend _ _ _ _ _ _ | mem _ _ _ | host _ _ _
  | case _ _ _ | caseTail _ _ | «repeat» _ _ _ _ =>
    simp only [checkUseTm, Bool.and_eq_true] at h
    exact h.1

/-! ## LeakFix4 & CancelOnDrop Static Guarantees -/

/-- **LeakFix4 #1 static guarantee (`mem_load_requires_dup`):**
    Loading/copying a value out of `&T` or `&mut T` via `Tm.mem .load [a] body` is ONLY
    accepted by `checkUseTm` when the referent's `UseClass` is `.dup`.
    In particular, NO affine (`[0, 1]`) or linear (`[1, 1]`) callable, heap-env closure,
    one-shot resumption, or `Drop` type can ever be copied out of a reference. -/
theorem mem_load_requires_dup {ctx : Ctx} {fuel : Nat} {Γ : TEnv}
    {a : Atom} {body : Tm} {u : Bool} {rg : Rgn} {inner : FTy}
    (huse : checkUseTm ctx fuel Γ (.mem .load [a] body) = true)
    (href : inferAtom Γ a = some (.ref u rg inner)) :
    ctx.useOf fuel inner = .dup := by
  simp only [checkUseTm, inferSafeMem, href, Bool.and_eq_true] at huse
  cases hu : ctx.useOf fuel inner with
  | dup => rfl
  | affine | linear =>
    have hcopy := huse.2.1.1
    rw [hu] at hcopy
    simp [UseClass.mayCopy] at hcopy

/-- Helper: extract per-clause non-drop, pattern typing, and linear-binding guarantees from
    `checkUseCaseClauses`. -/
theorem checkUseCaseClauses_mem {ctx : Ctx} {fuel : Nat} {Γ : TEnv} {argTys : List FTy} :
    ∀ {clauses : List Clause} {c : Clause},
      checkUseCaseClauses ctx fuel Γ argTys clauses = true →
      c ∈ clauses →
      checkPatsNoLinearDrop ctx fuel c.pats argTys = true ∧
      ∃ bs, checkPats ctx c.pats argTys = some bs ∧
        checkBindMinUses ctx fuel Γ.length bs c.body = true ∧
        checkUseTm ctx fuel (Γ ++ bs) c.body = true
  | [], _, _, h => nomatch h
  | ⟨pats, cbody, lays, plain, spots⟩ :: cs, c, hcu, hmem => by
    simp only [checkUseCaseClauses, Bool.and_eq_true] at hcu
    cases hmem with
    | head =>
      cases hcp : checkPats ctx pats argTys with
      | none => simp only [hcp] at hcu; cases hcu.1.2
      | some bs =>
        simp only [hcp, Bool.and_eq_true] at hcu
        exact ⟨hcu.1.1, bs, rfl, hcu.1.2.1, hcu.1.2.2⟩
    | tail _ hmem' =>
      exact checkUseCaseClauses_mem hcu.2 hmem'

/-- **LeakFix4 #2 static guarantee (`case_clause_no_linear_leak`):**
    Whenever `checkUseTm` accepts either `Tm.case args clauses body` or `Tm.caseTail args clauses`
    (with `inferAtoms Γ args = some argTys`), then for EVERY clause `c ∈ clauses`:
    1. No `.wild` pattern in `c.pats` silently discards a `UseClass.linear` scrutinee or field
       (`checkPatsNoLinearDrop ctx fuel c.pats argTys = true`).
    2. `checkPats ctx c.pats argTys = some bs` and every `UseClass.linear` pattern binding
       `bs[j]? = some t` MUST be consumed on every path of `c.body`
       (`1 ≤ minUsesTm (Γ.length + j) c.body ∧ maxUsesTm (Γ.length + j) c.body ≤ 1`).
    3. Every outer variable `i` required to be used by `tm` (`1 ≤ minUsesTm i tm`, e.g. any
       outer `UseClass.linear` binding) that is not consumed in `args` or the continuation `body`
       MUST be consumed on EVERY clause path (`1 ≤ minUsesTm i c.body`). -/
theorem case_clause_no_linear_leak {ctx : Ctx} {fuel : Nat} {Γ : TEnv}
    {args : List Atom} {clauses : List Clause} {argTys : List FTy} {tm : Tm}
    (htm : tm = .caseTail args clauses ∨ ∃ body, tm = .case args clauses body)
    (huse : checkUseTm ctx fuel Γ tm = true)
    (hargs : inferAtoms Γ args = some argTys) :
    ∀ c ∈ clauses,
      checkPatsNoLinearDrop ctx fuel c.pats argTys = true ∧
      (∃ bs, checkPats ctx c.pats argTys = some bs ∧
        ∀ j t, bs[j]? = some t → ctx.useOf fuel t = .linear →
          1 ≤ minUsesTm (Γ.length + j) c.body ∧ maxUsesTm (Γ.length + j) c.body ≤ 1) ∧
      (∀ i, 1 ≤ minUsesTm i tm → varCountAtoms i args = 0 →
        (∀ body, tm = .case args clauses body → minUsesTm i body = 0) →
        1 ≤ minUsesTm i c.body) := by
  have hclauses : checkUseCaseClauses ctx fuel Γ argTys clauses = true := by
    rcases htm with rfl | ⟨body, rfl⟩
    · simp only [checkUseTm, hargs, Bool.and_eq_true] at huse
      exact huse.2
    · simp only [checkUseTm, hargs, Bool.and_eq_true] at huse
      exact huse.2.1.1
  intro c hc
  obtain ⟨hnodrop, bs, hcp, hmin, hcbUse⟩ := checkUseCaseClauses_mem hclauses hc
  refine ⟨hnodrop, ⟨bs, hcp, fun j t hj hlin => ?_⟩, fun i hminTm hargs0 hbody0 => ?_⟩
  · refine ⟨checkBindMinUses_sound hmin hj hlin, ?_⟩
    have hmaxAll := checkUseTm_varUses hcbUse
    have hidx : (Γ ++ bs)[Γ.length + j]? = some t := by
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hj
    have hnotCopy : (ctx.useOf fuel t).mayCopy = false := by rw [hlin]; rfl
    exact checkVarMaxUses_max hmaxAll hidx hnotCopy
  · have hminCl : 1 ≤ minUsesClauses i clauses := by
      rcases htm with rfl | ⟨body, rfl⟩
      · simp only [minUsesTm, hargs0, Nat.zero_add] at hminTm
        exact hminTm
      · have hb0 := hbody0 body rfl
        simp only [minUsesTm, hargs0, hb0, Nat.zero_add, Nat.add_zero] at hminTm
        exact hminTm
    exact Nat.le_trans hminCl (minUsesClauses_le_mem hc)

/-- **CancelOnDrop / spec §10.6 static guarantee (`cancel_requires_mayDrop`):**
    `Tm.cancel k body` is ONLY accepted by `checkUseTm` when `(ctx.useOf fuel kt).mayDrop = true`
    (equivalently, `ctx.useOf fuel kt ≠ .linear`).
    - A `[0, 1]` (`UseClass.affine`) resumption MAY be canceled via `Tm.cancel` (running its
      cleanups and consuming its one-shot budget via `varCountAtom i k` in `maxUsesTm`, matching
      `CancelOnDrop` zero-orphaned-resumptions).
    - A `[1, 1]` (`UseClass.linear`) resumption CANNOT be canceled — it MUST be resumed! -/
theorem cancel_requires_mayDrop {ctx : Ctx} {fuel : Nat} {Γ : TEnv}
    {k : Atom} {body : Tm} {kt : FTy}
    (huse : checkUseTm ctx fuel Γ (.cancel k body) = true)
    (hk : inferAtom Γ k = some kt) :
    (ctx.useOf fuel kt).mayDrop = true ∧ ctx.useOf fuel kt ≠ .linear := by
  simp only [checkUseTm, hk, Bool.and_eq_true] at huse
  refine ⟨huse.2.1, ?_⟩
  intro hlin
  have hm := huse.2.1
  rw [hlin] at hm
  simp [UseClass.mayDrop] at hm

/-- **CancelOnDrop effect-containment guarantee (`cancel_requires_handled_effects`):**
    `Tm.cancel k body` is ONLY accepted by `checkTm` at effect row `eff` when every effect in
    the canceled resumption's effect row `keff` is handled/present in `eff` (`Row.le keff eff`).
    Thus canceling a `[0, 1]` resumption can NEVER escape the handler scope for its effects. -/
theorem cancel_requires_handled_effects {ctx : Ctx} {Γ : TEnv}
    {k : Atom} {body : Tm} {ret : FTy} {eff : Row}
    {ps : List FTy} {r : FTy} {keff : Row} {u : UseClass} {ts : Bool}
    (hchk : checkTm ctx Γ (.cancel k body) ret eff = true)
    (hk : inferAtom Γ k = some (.fn ps r keff u ts)) :
    Row.le keff eff := by
  simp only [checkTm, hk, Bool.and_eq_true] at hchk
  exact (Row.leBool_iff keff eff).mp hchk.1

mutual

private theorem patNoBind_matchVal :
    ∀ {pat : Pat} {v : Value} {xs : List Value},
      patBinds pat = false → pat.matchVal v = some xs → xs = []
  | .wild, _, _, _, h => by simp [Pat.matchVal] at h; exact h
  | .bind, _, _, hnb, _ => by simp [patBinds] at hnb
  | .int _, .int _, _, _, h => by
      simp only [Pat.matchVal] at h; split at h <;> simp_all
  | .int _, .data _ _, _, _, h | .int _, .clo _ _, _, _, h
  | .int _, .cont _, _, _, h | .int _, .label _, _, _, h
  | .int _, .ref _ _ _, _, _, h => by simp [Pat.matchVal] at h
  | .ctor _ ps, .data _ vs', _, hnb, h => by
      simp only [Pat.matchVal] at h
      split at h
      · have hmemF : ∀ q ∈ ps, patBinds q = false := by
          have hgen : ∀ (qs : List Pat), patsBind qs = false → ∀ q ∈ qs, patBinds q = false := by
            intro qs
            induction qs with
            | nil => intro _ _ hm; nomatch hm
            | cons q0 qs0 ihq =>
              intro hb q hm
              simp only [patsBind, Bool.or_eq_false_iff] at hb
              cases hm with
              | head => exact hb.1
              | tail _ hm' => exact ihq hb.2 q hm'
          exact hgen ps (by simpa [patBinds] using hnb)
        exact patsNoBind_matchVals hmemF h
      · cases h
  | .ctor _ _, .int _, _, _, h | .ctor _ _, .clo _ _, _, _, h
  | .ctor _ _, .cont _, _, _, h | .ctor _ _, .label _, _, _, h
  | .ctor _ _, .ref _ _ _, _, _, h => by simp [Pat.matchVal] at h

private theorem patsNoBind_matchVals :
    ∀ {qs : List Pat} {us out : List Value},
      (∀ q ∈ qs, patBinds q = false) → Pat.matchVals qs us = some out → out = []
  | [], [], _, _, h => by simp [Pat.matchVals] at h; exact h
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [Pat.matchVals] at h
  | q :: qs', u :: us', _, hnb, h => by
      simp only [Pat.matchVals] at h
      cases h1 : q.matchVal u with
      | none => simp only [h1] at h; cases h
      | some r1 =>
        cases h2 : Pat.matchVals qs' us' with
        | none => simp only [h1, h2] at h; cases h
        | some r2 =>
          simp only [h1, h2, Option.some.injEq] at h
          have hr1 := patNoBind_matchVal (hnb q (List.Mem.head _)) h1
          have hr2 := patsNoBind_matchVals (fun q' hq' => hnb q' (List.Mem.tail _ hq')) h2
          subst hr1; subst hr2; simpa using h.symm

end

/-- Core monotonicity inequality for function invocation:
    when a function `F` passes `checkUseFnClauses`, invoking it with `(vs, caps)` produces
    an environment whose live occurrence count is bounded by `occVals cid vs + occVals cid caps`. -/
theorem invoke_liveEnvOcc_le {ctx : Ctx} {fuel : Nat} {S : StoreTy} {p : Core.Program}
    (hctx : ctx.Ok) (huse : ctx.OneShotUseOk fuel) (hS : S.OneShotConts)
    {fn : Nat} {F : Core.Fn} {sig : FnSig} {caps vs : List Value} {body : Tm} {ρ : Env}
    (hfn : ctx.fn? fn = some sig)
    (hpfn : p.fns[fn]? = some F)
    (hFuse : checkUseFnClauses ctx fuel sig F.clauses = true)
    (hFty : HasFn ctx F sig)
    (hcaps : HasVals ctx S caps sig.caps)
    (hvs : HasVals ctx S vs sig.params)
    (hinv : invoke p fn caps vs = some (body, ρ)) :
    (∃ bs, HasVals ctx S ρ (sig.params ++ sig.caps ++ bs) ∧
      checkUseTm ctx fuel (sig.params ++ sig.caps ++ bs) body = true) ∧
    ∀ cid, liveEnvOcc cid ρ body ≤ occVals cid vs + occVals cid caps := by
  have _ := hfn
  simp only [invoke, hpfn] at hinv
  cases hsel : selectClause F.clauses vs with
  | none => simp only [hsel] at hinv; cases hinv
  | some res =>
    rcases res with ⟨b, ws⟩
    simp only [hsel, Option.some.injEq, Prod.mk.injEq] at hinv
    rcases hinv with ⟨hbeq, hρeq⟩
    rw [hbeq] at hsel; subst hρeq
    -- Direct induction on `F.clauses`
    have hclause : ∀ (cs : List Clause),
        HasFnClauses ctx sig cs →
        checkUseFnClauses ctx fuel sig cs = true →
        selectClause cs vs = some (body, ws) →
        ∃ c bs, c ∈ cs ∧ Pat.matchVals c.pats vs = some ws ∧ HasVals ctx S ws bs ∧
          checkUseTm ctx fuel (sig.params ++ sig.caps ++ bs) body = true ∧
          (∀ j < sig.params.length,
            match sig.params[j]?, c.pats[j]? with
            | some pt, some pat =>
              (ctx.useOf fuel pt).mayCopy = true ∨ patBinds pat = false ∨ maxUsesTm j body = 0
            | _, _ => True) := by
      intro cs hcs hcu hsc
      induction cs with
      | nil => simp [selectClause] at hsc
      | cons c rest ih =>
        cases hcs with
        | cons hp _ hrest =>
          simp only [checkUseFnClauses, Bool.and_eq_true] at hcu
          rcases hcu with ⟨⟨⟨⟨⟨hnoA, _⟩, _⟩, _⟩, hbok⟩, hcuRest⟩
          simp only [selectClause] at hsc
          split at hsc
          · cases hm : Pat.matchVals c.pats vs with
            | some ws' =>
              simp only [hm, Option.some.injEq, Prod.mk.injEq] at hsc
              rcases hsc with ⟨rfl, rfl⟩
              cases hcp : checkPats ctx c.pats sig.params with
              | none => simp [hcp] at hbok
              | some bs =>
                simp only [hcp, Bool.and_eq_true] at hbok
                have hpatSound := checkPats_sound hcp
                refine ⟨c, bs, List.Mem.head _, hm, pats_match_ok hctx hpatSound hvs hm, hbok.2, ?_⟩
                intro j hj
                simp only [List.all_eq_true] at hnoA
                have h1 := hnoA j (List.mem_range.mpr hj)
                cases hpt : sig.params[j]? with
                | none => trivial
                | some pt =>
                  cases hpat : c.pats[j]? with
                  | none => trivial
                  | some pat =>
                    simp only [hpt, hpat, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h1
                    rcases h1 with (h1a | h1b) | h1c
                    · exact Or.inl h1a
                    · exact Or.inr (Or.inl h1b)
                    · exact Or.inr (Or.inr h1c)
            | none =>
              simp only [hm] at hsc
              obtain ⟨c', bs, hmem, hm', hws', hb', ha'⟩ := ih hrest hcuRest hsc
              exact ⟨c', bs, List.Mem.tail _ hmem, hm', hws', hb', ha'⟩
          · cases hsc
    obtain ⟨c, bs, _, hm, hws, hbodyUse, hnoAlias⟩ := hclause F.clauses hFty.clauses hFuse hsel
    have hρTy : HasVals ctx S (vs ++ caps ++ ws) (sig.params ++ sig.caps ++ bs) :=
      (hvs.append hcaps).append hws
    refine ⟨⟨bs, hρTy, hbodyUse⟩, fun cid => ?_⟩
    have hvar := checkUseTm_varUses hbodyUse
    -- Split `liveEnvOcc cid (vs ++ caps ++ ws) body` cleanly via `maxUses_mul_occVal_le`
    -- For each arg `j < vs.length`, either `patBinds c.pats[j] = false` (contributes 0 to `ws`)
    -- OR `maxUsesTm j body = 0` (contributes 0 to `vs`), OR `sig.params[j]` is `dup` (occVal = 0).
    have hboundAll := maxUses_mul_occVal_le hctx huse hS hρTy hvar cid
    -- Bound `(vs ++ caps ++ ws)` by separating `vs ++ caps` and `ws`:
    have hstep1 : sumWeighted cid ((vs ++ caps) ++ ws) (fun i => maxUsesTm i body) ≤
        sumWeighted cid (vs ++ caps) (fun i => maxUsesTm i body) + occVals cid ws := by
      apply sumWeighted_append_list
      intro j hj
      have hlt : (vs ++ caps).length + j < (vs ++ caps ++ ws).length := by simp; omega
      have hb := hboundAll ((vs ++ caps).length + j) hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hb
      simpa [List.getD_eq_getElem?_getD] using hb
    -- Combine `vs` (weighted) + `ws` ≤ `occVals cid vs` pointwise on index `j < vs.length`!
    have hvsWs : sumWeighted cid vs (fun i => maxUsesTm i body) + occVals cid ws ≤ occVals cid vs := by
      have hpair : ∀ (k : Nat) (ps : List Pat) (us : List Value) (ts : List FTy) (out : List Value),
          HasVals ctx S us ts →
          Pat.matchVals ps us = some out →
          (∀ j < us.length, maxUsesTm (k + j) body * occVal cid (us.getD j .unit) ≤ occVal cid (us.getD j .unit)) →
          (∀ j < ts.length,
            match ts[j]?, ps[j]? with
            | some pt, some pat =>
              (ctx.useOf fuel pt).mayCopy = true ∨ patBinds pat = false ∨ maxUsesTm (k + j) body = 0
            | _, _ => True) →
          sumWeighted cid us (fun j => maxUsesTm (k + j) body) + occVals cid out ≤ occVals cid us := by
        intro k ps
        induction ps generalizing k with
        | nil =>
          intro us ts out _ hm _ _
          cases us with
          | nil => simp [Pat.matchVals] at hm; subst hm; simp [sumWeighted, occVals]
          | cons _ _ => simp [Pat.matchVals] at hm
        | cons pat ps' ih =>
          intro us ts out hust hm hbd hna
          cases hust with
          | nil => simp [Pat.matchVals] at hm
          | cons hu0 hus =>
            rename_i u0 us' t0 ts'
            simp only [Pat.matchVals] at hm
            cases hm0 : pat.matchVal u0 with
            | none => simp [hm0] at hm
            | some w0 =>
              cases hms : Pat.matchVals ps' us' with
              | none => simp [hm0, hms] at hm
              | some ws' =>
                simp only [hm0, hms, Option.some.injEq] at hm
                subst hm
                rw [occVals_append, occVals_cons]
                -- Split `sumWeighted cid (u0 :: us')` into `k` and `k + 1 + j`
                have hsplitSum : sumWeighted cid (u0 :: us') (fun j => maxUsesTm (k + j) body) =
                    maxUsesTm k body * occVal cid u0 +
                    sumWeighted cid us' (fun j => maxUsesTm (k + 1 + j) body) := by
                  unfold sumWeighted
                  simp only [List.length_cons, List.range_succ_eq_map, List.foldl_cons, Nat.zero_add,
                    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
                  rw [foldl_add_shift _ (List.map Nat.succ (List.range us'.length)) (maxUsesTm (k + 0) body * occVal cid u0)]
                  simp only [Nat.add_zero, List.foldl_map]
                  congr 1
                  have hfn : ∀ (xs : List Nat) (init : Nat),
                      xs.foldl (fun acc x => acc + maxUsesTm (k + (x + 1)) body * occVal cid (us'[x]?.getD .unit)) init =
                      xs.foldl (fun acc x => acc + maxUsesTm (k + 1 + x) body * occVal cid (us'[x]?.getD .unit)) init := by
                    intro xs
                    induction xs with
                    | nil => intro _; rfl
                    | cons x xs' ihx =>
                      intro init
                      simp only [List.foldl_cons]
                      have heq : k + (x + 1) = k + 1 + x := by omega
                      rw [heq]; exact ihx _
                  exact hfn (List.range us'.length) 0
                rw [hsplitSum]
                have hhead : maxUsesTm k body * occVal cid u0 + occVals cid w0 ≤ occVal cid u0 := by
                  have h0 := hna 0 (by simp)
                  simp only [List.getElem?_cons_zero, Nat.add_zero] at h0
                  rcases h0 with hcopy | hnb | hzero
                  · have hdup : ctx.useOf fuel t0 = .dup := by
                      cases hu : ctx.useOf fuel t0 <;> simp [hu, UseClass.mayCopy] at hcopy ⊢
                    have hz := hu0.occVal_zero_of_dup hctx huse hS hdup cid
                    have hw0 := occVals_matchVal_le cid hm0
                    rw [hz] at hw0 ⊢; omega
                  · have hw0 := patNoBind_matchVal hnb hm0
                    subst hw0
                    have hb0 := hbd 0 (by simp)
                    simp only [Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
                      Option.getD_some, occVals] at hb0 ⊢
                    omega
                  · rw [hzero, Nat.zero_mul, Nat.zero_add]
                    exact occVals_matchVal_le cid hm0
                have htail := ih (k + 1) us' ts' ws' hus hms
                  (fun j hj => by
                    have hb := hbd (j + 1) (by simp; omega)
                    have heq : k + (j + 1) = k + 1 + j := by omega
                    simpa [heq, List.getD_eq_getElem?_getD] using hb)
                  (fun j hj => by
                    have h1 := hna (j + 1) (by simp; omega)
                    have heq : k + (j + 1) = k + 1 + j := by omega
                    simpa [heq] using h1)
                omega
      have hres := hpair 0 c.pats vs sig.params ws hvs hm
        (fun j hj => by
          have hb := hboundAll j (by simp; omega)
          have hlt1 : j < (vs ++ caps).length := by simp; omega
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1, List.getElem?_append_left hj] using hb)
        (fun j hj => by simpa using hnoAlias j hj)
      simpa using hres
    -- And `caps` contributes at most `occVals cid caps`:
    have hvsCaps : sumWeighted cid (vs ++ caps) (fun i => maxUsesTm i body) ≤
        sumWeighted cid vs (fun i => maxUsesTm i body) + occVals cid caps := by
      apply sumWeighted_append_list
      intro j hj
      have hlt : vs.length + j < (vs ++ caps ++ ws).length := by simp; omega
      have hlt1 : vs.length + j < (vs ++ caps).length := by simp; omega
      have hb := hboundAll (vs.length + j) hlt
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
        List.getElem?_append_left hj] using hb
    unfold liveEnvOcc
    omega

/-! ## Full Multi-Step `ContUnique` Preservation (`StateUseOk`, `contUnique_preserved`) -/

/-- Decidable check that a program satisfies BOTH Layer-1 typing (`checkProgram`) AND
    Layer-2A quantitative ownership / one-shot resumption / linear non-discard (`checkUseProgram`). -/
theorem checkUseProgram_implies_checkProgram {ctx : Ctx} {fuel : Nat} {p : Core.Program}
    (h : checkUseProgram ctx fuel p = true) :
    checkProgram ctx p = true ∧ ctx.OneShotUseOk fuel ∧ checkUseTm ctx fuel [] p.main = true := by
  simp only [checkUseProgram, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hchk, hos⟩, _⟩, hmain⟩
  exact ⟨hchk, checkOneShotCtx_sound hos, hmain⟩

/-- Bundled static well-formedness of a `checkUseProgram`-accepted program. -/
structure ProgramUseOk (ctx : Ctx) (fuel : Nat) (p : Core.Program) : Prop where
  prog : ProgramOk ctx p
  oneShot : ctx.OneShotUseOk fuel
  fnsCheck : ∀ i (hi : i < p.fns.size) (hi' : i < ctx.fns.size),
      checkFn ctx p.fns[i] ctx.fns[i] = true
  fnsUse : ∀ i (hi : i < p.fns.size) (hi' : i < ctx.fns.size),
      checkUseFnClauses ctx fuel ctx.fns[i] p.fns[i].clauses = true
  mainCheck : checkTm ctx [] p.main ctx.mainRet ctx.mainEff = true
  mainUse : checkUseTm ctx fuel [] p.main = true

theorem checkUseProgram_ok {ctx : Ctx} {fuel : Nat} {p : Core.Program}
    (h : checkUseProgram ctx fuel p = true) : ProgramUseOk ctx fuel p := by
  simp only [checkUseProgram, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hchk, hos⟩, hfnUse⟩, hmainUse⟩
  have hprog := checkProgram_sound hchk
  simp only [checkProgram, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨_, _⟩, hfnChk⟩, _⟩, hmainChk⟩
  refine ⟨hprog, checkOneShotCtx_sound hos, ?_, ?_, hmainChk, hmainUse⟩
  · intro i hi hi'
    have h1 := hfnChk i (List.mem_range.mpr hi)
    simp only [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi'] at h1
    exact h1
  · intro i hi hi'
    have h1 := hfnUse i (List.mem_range.mpr hi)
    simp only [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi'] at h1
    exact h1

/-- Continuation occurrence budget relative to `conts`:
    every continuation ID `cid` has budget ≤ 1, and any `cid` with positive budget is live in `conts`. -/
def ContBudget (conts : Conts Frame) (budget : Nat → Nat) : Prop :=
  (∀ cid, budget cid ≤ 1) ∧
  (∀ cid, 0 < budget cid → ∃ seg, conts[cid]? = some (some seg))

theorem contUnique_of_budget {s : Core.State} {budget : Nat → Nat}
    (hb : ContBudget s.store.conts budget)
    (hle : ∀ cid, liveStateOcc cid s ≤ budget cid) : ContUnique s :=
  ⟨fun cid => Nat.le_trans (hle cid) (hb.1 cid),
   fun cid hpos => hb.2 cid (Nat.lt_of_lt_of_le hpos (hle cid))⟩

theorem ContBudget.mono {conts : Conts Frame} {b1 b2 : Nat → Nat}
    (hb : ContBudget conts b2) (hle : ∀ cid, b1 cid ≤ b2 cid) : ContBudget conts b1 :=
  ⟨fun cid => Nat.le_trans (hle cid) (hb.1 cid),
   fun cid hpos => hb.2 cid (Nat.lt_of_lt_of_le hpos (hle cid))⟩

theorem ContBudget.of_takeCont {cs cs' : Conts Frame} {id : Nat} {seg : List Frame}
    {budget : Nat → Nat}
    (hb : ContBudget cs budget)
    (htake : takeCont cs id = some (seg, cs')) :
    ContBudget cs' (fun cid => if cid == id then 0 else budget cid) := by
  refine ⟨fun cid => ?_, fun cid hpos => ?_⟩
  · by_cases h : cid = id
    · subst h; simp
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]; exact hb.1 cid
  · by_cases h : cid = id
    · subst h; simp at hpos
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte] at hpos
      obtain ⟨s0, hs0⟩ := hb.2 cid hpos
      exact ⟨s0, (takeCont_getElem?_ne htake h).trans hs0⟩

theorem ContBudget.of_pushCont {cs : Conts Frame} {seg : List Frame} {budget : Nat → Nat}
    (hb : ContBudget cs budget) :
    ContBudget (cs ++ [some seg]) (fun cid => if cid == cs.length then 1 else budget cid) := by
  refine ⟨fun cid => ?_, fun cid hpos => ?_⟩
  · by_cases h : cid = cs.length
    · subst h; simp
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]; exact hb.1 cid
  · by_cases h : cid = cs.length
    · subst h; exact ⟨seg, by simp⟩
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte] at hpos
      obtain ⟨s0, hs0⟩ := hb.2 cid hpos
      have hlt : cid < cs.length := (List.getElem?_eq_some_iff.mp hs0).1
      exact ⟨s0, by rw [List.getElem?_append_left hlt]; exact hs0⟩

theorem ContBudget.at_length_zero {cs : Conts Frame} {budget : Nat → Nat}
    (hb : ContBudget cs budget) : budget cs.length = 0 := by
  cases h : budget cs.length with
  | zero => rfl
  | succ k =>
    obtain ⟨_, hget⟩ := hb.2 cs.length (by omega)
    simp at hget

/-- Combined Layer-1 typing + Layer-2A usage stack invariant. -/
inductive StackOkU (ctx : Ctx) (fuel : Nat) (S : StoreTy) :
    List Frame → FTy → Row → FTy → Row → Prop where
  | nil {t : FTy} {e1 e2 : Row} :
      Row.le e1 e2 →
      StackOkU ctx fuel S [] t e1 t e2
  | call {ρ : Env} {Γ : TEnv} {body : Tm} {stack : List Frame}
      {inTy midTy outTy : FTy} {inEff midEff outEff : Row} :
      Row.le inEff midEff →
      HasVals ctx S ρ Γ →
      checkTm ctx (Γ ++ [inTy]) body midTy midEff = true →
      checkUseTm ctx fuel (Γ ++ [inTy]) body = true →
      StackOkU ctx fuel S stack midTy midEff outTy outEff →
      StackOkU ctx fuel S (.call ρ body :: stack) inTy inEff outTy outEff
  | handler {id : Nat} {h : Handler} {stack : List Frame}
      {inTy hOut outTy : FTy} {inEff midEff outEff : Row} :
      HandlerOk ctx S h inTy hOut midEff →
      Row.le (Row.remove inEff (handledOps h)) midEff →
      (∀ cid, occVals cid h.caps = 0) →
      StackOkU ctx fuel S stack hOut midEff outTy outEff →
      StackOkU ctx fuel S (.handler id h :: stack) inTy inEff outTy outEff
  | label {id : Nat} {stack : List Frame}
      {inTy outTy : FTy} {inEff outEff : Row} :
      S.labels id = some inTy →
      StackOkU ctx fuel S stack inTy inEff outTy outEff →
      StackOkU ctx fuel S (.label id :: stack) inTy inEff outTy outEff
  | guard {fn : Nat} {caps : List Value} {sig : FnSig} {stack : List Frame}
      {inTy outTy : FTy} {inEff outEff : Row} :
      ctx.fn? fn = some sig →
      HasVals ctx S caps sig.caps →
      sig.params = [] →
      sig.eff = [] →
      StackOkU ctx fuel S stack inTy inEff outTy outEff →
      StackOkU ctx fuel S (.guard fn caps :: stack) inTy inEff outTy outEff
  | cell {a : Nat} {cellTy : FTy} {stack : List Frame}
      {inTy outTy : FTy} {inEff outEff : Row} :
      S.cells a = some cellTy →
      StackOkU ctx fuel S stack inTy inEff outTy outEff →
      StackOkU ctx fuel S (.cell a :: stack) inTy inEff outTy outEff
  | cellL {a : Nat} {l : Laid} {cellTy : FTy} {stack : List Frame}
      {inTy outTy : FTy} {inEff outEff : Row} :
      S.laid a = some (l, cellTy) →
      StackOkU ctx fuel S stack inTy inEff outTy outEff →
      StackOkU ctx fuel S (.cell a :: stack) inTy inEff outTy outEff
  | lend {uniq : Bool} {a b : Nat} {cellTy : FTy} {stack : List Frame}
      {inTy outTy : FTy} {inEff outEff : Row} :
      S.cells a = some cellTy →
      StackOkU ctx fuel S stack inTy inEff outTy outEff →
      StackOkU ctx fuel S (.lend uniq a b :: stack) inTy inEff outTy outEff
  | yield {v : Value} {anyTy vTy outTy : FTy} {stack : List Frame} {inEff outEff : Row} :
      HasVal ctx S v vTy →
      StackOkU ctx fuel S stack vTy inEff outTy outEff →
      StackOkU ctx fuel S (.yield v :: stack) anyTy inEff outTy outEff
  | exit {target : Target} {after : After} {anyTy sIn targetTy outTy : FTy}
      {stack above below : List Frame} {fr : Frame} {inEff sEff targetEff outEff : Row} :
      Row.le inEff [] →
      StackOkU ctx fuel S stack sIn sEff outTy outEff →
      stack = above ++ fr :: below →
      (∀ f ∈ above, f.isTarget target = false) →
      fr.isTarget target = true →
      AfterOk ctx S after targetTy targetEff →
      StackOkU ctx fuel S below targetTy targetEff outTy outEff →
      StackOkU ctx fuel S (.exit target after :: stack) anyTy inEff outTy outEff
  | loop {id : Nat} {h : Handler} {ρ : Env} {Γ : TEnv} {body : Tm} {stack : List Frame}
      {bodyRet hOut outTy : FTy} {inEff bodyEff midEff outEff : Row} :
      HandlerOk ctx S h bodyRet hOut midEff →
      Row.le (Row.remove inEff (handledOps h)) midEff →
      Row.le (Row.remove bodyEff (handledOps h)) midEff →
      HasVals ctx S ρ Γ →
      checkTm ctx Γ body bodyRet bodyEff = true →
      checkUseTm ctx fuel Γ body = true →
      (∀ cid, occVals cid h.caps = 0 ∧ liveEnvOcc cid ρ body = 0) →
      StackOkU ctx fuel S stack hOut midEff outTy outEff →
      StackOkU ctx fuel S (.loop id h ρ body :: stack) bodyRet inEff outTy outEff

theorem StackOkU.toStackOk {ctx : Ctx} {fuel : Nat} {S : StoreTy} :
    ∀ {st : List Frame} {inTy outTy : FTy} {inEff outEff : Row},
      StackOkU ctx fuel S st inTy inEff outTy outEff →
      StackOk ctx S st inTy inEff outTy outEff
  | _, _, _, _, _, .nil h => .nil h
  | _, _, _, _, _, .call hle hρ hchk _ hst => .call hle hρ (checkTm_sound hchk) hst.toStackOk
  | _, _, _, _, _, .handler hh hrow _ hst => .handler hh hrow hst.toStackOk
  | _, _, _, _, _, .label hl hst => .label hl hst.toStackOk
  | _, _, _, _, _, .guard hfn hc hp he hst => .guard hfn hc hp he hst.toStackOk
  | _, _, _, _, _, .cell hc hst => .cell hc hst.toStackOk
  | _, _, _, _, _, .cellL hl hst => .cellL hl hst.toStackOk
  | _, _, _, _, _, .lend hc hst => .lend hc hst.toStackOk
  | _, _, _, _, _, .yield hv hst => .yield hv hst.toStackOk
  | _, _, _, _, _, .exit hle hst hsp hno htar hafter hbelow =>
      .exit hle hst.toStackOk hsp hno htar hafter hbelow.toStackOk
  | _, _, _, _, _, .loop hh hr1 hr2 hρ hchk _ _ hst =>
      .loop hh hr1 hr2 hρ (checkTm_sound hchk) hst.toStackOk

theorem StackOkU.weakenEff {ctx : Ctx} {fuel : Nat} {S : StoreTy} :
    ∀ {st : List Frame} {inTy outTy : FTy} {e1 e2 outEff : Row},
      Row.le e1 e2 →
      StackOkU ctx fuel S st inTy e2 outTy outEff →
      StackOkU ctx fuel S st inTy e1 outTy outEff
  | _, _, _, _, _, _, hle, .nil h => .nil (Row.le_trans hle h)
  | _, _, _, _, _, _, hle, .call h hρ hchk huse hst => .call (Row.le_trans hle h) hρ hchk huse hst
  | _, _, _, _, _, _, hle, .handler hh hrow hzc hst =>
      .handler hh (fun op hop => by
        rw [Row.mem_remove] at hop
        exact hrow op (Row.mem_remove.mpr ⟨hle op hop.1, hop.2⟩)) hzc hst
  | _, _, _, _, _, _, hle, .label hl hst => .label hl (hst.weakenEff hle)
  | _, _, _, _, _, _, hle, .guard hfn hc hp he hst => .guard hfn hc hp he (hst.weakenEff hle)
  | _, _, _, _, _, _, hle, .cell hc hst => .cell hc (hst.weakenEff hle)
  | _, _, _, _, _, _, hle, .cellL hl hst => .cellL hl (hst.weakenEff hle)
  | _, _, _, _, _, _, hle, .lend hc hst => .lend hc (hst.weakenEff hle)
  | _, _, _, _, _, _, hle, .yield hv hst => .yield hv (hst.weakenEff hle)
  | _, _, _, _, _, _, hle, .exit h hst hsp hno htar hafter hbelow =>
      .exit (Row.le_trans hle h) hst hsp hno htar hafter hbelow
  | _, _, _, _, _, _, hle, .loop hh hr1 hr2 hρ hchk huse hz hst =>
      .loop hh (fun op hop => by
        rw [Row.mem_remove] at hop
        exact hr1 op (Row.mem_remove.mpr ⟨hle op hop.1, hop.2⟩)) hr2 hρ hchk huse hz hst

theorem StackOkU.mono {ctx : Ctx} {fuel : Nat} {S S' : StoreTy} (hext : S.Extends S') :
    ∀ {st : List Frame} {inTy outTy : FTy} {inEff outEff : Row},
      StackOkU ctx fuel S st inTy inEff outTy outEff →
      StackOkU ctx fuel S' st inTy inEff outTy outEff
  | _, _, _, _, _, .nil h => .nil h
  | _, _, _, _, _, .call hle hρ hchk huse hst => .call hle (hρ.mono hext) hchk huse (hst.mono hext)
  | _, _, _, _, _, .handler hh hrow hzc hst => .handler (hh.mono hext) hrow hzc (hst.mono hext)
  | _, _, _, _, _, .label hl hst => .label (hext.labels _ _ hl) (hst.mono hext)
  | _, _, _, _, _, .guard hfn hc hp he hst => .guard hfn (hc.mono hext) hp he (hst.mono hext)
  | _, _, _, _, _, .cell hc hst => .cell (hext.cells _ _ hc) (hst.mono hext)
  | _, _, _, _, _, .cellL hl hst => .cellL (hext.laid _ _ hl) (hst.mono hext)
  | _, _, _, _, _, .lend hc hst => .lend (hext.cells _ _ hc) (hst.mono hext)
  | _, _, _, _, _, .yield hv hst => .yield (hv.mono hext) (hst.mono hext)
  | _, _, _, _, _, .exit hle hst hsp hno htar hafter hbelow =>
      .exit hle (hst.mono hext) hsp hno htar (hafter.mono hext) (hbelow.mono hext)
  | _, _, _, _, _, .loop hh hr1 hr2 hρ hchk huse hz hst =>
      .loop (hh.mono hext) hr1 hr2 (hρ.mono hext) hchk huse hz (hst.mono hext)

theorem StackOkU.append {ctx : Ctx} {fuel : Nat} {S : StoreTy} :
    ∀ {seg st : List Frame} {inTy midTy outTy : FTy} {inEff midEff outEff : Row},
      StackOkU ctx fuel S seg inTy inEff midTy midEff →
      StackOkU ctx fuel S st midTy midEff outTy outEff →
      StackOkU ctx fuel S (seg ++ st) inTy inEff outTy outEff
  | _, _, _, _, _, _, _, _, .nil hle, hst => hst.weakenEff hle
  | _, _, _, _, _, _, _, _, .call hle hρ hchk huse hseg, hst =>
      .call hle hρ hchk huse (hseg.append hst)
  | _, _, _, _, _, _, _, _, .handler hh hrow hzc hseg, hst =>
      .handler hh hrow hzc (hseg.append hst)
  | _, _, _, _, _, _, _, _, .label hl hseg, hst =>
      .label hl (hseg.append hst)
  | _, _, _, _, _, _, _, _, .guard hfn hc hp he hseg, hst =>
      .guard hfn hc hp he (hseg.append hst)
  | _, _, _, _, _, _, _, _, .cell hc hseg, hst =>
      .cell hc (hseg.append hst)
  | _, _, _, _, _, _, _, _, .cellL hl hseg, hst =>
      .cellL hl (hseg.append hst)
  | _, _, _, _, _, _, _, _, .lend hc hseg, hst =>
      .lend hc (hseg.append hst)
  | _, _, _, _, _, _, _, _, .yield hv hseg, hst =>
      .yield hv (hseg.append hst)
  | _, _, _, _, _, _, _, _, .exit hle hseg hsp hno htar hafter hbelow, hst =>
      .exit hle (hseg.append hst) (by rw [hsp]; simp [List.append_assoc]) hno htar hafter (hbelow.append hst)
  | _, _, _, _, _, _, _, _, .loop hh hr1 hr2 hρ hchk huse hz hseg, hst =>
      .loop hh hr1 hr2 hρ hchk huse hz (hseg.append hst)

/-- Combined store invariant: Layer-1 `StoreOk`, `S.OneShotConts`, and `StackOkU` for every stored continuation. -/
structure StoreOkU (ctx : Ctx) (fuel : Nat) (S : StoreTy) (store : Store Frame) : Prop where
  base : StoreOk ctx S store
  oneShot : S.OneShotConts
  contsOkU : ∀ id seg, store.conts[id]? = some (some seg) →
      ∃ argTy retTy segEff eff u,
        S.conts id = some (argTy, retTy, eff, u) ∧
        StackOkU ctx fuel S seg argTy segEff retTy eff

theorem StoreOkU.bumpLabel {ctx : Ctx} {fuel : Nat} {S : StoreTy} {store : Store Frame}
    (h : StoreOkU ctx fuel S store) :
    StoreOkU ctx fuel S { store with labels := store.labels + 1 } :=
  ⟨h.base.bumpLabel, h.oneShot, h.contsOkU⟩

theorem StoreOkU.addLabelStore {ctx : Ctx} {fuel : Nat} {S : StoreTy} {store : Store Frame} {t : FTy}
    (h : StoreOkU ctx fuel S store) :
    S.Extends (S.addLabel store.labels t) ∧
    StoreOkU ctx fuel (S.addLabel store.labels t) { store with labels := store.labels + 1 } := by
  obtain ⟨hext, hbase⟩ := h.base.addLabelStore (t := t)
  refine ⟨hext, hbase, StoreTy.oneShotConts_addLabel h.oneShot, fun id seg hget => ?_⟩
  obtain ⟨argTy, retTy, segEff, eff, u, hcid, hseg⟩ := h.contsOkU id seg hget
  exact ⟨argTy, retTy, segEff, eff, u, hext.conts _ _ hcid, hseg.mono hext⟩

theorem StoreOkU.pushCont {ctx : Ctx} {fuel : Nat} {S : StoreTy} {store : Store Frame}
    {seg : List Frame} {argTy retTy : FTy} {segEff eff : Row} {u : UseClass}
    (h : StoreOkU ctx fuel S store)
    (hu : u.mayCopy = false)
    (hseg : StackOkU ctx fuel S seg argTy segEff retTy eff) :
    S.Extends (S.addCont store.conts.length (argTy, retTy, eff, u)) ∧
    StoreOkU ctx fuel (S.addCont store.conts.length (argTy, retTy, eff, u))
      { store with conts := store.conts ++ [some seg] } := by
  obtain ⟨hext, hbase⟩ := h.base.pushCont (u := u) hseg.toStackOk
  refine ⟨hext, hbase, StoreTy.oneShotConts_addCont h.oneShot hu, fun id s0 hget => ?_⟩
  by_cases hlt : id < store.conts.length
  · rw [List.getElem?_append_left hlt] at hget
    obtain ⟨a, r, se, e, u', hcid, hs0⟩ := h.contsOkU id s0 hget
    exact ⟨a, r, se, e, u', hext.conts _ _ hcid, hs0.mono hext⟩
  · have hge : store.conts.length ≤ id := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at hget
    cases hd : id - store.conts.length with
    | zero =>
      rw [hd] at hget; simp at hget; subst hget
      have hid : id = store.conts.length := by omega
      subst hid
      exact ⟨argTy, retTy, segEff, eff, u, by simp [StoreTy.addCont], hseg.mono hext⟩
    | succ k => rw [hd] at hget; simp at hget

theorem StoreOkU.takeContStore {ctx : Ctx} {fuel : Nat} {S : StoreTy} {store : Store Frame}
    {id : Nat} {seg : List Frame} {conts' : Conts Frame}
    (h : StoreOkU ctx fuel S store)
    (htake : takeCont store.conts id = some (seg, conts')) :
    (∃ argTy retTy segEff eff u,
      S.conts id = some (argTy, retTy, eff, u) ∧
      StackOkU ctx fuel S seg argTy segEff retTy eff) ∧
    StoreOkU ctx fuel S { store with conts := conts' } := by
  obtain ⟨_, hbase'⟩ := h.base.takeContStore htake
  refine ⟨h.contsOkU id seg (takeCont_getElem?_self htake), hbase', h.oneShot, fun k s0 hk => ?_⟩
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
    exact h.contsOkU k s0 hk

theorem StoreOkU.releaseCell {ctx : Ctx} {fuel : Nat} {S : StoreTy} {store : Store Frame} {a : Nat} {t : FTy}
    (h : StoreOkU ctx fuel S store) (hcell : S.cells a = some t) :
    StoreOkU ctx fuel S (store.release a) := by
  have hconts : (store.release a).conts = store.conts := by
    cases store; simp only [Store.release]; split <;> (try split) <;> rfl
  refine ⟨h.base.release hcell, h.oneShot, ?_⟩
  rw [hconts]; exact h.contsOkU

theorem StoreOkU.releaseLaid {ctx : Ctx} {fuel : Nat} {S : StoreTy} {store : Store Frame}
    {a : Nat} {l : Laid} {t : FTy}
    (h : StoreOkU ctx fuel S store) (hlaid : S.laid a = some (l, t)) :
    StoreOkU ctx fuel S (store.release a) := by
  have hconts : (store.release a).conts = store.conts := by
    cases store; simp only [Store.release]; split <;> (try split) <;> rfl
  refine ⟨h.base.releaseLaid hlaid, h.oneShot, ?_⟩
  rw [hconts]; exact h.contsOkU

theorem StoreOkU.allocLaid {ctx : Ctx} {fuel : Nat} {S : StoreTy} {store : Store Frame}
    {l : Laid} {v : Value} {t : FTy}
    (hctx : ctx.Ok) (h : StoreOkU ctx fuel S store)
    (hcl : checkLaid ctx l t = true) (hv : HasVal ctx S v t) :
    ∃ a store',
      store.allocLaid l v = some (a, store') ∧
      memBase ≤ a ∧
      S.laid a = none ∧
      store'.conts = store.conts ∧
      store'.labels = store.labels ∧
      store'.cells = store.cells ∧
      S.Extends (S.addLaid a l t) ∧
      StoreOkU ctx fuel (S.addLaid a l t) store' := by
  obtain ⟨a, store', hall, hge, hfresh, _, _, _, _, hconts, hlabels, hcells, hext, hbase⟩ :=
    h.base.allocLaid hctx hcl hv
  refine ⟨a, store', hall, hge, hfresh, hconts, hlabels, hcells, hext,
    hbase, StoreTy.oneShotConts_addLaid h.oneShot, ?_⟩
  rw [hconts]
  intro id seg hget
  obtain ⟨a0, r, se, e, u, hcid, hseg⟩ := h.contsOkU id seg hget
  exact ⟨a0, r, se, e, u, hext.conts _ _ hcid, hseg.mono hext⟩

theorem StoreOkU.allocCell {ctx : Ctx} {fuel : Nat} {S : StoreTy} {store : Store Frame}
    {v : Value} {t : FTy}
    (h : StoreOkU ctx fuel S store)
    (hv : HasVal ctx S v t) (hroom : store.cells.size + 1 < memBase) :
    S.Extends (S.addCell store.cells.size t) ∧
    StoreOkU ctx fuel (S.addCell store.cells.size t) (store.alloc v) := by
  obtain ⟨hext, hbase⟩ := h.base.allocCell hv hroom
  have hconts : (store.alloc v).conts = store.conts := by
    cases store; rfl
  refine ⟨hext, hbase, StoreTy.oneShotConts_addCell h.oneShot, ?_⟩
  rw [hconts]
  intro id seg hget
  obtain ⟨a, r, se, e, u, hcid, hseg⟩ := h.contsOkU id seg hget
  exact ⟨a, r, se, e, u, hext.conts _ _ hcid, hseg.mono hext⟩

/-- Complete Layer-1 + Layer-2A runtime invariant preserved by EVERY step of `Core.step`. -/
structure StateUseOk (ctx : Ctx) (fuel : Nat) (S : StoreTy) (s : Core.State) : Prop where
  env_tm : ∃ Γ t eff,
      HasVals ctx S s.env Γ ∧
      checkTm ctx Γ s.tm t eff = true ∧
      checkUseTm ctx fuel Γ s.tm = true ∧
      StackOkU ctx fuel S s.stack t eff ctx.mainRet ctx.mainEff
  storeOk : StoreOkU ctx fuel S s.store
  ids : IdsUnique s.stack s.store.conts s.store.labels
  contUnique : ContUnique s

theorem StateUseOk.toStateOk {ctx : Ctx} {fuel : Nat} {S : StoreTy} {s : Core.State}
    (h : StateUseOk ctx fuel S s) : StateOk ctx S s := by
  obtain ⟨Γ, t, eff, henv, hchk, _, hst⟩ := h.env_tm
  exact .mk henv (checkTm_sound hchk) hst.toStackOk h.storeOk.base h.ids

theorem stateUseOk_init {ctx : Ctx} {fuel : Nat} {p : Core.Program}
    (hp : ProgramUseOk ctx fuel p) :
    StateUseOk ctx fuel StoreTy.empty (Core.init p) := by
  have hinit := init_ok hp.prog
  cases hinit with
  | mk _ _ _ hstore hids =>
    exact
      { env_tm := ⟨[], ctx.mainRet, ctx.mainEff, .nil, hp.mainCheck, hp.mainUse, .nil (Row.le_refl _)⟩
        storeOk := ⟨hstore, StoreTy.oneShotConts_empty, fun id seg hget => by simp [Core.init] at hget⟩
        ids := hids
        contUnique := contUnique_init p }

/-- Extract `checkTm` from `checkFnClauses` on the clause selected by `selectClause`. -/
theorem selectClause_checkFn {ctx : Ctx} {S : StoreTy} {sig : FnSig} {vs : List Value}
    (hctx : ctx.Ok) (hvs : HasVals ctx S vs sig.params) :
    ∀ {cs : List Clause} {body : Tm} {ws : List Value},
      checkFnClauses ctx sig cs = true →
      selectClause cs vs = some (body, ws) →
      ∃ bs, HasVals ctx S ws bs ∧
        checkTm ctx (sig.params ++ sig.caps ++ bs) body sig.ret sig.eff = true
  | [], _, _, _, hsel => by simp [selectClause] at hsel
  | c :: cs, body, ws, hchk, hsel => by
    simp only [checkFnClauses] at hchk
    cases hcp : checkPats ctx c.pats sig.params with
    | none => simp only [hcp] at hchk; cases hchk
    | some bs =>
      simp only [hcp, Bool.and_eq_true] at hchk
      simp only [selectClause] at hsel
      split at hsel
      · cases hm : Pat.matchVals c.pats vs with
        | some ws' =>
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          exact ⟨bs, pats_match_ok hctx (checkPats_sound hcp) hvs hm, hchk.1⟩
        | none =>
          simp only [hm] at hsel
          exact selectClause_checkFn hctx hvs hchk.2 hsel
      · cases hsel

/-- Extract `checkTm` + `checkUseTm` + `liveEnvOcc` bound on function call `callFn`. -/
theorem callFn_use_ok {ctx : Ctx} {fuel : Nat} {S : StoreTy} {p : Core.Program}
    (hp : ProgramUseOk ctx fuel p)
    {fn : Nat} {sig : FnSig} {caps vs : List Value} {stack : List Frame} {store : Store Frame}
    {budget : Nat → Nat}
    (hfn : ctx.fn? fn = some sig)
    (hcaps : HasVals ctx S caps sig.caps)
    (hvs : HasVals ctx S vs sig.params)
    (hstack : StackOkU ctx fuel S stack sig.ret sig.eff ctx.mainRet ctx.mainEff)
    (hstore : StoreOkU ctx fuel S store)
    (hids : IdsUnique stack store.conts store.labels)
    (hbud : ContBudget store.conts budget)
    (hocc : ∀ cid, occVals cid vs + occVals cid caps + liveStackOcc cid stack +
      liveContsOcc cid store.conts + occCells cid store.cells ≤ budget cid) :
    ∃ s', callFn p fn caps vs stack store = .next s' ∧ StateUseOk ctx fuel S s' := by
  have hlt : fn < ctx.fns.size := (Array.getElem?_eq_some_iff.mp hfn).1
  have hltp : fn < p.fns.size := hp.prog.sameLen.symm ▸ hlt
  have hsigEq : ctx.fns[fn] = sig := by
    have hget : ctx.fns[fn]? = some ctx.fns[fn] := Array.getElem?_eq_getElem hlt
    change ctx.fns[fn]? = some sig at hfn
    rw [hfn] at hget; exact Option.some.inj hget.symm
  have hFchk : checkFn ctx p.fns[fn] sig = true := hsigEq ▸ hp.fnsCheck fn hltp hlt
  have hFuse : checkUseFnClauses ctx fuel sig p.fns[fn].clauses = true := hsigEq ▸ hp.fnsUse fn hltp hlt
  have hFty : HasFn ctx p.fns[fn] sig := checkFn_sound hFchk
  have hFchkCl : checkFnClauses ctx sig p.fns[fn].clauses = true := by
    simp only [checkFn, Bool.and_eq_true] at hFchk; exact hFchk.2
  obtain ⟨body, ws, hsel⟩ := covers_selectClause hp.prog.ctxOk hFty.covers hvs hFty.clauses.hasPats
  have hinv : invoke p fn caps vs = some (body, vs ++ caps ++ ws) := by
    simp [invoke, Array.getElem?_eq_getElem hltp, hsel]
  obtain ⟨⟨bs1, hρ1, hbodyUse⟩, hliveLe⟩ :=
    invoke_liveEnvOcc_le hp.prog.ctxOk hp.oneShot hstore.oneShot hfn
      (Array.getElem?_eq_getElem hltp) hFuse hFty hcaps hvs hinv
  obtain ⟨bs2, hws2, hbodyChk⟩ := selectClause_checkFn hp.prog.ctxOk hvs hFchkCl hsel
  -- Note: `bs1 = bs2` because `checkPats` is deterministic; wait: we get BOTH from the same `selectClause`!
  -- Even simpler: prove `bs1 = bs2` from `HasVals.length_eq`? No, walk `checkFnClauses` + `checkUseFnClauses` together!
  have hboth : ∃ bs, HasVals ctx S (vs ++ caps ++ ws) (sig.params ++ sig.caps ++ bs) ∧
      checkTm ctx (sig.params ++ sig.caps ++ bs) body sig.ret sig.eff = true ∧
      checkUseTm ctx fuel (sig.params ++ sig.caps ++ bs) body = true := by
    have hwalk : ∀ (cs : List Clause),
        checkFnClauses ctx sig cs = true →
        checkUseFnClauses ctx fuel sig cs = true →
        selectClause cs vs = some (body, ws) →
        ∃ bs, HasVals ctx S ws bs ∧
          checkTm ctx (sig.params ++ sig.caps ++ bs) body sig.ret sig.eff = true ∧
          checkUseTm ctx fuel (sig.params ++ sig.caps ++ bs) body = true := by
      intro cs
      induction cs with
      | nil => intro _ _ hs; simp [selectClause] at hs
      | cons c rest ih =>
        intro hc1 hc2 hs
        simp only [checkFnClauses] at hc1
        simp only [checkUseFnClauses, Bool.and_eq_true] at hc2
        cases hcp : checkPats ctx c.pats sig.params with
        | none => simp only [hcp] at hc1; cases hc1
        | some bs =>
          simp only [hcp, Bool.and_eq_true] at hc1 hc2
          simp only [selectClause] at hs
          split at hs
          · cases hm : Pat.matchVals c.pats vs with
            | some ws' =>
              simp only [hm, Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨bs, pats_match_ok hp.prog.ctxOk (checkPats_sound hcp) hvs hm, hc1.1, hc2.1.2.2⟩
            | none =>
              simp only [hm] at hs
              exact ih hc1.2 hc2.2 hs
          · cases hs
    obtain ⟨bs, hws', hc, hu⟩ := hwalk p.fns[fn].clauses hFchkCl hFuse hsel
    exact ⟨bs, (hvs.append hcaps).append hws', hc, hu⟩
  obtain ⟨bs, hρTy, hchk, huse⟩ := hboth
  refine ⟨⟨body, vs ++ caps ++ ws, stack, store⟩, by simp [callFn, hinv], ?_⟩
  refine
    { env_tm := ⟨sig.params ++ sig.caps ++ bs, sig.ret, sig.eff, hρTy, hchk, huse, hstack⟩
      storeOk := hstore
      ids := hids
      contUnique := contUnique_of_budget hbud (fun cid => by
        have h1 := hliveLe cid
        have h2 := hocc cid
        unfold liveStateOcc; dsimp only; omega) }

/-- Combined `deliver` and `leave` preservation for `StateUseOk` (by strong induction on `stack.length`). -/
theorem deliver_leave_use_ok {ctx : Ctx} {fuel : Nat} {S : StoreTy} {p : Core.Program}
    (hp : ProgramUseOk ctx fuel p) :
    ∀ n (stack : List Frame), stack.length ≤ n →
      (∀ {v : Value} {inTy : FTy} {inEff : Row} {store : Store Frame} {budget : Nat → Nat},
        HasVal ctx S v inTy →
        StackOkU ctx fuel S stack inTy inEff ctx.mainRet ctx.mainEff →
        StoreOkU ctx fuel S store →
        IdsUnique stack store.conts store.labels →
        ContBudget store.conts budget →
        (∀ cid, occVal cid v + liveStackOcc cid stack + liveContsOcc cid store.conts + occCells cid store.cells ≤ budget cid) →
        match deliver p v stack store with
        | .next s' => StateUseOk ctx fuel S s'
        | .halt w => HasVal ctx S w ctx.mainRet
        | .stuck => False) ∧
      (∀ {target : Target} {after : After} {sIn targetTy : FTy} {sEff targetEff : Row}
          {above below : List Frame} {fr : Frame} {store : Store Frame} {budget : Nat → Nat},
        stack = above ++ fr :: below →
        StackOkU ctx fuel S stack sIn sEff ctx.mainRet ctx.mainEff →
        (∀ f ∈ above, f.isTarget target = false) →
        fr.isTarget target = true →
        AfterOk ctx S after targetTy targetEff →
        StackOkU ctx fuel S below targetTy targetEff ctx.mainRet ctx.mainEff →
        StoreOkU ctx fuel S store →
        IdsUnique stack store.conts store.labels →
        ContBudget store.conts budget →
        (∀ cid, occAfter cid after + liveStackOcc cid above + liveStackOcc cid below +
          liveContsOcc cid store.conts + occCells cid store.cells ≤ budget cid) →
        match leave p target after stack store with
        | .next s' => StateUseOk ctx fuel S s'
        | .halt w => HasVal ctx S w ctx.mainRet
        | .stuck => False) := by
  intro n
  induction n with
  | zero =>
    intro stack hlen
    have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    constructor
    · intro v inTy inEff store budget hv hst _ _ _ _
      cases hst with
      | nil _ => exact hv
    · intro _ _ _ _ _ _ above below fr _ _ hsp
      cases above <;> simp at hsp
  | succ n ih =>
    intro stack hlen
    have hdel : ∀ {v : Value} {inTy : FTy} {inEff : Row} {store : Store Frame} {budget : Nat → Nat},
        HasVal ctx S v inTy →
        StackOkU ctx fuel S stack inTy inEff ctx.mainRet ctx.mainEff →
        StoreOkU ctx fuel S store →
        IdsUnique stack store.conts store.labels →
        ContBudget store.conts budget →
        (∀ cid, occVal cid v + liveStackOcc cid stack + liveContsOcc cid store.conts + occCells cid store.cells ≤ budget cid) →
        match deliver p v stack store with
        | .next s' => StateUseOk ctx fuel S s'
        | .halt w => HasVal ctx S w ctx.mainRet
        | .stuck => False := by
      intro v inTy inEff store budget hv hst hstore hids hbud hocc
      cases hst with
      | nil _ => exact hv
      | call hle hρ hchk huse hrest =>
        rename_i ρ Γ body rest midTy midEff
        simp only [deliver]
        refine
          { env_tm := ⟨Γ ++ [inTy], midTy, midEff, hρ.append (.cons hv .nil), hchk, huse, hrest⟩
            storeOk := hstore
            ids := hids.pop
            contUnique := contUnique_of_budget hbud (fun cid => by
              have hvar := checkUseTm_varUses huse
              have hbd := maxUses_mul_occVal_le hp.prog.ctxOk hp.oneShot hstore.oneShot
                (hρ.append (.cons hv .nil)) hvar cid ρ.length (by simp)
              have hbd' : maxUsesTm ρ.length body * occVal cid v ≤ occVal cid v := by
                simpa [List.getD_eq_getElem?_getD] using hbd
              have hsum := sumWeighted_append_singleton cid ρ v (fun i => maxUsesTm i body)
              have ho := hocc cid
              unfold liveStateOcc; dsimp only; unfold liveEnvOcc
              simp only [liveStackOcc, liveFrameOcc, liveEnvOcc] at ho
              omega) }
      | handler hh hrow _ hrest =>
        cases hh with
        | mk hcaps hret hrc hrp hro hre _ =>
          simp only [deliver]
          obtain ⟨s', hs', hok⟩ := callFn_use_ok hp hret
            (by rw [hrc]; exact hcaps) (by rw [hrp]; exact .cons hv .nil)
            (by rw [hro]; exact hrest.weakenEff hre) hstore
            hids.pop hbud (fun cid => by
              have ho := hocc cid
              simp only [occVals, Nat.add_zero, liveStackOcc, liveFrameOcc] at ho ⊢
              omega)
          rw [hs']; exact hok
      | label _ hrest =>
        simp only [deliver]
        exact (ih _ (by simp at hlen; omega)).1 hv hrest hstore hids.pop hbud (fun cid => by
          have ho := hocc cid; simp only [liveStackOcc, liveFrameOcc] at ho; omega)
      | guard hfn hc hp0 he0 hrest =>
        rename_i fn caps sig rest
        simp only [deliver]
        have hnil : HasVals ctx S [] sig.params := by rw [hp0]; exact .nil
        have hst' : StackOkU ctx fuel S (.yield v :: rest) sig.ret sig.eff ctx.mainRet ctx.mainEff :=
          .yield hv (hrest.weakenEff (by rw [he0]; exact Row.le_nil _))
        obtain ⟨s', hs', hok⟩ := callFn_use_ok hp hfn hc hnil hst' hstore
          (hids.pop.pushNonId rfl) hbud (fun cid => by
            have ho := hocc cid
            simp only [occVals, Nat.zero_add, liveStackOcc, liveFrameOcc] at ho ⊢
            omega)
        rw [hs']; exact hok
      | cell hcell hrest =>
        rename_i a _ rest
        simp only [deliver]
        have hconts : (store.release a).conts = store.conts := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        have hlabels : (store.release a).labels = store.labels := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        exact (ih _ (by simp at hlen; omega)).1 hv hrest (hstore.releaseCell hcell)
          (by rw [hconts, hlabels]; exact hids.pop)
          (by rw [hconts]; exact hbud)
          (fun cid => by
            have hrel := occCells_release_le cid store a
            have ho := hocc cid
            rw [hconts]; simp only [liveStackOcc, liveFrameOcc] at ho; omega)
      | cellL hlaid hrest =>
        rename_i a _ _ rest
        simp only [deliver]
        have hconts : (store.release a).conts = store.conts := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        have hlabels : (store.release a).labels = store.labels := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        exact (ih _ (by simp at hlen; omega)).1 hv hrest (hstore.releaseLaid hlaid)
          (by rw [hconts, hlabels]; exact hids.pop)
          (by rw [hconts]; exact hbud)
          (fun cid => by
            have hrel := occCells_release_le cid store a
            have ho := hocc cid
            rw [hconts]; simp only [liveStackOcc, liveFrameOcc] at ho; omega)
      | lend _ hrest =>
        simp only [deliver]
        exact (ih _ (by simp at hlen; omega)).1 hv hrest hstore hids.pop hbud (fun cid => by
          have ho := hocc cid; simp only [liveStackOcc, liveFrameOcc] at ho; omega)
      | yield hv0 hrest =>
        simp only [deliver]
        exact (ih _ (by simp at hlen; omega)).1 hv0 hrest hstore hids.pop hbud (fun cid => by
          have ho := hocc cid; simp only [liveStackOcc, liveFrameOcc] at ho; omega)
      | exit _ hst' hsp hno htar hafter hbelow =>
        simp only [deliver]
        exact (ih _ (by simp at hlen; omega)).2 hsp hst' hno htar hafter hbelow hstore
          hids.pop hbud (fun cid => by
            have ho := hocc cid
            simp only [liveStackOcc, liveFrameOcc] at ho
            rw [hsp, liveStackOcc_append, liveStackOcc] at ho
            omega)
      | loop hh hr1 hr2 hρ hchk huse hz hrest =>
        rename_i id hdl ρ Γ body rest hOut bodyEff midEff
        simp only [deliver]
        exact
          { env_tm := ⟨Γ, inTy, bodyEff, hρ, hchk, huse, .loop hh hr2 hr2 hρ hchk huse hz hrest⟩
            storeOk := hstore
            ids := hids
            contUnique := contUnique_of_budget hbud (fun cid => by
              have ho := hocc cid
              have ⟨hz1, hz2⟩ := hz cid
              unfold liveStateOcc; dsimp only
              simp only [liveStackOcc, liveFrameOcc] at ho ⊢
              omega) }
    refine ⟨hdel, ?_⟩
    intro target after sIn targetTy sEff targetEff above below fr store budget
      hsp hst hno htar hafter hbelow hstore hids hbud hocc
    cases above with
    | nil =>
      simp only [List.nil_append] at hsp
      subst hsp
      simp only [leave, htar, ↓reduceIte]
      cases hafter with
      | yield hv =>
        exact (ih _ (by simp at hlen; omega)).1 hv hbelow hstore hids.pop hbud (fun cid => by
          have ho := hocc cid
          simp only [occAfter, liveStackOcc] at ho ⊢; omega)
      | invoke hfn hc ha he =>
        obtain ⟨s', hs', hok⟩ := callFn_use_ok hp hfn hc ha (hbelow.weakenEff he) hstore
          hids.pop hbud (fun cid => by
            have ho := hocc cid
            simp only [occAfter, liveStackOcc] at ho ⊢; omega)
        simp only [hs']; exact hok
    | cons top restAbove =>
      simp only [List.cons_append] at hsp
      subst hsp
      have hnotTop : top.isTarget target = false := hno top (List.Mem.head _)
      have hnoRest : ∀ f ∈ restAbove, f.isTarget target = false := fun f hf => hno f (List.Mem.tail _ hf)
      simp only [leave, hnotTop, Bool.false_eq_true, ↓reduceIte]
      cases hst with
      | guard hfn hc hp0 he0 hrest =>
        rename_i fn caps sig
        have hnil : HasVals ctx S [] sig.params := by rw [hp0]; exact .nil
        have hexit : StackOkU ctx fuel S (.exit target after :: (restAbove ++ fr :: below))
            sig.ret sig.eff ctx.mainRet ctx.mainEff :=
          .exit (by rw [he0]; exact Row.le_refl _) hrest rfl hnoRest htar hafter hbelow
        have hfrZero : ∀ cid, liveFrameOcc cid fr = 0 := by
          intro cid
          have hmemFr : fr ∈ restAbove ++ fr :: below := by simp
          have hgen : ∀ {st : List Frame} {t1 t2 : FTy} {e1 e2 : Row},
              StackOkU ctx fuel S st t1 e1 t2 e2 →
              ∀ f ∈ st, f.isTarget target = true → liveFrameOcc cid f = 0 := by
            intro st t1 t2 e1 e2 hs0
            induction hs0 with
            | nil _ => intro _ h; nomatch h
            | call _ _ _ _ _ ih0 => intro f hf ht; cases hf with | head => cases ht | tail _ h => exact ih0 f h ht
            | handler _ _ hzc _ ih0 =>
              intro f hf ht
              cases hf with
              | head => simp [liveFrameOcc, hzc cid]
              | tail _ h => exact ih0 f h ht
            | label _ _ ih0 =>
              intro f hf ht
              cases hf with
              | head => rfl
              | tail _ h => exact ih0 f h ht
            | guard _ _ _ _ _ ih0 => intro f hf ht; cases hf with | head => cases ht | tail _ h => exact ih0 f h ht
            | cell _ _ ih0 => intro f hf ht; cases hf with | head => cases ht | tail _ h => exact ih0 f h ht
            | cellL _ _ ih0 => intro f hf ht; cases hf with | head => cases ht | tail _ h => exact ih0 f h ht
            | lend _ _ ih0 => intro f hf ht; cases hf with | head => cases ht | tail _ h => exact ih0 f h ht
            | yield _ _ ih0 => intro f hf ht; cases hf with | head => cases ht | tail _ h => exact ih0 f h ht
            | exit _ _ _ _ _ _ _ ih0 _ =>
              intro f hf ht
              cases hf with
              | head => cases ht
              | tail _ h => exact ih0 f h ht
            | loop _ _ _ _ _ _ hz _ ih0 =>
              intro f hf ht
              cases hf with
              | head => simp [liveFrameOcc, (hz cid).1, (hz cid).2]
              | tail _ h => exact ih0 f h ht
          exact hgen hrest fr hmemFr htar
        obtain ⟨s', hs', hok⟩ := callFn_use_ok hp hfn hc hnil hexit hstore
          (hids.pop.pushNonId rfl) hbud (fun cid => by
            have ho := hocc cid
            have hfz := hfrZero cid
            have hspOcc : liveStackOcc cid (restAbove ++ fr :: below) =
                liveStackOcc cid restAbove + liveFrameOcc cid fr + liveStackOcc cid below := by
              rw [liveStackOcc_append, liveStackOcc]; omega
            simp only [occVals, Nat.zero_add, liveStackOcc, liveFrameOcc] at ho ⊢
            omega)
        simp only [hs']; exact hok
      | cell hcell hrest =>
        rename_i a _
        have hconts : (store.release a).conts = store.conts := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        have hlabels : (store.release a).labels = store.labels := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        exact (ih _ (by simp only [List.length_cons] at hlen; omega)).2 rfl hrest hnoRest htar hafter hbelow
          (hstore.releaseCell hcell) (by rw [hconts, hlabels]; exact hids.pop)
          (by rw [hconts]; exact hbud)
          (fun cid => by
            have hrel := occCells_release_le cid store a
            have ho := hocc cid
            rw [hconts]; simp only [liveStackOcc, liveFrameOcc] at ho; omega)
      | cellL hlaid hrest =>
        rename_i a _ _
        have hconts : (store.release a).conts = store.conts := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        have hlabels : (store.release a).labels = store.labels := by
          cases store; simp only [Store.release]; split <;> (try split) <;> rfl
        exact (ih _ (by simp only [List.length_cons] at hlen; omega)).2 rfl hrest hnoRest htar hafter hbelow
          (hstore.releaseLaid hlaid) (by rw [hconts, hlabels]; exact hids.pop)
          (by rw [hconts]; exact hbud)
          (fun cid => by
            have hrel := occCells_release_le cid store a
            have ho := hocc cid
            rw [hconts]; simp only [liveStackOcc, liveFrameOcc] at ho; omega)
      | call _ _ _ _ hrest | handler _ _ _ hrest | label _ hrest | lend _ hrest
      | yield _ hrest | exit _ hrest _ _ _ _ _ | loop _ _ _ _ _ _ _ hrest =>
        exact (ih _ (by simp only [List.length_cons] at hlen; omega)).2 rfl hrest hnoRest htar hafter hbelow
          hstore hids.pop hbud (fun cid => by
            have ho := hocc cid; simp only [liveStackOcc] at ho; omega)

/-- `findHandler` split for `StackOkU` (mirroring `findHandler_spec` in `Soundness.lean`). -/
theorem findHandler_use_spec {ctx : Ctx} {fuel : Nat} {S : StoreTy} {op : Nat} :
    ∀ {stack : List Frame} {inTy outTy : FTy} {inEff outEff : Row},
      StackOkU ctx fuel S stack inTy inEff outTy outEff →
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
        (∀ cid, occVals cid d.handler.caps = 0) ∧
        (op, d.arm) ∈ d.handler.ops ∧
        StackOkU ctx fuel S d.above inTy inEff hIn hEff ∧
        StackOkU ctx fuel S d.below hOut midEff outTy outEff := by
  intro stack inTy outTy inEff outEff hst hnodup hop hnotOut
  induction hst with
  | nil hle => exact absurd (hle op hop) hnotOut
  | call hle hρ hchk huse hrest ih =>
    rename_i ρ' _ body' stack' _ _ _ _ _ _
    have hnd' : (stackIds stack').Nodup := by simpa [stackIds, List.filterMap, frameId] using hnodup
    obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsp, hfid, htar, hno, hh, hrow, hzc, harm, hab, hbe⟩ :=
      ih hnd' (hle op hop) hnotOut
    refine ⟨⟨.call ρ' body' :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
      by simp [findHandler, handles, Frame.asHandler, hfind], by simp [hsp], hfid, htar, ?_,
      hh, hrow, hzc, harm, .call hle hρ hchk huse hab, hbe⟩
    intro f hf; cases hf with | head => rfl | tail _ h => exact hno f h
  | handler hh hrow hzc hrest ih =>
    rename_i id hdl rest hIn hOut outTy inEff midEff outEff
    cases hlook : hdl.ops.lookup op with
    | some arm =>
      refine ⟨⟨[], id, hdl, arm, rest⟩, .handler id hdl, hIn, hOut, inEff, midEff,
        by simp [findHandler, handles, Frame.asHandler, hlook], rfl, rfl, by simp [Frame.isTarget],
        (fun _ h => nomatch h), hh, hrow, hzc, lookup_some_mem hlook, .nil (Row.le_refl _), hrest⟩
    | none =>
      have hnotMem : op ∉ handledOps hdl := lookup_none_not_mem_map hlook
      have hopMid : op ∈ midEff := hrow op (Row.mem_remove.mpr ⟨hop, hnotMem⟩)
      have hndCons : (id :: stackIds rest).Nodup := by simpa [stackIds, frameId] using hnodup
      have hndRest : (stackIds rest).Nodup := (List.nodup_cons.mp hndCons).2
      obtain ⟨d, fr, hIn', hOut', hEff', midEff', hfind, hsp, hfid, htar, hno, hh', hrow', hzc', harm', hab, hbe⟩ :=
        ih hndRest hopMid hnotOut
      have hmemD : d.id ∈ stackIds rest := by
        rw [hsp]; exact mem_stackIds_of_isTarget (by simp) (Or.inl htar)
      have hne : id ≠ d.id := nodup_ne_of_head hndCons hmemD
      refine ⟨⟨.handler id hdl :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn', hOut', hEff', midEff',
        by simp [findHandler, handles, Frame.asHandler, hlook, hfind], by simp [hsp], hfid, htar, ?_,
        hh', hrow', hzc', harm', .handler hh hrow hzc hab, hbe⟩
      intro f hf; cases hf with | head => simp [Frame.isTarget, hne] | tail _ h => exact hno f h
  | label hl hrest ih =>
    rename_i id rest _ _ _ _
    have hndCons : (id :: stackIds rest).Nodup := by simpa [stackIds, frameId] using hnodup
    obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsp, hfid, htar, hno, hh, hrow, hzc, harm, hab, hbe⟩ :=
      ih (List.nodup_cons.mp hndCons).2 hop hnotOut
    refine ⟨⟨.label id :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
      by simp [findHandler, handles, Frame.asHandler, hfind], by simp [hsp], hfid, htar, ?_,
      hh, hrow, hzc, harm, .label hl hab, hbe⟩
    intro f hf; cases hf with | head => rfl | tail _ h => exact hno f h
  | guard hfn hc hp0 he0 hrest ih =>
    rename_i fn caps _ rest _ _ _ _
    have hnd' : (stackIds rest).Nodup := by simpa [stackIds, List.filterMap, frameId] using hnodup
    obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsp, hfid, htar, hno, hh, hrow, hzc, harm, hab, hbe⟩ :=
      ih hnd' hop hnotOut
    refine ⟨⟨.guard fn caps :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
      by simp [findHandler, handles, Frame.asHandler, hfind], by simp [hsp], hfid, htar, ?_,
      hh, hrow, hzc, harm, .guard hfn hc hp0 he0 hab, hbe⟩
    intro f hf; cases hf with | head => rfl | tail _ h => exact hno f h
  | cell hc hrest ih =>
    rename_i a _ rest _ _ _ _
    have hnd' : (stackIds rest).Nodup := by simpa [stackIds, List.filterMap, frameId] using hnodup
    obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsp, hfid, htar, hno, hh, hrow, hzc, harm, hab, hbe⟩ :=
      ih hnd' hop hnotOut
    refine ⟨⟨.cell a :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
      by simp [findHandler, handles, Frame.asHandler, hfind], by simp [hsp], hfid, htar, ?_,
      hh, hrow, hzc, harm, .cell hc hab, hbe⟩
    intro f hf; cases hf with | head => rfl | tail _ h => exact hno f h
  | cellL hl hrest ih =>
    rename_i a _ _ rest _ _ _ _
    have hnd' : (stackIds rest).Nodup := by simpa [stackIds, List.filterMap, frameId] using hnodup
    obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsp, hfid, htar, hno, hh, hrow, hzc, harm, hab, hbe⟩ :=
      ih hnd' hop hnotOut
    refine ⟨⟨.cell a :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
      by simp [findHandler, handles, Frame.asHandler, hfind], by simp [hsp], hfid, htar, ?_,
      hh, hrow, hzc, harm, .cellL hl hab, hbe⟩
    intro f hf; cases hf with | head => rfl | tail _ h => exact hno f h
  | lend hc hrest ih =>
    rename_i uniq a b _ rest _ _ _ _
    have hnd' : (stackIds rest).Nodup := by simpa [stackIds, List.filterMap, frameId] using hnodup
    obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsp, hfid, htar, hno, hh, hrow, hzc, harm, hab, hbe⟩ :=
      ih hnd' hop hnotOut
    refine ⟨⟨.lend uniq a b :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
      by simp [findHandler, handles, Frame.asHandler, hfind], by simp [hsp], hfid, htar, ?_,
      hh, hrow, hzc, harm, .lend hc hab, hbe⟩
    intro f hf; cases hf with | head => rfl | tail _ h => exact hno f h
  | yield hv hrest ih =>
    rename_i v _ _ _ rest _ _
    have hnd' : (stackIds rest).Nodup := by simpa [stackIds, List.filterMap, frameId] using hnodup
    obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsp, hfid, htar, hno, hh, hrow, hzc, harm, hab, hbe⟩ :=
      ih hnd' hop hnotOut
    refine ⟨⟨.yield v :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn, hOut, hEff, midEff,
      by simp [findHandler, handles, Frame.asHandler, hfind], by simp [hsp], hfid, htar, ?_,
      hh, hrow, hzc, harm, .yield hv hab, hbe⟩
    intro f hf; cases hf with | head => rfl | tail _ h => exact hno f h
  | exit hle _ _ _ _ _ _ =>
    exact absurd (hle op hop) (by simp)
  | loop hh hr1 hr2 hρ hchk huse hz hrest ih =>
    rename_i id hdl ρ Γ body rest bodyRet hOut outTy inEff bodyEff midEff outEff
    cases hlook : hdl.ops.lookup op with
    | some arm =>
      refine ⟨⟨[], id, hdl, arm, rest⟩, .loop id hdl ρ body, bodyRet, hOut, inEff, midEff,
        by simp [findHandler, handles, Frame.asHandler, hlook], rfl, rfl, by simp [Frame.isTarget],
        (fun _ h => nomatch h), hh, hr1, (fun cid => (hz cid).1), lookup_some_mem hlook, .nil (Row.le_refl _), hrest⟩
    | none =>
      have hnotMem : op ∉ handledOps hdl := lookup_none_not_mem_map hlook
      have hopMid : op ∈ midEff := hr1 op (Row.mem_remove.mpr ⟨hop, hnotMem⟩)
      have hndCons : (id :: stackIds rest).Nodup := by simpa [stackIds, frameId] using hnodup
      have hndRest : (stackIds rest).Nodup := (List.nodup_cons.mp hndCons).2
      obtain ⟨d, fr, hIn', hOut', hEff', midEff', hfind, hsp, hfid, htar, hno, hh', hrow', hzc', harm', hab, hbe⟩ :=
        ih hndRest hopMid hnotOut
      have hmemD : d.id ∈ stackIds rest := by
        rw [hsp]; exact mem_stackIds_of_isTarget (by simp) (Or.inl htar)
      have hne : id ≠ d.id := nodup_ne_of_head hndCons hmemD
      refine ⟨⟨.loop id hdl ρ body :: d.above, d.id, d.handler, d.arm, d.below⟩, fr, hIn', hOut', hEff', midEff',
        by simp [findHandler, handles, Frame.asHandler, hlook, hfind], by simp [hsp], hfid, htar, ?_,
        hh', hrow', hzc', harm', .loop hh hr1 hr2 hρ hchk huse hz hab, hbe⟩
      intro f hf; cases hf with | head => simp [Frame.isTarget, hne] | tail _ h => exact hno f h

/-- `findLabel` split for `StackOkU`. -/
theorem findLabel_use_spec {ctx : Ctx} {fuel : Nat} {S : StoreTy} {id : Nat} :
    ∀ {stack : List Frame} {inTy outTy : FTy} {inEff outEff : Row} {above below : List Frame},
      StackOkU ctx fuel S stack inTy inEff outTy outEff →
      findLabel Frame.asLabel id stack = some (above, below) →
      ∃ t e, S.labels id = some t ∧
        stack = above ++ .label id :: below ∧
        (∀ f ∈ above, f.isTarget (.label id) = false) ∧
        StackOkU ctx fuel S below t e outTy outEff := by
  intro stack inTy outTy inEff outEff above below hst hfind
  induction hst generalizing above below with
  | nil _ => simp [findLabel] at hfind
  | call _ _ _ _ _ ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some ab =>
      rcases ab with ⟨a, b⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨t, e, hl, hsp, hno, hbe⟩ := ih hf
      exact ⟨t, e, hl, by simp [hsp],
        fun f hm => by cases hm with | head => rfl | tail _ h => exact hno f h, hbe⟩
  | handler _ _ _ _ ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some ab =>
      rcases ab with ⟨a, b⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨t, e, hl, hsp, hno, hbe⟩ := ih hf
      exact ⟨t, e, hl, by simp [hsp],
        fun f hm => by cases hm with | head => rfl | tail _ h => exact hno f h, hbe⟩
  | label hl hrest ih =>
    rename_i id' rest inTy' _ inEff' _
    simp only [findLabel, Frame.asLabel] at hfind
    by_cases heq : id' = id
    · subst heq
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl⟩
      exact ⟨inTy', inEff', hl, rfl, (fun _ h => nomatch h), hrest⟩
    · simp only [Option.some.injEq, heq, ↓reduceIte] at hfind
      cases hf : findLabel Frame.asLabel id rest with
      | none => rw [hf] at hfind; simp at hfind
      | some ab =>
        rcases ab with ⟨a, b⟩
        rw [hf] at hfind; simp at hfind
        rcases hfind with ⟨rfl, rfl⟩
        obtain ⟨t, e, hl', hsp, hno, hbe⟩ := ih hf
        exact ⟨t, e, hl', by simp [hsp],
          fun f hm => by cases hm with | head => simp [Frame.isTarget, beq_eq_false_iff_ne.mpr heq] | tail _ h => exact hno f h, hbe⟩
  | guard _ _ _ _ _ ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some ab =>
      rcases ab with ⟨a, b⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨t, e, hl, hsp, hno, hbe⟩ := ih hf
      exact ⟨t, e, hl, by simp [hsp],
        fun f hm => by cases hm with | head => rfl | tail _ h => exact hno f h, hbe⟩
  | cell _ _ ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some ab =>
      rcases ab with ⟨a, b⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨t, e, hl, hsp, hno, hbe⟩ := ih hf
      exact ⟨t, e, hl, by simp [hsp],
        fun f hm => by cases hm with | head => rfl | tail _ h => exact hno f h, hbe⟩
  | cellL _ _ ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some ab =>
      rcases ab with ⟨a, b⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨t, e, hl, hsp, hno, hbe⟩ := ih hf
      exact ⟨t, e, hl, by simp [hsp],
        fun f hm => by cases hm with | head => rfl | tail _ h => exact hno f h, hbe⟩
  | lend _ _ ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some ab =>
      rcases ab with ⟨a, b⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨t, e, hl, hsp, hno, hbe⟩ := ih hf
      exact ⟨t, e, hl, by simp [hsp],
        fun f hm => by cases hm with | head => rfl | tail _ h => exact hno f h, hbe⟩
  | yield _ _ ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some ab =>
      rcases ab with ⟨a, b⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨t, e, hl, hsp, hno, hbe⟩ := ih hf
      exact ⟨t, e, hl, by simp [hsp],
        fun f hm => by cases hm with | head => rfl | tail _ h => exact hno f h, hbe⟩
  | exit _ _ _ _ _ _ _ ih _ =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some ab =>
      rcases ab with ⟨a, b⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨t, e, hl, hsp, hno, hbe⟩ := ih hf
      exact ⟨t, e, hl, by simp [hsp],
        fun f hm => by cases hm with | head => rfl | tail _ h => exact hno f h, hbe⟩
  | loop _ _ _ _ _ _ _ _ ih =>
    simp [findLabel, Frame.asLabel] at hfind
    cases hf : findLabel Frame.asLabel id _ with
    | none => rw [hf] at hfind; simp at hfind
    | some ab =>
      rcases ab with ⟨a, b⟩
      rw [hf] at hfind; simp at hfind
      rcases hfind with ⟨rfl, rfl⟩
      obtain ⟨t, e, hl, hsp, hno, hbe⟩ := ih hf
      exact ⟨t, e, hl, by simp [hsp],
        fun f hm => by cases hm with | head => rfl | tail _ h => exact hno f h, hbe⟩

/-- Preservation of `StateUseOk` under applying a function value (closure OR one-shot continuation!). -/
theorem apply_fnVal_use_ok {ctx : Ctx} {fuel : Nat} {S : StoreTy} {p : Core.Program}
    (hp : ProgramUseOk ctx fuel p)
    {fv : Value} {vs : List Value} {ps : List FTy} {r : FTy} {feff : Row} {u : UseClass} {ts : Bool}
    {stack : List Frame} {store : Store Frame} {budget : Nat → Nat}
    (hfv : HasVal ctx S fv (.fn ps r feff u ts))
    (hvs : HasVals ctx S vs ps)
    (hstack : StackOkU ctx fuel S stack r feff ctx.mainRet ctx.mainEff)
    (hstore : StoreOkU ctx fuel S store)
    (hids : IdsUnique stack store.conts store.labels)
    (hbud : ContBudget store.conts budget)
    (hocc : ∀ cid, occVal cid fv + occVals cid vs + liveStackOcc cid stack +
      liveContsOcc cid store.conts + occCells cid store.cells ≤ budget cid) :
    match fv with
    | .clo fn caps =>
      match callFn p fn caps vs stack store with
      | .next s' => StateUseOk ctx fuel S s'
      | .halt w => HasVal ctx S w ctx.mainRet
      | .stuck => False
    | .cont cid =>
      match vs with
      | [v] =>
        takeCont store.conts cid = none ∨
        ∃ seg conts', takeCont store.conts cid = some (seg, conts') ∧
          match deliver p v (seg ++ stack) { store with conts := conts' } with
          | .next s' => StateUseOk ctx fuel S s'
          | .halt w => HasVal ctx S w ctx.mainRet
          | .stuck => False
      | _ => False
    | _ => False := by
  cases hfv with
  | clo hfn hcaps =>
    dsimp only
    obtain ⟨s', hs', hok⟩ := callFn_use_ok hp hfn hcaps hvs hstack hstore hids hbud (fun cid => by
      have ho := hocc cid; simp only [occVal] at ho; omega)
    rw [hs']; exact hok
  | cont hcid =>
    rename_i cid _
    cases hvs with
    | cons hv hnil =>
      cases hnil
      dsimp only
      cases htake : takeCont store.conts cid with
      | none => exact Or.inl rfl
      | some res =>
        rcases res with ⟨seg, conts'⟩
        right
        refine ⟨seg, conts', rfl, ?_⟩
        obtain ⟨⟨argTy, retTy, segEff, eff', u', hcid', hseg⟩, hstore'⟩ := hstore.takeContStore htake
        rw [hcid] at hcid'
        simp only [Option.some.injEq, Prod.mk.injEq] at hcid'
        rcases hcid' with ⟨rfl, rfl, rfl, _⟩
        have hst' := hseg.append hstack
        have hids' := hids.takeFromCont htake
        have hbud' := hbud.of_takeCont htake
        exact (deliver_leave_use_ok hp (seg ++ stack).length (seg ++ stack) (Nat.le_refl _)).1
          hv hst' hstore' hids' hbud' (fun k => by
            have ho := hocc k
            have htk := takeCont_liveContsOcc k htake
            rw [liveStackOcc_append]
            by_cases hk : k = cid
            · subst hk
              have hb1 := hbud.1 k
              simp only [occVal, beq_self_eq_true, ↓reduceIte, occVals, Nat.add_zero] at ho ⊢
              omega
            · simp only [occVal, beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte,
                occVals, Nat.add_zero] at ho ⊢
              omega)

/-- Helper: laid-out `Store.memOp` operations never modify `store.cells`. -/
private theorem memOp_laid_cells {store store' : Store Frame} {op : MemOp} {vs : List Value} {r : Value}
    (hop : (∃ l, op = .loadL l) ∨ (∃ l, op = .storeL l) ∨ (∃ l, op = .swapL l) ∨
      (∃ l, op = .tagL l) ∨ (∃ l, op = .focusL l))
    (hm : store.memOp op vs = some (r, store')) : store'.cells = store.cells := by
  cases store with | mk conts labels cells mem held =>
  rcases hop with ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
  · unfold Store.memOp at hm; dsimp only at hm
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨⟨_, _, _⟩, _, _, rfl⟩
    rfl

/-- Unified continuation-occurrence bound for safe memory operations under `checkUseTm`. -/
theorem safeMemOp_occ {ctx : Ctx} {fuel : Nat} {S : StoreTy}
    (hctx : ctx.Ok) (huse : ctx.OneShotUseOk fuel) (hS : S.OneShotConts)
    {store : Store Frame} {op : MemOp} {args : List Atom} {vs : List Value}
    {env : Env} {Γ : TEnv} {t : FTy}
    (hstore : StoreOk ctx S store)
    (henv : HasVals ctx S env Γ)
    (hload : op = .load → (ctx.useOf fuel t).mayCopy = true)
    (hmem : HasSafeMem ctx Γ op args t)
    (heval : evalAtoms env args = some vs) :
    (∃ a b p rest, vs = .ref a b p :: rest ∧
      (store.cells[a]? = some none ∨
        (memBase ≤ a ∧ store.memOp op (.ref a b p :: rest) = none))) ∨
    ∃ r store', store.memOp op vs = some (r, store') ∧
      HasVal ctx S r t ∧ StoreOk ctx S store' ∧
      store'.conts = store.conts ∧ store'.labels = store.labels ∧
      (∀ cid, occVal cid r + occCells cid store'.cells ≤
        occCells cid store.cells + sumWeighted cid env (fun i => varCountMem i op args)) := by
  have hokAll := safeMemOp_ok hctx hstore henv hmem heval
  have hcellLt : ∀ {a : Nat} {ct : FTy}, S.cells a = some ct → a < store.cells.size := fun {a} {ct} hc =>
    match Nat.lt_or_ge a store.cells.size with
    | .inl hlt => hlt
    | .inr hge => by have := hstore.cellsFresh a hge; rw [this] at hc; cases hc
  cases hmem with
  | load ha =>
    have hdup : ctx.useOf fuel t = .dup := by
      have hmc := hload rfl
      cases hu : ctx.useOf fuel t <;> simp [hu, UseClass.mayCopy] at hmc ⊢
    obtain ⟨v1, hv1, hv1t⟩ := atom_eval_ok henv ha
    simp only [evalAtoms, hv1, Option.some.injEq] at heval; subst heval
    cases hv1t with
    | ref hcell hpart hnone =>
      rename_i a b path _
      have halt : a < store.cells.size := hcellLt hcell
      cases hget : store.cells[a]? with
      | none => exact absurd (Array.getElem?_eq_none_iff.mp hget) (Nat.not_le.mpr halt)
      | some ov =>
        cases ov with
        | none => exact Or.inl ⟨a, b, path, [], rfl, Or.inl hget⟩
        | some cv =>
          obtain ⟨ct', hct', hcv⟩ := hstore.cellsOk a cv hget
          rw [hcell] at hct'; cases hct'
          obtain ⟨w, hw, hwt⟩ := part_total hctx hcv hpart hnone
          have hmOp : store.memOp .load [.ref a b path] = some (w, store) := by
            cases store with | mk conts labels cells mem held =>
            unfold Store.memOp; dsimp only
            simp only [decide_eq_true halt, ↓reduceIte, MemOp.eval, hget, hw, Option.map_some]
          right
          refine ⟨w, store, hmOp, hwt, hstore, rfl, rfl, fun cid => ?_⟩
          rw [hwt.occVal_zero_of_dup hctx huse hS hdup cid]
          omega
  | store ha hvArg =>
    rename_i aAtom vAtom _ _
    obtain ⟨v1, hv1, hv1t⟩ := atom_eval_ok henv ha
    obtain ⟨v2, hv2, hv2t⟩ := atom_eval_ok henv hvArg
    simp only [evalAtoms, hv1, hv2, Option.some.injEq] at heval; subst heval
    cases hv1t with
    | ref hcell hpart hnone =>
      rename_i a b path _
      have halt : a < store.cells.size := hcellLt hcell
      cases hget : store.cells[a]? with
      | none => exact absurd (Array.getElem?_eq_none_iff.mp hget) (Nat.not_le.mpr halt)
      | some ov =>
        cases ov with
        | none => exact Or.inl ⟨a, b, path, [v2], rfl, Or.inl hget⟩
        | some cv =>
          obtain ⟨ct', hct', hcv⟩ := hstore.cellsOk a cv hget
          rw [hcell] at hct'; cases hct'
          obtain ⟨cv', hput, _⟩ := putPart_total hctx hcv hpart hnone hv2t
          have hmOp : store.memOp .store [.ref a b path, v2] =
              some (.unit, { store with cells := store.cells.setIfInBounds a (some cv') }) := by
            cases store with | mk conts labels cells mem held =>
            unfold Store.memOp; dsimp only
            simp only [decide_eq_true halt, ↓reduceIte, MemOp.eval, hget, hput, Option.map_some]
          rcases hokAll with ⟨a', b', p', rest', hvsEq, hdead⟩ | ⟨r, store', hm', hrt, hstore', hconts, hlabels, _⟩
          · cases hvsEq
            rcases hdead with hdead | ⟨hge, _⟩
            · rw [hget] at hdead; cases hdead
            · have := hstore.cellsBound; omega
          · rw [hmOp] at hm'; simp only [Option.some.injEq, Prod.mk.injEq] at hm'
            rcases hm' with ⟨rfl, rfl⟩
            right
            refine ⟨.unit, { store with cells := store.cells.setIfInBounds a (some cv') },
              hmOp, hrt, hstore', hconts, hlabels, fun cid => ?_⟩
            have hputLe := occVal_putPart_le cid hput
            have hset := occCellsList_set_some cid (w := cv') (Array.getElem?_toList.symm ▸ hget)
            have hv2Le := occVal_evalAtom_le cid hv2
            have hoccC : occCells cid (store.cells.setIfInBounds a (some cv')) + occVal cid cv =
                occCells cid store.cells + occVal cid cv' := by
              simpa [occCells, Array.toList_setIfInBounds] using hset
            have hmemEq : sumWeighted cid env (fun i => varCountMem i .store [aAtom, vAtom]) =
                sumWeighted cid env (fun i => varCountAtom i vAtom) := rfl
            rw [hmemEq]
            simp only [Value.unit, occVal, occVals]
            omega
  | swap ha hvArg =>
    rename_i aAtom vAtom _
    obtain ⟨v1, hv1, hv1t⟩ := atom_eval_ok henv ha
    obtain ⟨v2, hv2, hv2t⟩ := atom_eval_ok henv hvArg
    simp only [evalAtoms, hv1, hv2, Option.some.injEq] at heval; subst heval
    cases hv1t with
    | ref hcell hpart hnone =>
      rename_i a b path _
      have halt : a < store.cells.size := hcellLt hcell
      cases hget : store.cells[a]? with
      | none => exact absurd (Array.getElem?_eq_none_iff.mp hget) (Nat.not_le.mpr halt)
      | some ov =>
        cases ov with
        | none => exact Or.inl ⟨a, b, path, [v2], rfl, Or.inl hget⟩
        | some cv =>
          obtain ⟨ct', hct', hcv⟩ := hstore.cellsOk a cv hget
          rw [hcell] at hct'; cases hct'
          obtain ⟨old, hp, _⟩ := part_total hctx hcv hpart hnone
          obtain ⟨cv', hput, _⟩ := putPart_total hctx hcv hpart hnone hv2t
          have hmOp : store.memOp .swap [.ref a b path, v2] =
              some (old, { store with cells := store.cells.setIfInBounds a (some cv') }) := by
            cases store with | mk conts labels cells mem held =>
            unfold Store.memOp; dsimp only
            simp only [decide_eq_true halt, ↓reduceIte, MemOp.eval, hget, hp, hput]
          rcases hokAll with ⟨a', b', p', rest', hvsEq, hdead⟩ | ⟨r, store', hm', hrt, hstore', hconts, hlabels, _⟩
          · cases hvsEq
            rcases hdead with hdead | ⟨hge, _⟩
            · rw [hget] at hdead; cases hdead
            · have := hstore.cellsBound; omega
          · rw [hmOp] at hm'; simp only [Option.some.injEq, Prod.mk.injEq] at hm'
            rcases hm' with ⟨rfl, rfl⟩
            right
            refine ⟨old, { store with cells := store.cells.setIfInBounds a (some cv') },
              hmOp, hrt, hstore', hconts, hlabels, fun cid => ?_⟩
            have hswapEq := occVal_part_putPart_eq cid hp hput
            have hset := occCellsList_set_some cid (w := cv') (Array.getElem?_toList.symm ▸ hget)
            have hv2Le := occVal_evalAtom_le cid hv2
            have hoccC : occCells cid (store.cells.setIfInBounds a (some cv')) + occVal cid cv =
                occCells cid store.cells + occVal cid cv' := by
              simpa [occCells, Array.toList_setIfInBounds] using hset
            have hmemEq : sumWeighted cid env (fun i => varCountMem i .swap [aAtom, vAtom]) =
                sumWeighted cid env (fun i => varCountAtom i vAtom) := rfl
            rw [hmemEq]
            dsimp only
            omega
  | tag ha =>
    obtain ⟨v1, hv1, hv1t⟩ := atom_eval_ok henv ha
    simp only [evalAtoms, hv1, Option.some.injEq] at heval; subst heval
    cases hv1t with
    | ref hcell hpart hnone =>
      rename_i a b path _
      have halt : a < store.cells.size := hcellLt hcell
      cases hget : store.cells[a]? with
      | none => exact absurd (Array.getElem?_eq_none_iff.mp hget) (Nat.not_le.mpr halt)
      | some ov =>
        cases ov with
        | none => exact Or.inl ⟨a, b, path, [], rfl, Or.inl hget⟩
        | some cv =>
          obtain ⟨ct', hct', hcv⟩ := hstore.cellsOk a cv hget
          rw [hcell] at hct'; cases hct'
          obtain ⟨w, hp, _⟩ := part_total hctx hcv hpart hnone
          have hmOp : store.memOp .tag [.ref a b path] = some (.int (tagAt w []), store) := by
            cases store with | mk conts labels cells mem held =>
            unfold Store.memOp; dsimp only
            simp only [decide_eq_true halt, ↓reduceIte, MemOp.eval, hget, hp, Option.map_some]
          right
          refine ⟨.int (tagAt w []), store, hmOp, .int (tagAt w []), hstore, rfl, rfl, fun cid => by simp [occVal]⟩
  | focusSingle ha hd hctors hft =>
    rename_i i _
    obtain ⟨v1, hv1, hv1t⟩ := atom_eval_ok henv ha
    rw [evalAtoms, hv1] at heval
    simp only [evalAtoms, Atom.eval, Option.some.injEq] at heval; subst heval
    cases hv1t with
    | ref hcell hpart hnone =>
      rename_i a b path _
      rcases hokAll with ⟨a', b', p', rest', hvsEq, hdead⟩ | ⟨r, store', hm', hrt, hstore', hconts, hlabels, _⟩
      · cases hvsEq; exact Or.inl ⟨a, b, path, [.int i], rfl, hdead⟩
      · have hmOp : store.memOp .focus [.ref a b path, .int i] =
            some (.ref a b (path ++ [⟨none, i⟩]), store) := by
          cases store with | mk conts labels cells mem held =>
          unfold Store.memOp; dsimp only
          simp only [↓reduceIte, MemOp.eval, Int.natCast_nonneg, Int.toNat_natCast]
        rw [hmOp] at hm'; simp only [Option.some.injEq, Prod.mk.injEq] at hm'
        rcases hm' with ⟨rfl, rfl⟩
        right
        exact ⟨.ref a b (path ++ [⟨none, i⟩]), store, hmOp, hrt, hstore', hconts, hlabels,
          fun cid => by simp [occVal]⟩
  | loadL ha =>
    rcases hokAll with hdead | ⟨r, store', hmOp, hrt, hstore', hconts, hlabels, _⟩
    · exact Or.inl hdead
    · have hcells := memOp_laid_cells (Or.inl ⟨_, rfl⟩) hmOp
      obtain ⟨v1, hv1, hv1t⟩ := atom_eval_ok henv ha
      cases hv1t with
      | refL _ hcl hfol =>
        have hcl' := hcl
        simp only [checkLaid, Bool.and_eq_true] at hcl'
        have ⟨hlayChk, _⟩ := followLay_checkLay hcl'.1 hfol
        right
        refine ⟨r, store', hmOp, hrt, hstore', hconts, hlabels, fun cid => ?_⟩
        rw [hcells, checkLay_occVal_zero hctx hlayChk hrt cid]
        omega
  | storeL _ _ =>
    rcases hokAll with hdead | ⟨r, store', hmOp, hrt, hstore', hconts, hlabels, _⟩
    · exact Or.inl hdead
    · have hcells := memOp_laid_cells (Or.inr (Or.inl ⟨_, rfl⟩)) hmOp
      cases hrt with
      | unit =>
        right
        refine ⟨.unit, store', hmOp, .unit, hstore', hconts, hlabels, fun cid => ?_⟩
        rw [hcells]; simp only [Value.unit, occVal, occVals]; omega
  | swapL ha _ =>
    rcases hokAll with hdead | ⟨r, store', hmOp, hrt, hstore', hconts, hlabels, _⟩
    · exact Or.inl hdead
    · have hcells := memOp_laid_cells (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))) hmOp
      obtain ⟨v1, hv1, hv1t⟩ := atom_eval_ok henv ha
      cases hv1t with
      | refL _ hcl hfol =>
        have hcl' := hcl
        simp only [checkLaid, Bool.and_eq_true] at hcl'
        have ⟨hlayChk, _⟩ := followLay_checkLay hcl'.1 hfol
        right
        refine ⟨r, store', hmOp, hrt, hstore', hconts, hlabels, fun cid => ?_⟩
        rw [hcells, checkLay_occVal_zero hctx hlayChk hrt cid]
        omega
  | tagL _ =>
    rcases hokAll with hdead | ⟨r, store', hmOp, hrt, hstore', hconts, hlabels, _⟩
    · exact Or.inl hdead
    · have hcells := memOp_laid_cells (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))) hmOp
      cases hrt with
      | int n =>
        right
        refine ⟨.int n, store', hmOp, .int n, hstore', hconts, hlabels, fun cid => ?_⟩
        rw [hcells]; simp only [occVal]; omega
  | focusLSingle _ _ _ _ _ =>
    rcases hokAll with hdead | ⟨r, store', hmOp, hrt, hstore', hconts, hlabels, _⟩
    · exact Or.inl hdead
    · have hcells := memOp_laid_cells (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))) hmOp
      cases hrt with
      | refL hlaid hcl hfol =>
        right
        refine ⟨_, store', hmOp, .refL hlaid hcl hfol, hstore', hconts, hlabels, fun cid => ?_⟩
        rw [hcells]; simp only [occVal]; omega

/-- Helper: `checkTm` + `checkUseTm` on `Tm.case` / `Tm.caseTail` selected clause. -/
theorem selectClause_case_use {ctx : Ctx} {fuel : Nat} {S : StoreTy}
    {Γ argTys : List FTy} {vs : List Value} {ret : FTy} {eff : Row}
    (hctx : ctx.Ok) (hvs : HasVals ctx S vs argTys) :
    ∀ {clauses : List Clause} {cb : Tm} {ws : List Value},
      checkCaseClauses ctx Γ argTys clauses ret eff = true →
      checkUseCaseClauses ctx fuel Γ argTys clauses = true →
      selectClause clauses vs = some (cb, ws) →
      ∃ c bs, c ∈ clauses ∧ c.body = cb ∧ Pat.matchVals c.pats vs = some ws ∧
        HasVals ctx S ws bs ∧
        checkTm ctx (Γ ++ bs) cb ret eff = true ∧
        checkUseTm ctx fuel (Γ ++ bs) cb = true
  | [], _, _, _, _, hsel => by simp [selectClause] at hsel
  | ⟨pats, cbody, lays, plain, spots⟩ :: cs, cb, ws, hc1, hc2, hsel => by
    simp only [checkCaseClauses] at hc1
    simp only [checkUseCaseClauses] at hc2
    cases hcp : checkPats ctx pats argTys with
    | none => simp only [hcp] at hc1; cases hc1
    | some bs =>
      simp only [hcp, Bool.and_eq_true] at hc1 hc2
      simp only [selectClause] at hsel
      split at hsel
      · cases hm : Pat.matchVals pats vs with
        | some ws' =>
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          exact ⟨⟨pats, cbody, lays, plain, spots⟩, bs, List.Mem.head _, rfl, hm,
            pats_match_ok hctx (checkPats_sound hcp) hvs hm, hc1.1, hc2.1.2.2⟩
        | none =>
          simp only [hm] at hsel
          obtain ⟨c', bs', hmem, hcb, hm', hws', hc', hu'⟩ :=
            selectClause_case_use hctx hvs hc1.2 hc2.2 hsel
          exact ⟨c', bs', List.Mem.tail _ hmem, hcb, hm', hws', hc', hu'⟩
      · cases hsel

private theorem stepUseOk_of_match {ctx : Ctx} {fuel : Nat} {S S' : StoreTy}
    (hext : S.Extends S') :
    ∀ {stepRes : Step Core.State Value},
      (match stepRes with
        | .next s' => StateUseOk ctx fuel S' s'
        | .halt w => HasVal ctx S' w ctx.mainRet
        | .stuck => False) →
      match stepRes with
      | .next s' => ∃ S'', S.Extends S'' ∧ StateUseOk ctx fuel S'' s'
      | .halt w => ∃ S'', S.Extends S'' ∧ HasVal ctx S'' w ctx.mainRet
      | .stuck => False
  | .next _, h => ⟨S', hext, h⟩
  | .halt _, h => ⟨S', hext, h⟩
  | .stuck, h => h

/-- **Master Single-Step Phase-2A Preservation Theorem (`step_preserves_stateUseOk`):**
    For any `ProgramUseOk` program (with `ctx.mainEff = []`), if `StateUseOk ctx fuel S s` holds
    with cell room (`s.store.cells.size + 1 < memBase`), then:
    - `Core.step p s` NEVER hits `Fault.contUsed`, and
    - Either `Fault p s` (from `prim`, `deadLabel`, or `deadCell`), OR
      - `Core.step p s = .next s'` with `∃ S', S.Extends S' ∧ StateUseOk ctx fuel S' s'`, OR
      - `Core.step p s = .halt v` with `∃ S', S.Extends S' ∧ HasVal ctx S' v ctx.mainRet`! -/
theorem step_preserves_stateUseOk {ctx : Ctx} {fuel : Nat} {p : Core.Program} {S : StoreTy} {s : Core.State}
    (hp : ProgramUseOk ctx fuel p) (hmainEff : ctx.mainEff = [])
    (hs : StateUseOk ctx fuel S s) (hroom : s.store.cells.size + 1 < memBase) :
    Fault p s ∨
    match Core.step p s with
    | .next s' => ∃ S', S.Extends S' ∧ StateUseOk ctx fuel S' s'
    | .halt v => ∃ S', S.Extends S' ∧ HasVal ctx S' v ctx.mainRet
    | .stuck => False := by
  cases s with | mk tm env stack store =>
  rcases hs with ⟨⟨Γ, tmTy, tmEff, henv, hchk, huse, hstack⟩, hstore, hids, hcu⟩
  dsimp only at henv hchk huse hstack hstore hids hcu hroom
  have hbud0 : ContBudget store.conts (fun cid => liveStateOcc cid ⟨tm, env, stack, store⟩) :=
    ⟨hcu.atMostOne, hcu.live⟩
  match tm with
  | .ret a =>
    simp only [checkTm, beq_iff_eq] at hchk
    obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv (inferAtom_sound hchk)
    right
    have hdel := (deliver_leave_use_ok hp stack.length stack (Nat.le_refl _)).1
      hvt hstack hstore hids hbud0 (fun cid => by
        have h1 := occVal_evalAtom_le cid hv
        unfold liveStateOcc liveEnvOcc; dsimp only
        have heq : (fun i => maxUsesTm i (.ret a)) = (fun i => varCountAtom i a) := by
          funext i; simp [maxUsesTm]
        rw [heq]; omega)
    simp only [Core.step, hv]
    cases hd : deliver p v stack store with
    | next s' => rw [hd] at hdel; exact ⟨S, StoreTy.Extends.refl S, hdel⟩
    | halt w => rw [hd] at hdel; exact ⟨S, StoreTy.Extends.refl S, hdel⟩
    | stuck => rw [hd] at hdel; exact hdel
  | .let_ rhs body =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases hr : inferRhs ctx Γ rhs with
    | none => simp only [hr] at hchk; cases hchk
    | some t =>
      simp only [hr, Bool.and_eq_true] at hchk huse
      have hrhs := inferRhs_sound hr
      have hvar := huse.1
      have hbodyUse := huse.2.2
      -- Evaluate `rhs`: only `.prim` can fail (giving `Fault.prim`).
      have hstepRhs : (∃ prim args vs, rhs = .prim prim args ∧ evalAtoms env args = some vs ∧ prim.eval vs = none) ∨
          ∃ v, rhs.eval env = some v ∧ HasVal ctx S v t := by
        cases hrhs with
        | atom ha =>
          obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv ha
          exact Or.inr ⟨v, hv, hvt⟩
        | place hpl =>
          obtain ⟨v, hv, hvt⟩ := place_eval_ok hp.prog.ctxOk henv hpl
          exact Or.inr ⟨v, hv, hvt⟩
        | prim hsig hargs =>
          rename_i pOp _ _
          obtain ⟨vs, hvs, _⟩ := atoms_eval_ok henv hargs
          cases hpe : pOp.eval vs with
          | none => exact Or.inl ⟨_, _, vs, rfl, hvs, hpe⟩
          | some v =>
            obtain ⟨rEq, n, rfl⟩ := prim_eval_int_val hsig hpe
            rw [rEq]; exact Or.inr ⟨.int n, by simp [Rhs.eval, hvs, hpe], .int n⟩
        | unit => exact Or.inr ⟨.unit, by simp [Rhs.eval, evalAtoms, Value.unit], .unit⟩
        | construct hctor hargs =>
          obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv hargs
          exact Or.inr ⟨.data _ vs, by simp [Rhs.eval, hvs], .data hctor hvst⟩
        | closure hfn hcaps =>
          obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv hcaps
          exact Or.inr ⟨.clo _ vs, by simp [Rhs.eval, hvs], .clo hfn hvst⟩
      rcases hstepRhs with ⟨prim, args, vs, rfl, hvs, hpe⟩ | ⟨v, hv, hvt⟩
      · exact Or.inl (.prim rfl hvs hpe)
      · right; simp only [Core.step, hv]
        refine ⟨S, StoreTy.Extends.refl S,
          { env_tm := ⟨Γ ++ [t], tmTy, tmEff, henv.append (.cons hvt .nil), hchk, hbodyUse, hstack⟩
            storeOk := hstore
            ids := hids
            contUnique := contUnique_of_budget hbud0 (fun cid => by
              have hbv := maxUses_mul_occVal_le hp.prog.ctxOk hp.oneShot hstore.oneShot
                (henv.append (.cons hvt .nil)) (checkUseTm_varUses hbodyUse) cid env.length (by simp)
              have hbv' : maxUsesTm env.length body * occVal cid v ≤ occVal cid v := by
                simpa [List.getD_eq_getElem?_getD] using hbv
              have hrLe := occVal_evalRhs_le cid hrhs hv
              have hsum := sumWeighted_append_singleton cid env v (fun i => maxUsesTm i body)
              have hadd := sumWeighted_add cid env (fun i => varCountRhs i rhs) (fun i => maxUsesTm i body)
              have hmaxEq : (fun i => maxUsesTm i (.let_ rhs body)) =
                  (fun i => varCountRhs i rhs + maxUsesTm i body) := by
                funext i; simp [maxUsesTm]
              unfold liveStateOcc liveEnvOcc; dsimp only
              rw [hmaxEq, hadd, hsum]; omega) }⟩
  | .call f args body =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases hf : inferAtom Γ f with
    | none => simp only [hf] at hchk; cases hchk
    | some fty =>
      simp only [hf] at hchk huse
      cases fty with
      | fn ps r feff u ts =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk huse
        rcases hchk with ⟨⟨hargs, hle⟩, hbodyChk⟩
        have hbodyUse := huse.2.2
        obtain ⟨fv, hfv, hfvt⟩ := atom_eval_ok henv (inferAtom_sound hf)
        obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv (inferAtoms_sound hargs)
        have hst' := StackOkU.call ((Row.leBool_iff _ _).mp hle) henv hbodyChk hbodyUse hstack
        have happ := apply_fnVal_use_ok hp hfvt hvst hst' hstore (hids.pushNonId rfl) hbud0 (fun cid => by
          have h1 := occVal_evalAtom_le cid hfv
          have h2 := occVals_evalAtoms_le cid hvs
          have hadd1 := sumWeighted_add cid env (fun i => varCountAtom i f) (fun i => varCountAtoms i args)
          have hadd2 := sumWeighted_add cid env (fun i => varCountAtom i f + varCountAtoms i args) (fun i => maxUsesTm i body)
          have hmaxEq : (fun i => maxUsesTm i (.call f args body)) =
              (fun i => varCountAtom i f + varCountAtoms i args + maxUsesTm i body) := by
            funext i; simp [maxUsesTm]
          unfold liveStateOcc liveEnvOcc; dsimp only
          simp only [liveStackOcc, liveFrameOcc, liveEnvOcc]
          rw [hmaxEq, hadd2, hadd1]; omega)
        cases hfvt with
        | clo _ _ =>
          right; simp only [Core.step, apply, evalCall, hfv, hvs]
          exact stepUseOk_of_match (StoreTy.Extends.refl S) (by simpa using happ)
        | cont _ =>
          rename_i cid
          cases hvst with
          | cons _ hnil =>
            cases hnil
            dsimp only at happ
            rcases happ with hnone | ⟨seg, conts', htake, hdel⟩
            · exact False.elim (contUnique_no_contUsed hcu rfl hfv hnone)
            · right; simp only [Core.step, apply, evalCall, hfv, hvs, htake]
              exact stepUseOk_of_match (StoreTy.Extends.refl S) hdel
      | label rg τ =>
        cases args with
        | nil => cases hchk
        | cons a rest =>
          cases rest with
          | cons _ _ => cases hchk
          | nil =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hchk
            obtain ⟨fv, hfv, hfvt⟩ := atom_eval_ok henv (inferAtom_sound hf)
            obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv (inferAtom_sound hchk.1)
            cases hfvt with
            | label hlab =>
              rename_i lid
              cases hfl : findLabel Frame.asLabel lid stack with
              | none => exact Or.inl (.deadLabel lid rfl hfv hfl)
              | some ab =>
                rcases ab with ⟨above, below⟩
                obtain ⟨t', e', hl', hsp, hno, hbe⟩ := findLabel_use_spec hstack hfl
                rw [hlab] at hl'; cases hl'
                have hfl' : findLabel Frame.asLabel lid (.call env body :: stack) =
                    some (.call env body :: above, below) := by
                  simp [findLabel, Frame.asLabel, hfl]
                have hst' := StackOkU.call (Row.le_refl _) henv hchk.2 huse.2 hstack
                have hlv := (deliver_leave_use_ok hp (.call env body :: stack).length
                  (.call env body :: stack) (Nat.le_refl _)).2
                  (above := .call env body :: above) (fr := .label lid) (by simp [hsp]) hst'
                  (fun fr hfr => by cases hfr with | head => rfl | tail _ h => exact hno fr h)
                  (by simp [Frame.isTarget]) (.yield hvt) hbe hstore (hids.pushNonId rfl) hbud0 (fun cid => by
                    have h2 := occVal_evalAtom_le cid hv
                    have hspOcc : liveStackOcc cid stack =
                        liveStackOcc cid above + liveFrameOcc cid (.label lid) + liveStackOcc cid below := by
                      rw [hsp, liveStackOcc_append, liveStackOcc]; omega
                    have hadd1 := sumWeighted_add cid env (fun i => varCountAtom i f) (fun i => varCountAtoms i [a])
                    have hadd2 := sumWeighted_add cid env (fun i => varCountAtom i f + varCountAtoms i [a]) (fun i => maxUsesTm i body)
                    have hmaxEq : (fun i => maxUsesTm i (.call f [a] body)) =
                        (fun i => varCountAtom i f + varCountAtoms i [a] + maxUsesTm i body) := by
                      funext i; simp [maxUsesTm]
                    have h1a : sumWeighted cid env (fun i => varCountAtom i a) ≤
                        sumWeighted cid env (fun i => varCountAtoms i [a]) :=
                      sumWeighted_mono cid env (fun i _ => by simp [varCountAtoms])
                    unfold liveStateOcc liveEnvOcc; dsimp only
                    simp only [occAfter, liveFrameOcc] at hspOcc ⊢
                    simp only [liveStackOcc, liveFrameOcc, liveEnvOcc]
                    rw [hmaxEq, hadd2, hadd1]; omega)
                right; simp only [Core.step, apply, evalCall, evalAtoms, hfv, hv, hfl']
                exact stepUseOk_of_match (StoreTy.Extends.refl S) hlv
      | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | never => cases hchk
  | .tail f args =>
    simp only [checkTm] at hchk
    cases hf : inferAtom Γ f with
    | none => simp only [hf] at hchk; cases hchk
    | some fty =>
      simp only [hf] at hchk
      cases fty with
      | fn ps r feff u ts =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk with ⟨⟨rfl, hargs⟩, hle⟩
        obtain ⟨fv, hfv, hfvt⟩ := atom_eval_ok henv (inferAtom_sound hf)
        obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv (inferAtoms_sound hargs)
        have happ := apply_fnVal_use_ok hp hfvt hvst (hstack.weakenEff ((Row.leBool_iff _ _).mp hle))
          hstore hids hbud0 (fun cid => by
            have h1 := occVal_evalAtom_le cid hfv
            have h2 := occVals_evalAtoms_le cid hvs
            have hadd := sumWeighted_add cid env (fun i => varCountAtom i f) (fun i => varCountAtoms i args)
            have hmaxEq : (fun i => maxUsesTm i (.tail f args)) =
                (fun i => varCountAtom i f + varCountAtoms i args) := by
              funext i; simp [maxUsesTm]
            unfold liveStateOcc liveEnvOcc; dsimp only
            rw [hmaxEq, hadd]; omega)
        cases hfvt with
        | clo _ _ =>
          right; simp only [Core.step, apply, evalCall, hfv, hvs]
          exact stepUseOk_of_match (StoreTy.Extends.refl S) (by simpa using happ)
        | cont _ =>
          cases hvst with
          | cons _ hnil =>
            cases hnil
            dsimp only at happ
            rcases happ with hnone | ⟨seg, conts', htake, hdel⟩
            · exact False.elim (contUnique_no_contUsed hcu rfl hfv hnone)
            · right; simp only [Core.step, apply, evalCall, hfv, hvs, htake]
              exact stepUseOk_of_match (StoreTy.Extends.refl S) hdel
      | label rg τ =>
        cases args with
        | nil => cases hchk
        | cons a rest =>
          cases rest with
          | cons _ _ => cases hchk
          | nil =>
            simp only [beq_iff_eq] at hchk
            obtain ⟨fv, hfv, hfvt⟩ := atom_eval_ok henv (inferAtom_sound hf)
            obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv (inferAtom_sound hchk)
            cases hfvt with
            | label hlab =>
              rename_i lid
              cases hfl : findLabel Frame.asLabel lid stack with
              | none => exact Or.inl (.deadLabel lid rfl hfv hfl)
              | some ab =>
                rcases ab with ⟨above, below⟩
                obtain ⟨t', e', hl', hsp, hno, hbe⟩ := findLabel_use_spec hstack hfl
                rw [hlab] at hl'; cases hl'
                have hlv := (deliver_leave_use_ok hp stack.length stack (Nat.le_refl _)).2
                  hsp hstack hno (by simp [Frame.isTarget]) (.yield hvt) hbe hstore hids hbud0 (fun cid => by
                    have h2 := occVal_evalAtom_le cid hv
                    have hspOcc : liveStackOcc cid stack =
                        liveStackOcc cid above + liveFrameOcc cid (.label lid) + liveStackOcc cid below := by
                      rw [hsp, liveStackOcc_append, liveStackOcc]; omega
                    have hadd := sumWeighted_add cid env (fun i => varCountAtom i f) (fun i => varCountAtoms i [a])
                    have hmaxEq : (fun i => maxUsesTm i (.tail f [a])) =
                        (fun i => varCountAtom i f + varCountAtoms i [a]) := by
                      funext i; simp [maxUsesTm]
                    have h1a : sumWeighted cid env (fun i => varCountAtom i a) ≤
                        sumWeighted cid env (fun i => varCountAtoms i [a]) :=
                      sumWeighted_mono cid env (fun i _ => by simp [varCountAtoms])
                    unfold liveStateOcc liveEnvOcc; dsimp only
                    simp only [occAfter, liveFrameOcc] at hspOcc ⊢
                    rw [hmaxEq, hadd]; omega)
                right; simp only [Core.step, apply, evalCall, evalAtoms, hfv, hv, hfl]
                exact stepUseOk_of_match (StoreTy.Extends.refl S) hlv
      | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | never => cases hchk
  | .handle retFn ops caps thunk body =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases h1 : inferAtoms Γ caps with
    | none => simp only [h1] at hchk; cases hchk
    | some capTys =>
      cases h2 : inferAtom Γ thunk with
      | none => simp only [h1, h2] at hchk; cases hchk
      | some tty =>
        cases tty with
        | fn ps thunkRet thunkEff u ts =>
          cases ps with
          | cons _ _ => simp only [h1, h2] at hchk; cases hchk
          | nil =>
            cases h3 : ctx.fn? retFn with
            | none => simp only [h1, h2, h3] at hchk; cases hchk
            | some retSig =>
              simp only [h1, h2, h3, Bool.and_eq_true, beq_iff_eq] at hchk huse
              rcases hchk with ⟨⟨⟨⟨⟨hrc, hrp⟩, hre⟩, hrow⟩, hops⟩, hbodyChk⟩
              obtain ⟨cvs, hcvs, hcvst⟩ := atoms_eval_ok henv (inferAtoms_sound h1)
              obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv (inferAtom_sound h2)
              have hHok : HandlerOk ctx S ⟨retFn, ops, cvs⟩ thunkRet retSig.ret tmEff :=
                .mk hcvst h3 hrc hrp rfl ((Row.leBool_iff _ _).mp hre) (checkHandlerOps_sound hops)
              have hzc : ∀ cid, occVals cid cvs = 0 := by
                intro cid
                have hcapsDup : ∀ ct ∈ capTys, ctx.useOf fuel ct = .dup := by
                  intro ct hct
                  have hdupB := (List.all_eq_true.mp huse.2.1.1) ct (by rw [hrc]; exact hct)
                  cases hu : ctx.useOf fuel ct <;> simp [hu, UseClass.mayCopy] at hdupB ⊢
                exact hcvst.occVals_zero_of_dup hp.prog.ctxOk hp.oneShot hstore.oneShot hcapsDup cid
              have hst' := StackOkU.handler (id := store.labels) hHok ((Row.leBool_iff _ _).mp hrow) hzc
                (.call (Row.le_refl _) henv hbodyChk huse.2.2 hstack)
              have happ := apply_fnVal_use_ok hp htvt .nil hst' hstore.bumpLabel
                ((hids.pushNonId rfl).pushFresh rfl) hbud0 (fun cid => by
                  have hca := occVals_evalAtoms_le cid hcvs
                  have hta := occVal_evalAtom_le cid htv
                  have hadd1 := sumWeighted_add cid env (fun i => varCountAtoms i caps) (fun i => varCountAtom i thunk)
                  have hadd2 := sumWeighted_add cid env (fun i => varCountAtoms i caps + varCountAtom i thunk) (fun i => maxUsesTm i body)
                  have hmaxEq : (fun i => maxUsesTm i (.handle retFn ops caps thunk body)) =
                      (fun i => varCountAtoms i caps + varCountAtom i thunk + maxUsesTm i body) := by
                    funext i; simp [maxUsesTm]
                  unfold liveStateOcc liveEnvOcc; dsimp only
                  simp only [occVals, Nat.add_zero, liveStackOcc, liveFrameOcc, liveEnvOcc]
                  rw [hmaxEq, hadd2, hadd1]; omega)
              obtain ⟨fn, fnCaps, _, rfl, _, _, _, _, _⟩ := htvt.fn_nil_is_clo
              right; simp only [Core.step, apply, evalCall, evalAtoms, hcvs, htv]
              exact stepUseOk_of_match (StoreTy.Extends.refl S) (by simpa using happ)
        | _ => simp only [h1, h2] at hchk; cases hchk
  | .handleTail retFn ops caps thunk =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases h1 : inferAtoms Γ caps with
    | none => simp only [h1] at hchk; cases hchk
    | some capTys =>
      cases h2 : inferAtom Γ thunk with
      | none => simp only [h1, h2] at hchk; cases hchk
      | some tty =>
        cases tty with
        | fn ps thunkRet thunkEff u ts =>
          cases ps with
          | cons _ _ => simp only [h1, h2] at hchk; cases hchk
          | nil =>
            cases h3 : ctx.fn? retFn with
            | none => simp only [h1, h2, h3] at hchk; cases hchk
            | some retSig =>
              simp only [h1, h2, h3, Bool.and_eq_true, beq_iff_eq] at hchk huse
              rcases hchk with ⟨⟨⟨⟨⟨hrc, hrp⟩, hro⟩, hre⟩, hrow⟩, hops⟩
              obtain ⟨cvs, hcvs, hcvst⟩ := atoms_eval_ok henv (inferAtoms_sound h1)
              obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv (inferAtom_sound h2)
              have hHok : HandlerOk ctx S ⟨retFn, ops, cvs⟩ thunkRet tmTy tmEff :=
                .mk hcvst h3 hrc hrp hro ((Row.leBool_iff _ _).mp hre) (checkHandlerOps_sound hops)
              have hzc : ∀ cid, occVals cid cvs = 0 := by
                intro cid
                have hcapsDup : ∀ ct ∈ capTys, ctx.useOf fuel ct = .dup := by
                  intro ct hct
                  have hdupB := (List.all_eq_true.mp huse.2) ct (by rw [hrc]; exact hct)
                  cases hu : ctx.useOf fuel ct <;> simp [hu, UseClass.mayCopy] at hdupB ⊢
                exact hcvst.occVals_zero_of_dup hp.prog.ctxOk hp.oneShot hstore.oneShot hcapsDup cid
              have hst' := StackOkU.handler (id := store.labels) hHok ((Row.leBool_iff _ _).mp hrow) hzc hstack
              have happ := apply_fnVal_use_ok hp htvt .nil hst' hstore.bumpLabel
                (hids.pushFresh rfl) hbud0 (fun cid => by
                  have hca := occVals_evalAtoms_le cid hcvs
                  have hta := occVal_evalAtom_le cid htv
                  have hadd := sumWeighted_add cid env (fun i => varCountAtoms i caps) (fun i => varCountAtom i thunk)
                  have hmaxEq : (fun i => maxUsesTm i (.handleTail retFn ops caps thunk)) =
                      (fun i => varCountAtoms i caps + varCountAtom i thunk) := by
                    funext i; simp [maxUsesTm]
                  unfold liveStateOcc liveEnvOcc; dsimp only
                  simp only [occVals, Nat.add_zero, liveStackOcc, liveFrameOcc]
                  rw [hmaxEq, hadd]; omega)
              obtain ⟨fn, fnCaps, _, rfl, _, _, _, _, _⟩ := htvt.fn_nil_is_clo
              right; simp only [Core.step, apply, evalCall, evalAtoms, hcvs, htv]
              exact stepUseOk_of_match (StoreTy.Extends.refl S) (by simpa using happ)
        | _ => simp only [h1, h2] at hchk; cases hchk
  | .raise op args =>
    simp only [checkTm] at hchk
    cases hop : ctx.op? op with
    | none => simp only [hop] at hchk; cases hchk
    | some opSig =>
      simp only [hop, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hterm, hmem⟩, hargs⟩
      obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv (inferAtoms_sound hargs)
      have hndStack : (stackIds stack).Nodup := (List.nodup_append.mp hids.nodup).1
      have hnotOut : op ∉ ctx.mainEff := by rw [hmainEff]; simp
      obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsp, hfid, htar, hno, hh, _, hzc, harm, _, hbe⟩ :=
        findHandler_use_spec hstack hndStack (by simpa using hmem) hnotOut
      cases hh with
      | mk hcaps _ _ _ _ _ hopsOk =>
        obtain ⟨opSig', armSig, hopSig', harmFn, harmCaps, harmRet, harmEff, harmParams⟩ :=
          hopsOk _ d.arm harm
        rw [hop] at hopSig'; cases hopSig'
        rw [hterm] at harmParams
        have hargs' : HasVals ctx S vs armSig.params := by rw [harmParams]; exact hvst
        have hcaps' : HasVals ctx S d.handler.caps armSig.caps := by rw [harmCaps]; exact hcaps
        have hafter : AfterOk ctx S (.invoke d.arm d.handler.caps vs) hOut midEff := by
          rw [← harmRet]; exact .invoke harmFn hcaps' hargs' harmEff
        have hlv := (deliver_leave_use_ok hp stack.length stack (Nat.le_refl _)).2
          hsp hstack hno htar hafter hbe hstore hids hbud0 (fun cid => by
            have h1 := occVals_evalAtoms_le cid hvs
            have h2 := hzc cid
            have hspOcc : liveStackOcc cid stack =
                liveStackOcc cid d.above + liveFrameOcc cid fr + liveStackOcc cid d.below := by
              rw [hsp, liveStackOcc_append, liveStackOcc]; omega
            have hmaxEq : (fun i => maxUsesTm i (.raise op args)) = (fun i => varCountAtoms i args) := by
              funext i; simp [maxUsesTm]
            unfold liveStateOcc liveEnvOcc; dsimp only
            simp only [occAfter]
            rw [hmaxEq]; omega)
        right; simp only [Core.step, hvs, hfind]
        cases hl : leave p (.handler d.id) (.invoke d.arm d.handler.caps vs) stack store with
        | next s' => rw [hl] at hlv; exact ⟨S, StoreTy.Extends.refl S, hlv⟩
        | halt w => rw [hl] at hlv; exact ⟨S, StoreTy.Extends.refl S, hlv⟩
        | stuck => rw [hl] at hlv; exact hlv
  | .perform op args body =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases hop : ctx.op? op with
    | none => simp only [hop] at hchk; cases hchk
    | some opSig =>
      simp only [hop] at hchk huse
      cases hres : opSig.resume with
      | none => simp only [hres] at hchk; cases hchk
      | some rp =>
        rcases rp with ⟨resTy, resUse⟩
        simp only [hres, Bool.and_eq_true, beq_iff_eq] at hchk huse
        rcases hchk with ⟨⟨hmem, hargs⟩, hbodyChk⟩
        rcases huse with ⟨_, ⟨hresNotCopy, _⟩, hbodyUse⟩
        have hresMayCopy : resUse.mayCopy = false := by
          cases hm : resUse.mayCopy <;> simp [hm] at hresNotCopy ⊢
        obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv (inferAtoms_sound hargs)
        have hndStack : (stackIds stack).Nodup := (List.nodup_append.mp hids.nodup).1
        have hnotOut : op ∉ ctx.mainEff := by rw [hmainEff]; simp
        obtain ⟨d, fr, hIn, hOut, hEff, midEff, hfind, hsp, hfid, _, _, hh, hrow, hzc, harm, hab, hbe⟩ :=
          findHandler_use_spec hstack hndStack (by simpa using hmem) hnotOut
        have hseg : StackOkU ctx fuel S (.call env body :: d.above ++ [.handler d.id d.handler])
            resTy tmEff hOut midEff :=
          .call (Row.le_refl _) henv hbodyChk hbodyUse
            (hab.append (.handler hh hrow hzc (.nil (Row.le_refl _))))
        obtain ⟨hext, hstore'⟩ := hstore.pushCont hresMayCopy hseg
        cases hh with
        | mk hcaps _ _ _ _ _ hopsOk =>
          obtain ⟨opSig', armSig, hopSig', harmFn, harmCaps, harmRet, harmEff, harmParams⟩ :=
            hopsOk _ d.arm harm
          rw [hop] at hopSig'; cases hopSig'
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
          have hbelow' : StackOkU ctx fuel (S.addCont store.conts.length (resTy, hOut, midEff, resUse))
              d.below armSig.ret armSig.eff ctx.mainRet ctx.mainEff := by
            rw [harmRet]; exact (hbe.mono hext).weakenEff harmEff
          rw [hsp] at hids
          have hids' := hids.moveToCont (h := d.handler) (ρ := env) (body := body) hfid
          have hbud' := hbud0.of_pushCont (seg := .call env body :: d.above ++ [.handler d.id d.handler])
          obtain ⟨s', hs', hok⟩ := callFn_use_ok hp harmFn hcaps' hargs' hbelow' hstore' hids' hbud' (fun cid => by
            have h1 := occVals_evalAtoms_le cid hvs
            have h2 := hzc cid
            have hspOcc : liveStackOcc cid stack =
                liveStackOcc cid d.above + liveFrameOcc cid fr + liveStackOcc cid d.below := by
              rw [hsp, liveStackOcc_append, liveStackOcc]; omega
            have hadd := sumWeighted_add cid env (fun i => varCountAtoms i args) (fun i => maxUsesTm i body)
            have hmaxEq : (fun i => maxUsesTm i (.perform op args body)) =
                (fun i => varCountAtoms i args + maxUsesTm i body) := by
              funext i; simp [maxUsesTm]
            have hpushOcc : liveContsOcc cid (store.conts ++ [some (.call env body :: d.above ++ [.handler d.id d.handler])]) =
                liveContsOcc cid store.conts + liveEnvOcc cid env body + liveStackOcc cid d.above + occVals cid d.handler.caps := by
              simp only [liveContsOcc_append_some, liveStackOcc, liveStackOcc_append, liveFrameOcc, Nat.add_zero]
              omega
            have hargsOcc : occVals cid (vs ++ [.cont store.conts.length]) =
                occVals cid vs + (if cid == store.conts.length then 1 else 0) := by
              rw [occVals_append]; simp only [occVals, occVal]
              by_cases h : cid = store.conts.length
              · subst h; simp
              · have h1 : (cid == store.conts.length) = false := beq_eq_false_iff_ne.mpr h
                have h2 : (store.conts.length == cid) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
                simp [h1, h2]
            rw [hpushOcc, hargsOcc]
            by_cases hcid : cid = store.conts.length
            · subst hcid
              have hzero := hbud0.at_length_zero
              unfold liveStateOcc liveEnvOcc at hzero ⊢; dsimp only at hzero ⊢
              simp only [beq_self_eq_true, ↓reduceIte]
              rw [hmaxEq, hadd] at hzero; omega
            · simp only [beq_eq_false_iff_ne.mpr hcid, Bool.false_eq_true, ↓reduceIte]
              unfold liveStateOcc liveEnvOcc; dsimp only
              rw [hmaxEq, hadd]; omega)
          right; simp only [Core.step, hvs, hfind]
          rw [hs']; exact ⟨_, hext, hok⟩
  | .label thunk body =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases ht : inferAtom Γ thunk with
    | none => simp only [ht] at hchk; cases hchk
    | some ty =>
      simp only [ht] at hchk huse
      cases ty with
      | fn ps τ' teff u ts =>
        match ps with
        | [.label rg τ] =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk huse
          rcases hchk with ⟨⟨rfl, hle⟩, hbodyChk⟩
          obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv (inferAtom_sound ht)
          obtain ⟨hext, hstore'⟩ := hstore.addLabelStore (t := τ)
          have hlabVal : HasVal ctx (S.addLabel store.labels τ) (.label store.labels) (.label rg τ) :=
            .label (by simp [StoreTy.addLabel])
          have hst' := StackOkU.label (id := store.labels) (by simp [StoreTy.addLabel])
            (.call ((Row.leBool_iff _ _).mp hle) (henv.mono hext) hbodyChk huse.2.2 (hstack.mono hext))
          have happ := apply_fnVal_use_ok hp (htvt.mono hext) (.cons hlabVal .nil) hst' hstore'
            ((hids.pushNonId rfl).pushFresh rfl) hbud0 (fun cid => by
              have h1 := occVal_evalAtom_le cid htv
              have hadd := sumWeighted_add cid env (fun i => varCountAtom i thunk) (fun i => maxUsesTm i body)
              have hmaxEq : (fun i => maxUsesTm i (.label thunk body)) =
                  (fun i => varCountAtom i thunk + maxUsesTm i body) := by
                funext i; simp [maxUsesTm]
              unfold liveStateOcc liveEnvOcc; dsimp only
              simp only [occVals, occVal, Nat.add_zero, liveStackOcc, liveFrameOcc, liveEnvOcc]
              rw [hmaxEq, hadd]; omega)
          rcases htvt.fn_singleton_cases with ⟨fn, fnCaps, rfl⟩ | ⟨cid, rfl⟩
          · right; simp only [Core.step, apply, evalScope, htv]
            exact stepUseOk_of_match hext (by simpa using happ)
          · dsimp only at happ
            rcases happ with hnone | ⟨seg, conts', htake, hdel⟩
            · exact False.elim (contUnique_no_contUsed hcu rfl htv hnone)
            · right; simp only [Core.step, apply, evalScope, htv, htake]
              exact stepUseOk_of_match hext hdel
        | [] | _ :: _ :: _ | [.int] | [.unit] | [.data _] | [.fn ..] | [.ref ..] | [.refL ..] | [.never] =>
          simp only at hchk; cases hchk
      | _ => cases hchk
  | .labelTail thunk =>
    simp only [checkTm] at hchk
    cases ht : inferAtom Γ thunk with
    | none => simp only [ht] at hchk; cases hchk
    | some ty =>
      simp only [ht] at hchk
      cases ty with
      | fn ps τ' teff u ts =>
        match ps with
        | [.label rg τ] =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          rcases hchk with ⟨⟨rfl, rfl⟩, hle⟩
          obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv (inferAtom_sound ht)
          obtain ⟨hext, hstore'⟩ := hstore.addLabelStore (t := τ)
          have hlabVal : HasVal ctx (S.addLabel store.labels τ) (.label store.labels) (.label rg τ) :=
            .label (by simp [StoreTy.addLabel])
          have hst' := StackOkU.label (id := store.labels) (by simp [StoreTy.addLabel])
            ((hstack.mono hext).weakenEff ((Row.leBool_iff _ _).mp hle))
          have happ := apply_fnVal_use_ok hp (htvt.mono hext) (.cons hlabVal .nil) hst' hstore'
            (hids.pushFresh rfl) hbud0 (fun cid => by
              have h1 := occVal_evalAtom_le cid htv
              have hmaxEq : (fun i => maxUsesTm i (.labelTail thunk)) = (fun i => varCountAtom i thunk) := by
                funext i; simp [maxUsesTm]
              unfold liveStateOcc liveEnvOcc; dsimp only
              simp only [occVals, occVal, Nat.add_zero, liveStackOcc, liveFrameOcc]
              rw [hmaxEq]; omega)
          rcases htvt.fn_singleton_cases with ⟨fn, fnCaps, rfl⟩ | ⟨cid, rfl⟩
          · right; simp only [Core.step, apply, evalScope, htv]
            exact stepUseOk_of_match hext (by simpa using happ)
          · dsimp only at happ
            rcases happ with hnone | ⟨seg, conts', htake, hdel⟩
            · exact False.elim (contUnique_no_contUsed hcu rfl htv hnone)
            · right; simp only [Core.step, apply, evalScope, htv, htake]
              exact stepUseOk_of_match hext hdel
        | [] | _ :: _ :: _ | [.int] | [.unit] | [.data _] | [.fn ..] | [.ref ..] | [.refL ..] | [.never] =>
          simp only at hchk; cases hchk
      | _ => cases hchk
  | .guard cl thunk body =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases hc : inferAtom Γ cl with
    | none => simp only [hc] at hchk; cases hchk
    | some cty =>
      cases cty with
      | fn cps cRet ceff cu cts =>
        cases cps with
        | cons _ _ => simp only [hc] at hchk; cases hchk
        | nil =>
          cases ceff with
          | cons _ _ => simp only [hc] at hchk; cases hchk
          | nil =>
            cases ht : inferAtom Γ thunk with
            | none => simp only [hc, ht] at hchk; cases hchk
            | some tty =>
              cases tty with
              | fn tps tRet teff tu tts =>
                cases tps with
                | cons _ _ => simp only [hc, ht] at hchk; cases hchk
                | nil =>
                  simp only [hc, ht, Bool.and_eq_true] at hchk huse
                  obtain ⟨cv, hcv, hcvt⟩ := atom_eval_ok henv (inferAtom_sound hc)
                  obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv (inferAtom_sound ht)
                  obtain ⟨cfn, ccaps, csig, rfl, hcfn, hccaps, hcps, _, hceff⟩ := hcvt.fn_nil_is_clo
                  obtain ⟨tfn, tcaps, _, rfl, _, _, _, _, _⟩ := htvt.fn_nil_is_clo
                  have hst' := StackOkU.guard hcfn hccaps hcps hceff
                    (.call ((Row.leBool_iff _ _).mp hchk.1) henv hchk.2 huse.2.2 hstack)
                  have happ := apply_fnVal_use_ok hp htvt .nil hst' hstore
                    ((hids.pushNonId rfl).pushNonId rfl) hbud0 (fun cid => by
                      have h1 := occVal_evalAtom_le cid hcv
                      have h2 := occVal_evalAtom_le cid htv
                      have hadd1 := sumWeighted_add cid env (fun i => varCountAtom i cl) (fun i => varCountAtom i thunk)
                      have hadd2 := sumWeighted_add cid env (fun i => varCountAtom i cl + varCountAtom i thunk) (fun i => maxUsesTm i body)
                      have hmaxEq : (fun i => maxUsesTm i (.guard cl thunk body)) =
                          (fun i => varCountAtom i cl + varCountAtom i thunk + maxUsesTm i body) := by
                        funext i; simp [maxUsesTm]
                      unfold liveStateOcc liveEnvOcc; dsimp only
                      simp only [occVal, occVals, Nat.add_zero, liveStackOcc, liveFrameOcc, liveEnvOcc] at h1 h2 ⊢
                      rw [hmaxEq, hadd2, hadd1]; omega)
                  right; simp only [Core.step, apply, evalClosure, evalCall, evalAtoms, hcv, htv]
                  exact stepUseOk_of_match (StoreTy.Extends.refl S) (by simpa using happ)
              | _ => simp only [hc, ht] at hchk; cases hchk
      | _ => simp only [hc] at hchk; cases hchk
  | .guardTail cl thunk =>
    simp only [checkTm] at hchk
    cases hc : inferAtom Γ cl with
    | none => simp only [hc] at hchk; cases hchk
    | some cty =>
      cases cty with
      | fn cps cRet ceff cu cts =>
        cases cps with
        | cons _ _ => simp only [hc] at hchk; cases hchk
        | nil =>
          cases ceff with
          | cons _ _ => simp only [hc] at hchk; cases hchk
          | nil =>
            cases ht : inferAtom Γ thunk with
            | none => simp only [hc, ht] at hchk; cases hchk
            | some tty =>
              cases tty with
              | fn tps tRet teff tu tts =>
                cases tps with
                | cons _ _ => simp only [hc, ht] at hchk; cases hchk
                | nil =>
                  simp only [hc, ht, Bool.and_eq_true, beq_iff_eq] at hchk
                  rcases hchk with ⟨rfl, hle⟩
                  obtain ⟨cv, hcv, hcvt⟩ := atom_eval_ok henv (inferAtom_sound hc)
                  obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv (inferAtom_sound ht)
                  obtain ⟨cfn, ccaps, csig, rfl, hcfn, hccaps, hcps, _, hceff⟩ := hcvt.fn_nil_is_clo
                  obtain ⟨tfn, tcaps, _, rfl, _, _, _, _, _⟩ := htvt.fn_nil_is_clo
                  have hst' := StackOkU.guard hcfn hccaps hcps hceff
                    (hstack.weakenEff ((Row.leBool_iff _ _).mp hle))
                  have happ := apply_fnVal_use_ok hp htvt .nil hst' hstore
                    (hids.pushNonId rfl) hbud0 (fun cid => by
                      have h1 := occVal_evalAtom_le cid hcv
                      have h2 := occVal_evalAtom_le cid htv
                      have hadd := sumWeighted_add cid env (fun i => varCountAtom i cl) (fun i => varCountAtom i thunk)
                      have hmaxEq : (fun i => maxUsesTm i (.guardTail cl thunk)) =
                          (fun i => varCountAtom i cl + varCountAtom i thunk) := by
                        funext i; simp [maxUsesTm]
                      unfold liveStateOcc liveEnvOcc; dsimp only
                      simp only [occVal, occVals, Nat.add_zero, liveStackOcc, liveFrameOcc] at h1 h2 ⊢
                      rw [hmaxEq, hadd]; omega)
                  right; simp only [Core.step, apply, evalClosure, evalCall, evalAtoms, hcv, htv]
                  exact stepUseOk_of_match (StoreTy.Extends.refl S) (by simpa using happ)
              | _ => simp only [hc, ht] at hchk; cases hchk
      | _ => simp only [hc] at hchk; cases hchk
  | .cancel k body =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases hk : inferAtom Γ k with
    | none => simp only [hk] at hchk; cases hchk
    | some ty =>
      simp only [hk] at hchk huse
      cases ty with
      | fn ps r keff u ts =>
        simp only [Bool.and_eq_true] at hchk huse
        obtain ⟨kv, hkv, hkvt⟩ := atom_eval_ok henv (inferAtom_sound hk)
        cases hkvt with
        | clo hfn hcaps =>
          rename_i fn' caps' _
          cases hdrop : p.drops.lookup fn' with
          | some d =>
            have hmem : (fn', d) ∈ p.drops := lookup_some_mem hdrop
            obtain ⟨fsig, dsig, hfsig, hdsig, hdp, hdc, hdr, hde⟩ := hp.prog.dropsOk fn' d hmem
            rw [hfn] at hfsig; cases hfsig
            have hcaps' : HasVals ctx S caps' dsig.params := by rw [hdp]; exact hcaps
            have hnil' : HasVals ctx S [] dsig.caps := by rw [hdc]; exact .nil
            have hst' : StackOkU ctx fuel S (.call env body :: stack) dsig.ret dsig.eff ctx.mainRet ctx.mainEff := by
              rw [hdr, hde]; exact .call (Row.le_nil _) henv hchk.2 huse.2.2 hstack
            obtain ⟨s', hs', hok⟩ := callFn_use_ok hp hdsig hnil' hcaps' hst' hstore
              (hids.pushNonId rfl) hbud0 (fun cid => by
                have h1 := occVal_evalAtom_le cid hkv
                have hadd := sumWeighted_add cid env (fun i => varCountAtom i k) (fun i => maxUsesTm i body)
                have hmaxEq : (fun i => maxUsesTm i (.cancel k body)) =
                    (fun i => varCountAtom i k + maxUsesTm i body) := by
                  funext i; simp [maxUsesTm]
                unfold liveStateOcc liveEnvOcc; dsimp only
                simp only [occVal, occVals, Nat.add_zero, liveStackOcc, liveFrameOcc, liveEnvOcc] at h1 ⊢
                rw [hmaxEq, hadd]; omega)
            right; simp only [Core.step, dropOf, hkv, hdrop, Option.map_some]
            rw [hs']; exact ⟨S, StoreTy.Extends.refl S, hok⟩
          | none =>
            right; simp only [Core.step, dropOf, hkv, hdrop, Option.map_none, evalCont]
            refine ⟨S, StoreTy.Extends.refl S,
              { env_tm := ⟨Γ ++ [.unit], tmTy, tmEff, henv.append (.cons .unit .nil), hchk.2, huse.2.2, hstack⟩
                storeOk := hstore
                ids := hids
                contUnique := contUnique_of_budget hbud0 (fun cid => by
                  have hsum := sumWeighted_append_singleton cid env .unit (fun i => maxUsesTm i body)
                  have hadd := sumWeighted_add cid env (fun i => varCountAtom i k) (fun i => maxUsesTm i body)
                  have hmaxEq : (fun i => maxUsesTm i (.cancel k body)) =
                      (fun i => varCountAtom i k + maxUsesTm i body) := by
                    funext i; simp [maxUsesTm]
                  unfold liveStateOcc liveEnvOcc; dsimp only
                  simp only [Value.unit, occVal, occVals, Nat.mul_zero, Nat.add_zero] at hsum ⊢
                  rw [hmaxEq, hadd, hsum]; omega) }⟩
        | cont hcont =>
          rename_i cid _
          cases htake : takeCont store.conts cid with
          | none => exact False.elim (contUnique_no_contUsed hcu rfl hkv htake)
          | some res =>
            rcases res with ⟨seg, conts'⟩
            obtain ⟨⟨argTy, retTy, segEff, eff', u', hcid', hseg⟩, hstore1⟩ := hstore.takeContStore htake
            rw [hcont] at hcid'
            simp only [Option.some.injEq, Prod.mk.injEq] at hcid'
            rcases hcid' with ⟨_, _, rfl, _⟩
            obtain ⟨hext, hstore2⟩ := hstore1.addLabelStore (t := .unit)
            have hbelow := StackOkU.call ((Row.leBool_iff _ _).mp hchk.1) (henv.mono hext) hchk.2 huse.2.2 (hstack.mono hext)
            have htail : StackOkU ctx fuel (S.addLabel store.labels .unit)
                (.yield .unit :: .label store.labels :: .call env body :: stack) retTy _ ctx.mainRet ctx.mainEff :=
              .yield .unit (.label (by simp [StoreTy.addLabel]) hbelow)
            have hfull : StackOkU ctx fuel (S.addLabel store.labels .unit)
                ((seg ++ [.yield .unit]) ++ .label store.labels :: .call env body :: stack)
                argTy segEff ctx.mainRet ctx.mainEff := by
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
            have hids' : IdsUnique ((seg ++ [.yield .unit]) ++ .label store.labels :: .call env body :: stack)
                conts' (store.labels + 1) := by
              simpa [List.append_assoc] using hids.cancelCont (v := .unit) (ρ := env) (body := body) htake
            have hbud' := hbud0.of_takeCont htake
            have hlv := (deliver_leave_use_ok hp
              ((seg ++ [Frame.yield .unit]) ++ Frame.label store.labels :: Frame.call env body :: stack).length
              ((seg ++ [Frame.yield .unit]) ++ Frame.label store.labels :: Frame.call env body :: stack) (Nat.le_refl _)).2
              rfl hfull hno (by simp [Frame.isTarget]) (.yield .unit) hbelow hstore2 hids' hbud' (fun id' => by
                have h1 := occVal_evalAtom_le id' hkv
                have htk := takeCont_liveContsOcc id' htake
                have hadd := sumWeighted_add id' env (fun i => varCountAtom i k) (fun i => maxUsesTm i body)
                have hmaxEq : (fun i => maxUsesTm i (.cancel k body)) =
                    (fun i => varCountAtom i k + maxUsesTm i body) := by
                  funext i; simp [maxUsesTm]
                rw [liveStackOcc_append]
                simp only [occAfter, Value.unit, occVal, occVals, liveStackOcc, liveFrameOcc, liveEnvOcc,
                  Nat.zero_add, Nat.add_zero] at h1 ⊢
                by_cases heq : id' = cid
                · subst heq
                  have hb1 := hbud0.1 id'
                  unfold liveStateOcc liveEnvOcc at hb1; dsimp only at hb1
                  simp only [beq_self_eq_true, ↓reduceIte] at h1 ⊢
                  rw [hmaxEq, hadd] at hb1; omega
                · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                  unfold liveStateOcc liveEnvOcc; dsimp only
                  rw [hmaxEq, hadd]; omega)
            right; simp only [Core.step, dropOf, hkv, evalCont, htake, Value.unit]
            rw [List.append_assoc] at hlv
            exact stepUseOk_of_match hext (by simpa [Value.unit] using hlv)
      | _ => cases hchk
  | .cell init thunk body =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases hi : inferAtom Γ init with
    | none => simp only [hi] at hchk; cases hchk
    | some tInit =>
      cases ht : inferAtom Γ thunk with
      | none => simp only [hi, ht] at hchk; cases hchk
      | some tty =>
        cases tty with
        | fn ps tRet teff u ts =>
          match ps with
          | [.ref true rg tInit'] =>
            simp only [hi, ht, Bool.and_eq_true, beq_iff_eq] at hchk huse
            rcases hchk with ⟨⟨rfl, hle⟩, hbodyChk⟩
            obtain ⟨iv, hiv, hivt⟩ := atom_eval_ok henv (inferAtom_sound hi)
            obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv (inferAtom_sound ht)
            obtain ⟨hext, hstore'⟩ := hstore.allocCell hivt hroom
            have hrefVal : HasVal ctx (S.addCell store.cells.size tInit) (.ref store.cells.size 0 []) (.ref true rg tInit) :=
              .ref (by simp [StoreTy.addCell]) rfl (fun _ h => nomatch h)
            have hst' := StackOkU.cell (a := store.cells.size) (cellTy := tInit) (by simp [StoreTy.addCell])
              (.call ((Row.leBool_iff _ _).mp hle) (henv.mono hext) hbodyChk huse.2.2 (hstack.mono hext))
            have hcontsEq : (store.alloc iv).conts = store.conts := by cases store; rfl
            have hlabelsEq : (store.alloc iv).labels = store.labels := by cases store; rfl
            have hcellsEq : (store.alloc iv).cells = store.cells.push (some iv) := by cases store; rfl
            have happ := apply_fnVal_use_ok hp (htvt.mono hext) (.cons hrefVal .nil) hst' hstore'
              (by rw [hcontsEq, hlabelsEq]; exact (hids.pushNonId rfl).pushNonId rfl)
              (by rw [hcontsEq]; exact hbud0)
              (fun cid => by
                have h1 := occVal_evalAtom_le cid hiv
                have h2 := occVal_evalAtom_le cid htv
                have hadd1 := sumWeighted_add cid env (fun i => varCountAtom i init) (fun i => varCountAtom i thunk)
                have hadd2 := sumWeighted_add cid env (fun i => varCountAtom i init + varCountAtom i thunk) (fun i => maxUsesTm i body)
                have hmaxEq : (fun i => maxUsesTm i (.cell init thunk body)) =
                    (fun i => varCountAtom i init + varCountAtom i thunk + maxUsesTm i body) := by
                  funext i; simp [maxUsesTm]
                rw [hcontsEq, hcellsEq, occCells_push]
                unfold liveStateOcc liveEnvOcc; dsimp only
                simp only [occVals, occVal, Nat.add_zero, liveStackOcc, liveFrameOcc, liveEnvOcc]
                rw [hmaxEq, hadd2, hadd1]; omega)
            rcases htvt.fn_singleton_cases with ⟨fn, fnCaps, rfl⟩ | ⟨cid, rfl⟩
            · right; simp only [Core.step, apply, evalScope, hiv, htv]
              exact stepUseOk_of_match hext (by simpa using happ)
            · dsimp only at happ
              rcases happ with hnone | ⟨seg, conts', htake, hdel⟩
              · rw [hcontsEq] at hnone
                exact False.elim (contUnique_no_contUsed hcu rfl htv hnone)
              · right; simp only [Core.step, apply, evalScope, hiv, htv, htake]
                exact stepUseOk_of_match hext hdel
          | [] | _ :: _ :: _ | [.ref false _ _] | [.refL ..] | [.int] | [.unit] | [.data _] | [.fn ..] | [.label ..] | [.never] =>
            simp only [hi, ht] at hchk; cases hchk
        | _ => simp only [hi, ht] at hchk; cases hchk
  | .cellTail init thunk =>
    simp only [checkTm] at hchk
    cases hi : inferAtom Γ init with
    | none => simp only [hi] at hchk; cases hchk
    | some tInit =>
      cases ht : inferAtom Γ thunk with
      | none => simp only [hi, ht] at hchk; cases hchk
      | some tty =>
        cases tty with
        | fn ps tRet teff u ts =>
          match ps with
          | [.ref true rg tInit'] =>
            simp only [hi, ht, Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨rfl, rfl⟩, hle⟩
            obtain ⟨iv, hiv, hivt⟩ := atom_eval_ok henv (inferAtom_sound hi)
            obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv (inferAtom_sound ht)
            obtain ⟨hext, hstore'⟩ := hstore.allocCell hivt hroom
            have hrefVal : HasVal ctx (S.addCell store.cells.size tInit) (.ref store.cells.size 0 []) (.ref true rg tInit) :=
              .ref (by simp [StoreTy.addCell]) rfl (fun _ h => nomatch h)
            have hst' := StackOkU.cell (a := store.cells.size) (cellTy := tInit) (by simp [StoreTy.addCell])
              ((hstack.mono hext).weakenEff ((Row.leBool_iff _ _).mp hle))
            have hcontsEq : (store.alloc iv).conts = store.conts := by cases store; rfl
            have hlabelsEq : (store.alloc iv).labels = store.labels := by cases store; rfl
            have hcellsEq : (store.alloc iv).cells = store.cells.push (some iv) := by cases store; rfl
            have happ := apply_fnVal_use_ok hp (htvt.mono hext) (.cons hrefVal .nil) hst' hstore'
              (by rw [hcontsEq, hlabelsEq]; exact hids.pushNonId rfl)
              (by rw [hcontsEq]; exact hbud0)
              (fun cid => by
                have h1 := occVal_evalAtom_le cid hiv
                have h2 := occVal_evalAtom_le cid htv
                have hadd := sumWeighted_add cid env (fun i => varCountAtom i init) (fun i => varCountAtom i thunk)
                have hmaxEq : (fun i => maxUsesTm i (.cellTail init thunk)) =
                    (fun i => varCountAtom i init + varCountAtom i thunk) := by
                  funext i; simp [maxUsesTm]
                rw [hcontsEq, hcellsEq, occCells_push]
                unfold liveStateOcc liveEnvOcc; dsimp only
                simp only [occVals, occVal, Nat.add_zero, liveStackOcc, liveFrameOcc]
                rw [hmaxEq, hadd]; omega)
            rcases htvt.fn_singleton_cases with ⟨fn, fnCaps, rfl⟩ | ⟨cid, rfl⟩
            · right; simp only [Core.step, apply, evalScope, hiv, htv]
              exact stepUseOk_of_match hext (by simpa using happ)
            · dsimp only at happ
              rcases happ with hnone | ⟨seg, conts', htake, hdel⟩
              · rw [hcontsEq] at hnone
                exact False.elim (contUnique_no_contUsed hcu rfl htv hnone)
              · right; simp only [Core.step, apply, evalScope, hiv, htv, htake]
                exact stepUseOk_of_match hext hdel
          | [] | _ :: _ :: _ | [.ref false _ _] | [.refL ..] | [.int] | [.unit] | [.data _] | [.fn ..] | [.label ..] | [.never] =>
            simp only [hi, ht] at hchk; cases hchk
        | _ => simp only [hi, ht] at hchk; cases hchk
  | .lend uniq r thunk pre post body =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases hr : inferAtom Γ r with
    | none => simp only [hr] at hchk; cases hchk
    | some rty =>
      cases rty with
      | ref origUniq rg inner =>
        cases hpre : inferAtoms Γ pre with
        | none => simp only [hr, hpre] at hchk; cases hchk
        | some preTys =>
          cases hpost : inferAtoms Γ post with
          | none => simp only [hr, hpre, hpost] at hchk; cases hchk
          | some postTys =>
            cases ht : inferAtom Γ thunk with
            | none => simp only [hr, hpre, hpost, ht] at hchk; cases hchk
            | some tty =>
              cases tty with
              | fn ps tRet teff u ts =>
                simp only [hr, hpre, hpost, ht, Bool.and_eq_true] at hchk huse
                rcases hchk with ⟨⟨⟨hu, hps⟩, hle⟩, hbodyChk⟩
                cases hdrop : ps.drop preTys.length with
                | nil => simp only [hdrop] at hps; cases hps
                | cons mid rest =>
                  cases mid with
                  | ref u' rg' inner' =>
                    simp only [hdrop, Bool.and_eq_true, beq_iff_eq] at hps
                    rcases hps with ⟨⟨⟨htake, rfl⟩, rfl⟩, rfl⟩
                    have hpsEq : ps = preTys ++ .ref u' rg' inner' :: rest := by
                      rw [← List.take_append_drop preTys.length ps, htake, hdrop]
                    obtain ⟨rv, hrv, hrvt⟩ := atom_eval_ok henv (inferAtom_sound hr)
                    obtain ⟨pvs, hpvs, hpvst⟩ := atoms_eval_ok henv (inferAtoms_sound hpre)
                    obtain ⟨qvs, hqvs, hqvst⟩ := atoms_eval_ok henv (inferAtoms_sound hpost)
                    obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv (inferAtom_sound ht)
                    cases hrvt with
                    | ref hcell hpart hnone =>
                      rename_i a b path _
                      let newRef : Value := .ref a (store.labels + 1) path
                      have htv' : thunk.eval (env ++ [newRef]) = some tv := atom_eval_append (w := newRef) htv
                      have hpvs' : evalAtoms (env ++ [newRef]) pre = some pvs := evalAtoms_append hpvs
                      have hqvs' : evalAtoms (env ++ [newRef]) post = some qvs := evalAtoms_append hqvs
                      have hnewAt : (Atom.var env.length).eval (env ++ [newRef]) = some newRef := by
                        simp [Atom.eval]
                      have hallArgs : evalAtoms (env ++ [newRef]) (pre ++ .var env.length :: post) = some (pvs ++ newRef :: qvs) :=
                        evalAtoms_concat hpvs' (by simp [evalAtoms, hnewAt, hqvs'])
                      have hnewVal : HasVal ctx S newRef (.ref u' rg' inner') := .ref hcell hpart hnone
                      have hargsTy : HasVals ctx S (pvs ++ newRef :: qvs) ps := by
                        rw [hpsEq]; exact hpvst.append (.cons hnewVal hqvst)
                      have hst' := StackOkU.lend (uniq := u') (b := store.labels + 1) hcell
                        (.call ((Row.leBool_iff _ _).mp hle) henv hbodyChk huse.2.2 hstack)
                      have happ := apply_fnVal_use_ok hp htvt hargsTy hst' hstore.bumpLabel
                        (((hids.pushNonId rfl).pushNonId rfl).bumpBound) hbud0 (fun cid => by
                          have h1 := occVal_evalAtom_le cid htv
                          have h2 := occVals_evalAtoms_le cid hpvs
                          have h3 := occVals_evalAtoms_le cid hqvs
                          have hadd1 := sumWeighted_add cid env (fun i => varCountAtom i r) (fun i => varCountAtom i thunk)
                          have hadd2 := sumWeighted_add cid env (fun i => varCountAtom i r + varCountAtom i thunk) (fun i => varCountAtoms i pre)
                          have hadd3 := sumWeighted_add cid env (fun i => varCountAtom i r + varCountAtom i thunk + varCountAtoms i pre) (fun i => varCountAtoms i post)
                          have hadd4 := sumWeighted_add cid env (fun i => varCountAtom i r + varCountAtom i thunk + varCountAtoms i pre + varCountAtoms i post) (fun i => maxUsesTm i body)
                          have hmaxEq : (fun i => maxUsesTm i (.lend u' r thunk pre post body)) =
                              (fun i => varCountAtom i r + varCountAtom i thunk + varCountAtoms i pre + varCountAtoms i post + maxUsesTm i body) := by
                            funext i; simp [maxUsesTm]
                          rw [occVals_append, occVals]
                          unfold liveStateOcc liveEnvOcc; dsimp only [newRef]
                          simp only [occVal, liveStackOcc, liveFrameOcc, liveEnvOcc, Nat.zero_add]
                          rw [hmaxEq, hadd4, hadd3, hadd2, hadd1]; omega)
                      have htvCases : (∃ fn fnCaps, tv = .clo fn fnCaps) ∨ (∃ id, tv = .cont id ∧ pvs = [] ∧ qvs = []) := by
                        have hgen : ∀ {ty : FTy}, HasVal ctx S tv ty →
                            ty = .fn (preTys ++ .ref u' rg' inner' :: rest) tRet teff u ts →
                            (∃ fn fnCaps, tv = .clo fn fnCaps) ∨ (∃ id, tv = .cont id ∧ pvs = [] ∧ qvs = []) := by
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
                          | int _ | unit | data _ _ | label _ | ref _ _ _ | refL _ _ _ => cases heq
                        exact hgen htvt (by rw [← hpsEq])
                      rcases htvCases with ⟨fn, fnCaps, rfl⟩ | ⟨cid, rfl, rfl, rfl⟩
                      · dsimp only [newRef] at htv' hallArgs
                        right; simp only [Core.step, apply, evalLend, evalCall, hrv, htv', hallArgs]
                        exact stepUseOk_of_match (StoreTy.Extends.refl S) (by simpa using happ)
                      · dsimp only at happ
                        rcases happ with hnone | ⟨seg, conts', htake', hdel⟩
                        · exact False.elim (contUnique_no_contUsed hcu rfl htv hnone)
                        · dsimp only [newRef] at htv' hallArgs
                          right; simp only [Core.step, apply, evalLend, evalCall, hrv, htv', hallArgs, List.nil_append, htake']
                          exact stepUseOk_of_match (StoreTy.Extends.refl S) hdel
                  | _ => simp only [hdrop] at hps; cases hps
              | _ => simp only [hr, hpre, hpost, ht] at hchk; cases hchk
      | _ => simp only [hr] at hchk; cases hchk
  | .mem op args body =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases hm : inferSafeMem ctx Γ op args with
    | none => simp only [hm] at hchk; cases hchk
    | some t =>
      simp only [hm, Bool.and_eq_true] at hchk huse
      have hmem := inferSafeMem_sound hm
      obtain ⟨vs, hvs⟩ := hmem.eval_args henv
      have hload : op = .load → (ctx.useOf fuel t).mayCopy = true := by
        rintro rfl; simpa using huse.2.1.1
      rcases safeMemOp_occ hp.prog.ctxOk hp.oneShot hstore.oneShot hstore.base henv hload hmem hvs with
        ⟨a, b, path, rest, rfl, hdead⟩ | ⟨r, store', hmOp, hrt, hstore'Base, hcontsEq, hlabelsEq, hoccMem⟩
      · exact Or.inl (.deadCell rfl hvs hdead)
      · have hstore' : StoreOkU ctx fuel S store' :=
          ⟨hstore'Base, hstore.oneShot, by rw [hcontsEq]; exact hstore.contsOkU⟩
        right; simp only [Core.step, hvs, hmOp]
        refine ⟨S, StoreTy.Extends.refl S,
          { env_tm := ⟨Γ ++ [t], tmTy, tmEff, henv.append (.cons hrt .nil), hchk, huse.2.2, hstack⟩
            storeOk := hstore'
            ids := by rw [hcontsEq, hlabelsEq]; exact hids
            contUnique := contUnique_of_budget (by rw [hcontsEq]; exact hbud0) (fun cid => by
              have hbr := maxUses_mul_occVal_le hp.prog.ctxOk hp.oneShot hstore.oneShot
                (henv.append (.cons hrt .nil)) (checkUseTm_varUses huse.2.2) cid env.length (by simp)
              have hbr' : maxUsesTm env.length body * occVal cid r ≤ occVal cid r := by
                simpa [List.getD_eq_getElem?_getD] using hbr
              have hsum := sumWeighted_append_singleton cid env r (fun i => maxUsesTm i body)
              have hadd := sumWeighted_add cid env (fun i => varCountMem i op args) (fun i => maxUsesTm i body)
              have hmaxEq : (fun i => maxUsesTm i (.mem op args body)) =
                  (fun i => varCountMem i op args + maxUsesTm i body) := by
                funext i; simp [maxUsesTm]
              have hmo := hoccMem cid
              unfold liveStateOcc liveEnvOcc; dsimp only
              rw [hcontsEq, hmaxEq, hadd, hsum]; omega) }⟩
  | .case args clauses body =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases ha : inferAtoms Γ args with
    | none => simp only [ha] at hchk; cases hchk
    | some argTys =>
      simp only [ha] at hchk huse
      split at hchk
      · cases hchk
      · next hcov =>
        simp only [Bool.not_eq_true', Bool.and_eq_true] at hchk huse hcov
        have hcov' : coversBool ctx argTys clauses = true := by
          cases hc : coversBool ctx argTys clauses <;> simp_all
        obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv (inferAtoms_sound ha)
        obtain ⟨cb, ws, hsel⟩ := covers_selectClause hp.prog.ctxOk hcov' hvst (checkCaseClauses_sound hchk.1).hasPats
        obtain ⟨c, bs, hcmem, hcbEq, hmatch, hwsTy, hcbChk, hcbUse⟩ :=
          selectClause_case_use hp.prog.ctxOk hvst hchk.1 huse.2.1.1 hsel
        right; simp only [Core.step, hvs, hsel]
        refine ⟨S, StoreTy.Extends.refl S,
          { env_tm := ⟨Γ ++ bs, _, tmEff, henv.append hwsTy, hcbChk, hcbUse,
              .call (Row.le_refl _) henv hchk.2 huse.2.2 hstack⟩
            storeOk := hstore
            ids := hids.pushNonId rfl
            contUnique := contUnique_of_budget hbud0 (fun cid => by
              have hbdAll := maxUses_mul_occVal_le hp.prog.ctxOk hp.oneShot hstore.oneShot
                (henv.append hwsTy) (checkUseTm_varUses hcbUse) cid
              have happLe : sumWeighted cid (env ++ ws) (fun i => maxUsesTm i cb) ≤
                  sumWeighted cid env (fun i => maxUsesTm i cb) + occVals cid ws := by
                apply sumWeighted_append_list
                intro j hj
                have hlt : env.length + j < (env ++ ws).length := by simp; omega
                have hb := hbdAll (env.length + j) hlt
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left] at hb
                simpa [List.getD_eq_getElem?_getD] using hb
              have hclLe : sumWeighted cid env (fun i => maxUsesTm i cb) ≤
                  sumWeighted cid env (fun i => maxUsesClauses i clauses) :=
                sumWeighted_mono cid env (fun i _ => by
                  rw [← hcbEq]; exact maxUsesClauses_ge_mem hcmem)
              have hwsLe := occVals_matchVals_le cid hmatch
              have hvsLe := occVals_evalAtoms_le cid hvs
              have hadd1 := sumWeighted_add cid env (fun i => varCountAtoms i args) (fun i => maxUsesClauses i clauses)
              have hadd2 := sumWeighted_add cid env (fun i => varCountAtoms i args + maxUsesClauses i clauses) (fun i => maxUsesTm i body)
              have hmaxEq : (fun i => maxUsesTm i (.case args clauses body)) =
                  (fun i => varCountAtoms i args + maxUsesClauses i clauses + maxUsesTm i body) := by
                funext i; simp [maxUsesTm]
              unfold liveStateOcc liveEnvOcc; dsimp only
              simp only [liveStackOcc, liveFrameOcc, liveEnvOcc]
              rw [hmaxEq, hadd2, hadd1]; omega) }⟩
  | .caseTail args clauses =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases ha : inferAtoms Γ args with
    | none => simp only [ha] at hchk; cases hchk
    | some argTys =>
      simp only [ha, Bool.and_eq_true] at hchk huse
      obtain ⟨vs, hvs, hvst⟩ := atoms_eval_ok henv (inferAtoms_sound ha)
      obtain ⟨cb, ws, hsel⟩ := covers_selectClause hp.prog.ctxOk hchk.1 hvst (checkCaseClauses_sound hchk.2).hasPats
      obtain ⟨c, bs, hcmem, hcbEq, hmatch, hwsTy, hcbChk, hcbUse⟩ :=
        selectClause_case_use hp.prog.ctxOk hvst hchk.2 huse.2 hsel
      right; simp only [Core.step, hvs, hsel]
      refine ⟨S, StoreTy.Extends.refl S,
        { env_tm := ⟨Γ ++ bs, tmTy, tmEff, henv.append hwsTy, hcbChk, hcbUse, hstack⟩
          storeOk := hstore
          ids := hids
          contUnique := contUnique_of_budget hbud0 (fun cid => by
            have hbdAll := maxUses_mul_occVal_le hp.prog.ctxOk hp.oneShot hstore.oneShot
              (henv.append hwsTy) (checkUseTm_varUses hcbUse) cid
            have happLe : sumWeighted cid (env ++ ws) (fun i => maxUsesTm i cb) ≤
                sumWeighted cid env (fun i => maxUsesTm i cb) + occVals cid ws := by
              apply sumWeighted_append_list
              intro j hj
              have hlt : env.length + j < (env ++ ws).length := by simp; omega
              have hb := hbdAll (env.length + j) hlt
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left] at hb
              simpa [List.getD_eq_getElem?_getD] using hb
            have hclLe : sumWeighted cid env (fun i => maxUsesTm i cb) ≤
                sumWeighted cid env (fun i => maxUsesClauses i clauses) :=
              sumWeighted_mono cid env (fun i _ => by
                rw [← hcbEq]; exact maxUsesClauses_ge_mem hcmem)
            have hwsLe := occVals_matchVals_le cid hmatch
            have hvsLe := occVals_evalAtoms_le cid hvs
            have hadd := sumWeighted_add cid env (fun i => varCountAtoms i args) (fun i => maxUsesClauses i clauses)
            have hmaxEq : (fun i => maxUsesTm i (.caseTail args clauses)) =
                (fun i => varCountAtoms i args + maxUsesClauses i clauses) := by
              funext i; simp [maxUsesTm]
            unfold liveStateOcc liveEnvOcc; dsimp only
            rw [hmaxEq, hadd]; omega) }⟩
  | .repeat retFn ops caps body =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases h1 : inferAtoms Γ caps with
    | none => simp only [h1] at hchk; cases hchk
    | some capTys =>
      cases h2 : ctx.fn? retFn with
      | none => simp only [h1, h2] at hchk; cases hchk
      | some retSig =>
        simp only [h1, h2] at hchk
        cases hp0 : retSig.params with
        | nil => simp only [hp0] at hchk; cases hchk
        | cons bodyRet rest =>
          cases rest with
          | cons _ _ => simp only [hp0] at hchk; cases hchk
          | nil =>
            simp only [hp0, Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨⟨⟨hrc, hro⟩, hre⟩, hops⟩, hbodyChk⟩
            obtain ⟨cvs, hcvs, hcvst⟩ := atoms_eval_ok henv (inferAtoms_sound h1)
            have hHok : HandlerOk ctx S ⟨retFn, ops, cvs⟩ bodyRet tmTy tmEff :=
              .mk hcvst h2 hrc hp0 hro ((Row.leBool_iff _ _).mp hre) (checkHandlerOps_sound hops)
            have hrow : Row.le (Row.remove (tmEff ++ ops.map (·.1)) (ops.map (·.1))) tmEff := by
              intro op hop
              rw [Row.mem_remove, List.mem_append] at hop
              rcases hop with ⟨ha | hb, hnot⟩
              · exact ha
              · exact absurd hb hnot
            have hz : ∀ cid, occVals cid cvs = 0 ∧ liveEnvOcc cid env body = 0 := by
              intro cid
              have hbd := maxUses_mul_occVal_le hp.prog.ctxOk hp.oneShot hstore.oneShot henv huse.1 cid
              have hsumZero : sumWeighted cid env (fun i => varCountAtoms i caps + maxUsesTm i body) = 0 := by
                unfold sumWeighted
                apply foldl_add_zero
                intro i hi
                have hlt := List.mem_range.mp hi
                have hb := hbd i hlt
                simp only [maxUsesTm] at hb
                cases hocc0 : occVal cid (env.getD i .unit) with
                | zero => simp
                | succ m =>
                  rw [hocc0] at hb
                  have hzeroW : varCountAtoms i caps + maxUsesTm i body = 0 := by
                    have hmul : 2 * (varCountAtoms i caps + maxUsesTm i body) * (m + 1) ≤ m + 1 := hb
                    by_cases hw : varCountAtoms i caps + maxUsesTm i body = 0
                    · exact hw
                    · have hge1 : 1 ≤ varCountAtoms i caps + maxUsesTm i body := Nat.pos_of_ne_zero hw
                      have hge2 : 2 * (m + 1) ≤ 2 * (varCountAtoms i caps + maxUsesTm i body) * (m + 1) := by
                        have := Nat.mul_le_mul_left 2 hge1
                        exact Nat.mul_le_mul_right (m + 1) this
                      omega
                  dsimp only; rw [hzeroW]; simp
              have hadd := sumWeighted_add cid env (fun i => varCountAtoms i caps) (fun i => maxUsesTm i body)
              rw [hadd] at hsumZero
              have hcLe := occVals_evalAtoms_le cid hcvs
              unfold liveEnvOcc; omega
            right; simp only [Core.step, hcvs]
            refine ⟨S, StoreTy.Extends.refl S,
              { env_tm := ⟨Γ, bodyRet, tmEff ++ ops.map (·.1), henv, hbodyChk, huse.2,
                  .loop hHok hrow hrow henv hbodyChk huse.2 hz hstack⟩
                storeOk := hstore.bumpLabel
                ids := hids.pushFresh rfl
                contUnique := contUnique_of_budget hbud0 (fun cid => by
                  have ⟨hz1, hz2⟩ := hz cid
                  unfold liveStateOcc; dsimp only
                  simp only [liveStackOcc, liveFrameOcc]
                  omega) }⟩
  | .host _ _ _ => exact Or.inl (.host rfl)
  | .cellL l init thunk body =>
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases hi : inferAtom Γ init with
    | none => simp only [hi] at hchk; cases hchk
    | some tInit =>
      cases ht : inferAtom Γ thunk with
      | none => simp only [hi, ht] at hchk; cases hchk
      | some tty =>
        cases tty with
        | fn ps tRet teff u ts =>
          match ps with
          | [.refL true rg lay tInit'] =>
            simp only [hi, ht, Bool.and_eq_true, beq_iff_eq] at hchk huse
            rcases hchk with ⟨⟨⟨⟨hcl, hlayEq⟩, rfl⟩, hle⟩, hbodyChk⟩
            have hlay := (LayEq.eqb_iff _ _).mp hlayEq; subst hlay
            obtain ⟨iv, hiv, hivt⟩ := atom_eval_ok henv (inferAtom_sound hi)
            obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv (inferAtom_sound ht)
            obtain ⟨a, store', halloc, _, _, hcontsEq, hlabelsEq, hcellsEq, hext, hstore'⟩ :=
              hstore.allocLaid hp.prog.ctxOk hcl hivt
            have hrefVal : HasVal ctx (S.addLaid a l tInit) (.ref a 0 []) (.refL true rg l.lay tInit) := by
              simpa [Nat.add_zero] using
                (HasVal.refL (base := a) (off := 0) (fpath := []) (l := l) (cellTy := tInit)
                  (lay := l.lay) (t := tInit) (by simp [StoreTy.addLaid]) hcl (by simp [followLay]))
            have hst' := StackOkU.cellL (a := a) (l := l) (cellTy := tInit) (by simp [StoreTy.addLaid])
              (.call ((Row.leBool_iff _ _).mp hle) (henv.mono hext) hbodyChk huse.2.2 (hstack.mono hext))
            have happ := apply_fnVal_use_ok hp (htvt.mono hext) (.cons hrefVal .nil) hst' hstore'
              (by rw [hcontsEq, hlabelsEq]; exact (hids.pushNonId rfl).pushNonId rfl)
              (by rw [hcontsEq]; exact hbud0)
              (fun cid => by
                have h2 := occVal_evalAtom_le cid htv
                have hadd1 := sumWeighted_add cid env (fun i => varCountAtom i init) (fun i => varCountAtom i thunk)
                have hadd2 := sumWeighted_add cid env (fun i => varCountAtom i init + varCountAtom i thunk) (fun i => maxUsesTm i body)
                have hmaxEq : (fun i => maxUsesTm i (.cellL l init thunk body)) =
                    (fun i => varCountAtom i init + varCountAtom i thunk + maxUsesTm i body) := by
                  funext i; simp [maxUsesTm]
                rw [hcontsEq, hcellsEq]
                unfold liveStateOcc liveEnvOcc; dsimp only
                simp only [occVals, occVal, Nat.add_zero, liveStackOcc, liveFrameOcc, liveEnvOcc]
                rw [hmaxEq, hadd2, hadd1]; omega)
            rcases htvt.fn_singleton_cases with ⟨fn, fnCaps, rfl⟩ | ⟨cid, rfl⟩
            · right; simp only [Core.step, apply, evalScope, hiv, htv, halloc]
              exact stepUseOk_of_match hext (by simpa using happ)
            · dsimp only at happ
              rcases happ with hnone | ⟨seg, conts', htake, hdel⟩
              · rw [hcontsEq] at hnone
                exact False.elim (contUnique_no_contUsed hcu rfl htv hnone)
              · right; simp only [Core.step, apply, evalScope, hiv, htv, halloc, htake]
                exact stepUseOk_of_match hext hdel
          | [] | _ :: _ :: _ | [.refL false _ _ _] | [.ref ..] | [.int] | [.unit] | [.data _] | [.fn ..] | [.label ..] | [.never] =>
            simp only [hi, ht] at hchk; cases hchk
        | _ => simp only [hi, ht] at hchk; cases hchk
  | .cellTailL l init thunk =>
    simp only [checkTm] at hchk
    cases hi : inferAtom Γ init with
    | none => simp only [hi] at hchk; cases hchk
    | some tInit =>
      cases ht : inferAtom Γ thunk with
      | none => simp only [hi, ht] at hchk; cases hchk
      | some tty =>
        cases tty with
        | fn ps tRet teff u ts =>
          match ps with
          | [.refL true rg lay tInit'] =>
            simp only [hi, ht, Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨⟨⟨hcl, hlayEq⟩, rfl⟩, rfl⟩, hle⟩
            have hlay := (LayEq.eqb_iff _ _).mp hlayEq; subst hlay
            obtain ⟨iv, hiv, hivt⟩ := atom_eval_ok henv (inferAtom_sound hi)
            obtain ⟨tv, htv, htvt⟩ := atom_eval_ok henv (inferAtom_sound ht)
            obtain ⟨a, store', halloc, _, _, hcontsEq, hlabelsEq, hcellsEq, hext, hstore'⟩ :=
              hstore.allocLaid hp.prog.ctxOk hcl hivt
            have hrefVal : HasVal ctx (S.addLaid a l tInit) (.ref a 0 []) (.refL true rg l.lay tInit) := by
              simpa [Nat.add_zero] using
                (HasVal.refL (base := a) (off := 0) (fpath := []) (l := l) (cellTy := tInit)
                  (lay := l.lay) (t := tInit) (by simp [StoreTy.addLaid]) hcl (by simp [followLay]))
            have hst' := StackOkU.cellL (a := a) (l := l) (cellTy := tInit) (by simp [StoreTy.addLaid])
              ((hstack.mono hext).weakenEff ((Row.leBool_iff _ _).mp hle))
            have happ := apply_fnVal_use_ok hp (htvt.mono hext) (.cons hrefVal .nil) hst' hstore'
              (by rw [hcontsEq, hlabelsEq]; exact hids.pushNonId rfl)
              (by rw [hcontsEq]; exact hbud0)
              (fun cid => by
                have h2 := occVal_evalAtom_le cid htv
                have hadd := sumWeighted_add cid env (fun i => varCountAtom i init) (fun i => varCountAtom i thunk)
                have hmaxEq : (fun i => maxUsesTm i (.cellTailL l init thunk)) =
                    (fun i => varCountAtom i init + varCountAtom i thunk) := by
                  funext i; simp [maxUsesTm]
                rw [hcontsEq, hcellsEq]
                unfold liveStateOcc liveEnvOcc; dsimp only
                simp only [occVals, occVal, Nat.add_zero, liveStackOcc, liveFrameOcc]
                rw [hmaxEq, hadd]; omega)
            rcases htvt.fn_singleton_cases with ⟨fn, fnCaps, rfl⟩ | ⟨cid, rfl⟩
            · right; simp only [Core.step, apply, evalScope, hiv, htv, halloc]
              exact stepUseOk_of_match hext (by simpa using happ)
            · dsimp only at happ
              rcases happ with hnone | ⟨seg, conts', htake, hdel⟩
              · rw [hcontsEq] at hnone
                exact False.elim (contUnique_no_contUsed hcu rfl htv hnone)
              · right; simp only [Core.step, apply, evalScope, hiv, htv, halloc, htake]
                exact stepUseOk_of_match hext hdel
          | [] | _ :: _ :: _ | [.refL false _ _ _] | [.ref ..] | [.int] | [.unit] | [.data _] | [.fn ..] | [.label ..] | [.never] =>
            simp only [hi, ht] at hchk; cases hchk
        | _ => simp only [hi, ht] at hchk; cases hchk

/-- **Single-Step `ContUnique` Preservation (`contUnique_preserved`, F3 & F8):**
    Every non-faulting step of a `ProgramUseOk` program preserves `StateUseOk` (and hence `ContUnique`). -/
theorem contUnique_preserved {ctx : Ctx} {fuel : Nat} {p : Core.Program} {S : StoreTy} {s s' : Core.State}
    (hp : ProgramUseOk ctx fuel p) (hmainEff : ctx.mainEff = [])
    (hs : StateUseOk ctx fuel S s) (hroom : s.store.cells.size + 1 < memBase)
    (hnf : ¬ Fault p s)
    (hstep : Core.step p s = .next s') :
    ∃ S', S.Extends S' ∧ StateUseOk ctx fuel S' s' := by
  rcases step_preserves_stateUseOk hp hmainEff hs hroom with hf | hres
  · exact absurd hf hnf
  · rw [hstep] at hres; exact hres

/-- Multi-step preservation of `StateUseOk` (and `ContUnique`) over `n` steps of `Machine.run`. -/
theorem owned_multi_step {ctx : Ctx} {fuel : Nat} {p : Core.Program}
    (hp : ProgramUseOk ctx fuel p) (hmainEff : ctx.mainEff = []) :
    ∀ n {S : StoreTy} {s : Core.State},
      StateUseOk ctx fuel S s →
      s.store.cells.size + n < memBase →
      (∃ k < n, ∃ sBad SBad,
          Machine.run (Core.step p) k s = .next sBad ∧
          StateUseOk ctx fuel SBad sBad ∧ Fault p sBad) ∨
      match Machine.run (Core.step p) n s with
      | .next s' => ∃ S', StateUseOk ctx fuel S' s'
      | .halt v => ∃ S', HasVal ctx S' v ctx.mainRet
      | .stuck => False
  | 0, S, s, hs, _ => Or.inr ⟨S, hs⟩
  | n + 1, S, s, hs, hroom => by
    have hroom1 : s.store.cells.size + 1 < memBase := by omega
    rcases step_preserves_stateUseOk hp hmainEff hs hroom1 with hf | hstep
    · exact Or.inl ⟨0, Nat.zero_lt_succ n, s, S, rfl, hs, hf⟩
    · cases hst : Core.step p s with
      | next s1 =>
        rw [hst] at hstep
        obtain ⟨S1, _, hs1⟩ := hstep
        have hcells : s1.store.cells.size ≤ s.store.cells.size + 1 := step_cells_le hst
        have hroom' : s1.store.cells.size + n < memBase := by omega
        rcases owned_multi_step hp hmainEff n hs1 hroom' with ⟨k, hk, sBad, SBad, hrun, hokBad, hfBad⟩ | hrest
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, sBad, SBad, by simp [Machine.run, Step.bind, hst, hrun], hokBad, hfBad⟩
        · right; simpa [Machine.run, Step.bind, hst] using hrest
      | halt v =>
        rw [hst] at hstep
        obtain ⟨S1, _, hv1⟩ := hstep
        right; simp [Machine.run, hst]; exact ⟨S1, hv1⟩
      | stuck =>
        rw [hst] at hstep; exact False.elim hstep

/-- **Layer-2A Multi-Step Quantitative Safety Theorem (F3, F7, F8):**
    Any program accepted by `checkUseProgram ctx fuel p = true` (with `ctx.mainEff = []`)
    satisfies **genuine multi-step `ContUnique` preservation** over all `n < memBase` steps:
    - At EVERY reachable intermediate state (including any early faulting state `sBad`),
      `StateUseOk` and `ContUnique` hold — so **`Fault.contUsed` NEVER occurs at any step!**
    - `ctx.OneShotUseOk fuel` holds (every `dup` value has zero one-shot continuations),
      and every `UseClass.linear` binding satisfies `linear_never_discarded`. -/
theorem owned_core_safety {ctx : Ctx} {fuel : Nat} {p : Core.Program} {n : Nat}
    (huse : checkUseProgram ctx fuel p = true) (hmainEff : ctx.mainEff = []) (hn : n < memBase) :
    ctx.OneShotUseOk fuel ∧
    ((∃ k < n, ∃ sBad SBad,
        Machine.run (Core.step p) k (Core.init p) = .next sBad ∧
        StateUseOk ctx fuel SBad sBad ∧ Fault p sBad ∧
        (∀ f id, activeContCallee sBad.tm = some f → f.eval sBad.env = some (.cont id) →
          takeCont sBad.store.conts id ≠ none)) ∨
     match Machine.run (Core.step p) n (Core.init p) with
     | .next s' => ∃ S', StateUseOk ctx fuel S' s'
     | .halt v => ∃ S', HasVal ctx S' v ctx.mainRet
     | .stuck => False) := by
  have hp := checkUseProgram_ok huse
  refine ⟨hp.oneShot, ?_⟩
  have hroom : (Core.init p).store.cells.size + n < memBase := by simpa [Core.init] using hn
  rcases owned_multi_step hp hmainEff n (stateUseOk_init hp) hroom with
    ⟨k, hk, sBad, SBad, hrun, hokBad, hfBad⟩ | hrest
  · exact Or.inl ⟨k, hk, sBad, SBad, hrun, hokBad, hfBad,
      fun f id hcal heval hnone => contUnique_no_contUsed hokBad.contUnique hcal heval hnone⟩
  · exact Or.inr hrest

/-! ## Host I/O Quantitative Ownership Preservation (`Core.stepIO`) -/

private theorem occVals_map_int_zero (cid : Nat) :
    ∀ (xs : List Int), occVals cid (xs.map Value.int) = 0
  | [] => rfl
  | _ :: xs => by simp [occVals, occVal, occVals_map_int_zero cid xs]

/-- Every safe host I/O call accepted by `checkUseTm` (requiring `dup` for op `0`'s argument):
    1. succeeds cleanly in `Host.call` for any `World`,
    2. returns a value `r` containing ZERO one-shot continuations (`occVal cid r = 0`), and
    3. never appends any one-shot continuation into `world.output`
       (`occVals cid w'.output = occVals cid w.output`). -/
theorem safeHost_occ {ctx : Ctx} {fuel : Nat} {S : StoreTy}
    (hctx : ctx.Ok) (huse : ctx.OneShotUseOk fuel) (hS : S.OneShotConts)
    {env : Env} {Γ : TEnv} {id : Nat} {args : List Atom} {t : FTy} (w : World)
    (henv : HasVals ctx S env Γ)
    (hhost : HasSafeHost ctx Γ id args t)
    (hwriteDup : ∀ a, id = 0 → args = [a] →
      ∃ argTy, inferAtom Γ a = some argTy ∧ (ctx.useOf fuel argTy).mayCopy = true) :
    ∃ vs r w',
      evalAtoms env args = some vs ∧
      Host.call w id vs = some (r, w') ∧
      HasVal ctx S r t ∧
      (∀ cid, occVal cid r = 0) ∧
      (∀ cid, occVals cid w'.output = occVals cid w.output) := by
  cases hhost with
  | writeVal ha =>
    rename_i a _
    obtain ⟨argTy, hinf, hcopy⟩ := hwriteDup a rfl rfl
    have hdup : ctx.useOf fuel argTy = .dup := by
      cases hu : ctx.useOf fuel argTy <;> simp [hu, UseClass.mayCopy] at hcopy ⊢
    obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv (inferAtom_sound hinf)
    refine ⟨[v], .data 0 [], { w with output := w.output ++ [v] },
      by simp [evalAtoms, hv], by simp [Host.call], .unit,
      (fun _ => rfl), fun cid => ?_⟩
    simp only [occVals_append, occVals, Nat.add_zero]
    rw [hvt.occVal_zero_of_dup hctx huse hS hdup cid, Nat.add_zero]
  | readInt hd hctors =>
    rename_i pairId d
    have hctor : ctx.ctorByTag 0 = some (pairId, [.int, .int]) :=
      hctx.ctorByTag_complete pairId d ⟨0, [.int, .int]⟩ hd (by simp [hctors])
    cases hin : w.input with
    | nil =>
      exact ⟨[], .data 0 [.int 0, .int 0], w,
        rfl, by simp [Host.call, hin], .data hctor (.cons (.int 0) (.cons (.int 0) .nil)),
        (fun _ => by simp [occVal, occVals]), (fun _ => rfl)⟩
    | cons n rest =>
      exact ⟨[], .data 0 [.int 1, .int n], { w with input := rest },
        rfl, by simp [Host.call, hin], .data hctor (.cons (.int 1) (.cons (.int n) .nil)),
        (fun _ => by simp [occVal, occVals]), (fun _ => rfl)⟩
  | writeChar ha =>
    obtain ⟨v, hv, hvt⟩ := atom_eval_ok henv ha
    cases hvt with
    | int c =>
      exact ⟨[.int c], .data 0 [], { w with line := w.line ++ [c] },
        by simp [evalAtoms, hv], by simp [Host.call], .unit,
        (fun _ => rfl), (fun _ => rfl)⟩
  | flushLine =>
    refine ⟨[], .data 0 [],
      { w with output := w.output ++ [.data textLineTag (w.line.map Value.int)], line := [] },
      rfl, by simp [Host.call], .unit, (fun _ => rfl), fun cid => ?_⟩
    simp [occVals_append, occVals, occVal, occVals_map_int_zero]

/-- **Master Single-Step Phase-2A IO Preservation Theorem (`stepIO_preserves_stateUseOk`):**
    Under `Core.stepIO`, every well-typed `ProgramUseOk` configuration with `StateUseOk`:
    - steps cleanly on safe `Tm.host` I/O ops without faulting (preserving `StateUseOk`,
      `ContUnique`, and zero new continuations in `world.output`), and
    - never hits `Fault.host` or `Fault.contUsed`! -/
theorem stepIO_preserves_stateUseOk {ctx : Ctx} {fuel : Nat} {p : Core.Program}
    {S : StoreTy} {c : Core.Config}
    (hp : ProgramUseOk ctx fuel p) (hmainEff : ctx.mainEff = [])
    (hs : StateUseOk ctx fuel S c.state) (hroom : c.state.store.cells.size + 1 < memBase) :
    FaultIO p c.state ∨
    match Core.stepIO p c with
    | .next c' =>
        (∃ S', S.Extends S' ∧ StateUseOk ctx fuel S' c'.state) ∧
        (∀ cid, occVals cid c'.world.output = occVals cid c.world.output)
    | .halt res =>
        (∃ S', S.Extends S' ∧ HasVal ctx S' res.value ctx.mainRet) ∧
        (∀ cid, occVals cid res.world.output = occVals cid c.world.output)
    | .stuck => False := by
  by_cases hhostTm : ∃ id args body, c.state.tm = .host id args body
  · rcases hhostTm with ⟨id, args, body, htm⟩
    cases c with | mk s w =>
    cases s with | mk tm env stack store =>
    dsimp only at htm hs hroom
    subst htm
    rcases hs with ⟨⟨Γ, tmTy, tmEff, henv, hchk, huse, hstack⟩, hstore, hids, hcu⟩
    dsimp only at henv hchk huse hstack hstore hids hcu
    have hbud0 : ContBudget store.conts (fun cid => liveStateOcc cid ⟨.host id args body, env, stack, store⟩) :=
      ⟨hcu.atMostOne, hcu.live⟩
    simp only [checkTm] at hchk
    simp only [checkUseTm, Bool.and_eq_true] at huse
    cases hh : inferSafeHost ctx Γ id args with
    | none => simp only [hh] at hchk; cases hchk
    | some t =>
      simp only [hh, Bool.and_eq_true] at hchk huse
      have hhost := inferSafeHost_sound hh
      have hwriteDup : ∀ a, id = 0 → args = [a] →
          ∃ argTy, inferAtom Γ a = some argTy ∧ (ctx.useOf fuel argTy).mayCopy = true := by
        intro a hid hargs
        subst hid; subst hargs
        have hargOk := huse.2.1.1
        simp only [checkHostArgUse] at hargOk
        cases ha : inferAtom Γ a with
        | none => simp only [ha] at hargOk; cases hargOk
        | some argTy => simp only [ha] at hargOk; exact ⟨argTy, rfl, hargOk⟩
      obtain ⟨vs, r, w', hvs, hcall, hrt, hrZero, hwOut⟩ :=
        safeHost_occ hp.prog.ctxOk hp.oneShot hstore.oneShot w henv hhost hwriteDup
      right
      simp only [Core.stepIO, hvs, hcall]
      refine ⟨⟨S, StoreTy.Extends.refl S,
        { env_tm := ⟨Γ ++ [t], tmTy, tmEff, henv.append (.cons hrt .nil), hchk, huse.2.2, hstack⟩
          storeOk := hstore
          ids := hids
          contUnique := contUnique_of_budget hbud0 (fun cid => by
            have hsum := sumWeighted_append_singleton cid env r (fun i => maxUsesTm i body)
            have hadd := sumWeighted_add cid env (fun i => varCountAtoms i args) (fun i => maxUsesTm i body)
            have hmaxEq : (fun i => maxUsesTm i (.host id args body)) =
                (fun i => varCountAtoms i args + maxUsesTm i body) := by
              funext i; simp [maxUsesTm]
            unfold liveStateOcc liveEnvOcc; dsimp only
            rw [hmaxEq, hadd, hsum, hrZero cid, Nat.mul_zero, Nat.add_zero]
            omega) }⟩, hwOut⟩
  · have hnotHost : ∀ id args body, c.state.tm ≠ .host id args body := by
      intro id args body heq
      exact hhostTm ⟨id, args, body, heq⟩
    have hstepEq := stepIO_eq_lift_of_not_host (p := p) hnotHost
    rcases step_preserves_stateUseOk hp hmainEff hs hroom with hf | hstep
    · exact Or.inl (hf.toFaultIO_of_not_host hnotHost)
    · right
      rw [hstepEq]
      cases hst : Core.step p c.state with
      | next s' => rw [hst] at hstep; exact ⟨hstep, fun _ => rfl⟩
      | halt v => rw [hst] at hstep; exact ⟨hstep, fun _ => rfl⟩
      | stuck => rw [hst] at hstep; exact hstep

/-- Single-step `StateUseOk` & `ContUnique` preservation under `Core.stepIO`. -/
theorem contUniqueIO_preserved {ctx : Ctx} {fuel : Nat} {p : Core.Program}
    {S : StoreTy} {c c' : Core.Config}
    (hp : ProgramUseOk ctx fuel p) (hmainEff : ctx.mainEff = [])
    (hs : StateUseOk ctx fuel S c.state) (hroom : c.state.store.cells.size + 1 < memBase)
    (hnf : ¬ FaultIO p c.state)
    (hstep : Core.stepIO p c = .next c') :
    (∃ S', S.Extends S' ∧ StateUseOk ctx fuel S' c'.state) ∧
    (∀ cid, occVals cid c'.world.output = occVals cid c.world.output) := by
  rcases stepIO_preserves_stateUseOk hp hmainEff hs hroom with hf | hres
  · exact absurd hf hnf
  · rw [hstep] at hres; exact hres

/-- Multi-step preservation of `StateUseOk`, `ContUnique`, and zero-continuation `world.output`
    over `n` steps of `Machine.run (Core.stepIO p)`. -/
theorem ownedIO_multi_step {ctx : Ctx} {fuel : Nat} {p : Core.Program}
    (hp : ProgramUseOk ctx fuel p) (hmainEff : ctx.mainEff = []) :
    ∀ n {S : StoreTy} {c : Core.Config},
      StateUseOk ctx fuel S c.state →
      c.state.store.cells.size + n < memBase →
      (∃ k < n, ∃ cBad SBad,
          Machine.run (Core.stepIO p) k c = .next cBad ∧
          StateUseOk ctx fuel SBad cBad.state ∧ FaultIO p cBad.state ∧
          (∀ cid, occVals cid cBad.world.output = occVals cid c.world.output)) ∨
      match Machine.run (Core.stepIO p) n c with
      | .next c' =>
          (∃ S', StateUseOk ctx fuel S' c'.state) ∧
          (∀ cid, occVals cid c'.world.output = occVals cid c.world.output)
      | .halt res =>
          (∃ S', HasVal ctx S' res.value ctx.mainRet) ∧
          (∀ cid, occVals cid res.world.output = occVals cid c.world.output)
      | .stuck => False
  | 0, S, c, hs, _ => Or.inr ⟨⟨S, hs⟩, fun _ => rfl⟩
  | n + 1, S, c, hs, hroom => by
    have hroom1 : c.state.store.cells.size + 1 < memBase := by omega
    rcases stepIO_preserves_stateUseOk hp hmainEff hs hroom1 with hf | hstep
    · exact Or.inl ⟨0, Nat.zero_lt_succ n, c, S, rfl, hs, hf, fun _ => rfl⟩
    · cases hst : Core.stepIO p c with
      | next c1 =>
        rw [hst] at hstep
        rcases hstep with ⟨⟨S1, _, hs1⟩, hout1⟩
        have hcells : c1.state.store.cells.size ≤ c.state.store.cells.size + 1 := stepIO_cells_le hst
        have hroom' : c1.state.store.cells.size + n < memBase := by omega
        rcases ownedIO_multi_step hp hmainEff n hs1 hroom' with
          ⟨k, hk, cBad, SBad, hrun, hokBad, hfBad, houtBad⟩ | hrest
        · exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, cBad, SBad,
            by simp [Machine.run, Step.bind, hst, hrun], hokBad, hfBad,
            fun cid => (houtBad cid).trans (hout1 cid)⟩
        · right
          simp only [Machine.run, Step.bind, hst]
          cases hrun : Machine.run (Core.stepIO p) n c1 with
          | next c' =>
            rw [hrun] at hrest
            exact ⟨hrest.1, fun cid => (hrest.2 cid).trans (hout1 cid)⟩
          | halt res =>
            rw [hrun] at hrest
            exact ⟨hrest.1, fun cid => (hrest.2 cid).trans (hout1 cid)⟩
          | stuck => rw [hrun] at hrest; exact hrest
      | halt res =>
        rw [hst] at hstep
        rcases hstep with ⟨⟨S1, _, hv1⟩, hout1⟩
        right; simp [Machine.run, hst]; exact ⟨⟨S1, hv1⟩, hout1⟩
      | stuck =>
        rw [hst] at hstep; exact False.elim hstep

/-- **Layer-2A Multi-Step Quantitative IO Safety Theorem (`owned_coreIO_safety`):**
    Any program (including safe `Tm.host` I/O ops `0`, `1`, `21`, `22`) accepted by
    `checkUseProgram ctx fuel p = true` (with `ctx.mainEff = []`) satisfies genuine multi-step
    `ContUnique` preservation under `Core.stepIO` over all `n < memBase` steps:
    - Safe `Tm.host` steps cleanly without faulting (`FaultIO` excludes `Fault.host`).
    - At EVERY reachable state (including any early `FaultIO` state `cBad`), `StateUseOk` and
      `ContUnique` hold — so **`Fault.contUsed` NEVER occurs at any step!**
    - `world.output` NEVER captures any one-shot continuation (`occVals cid output = 0`). -/
theorem owned_coreIO_safety {ctx : Ctx} {fuel : Nat} {p : Core.Program}
    {input : List Int} {n : Nat}
    (huse : checkUseProgram ctx fuel p = true) (hmainEff : ctx.mainEff = []) (hn : n < memBase) :
    ctx.OneShotUseOk fuel ∧
    ((∃ k < n, ∃ cBad SBad,
        Machine.run (Core.stepIO p) k (Core.initIO p input) = .next cBad ∧
        StateUseOk ctx fuel SBad cBad.state ∧ FaultIO p cBad.state ∧
        (∀ cid, occVals cid cBad.world.output = 0) ∧
        (∀ f id, activeContCallee cBad.state.tm = some f →
          f.eval cBad.state.env = some (.cont id) →
          takeCont cBad.state.store.conts id ≠ none)) ∨
     match Machine.run (Core.stepIO p) n (Core.initIO p input) with
     | .next c' =>
         (∃ S', StateUseOk ctx fuel S' c'.state) ∧
         (∀ cid, occVals cid c'.world.output = 0)
     | .halt res =>
         (∃ S', HasVal ctx S' res.value ctx.mainRet) ∧
         (∀ cid, occVals cid res.world.output = 0)
     | .stuck => False) := by
  have hp := checkUseProgram_ok huse
  refine ⟨hp.oneShot, ?_⟩
  have hroom : (Core.initIO p input).state.store.cells.size + n < memBase := by
    simpa [Core.initIO, Core.init] using hn
  have hinitOut : ∀ cid, occVals cid (Core.initIO p input).world.output = 0 := by
    intro cid; simp [Core.initIO, occVals]
  rcases ownedIO_multi_step hp hmainEff n (c := Core.initIO p input) (stateUseOk_init hp) hroom with
    ⟨k, hk, cBad, SBad, hrun, hokBad, hfBad, houtBad⟩ | hrest
  · exact Or.inl ⟨k, hk, cBad, SBad, hrun, hokBad, hfBad,
      (fun cid => (houtBad cid).trans (hinitOut cid)),
      fun f id hcal heval hnone => contUnique_no_contUsed hokBad.contUnique hcal heval hnone⟩
  · right
    cases hrun : Machine.run (Core.stepIO p) n (Core.initIO p input) with
    | next c' =>
      rw [hrun] at hrest
      exact ⟨hrest.1, fun cid => (hrest.2 cid).trans (hinitOut cid)⟩
    | halt res =>
      rw [hrun] at hrest
      exact ⟨hrest.1, fun cid => (hrest.2 cid).trans (hinitOut cid)⟩
    | stuck => rw [hrun] at hrest; exact hrest

end Glorious.Formal
