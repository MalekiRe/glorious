module

public import Glorious.Core.Semantics

/-!
# Formal Core Types, Quantitative Use Classes, Regions, Effects, and ThreadSafety

This module defines the static type system for Glorious's formal Core validator
(`Glorious.Formal`):
- `UseClass`: the three principal use intervals from §7.1 (`[0,*]`, `[0,1]`, `[1,1]`)
- `Rgn`: static region variables and runtime cell/label/loan brands (§9, §11)
- `Row`: effect operation rows (§10)
- `FTy`: Core types with explicit region brands, use classes, and `ThreadSafe` tags
- `Ctx`: monomorphized declarations for data types, operations, and functions
- Structural derivation of `UseClass`, `Freeze`, and `ThreadSafe` (`docs/parallelism-design.md`)
-/

@[expose] public section

namespace Glorious.Formal

/-! ## Quantitative use classes (§7.1) -/

/-- The three source-visible principal ownership classes. -/
inductive UseClass where
  /-- `Use<[0, *]>`: duplicable; zero, one, or many owned uses. -/
  | dup
  /-- `Use<[0, 1]>`: affine; zero or one owned use (may be dropped). -/
  | affine
  /-- `Use<[1, 1]>`: exact-linear; must be used exactly once (cannot be dropped). -/
  | linear
  deriving DecidableEq, Repr, Inhabited

instance : BEq UseClass := ⟨fun a b => decide (a = b)⟩
instance : LawfulBEq UseClass where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

namespace UseClass

/-- Interval containment: does principal class `p` satisfy requested bound `req`?
    `[0, *]` satisfies all three; `[0, 1]` satisfies `[0, 1]` and `[1, 1]`; `[1, 1]` only `[1, 1]`. -/
def satisfies : UseClass → UseClass → Bool
  | .dup, _ => true
  | .affine, .dup => false
  | .affine, .affine => true
  | .affine, .linear => true
  | .linear, .linear => true
  | .linear, _ => false

/-- Interval intersection for aggregate derivation (§7.3). -/
def meet : UseClass → UseClass → UseClass
  | .dup, u => u
  | u, .dup => u
  | .linear, _ => .linear
  | _, .linear => .linear
  | .affine, .affine => .affine

/-- Can a value of this class be structurally copied? -/
def mayCopy : UseClass → Bool
  | .dup => true
  | .affine | .linear => false

/-- Can a value of this class be discarded/destroyed (`MayDiscard`, §7.6)? -/
def mayDrop : UseClass → Bool
  | .dup | .affine => true
  | .linear => false

/-- Must a value of this class be consumed on every path? -/
def mustUse : UseClass → Bool
  | .linear => true
  | .dup | .affine => false

theorem satisfies_refl (u : UseClass) : u.satisfies u = true := by
  cases u <;> rfl

theorem satisfies_trans {a b c : UseClass}
    (h1 : a.satisfies b = true) (h2 : b.satisfies c = true) :
    a.satisfies c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [satisfies]

theorem meet_comm (a b : UseClass) : a.meet b = b.meet a := by
  cases a <;> cases b <;> rfl

theorem meet_assoc (a b c : UseClass) : (a.meet b).meet c = a.meet (b.meet c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem meet_idem (a : UseClass) : a.meet a = a := by
  cases a <;> rfl

theorem meet_dup_left (a : UseClass) : UseClass.dup.meet a = a := by
  cases a <;> rfl

theorem meet_dup_right (a : UseClass) : a.meet .dup = a := by
  cases a <;> rfl

theorem meet_linear_left (a : UseClass) : UseClass.linear.meet a = .linear := by
  cases a <;> rfl

theorem meet_linear_right (a : UseClass) : a.meet .linear = .linear := by
  cases a <;> rfl

theorem mayCopy_iff_satisfies_dup (u : UseClass) :
    u.mayCopy = true ↔ u.satisfies .dup = true := by
  cases u <;> simp [mayCopy, satisfies]

theorem mayDrop_iff_satisfies_affine (u : UseClass) :
    u.mayDrop = true ↔ u.satisfies .affine = true := by
  cases u <;> simp [mayDrop, satisfies]

theorem mayCopy_implies_mayDrop {u : UseClass} (h : u.mayCopy = true) :
    u.mayDrop = true := by
  cases u <;> simp_all [mayCopy, mayDrop]

theorem mayDrop_meet (a b : UseClass) :
    (a.meet b).mayDrop = (a.mayDrop && b.mayDrop) := by
  cases a <;> cases b <;> rfl

theorem mayCopy_meet (a b : UseClass) :
    (a.meet b).mayCopy = (a.mayCopy && b.mayCopy) := by
  cases a <;> cases b <;> rfl

/-- Fold `meet` over a list of use classes (empty aggregate is duplicable). -/
def meetAll : List UseClass → UseClass
  | [] => .dup
  | u :: us => u.meet (meetAll us)

theorem mayDrop_meetAll (us : List UseClass) :
    (meetAll us).mayDrop = us.all UseClass.mayDrop := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [meetAll, mayDrop_meet, ih]

theorem mayCopy_meetAll (us : List UseClass) :
    (meetAll us).mayCopy = us.all UseClass.mayCopy := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [meetAll, mayCopy_meet, ih]

end UseClass

/-! ## Regions and brands (§9, §11) -/

/-- A region brand identifying a memory cell, borrow loan, label scope, or static region variable. -/
inductive Rgn where
  /-- Static region variable bound by a function or scope (`Tm.cell`, `Tm.label`, `Tm.lend`). -/
  | var (i : Nat)
  /-- Runtime memory cell address (`Frame.cell a`). -/
  | cell (a : Nat)
  /-- Runtime label scope identity (`Frame.label id`). -/
  | lab (id : Nat)
  /-- Runtime borrow identity (`Frame.lend uniq addr b`). -/
  | loan (b : Nat)
  deriving DecidableEq, Repr, Inhabited

instance : BEq Rgn := ⟨fun a b => decide (a = b)⟩
instance : LawfulBEq Rgn where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

namespace Rgn

/-- Instantiate region variable `k` with concrete region `r'`. -/
def subst (r : Rgn) (k : Nat) (r' : Rgn) : Rgn :=
  match r with
  | .var i => if i == k then r' else .var i
  | r => r

/-- Does this region equal `r`? -/
def mentions (target : Rgn) (r : Rgn) : Bool := r == target

theorem subst_id_of_ne {k : Nat} {r' r : Rgn} (h : r ≠ .var k) :
    r.subst k r' = r := by
  cases r with
  | var i =>
    have hne : i ≠ k := fun heq => h (by rw [heq])
    simp [subst, hne]
  | cell _ | lab _ | loan _ => rfl

end Rgn

/-! ## Effect rows (§10) -/

/-- An effect row: the set of monomorphized operation IDs permitted to be performed. -/
abbrev Row := List Nat

namespace Row

/-- Row inclusion: every operation in `r1` is permitted in `r2`. -/
def le (r1 r2 : Row) : Prop :=
  ∀ op, op ∈ r1 → op ∈ r2

/-- Decidable check for row inclusion. -/
def leBool (r1 r2 : Row) : Bool :=
  r1.all (fun op => r2.contains op)

theorem leBool_iff (r1 r2 : Row) : leBool r1 r2 = true ↔ le r1 r2 := by
  simp [leBool, le]

theorem le_refl (r : Row) : le r r := fun _ h => h

theorem le_trans {a b c : Row} (h1 : le a b) (h2 : le b c) : le a c :=
  fun op h => h2 op (h1 op h)

theorem le_nil (r : Row) : le [] r := fun _ h => nomatch h

/-- Union of two effect rows (`{| e1, e2}`). -/
def union (r1 r2 : Row) : Row := r1 ++ r2

/-- Remove handled operations from an effect row. -/
def remove (r handled : Row) : Row :=
  r.filter (fun op => !handled.contains op)

theorem mem_remove {r handled : Row} {op : Nat} :
    op ∈ remove r handled ↔ op ∈ r ∧ op ∉ handled := by
  simp [remove]

theorem le_union_left (r1 r2 : Row) : le r1 (union r1 r2) :=
  fun _ h => List.mem_append_left r2 h

theorem le_union_right (r1 r2 : Row) : le r2 (union r1 r2) :=
  fun _ h => List.mem_append_right r1 h

end Row

/-! ## Structural equality for `Lay` -/

namespace LayEq

mutual
/-- Structural equality test for `Lay` (nested through `List`). -/
def eqb : Lay → Lay → Bool
  | .int n1 s1, .int n2 s2 => n1 == n2 && s1 == s2
  | .fields t1 fs1, .fields t2 fs2 => t1 == t2 && eqbFields fs1 fs2
  | .tagged cs1, .tagged cs2 => eqbTagged cs1 cs2
  | .addr, .addr => true
  | .pointer, .pointer => true
  | .boxed k1, .boxed k2 => k1 == k2
  | .callable, .callable => true
  | .held, .held => true
  | .nothing, .nothing => true
  | _, _ => false

def eqbFields : List (Nat × Lay) → List (Nat × Lay) → Bool
  | [], [] => true
  | (o1, l1) :: r1, (o2, l2) :: r2 => o1 == o2 && eqb l1 l2 && eqbFields r1 r2
  | _, _ => false

def eqbTagged : List (Nat × List (Nat × Lay)) → List (Nat × List (Nat × Lay)) → Bool
  | [], [] => true
  | (t1, fs1) :: r1, (t2, fs2) :: r2 => t1 == t2 && eqbFields fs1 fs2 && eqbTagged r1 r2
  | _, _ => false
end

mutual
theorem eqb_iff : ∀ (a b : Lay), eqb a b = true ↔ a = b
  | .int n1 s1, .int n2 s2 => by simp [eqb]
  | .fields t1 fs1, .fields t2 fs2 => by simp [eqb, eqbFields_iff fs1 fs2]
  | .tagged cs1, .tagged cs2 => by simp [eqb, eqbTagged_iff cs1 cs2]
  | .addr, .addr => by simp [eqb]
  | .pointer, .pointer => by simp [eqb]
  | .boxed k1, .boxed k2 => by simp [eqb]
  | .callable, .callable => by simp [eqb]
  | .held, .held => by simp [eqb]
  | .nothing, .nothing => by simp [eqb]
  | .int .., .fields .. | .int .., .tagged .. | .int .., .addr | .int .., .pointer
  | .int .., .boxed .. | .int .., .callable | .int .., .held | .int .., .nothing
  | .fields .., .int .. | .fields .., .tagged .. | .fields .., .addr | .fields .., .pointer
  | .fields .., .boxed .. | .fields .., .callable | .fields .., .held | .fields .., .nothing
  | .tagged .., .int .. | .tagged .., .fields .. | .tagged .., .addr | .tagged .., .pointer
  | .tagged .., .boxed .. | .tagged .., .callable | .tagged .., .held | .tagged .., .nothing
  | .addr, .int .. | .addr, .fields .. | .addr, .tagged .. | .addr, .pointer
  | .addr, .boxed .. | .addr, .callable | .addr, .held | .addr, .nothing
  | .pointer, .int .. | .pointer, .fields .. | .pointer, .tagged .. | .pointer, .addr
  | .pointer, .boxed .. | .pointer, .callable | .pointer, .held | .pointer, .nothing
  | .boxed .., .int .. | .boxed .., .fields .. | .boxed .., .tagged .. | .boxed .., .addr
  | .boxed .., .pointer | .boxed .., .callable | .boxed .., .held | .boxed .., .nothing
  | .callable, .int .. | .callable, .fields .. | .callable, .tagged .. | .callable, .addr
  | .callable, .pointer | .callable, .boxed .. | .callable, .held | .callable, .nothing
  | .held, .int .. | .held, .fields .. | .held, .tagged .. | .held, .addr
  | .held, .pointer | .held, .boxed .. | .held, .callable | .held, .nothing
  | .nothing, .int .. | .nothing, .fields .. | .nothing, .tagged .. | .nothing, .addr
  | .nothing, .pointer | .nothing, .boxed .. | .nothing, .callable | .nothing, .held => by
    simp [eqb]

theorem eqbFields_iff : ∀ (as bs : List (Nat × Lay)), eqbFields as bs = true ↔ as = bs
  | [], [] => by simp [eqbFields]
  | (o1, l1) :: r1, (o2, l2) :: r2 => by
    simp [eqbFields, eqb_iff l1 l2, eqbFields_iff r1 r2, and_assoc]
  | [], _ :: _ | _ :: _, [] => by simp [eqbFields]

theorem eqbTagged_iff :
    ∀ (as bs : List (Nat × List (Nat × Lay))), eqbTagged as bs = true ↔ as = bs
  | [], [] => by simp [eqbTagged]
  | (t1, fs1) :: r1, (t2, fs2) :: r2 => by
    simp [eqbTagged, eqbFields_iff fs1 fs2, eqbTagged_iff r1 r2, and_assoc]
  | [], _ :: _ | _ :: _, [] => by simp [eqbTagged]
end

end LayEq

instance : DecidableEq Lay := fun a b =>
  if h : LayEq.eqb a b = true then isTrue ((LayEq.eqb_iff a b).mp h)
  else isFalse (fun heq => h ((LayEq.eqb_iff a b).mpr heq))

/-! ## Formal Core types -/

/-- Types for explicit typed Core validation. -/
inductive FTy where
  /-- 64-bit / width-checked integer (also used for float/char bit representations in Core). -/
  | int
  /-- Unit `()` = `Value.data 0 []`. -/
  | unit
  /-- Nominal struct or enum, identified by its index in `Ctx.data`. -/
  | data (id : Nat)
  /-- A callable (closure or resumption): parameter types, return type, outward effect row,
      use class (`dup` for normal closures, `affine`/`linear` for one-shot resumptions or linear captures),
      and whether its captures are `ThreadSafe` (`false` for resumptions). -/
  | fn (params : List FTy) (ret : FTy) (eff : Row) (use : UseClass) (ts : Bool)
  /-- A reference to an unlaid memory cell (`Tm.cell`, `uniq = true` for `&mut`, `uniq = false` for `&`),
      branded with region `r`. -/
  | ref (uniq : Bool) (r : Rgn) (inner : FTy)
  /-- A reference to a byte-laid memory cell (`Tm.cellL`, `uniq = true` for `&mut`, `uniq = false` for `&`),
      branded with region `r` and carrying its static memory layout `lay`. -/
  | refL (uniq : Bool) (r : Rgn) (lay : Lay) (inner : FTy)
  /-- A lexical label carrying payload type `payload`, branded with scope region `r`. -/
  | label (r : Rgn) (payload : FTy)
  /-- Uninhabited bottom type `!`. -/
  | never
  deriving Repr, Inhabited

namespace FTy

/-- Structural equality test for `FTy` (since `FTy` is nested through `List FTy`). -/
def eqb : FTy → FTy → Bool
  | .int, .int => true
  | .unit, .unit => true
  | .data a, .data b => a == b
  | .fn ps1 r1 e1 u1 ts1, .fn ps2 r2 e2 u2 ts2 =>
    eqbList ps1 ps2 && eqb r1 r2 && e1 == e2 && u1 == u2 && ts1 == ts2
  | .ref u1 r1 t1, .ref u2 r2 t2 => u1 == u2 && r1 == r2 && eqb t1 t2
  | .refL u1 r1 l1 t1, .refL u2 r2 l2 t2 => u1 == u2 && r1 == r2 && LayEq.eqb l1 l2 && eqb t1 t2
  | .label r1 t1, .label r2 t2 => r1 == r2 && eqb t1 t2
  | .never, .never => true
  | _, _ => false
where
  eqbList : List FTy → List FTy → Bool
    | [], [] => true
    | x :: xs, y :: ys => eqb x y && eqbList xs ys
    | _, _ => false

mutual
theorem eqb_iff : ∀ (a b : FTy), eqb a b = true ↔ a = b
  | .int, .int => by simp [eqb]
  | .unit, .unit => by simp [eqb]
  | .data a, .data b => by simp [eqb]
  | .fn ps1 r1 e1 u1 ts1, .fn ps2 r2 e2 u2 ts2 => by
    simp [eqb, eqbList_iff ps1 ps2, eqb_iff r1 r2, and_assoc]
  | .ref u1 r1 t1, .ref u2 r2 t2 => by
    simp [eqb, eqb_iff t1 t2, and_assoc]
  | .refL u1 r1 l1 t1, .refL u2 r2 l2 t2 => by
    simp [eqb, LayEq.eqb_iff l1 l2, eqb_iff t1 t2, and_assoc]
  | .label r1 t1, .label r2 t2 => by
    simp [eqb, eqb_iff t1 t2]
  | .never, .never => by simp [eqb]
  | .int, .unit | .int, .data _ | .int, .fn .. | .int, .ref .. | .int, .refL .. | .int, .label .. | .int, .never
  | .unit, .int | .unit, .data _ | .unit, .fn .. | .unit, .ref .. | .unit, .refL .. | .unit, .label .. | .unit, .never
  | .data _, .int | .data _, .unit | .data _, .fn .. | .data _, .ref .. | .data _, .refL .. | .data _, .label .. | .data _, .never
  | .fn .., .int | .fn .., .unit | .fn .., .data _ | .fn .., .ref .. | .fn .., .refL .. | .fn .., .label .. | .fn .., .never
  | .ref .., .int | .ref .., .unit | .ref .., .data _ | .ref .., .fn .. | .ref .., .refL .. | .ref .., .label .. | .ref .., .never
  | .refL .., .int | .refL .., .unit | .refL .., .data _ | .refL .., .fn .. | .refL .., .ref .. | .refL .., .label .. | .refL .., .never
  | .label .., .int | .label .., .unit | .label .., .data _ | .label .., .fn .. | .label .., .ref .. | .label .., .refL .. | .label .., .never
  | .never, .int | .never, .unit | .never, .data _ | .never, .fn .. | .never, .ref .. | .never, .refL .. | .never, .label .. => by
    simp [eqb]

theorem eqbList_iff : ∀ (as bs : List FTy), eqb.eqbList as bs = true ↔ as = bs
  | [], [] => by simp [eqb.eqbList]
  | x :: xs, y :: ys => by simp [eqb.eqbList, eqb_iff x y, eqbList_iff xs ys]
  | [], _ :: _ | _ :: _, [] => by simp [eqb.eqbList]
end

instance : BEq FTy := ⟨eqb⟩

instance : LawfulBEq FTy where
  eq_of_beq := (eqb_iff _ _).mp
  rfl := (eqb_iff _ _).mpr rfl

instance : DecidableEq FTy := fun a b =>
  if h : eqb a b = true then isTrue ((eqb_iff a b).mp h)
  else isFalse (fun heq => h ((eqb_iff a b).mpr heq))

/-- Substitute region variable `k` with `r'` throughout a type. -/
def substRgn (t : FTy) (k : Nat) (r' : Rgn) : FTy :=
  match t with
  | .int => .int
  | .unit => .unit
  | .data id => .data id
  | .fn params ret eff use ts =>
    .fn (params.map (substRgn · k r')) (ret.substRgn k r') eff use ts
  | .ref uniq r inner => .ref uniq (r.subst k r') (inner.substRgn k r')
  | .refL uniq r lay inner => .refL uniq (r.subst k r') lay (inner.substRgn k r')
  | .label r payload => .label (r.subst k r') (payload.substRgn k r')
  | .never => .never

mutual
/-- Does region `target` appear anywhere inside this type? -/
def hasRgn (target : Rgn) : FTy → Bool
  | .int | .unit | .data _ | .never => false
  | .fn params ret _ _ _ =>
    listHasRgn target params || hasRgn target ret
  | .ref _ r inner => r == target || hasRgn target inner
  | .refL _ r _ inner => r == target || hasRgn target inner
  | .label r payload => r == target || hasRgn target payload

/-- Does a region appear anywhere in a list of types? -/
def listHasRgn (target : Rgn) : List FTy → Bool
  | [] => false
  | t :: ts => hasRgn target t || listHasRgn target ts
end

mutual
theorem substRgn_eq_of_not_hasRgn {k : Nat} {r' : Rgn} :
    ∀ (t : FTy), t.hasRgn (.var k) = false → t.substRgn k r' = t
  | .int, _ => by simp [substRgn]
  | .unit, _ => by simp [substRgn]
  | .data _, _ => by simp [substRgn]
  | .never, _ => by simp [substRgn]
  | .fn params ret eff use ts, h => by
    simp only [hasRgn, Bool.or_eq_false_iff] at h
    simp only [substRgn, FTy.fn.injEq, and_true]
    exact ⟨substRgn_list_eq_of_not_hasRgn params h.1, substRgn_eq_of_not_hasRgn ret h.2⟩
  | .ref uniq r inner, h => by
    simp only [hasRgn, Bool.or_eq_false_iff] at h
    have hne : r ≠ .var k := by intro heq; subst heq; simp at h
    simp [substRgn, Rgn.subst_id_of_ne hne, substRgn_eq_of_not_hasRgn inner h.2]
  | .refL uniq r lay inner, h => by
    simp only [hasRgn, Bool.or_eq_false_iff] at h
    have hne : r ≠ .var k := by intro heq; subst heq; simp at h
    simp [substRgn, Rgn.subst_id_of_ne hne, substRgn_eq_of_not_hasRgn inner h.2]
  | .label r payload, h => by
    simp only [hasRgn, Bool.or_eq_false_iff] at h
    have hne : r ≠ .var k := by intro heq; subst heq; simp at h
    simp [substRgn, Rgn.subst_id_of_ne hne, substRgn_eq_of_not_hasRgn payload h.2]

theorem substRgn_list_eq_of_not_hasRgn {k : Nat} {r' : Rgn} :
    ∀ (ts : List FTy), listHasRgn (.var k) ts = false → ts.map (substRgn · k r') = ts
  | [], _ => rfl
  | p :: ps, h => by
    simp only [listHasRgn, Bool.or_eq_false_iff] at h
    simp [substRgn_eq_of_not_hasRgn p h.1, substRgn_list_eq_of_not_hasRgn ps h.2]
end

end FTy

/-! ## Program typing context (`Ctx`) -/

/-- One constructor of a nominal `struct` or `enum`. -/
structure CtorDecl where
  tag : Nat
  fields : List FTy
  deriving DecidableEq, Repr, BEq

/-- One nominal data type declaration. -/
structure DataDecl where
  ctors : List CtorDecl
  /-- Explicit restriction on principal use class (e.g. `affine` for `Drop` / self-holding,
      `linear` for `impl Use<[1, 1]>`). -/
  useCap : UseClass := .dup
  /-- True for `UnsafeCell<T>` (unsynchronized interior mutability; breaks `Freeze` and `ThreadSafe`). -/
  isUnsafeCell : Bool := false
  /-- True for raw pointer wrappers or explicit `!ThreadSafe` handles (e.g. `MutexGuard`, `Rc`). -/
  isNotThreadSafe : Bool := false
  /-- True for library primitives opting into `ThreadSafe` via `unsafe impl ThreadSafe`
      (e.g. `Mutex<T>`, `RwLock<T>`, `Arc<T>`, `Atomic*`), provided their payload fields are `ThreadSafe`. -/
  trustedThreadSafe : Bool := false
  deriving DecidableEq, Repr, BEq

/-- Signature of an algebraic effect operation (§10.1, §10.6). -/
structure OpSig where
  params : List FTy
  /-- `none` for terminal (`raise`, returns `!`); `some (ret, resUse)` for resumptive (`perform`).
      In Glorious 1.0, `resUse` is `.affine` (`[0, 1]`) or `.linear` (`[1, 1]`). -/
  resume : Option (FTy × UseClass)
  deriving DecidableEq, Repr, BEq

/-- Signature of a Core function `p.fns[fn]`. -/
structure FnSig where
  params : List FTy
  caps : List FTy
  ret : FTy
  eff : Row
  use : UseClass := .dup
  /-- Whether a closure of this function is `ThreadSafe` (requires all `caps` to be `ThreadSafe`). -/
  threadSafe : Bool := true
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Typing context for a monomorphized Core program. -/
structure Ctx where
  data : Array DataDecl := #[]
  ops : Array OpSig := #[]
  fns : Array FnSig := #[]
  mainRet : FTy := .unit
  mainEff : Row := []
  deriving Repr, Inhabited

namespace Ctx

/-- Look up a data type declaration by ID. -/
def data? (ctx : Ctx) (id : Nat) : Option DataDecl := ctx.data[id]?

/-- Look up a specific constructor of data type `id` by tag. -/
def ctor? (ctx : Ctx) (id tag : Nat) : Option (List FTy) :=
  (ctx.data? id).bind fun d => (d.ctors.find? (·.tag == tag)).map (·.fields)

/-- Look up an operation signature by operation ID. -/
def op? (ctx : Ctx) (op : Nat) : Option OpSig := ctx.ops[op]?

/-- Look up a function signature by function index. -/
def fn? (ctx : Ctx) (fn : Nat) : Option FnSig := ctx.fns[fn]?

/-! ## Structural derivation of `UseClass`, `Freeze`, and `ThreadSafe` -/

/-- Structural `UseClass` of a type (§7.3). Fuel bounds recursion through self-holding types
    (which are at most `affine` per §7.3). -/
def useOf (ctx : Ctx) : Nat → FTy → UseClass
  | _, .int => .dup
  | _, .unit => .dup
  | _, .never => .dup
  | _, .label _ _ => .dup
  | _, .ref false _ _ => .dup
  | _, .ref true _ _ => .affine
  | _, .refL false _ _ _ => .dup
  | _, .refL true _ _ _ => .affine
  | _, .fn _ _ _ u _ => u
  | 0, .data _ => .affine
  | fuel + 1, .data id =>
    match ctx.data? id with
    | none => .linear
    | some d =>
      let fieldUses := d.ctors.flatMap (fun c => c.fields.map (useOf ctx fuel))
      d.useCap.meet (UseClass.meetAll fieldUses)

/-- Structural `Freeze` predicate (`Glorious/Lower/Layout.lean`'s `freezeTy`):
    true iff the type contains no `UnsafeCell`. -/
def freezeOf (ctx : Ctx) : Nat → FTy → Bool
  | _, .int | _, .unit | _, .never | _, .label _ _ | _, .ref _ _ _ | _, .refL _ _ _ _ | _, .fn _ _ _ _ _ => true
  | 0, .data _ => false
  | fuel + 1, .data id =>
    match ctx.data? id with
    | none => false
    | some d =>
      !d.isUnsafeCell &&
      d.ctors.all (fun c => c.fields.all (freezeOf ctx fuel))

/-- Structural `ThreadSafe` predicate (`docs/parallelism-design.md` §1):
    - scalars, `()`, `!`: always `true`
    - labels: always `false`
    - closures/resumptions: `ts` flag (`false` for resumptions)
    - `&T`, `&mut T`: `ThreadSafe` iff `T` is `ThreadSafe`
    - nominal `struct`/`enum`: `false` if `isNotThreadSafe` or (untrusted `isUnsafeCell`);
      otherwise all fields of all constructors must be `ThreadSafe`. -/
def threadSafeOf (ctx : Ctx) : Nat → FTy → Bool
  | _, .int | _, .unit | _, .never => true
  | _, .label _ _ => false
  | _, .fn _ _ _ _ ts => ts
  | fuel, .ref _ _ inner => threadSafeOf ctx fuel inner
  | fuel, .refL _ _ _ inner => threadSafeOf ctx fuel inner
  | 0, .data _ => false
  | fuel + 1, .data id =>
    match ctx.data? id with
    | none => false
    | some d =>
      if d.isNotThreadSafe then false
      else if d.isUnsafeCell && !d.trustedThreadSafe then false
      else d.ctors.all (fun c => c.fields.all (threadSafeOf ctx fuel))

/-- Default structural fuel for `ctx`: one step per declared data type plus headroom. -/
def fuel (ctx : Ctx) : Nat := ctx.data.size + 1

def tyUse (ctx : Ctx) (t : FTy) : UseClass := ctx.useOf ctx.fuel t
def tyFreeze (ctx : Ctx) (t : FTy) : Bool := ctx.freezeOf ctx.fuel t
def tyThreadSafe (ctx : Ctx) (t : FTy) : Bool := ctx.threadSafeOf ctx.fuel t

/-- Key safety lemma: every non-`isNotThreadSafe` `Freeze` data type with `ThreadSafe` fields is `ThreadSafe`. -/
theorem threadSafe_ref_iff (ctx : Ctx) (u : Bool) (r : Rgn) (t : FTy) :
    ctx.tyThreadSafe (.ref u r t) = ctx.tyThreadSafe t := by
  simp [tyThreadSafe, fuel, threadSafeOf]

theorem threadSafe_refL_iff (ctx : Ctx) (u : Bool) (r : Rgn) (l : Lay) (t : FTy) :
    ctx.tyThreadSafe (.refL u r l t) = ctx.tyThreadSafe t := by
  simp [tyThreadSafe, fuel, threadSafeOf]

theorem label_not_threadSafe (ctx : Ctx) (r : Rgn) (t : FTy) :
    ctx.tyThreadSafe (.label r t) = false := by
  simp [tyThreadSafe, fuel, threadSafeOf]

theorem unsafeCell_not_freeze {ctx : Ctx} {id : Nat} {d : DataDecl}
    (hd : ctx.data? id = some d) (huc : d.isUnsafeCell = true) :
    ctx.tyFreeze (.data id) = false := by
  simp [tyFreeze, fuel, freezeOf, hd, huc]

theorem unsafeCell_not_threadSafe {ctx : Ctx} {id : Nat} {d : DataDecl}
    (hd : ctx.data? id = some d) (huc : d.isUnsafeCell = true)
    (hut : d.trustedThreadSafe = false) :
    ctx.tyThreadSafe (.data id) = false := by
  cases hnot : d.isNotThreadSafe <;> simp [tyThreadSafe, fuel, threadSafeOf, hd, huc, hut, hnot]

theorem guard_not_threadSafe {ctx : Ctx} {id : Nat} {d : DataDecl}
    (hd : ctx.data? id = some d) (hnot : d.isNotThreadSafe = true) :
    ctx.tyThreadSafe (.data id) = false := by
  simp [tyThreadSafe, fuel, threadSafeOf, hd, hnot]

end Ctx

end Glorious.Formal
