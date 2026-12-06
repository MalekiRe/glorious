module

public import Glorious.Formal.Types

/-!
# Declarative Typing and Runtime Invariants for Glorious Core

This file defines:
1. Context well-formedness (`Ctx.ctorByTag`, `CtxOk`): every declared constructor tag is unique.
2. Static typing judgments directly over `Glorious.Core`:
   - `HasAtom`, `HasPlace`, `HasRhs`
   - `HasPat`, `Covers` (pattern exhaustiveness, F10)
   - `HasTm` (covering all safe Core forms including `case`, `caseTail`, `repeat`,
     `handle`, `handleTail`, `raise`, `perform`, `label`, `labelTail`,
     `guard`, `guardTail`, `cancel`, `cell`, `cellTail`, `cellL`, `cellTailL`, `lend`, and safe `mem`)
   - `HasClause`, `HasFn`, `ProgramOk`
3. Runtime invariants over `Glorious.Core.State` (`StoreTy`, `HasVal`, `StackOk`, `StoreOk`, `StateOk`)
   with monotonicity under `StoreTy.Extends`.
-/

@[expose] public section

namespace Glorious.Formal

open Glorious Core

/-! ## Typing environments and helper lookups -/

/-- Local variable typing environment (parallel to `Env : List Value`). -/
abbrev TEnv := List FTy

namespace Ctx

/-- Look up the data type ID and field types of a constructor by its global `tag`.
    Nullary tag `0` (`⟨0, []⟩`) is reserved for `Value.unit = .data 0 []`. -/
def ctorByTag (ctx : Ctx) (tag : Nat) : Option (Nat × List FTy) :=
  let rec go (i : Nat) : Option (Nat × List FTy) :=
    if h : i < ctx.data.size then
      match ctx.data[i].ctors.find? (·.tag == tag) with
      | some c => some (i, c.fields)
      | none => go (i + 1)
    else none
  go 0

/-- Find the first declared data type whose sole constructor is `⟨0, [.int, .int]⟩`
    (the `(Int, Int)` pair returned by `Host.call` op `1` = `read int`). -/
def intPairData? (ctx : Ctx) : Option Nat :=
  let rec go (i : Nat) : Option Nat :=
    if h : i < ctx.data.size then
      if ctx.data[i].ctors = [⟨0, [.int, .int]⟩] then some i
      else go (i + 1)
    else none
  go 0

theorem intPairData?_go_sound (ctx : Ctx) :
    ∀ (i pairId : Nat),
      Ctx.intPairData?.go ctx i = some pairId →
      ∃ d, ctx.data? pairId = some d ∧ d.ctors = [⟨0, [.int, .int]⟩] := by
  intro i
  induction hfuel : ctx.data.size - i generalizing i with
  | zero =>
    intro pairId h
    unfold Ctx.intPairData?.go at h
    split at h
    · omega
    · cases h
  | succ k ih =>
    intro pairId h
    unfold Ctx.intPairData?.go at h
    split at h
    · next hlt =>
      split at h
      · next hctors =>
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨ctx.data[i], by simp [Ctx.data?, hlt], hctors⟩
      · exact ih (i + 1) (by omega) pairId h
    · cases h

theorem intPairData?_sound {ctx : Ctx} {pairId : Nat}
    (h : ctx.intPairData? = some pairId) :
    ∃ d, ctx.data? pairId = some d ∧ d.ctors = [⟨0, [.int, .int]⟩] :=
  intPairData?_go_sound ctx 0 pairId h

/-- All constructors of a declared data type `id`. -/
def ctorsOf (ctx : Ctx) (id : Nat) : List CtorDecl :=
  match ctx.data? id with
  | some d => d.ctors
  | none => []

/-- A context is well-formed if:
    1. No declared constructor is nullary with tag 0 (reserved for `Value.unit = .data 0 []`;
       tuples such as `(Int, Int)` returned by `Host.call` op `1` use tag 0 with non-empty fields).
    2. `ctorByTag` agrees with every declared constructor of every data type
       (i.e. global constructor tags are unique).
    3. Every declared constructor of a data type has a distinct tag. -/
structure Ok (ctx : Ctx) : Prop where
  noUnitTag : ∀ id d c, ctx.data? id = some d → c ∈ d.ctors → c.tag = 0 → c.fields ≠ []
  ctorByTag_sound : ∀ tag id fields,
    ctx.ctorByTag tag = some (id, fields) →
    ∃ d, ctx.data? id = some d ∧ ⟨tag, fields⟩ ∈ d.ctors
  ctorByTag_complete : ∀ id d c,
    ctx.data? id = some d → c ∈ d.ctors →
    ctx.ctorByTag c.tag = some (id, c.fields)

end Ctx

/-! ## Store typing (monotone runtime type assignment) -/

/-- Permanent type assignment for runtime continuations, labels, and cells.
    Because `Core.Semantics` never reuses continuation IDs, label IDs, or cell addresses,
    `StoreTy` only grows monotonically along execution. -/
structure StoreTy where
  conts : Nat → Option (FTy × FTy × Row × UseClass)
  labels : Nat → Option FTy
  cells : Nat → Option FTy
  laid : Nat → Option (Laid × FTy)

namespace StoreTy

def empty : StoreTy := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

/-- `S'` extends `S` if every existing assignment in `S` is preserved in `S'`. -/
structure Extends (S S' : StoreTy) : Prop where
  conts : ∀ id sig, S.conts id = some sig → S'.conts id = some sig
  labels : ∀ id t, S.labels id = some t → S'.labels id = some t
  cells : ∀ a t, S.cells a = some t → S'.cells a = some t
  laid : ∀ a lt, S.laid a = some lt → S'.laid a = some lt

theorem Extends.refl (S : StoreTy) : Extends S S :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem Extends.trans {S1 S2 S3 : StoreTy} (h1 : Extends S1 S2) (h2 : Extends S2 S3) :
    Extends S1 S3 :=
  ⟨fun id sig h => h2.conts id sig (h1.conts id sig h),
   fun id t h => h2.labels id t (h1.labels id t h),
   fun a t h => h2.cells a t (h1.cells a t h),
   fun a lt h => h2.laid a lt (h1.laid a lt h)⟩

def addCont (S : StoreTy) (id : Nat) (sig : FTy × FTy × Row × UseClass) : StoreTy :=
  { S with conts := fun k => if k = id then some sig else S.conts k }

def addLabel (S : StoreTy) (id : Nat) (t : FTy) : StoreTy :=
  { S with labels := fun k => if k = id then some t else S.labels k }

def addCell (S : StoreTy) (a : Nat) (t : FTy) : StoreTy :=
  { S with cells := fun k => if k = a then some t else S.cells k }

def addLaid (S : StoreTy) (a : Nat) (l : Laid) (t : FTy) : StoreTy :=
  { S with laid := fun k => if k = a then some (l, t) else S.laid k }

theorem extends_addCont {S : StoreTy} {id : Nat} {sig : FTy × FTy × Row × UseClass}
    (hfresh : S.conts id = none) : Extends S (S.addCont id sig) := by
  refine ⟨?_, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  intro k sig' hk
  simp only [addCont]
  split
  · next heq => subst heq; rw [hfresh] at hk; cases hk
  · exact hk

theorem extends_addLabel {S : StoreTy} {id : Nat} {t : FTy}
    (hfresh : S.labels id = none) : Extends S (S.addLabel id t) := by
  refine ⟨fun _ _ h => h, ?_, fun _ _ h => h, fun _ _ h => h⟩
  intro k t' hk
  simp only [addLabel]
  split
  · next heq => subst heq; rw [hfresh] at hk; cases hk
  · exact hk

theorem extends_addCell {S : StoreTy} {a : Nat} {t : FTy}
    (hfresh : S.cells a = none) : Extends S (S.addCell a t) := by
  refine ⟨fun _ _ h => h, fun _ _ h => h, ?_, fun _ _ h => h⟩
  intro k t' hk
  simp only [addCell]
  split
  · next heq => subst heq; rw [hfresh] at hk; cases hk
  · exact hk

theorem extends_addLaid {S : StoreTy} {a : Nat} {l : Laid} {t : FTy}
    (hfresh : S.laid a = none) : Extends S (S.addLaid a l t) := by
  refine ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, ?_⟩
  intro k lt hk
  simp only [addLaid]
  split
  · next heq => subst heq; rw [hfresh] at hk; cases hk
  · exact hk

end StoreTy

/-! ## Pure-byte memory layouts (`checkLay`, `followLay`, `MemValOk`, `MemWellFormed`) -/

mutual
/-- Minimum byte span accessed by a pure-byte layout. -/
def laySpan : Lay → Nat
  | .int n _ => n
  | .fields _ fs => laySpanFields fs
  | .tagged cs => laySpanTagged cs
  | _ => 0

def laySpanFields : List (Nat × Lay) → Nat
  | [] => 0
  | (at_, l) :: rest => max (at_ + laySpan l) (laySpanFields rest)

def laySpanTagged : List (Nat × List (Nat × Lay)) → Nat
  | [] => 1
  | (_, fs) :: rest => max (max 1 (laySpanFields fs)) (laySpanTagged rest)
end

mutual
/-- Whether a layout is purely byte-represented (contains no `.held`, `.boxed`, `.callable`, `.addr`, `.pointer`, or `.nothing`). -/
def layNoHeld : Lay → Bool
  | .int _ _ => true
  | .fields _ fs => layNoHeldFields fs
  | .tagged cs => layNoHeldTagged cs
  | _ => false

def layNoHeldFields : List (Nat × Lay) → Bool
  | [] => true
  | (_, l) :: rest => layNoHeld l && layNoHeldFields rest

def layNoHeldTagged : List (Nat × List (Nat × Lay)) → Bool
  | [] => true
  | (_, fs) :: rest => layNoHeldFields fs && layNoHeldTagged rest
end

/-- Whether two byte intervals `[o1, o1 + s1)` and `[o2, o2 + s2)` are disjoint. -/
def rangesDisjoint (o1 s1 o2 s2 : Nat) : Bool :=
  s1 == 0 || s2 == 0 || decide (o1 + s1 ≤ o2) || decide (o2 + s2 ≤ o1)

/-- Whether `[o1, o1 + s1)` is disjoint from every field in `fs`. -/
def fieldDisjointFrom (o1 s1 : Nat) : List (Nat × Lay) → Bool
  | [] => true
  | (o2, l2) :: rest => rangesDisjoint o1 s1 o2 (laySpan l2) && fieldDisjointFrom o1 s1 rest

/-- Whether all fields in `fs` occupy pairwise disjoint byte ranges. -/
def fieldsDisjoint : List (Nat × Lay) → Bool
  | [] => true
  | (o1, l1) :: rest => fieldDisjointFrom o1 (laySpan l1) rest && fieldsDisjoint rest

/-- Whether every non-empty field in `fs` starts at offset `≥ 1` (disjoint from the tag byte at `0`). -/
def fieldsPastTag : List (Nat × Lay) → Bool
  | [] => true
  | (o, l) :: rest => (laySpan l == 0 || decide (1 ≤ o)) && fieldsPastTag rest

/-- Decidable check that a list of constructor tags has no duplicates. -/
def tagsNodup : List Nat → Bool
  | [] => true
  | t :: ts => !ts.contains t && tagsNodup ts

mutual
/-- Decidable check that a pure-byte layout `l` faithfully represents type `t` in `ctx`. -/
def checkLay (ctx : Ctx) : Lay → FTy → Bool
  | .int _ _, .int => true
  | .fields tag fs, .unit => tag == 0 && fs.isEmpty
  | .fields tag fs, .data id =>
    match ctx.data? id with
    | some d =>
      match d.ctors with
      | [c] => c.tag == tag && fieldsDisjoint fs && checkLayFields ctx fs c.fields
      | _ => false
    | none => false
  | .tagged cs, .data id =>
    match ctx.data? id with
    | some d =>
      decide (cs.length ≤ 256) &&
      tagsNodup (cs.map (·.1)) &&
      d.ctors.all (fun c => (cs.lookup c.tag).isSome) &&
      checkLayTagged ctx id cs
    | none => false
  | _, _ => false

def checkLayFields (ctx : Ctx) : List (Nat × Lay) → List FTy → Bool
  | [], [] => true
  | (_, l) :: fs, t :: ts => checkLay ctx l t && checkLayFields ctx fs ts
  | _, _ => false

def checkLayTagged (ctx : Ctx) (id : Nat) : List (Nat × List (Nat × Lay)) → Bool
  | [] => true
  | (tag, fs) :: rest =>
    (match ctx.ctorByTag tag with
     | some (id', fieldTys) =>
       id' == id && fieldsPastTag fs && fieldsDisjoint fs && checkLayFields ctx fs fieldTys
     | none => false) &&
    checkLayTagged ctx id rest
end

/-- Decidable check that `l : Laid` faithfully lays out type `t` and allocates enough bytes for `laySpan l.lay`. -/
def checkLaid (ctx : Ctx) (l : Laid) (t : FTy) : Bool :=
  checkLay ctx l.lay t && decide (laySpan l.lay ≤ l.size)

/-- Follow a static field path into a single-constructor laid-out data type,
    accumulating the byte offset from the base address. -/
def followLay (ctx : Ctx) : Lay → FTy → List Nat → Option (Nat × Lay × FTy)
  | l, t, [] => some (0, l, t)
  | .fields tag fs, .data id, i :: path =>
    match ctx.data? id with
    | some d =>
      match d.ctors with
      | [c] =>
        if c.tag == tag then
          match fs[i]?, c.fields[i]? with
          | some (at_, fl), some ft =>
            (followLay ctx fl ft path).map fun (off, l', t') => (at_ + off, l', t')
          | _, _ => none
        else none
      | _ => none
    | none => none
  | _, _, _ :: _ => none

/-- Every byte in `[addr, addr + n)` is live in `mem.bytes`. -/
def bytesLive (mem : Memory) (addr n : Nat) : Prop :=
  ∀ i, i < n → mem.bytes.contains (addr + i) = true

mutual
/-- `mem` at `addr` holds a well-typed byte-laid value of layout `lay` and type `t`. -/
inductive MemValOk (ctx : Ctx) (mem : Memory) : Nat → Lay → FTy → Prop where
  | int {addr n : Nat} {signed : Bool} :
      bytesLive mem addr n →
      MemValOk ctx mem addr (.int n signed) .int
  | unit {addr : Nat} :
      MemValOk ctx mem addr (.fields 0 []) .unit
  | fields {addr tag id : Nat} {fs : List (Nat × Lay)} {d : DataDecl} {c : CtorDecl} :
      ctx.data? id = some d →
      d.ctors = [c] →
      c.tag = tag →
      MemValOkFields ctx mem addr fs c.fields →
      MemValOk ctx mem addr (.fields tag fs) (.data id)
  | tagged {addr id idx tag : Nat} {cs : List (Nat × List (Nat × Lay))}
      {fs : List (Nat × Lay)} {fieldTys : List FTy} :
      bytesLive mem addr 1 →
      mem.read addr 1 = some idx →
      cs[idx]? = some (tag, fs) →
      ctx.ctorByTag tag = some (id, fieldTys) →
      MemValOkFields ctx mem addr fs fieldTys →
      MemValOk ctx mem addr (.tagged cs) (.data id)

inductive MemValOkFields (ctx : Ctx) (mem : Memory) : Nat → List (Nat × Lay) → List FTy → Prop where
  | nil {addr : Nat} : MemValOkFields ctx mem addr [] []
  | cons {addr at_ : Nat} {l : Lay} {fs : List (Nat × Lay)} {t : FTy} {ts : List FTy} :
      MemValOk ctx mem (addr + at_) l t →
      MemValOkFields ctx mem addr fs ts →
      MemValOkFields ctx mem addr ((at_, l) :: fs) (t :: ts)
end

/-- Structural well-formedness of byte-addressed `Memory`:
    all live blocks lie in `[memBase, next)`, have pairwise disjoint reserved intervals
    `[a, a + max sz 1)`, and `bytes` is the exact disjoint union of all live block intervals `[a, a + sz)`. -/
structure MemWellFormed (m : Memory) : Prop where
  nextGeBase : memBase ≤ m.next
  blockBounds : ∀ a sz, m.blocks[a]? = some sz → memBase ≤ a ∧ a + max sz 1 ≤ m.next
  blocksDisjoint : ∀ a1 sz1 a2 sz2,
    m.blocks[a1]? = some sz1 → m.blocks[a2]? = some sz2 → a1 ≠ a2 →
    a1 + max sz1 1 ≤ a2 ∨ a2 + max sz2 1 ≤ a1
  blockBytesLive : ∀ a sz, m.blocks[a]? = some sz → bytesLive m a sz
  bytesInBlocks : ∀ b, m.bytes.contains b = true →
    ∃ a sz, m.blocks[a]? = some sz ∧ a ≤ b ∧ b < a + sz

/-! ## Field paths in static types -/

/-- Follow a static field path into a single-constructor data type. -/
def followTy (ctx : Ctx) : FTy → List Nat → Option FTy
  | t, [] => some t
  | .data id, i :: path =>
    match ctx.data? id with
    | some d =>
      match d.ctors with
      | [c] =>
        match c.fields[i]? with
        | some ft => followTy ctx ft path
        | none => none
      | _ => none
    | none => none
  | _, _ :: _ => none

/-- Follow a runtime `PathStep` list into a type (used for `.ref addr borrow path`). -/
def partTy (ctx : Ctx) : FTy → List PathStep → Option FTy
  | t, [] => some t
  | .data id, s :: path =>
    match ctx.data? id with
    | some d =>
      match s.tag with
      | none =>
        match d.ctors with
        | [c] => (c.fields[s.field]?).bind (partTy ctx · path)
        | _ => none
      | some tag =>
        match d.ctors.find? (·.tag == tag) with
        | some c => (c.fields[s.field]?).bind (partTy ctx · path)
        | none => none
    | none => none
  | _, _ :: _ => none

/-! ## Primitive typing -/

/-- Expected argument types and result type of a Core primitive `Prim`. -/
def primSig : Prim → Option (List FTy × FTy)
  | .cast _ _ => some ([.int], .int)
  | .int _ _ => some ([.int, .int], .int)
  | .conv _ _ => some ([.int], .int)
  | .floatAs _ _ _ => some ([.int], .int)
  | .f64Add | .f64Sub | .f64Mul | .f64Div | .f64Lt | .f64Eq
  | .f64OfInt | .f64ToInt | .f64Narrow | .f64Widen | .f64OfDecimal
  | .f64Digits | .f64Exp10 | .f64Sqrt | .f64Round =>
    some ([.int, .int], .int)
  | .fixed _ => none  -- fixed arrays use specialized lowering; safe Core checks scalar/ADT prims

/-! ## Static typing judgments -/

/-- Typing of an `Atom` in `Γ`. -/
inductive HasAtom (Γ : TEnv) : Atom → FTy → Prop where
  | var {i : Nat} {t : FTy} : Γ[i]? = some t → HasAtom Γ (.var i) t
  | int (n : Int) : HasAtom Γ (.int n) .int

/-- Pointwise typing of a list of atoms. -/
inductive HasAtoms (Γ : TEnv) : List Atom → List FTy → Prop where
  | nil : HasAtoms Γ [] []
  | cons {a : Atom} {as : List Atom} {t : FTy} {ts : List FTy} :
      HasAtom Γ a t → HasAtoms Γ as ts → HasAtoms Γ (a :: as) (t :: ts)

/-- Typing of a `Place` in `Γ`. -/
inductive HasPlace (ctx : Ctx) (Γ : TEnv) : Place → FTy → Prop where
  | mk {pl : Place} {t0 t : FTy} :
      Γ[pl.var]? = some t0 →
      followTy ctx t0 pl.path = some t →
      HasPlace ctx Γ pl t

/-- Typing of a control-free `Rhs`. -/
inductive HasRhs (ctx : Ctx) (Γ : TEnv) : Rhs → FTy → Prop where
  | atom {a : Atom} {t : FTy} :
      HasAtom Γ a t → HasRhs ctx Γ (.atom a) t
  | place {pl : Place} {t : FTy} :
      HasPlace ctx Γ pl t → HasRhs ctx Γ (.place pl) t
  | prim {p : Prim} {args : List Atom} {ps : List FTy} {r : FTy} :
      primSig p = some (ps, r) →
      HasAtoms Γ args ps →
      HasRhs ctx Γ (.prim p args) r
  | unit :
      HasRhs ctx Γ (.construct 0 []) .unit
  | construct {tag id : Nat} {args : List Atom} {fields : List FTy} :
      ctx.ctorByTag tag = some (id, fields) →
      HasAtoms Γ args fields →
      HasRhs ctx Γ (.construct tag args) (.data id)
  | closure {fn : Nat} {caps : List Atom} {sig : FnSig} :
      ctx.fn? fn = some sig →
      HasAtoms Γ caps sig.caps →
      HasRhs ctx Γ (.closure fn caps) (.fn sig.params sig.ret sig.eff sig.use sig.threadSafe)

mutual

/-- Pattern typing: `HasPat ctx p t bs` means pattern `p` matches values of type `t`
    and binds locals of types `bs` (in left-to-right binder order). -/
inductive HasPat (ctx : Ctx) : Pat → FTy → List FTy → Prop where
  | wild (t : FTy) : HasPat ctx .wild t []
  | bind (t : FTy) : HasPat ctx .bind t [t]
  | int (n : Int) : HasPat ctx (.int n) .int []
  | unit : HasPat ctx (.ctor 0 []) .unit []
  | ctor {tag id : Nat} {ps : List Pat} {fields bs : List FTy} :
      ctx.ctorByTag tag = some (id, fields) →
      HasPats ctx ps fields bs →
      HasPat ctx (.ctor tag ps) (.data id) bs

/-- Pointwise pattern typing. -/
inductive HasPats (ctx : Ctx) : List Pat → List FTy → List FTy → Prop where
  | nil : HasPats ctx [] [] []
  | cons {p : Pat} {ps : List Pat} {t : FTy} {ts b bs : List FTy} :
      HasPat ctx p t b → HasPats ctx ps ts bs →
      HasPats ctx (p :: ps) (t :: ts) (b ++ bs)

end

/-- Pattern exhaustiveness (F10): a list of pattern rows covers a list of types.
    Clean, syntax-directed coverage predicate:
    - Any row of all wild/bind patterns covers everything.
    - For a single-column `data id`, covering every constructor tag of `id`
      with irrefutable sub-patterns (wild/bind) covers `[.data id]`.
    - For `[.unit]`, a row `[.ctor 0 []]` covers `[.unit]`.
    - Generalizes cleanly to arbitrary multi-column clauses where the last clause
      is a catch-all or constructors exhaust the head column. -/
def isIrrefutable : Pat → Bool
  | .wild | .bind => true
  | .ctor 0 [] => true
  | _ => false

def rowIrrefutable (ps : List Pat) : Bool :=
  ps.all isIrrefutable

/-- Decidable exhaustiveness check for a list of clauses against parameter types `ts`.
    Accepts:
    1. Any clause list containing a catch-all (all-irrefutable) row of matching arity, OR
    2. Single-argument match over `.data id` where every constructor `c` of `id` has a clause
       `[.ctor c.tag subPats]` with all `subPats` irrefutable and matching `c.fields.length`, OR
    3. Empty-constructor (`!`) data type with zero constructors. -/
def coversBool (ctx : Ctx) (ts : List FTy) (clauses : List Clause) : Bool :=
  if clauses.any (fun c => c.pats.length == ts.length && rowIrrefutable c.pats) then true
  else
    match ts with
    | [.never] => true
    | [.data id] =>
      match ctx.data? id with
      | some d =>
        d.ctors.all fun ctor =>
          clauses.any fun c =>
            match c.pats with
            | [.ctor tag sub] =>
              tag == ctor.tag && sub.length == ctor.fields.length && rowIrrefutable sub
            | _ => false
      | none => false
    | _ => false

/-- Safe Core memory operations (excluding raw unsafe pointer/byte ops `alloc`/`free`/`readBits`/...). -/
inductive HasSafeMem (ctx : Ctx) (Γ : TEnv) : MemOp → List Atom → FTy → Prop where
  | load {a : Atom} {uniq : Bool} {r : Rgn} {t : FTy} :
      HasAtom Γ a (.ref uniq r t) →
      HasSafeMem ctx Γ .load [a] t
  | store {a v : Atom} {r : Rgn} {t : FTy} :
      HasAtom Γ a (.ref true r t) →
      HasAtom Γ v t →
      HasSafeMem ctx Γ .store [a, v] .unit
  | swap {a v : Atom} {r : Rgn} {t : FTy} :
      HasAtom Γ a (.ref true r t) →
      HasAtom Γ v t →
      HasSafeMem ctx Γ .swap [a, v] t
  | tag {a : Atom} {uniq : Bool} {r : Rgn} {t : FTy} :
      HasAtom Γ a (.ref uniq r t) →
      HasSafeMem ctx Γ .tag [a] .int
  | focusSingle {a : Atom} {uniq : Bool} {r : Rgn} {id : Nat} {d : DataDecl} {c : CtorDecl}
      {i : Nat} {ft : FTy} :
      HasAtom Γ a (.ref uniq r (.data id)) →
      ctx.data? id = some d →
      d.ctors = [c] →
      c.fields[i]? = some ft →
      HasSafeMem ctx Γ .focus [a, .int i] (.ref uniq r ft)
  | loadL {a : Atom} {uniq : Bool} {r : Rgn} {lay : Lay} {t : FTy} :
      HasAtom Γ a (.refL uniq r lay t) →
      HasSafeMem ctx Γ (.loadL lay) [a] t
  | storeL {a v : Atom} {r : Rgn} {lay : Lay} {t : FTy} :
      HasAtom Γ a (.refL true r lay t) →
      HasAtom Γ v t →
      HasSafeMem ctx Γ (.storeL lay) [a, v] .unit
  | swapL {a v : Atom} {r : Rgn} {lay : Lay} {t : FTy} :
      HasAtom Γ a (.refL true r lay t) →
      HasAtom Γ v t →
      HasSafeMem ctx Γ (.swapL lay) [a, v] t
  | tagL {a : Atom} {path : List Atom} {uniq : Bool} {r : Rgn} {lay : Lay} {t : FTy} :
      HasAtom Γ a (.refL uniq r lay t) →
      HasAtoms Γ path (List.replicate path.length .int) →
      HasSafeMem ctx Γ (.tagL lay) (a :: path) .int
  | focusLSingle {a : Atom} {uniq : Bool} {r : Rgn} {tag id : Nat} {fs : List (Nat × Lay)}
      {d : DataDecl} {c : CtorDecl} {i at_ : Nat} {fl : Lay} {ft : FTy} :
      HasAtom Γ a (.refL uniq r (.fields tag fs) (.data id)) →
      ctx.data? id = some d →
      d.ctors = [c] →
      c.tag = tag →
      fs[i]? = some (at_, fl) →
      c.fields[i]? = some ft →
      HasSafeMem ctx Γ (.focusL (.fields tag fs)) [a, .int i] (.refL uniq r fl ft)

/-- Safe host I/O operations (`Glorious.Host.call` ops `0`, `1`, `21`, `22`):
    - `0` (`write value`): 1 arg of any typed `FTy`, returns `.unit`.
    - `1` (`read int`): 0 args, returns `.data pairId` when `ctx.data? pairId = some d`
      and `d.ctors = [⟨0, [.int, .int]⟩]`.
    - `21` (`write char`): 1 arg of `.int`, returns `.unit`.
    - `22` (`flush line`): 0 args, returns `.unit`. -/
inductive HasSafeHost (ctx : Ctx) (Γ : TEnv) : Nat → List Atom → FTy → Prop where
  | writeVal {a : Atom} {t : FTy} :
      HasAtom Γ a t →
      HasSafeHost ctx Γ 0 [a] .unit
  | readInt {pairId : Nat} {d : DataDecl} :
      ctx.data? pairId = some d →
      d.ctors = [⟨0, [.int, .int]⟩] →
      HasSafeHost ctx Γ 1 [] (.data pairId)
  | writeChar {a : Atom} :
      HasAtom Γ a .int →
      HasSafeHost ctx Γ 21 [a] .unit
  | flushLine :
      HasSafeHost ctx Γ 22 [] .unit

mutual

/-- Typing of a safe Core term `tm`:
    `HasTm ctx Γ tm ret eff` means in local environment `Γ`, `tm` produces a value of type `ret`
    and performs only operations in `eff`. -/
inductive HasTm (ctx : Ctx) : TEnv → Tm → FTy → Row → Prop where
  | ret {Γ : TEnv} {a : Atom} {ret : FTy} {eff : Row} :
      HasAtom Γ a ret →
      HasTm ctx Γ (.ret a) ret eff
  | let_ {Γ : TEnv} {rhs : Rhs} {body : Tm} {t ret : FTy} {eff : Row} :
      HasRhs ctx Γ rhs t →
      HasTm ctx (Γ ++ [t]) body ret eff →
      HasTm ctx Γ (.let_ rhs body) ret eff
  | call {Γ : TEnv} {f : Atom} {args : List Atom} {body : Tm}
      {ps : List FTy} {r ret : FTy} {feff eff : Row} {u : UseClass} {ts : Bool} :
      HasAtom Γ f (.fn ps r feff u ts) →
      HasAtoms Γ args ps →
      Row.le feff eff →
      HasTm ctx (Γ ++ [r]) body ret eff →
      HasTm ctx Γ (.call f args body) ret eff
  | callLabel {Γ : TEnv} {f a : Atom} {body : Tm} {rg : Rgn} {τ r ret : FTy} {eff : Row} :
      HasAtom Γ f (.label rg τ) →
      HasAtom Γ a τ →
      HasTm ctx (Γ ++ [r]) body ret eff →
      HasTm ctx Γ (.call f [a] body) ret eff
  | tail {Γ : TEnv} {f : Atom} {args : List Atom}
      {ps : List FTy} {ret : FTy} {feff eff : Row} {u : UseClass} {ts : Bool} :
      HasAtom Γ f (.fn ps ret feff u ts) →
      HasAtoms Γ args ps →
      Row.le feff eff →
      HasTm ctx Γ (.tail f args) ret eff
  | tailLabel {Γ : TEnv} {f a : Atom} {rg : Rgn} {τ ret : FTy} {eff : Row} :
      HasAtom Γ f (.label rg τ) →
      HasAtom Γ a τ →
      HasTm ctx Γ (.tail f [a]) ret eff
  | handle {Γ : TEnv} {retFn : Nat} {ops : List (Nat × Nat)} {caps : List Atom}
      {thunk : Atom} {body : Tm}
      {capTys : List FTy} {thunkRet hRet ret : FTy} {thunkEff eff : Row}
      {u : UseClass} {ts : Bool} {retSig : FnSig} :
      HasAtoms Γ caps capTys →
      HasAtom Γ thunk (.fn [] thunkRet thunkEff u ts) →
      ctx.fn? retFn = some retSig →
      retSig.caps = capTys →
      retSig.params = [thunkRet] →
      retSig.ret = hRet →
      Row.le retSig.eff eff →
      Row.le (Row.remove thunkEff (ops.map (·.1))) eff →
      (∀ op arm, (op, arm) ∈ ops →
        ∃ opSig armSig,
          ctx.op? op = some opSig ∧
          ctx.fn? arm = some armSig ∧
          armSig.caps = capTys ∧
          armSig.ret = hRet ∧
          Row.le armSig.eff eff ∧
          match opSig.resume with
          | none => armSig.params = opSig.params
          | some (resTy, resUse) =>
            armSig.params = opSig.params ++ [.fn [resTy] hRet eff resUse false]) →
      HasTm ctx (Γ ++ [hRet]) body ret eff →
      HasTm ctx Γ (.handle retFn ops caps thunk body) ret eff
  | handleTail {Γ : TEnv} {retFn : Nat} {ops : List (Nat × Nat)} {caps : List Atom}
      {thunk : Atom}
      {capTys : List FTy} {thunkRet ret : FTy} {thunkEff eff : Row}
      {u : UseClass} {ts : Bool} {retSig : FnSig} :
      HasAtoms Γ caps capTys →
      HasAtom Γ thunk (.fn [] thunkRet thunkEff u ts) →
      ctx.fn? retFn = some retSig →
      retSig.caps = capTys →
      retSig.params = [thunkRet] →
      retSig.ret = ret →
      Row.le retSig.eff eff →
      Row.le (Row.remove thunkEff (ops.map (·.1))) eff →
      (∀ op arm, (op, arm) ∈ ops →
        ∃ opSig armSig,
          ctx.op? op = some opSig ∧
          ctx.fn? arm = some armSig ∧
          armSig.caps = capTys ∧
          armSig.ret = ret ∧
          Row.le armSig.eff eff ∧
          match opSig.resume with
          | none => armSig.params = opSig.params
          | some (resTy, resUse) =>
            armSig.params = opSig.params ++ [.fn [resTy] ret eff resUse false]) →
      HasTm ctx Γ (.handleTail retFn ops caps thunk) ret eff
  | raise {Γ : TEnv} {op : Nat} {args : List Atom} {opSig : OpSig} {ret : FTy} {eff : Row} :
      ctx.op? op = some opSig →
      opSig.resume = none →
      op ∈ eff →
      HasAtoms Γ args opSig.params →
      HasTm ctx Γ (.raise op args) ret eff
  | perform {Γ : TEnv} {op : Nat} {args : List Atom} {body : Tm}
      {opSig : OpSig} {resTy ret : FTy} {resUse : UseClass} {eff : Row} :
      ctx.op? op = some opSig →
      opSig.resume = some (resTy, resUse) →
      op ∈ eff →
      HasAtoms Γ args opSig.params →
      HasTm ctx (Γ ++ [resTy]) body ret eff →
      HasTm ctx Γ (.perform op args body) ret eff
  | label {Γ : TEnv} {thunk : Atom} {body : Tm}
      {rg : Rgn} {τ ret : FTy} {teff eff : Row} {u : UseClass} {ts : Bool} :
      HasAtom Γ thunk (.fn [.label rg τ] τ teff u ts) →
      Row.le teff eff →
      HasTm ctx (Γ ++ [τ]) body ret eff →
      HasTm ctx Γ (.label thunk body) ret eff
  | labelTail {Γ : TEnv} {thunk : Atom}
      {rg : Rgn} {ret : FTy} {teff eff : Row} {u : UseClass} {ts : Bool} :
      HasAtom Γ thunk (.fn [.label rg ret] ret teff u ts) →
      Row.le teff eff →
      HasTm ctx Γ (.labelTail thunk) ret eff
  | guard {Γ : TEnv} {cleanup thunk : Atom} {body : Tm}
      {cRet tRet ret : FTy} {teff eff : Row} {cu tu : UseClass} {cts tts : Bool} :
      HasAtom Γ cleanup (.fn [] cRet [] cu cts) →
      HasAtom Γ thunk (.fn [] tRet teff tu tts) →
      Row.le teff eff →
      HasTm ctx (Γ ++ [tRet]) body ret eff →
      HasTm ctx Γ (.guard cleanup thunk body) ret eff
  | guardTail {Γ : TEnv} {cleanup thunk : Atom}
      {cRet ret : FTy} {teff eff : Row} {cu tu : UseClass} {cts tts : Bool} :
      HasAtom Γ cleanup (.fn [] cRet [] cu cts) →
      HasAtom Γ thunk (.fn [] ret teff tu tts) →
      Row.le teff eff →
      HasTm ctx Γ (.guardTail cleanup thunk) ret eff
  | cancel {Γ : TEnv} {k : Atom} {body : Tm}
      {ps : List FTy} {r ret : FTy} {keff eff : Row} {u : UseClass} {ts : Bool} :
      HasAtom Γ k (.fn ps r keff u ts) →
      Row.le keff eff →
      HasTm ctx (Γ ++ [.unit]) body ret eff →
      HasTm ctx Γ (.cancel k body) ret eff
  | cell {Γ : TEnv} {init thunk : Atom} {body : Tm}
      {rg : Rgn} {tInit tRet ret : FTy} {teff eff : Row} {u : UseClass} {ts : Bool} :
      HasAtom Γ init tInit →
      HasAtom Γ thunk (.fn [.ref true rg tInit] tRet teff u ts) →
      Row.le teff eff →
      HasTm ctx (Γ ++ [tRet]) body ret eff →
      HasTm ctx Γ (.cell init thunk body) ret eff
  | cellTail {Γ : TEnv} {init thunk : Atom}
      {rg : Rgn} {tInit ret : FTy} {teff eff : Row} {u : UseClass} {ts : Bool} :
      HasAtom Γ init tInit →
      HasAtom Γ thunk (.fn [.ref true rg tInit] ret teff u ts) →
      Row.le teff eff →
      HasTm ctx Γ (.cellTail init thunk) ret eff
  | cellL {Γ : TEnv} {l : Laid} {init thunk : Atom} {body : Tm}
      {rg : Rgn} {tInit tRet ret : FTy} {teff eff : Row} {u : UseClass} {ts : Bool} :
      checkLaid ctx l tInit = true →
      HasAtom Γ init tInit →
      HasAtom Γ thunk (.fn [.refL true rg l.lay tInit] tRet teff u ts) →
      Row.le teff eff →
      HasTm ctx (Γ ++ [tRet]) body ret eff →
      HasTm ctx Γ (.cellL l init thunk body) ret eff
  | cellTailL {Γ : TEnv} {l : Laid} {init thunk : Atom}
      {rg : Rgn} {tInit ret : FTy} {teff eff : Row} {u : UseClass} {ts : Bool} :
      checkLaid ctx l tInit = true →
      HasAtom Γ init tInit →
      HasAtom Γ thunk (.fn [.refL true rg l.lay tInit] ret teff u ts) →
      Row.le teff eff →
      HasTm ctx Γ (.cellTailL l init thunk) ret eff
  | lend {Γ : TEnv} {uniq : Bool} {r thunk : Atom} {pre post : List Atom} {body : Tm}
      {rg rg' : Rgn} {origUniq : Bool} {inner tRet ret : FTy}
      {preTys postTys : List FTy} {teff eff : Row} {u : UseClass} {ts : Bool} :
      HasAtom Γ r (.ref origUniq rg inner) →
      (uniq = true → origUniq = true) →
      HasAtoms Γ pre preTys →
      HasAtoms Γ post postTys →
      HasAtom Γ thunk (.fn (preTys ++ .ref uniq rg' inner :: postTys) tRet teff u ts) →
      Row.le teff eff →
      HasTm ctx (Γ ++ [tRet]) body ret eff →
      HasTm ctx Γ (.lend uniq r thunk pre post body) ret eff
  | mem {Γ : TEnv} {op : MemOp} {args : List Atom} {body : Tm} {t ret : FTy} {eff : Row} :
      HasSafeMem ctx Γ op args t →
      HasTm ctx (Γ ++ [t]) body ret eff →
      HasTm ctx Γ (.mem op args body) ret eff
  | host {Γ : TEnv} {id : Nat} {args : List Atom} {body : Tm} {t ret : FTy} {eff : Row} :
      HasSafeHost ctx Γ id args t →
      HasTm ctx (Γ ++ [t]) body ret eff →
      HasTm ctx Γ (.host id args body) ret eff
  | case {Γ : TEnv} {args : List Atom} {clauses : List Clause} {body : Tm}
      {argTys : List FTy} {cRet ret : FTy} {eff : Row} :
      HasAtoms Γ args argTys →
      coversBool ctx argTys clauses = true →
      HasCaseClauses ctx Γ argTys clauses cRet eff →
      HasTm ctx (Γ ++ [cRet]) body ret eff →
      HasTm ctx Γ (.case args clauses body) ret eff
  | caseTail {Γ : TEnv} {args : List Atom} {clauses : List Clause}
      {argTys : List FTy} {ret : FTy} {eff : Row} :
      HasAtoms Γ args argTys →
      coversBool ctx argTys clauses = true →
      HasCaseClauses ctx Γ argTys clauses ret eff →
      HasTm ctx Γ (.caseTail args clauses) ret eff
  | repeat {Γ : TEnv} {retFn : Nat} {ops : List (Nat × Nat)} {caps : List Atom}
      {body : Tm} {capTys : List FTy} {bodyRet ret : FTy} {bodyEff eff : Row}
      {retSig : FnSig} :
      HasAtoms Γ caps capTys →
      ctx.fn? retFn = some retSig →
      retSig.caps = capTys →
      retSig.params = [bodyRet] →
      retSig.ret = ret →
      Row.le retSig.eff eff →
      Row.le (Row.remove bodyEff (ops.map (·.1))) eff →
      (∀ op arm, (op, arm) ∈ ops →
        ∃ opSig armSig,
          ctx.op? op = some opSig ∧
          ctx.fn? arm = some armSig ∧
          armSig.caps = capTys ∧
          armSig.ret = ret ∧
          Row.le armSig.eff eff ∧
          match opSig.resume with
          | none => armSig.params = opSig.params
          | some (resTy, resUse) =>
            armSig.params = opSig.params ++ [.fn [resTy] ret eff resUse false]) →
      HasTm ctx Γ body bodyRet bodyEff →
      HasTm ctx Γ (.repeat retFn ops caps body) ret eff

/-- Typing of inline `Tm.case` / `Tm.caseTail` clauses (run in `Γ ++ pattern bindings`). -/
inductive HasCaseClauses (ctx : Ctx) : TEnv → List FTy → List Clause → FTy → Row → Prop where
  | nil {Γ : TEnv} {argTys : List FTy} {ret : FTy} {eff : Row} :
      HasCaseClauses ctx Γ argTys [] ret eff
  | cons {Γ : TEnv} {argTys : List FTy} {c : Clause} {cs : List Clause} {bs : List FTy}
      {ret : FTy} {eff : Row} :
      HasPats ctx c.pats argTys bs →
      HasTm ctx (Γ ++ bs) c.body ret eff →
      HasCaseClauses ctx Γ argTys cs ret eff →
      HasCaseClauses ctx Γ argTys (c :: cs) ret eff

end

/-- Typing of a top-level function's clauses (run in `params ++ caps ++ pattern bindings`). -/
inductive HasFnClauses (ctx : Ctx) (sig : FnSig) : List Clause → Prop where
  | nil : HasFnClauses ctx sig []
  | cons {c : Clause} {cs : List Clause} {bs : List FTy} :
      HasPats ctx c.pats sig.params bs →
      HasTm ctx (sig.params ++ sig.caps ++ bs) c.body sig.ret sig.eff →
      HasFnClauses ctx sig cs →
      HasFnClauses ctx sig (c :: cs)

/-- A Core function `F` matches its signature `sig`. -/
structure HasFn (ctx : Ctx) (F : Core.Fn) (sig : FnSig) : Prop where
  covers : coversBool ctx sig.params F.clauses = true
  clauses : HasFnClauses ctx sig F.clauses

/-- Whole-program well-typedness against `ctx`. -/
structure ProgramOk (ctx : Ctx) (p : Core.Program) : Prop where
  ctxOk : ctx.Ok
  sameLen : p.fns.size = ctx.fns.size
  fnsOk : ∀ i (h : i < p.fns.size) (h' : i < ctx.fns.size),
    HasFn ctx p.fns[i] ctx.fns[i]
  dropsOk : ∀ fn d, (fn, d) ∈ p.drops →
    ∃ fsig dsig,
      ctx.fn? fn = some fsig ∧
      ctx.fn? d = some dsig ∧
      dsig.params = fsig.caps ∧
      dsig.caps = [] ∧
      dsig.ret = .unit ∧
      dsig.eff = []
  mainOk : HasTm ctx [] p.main ctx.mainRet ctx.mainEff

/-! ## Runtime value typing (`HasVal`) and monotonicity -/

mutual

/-- Runtime value typing relative to `ctx` and monotone store typing `S`. -/
inductive HasVal (ctx : Ctx) (S : StoreTy) : Value → FTy → Prop where
  | int (n : Int) : HasVal ctx S (.int n) .int
  | unit : HasVal ctx S (.data 0 []) .unit
  | data {tag id : Nat} {vs : List Value} {fields : List FTy} :
      ctx.ctorByTag tag = some (id, fields) →
      HasVals ctx S vs fields →
      HasVal ctx S (.data tag vs) (.data id)
  | clo {fn : Nat} {caps : List Value} {sig : FnSig} :
      ctx.fn? fn = some sig →
      HasVals ctx S caps sig.caps →
      HasVal ctx S (.clo fn caps) (.fn sig.params sig.ret sig.eff sig.use sig.threadSafe)
  | cont {id : Nat} {argTy retTy : FTy} {eff : Row} {u : UseClass} :
      S.conts id = some (argTy, retTy, eff, u) →
      HasVal ctx S (.cont id) (.fn [argTy] retTy eff u false)
  | label {id : Nat} {rg : Rgn} {τ : FTy} :
      S.labels id = some τ →
      HasVal ctx S (.label id) (.label rg τ)
  | ref {a b : Nat} {path : List PathStep} {uniq : Bool} {rg : Rgn} {cellTy t : FTy} :
      S.cells a = some cellTy →
      partTy ctx cellTy path = some t →
      (∀ s ∈ path, s.tag = none) →
      HasVal ctx S (.ref a b path) (.ref uniq rg t)
  | refL {base off b : Nat} {l : Laid} {cellTy t : FTy} {lay : Lay} {fpath : List Nat}
      {uniq : Bool} {rg : Rgn} :
      S.laid base = some (l, cellTy) →
      checkLaid ctx l cellTy = true →
      followLay ctx l.lay cellTy fpath = some (off, lay, t) →
      HasVal ctx S (.ref (base + off) b []) (.refL uniq rg lay t)

inductive HasVals (ctx : Ctx) (S : StoreTy) : List Value → List FTy → Prop where
  | nil : HasVals ctx S [] []
  | cons {v : Value} {vs : List Value} {t : FTy} {ts : List FTy} :
      HasVal ctx S v t → HasVals ctx S vs ts → HasVals ctx S (v :: vs) (t :: ts)

end

mutual

theorem HasVal.mono {ctx : Ctx} {S S' : StoreTy} (hext : S.Extends S') :
    ∀ {v : Value} {t : FTy}, HasVal ctx S v t → HasVal ctx S' v t
  | _, _, .int n => .int n
  | _, _, .unit => .unit
  | _, _, .data hctor hvs => .data hctor (HasVals.mono hext hvs)
  | _, _, .clo hfn hcaps => .clo hfn (HasVals.mono hext hcaps)
  | _, _, .cont hc => .cont (hext.conts _ _ hc)
  | _, _, .label hl => .label (hext.labels _ _ hl)
  | _, _, .ref hcell hpart hnone => .ref (hext.cells _ _ hcell) hpart hnone
  | _, _, .refL hlaid hcl hfol => .refL (hext.laid _ _ hlaid) hcl hfol

theorem HasVals.mono {ctx : Ctx} {S S' : StoreTy} (hext : S.Extends S') :
    ∀ {vs : List Value} {ts : List FTy}, HasVals ctx S vs ts → HasVals ctx S' vs ts
  | _, _, .nil => .nil
  | _, _, .cons hv hvs => .cons (hv.mono hext) (hvs.mono hext)

end

theorem HasVals.length_eq {ctx : Ctx} {S : StoreTy} :
    ∀ {vs : List Value} {ts : List FTy}, HasVals ctx S vs ts → vs.length = ts.length
  | _, _, .nil => rfl
  | _, _, .cons _ hvs => congrArg Nat.succ hvs.length_eq

theorem HasVals.append {ctx : Ctx} {S : StoreTy} :
    ∀ {vs1 vs2 : List Value} {ts1 ts2 : List FTy},
      HasVals ctx S vs1 ts1 → HasVals ctx S vs2 ts2 →
      HasVals ctx S (vs1 ++ vs2) (ts1 ++ ts2)
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons hv h1, h2 => .cons hv (h1.append h2)

theorem HasVals.getElem? {ctx : Ctx} {S : StoreTy} :
    ∀ {vs : List Value} {ts : List FTy} {i : Nat} {t : FTy},
      HasVals ctx S vs ts → ts[i]? = some t →
      ∃ v, vs[i]? = some v ∧ HasVal ctx S v t
  | _, _, _, _, .nil, h => by simp at h
  | v :: _, t' :: _, 0, t, .cons hv _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨v, rfl, hv⟩
  | _ :: _, _ :: _, i + 1, t, .cons _ hvs, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨v, hv, hvt⟩ := hvs.getElem? h
    exact ⟨v, by simp [hv], hvt⟩

/-! ## Runtime stack, handler, store, and machine state invariants -/

/-- Operations handled by a handler frame (for effect-row accounting). -/
def handledOps (h : Handler) : Row := h.ops.map (·.1)

/-- A runtime `Handler` is well-typed with input `inTy`, output `outTy`, and outer row `outEff`. -/
inductive HandlerOk (ctx : Ctx) (S : StoreTy) (h : Handler)
    (inTy outTy : FTy) (outEff : Row) : Prop where
  | mk {capTys : List FTy} {retSig : FnSig}
      (capsOk : HasVals ctx S h.caps capTys)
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
      HandlerOk ctx S h inTy outTy outEff

theorem HandlerOk.mono {ctx : Ctx} {S S' : StoreTy} (hext : S.Extends S')
    {h : Handler} {inTy outTy : FTy} {outEff : Row}
    (hok : HandlerOk ctx S h inTy outTy outEff) :
    HandlerOk ctx S' h inTy outTy outEff := by
  cases hok with
  | mk hcaps hret hrc hrp hro hre hops =>
    exact .mk (hcaps.mono hext) hret hrc hrp hro hre hops

/-- Whether an `After` action for an exit target is well-typed against the stack below the target. -/
inductive AfterOk (ctx : Ctx) (S : StoreTy) : After → FTy → Row → Prop where
  | yield {v : Value} {t : FTy} {eff : Row} :
      HasVal ctx S v t →
      AfterOk ctx S (.yield v) t eff
  | invoke {fn : Nat} {caps args : List Value} {sig : FnSig} {eff : Row} :
      ctx.fn? fn = some sig →
      HasVals ctx S caps sig.caps →
      HasVals ctx S args sig.params →
      Row.le sig.eff eff →
      AfterOk ctx S (.invoke fn caps args) sig.ret eff

theorem AfterOk.mono {ctx : Ctx} {S S' : StoreTy} (hext : S.Extends S')
    {a : After} {t : FTy} {eff : Row} (h : AfterOk ctx S a t eff) :
    AfterOk ctx S' a t eff := by
  cases h with
  | yield hv => exact .yield (hv.mono hext)
  | invoke hfn hc ha he => exact .invoke hfn (hc.mono hext) (ha.mono hext) he

/-- Stack typing: `StackOk ctx S stack inTy inEff outTy outEff` means `stack` expects a value
    of type `inTy`, handles/forwards all operations in `inEff` down to `outEff`, and ultimately
    delivers a result of type `outTy`. -/
inductive StackOk (ctx : Ctx) (S : StoreTy) :
    List Frame → FTy → Row → FTy → Row → Prop where
  | nil {ret : FTy} {inEff outEff : Row} :
      Row.le inEff outEff →
      StackOk ctx S [] ret inEff ret outEff
  | call {ρ : Env} {Γ : TEnv} {body : Tm} {stack : List Frame}
      {inTy midTy outTy : FTy} {inEff bodyEff outEff : Row} :
      Row.le inEff bodyEff →
      HasVals ctx S ρ Γ →
      HasTm ctx (Γ ++ [inTy]) body midTy bodyEff →
      StackOk ctx S stack midTy bodyEff outTy outEff →
      StackOk ctx S (.call ρ body :: stack) inTy inEff outTy outEff
  | handler {id : Nat} {h : Handler} {stack : List Frame}
      {inTy hOut outTy : FTy} {inEff midEff outEff : Row} :
      HandlerOk ctx S h inTy hOut midEff →
      Row.le (Row.remove inEff (handledOps h)) midEff →
      StackOk ctx S stack hOut midEff outTy outEff →
      StackOk ctx S (.handler id h :: stack) inTy inEff outTy outEff
  | label {id : Nat} {stack : List Frame} {t outTy : FTy} {eff outEff : Row} :
      S.labels id = some t →
      StackOk ctx S stack t eff outTy outEff →
      StackOk ctx S (.label id :: stack) t eff outTy outEff
  | guard {fn : Nat} {caps : List Value} {sig : FnSig} {stack : List Frame}
      {inTy outTy : FTy} {eff outEff : Row} :
      ctx.fn? fn = some sig →
      HasVals ctx S caps sig.caps →
      sig.params = [] →
      sig.eff = [] →
      StackOk ctx S stack inTy eff outTy outEff →
      StackOk ctx S (.guard fn caps :: stack) inTy eff outTy outEff
  | cell {a : Nat} {cellTy : FTy} {stack : List Frame}
      {inTy outTy : FTy} {eff outEff : Row} :
      S.cells a = some cellTy →
      StackOk ctx S stack inTy eff outTy outEff →
      StackOk ctx S (.cell a :: stack) inTy eff outTy outEff
  | cellL {a : Nat} {l : Laid} {cellTy : FTy} {stack : List Frame}
      {inTy outTy : FTy} {eff outEff : Row} :
      S.laid a = some (l, cellTy) →
      StackOk ctx S stack inTy eff outTy outEff →
      StackOk ctx S (.cell a :: stack) inTy eff outTy outEff
  | lend {uniq : Bool} {a b : Nat} {cellTy : FTy} {stack : List Frame}
      {inTy outTy : FTy} {eff outEff : Row} :
      S.cells a = some cellTy →
      StackOk ctx S stack inTy eff outTy outEff →
      StackOk ctx S (.lend uniq a b :: stack) inTy eff outTy outEff
  | yield {v : Value} {anyTy vTy outTy : FTy} {stack : List Frame} {eff outEff : Row} :
      HasVal ctx S v vTy →
      StackOk ctx S stack vTy eff outTy outEff →
      StackOk ctx S (.yield v :: stack) anyTy eff outTy outEff
  | exit {target : Target} {after : After} {anyTy sIn targetTy outTy : FTy}
      {stack above below : List Frame} {fr : Frame} {inEff sEff targetEff outEff : Row} :
      Row.le inEff [] →
      StackOk ctx S stack sIn sEff outTy outEff →
      stack = above ++ fr :: below →
      (∀ f ∈ above, f.isTarget target = false) →
      fr.isTarget target = true →
      AfterOk ctx S after targetTy targetEff →
      StackOk ctx S below targetTy targetEff outTy outEff →
      StackOk ctx S (.exit target after :: stack) anyTy inEff outTy outEff
  | loop {id : Nat} {h : Handler} {ρ : Env} {Γ : TEnv} {body : Tm} {stack : List Frame}
      {bodyRet hOut outTy : FTy} {inEff bodyEff midEff outEff : Row} :
      HandlerOk ctx S h bodyRet hOut midEff →
      Row.le (Row.remove inEff (handledOps h)) midEff →
      Row.le (Row.remove bodyEff (handledOps h)) midEff →
      HasVals ctx S ρ Γ →
      HasTm ctx Γ body bodyRet bodyEff →
      StackOk ctx S stack hOut midEff outTy outEff →
      StackOk ctx S (.loop id h ρ body :: stack) bodyRet inEff outTy outEff

theorem StackOk.mono {ctx : Ctx} {S S' : StoreTy} (hext : S.Extends S') :
    ∀ {stack : List Frame} {inTy outTy : FTy} {inEff outEff : Row},
      StackOk ctx S stack inTy inEff outTy outEff →
      StackOk ctx S' stack inTy inEff outTy outEff
  | _, _, _, _, _, .nil hle => .nil hle
  | _, _, _, _, _, .call hle hρ hbody hst => .call hle (hρ.mono hext) hbody (hst.mono hext)
  | _, _, _, _, _, .handler hh hrow hst => .handler (hh.mono hext) hrow (hst.mono hext)
  | _, _, _, _, _, .label hl hst => .label (hext.labels _ _ hl) (hst.mono hext)
  | _, _, _, _, _, .guard hfn hcaps hps heff hst =>
      .guard hfn (hcaps.mono hext) hps heff (hst.mono hext)
  | _, _, _, _, _, .cell hc hst => .cell (hext.cells _ _ hc) (hst.mono hext)
  | _, _, _, _, _, .cellL hl hst => .cellL (hext.laid _ _ hl) (hst.mono hext)
  | _, _, _, _, _, .lend hc hst => .lend (hext.cells _ _ hc) (hst.mono hext)
  | _, _, _, _, _, .yield hv hst => .yield (hv.mono hext) (hst.mono hext)
  | _, _, _, _, _, .exit hle hstack hsplit hno htar hafter hbelow =>
      .exit hle (hstack.mono hext) hsplit hno htar (hafter.mono hext) (hbelow.mono hext)
  | _, _, _, _, _, .loop hh hrow1 hrow2 hρ hbody hst =>
      .loop (hh.mono hext) hrow1 hrow2 (hρ.mono hext) hbody (hst.mono hext)

/-- Weakening the input effect row of a stack. -/
theorem StackOk.weakenEff {ctx : Ctx} {S : StoreTy} :
    ∀ {stack : List Frame} {inTy outTy : FTy} {e1 e2 outEff : Row},
      Row.le e1 e2 →
      StackOk ctx S stack inTy e2 outTy outEff →
      StackOk ctx S stack inTy e1 outTy outEff
  | _, _, _, _, _, _, hle, .nil h => .nil (Row.le_trans hle h)
  | _, _, _, _, _, _, hle, .call h hρ hbody hst => .call (Row.le_trans hle h) hρ hbody hst
  | _, _, _, _, _, _, hle, .handler hh hrow hst =>
      .handler hh (fun op hop => by
        rw [Row.mem_remove] at hop
        exact hrow op (Row.mem_remove.mpr ⟨hle op hop.1, hop.2⟩)) hst
  | _, _, _, _, _, _, hle, .label hl hst => .label hl (hst.weakenEff hle)
  | _, _, _, _, _, _, hle, .guard hfn hc hp he hst => .guard hfn hc hp he (hst.weakenEff hle)
  | _, _, _, _, _, _, hle, .cell hc hst => .cell hc (hst.weakenEff hle)
  | _, _, _, _, _, _, hle, .cellL hl hst => .cellL hl (hst.weakenEff hle)
  | _, _, _, _, _, _, hle, .lend hc hst => .lend hc (hst.weakenEff hle)
  | _, _, _, _, _, _, hle, .yield hv hst => .yield hv (hst.weakenEff hle)
  | _, _, _, _, _, _, hle, .exit h hstack hsplit hno htar hafter hbelow =>
      .exit (Row.le_trans hle h) hstack hsplit hno htar hafter hbelow
  | _, _, _, _, _, _, hle, .loop hh hrow1 hrow2 hρ hbody hst =>
      .loop hh (fun op hop => by
        rw [Row.mem_remove] at hop
        exact hrow1 op (Row.mem_remove.mpr ⟨hle op hop.1, hop.2⟩)) hrow2 hρ hbody hst

/-- Composing a captured stack segment onto a receiving stack (used when resuming a continuation). -/
theorem StackOk.append {ctx : Ctx} {S : StoreTy} :
    ∀ {seg stack : List Frame} {inTy midTy outTy : FTy} {inEff midEff outEff : Row},
      StackOk ctx S seg inTy inEff midTy midEff →
      StackOk ctx S stack midTy midEff outTy outEff →
      StackOk ctx S (seg ++ stack) inTy inEff outTy outEff
  | _, _, _, _, _, _, _, _, .nil hle, hst => hst.weakenEff hle
  | _, _, _, _, _, _, _, _, .call hle hρ hbody hseg, hst =>
      .call hle hρ hbody (hseg.append hst)
  | _, _, _, _, _, _, _, _, .handler hh hrow hseg, hst =>
      .handler hh hrow (hseg.append hst)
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
  | _, _, _, _, _, _, _, _, .exit hle hstack hsplit hno htar hafter hbelow, hst =>
      .exit hle (hstack.append hst) (by simp [hsplit, List.append_assoc]) hno htar hafter (hbelow.append hst)
  | _, _, _, _, _, _, _, _, .loop hh hrow1 hrow2 hρ hbody hseg, hst =>
      .loop hh hrow1 hrow2 hρ hbody (hseg.append hst)

/-- Well-typedness of the runtime store against `S`. -/
structure StoreOk (ctx : Ctx) (S : StoreTy) (store : Store Frame) : Prop where
  contsFresh : ∀ id, store.conts.length ≤ id → S.conts id = none
  contsOk : ∀ id seg,
    store.conts[id]? = some (some seg) →
    ∃ argTy retTy segEff eff u,
      S.conts id = some (argTy, retTy, eff, u) ∧
      StackOk ctx S seg argTy segEff retTy eff
  labelsFresh : ∀ id, store.labels ≤ id → S.labels id = none
  cellsFresh : ∀ a, store.cells.size ≤ a → S.cells a = none
  cellsBound : store.cells.size < memBase
  heldEmpty : ∀ (id : Nat), store.held.values[id]? = none
  memAboveBase : ∀ a, a < memBase → store.mem.bytes.contains a = false
  memWf : MemWellFormed store.mem
  laidFresh : ∀ a, a < memBase ∨ store.mem.next ≤ a → S.laid a = none
  laidMeta : ∀ a l t, S.laid a = some (l, t) →
    checkLaid ctx l t = true ∧ memBase ≤ a ∧ a + max l.size 1 ≤ store.mem.next ∧
    (∀ sz, store.mem.blocks[a]? = some sz → sz = l.size)
  laidDisjoint : ∀ a1 l1 t1 a2 l2 t2,
    S.laid a1 = some (l1, t1) → S.laid a2 = some (l2, t2) → a1 ≠ a2 →
    a1 + max l1.size 1 ≤ a2 ∨ a2 + max l2.size 1 ≤ a1
  laidDisjointBlocks : ∀ a1 l1 t1 a2 sz2,
    S.laid a1 = some (l1, t1) → store.mem.blocks[a2]? = some sz2 → a1 ≠ a2 →
    a1 + max l1.size 1 ≤ a2 ∨ a2 + max sz2 1 ≤ a1
  laidOk : ∀ a l t, S.laid a = some (l, t) →
    store.mem.blocks[a]? = some l.size →
    MemValOk ctx store.mem a l.lay t
  cellsOk : ∀ a v,
    store.cells[a]? = some (some v) →
    ∃ t, S.cells a = some t ∧ HasVal ctx S v t

/-- The scope/handler ID owned by a frame, if any (used to prove all active IDs are distinct). -/
def frameId : Frame → Option Nat
  | .handler id _ => some id
  | .loop id _ _ _ => some id
  | .label id => some id
  | _ => none

def stackIds (stack : List Frame) : List Nat :=
  stack.filterMap frameId

def contsIds : Conts Frame → List Nat
  | [] => []
  | none :: rest => contsIds rest
  | some seg :: rest => stackIds seg ++ contsIds rest

/-- All handler and label frame IDs across the active stack and all captured continuations
    are strictly below `bound` and pairwise distinct (`List.Nodup`). -/
structure IdsUnique (stack : List Frame) (conts : Conts Frame) (bound : Nat) : Prop where
  allBelow : ∀ id ∈ stackIds stack ++ contsIds conts, id < bound
  nodup : (stackIds stack ++ contsIds conts).Nodup

theorem stackIds_append (a b : List Frame) :
    stackIds (a ++ b) = stackIds a ++ stackIds b := by
  simp [stackIds, List.filterMap_append]

theorem frameId_eq_some_of_isTarget {fr : Frame} {target : Target}
    (h : fr.isTarget target = true) :
    match target with
    | .label id => frameId fr = some id
    | .handler id => frameId fr = some id := by
  cases fr <;> cases target <;> simp [Frame.isTarget, frameId] at h ⊢ <;> exact h

theorem mem_stackIds_of_isTarget {fr : Frame} {stack : List Frame} {id : Nat}
    (hmem : fr ∈ stack) (h : fr.isTarget (.handler id) = true ∨ fr.isTarget (.label id) = true) :
    id ∈ stackIds stack := by
  rw [stackIds, List.mem_filterMap]
  refine ⟨fr, hmem, ?_⟩
  rcases h with hh | hl
  · exact frameId_eq_some_of_isTarget hh
  · exact frameId_eq_some_of_isTarget hl

/-- Well-typedness of a complete Core machine state. -/
inductive StateOk (ctx : Ctx) (S : StoreTy) (s : Core.State) : Prop where
  | mk {Γ : TEnv} {tmTy : FTy} {tmEff : Row}
      (envOk : HasVals ctx S s.env Γ)
      (tmOk : HasTm ctx Γ s.tm tmTy tmEff)
      (stackOk : StackOk ctx S s.stack tmTy tmEff ctx.mainRet ctx.mainEff)
      (storeOk : StoreOk ctx S s.store)
      (idsOk : IdsUnique s.stack s.store.conts s.store.labels) :
      StateOk ctx S s

end Glorious.Formal
