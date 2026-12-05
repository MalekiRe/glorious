module

public import Glorious.Check.Types
meta import Lean.Parser.Command

public section

namespace Glorious.Check

open Syntax

/-! ## What a job added, and putting it on

A job (the declarations of a unit, its signatures and constants, a group's
body, `Check.checkJobs`) goes on from a state and adds to it: entries made in
stores of its own (its ids numbered from a place of its own,
`Store.jumpTo`), entries at the end of arrays and in front of lists, entries
in maps. What it added is its result (`JobOut`, `jobOut`), which is put on
the state the jobs before it in their order left (`putOut`): what the jobs
of a unit put together, and, of the program's own groups, what a later
compile takes where nothing the group read changed (`Check.checkGroupKept`).

A job changes nothing it began with: a signature is not changed by a body,
a capture made before a group is put back when it is done (`St.capUndo`).
What one does to an entry it began with is its own while it runs, and is
not part of its result. Where what began is at hand, what a job added is
told by whether an entry is the same object (`samePtr`). -/

unsafe def samePtrImpl {α : Type} (a b : α) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b

/-- Are these the same object? (Taken to be not, where that cannot be asked.) -/
@[implemented_by samePtrImpl] def samePtr {α : Type} (_ _ : α) : Bool := false

/-- What a job added to a store: segments of its own, and entries pushed onto
a segment that was there (its start, how many it had, and those). -/
structure StoreO (α : Type) where
  segs : Array (Seg α) := #[]
  grown : Array (Nat × Nat × Array α) := #[]

/-- What a job added to a list: entries in front, or after the end. -/
inductive ListO (α : Type) where
  | front (xs : List α)
  | back (xs : List α)

/-- What a job added to a map: each entry it made. -/
abbrev MapO (κ ν : Type) := Array (κ × ν)

/-- What a job added to a map of lists: each list it made or grew. -/
abbrev MapLO (κ ν : Type) := Array (κ × ListO ν)

/-- What a job added to one part of the state, from what it began with
(`out`), and that put on another (`put`). -/
class Out (α : Type) (δ : outParam Type) where
  out : α → α → δ
  put : α → δ → α

namespace StoreO

variable {α : Type}

def out (p b : Store α) : StoreO α := Id.run do
  if samePtr p b then return {}
  let ps := p.segs
  let mut d : StoreO α := {}
  -- (Both in the order of where their segments start: gone through side by
  -- side, not each looked for among all of the other's.)
  let mut j := 0
  for sb in b.segs do
    while j < ps.size && (ps[j]?.map (·.base)).getD 0 < sb.base do j := j + 1
    match ps[j]? with
    | some sp =>
      if sp.base == sb.base then
        if samePtr sb sp then continue
        if sb.count > sp.count then
          let mut pushed : Array α := Array.mkEmpty (sb.count - sp.count)
          for i in [sp.count:sb.count] do
            if let some x := sb.get? i then pushed := pushed.push x
          d := { d with grown := d.grown.push (sp.base, sp.count, pushed) }
      else if sb.count != 0 then d := { d with segs := d.segs.push sb }
    | none => if sb.count != 0 then d := { d with segs := d.segs.push sb }
  pure d

def put (a : Store α) (d : StoreO α) : Store α := Id.run do
  if d.segs.isEmpty && d.grown.isEmpty then return a
  let mut segs := a.segs
  for (base, _, pushed) in d.grown do
    if let some i := segs.findIdx? (·.base == base) then
      segs := segs.modify i fun s => pushed.foldl Seg.push s
  -- (In the order of where they start; one begun with nothing in it gives
  -- way to one of the same start.)
  for s in d.segs do
    match segs.findIdx? (·.base ≥ s.base) with
    | some i =>
      match segs[i]? with
      | some t => segs := if t.base == s.base then segs.set! i s else segs.insertIdx! i s
      | none => pure ()
    | none => segs := segs.push s
  -- (An empty one before the last is dropped: nothing is numbered in it.)
  let n := segs.size
  let kept := segs.zipIdx.filterMap fun (s, i) => if s.count != 0 || i + 1 == n then some s else none
  pure (match kept.back? with
    | some last => { older := kept.pop, last }
    | none => {})

end StoreO

instance {α : Type} : Out (Store α) (StoreO α) where
  out := StoreO.out
  put := StoreO.put

instance {α : Type} : Out (Array α) (Array α) where
  out p b := if samePtr p b || b.size ≤ p.size then #[] else b.extract p.size b.size
  put a d := if d.isEmpty then a else a ++ d

/-- The entries `b` has in front of `p`, where `b` is `p` with entries put
in front: found by going down `b` until what is left is `p`. -/
def frontOf {α : Type} (p b : List α) : Option (List α) :=
  let rec go (acc : List α) (l : List α) : Option (List α) :=
    if samePtr l p then some acc.reverse else
    match l with
    | [] => none
    | x :: more => go (x :: acc) more
  go [] b

instance {α : Type} : Out (List α) (ListO α) where
  out p b :=
    if samePtr p b then .front []
    else match frontOf p b with
      | some xs => .front xs
      | none =>
        let lp := p.length
        let lb := b.length
        -- (Grown at the end, the entries it began with the same.)
        if lb > lp && ((b.take lp).zip p).all (fun (x, z) => samePtr x z) then .back (b.drop lp)
        else .front (b.take (lb - lp))
  put a
    | .front xs => xs ++ a
    | .back xs => a ++ xs

/-- The entries of `b` in the buckets it changed of `p`'s, where it has as many
buckets: a bucket not changed is the same object. -/
def changedEntries {κ ν : Type} [BEq κ] [Hashable κ] (p b : Std.HashMap κ ν) : Option (List (κ × ν)) :=
  let pb := p.inner.1.buckets
  let bb := b.inner.1.buckets
  if pb.size != bb.size then none else Id.run do
    let mut acc : List (κ × ν) := []
    for i in [0:bb.size] do
      match bb[i]?, pb[i]? with
      | some bl, some pl => unless samePtr bl pl do acc := bl.toList.foldl (fun acc e => (e.1, e.2) :: acc) acc
      | _, _ => pure ()
    pure (some acc)

/-- The entries of `b` that are not `p`'s, with what `p` had there. -/
def newEntries {κ ν : Type} [BEq κ] [Hashable κ] (p b : Std.HashMap κ ν) : List (κ × ν × Option ν) :=
  let es := match changedEntries p b with
    | some es => es
    | none => b.toList
  es.filterMap fun (k, v) => match p.get? k with
    | some pv => if samePtr pv v then none else some (k, v, some pv)
    | none => some (k, v, none)

instance (priority := low) {κ ν : Type} [BEq κ] [Hashable κ] : Out (Std.HashMap κ ν) (MapO κ ν) where
  -- (What it made: one it began with is its own.)
  out p b := if samePtr p b then #[] else
    ((newEntries p b).filterMap fun (k, v, was) => if was.isSome then none else some (k, v)).toArray
  put a d := d.foldl (fun m (k, v) => m.insert k v) a

/-- Entries in `bn` whose keys were not present in `p`, collected recursively. -/
partial def collectNewPMapNode {κ ν : Type} [BEq κ] [Hashable κ]
    (p : PMap κ ν) (bn : Lean.PersistentHashMap.Node κ ν) (acc : Array (κ × ν)) : Array (κ × ν) :=
  match bn with
  | .entries bes => bes.foldl (init := acc) fun acc be => match be with
    | .entry k v => if p.contains k then acc else acc.push (k, v)
    | .ref bn' => collectNewPMapNode p bn' acc
    | .null => acc
  | .collision ks vs _ => Id.run do
    let mut acc := acc
    for h : i in [0:ks.size] do
      let k := ks[i]
      if !p.contains k then
        if hv : i < vs.size then acc := acc.push (k, vs[i])
    pure acc

/-- Entries added in `bn` over `pn` (same-pointer subtrees skipped in O(1)). -/
partial def diffPMapNode {κ ν : Type} [BEq κ] [Hashable κ]
    (p : PMap κ ν) (pn bn : Lean.PersistentHashMap.Node κ ν) (acc : Array (κ × ν)) : Array (κ × ν) :=
  if samePtr pn bn then acc
  else match pn, bn with
  | .entries pes, .entries bes => Id.run do
    let mut acc := acc
    for h : i in [0:bes.size] do
      let be := bes[i]
      match pes[i]? with
      | some pe =>
        if samePtr pe be then continue
        match pe, be with
        | .ref pn', .ref bn' => acc := diffPMapNode p pn' bn' acc
        | _, .entry k v => if !p.contains k then acc := acc.push (k, v)
        | _, .ref bn' => acc := collectNewPMapNode p bn' acc
        | _, .null => pure ()
      | none =>
        match be with
        | .entry k v => if !p.contains k then acc := acc.push (k, v)
        | .ref bn' => acc := collectNewPMapNode p bn' acc
        | .null => pure ()
    pure acc
  | _, bn => collectNewPMapNode p bn acc

instance (priority := low) {κ ν : Type} [BEq κ] [Hashable κ] : Out (PMap κ ν) (MapO κ ν) where
  out p b := if samePtr p b || samePtr p.m.root b.m.root then #[] else diffPMapNode p p.m.root b.m.root #[]
  put a d := d.foldl (fun m (k, v) => m.insert k v) a

instance {κ ν : Type} [BEq κ] [Hashable κ] : Out (Std.HashMap κ (List ν)) (MapLO κ ν) where
  out p b := if samePtr p b then #[] else
    ((newEntries p b).map fun (k, v, was) => match was with
      | some pv => (k, (Out.out pv v : ListO ν))
      | none => (k, .front v)).toArray
  put a d := d.foldl (fun m (k, o) => m.insert k (Out.put ((m.get? k).getD []) o)) a

instance {κ : Type} [BEq κ] [Hashable κ] : Out (Std.HashSet κ) (Array κ) where
  out p b := if samePtr p b then #[] else
    let es : List κ := match changedEntries p.inner b.inner with
      | some es => es.map fun (k, _) => k
      | none => b.toList
    (es.filter (!p.contains ·)).toArray
  put a d := d.foldl (·.insert ·) a

instance : Out (Traits.ImplIndex Syntax.TraitKey) (Array (Traits.Impl Syntax.TraitKey)) where
  out p b := if samePtr p b || b.impls.size ≤ p.impls.size then #[] else b.impls.extract p.impls.size b.impls.size
  put a d := if d.isEmpty then a else .ofArray (a.impls ++ d)

/-- (A type is the one node, by the one number, whichever job made it.) -/
instance : Out TyIds (MapO UInt64 Syntax.Node) where
  out p b := Out.out p.map b.map
  put a d := { map := d.foldl (fun m (k, v) => m.insertIfNew k v) a.map }

/-- Of a map to implementations by their places, the places from `start` on. -/
def ownImpls {κ : Type} [BEq κ] [Hashable κ] (start : Nat) (m : Std.HashMap κ (Array Nat)) : Std.HashMap κ (Array Nat) :=
  m.fold (init := {}) fun acc k is =>
    let mine := is.filter (· ≥ start)
    if mine.isEmpty then acc else acc.insert k mine

/-- `job_part JobOutN outPartN putPartN clearPartN restorePartN [field : O, ..]`:
a part of `JobOut`, those fields of `St` each what a job added to it, `O`
(`Out`); what a job added to each (`outPartN`), it put on another state
(`putPartN`: each field taken out of the state first, so that it is held
once while it is put on, in place, not copied), the state with them empty
(`clearPartN`) and with them another's (`restorePartN`). -/
syntax "job_part " ident ident ident ident ident " [" sepBy1(ident " : " term, ", ") "]" : command

open Lean in
macro_rules
  | `(job_part $S $outN $putN $clear $restore [ $[$fs : $ts],* ]) => do
    -- (The names bound here are written as the fields are reached through
    -- them, `p.tys`: unhygienic, both.)
    let (pI, bI, aI, dI, sI) := (mkIdent `p, mkIdent `b, mkIdent `a, mkIdent `d, mkIdent `s)
    let proj := fun (x : Name) (f : TSyntax `ident) => mkIdent (x ++ f.getId)
    let mk := mkIdent (S.getId ++ `mk)
    let outs ← fs.mapM fun f => `(Out.out $(proj `p f) $(proj `b f))
    let set := fun (acc : TSyntax `term) (f : TSyntax `ident) (v : TSyntax `term) => `({ $acc with $f:ident := $v })
    let cleared ← fs.foldlM (fun acc f => do set acc f (← `({}))) aI
    let put ← fs.foldlM (fun acc (f : TSyntax `ident) => do set acc f (← `(Out.put $f:ident $(proj `d f)))) aI
    let back ← fs.foldlM (fun acc f => set acc f (proj `s f)) bI
    let tuple := fun (xs : Array (TSyntax `term)) => (do
      let mut acc := xs.back!
      for x in xs.pop.reverse do acc ← `(($x, $acc))
      pure acc : MacroM (TSyntax `term))
    let taken ← tuple (fs.map fun f => ⟨f.raw⟩)
    let projs ← tuple (fs.map fun f => ⟨(proj `a f).raw⟩)
    let fields ← (fs.zip ts).mapM fun (f, t) => `(Lean.Parser.Command.structExplicitBinder| ($f:ident : $t))
    `(structure $S where
        $[$fields]*
      def $outN ($pI $bI : St) : $S := $mk $outs*
      def $putN ($aI : St) ($dI : $S) : St :=
        let $taken:term := $projs
        let $aI := $cleared
        $put
      def $clear ($aI : St) : St := $cleared
      def $restore ($bI $sI : St) : St := $back)

end Glorious.Check
