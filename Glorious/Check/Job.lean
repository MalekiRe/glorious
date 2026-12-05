module

public import Glorious.Check.Job.Part0
public import Glorious.Check.Job.Part1
public import Glorious.Check.Job.Part2
public import Glorious.Check.Job.Part3
public import Glorious.Check.Job.Part4
public import Glorious.Check.Job.Part5
public import Glorious.Check.Job.Part6
public import Glorious.Check.Job.Part7
public import Glorious.Check.Job.Part8
public import Glorious.Check.Job.Part9

public section

namespace Glorious.Check

open Syntax

/-- Each dictionary of the entries of a dictionary table, once, by its place:
the entry, its place in the entry, and its place down the dictionaries it is
made of. -/
partial def dictPlaces (table : Array (Nat × List Elab.DictE)) : Array (List Nat × Elab.DictE) := Id.run do
  let mut seen : Std.HashSet USize := {}
  let mut out : Array (List Nat × Elab.DictE) := #[]
  let mut todo : List (List Nat × Elab.DictE) := []
  for ((_, ds), i) in table.zipIdx do
    for (d, j) in ds.zipIdx do todo := ([i, j], d) :: todo
  todo := todo.reverse
  while !todo.isEmpty do
    match todo with
    | (place, d) :: more =>
      todo := more
      unless seen.contains (addrOf d) do
        seen := seen.insert (addrOf d)
        out := out.push (place, d)
        if let .impl _ subs := d then
          todo := (subs.zipIdx.map fun (s, k) => (place ++ [k], s)) ++ todo
    | [] => pure ()
  pure out

/-- The dictionary of a table at a place (`dictPlaces`). -/
def dictAt (table : Array (Nat × List Elab.DictE)) : List Nat → Option Elab.DictE
  | i :: j :: down => do
    let (_, ds) ← table[i]?
    down.foldlM (fun d k => match d with
      | .impl _ subs => subs[k]?
      | .param _ => none) (← ds[j]?)
  | _ => none

/-- What a job added to the state it began with (`jobOut`): each part, and
the rest as the job left it. -/
structure JobOut where
  /-- The rest, as the job left it: what says where the check is. -/
  rest : St
  /-- Where the implementations the job declared start. -/
  implsStart : Nat
  assocUses : Array (TyHead × Ty × TyHead × Ty × FnName × Option Syntax.Here)
  part0 : JobOut0
  part1 : JobOut1
  part2 : JobOut2
  part3 : JobOut3
  part4 : JobOut4
  part5 : JobOut5
  part6 : JobOut6
  part7 : JobOut7
  part8 : JobOut8
  part9 : JobOut9
  /-- The types of the implementations of the dictionaries it made, each by
  its place among them (`dictPlaces`), not where it is in memory
  (`St.dictTypes`): what is kept is read again by another process. -/
  dictTypes : Array (List Nat × List (String × Syntax.TypeExpr))

/-- What a job that began with `p` and left `b` added. -/
def jobOut (p b : St) : JobOut :=
  { rest := clearPart9 <| clearPart8 <| clearPart7 <| clearPart6 <| clearPart5 <| clearPart4 <| clearPart3 <| clearPart2 <| clearPart1 <| clearPart0 <| { b with
      assocUses := #[],
      solvedFit := {}, leavesFit := {}, leavesAt := {},
      tyMemo := {}, dictShared := {}, dictByShape := {}, destroyFit := {}, fitParams := {}, modules := {}, body := {}, blockRoots := {}, blockRootsAt := 0,
      -- (Of where implementations are, only those it declared.)
      implsByBase := ownImpls p.impls.size b.implsByBase, implsByHead := ownImpls p.impls.size b.implsByHead }
    implsStart := p.impls.size
    assocUses := Out.out p.assocUses b.assocUses
    part0 := outPart0 p b, part1 := outPart1 p b, part2 := outPart2 p b, part3 := outPart3 p b
    part4 := outPart4 p b, part5 := outPart5 p b, part6 := outPart6 p b, part7 := outPart7 p b
    part8 := outPart8 p b
    part9 := { outPart9 p b with dictTypes := #[] }
    dictTypes := (dictPlaces (b.dictTable.extract p.dictTable.size b.dictTable.size)).filterMap fun (place, e) =>
      (b.dictTypes[addrOf e]?).map (place, ·) }

/-- `d` put on `a`: the state after the job that made `d`, after what made
`a`. -/
def putOut (a : St) (d : JobOut) : St :=
  let b := d.rest
  -- (Extract scalar and non-parted fields first and clear mutated maps/arrays
  -- on `a` so `a` and those collections are held uniquely while updated in place.)
  let shift := a.impls.size - d.implsStart
  let brands := max a.brands b.brands
  let anyMust := a.anyMust || b.anyMust
  let modules := a.modules
  let shapes := a.shapes || b.shapes
  let patterned := a.patterned || b.patterned
  let dropAsked := max a.dropAsked b.dropAsked
  let at_ := a.at_
  let aImplsByBase := a.implsByBase
  let aImplsByHead := a.implsByHead
  let aAssocUses := a.assocUses
  let a := { a with implsByBase := {}, implsByHead := {}, assocUses := #[] }
  -- (An implementation's place: what `d` declared comes after what `a` did.)
  let implsByBase := b.implsByBase.fold (init := aImplsByBase) fun m key is =>
    let mine := (is.filter (· ≥ d.implsStart)).map (· + shift)
    if mine.isEmpty then m else m.insert key ((m.getD key #[]) ++ mine)
  let implsByHead := b.implsByHead.fold (init := aImplsByHead) fun m key is =>
    let mine := (is.filter (· ≥ d.implsStart)).map (· + shift)
    if mine.isEmpty then m else m.insert key ((m.getD key #[]) ++ mine)
  let assocUses := Out.put aAssocUses d.assocUses
  -- (The parts put on `a`, then the rest as `d` left it.)
  let s := putPart9 (putPart8 (putPart7 (putPart6 (putPart5 (putPart4 (putPart3 (putPart2 (putPart1 (putPart0 a
    d.part0) d.part1) d.part2) d.part3) d.part4) d.part5) d.part6) d.part7) d.part8) d.part9
  let (s, dictTypes) := if d.dictTypes.isEmpty then (s, s.dictTypes) else
    let made := s.dictTable.extract (s.dictTable.size - d.part9.dictTable.size) s.dictTable.size
    let m0 := s.dictTypes
    let s := { s with dictTypes := {} }
    let m := d.dictTypes.foldl (init := m0) fun m (place, ts) =>
      match dictAt made place with
      | some e => m.insert (addrOf e) ts
      | none => m
    (s, m)
  { restorePart9 (restorePart8 (restorePart7 (restorePart6 (restorePart5 (restorePart4 (restorePart3 (restorePart2 (restorePart1 (restorePart0 b s) s) s) s) s) s) s) s) s) s with
    assocUses,
    brands, anyMust, modules, shapes, patterned, dropAsked, implsByBase, implsByHead, at_,
    -- (Found again from the block captures put together.)
    blockRoots := {}, blockRootsAt := 0,
    -- (The types of the dictionaries it made, by where they are now.)
    dictTypes }

end Glorious.Check
