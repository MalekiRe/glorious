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

/-- What a job added to the state it began with (`jobOut`): each part, and
the rest as the job left it. -/
structure JobOut where
  /-- The rest, as the job left it: what says where the check is. -/
  rest : St
  /-- Where the implementations the job declared start. -/
  implsStart : Nat
  assocUses : Array (String × Ty × String × Ty × FnName × Option Syntax.Here)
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
    part8 := outPart8 p b, part9 := outPart9 p b }

/-- `d` put on `a`: the state after the job that made `d`, after what made
`a`. -/
def putOut (a : St) (d : JobOut) : St :=
  let b := d.rest
  -- (An implementation's place: what `d` declared comes after what `a` did.)
  let shift := a.impls.size - d.implsStart
  let implsByBase := b.implsByBase.fold (init := a.implsByBase) fun m key is =>
    let mine := (is.filter (· ≥ d.implsStart)).map (· + shift)
    if mine.isEmpty then m else m.insert key ((m.getD key #[]) ++ mine)
  let implsByHead := b.implsByHead.fold (init := a.implsByHead) fun m key is =>
    let mine := (is.filter (· ≥ d.implsStart)).map (· + shift)
    if mine.isEmpty then m else m.insert key ((m.getD key #[]) ++ mine)
  let assocUses := Out.put a.assocUses d.assocUses
  -- (The parts put on `a`, then the rest as `d` left it.)
  let s := putPart9 (putPart8 (putPart7 (putPart6 (putPart5 (putPart4 (putPart3 (putPart2 (putPart1 (putPart0 a
    d.part0) d.part1) d.part2) d.part3) d.part4) d.part5) d.part6) d.part7) d.part8) d.part9
  { restorePart9 (restorePart8 (restorePart7 (restorePart6 (restorePart5 (restorePart4 (restorePart3 (restorePart2 (restorePart1 (restorePart0 b s) s) s) s) s) s) s) s) s) s with
    assocUses,
    brands := max a.brands b.brands, anyMust := a.anyMust || b.anyMust, modules := a.modules,
    shapes := a.shapes || b.shapes, patterned := a.patterned || b.patterned, dropMode := a.dropMode,
    dropAsked := max a.dropAsked b.dropAsked, tyNext := max a.tyNext b.tyNext, implsByBase, implsByHead, at_ := a.at_,
    -- (Found again from the block captures put together.)
    blockRoots := {}, blockRootsAt := 0 }

end Glorious.Check
