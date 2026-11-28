module

public import Glorious.Check.Merge.Delta

public section

namespace Glorious.Check

open Syntax

delta_part StDelta1 diffPart1 applyPart1 fitsPart1 clearPart1 restorePart1 [
  lateDrops : ArrD (Ty × Elab.Said),
  lateReceivers : ArrD (String × Nat × Ty × Ty),
  stays : ArrD (Ty × Elab.Said),
  lateStays : ArrD (Ty × Elab.Said),
  statics : ArrD (Ty × Elab.Said),
  pendingCopies : ArrD (String × FnDecl),
  useDecls : MapD String (Bool × Bool),
  movedCells : ListD Nat,
  placedVals : ListD Nat,
  placedLets : ArrD (String × Nat × Nat × String),
  placedLetIds : ListD Nat,
  placedNames : ArrD (String × String × Nat),
  flagged : ListD (String × Option Syntax.Here),
  givenSites : ListD (Option Syntax.Here × Elab.DropSite × Ty × Option Syntax.Here),
  givenEdges : Array Nat,
  givers : ListD (Nat × Nat),
  givenReads : ArrD (Ty × Elab.Said)]

end Glorious.Check
