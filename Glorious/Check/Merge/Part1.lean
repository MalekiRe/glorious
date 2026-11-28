module

public import Glorious.Check.Merge.Delta

public section

namespace Glorious.Check

open Syntax

delta_part StDelta1 diffPart1 applyPart1 fitsPart1 clearPart1 restorePart1 [
  lateDrops : ArrD (Ty × Syntax.Said),
  lateReceivers : ArrD (FnName × Nat × Ty × Ty),
  stays : ArrD (Ty × Syntax.Said),
  lateStays : ArrD (Ty × Syntax.Said),
  statics : ArrD (Ty × Syntax.Said),
  pendingCopies : ArrD (String × FnDecl),
  useDecls : MapD TyHead (Bool × Bool),
  movedCells : ListD Nat,
  placedVals : ListD Nat,
  placedLets : ArrD (String × Nat × Nat × String),
  placedLetIds : ListD Nat,
  placedNames : ArrD (String × String × Nat),
  flagged : ListD (FnName × Option Syntax.Here),
  givenSites : ListD (Option Syntax.Here × Elab.DropSite × Ty × Option Syntax.Here),
  givenEdges : Array Nat,
  givers : ListD (Nat × Nat),
  givenReads : ArrD (Ty × Syntax.Said)]

end Glorious.Check
