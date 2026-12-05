module

public import Glorious.Check.Job.Out

public section

namespace Glorious.Check

open Syntax

job_part JobOut1 outPart1 putPart1 clearPart1 restorePart1 [
  lateDrops : Array (Ty × Syntax.Said),
  lateReceivers : Array (FnName × Nat × Ty × Ty),
  stays : Array (Ty × Syntax.Said),
  lateStays : Array (Ty × Syntax.Said),
  statics : Array (Ty × Syntax.Said),
  pendingCopies : Array (FnName × FnDecl),
  useDecls : MapO TyHead (Bool × Bool),
  movedCells : ListO Nat,
  placedVals : ListO Nat,
  placedLets : Array (FnName × Nat × Nat × Ident),
  placedLetIds : ListO Nat,
  placedNames : Array (FnName × Ident × Nat),
  flagged : ListO (FnName × Option Syntax.Here × Ident),
  givenSites : ListO ((FnName × Option Syntax.Here × Ident) × Elab.DropSite × Ty × Option Syntax.Here),
  givenEdges : Array Nat,
  givers : ListO (Nat × Nat),
  givenReads : Array (Ty × Syntax.Said)]

end Glorious.Check
