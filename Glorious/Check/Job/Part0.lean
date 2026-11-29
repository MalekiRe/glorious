module

public import Glorious.Check.Job.Out

public section

namespace Glorious.Check

open Syntax

job_part JobOut0 outPart0 putPart0 clearPart0 restorePart0 [
  tys : StoreO (Option Ty),
  rows : StoreO (Option Row),
  monoCaps : ListO Nat,
  caps : StoreO (Option Nat),
  capEdges : StoreO (Nat × Captured),
  capOut : StoreO (Array Nat),
  capEdgeNames : StoreO (Option (String × Nat)),
  dups : Array (Ty × Syntax.Said),
  lateDups : Array (Ty × Syntax.Said),
  drops : Array (Ty × Syntax.Said)]

end Glorious.Check
