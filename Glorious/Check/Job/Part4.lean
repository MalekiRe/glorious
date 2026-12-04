module

public import Glorious.Check.Job.Out

public section

namespace Glorious.Check

open Syntax

job_part JobOut4 outPart4 putPart4 clearPart4 restorePart4 [
  fieldReads : Array (Nat × Nat),
  fieldSites : Array (Nat × Bool × Ty × List Nat × List (Option String) × String × Option Syntax.Here),
  fieldTable : Array (Nat × Bool × List Nat × List (Elab.FieldStep × Nat)),
  calls : Array (Nat × Ty × Bool),
  instRows : ListO Nat,
  unrunGiven : Array (Nat × Nat × Ty × List (Ident × Nat) × Syntax.Said × Nat),
  sharedEdges : Array Nat,
  assumedLinks : Array (Nat × Nat × Ty × Syntax.Said),
  abandoned : Array (Nat × Ty × Syntax.Said),
  sure : Array Nat,
  lowerChecks : Array (Option Syntax.Here × Ident × Ty × Ty × List Ident × Flat.Body × List Flat.StmtId × Option (Nat × Nat)),
  refusals : Array (Option Nat × Syntax.Said)]

end Glorious.Check
