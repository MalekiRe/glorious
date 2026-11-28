module

public import Glorious.Check.Merge.Delta

public section

namespace Glorious.Check

open Syntax

delta_part StDelta4 diffPart4 applyPart4 fitsPart4 clearPart4 restorePart4 [
  fieldReads : ArrD (Nat × Nat),
  fieldSites : ArrD (Nat × Bool × Ty × List Nat × List (Option String) × String × Option Syntax.Here),
  fieldTable : ArrD (Nat × Bool × List Nat × List (Elab.FieldStep × Nat)),
  calls : ArrD (Nat × Ty × Bool),
  instRows : ListD Nat,
  unrunGiven : ArrD (Nat × Nat × Ty × List (String × Nat) × Syntax.Said × Nat),
  sharedEdges : Array Nat,
  assumedLinks : ArrD (Nat × Nat × Ty × Syntax.Said),
  abandoned : ArrD (Nat × Ty × Syntax.Said),
  sure : Array Nat,
  lowerChecks : ArrD (Option Syntax.Here × String × Ty × Ty × List String × Flat.Body × List Flat.StmtId),
  refusals : ArrD (Option Nat × Syntax.Said)]

end Glorious.Check
