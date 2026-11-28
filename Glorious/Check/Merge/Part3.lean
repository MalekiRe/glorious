module

public import Glorious.Check.Merge.Delta

public section

namespace Glorious.Check

open Syntax

delta_part StDelta3 diffPart3 applyPart3 fitsPart3 clearPart3 restorePart3 [
  envLent : ArrD (String × List (String × Nat) × List (String × Nat) × List String × Flat.Body × List Flat.StmtId),
  fnGroups : ListD (FnName × List (List Nat)),
  fnRunsIn : ListD (FnName × List (Nat × Bool)),
  bindLoans : MapD Nat Nat,
  envBlocks : Array Nat,
  inPlace : Array Nat,
  envMust : ListD String,
  envHeld : ArrD (Option Syntax.Here × String × List Nat),
  derefReads : ArrD Nat,
  rowChecks : ListD (String × List (String × Ty)),
  typeBounds : ListD (String × List (String × Nat)),
  typeParams : ListD (FnName × List (Option Nat)),
  typeParamNames : ListD (FnName × List String)]

end Glorious.Check
