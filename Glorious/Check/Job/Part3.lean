module

public import Glorious.Check.Job.Out

public section

namespace Glorious.Check

open Syntax

job_part JobOut3 outPart3 putPart3 clearPart3 restorePart3 [
  envLent : Array (String × List (String × Nat) × List (String × Nat) × List String × Flat.Body × List Flat.StmtId),
  fnGroups : ListO (FnName × List (List Nat)),
  fnRunsIn : ListO (FnName × List (Nat × Bool)),
  bindLoans : MapO Nat Nat,
  envBlocks : Array Nat,
  inPlace : Array Nat,
  envMust : ListO String,
  envHeld : Array (Option Syntax.Here × String × List Nat),
  derefReads : Array Nat,
  rowChecks : ListO (String × List (String × Ty)),
  typeBounds : ListO (String × List (String × Nat)),
  typeParams : ListO (FnName × List (Option Nat)),
  typeParamNames : ListO (FnName × List String)]

end Glorious.Check
