module

public import Glorious.Check.Job.Out

public section

namespace Glorious.Check

open Syntax

job_part JobOut3 outPart3 putPart3 clearPart3 restorePart3 [
  envLent : Array (String × List (Ident × Nat) × List (Ident × Nat) × List Ident × Flat.Body × List Flat.StmtId),
  fnGroups : ListO (FnName × List (List Nat)),
  fnRunsIn : ListO (FnName × List (Nat × Bool)),
  fnFollowed : ListO (FnName × List (Nat × Option String)),
  bindLoans : MapO Nat Nat,
  envBlocks : Array Nat,
  inPlace : Array Nat,
  envMust : ListO FnName,
  envHeld : Array (Option Syntax.Here × String × List Nat),
  derefReads : Array Nat,
  rowChecks : ListO (FnName × List (String × Ty)),
  typeBounds : MapLO TyHead (TyHead × Nat),
  typeParams : ListO (FnName × List (Option Nat)),
  typeParamNames : ListO (FnName × List String)]

end Glorious.Check
