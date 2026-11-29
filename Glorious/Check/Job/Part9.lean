module

public import Glorious.Check.Job.Out

public section

namespace Glorious.Check

open Syntax

job_part JobOut9 outPart9 putPart9 clearPart9 restorePart9 [
  gatHolds : Array (Nat × List Nat),
  dictTable : Array (Nat × List Elab.DictE),
  dictTypes : MapLO USize (String × Syntax.TypeExpr),
  projAt : MapO Nat (Nat × String × List Ty),
  methodCalls : Array (Nat × Nat),
  fnBounds : ListO (FnName × Nat),
  impls : Array ImplDecl,
  fnBodies : MapO FnName Flat.Body,
  followed : Array String,
  declFailed : Array (List String × Syntax.Said),
  tyNodes : StoreO TyNode,
  tyIds : MapO TyNode Nat]

end Glorious.Check
