module

public import Glorious.Check.Job.Out

public section

namespace Glorious.Check

open Syntax

job_part JobOut6 outPart6 putPart6 clearPart6 restorePart6 [
  fns : MapO FnName Scheme,
  bodySchemes : MapO FnName Scheme,
  fnCalls : MapO FnName Scheme,
  pending : Array Pending,
  projections : Array (Ty × Nat × Ty × Option Syntax.Here × Nat),
  namedReads : Array (Ty × String × Ty × Nat × Option Syntax.Here),
  blockCaps : Array (Nat × Nat),
  given : Array Nat,
  unrun : Array (Nat × Nat),
  coercing : ListO String,
  coercions : Array (Elab.Site × String),
  loans : StoreO Loan,
  cells : Array (Nat × String × Ty),
  bindSites : ListO (Nat × Nat × Nat)]

end Glorious.Check
