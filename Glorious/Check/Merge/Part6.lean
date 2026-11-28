module

public import Glorious.Check.Merge.Delta

public section

namespace Glorious.Check

open Syntax

delta_part StDelta6 diffPart6 applyPart6 fitsPart6 clearPart6 restorePart6 [
  fns : MapD FnName Scheme,
  bodySchemes : MapD FnName Scheme,
  fnCalls : MapD FnName Scheme,
  pending : ArrD Pending,
  projections : ArrD (Ty × Nat × Ty × Option Syntax.Here × Nat),
  namedReads : ArrD (Ty × String × Ty × Nat × Option Syntax.Here),
  blockCaps : ArrD (Nat × Nat),
  given : ArrD Nat,
  unrun : ArrD (Nat × Nat),
  coercing : ListD String,
  coercions : ArrD (Elab.Site × String),
  loans : StoreD Loan,
  cells : ArrD (Nat × String × Ty),
  bindSites : ListD (Nat × Nat × Nat)]

end Glorious.Check
