module

public import Glorious.Check.Job.Out

public section

namespace Glorious.Check

open Syntax

job_part JobOut8 outPart8 putPart8 clearPart8 restorePart8 [
  bounds : Array Bound,
  groupUses : Array GroupUse,
  rigidKeys : StoreO Rigid,
  rigidAt : MapO Rigid Nat,
  conditionsAt : MapLO (Syntax.TraitKey × Syntax.TypeExpr) Nat,
  dropCands : Array (Elab.DropSite × Ty × Option Syntax.Here),
  unsafeFns : ListO String,
  dropSites : Array (Elab.DropSite × Nat),
  lateKeeps : Array (Elab.DropSite × Ty × List (Ty × Nat) × Option Syntax.Here),
  quiets : Array (Ty × Syntax.Said),
  paramTraits : ListO (String × String × List TypeExpr),
  gatOccs : Array (String × List Ty × Nat)]

end Glorious.Check
