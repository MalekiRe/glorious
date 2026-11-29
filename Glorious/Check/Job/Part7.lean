module

public import Glorious.Check.Job.Out

public section

namespace Glorious.Check

open Syntax

job_part JobOut7 outPart7 putPart7 clearPart7 restorePart7 [
  leftBehind : Array (Ty × Syntax.Said),
  takenApart : Array (Ty × Syntax.Said),
  partReads : Array (Nat × Ident × Ty × Nat × Ident × Option Syntax.Here),
  uses : Array Use,
  heldMoves : Array Use,
  traits : MapLO TyHead String,
  methods : MapO TyHead MethodSig,
  kimpls : Array (Traits.Impl Syntax.TraitKey),
  blanketTraits : ListO (TyHead × List TyHead),
  instSites : Array (FnName × Nat × Elab.SiteKind × String × List Ty),
  siteTable : ListO (FnName × List (Nat × Elab.SiteKind × String × Nat × Nat)),
  siteTypes : ListO (FnName × List (Option Syntax.TypeExpr))]

end Glorious.Check
