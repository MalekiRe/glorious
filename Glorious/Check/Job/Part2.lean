module

public import Glorious.Check.Job.Out

public section

namespace Glorious.Check

open Syntax

job_part JobOut2 outPart2 putPart2 clearPart2 restorePart2 [
  aparts : Array (Ty × Option Syntax.Here × Option Nat),
  fieldNames : MapLO TyHead String,
  scalarLits : ListO (FnName × Nat × Elab.LitAs),
  adjust : ListO Elab.Adjust,
  traitShape : MapO TyHead (Nat × List String),
  selfDefaults : MapLO TyHead Nat,
  writtenArgs : ListO (String × String × String × List Ty),
  writtenSubjects : ListO (String × String × Ty),
  supers : ListO (String × List String),
  ranked : ListO (Nat × List (Nat × String)),
  packs : Array (Nat × List Ident),
  envGroups : Array (String × List (Ident × Nat) × Bool × List Ident × Flat.Body × List Flat.StmtId),
  envAfter : Array (String × List (Ident × Nat) × List (Ident × Nat) × List Ident × Flat.Body × List Flat.StmtId)]

end Glorious.Check
