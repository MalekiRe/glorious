module

public import Glorious.Check.Job.Out

public section

namespace Glorious.Check

open Syntax

job_part JobOut2 outPart2 putPart2 clearPart2 restorePart2 [
  aparts : Array (Ty × Option Syntax.Here × Option Nat),
  fieldNames : MapLO TyHead String,
  scalarLits : ListO (String × Nat × Elab.LitAs),
  adjust : ListO Elab.Adjust,
  traitShape : MapO TyHead (Nat × List String),
  selfDefaults : MapLO TyHead Nat,
  writtenArgs : ListO (String × String × String × List Ty),
  writtenSubjects : ListO (String × String × Ty),
  supers : ListO (String × List String),
  ranked : ListO (Nat × List (Nat × String)),
  packs : Array (Nat × List String),
  envGroups : Array (String × List (String × Nat) × Bool × List String × Flat.Body × List Flat.StmtId),
  envAfter : Array (String × List (String × Nat) × List (String × Nat) × List String × Flat.Body × List Flat.StmtId)]

end Glorious.Check
