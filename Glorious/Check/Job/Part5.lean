module

public import Glorious.Check.Job.Out

public section

namespace Glorious.Check

open Syntax

job_part JobOut5 outPart5 putPart5 clearPart5 restorePart5 [
  runFns : MapO String Flat.Body,
  declFns : MapO String Flat.Body,
  decidedFns : MapO String Flat.Body,
  bodyTys : MapO FnName (Array (Nat × Ty)),
  bodyInsts : MapO FnName (Array (Nat × List (Syntax.InstKey × Option Ty))),
  runCtors : Array String,
  runAliases : MapO String Expr,
  runOps : MapO String Bool,
  runExact : Array String,
  runNow : Array Nat,
  rowIncl : Array (Row × Row × Syntax.Said),
  types : MapO TyHead TypeDecl,
  ctors : MapO TyHead CtorSig,
  ops : ListO (String × OpSig),
  effects : ListO (String × EffectDecl),
  aliases : MapO TyHead Expr]

end Glorious.Check
