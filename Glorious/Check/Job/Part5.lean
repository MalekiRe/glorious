module

public import Glorious.Check.Job.Out

public section

namespace Glorious.Check

open Syntax

job_part JobOut5 outPart5 putPart5 clearPart5 restorePart5 [
  runFns : MapO Nat Flat.Body,
  declFns : MapO Nat Flat.Body,
  decidedFns : MapO Nat Flat.Body,
  bodyTys : MapO FnName (Array (Nat × Ty)),
  bodyInsts : MapO FnName (Array (Nat × List (Syntax.InstKey × Option Ty))),
  runCtors : Array Nat,
  runAliases : MapO Nat (Flat.Body × Flat.ExprId),
  runOps : MapO Nat Bool,
  runExact : Array Nat,
  runNow : Array Nat,
  rowIncl : Array (Row × Row × Syntax.Said),
  types : MapO TyHead TypeDecl,
  ctors : MapO TyHead CtorSig,
  ops : MapO Nat OpSig,
  effects : MapO TyHead EffectDecl,
  aliases : MapO TyHead (Flat.Body × Flat.ExprId)]

end Glorious.Check
