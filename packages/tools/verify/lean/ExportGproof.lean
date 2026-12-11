-- Real Lean 4 -> `.gproof` v2 Pure-CIC Certificate Exporter
--
-- Runs directly under live `lean --run ExportGproof.lean ...` with ZERO external
-- `lean4export` binary and ZERO network access.
--
-- Inspects Lean 4's live kernel `Environment` after checking a `.lean` proof file,
-- collects the exact transitive dependency closure of the target theorem(s) and
-- bound definition(s), enforces the strict Pure-CIC axiom gate (hard-rejecting
-- `sorryAx`, `Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, and
-- untrusted axioms), and serializes a self-contained `.gproof` v2 certificate
-- verifiable by `glorious-verify`'s pure-Glorious CIC kernel with ZERO Lean!

import Lean

open Lean

namespace ExportGproof

structure ExportJob where
  theoremName : Name
  fnName : String
  defName : Name
  outFile : String

structure Config where
  proofFile : String := ""
  theorems : Array Name := #[]
  bindings : Array (String × Name) := #[]
  outFile : String := ""
  jobs : Array ExportJob := #[]
  searchDirs : Array System.FilePath := #[]
  allowStandardAxioms : Bool := false

def parseArgs (args : List String) : Except String Config :=
  let rec loop (cfg : Config) : List String → Except String Config
    | [] => .ok cfg
    | "--file" :: f :: rest => loop { cfg with proofFile := f } rest
    | "--theorem" :: t :: rest => loop { cfg with theorems := cfg.theorems.push t.toName } rest
    | "--bind" :: fnNm :: defNm :: rest =>
      loop { cfg with bindings := cfg.bindings.push (fnNm, defNm.toName) } rest
    | "--out" :: o :: rest => loop { cfg with outFile := o } rest
    | "--export" :: t :: fnNm :: defNm :: o :: rest =>
      loop { cfg with jobs := cfg.jobs.push {
        theoremName := t.toName, fnName := fnNm, defName := defNm.toName, outFile := o
      } } rest
    | "--search-dir" :: d :: rest =>
      loop { cfg with searchDirs := cfg.searchDirs.push ⟨d⟩ } rest
    | "--allow-standard-axioms" :: rest =>
      loop { cfg with allowStandardAxioms := true } rest
    | flag :: _ => .error s!"unknown or incomplete argument: {flag}"
  loop {} args

def isForbiddenAxiom (nm : Name) : Bool :=
  let s := nm.toString
  s == "sorryAx" || s == "Lean.trustCompiler" || s == "Lean.ofReduceBool" ||
  s == "Lean.ofReduceNat" || s.endsWith ".sorryAx" ||
  (s.splitOn "trustCompiler").length > 1 ||
  (s.splitOn "ofReduceBool").length > 1 ||
  (s.splitOn "ofReduceNat").length > 1

def isStandardLeanAxiom (nm : Name) : Bool :=
  let s := nm.toString
  s == "propext" || s == "Classical.choice" || s == "Quot.sound"

def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | .app f a => .app (stripMData f) (stripMData a)
  | .lam n t b bi => .lam n (stripMData t) (stripMData b) bi
  | .forallE n t b bi => .forallE n (stripMData t) (stripMData b) bi
  | .letE n t v b nd => .letE n (stripMData t) (stripMData v) (stripMData b) nd
  | .proj s i e => .proj s i (stripMData e)
  | e => e

def binderTok : BinderInfo → String
  | .default => "#BD"
  | .implicit => "#BI"
  | .strictImplicit => "#BS"
  | .instImplicit => "#BC"

def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat)
  else Char.ofNat (87 + n.toNat)

def encodeHexBytes (s : String) : String :=
  let bs := s.toUTF8
  let parts := bs.foldl (init := #[]) fun acc b =>
    let hi := hexDigit (b / 16)
    let lo := hexDigit (b % 16)
    acc.push (String.ofList [hi, lo])
  String.intercalate " " parts.toList

/-- Injective ASCII encoding for `#NS` name components (preserves printable ASCII,
    escapes whitespace or non-ASCII UTF-8 bytes as `_xHH` so `.gproof` is 100% pure ASCII). -/
def sanitizeNamePart (s : String) : String :=
  let bs := s.toUTF8
  let isPlainAscii : Bool := bs.foldl (init := true) fun ok b => ok && b >= 33 && b <= 126
  if isPlainAscii then s
  else
    let chars : Array Char := bs.foldl (init := (#[] : Array Char)) fun (acc : Array Char) b =>
      if b >= 33 && b <= 126 && b != 95 then
        acc.push (Char.ofNat b.toNat)
      else
        let hi := hexDigit (b / 16)
        let lo := hexDigit (b % 16)
        (((acc.push '_').push 'x').push hi).push lo
    String.ofList chars.toList

structure ExportState where
  env : Environment
  allowStandardAxioms : Bool
  nameIds : Std.HashMap Name Nat := ({} : Std.HashMap Name Nat).insert .anonymous 0
  nextNameId : Nat := 1
  levelIds : Std.HashMap Level Nat := ({} : Std.HashMap Level Nat).insert .zero 0
  nextLevelId : Nat := 1
  exprIds : Std.HashMap Expr Nat := {}
  nextExprId : Nat := 1
  emittedDecls : Std.HashSet Name := {}
  visitingDecls : Std.HashSet Name := {}
  quotEmitted : Bool := false
  declCount : Nat := 0
  lines : Array String := #[]

abbrev ExportM := StateT ExportState (ExceptT String IO)

def emitLine (s : String) : ExportM Unit :=
  modify fun st => { st with lines := st.lines.push s }

partial def exportName (nm : Name) : ExportM Nat := do
  let st ← get
  if let some id := st.nameIds.get? nm then
    return id
  match nm with
  | .anonymous => return 0
  | .str p s =>
    let pid ← exportName p
    let id := (← get).nextNameId
    modify fun st => { st with
      nameIds := st.nameIds.insert nm id
      nextNameId := id + 1
    }
    emitLine s!"#NS {id} {pid} {sanitizeNamePart s}"
    return id
  | .num p k =>
    let pid ← exportName p
    let id := (← get).nextNameId
    modify fun st => { st with
      nameIds := st.nameIds.insert nm id
      nextNameId := id + 1
    }
    emitLine s!"#NI {id} {pid} {k}"
    return id

partial def exportLevel (l : Level) : ExportM Nat := do
  let st ← get
  if let some id := st.levelIds.get? l then
    return id
  match l with
  | .zero => return 0
  | .succ a =>
    let aid ← exportLevel a
    let id := (← get).nextLevelId
    modify fun st => { st with
      levelIds := st.levelIds.insert l id
      nextLevelId := id + 1
    }
    emitLine s!"#US {id} {aid}"
    return id
  | .max a b =>
    let aid ← exportLevel a
    let bid ← exportLevel b
    let id := (← get).nextLevelId
    modify fun st => { st with
      levelIds := st.levelIds.insert l id
      nextLevelId := id + 1
    }
    emitLine s!"#UM {id} {aid} {bid}"
    return id
  | .imax a b =>
    let aid ← exportLevel a
    let bid ← exportLevel b
    let id := (← get).nextLevelId
    modify fun st => { st with
      levelIds := st.levelIds.insert l id
      nextLevelId := id + 1
    }
    emitLine s!"#UIM {id} {aid} {bid}"
    return id
  | .param nm =>
    let nid ← exportName nm
    let id := (← get).nextLevelId
    modify fun st => { st with
      levelIds := st.levelIds.insert l id
      nextLevelId := id + 1
    }
    emitLine s!"#UP {id} {nid}"
    return id
  | .mvar _ =>
    throw s!"unexpected universe metavariable in exported certificate: {l}"

partial def exportExpr (e0 : Expr) : ExportM Nat := do
  let e := match e0 with | .mdata _ inner => inner | _ => e0
  let st ← get
  if let some id := st.exprIds.get? e then
    return id
  match e with
  | .mdata _ inner => exportExpr inner
  | .bvar idx =>
    let id := (← get).nextExprId
    modify fun st => { st with exprIds := st.exprIds.insert e id, nextExprId := id + 1 }
    emitLine s!"#EV {id} {idx}"
    return id
  | .sort lvl =>
    let lid ← exportLevel lvl
    let id := (← get).nextExprId
    modify fun st => { st with exprIds := st.exprIds.insert e id, nextExprId := id + 1 }
    emitLine s!"#ES {id} {lid}"
    return id
  | .const nm lvls =>
    let nid ← exportName nm
    let lids ← lvls.mapM exportLevel
    let id := (← get).nextExprId
    modify fun st => { st with exprIds := st.exprIds.insert e id, nextExprId := id + 1 }
    let lvlStr := if lids.isEmpty then "" else " " ++ String.intercalate " " (lids.map toString)
    emitLine s!"#EC {id} {nid}{lvlStr}"
    return id
  | .app f a =>
    let fid ← exportExpr f
    let aid ← exportExpr a
    let id := (← get).nextExprId
    modify fun st => { st with exprIds := st.exprIds.insert e id, nextExprId := id + 1 }
    emitLine s!"#EA {id} {fid} {aid}"
    return id
  | .lam nm ty body bi =>
    let nid ← exportName nm
    let tid ← exportExpr ty
    let bid ← exportExpr body
    let id := (← get).nextExprId
    modify fun st => { st with exprIds := st.exprIds.insert e id, nextExprId := id + 1 }
    emitLine s!"#EL {id} {binderTok bi} {nid} {tid} {bid}"
    return id
  | .forallE nm ty body bi =>
    let nid ← exportName nm
    let tid ← exportExpr ty
    let bid ← exportExpr body
    let id := (← get).nextExprId
    modify fun st => { st with exprIds := st.exprIds.insert e id, nextExprId := id + 1 }
    emitLine s!"#EP {id} {binderTok bi} {nid} {tid} {bid}"
    return id
  | .letE nm ty val body _ =>
    let nid ← exportName nm
    let tid ← exportExpr ty
    let vid ← exportExpr val
    let bid ← exportExpr body
    let id := (← get).nextExprId
    modify fun st => { st with exprIds := st.exprIds.insert e id, nextExprId := id + 1 }
    emitLine s!"#EZ {id} {nid} {tid} {vid} {bid}"
    return id
  | .lit (.natVal n) =>
    let id := (← get).nextExprId
    modify fun st => { st with exprIds := st.exprIds.insert e id, nextExprId := id + 1 }
    emitLine s!"#ELN {id} {n}"
    return id
  | .lit (.strVal s) =>
    let id := (← get).nextExprId
    modify fun st => { st with exprIds := st.exprIds.insert e id, nextExprId := id + 1 }
    let hex := encodeHexBytes s
    if hex.isEmpty then
      emitLine s!"#ELS {id}"
    else
      emitLine s!"#ELS {id} {hex}"
    return id
  | .proj snm idx se =>
    let sid ← exportName snm
    let eid ← exportExpr se
    let id := (← get).nextExprId
    modify fun st => { st with exprIds := st.exprIds.insert e id, nextExprId := id + 1 }
    emitLine s!"#EJ {id} {sid} {idx} {eid}"
    return id
  | .fvar _ =>
    throw s!"unexpected free variable in closed constant expression: {e}"
  | .mvar _ =>
    throw s!"unexpected metavariable in closed constant expression: {e}"

def collectExprConsts (e : Expr) : Array Name :=
  let raw := e.getUsedConstants
  -- Also collect struct names from Expr.proj and implicit Nat/String from literals
  let rec walk (acc : Array Name) : Expr → Array Name
    | .mdata _ inner => walk acc inner
    | .app f a => walk (walk acc f) a
    | .lam _ t b _ => walk (walk acc t) b
    | .forallE _ t b _ => walk (walk acc t) b
    | .letE _ t v b _ => walk (walk (walk acc t) v) b
    | .proj snm _ se => walk (acc.push snm) se
    | .lit (.natVal _) => acc.push ``Nat
    | .lit (.strVal _) => acc.push ``String
    | _ => acc
  walk raw e

def exportNameList (nms : List Name) : ExportM String := do
  let ids ← nms.mapM exportName
  return if ids.isEmpty then "" else " " ++ String.intercalate " " (ids.map toString)

partial def exportDecl (nm : Name) : ExportM Unit := do
  let st ← get
  if st.emittedDecls.contains nm then return
  if st.visitingDecls.contains nm then return
  let some info := st.env.find? nm
    | throw s!"constant `{nm}` not found in Lean environment"
  match info with
  | .quotInfo _ =>
    if (← get).quotEmitted then return
    -- `#QUOT` requires `Eq` to be declared first
    exportDecl ``Eq
    emitLine "#QUOT"
    modify fun s => { s with
      quotEmitted := true
      emittedDecls := s.emittedDecls
        |>.insert ``Quot |>.insert ``Quot.mk |>.insert ``Quot.lift |>.insert ``Quot.ind
      declCount := s.declCount + 4
    }
  | .ctorInfo cv =>
    exportDecl cv.induct
  | .recInfo rv =>
    match rv.all with
    | indNm :: _ => exportDecl indNm
    | [] => throw s!"recursor `{nm}` has empty inductive list"
  | .inductInfo iv =>
    if iv.all.length != 1 then
      throw s!"mutual inductive `{nm}` ({iv.all}) not yet supported by flat .gproof exporter"
    let indNm := iv.name
    let recNm := mkRecName indNm
    let family : Std.HashSet Name :=
      iv.ctors.foldl (fun acc c => acc.insert c) (({} : Std.HashSet Name).insert indNm |>.insert recNm)
    modify fun s => { s with
      visitingDecls := family.fold (fun acc x => acc.insert x) s.visitingDecls
    }
    -- Export all external dependencies of the inductive type, ctor types, and recursor
    for d in collectExprConsts iv.type do
      if !family.contains d then exportDecl d
    for cnm in iv.ctors do
      if let some (.ctorInfo cv) := (← get).env.find? cnm then
        for d in collectExprConsts cv.type do
          if !family.contains d then exportDecl d
    let recOpt := (← get).env.find? recNm
    if let some (.recInfo rv) := recOpt then
      for d in collectExprConsts rv.type do
        if !family.contains d then exportDecl d
      for rule in rv.rules do
        for d in collectExprConsts rule.rhs do
          if !family.contains d then exportDecl d
    -- Emit #IND
    let indNid ← exportName indNm
    let indTid ← exportExpr iv.type
    let indLp ← exportNameList iv.levelParams
    emitLine s!"#IND {indNid} {indTid} {iv.numParams} {iv.numIndices}{indLp}"
    modify fun s => { s with
      emittedDecls := s.emittedDecls.insert indNm
      declCount := s.declCount + 1
    }
    -- Emit #CTORs in order
    for cnm in iv.ctors do
      let some (.ctorInfo cv) := (← get).env.find? cnm
        | throw s!"missing constructor `{cnm}` for inductive `{indNm}`"
      let cnid ← exportName cv.name
      let ctid ← exportExpr cv.type
      let clp ← exportNameList cv.levelParams
      emitLine s!"#CTOR {cnid} {ctid} {indNid} {cv.cidx} {cv.numParams} {cv.numFields}{clp}"
      modify fun s => { s with
        emittedDecls := s.emittedDecls.insert cv.name
        declCount := s.declCount + 1
      }
    -- Emit #REC (if present)
    if let some (.recInfo rv) := recOpt then
      let rnid ← exportName rv.name
      let rtid ← exportExpr rv.type
      let isK := if rv.k then 1 else 0
      let mut ruleParts : Array String := #[]
      for rule in rv.rules do
        let rcnid ← exportName rule.ctor
        let rrhs ← exportExpr rule.rhs
        ruleParts := ruleParts.push s!"{rcnid} {rule.nfields} {rrhs}"
      let rulesStr := if ruleParts.isEmpty then "" else " " ++ String.intercalate " " ruleParts.toList
      let rlp ← exportNameList rv.levelParams
      emitLine s!"#REC {rnid} {rtid} {indNid} {rv.numParams} {rv.numIndices} {rv.numMotives} {rv.numMinors} {isK} {rv.rules.length}{rulesStr}{rlp}"
      modify fun s => { s with
        emittedDecls := s.emittedDecls.insert rv.name
        declCount := s.declCount + 1
      }
  | .axiomInfo av =>
    if isForbiddenAxiom av.name then
      throw s!"REJECTED forbidden unsound axiom `{av.name}` in dependency closure"
    let st ← get
    if !st.allowStandardAxioms then
      throw s!"REJECTED axiom `{av.name}` under strict pure-CIC policy (zero axioms permitted)"
    if !isStandardLeanAxiom av.name then
      throw s!"REJECTED unlisted untrusted axiom `{av.name}`"
    modify fun s => { s with visitingDecls := s.visitingDecls.insert av.name }
    for d in collectExprConsts av.type do
      exportDecl d
    let nid ← exportName av.name
    let tid ← exportExpr av.type
    let lp ← exportNameList av.levelParams
    emitLine s!"#AX {nid} {tid}{lp}"
    modify fun s => { s with
      emittedDecls := s.emittedDecls.insert av.name
      declCount := s.declCount + 1
    }
  | .defnInfo dv =>
    modify fun s => { s with visitingDecls := s.visitingDecls.insert dv.name }
    for d in collectExprConsts dv.type do
      exportDecl d
    for d in collectExprConsts dv.value do
      exportDecl d
    let nid ← exportName dv.name
    let tid ← exportExpr dv.type
    let vid ← exportExpr dv.value
    let lp ← exportNameList dv.levelParams
    emitLine s!"#DEF {nid} {tid} {vid}{lp}"
    modify fun s => { s with
      emittedDecls := s.emittedDecls.insert dv.name
      declCount := s.declCount + 1
    }
  | .thmInfo tv =>
    modify fun s => { s with visitingDecls := s.visitingDecls.insert tv.name }
    for d in collectExprConsts tv.type do
      exportDecl d
    for d in collectExprConsts tv.value do
      exportDecl d
    let nid ← exportName tv.name
    let tid ← exportExpr tv.type
    let vid ← exportExpr tv.value
    let lp ← exportNameList tv.levelParams
    emitLine s!"#THM {nid} {tid} {vid}{lp}"
    modify fun s => { s with
      emittedDecls := s.emittedDecls.insert tv.name
      declCount := s.declCount + 1
    }
  | .opaqueInfo ov =>
    throw s!"REJECTED opaque constant `{ov.name}` in pure-CIC dependency closure"

def runExport (cfg : Config) (env : Environment) : IO (Except String (String × Nat)) := do
  let initSt : ExportState := {
    env := env
    allowStandardAxioms := cfg.allowStandardAxioms
    lines := #[
      s!"-- Lean 4 CIC Proof Certificate exported from {cfg.proofFile}",
      "-- Generated by glorious-verify ExportGproof.lean (pure CIC, zero sorry)",
      "0.1.3"
    ]
  }
  let action : ExportM Unit := do
    -- Ensure all bound definitions are exported first
    for (_, defNm) in cfg.bindings do
      exportDecl defNm
    -- Export all requested theorems (and their transitive pure-CIC closures)
    for thmNm in cfg.theorems do
      let some info := (← get).env.find? thmNm
        | throw s!"target theorem `{thmNm}` not found in `{cfg.proofFile}`"
      match info with
      | .thmInfo _ => exportDecl thmNm
      | _ => throw s!"target `{thmNm}` is not a theorem in `{cfg.proofFile}`"
    -- Emit #BIND entries linking live Glorious function names to exported Lean defs
    for (fnNm, defNm) in cfg.bindings do
      let fnId ← exportName (Name.mkSimple fnNm)
      let defId ← exportName defNm
      emitLine s!"#BIND {fnId} {defId}"
  let res ← (action.run initSt).run
  match res with
  | .error e => return .error e
  | .ok (_, finalSt) =>
    let text := String.intercalate "\n" finalSt.lines.toList ++ "\n"
    return .ok (text, finalSt.declCount)

end ExportGproof

unsafe def main (args : List String) : IO Unit := do
  let cfg ← match ExportGproof.parseArgs args with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"ExportGproof error: {e}"
      IO.Process.exit 2
  let hasSingle := !cfg.outFile.isEmpty && !cfg.theorems.isEmpty
  let hasBatch := !cfg.jobs.isEmpty
  if cfg.proofFile.isEmpty || (!hasSingle && !hasBatch) then
    IO.eprintln "usage: lean --run ExportGproof.lean --file <Proof.lean> (--theorem <thm> [--bind <fn> <def>] --out <out.gproof> | --export <thm> <fn> <def> <out.gproof> ...) [--search-dir <dir>] [--allow-standard-axioms]"
    IO.Process.exit 2
  enableInitializersExecution
  initSearchPath (← findSysroot) cfg.searchDirs.toList
  let input ← IO.FS.readFile cfg.proofFile
  let opts := Options.empty
  match ← Elab.runFrontend input opts cfg.proofFile `ExportGproofTarget with
  | none =>
    IO.eprintln s!"ExportGproof: Lean 4 failed to elaborate `{cfg.proofFile}`"
    IO.Process.exit 1
  | some env =>
    if hasSingle then
      match ← ExportGproof.runExport cfg env with
      | .error e =>
        IO.eprintln s!"ExportGproof: {e}"
        IO.Process.exit 1
      | .ok (text, nDecls) =>
        IO.FS.writeFile cfg.outFile text
        IO.println s!"EXPORTED: {nDecls} pure-CIC decl(s) -> {cfg.outFile}"
    for job in cfg.jobs do
      let jobCfg : ExportGproof.Config := {
        proofFile := cfg.proofFile
        theorems := #[job.theoremName]
        bindings := #[(job.fnName, job.defName)]
        outFile := job.outFile
        allowStandardAxioms := cfg.allowStandardAxioms
      }
      match ← ExportGproof.runExport jobCfg env with
      | .error e =>
        IO.eprintln s!"ExportGproof ({job.theoremName}): {e}"
        IO.Process.exit 1
      | .ok (text, nDecls) =>
        IO.FS.writeFile job.outFile text
        IO.println s!"EXPORTED: {nDecls} pure-CIC decl(s) -> {job.outFile} ({job.theoremName})"
