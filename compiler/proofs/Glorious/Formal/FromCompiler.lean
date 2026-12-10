module

public import Glorious.Formal.Borrows
public import Glorious.Lower.Types
public import Glorious.Core.Show

/-!
# Compiler-to-Formal Bridge (`Glorious.Formal.FromCompiler`)

Translates the Glorious Stage 1 compiler's elaborated Core (`Compiled.checked : Core.Program`)
and type table (`Compiled.types : Lower.Types`) into an explicit `Formal.Ctx`, then runs
the Lean-verified executable validators directly on the compiler's emitted Core:

- **Layer 1 (`Formal.checkProgram`)** — backed by `checked_core_safety` / `checked_coreIO_safety`
- **Layer 2A (`Formal.checkUseProgram`)** — backed by `owned_core_safety` / `owned_coreIO_safety`
- **Layer 2B (`Formal.checkRegionsProgram`)** — backed by multi-step `full_sequential_safety` /
  `full_sequential_run_safety`

## Trust Boundary

This module is an **untrusted `Ctx` synthesizer**. It never modifies `prog` and is never
trusted by any theorem: soundness depends solely on `Formal.checkProgram`, `Formal.checkUseProgram`,
and `Formal.checkRegionsProgram` returning `true` on `(ctx, prog)`. If `buildCtx` ever produces
an invalid or mismatched `Ctx`, the verified checkers reject it.
-/

public section

namespace Glorious.Formal.FromCompiler

open Glorious Core Lower Glorious.Formal

private def countPatBinds : Pat → Nat
  | .wild => 0
  | .bind => 1
  | .int _ => 0
  | .ctor _ ps => ps.foldl (fun n p => n + countPatBinds p) 0

/-- Mutable builder state for converting `Lower.Types` into `Formal.Ctx`. -/
private structure Builder where
  /-- Allocated nominal data declarations (`ctx.data`). -/
  data : Array DataDecl := #[]
  /-- Map from `(Lower.DataInst key: name, args)` to `Formal.DataDecl` index. -/
  dataMap : Std.HashMap (Nat × List Lower.Ty) Nat := {}
  /-- Map from non-empty `Lower.Ty.tuple` field lists to `Formal.DataDecl` index. -/
  tupleMap : Std.HashMap (List Lower.Ty) Nat := {}
  /-- Next fresh synthetic region variable index for `&` / `&mut` / `label` parameters. -/
  nextRgn : Nat := 0
  /-- Non-fatal notes about unmodeled features encountered while synthesizing `Ctx`. -/
  notes : List String := []

/-- Scan a Core term for closures passed directly as `Tm.label` / `Tm.labelTail` thunks,
    `Tm.cell` / `Tm.cellTail` thunks, or `Tm.cellL` / `Tm.cellTailL` thunks so we know which
    function parameter indices are `FTy.label`, `FTy.ref true`, or `FTy.refL true`. -/
private partial def collectScopeThunks (tm : Tm)
    (envClo : Array (Option Nat))
    (labFns : Std.HashSet Nat) (cellFns : Std.HashSet Nat)
    (laidCellFns : Std.HashMap Nat Lay) :
    Std.HashSet Nat × Std.HashSet Nat × Std.HashMap Nat Lay :=
  let lookupFn : Atom → Option Nat
    | .var i => (envClo[i]?).join
    | .int _ => none
  match tm with
  | .ret _ | .tail _ _ | .raise _ _ | .guardTail _ _ | .handleTail _ _ _ _ =>
    (labFns, cellFns, laidCellFns)
  | .let_ (.closure fn _) body =>
    collectScopeThunks body (envClo.push (some fn)) labFns cellFns laidCellFns
  | .let_ _ body =>
    collectScopeThunks body (envClo.push none) labFns cellFns laidCellFns
  | .call _ _ body | .handle _ _ _ _ body | .perform _ _ body | .guard _ _ body
  | .cancel _ body | .lend _ _ _ _ _ body | .mem _ _ body | .host _ _ body =>
    collectScopeThunks body (envClo.push none) labFns cellFns laidCellFns
  | .label thunk body =>
    let labFns := match lookupFn thunk with | some fn => labFns.insert fn | none => labFns
    collectScopeThunks body (envClo.push none) labFns cellFns laidCellFns
  | .labelTail thunk =>
    let labFns := match lookupFn thunk with | some fn => labFns.insert fn | none => labFns
    (labFns, cellFns, laidCellFns)
  | .cell _ thunk body =>
    let cellFns := match lookupFn thunk with | some fn => cellFns.insert fn | none => cellFns
    collectScopeThunks body (envClo.push none) labFns cellFns laidCellFns
  | .cellTail _ thunk =>
    let cellFns := match lookupFn thunk with | some fn => cellFns.insert fn | none => cellFns
    (labFns, cellFns, laidCellFns)
  | .cellL l _ thunk body =>
    let laidCellFns := match lookupFn thunk with | some fn => laidCellFns.insert fn l.lay | none => laidCellFns
    collectScopeThunks body (envClo.push none) labFns cellFns laidCellFns
  | .cellTailL l _ thunk =>
    let laidCellFns := match lookupFn thunk with | some fn => laidCellFns.insert fn l.lay | none => laidCellFns
    (labFns, cellFns, laidCellFns)
  | .case _ clauses body =>
    let (l, c, lc) := clauses.foldl (fun (l, c, lc) cl =>
      let binds := cl.pats.foldl (fun n p => n + countPatBinds p) 0
      collectScopeThunks cl.body (envClo ++ Array.replicate binds none) l c lc) (labFns, cellFns, laidCellFns)
    collectScopeThunks body (envClo.push none) l c lc
  | .caseTail _ clauses =>
    clauses.foldl (fun (l, c, lc) cl =>
      let binds := cl.pats.foldl (fun n p => n + countPatBinds p) 0
      collectScopeThunks cl.body (envClo ++ Array.replicate binds none) l c lc) (labFns, cellFns, laidCellFns)
  | .repeat _ _ _ body =>
    collectScopeThunks body envClo labFns cellFns laidCellFns

private def scanProgramScopeThunks (p : Core.Program) :
    Std.HashSet Nat × Std.HashSet Nat × Std.HashMap Nat Lay :=
  let (l, c, lc) := collectScopeThunks p.main #[] {} {} {}
  p.fns.foldl (fun (l, c, lc) F =>
    F.clauses.foldl (fun (l, c, lc) cl =>
      let binds := cl.pats.foldl (fun n pat => n + countPatBinds pat) 0
      collectScopeThunks cl.body (Array.replicate (binds + 16) none) l c lc) (l, c, lc)) (l, c, lc)

/-- Convert a `Lower.Ty` to a `Formal.FTy`, registering any referenced nominal data
    types or non-empty tuple types into `Builder.data`. -/
private partial def convTy (C : Lower.Types) (b : Builder) (refUniq : Option Bool := none)
    (rgnHint : Rgn := .var 0) : Lower.Ty → FTy × Builder
  | .int | .scalar _ => (.int, b)
  | .never => (.never, b)
  | .tuple [] => (.unit, b)
  | .tuple fields =>
    match b.tupleMap[fields]? with
    | some id => (.data id, b)
    | none =>
      let id := b.data.size
      -- Reserve slot before recursing on fields so self-references terminate cleanly.
      let placeholder : DataDecl := { ctors := [], useCap := .dup }
      let b := { b with
        data := b.data.push placeholder
        tupleMap := b.tupleMap.insert fields id }
      let (fTys, b) := fields.foldl (fun (acc, b) ft =>
        let (t', b) := convTy C b none rgnHint ft
        (acc ++ [t'], b)) ([], b)
      let decl : DataDecl := { ctors := [⟨0, fTys⟩], useCap := .dup }
      (.data id, { b with data := b.data.set! id decl })
  | .data name args =>
    match b.dataMap[(name, args)]? with
    | some id => (.data id, b)
    | none =>
      let id := b.data.size
      let isUC := C.interiors.contains name
      let placeholder : DataDecl := { ctors := [], useCap := .dup, isUnsafeCell := isUC }
      let b := { b with
        data := b.data.push placeholder
        dataMap := b.dataMap.insert (name, args) id }
      let rawCtors : List (Nat × List Lower.Ty) :=
        if name == fixedName then
          match args with
          | [elemTy, .data len []] =>
            if lenBase ≤ len then
              [(fixedBase + (len - lenBase), List.replicate (len - lenBase) elemTy)]
            else []
          | _ => []
        else
          (C.findData name args).getD []
      let (ctors, b) := rawCtors.foldl (fun (acc, b) (tag, flds) =>
        let (fTys, b) := flds.foldl (fun (fAcc, b) ft =>
          let (t', b) := convTy C b none rgnHint ft
          (fAcc ++ [t'], b)) ([], b)
        (acc ++ [⟨tag, fTys⟩], b)) ([], b)
      let decl : DataDecl := { ctors := ctors, useCap := .dup, isUnsafeCell := isUC }
      (.data id, { b with data := b.data.set! id decl })
  | .ref inner =>
    let uniq := refUniq.getD true
    let (innerTy, b) := convTy C b none rgnHint inner
    (.ref uniq rgnHint innerTy, b)
  | .fn params ret eff once _env =>
    let (pTys, b) := params.foldl (fun (acc, b) pt =>
      let (t', b) := convTy C b none rgnHint pt
      (acc ++ [t'], b)) ([], b)
    let (rTy, b) := convTy C b none rgnHint ret
    let effIds := eff.map (·.1)
    let u := if once then UseClass.affine else UseClass.dup
    (.fn pTys rTy effIds u (!once), b)

/-- Synthesize a `Formal.Ctx` from `prog : Core.Program` and `C : Lower.Types`. -/
def buildCtx (prog : Core.Program) (C0 : Lower.Types) : Ctx × List String :=
  let C := C0.withIndex
  let (labFns, cellFns, laidCellFns) := scanProgramScopeThunks prog
  let b0 : Builder := {}
  -- 1. Build `ops` array indexed by op ID (from `C.ops`).
  let maxOp := C.ops.foldl (fun m o => max m (o.op + 1)) 0
  let dummyOp : OpSig := { params := [], resume := none }
  let (opsArr, b1) := C.ops.foldl (fun (arr, b) o =>
    let (pTys, b) := o.payload.foldl (fun (acc, b) pt =>
      let (t', b) := convTy C b none (.var 0) pt
      (acc ++ [t'], b)) ([], b)
    let (resOpt, b) := match o.result with
      | none => (none, b)
      | some rt =>
        let (rt', b) := convTy C b none (.var 0) rt
        (some (rt', UseClass.affine), b)
    let sig : OpSig := { params := pTys, resume := resOpt }
    (arr.set! o.op sig, b)) (Array.replicate maxOp dummyOp, b0)
  -- 2. Build `fns` array indexed `0 .. prog.fns.size - 1`.
  let (fnsArr, b2) := (List.range prog.fns.size).foldl (fun (arr, b) fnIdx =>
    match C.sigsOf fnIdx with
    | [] =>
      let note := s!"fn {fnIdx}: no signature in Lower.Types (unreachable or unrecorded)"
      let dummy : FnSig := { params := [], caps := [], ret := .unit, eff := [], use := .dup, threadSafe := true }
      (arr.push dummy, { b with notes := b.notes ++ [note] })
    | se :: extra =>
      let b := if extra.isEmpty then b else
        { b with notes := b.notes ++ [s!"fn {fnIdx}: polymorphic ({extra.length + 1} signatures in Lower.Types; using first)"] }
      let refFlags := (C.refParams[fnIdx]?).getD []
      let isLabThunk := labFns.contains fnIdx
      let isCellThunk := cellFns.contains fnIdx
      let laidCellLay := laidCellFns[fnIdx]?
      -- Assign each parameter its type (with label/cell/laid-cell/ref overrides).
      -- Use parameter-index region `Rgn.var pi` so monomorphic pass-through calls
      -- (e.g. a cell thunk passing `&mut T` to a callee's `&mut T` param 0) unify cleanly,
      -- while distinct parameters of the same function stay distinct regions.
      let (pTys, b) := (se.sig.params.zipIdx).foldl (fun (acc, b) (pt, pi) =>
        let rg := Rgn.var pi
        if isLabThunk && pi == 0 then
          match pt with
          | .fn [payload] _ _ _ _ =>
            let (payTy, b) := convTy C b none rg payload
            (acc ++ [.label rg payTy], b)
          | _ =>
            let (t', b) := convTy C b none rg pt
            (acc ++ [.label rg t'], b)
        else if let some lay := laidCellLay then
          if pi == 0 then
            match pt with
            | .ref inner =>
              let (innerTy, b) := convTy C b none rg inner
              (acc ++ [.refL true rg lay innerTy], b)
            | _ =>
              let (t', b) := convTy C b (some true) rg pt
              (acc ++ [t'], b)
          else
            let uOpt := (refFlags[pi]?).join
            let (t', b) := convTy C b uOpt rg pt
            (acc ++ [t'], b)
        else if isCellThunk && pi == 0 then
          let (t', b) := convTy C b (some true) rg pt
          (acc ++ [t'], b)
        else
          let uOpt := (refFlags[pi]?).join
          let (t', b) := convTy C b uOpt rg pt
          (acc ++ [t'], b)) ([], b)
      let (cTys, b) := se.sig.caps.foldl (fun (acc, b) ct =>
        let (t', b) := convTy C b none (.var 0) ct
        (acc ++ [t'], b)) ([], b)
      let (rTy, b) := convTy C b none (.var 0) se.sig.ret
      let effIds := se.sig.eff.map (·.1)
      -- LeakFix4 #1: a closure registered in `prog.drops` owns a heap-allocated environment
      -- that must be moved/consumed once (never copied via `MemOp.load` out of `&`/`&mut`
      -- and never treated as `ThreadSafe`).
      let hasDrop := (prog.drops.lookup fnIdx).isSome
      let sig : FnSig :=
        { params := pTys
          caps := cTys
          ret := rTy
          eff := effIds
          use := if hasDrop then .linear else .dup
          threadSafe := !hasDrop }
      (arr.push sig, b)) (#[], b1)
  -- 3. Infer `mainRet` from `prog.main` (using `guessTmRet` on the synthesized context).
  let prelimCtx : Ctx :=
    { data := b2.data
      ops := opsArr
      fns := fnsArr
      mainRet := .unit
      mainEff := [] }
  let mainRet := (guessTmRet prelimCtx [] prog.main).getD .unit
  let ctx : Ctx := { prelimCtx with mainRet := mainRet }
  (ctx, b2.notes)

/-- Collect all operation IDs directly performed or raised inside a Core term. -/
private partial def tmOps : Tm → List Nat
  | .ret _ | .tail _ _ | .guardTail _ _ | .labelTail _ | .cellTail _ _ | .cellTailL _ _ _
  | .handleTail _ _ _ _ => []
  | .raise op _ => [op]
  | .perform op _ body => op :: tmOps body
  | .let_ _ body | .call _ _ body | .handle _ _ _ _ body | .label _ body
  | .guard _ _ body | .cancel _ body | .cell _ _ body | .cellL _ _ _ body
  | .lend _ _ _ _ _ body | .mem _ _ body | .host _ _ body | .repeat _ _ _ body => tmOps body
  | .case _ cs body => cs.flatMap (fun c => tmOps c.body) ++ tmOps body
  | .caseTail _ cs => cs.flatMap (fun c => tmOps c.body)

/-- Strip operation IDs in `dropOps` from a `Lower.Ty`'s function effect rows. -/
private partial def stripOpsTy (dropOps : List Nat) : Lower.Ty → Lower.Ty
  | .int => .int
  | .scalar b => .scalar b
  | .never => .never
  | .tuple fs => .tuple (fs.map (stripOpsTy dropOps))
  | .data n args => .data n (args.map (stripOpsTy dropOps))
  | .ref t => .ref (stripOpsTy dropOps t)
  | .fn ps r eff once env =>
    .fn (ps.map (stripOpsTy dropOps)) (stripOpsTy dropOps r)
      (eff.filter (fun (o, _) => !dropOps.contains o)) once
      (env.map (·.map (stripOpsTy dropOps)))

/-- If `prog` wraps a user `main` inside the default `Console` runner
    (the standard shape `main -> fn 0 -> run_console(userMain)` emitted by Stage 1)
    and no function reachable from `userMain` performs or raises any of the wrapper's
    `Console` operations, extract the self-contained reachable Core subgraph rooted at
    `userMain` together with its remapped `Lower.Types`. -/
def unwrapPureMain (prog : Core.Program) (C0 : Lower.Types) : Option (Core.Program × Lower.Types × Nat) := Id.run do
  let C := C0.withIndex
  let wrapperOpt : Option (Nat × Nat) :=
    match prog.main with
    | .let_ (.closure f0 []) (.tail (.var 0) []) =>
      match prog.fns[f0]? with
      | some F0 =>
        match F0.clauses with
        | [c] =>
          match c.body with
          | .let_ (.closure runnerFn []) (.let_ (.closure uFn []) (.call (.var 0) [.var 1] (.ret (.var 2)))) =>
            some (runnerFn, uFn)
          | _ => none
        | _ => none
      | none => none
    | _ => none
  let some (runnerFn, userMain) := wrapperOpt | return none
  -- Identify the ops handled by `runnerFn` (e.g. `Console` ops `[2, 3, 4, 5, 6]`).
  let handledByRunner : List Nat :=
    match (C.sigsOf runnerFn).head? with
    | some se =>
      match se.sig.params with
      | [.fn [] _ eff _ _] => eff.map (·.1)
      | _ => []
    | none => []
  if handledByRunner.isEmpty then return none
  -- BFS reachable functions starting at `userMain` (including their `drops`).
  let mut visited : Std.HashMap Nat Nat := {}
  let mut order : Array Nat := #[]
  let mut queue : List Nat := [userMain]
  while !queue.isEmpty do
    match queue with
    | [] => break
    | fn :: rest =>
      queue := rest
      if visited.contains fn then continue
      let newIdx := order.size
      visited := visited.insert fn newIdx
      order := order.push fn
      if let some F := prog.fns[fn]? then
        for cl in F.clauses do
          for refFn in cl.body.fnRefs do
            if !visited.contains refFn then
              queue := queue ++ [refFn]
      if let some dropFn := prog.drops.lookup fn then
        if !visited.contains dropFn then
          queue := queue ++ [dropFn]
  -- Check that NO reachable function performs or raises any op in `handledByRunner`!
  let mut usedOps : Std.HashSet Nat := {}
  for old in order do
    if let some F := prog.fns[old]? then
      for cl in F.clauses do
        for op in tmOps cl.body do
          if handledByRunner.contains op then return none
          usedOps := usedOps.insert op
  let remap (old : Nat) : Nat := (visited[old]?).getD old
  let newFns : Array Core.Fn := order.map fun old =>
    match prog.fns[old]? with
    | some F => { F with clauses := F.clauses.map fun cl => { cl with body := cl.body.mapFns remap } }
    | none => { clauses := [] }
  let newDrops : List (Nat × Nat) := prog.drops.filterMap fun (fn, d) =>
    match visited[fn]?, visited[d]? with
    | some fn', some d' => some (fn', d')
    | _, _ => none
  let newProg : Core.Program :=
    { fns := newFns
      main := .let_ (.closure 0 []) (.tail (.var 0) [])
      drops := newDrops
      statics := prog.statics
      names := order.map fun old => (prog.names[old]?).getD "" }
  let newSigs : Array SigEntry := C.sigs.filterMap fun se =>
    match visited[se.fn]? with
    | some fn' =>
      let s := se.sig
      let s' : Lower.FnSig :=
        { caps := s.caps.map (stripOpsTy handledByRunner)
          params := s.params.map (stripOpsTy handledByRunner)
          ret := stripOpsTy handledByRunner s.ret
          eff := s.eff.filter (fun (o, _) => !handledByRunner.contains o)
          targs := s.targs.map (stripOpsTy handledByRunner) }
      some { se with fn := fn', sig := s' }
    | none => none
  let newOps : List OpInst := C.ops.filter fun o => !handledByRunner.contains o.op && usedOps.contains o.op
  let mut newRefParams : Std.HashMap Nat (List (Option Bool)) := {}
  for (old, flags) in C.refParams.toList do
    if let some fn' := visited[old]? then
      newRefParams := newRefParams.insert fn' flags
  let newC : Lower.Types :=
    { C with sigs := newSigs, ops := newOps, refParams := newRefParams, byFn := #[] }.withIndex
  return some (newProg, newC, userMain)

/-- Summary result of running the verified formal checkers on a compiled Core program. -/
structure FormalReport where
  ctx : Ctx
  fuel : Nat
  ctxOk : Bool
  layer1Ok : Bool
  layer2aOk : Bool
  layer2bOk : Bool
  mainEffEmpty : Bool
  fnCount : Nat
  dataCount : Nat
  opCount : Nat
  unwrappedFrom : Option (Nat × Nat) := none
  notes : List String
  failures : List String

/-- Run the Lean-verified `checkProgram` (Layer 1), `checkUseProgram` (Layer 2A),
    and `checkRegionsProgram` (Layer 2B) directly on `prog` using a synthesized `Ctx`. -/
def verifyCompiledRaw (prog : Core.Program) (C : Lower.Types)
    (unwrappedFrom : Option (Nat × Nat) := none) : FormalReport := Id.run do
  let (ctx, notes) := buildCtx prog C
  let fuel := ctx.data.size + ctx.fns.size + 4
  let ctxOk := checkCtx ctx
  let layer1Ok := checkProgram ctx prog
  let layer2aOk := checkUseProgram ctx fuel prog
  let layer2bOk := checkRegionsProgram ctx fuel prog
  let mut failures : List String := []
  if !ctxOk then
    failures := failures ++ ["checkCtx failed (e.g., duplicate constructor tag across polymorphic data instantiations, or empty-field tag 0)"]
  if !checkDrops ctx prog.drops then
    failures := failures ++ ["checkDrops failed"]
  for i in List.range prog.fns.size do
    match prog.fns[i]?, ctx.fns[i]? with
    | some F, some sig =>
      if !checkFn ctx F sig then
        failures := failures ++ [s!"Layer 1 (checkFn) failed on fn {i}"]
      else if !checkUseFnClauses ctx fuel sig F.clauses then
        failures := failures ++ [s!"Layer 2A (checkUseFnClauses) failed on fn {i}"]
      else if !checkRegionsFnClauses ctx sig F.clauses then
        failures := failures ++ [s!"Layer 2B (checkRegionsFnClauses) failed on fn {i}"]
    | _, _ =>
      failures := failures ++ [s!"fn {i} missing from ctx.fns"]
  if !checkTm ctx [] prog.main ctx.mainRet ctx.mainEff then
    failures := failures ++ ["Layer 1 (checkTm) failed on main"]
  else if !checkUseTm ctx fuel [] prog.main then
    failures := failures ++ ["Layer 2A (checkUseTm) failed on main"]
  else if !checkRegionsTm ctx [] prog.main then
    failures := failures ++ ["Layer 2B (checkRegionsTm) failed on main"]
  if !checkOneShotCtx ctx fuel then
    failures := failures ++ ["Layer 2A (checkOneShotCtx) failed"]
  if !checkRegionsCtx ctx then
    failures := failures ++ ["Layer 2B (checkRegionsCtx) failed"]
  { ctx, fuel, ctxOk, layer1Ok, layer2aOk, layer2bOk
    mainEffEmpty := ctx.mainEff.isEmpty
    fnCount := prog.fns.size
    dataCount := ctx.data.size
    opCount := ctx.ops.size
    unwrappedFrom, notes, failures }

/-- Verify `prog`: if `prog` wraps a pure (`eff = []`) user `main` in the default
    `Console` runner, verifies the self-contained pure user Core program directly;
    otherwise verifies the full `prog`. -/
def verifyCompiled (prog : Core.Program) (C : Lower.Types) : FormalReport :=
  match unwrapPureMain prog C with
  | some (uProg, uC, uFn) =>
    verifyCompiledRaw uProg uC (some (uFn, prog.fns.size))
  | none =>
    verifyCompiledRaw prog C none

/-- Human-readable summary of a `FormalReport`. -/
def formatReport (path : String) (r : FormalReport) : String :=
  let badge (b : Bool) := if b then "PASS" else "FAIL"
  let scopeNote := match r.unwrappedFrom with
    | some (uFn, total) => s!" [pure user main fn {uFn}; {r.fnCount}/{total} fns, Console wrapper bypassed]"
    | none => ""
  let header := s!"formal verification of {path} ({r.fnCount} fns, {r.dataCount} data, {r.opCount} ops, fuel {r.fuel}){scopeNote}:"
  let lines := [
    header,
    s!"  Layer 1  (checkProgram        -> checked_core_safety / checked_coreIO_safety): {badge r.layer1Ok}",
    s!"  Layer 2A (checkUseProgram     -> owned_core_safety / owned_coreIO_safety):     {badge r.layer2aOk}",
    s!"  Layer 2B (checkRegionsProgram -> full_sequential_safety, F1-F10 multi-step):   {badge r.layer2bOk}"
  ]
  let noteLines := if r.notes.isEmpty then [] else
    ["  notes:"] ++ r.notes.take 10 |>.map (s!"    - " ++ ·)
  let failLines := if r.failures.isEmpty then [] else
    ["  failures:"] ++ r.failures.take 15 |>.map (s!"    - " ++ ·)
  "\n".intercalate (lines ++ noteLines ++ failLines)

/-- Diagnostic dump of `prog` and `C` for inspecting why a program passed or failed. -/
def dumpSummary (prog : Core.Program) (C : Lower.Types) : String :=
  let (prog', C') := match unwrapPureMain prog C with
    | some (uProg, uC, _) => (uProg, uC)
    | none => (prog, C)
  let (ctx, notes) := buildCtx prog' C'
  let lines := [
    s!"Core.Program: fns={prog'.fns.size}, drops={prog'.drops.length}, statics={prog'.statics.length}",
    s!"Lower.Types:  sigs={C'.sigs.size}, datas={C'.datas.length}, ops={C'.ops.length}, interiors={C'.interiors.length}",
    s!"Formal.Ctx:   fns={ctx.fns.size}, data={ctx.data.size}, ops={ctx.ops.size}, mainRet={repr ctx.mainRet}",
    s!"main:\n{Core.showTm 0 prog'.main}"
  ] ++ (List.range (min prog'.fns.size 8)).map (fun i =>
    match prog'.fns[i]?, ctx.fns[i]? with
    | some F, some sig =>
      s!"fn {i} sig={repr sig.params} -> {repr sig.ret} / {repr sig.eff} (caps={repr sig.caps}):\n" ++
      (F.clauses.head?.map (fun c => Core.showTm 0 c.body) |>.getD "<no clauses>")
    | _, _ => s!"fn {i}: missing")
  ++ (if notes.isEmpty then [] else ["notes:"] ++ notes)
  "\n".intercalate lines

end Glorious.Formal.FromCompiler
