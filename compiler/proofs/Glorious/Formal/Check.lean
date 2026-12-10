module

public import Glorious.Formal.Soundness

/-!
# Decidable Explicit Core Validator (`CoreCheck`)

This module defines a small, fast, executable Core checker:
  `checkProgram (ctx : Ctx) (p : Core.Program) : Bool`
with zero type inference or heuristic search, and proves:
- `checkProgram_sound`: `checkProgram ctx p = true → ProgramOk ctx p`
- `checked_core_safety`: any program passing `checkProgram` (with `ctx.mainEff = []`)
  obeys `core_init_safety`.

This validator is the exact reference specification that Stage 2's Glorious-written
`core_check.glorious` refines in `Stage2Bridge.lean`.
-/

@[expose] public section

namespace Glorious.Formal

open Glorious Core

/-! ## Decidable checking helpers -/

/-- Infer the type of an atom directly from `Γ`. -/
def inferAtom (Γ : TEnv) : Atom → Option FTy
  | .var i => Γ[i]?
  | .int _ => some .int

/-- Infer the types of a list of atoms. -/
def inferAtoms (Γ : TEnv) : List Atom → Option (List FTy)
  | [] => some []
  | a :: as =>
    match inferAtom Γ a, inferAtoms Γ as with
    | some t, some ts => some (t :: ts)
    | _, _ => none

/-- Infer the type of a place directly from `Γ` and `ctx`. -/
def inferPlace (ctx : Ctx) (Γ : TEnv) (pl : Place) : Option FTy :=
  match Γ[pl.var]? with
  | some t0 => followTy ctx t0 pl.path
  | none => none

/-- Infer the type of a control-free `Rhs`. -/
def inferRhs (ctx : Ctx) (Γ : TEnv) : Rhs → Option FTy
  | .atom a => inferAtom Γ a
  | .place pl => inferPlace ctx Γ pl
  | .prim p args =>
    match primSig p, inferAtoms Γ args with
    | some (ps, r), some ts => if ts == ps then some r else none
    | _, _ => none
  | .construct 0 [] => some .unit
  | .construct tag args =>
    match ctx.ctorByTag tag, inferAtoms Γ args with
    | some (id, fields), some ts => if ts == fields then some (.data id) else none
    | _, _ => none
  | .closure fn caps =>
    match ctx.fn? fn, inferAtoms Γ caps with
    | some sig, some ts =>
      if ts == sig.caps then some (.fn sig.params sig.ret sig.eff sig.use sig.threadSafe) else none
    | _, _ => none

mutual

/-- Check a single pattern against expected type `t`, returning its bound variable types. -/
def checkPat (ctx : Ctx) : Pat → FTy → Option (List FTy)
  | .wild, _ => some []
  | .bind, t => some [t]
  | .int _, t =>
    match t with
    | .int => some []
    | _ => none
  | .ctor tag ps, t =>
    match t with
    | .unit => if tag == 0 && ps.isEmpty then some [] else none
    | .data id =>
      match ctx.ctorByTag tag with
      | some (id', fields) => if id' == id then checkPats ctx ps fields else none
      | none => none
    | _ => none

/-- Check a list of patterns pointwise against expected types `ts`. -/
def checkPats (ctx : Ctx) : List Pat → List FTy → Option (List FTy)
  | [], [] => some []
  | p :: ps, t :: ts =>
    match checkPat ctx p t, checkPats ctx ps ts with
    | some b, some bs => some (b ++ bs)
    | _, _ => none
  | _, _ => none

end

/-- Infer the result type of a safe Core memory operation. -/
def inferSafeMem (ctx : Ctx) (Γ : TEnv) : MemOp → List Atom → Option FTy
  | .load, [a] =>
    match inferAtom Γ a with
    | some (.ref _ _ t) => some t
    | _ => none
  | .store, [a, v] =>
    match inferAtom Γ a, inferAtom Γ v with
    | some (.ref true _ t), some tv => if tv == t then some .unit else none
    | _, _ => none
  | .swap, [a, v] =>
    match inferAtom Γ a, inferAtom Γ v with
    | some (.ref true _ t), some tv => if tv == t then some t else none
    | _, _ => none
  | .tag, [a] =>
    match inferAtom Γ a with
    | some (.ref _ _ _) => some .int
    | _ => none
  | .focus, [a, .int i] =>
    if 0 ≤ i then
      match inferAtom Γ a with
      | some (.ref uniq r (.data id)) =>
        match ctx.data? id with
        | some d =>
          match d.ctors with
          | [c] => (c.fields[i.toNat]?).map (.ref uniq r)
          | _ => none
        | none => none
      | _ => none
    else none
  | .loadL lay, [a] =>
    match inferAtom Γ a with
    | some (.refL _ _ lay' t) => if LayEq.eqb lay lay' then some t else none
    | _ => none
  | .storeL lay, [a, v] =>
    match inferAtom Γ a, inferAtom Γ v with
    | some (.refL true _ lay' t), some tv =>
      if LayEq.eqb lay lay' && tv == t then some .unit else none
    | _, _ => none
  | .swapL lay, [a, v] =>
    match inferAtom Γ a, inferAtom Γ v with
    | some (.refL true _ lay' t), some tv =>
      if LayEq.eqb lay lay' && tv == t then some t else none
    | _, _ => none
  | .tagL lay, a :: path =>
    match inferAtom Γ a, inferAtoms Γ path with
    | some (.refL _ _ lay' _), some pts =>
      if LayEq.eqb lay lay' && pts == List.replicate path.length .int then some .int else none
    | _, _ => none
  | .focusL (.fields tag fs), [a, .int i] =>
    if 0 ≤ i then
      match inferAtom Γ a with
      | some (.refL uniq r (.fields tag' fs') (.data id)) =>
        if tag == tag' && LayEq.eqbFields fs fs' then
          match ctx.data? id with
          | some d =>
            match d.ctors with
            | [c] =>
              if c.tag == tag then
                match fs[i.toNat]?, c.fields[i.toNat]? with
                | some (_, fl), some ft => some (.refL uniq r fl ft)
                | _, _ => none
              else none
            | _ => none
          | none => none
        else none
      | _ => none
    else none
  | _, _ => none

/-- Infer the result type of a safe host I/O operation (`Glorious.Host.call` ops `0`, `1`, `21`, `22`). -/
def inferSafeHost (ctx : Ctx) (Γ : TEnv) : Nat → List Atom → Option FTy
  | 0, [a] => (inferAtom Γ a).map (fun _ => .unit)
  | 1, [] => (ctx.intPairData?).map FTy.data
  | 21, [a] =>
    match inferAtom Γ a with
    | some .int => some .unit
    | _ => none
  | 22, [] => some .unit
  | _, _ => none

/-- Check all handler operation arms against `capTys`, `hRet`, and outer row `eff`. -/
def checkHandlerOps (ctx : Ctx) (capTys : List FTy) (hRet : FTy) (eff : Row) :
    List (Nat × Nat) → Bool
  | [] => true
  | (op, arm) :: rest =>
    let ok := match ctx.op? op, ctx.fn? arm with
      | some opSig, some armSig =>
        armSig.caps == capTys &&
        armSig.ret == hRet &&
        Row.leBool armSig.eff eff &&
        match opSig.resume with
        | none => armSig.params == opSig.params
        | some (resTy, resUse) =>
          armSig.params == opSig.params ++ [.fn [resTy] hRet eff resUse false]
      | _, _ => false
    ok && checkHandlerOps ctx capTys hRet eff rest

/-- Lightweight syntax-directed guess of a term's return type (used only to pick the
    candidate `cRet` for `Tm.case`, which `checkTm` then rigorously verifies on every clause). -/
def guessTmRet (ctx : Ctx) (Γ : TEnv) (tm : Tm) : Option FTy :=
  match tm with
  | .ret a => inferAtom Γ a
  | .let_ rhs body => (inferRhs ctx Γ rhs).bind fun t => guessTmRet ctx (Γ ++ [t]) body
  | .call f _ body =>
    match inferAtom Γ f with
    | some (.fn _ r _ _ _) => guessTmRet ctx (Γ ++ [r]) body
    | some (.label _ _) => guessTmRet ctx (Γ ++ [.never]) body
    | _ => none
  | .tail f _ =>
    match inferAtom Γ f with
    | some (.fn _ r _ _ _) => some r
    | _ => none
  | .handle retFn _ _ _ body =>
    (ctx.fn? retFn).bind fun s => guessTmRet ctx (Γ ++ [s.ret]) body
  | .handleTail retFn _ _ _ => (ctx.fn? retFn).map (·.ret)
  | .perform op _ body =>
    match ctx.op? op with
    | some ⟨_, some (resTy, _)⟩ => guessTmRet ctx (Γ ++ [resTy]) body
    | _ => none
  | .label thunk body =>
    match inferAtom Γ thunk with
    | some (.fn [.label _ τ] _ _ _ _) => guessTmRet ctx (Γ ++ [τ]) body
    | _ => none
  | .labelTail thunk =>
    match inferAtom Γ thunk with
    | some (.fn [.label _ τ] _ _ _ _) => some τ
    | _ => none
  | .guard _ thunk body =>
    match inferAtom Γ thunk with
    | some (.fn [] tRet _ _ _) => guessTmRet ctx (Γ ++ [tRet]) body
    | _ => none
  | .guardTail _ thunk =>
    match inferAtom Γ thunk with
    | some (.fn [] tRet _ _ _) => some tRet
    | _ => none
  | .cancel _ body => guessTmRet ctx (Γ ++ [.unit]) body
  | .cell _ thunk body =>
    match inferAtom Γ thunk with
    | some (.fn [_] tRet _ _ _) => guessTmRet ctx (Γ ++ [tRet]) body
    | _ => none
  | .cellTail _ thunk =>
    match inferAtom Γ thunk with
    | some (.fn [_] tRet _ _ _) => some tRet
    | _ => none
  | .cellL _ _ thunk body =>
    match inferAtom Γ thunk with
    | some (.fn [_] tRet _ _ _) => guessTmRet ctx (Γ ++ [tRet]) body
    | _ => none
  | .cellTailL _ _ thunk =>
    match inferAtom Γ thunk with
    | some (.fn [_] tRet _ _ _) => some tRet
    | _ => none
  | .lend _ _ thunk _ _ body =>
    match inferAtom Γ thunk with
    | some (.fn _ tRet _ _ _) => guessTmRet ctx (Γ ++ [tRet]) body
    | _ => none
  | .mem op args body => (inferSafeMem ctx Γ op args).bind fun t => guessTmRet ctx (Γ ++ [t]) body
  | .host id args body => (inferSafeHost ctx Γ id args).bind fun t => guessTmRet ctx (Γ ++ [t]) body
  | .repeat retFn _ _ _ => (ctx.fn? retFn).map (·.ret)
  | .case args (⟨pats, cbody, _, _, _⟩ :: _) body =>
    match inferAtoms Γ args with
    | some argTys =>
      match checkPats ctx pats argTys with
      | some bs => (guessTmRet ctx (Γ ++ bs) cbody).bind fun cRet => guessTmRet ctx (Γ ++ [cRet]) body
      | none => none
    | none => none
  | .caseTail args (⟨pats, cbody, _, _, _⟩ :: _) =>
    match inferAtoms Γ args with
    | some argTys =>
      match checkPats ctx pats argTys with
      | some bs => guessTmRet ctx (Γ ++ bs) cbody
      | none => none
    | none => none
  | _ => none
termination_by sizeOf tm

mutual

/-- Executable, syntax-directed checker for a safe Core term `tm`. -/
def checkTm (ctx : Ctx) (Γ : TEnv) (tm : Tm) (ret : FTy) (eff : Row) : Bool :=
  match tm with
  | .ret a => inferAtom Γ a == some ret
  | .let_ rhs body =>
    match inferRhs ctx Γ rhs with
    | some t => checkTm ctx (Γ ++ [t]) body ret eff
    | none => false
  | .call f args body =>
    match inferAtom Γ f with
    | some (.fn ps r feff _ _) =>
      inferAtoms Γ args == some ps && Row.leBool feff eff &&
      checkTm ctx (Γ ++ [r]) body ret eff
    | some (.label _ τ) =>
      match args with
      | [a] => inferAtom Γ a == some τ && checkTm ctx (Γ ++ [.never]) body ret eff
      | _ => false
    | _ => false
  | .tail f args =>
    match inferAtom Γ f with
    | some (.fn ps r feff _ _) =>
      r == ret && inferAtoms Γ args == some ps && Row.leBool feff eff
    | some (.label _ τ) =>
      match args with
      | [a] => inferAtom Γ a == some τ
      | _ => false
    | _ => false
  | .handle retFn ops caps thunk body =>
    match inferAtoms Γ caps, inferAtom Γ thunk, ctx.fn? retFn with
    | some capTys, some (.fn [] thunkRet thunkEff _ _), some retSig =>
      retSig.caps == capTys &&
      retSig.params == [thunkRet] &&
      Row.leBool retSig.eff eff &&
      Row.leBool (Row.remove thunkEff (ops.map (·.1))) eff &&
      checkHandlerOps ctx capTys retSig.ret eff ops &&
      checkTm ctx (Γ ++ [retSig.ret]) body ret eff
    | _, _, _ => false
  | .handleTail retFn ops caps thunk =>
    match inferAtoms Γ caps, inferAtom Γ thunk, ctx.fn? retFn with
    | some capTys, some (.fn [] thunkRet thunkEff _ _), some retSig =>
      retSig.caps == capTys &&
      retSig.params == [thunkRet] &&
      retSig.ret == ret &&
      Row.leBool retSig.eff eff &&
      Row.leBool (Row.remove thunkEff (ops.map (·.1))) eff &&
      checkHandlerOps ctx capTys ret eff ops
    | _, _, _ => false
  | .raise op args =>
    match ctx.op? op with
    | some opSig =>
      opSig.resume == none &&
      eff.contains op &&
      inferAtoms Γ args == some opSig.params
    | none => false
  | .perform op args body =>
    match ctx.op? op with
    | some opSig =>
      match opSig.resume with
      | some (resTy, _) =>
        eff.contains op &&
        inferAtoms Γ args == some opSig.params &&
        checkTm ctx (Γ ++ [resTy]) body ret eff
      | none => false
    | none => false
  | .label thunk body =>
    match inferAtom Γ thunk with
    | some (.fn [.label _ τ] τ' teff _ _) =>
      τ == τ' && Row.leBool teff eff && checkTm ctx (Γ ++ [τ]) body ret eff
    | _ => false
  | .labelTail thunk =>
    match inferAtom Γ thunk with
    | some (.fn [.label _ τ] τ' teff _ _) =>
      τ == τ' && τ == ret && Row.leBool teff eff
    | _ => false
  | .guard cleanup thunk body =>
    match inferAtom Γ cleanup, inferAtom Γ thunk with
    | some (.fn [] _ [] _ _), some (.fn [] tRet teff _ _) =>
      Row.leBool teff eff && checkTm ctx (Γ ++ [tRet]) body ret eff
    | _, _ => false
  | .guardTail cleanup thunk =>
    match inferAtom Γ cleanup, inferAtom Γ thunk with
    | some (.fn [] _ [] _ _), some (.fn [] tRet teff _ _) =>
      tRet == ret && Row.leBool teff eff
    | _, _ => false
  | .cancel k body =>
    match inferAtom Γ k with
    | some (.fn _ _ keff _ _) => keff.leBool eff && checkTm ctx (Γ ++ [.unit]) body ret eff
    | _ => false
  | .cell init thunk body =>
    match inferAtom Γ init, inferAtom Γ thunk with
    | some tInit, some (.fn [.ref true _ tInit'] tRet teff _ _) =>
      tInit == tInit' && Row.leBool teff eff && checkTm ctx (Γ ++ [tRet]) body ret eff
    | _, _ => false
  | .cellTail init thunk =>
    match inferAtom Γ init, inferAtom Γ thunk with
    | some tInit, some (.fn [.ref true _ tInit'] tRet teff _ _) =>
      tInit == tInit' && tRet == ret && Row.leBool teff eff
    | _, _ => false
  | .lend uniq r thunk pre post body =>
    match inferAtom Γ r, inferAtoms Γ pre, inferAtoms Γ post, inferAtom Γ thunk with
    | some (.ref origUniq _ inner), some preTys, some postTys, some (.fn ps tRet teff _ _) =>
      (!uniq || origUniq) &&
      (match ps.drop preTys.length with
       | .ref u' _ inner' :: rest =>
         ps.take preTys.length == preTys && u' == uniq && inner' == inner && rest == postTys
       | _ => false) &&
      Row.leBool teff eff &&
      checkTm ctx (Γ ++ [tRet]) body ret eff
    | _, _, _, _ => false
  | .mem op args body =>
    match inferSafeMem ctx Γ op args with
    | some t => checkTm ctx (Γ ++ [t]) body ret eff
    | none => false
  | .case args clauses body =>
    match inferAtoms Γ args with
    | some argTys =>
      if !coversBool ctx argTys clauses then false
      else
        let cRet := match clauses with
          | c :: _ =>
            match checkPats ctx c.pats argTys with
            | some bs => (guessTmRet ctx (Γ ++ bs) c.body).getD .unit
            | none => .unit
          | [] => .never
        checkCaseClauses ctx Γ argTys clauses cRet eff &&
        checkTm ctx (Γ ++ [cRet]) body ret eff
    | none => false
  | .caseTail args clauses =>
    match inferAtoms Γ args with
    | some argTys =>
      coversBool ctx argTys clauses &&
      checkCaseClauses ctx Γ argTys clauses ret eff
    | none => false
  | .repeat retFn ops caps body =>
    match inferAtoms Γ caps, ctx.fn? retFn with
    | some capTys, some retSig =>
      match retSig.params with
      | [bodyRet] =>
        let bodyEff := eff ++ ops.map (·.1)
        retSig.caps == capTys &&
        retSig.ret == ret &&
        Row.leBool retSig.eff eff &&
        checkHandlerOps ctx capTys ret eff ops &&
        checkTm ctx Γ body bodyRet bodyEff
      | _ => false
    | _, _ => false
  | .host id args body =>
    match inferSafeHost ctx Γ id args with
    | some t => checkTm ctx (Γ ++ [t]) body ret eff
    | none => false
  | .cellL l init thunk body =>
    match inferAtom Γ init, inferAtom Γ thunk with
    | some tInit, some (.fn [.refL true _ lay' tInit'] tRet teff _ _) =>
      checkLaid ctx l tInit && LayEq.eqb l.lay lay' && tInit == tInit' &&
      Row.leBool teff eff && checkTm ctx (Γ ++ [tRet]) body ret eff
    | _, _ => false
  | .cellTailL l init thunk =>
    match inferAtom Γ init, inferAtom Γ thunk with
    | some tInit, some (.fn [.refL true _ lay' tInit'] tRet teff _ _) =>
      checkLaid ctx l tInit && LayEq.eqb l.lay lay' && tInit == tInit' &&
      tRet == ret && Row.leBool teff eff
    | _, _ => false
termination_by sizeOf tm

/-- Check all clauses of an inline `Tm.case` / `Tm.caseTail`. -/
def checkCaseClauses (ctx : Ctx) (Γ : TEnv) (argTys : List FTy)
    (clauses : List Clause) (ret : FTy) (eff : Row) : Bool :=
  match clauses with
  | [] => true
  | ⟨pats, cbody, _, _, _⟩ :: cs =>
    match checkPats ctx pats argTys with
    | some bs => checkTm ctx (Γ ++ bs) cbody ret eff && checkCaseClauses ctx Γ argTys cs ret eff
    | none => false
termination_by sizeOf clauses

end

/-- Check all clauses of a top-level function against its signature `sig`. -/
def checkFnClauses (ctx : Ctx) (sig : FnSig) : List Clause → Bool
  | [] => true
  | c :: cs =>
    match checkPats ctx c.pats sig.params with
    | some bs =>
      checkTm ctx (sig.params ++ sig.caps ++ bs) c.body sig.ret sig.eff &&
      checkFnClauses ctx sig cs
    | none => false

/-- Check one top-level function. -/
def checkFn (ctx : Ctx) (F : Core.Fn) (sig : FnSig) : Bool :=
  coversBool ctx sig.params F.clauses && checkFnClauses ctx sig F.clauses

/-- Check `Ctx.Ok` decidably: no nullary tag-0 constructor in declared data types, and
    `ctorByTag` round-trips uniquely for every declared constructor. -/
def checkCtx (ctx : Ctx) : Bool :=
  (List.range ctx.data.size).all fun id =>
    match ctx.data? id with
    | some d =>
      d.ctors.all fun c =>
        (c.tag != 0 || !c.fields.isEmpty) && ctx.ctorByTag c.tag == some (id, c.fields)
    | none => true

/-- Check all closure drop entries in `p.drops`. -/
def checkDrops (ctx : Ctx) : List (Nat × Nat) → Bool
  | [] => true
  | (fn, d) :: rest =>
    let ok := match ctx.fn? fn, ctx.fn? d with
      | some fsig, some dsig =>
        dsig.params == fsig.caps && dsig.caps == [] && dsig.ret == .unit && dsig.eff == []
      | _, _ => false
    ok && checkDrops ctx rest

/-- Whole-program decidable Core validator. -/
def checkProgram (ctx : Ctx) (p : Core.Program) : Bool :=
  checkCtx ctx &&
  p.fns.size == ctx.fns.size &&
  (List.range p.fns.size).all (fun i =>
    match p.fns[i]?, ctx.fns[i]? with
    | some F, some sig => checkFn ctx F sig
    | _, _ => false) &&
  checkDrops ctx p.drops &&
  checkTm ctx [] p.main ctx.mainRet ctx.mainEff

/-! ## Soundness proofs for `CoreCheck` -/

theorem ctorByTag_go_sound (ctx : Ctx) (tag : Nat) :
    ∀ (i : Nat) (id : Nat) (fields : List FTy),
      Ctx.ctorByTag.go ctx tag i = some (id, fields) →
      ∃ d, ctx.data? id = some d ∧ ⟨tag, fields⟩ ∈ d.ctors := by
  intro i
  induction hfuel : ctx.data.size - i generalizing i with
  | zero =>
    intro id fields h
    unfold Ctx.ctorByTag.go at h
    split at h
    · omega
    · cases h
  | succ k ih =>
    intro id fields h
    unfold Ctx.ctorByTag.go at h
    split at h
    · next hlt =>
      cases hf : ctx.data[i].ctors.find? (·.tag == tag) with
      | some c =>
        rw [hf] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hcMem : c ∈ ctx.data[i].ctors := List.mem_of_find?_eq_some hf
        have hcTag : c.tag = tag := by simpa using List.find?_some hf
        refine ⟨ctx.data[i], by simp [Ctx.data?, hlt], ?_⟩
        cases c with | mk t fs => simp only at hcTag; subst hcTag; exact hcMem
      | none =>
        rw [hf] at h
        exact ih (i + 1) (by omega) id fields h
    · cases h

theorem checkCtx_sound {ctx : Ctx} (h : checkCtx ctx = true) : ctx.Ok := by
  unfold checkCtx at h
  rw [List.all_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · intro id d c hd hc htag0
    have hlt : id < ctx.data.size := (Array.getElem?_eq_some_iff.mp hd).1
    have h1 := h id (List.mem_range.mpr hlt)
    rw [hd, List.all_eq_true] at h1
    have h2 := h1 c hc
    simp only [htag0, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h2
    intro hempty
    rw [hempty] at h2
    simp at h2
  · intro tag id fields hct
    exact ctorByTag_go_sound ctx tag 0 id fields hct
  · intro id d c hd hc
    have hlt : id < ctx.data.size := (Array.getElem?_eq_some_iff.mp hd).1
    have h1 := h id (List.mem_range.mpr hlt)
    rw [hd, List.all_eq_true] at h1
    have h2 := h1 c hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact h2.2

theorem inferAtom_sound {Γ : TEnv} {a : Atom} {t : FTy}
    (h : inferAtom Γ a = some t) : HasAtom Γ a t := by
  cases a with
  | var i => exact .var h
  | int n => simp [inferAtom] at h; subst h; exact .int n

theorem inferAtoms_sound {Γ : TEnv} :
    ∀ {args : List Atom} {ts : List FTy},
      inferAtoms Γ args = some ts → HasAtoms Γ args ts
  | [], _, h => by simp [inferAtoms] at h; subst h; exact .nil
  | a :: as, _, h => by
    simp only [inferAtoms] at h
    cases h1 : inferAtom Γ a with
    | none => rw [h1] at h; cases h
    | some t =>
      cases h2 : inferAtoms Γ as with
      | none => rw [h1, h2] at h; cases h
      | some ts =>
        rw [h1, h2] at h; simp only [Option.some.injEq] at h; subst h
        exact .cons (inferAtom_sound h1) (inferAtoms_sound h2)

theorem inferPlace_sound {ctx : Ctx} {Γ : TEnv} {pl : Place} {t : FTy}
    (h : inferPlace ctx Γ pl = some t) : HasPlace ctx Γ pl t := by
  unfold inferPlace at h
  cases hv : Γ[pl.var]? with
  | none => rw [hv] at h; cases h
  | some t0 => rw [hv] at h; exact .mk hv h

theorem inferRhs_sound {ctx : Ctx} {Γ : TEnv} {rhs : Rhs} {t : FTy}
    (h : inferRhs ctx Γ rhs = some t) : HasRhs ctx Γ rhs t := by
  cases rhs with
  | atom a => exact .atom (inferAtom_sound h)
  | place pl => exact .place (inferPlace_sound h)
  | prim p args =>
    simp only [inferRhs] at h
    cases h1 : primSig p with
    | none => rw [h1] at h; cases h
    | some sig =>
      rcases sig with ⟨ps, r⟩
      cases h2 : inferAtoms Γ args with
      | none => rw [h1, h2] at h; cases h
      | some ts =>
        simp only [h1, h2] at h
        split at h
        · next heq =>
          simp only [beq_iff_eq] at heq; subst heq
          simp only [Option.some.injEq] at h; subst h
          exact .prim h1 (inferAtoms_sound h2)
        · cases h
  | construct tag args =>
    cases tag with
    | zero =>
      cases args with
      | nil => simp [inferRhs] at h; subst h; exact .unit
      | cons a as =>
        simp only [inferRhs] at h
        cases h1 : ctx.ctorByTag 0 with
        | none => simp only [h1] at h; cases h
        | some res =>
          rcases res with ⟨id, fields⟩
          cases h2 : inferAtoms Γ (a :: as) with
          | none => simp only [h1, h2] at h; cases h
          | some ts =>
            simp only [h1, h2] at h
            split at h
            · next heq =>
              simp only [beq_iff_eq] at heq; subst heq
              simp only [Option.some.injEq] at h; subst h
              exact .construct h1 (inferAtoms_sound h2)
            · cases h
    | succ tag' =>
      simp only [inferRhs] at h
      cases h1 : ctx.ctorByTag (tag' + 1) with
      | none => simp only [h1] at h; cases h
      | some res =>
        rcases res with ⟨id, fields⟩
        cases h2 : inferAtoms Γ args with
        | none => simp only [h1, h2] at h; cases h
        | some ts =>
          simp only [h1, h2] at h
          split at h
          · next heq =>
            simp only [beq_iff_eq] at heq; subst heq
            simp only [Option.some.injEq] at h; subst h
            exact .construct h1 (inferAtoms_sound h2)
          · cases h
  | closure fn caps =>
    simp only [inferRhs] at h
    cases h1 : ctx.fn? fn with
    | none => simp only [h1] at h; cases h
    | some sig =>
      cases h2 : inferAtoms Γ caps with
      | none => simp only [h1, h2] at h; cases h
      | some ts =>
        simp only [h1, h2] at h
        split at h
        · next heq =>
          simp only [beq_iff_eq] at heq; subst heq
          simp only [Option.some.injEq] at h; subst h
          exact .closure h1 (inferAtoms_sound h2)
        · cases h

mutual

theorem checkPat_sound {ctx : Ctx} :
    ∀ {pat : Pat} {t : FTy} {bs : List FTy},
      checkPat ctx pat t = some bs → HasPat ctx pat t bs
  | .wild, t, _, h => by simp [checkPat] at h; subst h; exact .wild t
  | .bind, t, _, h => by simp [checkPat] at h; subst h; exact .bind t
  | .int n, t, _, h => by
    cases t <;> simp [checkPat] at h
    subst h; exact .int n
  | .ctor tag ps, t, _, h => by
    cases t with
    | unit =>
      simp only [checkPat] at h
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
        rcases hc with ⟨rfl, rfl⟩
        simp only [Option.some.injEq] at h; subst h
        exact .unit
      · cases h
    | data id =>
      simp only [checkPat] at h
      cases h1 : ctx.ctorByTag tag with
      | none => simp only [h1] at h; cases h
      | some res =>
        rcases res with ⟨id', fields⟩
        simp only [h1] at h
        split at h
        · next heq =>
          simp only [beq_iff_eq] at heq; subst heq
          exact .ctor h1 (checkPats_sound h)
        · cases h
    | int | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never =>
      simp [checkPat] at h

theorem checkPats_sound {ctx : Ctx} :
    ∀ {ps : List Pat} {ts bs : List FTy},
      checkPats ctx ps ts = some bs → HasPats ctx ps ts bs
  | [], [], _, h => by simp [checkPats] at h; subst h; exact .nil
  | p :: ps, t :: ts, _, h => by
    simp only [checkPats] at h
    cases h1 : checkPat ctx p t with
    | none => rw [h1] at h; cases h
    | some b =>
      cases h2 : checkPats ctx ps ts with
      | none => rw [h1, h2] at h; cases h
      | some bs' =>
        rw [h1, h2] at h; simp only [Option.some.injEq] at h; subst h
        exact .cons (checkPat_sound h1) (checkPats_sound h2)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [checkPats] at h

end

theorem inferSafeMem_sound {ctx : Ctx} {Γ : TEnv} {op : MemOp} {args : List Atom} {t : FTy}
    (h : inferSafeMem ctx Γ op args = some t) : HasSafeMem ctx Γ op args t := by
  cases op with
  | load =>
    match args with
    | [a] =>
      simp only [inferSafeMem] at h
      cases h1 : inferAtom Γ a with
      | some ty =>
        cases ty with
        | ref u r inner =>
          rw [h1] at h; simp only [Option.some.injEq] at h; subst h
          exact .load (inferAtom_sound h1)
        | _ => rw [h1] at h; cases h
      | none => rw [h1] at h; cases h
    | [] | _ :: _ :: _ => simp [inferSafeMem] at h
  | store =>
    match args with
    | [a, v] =>
      simp only [inferSafeMem] at h
      cases h1 : inferAtom Γ a with
      | some ty =>
        cases ty with
        | ref u r inner =>
          cases u with
          | false => rw [h1] at h; cases h
          | true =>
            cases h2 : inferAtom Γ v with
            | none => rw [h1, h2] at h; cases h
            | some tv =>
              simp only [h1, h2] at h
              split at h
              · next heq =>
                simp only [beq_iff_eq] at heq; subst heq
                simp only [Option.some.injEq] at h; subst h
                exact .store (inferAtom_sound h1) (inferAtom_sound h2)
              · cases h
        | _ => simp only [h1] at h; cases h
      | none => simp only [h1] at h; cases h
    | [] | [_] | _ :: _ :: _ :: _ => simp [inferSafeMem] at h
  | swap =>
    match args with
    | [a, v] =>
      simp only [inferSafeMem] at h
      cases h1 : inferAtom Γ a with
      | some ty =>
        cases ty with
        | ref u r inner =>
          cases u with
          | false => simp only [h1] at h; cases h
          | true =>
            cases h2 : inferAtom Γ v with
            | none => simp only [h1, h2] at h; cases h
            | some tv =>
              simp only [h1, h2] at h
              split at h
              · next heq =>
                simp only [beq_iff_eq] at heq; subst heq
                simp only [Option.some.injEq] at h; subst h
                exact .swap (inferAtom_sound h1) (inferAtom_sound h2)
              · cases h
        | _ => simp only [h1] at h; cases h
      | none => simp only [h1] at h; cases h
    | [] | [_] | _ :: _ :: _ :: _ => simp [inferSafeMem] at h
  | tag =>
    match args with
    | [a] =>
      simp only [inferSafeMem] at h
      cases h1 : inferAtom Γ a with
      | some ty =>
        cases ty with
        | ref _ _ _ =>
          simp only [h1, Option.some.injEq] at h; subst h
          exact .tag (inferAtom_sound h1)
        | _ => simp only [h1] at h; cases h
      | none => simp only [h1] at h; cases h
    | [] | _ :: _ :: _ => simp [inferSafeMem] at h
  | focus =>
    match args with
    | [a, .int i] =>
      simp only [inferSafeMem] at h
      split at h
      · next hnn =>
        cases h1 : inferAtom Γ a with
        | some ty =>
          cases ty with
          | ref u r inner =>
            cases inner with
            | data id =>
              simp only [h1] at h
              cases hd : ctx.data? id with
              | none => simp only [hd] at h; cases h
              | some d =>
                simp only [hd] at h
                cases hcs : d.ctors with
                | nil => simp only [hcs] at h; cases h
                | cons c rest =>
                  cases rest with
                  | cons _ _ => simp only [hcs] at h; cases h
                  | nil =>
                    simp only [hcs] at h
                    cases hf : c.fields[i.toNat]? with
                    | none => simp only [hf] at h; cases h
                    | some ft =>
                      simp only [hf, Option.map_some, Option.some.injEq] at h; subst h
                      have hiEq : (i.toNat : Int) = i := Int.toNat_of_nonneg hnn
                      rw [← hiEq]
                      exact .focusSingle (inferAtom_sound h1) hd hcs hf
            | _ => simp only [h1] at h; cases h
          | _ => simp only [h1] at h; cases h
        | none => simp only [h1] at h; cases h
      · cases h
    | [] | [_] | [_, .var _] | _ :: _ :: _ :: _ => simp [inferSafeMem] at h
  | loadL lay =>
    match args with
    | [a] =>
      simp only [inferSafeMem] at h
      cases h1 : inferAtom Γ a with
      | none => simp [h1] at h
      | some ty =>
        cases ty with
        | refL u r lay' inner =>
          simp only [h1] at h
          split at h
          · next heq =>
            have hlay := (LayEq.eqb_iff _ _).mp heq; subst hlay
            simp only [Option.some.injEq] at h; subst h
            exact .loadL (inferAtom_sound h1)
          · cases h
        | _ => simp [h1] at h
    | [] | _ :: _ :: _ => simp [inferSafeMem] at h
  | storeL lay =>
    match args with
    | [a, v] =>
      simp only [inferSafeMem] at h
      cases h1 : inferAtom Γ a with
      | none => simp [h1] at h
      | some ty =>
        cases ty with
        | refL u r lay' inner =>
          cases u with
          | false => simp [h1] at h
          | true =>
            cases h2 : inferAtom Γ v with
            | none => simp [h1, h2] at h
            | some tv =>
              simp only [h1, h2] at h
              split at h
              · next hc =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                have hlay := (LayEq.eqb_iff _ _).mp hc.1; subst hlay
                rcases hc with ⟨_, rfl⟩
                simp only [Option.some.injEq] at h; subst h
                exact .storeL (inferAtom_sound h1) (inferAtom_sound h2)
              · cases h
        | _ => simp [h1] at h
    | [] | [_] | _ :: _ :: _ :: _ => simp [inferSafeMem] at h
  | swapL lay =>
    match args with
    | [a, v] =>
      simp only [inferSafeMem] at h
      cases h1 : inferAtom Γ a with
      | none => simp [h1] at h
      | some ty =>
        cases ty with
        | refL u r lay' inner =>
          cases u with
          | false => simp [h1] at h
          | true =>
            cases h2 : inferAtom Γ v with
            | none => simp [h1, h2] at h
            | some tv =>
              simp only [h1, h2] at h
              split at h
              · next hc =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                have hlay := (LayEq.eqb_iff _ _).mp hc.1; subst hlay
                rcases hc with ⟨_, rfl⟩
                simp only [Option.some.injEq] at h; subst h
                exact .swapL (inferAtom_sound h1) (inferAtom_sound h2)
              · cases h
        | _ => simp [h1] at h
    | [] | [_] | _ :: _ :: _ :: _ => simp [inferSafeMem] at h
  | tagL lay =>
    match args with
    | [] => simp [inferSafeMem] at h
    | a :: path =>
      simp only [inferSafeMem] at h
      cases h1 : inferAtom Γ a with
      | none => simp [h1] at h
      | some ty =>
        cases ty with
        | refL u r lay' inner =>
          cases h2 : inferAtoms Γ path with
          | none => simp [h1, h2] at h
          | some pts =>
            simp only [h1, h2] at h
            split at h
            · next hc =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              have hlay := (LayEq.eqb_iff _ _).mp hc.1; subst hlay
              rcases hc with ⟨_, rfl⟩
              simp only [Option.some.injEq] at h; subst h
              exact .tagL (inferAtom_sound h1) (inferAtoms_sound h2)
            · cases h
        | _ => simp [h1] at h
  | focusL lay =>
    cases lay with
    | fields tag fs =>
      match args with
      | [a, .int i] =>
        simp only [inferSafeMem] at h
        split at h
        · next hnn =>
          cases h1 : inferAtom Γ a with
          | none => simp [h1] at h
          | some ty =>
            cases ty with
            | refL u r lay' inner =>
              cases lay' with
              | fields tag' fs' =>
                cases inner with
                | data id =>
                  simp only [h1] at h
                  split at h
                  · next hEq =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hEq
                    rcases hEq with ⟨rfl, hfsEq⟩
                    have hfsEq' := (LayEq.eqbFields_iff _ _).mp hfsEq; subst hfsEq'
                    cases hd : ctx.data? id with
                    | none => simp [hd] at h
                    | some d =>
                      simp only [hd] at h
                      cases hcs : d.ctors with
                      | nil => simp [hcs] at h
                      | cons c rest =>
                        cases rest with
                        | cons _ _ => simp [hcs] at h
                        | nil =>
                          simp only [hcs] at h
                          split at h
                          · next hctag =>
                            simp only [beq_iff_eq] at hctag
                            cases hfsi : fs[i.toNat]? with
                            | none => simp [hfsi] at h
                            | some flp =>
                              rcases flp with ⟨at_, fl⟩
                              cases hfi : c.fields[i.toNat]? with
                              | none => simp [hfsi, hfi] at h
                              | some ft =>
                                simp only [hfsi, hfi, Option.some.injEq] at h; subst h
                                have hiEq : (i.toNat : Int) = i := Int.toNat_of_nonneg hnn
                                rw [← hiEq]
                                exact .focusLSingle (inferAtom_sound h1) hd hcs hctag hfsi hfi
                          · cases h
                  · cases h
                | _ => simp [h1] at h
              | _ => simp [h1] at h
            | _ => simp [h1] at h
        · cases h
      | [] | [_] | [_, .var _] | _ :: _ :: _ :: _ => simp [inferSafeMem] at h
    | int _ _ | tagged _ | addr | pointer | boxed _ | callable | held | nothing =>
      simp [inferSafeMem] at h
  | alloc | free | offset | realloc | readBits | writeBits | copy
  | allocUnset | reallocUnset | differ | sizeOf | alignOf | deref
  | staticAt | addressOf | atomic _ | atomicL _ _ =>
    simp [inferSafeMem] at h

theorem inferSafeHost_sound {ctx : Ctx} {Γ : TEnv} {id : Nat} {args : List Atom} {t : FTy}
    (h : inferSafeHost ctx Γ id args = some t) : HasSafeHost ctx Γ id args t := by
  unfold inferSafeHost at h
  split at h
  · next a =>
    cases h1 : inferAtom Γ a with
    | none => simp only [h1] at h; cases h
    | some ty =>
      simp only [h1, Option.map_some, Option.some.injEq] at h
      subst h
      exact .writeVal (inferAtom_sound h1)
  · cases h1 : ctx.intPairData? with
    | none => simp only [h1] at h; cases h
    | some pairId =>
      simp only [h1, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨d, hd, hctors⟩ := ctx.intPairData?_sound h1
      exact .readInt hd hctors
  · next a =>
    cases h1 : inferAtom Γ a with
    | none => simp only [h1] at h; cases h
    | some ty =>
      cases ty with
      | int =>
        simp only [h1, Option.some.injEq] at h
        subst h
        exact .writeChar (inferAtom_sound h1)
      | unit | data _ | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never =>
        simp only [h1] at h; cases h
  · simp only [Option.some.injEq] at h
    subst h
    exact .flushLine
  · cases h

theorem checkHandlerOps_sound {ctx : Ctx} {capTys : List FTy} {hRet : FTy} {eff : Row} :
    ∀ {ops : List (Nat × Nat)},
      checkHandlerOps ctx capTys hRet eff ops = true →
      ∀ op arm, (op, arm) ∈ ops →
        ∃ opSig armSig,
          ctx.op? op = some opSig ∧
          ctx.fn? arm = some armSig ∧
          armSig.caps = capTys ∧
          armSig.ret = hRet ∧
          Row.le armSig.eff eff ∧
          match opSig.resume with
          | none => armSig.params = opSig.params
          | some (resTy, resUse) =>
            armSig.params = opSig.params ++ [.fn [resTy] hRet eff resUse false]
  | [], _, _, _, hmem => nomatch hmem
  | (op0, arm0) :: rest, h, op, arm, hmem => by
    simp only [checkHandlerOps, Bool.and_eq_true] at h
    cases hmem with
    | head =>
      rcases h with ⟨h1, _⟩
      cases hop : ctx.op? op0 with
      | none => simp only [hop] at h1; cases h1
      | some opSig =>
        cases harm : ctx.fn? arm0 with
        | none => simp only [hop, harm] at h1; cases h1
        | some armSig =>
          simp only [hop, harm, Bool.and_eq_true, beq_iff_eq] at h1
          rcases h1 with ⟨⟨⟨hcaps, hret⟩, heff⟩, hparams⟩
          refine ⟨opSig, armSig, rfl, rfl, hcaps, hret, (Row.leBool_iff _ _).mp heff, ?_⟩
          cases hres : opSig.resume with
          | none => simp only [hres] at hparams; simpa using hparams
          | some p => simp only [hres] at hparams; simpa using hparams
    | tail _ hmem' => exact checkHandlerOps_sound h.2 op arm hmem'

mutual

theorem checkTm_sound {ctx : Ctx} {Γ : TEnv} {tm : Tm} {ret : FTy} {eff : Row}
    (h : checkTm ctx Γ tm ret eff = true) : HasTm ctx Γ tm ret eff := by
  match tm with
  | .ret a =>
    simp only [checkTm, beq_iff_eq] at h
    exact .ret (inferAtom_sound h)
  | .let_ rhs body =>
    simp only [checkTm] at h
    cases hr : inferRhs ctx Γ rhs with
    | none => simp only [hr] at h; cases h
    | some t => simp only [hr] at h; exact .let_ (inferRhs_sound hr) (checkTm_sound h)
  | .call f args body =>
    simp only [checkTm] at h
    cases hf : inferAtom Γ f with
    | none => simp only [hf] at h; cases h
    | some ty =>
      simp only [hf] at h
      cases ty with
      | fn ps r feff u ts =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨hargs, hle⟩, hbody⟩
        exact .call (inferAtom_sound hf) (inferAtoms_sound hargs)
          ((Row.leBool_iff _ _).mp hle) (checkTm_sound hbody)
      | label rg τ =>
        cases args with
        | cons a rest =>
          cases rest with
          | nil =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            exact .callLabel (inferAtom_sound hf) (inferAtom_sound h.1) (checkTm_sound h.2)
          | cons _ _ => cases h
        | nil => cases h
      | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | never => cases h
  | .tail f args =>
    simp only [checkTm] at h
    cases hf : inferAtom Γ f with
    | none => simp only [hf] at h; cases h
    | some ty =>
      simp only [hf] at h
      cases ty with
      | fn ps r feff u ts =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨rfl, hargs⟩, hle⟩
        exact .tail (inferAtom_sound hf) (inferAtoms_sound hargs) ((Row.leBool_iff _ _).mp hle)
      | label rg τ =>
        cases args with
        | cons a rest =>
          cases rest with
          | nil =>
            simp only [beq_iff_eq] at h
            exact .tailLabel (inferAtom_sound hf) (inferAtom_sound h)
          | cons _ _ => cases h
        | nil => cases h
      | int | unit | data _ | ref _ _ _ | refL _ _ _ _ | never => cases h
  | .handle retFn ops caps thunk body =>
    simp only [checkTm] at h
    cases h1 : inferAtoms Γ caps with
    | none => simp only [h1] at h; cases h
    | some capTys =>
      cases h2 : inferAtom Γ thunk with
      | none => simp only [h1, h2] at h; cases h
      | some tty =>
        cases tty with
        | fn ps thunkRet thunkEff u ts =>
          cases ps with
          | cons _ _ => simp only [h1, h2] at h; cases h
          | nil =>
            cases h3 : ctx.fn? retFn with
            | none => simp only [h1, h2, h3] at h; cases h
            | some retSig =>
              simp only [h1, h2, h3, Bool.and_eq_true, beq_iff_eq] at h
              rcases h with ⟨⟨⟨⟨⟨hrc, hrp⟩, hre⟩, hrow⟩, hops⟩, hbody⟩
              exact .handle (inferAtoms_sound h1) (inferAtom_sound h2) h3 hrc hrp rfl
                ((Row.leBool_iff _ _).mp hre) ((Row.leBool_iff _ _).mp hrow)
                (checkHandlerOps_sound hops) (checkTm_sound hbody)
        | _ => simp only [h1, h2] at h; cases h
  | .handleTail retFn ops caps thunk =>
    simp only [checkTm] at h
    cases h1 : inferAtoms Γ caps with
    | none => simp only [h1] at h; cases h
    | some capTys =>
      cases h2 : inferAtom Γ thunk with
      | none => simp only [h1, h2] at h; cases h
      | some tty =>
        cases tty with
        | fn ps thunkRet thunkEff u ts =>
          cases ps with
          | cons _ _ => simp only [h1, h2] at h; cases h
          | nil =>
            cases h3 : ctx.fn? retFn with
            | none => simp only [h1, h2, h3] at h; cases h
            | some retSig =>
              simp only [h1, h2, h3, Bool.and_eq_true, beq_iff_eq] at h
              rcases h with ⟨⟨⟨⟨⟨hrc, hrp⟩, hro⟩, hre⟩, hrow⟩, hops⟩
              exact .handleTail (inferAtoms_sound h1) (inferAtom_sound h2) h3 hrc hrp hro
                ((Row.leBool_iff _ _).mp hre) ((Row.leBool_iff _ _).mp hrow)
                (checkHandlerOps_sound hops)
        | _ => simp only [h1, h2] at h; cases h
  | .raise op args =>
    simp only [checkTm] at h
    cases hop : ctx.op? op with
    | none => simp only [hop] at h; cases h
    | some opSig =>
      simp only [hop, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hterm, hmem⟩, hargs⟩
      exact .raise hop hterm (by simpa using hmem) (inferAtoms_sound hargs)
  | .perform op args body =>
    simp only [checkTm] at h
    cases hop : ctx.op? op with
    | none => simp only [hop] at h; cases h
    | some opSig =>
      simp only [hop] at h
      cases hres : opSig.resume with
      | none => simp only [hres] at h; cases h
      | some p =>
        rcases p with ⟨resTy, resUse⟩
        simp only [hres, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨hmem, hargs⟩, hbody⟩
        exact .perform hop hres (by simpa using hmem) (inferAtoms_sound hargs) (checkTm_sound hbody)
  | .label thunk body =>
    simp only [checkTm] at h
    cases ht : inferAtom Γ thunk with
    | none => simp only [ht] at h; cases h
    | some ty =>
      simp only [ht] at h
      cases ty with
      | fn ps τ' teff u ts =>
        match ps with
        | [.label rg τ] =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨rfl, hle⟩, hbody⟩
          exact .label (inferAtom_sound ht) ((Row.leBool_iff _ _).mp hle) (checkTm_sound hbody)
        | [] | _ :: _ :: _ | [.int] | [.unit] | [.data _] | [.fn ..] | [.ref ..] | [.refL ..] | [.never] =>
          simp only at h; cases h
      | _ => cases h
  | .labelTail thunk =>
    simp only [checkTm] at h
    cases ht : inferAtom Γ thunk with
    | none => simp only [ht] at h; cases h
    | some ty =>
      simp only [ht] at h
      cases ty with
      | fn ps τ' teff u ts =>
        match ps with
        | [.label rg τ] =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨rfl, rfl⟩, hle⟩
          exact .labelTail (inferAtom_sound ht) ((Row.leBool_iff _ _).mp hle)
        | [] | _ :: _ :: _ | [.int] | [.unit] | [.data _] | [.fn ..] | [.ref ..] | [.refL ..] | [.never] =>
          simp only at h; cases h
      | _ => cases h
  | .guard cleanup thunk body =>
    simp only [checkTm] at h
    cases hc : inferAtom Γ cleanup with
    | none => simp only [hc] at h; cases h
    | some cty =>
      cases cty with
      | fn cps cRet ceff cu cts =>
        cases cps with
        | cons _ _ => simp only [hc] at h; cases h
        | nil =>
          cases ceff with
          | cons _ _ => simp only [hc] at h; cases h
          | nil =>
            cases ht : inferAtom Γ thunk with
            | none => simp only [hc, ht] at h; cases h
            | some tty =>
              cases tty with
              | fn tps tRet teff tu tts =>
                cases tps with
                | cons _ _ => simp only [hc, ht] at h; cases h
                | nil =>
                  simp only [hc, ht, Bool.and_eq_true] at h
                  exact .guard (inferAtom_sound hc) (inferAtom_sound ht)
                    ((Row.leBool_iff _ _).mp h.1) (checkTm_sound h.2)
              | _ => simp only [hc, ht] at h; cases h
      | _ => simp only [hc] at h; cases h
  | .guardTail cleanup thunk =>
    simp only [checkTm] at h
    cases hc : inferAtom Γ cleanup with
    | none => simp only [hc] at h; cases h
    | some cty =>
      cases cty with
      | fn cps cRet ceff cu cts =>
        cases cps with
        | cons _ _ => simp only [hc] at h; cases h
        | nil =>
          cases ceff with
          | cons _ _ => simp only [hc] at h; cases h
          | nil =>
            cases ht : inferAtom Γ thunk with
            | none => simp only [hc, ht] at h; cases h
            | some tty =>
              cases tty with
              | fn tps tRet teff tu tts =>
                cases tps with
                | cons _ _ => simp only [hc, ht] at h; cases h
                | nil =>
                  simp only [hc, ht, Bool.and_eq_true, beq_iff_eq] at h
                  rcases h with ⟨rfl, hle⟩
                  exact .guardTail (inferAtom_sound hc) (inferAtom_sound ht) ((Row.leBool_iff _ _).mp hle)
              | _ => simp only [hc, ht] at h; cases h
      | _ => simp only [hc] at h; cases h
  | .cancel k body =>
    simp only [checkTm] at h
    cases hk : inferAtom Γ k with
    | none => simp only [hk] at h; cases h
    | some ty =>
      simp only [hk] at h
      cases ty with
      | fn _ _ keff _ _ =>
        simp only [Bool.and_eq_true] at h
        exact .cancel (inferAtom_sound hk) ((Row.leBool_iff _ _).mp h.1) (checkTm_sound h.2)
      | _ => cases h
  | .cell init thunk body =>
    simp only [checkTm] at h
    cases hi : inferAtom Γ init with
    | none => simp only [hi] at h; cases h
    | some tInit =>
      cases ht : inferAtom Γ thunk with
      | none => simp only [hi, ht] at h; cases h
      | some tty =>
        cases tty with
        | fn ps tRet teff u ts =>
          match ps with
          | [.ref true rg tInit'] =>
            simp only [hi, ht, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨⟨rfl, hle⟩, hbody⟩
            exact .cell (inferAtom_sound hi) (inferAtom_sound ht)
              ((Row.leBool_iff _ _).mp hle) (checkTm_sound hbody)
          | [] | _ :: _ :: _ | [.ref false _ _] | [.int] | [.unit] | [.data _] | [.fn ..] | [.refL ..] | [.label ..] | [.never] =>
            simp only [hi, ht] at h; cases h
        | _ => simp only [hi, ht] at h; cases h
  | .cellTail init thunk =>
    simp only [checkTm] at h
    cases hi : inferAtom Γ init with
    | none => simp only [hi] at h; cases h
    | some tInit =>
      cases ht : inferAtom Γ thunk with
      | none => simp only [hi, ht] at h; cases h
      | some tty =>
        cases tty with
        | fn ps tRet teff u ts =>
          match ps with
          | [.ref true rg tInit'] =>
            simp only [hi, ht, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨⟨rfl, rfl⟩, hle⟩
            exact .cellTail (inferAtom_sound hi) (inferAtom_sound ht) ((Row.leBool_iff _ _).mp hle)
          | [] | _ :: _ :: _ | [.ref false _ _] | [.int] | [.unit] | [.data _] | [.fn ..] | [.refL ..] | [.label ..] | [.never] =>
            simp only [hi, ht] at h; cases h
        | _ => simp only [hi, ht] at h; cases h
  | .lend uniq r thunk pre post body =>
    simp only [checkTm] at h
    cases hr : inferAtom Γ r with
    | none => simp only [hr] at h; cases h
    | some rty =>
      cases rty with
      | ref origUniq rg inner =>
        cases hpre : inferAtoms Γ pre with
        | none => simp only [hr, hpre] at h; cases h
        | some preTys =>
          cases hpost : inferAtoms Γ post with
          | none => simp only [hr, hpre, hpost] at h; cases h
          | some postTys =>
            cases ht : inferAtom Γ thunk with
            | none => simp only [hr, hpre, hpost, ht] at h; cases h
            | some tty =>
              cases tty with
              | fn ps tRet teff u ts =>
                simp only [hr, hpre, hpost, ht, Bool.and_eq_true] at h
                rcases h with ⟨⟨⟨hu, hps⟩, hle⟩, hbody⟩
                cases hdrop : ps.drop preTys.length with
                | nil => simp only [hdrop] at hps; cases hps
                | cons mid rest =>
                  cases mid with
                  | ref u' rg' inner' =>
                    simp only [hdrop, Bool.and_eq_true, beq_iff_eq] at hps
                    rcases hps with ⟨⟨⟨htake, rfl⟩, rfl⟩, rfl⟩
                    have hpsEq : ps = preTys ++ .ref u' rg' inner' :: rest := by
                      rw [← List.take_append_drop preTys.length ps, htake, hdrop]
                    have huniqImp : u' = true → origUniq = true := by
                      intro h'; subst h'; simpa using hu
                    have htOk : HasAtom Γ thunk (.fn (preTys ++ .ref u' rg' inner' :: rest) tRet teff u ts) := by
                      rw [← hpsEq]; exact inferAtom_sound ht
                    exact .lend (inferAtom_sound hr) huniqImp (inferAtoms_sound hpre)
                      (inferAtoms_sound hpost) htOk ((Row.leBool_iff _ _).mp hle) (checkTm_sound hbody)
                  | _ => simp only [hdrop] at hps; cases hps
              | _ => simp only [hr, hpre, hpost, ht] at h; cases h
      | _ => simp only [hr] at h; cases h
  | .mem op args body =>
    simp only [checkTm] at h
    cases hm : inferSafeMem ctx Γ op args with
    | none => simp only [hm] at h; cases h
    | some t => simp only [hm] at h; exact .mem (inferSafeMem_sound hm) (checkTm_sound h)
  | .case args clauses body =>
    simp only [checkTm] at h
    cases ha : inferAtoms Γ args with
    | none => simp only [ha] at h; cases h
    | some argTys =>
      simp only [ha] at h
      split at h
      · cases h
      · next hcov =>
        simp only [Bool.not_eq_true', Bool.and_eq_true] at h hcov
        have hcov' : coversBool ctx argTys clauses = true := by
          cases hc : coversBool ctx argTys clauses <;> simp_all
        exact .case (inferAtoms_sound ha) hcov' (checkCaseClauses_sound h.1) (checkTm_sound h.2)
  | .caseTail args clauses =>
    simp only [checkTm] at h
    cases ha : inferAtoms Γ args with
    | none => simp only [ha] at h; cases h
    | some argTys =>
      simp only [ha, Bool.and_eq_true] at h
      exact .caseTail (inferAtoms_sound ha) h.1 (checkCaseClauses_sound h.2)
  | .repeat retFn ops caps body =>
    simp only [checkTm] at h
    cases h1 : inferAtoms Γ caps with
    | none => simp only [h1] at h; cases h
    | some capTys =>
      cases h2 : ctx.fn? retFn with
      | none => simp only [h1, h2] at h; cases h
      | some retSig =>
        simp only [h1, h2] at h
        cases hp : retSig.params with
        | nil => simp only [hp] at h; cases h
        | cons bodyRet rest =>
          cases rest with
          | cons _ _ => simp only [hp] at h; cases h
          | nil =>
            simp only [hp, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨⟨⟨⟨hrc, hro⟩, hre⟩, hops⟩, hbody⟩
            have hrow : Row.le (Row.remove (eff ++ ops.map (·.1)) (ops.map (·.1))) eff := by
              intro op hop
              rw [Row.mem_remove, List.mem_append] at hop
              rcases hop with ⟨h1 | h2, hnot⟩
              · exact h1
              · exact absurd h2 hnot
            exact .repeat (inferAtoms_sound h1) h2 hrc hp hro
              ((Row.leBool_iff _ _).mp hre) hrow (checkHandlerOps_sound hops) (checkTm_sound hbody)
  | .host id args body =>
    simp only [checkTm] at h
    cases hh : inferSafeHost ctx Γ id args with
    | none => simp only [hh] at h; cases h
    | some t => simp only [hh] at h; exact .host (inferSafeHost_sound hh) (checkTm_sound h)
  | .cellL l init thunk body =>
    simp only [checkTm] at h
    cases hi : inferAtom Γ init with
    | none => simp only [hi] at h; cases h
    | some tInit =>
      cases ht : inferAtom Γ thunk with
      | none => simp only [hi, ht] at h; cases h
      | some tty =>
        cases tty with
        | fn ps tRet teff u ts =>
          match ps with
          | [.refL true rg lay' tInit'] =>
            simp only [hi, ht, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨⟨⟨⟨hcl, hlay⟩, rfl⟩, hle⟩, hbody⟩
            have hlayEq := (LayEq.eqb_iff _ _).mp hlay; subst hlayEq
            exact .cellL hcl (inferAtom_sound hi) (inferAtom_sound ht)
              ((Row.leBool_iff _ _).mp hle) (checkTm_sound hbody)
          | [] | _ :: _ :: _ | [.refL false _ _ _] | [.int] | [.unit] | [.data _] | [.fn ..] | [.ref ..] | [.label ..] | [.never] =>
            simp only [hi, ht] at h; cases h
        | _ => simp only [hi, ht] at h; cases h
  | .cellTailL l init thunk =>
    simp only [checkTm] at h
    cases hi : inferAtom Γ init with
    | none => simp only [hi] at h; cases h
    | some tInit =>
      cases ht : inferAtom Γ thunk with
      | none => simp only [hi, ht] at h; cases h
      | some tty =>
        cases tty with
        | fn ps tRet teff u ts =>
          match ps with
          | [.refL true rg lay' tInit'] =>
            simp only [hi, ht, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨⟨⟨⟨hcl, hlay⟩, rfl⟩, rfl⟩, hle⟩
            have hlayEq := (LayEq.eqb_iff _ _).mp hlay; subst hlayEq
            exact .cellTailL hcl (inferAtom_sound hi) (inferAtom_sound ht) ((Row.leBool_iff _ _).mp hle)
          | [] | _ :: _ :: _ | [.refL false _ _ _] | [.int] | [.unit] | [.data _] | [.fn ..] | [.ref ..] | [.label ..] | [.never] =>
            simp only [hi, ht] at h; cases h
        | _ => simp only [hi, ht] at h; cases h
termination_by sizeOf tm

theorem checkCaseClauses_sound {ctx : Ctx} {Γ : TEnv} {argTys : List FTy}
    {clauses : List Clause} {ret : FTy} {eff : Row}
    (h : checkCaseClauses ctx Γ argTys clauses ret eff = true) :
    HasCaseClauses ctx Γ argTys clauses ret eff := by
  match clauses with
  | [] => exact .nil
  | ⟨pats, cbody, _, _, _⟩ :: cs =>
    simp only [checkCaseClauses] at h
    cases hp : checkPats ctx pats argTys with
    | none => simp only [hp] at h; cases h
    | some bs =>
      simp only [hp, Bool.and_eq_true] at h
      exact .cons (checkPats_sound hp) (checkTm_sound h.1) (checkCaseClauses_sound h.2)
termination_by sizeOf clauses

end

theorem checkFnClauses_sound {ctx : Ctx} {sig : FnSig} :
    ∀ {clauses : List Clause},
      checkFnClauses ctx sig clauses = true → HasFnClauses ctx sig clauses
  | [], _ => .nil
  | c :: cs, h => by
    simp only [checkFnClauses] at h
    cases hp : checkPats ctx c.pats sig.params with
    | none => rw [hp] at h; cases h
    | some bs =>
      rw [hp] at h
      simp only [Bool.and_eq_true] at h
      exact .cons (checkPats_sound hp) (checkTm_sound h.1) (checkFnClauses_sound h.2)

theorem checkFn_sound {ctx : Ctx} {F : Core.Fn} {sig : FnSig}
    (h : checkFn ctx F sig = true) : HasFn ctx F sig := by
  simp only [checkFn, Bool.and_eq_true] at h
  exact ⟨h.1, checkFnClauses_sound h.2⟩

theorem checkDrops_sound {ctx : Ctx} :
    ∀ {drops : List (Nat × Nat)},
      checkDrops ctx drops = true →
      ∀ fn d, (fn, d) ∈ drops →
        ∃ fsig dsig,
          ctx.fn? fn = some fsig ∧ ctx.fn? d = some dsig ∧
          dsig.params = fsig.caps ∧ dsig.caps = [] ∧ dsig.ret = .unit ∧ dsig.eff = []
  | [], _, _, _, h => nomatch h
  | (fn0, d0) :: rest, h, fn, d, hmem => by
    simp only [checkDrops, Bool.and_eq_true] at h
    cases hmem with
    | head =>
      rcases h with ⟨h1, _⟩
      cases hf : ctx.fn? fn0 with
      | none => simp only [hf] at h1; cases h1
      | some fsig =>
        cases hd : ctx.fn? d0 with
        | none => simp only [hf, hd] at h1; cases h1
        | some dsig =>
          simp only [hf, hd, Bool.and_eq_true, beq_iff_eq] at h1
          rcases h1 with ⟨⟨⟨hp, hc⟩, hr⟩, he⟩
          exact ⟨fsig, dsig, rfl, rfl, hp, hc, hr, he⟩
    | tail _ hmem' => exact checkDrops_sound h.2 fn d hmem'

/-- Soundness of the executable Core validator `checkProgram`. -/
theorem checkProgram_sound {ctx : Ctx} {p : Core.Program}
    (h : checkProgram ctx p = true) : ProgramOk ctx p := by
  simp only [checkProgram, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hctx, hlen⟩, hfns⟩, hdrops⟩, hmain⟩
  refine ⟨checkCtx_sound hctx, hlen, ?_, checkDrops_sound hdrops, checkTm_sound hmain⟩
  intro i hi hi'
  have h1 := hfns i (List.mem_range.mpr hi)
  simp only [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi'] at h1
  exact checkFn_sound h1

/-- End-to-end Phase 1 Theorem:
    Any `Core.Program` accepted by the executable validator `checkProgram` (with `ctx.mainEff = []`)
    satisfies multi-step `core_init_safety`. -/
theorem checked_core_safety {ctx : Ctx} {p : Core.Program} {n : Nat}
    (hcheck : checkProgram ctx p = true) (hmainEff : ctx.mainEff = []) (hn : n < memBase) :
    (∃ k < n, ∃ sBad SBad,
        Machine.run (Core.step p) k (Core.init p) = .next sBad ∧ StateOk ctx SBad sBad ∧ Fault p sBad) ∨
    match Machine.run (Core.step p) n (Core.init p) with
    | .next s' => ∃ S', StateOk ctx S' s'
    | .halt v => ∃ S', HasVal ctx S' v ctx.mainRet
    | .stuck => False :=
  core_init_safety (checkProgram_sound hcheck) hmainEff hn

/-- End-to-end Phase 1 IO Theorem:
    Any `Core.Program` (including safe `Tm.host` I/O ops `0`, `1`, `21`, `22`) accepted by
    `checkProgram` (with `ctx.mainEff = []`) satisfies multi-step `coreIO_init_safety`
    without ever faulting on `Tm.host`. -/
theorem checked_coreIO_safety {ctx : Ctx} {p : Core.Program} {input : List Int} {n : Nat}
    (hcheck : checkProgram ctx p = true) (hmainEff : ctx.mainEff = []) (hn : n < memBase) :
    (∃ k < n, ∃ cBad SBad,
        Machine.run (Core.stepIO p) k (Core.initIO p input) = .next cBad ∧
        StateOk ctx SBad cBad.state ∧ FaultIO p cBad.state) ∨
    match Machine.run (Core.stepIO p) n (Core.initIO p input) with
    | .next c' => ∃ S', StateOk ctx S' c'.state
    | .halt res => ∃ S', HasVal ctx S' res.value ctx.mainRet
    | .stuck => False :=
  coreIO_init_safety (checkProgram_sound hcheck) hmainEff hn

end Glorious.Formal
