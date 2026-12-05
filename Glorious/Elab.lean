module

public import Glorious.Elab.Base

/-!
# Elaboration: surface syntax to Core

Resolves names, converts closures to closed functions with explicit captures,
names every intermediate result, and lowers handler arms and label scopes to
the Core forms. This pass is not proved; Core is where meaning starts.

Braces are always callables, and a clause takes exactly one argument. One
rule is directed by types, which the checker supplies: a block written without
parameters takes an argument if one is expected of it, and lets it go
(`elabGiven`).

What the checker shares with this pass is in `Glorious/Elab/Base.lean`.
-/

public section

namespace Glorious.Elab

open Syntax

/-! ## The body being elaborated -/

/-- Nodes made in the body being elaborated. -/
def ebuild {α : Type} (act : Flat.Build α) : M α :=
  modifyGet fun s =>
    let (a, b) := act.run s.body
    (a, { s with body := b })

def epush (n : Flat.FExpr) : M Flat.ExprId := ebuild (Flat.pushExpr n)
def epushS (n : Flat.FStmt) : M Flat.StmtId := ebuild (Flat.pushStmt n)
def epushC (c : Flat.FClause) : M Flat.ClauseId := ebuild (Flat.pushClause c)
/-- A new local of the body being elaborated, shown as `text`. -/
def enewLocal (text : String) : M Ident := ebuild (modifyGet (·.newLocal text))

/-- `act` elaborated with another body (a constant's), the one being
elaborated after as it was. -/
def withElabBody {α : Type} (b : Flat.Body) (act : M α) : M α := do
  let (before, own) := ((← get).body, (← get).ownBody)
  modify fun s => { s with body := b, ownBody := false }
  try
    let r ← act
    modify fun s => { s with body := before, ownBody := own }
    pure r
  catch e =>
    modify fun s => { s with body := before, ownBody := own }
    throw e

mutual

/-- A Core pattern and the names it binds, in binder order. -/
partial def toCorePat : Pattern → M (Core.Pat × List Ident)
  | .wild _ => pure (.wild, [])
  | .marked m _ => throw s!"`{m.shown}` in a pattern the checker passed; this is a compiler defect"
  | .int n => pure (.int n, [])
  | .tuple args => do
    let (ps, names) ← toCorePats args
    pure (.ctor 0 ps, names)
  | .var (.loc i) => pure (.bind, [.loc i])
  | .var n => do
    let x := ((← read).names.global? n).getD ""
    match ← resolveCtor x none with
    | some info =>
      if info.arity == 0 then pure (.ctor info.tag [], [])
      else throw s!"constructor `{x}` takes {info.arity} arguments"
    | none =>
      match ((← read).names.idOf n).bind ((← read).aliases[·]?) with
      | some (b, e) => do toCorePat (← liftExcept (b.exprToPat (← read).names e))
      | none => pure (.bind, [n])
  -- A scalar is the integer it is held as.
  | .scalar _ n => pure (.int n, [])
  | .ctor xn q args => do
    let x := ((← read).names.global? xn).getD ""
    match ← resolveCtor x q with
    | some info =>
      if info.arity != args.length then
        throw s!"constructor `{x}` takes {info.arity} arguments, but the pattern has {args.length}"
      let (ps, names) ← toCorePats args
      pure (.ctor info.tag ps, names)
    | none => throw s!"unknown constructor `{x}` in a pattern"
  -- `[a, b, c]`: what builds an array of so many elements.
  | .array args none => do
    let (ps, names) ← toCorePats args
    pure (.ctor (fixedBase + args.length) ps, names)
  | .array _ (some _) => throw "an array pattern with `..` the checker passed; this is a compiler defect"

partial def toCorePats : List Pattern → M (List Core.Pat × List Ident)
  | [] => pure ([], [])
  | p :: ps => do
    let (cp, names) ← toCorePat p
    let (cps, rest) ← toCorePats ps
    pure (cp :: cps, names ++ rest)

end

/-- What a name in an expression refers to. -/
inductive Head where
  | local (a : Atom)
  /-- A mutable variable: its cell. -/
  | cell (c : Atom)
  | fn (idx : Nat)
  | ctor (info : CtorInfo)
  | op (info : OpInfo)
  | prim (p : Prim) (arity : Nat)
  /-- What an `is` found: the values, together. -/
  | pack
  | host (id : Nat) (arity : Nat)
  | cancel
  | replace
  | swap
  | overwrite
  | readOut
  | transmute
  /-- A constant: its body and its value's place there. -/
  | const (b : Flat.Body) (e : Flat.ExprId)

def resolveName (scope : Scope) (asked : Option String) (name : Ident) : M Head := do
  -- (`%prelude`: the prelude's function, whatever is named the same here.)
  let qual := if asked == some "%prelude" then none else asked
  if asked.isNone then
    match lookupVar scope name with
    | some (false, _, a) => return .local a
    | some (true, _, c) => return .cell c
    | none => pure ()
  let g ← read
  let some i := g.names.idOf name | throw s!"unknown name `{← shown name}`"
  let x := g.names.textOf i
  if let some info ← resolveCtor x qual then return .ctor info
  if let some info := g.ops[i]? then
    if let some q := qual then
      unless q == info.owner do throw s!"`{x}` is not an operation of `{q}`"
    return .op info
  -- (A spread whose length the copier did not find: its function in the
  -- prelude only stands for the one written out for a length,
  -- `spreadItem`.)
  if (spreadKind x).isSome && (← fnAt i).isNone then
    throw s!"a list of values is spread here (`{x}`) whose length is not known when the program is compiled"
  if let some idx ← fnAt i then return .fn idx
  if let some (p, n) := primAt[i]? then return .prim p n
  if (g.names.packOf? x).isSome then return .pack
  if let some (id, n) := hostAt[i]? then return .host id n
  if name.is Known.foreignCall then return .host 2 0
  if name.is Known.staticBytes then return .host 19 0
  if name.is Known.cancel then return .cancel
  if name.is Known.replace then return .replace
  if name.is Known.swap then return .swap
  if name.is Known.overwrite then return .overwrite
  if name.is Known.readOut then return .readOut
  if name.is Known.transmute then return .transmute
  if let some (b, e) := g.aliases[i]? then return .const b e
  throw s!"unknown name `{x}`"

/-! ## Expressions -/

/-- The local `a` is made for the expression `e`, of the body's own: its
type is the checker's of `e` (`Builder.nodes`). -/
def noteNode (a : Atom) (e : Flat.ExprId) : M Unit := do
  if let .var i := a then
    if (← get).ownBody then
      modify fun s => { s with b := { s.b with nodes := s.b.nodes.push (i, s.body.idOf e) } }

/-- Is the expression the name `y`? -/
def isName (y : Ident) : Flat.FExpr → Bool
  | .name none x => x == y
  | _ => false

/-- `useLocal` of what a callable made here captures, each by its name:
one made anew where it is captured known by the expression it is first
named by there (`find`), as the checker typed it. -/
def useCaptured (scope : Scope) (captures : List Key) (find : Ident → Option Flat.ExprId) : M (List Atom) :=
  (captures.filterMap fun y => (scope.lookup y).map (y, ·)).mapM fun (y, a) => do
    let a' ← useLocal a
    match a, a' with
    | .var i, .var j => if i != j then if let some e := find y.x then noteNode a' e
    | _, _ => pure ()
    pure a'

/-- Is the expression a `tail` call? -/
def isTailCall (b : Flat.Body) (e : Flat.ExprId) : Bool :=
  match b.expr e with
  | .tailCall .. => true
  | _ => false

/-- Does a block end with a `tail` call of its own, written as its last
statement (not in a callable)? -/
def endsInTail (b : Flat.Body) (body : List Flat.StmtId) : Bool :=
  match body.getLast? with
  | some s =>
    match b.stmt (b.unlocated s) with
    | .expr e => isTailCall b e
    | _ => false
  | none => false

/-- Has a block a `defer` of the program's own among its statements (one
the parser placed; the elaborator's own cleanups are not, `untraitStmts`)? -/
def writesDefer (b : Flat.Body) (body : List Flat.StmtId) : Bool :=
  body.any fun s => match b.stmt s with
    | .located _ _ inner => match b.stmt inner with
      | .defer _ => true
      | _ => false
    | _ => false

/-- Is the expression a callable written where it is, under the marks the
front end puts on one? -/
partial def writtenCallable (b : Flat.Body) (e : Flat.ExprId) : Bool :=
  match b.expr e with
  | .closure .. => true
  | .call _ f args =>
    match b.mark? f, args.toList with
    | some .destroyed, c :: _ | some .ascribe, c :: _ | some .inst, c :: _
    | some .move, [c] | some .copied, [c] => writtenCallable b c
    | _, _ => false
  | _ => false

mutual

partial def elabExpr (scope : Scope) (tailPos : Bool) (e0 : Flat.ExprId) : M Atom := do
  let before := (← get).b.depth
  let a ← elabExprAt scope tailPos e0
  -- (The local made for the expression, of the body's own.)
  -- (Not a `tail` call given back to the guard around it, `elabGuarded`:
  -- what it gives is not the call's value.)
  if let .var i := a then
    if before ≤ i && !(isTailCall (← get).body e0 && (← get).tailPack) then noteNode a e0
  pure a

partial def elabExprAt (scope : Scope) (tailPos : Bool) (e0 : Flat.ExprId) : M Atom := do
  let b := (← get).body
  match b.expr e0 with
  | .int n =>
    -- What holds an integer holds 128 bits; a literal's own type was asked
    -- of it where it was read.
    if -170141183460469231731687303715884105728 ≤ n ∧ n ≤ 170141183460469231731687303715884105727
    then pure (.int n)
    else throw s!"integer literal `{n}` does not fit in 128 bits"
  | .name q x => do
    match ← resolveName scope q x with
    | .local a => useLocal a
    | .cell c => emit (.mem .load [c])
    | .fn idx => emit (.let_ (.closure idx []))
    | .ctor info =>
      if info.arity == 0 then emit (.let_ (.construct info.tag []))
      else throw s!"constructor `{← shown x}` takes {info.arity} arguments"
    | .op _ => throw s!"operation `{← shown x}` must be called"
    | .prim _ _ => throw s!"intrinsic `{← shown x}` must be called"
    | .pack => throw "what an `is` found is built where it is found"
    | .host _ _ => throw s!"host operation `{← shown x}` must be called"
    | .cancel => throw "`cancel` must be applied to a resumption"
    | .replace => throw "`replace` must be called"
    | .swap => throw "`swap` must be called"
    | .overwrite => throw "`overwrite` must be called"
    | .readOut => throw "`read_out` must be called"
    | .transmute => throw "`transmute` must be called"
    | .const b e =>
      -- (A whole number written with a scalar type, `const N: usize = 5;`:
      -- of that type, as `5usize` is, `Specialize.scalarBody`.)
      if let .call _ f #[v, ty] := b.expr e then
        if b.isMark f .ascribe then
          if let (.int n, .name t []) := (b.expr v, b.typeWritten ty) then
            if let some (some bits) := Syntax.scalars.lookup t then
              -- (128 bits without a sign held as the same bits with one.)
              let n := if bits == -128 && n ≥ 170141183460469231731687303715884105728
                then n - 340282366920938463463374607431768211456 else n
              return ← emit (.let_ (.prim (.cast bits true) [.int n]))
      -- (Each use its own nodes, as the checker read it.)
      let (cb, ce) := Flat.ofExpr (.copy b e)
      withElabBody cb (elabExpr [] false ce)
  | .label l =>
    match scope.lookup ⟨Flat.Body.labelName l, false⟩ with
    | some a => pure a
    | none => throw s!"unknown label `{← shown l}`"
  | .tuple args => do
    let atoms ← args.toList.mapM (elabExpr scope false)
    emit (.let_ (.construct 0 atoms))
  | .proj e idx => do
    match ← elabExpr scope false e with
    | .var i => emit (.let_ (.place ⟨i, [idx]⟩))
    | .int _ => throw "an integer has no fields"
  | .call _ f args => do
    -- A value written with its type is the value: the type was the checker's.
    match b.mark? f, args with
    | some .ascribe, #[value, _] | some .inst, #[value, _] | some .move, #[value] | some .copied, #[value] | some .refilled, #[value] | some .receiver, #[value] | some .is_, #[value]
    -- (A float written without a suffix, where the checker did not make it
    -- an `f32`: the `f64`.)
    | some .float, #[value] | some .float, #[value, _] =>
      return ← elabExpr scope tailPos value
    -- A callable with what destroys what it captured if it is let go.
    | some .destroyed, #[c, d] =>
      if let (.closure _ clauses, .closure _ #[dc]) := (b.expr c, b.expr d) then
        let ⟨dps, destroy⟩ := b.clause dc
        if dps.isEmpty then
          let a ← elabClosure scope clauses destroy.toList
          noteNode a c
          return a
    | _, _ => pure ()
    -- (A callable given to it is left with it where it is this activation's
    -- last, `St.argsLast`.)
    withTailScopes (fun s => { s with argsLast := tailPos }) (elabCall scope false f args)
  | .tailCall _ f args => do
    unless tailPos do throw "`tail` call is not in tail position"
    if let some why := (← get).noTail <|> (← get).heldTail <|> (← get).deferTail then
      throw s!"`tail` cannot be used here: {why}"
    withTailScopes (fun s => { s with argsLast := false }) (elabCall scope true f args)
  | .closure _ clauses => elabClosure scope clauses
  | .handle subject arms => elabHandle scope tailPos subject arms
  | .mark m => throw s!"`{m.shown}` is the compiler's mark of a call, not a value"
  | .type _ => throw "a type written among expressions is no value"
  | .labelScope l body => do
    -- (The parser's block of a field called, `(s.f)(..)`, which only keeps
    -- it from being read as a dot call: its statements here. Its value is
    -- the callee, read where it is, and through a reference lent, not
    -- given: a scope's value would be one the caller has of its own,
    -- `Native.releaseOf`.)
    let b := (← get).body
    if (← shown l) == "@%paren" && !(b.fvStmts [] body.toList).contains (Flat.Body.labelName l) then
      return ← elabStmts scope tailPos body.toList
    -- (Its body is left with this activation where it is the last.)
    let thunk ← withTailScopes (fun s => { s with tailArg := tailPos })
      (elabClosure scope #[← epushC ⟨[.var (Flat.Body.labelName l)], body⟩])
    if tailPos then
      terminate (.labelTail thunk)
      pure (.int 0)
    else emit (.label thunk)
  | .ref uniq x =>
    match lookupVar scope x with
    | some (true, _, c) => pure c
    -- (One the checker let through holds a `&mut` reference: borrowed
    -- through, it is that reference.)
    | some (false, _, _) =>
      if uniq then elabExpr scope false (← epush (.name none x))
      else throw s!"`{← shown x}` is not a mutable variable, so it cannot be borrowed"
    | none => throw s!"unknown name `{← shown x}`"
  -- A reference borrowed from a reference is, to the machine, that reference.
  | .reborrow _ e => elabExpr scope false e
  | .refField _ _ x _ _ =>
    throw s!"a borrow of a field of `{← shown x}` is elaborated only after the program is checked"
  | .fieldOf id e name =>
    -- A field by number needs no checker to be found.
    match name.part? with
    | some n => elabExpr scope tailPos (← epush (.proj e n))
    | none => throw s!"the field `{← shown name}` is found by the checker: the program is elaborated only after it (read {id})"
  | .deref e => do
    let p ← elabExpr scope false e
    emit (.mem .load [p])

/-- The arguments of a call. A block written without parameters, where a
callable taking one argument is expected, takes that argument. `leaves`:
the call is its activation's last, so a callable written as an argument is
left with it (`St.tailArg`). -/
partial def elabArgs (scope : Scope) (args : Array Flat.ExprId) (gives : Nat → Bool := fun _ => false)
    (leaves : Bool := false) : M (List Atom) := do
  let blocks := (← read).blocks
  (args.toList.zip (List.range args.size)).mapM fun (a, i) => do
    let b := (← get).body
    withTailScopes (fun s => { s with argsLast := false, tailArg := leaves && writtenCallable b a }) do
    match b.plainBlock a with
    | some (_, body) =>
      -- (Of a checked program, the checker wrote it so where it does,
      -- `Elab.givenBody`.)
      let given := blocks.isNone && gives i
      if given then elabGiven scope body.toList else elabExpr scope false a
    | none => elabExpr scope false a

partial def elabApply (scope : Scope) (isTail : Bool) (callee : Atom) (args : Array Flat.ExprId)
    (gives : Nat → Bool := fun _ => false) : M Atom := do
  if isTail && (← get).tailPack then return ← packTail scope (some callee) none args gives
  let atoms ← elabArgs scope args gives (!isTail && (← get).argsLast)
  if isTail then
    terminate (.tail callee atoms)
    pure (.int 0)
  else emit (.call callee atoms)

/-- A `tail` call ending the body a `defer` guards, given back to the guard
(`elabGuarded`): its callee and arguments computed and given back as one
tuple, the callee first unless it is the function `named` (with its node),
which the guard makes again. -/
partial def packTail (scope : Scope) (callee : Option Atom) (named : Option (Nat × Flat.ExprId))
    (args : Array Flat.ExprId) (gives : Nat → Bool) : M Atom := do
  let atoms ← elabArgs scope args gives
  modify fun s => { s with tailPacked := some (named, atoms.length) }
  emit (.let_ (.construct 0 (callee.toList ++ atoms)))

partial def elabCall (scope : Scope) (isTail : Bool) (f : Flat.ExprId) (args : Array Flat.ExprId) : M Atom := do
  let b := (← get).body
  -- Whether what a reference points to was built by a constructor, at a
  -- path of field numbers: the cell is asked, and nothing is read out of it.
  -- What the clauses of a callable that binds by reference ask of the values:
  -- the checker's to read, and nothing to do.
  if b.mark? f == some .shapes then
    return ← emit (.let_ (.construct 0 []))
  if let (some mark, r :: rest) := (b.mark? f, args.toList) then
    let rest := rest.map b.expr
    -- A reference to a field of what a reference points to: the reference,
    -- one field further in at each step.
    if mark == .focus then
      let mut at_ ← elabExpr scope false r
      -- A step into one of a type's several constructors is followed by the
      -- constructor's name.
      for (step, next) in rest.zip (rest.drop 1 ++ [Flat.FExpr.int 0]) do
        if let .int i := step then
          match next with
          | .name q cn =>
            let c := ((← read).names.global? cn).getD ""
            match ← resolveCtor c q with
            | some info => at_ ← emit (.mem .focus [at_, .int i, .int (info.tag : Int)])
            | none => throw s!"`{c}` is not a constructor"
          | _ => at_ ← emit (.mem .focus [at_, .int i])
      return at_
    if mark == .ctorIs then
      let cell ← elabExpr scope false r
      let path := rest.dropLast.filterMap fun
        | .int n => some (Atom.int n)
        | _ => none
      let tag ← match rest.getLast? with
        | some (.name q cn) =>
          let c := ((← read).names.global? cn).getD ""
          match ← resolveCtor c q with
          | some info => pure (info.tag : Int)
          | none => throw s!"`{c}` is not a constructor"
        | _ => throw "a test of a constructor names the constructor"
      let found ← emit (.mem .tag (cell :: path))
      return ← emit (.let_ (.prim (.int .eq 64) [found, .int tag]))
  match b.expr f with
  | .name q name =>
    let x ← shown name
    match ← resolveName scope q name with
    | .local a => do
      let callee ← useLocal a
      -- (A callable literal called by its name: of the type the name has
      -- there, which the checker may have found at one of several.)
      if let .var i := a then
        if ((← get).b.literals.lookup i).isSome then noteNode callee f
      elabApply scope isTail callee args
    | .cell c => do
      let callee ← emit (.mem .load [c])
      elabApply scope isTail callee args
    | .fn idx => do
      let gives := match ((← read).names.idOf name).bind ((← read).bodies[·]?) with
        | some fb => givesOne fb
        | none => fun _ => false
      if isTail && (← get).tailPack then return ← packTail scope none (some (idx, f)) args gives
      let callee ← emit (.let_ (.closure idx []))
      noteNode callee f
      elabApply scope isTail callee args gives
    | .ctor info => do
      if isTail then throw s!"`tail` applies to calls, not to the constructor `{x}`"
      if info.arity != args.size then
        throw s!"constructor `{x}` takes {info.arity} arguments, but is given {args.size}"
      let atoms ← elabArgs scope args
      emit (.let_ (.construct info.tag atoms))
    | .op info => do
      if isTail then throw s!"`tail` applies to calls, not to the operation `{x}`"
      if info.arity != args.size then
        throw s!"operation `{x}` takes {info.arity} arguments, but is given {args.size}"
      let atoms ← elabArgs scope args
      if info.terminal then
        terminate (.raise info.id atoms)
        pure (.int 0)
      else emit (.perform info.id atoms)
    | .prim p n => do
      if isTail then throw s!"`tail` applies to calls, not to the intrinsic `{x}`"
      -- (A `[T; N]` is its elements, built as one constructor's fields.)
      if x == "fixed_make" then
        let atoms ← elabArgs scope args
        return ← emit (.let_ (.construct (fixedBase + atoms.length) atoms))
      if n != args.size then
        throw s!"intrinsic `{x}` takes {n} arguments, but is given {args.size}"
      let atoms ← elabArgs scope args
      if x == "fixed_at" then
        -- (A place in a `[T; N]`: `-1` says so.)
        match atoms with
        | [r, i] =>
          let at_ ← match i with
            | .int _ => emit (.let_ (.atom i))
            | _ => pure i
          emit (.mem .focus [r, at_, .int (-1)])
        | _ => throw "intrinsic `fixed_at` takes 2 arguments"
      else if x == "fixed_len_at" then
        -- (The constructor that builds a `[T; N]` is the first of them and
        -- `N`.)
        let built ← emit (.mem .tag atoms)
        emit (.let_ (.prim (.int .sub 64) [built, .int fixedBase]))
      else emit (.let_ (.prim p atoms))
    | .pack => do
      let atoms ← elabArgs scope args
      emit (.let_ (.construct 0 atoms))
    | .host id n => do
      if isTail then throw s!"`tail` applies to calls, not to the host operation `{x}`"
      if n != args.size && id != 2 && id != 19 then
        throw s!"host operation `{x}` takes {n} arguments, but is given {args.size}"
      -- (`c_callback(f, n)` of an `extern "C" fn` `f` that takes whole
      -- numbers and addresses: what C gives is given to `f$c_entry`, which
      -- gives it to `f` as `f` takes it, `Parser.parseExternFn`.)
      if id == 5 then
        let g ← read
        let entry ← match args[0]?.map b.expr with
          | some (.name none y) =>
            if (lookupVar scope y).isSome then pure none else
            match g.names.idOf y with
            | some i => match g.names.ids[g.names.textOf i ++ "$c_entry"]? with
              | some j => fnAt j
              | none => pure none
            | none => pure none
          | _ => pure none
        if let some e := entry then
          let f ← emit (.let_ (.closure e []))
          let rest ← elabArgs scope (args.extract 1 args.size)
          return ← emit (.host 5 (f :: rest))
        -- (One that takes or gives a float or a struct by value: natively its
        -- bridge; on the Rust VM, refused where it is given, `99`.)
        let native := match args[0]?.map b.expr with
          | some (.name none y) =>
            if (lookupVar scope y).isSome then false else
            match g.names.idOf y with
            | some i => (g.names.ids[g.names.textOf i ++ "$c_native"]?).isSome
            | none => false
          | _ => false
        if native then
          match ← elabArgs scope args with
          | f :: _ => return ← emit (.host 5 [f, .int 99])
          | [] => pure ()
      let atoms ← elabArgs scope args
      -- What is unsafe is outside what Core's rules are about.
      -- (Memory by address is the machine's, not the host's.)
      -- (Bytes the program has from its start, written out: put in its
      -- static blocks once it is elaborated, `Core.Program.internStatics`.)
      if id == 19 then
        unless atoms.all (fun a => match a with | .int b => 0 ≤ b && b < 256 | _ => false) do
          throw "`static_bytes` takes the bytes, each written out"
        return ← emit (.mem .staticAt atoms)
      match memOfHost id with
      | some .addressOf =>
        let tag := (((← read).ctors[Known.ptrMut.glob?.getD 0]?).map (·.tag)).getD 0
        emit (.mem .addressOf (atoms ++ [.int tag]))
      | some .deref =>
        -- (With the pointer type's constructor, for the type it points to.)
        let tag := (((← read).ctors[Known.ptrMut.glob?.getD 0]?).map (·.tag)).getD 0
        emit (.mem .deref (atoms ++ [.int tag]))
      | some op => emit (.mem op atoms)
      | none => emit (.host id atoms)
    | .cancel => do
      if isTail then throw "`tail` applies to calls, not to `cancel`"
      match args.toList with
      | [_] => do
        match ← elabArgs scope args with
        | [atom] => emit (.cancel atom)
        | _ => throw "`cancel` takes exactly one resumption"
      | _ => throw "`cancel` takes exactly one resumption"
    | .replace => do
      -- Take the value out of a cell and put another in its place.
      if isTail then throw "`tail` applies to calls, not to `replace`"
      match args.toList with
      | [_, _] => do
        match ← elabArgs scope args with
        | [cell, new] =>
          emit (.mem .swap [cell, new])
        | _ => throw "`replace` takes a reference and a value"
      | _ => throw "`replace` takes a reference and a value"
    | .swap => do
      -- What two references point to, exchanged: the second is read, put
      -- where the first points, and what was there put where it was read.
      if isTail then throw "`tail` applies to calls, not to `swap`"
      match ← elabArgs scope args with
      | [first, second] =>
        let held ← emit (.mem .load [second])
        let was ← emit (.mem .swap [first, held])
        emit (.mem .store [second, was])
      | _ => throw "`swap` takes two references"
    | .overwrite => do
      -- A value put where a reference points, what was there neither read
      -- nor given back.
      if isTail then throw "`tail` applies to calls, not to `overwrite`"
      match ← elabArgs scope args with
      | [target, value] => emit (.mem .store [target, value])
      | _ => throw "`overwrite` takes a reference and a value"
    | .readOut => do
      -- What a reference points to, read out and left there as it is.
      if isTail then throw "`tail` applies to calls, not to `read_out`"
      match ← elabArgs scope args with
      | [target] => emit (.mem .load [target])
      | _ => throw "`read_out` takes a reference"
    | .transmute => do
      -- The value as it is: only its type is another.
      if isTail then throw "`tail` applies to calls, not to `transmute`"
      match ← elabArgs scope args with
      | [a] => emit (.host 14 [a])
      | _ => throw "`transmute` takes one value"
    | .const b e => do
      let (cb, ce) := Flat.ofExpr (.copy b e)
      let callee ← withElabBody cb (elabExpr [] false ce)
      elabApply scope isTail callee args
  | _ => do
    let callee ← elabExpr scope false f
    elabApply scope isTail callee args

/-- Statements in sequence; the value is that of the last expression, or unit. -/
partial def elabStmts (scope : Scope) (tailPos : Bool) : List Flat.StmtId → M Atom
  | [] => emit (.let_ (.construct 0 []))
  | s0 :: rest => do
  let b := (← get).body
  match b.stmt s0 with
  | .located _ _ _ => do
    -- A borrow given a name is made where it is first used.
    let sunk := sinkBorrows b (s0 :: rest)
    match sunk with
    | first :: rest =>
      match b.stmt first with
      | .located line col s =>
        modify fun st => { st with pos := (line, col), at_ := (line, col) }
        -- (A `defer` written in the program is placed; the elaborator's own,
        -- a value's cleanup, `untraitStmts`, is not.)
        let go := match b.stmt s with
          | .defer e => elabDefer scope tailPos e rest true
          | _ => elabStmts scope tailPos (s :: rest)
        tryCatchThe Syntax.Said go fun e => throwThe Syntax.Said (e.at (some ⟨line, col⟩))
      | _ => elabStmts scope tailPos sunk
    | [] => elabStmts scope tailPos sunk
  | .expr e => do
    match b.mark? e, rest with
    -- Where `unsafe { .. }` begins: nothing to do.
    | some .unsafe_, [] | some .observed, [] => emit (.let_ (.construct 0 []))
    | some .unsafe_, rest | some .observed, rest => elabStmts scope tailPos rest
    | _, [] => elabExpr scope tailPos e
    | _, rest => do
      let _ ← elabExpr scope false e
      elabStmts scope tailPos rest
  | .let_ pat value => do
    let a ← elabExpr scope false value
    let scope ← bindLet scope pat a
    elabStmts scope tailPos rest
  | .letMut x value => do
    let a ← elabExpr scope false value
    -- The rest of the block runs in the scope of the variable's cell, which is
    -- released however the block is left. It is given the cell as its argument.
    -- A `tail` call written directly in it would leave the cell's scope behind
    -- on every iteration, so it is refused.
    let xs ← shown x
    let why := s!"`{xs}` is released after the call returns"
    let captures := captureNames scope (b.fvStmts [x] rest)
    -- (A callable given to the last call in it is left with the cell, which
    -- is passed over, `St.deferHere`.)
    let s0 ← get
    let here := if tailPos then s0.deferHere <|> s0.deferTail else none
    let body ← mkClause captures [Key.pat { x, cell := true }]
      (fun sc => withTailScopes (fun s => { s with deferHere := here })
        (withNoTail (some why) (elabStmts sc true rest))) scope
    let idx ← addFn ⟨[body]⟩ s!"the scope of `{xs}` in `{(← get).owner}`"
    let captured ← useCaptured scope captures fun y => rest.findSome? (b.findStmt (isName y))
    let thunk ← emit (.let_ (.closure idx captured))
    if tailPos then
      terminate (.cellTail a thunk)
      pure (.int 0)
    else emit (.cell a thunk)
  | .assign target value => do
    -- What is assigned through a reference is computed first, and then the
    -- place it goes: a borrow the place is reached by need not last while
    -- the value is worked out, which may read the variable it is of.
    if let .deref _ := b.expr target then
      let atomic := match b.expr value with
        | .name none _ => true
        | .int _ => true
        | _ => false
      unless atomic do
        let held ← enewLocal "%assigned"
        let first ← epushS (.let_ (.var held) value)
        let then_ ← epushS (.assign target (← epush (.name none held)))
        return ← elabStmts scope tailPos (first :: then_ :: rest)
    let cell ← match b.expr target with
      | .name none x =>
        match lookupVar scope x with
        | some (true, _, c) => pure c
        | some (false, _, _) => throw s!"`{← shown x}` is not a mutable variable"
        | none => throw s!"unknown name `{← shown x}`"
      | .deref e => elabExpr scope false e
      | _ => throw "only a mutable variable or `*reference` can be assigned"
    let a ← elabExpr scope false value
    let _ ← emit (.mem .store [cell, a])
    elabStmts scope tailPos rest
  | .defer e => elabDefer scope tailPos e rest false

/-- `defer e;` and the rest of its block: the rest runs under a guard whose
cleanup is `e`. `written`: the program's own `defer`, not the cleanup of a
value the elaborator makes (`untraitStmts`). -/
partial def elabDefer (scope : Scope) (tailPos : Bool) (e : Flat.ExprId) (rest : List Flat.StmtId)
    (written : Bool) : M Atom := do
  let st ← epushS (.expr e)
  let cleanup ← elabClosure scope #[← epushC ⟨[], #[st]⟩]
  elabGuarded scope tailPos cleanup rest "a `defer` runs after the call returns" written

/-- Run the rest of a block under a guard. A rest that ends with a `tail`
call of its own, the guard the activation's last, leaves the guard with it
(§12.2): the rest gives back the callee and arguments, computed
(`packTail`), the guard's cleanup runs as the rest ends, and the call is
made after it; under another guard that does the same, it is given back on
to that one. Anywhere else in that rest a `tail` call written directly would
leave the guard behind on every iteration, so it is refused; and so is one
in a callable given to a call that is the rest's last, where the guard is
the program's own (`written`): that `tail` would leave the guard too
(`St.deferTail`). -/
partial def elabGuarded (scope : Scope) (tailPos : Bool) (cleanup : Atom) (rest : List Flat.StmtId)
    (why : String) (written : Bool := false) : M Atom := do
  let captures := captureNames scope ((← get).body.fvStmts [] rest)
  let s0 ← get
  let here := (if written then some "it is in a callable given to a function, and a `defer` around that call runs after the call returns" else none)
    <|> (if tailPos then s0.deferHere <|> s0.deferTail else none)
  let pack := tailPos && endsInTail s0.body rest
  -- (The `tail` call so made is this activation's: held to what it says of
  -- one, a cell's, the `defer` around a callable it is.)
  let held := s0.noTail <|> s0.deferTail
  modify fun s => { s with tailPacked := none }
  let body ← mkClause captures [] (fun sc =>
    withTailScopes (fun s => { s with deferHere := here, tailPack := pack })
      (withNoTail (if pack then held else some why) (elabStmts sc true rest))) scope
  let packed := (← get).tailPacked
  modify fun s => { s with tailPacked := s0.tailPacked }
  let idx ← addFn ⟨[body]⟩ s!"a guarded block in `{(← get).owner}`"
  let b := (← get).body
  let captured ← useCaptured scope captures fun y => rest.findSome? (b.findStmt (isName y))
  let thunk ← emit (.let_ (.closure idx captured))
  match pack, packed with
  | true, some (named, n) =>
    let r ← emit (.guard cleanup thunk)
    -- (Given on to the guard around this one, which ends its rest.)
    if (← get).tailPack then
      modify fun s => { s with tailPacked := some (named, n) }
      return r
    let .var t := r | throw "a guard's result is no local; this is a compiler defect"
    let (callee, first) ← match named with
      | some (idx, node) => do
        let f ← emit (.let_ (.closure idx []))
        noteNode f node
        pure (f, 0)
      | none => do pure (← emit (.let_ (.place ⟨t, [0]⟩)), 1)
    let args ← (List.range n).mapM fun k => emit (.let_ (.place ⟨t, [k + first]⟩))
    terminate (.tail callee args)
    pure (.int 0)
  | _, _ =>
    if tailPos then
      terminate (.guardTail cleanup thunk)
      pure (.int 0)
    else emit (.guard cleanup thunk)

/-- Bind an irrefutable pattern to a value. -/
partial def bindLet (scope : Scope) (pat : Pattern) (a : Atom) : M Scope := do
  match pat with
  | .wild _ => pure scope
  | .var x =>
    if ← isBinder x then
      nameLocal a x
      pure (({ x }, a) :: scope)
    else throw s!"`{← shown x}` is a constant; a `let` pattern must not be able to fail"
  | _ =>
    match a with
    | .var i => destructure scope pat i []
    | .int _ => throw "an integer cannot be destructured"

/-- Bind the variables of an irrefutable pattern to fields of local `i`. -/
partial def destructure (scope : Scope) (pat : Pattern) (i : Nat) (path : List Nat) : M Scope := do
  match pat with
  | .wild _ => pure scope
  | .int _ | .scalar .. => throw "a `let` pattern must not be able to fail"
  | .marked m _ => throw s!"`{m.shown}` in a pattern the checker passed; this is a compiler defect"
  | .var x =>
    if ← isBinder x then
      let a ← emit (.let_ (.place ⟨i, path⟩))
      nameLocal a x
      pure (({ x }, a) :: scope)
    else throw s!"`{← shown x}` is a constant; a `let` pattern must not be able to fail"
  | .tuple args => destructureAll scope args i path 0
  | .ctor xn q args =>
    let x := ((← read).names.global? xn).getD ""
    match ← resolveCtor x q with
    | some info =>
      if !info.single then
        throw s!"`{x}` is not the only constructor of `{info.owner}`; use a pattern callable"
      if info.arity != args.length then
        throw s!"constructor `{x}` takes {info.arity} arguments, but the pattern has {args.length}"
      destructureAll scope args i path 0
    | none => throw s!"unknown constructor `{x}` in a pattern"
  | .array args none => destructureAll scope args i path 0
  | .array _ (some _) => throw "an array pattern with `..` the checker passed; this is a compiler defect"

partial def destructureAll (scope : Scope) (pats : List Pattern) (i : Nat) (path : List Nat)
    (k : Nat) : M Scope := do
  match pats with
  | [] => pure scope
  | p :: ps =>
    let scope ← destructure scope p i (path ++ [k])
    destructureAll scope ps i path (k + 1)

/--
One Core clause. Its body runs in `arguments ++ captures ++ pattern bindings`.
A parameter that is a plain variable is the argument itself.
-/
partial def mkClause (captures : List Key) (pats : List Pattern) (body : Scope → M Atom)
    (outer : Scope := []) : M Core.Clause := do
  -- (A capture that is a callable literal capturing nothing, in `outer`:
  -- a literal in the body too, built again where its name is used, so that
  -- it can be used at several types there as well.)
  let outerLits := (← get).b.literals
  let lits := captures.zipIdx.filterMap fun (y, k) => match outer.lookup y with
    | some (.var i) => match outerLits.lookup i with
      | some (idx, []) => some (pats.length + k, idx, ([] : List Atom))
      | _ => none
    | _ => none
  let mut corePats : Array Core.Pat := #[]
  let mut params : Scope := []
  let mut binders : List Key := []
  let mut i := 0
  for p in pats do
    let simple ← match p with
      | .var x => isBinder x
      | .marked .mutBind [.var _] => pure true
      | _ => pure false
    match p, simple with
    | .var x, true =>
      corePats := corePats.push .wild
      params := ({ x }, .var i) :: params
    -- (The cell of a mutable variable, `Key.pat`.)
    | .marked .mutBind [.var x], _ =>
      corePats := corePats.push .wild
      params := ({ x, cell := true }, .var i) :: params
    | _, _ =>
      let (cp, names) ← toCorePat p
      corePats := corePats.push cp
      binders := binders ++ names.map ({ x := · })
    i := i + 1
  let bindBase := pats.length + captures.length
  let scope := (indexed binders bindBase).reverse ++ params ++ indexed captures pats.length
  -- (Where it is written: where its arguments are made, for the debugger.)
  let outerAt := (← get).at_
  let (tm, spots) ← withBuilder (bindBase + binders.length) do
    modify fun s => { s with b := { s.b with literals := lits } }
    for (k, a) in scope do nameLocal a k.x k.cell
    -- A callable's own body may end in a `tail` call, whatever surrounds it;
    -- one given to the last call of an activation is left with it, and
    -- receives what that activation says of the `tail` (`St.deferTail`).
    let s ← get
    let received := if s.tailArg then s.deferHere <|> s.deferTail else none
    let r ← withTailScopes (fun s => { s with deferTail := received, deferHere := none, argsLast := false, tailArg := false, tailPack := false })
      (withNoTail none (body scope))
    let tm ← finish r
    let s ← get
    modify fun s => { s with clauseNodes := s.clauseNodes.push s.b.nodes, at_ := outerAt }
    let last := if s.b.done.isSome then s.b.doneAt else s.at_
    pure (tm, ({ owner := s.owner, names := s.b.names
                 at_ := Array.replicate (bindBase + binders.length) outerAt ++ s.b.spots.push last } : Core.Spots))
  pure { pats := corePats.toList, body := tm, spots }

/-- A callable literal: a new closed function and a closure over its captures. -/
partial def elabClosure (scope : Scope) (clauses : Array Flat.ClauseId)
    (destroy : List Flat.StmtId := []) : M Atom := do
  let b := (← get).body
  let arities := clauses.toList.map fun c => (b.clause c).pats.length
  match arities with
  | [] => throw "a callable needs at least one clause"
  | n :: rest =>
    unless rest.all (· == n) do
      throw "the clauses of a callable take different numbers of arguments"
  -- (What destroys the captures may need what the function was given to
  -- know how: the callable captures that too.)
  let captures := captureNames scope (b.fvClauses clauses ++ b.fvStmts [] destroy)
  let coreClauses ← clauses.toList.mapM fun c =>
    let ⟨pats, body⟩ := b.clause c
    mkClause captures pats (fun sc => elabStmts sc true body.toList) scope
  let idx ← addFn ⟨coreClauses⟩ s!"a callable in `{(← get).owner}`"
  -- The function that destroys a closure of it: given what the closure
  -- captured, in order, as its arguments.
  unless destroy.isEmpty do
    let clause ← mkClause [] (captures.map Key.pat) fun sc => elabStmts sc true destroy
    let d ← addFn ⟨[clause]⟩ s!"what destroys a callable in `{(← get).owner}`"
    modify fun s => { s with drops := (idx, d) :: s.drops }
  -- Capturing a name is a use of it, like any other.
  let captured ← useCaptured scope captures fun y => clauses.toList.findSome? (b.findClause (isName y))
  bindLiteral idx captured

/-- Build a closure and remember it as the literal it is. -/
partial def bindLiteral (idx : Nat) (captured : List Atom) : M Atom := do
  let a ← emit (.let_ (.closure idx captured))
  if let .var i := a then
    modify fun s =>
      { s with b := { s.b with literals := (i, idx, captured) :: s.b.literals, unused := i :: s.b.unused } }
  pure a

/-- A block that takes an argument it does not name: the argument is let go. -/
partial def elabGiven (scope : Scope) (body : List Flat.StmtId) : M Atom := do
  elabClosure scope #[← epushC ⟨[.wild false], body.toArray⟩]

/--
`handle subject { arms }`. The subject becomes a callable run under the handler.
Arms whose head names an operation serve that operation; the others are
completion clauses. An arm for a resumptive operation either binds the
resumption as an extra final pattern, or omits it and resumes with its value.
Unless one of an operation's arms matches every payload, its function ends with
a clause that performs the operation again outside the handler, so a payload no
arm matches is forwarded; the operation must then be handled outside as well.
In tail position the handler keeps no caller frame.
-/
partial def elabHandle (scope : Scope) (tailPos : Bool) (subject : Flat.ExprId) (arms : Array Flat.ClauseId) :
    M Atom := do
  let g ← read
  let st ← epushS (.expr subject)
  -- (A `tail` call ending the computation would not leave the handler: it
  -- stays to serve the call and take what it gives, so it is refused.)
  let thunk ← withHeldTail "the computation a handler runs cannot hand its place on: the handler stays, to serve it and take what it gives"
    (elabClosure scope #[← epushC ⟨[], #[st]⟩])
  if let .var i := thunk then
    if (← get).ownBody then
      modify fun s => { s with b := { s.b with nodes := s.b.nodes.push (i, Flat.thunkNode (s.body.idOf subject)) } }
  let b := (← get).body
  let captures := captureNames scope (b.fvClauses arms)
  let mut completions : Array (Pattern × List Flat.StmtId) := #[]
  let mut opArms : Array (OpInfo × List Pattern × List Flat.StmtId) := #[]
  let mut opNames : List (Nat × String) := []
  for arm in arms do
    let ⟨pats, body⟩ := b.clause arm
    let body := body.toList
    match pats with
    | [.ctor xn q ps] =>
      let x := (g.names.global? xn).getD ""
      match (g.names.idOf xn).bind (g.ops[·]?) with
      | some info =>
        if let some owner := q then
          unless owner == info.owner do throw s!"`{x}` is not an operation of `{owner}`"
        opArms := opArms.push (info, ps, body)
        opNames := (info.id, x) :: opNames
      | none => completions := completions.push (.ctor xn q ps, body)
    | [p] => completions := completions.push (p, body)
    | _ => throw "a handler arm has exactly one head pattern"
  let identity : List Core.Clause := [{ pats := [.wild], body := .ret (.var 0) }]
  let retClauses ←
    if completions.isEmpty then pure identity
    else completions.toList.mapM fun (p, body) =>
      mkClause captures [p] (fun sc => elabStmts sc true body) scope
  let owner := (← get).owner
  let retIdx ← addFn ⟨retClauses⟩ s!"the completion clauses of a handler in `{owner}`"
  let mut table : Array (Nat × Nat) := #[]
  for id in (opArms.toList.map (·.1.id)).eraseDups do
    let mine := opArms.toList.filter (·.1.id == id)
    match mine with
    | [] => pure ()
    | (info, _, _) :: _ =>
      let n := info.arity
      let clauses ← mine.mapM fun (_, ps, body) => do
        if info.terminal then
          unless ps.length == n do
            throw s!"an arm for a terminal operation with {n} arguments has {ps.length} patterns"
          mkClause captures ps (fun sc => elabStmts sc true body) scope
        else if ps.length == n + 1 then
          -- An arm that does not use its resumption gives it up first: the
          -- computation it suspended is left as an exit would leave it, and
          -- its cleanups run. Otherwise it would simply be forgotten.
          -- (What destroys it where the arm is done, written by the
          -- elaborator, is not a use: giving it up first does that.)
          let hookOf := fun (k : Ident) (s : Flat.StmtId) =>
            let call := fun (e : Flat.ExprId) => match b.expr e with
              | .call id _ args => id == dropCallId && args.any (fun a => b.fvExpr [] a == [k])
              | _ => false
            match b.stmt (b.unlocated s) with
            | .defer e | .expr e => call e
            | _ => false
          let (unused, body) := match ps.getLast? with
            | some (.wild _) => (true, body)
            | some (.var k) =>
              let real := body.filter (!hookOf k ·)
              if (b.fvStmts [] real).contains k then (false, body) else (true, real)
            | _ => (false, body)
          if unused then
            mkClause captures ps (fun sc => do
              let _ ← emit (.cancel (.var n))
              elabStmts sc true body)
          else mkClause captures ps (fun sc => elabStmts sc true body) scope
        else if ps.length == n then
          mkClause captures (ps ++ [.wild false]) (fun sc => do
            let r ← elabStmts sc false body
            terminate (.tail (.var n) [r])
            pure (.int 0))
        else
          throw s!"an arm for an operation with {n} arguments has {ps.length} patterns"
      let payload := (List.range n).map Atom.var
      let forward : Core.Clause :=
        if info.terminal then { pats := List.replicate n .wild, body := .raise info.id payload }
        else { pats := List.replicate (n + 1) .wild
               body := .perform info.id payload (.tail (.var n) [.var (n + 1 + captures.length)]) }
      let opName := (opNames.lookup id).getD "an operation"
      -- With an arm that cannot fail the forwarding clause would never run, and
      -- it would still make the function need the operation from outside.
      let covered ← mine.anyM fun (_, ps, _) => ps.allM irrefutable
      let idx ← addFn ⟨if covered then clauses else clauses ++ [forward]⟩
        s!"the handler arm for `{opName}` in `{owner}`"
      table := table.push (id, idx)
  let caps ← useCaptured scope captures fun y => arms.toList.findSome? (b.findClause (isName y))
  if tailPos then
    terminate (.handleTail retIdx table.toList caps thunk)
    pure (.int 0)
  else emit (.handle retIdx table.toList caps thunk)

end

/-! ## Programs -/

structure Output where
  program : Core.Program
  /-- Constructor names by tag, for printing values. Tag 0 is the tuple. -/
  ctorNames : Array String
  /-- A description of each function, for diagnostics. -/
  fnNames : Array String
  /-- Operation names by identity, for diagnostics. -/
  opNames : Array String
  /-- What elaborating each top-level function made, where `kept` was given:
  for the next compile (`ElabKept`). -/
  made : ElabJobs := {}
  /-- Of each function, the top-level function whose body its expressions
  are of, and of each clause the locals made for them. -/
  fnNodes : Std.HashMap Nat (String × List (Array (Nat × Nat))) := {}
  /-- The functions that work out a constant (`Flat.Body.comptime`), by
  their numbers: which, and whether it is a copy made for the
  implementations it is given (`Syntax.NameInfo.copyOf`). -/
  consts : Std.HashMap Nat (Syntax.ConstOf × Bool) := {}
  /-- Of each constructor, by its tag (`ctorNames`): its type's name and its
  fields' names, where they have them (`ctorTypesOf`): what the debugger is
  told of a value (`Native.Debug`). -/
  ctorTypes : Array (String × List String) := #[]

/-! ## Traits

A function given implementations, of the bounds of its type parameters or of
how they are destroyed, is written out for each set of them it is given,
from `main` on (as Rust and Zig copy a generic function for each use): no
implementation is a value when the program runs. `UntraitM` writes a
function for the implementations its bounds are (`env`, by their numbers in
the pool of those known, `Copies`): a call of a trait's function is a call
of the implementation's, and a call of a function given implementations a
call of its copy for them (`askCopy`), each asked as it is written. -/

/-- A body being written out for the implementations its function is given,
with the copies asked. -/
abbrev UntraitM := StateT Flat.Body (StateM Copies)

instance : MonadLift Flat.Build UntraitM where
  monadLift x := fun b => pure (x.run b)

/-- An implementation's number, of those the function written out is given
(`env`) or known (`TraitInfo.knownOf`); none where it is given none. -/
partial def resolveDict (tr : TraitInfo) (env : Array Nat) (d : DictE) : StateM Copies (Option Nat) := do
  if let some n := tr.knownOf[addrOf d]? then return some n
  match d with
  | .param k => pure env[k]?
  | .impl fn subs =>
    let mut ids : Array Nat := #[]
    for s in subs do
      let some n ← resolveDict tr env s | return none
      ids := ids.push n
    let n ← internId fn ids.toList
    if let some ts := tr.dictTypes[addrOf d]? then
      match (← get).types[n]? with
      | some had => if had != ts then modify fun c => { c with types := c.types.insert n [] }
      | none => modify fun c => { c with types := c.types.insert n ts }
    pure (some n)

/-- The call `call` of a function given the implementations `ids`: of its
copy for them, once it is known which function it is of
(`Copies.calls`). -/
def copyAt (call : Nat) (ids : List Nat) : StateM Copies Unit :=
  unless ids.isEmpty do modify fun c => { c with calls := c.calls.push (call, ids) }

/-- The function an implementation gives for the trait's function `idx`, at
what its conditions are met by: called by name, or (at the call `call`, or
asked now where none) its copy for those. -/
def methodOf (tr : TraitInfo) (env : Array Nat) (d : DictE) (idx : Nat) (call : Option Nat := none) :
    StateM Copies (Option Syntax.FnName) := do
  let some n ← resolveDict tr env d | return none
  let some (dictFn, subs) := (← get).byId[n]? | return none
  let some (fn, _) := (tr.implsAt[dictFn]?).bind (·.methods[idx]?) | return none
  if subs.isEmpty then return some fn
  match call with
  | some c => copyAt c subs; pure (some fn)
  | none => some <$> askCopy fn subs true

/-- The function `g` at the call `call`, given the implementations `ds`:
itself, or its copy for them (`copyAt`). -/
def copyFor (tr : TraitInfo) (env : Array Nat) (call : Nat) (g : Syntax.FnName) (ds : List DictE) : StateM Copies Syntax.FnName := do
  let mut ids : Array Nat := #[]
  for d in ds do
    let some n ← resolveDict tr env d | return g
    ids := ids.push n
  -- (A list of values spread, `Prelude`'s `spread_split`, `spread_cons`
  -- and `spread_snoc`: written out for its length, known from how the list
  -- has `Spread`: one implementation for each of its parts.)
  if let some kind := spreadKind g.name then
    for i in ids do
      if let some n := spreadLength tr.implsAt (← get).byId i 4096 then
        return ← modifyGet fun c =>
          let names := c.names
          let c := { c with names := .taken }
          let (names, name) := names.internFn s!"{g.name} of {n}"
          (name, { c with names, spreads := c.spreads.insert name (kind, n) })
  copyAt call ids.toList
  pure g

/-- Is there a `tail` call in statements, at any depth? -/
def tailsStmts (b : Flat.Body) (body : List Flat.StmtId) : Bool :=
  body.any (b.anyStmt fun | .tailCall .. => true | _ => false)

/-- Does the implementation of destroying numbered `n` do nothing: no
`Drop` of its own and no part that has something to destroy, nor a callable
(given up by `cancel`)? (A type met again within itself is kept in a box,
which is freed.) -/
partial def destroysNothing (tr : TraitInfo) (n : Nat) (visiting : List Nat := []) : StateM Copies Bool := do
  if visiting.contains n then return false
  if let some b := (← get).nothing[n]? then return b
  let some (dictFn, subs) := (← get).byId[n]? | return false
  let some D := tr.destroysAt[dictFn]? | return false
  let mut nothing := D.hook.isNone && D.head != .callable
  if nothing then
    for (_, parts) in D.ctors do
      for part in parts do
        if let some d := part then
          if nothing then
            nothing ← match ← resolveDict tr subs.toArray d with
              | some m => destroysNothing tr m (n :: visiting)
              | none => pure false
  if visiting.isEmpty then modify fun c => { c with nothing := c.nothing.insert n nothing }
  pure nothing

/-- Does destroying a value of a type so destroyed do nothing? -/
def nothingToDestroy (tr : TraitInfo) (env : Array Nat) (d : DictE) : StateM Copies Bool := do
  match ← resolveDict tr env d with
  | some n => destroysNothing tr n
  | none => pure false

/-- The call that destroys a value, given how its type is destroyed: the
type's function, for how its parameters are destroyed. -/
def destroyCall (tr : TraitInfo) (env : Array Nat) (d : DictE) (value : Flat.Gen.Expr) : StateM Copies Flat.Gen.Expr := do
  match ← methodOf tr env d 0 with
  | some fn =>
    -- (A callable is given up where it is.)
    if some fn == tr.names.fn? (Syntax.implFnName Syntax.destroyTrait .callable Syntax.destroyFn) then
      pure (.call dropCallId (.name none Known.cancel) [value])
    else pure (.call dropCallId (.name none fn.ident) [value])
  | none => pure (.call dropCallId (.name none Known.undestroyed) [value])

/-- The call that destroys what the local `x` holds, if `site` is a place
where that happens and its type has something to destroy. -/
def dropHook (tr : TraitInfo) (env : Array Nat) (site : DropSite) (x : Ident) : StateM Copies (Option Flat.Gen.Expr) := do
  match (tr.dropsAt[site]?).bind fun id => tr.dictsAt[id]? with
  | some [d] =>
    if ← nothingToDestroy tr env d then return none
    -- (A part of a name's value that nothing reads: that part.)
    some <$> destroyCall tr env d (match site.name with
      | .part _ i => .proj (.name none x) i
      | _ => .name none x)
  | _ => pure none

/-- The cleanups of the parts of a name's value that are never read, where
the name is bound at a place. -/
def partHooks (tr : TraitInfo) (env : Array Nat) (owner : Syntax.FnName) (pos : Nat × Nat) (x : Ident) :
    StateM Copies (List Flat.Gen.Expr) :=
  ((tr.partsAt[(owner, pos.1, pos.2, x)]?).getD #[]).toList.filterMapM (dropHook tr env · x)

/-- The functions that destroy values of one type `D`, for how its parameters
are destroyed (`env`): the one that does it, given the value, and the ones
it calls of its own, each called for the same (`askCopy`), as `names` says
each is called. The type's own `Drop` runs first, if it has one, and then
each field that has something to destroy, the last declared first. (Each
body's locals by their numbers: `%value` the first, `%n` or `%held` the
second, a constructor's parts from there.) -/
def destroyersOf (tr : TraitInfo) (D : Destroy) (env : Array Nat) (names : String → Syntax.FnName) :
    StateM Copies (List Item) := do
  let unit := Flat.Gen.Expr.tuple []
  let name := fun (x : String) => Flat.Gen.Expr.name none (tr.names.ident x)
  let own := fun (x : String) => Flat.Gen.Expr.name none (names x).ident
  let value : Ident := .loc 0
  let second : Ident := .loc 1
  let local_ := fun (x : Ident) => Flat.Gen.Expr.name none x
  let method := Syntax.implFnName Syntax.destroyTrait D.head Syntax.destroyFn
  let blank := [(none : Option TypeExpr)]
  -- A `[T; N]`: its elements one by one, from the last.
  if let (true, [(_, [some element])]) := (D.array, D.ctors) then
    let from_ := Syntax.destroyFromName D.head
    let before := Flat.Gen.Expr.call dropCallId (name "int_sub") [local_ second, .int 1]
    let length := Flat.Gen.Expr.call dropCallId (name "fixed_len") [local_ value]
    let one ← destroyCall tr env element (.call dropCallId (name "fixed_get") [local_ value, before])
    return [Item.fnOf (names method).name blank none
        [.mk [.var value] [.expr (.call dropCallId (own from_) [local_ value, length])]] #["%value"],
      Item.fnOf (names from_).name (blank ++ [none]) none
        [.mk [.wild false, .int 0] [.expr unit],
          .mk [.var value, .var second]
            [.expr one, .expr (.tailCall dropCallId (own from_) [local_ value, before])]] #["%value", "%n"]]
  let mut clauses : List Flat.Gen.Clause := []
  let mut partNames : Array String := #[]
  for (ctor, parts) in D.ctors do
    let xs := (List.range parts.length).map fun k => Ident.loc (partNames.size + k)
    partNames := partNames ++ ((List.range parts.length).map fun k => s!"%part{k}").toArray
    let pats := (xs.zip parts).map fun (x, part) =>
      if part.isSome then Pattern.var x else Pattern.wild false
    let mut calls : List Flat.Gen.Stmt := []
    for (x, part) in (xs.zip parts).reverse do
      if let some d := part then
        unless ← nothingToDestroy tr env d do calls := calls ++ [.expr (← destroyCall tr env d (local_ x))]
    clauses := clauses ++ [Flat.Gen.Clause.mk [if ctor.isEmpty then .tuple pats else .ctor (tr.names.ident ctor) none pats] (calls ++ [.expr unit])]
  -- A type with nothing inside it to look at: nothing to do.
  if clauses.isEmpty then clauses := [Flat.Gen.Clause.mk [.wild false] [.expr unit]]
  -- A callable is destroyed by giving it up: a closure of a function that
  -- says how it is destroyed then destroys what it captured.
  if D.head == .callable then
    clauses := [Flat.Gen.Clause.mk [.var value] [.expr (.call 0 (name "cancel") [local_ value])]]
    partNames := #["%value"]
  let inner := D.ctors.any fun (_, parts) => parts.any (·.isSome)
  match D.hook with
  | some d =>
    let hook ← match ← methodOf tr env d 0 with
      | some fn => pure fn.ident
      | none => pure Known.undestroyed
    let fields := Syntax.destroyFieldsName D.head
    pure ([Item.fnOf (names method).name blank none
        [.mk [.var value]
          ([.letMut second (local_ value), .expr (.call dropCallId (.name none hook) [.ref true second])]
            ++ (if inner then [.expr (.call dropCallId (own fields) [local_ second])]
                else [.expr unit]))] #["%value", "%held"]]
      ++ (if inner then [Item.fnOf (names fields).name blank none clauses partNames] else []))
  | none => pure [Item.fnOf (names method).name blank none clauses partNames]

mutual

/-- Patterns with each `_` whose number `named` picks given a local of its
own: the `_` numbered in the order they are read, from `k`. Gives the
number after the last, and each local made with its `_`'s number. -/
partial def nameWilds (named : Nat → Bool) : List Pattern → Nat →
    Flat.Build (List Pattern × Nat × List (Ident × Nat))
  | [], k => pure ([], k, [])
  | p :: rest, k => do
    let (p, k, w) ← nameWild named p k
    let (rest, k, w') ← nameWilds named rest k
    pure (p :: rest, k, w ++ w')

partial def nameWild (named : Nat → Bool) : Pattern → Nat → Flat.Build (Pattern × Nat × List (Ident × Nat))
  | .wild w, k => do
    if !named k then return (.wild w, k + 1, [])
    let x ← modifyGet (·.newLocal s!"%wild{k}")
    pure (.var x, k + 1, [(x, k)])
  | .tuple ps, k => do
    let (ps, k, w) ← nameWilds named ps k
    pure (.tuple ps, k, w)
  | .ctor c q ps, k => do
    let (ps, k, w) ← nameWilds named ps k
    pure (.ctor c q ps, k, w)
  | .array ps rest, k => do
    let (ps, k, w) ← nameWilds named ps k
    pure (.array ps rest, k, w)
  | p, k => pure (p, k, [])

end

/-- Does `e` read `x`'s value, or a part of it with something to destroy
(`taken`): what `markMoves` marks? (Through a mark that gives its value as it
is, `%move(x)`.) -/
partial def readsMoved (b : Flat.Body) (x : Ident) (taken : Nat → Bool) (e : Flat.ExprId) : Bool :=
  match b.expr e with
  | .name none y => y == x
  | .proj e' _ | .fieldOf _ e' _ => b.bare? e' == some x && taken (b.idOf e)
  | .call _ f args =>
    match b.mark? f, args.toList with
    | some .move, [v] | some .ascribe, [v, _] | some .inst, [v, _] => readsMoved b x taken v
    | _, _ => false
  | _ => false

/-- Does computing `e` run nothing, and give the same whenever it is
computed: a number, a label, a callable literal, a function's or a
constructor's name, or a name no statement makes a variable (`cells`)? -/
def inertPart (b : Flat.Body) (cells : List Ident) (e : Flat.ExprId) : Bool :=
  match b.expr e with
  | .int _ | .label _ | .closure .. | .name (some _) _ => true
  | .name none y => !cells.contains y
  | _ => false

/-- Every use of a variable's value marked: the flag is set, and then the
value read. So is each read of a part of it with something to destroy
(`SiteName.taken`, `taken`), which takes it out and lets go of the rest.
Read as a part of a call or a tuple with a part after it that may not come
back (an operation raised, a label applied), the value is still the
variable's till they are all computed: those that run something are
computed first, each held in a local, and the flag set just before the call
(`cells`: the names of the body's variables, which a part may assign). -/
def markMoves (x flag : Ident) (taken : Nat → Bool) (cells : List Ident) : Flat.FRewrite where
  onExpr go b e :=
    let parts? : Option (Array Flat.ExprId × (Array Flat.ExprId → Flat.FExpr)) := match b.expr e with
      | .call id f args => some (#[f] ++ args, fun ps => .call id ps[0]! (ps.extract 1 ps.size))
      | .tuple es => some (es, .tuple)
      | _ => none
    let held? := parts?.bind fun (parts, mk) =>
      match parts.toList.findIdx? (readsMoved b x taken) with
      | some i => if (parts.extract (i + 1) parts.size).all (inertPart b cells) then none else some (parts, mk)
      | none => none
    match held? with
    | some (parts, mk) => some do
      let mut held : Array Flat.StmtId := #[]
      let mut out : Array Flat.ExprId := #[]
      for p in parts do
        if readsMoved b x taken p then out := out.push p
        else if inertPart b cells p then out := out.push (← go.ex p)
        else
          let v ← go.ex p
          let t ← modifyGet fun (bb : Flat.Body) => bb.newLocal "%part"
          held := held.push (← Flat.pushStmt (.let_ (.var t) v))
          out := out.push (← Flat.pushExpr (.name none t))
      let set ← Flat.pushStmt (.assign (← Flat.pushExpr (.name none flag)) (← Flat.pushExpr (.int 1)))
      let whole ← modifyGet fun (bb : Flat.Body) => bb.add (mk out) (some (b.idOf e))
      let last ← Flat.pushStmt (.expr whole)
      Flat.pushExpr (.labelScope (.text "%block") (held ++ #[set, last]))
    | none =>
    match b.expr e with
    | .name none y =>
      if y == x then some (Flat.Gen.Expr.labelScope (.text "%block")
        [.assign (.name none flag) (.int 1), .expr (.name none x)]).run
      else none
    | .proj e' _ | .fieldOf _ e' _ =>
      if b.placeRoot e' != some x then none
      -- (`x.a.b`: the part read of `x` is `x.a`.)
      else if b.bare? e' != some x then none
      else if !taken (b.idOf e) then some (pure e)
      else some (do
        let flag ← Flat.pushExpr (.name none flag)
        let set ← Flat.pushStmt (.assign flag (← Flat.pushExpr (.int 1)))
        let read ← Flat.pushStmt (.expr e)
        Flat.pushExpr (.labelScope (.text "%block") #[set, read]))
    | _ => none
  onStmt go b s :=
    match b.stmt s with
    | .assign target e => some (do Flat.pushStmt (.assign target (← go.ex e)))
    | _ => none

/-- Where the checker says a name's value is given away on some path and not
on another (`SiteName.given`, at `pos`): `rest` with a flag of its own
before it, set wherever the value is used (`markMoves`), and what destroys
the value where its block is left if the flag is not set, as Rust's drop
flags do. None where it is not so. -/
def flagged (tr : TraitInfo) (env : Array Nat) (owner : Syntax.FnName) (pos : Nat × Nat) (x : Ident)
    (rest : List Flat.StmtId) : UntraitM (Option (List Flat.StmtId)) := do
  let some [d] := (tr.dropsAt[(⟨owner, pos.1, pos.2, .given x, false⟩ : DropSite)]?).bind
      fun id => tr.dictsAt[id]? | return none
  if ← (nothingToDestroy tr env d : StateM Copies _) then return none
  let flag ← modifyGet fun (b : Flat.Body) => b.newLocal s!"%moved:{b.shown x}"
  let destroy ← (destroyCall tr env d (.name none x) : StateM Copies _)
  let unless_moved := Flat.Gen.Expr.call 0 (.closure 0
    [.mk [.int 0] [.expr destroy],
     .mk [.wild false] [.expr (.tuple [])]]) [.name none flag]
  let taken := fun (node : Nat) => tr.dropsAt.contains (takenSite owner node x)
  let cells := (← get).stmts.toList.filterMap fun
    | .letMut y _ => some y
    | _ => none
  let marked ← rest.mapM fun s => ((markMoves x flag taken cells).st s : Flat.Build Flat.StmtId)
  let hook ← Flat.pushStmt (.defer (← unless_moved.run))
  pure (some ((← Flat.pushStmt (.letMut flag (← Flat.pushExpr (.int 0)))) :: hook :: marked))

open Flat in
/-- The rest of a block that hands its place on with `tail`, with what
destroys the block's values (`hooks`) put in where the block's cleanup
runs: after every statement but the last; and where the last is the `tail`
call itself, after what the call is made of is computed, each part that is
not a name, a number, a label or a callable literal held in a local first,
just before the call (§12.2: the callee and arguments, then the cleanup,
then the transfer). -/
partial def beforeTail (hooks : List StmtId) : List StmtId → Build (List StmtId)
  | [] => pure hooks
  | [s] => do
    match (← get).stmt s with
    | .located line col inner =>
      let ss ← beforeTail hooks [inner]
      ss.mapM fun s => pushStmt (.located line col s)
    | .expr e =>
      let b ← get
      match b.expr e with
      | .tailCall id f args =>
        let mut held : List StmtId := []
        let mut parts : Array ExprId := #[]
        for a in #[f] ++ args do
          match b.expr a with
          | .name .. | .int _ | .label _ | .closure .. => parts := parts.push a
          | _ =>
            let x ← modifyGet fun (b : Body) => b.newLocal "%argument"
            held := held ++ [← pushStmt (.let_ (.var x) a)]
            parts := parts.push (← pushExpr (.name none x))
        let call ← modifyGet fun (bb : Body) => bb.add (.tailCall id parts[0]! (parts.extract 1 parts.size)) (some (b.idOf e))
        pure (held ++ hooks ++ [← pushStmt (.expr call)])
      | _ => pure (hooks ++ [s])
    | _ => pure (hooks ++ [s])
  | s :: rest => do pure (s :: (← beforeTail hooks rest))

open Flat in
mutual

private partial def untraitExpr (tr : TraitInfo) (env : Array Nat) (owner : Syntax.FnName) (e : ExprId) : UntraitM ExprId := do
  let b ← get
  match b.expr e with
  | .call id f args => untraitCall tr env owner e id f args false
  | .tailCall id f args => untraitCall tr env owner e id f args true
  | .closure id clauses => do
    -- What the callable captures is destroyed if it is let go uncalled.
    let written := b.hashClosure id clauses
    let hooks ← (b.fvClauses clauses).eraseDups.filterMapM fun x =>
      (dropHook tr env (captureDropSite owner written x) x : StateM Copies _)
    let c ← pushExprAs (.closure id (← clauses.mapM (untraitClause tr env owner))) (b.idOf e)
    if hooks.isEmpty then pure c
    else
      let mut stmts : Array StmtId := #[]
      for h in hooks do
        stmts := stmts.push (← pushStmt (.expr (← h.run)))
      stmts := stmts.push (← pushStmt (.expr (← pushExpr (.tuple #[]))))
      let destroyer ← pushExpr (.closure 0 #[← pushClause ⟨[], stmts⟩])
      pushExpr (.call 0 (← pushExpr (.mark .destroyed)) #[c, destroyer])
  | n => do
    let n' ← n.mapIds (untraitExpr tr env owner) (untraitClause tr env owner)
      fun body => do pure (← untraitStmts tr env owner (0, 0) body.toList).toArray
    if n' == n then pure e else pushExprAs n' (b.idOf e)

private partial def untraitCall (tr : TraitInfo) (env : Array Nat) (owner : Syntax.FnName) (e : ExprId) (id : Nat) (f : ExprId)
    (args : Array ExprId) (isTail : Bool) : UntraitM ExprId := do
  let at_ := (← get).idOf e
  let args ← args.mapM (untraitExpr tr env owner)
  let mk := fun (f : ExprId) (args : Array ExprId) =>
    (pushExprAs (if isTail then .tailCall id f args else .call id f args) at_ : UntraitM ExprId)
  match tr.dictsAt[id]?, tr.methodsAt[id]? with
  | some [d], some idx =>
    -- A trait's function: the implementation's, called by name, for what the
    -- implementation's conditions are met by.
    let callee := (← get).idOf f
    match ← (methodOf tr env d idx (some id) : StateM Copies _) with
    | some fn => mk (← pushExprAs (.name none fn.ident) callee) args
    | none => mk (← pushExprAs (.name none Known.unresolved) callee) args
  -- (A machine operation is given no implementation: it is no function.)
  | some ds, none =>
    match ((← get).bare? f).bind tr.names.fnOf? with
    | some g =>
      if isIntrinsic g.name then mk f args
      else mk (← pushExprAs (.name none (← (copyFor tr env id g ds : StateM Copies _)).ident) ((← get).idOf f)) args
    | none => mk (← untraitExpr tr env owner f) args
  | _, _ => mk (← untraitExpr tr env owner f) args

private partial def untraitClause (tr : TraitInfo) (env : Array Nat) (owner : Syntax.FnName) (c : ClauseId) : UntraitM ClauseId := do
  let b ← get
  let ⟨pats, body⟩ := b.clause c
  let body := body.toList
  -- What the clause is given under a name and does not mention is
  -- destroyed when the clause is done; and so is what a `_` takes, which
  -- is given a name for it. Where the clause hands its place on with
  -- `tail`, nothing can be done after: what it does not use is destroyed
  -- where the cleanup a `tail` call has runs, after the call's arguments
  -- are computed (`beforeTail`).
  let first := b.clausePlace body
  let named := tr.dropsAt
  let (pats, _, wilds) ← (nameWilds (fun k => named.contains ⟨owner, first.1, first.2, .wild k, false⟩) pats 0 : Flat.Build _)
  let early := tailsStmts b body
  -- (But where a `defer` of the program's own comes before the `tail` call
  -- the block ends with, the cleanup of what the clause does not use runs
  -- after it, as where the block is left another way: a cleanup of its own
  -- around the block, which the call leaves too, its arguments computed
  -- first, `elabGuarded`.)
  let guarded := early && endsInTail b body && writesDefer b body
  -- (A name the clause straight away makes a variable of the same name,
  -- to be borrowed, is the variable's to destroy: the place and the name
  -- are the same for both.)
  let variables := (body.takeWhile fun s =>
    match b.stmt (b.unlocated s) with
    | .letMut y v => b.bare? v == some y
    | _ => false).filterMap fun s =>
      match b.stmt (b.unlocated s) with
      | .letMut y _ => some y
      | _ => none
  let mut found : List Gen.Expr := []
  for x in (pats.flatMap patVars).filter (!variables.contains ·) do
    match wilds.lookup x with
    | some k => found := found ++ (← (dropHook tr env ⟨owner, first.1, first.2, .wild k, false⟩ x : StateM Copies _)).toList
    | none =>
      found := found ++ (← (dropHook tr env ⟨owner, first.1, first.2, .name x, false⟩ x : StateM Copies _)).toList
        ++ (← (partHooks tr env owner first x : StateM Copies _))
  let hooks ← found.mapM fun h => do
    let e ← h.run
    pushStmt (if early && !guarded then .expr e else .defer e)
  let mut rest ← untraitStmts tr env owner (0, 0) body
  -- (A name the clause binds that one path gives away and another does
  -- not: its flag where the clause starts. Not of a clause that hands its
  -- place on with `tail`, after which nothing runs: there what is given to
  -- the call is given on, and a value lost because an argument computed
  -- before it does not come back is not destroyed.)
  unless early do
    for x in (pats.flatMap patVars).reverse do
      if let some flagged ← flagged tr env owner first x rest then rest := flagged
  let body ← if early && !guarded && !hooks.isEmpty then (beforeTail hooks rest : Flat.Build _) else pure (hooks ++ rest)
  pushClause ⟨pats, body.toArray⟩

/-- The statements of a block. A variable whose value is to be destroyed is
followed by a cleanup that does it when the block is left; an assignment to one
destroys what it held, once the new value is computed. -/
private partial def untraitStmts (tr : TraitInfo) (env : Array Nat) (owner : Syntax.FnName) (pos : Nat × Nat) :
    List StmtId → UntraitM (List StmtId)
  | [] => pure []
  | s :: rest => do
    let b ← get
    let hookS := fun (h : Gen.Expr) (now : Bool) => (do
      let e ← h.run
      pushStmt (if now then .expr e else .defer e) : Build StmtId)
    let hook := fun (site : DropSite) (x : Ident) => (dropHook tr env site x : StateM Copies _)
    match b.stmt s with
    | .located line col inner =>
      match ← untraitStmts tr env owner (line, col) (inner :: rest) with
      | first :: more => pure ((← pushStmt (.located line col first)) :: more)
      | [] => pure []
    | .letMut x value =>
      let value ← untraitExpr tr env owner value
      let rest ← untraitStmts tr env owner pos rest
      match ← hook ⟨owner, pos.1, pos.2, .name x, false⟩ x with
      | some h => pure ((← pushStmt (.letMut x value)) :: (← hookS h false) :: rest)
      | none =>
        -- A variable that gives its value away where it is used: what it
        -- holds is destroyed when its block is left only if it was not. A
        -- flag says, set wherever the value is used.
        match ← flagged tr env owner pos x rest with
        | some flagged => pure ((← pushStmt (.letMut x value)) :: flagged)
        | none => pure ((← pushStmt (.letMut x value)) :: rest)
    | .let_ pat value =>
      let value ← untraitExpr tr env owner value
      let rest ← untraitStmts tr env owner pos rest
      -- (A value one path gives away and another does not: its flag, as a
      -- variable's.)
      let mut rest := rest
      let mut flaggedAny := false
      for x in (patVars pat).reverse do
        if let some f ← flagged tr env owner pos x rest then
          rest := f
          flaggedAny := true
      if flaggedAny then if let .var _ := pat then return (← pushStmt (.let_ pat value)) :: rest
      let (pat, hooks) ← match pat with
        | .var x => do
          pure (pat, (← hook ⟨owner, pos.1, pos.2, .name x, false⟩ x).toList
            ++ (← (partHooks tr env owner pos x : StateM Copies _)))
        | _ => do
          -- What the pattern takes under a name nothing uses, or under `_`
          -- (given a name for it), is destroyed likewise.
          let site := fun (n : SiteName) => (⟨owner, pos.1, pos.2, n, false⟩ : DropSite)
          let (pats, _, wilds) ← (nameWilds (fun k => tr.dropsAt.contains (site (.letWild k))) [pat] 0 : Flat.Build _)
          let pat := (pats.head?).getD pat
          let mut hooks : List Gen.Expr := []
          for x in patVars pat do
            match wilds.lookup x with
            | some k => hooks := hooks ++ (← hook (site (.letWild k)) x).toList
            | none =>
              hooks := hooks ++ (← hook (site (.letBound x)) x).toList ++ (← (partHooks tr env owner pos x : StateM Copies _))
          pure (pat, hooks)
      -- (Before a `tail` call there is no later: see the clause's own; nor
      -- where a `defer` of the program's own runs before it.)
      let now := tailsStmts (← get) rest && !(endsInTail (← get) rest && writesDefer (← get) rest)
      let hooks ← hooks.mapM fun h => hookS h now
      let after ← if now && !hooks.isEmpty then (beforeTail hooks rest : Flat.Build _) else pure (hooks ++ rest)
      pure ((← pushStmt (.let_ pat value)) :: after)
    | .assign target value =>
      let value ← untraitExpr tr env owner value
      let target ← untraitExpr tr env owner target
      let rest ← untraitStmts tr env owner pos rest
      let b ← get
      match b.expr target with
      | .name none x =>
        match ← hook ⟨owner, pos.1, pos.2, .name x, true⟩ x with
        | some h =>
          let held ← modifyGet fun (b : Flat.Body) => b.newLocal "%assigned"
          pure ((← pushStmt (.let_ (.var held) value)) :: (← hookS h true)
            :: (← pushStmt (.assign target (← pushExpr (.name none held)))) :: rest)
        | none => pure ((← pushStmt (.assign target value)) :: rest)
      | .deref place =>
        -- What was there where the reference points is destroyed, once the new
        -- value is made and the place found.
        match (tr.dropsAt[(⟨owner, pos.1, pos.2, .deref, true⟩ : DropSite)]?).bind fun id => tr.dictsAt[id]? with
        | some [d] =>
          if ← (nothingToDestroy tr env d : StateM Copies _) then
            return (← pushStmt (.assign target value)) :: rest
          let held ← modifyGet fun (b : Flat.Body) => b.newLocal "%assigned"
          let at_ ← modifyGet fun (b : Flat.Body) => b.newLocal "%place"
          let first ← pushStmt (.let_ (.var held) value)
          let second ← pushStmt (.let_ (.var at_) place)
          let destroy ← hookS (← (destroyCall tr env d (.deref (.name none at_)) : StateM Copies _)) true
          let placeRef ← pushExpr (.deref (← pushExpr (.name none at_)))
          let last ← pushStmt (.assign placeRef (← pushExpr (.name none held)))
          pure (first :: second :: destroy :: last :: rest)
        | _ => pure ((← pushStmt (.assign target value)) :: rest)
      | _ => pure ((← pushStmt (.assign target value)) :: rest)
    | .expr e =>
      let e ← untraitExpr tr env owner e
      let rest ← untraitStmts tr env owner pos rest
      -- A value nothing takes, of a type to destroy, is destroyed there.
      let value ← modifyGet fun (b : Flat.Body) => b.newLocal "%stmt"
      match ← (if rest.isEmpty then pure none else hook ⟨owner, pos.1, pos.2, .stmt, false⟩ value) with
      | some h => pure ((← pushStmt (.let_ (.var value) e)) :: (← hookS h true) :: rest)
      | none => pure ((← pushStmt (.expr e)) :: rest)
    | .defer e =>
      let e ← untraitExpr tr env owner e
      pure ((← pushStmt (.defer e)) :: (← untraitStmts tr env owner pos rest))

end

/-- A function written out for the implementations it is given (`env`):
without traits, each call of a trait's function a call of the
implementation's, each call of a function given implementations one of its
copy. -/
def untraitFn (tr : TraitInfo) (env : Array Nat) (name : String) (params : List Syntax.TypeParam)
    (annots : List (Option TypeExpr)) (ret : Option TypeExpr) (b : Flat.Body) : StateM Copies Syntax.Item := do
  let owner := (tr.names.fn? name).getD Syntax.FnName.none
  let ((roots, b) : Array Flat.ClauseId × Flat.Body) ← (b.roots.mapM (untraitClause tr env owner)).run b
  -- (Every node is made anew: what was there is reached by nothing.)
  pure (Syntax.Item.fn name params annots ret { b with roots }.compact)

/-- A function's calls of copies (`Copies.calls`) written as calls of them,
of the function each calls as it is now named (a copy for an effect's
instance, `name@<..>`, where it is one). -/
def callsCopied (calls : Std.HashMap Nat (List Nat)) : Syntax.Item → StateM Copies Syntax.Item
  | .fn name ps annots ret b => do
    if calls.isEmpty then return .fn name ps annots ret b
    let mut b := b
    for i in [0:b.exprs.size] do
      match b.exprs[i]! with
      | .call c f args | .tailCall c f args =>
        if let some ids := calls[c]? then
          if let some g := (b.bare? f).bind (← get).names.fnOf? then
            let copy ← askCopy g ids true
            let (fe, b') := b.add (.name none copy.ident) (some (b.idOf f))
            b := { b' with exprs := b'.exprs.set! i (match b'.exprs[i]! with
              | .tailCall .. => .tailCall c fe args
              | _ => .call c fe args) }
      | _ => pure ()
    pure (.fn name ps annots ret b)
  | item => pure item

/-- A function under the name of a copy of it, `as` (its label, `@find`, a
local of its body, is the copy's as it is). -/
def renamed (as : String) : Syntax.Item → Syntax.Item
  | .fn _ ps annots ret b => .fn as ps annots ret b
  | item => item

/-- What an item is without traits: the functions it is made into, each by
its name and made only when asked, for the implementations it is given
(`fn`), or an item kept as it is (`item`). A trait is nothing; an
implementation its functions. -/
inductive Untraited where
  | fn (name : String) (make : Array Nat → StateM Copies Syntax.Item)
  | item (item : Syntax.Item)

/-- An item without traits (`Untraited`). -/
def untraitItem (tr : TraitInfo) : Syntax.Item → List Untraited
  | (.trait _ _) => []
  | .impl { params := params, trait := trait, head := head, methods := methods, .. } =>
    methods.filterMap fun
      | .fn m _ annots ret b =>
        let name := implFnName trait.spelled head m
        some (Untraited.fn name fun env => untraitFn tr env name params annots ret b)
      | _ => none
  | .fn name params annots ret b => [.fn name fun env => untraitFn tr env name params annots ret b]
  | item => [.item item]

/-- The functions a program without traits has besides its items': each
destroyer, made for how the type's parameters are destroyed. -/
def untraitExtra (tr : TraitInfo) : List Untraited :=
  tr.destroys.flatMap fun D =>
    let method := Syntax.implFnName Syntax.destroyTrait D.head Syntax.destroyFn
    let own := [method, Syntax.destroyFromName D.head, Syntax.destroyFieldsName D.head]
    own.map fun n => .fn n fun env => do
      -- (The others it calls, each for the same, as the copier names them.)
      let fnOf := fun (o : String) => (tr.names.fn? o).getD ⟨o, 0, false⟩
      let mut names : Std.HashMap String Syntax.FnName := {}
      for o in own do
        let called ← if env.isEmpty then pure (fnOf o) else askCopy (fnOf o) env.toList true
        names := names.insert o called
      let items ← destroyersOf tr D env (fun o => names.getD o (fnOf o))
      -- (Under its own name, as any function is made: named as the copy it
      -- is asked by after, `renamed`.)
      let mine := (names.getD n (fnOf n)).name
      pure (match items.find? fun | .fn m .. => m == mine | _ => false with
        | some (.fn _ ps annots ret b) => .fn n ps annots ret b
        | _ => Item.fnOf n [] none [])

/-! ## Lifetimes

Lifetimes are the checker's. Once a program is checked they are taken out of
it: nothing after the checker reads one.
-/

private partial def eraseLifetimesTy : TypeExpr → TypeExpr
  | .name x args =>
    -- A callable for every lifetime is, without them, the callable.
    if x == Syntax.rankedMark then
      match args.getLast? with
      | some inner => eraseLifetimesTy inner
      | none => .name x []
    else
    .name x ((args.filter fun
      | .lifetime _ => false
      | _ => true).map eraseLifetimesTy)
  | .ref uniq t _ => .ref uniq (eraseLifetimesTy t) none
  | t => t.mapParts eraseLifetimesTy

partial def eraseLifetimes (items : List Syntax.Item) : List Syntax.Item :=
  let params := fun (ps : List Syntax.TypeParam) => ps.filter (·.kind matches .type | .row)
  items.map fun
    | (.enum name ps ctors) =>
      (.enum name (params ps) (ctors.map fun (c, fields) => (c, fields.map eraseLifetimesTy)))
    | (.struct name ps fields) => (.struct name (params ps) (fields.map eraseLifetimesTy))
    | (.effect name ps ops) =>
      (.effect name (params ps) (ops.map fun op =>
        { op with payload := op.payload.map eraseLifetimesTy,
                  result := op.result.map eraseLifetimesTy }))
    | .fn name ps annots ret b =>
      .fn name (params ps) (annots.map (·.map eraseLifetimesTy)) (ret.map eraseLifetimesTy) b
    | (.trait name methods) =>
      (.trait name (methods.map fun md =>
        { md with params := md.params.map eraseLifetimesTy, ret := md.ret.map eraseLifetimesTy }))
    | .impl whole@{ params := ps, args := args, methods := methods, .. } =>
      let lives := (ps.filter (·.kind == .life)).map (·.name)
      .impl { whole with params := ps.filter (·.kind != .life), args := args.filter (!lives.contains ·), methods := (eraseLifetimes methods) }
    | item => item

/-- The items with each declared type and effect as it was written, lifetimes
and all: the regions of Core are found from those. -/
def withDeclared (written items : List Item) : List Item :=
  items.map fun
    | .enum name ps ctors =>
      (written.find? fun
        | .enum n _ _ => n == name
        | _ => false).getD (.enum name ps ctors)
    | .struct name ps fields =>
      (written.find? fun
        | .struct n _ _ => n == name
        | _ => false).getD (.struct name ps fields)
    | .effect name ps ops =>
      (written.find? fun
        | .effect n _ _ => n == name
        | _ => false).getD (.effect name ps ops)
    | item => item


/-- A function that never comes back, for the case that cannot be. -/
def neverName : String := "%never"

/-- Collect the global declarations. -/
def collect (table : Syntax.Names) (items : List Syntax.Item) :
    Except String (Globals × List (String × Flat.Body) × Array String) := do
  let mut g : Globals := { names := table }
  -- (Each declared name's number: in the table, which has every one a
  -- compile names, or added to it.)
  let num := fun (g : Globals) (x : String) => let (t, i) := g.names.number x; ({ g with names := t }, i)
  let mut fns : Array (String × Flat.Body) := #[]
  let mut names : Array String := #["tuple"]
  let mut nextOp := 0
  for fitem in items do
    match fitem with
    | .fn name _ _ _ body =>
      let (g', i) := num g name
      g := g'
      if g.fns.contains i then throw s!"function `{name}` is declared twice"
      g := { g with fns := g.fns.insert i fns.size, bodies := g.bodies.insert i body }
      fns := fns.push (name, body)
    | .alias name b e =>
      let (g', i) := num g name
      g := { g' with aliases := g'.aliases.insert i (b, e) }
    | .pub _ _ | .traitInfo .. | .module .. => pure ()
    | .impl { trait := tr, .. } =>
      throw s!"an implementation of `{tr}`: a program with traits is elaborated only after it is checked"
    | item =>
    match item with
    | .enum owner _ ctors =>
      for (c, fields) in ctors do
        let (g', i) := num g c
        g := g'
        if g.ctors.contains i then throw s!"constructor `{c}` is declared twice"
        g := { g with
          ctors := g.ctors.insert i ⟨owner, names.size, fields.length, ctors.length == 1⟩ }
        names := names.push c
    | .struct owner _ fields =>
      let (g', i) := num g owner
      g := g'
      if g.ctors.contains i then throw s!"constructor `{owner}` is declared twice"
      g := { g with ctors := g.ctors.insert i ⟨owner, names.size, fields.length, true⟩ }
      names := names.push owner
    | .effect owner _ ops =>
      for op in ops do
        let (g', i) := num g op.name
        g := g'
        if g.ops.contains i then
          throw s!"operation `{op.name}` is declared twice"
        g := { g with
          ops := g.ops.insert i ⟨owner, nextOp, op.payload.length, op.terminal⟩ }
        nextOp := nextOp + 1
    | .fixity | .fn .. | .alias .. => pure ()
    | .coerce _ _ => pure ()
    -- How often a value is to be used is the checker's business.
    | .use _ _ _ => pure ()
    -- So are the names of fields, and by now every field is a number.
    | .fieldNames _ _ _ => pure ()
    | .typeAlias _ _ _ | .typeDefaults .. | .attr .. | .unit _ => pure ()
    -- And modules: every name is one name of the whole program by now.
    | .pub _ _ => pure ()
    | .unsafeFn _ => pure ()
    | .bounds _ _ => pure ()
    | .traitInfo .. => pure ()
    | .module _ _ => pure ()
    | .import _ _ _ => pure ()
    | .trait name _ =>
      throw s!"trait `{name}`: a program with traits is elaborated only after it is checked"
    | .impl { trait := tr, .. } =>
      throw s!"an implementation of `{tr}`: a program with traits is elaborated only after it is checked"
  pure (g, fns.toList, names)

/-- Of each constructor, by its tag as `collect` numbers them: its type's
name, and its fields' names where they are named (`Item.fieldNames`). -/
def ctorTypesOf (items : List Syntax.Item) : Array (String × List String) := Id.run do
  let mut fields : Std.HashMap String (List String) := {}
  for item in items do
    if let .fieldNames c ns _ := item then fields := fields.insert c ns
  let mut out : Array (String × List String) := #[("", [])]
  for item in items do
    match item with
    | .enum owner _ ctors => for (c, _) in ctors do out := out.push (owner, fields.getD c [])
    | .struct owner _ _ => out := out.push (owner, fields.getD owner [])
    | _ => pure ()
  pure out

/-- Items as what they declare, for what reads declarations alone (the
certificate): each function without its body. -/
def declaredOf (items : List Syntax.Item) : List Item := items.map Item.declared

/-- What items declare, for what reads declarations alone (the certificate). -/
def collectDeclared (table : Syntax.Names) (items : List Item) : Except String Globals := do
  pure (← collect table (declaredOf items)).1

/-- A function whose body mentions its own label `@name` (a local of its
body, `Flat.Body.label`) runs inside that label's scope, so applying the
label returns from the function. -/
private def withSelfLabel (b : Flat.Body) : Flat.Body := Id.run do
  let some l := b.label | return b
  let (roots, b) := (b.roots.mapM fun c => (do
      let b ← get
      let ⟨pats, body⟩ := b.clause c
      if !(b.fvStmts (pats.flatMap patVars) body.toList).contains l then return c
      let scope ← Flat.pushExpr (.labelScope l body)
      let st ← Flat.pushStmt (.expr scope)
      Flat.pushClause ⟨pats, #[st]⟩ : Flat.Build Flat.ClauseId)).run b
  pure { b with roots }

/-- The program without the functions nothing reaches from `main` or from a
coercion, which a call may be given without its being written. -/
def reachable (names : Syntax.Names) (roots : List String) (items : List Syntax.Item) : List Syntax.Item := Id.run do
  -- The function for a case that cannot be, if something is written with it
  -- and it is not yet there.
  let defined := items.any fun
    | .fn name _ _ _ _ => name == neverName
    | _ => false
  let wanted := items.any fun
    | .fn _ _ _ _ b => (b.fvClauses b.roots).any (·.is Known.never)
    | _ => false
  let items := if wanted && !defined then
      Syntax.Item.fn neverName [] [] none (Flat.ofClauses [.mk [] [.expr (.tailCall 0 (.name none Known.never) [])]]) :: items
    else items
  -- (By the numbers the table gives them.)
  let idOf := fun (x : String) => names.ids[x]?
  let add := fun (acc : Std.HashMap Nat (List Nat)) (name : String) (uses : List Ident) =>
    match idOf name with
    | some i => acc.insert i ((acc.getD i []) ++ uses.filterMap names.idOf)
    | none => acc
  let bodies : Std.HashMap Nat (List Nat) := items.foldl (init := {}) fun acc item =>
    match item with
    | .fn name _ _ _ b => add acc name (b.fvClauses b.roots)
    -- (A name for an expression, a constant's: what the expression uses.)
    | .alias name b e => add acc name (b.fvExpr [] e)
    | _ => acc
  let mut seen : Std.HashSet Nat := {}
  let mut todo := roots.filterMap idOf
  let mut fuel := items.length + roots.length + 1
  while fuel > 0 && !todo.isEmpty do
    fuel := fuel - 1
    let mut next : List Nat := []
    for name in todo do
      unless seen.contains name do
        seen := seen.insert name
        for m in bodies.getD name [] do
          if bodies.contains m && !seen.contains m then next := m :: next
    todo := next
  items.filter fun
    | .fn name _ _ _ _ => (idOf name).any seen.contains
    | _ => true

/-- Elaborate a program. `blocks` is what the checker learnt about its blocks;
without it, every block captures what it mentions for itself. -/
def elabProgram (items : List Syntax.Item) (blocks : Option Blocks := none)
    (root : String := "main") (kept : Option ElabJobs := none) (table : Syntax.Names := {}) :
    Except String Output := do
  -- (The table given, with what the lowering added, where it goes on
  -- from the checker's; without a check, the one the bodies were numbered
  -- by.)
  let table := match blocks with
    | some b => if table.extends b.names then table else b.names
    | none => table
  let (g, fns, names) ← collect table items
  let g := { g with blocks := blocks }
  let mainIdx ← match (g.names.ids[root]?).bind (g.fns[·]?) with
    | some idx => pure idx
    | none => throw s!"the program has no `{root}` function"
  -- (Each function as an earlier compile elaborated it, `kept`, where it was
  -- elaborated from the same: its body, what the program declares, where
  -- each count stood; and what it read of the rest is as it was. Only where
  -- the checker ran: without it, what a callee's body gives is read too.)
  let memo := if blocks.isSome then kept else none
  let table := (blocks.map (·.names)).getD {}
  let declKey := if memo.isSome then hash (items.filter fun
      | .fn .. => false
      | _ => true) else 0
  -- (What a function's job reads besides its body: what the program
  -- declares, where each count stood when it began, the place of each
  -- function it names.)
  let now := fun (id : Jobs.Id) => (do
    if id.stage == Jobs.Stage.fnPlace then pure (some (hash ((← read).fns[id.key.toNat]?)))
    else if id.stage == Jobs.Stage.declared then pure (some declKey)
    else pure none : M (Option UInt64))
  let action : M ElabJobs := do
    let mut idx := 0
    let mut made : ElabJobs := {}
    for (name, b) in fns do
      let arities := b.roots.toList.map fun c => (b.clause c).pats.length
      match arities with
      | [] => throw s!"function `{name}` has no clauses"
      | n :: rest =>
        unless rest.all (· == n) do
          throw s!"the clauses of `{name}` take different numbers of arguments"
      let b := withSelfLabel b
      -- (Where each part stood, not the state: held, its arrays would be
      -- copied by what is added to them.)
      let (nFns, nNames, pos0, noTail0, drops0) ← do
        let s ← get
        pure (s.fns.size, s.names.size, s.pos, s.noTail, s.drops)
      let own := hash (name, b)
      let at_ : Jobs.Id × UInt64 := (⟨Jobs.Stage.elabAt, 0⟩, hash (nFns, nNames, pos0, noTail0))
      let fnName := table.fn? name
      let taken ← match memo, fnName with
        | some memo, some f =>
          memo.findM? f.id.toUInt64 own fun id =>
            if id == at_.1 then pure (some at_.2) else now id
        | _, _ => pure none
      match taken with
      | some k =>
        -- (Each array taken out of the state before it grows: held by the
        -- state too, it would be copied.)
        modify fun s =>
          let (fns, names) := (s.fns, s.names)
          let s := { s with fns := #[], names := #[] }
          { s with
            fns := (fns.set! idx ⟨k.out.clauses⟩) ++ k.out.fns, names := names ++ k.out.names
            drops := k.out.drops ++ s.drops, pos := k.out.pos
            fnNodes := (k.out.nodes.foldl (fun m (i, n) => m.insert i n) s.fnNodes).insert idx k.out.ownNodes }
        if let some f := fnName then made := made.put f.id.toUInt64 k
      | none =>
        modify fun s => { s with owner := name, body := b, reads := #[], at_ := (0, 0) }
        let coreClauses ← b.roots.toList.mapM fun c =>
          let ⟨pats, body⟩ := b.clause c
          mkClause [] pats (fun sc => elabStmts sc true body.toList)
        modify fun s =>
          let k := coreClauses.length
          let made := s.clauseNodes.extract (s.clauseNodes.size - k) s.clauseNodes.size
          { s with fns := s.fns.set! idx ⟨coreClauses⟩
                   clauseNodes := s.clauseNodes.shrink (s.clauseNodes.size - k)
                   fnNodes := s.fnNodes.insert idx (name, made.toList) }
        if memo.isSome then
          let s ← get
          if let some drops := prefixTo s.drops drops0 then
            if s.noTail == noTail0 then
              if let some f := fnName then
                -- (The nodes of what it made: its own, by no number, and its
                -- closures', numbered from where the count stood, which
                -- the job reads.)
                let nodes := (List.range' nFns (s.fns.size - nFns)).filterMap fun i =>
                  (s.fnNodes[i]?).map (i, ·)
                let out : ElabOut :=
                  { clauses := coreClauses, fns := s.fns.extract nFns s.fns.size
                    names := s.names.extract nNames s.names.size, drops, pos := s.pos
                    ownNodes := (s.fnNodes[idx]?).getD (name, []), nodes }
                -- (No job reads another's elaboration: its hash is what it
                -- was made from.)
                let reads := #[at_, (⟨Jobs.Stage.declared, 0⟩, declKey)] ++ s.reads
                made := made.put f.id.toUInt64 { own, reads, hash := mixHash own (hash reads), out }
      idx := idx + 1
    pure made
  let fnNames := (fns.map fun (name, _) => s!"`{name}`").toArray
  let init : St :=
    { fns := Array.replicate fns.length ⟨[]⟩
      names := fnNames, owner := ""
      b := { ops := #[], depth := 0, done := none }, noTail := none }
  let (made, st) ← ((action.run g).run init).mapError (·.render)
  let opNames := Id.run do
    let mut out := Array.replicate g.ops.size ""
    for (i, info) in g.ops do
      out := out.set! info.id (g.names.textOf i)
    pure out
  let consts : Std.HashMap Nat (Syntax.ConstOf × Bool) := fns.zipIdx.foldl (fun m ((name, b), i) =>
    match b.comptime with
    | some c =>
      let copy := ((g.names.ids[name]?).bind (g.names.infos[·]?)).any (·.copyOf.isSome)
      m.insert i (c, copy)
    | none => m) {}
  let main : Core.Tm := .let_ (.closure mainIdx []) (.tail (.var 0) [])
  let program : Core.Program := { fns := st.fns, main, drops := st.drops.reverse, names := fns.toArray.map (·.1) }
  pure ⟨program, names, st.names,
    opNames, made, st.fnNodes, consts, ctorTypesOf items⟩

end Glorious.Elab
