module

public import Glorious.Lower.Types
public import Glorious.Trace
public import Glorious.Elab

/-!
# Core's types, found forward from the checker's

What the typed lowering needs (`Lower.Typed`): each function at each
signature a closure of it is used at, with the type of each of its `let`s;
and the declared types and operations those use.

From `main`, each function at a signature gone through once, each local's
type found from its parts' and, for what its parts do not say, from the
type the checker found of the expression it is made for (`Blocks.nodeTys`,
by the node's identity; the elaborator notes which local is made for which,
`Output.fnNodes`); what a function's type parameters are at each call
(`Blocks.nodeInsts`), and in a copy of an implementation's function, what
its implementation's are (`Elab.Lowered.implTypes`, `projTypes`). Nothing
is unified. Nothing here is checked: the checker of the source text is
what the program is held to; types this gets wrong only make the lowering
refuse.
-/

@[expose] public section

namespace Glorious.Hints

open Lower Core Syntax

/-- What is declared, as Core's types are made of it. -/
structure Decls where
  /-- The table of names (`Syntax.Names`): what a name is beside it, a pack
  of what an `is` found. -/
  names : Syntax.Names := {}
  /-- Each declared type's name, by its number in Core (`Ty.data`). -/
  typeNames : Array String := #[]
  typeIds : Std.HashMap String Nat := {}
  /-- Each declared type's parameters, and which are lifetimes. -/
  typeParams : Array (List Syntax.TypeParam) := #[]
  /-- Each constructor, by its tag: its type's number, and its fields as
  written. -/
  ctors : Std.HashMap Nat (Nat × List TypeExpr) := {}
  /-- Each type's constructors' tags, in order. -/
  tagsOf : Std.HashMap Nat (List Nat) := {}
  /-- Each operation, by its identity: its effect's parameters, what it
  takes and what it is resumed with (none: it is not). -/
  ops : Std.HashMap Nat (List Syntax.TypeParam × List TypeExpr × Option TypeExpr) := {}
  /-- Each effect's operations, by the effect's name. -/
  effectOps : Std.HashMap String (List Nat) := {}
  /-- Each top-level function's type parameters and the types written of
  its parameters and result, by its number. -/
  fns : Std.HashMap Nat (List Syntax.TypeParam × List (Option TypeExpr) × Option TypeExpr) := {}
  /-- What implementations say a type's associated types are, by the
  associated type's name and the type's: the implementation's type
  parameters its type's arguments are, and the type it says, of those.
  Several where the name is said for the type by more than one trait. -/
  assocs : Std.HashMap (String × String) (List (List String × TypeExpr)) := {}

/-- The declarations of `items` (each a declared one, `Elab.declaredOf`), with
the elaborator's numbers for constructors, operations and functions. -/
partial def declsOf (items : List Item) (g : Elab.Globals) : Decls := Id.run do
  let rec flat : List Item → List Item
    | [] => []
    | .pub _ i :: rest => flat (i :: rest)
    | .module _ (some body) :: rest => flat body ++ flat rest
    | i :: rest => i :: flat rest
  let items := flat items
  let mut d : Decls := {}
  for item in items do
    match item with
    | .enum name ps _ | .struct name ps _ =>
      d := { d with typeIds := d.typeIds.insert name d.typeNames.size, typeNames := d.typeNames.push name
                    typeParams := d.typeParams.push (typeArgParams ps) }
    | _ => pure ()
  for item in items do
    let add := fun (d : Decls) (name c : String) (fields : List TypeExpr) =>
      match (g.names.ids[c]?).bind (g.ctors[·]?), d.typeIds[name]? with
      | some info, some owner =>
        { d with ctors := d.ctors.insert info.tag (owner, fields)
                 tagsOf := d.tagsOf.insert owner (d.tagsOf.getD owner [] ++ [info.tag]) }
      | _, _ => d
    match item with
    | .enum name _ cs => for (c, fields) in cs do d := add d name c fields
    | .struct name _ fields => d := add d name name fields
    | .effect name ps ops =>
      for op in ops do
        if let some info := (g.names.ids[op.name]?).bind (g.ops[·]?) then
          d := { d with ops := d.ops.insert info.id (generics ps, op.payload,
                          if op.terminal then none else some (op.result.getD (.tuple [])))
                        effectOps := d.effectOps.insert name (d.effectOps.getD name [] ++ [info.id]) }
    | .fn name ps annots ret _ =>
      if let some f := (g.names.ids[name]?).bind (g.fns[·]?) then d := { d with fns := d.fns.insert f (generics ps, annots, ret) }
    -- (An implementation's associated types, `type Out = i64`, for a type
    -- its arguments are written as its type parameters of.)
    | .impl { head := .named n, args, fixed := [], methods, .. } =>
      for m in methods do
        if let .typeAlias a [] body := m then
          d := { d with assocs := d.assocs.insert (a, n) ((d.assocs.getD (a, n) []) ++ [(args, body)]) }
    | _ => pure ()
  pure d

/-- A type of the certificate, as messages show it. -/
partial def showTy : Ty → String
  | .int => "i64"
  | .scalar b => s!"s{b}"
  | .tuple fs => "(" ++ ", ".intercalate (fs.map showTy) ++ ")"
  | .data n args => (if n == anyName then "?" else s!"#{n}") ++ "<" ++ ", ".intercalate (args.map showTy) ++ ">"
  | .fn ps r eff once env => "fn(" ++ ", ".intercalate (ps.map showTy) ++ s!") -> {showTy r}" ++
      (if eff.isEmpty then "" else s!" / {eff.map (·.1)}") ++ (if once then " once" else "") ++
      (match env with | some cs => " [" ++ ", ".intercalate (cs.map showTy) ++ "]" | none => "")
  | .ref t => "&" ++ showTy t
  | .never => "!"

/-- A signature, as messages show it. -/
def showSig (sig : FnSig) : String :=
  s!"caps [{", ".intercalate (sig.caps.map showTy)}] ({", ".intercalate (sig.params.map showTy)}) -> {showTy sig.ret}" ++
    (if sig.eff.isEmpty then "" else s!" / {sig.eff.map (·.1)}")

/-- Each signature, as messages show them. -/
def showSigs (C : Types) : String :=
  "\n".intercalate (C.sigs.toList.map fun e => s!"fn{e.fn}: {showSig e.sig}")


/-- What a clause learns the types of, as the checker writes types: a
declared type's parameter by its name (of a field's type, `fieldOf`), the
function's type parameter, one it was found general in, and one it reads
from what a trait leaves to an implementation it is given, at the types it
is asked at; and `settled`, there where what nothing decided is `()` (a
function general in nothing, the program checked whole). -/
inductive Var where
  | name (x : String)
  | param (x : String)
  | general (n : Nat)
  | proj (j : Nat) (x : String) (args : List TypeExpr)
  | settled
  deriving BEq, Hashable, Inhabited

/-- What a clause has learned, by what it learned it of. -/
abbrev Binds := List (Var × Ty)

/-- Declared parameters at their arguments. -/
def namedAt (ps : List Syntax.TypeParam) (args : List Ty) : Binds := (ps.map (Var.name ·.name)).zip args

structure Env where
  decls : Decls
  p : Program
  /-- The checker's type of the expression each local is made for, by
  function, clause and local, where it knows the type whole. -/
  said : Std.HashMap (Nat × Nat × Nat) TypeExpr := {}
  names : Array String := #[]
  /-- Each top-level function's type as the checker found it. -/
  selfTy : Std.HashMap Nat TypeExpr := {}
  /-- Each implementation's function's `Self`, of the implementation's type
  parameters. -/
  implSelf : Std.HashMap Nat TypeExpr := {}
  /-- A copy of an implementation's function: what the implementation's
  type parameters are (`Elab.Lowered.implTypes`). -/
  implTypes : Std.HashMap Nat (List (String × TypeExpr)) := {}
  /-- Each function's type parameters none of what it is given or gives
  shows (`size_of<T>()`'s `T`): its signatures say them (`FnSig.targs`). -/
  phantoms : Std.HashMap Nat (List String) := {}
  /-- What a function in a copy reads from what traits leave to the
  implementations the copy is given (`Elab.Lowered.projTypes`). -/
  projTypes : Std.HashMap Nat (List ((Nat × String) × TypeExpr)) := {}
  /-- What each type parameter of the function a local is a closure of is,
  where the local is made for a call of it, as the checker found it there:
  by function, clause and local. -/
  insts : Std.HashMap (Nat × Nat × Nat) (List (InstKey × Option TypeExpr)) := {}
  /-- The functions of a top-level function that is general in nothing
  (`Var.settled`). -/
  settled : Std.HashSet Nat := {}

/-- What a type counting a length (`B0<B1<Z>>`) counts. -/
partial def countTy (d : Decls) : Ty → Option Nat
  | .data id args =>
    let name := (d.typeNames[id]?).getD ""
    match args with
    | [] => if name == "Z" then some 0 else none
    | [inner] =>
      if name == "B0" then (countTy d inner).map (2 * ·)
      else if name == "B1" then (countTy d inner).map (2 * · + 1)
      else none
    | _ => none
  | _ => none

/-- A type written whole, as Core's types are: a callable's not (its
effects and what it was made with are not written). -/
partial def tyOf (d : Decls) (vars : Binds := []) : TypeExpr → Option Ty
  | .param x => vars.lookup (.param x)
  -- (A lifetime given is a reference to nothing, whatever it is.)
  | .lifetime _ => some (.ref .unit)
  -- (What nothing decided in a function general in nothing, the program
  -- checked whole: `()`, as of what nothing decides; `Var.settled` says it
  -- is such a one.)
  | .general n => (vars.lookup (.general n)).orElse fun _ => if (vars.lookup .settled).isSome then some .unit else none
  | .proj j x args => vars.lookup (.proj j x args)
  -- (A type parameter's associated type, `S::Out`: what the one
  -- implementation that says it for the parameter's type says.)
  | .paramAssoc p x [] => do
    let .data id targs ← (vars.lookup (.name p)).orElse fun _ => vars.lookup (.param p) | none
    let name ← d.typeNames[id]?
    let [(args, body)] := d.assocs.getD (x, name) [] | none
    if args.length != targs.length then none
    tyOf d ((args.map Var.name).zip targs) body
  | .name x args =>
    if let (some t, []) := (vars.lookup (.name x), args) then some t
    -- (A callable for every lifetime, `%for<'a, fn(..)>`: the callable.)
    else if x == rankedMark then args.getLast?.bind (tyOf d vars)
    -- (What an `is` found, `%is:a,b<A, B>`: the values, a tuple.)
    else if (d.names.packOf? x).isSome then do pure (.tuple (← args.mapM (tyOf d vars)))
    -- (A tuple as an implementation for every length sees it, its first
    -- and the rest, `Traits.consHead`.)
    else if x == Syntax.consHead then match args with
      | [h, r] => do
        match ← tyOf d vars r with
        | .tuple ts => pure (.tuple ((← tyOf d vars h) :: ts))
        | _ => none
      | _ => none
    -- (An associated type of a type given, `<Seven as _>::Out`: what the
    -- one implementation that says it for the type says.)
    else if x == Syntax.assocOfMark then match args with
      | [self, _, .name a []] => do
        let .data id targs ← tyOf d vars self | none
        let name ← d.typeNames[id]?
        let [(params, body)] := d.assocs.getD (a, name) [] | none
        if params.length != targs.length then none
        tyOf d ((params.map Var.name).zip targs) body
      | _ => none
    else if x == "i64" then some .int
    else if isScalar x then some (.scalar (scalarBits x))
    else if x == "Fixed" then
      match args with
      | [t, n] => do
        -- (A length that is a parameter: as it is, a length or the type
        -- that counts it.)
        let len ← match n with
          | .name p [] => match vars.lookup (.name p) with
            | some (.data id args) =>
              if id ≥ lenBase then some (.data id args)
              else (countTy d (.data id args)).map fun k => .data (lenBase + k) []
            | some _ => none
            | none => lengthOf n
          | _ => lengthOf n
        pure (.data fixedName [← tyOf d vars t, len])
      | _ => none
else match d.typeIds[x]? with
      | some id => do
        let ps := (d.typeParams[id]?).getD []
        let lifetimes := ps.map (·.kind == .life)
        -- (A row, `e: EffectRow`, as the callable that performs it is: of
        -- what it performs, what is written; nothing, of a row parameter
        -- or a row not written.)
        let rowsAt := ps.map (·.kind == .row)
        let nrows := rowsAt.countP (·)
        let noRow := Ty.fn [] .unit [] false none
        let rowArg := fun (a : TypeExpr) => (tyOf d vars a).getD noRow
        -- (A lifetime given is a reference to nothing, whatever it is.)
        let given ← if args.length == lifetimes.length then
            ((args.zip lifetimes).zip rowsAt).mapM fun ((a, l), r) =>
              if l then some (.ref .unit) else if r then some (rowArg a) else tyOf d vars a
          else args.mapM (tyOf d vars)
        let omitRows := nrows > 0 && given.length != lifetimes.length &&
          (given.length + nrows == lifetimes.length || given.length + nrows + lifetimes.countP (·) == lifetimes.length)
        let mut missing := lifetimes.length - given.length - (if omitRows then nrows else 0)
        let mut rest := given
        let mut out : Array Ty := #[]
        for (isLife, isRow) in lifetimes.zip rowsAt do
          if isRow && omitRows then
            out := out.push noRow
          else if isLife && missing > 0 then
            out := out.push (.ref .unit)
            missing := missing - 1
          else
            match rest with
            | a :: more =>
              out := out.push a
              rest := more
            | [] => none
        pure (.data id (out.toList ++ rest))
      | none => none
  | .tuple ts => do pure (.tuple (← ts.mapM (tyOf d vars)))
  | .ref _ t _ => do pure (.ref (← tyOf d vars t))
  | .performs r _ | .performsOpen r _ => tyOf d vars r
  | .never => some .never
  -- (What it performs, each operation of each effect at the effect's
  -- arguments; what it was made with is not written, found apart.)
  | .fn ps (.performs r effs) | .fn ps (.performsOpen r effs) => do
    let eff ← effs.flatMapM fun (e, args) => do
      match d.effectOps[e]? with
      | some ops =>
        let targs ← args.mapM (tyOf d vars)
        pure (ops.map (·, targs))
      | none =>
        -- (An effect of several instances is one effect for each, named by
        -- its types, `Store@<i64>`: its operations take only lifetimes.)
        let key := ", ".intercalate (args.map (·.spell))
        match d.effectOps[s!"{e}@<{key}>"]? with
        | some ops => pure (ops.map fun op =>
            (op, (((d.ops[op]?).map (·.1)).getD []).map fun _ => Ty.ref .unit))
        | none => pure []
    pure (.fn (← spread ps) (← tyOf d vars r) eff false none)
  | .fn ps r => do pure (.fn (← spread ps) (← tyOf d vars r) [] false none)
  | _ => none
where
  /-- A callable's parameters, `%Spread<P>` those of the tuple `P` is. -/
  spread (ps : List TypeExpr) : Option (List Ty) :=
    ps.flatMapM fun p => match p with
      | .name x [a] => if x == spreadParams then match tyOf d vars a with
          | some (.tuple ts) => some ts
          | _ => none
        else (tyOf d vars p).map ([·])
      | _ => (tyOf d vars p).map ([·])
  lengthOf (n : TypeExpr) : Option Ty :=
    let rec count : TypeExpr → Option Nat
      | .name "Z" [] => some 0
      | .name "B0" [inner] => (count inner).map (2 * ·)
      | .name "B1" [inner] => (count inner).map (2 * · + 1)
      | _ => none
    (count n).map fun k => .data (lenBase + k) []

/-- The same, but for what callables perform and were made with, which are
found apart. -/
partial def shape : Ty → Ty
  | .fn ps r _ _ _ => .fn (ps.map shape) (shape r) [] false none
  | .tuple fs => .tuple (fs.map shape)
  | .data n args => .data n (args.map shape)
  | .ref t => .ref (shape t)
  | t => t

/-- What each type parameter (`Var.param`) a written type names is, where
the type is `t`: added to `binds`; where the two are not alike, nothing
(none is learned of a type that does not fit what is written). -/
partial def matchTyOpt (d : Decls) (binds : Binds) : TypeExpr → Ty → Option Binds
  | .param x, t => learn (.param x) t
  | .general n, t => learn (.general n) t
  -- (And a type read from what a trait leaves to an implementation the
  -- function is given.)
  | .proj j x args, t => learn (.proj j x args) t
  | .name x [], t =>
    match tyOf d [] (.name x []) with
      | some u => if shape u == shape t then some binds else none
      | none => some binds
  | .name x args, t =>
    if x == rankedMark then match args.getLast? with
      | some a => matchTyOpt d binds a t
      | none => some binds
    else match t with
    | .data n targs =>
      if d.typeIds[x]? == some n then
        let lifetimes := ((d.typeParams[n]?).getD []).map (·.kind == .life)
        let typed := (lifetimes.zip targs).filterMap fun (l, t) => if l then none else some t
        -- (Nor rows, written or not: what is performed is found apart.)
        let plain := ((((d.typeParams[n]?).getD []).map (·.kind == .type)).zip targs).filterMap fun (p, t) => if p then some t else none
        -- (The lifetimes written too, or not: those are no types to learn.)
        if args.length == targs.length then
          ((args.zip targs).zip lifetimes).foldlM (fun b ((a, t), l) => if l then some b else matchTyOpt d b a t) binds
        else if typed.length == args.length then
          (args.zip typed).foldlM (fun b (a, t) => matchTyOpt d b a t) binds
        else if plain.length == args.length then
          (args.zip plain).foldlM (fun b (a, t) => matchTyOpt d b a t) binds
        else some binds
      else if x == "Fixed" && n == fixedName then
        match args, targs with
        | a :: _, t :: _ => matchTyOpt d binds a t
        | _, _ => some binds
      else none
    | .int => if x == "i64" then some binds else none
    | .scalar _ => if isScalar x then some binds else none
    | _ => none
  | .tuple ps, .tuple ts =>
    if ps.length == ts.length then (ps.zip ts).foldlM (fun b (a, t) => matchTyOpt d b a t) binds else none
  | .tuple _, _ => none
  | .ref _ a _, .ref t => matchTyOpt d binds a t
  | .ref _ _ _, _ => none
  | .fn ps r, .fn ts s eff _ _ =>
    if ps.length == ts.length then do
      let b ← (ps.zip ts).foldlM (fun b (a, t) => matchTyOpt d b a t) binds
      -- (And what it performs: each effect's arguments, of the arguments
      -- its operations are performed at.)
      let b := match r with
        | .performs _ effs | .performsOpen _ effs => effs.foldl (fun b (e, args) =>
            match ((d.effectOps[e]?).getD []).findSome? (eff.lookup ·) with
            | some targs => if args.length == targs.length then
                (args.zip targs).foldl (fun b (a, t) => (matchTyOpt d b a t).getD b) b
              else b
            | none => b) b
        | _ => b
      matchTyOpt d b r s
    else none
  | .fn _ _, _ => none
  | .performs r _, t | .performsOpen r _, t => matchTyOpt d binds r t
  | _, _ => some binds
where
  learn (v : Var) (t : Ty) : Option Binds :=
    match binds.lookup v with
    | some u => if shape u == shape t then some binds else none
    | none => some ((v, t) :: binds)

/-- `matchTyOpt`, `binds` as they were where the two are not alike. -/
def matchTy (d : Decls) (binds : Binds) (te : TypeExpr) (t : Ty) : Binds :=
  (matchTyOpt d binds te t).getD binds

/-- A field of a value of a type, where the type says it. -/
def fieldOf (d : Decls) (t : Ty) (i : Nat) : Option Ty :=
  match t with
  | .tuple fs => fs[i]?
  | .data n args =>
    if n == fixedName then args.head?
    else match d.tagsOf[n]? with
      | some [tag] => do
        let (_, fields) ← d.ctors[tag]?
        let f ← fields[i]?
        tyOf d (namedAt ((d.typeParams[n]?).getD []) args) f
      | _ => none
  | _ => none

/-- The value a callable gives, of its type. -/
def retOf : Ty → Option Ty
  | .fn _ r _ _ _ => some r
  | _ => none

/-- The type parameters a written type names (`TypeExpr.param`). -/
partial def paramsIn : TypeExpr → List String
  | .param x => [x]
  | t => t.parts.flatMap paramsIn

/-- Does a written type name a type parameter, or one the function was
found general in? -/
partial def namesRigid : TypeExpr → Bool
  | .param _ | .general _ => true
  | t => t.parts.any namesRigid

/-- A written type with the type parameters `ps` named as the checker's
(`TypeExpr.param`). -/
partial def rigidOf (ps : List String) : TypeExpr → TypeExpr
  | .name x [] => if ps.contains x then .param x else .name x []
  | .name x args => .name x (args.map (rigidOf ps))
  | .tuple ts => .tuple (ts.map (rigidOf ps))
  | .fn as r => .fn (as.map (rigidOf ps)) (rigidOf ps r)
  | .performs r effs => .performs (rigidOf ps r) effs
  | .ref u t l => .ref u (rigidOf ps t) l
  | t => t

/-- The type of what a memory operation gives. -/
def memTy (env : Env) (Γ : Array (Option Ty)) (op : MemOp) (args : List Atom) : Option Ty :=
  let atomTy := fun (a : Atom) => match a with
    | .var i => Γ[i]?.join
    | .int _ => some .int
  match op, args with
  | .load, [r] => match atomTy r with | some (.ref t) => some t | _ => none
  | .store, _ | .free, _ | .writeBits, _ | .copy, _ => some .unit
  | .swap, [_, v] => atomTy v
  | .offset, [p, _] => atomTy p
  | .tag, _ | .readBits, _ => some .int
  | .alloc, _ | .realloc, _ | .allocUnset, _ | .reallocUnset, _ | .differ, _ | .sizeOf, _ | .alignOf, _ | .staticAt, _ => some (.scalar (-64))
  | .focus, [r, .int i] => match atomTy r with
    | some (.ref t) => (fieldOf env.decls t i.toNat).map .ref
    | _ => none
  -- (An element of a `[T; N]` at a place.)
  | .focus, [r, _, .int (-1)] => match atomTy r with
    | some (.ref t) => (fixedElem t).map .ref
    | _ => none
  -- (A field of a constructor of several, the one that built it said.)
  | .focus, [r, .int i, .int built] => match atomTy r with
    | some (.ref (.data n args)) => do
      let (_, fields) ← env.decls.ctors[built.toNat]?
      let f ← fields[i.toNat]?
      (tyOf env.decls (namedAt ((env.decls.typeParams[n]?).getD []) args) f).map .ref
    | _ => none
  | .deref, [_, _, .int tag] => do
    let (owner, _) ← env.decls.ctors[tag.toNat]?
    match atomTy (args.headD (.int 0)) with
    | some (.data n (t :: _)) => if n == owner then some (.ref t) else none
    | _ => none
  | .addressOf, [r, .int _] => match atomTy r with
    | some (.ref (.data _ (_ :: _))) => none
    | _ => none
  -- (An atomic access gives what the pointer points to; a store and a
  -- fence nothing; a futex's wait and wake a whole number.)
  | .atomic 0, [p, _] | .atomic 2, [_, p, _, _] | .atomic 3, p :: _ => match atomTy p with
    | some (.data _ (t :: _)) => some t
    | _ => none
  | .atomic 1, _ | .atomic 4, _ => some .unit
  | .atomic 5, _ | .atomic 6, _ => some .int
  | _, _ => none

/-- The type of what a host operation gives: of what it is given, or, of
one that gives what the program sees as another type (14), as the checker
says it (`said`). -/
def hostTy (id : Nat) (args : List Atom) (atomTy : Atom → Option Ty) (said : Option Ty) : Option Ty :=
  match id, args with
  | 0, _ | 8, _ | 21, _ | 22, _ => some .unit
  | 1, _ | 10, _ => some (.tuple [.int, .int])
  | 2, _ | 6, _ => some .int
  | 5, _ => some (.scalar (-64))
  | 7, [_, of] => (atomTy of).bind fixedElem
  | 9, [v, _] => (atomTy v).map fun t => .tuple [.int, t]
  | 14, _ => said
  -- (A thread's number, and what it gave; how many run at once, the
  -- calling thread's number; the rest nothing.)
  | 35, _ | 38, _ => some (.scalar (-64))
  | 36, _ | 37, _ => some .int
  | 39, _ | 40, _ | 41, _ | 42, _ => some .unit
  | _, _ => none

mutual
/-- The types a pattern binds of a value of a type, the declarations read. -/
partial def patTysD (d : Decls) : Pat → Ty → Option (List Ty)
  | .wild, _ => some []
  | .bind, τ => some [τ]
  | .int _, _ => some []
  | .ctor 0 ps, .tuple fs => patsTysD d ps fs
  | .ctor tag ps, .data n args =>
    if n == fixedName then match args with
      | [t, _] => patsTysD d ps (List.replicate ps.length t)
      | _ => none
    else do
    let (_, fields) ← d.ctors[tag]?
    let vars := namedAt ((d.typeParams[n]?).getD []) args
    patsTysD d ps (← fields.mapM (tyOf d vars))
  | _, _ => none
partial def patsTysD (d : Decls) : List Pat → List Ty → Option (List Ty)
  | [], [] => some []
  | p :: ps, τ :: τs => do pure ((← patTysD d p τ) ++ (← patsTysD d ps τs))
  | _, _ => none
end

/-- What a constructor builds, its type's arguments read off what its
fields are given (`[T; N]`'s too); one no field shows, of what the checker
said of it. -/
def constructOf (env : Env) (Γ : Array (Option Ty)) (binds : Binds) (said : Option TypeExpr)
    (tag : Nat) (args : List Atom) : Option Ty := do
  let atomTy := fun (a : Atom) => match a with
    | .var i => Γ[i]?.join
    | .int _ => some .int
  if fixedBase ≤ tag then
    let n := tag - fixedBase
    -- (Of none, of what nothing else decides: `()`.)
    let elem ← match args.head? with
      | some a => atomTy a
      | none => ((said.bind (tyOf env.decls binds)).bind fixedElem).orElse fun _ => some .unit
    return .data fixedName [elem, .data (lenBase + n) []]
  let (owner, fields) ← env.decls.ctors[tag]?
  let params := (env.decls.typeParams[owner]?).getD []
  let tys ← args.mapM atomTy
  let learned := (fields.zip tys).foldl (fun b (f, t) => matchTy env.decls b (rigidOf (params.map (·.name)) f) t) []
  let saidArgs : List (Option TypeExpr) := match said with
    | some (.name _ as) => if as.length == params.length then as.map some else params.map fun _ => none
    | _ => params.map fun _ => none
  let targs ← (params.zip saidArgs).mapM fun (p, s) =>
    if p.kind == .life then some (.ref .unit)
    else (learned.lookup (.param p.name)).orElse fun _ => s.bind (tyOf env.decls binds)
  pure (.data owner targs)

/-- The type of a right-hand side, where its parts or the checker say it. -/
def rhsTy (env : Env) (binds : Binds) (Γ : Array (Option Ty)) (said : Option TypeExpr) : Rhs → Option Ty
  | .atom a => atomTy Γ a
  | .prim p args =>
    match p, args with
    | .cast b into, _ => some (if into then .scalar b else .int)
    -- (A comparison gives 1 or 0, an `i32`; any other operation on whole
    -- numbers one of its operands' type; `as` what the checker says.)
    | .int .lt _, _ | .int .eq _, _ => some (.scalar 32)
    | .int _ _, args => (args.findSome? fun a => match a with
        | .var i => Γ[i]?.join
        | .int _ => none).orElse fun _ => some .int
    | .conv _ _, _ | .floatAs .., _ => said.bind (tyOf env.decls binds)
    | .fixed 0, [a, .int n] => do pure (.data fixedName [← atomTy Γ a, .data (lenBase + n.toNat) []])
    | .fixed 2, a :: _ => do fixedElem (← atomTy Γ a)
    | .fixed 3, a :: _ => atomTy Γ a
    | .fixed 4, _ => some .int
    | .fixed _, _ => none
    | _, _ => some .int
  | .construct 0 args => do pure (.tuple (← args.mapM (atomTy Γ)))
  | .construct tag args =>
    (said.bind (tyOf env.decls binds)).orElse fun _ => constructOf env Γ binds said tag args
  | .place pl => do
    let mut t ← Γ[pl.var]?.join
    for i in pl.path do t ← fieldOf env.decls t i
    pure t
  | .closure _ caps => do
    match ← said.bind (tyOf env.decls binds) with
    | .fn ps r eff _ _ => pure (.fn ps r eff false (some (← caps.mapM (atomTy Γ))))
    | _ => none
where
  atomTy (Γ : Array (Option Ty)) : Atom → Option Ty
    | .var i => Γ[i]?.join
    | .int _ => some .int

/-- How the local `i` is first used in `tm` (`GLORIOUS_TRACE=hints`). -/
partial def firstRef (i : Nat) (tm : Tm) : String :=
  let is := fun (a : Atom) => a == .var i
  let some_ := fun (as : List Atom) => as.any is
  match tm with
  | .ret a => if is a then "returned" else "unused"
  | .case .. | .caseTail .. | .repeat .. => "in a block"
  | .let_ rhs b => match rhs with
    | .atom a => if is a then "copied" else firstRef i b
    | .construct _ as => if some_ as then "stored" else firstRef i b
    | .closure _ as => if some_ as then "captured" else firstRef i b
    | .prim _ as => if some_ as then "prim" else firstRef i b
    | .place pl => if pl.var == i then "place" else firstRef i b
  | .call h as b => if is h then "called" else if some_ as then "given" else firstRef i b
  | .tail h as => if is h then "called" else if some_ as then "given to a tail call" else "unused"
  | .mem _ as b => if some_ as then "memory" else firstRef i b
  | .host _ as b => if some_ as then "host" else firstRef i b
  | .handle _ _ cs t b => if is t then "handled" else if some_ cs then "handler captures" else firstRef i b
  | .handleTail _ _ cs t => if is t then "handled" else if some_ cs then "handler captures" else "unused"
  | .perform _ as b => if some_ as then "performed with" else firstRef i b
  | .raise _ as => if some_ as then "raised with" else "unused"
  | .label t b => if is t then "label" else firstRef i b
  | .labelTail t => if is t then "label" else "unused"
  | .guard c t b => if is c || is t then "guard" else firstRef i b
  | .guardTail c t => if is c || is t then "guard" else "unused"
  | .cancel k b => if is k then "cancelled" else firstRef i b
  | .cell a t b | .cellL _ a t b => if is a then "cell init" else if is t then "cell" else firstRef i b
  | .cellTail a t | .cellTailL _ a t => if is a then "cell init" else if is t then "cell" else "unused"
  | .lend _ r t pre post b => if is r || is t || some_ pre || some_ post then "lend" else firstRef i b

/-- What a function gives at what it is asked at (`fnRet`), by what it is
asked: the function, how deep, the type parameters learned, what it is
given and made with, and the functions being gone through. -/
abbrev Rets := Std.HashMap (Nat × Nat × Binds × List Ty × List Ty × List Nat) (Option Ty)

/-- A clause being gone through: each local's type found so far, the
closures whose type waits on where they are used (by local: the function
and what it was made with), the hints found in order (none where not, or
not yet: by local, which), and the type parameters learned. -/
structure W where
  Γ : Array (Option Ty) := #[]
  pend : Std.HashMap Nat (Nat × List Ty) := {}
  hints : Array (Option Hint) := #[]
  hintAt : Std.HashMap Nat Nat := {}
  binds : Binds := []
  /-- The type parameters where a closure of each callable of the function's
  own was made (by the callable and what it was made with). -/
  made : Array ((Nat × List Ty) × Binds) := #[]
  /-- What each type parameter of a function called is, at the signature it
  is called at (by the function and what it is given). -/
  called : Array ((Nat × List Ty) × Binds) := #[]
  /-- Why a local's type was not found, by local (`GLORIOUS_TRACE=hints`). -/
  why : Std.HashMap Nat String := {}
  /-- What the clause gives, where that is known: what a scope it ends in
  that does not return gives. -/
  ret : Option Ty := none
  /-- What the function performs: what a callable it makes and the checker
  says nothing of performs too: one row for the code around. -/
  eff : Row := []
  /-- Each function at each signature a closure of it is made at. -/
  uses : Array (Nat × FnSig) := #[]
  /-- The functions whose bodies are being gone through to find what they
  give (`fnRet`): one that is reached again does not return there. -/
  stack : List Nat := []
  /-- The locals bound to a call that does not return, whose type nothing
  decides (`()`): what gives one gives nothing. -/
  nevers : Std.HashSet Nat := {}
  /-- What each function asked at was found to give (`fnRet`), for all the
  bodies gone through for the clause: a closure whose body does not say
  what it gives where it is made is asked again where it is used, at the
  same, and each it makes in turn. -/
  rets : Rets := {}

def W.atomTy (w : W) : Atom → Option Ty
  | .var i => w.Γ[i]?.join
  | .int _ => some .int

/-- The local `i`'s type found: where it waited, its hint too. -/
def W.found (w : W) (i : Nat) (σ : Ty) : W :=
  let w := { w with Γ := w.Γ.set! i (some σ), pend := w.pend.erase i }
  match w.hintAt[i]? with
  | some h => { w with hints := w.hints.set! h (some (.ty σ)) }
  | none => w

/-- What each type parameter of `g` is where the local `i` is a closure of
it given `params`, as the checker found it at the call (`Env.insts`). -/
def W.noteCalled (w : W) (env : Env) (f c i g : Nat) (params : List Ty) : W :=
  match env.insts[(f, c, i)]? with
  | some ps =>
    let binds := ps.flatMap fun (p, te) =>
      match te.bind (tyOf env.decls w.binds) with
      | none => []
      | some t =>
        -- (`Self` at a call of a trait's function: the implementation's
        -- type parameters, of its `Self`.)
        match p with
        | .self => match env.implSelf[g]? with
          | some self => matchTy env.decls [] self t
          | none => []
        -- (A trait's function's own type parameter, where the
        -- implementation's function has no parameter of its own so named.)
        | .method x =>
          let implOwn := (env.implTypes.getD g []).any (·.1 == x)
            || (match env.implSelf[g]? with
                | some (te : TypeExpr) => (paramsIn te).contains x
                | none => false)
          if implOwn then [] else [(.param x, t)]
        | .param x => [(.param x, t)]
    if binds.isEmpty then w else { w with called := w.called.push ((g, params), binds) }
  | none => w

/-- The local `i`, a closure of `g`, used at `sig`: what `g`'s type
parameters are there noted (`noteCalled`); those of them nothing `g` is
given or gives shows (`Env.phantoms`), as the checker found them at the
call, in the signature and the local's hint (`FnSig.targs`, `Hint.inst`). -/
def W.useAt (w : W) (env : Env) (f c i g : Nat) (sig : FnSig) : W :=
  let w := w.noteCalled env f c i g sig.params
  let ts : List Ty := match env.phantoms[g]?, env.insts[(f, c, i)]? with
    | some ps, some insts =>
      (ps.mapM fun p => ((insts.lookup (.param p)).join).bind (tyOf env.decls w.binds)).getD []
    | _, _ => []
  let w := { w with uses := w.uses.push (g, { sig with targs := ts }) }
  if ts.isEmpty then w else
  match w.hintAt[i]?, w.Γ[i]?.join with
  | some h, some σ => { w with hints := w.hints.set! h (some (.inst σ ts)) }
  | _, _ => w

/-- A local and its hint. -/
def W.bind (w : W) (σ : Option Ty) (hinted : Bool) : W :=
  let i := w.Γ.size
  let w := { w with Γ := w.Γ.push σ }
  if hinted then { w with hints := w.hints.push (σ.map .ty), hintAt := w.hintAt.insert i w.hints.size }
  else w

/-- A handler's functions at their signatures: its completion given what
the handled computation gives, each arm what its operation takes and the
resumption, all made with the handler's captures, giving what the handler
gives, performing what the code around does. -/
def handlerUses (env : Env) (w : W) (ret : Nat) (ops : List (Nat × Nat)) (caps : List Ty) (σ ρ : Ty) (H : Row) : W := Id.run do
  let mut w := { w with uses := w.uses.push (ret, { caps, params := [σ], ret := ρ, eff := w.eff }) }
  for (op, arm) in ops do
    let some (ps, payload, result) := env.decls.ops[op]? | continue
    let some targs := H.lookup op | continue
    let vars := namedAt ps targs
    let some payload := payload.mapM (tyOf env.decls vars) | continue
    let params ← match result with
      | some r => match tyOf env.decls vars r with
        | some o => pure (payload ++ [.fn [o] ρ w.eff true none])
        | none => continue
      | none => pure payload
    w := { w with uses := w.uses.push (arm, { caps, params, ret := ρ, eff := w.eff }) }
  pure w

/-- A copy of an implementation's function: its type parameters as the
checker found them where the implementation was (`Env.implTypes`). -/
def implBinds (env : Env) (fn : Nat) : Binds :=
  (env.implTypes.getD fn []).filterMap (fun (x, te) => (tyOf env.decls [] te).map (.param x, ·))
    ++ (env.projTypes.getD fn []).filterMap (fun ((j, x), te) => (tyOf env.decls [] te).map (.proj j x [], ·))
    -- (`main` general in a type nothing gives it, `main<T>()`: `()`, as
    -- what nothing decides is.)
    ++ (if env.names[fn]? == some "`main`" then match env.decls.fns[fn]? with
        | some (tparams, _, _) => tparams.filterMap fun p => if p.kind == .life then none else some (.param p.name, .unit)
        | none => []
      else [])

/-- How deep what a function gives is looked for through the bodies of
those it names (`fnRet`). -/
def fnRetDepth : Nat := 40

mutual

/-- The type of a closure that waited, at its first use as a callable, `at_`
(`pend`): what it is given read off that; what it gives what the place says
it gives where the checker says that, else what the function says it
gives, else its body's. -/
partial def useOf (env : Env) (depth : Nat) (f c : Nat) (w : W) (at_ : Tm) : W := Id.run do
  -- (What waited before this use: whatever is found of it here, what each
  -- argument and the callable are is read off that.)
  let pend := w.pend
  let callee := fun (a : Atom) => match a with
    | .var i => (pend[i]?).map (i, ·)
    | .int _ => none
  let mut w := w
  -- (A closure called that waits, of a type the checker says with what the
  -- function knows nothing of, `<X as System<E, S>>::Prepared`: that
  -- learned of what it is given here.)
  match at_ with
  | .call (.var i) args _ | .tail (.var i) args =>
    if let (some (g, caps), some te) := (w.pend[i]?, env.said[(f, c, i)]?) then
      if let .fn ps _ := te then
        let mut b := (ps.zip args).foldl (fun b (p, a) => match w.atomTy a with
          | some t => matchTy env.decls b p t
          | none => b) w.binds
        -- (A callable it is given that waits too, of what it is given
        -- there: what its body gives, `()` of one that does not return.)
        for (p, a) in ps.zip args do
          if let (.var k, .fn qs _) := (a, p) then
            if let (some (ga, gcaps), some qs) := (w.pend[k]?, qs.mapM (tyOf env.decls b)) then
              let (r, w') := w.retOf env (depth + 1) ga qs gcaps
              w := w'
              if let some r := r.map fun r => if r == .never then .unit else r then
                let σ : Ty := .fn qs r w.eff false (some gcaps)
                w := w.found k σ
                w := { w with uses := w.uses.push (ga, { caps := gcaps, params := qs, ret := r, eff := w.eff }) }
                b := matchTy env.decls b p σ
        -- (What nothing decides, at this use of a callable literal made at
        -- several types, `g((None, 2))`: `()`, as of what nothing decides
        -- in a function general in nothing.)
        if let some (.fn qs r eff once _) := (tyOf env.decls b te).orElse fun _ => tyOf env.decls (b ++ [(.settled, .unit)]) te then
          w := { w.found i (.fn qs r eff once (some caps)) with binds := b }
          w := w.useAt env f c i g { caps, params := qs, ret := r, eff }
  | _ => pure ()
  -- (A closure given to a named function that waits too: of the type the
  -- function says it takes there, its type parameters learned of the
  -- other arguments.)
  match at_ with
  | .call h args _ | .tail h args =>
    if let some (_, (g, _)) := callee h then
      if let some (.fn ps _) := env.selfTy[g]? then
        let known := (ps.zip args).foldl (fun b (p, a) => match w.atomTy a with
          | some t => matchTy env.decls b p t
          | none => b) []
        for (a, p) in args.zip ps do
          if let some (i, (ga, caps)) := callee a then
            match tyOf env.decls known p with
            | some (.fn qs r eff once _) =>
              w := w.found i (.fn qs r eff once (some caps))
              w := { w with uses := w.uses.push (ga, { caps, params := qs, ret := r, eff }) }
            | _ =>
              -- (What it is given known, what it gives not: its body's; of
              -- one that does not return, nothing decides it: `()`.)
              if let .fn qs _ := p then
                if let some qs := qs.mapM (tyOf env.decls known) then
                  let (r, w') := w.retOf env (depth + 1) ga qs caps
                  w := w'
                  match r.map fun r => if r == .never then .unit else r with
                  | none => pure ()
                  | some r =>
                    w := w.found i (.fn qs r w.eff false (some caps))
                    w := { w with uses := w.uses.push (ga, { caps, params := qs, ret := r, eff := w.eff }) }
  | _ => pure ()
  match at_ with
  | .call h args _ | .tail h args =>
    if let some (.fn ps _ _ _ _) := w.atomTy h then
      for (a, p) in args.zip ps do
        if let some (i, (g, caps)) := callee a then
          if let .fn qs r eff once _ := p then
            w := w.found i (.fn qs r eff once (some caps))
            w := { w with uses := w.uses.push (g, { caps, params := qs, ret := r, eff })
                          why := w.why.insert i "given where its type is known" }
  | _ => pure ()
  -- (What a label's scope gives, where the checker does not say it: as its
  -- body gives it, `labelRet`, of one that waits.)
  let labelSaid := match at_ with
    | .label .. | .labelTail _ => (env.said[(f, c, w.Γ.size)]?).bind (tyOf env.decls w.binds)
    | _ => none
  let mut scopeGives : Option Ty := none
  match at_ with
  | .label (.var i) _ | .labelTail (.var i) =>
    if labelSaid.isNone then
      if let some (g, caps) := w.pend[i]? then
        let rets := w.rets
        w := { w with rets := {} }
        let (r, rets) := labelRet env depth g w.binds caps rets
        scopeGives := r
        w := { w with rets }
  | _ => pure ()
  -- (The callable, what it is given, and the local the use binds, if any.)
  let uses : List (Atom × Option (List Ty)) := match at_ with
    | .guard cl t _ | .guardTail cl t => [(cl, some []), (t, some [])]
    | .cell a t _ | .cellTail a t => [(t, (w.atomTy a).map fun σ => [.ref σ])]
    | .lend _ r t pre post _ => [(t, do pure ((← pre.mapM w.atomTy) ++ [← w.atomTy r] ++ (← post.mapM w.atomTy)))]
    | .call h args _ | .tail h args => [(h, args.mapM w.atomTy)]
    | .handle _ _ _ t _ | .handleTail _ _ _ t => [(t, some [])]
    | .label t _ | .labelTail t =>
      -- (Given the label, whose result is the scope's: as the checker says
      -- it, else as the scope's body gives it, `labelRet`; a scope that
      -- ends the clause gives what the clause gives, which its body may
      -- not say alone: one ending in a handler, whose result is the
      -- clause's too.)
      [(t, do
        let σ ← labelSaid.orElse fun _ => scopeGives.orElse fun _ => match at_ with
            | .labelTail _ => w.ret
            | _ => none
        pure [.fn [σ] .never [] false none])]
    -- (A function given to C, `c_callback`, that nothing else said the
    -- type of: an `extern "C" fn`'s entry, `Elab`: what it is given as it
    -- says.)
    | .host 5 (t :: _) _ => [(t, do
        let .var i := t | none
        let (g, _) ← w.pend[i]?
        let (tps, annots, _) ← env.decls.fns[g]?
        guard tps.isEmpty
        annots.mapM fun a => a.bind (tyOf env.decls []))]
    | _ => []
  for (a, params) in uses do
    let some (i, (g, caps)) := callee a | continue
    let some params := params | continue
    -- (What the use gives, as the checker says it: a call's.)
    let atUse := match at_ with
      | .call .. => (env.said[(f, c, w.Γ.size)]?).bind (tyOf env.decls w.binds)
      | _ => none
    let written : Option Ty := (do
      let (tparams, annots, ret) ← env.decls.fns[g]?
      -- (One that says nothing of it gives `()`.)
      let ret := ret.getD (.tuple [])
      let b := (annots.zip params).foldl (fun b (a, p) => match a with
        | some te => matchTy env.decls b (rigidOf (tparams.map fun (p : Syntax.TypeParam) => p.name) te) p
        | none => b) []
      tyOf env.decls b (rigidOf (tparams.map fun (p : Syntax.TypeParam) => p.name) ret)).orElse fun _ => do
      -- (Or what the checker found it to give, of what it is given.)
      let .fn ps r ← env.selfTy[g]? | none
      let b := (ps.zip params).foldl (fun b (a, p) => matchTy env.decls b a p) []
      tyOf env.decls b r
    -- (One that does not return gives what its place wants: the clause's
    -- result where it ends the clause, else as the checker says it.)
    let wanted := match at_ with
      | .tail .. | .guardTail .. | .cellTail .. | .cellTailL .. | .labelTail _ | .handleTail .. => w.ret
      | _ => (env.said[(f, c, w.Γ.size)]?).bind (tyOf env.decls w.binds)
    -- (A function that says nothing of what it gives and does not return
    -- gives what its place wants, not `()`.)
    let mut ret := atUse
    if ret.isNone then
      let (r, w') := w.retOf env (depth + 1) g params caps
      w := w'
      ret := match r with
        | some .never => wanted <|> some .never
        | none => written <|> wanted
        | r => r
    if let some r := ret then
      let σ : Ty := .fn params r w.eff false (some caps)
      w := w.found i σ
      w := w.useAt env f c i g { caps, params, ret := r, eff := w.eff }
      w := { w with why := w.why.insert i s!"used at {firstRef i at_}, given {params.map showTy}, gives by {if atUse.isSome then "the use" else "its body or its place"}" }
      -- (What the checker said of it, a type parameter it names learned of
      -- what it was found to be.)
      if let some te := env.said[(f, c, i)]? then
        w := { w with binds := matchTy env.decls w.binds te σ }
  pure w

/-- Go through a clause: its hints and what it gives. -/
partial def go (env : Env) (depth : Nat) (f c : Nat) (w : W) (tm : Tm) : W × Option Ty :=
  let said := fun (i : Nat) => env.said[(f, c, i)]?
  let w := if w.pend.isEmpty then w else useOf env depth f c w tm
  match tm with
  | .ret a => (w, match a with
    | .var i => if w.nevers.contains i then some .never else w.atomTy a
    | _ => w.atomTy a)
  | .tail g _ => (w, (w.atomTy g).bind retOf)
  | .raise .. => (w, some .never)
  -- (Blocks are made after the types are found, `Core.Blocks`.)
  | .case .. | .caseTail .. | .repeat .. => (w, none)
  | .labelTail thunk | .guardTail _ thunk | .cellTail _ thunk | .cellTailL _ _ thunk => (w, (w.atomTy thunk).bind retOf)
  | .handleTail ret ops caps thunk =>
    let w := match caps.mapM w.atomTy with
      | some capTys => if w.binds.isEmpty then w else
          { w with made := (ret :: ops.map (fun (p : Nat × Nat) => p.2)).foldl (fun (m : Array ((Nat × List Ty) × Binds)) g => m.push ((g, capTys), w.binds)) w.made }
      | none => w
    let H : Option Row := ops.mapM fun (op, _) => do
      let (ps, _, _) ← env.decls.ops[op]?
      if ps.isEmpty then pure (op, []) else
        match w.atomTy thunk with
        | some (.fn _ _ eff _ _) => (eff.lookup op).map (op, ·)
        | _ => none
    -- (What it gives is what the clause gives: found by its callers.)
    let w := { w with hints := w.hints.push (H.map (.handler (w.ret.getD .never) ·)) }
    let w := match w.ret, H, caps.mapM w.atomTy, (w.atomTy thunk).bind retOf with
      | some ρ, some H, some capTys, some σ => handlerUses env w ret ops capTys σ ρ H
      | _, _, _, _ => w
    (w, none)
  | .let_ rhs body =>
    let i := w.Γ.size
    -- (What nothing decides in what is not a callable, in a function general
    -- in something too: `()`, `None` given where a callable literal made at
    -- several types is called. A callable's waits for its use.)
    let mine := (rhsTy env w.binds w.Γ (said i) rhs).orElse fun _ => match rhs with
      | .closure .. => none
      | _ => rhsTy env (w.binds ++ [(.settled, .unit)]) w.Γ (said i) rhs
    -- (A callable of which the checker leaves the rest of what it performs
    -- to the code around: performing what that does too, one row.)
    let mine : Option Ty := match mine, said i with
      | some (Ty.fn ps r eff once caps), some (TypeExpr.fn _ (.performsOpen _ _)) =>
        some (.fn ps r (eff ++ w.eff.filter fun (op, _) => !eff.any (·.1 == op)) once caps)
      | _, _ => mine
    let w := if mine.isSome then w else { w with why := w.why.insert i (match rhs with
      | .place pl => match w.Γ[pl.var]?.join with
        | none => "place of unknown"
        | some t => s!"place of {match t with | .data .. => "data" | .ref _ => "ref" | .tuple _ => "tuple" | _ => "other"}"
      | .construct _ _ => match said i with
        | some te => s!"construct said, not written: {(te.spell.take 80).toString} with {w.binds.length} learned"
        | none => "construct not said"
      | .closure _ caps => if (caps.mapM w.atomTy).isNone then "closure caps unknown" else match said i with
        | some te => s!"closure said, not written: {(te.spell.take 120).toString} with {w.binds.length} learned"
        | none =>
          let fnSaid : String := match rhs with
            | .closure g _ => match env.selfTy[g]? with
              | some te => (te.spell.take 200).toString
              | none => "none"
            | _ => ""
          s!"closure waits: {firstRef i body} (with {w.binds.length} learned, the use's said {((said (i + 1)).map fun te => (te.spell.take 80).toString).getD "none"}; the function {fnSaid})"
      | .atom _ => "atom of unknown"
      | .prim _ _ => "prim"
      ) }
    let w := match said i, mine with
      | some te, some m => { w with binds := matchTy env.decls w.binds te m }
      | _, _ => w
    match rhs, mine with
    | .closure g caps, none =>
      let w := w.bind none true
      match caps.mapM w.atomTy with
      | some capTys =>
        let w := { w with pend := w.pend.insert i (g, capTys) }
        -- (One of no parameters: given nothing, whatever it is used as;
        -- what it gives its body's, found now where the body says.)
        let w := match env.p.fns[g]? with
          | some fn =>
            if fn.clauses.all (·.pats.isEmpty) && !fn.clauses.isEmpty then
              match w.retOf env (depth + 1) g [] capTys with
              | (some .never, w) | (none, w) => w
              | (some r, w) =>
                let w := w.found i (.fn [] r w.eff false (some capTys))
                { w with uses := w.uses.push (g, { caps := capTys, params := [], ret := r, eff := w.eff }) }
            else w
          | none => w
        let w := if w.binds.isEmpty || (env.selfTy[g]?).isSome || (env.decls.fns[g]?).isSome then w
          else { w with made := w.made.push ((g, capTys), w.binds) }
        go env depth f c w body
      | none => go env depth f c w body
    | .closure g caps, some σ =>
      let w := w.bind (some σ) true
      let w := match σ with
        | .fn ps r eff _ (some capTys) => w.useAt env f c i g { caps := capTys, params := ps, ret := r, eff }
        | _ => w
      let w := match caps.mapM w.atomTy with
        | some capTys =>
          if w.binds.isEmpty || (env.selfTy[g]?).isSome || (env.decls.fns[g]?).isSome then w
          else { w with made := w.made.push ((g, capTys), w.binds) }
        | none => w
      go env depth f c w body
    | _, _ => go env depth f c (w.bind mine true) body
  | .call g _ body =>
    match (w.atomTy g).bind retOf with
    | some .never =>
      match (said w.Γ.size).bind (tyOf env.decls w.binds) with
      | some σ => go env depth f c (w.bind (some σ) true) body
      | none => go env depth f c { w.bind (some .unit) true with nevers := w.nevers.insert w.Γ.size } body
    | r => go env depth f c (w.bind r false) body
  | .handle ret ops caps thunk body =>
    -- (Its functions are of this one's type parameters.)
    let w := match caps.mapM w.atomTy with
      | some capTys => if w.binds.isEmpty then w else
          { w with made := (ret :: ops.map (fun (p : Nat × Nat) => p.2)).foldl (fun (m : Array ((Nat × List Ty) × Binds)) g => m.push ((g, capTys), w.binds)) w.made }
      | none => w
    -- (What it gives, as the checker says it; the operations it serves,
    -- each at its effect's arguments: none, of an effect that takes none.)
    let ρ := (said w.Γ.size).bind (tyOf env.decls w.binds)
    let H : Option Row := ops.mapM fun (op, _) => do
      let (ps, _, _) ← env.decls.ops[op]?
      if ps.isEmpty then pure (op, []) else
        -- (Else at what the handled computation performs it at.)
        match w.atomTy thunk with
        | some (.fn _ _ eff _ _) => (eff.lookup op).map (op, ·)
        | _ => none
    let w := { w with hints := w.hints.push (do pure (.handler (← ρ) (← H))) }
    let w := match ρ, H, caps.mapM w.atomTy, (w.atomTy thunk).bind retOf with
      | some ρ, some H, some capTys, some σ => handlerUses env w ret ops capTys σ ρ H
      | _, _, _, _ => w
    go env depth f c (w.bind ρ false) body
  | .perform op _ body =>
    -- (What it is resumed with: as the checker says it, else the
    -- operation's, at what the code around performs it at.)
    let σ := ((said w.Γ.size).bind (tyOf env.decls w.binds)).orElse fun _ => do
      let (ps, _, result) ← env.decls.ops[op]?
      let targs ← w.eff.lookup op
      tyOf env.decls (namedAt ps targs) (← result)
    go env depth f c (w.bind σ false) body
  | .label thunk body | .guard _ thunk body | .cell _ thunk body | .cellL _ _ thunk body | .lend _ _ thunk _ _ body =>
    go env depth f c (w.bind ((w.atomTy thunk).bind retOf) false) body
  | .cancel _ body => go env depth f c (w.bind (some .unit) false) body
  | .mem op args body => go env depth f c (w.bind (memTy env w.Γ op args) false) body
  | .host id args body =>
    let σ := hostTy id args w.atomTy ((said w.Γ.size).bind (tyOf env.decls w.binds))
    go env depth f c (w.bind σ (2 ≤ id)) body

/-- What a label's scope `g` gives, its body gone through with a label of a
result not known: what it ends with where that returns. -/
partial def labelRet (env : Env) (depth : Nat) (g : Nat) (binds : Binds) (caps : List Ty) (rets : Rets) : Option Ty × Rets :=
  match fnRet env (depth + 1) g binds [.fn [.never] .never [] false none] caps [] rets with
  | (some .never, rets) | (none, rets) => (none, rets)
  | r => r

/-- `fnRet` at the type parameters `w` learned and the functions it is
going through, with what was found of the clause so far (`W.rets`): what
it finds kept there. -/
partial def W.retOf (env : Env) (depth : Nat) (w : W) (g : Nat) (params caps : List Ty) : Option Ty × W :=
  let rets := w.rets
  let w := { w with rets := {} }
  let (r, rets) := fnRet env depth g w.binds params caps w.stack rets
  (r, { w with rets })

/-- What `g` gives at what it is given and made with: its first clause's
that says. What was found at the same is taken from `rets`, and what is
found kept there: a function asked again at the same is not gone through
again, nor each it makes in turn. -/
partial def fnRet (env : Env) (depth : Nat) (g : Nat) (binds : Binds) (params caps : List Ty)
    (stack : List Nat) (rets : Rets) : Option Ty × Rets :=
  if depth > fnRetDepth then (none, rets) else
  -- (Reached again while what it gives is being found: going on from here
  -- it does not return.)
  if stack.contains g then (some .never, rets) else
  match env.p.fns[g]? with
  | none => (none, rets)
  | some fn =>
  -- (A function of its own: its type parameters of what it is given.)
  let binds := match env.selfTy[g]? with
    | some (.fn ps _) => (ps.zip params).foldl (fun b (a, p) => matchTy env.decls b a p) (implBinds env g)
    | _ => binds
  let key := (g, depth, binds, params, caps, stack)
  match rets[key]? with
  | some r => (r, rets)
  | none =>
    let (r, rets) := Id.run do
      let mut rets := rets
      for (cl, ci) in fn.clauses.zipIdx do
        let some bound := patsTysD env.decls cl.pats params | continue
        let (w, r) := go env depth g ci { Γ := (params ++ caps ++ bound).toArray.map some, binds, stack := g :: stack, rets } cl.body
        rets := w.rets
        if r.isSome then return (r, rets)
      return (none, rets)
    (r, rets.insert key r)

end

/-- A written type with `TypeExpr.asked` each the type it is asked at. -/
partial def atAsked (asked : List TypeExpr) : TypeExpr → TypeExpr
  | .asked i => (asked[i]?).getD (.asked i)
  | t => t.mapParts (atAsked asked)

/-- A type with each it reads from what traits leave to the implementations
the function is given (`TypeExpr.proj`) as those say it, at what it is
asked at where it takes types. -/
partial def expandProjs (tpl : List ((Nat × String) × TypeExpr)) : TypeExpr → TypeExpr
  | .proj j x args =>
    let args := args.map (expandProjs tpl)
    -- (Not found, or asked at no types: learned as a type parameter is.)
    if args.isEmpty then .proj j x [] else
    match tpl.lookup (j, x) with
    | some t => atAsked args t
    | none => .proj j x args
  | t => t.mapParts (expandProjs tpl)


/-- The environment of a program for the forward typing. -/
def envOf (items : List Item) (out : Elab.Output) (names : Syntax.Names) (nodeTys : Std.HashMap Syntax.FnName (Std.HashMap Nat TypeExpr))
    (nodeInsts : Std.HashMap Syntax.FnName (Std.HashMap Nat (List (InstKey × Option TypeExpr))) := {})
    (implTypes : Std.HashMap Syntax.FnName (List (String × TypeExpr)) := {})
    (projTypes : Std.HashMap Syntax.FnName (List ((Nat × String) × TypeExpr)) := {}) :
    Except String Env := do
  -- (The implementations among them say only associated types: the
  -- program's functions are lowered, without traits.)
  let g ← Elab.collectDeclared names (items.filter fun | .impl _ => false | _ => true)
  let decls := { declsOf items g with names }
  -- (Each copy's types with what it reads of its implementations' types
  -- that take types written out, `expandProjs`.)
  let ex := fun (owner : String) (te : TypeExpr) => expandProjs (((names.fn? owner).bind (projTypes[·]?)).getD []) te
  let said := out.fnNodes.fold (fun m f (owner, clauses) =>
    let base := names.root owner
    match (names.fn? owner).bind (nodeTys[·]?) <|> (names.fn? base).bind (nodeTys[·]?) with
    | none => m
    | some tys => clauses.zipIdx.foldl (fun m (locals, c) =>
        locals.foldl (fun m (i, n) => match tys[n]? with
          | some te => m.insert (f, c, i) (ex owner te)
          | none => m) m) m) {}
  let selfTy := out.fnNodes.fold (fun m f (owner, _) =>
    if out.fnNames[f]? != some s!"`{owner}`" then m else
    let base := names.root owner
    match ((names.fn? owner).bind (nodeTys[·]?) <|> (names.fn? base).bind (nodeTys[·]?)).bind (·[Flat.selfNode]?) with
    | some te => m.insert f (ex owner te)
    | none => m) {}
  let insts := out.fnNodes.fold (fun m f (owner, clauses) =>
    let base := names.root owner
    match (names.fn? owner).bind (nodeInsts[·]?) <|> (names.fn? base).bind (nodeInsts[·]?) with
    | none => m
    | some is => clauses.zipIdx.foldl (fun m (locals, c) =>
        locals.foldl (fun m (i, n) => match is[n]? with
          | some ps => m.insert (f, c, i) (ps.map fun (p, t) => (p, t.map (ex owner)))
          | none => m) m) m) {}
  let implSelf := out.fnNodes.fold (fun m f (owner, _) =>
    if out.fnNames[f]? != some s!"`{owner}`" then m else
    let base := names.root owner
    match ((names.fn? owner).bind (nodeTys[·]?) <|> (names.fn? base).bind (nodeTys[·]?)).bind (·[Flat.implSelfNode]?) with
    | some te => m.insert f te
    | none => m) {}
  -- (Not one general in a type its type does not name, `fill<S: Shelf>()`,
  -- nor an implementation's function.)
  let settled := out.fnNodes.fold (fun s f (owner, _) =>
    let base := names.root owner
    let own := match decls.fns[f]? with
      | some (tparams, _, _) => tparams.any (·.kind != .life)
      | none => false
    if own || owner != base || implSelf.contains f then s else
    match ((names.fn? owner).bind (nodeTys[·]?) <|> (names.fn? base).bind (nodeTys[·]?)).bind (·[Flat.selfNode]?) with
    | some te => if namesRigid te then s else s.insert f
    | none => s) {}
  let implTypes := out.fnNodes.fold (fun m f (owner, _) =>
    if out.fnNames[f]? != some s!"`{owner}`" then m else
    match (names.fn? owner).bind (implTypes[·]?) with
    | some ts => m.insert f ts
    | none => m) {}
  let projTypes := out.fnNodes.fold (fun m f (owner, _) =>
    match (names.fn? owner).bind (projTypes[·]?) with
    | some ts => m.insert f ts
    | none => m) {}
  let phantoms := selfTy.fold (fun m f te =>
    match decls.fns[f]? with
    | some (tparams, _, _) =>
      let shown := paramsIn te
      let ps := (tparams.filter fun p => p.kind != .life && !shown.contains p.name).map (·.name)
      if ps.isEmpty then m else m.insert f ps
    | none => m) {}
  pure { decls, p := out.program, said, names := out.fnNames, selfTy, insts, implSelf, implTypes, projTypes, phantoms, settled }

/-- A function's clause at a signature: its hints, the functions at the
signatures its closures are made at, and what it was found to give; an
error where a hint is not found. -/
def clauseAt (env : Env) (made called : Std.HashMap (Nat × List Ty) Binds) (fn ci : Nat)
    (cl : Core.Clause) (sig : FnSig) :
    Except String (List Hint × Array (Nat × FnSig) × Array ((Nat × List Ty) × Binds) × Array ((Nat × List Ty) × Binds)) := do
  let some bound := patsTysD env.decls cl.pats sig.params
    | throw s!"function {fn}: what its patterns bind is not found, at {showSig sig}"
  let Γ : Array (Option Ty) := (sig.params ++ sig.caps ++ bound).toArray.map some
  let binds := match env.decls.fns[fn]? with
    | some (tparams, annots, _) =>
      (annots.zip sig.params).foldl (fun b (a, p) => match a with
        | some te => matchTy env.decls b (rigidOf (tparams.map fun (p : Syntax.TypeParam) => p.name) te) p
        | none => b) []
    | none => []
  -- (What its signature says of the type parameters nothing else shows,
  -- first.)
  let given : Binds := ((env.phantoms.getD fn []).zip sig.targs).map fun (p, t) => (.param p, t)
  -- (Then what its own type says of them at the signature, before what a
  -- call said, which a call at other types with the same arguments says
  -- too.)
  let own := match env.selfTy[fn]? with
    | some (.fn ps r) => matchTy env.decls ((ps.zip sig.params).foldl (fun b (a, p) => matchTy env.decls b a p) []) r sig.ret
    | _ => []
  let binds := given ++ binds ++ own ++ (made.getD (fn, sig.caps) []) ++ (called.getD (fn, sig.params) [])
  let binds := binds ++ implBinds env fn
  let binds := if env.settled.contains fn then binds ++ [(.settled, .unit)] else binds
  let (w, _) := go env 0 fn ci { Γ, binds, ret := some sig.ret, eff := sig.eff } cl.body
  let localOf : Std.HashMap Nat Nat := w.hintAt.fold (fun m i h => m.insert h i) {}
  let hints ← w.hints.toList.zipIdx.mapM fun (h, k) => match h with
    | some h => pure h
    | none =>
      let why := match localOf[k]? with
        | some i => s!"local {i}: {(w.why[i]?).getD "a call that does not return, or a host operation"}"
        | none => "a handler"
      throw s!"function {fn} ({env.names[fn]?.getD "?"}): hint {k} not found ({why})"
  pure (hints, w.uses, w.made, w.called)

/-- Each declared type and operation the types use, as the certificate has
them: each at its arguments, its fields' and what it takes and is resumed
with written at those. -/
partial def declsFor (d : Decls) (types : List Ty) (rows : List (Nat × List Ty)) : Except String (List DataInst × List OpInst) := do
  let mut datas : Array DataInst := #[]
  let mut seen : Std.HashSet (Nat × List Ty) := {}
  let mut ops : Array OpInst := #[]
  let mut seenOps : Std.HashSet (Nat × List Ty) := {}
  let mut todo := types
  let mut opsTodo := rows
  -- (Each type gone through once however often it is named: the same
  -- object is seen by where it is, each held so that no other is made there.)
  let mut walked : Std.HashSet USize := {}
  let mut held : Array Ty := #[]
  let written := fun (vars : Binds) (w : TypeExpr) =>
    match tyOf d vars w with
    | some t => Except.ok t
    | none => Except.error s!"`{w.spell}` is not a type here"
  while !todo.isEmpty || !opsTodo.isEmpty do
    match opsTodo with
    | (op, targs) :: rest =>
      opsTodo := rest
      unless seenOps.contains (op, targs) do
        seenOps := seenOps.insert (op, targs)
        let some (ps, payload, result) := d.ops[op]? | throw s!"operation {op} is not declared"
        let vars := namedAt ps targs
        let payload ← payload.mapM (written vars)
        let result ← result.mapM (written vars)
        ops := ops.push ⟨op, targs, payload, result⟩
        todo := payload ++ result.toList ++ targs ++ todo
    | [] =>
      match todo with
      | t :: rest =>
        todo := rest
        if walked.contains (addrOf t) then continue
        walked := walked.insert (addrOf t)
        held := held.push t
        match t with
        | .data name args =>
          todo := args ++ todo
          if name < builtinNames && !seen.contains (name, args) then
            seen := seen.insert (name, args)
            let vars := namedAt ((d.typeParams[name]?).getD []) args
            let mut ctors : List (Nat × List Ty) := []
            for tag in d.tagsOf.getD name [] do
              let some (_, fields) := d.ctors[tag]? | throw s!"constructor {tag} is not declared"
              let fs ← fields.mapM (written vars)
              ctors := ctors ++ [(tag, fs)]
              todo := fs ++ todo
            datas := datas.push ⟨name, args, ctors⟩
        | .tuple fs => todo := fs ++ todo
        | .fn ps r eff _ env =>
          todo := ps ++ [r] ++ (env.getD []) ++ todo
          opsTodo := eff ++ opsTodo
        | .ref t => todo := t :: todo
        | _ => pure ()
      | [] => pure ()
  pure (datas.toList, ops.toList)

/-- What finding the hints of a function at a signature made (`clauseAt`,
each of its clauses), kept for the next compile: its hints, each function at
each signature its closures are made at, and what it learned of the type
parameters of those it makes and calls; each function by its stable number
(`Program.sids`). -/
structure HintsKept where
  hints : List (List Hint)
  uses : Array (UInt64 × FnSig)
  made : Array ((UInt64 × List Ty) × Binds)
  called : Array ((UInt64 × List Ty) × Binds)

/-- Each function's hints at each signature as kept (`Jobs.Table`): a job
of the function (its stable number) at the signature, whose own input is
what its callers learned of its type parameters and what it reads of the
program, as a hash: its body, what the checker said of it, and the same of
every function it names, through them (`deepKeys`); reading what the
program declares. -/
abbrev HintsJobs := Jobs.Table HintsKept

/-- For each function, a hash of what finding its hints reads of the
program: what it reads of itself (`own`: its body, as another compile knows
it, `Program.keyed`, and what the checker said of it), and the same of each
function it names, and of those they name, as far as what it gives is
looked for through them (`fnRet`, at most `fnRetDepth` deep): each round
one step further. -/
def deepKeys (refs : Array (Array Nat)) (own : Array UInt64) : Array UInt64 := Id.run do
  let mut deep := own
  for _ in [0:fnRetDepth + 2] do
    let before := deep
    deep := own.mapIdx fun f h =>
      ((refs[f]?).getD #[]).foldl (fun acc g => acc + mixHash 7 ((before[g]?).getD 0)) h
  pure deep

/-- Core's types, found forward from the checker's: each function at each
signature a closure of it is made at, from `main`, with each clause's hints,
and the declared types and operations those use. What each function at
each signature found is taken from `kept` where it reads the same (none:
nothing is kept); with what this compile found, for the next. -/
def typesOf (items : List Item) (out : Elab.Output) (names : Syntax.Names) (nodeTys : Std.HashMap Syntax.FnName (Std.HashMap Nat TypeExpr))
    (nodeInsts : Std.HashMap Syntax.FnName (Std.HashMap Nat (List (InstKey × Option TypeExpr))) := {})
    (implTypes : Std.HashMap Syntax.FnName (List (String × TypeExpr)) := {})
    (projTypes : Std.HashMap Syntax.FnName (List ((Nat × String) × TypeExpr)) := {})
    (kept : Option HintsJobs := none) (roots : List String := []) :
    Except String (Types × HintsJobs) := do
  let env ← Trace.timed "types: env" fun _ => envOf items out names nodeTys nodeInsts implTypes projTypes
  let p := out.program
  -- (`main`: run with nothing, performing nothing.)
  let (w, mainTy) := Trace.timed "types: main" fun _ => go env 0 p.fns.size 0 { binds := [(.settled, .unit)] } p.main
  let some mainTy := mainTy | throw "what `main` gives is not found"
  let localOf : Std.HashMap Nat Nat := w.hintAt.fold (fun m i h => m.insert h i) {}
  let mainHints ← w.hints.toList.zipIdx.mapM fun (h, k) => match h with
    | some h => pure h
    | none => throw s!"a hint of `main` not found ({(localOf[k]?.bind (w.why[·]?)).getD "?"})"
  -- (What finding each function's hints reads of the program, where
  -- what is found is kept: `deepKeys`; and what every one reads, what the
  -- program declares.)
  let sids := if kept.isSome then p.sids else #[]
  let bySid : Std.HashMap UInt64 Nat := sids.zipIdx.foldl (fun m (k, f) => m.insert k f) {}
  let sidOf := fun (f : Nat) => (sids[f]?).getD (hash f)
  let fnOf := fun (s : UInt64) => bySid.getD s s.toNat
  let deep : Array UInt64 := if kept.isNone then #[] else Trace.timed "types: keys" fun _ =>
    let said := env.said.fold (fun (m : Std.HashMap Nat UInt64) (f, c, i) te => m.insert f (m.getD f 0 + hash (c, i, te))) {}
    let insts := env.insts.fold (fun (m : Std.HashMap Nat UInt64) (f, c, i) ts => m.insert f (m.getD f 0 + hash (c, i, ts))) {}
    let bodies := let staticKeys := p.staticKeys
      p.fns.map fun F => hash (F.clauses.map fun c => { c with body := Program.keyed sids staticKeys c.body })
    let own := p.fns.mapIdx fun f _ => hash ((bodies[f]?).getD 0,
      said.getD f 0, insts.getD f 0, env.decls.fns[f]?, env.selfTy[f]?, env.implSelf[f]?, env.implTypes[f]?,
      env.phantoms[f]?, env.projTypes[f]?, env.settled.contains f, env.names[f]?)
    let refs := p.fns.map fun F => (F.clauses.flatMap (·.body.fnRefs)).toArray
    deepKeys refs own
  let sum := fun {κ ν : Type} [Hashable κ] [Hashable ν] [BEq κ] (m : Std.HashMap κ ν) => m.fold (fun h k v => h + hash (k, v)) (0 : UInt64)
  let declared := if kept.isNone then 0 else
    hash (env.decls.typeNames, env.decls.typeParams, sum env.decls.ctors, sum env.decls.tagsOf, sum env.decls.ops,
      sum env.decls.effectOps)
  let reads : Array (Jobs.Id × UInt64) := #[(⟨Jobs.Stage.hintsWith, 0⟩, declared)]
  let mut jobs : HintsJobs := {}
  -- (And each function C calls, `extern "C" fn`, at what it says it takes
  -- and gives, and each of the program's constants: `main` need not reach
  -- them.)
  let rootUses : List (Nat × FnSig) := roots.filterMap fun n => do
    let g ← env.names.idxOf? s!"`{n}`"
    let (tps, annots, ret) ← env.decls.fns[g]?
    guard tps.isEmpty
    let params ← annots.mapM fun a => a.bind (tyOf env.decls [])
    -- (A constant's function says nothing of what it gives: its value's
    -- type, as the checker found it.)
    let r ← match ret, env.selfTy[g]? with
      | none, some (.fn [] r) => tyOf env.decls [] r
      | _, _ => tyOf env.decls [] (ret.getD (.tuple []))
    pure (g, { caps := [], params, ret := r, eff := [] })
  let mut todo : List (Nat × FnSig) := w.uses.toList ++ rootUses
  let mut made : Std.HashMap (Nat × List Ty) Binds := w.made.foldl (fun m (k, b) => m.insert k b) {}
  let mut called : Std.HashMap (Nat × List Ty) Binds := w.called.foldl (fun m (k, b) => m.insert k b) {}
  let mut emitted : Std.HashMap Nat (List FnSig) := {}
  let mut sigs : Array SigEntry := #[]
  let mut fuel := 1000000
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match todo with
    | (fn, sig) :: rest =>
      todo := rest
      let key := { sig with eff := [] }
      if (emitted.getD fn []).contains key then continue
      emitted := emitted.insert fn (key :: emitted.getD fn [])
      let some f := p.fns[fn]? | throw s!"function {fn} does not exist"
      -- (Kept where what it reads is as it was: what its callers learned of
      -- its type parameters too.)
      let (jobKey, own) := if kept.isNone then (0, 0) else
        (mixHash (sidOf fn) (hash sig),
          mixHash ((deep[fn]?).getD 0) (hash (made.getD (fn, sig.caps) [], called.getD (fn, sig.params) [])))
      let taken := kept.bind (·.take? jobKey own reads)
      let mut hints : List (List Hint) := []
      let mut uses : Array (Nat × FnSig) := #[]
      if let some k := taken then
        jobs := jobs.put jobKey k
        hints := k.out.hints
        uses := k.out.uses.map fun (g, s) => (fnOf g, s)
        made := k.out.made.foldl (fun m ((g, ts), b) => m.insert (fnOf g, ts) b) made
        called := k.out.called.foldl (fun m ((g, ts), b) => m.insert (fnOf g, ts) b) called
      else
        let mut ms : Array ((Nat × List Ty) × Binds) := #[]
        let mut cs : Array ((Nat × List Ty) × Binds) := #[]
        for (cl, ci) in f.clauses.zipIdx do
          let (hs, us, m1, c1) ← clauseAt env made called fn ci cl sig
          hints := hints ++ [hs]
          uses := uses ++ us
          made := m1.foldl (fun m (k, b) => m.insert k b) made
          called := c1.foldl (fun m (k, b) => m.insert k b) called
          if kept.isSome then
            ms := ms ++ m1
            cs := cs ++ c1
        if kept.isSome then
          let out : HintsKept :=
            { hints, uses := uses.map fun (g, s) => (sidOf g, s),
              made := ms.map fun ((g, ts), b) => ((sidOf g, ts), b),
              called := cs.map fun ((g, ts), b) => ((sidOf g, ts), b) }
          jobs := jobs.put jobKey { own, reads, hash := mixHash own declared, out }
      sigs := sigs.push ⟨fn, sig, hints⟩
      todo := uses.toList ++ todo
      -- (What destroys a closure of it, at what destroys one of these.)
      if let some d := p.drops.lookup fn then
        todo := todo ++ [(d, dropSig sig)]
    | [] => pure ()
  let types := Trace.timed "types: all" fun _ => mainTy :: mainHints.flatMap hintTypes ++ sigs.toList.flatMap fun e =>
    e.sig.caps ++ e.sig.params ++ [e.sig.ret] ++ e.sig.eff.flatMap (·.2) ++ e.hints.flatMap (·.flatMap hintTypes)
  let rows := sigs.toList.flatMap fun e => e.sig.eff ++ e.hints.flatMap (·.flatMap hintOps)
  let (datas, ops) ← Trace.timed "types: decls" fun _ => declsFor env.decls types (rows ++ mainHints.flatMap hintOps)
  let pointers := ["PtrMut", "Ptr"].filterMap fun n => env.decls.typeIds[n]?
  let interiors := ["UnsafeCell"].filterMap fun n => env.decls.typeIds[n]?
  let slices := [("SliceMut", true), ("SliceRef", false)].filterMap fun (n, u) => (env.decls.typeIds[n]?).map (·, u)
  -- (Of each function, each parameter written as a reference, `&mut` or
  -- `&`: what native code may assume of it, `Lower.paramAttr`.)
  let refParams := env.decls.fns.fold (fun m f (_, annots, _) =>
    let rs := annots.map fun a => match a with
      | some (.ref uniq _ _) => some uniq
      | _ => none
    if rs.any (·.isSome) then m.insert f rs else m) {}
  pure (Types.withIndex { sigs, datas, pointers, interiors, slices, refParams, ops, mainHints }, jobs)
where
  hintTypes : Hint → List Ty
    | .ty t => [t]
    | .inst t ts => t :: ts
    | .handler ρ H => ρ :: H.flatMap (·.2)
  hintOps : Hint → List (Nat × List Ty)
    | .handler _ H => H
    | _ => []

end Glorious.Hints
