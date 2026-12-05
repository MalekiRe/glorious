module

public import Glorious.Check.Unify

public section

namespace Glorious.Check

open Syntax

/-! ## Declarations -/

/-- What `tr` leaves as `name` to the implementation for `subject`: kept as
written where `self` mentions a type parameter of an implementation whose
types are being read, to be answered at each use; else a fresh type found
when the implementation is. -/
def assocOf (tr : TyHead) (nameText : String) (self subject : Ty) : M Ty := do
  let name ← headOf nameText
  if (freeTys self).any (← get).projecting.contains then
    return .con (.builtin Syntax.projMark) [subject, .con tr [], .con name []]
  let a ← freshTy
  modify fun s => { s with assocUses := s.assocUses.push (tr, subject, name, a, s.owner, s.pos) }
  return a

/-- The capture variable `'static` stands for: a lifetime that is no
borrow's, nothing borrowed from a variable has it. Made where the
declarations are, before any body is checked (`checkItems`), so that every
body has the same one. -/
def staticLifetime : M Nat := do
  match (← get).staticCap with
  | some cap => pure cap
  | none =>
    let cap ← freshCap
    modify fun s =>
      { s with staticCap := some cap, rigidCaps := (cap, "'static") :: s.rigidCaps,
               monoCaps := cap :: s.monoCaps }
    pure cap

/-- The type arguments of a declared type that are not effect-row
arguments (`e: EffectRow`), which are held as `Ty.rowArg` and are not
callables. -/
def nonRowArgs (types : Std.HashMap TyHead TypeDecl) (h : TyHead) (args : List Ty) : List Ty :=
  if h == .builtin Syntax.unionMark then args.drop 1
  else match types[h]? with
    | some decl =>
      if decl.rows.any id then
        (args.zipIdx).filterMap fun (a, i) => if decl.rows.getD i false then none else some a
      else args
    | none => args

/-- The capture variables of callable types occurring inside a declared type's
field, skipping effect-row type arguments (`Ty.rowArg`). -/
partial def fieldCallables (types : Std.HashMap TyHead TypeDecl) : Ty → List Nat
  | .fn ps r _ _ cap => cap :: (ps.flatMap (fieldCallables types) ++ fieldCallables types r)
  | .con h' args => (nonRowArgs types h' args).flatMap (fieldCallables types)
  | .tuple args => args.flatMap (fieldCallables types)
  | .ref _ t _ => fieldCallables types t
  | .var _ | .rigid _ => []

mutual

/-- Read a type as written. In a declaration, a bare unknown name is a field
whose type is inferred; elsewhere it is an error. -/
partial def resolveType (params : List (String × Ty)) (decl : Bool) : TypeExpr → M Ty
  | .lifetime x => do
    match params.lookup x with
    | some t => pure t
    | none => Ty.life <$> lifetimeCap params decl (some x)
  | .name x args => do
    -- `<T as Trait>::Item`: the same, with the trait said.
    if x == Syntax.assocOfMark then
      match args with
      -- (`<R as Item>::Got<'a>`: of a lifetime, as without it; what is asked
      -- of a type is asked whatever it borrows from.)
      | [self, .name tr targs, .name name nargs] =>
        unless nargs.all (fun | .lifetime _ => true | _ => false) do
          throw s!"`<.. as {Syntax.lastSegment tr}>::{name}<..>`: only lifetimes are written after what a trait leaves"
        let self ← resolveType params decl self
        let st ← get
        match (st.head? tr).bind fun h => (st.traitShape[h]?).map (h, ·) with
        | some (trH, arity, assocs) =>
          unless arity == targs.length do
            throw s!"`<.. as {Syntax.lastSegment tr}>::{name}`: `{Syntax.lastSegment tr}` takes {arity} arguments, and is given {targs.length}"
          -- (A name nothing declares is no type a trait leaves.)
          unless ((← get).head? name).any assocs.contains do
            throw s!"`{Syntax.lastSegment tr}` leaves no `{name}` to its implementations"
          -- (Of a trait with arguments, it is asked of the type together
          -- with them, as the trait is.)
          let targs ← targs.mapM (resolveType params decl)
          let self := if targs.isEmpty then self else Ty.tuple (self :: targs)
          -- (Of a type parameter of an implementation whose types are being
          -- read: kept as written, to be answered at each use.)
          return ← assocOf trH name self self
        | none => throw s!"unknown trait `{tr}`"
      | _ => throw "`<Type as Trait>::Name` names a trait and what it leaves to an implementation"
    -- `Of<T>` in a trait's own functions: the type the trait leaves to an
    -- implementation, at these types. Each place it is written has its own
    -- answer, found where the implementation is known.
    if !args.isEmpty && (← get).gatScope.contains x then
      let asked ← args.mapM (resolveType params decl)
      if let .var id ← freshTy then
        modify fun s => { s with gatOccs := s.gatOccs.push (x, asked, id) }
        return .var id
    match params.lookup x with
    | some t =>
      if args.isEmpty then pure t else throw s!"type parameter `{x}` takes no arguments"
    | none =>
      if x == Syntax.rankedMark then
        -- `for<'a> fn(&'a T) -> R`: the callable, noted as one for every `'a`.
        let mut scope := params
        let mut lifetimes : List (Nat × String) := []
        for a in args.dropLast do
          if let .lifetime l := a then
            let cap ← freshCap
            scope := (l, Ty.life cap) :: scope
            lifetimes := lifetimes ++ [(cap, l)]
        match args.getLast? with
        | some inner =>
          match ← resolveType scope decl inner with
          | .fn ps r effs tail cap =>
            modify fun s => { s with ranked := (cap, lifetimes) :: s.ranked }
            pure (.fn ps r effs tail cap)
          | _ => throw "`for<..>` is written before the type of a callable: `for<'a> fn(&'a T) -> R`"
        | none => throw "`for<..>` is written before the type of a callable"
      else if x == "i64" then
        if args.isEmpty then pure .int else throw "`i64` takes no arguments"
      else if x == Syntax.consHead then
        -- (A tuple's first and the rest, `(H, ..R)`; a tuple once the rest is.)
        match ← args.mapM (resolveType params decl) with
        | [first, .tuple rest] => pure (.tuple (first :: rest))
        | [first, rest] => pure (.con (← headOf x) [first, rest])
        | _ => throw "a tuple's rest is written last: `(H, ..R)`"
      else if x == Syntax.snocHead then
        -- (All but a tuple's last, and its last, `(..G, X)`.)
        match ← args.mapM (resolveType params decl) with
        | [.tuple init, last] => pure (.tuple (init ++ [last]))
        | [init, last] => pure (.con (← headOf x) [init, last])
        | _ => throw "a tuple's list is written first: `(..G, X)`"
      else if x == Syntax.spreadParams then
        -- (A callable's arguments as many as a tuple has, `Fn<(..P)>`.)
        match ← args.mapM (resolveType params decl) with
        | [t] => pure (.con (← headOf x) [t])
        | _ => throw "`..` before one tuple: `Fn<(..P)>`"
      else if Syntax.isScalar x then
        if args.isEmpty then pure (.con (← headOf x) []) else throw s!"`{x}` takes no arguments"
      else
        match (((← get).head? x).bind ((← get).types[·]?)) with
        | some d =>
          -- (Its lifetimes not written, `WorldQuery<'_, Q>` or `WorldQuery<Q>`:
          -- each is one left to be found, as in a reference written `&T`.
          -- Its rows not written, `Inspect<I, A>` of `Inspect<I, A, e>`:
          -- each performs nothing, as a callable's type written without a
          -- row does, or is found where types are, `let x: Inspect<I, A>`.)
          let rows := (List.range d.arity).map fun j => d.rows.getD j false
          let lifes := d.kinds.countP id
          let nrows := rows.countP id
          let (omitLife, omitRow) :=
            if args.length == d.arity then (false, false)
            else if args.length + lifes + nrows == d.arity then (true, true)
            else if args.length + lifes == d.arity then (true, false)
            else if args.length + nrows == d.arity then (false, true)
            else (false, false)
          let (args, _) := ((d.kinds.zip rows).foldl (fun (acc, rest) (life, row) =>
              if life && omitLife then (acc ++ [some (TypeExpr.lifetime "'_")], rest)
              else if row && omitRow then (acc ++ [none], rest)
              else match rest with
                | a :: more => (acc ++ [some a], more)
                | [] => (acc, [])) (([] : List (Option TypeExpr)), args))
          if d.arity != args.length then
            throw s!"type `{x}` takes {d.arity} arguments, but is given {args.length}"
          for ((life, a), row) in (d.kinds.zip args).zip rows do
            let written := match a with
              | some (.lifetime _) => true
              | _ => false
            unless life == written do
              throw (if life then s!"type `{x}` takes a lifetime where a type is written"
                else if row then s!"type `{x}` takes a row of effects where a lifetime is written: `{"{"}Effect | e}`, or a row parameter, `e`"
                else s!"type `{x}` takes a type where a lifetime is written")
          let static ← staticLifetime
          let rowArg := fun (a : Option TypeExpr) => show M Ty from do
            match a with
            | none =>
              if decl || (← get).closedRows then pure (Ty.rowArg ⟨[], none⟩ static)
              else pure (Ty.rowArg ⟨[], some (← freshRowVar)⟩ static)
            | some .hole => pure (Ty.rowArg ⟨[], some (← freshRowVar)⟩ static)
            | some (.fn [] (.performs (.tuple []) effects)) =>
              let (effs, tail) ← resolveRow params decl effects
              pure (Ty.rowArg ⟨effs, tail⟩ static)
            | some a =>
              -- (A row parameter, `e`; the row a trait leaves, `T::Effects`.)
              match ← resolveType params decl a with
              | .fn [] _ effs tail _ => pure (Ty.rowArg ⟨effs, tail⟩ static)
              | .var v =>
                let k ← freshRowVar
                unify (.var v) (Ty.rowArg ⟨[], some k⟩ (← freshCap))
                pure (Ty.rowArg ⟨[], some k⟩ static)
              | _ => throw s!"type `{x}` takes a row of effects where a type is written: `{"{"}Effect | e}`, or a row parameter, `e`"
          let tys ← (args.zip rows).mapM fun (a, row) => do
            if row then rowArg a else resolveType params decl (a.getD .hole)
          pure (.con (← headOf x) tys)
        | none =>
          -- (Of a declaration, a name written as a variable's is, small: no
          -- type to infer. Which message is said, only: either is refused.)
          if decl && args.isEmpty && !(Syntax.lastSegment x).front.isUpper then
            throw s!"unknown type `{x}`: a declaration writes the type of each of its fields and operations' arguments, as a function's signature does (`i64`, or a type parameter it declares, `<T>`); nothing that uses it decides it"
          else if x == "Never" then throw s!"unknown type `Never`: what does not return is written `!`"
          else throw s!"unknown type `{x}`"
  -- `T::Item`: the type a trait of `T` leaves to its implementation.
  | .paramAssoc p name args => do
    let x := s!"{p}::{name}"
    let some self := params.lookup p | throw s!"unknown type `{x}`"
    -- In a trait's own declaration, `Self::Item` is the type the trait
    -- leaves open: the one every use of the trait gives its own answer
    -- for, not one answer shared by them all.
    if p == "Self" then
      if !args.isEmpty && (← get).gatScope.contains name then
        return ← resolveType params decl (.name name args)
      if let some own := params.lookup name then return own
    -- (Of a trait written of the parameter that leaves it, with its
    -- arguments: that one, before any other that leaves a type of the
    -- name, `K::Got` of `K: KindOf<T>` in an implementation of `Item`,
    -- which leaves a `Got` too.)
    let mine ← (← get).paramTraits.filterMapM fun (q, tr, targs) => do
      if q != p then return none
      let st ← get
      match (st.traitShape[tr]?).map (tr, ·) with
      | some (h, arity, assocs) => pure (if arity == targs.length && assocs.any (some · == st.head? name) then some (h, targs) else none)
      | none => pure none
    if let some (tr, targs) := (if (mine.map (·.1)).eraseDups.length == 1 then mine.head? else none) then
      let targTys ← targs.mapM (resolveType params decl)
      let base := if targTys.isEmpty then self else Ty.tuple (self :: targTys)
      -- (An unwritten lifetime in a function's result is its first
      -- reference's.)
      let asked ← args.mapM fun a => do
        match a, (← get).projElided with
        | .lifetime "'_", some c => pure (Ty.life c)
        | _, _ => resolveType params decl a
      let subject := if asked.isEmpty then base else Ty.con (.builtin Syntax.gatMark) (base :: asked)
      return ← assocOf tr name self subject
    let nameH := (← get).head? name
    let traits := (← get).traitShape.toList.filter fun (_, arity, assocs) => arity == 0 && assocs.any (some · == nameH)
    -- (Several: those written of the parameter, and what they ask of it
    -- (their supertraits), if one is: as Rust has it, ambiguous only among
    -- the parameter's bounds.)
    let st ← get
    let mut written := st.paramTraits.filterMap fun (q, tr, _) => if q == p then some tr else none
    for _ in [0:st.supers.size] do
      let more := (written.flatMap fun h => st.supers[h]?.getD []).filter (!written.contains ·)
      if more.isEmpty then break
      written := written ++ more.eraseDups
    -- (None without arguments: one with them written of the parameter,
    -- `B::Had` of `B: Bundle<S>`, asked of the type with those.)
    if traits.isEmpty then
      if let [(tr, targs)] := mine.filter (!·.2.isEmpty) then
        let subject := Ty.tuple (self :: (← targs.mapM (resolveType params decl)))
        return ← assocOf tr name self subject
    let traits := if traits.length > 1 && !written.isEmpty then
        traits.filter fun (tr, _, _) => written.contains tr
      else traits
    match traits with
    | [(tr, _, _)] =>
      -- (`F::Of<i64>`: asked at types, which go with the type asked. An
      -- unwritten lifetime in a function's result is its first
      -- reference's.)
      let asked ← args.mapM fun a => do
        match a, (← get).projElided with
        | .lifetime "'_", some c => pure (Ty.life c)
        | _, _ => resolveType params decl a
      let subject := if asked.isEmpty then self else Ty.con (.builtin Syntax.gatMark) (self :: asked)
      return ← assocOf tr name self subject
    | [] => throw s!"`{x}`: no trait leaves a type `{name}` to its implementations"
    | _ => throw s!"`{x}`: more than one trait leaves a type `{name}` to its implementations"
  | .tuple args => do
    pure (.tuple (← args.mapM (resolveType params decl)))
  | .fn ps r => do
    let ps ← ps.mapM (resolveType params decl)
    let cap ← freshCap
    -- (In a declaration, one fixed lifetime of its own, as one written is:
    -- what a function that uses the type gives it becomes it, and it does
    -- not become what one function gave, which the next would then see.)
    if decl then modify fun s => { s with monoCaps := cap :: s.monoCaps, rigidCaps := (cap, "the lifetime of a callable a type holds") :: s.rigidCaps }
    match r with
    | .performs r effects =>
      -- What it performs is said: these effects and no others, or these
      -- and whatever a row parameter stands for.
      let r ← resolveType params decl r
      let (effs, tail) ← resolveRow params decl effects
      pure (.fn ps r effs tail cap)
    | _ =>
      let r ← resolveType params decl r
      -- In a declaration, what it performs is what is written: nothing,
      -- where nothing is, as a signature says. (One shared by every function
      -- that uses the type, found from them, would make each depend on the
      -- others' bodies.)
      if decl || (← get).closedRows then pure (.fn ps r [] none cap)
      else pure (.fn ps r [] (some (← freshRowVar)) cap)
  | .performs _ _ =>
    throw "what a callable performs is written after its result: `fn(A) -> R / {Effect}`"
  | .ref uniq t life => do
    let cap ← lifetimeCap params decl life
    pure (.ref (if uniq then .uniq else .shared) (← resolveType params decl t) cap)
  | .never => throw "`!` can only be the result of an operation"
  | .hole => if decl then throw "`_` in a declaration: a declaration writes each type, as a function's signature does; nothing that uses it decides it" else freshTy
  -- (What the checker writes for the elaborator is not read back.)
  | .param _ | .general _ | .proj .. | .asked _ | .performsOpen .. | .rigid .. | .condition .. => throw "checker: a type written for the elaborator read as written"

/-- The capture variable a written lifetime stands for. Unwritten, or `'_`,
it is a new one, to be inferred; in a declaration that is one for every value
of the type. -/
partial def lifetimeCap (params : List (String × Ty)) (decl : Bool) (life : Option String) :
    M Nat := do
  let unnamed : M Nat := do
    if let some cap := (← get).elided then return cap
    let cap ← freshCap
    if decl then modify fun s => { s with monoCaps := cap :: s.monoCaps }
    pure cap
  match life with
  | none => unnamed
  | some "'_" => unnamed
  | some "'static" => staticLifetime
  | some x =>
    match params.lookup x with
    | some (.ref _ _ cap) => pure cap
    | _ => throw s!"unknown lifetime `{x}`: a lifetime is declared with the type parameters, `<{x}>`"

/-- A written row: its effects, and the row parameter that stands for the
rest of it, if one is written (`e`, `{A | e}`). -/
partial def resolveRow (params : List (String × Ty)) (decl : Bool)
    (effects : List (String × List TypeExpr)) : M (List (TyHead × List Ty) × Option Nat) := do
  -- (A row a trait leaves, named of a type parameter of an implementation
  -- being read, is one variable, as any row: not kept as written.)
  let projecting := (← get).projecting
  modify fun s => { s with projecting := [] }
  let r ← resolveRowIn params decl effects
  modify fun s => { s with projecting := projecting }
  pure r

partial def resolveRowIn (params : List (String × Ty)) (decl : Bool)
    (effects : List (String × List TypeExpr)) : M (List (TyHead × List Ty) × Option Nat) := do
  -- What stands for the rest of the row: a row parameter by its name, or
  -- the row a trait leaves to a type's implementation.
  let restOf := fun (entry : String × List TypeExpr) =>
    match entry with
    | (name, [t]) => if name == Syntax.rowMark then some t else none
    | (name, []) =>
      match params.lookup name with
      | some (.fn [] _ [] (some _) _) => some (TypeExpr.name name [])
      | _ => none
    | _ => none
  let rows := effects.filterMap restOf
  let effs ← resolveEffects params decl (effects.filter fun e => (restOf e).isNone)
  -- The row one thing written for the rest stands for.
  let one := fun (t : TypeExpr) => show M Nat from do
    let written := match t with
      | .name e [] => e
      | _ => "what is written after `|`"
    let param := match t with
      | .name e [] => params.lookup e
      | _ => none
    match param with
    | some (.fn [] _ [] (some k) _) => pure k
    | _ =>
      -- `T::Effects`, `<T as Trait>::Effects`: the row a trait of `T` leaves
      -- to its implementation, held as the type of a callable that
      -- performs it.
      let asked := match t with
        | .name e args => e == Syntax.assocOfMark && !args.isEmpty
        | .paramAssoc .. => true
        | _ => false
      if asked then
        let held ← resolveType params decl t
        match held with
        | .fn [] _ [] (some own) _ => return own
        | _ =>
          let k ← freshRowVar
          unify held (.fn [] .unit [] (some k) (← freshCap))
          return k
      throw s!"`{written}` is not a row parameter here: one is declared `{written}: EffectRow`"
  match rows with
  | [] => pure (effs, none)
  | [t] => pure (effs, some (← one t))
  | _ =>
    -- Several: a row that has each of them in it. What each is is known
    -- where the function is used, and the row is then all of them.
    let all ← freshRowVar
    for t in rows do
      let k ← one t
      modify fun s => { s with rowIncl := s.rowIncl.push (⟨[], some k⟩, ⟨[], some all⟩, whyAt s.pos "what is written after `|`") }
    pure (effs, some all)

/-- The effects written after a callable's result. An effect's arguments may
be left out, to be inferred. -/
partial def resolveEffects (params : List (String × Ty)) (decl : Bool)
    (effects : List (String × List TypeExpr)) : M (List (TyHead × List Ty)) := do
  effects.mapM fun (name, args) => do
    match (← get).head? name, (← get).effectOf? name with
    | some h, some d =>
      if args.isEmpty then
        pure (h, ← d.fresh)
      else
        unless d.tvars.length == args.length do
          throw s!"effect `{name}` takes {d.tvars.length} arguments, but is given {args.length}"
        pure (h, ← args.mapM (resolveType params decl))
    | _, _ => throw s!"unknown effect `{name}`"

end

/-- Variables for the parameters of a declaration: a type variable for each
type parameter and a capture variable for each lifetime. -/
def freshParams (params : List TypeParam) :
    M (List (String × Ty) × List Nat × List Nat) := do
  let mut pairs : Array (String × Ty) := #[]
  let mut ids : Array Nat := #[]
  let mut caps : Array Nat := #[]
  for p in generics params do
    let n := p.name
    if p.kind == .life then
      let cap ← freshCap
      pairs := pairs.push (n, Ty.life cap)
      caps := caps.push cap
    else
      match ← freshTy with
      | .var id =>
        pairs := pairs.push (n, .var id)
        ids := ids.push id
      | _ => pure ()
  pure (pairs.toList, ids.toList, caps.toList)

/-- The same for a declared type, whose rows are given at each use too
(`struct S<e: EffectRow>`): a row variable for each, held as a row is
where a type is (`Ty.rowArg`). -/
def freshTypeParams (params : List TypeParam) :
    M (List (String × Ty) × List Nat × List Nat × List Nat) := do
  let mut pairs : Array (String × Ty) := #[]
  let mut ids : Array Nat := #[]
  let mut caps : Array Nat := #[]
  let mut rvars : Array Nat := #[]
  for p in typeArgParams params do
    let n := p.name
    if p.kind == .life then
      let cap ← freshCap
      pairs := pairs.push (n, Ty.life cap)
      caps := caps.push cap
    else if p.kind == .row then
      let k ← freshRowVar
      pairs := pairs.push (n, Ty.rowArg ⟨[], some k⟩ (← staticLifetime))
      rvars := rvars.push k
    else
      match ← freshTy with
      | .var id =>
        pairs := pairs.push (n, .var id)
        ids := ids.push id
      | _ => pure ()
  pure (pairs.toList, ids.toList, caps.toList, rvars.toList)

/-- A type with every callable in it performing nothing: what a trait's
function is given performs nothing its caller would have to handle. -/
partial def closeRows : Ty → Ty
  | .var id => .var id
  | .rigid r => .rigid r
  | .con n args => .con n (args.map closeRows)
  | .tuple args => .tuple (args.map closeRows)
  | .fn ps r _ _ cap => .fn (ps.map closeRows) (closeRows r) [] none cap
  | .ref how t cap => .ref how (closeRows t) cap

/-- Every trait a type must have to have this one, through however many. -/
partial def supersAll (h : TyHead) : M (List TyHead) := do
  let declared := (← get).supers
  let rec go (fuel : Nat) (seen : List TyHead) (todo : List TyHead) : List TyHead :=
    match fuel, todo with
    | 0, _ => seen
    | _, [] => seen
    | fuel + 1, t :: rest =>
      let more := (declared.getD t []).filter fun s => !seen.contains s && s != h
      go fuel (seen ++ more) (rest ++ more)
  pure (go 64 [] [h])

/-- The same of a trait at its arguments: none (`supersAll` is of a trait
itself). -/
def supersOf (k : Syntax.TraitKey) : M (List Syntax.TraitKey) := do
  if k.plain then (← supersAll (← headOf k.base)).mapM (plainKey ·.name) else pure []

/-- The lifetimes a type names, but for `'_` and `'static`. -/
partial def lifetimesOf (t : TypeExpr) : List String :=
  (match t with
    | .lifetime x => if x != "'_" && x != "'static" then [x] else []
    | .ref _ _ (some l) => if l != "'_" && l != "'static" then [l] else []
    | _ => []) ++ t.parts.flatMap lifetimesOf

/-- Is a reference written anywhere in a type? -/
partial def writesRef : TypeExpr → Bool
  | .ref _ _ _ => true
  | .name _ args => args.any writesRef
  | .tuple args => args.any writesRef
  | .fn ps r => ps.any writesRef || writesRef r
  | .performs r _ => writesRef r
  | _ => false

/-- An effect's declaration read: its operations, each with what it is
given and gives (`declare`). -/
def declareEffect (items : List Item) (name : String) (params : List TypeParam) (ops : List OpDecl) : M Unit := do
  -- A lifetime of an effect is given where the effect is handled: what
  -- an operation gives or takes may borrow for that long.
  let (pmap, _, _) ← freshParams params
  let mut ids : List Nat := []
  let mut lifetimes : List (Option Nat) := []
  for (_, t) in pmap do
    match t with
    | .var id =>
      ids := ids ++ [id]
      lifetimes := lifetimes ++ [none]
    | .ref _ _ cap =>
      ids := ids ++ [match ← freshTy with
        | .var id => id
        | _ => 0]
      lifetimes := lifetimes ++ [some cap]
    | _ => pure ()
  -- (Known before its operations are read: one may take or give a callable
  -- that performs it, `spawn(fn() -> () / {Task})`.)
  modify fun s =>
    { s with effects := s.effects.insert (s.headOf name) ⟨ids, ops.map (·.name), lifetimes.map (·.isSome)⟩ }
  for op in ops do
    -- (Its own lifetimes, and those it does not write: not the
    -- declaration's, but each use's.)
    let before := (← get).monoCaps
    let mut own : List (String × Ty) := []
    for l in op.lifetimes do
      own := own ++ [(l, Ty.life (← freshCap))]
    let opMap := own ++ pmap
    -- (`S::Out` of a type parameter of the effect: kept as written, and
    -- answered at each use, at the type the use gives.)
    let projecting := (← get).projecting
    let written := items.findSome? fun
      | .bounds n bs => if n == name then some bs else none
      | .module _ (some inner) => inner.findSome? fun
        | .bounds n bs => if n == name then some bs else none
        | _ => none
      | _ => none
    let traitsWritten ← (written.getD []).mapM fun b => do pure (b.subject, ← headOf b.trait, b.args)
    modify fun s => { s with projecting := ids, paramTraits := traitsWritten }
    let payload ← op.payload.mapM (resolveType opMap true)
    let result ← if op.terminal then pure none
      else match op.result with
        | some t => some <$> resolveType opMap true t
        | none => pure (some Ty.unit)
    modify fun s => { s with projecting := projecting, paramTraits := [] }
    -- (Of references only: a callable it is given or gives is held to
    -- what the declaration says, as before.)
    let rec refCaps : Ty → List Nat
      | .ref _ t c => c :: refCaps t
      | .con _ args => args.flatMap refCaps
      | .tuple args => args.flatMap refCaps
      | _ => []
    let atRefs := (payload ++ result.toList).flatMap refCaps
    let made := (← get).monoCaps.filter fun c => !before.contains c && atRefs.contains c
    modify fun s => { s with monoCaps := s.monoCaps.filter (!made.contains ·) }
    let caps := made ++ own.filterMap fun (_, t) => match t with
      | .ref _ _ c => some c
      | _ => none
    -- A resumption is resumed at most once, so the most uses is one; the
    -- fewest says whether it may simply be let go.
    let must ← match op.quantity with
      | none => pure false
      | some (lower, upper) =>
        if op.terminal then
          throw s!"operation `{op.name}` does not return, so it has no resumption to say this of"
        unless upper == some 1 do
          throw s!"operation `{op.name}`: a resumption is used at most once, so write `[0, 1]` or `[1, 1]`"
        pure (lower == 1)
    if must then modify fun s => { s with anyMust := true }
    modify fun s =>
      let i := (s.headOf op.name).id
      { s with ops := s.ops.insert i ⟨s.headOf name, ids, payload, result, must, lifetimes, caps⟩,
               runOps := s.runOps.insert i result.isSome,
               runExact := if must && result.isSome then s.runExact.insert i
                 else s.runExact.erase i }

/-- A trait's declaration read: its functions' signatures (`declareTraits`). -/
def declareTrait (items : List Item) (name : String) (methods : List Syntax.MethodDecl) : M Unit := do
  if ((← get).traitFns? name).isSome then throw s!"trait `{name}` is declared twice"
  let self ← match ← freshTy with
    | .var id => pure id
    | _ => pure 0
  -- Its own type parameters, and the types it leaves to implementations:
  -- a variable each, the same in all its functions.
  let (params, assocNames) := match items.findSome? fun
      | .traitInfo n _ _ params assocs _ =>
        -- A lifetime written of a trait is a name its functions' types
        -- may use; it is no argument an implementation gives.
        if n == name then some (typeParamNames params, assocs) else none
      | _ => none with
    | some found => found
    | none => ([], [])
  let mut extra : List (String × Ty) := []
  let mut tparams : List Nat := []
  let mut assocVars : List (String × Nat) := []
  for p in params do
    if let .var id ← freshTy then
      extra := extra ++ [(p, .var id)]
      tparams := tparams ++ [id]
  -- A name its functions write after `|` in what they perform is a row
  -- it leaves to an implementation: held as the type of a callable that
  -- takes nothing, gives nothing and performs that row.
  let asRows := methods.flatMap fun md =>
    match md.ret with
    | some (.performs _ effects) => effects.filterMap fun
      | (mark, [.paramAssoc "Self" a []]) => if mark == Syntax.rowMark then some a else none
      | _ => none
    | _ => []
  let mut rowVars : List (String × Nat) := []
  for a in assocNames do
    if let .var id ← freshTy then
      if asRows.contains a then
        let k ← freshRowVar
        extra := extra ++ [(a, .fn [] .unit [] (some k) (← freshCap))]
        rowVars := rowVars ++ [(a, k)]
      else extra := extra ++ [(a, .var id)]
      assocVars := assocVars ++ [(a, id)]
  -- (In front of what was there, which is kept as it was where it had no
  -- shape of this trait.)
  modify fun s => { s with traitShape := s.traitShape.insert (s.headOf name) (tparams.length, assocNames.map s.headOf) }
  let mut index := 0
  for md in methods do
    let (m, params, ret, uses, ownNames) := (md.name, md.params, md.ret, md.uses, md.generics)
    -- (The type parameters of its own: a variable each.)
    let mut mparams : List (String × Nat) := []
    -- (A lifetime among them is one of its lifetimes, as any written.)
    for g in typeParamNames ownNames do
      if let .var id ← freshTy then mparams := mparams ++ [(g, id)]
    modify fun s => { s with gatScope := assocNames, gatOccs := #[] }
    if ((((← get).head? m).bind ((← get).methods[·]?))).isSome then
      throw s!"`{m}` is declared twice as a function of a trait"
    -- A trait's function has no body its lifetimes could be found from,
    -- so the unwritten ones are one: what it gives may borrow whatever
    -- anything it takes borrows. A lifetime written with a name is its own.
    let named := (params ++ ret.toList).flatMap lifetimesOf
    let mut scope : List (String × Ty) :=
      ("Self", .var self) :: extra ++ mparams.map fun (g, id) => (g, Ty.var id)
    for l in named.eraseDups do
      scope := scope ++ [(l, Ty.life (← freshCap))]
    let one ← freshCap
    -- (Where nothing it gives is a reference, nothing ties what it takes
    -- together: each unwritten lifetime is then its own.)
    modify fun s => { s with elided := if (ret.map writesRef).getD false then some one else none }
    -- (A type another trait of `Self` leaves, `Self::Store` of a trait
    -- this one asks: kept as written, for each implementation and use.)
    -- (And one of what the trait leaves or of its parameters, `<Self::
    -- Components as Registers<S>>::Out`: so each use has its own.)
    modify fun s => { s with projecting := self :: scope.filterMap fun
      | (_, .var id) => some id
      | _ => none }
    let ps ← params.mapM fun p => closeRows <$> resolveType scope false p
    -- What it performs, where the trait says: those effects, and the
    -- row it leaves to an implementation if it names one.
    let (ret, row) ← match ret with
      | some (.performs r effects) => do
        let (effs, tail) ← resolveRow scope false effects
        pure (some r, (⟨effs, tail⟩ : Row))
      | other => pure (other, (⟨[], none⟩ : Row))
    let r ← match ret with
      | some r => closeRows <$> resolveType scope false r
      | none => pure .unit
    modify fun s => { s with elided := none, projecting := [] }
    let written := scope.filterMap fun
      | (l, .ref _ _ cap) => some (cap, l)
      | _ => none
    let gats := (← get).gatOccs.toList
    modify fun s => { s with gatScope := [], gatOccs := #[] }
    let st ← get
    let sig : MethodSig :=
      ⟨st.headOf name, index, self, ps, r, (one, "'_") :: written, tparams, assocVars.map (fun (a, v) => (st.headOf a, v)), row,
        rowVars.map (fun (a, v) => (st.headOf a, v)), mparams, gats.map (fun (a, ts, v) => (st.headOf a, ts, v)), uses⟩
    modify fun s => { s with methods := s.methods.insert (s.headOf m) sig }
    index := index + 1
  modify fun s => { s with traits := s.traits.insert (s.headOf name) (methods.map (·.1)) }

/-- An implementation read from its own text: what it is for, on what
conditions, and what it leaves to its trait said (`declareTraits`), with
the number of its head's arguments. Whether it is one another is, or
overlaps one, is told after (`addImpl`). -/
def readImpl (params : List TypeParam) (tr : Syntax.TraitKey) (head : Traits.Head) (args : List String) (context : List Syntax.Cond)
    (methods : List Item) (uses : List (String × Nat × Option Nat)) (fixedWritten : List (Nat × Syntax.TypeExpr))
    (blanket : Option String) (askedOnly : Bool) (rowWritten : List (String × List Syntax.TypeExpr) := []) :
    M (ImplDecl × Nat) := do
  -- (Its key numbered in the table, as every key the checker reads is.)
  let tr ← numberKey tr
  let what := s!"`impl {tr.shown} for {head}`"
  -- `tr` is the trait at the arguments the implementation gives it.
  let base := tr.base
  let names ← match (← get).traitFns? base with
    | some ns => pure ns
    | none => throw s!"{what}: unknown trait `{base}`"
  let arity ← match head with
    | .tuple _ => pure args.length
    | .cons | .anyFn => pure 2
    -- (A function's, with what it gives after what it is given; a
    -- reference's, with what it is to.)
    | .fn _ => pure args.length
    | .ref _ => pure 1
    -- (One for every type, `impl<T: Show> Print for T`: for `T`.)
    | .blanket => pure 1
    | .named n => if n == "i64" || Syntax.isScalar n then pure 0 else match (((← get).head? n).bind ((← get).types[·]?)) with
      | some d => pure d.arity
      | none => throw s!"{what}: unknown type `{head}`"
    | _ => throw s!"{what}: unknown type `{head}`"
  unless args.length == arity do
    throw s!"{what}: `{head}` takes {arity} type arguments, but is given {args.length}"
  -- (A type parameter that is no argument of the head is inside a type
  -- one of them has to be, or among the trait's own.)
  unless args.eraseDups.length == args.length && args.all (fun a => params.any (·.name == a)) do
    throw s!"{what}: the arguments of `{head}` must be the type parameters after `impl`, each once"
  -- A condition is a trait of one of the head's arguments; or, said
  -- with the trait's own arguments or of a type parameter inside an
  -- argument, one kept apart (`extra`, below).
  let general := fun (c : Syntax.Cond) => !args.contains c.subject || !c.trait.written.isEmpty
  let ctx ← (context.filter (!general ·)).mapM fun c => do
    let t' := c.trait.base
    unless ((← get).traitFns? t').isSome do throw s!"{what}: unknown trait `{t'}`"
    match args.idxOf? c.subject with
    | some j => pure (← headOf t', j)
    | none => throw s!"{what}: `{c.subject}` is not one of its type parameters"
  -- A type parameter said to have a trait has every trait that one needs.
  let mut closed : List (TyHead × Nat) := []
  for (t', j) in ctx do
    for s in t' :: (← supersAll t') do
      unless closed.contains (s, j) do closed := closed ++ [(s, j)]
  -- A function of the implementation may let go of a value of one of
  -- its type parameters: it is given how each is destroyed.
  -- (A lifetime is no value: there is nothing to destroy of one.)
  let ctx := closed ++ ((List.range args.length).filter fun j =>
      !closed.contains (.builtin Syntax.destroyTrait, j) && !(params.any fun p => some p.name == args[j]? && (p.kind == .life || p.kind == .row))).map
    fun j => (.builtin Syntax.destroyTrait, j)
  let given := methods.filterMap fun
    | .fn m _ _ _ _ => some m
    | _ => none
  for m in names do
    unless given.contains m do throw s!"{what} lacks the function `{m}`"
  for m in given do
    unless names.contains m do throw s!"{what}: `{m}` is not a function of `{tr}`"
  unless given.eraseDups.length == given.length do
    throw s!"{what} gives a function twice"
  -- A callable that takes hold of a value with a `drop` has to be
  -- called: what is and is not used is then counted, as it is where a
  -- program declares something that has to be used.
  if tr == Syntax.dropKey then modify fun s => { s with anyMust := true }
  -- The arguments it gives its trait, and the types the trait leaves to it.
  let (arityOfTrait, assocNames) := ((((← get).head? base).bind ((← get).traitShape[·]?))).getD (0, [])
  let (pmap, _, _) ← freshParams params
  let pvars := pmap.filterMap fun
    | (p, .var id) => some (p, id)
    | _ => none
  -- A row parameter, `impl<e: EffectRow> .. for Job<e>`: a variable for the
  -- head's argument there, as a type parameter has, and the row it stands
  -- for in the implementation's types (`ImplDecl.rvars`).
  let mut pmap := pmap
  let mut pvars := pvars
  let mut rvars : List (String × Nat × Nat) := []
  for p in params.filter (·.kind == .row) do
    let k ← freshRowVar
    if let .var v ← freshTy then
      pmap := pmap ++ [(p.name, Ty.rowArg ⟨[], some k⟩ (← staticLifetime))]
      pvars := pvars ++ [(p.name, v)]
      rvars := rvars ++ [(p.name, v, k)]
  unless tr.written.length == arityOfTrait do
    throw s!"{what}: `{base}` takes {arityOfTrait} type arguments"
  let mut targs : List Ty := []
  for body in tr.written do
    targs := targs ++ [← zonk (← resolveType pmap false body)]
  -- An implementation that gives its trait arguments made of its own
  -- type parameters is for the type at all of them: it is the only one
  -- of the trait for the type.
  -- (Or of its own lifetimes, `impl<'a> Add<&'a str> for String`.)
  let generic := targs.any fun t => !(freeTys t).isEmpty || !(freeCaps t).isEmpty
  -- The conditions kept apart, in the implementation's type parameters.
  let mut extra : List (TyHead × List Ty × Ty) := []
  -- (What a trait leaves to implementations, of the implementation's own
  -- type parameters, is kept as written, to be answered at each use:
  -- `<H as Touches>::List: Concat<..>`.)
  modify fun s => { s with projecting := pmap.filterMap fun (_, t) => match t with
    | .var id => some id
    | _ => none }
  for c in context do
    if general c then
      let (p, t') := (c.subject, c.trait.base)
      unless ((← get).traitFns? t').isSome do throw s!"{what}: unknown trait `{t'}`"
      let subject ← match pmap.lookup p, c.subjectTy with
        | some t, _ => pure t
        | none, some body => zonk (← resolveType pmap false body)
        | none, none => throw s!"{what}: `{p}` is not one of its type parameters"
      let arity := (((((← get).head? t').bind ((← get).traitShape[·]?))).map (·.1)).getD 0
      if c.trait.written.length < arity then
        throw s!"{what}: `{Syntax.lastSegment t'}` takes arguments: `{p}: {Syntax.lastSegment t'}<..>`"
      let mut cargs : List Ty := []
      for body in c.trait.written.take arity do
        cargs := cargs ++ [← zonk (← resolveType pmap false body)]
      extra := extra ++ [(← headOf t', cargs, subject)]
  modify fun s => { s with projecting := [] }
  -- A type parameter inside one of the head's arguments (`H` of
  -- `(Column<H>, R)`): its functions may let go of a value of it too, so
  -- it is given how that is destroyed, as a head's argument is.
  -- (Not of a callable's parameters and result: a callable holds no
  -- value of those to destroy. Nor of a list of types.)
  if !(match head with | .fn _ => true | _ => false) then
    let said := context.filterMap fun c => if c.trait.base == Syntax.destroyTrait then some c.subject else none
    for p in typeParamNames params do
      if !args.contains p && !said.contains p then
        if let some subject := pmap.lookup p then
          extra := extra ++ [(.builtin Syntax.destroyTrait, [], subject)]
  -- (A value is destroyed knowing only its type's shape and how its
  -- parts are: a `Drop` may ask its type parameters for traits without
  -- arguments, which every value of the type then has to have, and no
  -- more. Rust asks the same: as the type's declaration does.)
  if tr == Syntax.dropKey && extra.any (·.1 != .builtin Syntax.destroyTrait) then
    throw s!"{what}: a `Drop` may ask its type parameters only for traits without arguments; keep what it needs in the value instead (a callable made where the trait is known)"
  let mut assocs : List (TyHead × Ty) := []
  let mut gatParams : List (TyHead × List (Bool × Nat)) := []
  for aH in assocNames do
    let a := aH.name
    match methods.findSome? fun
        | .typeAlias n takes body => if n == a then some (takes, body) else none
        | _ => none with
    | some (takes, body) =>
      -- What an implementation gives is said, as Rust has it: every type
      -- it gives is known before any function's body is checked.
      if let .hole := body then
        throw s!"{what}: `type {a} = _;`: an implementation says what each type it gives is: write it, `type {a} = ..;`"
      -- (`type Of<T> = [T];`: what it takes, a variable each.)
      let mut own : List (String × Ty) := []
      let mut ids : List (Bool × Nat) := []
      for p in generics takes do
        if p.kind == .life then
          let cap ← freshCap
          own := own ++ [(p.name, Ty.life cap)]
          ids := ids ++ [(true, cap)]
        else if let .var id ← freshTy then
          own := own ++ [(p.name, .var id)]
          ids := ids ++ [(false, id)]
      unless ids.isEmpty do gatParams := gatParams ++ [(aH, ids)]
      -- (`K::Got` of a type parameter: of the trait written of it here,
      -- `K: KindOf<T>`, with its arguments.)
      let written ← context.mapM fun c => do pure (c.subject, ← headOf c.trait.base, c.trait.written)
      let projecting := pmap.filterMap fun (_, t) => match t with
        | .var id => some id
        | _ => none
      modify fun s => { s with projecting := projecting, paramTraits := written }
      -- A row of several rows, `type Effects = {| e, <I as Iterator>::Effects};`:
      -- each kept as the type of a callable that performs it, the rows a
      -- trait leaves kept as written, to be answered at each use; together,
      -- what each performs (`Syntax.unionMark`).
      let union ← match body with
        | .fn [] (.performs (.tuple []) effects) =>
          let tails := effects.filterMap fun
            | (m, [t]) => if m == Syntax.rowMark then some t else none
            | _ => none
          let plain := tails.all fun
            | .name x [] => (pmap.lookup x).any fun | .fn [] _ [] (some _) _ => true | _ => false
            | _ => false
          if tails.length < 2 && plain then pure none
          else
            let (effs, _) ← resolveRow (own ++ pmap) false (effects.filter (·.1 != Syntax.rowMark))
            let parts ← tails.mapM (resolveType (own ++ pmap) false)
            let static ← staticLifetime
            pure (some (match effs, parts with
              | [], [one] => one
              | _, _ => Ty.con (.builtin Syntax.unionMark) (Ty.rowArg ⟨effs, none⟩ static :: parts)))
        | _ => pure none
      let said ← match union with
        | some t => pure t
        | none => resolveType (own ++ pmap) false body
      modify fun s => { s with projecting := [], paramTraits := [] }
      assocs := assocs ++ [(aH, said)]
    | none => throw s!"{what} does not say what `{a}` is: write `type {a} = ..;`"
  for m in methods do
    if let .typeAlias n _ _ := m then
      unless n.startsWith "%" || assocNames.any (some · == (← get).head? n) do
        throw s!"{what}: `{n}` is not a type `{base}` leaves to an implementation"
  -- What the functions it is for perform, as it says.
  let (row, _) ← resolveRow pmap false rowWritten
  -- The arguments fixed by the name the implementation was written for.
  let mut fixed : List (Nat × Ty) := []
  for (j, body) in fixedWritten do
    if j < arity then fixed := fixed ++ [(j, ← resolveType pmap false body)]
  -- What its conditions say of types left to implementations.
  let mut equal : List (Nat × TyHead × TyHead × Ty × List Ty) := []
  let mut extraEqual : List (Ty × TyHead × TyHead × Ty) := []
  for c in context do
    for (name, body) in c.equal do
      let (subject, asked) := (c.subject, c.trait.base)
      let left : List TyHead := (((((← get).head? asked).bind ((← get).traitShape[·]?))).map (·.2)).getD []
      unless left.any (some · == (← get).head? name) do
        throw s!"{what}: `{Syntax.lastSegment asked}` leaves no type `{name}` to its implementations"
      match args.idxOf? subject with
      | some j =>
        -- (The trait's own arguments go with the type asked of, as
        -- below: `Rest: Concat<Other, Joined = J>` is asked of `Rest` at
        -- `Other`.)
        let arity := (((((← get).head? asked).bind ((← get).traitShape[·]?))).map (·.1)).getD 0
        let mut cargs : List Ty := []
        for b in c.trait.written.take arity do
          cargs := cargs ++ [← zonk (← resolveType pmap false b)]
        equal := equal ++ [(j, ← headOf asked, ← headOf name, ← resolveType pmap false body, cargs)]
      | none =>
        -- (Of another type parameter, or of a type made of them.)
        let whole ← match pmap.lookup subject, c.subjectTy with
          | some t, _ => pure t
          | none, some b => zonk (← resolveType pmap false b)
          | none, none => throw s!"{what}: `{subject}` is not one of its type parameters"
        -- (The trait's own arguments go with the type asked of.)
        let arity := (((((← get).head? asked).bind ((← get).traitShape[·]?))).map (·.1)).getD 0
        let mut cargs : List Ty := []
        for b in c.trait.written.take arity do
          cargs := cargs ++ [← zonk (← resolveType pmap false b)]
        let whole := if cargs.isEmpty then whole else Ty.tuple (whole :: cargs)
        extraEqual := extraEqual ++ [(whole, ← headOf asked, ← headOf name, ← resolveType pmap false body)]
  let dictFn ← fnName (Syntax.implDictName tr.spelled head)
  pure ({ trait := tr, head, params := args, context := ctx, methods, uses, blanket, askedOnly,
          dictFn, targs, assocs, pvars, fixed, equal, generic, extra,
          gatParams, extraEqual, typeParams := params, rvars, row }, arity)

/-- An implementation read (`readImpl`) added to those before it: not one of
them again, and none that a type fits with neither asking more. -/
def addImpl (im : ImplDecl) (arity : Nat) : M Unit := do
  let (tr, head, args, targs, fixed, pvars, extra) := (im.trait, im.head, im.params, im.targs, im.fixed, im.pvars, im.extra)
  let base := tr.base
  let what := s!"`impl {tr.shown} for {head}`"
  if (← get).kimpls.has tr head then
    throw s!"`{tr.shown}` is implemented twice for `{head}`"
  -- (Among those of its trait's name for its type: `implsByHead`.)
  let st ← get
  let same := ((st.implsByHead.getD (st.headOf base, head) #[]).filterMap (st.impls[·]?)).find? fun I =>
    I.trait == tr && I.head == head
  if let some other := same then
    unless fixed.isEmpty && other.fixed.isEmpty do
      throw s!"{what}: `{head}` already has an implementation of `{base}`, under this name or another of its names; a type has one"

  -- Chosen by fitting types: where an implementation has a condition
  -- kept apart, or shares its trait and type with another; and where one
  -- is for every type, which is fitted where no other is (`blanketAt`).
  let shared := !(← implsOfHead tr.head head).isEmpty
  if !extra.isEmpty || shared || (match head with | .fn _ | .ref _ | .blanket => true | _ => false) then
    modify fun s => { s with patterned := true }
  -- Two implementations of a trait for one type: no type is both's
  -- (`From<i64>`, `From<String>`), or one asks more of the type than the
  -- other (`Wrap<i64>`, `Wrap<T>`), and is then the one for the types it
  -- fits. Not the same twice, and not two that some type fits with
  -- neither asking more.
  let patternOf := fun (targs : List Ty) (fixed : List (Nat × Ty)) (params : List String)
      (pvars : List (String × Nat)) =>
    targs ++ (List.range arity).map fun j =>
      match fixed.lookup j with
      | some t => t
      | none => (((params[j]?).bind fun p => pvars.lookup p).map Ty.var).getD (.var 0)
  let mine := patternOf targs fixed args pvars
  let others ← implsOfHead tr.head head
  for other in others do
    if other.targs.length == targs.length then
      let theirs := patternOf other.targs other.fixed other.params other.pvars
      let narrower := (Ty.fitsAll (other.pvars.map (·.2)) theirs mine []).isSome
      let wider := (Ty.fitsAll (pvars.map (·.2)) mine theirs []).isSome
      if narrower && wider then
        throw s!"`{other.trait.shown}` is implemented twice for `{head}`"
      if !narrower && !wider && (Ty.meetAll mine theirs []).isSome then
        throw s!"`impl {tr.shown} for {bareName head.spell}`: some type fits this and another implementation of `{other.trait.shown}` for `{bareName head.spell}` both, and neither asks more of it than the other: say which is for those, with an implementation for just them"
  let ctxKeys ← im.context.mapM fun (c, j) => do pure (← plainKey c.name, j)
  modify fun s =>
    { s with
      implsByBase := s.implsByBase.insert (s.headOf base) ((s.implsByBase.getD (s.headOf base) #[]).push s.impls.size)
      implsByHead := s.implsByHead.insert (s.headOf base, head) ((s.implsByHead.getD (s.headOf base, head) #[]).push s.impls.size)
      impls := s.impls.push im
      kimpls := s.kimpls.push ⟨tr, head, arity, ctxKeys⟩ }


/-- An implementation read (`readImpl`): a callable in what it is for
performs what is written of it, nothing where nothing is, as in a
function's signature. -/
def declareImpl (i : Syntax.ImplOf Item) : M (ImplDecl × Nat) := do
  modify fun s => { s with closedRows := true }
  tryKeep
    (do
      let r ← readImpl i.params i.trait i.head i.args i.context i.methods i.uses i.fixed i.blanket i.askedOnly i.row
      modify fun s => { s with closedRows := false }
      pure r)
    fun e => do
      modify fun s => { s with closedRows := false }
      throwThe Syntax.Said e

/-- Read the traits and their implementations. Types are declared by now.
Each implementation is read from its own text, a job each (`each`, the
checker's jobs: `Check.checkEach`); then added to those before it, in
order (`addImpl`). -/
def declareTraits (items : List Item)
    (each : List (Syntax.ImplOf Item) → (Syntax.ImplOf Item → M (Array (Syntax.ImplOf Item × ImplDecl × Nat))) →
      M (Array (Syntax.ImplOf Item × ImplDecl × Nat)) :=
      fun xs f => xs.foldlM (fun acc x => do pure (acc ++ (← f x))) #[]) : M Unit := do
  -- `Drop` is the compiler's: its function is run on what a variable holds
  -- when the variable's block ends.
  let dropSelf ← match ← freshTy with
    | .var id => pure id
    | _ => pure 0
  let dropCap ← freshCap
  unless ((← get).traitFns? "Drop").isSome do
    modify fun s =>
      { s with
        traits := s.traits.insert (s.headOf "Drop") ["drop"]
        methods := s.methods.insert (s.headOf "drop") ⟨s.headOf "Drop", 0, dropSelf, [.ref .uniq (.var dropSelf) dropCap], .unit, [], [], [], ⟨[], none⟩, [], [], [], []⟩ }
  for item in items do
    if let .trait name methods := item then
      declareTrait items name methods
  for item in items do
    if let .traitInfo name supers .. := item then
      for s in supers do
        unless ((← get).traitFns? s).isSome do
          throw s!"trait `{name}`: unknown trait `{s}`"
        if s == name || (← supersAll (← headOf s)).contains (← headOf name) then
          throw s!"trait `{name}` would need a type to have `{name}` to have it, through `{s}`"
      modify fun st => { st with supers := st.supers.insert (st.headOf name) (supers.map st.headOf) }
  -- (One refused is said with what else is refused, `St.declFailed`; what
  -- names its type is not read.)
  let refused := fun (i : Syntax.ImplOf Item) (e : Syntax.Said) =>
    (modify fun s => { s with declFailed := s.declFailed.push ([i.head.spell], e) } : M Unit)
  let read ← each (items.filterMap fun | .impl i => some i | _ => none) fun i => do
    tryCatchThe Syntax.Said (do pure #[(i, ← declareImpl i)]) fun e => do refused i e; pure #[]
  -- (Not put back where one is refused: it changes nothing before it is.)
  for (i, im, arity) in read do
    tryKeep (addImpl im arity) (refused i)
  -- Every type can be destroyed: by nothing at all, by its own `Drop` and
  -- then its parts', or part by part. Said as an implementation for each
  -- type, on condition that each type parameter can be destroyed, and that
  -- what its `Drop` asks is met.
  unless ((← get).traitFns? Syntax.destroyTrait).isSome do
    modify fun s => { s with traits := s.traits.insert (s.headOf Syntax.destroyTrait) [Syntax.destroyFn] }
  let builtin : List (Traits.Head × Nat × List Nat) := Syntax.destroyHeads.map fun
    | .tuple n => (.tuple n, n, List.range n)
    | h => (h, 0, [])
  let st ← get
  let declared := st.types.toList.map fun (head, decl) =>
    let name := head.name
    -- (which of its parameters are types, and in a field: one in none,
    -- `PtrMut<T>`'s `T`, has nothing of its own to destroy)
    let sigs := decl.ctors.filterMap fun c => (st.head? c).bind (st.ctors[·]?)
    let inField := fun (j : Nat) => sigs.isEmpty || sigs.any fun sig =>
      match sig.tvars[j]? with
      | some v => sig.fields.any fun f => (freeTys f).contains v
      | none => true
    (Traits.Head.named name, decl.arity, (List.range decl.arity).filter fun j => decl.kinds[j]? != some true && decl.rows[j]? != some true && inField j)
  let heads := builtin ++ declared
  for (head, arity, typeParams) in heads do
    unless (← get).kimpls.has Syntax.destroyKey head do
      let own := typeParams.map fun j => (Syntax.destroyKey, j)
      let drops := ((← get).kimpls.firstFor Syntax.dropKey head).map (·.context)
      let keys := own ++ (drops.getD []).filter (!own.contains ·)
      let ctx ← keys.mapM fun (c, j) => do pure (← headOf c.base, j)
      let dictFn ← fnName (Syntax.implDictName Syntax.destroyTrait head)
      modify fun s =>
        { s with
          implsByBase := s.implsByBase.insert (s.headOf Syntax.destroyTrait)
            ((s.implsByBase.getD (s.headOf Syntax.destroyTrait) #[]).push s.impls.size)
          implsByHead := s.implsByHead.insert (s.headOf Syntax.destroyTrait, head)
            ((s.implsByHead.getD (s.headOf Syntax.destroyTrait, head) #[]).push s.impls.size)
          impls := s.impls.push
            ⟨Syntax.destroyKey, head, [], none, false, (List.range arity).map (s!"T{·}"), ctx, [],
              dictFn, [], [], [], [], [], false, [], [], [], [], [], []⟩
          kimpls := s.kimpls.push ⟨Syntax.destroyKey, head, arity, keys⟩ }
  -- What `Traits.coherent` asks of the implementations.
  unless Traits.noOverlapFast (← get).kimpls.impls.toList do
    throw "two implementations are for the same trait and type"
  unless Traits.noConsOverlapFast (← get).kimpls.impls.toList do
    let impls := (← get).kimpls.impls.toList
    let tr := ((impls.find? fun J => impls.any fun I => Traits.overlapsView I J).map (·.trait.base)).getD ""
    throw s!"`{bareName tr}` is implemented for every length, `(H, ..R)` or `fn(..P) -> R`, and for a tuple or a function of one length: each has one implementation"
  -- A type that has a trait has the traits that one needs, on no more
  -- conditions than it has the first.
  let kimpls := (← get).kimpls
  -- (Made side by side with the implementations, one for each: `impls`.)
  for (I, im) in kimpls.impls.toList.zip (← get).impls.toList do
    for s in ((((← get).head? im.trait.base).bind ((← get).supers[·]?)).getD []).map (·.name) do
      match kimpls.find (← plainKey s) I.head I.arity with
      | some (_, J) =>
        for c in J.context do
          unless I.context.contains c do
            throw s!"`impl {I.trait} for {bareName I.head.spell}` needs `{s}` of the same type, and `impl {s} for {bareName I.head.spell}` asks `{c.1}` of a type parameter that this one does not"
      | none =>
        throw s!"`impl {I.trait} for {bareName I.head.spell}`: a type that has `{I.trait}` has `{s}`, and there is no `impl {s} for {bareName I.head.spell}`"

/-- The declarations of `items`: names first, then each type's fields and
each effect's operations, from its own text, a job each (`each`, the
checker's jobs: `Check.checkEach`), then what is said of how often a type
is used. -/
def declare (items : List Item) (each : List Item → (Item → M Unit) → M Unit := fun xs f => xs.forM f) : M Unit := do
  -- What each trait leaves to its implementations, first: an effect's
  -- operation may name it of the effect's type parameters (`S::Out`).
  for item in items do
    if let .traitInfo n _ _ params assocs pdefaults := item then
      unless (← get).traitShape.contains ((← get).headOf n) do
        let all := generics params
        let params := typeParamNames params
        modify fun s => { s with traitShape := s.traitShape.insert (s.headOf n) (params.length, assocs.map s.headOf) }
        -- (Those that are the trait's type where not written: by their
        -- place among the types.)
        let selfs := pdefaults.filterMap fun d =>
          if d.ty matches .name "Self" [] then some ((all.take d.at_).filter (·.kind == .type)).length else none
        unless selfs.isEmpty do
          modify fun s => { s with selfDefaults := s.selfDefaults.insert (s.headOf n) selfs }
  -- Names first, so that declarations may refer to each other.
  for item in items do
    match item with
    | .enum name params ctors =>
      if ((((← get).head? name).bind ((← get).types[·]?))).isSome then throw s!"type `{name}` is declared twice"
      let kinds := (typeArgParams params).map (·.kind == .life)
      let rows := (typeArgParams params).map (·.kind == .row)
      let head ← headOf name
      modify fun s =>
        { s with types :=
            s.types.insert head ⟨kinds.length, ctors.map (·.1), kinds, [], rows⟩ }
    | .struct name params _ =>
      if ((((← get).head? name).bind ((← get).types[·]?))).isSome then throw s!"type `{name}` is declared twice"
      let kinds := (typeArgParams params).map (·.kind == .life)
      let rows := (typeArgParams params).map (·.kind == .row)
      let head ← headOf name
      modify fun s =>
        { s with types := s.types.insert head ⟨kinds.length, [name], kinds, [], rows⟩ }
    | .alias name b e => modify fun s =>
      { s with aliases := s.aliases.insert (s.headOf name) (b, e), runAliases := s.runAliases.insert (s.headOf name).id (b, e) }
    | .coerce name _ => modify fun s => match s.fn? name with
      | some f => { s with coercing := s.coercing ++ [f] }
      | none => s
    -- (One the program left out names nothing: not in the table.)
    | .unsafeFn name => modify fun s => match s.head? name with
      | some h => { s with unsafeFns := s.unsafeFns.insert h.id }
      | none => s
    | .attr .unsafeMethod [_, m] => modify fun s => { s with unsafeMethods := s.unsafeMethods.insert (s.headOf m) }
    | .fieldNames ctor names _ =>
      unless names.isEmpty do
        modify fun s => match s.head? ctor with
          | some h => { s with fieldNames := s.fieldNames.insert h (names.map fun n => (s.headOf n).id) }
          | none => s
    | _ => pure ()
  -- (A declaration refused is said with what else is refused, and what
  -- names it is not checked: `St.declFailed`.)
  let refused := fun (names : List String) (e : Syntax.Said) =>
    (modify fun s => { s with declFailed := s.declFailed.push (names, e) } : M Unit)
  let ownText := items.filter fun
    | .enum .. | .struct .. | .effect .. => true
    | _ => false
  each ownText fun item => do
    match item with
    | .enum name params ctors =>
      let (pmap, ids, caps, rvars) ← freshTypeParams params
      let kinds := (typeArgParams params).map (·.kind == .life)
      let rows := (typeArgParams params).map (·.kind == .row)
      let result := Ty.con (← headOf name) (pmap.map (·.2))
      for (c, fields) in ctors do
        match ← (tryCatchThe Syntax.Said (some <$> fields.mapM (resolveType pmap true)) fun e => do refused (name :: ctors.map (·.1)) (e.ofFn c); pure none) with
        | some fields =>
          modify fun s =>
            { s with ctors := s.ctors.insert (s.headOf c) ⟨name, ids, fields, result, caps, kinds, rvars, rows⟩,
                     runCtors := s.runCtors.insert (s.headOf c).id }
        | none => pure ()
    | .struct name params fields =>
      let (pmap, ids, caps, rvars) ← freshTypeParams params
      let kinds := (typeArgParams params).map (·.kind == .life)
      let rows := (typeArgParams params).map (·.kind == .row)
      match ← (tryCatchThe Syntax.Said (some <$> fields.mapM (resolveType pmap true)) fun e => do refused [name] (e.ofFn name); pure none) with
      | some fields =>
        let head ← headOf name
        modify fun s =>
          { s with ctors := s.ctors.insert (s.headOf name) ⟨name, ids, fields, .con head (pmap.map (·.2)), caps, kinds, rvars, rows⟩,
                   runCtors := s.runCtors.insert (s.headOf name).id }
      | none => pure ()
    | .effect name params ops =>
      tryCatchThe Syntax.Said (declareEffect items name params ops) fun e => refused (name :: ops.map (·.name)) (e.ofFn name)
    | _ => pure ()
  for item in items do
    match item with
    | .use head lower upper =>
      unless ((((← get).head? head).bind ((← get).types[·]?))).isSome do
        throw s!"`impl Use` for `{head}`: there is no such declared type"
      if (← get).useDecls.contains ((← get).headOf head) then
        throw s!"`impl Use` for `{head}` is written twice"
      -- The language has three: any number of uses, at most one, and exactly
      -- one (specification 7.1). At least one is counted here as well.
      unless lower ≤ 1 && (upper == some 1 || upper == none) do
        throw s!"`impl Use` for `{head}`: a type is used any number of times (`[0, infinity]`), at most once (`[0, 1]`) or exactly once (`[1, 1]`); the language has no other count"
      if lower == 1 then modify fun s => { s with anyMust := true }
      modify fun s => { s with useDecls := s.useDecls.insert (s.headOf head) (lower == 1, upper == some 1) }
    | _ => pure ()
  -- A callable kept in a type said to be used at most once is called at
  -- most once (exactly once, of one used exactly once), as Rust's
  -- `Box<dyn FnOnce()>`: so said of its capture, for every use of the type.
  -- (Any other is called any number of times, `Box<dyn Fn()>`: `checkGroup`.)
  let saidHere := items.filterMap fun
    | .use head _ _ => some head
    | _ => none
  let static := (← get).staticCap
  let types := (← get).types
  for (h, (must, once)) in (← get).useDecls.toList do
    let head := h.name
    if once && saidHere.contains head then
      let ctors := ((types[h]?).map (·.ctors)).getD []
      for c in ctors do
        if let some sig := (((← get).head? c).bind ((← get).ctors[·]?)) then
          for cap in sig.fields.flatMap (fieldCallables types) do
            unless static == some (← findCap cap) do
              captures cap .once
              if must then captures cap .must
  -- A type each constructor of which holds a value of the type itself, with
  -- nothing between, has no value that can be built: its layout does not end
  -- (specification 5). A type is founded if one of its constructors holds
  -- only founded values; what is not a declared type is.
  let s ← get
  let rec heads : Ty → List String
    | .con n _ => [n.name]
    | .tuple ts => ts.flatMap heads
    | _ => []
  let ctorsOf := fun (n : String) => ((((s.head? n).bind (s.types[·]?))).map (·.ctors)).getD []
  let mut founded : List String := (s.types.toList.filter fun (_, d) => d.ctors.isEmpty).map (·.1.name)
  let mut changed := true
  let mut fuel := s.types.size + 1
  while changed && fuel > 0 do
    changed := false
    fuel := fuel - 1
    for (h, d) in s.types do
      let n := h.name
      unless founded.contains n do
        let ok := d.ctors.any fun c =>
          match ((s.head? c).bind (s.ctors[·]?)) with
          | some sig => (sig.fields.flatMap heads).all fun h =>
              founded.contains h || (((s.head? h).bind (s.types[·]?))).isNone
          | none => true
        if ok then
          founded := n :: founded
          changed := true
  for item in items do
    let name := match item with
      | .enum name _ _ => some name
      | .struct name _ _ => some name
      | _ => none
    if let some name := name then
      unless founded.contains name || (ctorsOf name).isEmpty do
        throw s!"type `{name}` holds a value of itself in every constructor, so no value of it can be built: give it a constructor that does not, or hold the value in an `Array` or behind a reference"

/-- A constructor's field types and result type at fresh type arguments. -/
def instCtor (sig : CtorSig) : M (List Ty × Ty) := do
  let tm ← sig.tvars.mapM fun id => do
    pure (id, ← freshTy)
  let cm ← sig.cvars.mapM fun c => do
    pure (c, ← freshCap)
  let rm ← sig.rvars.mapM fun k => do
    pure (k, ← freshRowVar)
  pure (sig.fields.map (subst tm rm cm), subst tm rm cm sig.result)

/-- An operation's payload and result types at the given effect arguments. -/
def instOp (sig : OpSig) (inst : List Ty) (own : List (Nat × Nat) := []) : List Ty × Option Ty :=
  let tm := sig.tvars.zip inst
  -- A lifetime of the effect is the one it is given; one of the operation's
  -- own is this use's (`own`).
  let cm := own ++ (sig.lifetimes.zip inst).filterMap fun
    | (some cap, .ref _ _ given) => some (cap, given)
    | _ => none
  (sig.payload.map (subst tm [] cm), sig.result.map (subst tm [] cm))

/-- A length as the type of a `[T; N]` says it, `B1<B1<Z>>` of 3. -/
def lengthTy : Nat → Nat → Ty
  | 0, _ => .con (.builtin "Z") []
  | _, 0 => .con (.builtin "Z") []
  | fuel + 1, k => .con (.builtin (if k % 2 == 0 then "B0" else "B1")) [lengthTy fuel (k / 2)]

/-- `[a, b, c]` in a pattern: the constructor of a `[T; 3]`, of so many
elements, each of the element's type, its length the pattern's. -/
def arraySig (n : Nat) : M (Option CtorSig) := do
  let some sig := (← get).ctors[TyHead.builtin "Fixed"]? | return none
  let elem := sig.fields.headD .unit
  pure (some { sig with fields := List.replicate n elem, result := .con (.builtin "Fixed") [elem, lengthTy 64 n] })

/-- Resolve a constructor by its already-numbered `TyHead`, following constructor
aliases without string hash lookups on every identifier in `resolveName`. -/
partial def resolveCtorHead (h : TyHead) (qual : Option String) : M (Option (String × CtorSig)) := do
  let s ← get
  match s.ctors[h]? with
  | some sig =>
    match qual with
    | some q =>
      if q == sig.owner then pure (some (h.name, sig))
      else throw s!"`{h.name}` is not a constructor of `{q}`"
    | none => pure (some (h.name, sig))
  | none =>
    match (s.aliases[h]?.map fun ((b, e) : Flat.Body × Flat.ExprId) => b.expr (b.aliasValue e) : Option Flat.FExpr) with
    | some (.name q yn) =>
      match s.headI? yn with
      | some yh => resolveCtorHead yh q
      | none => pure none
    | _ => pure none

partial def resolveCtor (name : String) (qual : Option String) : M (Option (String × CtorSig)) := do
  match (← get).head? name with
  | some h => resolveCtorHead h qual
  | none => pure none

end Glorious.Check
