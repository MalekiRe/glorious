module

public import Glorious.Syntax.Ast
public import Glorious.Syntax.FlatOps
public import Glorious.Trace
public import Glorious.Jobs
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# What is settled before a program is checked

A type alias is another way to write a type, not a type: every use is replaced
by what it stands for, and the checker never sees one. This is done once the
names of the program are resolved, so an alias is found like any other name.
-/

public section

namespace Glorious.Syntax

/-- The type with these lifetimes left out of its references. -/
partial def elideLifetimes (lifes : List String) : TypeExpr → TypeExpr
  | .ref uniq t life => .ref uniq (elideLifetimes lifes t) (if life.any lifes.contains then none else life)
  | t => t.mapParts (elideLifetimes lifes)

/-- What each declared type says of its type parameters a use need not
write (`Item.typeDefaults`), by its name. -/
abbrev Defaults := Std.HashMap String (List TypeDefault × Option Nat)

mutual

/-- A type with every alias in it written out. `seen` are the aliases being
written out already: one that stands for itself has no meaning. `defaulted`:
the types with defaults, each with whether one is of a place among the
types. `bound`: the type parameters in scope where the type is written,
which a declared type or alias of the same name does not stand for (a
program's `enum E<T = i64>` is not the prelude's `Result<T, E>`'s `E`). -/
partial def expandTypeExpr (aliases : Std.HashMap String (List TypeParam × TypeExpr))
    (defaults : Defaults) (seen : List String) (bound : List String) : TypeExpr → Except String TypeExpr
  | .name x args => do
    if args.isEmpty && bound.contains x then return .name x []
    let mut args ← args.mapM (expandTypeExpr aliases defaults seen bound)
    -- A declared type whose last parameter is `..T`: what is written from
    -- there on is one tuple.
    let some (ds, variadic) := defaults[x]? | expandNamed aliases defaults seen bound x args
    if let some k := variadic then args := args.take k ++ [.tuple (args.drop k)]
    -- A declared type written with fewer arguments than it has parameters:
    -- the rest are what its declaration says they are where not written.
    -- (Of a use that writes no lifetime, by the place among the types,
    -- which are what the default is given.)
    let written := args.any fun | .lifetime _ => true | _ => false
    let byTypes := !written && ds.any (·.lives > 0)
    repeat
      let n := args.length
      match ds.find? fun d => if byTypes then d.lives > 0 && d.at_ - d.lives == n else d.at_ == n with
      | some d =>
        let params := if byTypes then d.earlier.filter (·.kind == .type) else d.earlier
        let given := (params.map (·.name)).zip args
        args := args ++ [← expandTypeExpr aliases defaults seen bound (substTypeExpr given d.ty)]
      | none => break
    expandNamed aliases defaults seen bound x args
  | .tuple args => .tuple <$> args.mapM (expandTypeExpr aliases defaults seen bound)
  | .fn ps r => do
    pure (.fn (← ps.mapM (expandTypeExpr aliases defaults seen bound)) (← expandTypeExpr aliases defaults seen bound r))
  | .performs r effects => do
    let effects ← effects.mapM fun (e, args) => do
      pure (e, ← args.mapM (expandTypeExpr aliases defaults seen bound))
    pure (.performs (← expandTypeExpr aliases defaults seen bound r) effects)
  | .ref uniq t life => do pure (.ref uniq (← expandTypeExpr aliases defaults seen bound t) life)
  | t => pure t

/-- A named type, its arguments written out, with the alias it is written out. -/
partial def expandNamed (aliases : Std.HashMap String (List TypeParam × TypeExpr))
    (defaults : Defaults) (seen : List String) (bound : List String) (x : String) (args : List TypeExpr) :
    Except String TypeExpr := do
    match aliases[x]? with
    | none => pure (.name x args)
    | some (params, body) =>
      if seen.contains x then throw s!"type alias `{x}` stands for itself"
      let all := generics params
      let params := genericParams params
      -- (Its lifetimes not written, `Res<T>` of `type Res<'a, T> = &'a T`:
      -- each is left out where the alias is used, as in a written `&T`.)
      let lifes := (all.filter (·.kind == .life)).map (·.name)
      let (params, body) := if !lifes.isEmpty && args.length + lifes.length == params.length
        then (typeParamNames all, elideLifetimes lifes body) else (params, body)
      unless params.length == args.length do
        throw s!"type alias `{x}` takes {params.length} arguments, but is given {args.length}"
      expandTypeExpr aliases defaults (x :: seen) bound (substTypeExpr (params.zip args) body)

end


/-- The size and alignment of a type that mentions no type parameter, where
its structure says them without asking anything (`staticLayout`): `none`
where it does not (a type parameter, or one not declared). -/
partial def staticLayout (fields : Std.HashMap String (List TypeParam × List (List TypeExpr)))
    (seen : List String) : TypeExpr → Option (Nat × Nat)
  | .name x args =>
    if x == rankedMark then some (16, 8)
    else if x == "i64" then some (8, 8)
    else if let some w := scalars.lookup x then
      let b := match w with
        | some bits => bits.natAbs / 8
        | none => if x == "f32" || x == "char" then 4 else 8
      some (b, b)
    else if seen.contains x then some (8, 8)
    else match fields[x]? with
      | some (ps, cs) =>
        if ps.length != args.length then none else
        let m := (ps.map (·.name)).zip args
        let tagged := cs.length > 1
        let variant := fun (fs : List TypeExpr) => fs.foldlM (init := (if tagged then (1, 1) else (0, 1))) fun (s, a) f => do
          let (fs', fa) ← staticLayout fields (x :: seen) (substTypeExpr m f)
          let fa := max fa 1
          let start := (s + fa - 1) / fa * fa
          pure (start + fs', max a fa)
        let vs := cs.mapM variant
        vs.map fun vs =>
          let (s, a) := vs.foldl (fun (s, a) (s', a') => (max s s', max a a')) (if tagged then (1, 1) else (0, 1))
          ((s + a - 1) / a * a, a)
      | none => none
  | .tuple args =>
    args.foldlM (init := ((0 : Nat), (1 : Nat))) (fun (s, a) f => do
      let (fs, fa) ← staticLayout fields seen f
      let fa := max fa 1
      let start := (s + fa - 1) / fa * fa
      pure (start + fs, max a fa)) |>.map fun (s, a) => ((s + a - 1) / a * a, a)
  | .ref .. => some (8, 8)
  | .fn .. | .performs .. => some (16, 8)
  | _ => none

/-- Is a field's type said, not a bare field name whose type is left to be
found: of a type there is, or a type parameter. -/
partial def typedField (known : Std.HashSet String) (ps : List String) : TypeExpr → Bool
  | .name x args => x.startsWith "%" || ((known.contains x || ps.contains x || x.contains ':') && args.all (typedField known ps))
  | .tuple args => args.all (typedField known ps)
  | _ => true

/-- A type with `Self::Name` in it written `<Self as Trait<..>>::Name`, of
the implementation's own trait and type. -/
partial def selfAssocs (self : TypeExpr) (tr : String) (targs : List TypeExpr) : TypeExpr → TypeExpr
  | .paramAssoc "Self" name [] => .name assocOfMark [self, .name tr targs, .name name []]
  | t => t.mapParts (selfAssocs self tr targs)

namespace Flat


/-- What the front end's passes made of items before (`kept`), and what
they make now (`made`, where `keep`): each pass's result for one item, a
job (`Jobs`) of the pass and what the item declares, whose own input is the
item, reading what the pass reads of the program besides it. A compile that
changed one function's body makes that one anew. -/
structure FrontJobs where
  kept : Jobs.Table (List Item) := {}
  made : Array (UInt64 × Jobs.Kept (List Item)) := #[]
  keep : Bool := false

/-- A hash of a map's entries, whatever their order. -/
def unorderedHash {κ ν : Type} [BEq κ] [Hashable κ] [Hashable ν] (m : Std.HashMap κ ν) : UInt64 :=
  m.fold (init := 7) fun h k v => h + hash (k, v)

/-- What `make` gives, or what the job of `key` made before from `own`,
reading the program as `read` says. -/
def FrontJobs.take (m : FrontJobs) (key read : UInt64) (own : Unit → UInt64) (make : Unit → List Item) : List Item × FrontJobs :=
  -- (Where nothing was kept and nothing is to be, made: its own input, which
  -- can be all of an item, is not hashed.)
  if m.kept.isEmpty && !m.keep then (make (), m) else
  let (v, k) := m.kept.run key (own ()) #[(⟨Jobs.Stage.frontReads, 0⟩, read)] make
  (v, if m.keep then { m with made := m.made.push (key, k) } else m)

/-- What the type written before `::` of `Type<A>::f(..)`, `written`, makes
the type parameters `params` of the type `f` is a function of, `pattern`,
added to `σ`: none where the two cannot be one type. (A lifetime is
neither written nor matched: a use need not write it.) -/
partial def matchOwnAt (params : List String) (σ : Std.HashMap String TypeExpr) (pattern written : TypeExpr) :
    Option (Std.HashMap String TypeExpr) :=
  let all := fun (σ : Std.HashMap String TypeExpr) (ps ws : List TypeExpr) =>
    (ps.zip ws).foldlM (fun σ (p, w) => matchOwnAt params σ p w) σ
  let typesOf := fun (ts : List TypeExpr) => ts.filter fun | .lifetime _ => false | _ => true
  match pattern, written with
  | _, .hole => some σ
  | .name x [], w =>
    if params.contains x then
      match σ[x]? with
      | none | some .hole => some (σ.insert x w)
      | some t => if t == w then some σ else none
    else match w with
      | .name y bs => if x == y && (typesOf bs).isEmpty then some σ else none
      | _ => none
  | .name x as, .name y bs => if x == y then all σ (typesOf as) (typesOf bs) else none
  | .tuple as, .tuple bs => if as.length == bs.length then all σ as bs else none
  | .fn ps r, .fn qs s => if ps.length == qs.length then all σ (ps ++ [r]) (qs ++ [s]) else none
  | .ref u t _, .ref v s _ => if u == v then matchOwnAt params σ t s else none
  | p, w => if p == w then some σ else none

/-- Each `Type<A>::f(..)` of a body (`ownAtMark`) written as what it is
(each alias written out): of a function of the type's own (one of
`selves`, which says the type each is a function of at its type
parameters, `Body.ownSelf`), the call with its types written for those
parameters, the type's matched against the type written, and the types
written after `f`, `Type<A>::f<B>(..)`, for its own ones, in order; of a
constructor of the type, or a name that stands for one (`ctors`, each with
its type's name), `Option<i64>::Some(3)`, the value it makes said to be of
the type written, as `let x: Type<A> = ..` says it. -/
def ownAtCalls (selves : Std.HashMap String (List TypeParam × TypeExpr)) (ctors : Std.HashMap String String)
    (expand : TypeExpr → Except String TypeExpr) (b : Body) : Except String Body := do
  if !b.anyAscription then return b
  let mut b := b
  for i in [0:b.exprs.size] do
    let .call cid f #[value, tyAt] := b.expr i | continue
    unless b.mark? f == some .inst do continue
    let .tuple (.name m [written] :: own) := b.typeAt tyAt | continue
    unless m == ownAtMark do continue
    let callee := match b.expr value with
      | .call _ g _ => g
      | _ => value
    -- (Its name as the resolver left it: the whole name, or a type's
    -- function by the type and its own name, `B` and `with`, the checker's
    -- to find.)
    let .name qual (.text name) := b.expr callee
      | throw s!"`{written.spell}::..` names no function or constructor of the type"
    let names := name :: (qual.map (s!"{·}::{name}")).toList
    let member := lastSegment name
    match names.findSome? fun n => selves[n]? with
    | some (ps, self) =>
      let named := (ps.filter (·.kind matches .type | .row)).map (·.name)
      let some σ := matchOwnAt named {} self written
        | throw s!"`{written.spell}::{member}`: `{member}` is a function of `{self.spell}`, which `{written.spell}` is not"
      let mut rest := own
      let mut tys : Array TypeExpr := #[]
      for p in named do
        match σ[p]? with
        | some t => tys := tys.push t
        | none =>
          match rest with
          | t :: more =>
            tys := tys.push t
            rest := more
          | [] => tys := tys.push .hole
      unless rest.isEmpty do
        throw s!"`{written.spell}::{member}` is given {own.length} type{if own.length == 1 then "" else "s"} of its own, and has {own.length - rest.length}"
      b := { b with exprs := b.exprs.set! tyAt (.type (.tuple tys.toList)) }
    | none =>
    -- (Its head as the type is named, through the aliases written: `Option`
    -- is `Result`.)
    let whole ← expand written
    let head := match whole with
      | .name h _ => some h
      | _ => none
    match names.findSome? (ctors[·]?), head with
    | some owner, some h =>
      unless owner == h do
        throw s!"`{written.spell}::{member}`: `{member}` is a constructor of `{owner}`, which `{written.spell}` is not"
      unless own.isEmpty do
        throw s!"`{written.spell}::{member}`: a constructor takes no types of its own; they are its type's, written before `::`"
      -- (Marks of its own: what the parser made may be shared.)
      let (ascribe, b1) := b.add (.mark .ascribe)
      let (ty, b2) := b1.add (.type whole)
      b := { b2 with exprs := b2.exprs.set! i (.call cid ascribe #[value, ty]) }
    | _, _ =>
      throw s!"`{written.spell}::{member}`: the types written before `::` are a type's, for a function of its own (`impl {written.spell} \{ fn {member} .. }`)"
  pure b

/-- A program without its type aliases: each use is what the alias stands for. -/
partial def expandAliases (items : List Item) (memo : FrontJobs := {}) : Except String (List Item × FrontJobs) := do
  let aliases := items.filterMap fun
    | (.typeAlias name params body) => some (name, params, body)
    | _ => none
  let mut seen : Std.HashSet String := {}
  for (name, _, _) in aliases do
    if seen.contains name then throw s!"type alias `{name}` is declared twice"
    seen := seen.insert name
  -- A type the program declares is that type, whatever an alias of the same
  -- name would have stood for.
  let declared : Std.HashSet String := .ofList (items.filterMap fun
    | (.enum name _ _) => some name
    | (.struct name _ _) => some name
    | _ => none)
  let aliases := aliases.filter fun (name, _, _) => !declared.contains name
  let defaultsList := items.filterMap fun
    | (.typeDefaults type ds variadic) => some (type, ds, variadic)
    | _ => none
  let defaults : Defaults := defaultsList.foldl (fun m (x, ds, v) => m.insert x (ds, v)) {}
  let byName : Std.HashMap String (List TypeParam × TypeExpr) :=
    aliases.foldl (fun m (name, ps, body) => if m.contains name then m else m.insert name (ps, body)) {}
  -- (A type written where these type parameters are in scope.)
  let tyIn := fun (bound : List String) => expandTypeExpr byName defaults [] bound
  let ty := tyIn []
  -- (Each function of a type's own, with the type it is a function of:
  -- `ownAtCalls`.)
  let selves : Std.HashMap String (List TypeParam × TypeExpr) ← items.foldlM (init := {}) fun m item => match item with
    | .fn name ps _ _ b => match b.ownSelf with
      | some t => do pure (m.insert name (ps, ← tyIn (genericParams ps) t))
      | none => pure m
    | _ => pure m
  -- (The type parameters of each function and trait, in scope in what is
  -- written of them apart: `Item.bounds`, a trait's functions.)
  let paramsOf : Std.HashMap String (List String) := items.foldl (init := {}) fun m item => match item with
    | .fn name ps .. => m.insert name (genericParams ps)
    | .traitInfo name _ _ ps .. => m.insert name (genericParams ps)
    | .impl whole => whole.methods.foldl (init := m) fun m method => match method with
      | .fn name ps .. => m.insert name (genericParams (whole.params ++ ps))
      | _ => m
    | _ => m
  -- (Each constructor, with its type's name; and each name given a
  -- constructor or a value one makes, `let Some = Ok`, `let None =
  -- Err(())`, with that type: `ownAtCalls`.)
  let unpub : Item → Item := fun
    | .pub _ i => i
    | i => i
  let declaredCtors : Std.HashMap String String := items.foldl (init := {}) fun m item => match unpub item with
    | .enum name _ cs => cs.foldl (fun m (c, _) => m.insert c name) m
    | .struct name _ _ => m.insert name name
    | _ => m
  let ctors : Std.HashMap String String := items.foldl (init := declaredCtors) fun m item => match unpub item with
    | .alias name b value =>
      let rec head (fuel : Nat) (e : ExprId) : Option String := match fuel with
        | 0 => none
        | fuel + 1 => match b.expr e with
          | .name _ (.text c) => declaredCtors[c]?
          | .call _ g args =>
            if b.isMark g .ascribe || b.isMark g .global then (args[0]?).bind (head fuel) else head fuel g
          | _ => none
      match head 8 value with
      | some owner => m.insert name owner
      | none => m
    | _ => m
  -- An argument of an implementation's type that is not one of its type
  -- parameters is a type: `impl T for Option<i64>`. It is fixed, as an
  -- argument another name of the type fixes is.
  let concrete := fun (whole : ImplOf Item) => do
    let mut newArgs : Array String := #[]
    let mut fresh : Array TypeParam := #[]
    let mut fixed := whole.fixed
    for (a, j) in whole.args.zipIdx do
      if whole.params.any (·.name == a) || (match whole.head with | .tuple _ => true | _ => false) then newArgs := newArgs.push a
      else
        let name := s!"%fixed{j}"
        newArgs := newArgs.push name
        fresh := fresh.push { name }
        fixed := fixed ++ [(j, ← ty (.name a []))]
    pure (Item.impl { whole with params := whole.params ++ fresh.toList, args := newArgs.toList, fixed })
  let rec item (bound : List String) : Item → Except String Item
    -- (What is said of a type parameter: `F: Fn<(i64,), Output = Bool>`.)
    | .bounds f bs => do
      let ty := tyIn (bound ++ paramsOf.getD f [])
      pure (.bounds f (← bs.mapM fun b => do
        pure { b with args := ← b.args.mapM ty, assoc := ← b.assoc.mapM fun (n, t) => do pure (n, ← ty t) }))
    | (.enum name ps ctors) => do
      let ty := tyIn (genericParams ps)
      pure ((.enum name ps (← ctors.mapM fun (c, fields) => do pure (c, ← fields.mapM ty))))
    | (.struct name ps fields) => do pure ((.struct name ps (← fields.mapM (tyIn (genericParams ps)))))
    | (.effect name ps ops) => do
      let ty := tyIn (genericParams ps)
      let ops ← ops.mapM fun op => do
        pure { op with payload := ← op.payload.mapM ty, result := ← op.result.mapM ty }
      pure ((.effect name ps ops))
    | .fn name ps annots ret b => do
      let ty := tyIn (bound ++ genericParams ps)
      pure (.fn name ps (← annots.mapM fun a => a.mapM ty) (← ret.mapM ty) (← ownAtCalls selves ctors ty (← mapTypes ty b)))
    | (.trait name methods) => do
      let own := paramsOf.getD name []
      pure ((.trait name (← methods.mapM fun md => do
        let ty := tyIn (own ++ genericParams md.generics)
        pure { md with params := ← md.params.mapM ty, ret := ← md.ret.mapM ty })))
    | .impl whole@{ params := ps, trait := tr, head := head, args := args, context := context, methods := methods, .. } => do
      let bound := genericParams ps
      let ty := tyIn bound
      let tr := TraitKey.at tr.base tr.nth (← tr.written.mapM ty)
      let context ← context.mapM (·.mapTypesM ty)
      let methods ← methods.mapM fun
        | (.typeAlias name aps body) => do pure ((.typeAlias name aps (← tyIn (bound ++ genericParams aps) body)))
        | m => item bound m
      let fixed ← whole.fixed.mapM fun (j, t) => do pure (j, ← ty t)
      -- For a type whose last parameter is `..T`: the arguments written from
      -- there on are one tuple, an argument the implementation fixes.
      let (ps, args, fixed) := match (defaults[head.spell]?).bind (·.2) with
        | some k =>
          let parts := (args.drop k).zipIdx.map fun (a, i) =>
            if ps.any (·.name == a) then argOf ps a else (fixed.lookup (k + i)).getD (.name a [])
          let rest := fixed.filter fun (j, _) => j < k
          let name := s!"%fixed{k}"
          (ps.filter (fun p => !((List.range args.length).drop k |>.any (s!"%fixed{·}" == p.name))) ++ [{ name }],
            args.take k ++ [name], rest ++ [(k, .tuple parts)])
        | none => (ps, args, fixed)
      let whole := { whole with params := ps, trait := tr, args, context, methods, fixed }
      -- An implementation for another name of a type, `impl T for
      -- Option<A>`, is one for the type the name stands for, with the
      -- arguments the name fixes said beside it.
      match (match head with | .named h => byName[h]? | _ => none) with
      | some (aps, .name target targs) =>
        let given := (genericParams aps).zip args
        let mut newArgs : Array String := #[]
        let mut fresh : Array TypeParam := #[]
        let mut fixed := whole.fixed
        for (targ, j) in targs.zipIdx do
          let named := match targ with
            | .name p [] | .lifetime p => given.lookup p
            | _ => none
          match named with
          | some a => newArgs := newArgs.push a
          | none =>
            let name := s!"%fixed{j}"
            newArgs := newArgs.push name
            fresh := fresh.push { name }
            fixed := fixed ++ [(j, ← ty targ)]
        concrete { whole with params := ps ++ fresh.toList, head := .named target, args := newArgs.toList, fixed }
      | _ => concrete whole
    -- A name given a value with its type written, `let Just: fn(Int) ->
    -- Option<Int> = Ok;`.
    | .alias name b value => do
      let (b, value) ← mapTypesOf ty b value
      pure (.alias name (← ownAtCalls selves ctors ty b) value)
    | i => pure i
  let rest := items.filter fun
    | (.typeAlias _ _ _) | (.typeDefaults ..) => false
    | _ => true
  -- (Each item made from it, the aliases and the types declared.)
  let ctx := mixHash (hash "aliases") (mixHash (hash (aliases, defaultsList)) (unorderedHash (declared.fold (init := ({} : Std.HashMap String Unit)) fun m n => m.insert n ())))
  let ctx := mixHash ctx (mixHash (unorderedHash selves) (mixHash (unorderedHash ctors) (unorderedHash paramsOf)))
  let mut out : Array Item := #[]
  let mut memo := memo
  for i in rest do
    -- (Where nothing was kept and nothing is to be, the item alone: what a
    -- job is keyed by is not worked out.)
    if memo.kept.isEmpty && !memo.keep then
      out := out.push (← item [] i)
      continue
    -- (The job of what the item declares: its own input the item whole.)
    let (key, own) := (mixHash (hash "aliases") (hash i.declared), hash i)
    let reads := #[(⟨Jobs.Stage.frontReads, 0⟩, ctx)]
    let (v, k) ← memo.kept.runE key own reads fun _ => do pure [← item [] i]
    out := out ++ v.toArray
    if memo.keep then memo := { memo with made := memo.made.push (key, k) }
  pure (out.toList, memo)

/-- The heads a type can have without being declared, with type parameters
for their parts: `i64` and the scalars, then `declared`, then tuples,
callables and references. -/
def builtinHeads (declared : List (String × List TypeParam) := []) : List (Traits.Head × List TypeParam) :=
  let params := fun (n : Nat) => (List.range n).map fun i => ({ name := s!"T{i}" } : TypeParam)
  [(.named "i64", [])] ++ scalars.map (fun (n, _) => (.named n, [])) ++ declared.map (fun (n, ps) => (.named n, ps))
    ++ (List.range 9).map (fun n => (.tuple n, params n))
    ++ (List.range 7).map (fun n => (.fn n, params (n + 1)))
    ++ [(.ref false, [{ name := "T" }]), (.ref true, [{ name := "T" }])]

/-- `NilRepresented` (the prelude's) for each type that is nothing (one
constructor, each field a type parameter, asked it too, or of a type that is
nothing itself, and no `drop` to run): each declared type's right after its
declaration, and the tuples' right after the trait's. In place, so that the
prelude's are the same, item for item, in a program as where the prelude is
checked alone. (What a type takes in memory is its layout, from its type:
`Lower.Layout`.) -/
def writeNils (items : List Item) (memo : FrontJobs := {}) : List Item × FrontJobs := Id.run do
  let rec flatAll : List Item → List Item
    | [] => []
    | .module _ (some body) :: rest => flatAll body ++ flatAll rest
    | .pub _ inner :: rest => flatAll (inner :: rest)
    | item :: rest => item :: flatAll rest
  let all := flatAll items
  unless all.any (fun | (.trait n _) => n == nilTrait | _ => false) do return (items, memo)
  let fieldsOf : Std.HashMap String (List TypeParam × List (List TypeExpr)) := all.foldl (init := {}) fun m item =>
    match item with
    | (.struct n ps fs) => m.insert n (generics ps, [fs])
    | (.enum n ps cs) => m.insert n (generics ps, cs.map (·.2))
    | _ => m
  let count := 0
  -- (The types a field may be of: those declared, and those with none.)
  let known : Std.HashSet String := Std.HashSet.ofList (fieldsOf.toList.map (·.1) ++ ["i64"] ++ scalars.map (·.1)
    ++ all.filterMap fun | .typeAlias n _ _ => some n | _ => none)
  let dropped := all.filterMap fun
    | .impl { trait := tr, head := h, .. } => if tr.base == "Drop" then some h else none
    | _ => none
  -- (The implementation for one head; none for a type with a field whose
  -- type is left to be found.)
  let implFor := fun (head : Traits.Head) (ps : List TypeParam) =>
    let fresh : List TypeParam := ps.zipIdx.map fun (p, j) =>
      if p.kind == .life then { name := s!"'%l{j}", kind := .life } else { name := s!"%l{j}" }
    let untyped := match fieldsOf[head.spell]? with
      | some (ps, cs) => cs.any (·.any (!typedField known (ps.map fun (p : TypeParam) => p.name) ·))
      | none => false
    if untyped then [] else
    let shape : Option (List TypeParam × List (List TypeExpr)) := match head with
      | .tuple _ => some (ps, [ps.map fun p => TypeExpr.name p.name []])
      | _ => fieldsOf[head.spell]?
    match shape with
    | some (hps, [fs]) =>
      let isParam := fun (f : TypeExpr) => match f with
        | .name x [] => hps.any fun (p : TypeParam) => p.name == x
        | _ => false
      let nothing := fun (f : TypeExpr) => isParam f || (staticLayout fieldsOf [head.spell] f).any (·.1 == 0)
      if !dropped.contains head && fs.all nothing then
        let m := (hps.map fun (p : TypeParam) => p.name).zip (fresh.map fun (p : TypeParam) => p.name)
        let asked := (fs.filterMap fun f => match f with
          | .name x [] => m.lookup x
          | _ => none).eraseDups
        [Item.impl { params := fresh, trait := (.of nilTrait), head := head, args := fresh.map fun (p : TypeParam) => p.name, context := (asked.map (Cond.of · nilTrait)), methods := [] }]
      else []
    | _ => []
  -- (After what is written out beside a declaration, `fieldNames`.)
  let rec beside : List Item → List Item × List Item
    | ((.fieldNames m ns ps)) :: rest =>
      if m.startsWith "%" then ([], (.fieldNames m ns ps) :: rest) else
      let (mine, after) := beside rest
      ((.fieldNames m ns ps) :: mine, after)
    | rest => ([], rest)
  -- (Each type's made from the type and what the types declared are.)
  let ctx := mixHash (hash "nils") (hash (unorderedHash fieldsOf, dropped))
  let implKept := fun (memo : FrontJobs) (h : Traits.Head) (ps : List TypeParam) =>
    memo.take (mixHash (hash "nils") (hash h)) ctx (fun _ => hash ps) fun _ => implFor h ps
  -- (`fuel`: one for each item.)
  let rec go (fuel : Nat) (memo : FrontJobs) : List Item → (List Item × FrontJobs)
    | [] => ([], memo)
    | item :: rest =>
      match fuel with
      | 0 => (item :: rest, memo)
      | fuel + 1 =>
        let declared : Option (String × List TypeParam) := match item with
          | (.struct n ps _) | (.enum n ps _) | .pub _ ((.struct n ps _))
          | .pub _ ((.enum n ps _)) => some (n, generics ps)
          | _ => none
        match declared with
        | some (n, ps) =>
          let (names, rest) := beside rest
          let (mine, memo) := implKept memo (.named n) ps
          let (more, memo) := go fuel memo rest
          (item :: names ++ mine ++ more, memo)
        | none =>
          let (mine, memo) : List Item × FrontJobs := match item with
            | (.trait n _) =>
              if n == nilTrait then
                let (out, memo) := (builtinHeads.filter fun (h, _) => match h with | .tuple _ => true | _ => false).foldl (fun (acc : List Item × FrontJobs) (h, ps) =>
                  let (made, m) := implKept acc.2 h ps
                  (acc.1 ++ made, m)) ([], memo)
                (item :: out, memo)
              else ([item], memo)
            | .module name (some body) =>
              let (body, memo) := go fuel memo body
              ([.module name (some body)], memo)
            | other => ([other], memo)
          let (more, memo) := go fuel memo rest
          (mine ++ more, memo)
  let _ := count
  let (out, memo) := go (2 * (flatAll items).length + 2) memo items
  (out, memo)

/-- Each implementation for every type, `impl<T: Show> Print for T`, written
out as one for each type made with a name, each tuple and callable of a few
parts, and each reference, that has an implementation of every trait it asks
of `T` (or every such type, if it asks none): `impl<A> Print for Option<A>
where Option<A>: Show`. Not for a type that has an implementation of the
trait for all its arguments: that one is the type's. A type with one for some
of its arguments (`impl Print for Option<i64>`) has both, and the one that
asks more of the type is the one for those (as for any two). In each copy
`T` is the type it is for, and its calls are told apart from the other
copies'. Each copy comes at the end of the units where its implementation
and its type are both declared (so the library's are among the library's).

The implementation itself is kept too, for the type `T` (`Head.blanket`):
what meets the trait of a type nothing here writes out a copy for (a type
the function is generic in, or one declared where the implementation is
not seen), as Rust's does. Not where the trait has another implementation
for every type, one said not to be for some type, or one whose functions
name the type they are for (`self_name()`): which copy that is depends on
the type. -/
def expandBlankets (items : List Item) : List Item := Id.run do
  -- (The region of units each item is in: how many units' marks come
  -- before it.)
  let regioned : List (Item × Nat) := (items.foldl (fun (acc : Array (Item × Nat) × Nat) item =>
      let r := match item with
        | .unit _ => acc.2 + 1
        | _ => acc.2
      (acc.1.push (item, r), r)) (#[], 0)).1.toList
  let found := regioned.filterMap fun
    | (.impl whole@{ params := ps, trait := tr, head := head, args := [t], context := ctx, methods := ms, .. }, r) =>
      if head == .blanket then some ((ps, tr, t, ctx, ms, whole), r) else none
    | _ => none
  let blankets := found.map (·.1)
  if blankets.isEmpty then return items
  -- (Each one's region, and its place among them as written.)
  let placed := found.zipIdx.map fun ((_, r), k) => (r, k)
  let rest := items.filter fun
    | .impl { head := head, .. } => head != .blanket
    | _ => true
  let declared : List (String × List TypeParam) := rest.filterMap fun
    | (.struct n ps _) | .pub _ ((.struct n ps _)) | (.enum n ps _)
    | .pub _ ((.enum n ps _)) => some (n, typeArgParams ps)
    | _ => none
  let heads := builtinHeads declared
  -- (The arguments an implementation gives its trait, as written.)
  -- (Which trait each implementation is of, at which arguments, for which
  -- head.)
  let implOf : Item → Option (String × Traits.Head × List String) := fun
    | .impl { trait := tr, head := head, .. } => some (tr.base, head, tr.written.map (·.spell))
    | _ => none
  let mut known : Std.HashSet (String × Traits.Head × List String) := .ofList (rest.filterMap implOf)
  -- (Which traits each head has some implementation of.)
  let mut has : Std.HashSet (String × Traits.Head) := .ofList ((rest.filterMap implOf).map fun (tr, h, _) => (tr, h))
  -- (Those another implementation for every type gave, by which.)
  let mut byBlanket : Std.HashMap (String × Traits.Head × List String) (List Nat) := {}
  -- (`impl !Print for Secret {}`: not written out for that type.)
  let denied := rest.filterMap fun
    | .attr .negativeImpl [tr, head] => some (tr, head)
    | _ => none
  -- (Each copy with the region it goes at the end of.)
  let mut out : Array (Nat × Item) := #[]
  -- (How many copies each has given, by its place as written.)
  let mut copies : Array Nat := Array.replicate blankets.length 0
  -- (The region each type is declared in.)
  let typeRegion : Std.HashMap String Nat := regioned.foldl (init := {}) fun m (item, r) =>
    match item with
    | (.struct n _ _) | .pub _ ((.struct n _ _)) | (.enum n _ _) | .pub _ ((.enum n _ _)) => m.insert n r
    | _ => m
  -- (How many traits of its type each asks: tried first.)
  let askedOf := fun (b : Nat) => match blankets[b]? with
    | some (_, _, t, ctx, _, _) => (ctx.filter fun (c : Cond) => c.subject == t).length
    | none => 0
  let order := (List.range blankets.length).mergeSort fun a b => askedOf a ≥ askedOf b
  let blankets := order.filterMap fun b => blankets[b]?
  let placed := order.filterMap fun b => placed[b]?
  -- (A copy may give what another asks: as many rounds as there are.)
  for _ in List.range (blankets.length + 1) do
    let mut more := false
    for ((ps, tr, t, ctx, ms, whole), b) in blankets.zipIdx do
      let asked := ctx.filterMap fun (c : Cond) => if c.subject == t then some c.trait.base else none
      let bodies := tr.written
      for (h, hps) in heads do
        let fresh : List TypeParam := hps.zipIdx.map fun (p, j) =>
          if p.kind == .life then { name := s!"'%b{j}", kind := .life } else { name := s!"%b{j}", kind := p.kind }
        let self := selfTypeOf h (fresh.map (·.asType))
        let mine := bodies.map fun body => (substTypeExpr [(t, self)] body).spell
        let givers := byBlanket.getD (tr.base, h, mine) []
        if givers.contains b then continue
        -- (One that asks more already gave it this type: that one is its.)
        let asksOf := fun (g : Nat) => match blankets[g]? with
          | some (_, _, t', ctx', _, _) => (ctx'.filter fun (c : Cond) => c.subject == t').length
          | none => 0
        if givers.any (fun g => asksOf g > asked.length) then continue
        let mineToo := givers.any (· != b)
        if !mineToo && known.contains (tr.base, h, mine) then continue
        if denied.contains (tr.base, h.spell) then continue
        -- (A tuple of one or more has the one for its first and the rest.)
        match h with
        | .tuple n => if n != 0 && has.contains (tr.base, .cons) then continue
        | .fn _ => if has.contains (tr.base, .anyFn) then continue
        | _ => pure ()
        unless asked.all (fun c => has.contains (c, h)) do continue
        let ctx' := ctx.zipIdx.map fun (c, k) =>
          let c := c.mapTypes (substTypeExpr [(t, self)])
          if c.subject == t then { c with subject := s!"%subject{k}", subjectTy := some self } else c
        -- (Numbered by the one it is a copy of, as written, and how many
        -- that one gave before it: the same in a program as where the
        -- library is checked alone, whatever the program's own add.)
        let (region, ordinal) := placed[b]!
        let n := copies[ordinal]!
        copies := copies.set! ordinal (n + 1)
        let shift := 100000000000000 * (ordinal * 1000 + n + 1)
        -- (`self_name()` in it: this type's name.)
        let named : FRewrite := { onExpr := fun _ b e => match b.expr e with
          | .call _ f #[] =>
            -- (Written as the resolver has written texts by now: the
            -- prelude's constructors by their own names.)
            if b.bare? f == some (.text selfNameFn) then some (Gen.textValue ((lastSegment h.spell).toList.map Char.toNat)).run
            else none
          | _ => none }
        let ms' := ms.map fun
          | (.typeAlias n takes body) => (.typeAlias n takes (substTypeExpr [(t, self)] body))
          | .fn m fps annots ret b =>
            .fn m fps (annots.map (·.map (substTypeExpr [(t, self)]))) (ret.map (substTypeExpr [(t, self)]))
              (named.body ((shiftRewrite shift).body b))
          | item => item
        -- (At the end of the later of its region and its type's: where
        -- both are declared.)
        let typeAt := match h with
          | .named name => typeRegion.getD name 0
          | _ => 0
        out := out.push (max region typeAt, .impl { whole with params := (fresh ++ ps.filter (·.name != t)), trait := (tr.mapWritten (substTypeExpr [(t, self)])), head := h, args := fresh.map (·.name), context := ctx', methods := ms', blanket := some t })
        known := known.insert (tr.base, h, mine)
        has := has.insert (tr.base, h)
        byBlanket := byBlanket.insert (tr.base, h, mine) (givers ++ [b])
        more := true
    unless more do break
  -- (The implementations themselves, each the trait's one for every type:
  -- where it is written, so that what is checked after it in its unit, a
  -- module's own functions, has it. The copies need their types: each at
  -- the end of the region of units where its implementation and its type
  -- both are, after what is there. So the library's are among the
  -- library's units, the same, item for item, in a program as where the
  -- library is checked alone, `Driver.checkFirstPart`: what a program has
  -- after them is its own.)
  let usesSelfName := fun (ms : List Item) => ms.any fun
    | .fn _ _ _ _ b => (List.range b.exprs.size).any fun i => match b.expr i with
      | .call _ f #[] => b.bare? f == some (.text selfNameFn)
      | _ => false
    | _ => false
  let keep : Item → Bool := fun
    | .impl { head := .blanket, trait := tr, methods := ms, .. } =>
      (blankets.filter fun (_, tr', _) => tr'.base == tr.base).length == 1
        && !denied.any (·.1 == tr.base) && !usesSelfName ms
    | _ => true
  let mut result : Array Item := #[]
  let mut region := 0
  for (item, r) in regioned do
    if r != region then
      result := result ++ (out.filter (·.1 == region)).map (·.2)
      region := r
    if keep item then result := result.push item
  pure (result ++ (out.filter (·.1 ≥ region)).map (·.2)).toList

/-- A trait's type parameters that a use does not write, written out as the
trait says (`trait Add<R = Self>`): of a function's bounds, `T: Add` is
`T: Add<T>`; of an implementation, `impl Add for i64` is for `Add<i64>`;
of what an implementation asks, the same of its subject. `Self` is the type
the trait is of there. -/
def traitArgDefaults (items : List Item) : List Item := Id.run do
  let defaults : Std.HashMap String (List TypeDefault) := items.foldl (init := {}) fun m item =>
    match item with
    | .traitInfo name _ _ _ _ ds =>
      if ds.isEmpty then m else m.insert name (ds.mergeSort fun a b => a.at_ ≤ b.at_)
    | _ => m
  if defaults.isEmpty then return items
  let fill := fun (tr : String) (self : TypeExpr) (args : List TypeExpr) =>
    match defaults[tr]? with
    | none => args
    | some ds => ds.foldl (fun args d =>
        if args.length == d.at_ then args ++ [substTypeExpr (("Self", self) :: (d.earlier.map (·.name)).zip args) d.ty] else args) args
  let selfOf := fun (head : Traits.Head) (ps : List TypeParam) (args : List String) =>
    match head with
    | .tuple _ => TypeExpr.tuple (args.map (argOf ps))
    | .blanket => (args.head?.map (argOf ps)).getD (.tuple [])
    | _ => TypeExpr.name head.spell (args.map (argOf ps))
  let rec go : Item → Item
    | .bounds f bs => .bounds f (bs.map fun b => { b with args := fill b.trait (.name b.subject []) b.args })
    | .pub parent i => .pub parent (go i)
    | .module name (some inner) => .module name (some (inner.map go))
    | .impl whole@{ trait := tr, head := head, args := args, context := context, .. } =>
      let filled := fill tr.base (selfOf head whole.params args) tr.written
      -- (What it asks of its type parameters, `where T: Add`, the same.)
      let context := context.map fun (c : Cond) =>
        { c with trait := .at c.trait.base c.trait.nth (fill c.trait.base (.name c.subject []) c.trait.written) }
      .impl { whole with trait := (.at tr.base tr.nth filled), context }
    | item => item
  pure (items.map go)

/-- Each implementation with the functions its trait gives a body that it
does not write itself; and, where it gives its trait arguments, `impl
From<Int> for u8`, as an implementation of the trait at those: `From<Int>` is
the name of what it implements from here on. -/
def fillDefaults (items : List Item) (memo : FrontJobs := {}) : List Item × FrontJobs :=
  let items := traitArgDefaults items
  -- (Implementations for every type written out for each.)
  let (items, memo) := Trace.timed "fill: nils" fun _ => writeNils items memo
  let items := Trace.timed "fill: blankets" fun _ => expandBlankets items
  let defaults := items.filterMap fun
    | .traitInfo name _ fns _ _ _ => some (name, fns)
    | _ => none
  -- (How many implementations of each trait for each type, at the same
  -- arguments, came before: the later ones are numbered.)
  -- (A trait's defaults by a key of them: each implementation's is made
  -- from its item, where it is and which of its trait at its arguments it
  -- is, and its trait's defaults.)
  let defaultKeys : Std.HashMap String UInt64 := defaults.foldl (fun m (n, fns) => m.insertIfNew n (hash fns)) {}
  let (_, out, memo) := Trace.timed "fill: defaults" fun _ => items.zipIdx.foldl (init := (({} : Std.HashMap (String × Traits.Head × List String) Nat), #[], memo))
    fun (seen, out, memo) (item, index) => match item with
    | .impl whole@{ trait := tr, head := head, args := args, methods := methods, .. } =>
      let targs := tr.written
      let given := targs.map (·.spell)
      let before := seen.getD (tr.base, head, given) 0
      -- (The job of which of its trait's implementations for its type at its
      -- arguments it is, reading the trait's defaults.)
      let key := mixHash (hash "defaults") (hash (tr.base, head, given, before))
      let (made, memo) := memo.take key (defaultKeys.getD tr.base 0) (fun _ => hash (index, item)) fun _ =>
        let written := methods.filterMap fun
          | .fn m _ _ _ _ => some m
          | _ => none
        let said := methods.filterMap fun
          | (.typeAlias n _ _) => some n
          | _ => none
        let missing := ((defaults.lookup tr.base).getD []).filter fun
          | .fn m _ _ _ _ => !written.contains m
          | (.typeAlias n _ _) => !said.contains n
          | _ => false
        let self := selfTypeOf head (args.map (argOf whole.params)) whole.row
        -- (A function its trait gives a body: a call of the trait's, checked
        -- once for every implementation, generic in `Self`, at this type.)
        let decls := ((items.findSome? fun | .trait n ms => if n == tr.base then some ms else none | _ => none).getD [])
        let missing := missing.zipIdx.map fun (item, k) => match item with
          | .fn m fps annots _ b =>
            match decls.find? (fun (md : MethodDecl) => md.name == m) with
            | some md =>
              -- (Its parameters locals of the body made here.)
              let texts := (List.range md.params.length).map fun i => s!"%arg{i}"
              let ps := (List.range md.params.length).map Ident.loc
              let cid := 10000000000 * (index + 1) + 7000 + k
              let call := Gen.Expr.call cid (.name none (.text s!"%default:{tr.base}::{m}")) (ps.map (Gen.Expr.name none))
              let at_ := Gen.Expr.call 0 (.mark .inst) [call, .type (.tuple (self :: targs))]
              Item.fn m fps (annots.map fun _ => none) none
                { Flat.ofClauses [.mk (ps.map Pattern.var) [.expr at_]] with locals := texts.toArray }
            | none => Item.fn m fps annots none b
          -- (A type's default is written against `Self` too.)
          | (.typeAlias n takes body) => (.typeAlias n takes (TypeExpr.withSelf self body))
          | item => item
        -- (`Self::Components` in its functions: what this implementation's
        -- trait leaves, at this type.)
        let ofSelf := selfAssocs self tr.base targs
        let all := (methods ++ missing).map fun
          | .fn m fps annots ret b =>
            Item.fn m fps (annots.map (·.map ofSelf)) (ret.map ofSelf)
              (match mapTypes (fun t => pure (ofSelf t)) b with
                | .ok b => b
                | .error _ => b)
          | item => item
        [.impl { whole with trait := (TraitKey.at tr.base before targs), methods := all }]
      (seen.insert (tr.base, head, given) (before + 1), out ++ made.toArray, memo)
    -- (Each of a trait's defaults a function of its own, after the trait:
    -- generic in `Self`, with the trait's bound and what its signature
    -- asks of types made of `Self`; checked once, as Rust checks a default,
    -- and copied for each type as any generic function is.)
    | item@(.traitInfo tr _ fns params _ _) =>
      let decls := ((items.findSome? fun | .trait n ms => if n == tr then some ms else none | _ => none).getD [])
      let generic := fns.filterMap fun
        | .fn m _ _ _ b => do
          let md ← decls.find? (·.name == m)
          let name := s!"%default:{tr}::{m}"
          -- (`Self::Components`: what the trait leaves, of `Self`.)
          let ofSelf := selfAssocs (.name "Self" []) tr ((generics params).map (·.asType))
          let b := (selfRewrite "Self" (some (tr, .tuple [.name "Self" []]))).body b
          let b := match mapTypes (fun t => pure (ofSelf t)) b with
            | .ok b => b
            | .error _ => b
          let annots := md.params.map ofSelf
          let ret := md.ret.map ofSelf
          -- (And what its signature asks of types made of `Self`: of `X` in
          -- `<X as Registers<S>>::Out`, `X: Registers<S>`, as Rust's
          -- signatures imply.)
          let rec projections (fuel : Nat) (t : TypeExpr) : List (TypeExpr × String × List TypeExpr) :=
            match fuel, t with
            | 0, _ => []
            | fuel + 1, .name n [subj, .name tr' targs, _] =>
              (if n == assocOfMark then [(subj, tr', targs)] else []) ++ projections fuel subj ++ targs.flatMap (projections fuel)
            | fuel + 1, t => t.parts.flatMap (projections fuel)
          let implied := ((annots ++ ret.toList).flatMap (projections 32)).filter fun (subj, tr', _) =>
            !(subj == .name "Self" [] && tr' == tr)
          let implied := implied.eraseDups.zipIdx.map fun ((subj, tr', targs), k) =>
            ({ subject := s!"%where{k}", subjectTy := some subj, trait := tr', args := targs } : Bound)
          some [Item.fn name ({ name := "Self" } :: params ++ md.generics) (annots.map some) ret b,
            .bounds name ({ subject := "Self", trait := tr, args := (generics params).map (·.asType) } :: implied)]
        | _ => none
      (seen, (out.push item) ++ generic.flatten.toArray, memo)
    | item => (seen, out.push item, memo)
  (out.toList, memo)

end Flat

end Glorious.Syntax
