module

public import Glorious.Syntax.Parser.Expr
public import Glorious.Syntax.Resolve
public import Glorious.Jobs

public section

namespace Glorious.Syntax

open Parse

/-- What a declaration says of its type parameters a use need not write,
beside it. -/
private def defaultsOf (name : String) (defaults : List TypeDefault) (variadic : Option Nat) : List Item :=
  if defaults.isEmpty && variadic.isNone then [] else [.typeDefaults name defaults variadic]

/-- A constant's value, `const NAME: T = value`: worked out at compile time,
of that type (`constItems`), in a body of its own. -/
private def constValue (ty : TypeExpr) : P (Flat.Body × Flat.ExprId) := valueOf do
  let value ← markOf 0 .ascribe #[← parseBinary 0 false, ← mk (.type ty)]
  markOf 0 .comptime #[value]

/-- A function that takes nothing and gives the value written. -/
private def valueFn : P Flat.Body := bodyOf do
  pure #[← mkC [] #[← mkS (.expr (← parseBinary 0 false))]]

/-- The lifetime of an implementation for a slice that does not write one,
`impl Tr for &mut [A]`: one of its own. -/
def elidedLife : String := "'%elided"

private partial def parseItem : P Item := do
  match ← peek with
  | .ident "effect" =>
    advance
    let name ← expectIdent
    -- What is asked of an effect's parameter is asked where one of its
    -- operations is performed.
    let (params, bounds) ← parseGenericsWith
    let more := (← parseWhere).all
    let asked := bounds ++ more
    expectPunct "{"
    let mut ops : Array OpDecl := #[]
    repeat
      if (← peek) == .punct "}" then break
      let quantity ← if (← peek) == .punct "[" then some <$> parseQuantity else pure none
      let op ← expectIdent
      -- (The machine's types give an operation one type wherever an effect
      -- is handled, so it has no type parameters apart from the effect's;
      -- lifetimes it may have, each performance its own.)
      let mut own : List String := []
      if ← isOp "<" then
        let lifetimeFirst := match ← peek 1 with
          | .ident l => l.startsWith "'"
          | _ => false
        let names ← if lifetimeFirst then genericParams <$> parseGenerics else pure ["T"]
        unless names.all (·.startsWith "'") do
          failAt s!"the operation `{op}` cannot have type parameters of its own: an operation has one type wherever its effect is handled. Give the effect the parameter, `effect {name}<T> \{ {op}(..) }`"
        own := names
      expectPunct "("
      let payload ← parseTypeList ")"
      let mut terminal := false
      let mut result : Option TypeExpr := none
      if ← acceptPunct "->" then
        if ← isOp "!" then
          advance
          terminal := true
        else
          result := some (← parseType)
      ops := ops.push ⟨op, payload, result, terminal, quantity, own⟩
      -- An operation ends with `,` or `;`, or with nothing at all.
      if !(← acceptPunct ",") then
        let _ ← acceptPunct ";"
    expectPunct "}"
    if asked.isEmpty then pure (.effect name params ops.toList)
    else pure (.module inherentMark (some [.effect name params ops.toList, .bounds name asked]))
  | .ident "fn" =>
    let (item, bounds) ← parseFn
    unless bounds.isEmpty do
      failAt "what is asked of a type parameter is written on a function of a module, not of an implementation"
    pure item
  | .ident "let" =>
    let at_ ← peekTok
    advance
    let name ← expectIdent
    -- `let NAME: Type = value;`: the value, of that type, computed where
    -- it is used (`Mark.global`).
    let ty ← if ← acceptPunct ":" then some <$> parseType else pure none
    expectPunct "="
    let (body, value) ← valueOf do
      let value ← parseBinary 0 false
      let value ← match ty with
        | some ty => markOf 0 .ascribe #[value, ← mk (.type ty)]
        | none => pure value
      markOf 0 .global #[value]
    expectPunct ";"
    pure (.alias name { body with at_ := some ⟨at_.line, at_.col⟩ } value)
  | .ident "const" =>
    -- `const NAME: Type = value;`: worked out once, at compile time
    -- (`constItems`).
    let at_ ← peekTok
    advance
    let name ← expectIdent
    expectPunct ":"
    let ty ← parseType
    expectPunct "="
    let (body, value) ← constValue ty
    expectPunct ";"
    pure (.alias name { body with at_ := some ⟨at_.line, at_.col⟩ } value)
  | .ident "impl" =>
    advance
    -- (`impl<T: Show> ..`: what is asked of a parameter, as `where T: Show`.)
    let (declared, early) ← if ← isOp "<" then parseGenericsWith else pure ([], [])
    -- (Its rows too, `impl<e: EffectRow> .. for Job<e>`: a type's argument.)
    let params := genericParams declared ++ rowParams declared
    -- (Each with what it is, as declared; one the parser adds, a type, or
    -- the lifetime left unwritten.)
    let paramOf := fun (n : String) => ((declared.find? (·.name == n)).getD
      { name := n, kind := if n == elidedLife then .life else .type } : TypeParam)
    let early := early.filter (·.trait != knownTrait)
    -- `impl !Trait for Type {}`: the type does not have the trait, and no
    -- implementation may say it does.
    if ← isOp "!" then
      advance
      let tr ← expectPath
      match ← peek with
      | .ident "for" => advance
      | _ => failAt "expected `for`: `impl !Trait for Type {}`"
      let head ← expectPath
      let _ ← parseGenerics
      expectPunct "{"
      expectPunct "}"
      return .attr .negativeImpl [tr, head]
    let tr ← expectPath
    -- `impl From<i64> for u8`: the trait's own arguments, kept among what
    -- the implementation declares.
    let mut given : Array Item := #[]
    -- (All that is written between the brackets, lifetimes too: what `Self`
    -- is where the functions are the type's own.)
    let mut selfArgs : Array TypeExpr := #[]
    -- (The trait's own arguments, `From<i64>`: its key's.)
    let mut trArgs : Array TypeExpr := #[]
    if tr != "Use" && (← isOp "<") then
      advance
      repeat
        if ← isOp ">" then break
        match ← peek with
        | .ident l =>
          -- A lifetime here is only a name: nothing is given for it.
          if l.startsWith "'" then
            advance
            selfArgs := selfArgs.push (.lifetime l)
          else
            let arg ← parseType
            selfArgs := selfArgs.push arg
            trArgs := trArgs.push arg
        | _ =>
          let arg ← parseType
          selfArgs := selfArgs.push arg
          trArgs := trArgs.push arg
        if !(← acceptPunct ",") then break
      expectOp ">"
    if tr == "Use" && (← isOp "<") then
      advance
      let (lower, upper) ← parseQuantity
      if ← isOp ">" then advance else failAt "expected `>`"
      match ← peek with
      | .ident "for" => advance
      | _ => failAt "expected `for`: `impl Use<[1, 1]> for Type {}`"
      let head ← expectPath
      let _ ← parseGenerics
      expectPunct "{"
      expectPunct "}"
      return .use head lower upper
    -- `impl Type { fn .. }`: functions of the type's own. Each is a function
    -- of this module named `Type::f`, and is written that way where it is
    -- called.
    -- (`impl<T> Type<T> where T: Hash { .. }`: asked of each of its functions.)
    let shared := (← parseWhere).all
    let shared := early ++ shared
    if (← peek) == .punct "{" then
      advance
      let self := TypeExpr.name tr selfArgs.toList
      let mut items : Array Item := #[]
      repeat
        if (← peek) == .punct "}" then break
        let vis ← acceptPub
        -- `const NAME: Type = value;`: a value of the type's own, named
        -- `Type::NAME`.
        if (← peek) == .ident "const" then
          advance
          let name ← expectIdent
          expectPunct ":"
          let ty := TypeExpr.withSelf self (← parseType)
          expectPunct "="
          let (body, value) ← constValue ty
          expectPunct ";"
          let c := Item.alias s!"{tr}::{name}" body value
          items := items.push (match vis with
            | some parent => .pub parent c
            | none => c)
          items := items.push (.attr .own [s!"{tr}::{name}", tr, name])
          continue
        if (← peek) != .ident "fn" then failAt "expected `fn` or `const`: an implementation gives functions and values"
        let (item, bounds) ← withReader (fun c =>
          if c.records.contains tr then { c with records := "Self" :: c.records } else c) parseFn
        match item with
        | .fn name ps annots ret body =>
          -- (Its own type parameters first: `app.on<E, P>(..)` gives those,
          -- as `.on::<E, P>()` does in Rust; the type's are known from what
          -- the function is given.)
          let mine := ps.filter (!params.contains ·.name)
          let ps := if (mine.filter (·.kind matches .type | .row)).isEmpty then params.map paramOf ++ mine
            else mine ++ params.map paramOf
          let own := s!"{tr}::{name}"
          let f := Item.fn own ps (annots.map (·.map (TypeExpr.withSelf self)))
            (ret.map (TypeExpr.withSelf self))
            -- (With the type it is a function of, at its type parameters:
            -- what `Type<A>::f(..)` matches the type written against.)
            { (Flat.selfRewrite tr none).body body with ownSelf := some self }
          items := items.push (match vis with
            | some parent => .pub parent f
            | none => f)
          items := items.push (.attr .own [own, tr, name])
          let bounds := bounds ++ shared
          unless bounds.isEmpty do items := items.push (.bounds own bounds)
        | other => items := items.push other
      expectPunct "}"
      return .module inherentMark (some items.toList)
    match ← peek with
    | .ident "for" => advance
    | _ => failAt "expected `for`: `impl Trait for Type`, or `{`: `impl Type { fn .. }`"
-- What it is for: a type made with a name, a tuple, a callable or a
    -- reference, or a type parameter said to be a callable.
    let target ← parseType
    -- (`impl<F: Fn<(A,), Output = R>> T for F`: what is asked of `F` is what
    -- it is, a callable, so it is not asked as a trait is.)
    let callableBound := fun (b : Bound) => b.kind == .fn || b.kind == .runsIn
    let mut calls : Array Bound := (early.filter callableBound).toArray
    let early := early.filter (!callableBound ·)
    let mut context : Array Cond := #[]
    let mut uses : Array (String × Nat × Option Nat) := #[]
    -- (What `impl<T: Show>` asked of its parameters, as `where` asks it.)
    for b in early do
      if b.quantity.isSome || !b.ranked.isEmpty then
        failAt "what is asked of a parameter of an implementation is written after `where`"
      context := context.push { subject := b.subject, trait := .at b.trait 0 b.args, equal := b.assoc }
    if (← peek) == .ident "where" then
      advance
      repeat
        -- `R: Get<T>`, of a type parameter; or of a type made from them,
        -- `(A, B): Apart`.
        let named := match ← peek, ← peek 1 with
          | .ident _, .punct ":" => true
          | _, _ => false
        let (p, subjectTy) ← if named then pure (← expectIdent, none) else do
          let subject ← parseType
          pure (s!"%subject{context.size}", some subject)
        expectPunct ":"
        if named && params.contains p then
          match ← peek with
          | .ident "Fn" | .ident "RunsIn" | .ident "for" =>
            calls := calls ++ (← parseBoundsOf p).toArray
            if !(← acceptPunct ",") then break
            continue
          -- `T: Use<[0, *]>`: how often the implementation's functions use a
          -- `T`, said to them all.
          | .ident "Use" =>
            for b in ← parseBoundsOf p do
              if let some (lower, upper) := b.quantity then
                uses := uses.push (p, lower, upper)
            if !(← acceptPunct ",") then break
            continue
          | _ => pure ()
        let asked ← expectPath
        let mut cargs : Array TypeExpr := #[]
        let mut equal : Array (String × TypeExpr) := #[]
        -- `I: Iterator<Item = A>`: what the trait leaves to `I`'s
        -- implementation is that type.
        if ← isOp "<" then
          advance
          repeat
            if ← isOp ">" then break
            if (← peek 1) == .punct "=" then
              let name ← expectIdent
              expectPunct "="
              equal := equal.push (name, ← parseTypeArg)
            else
              -- `R: Get<T>`: the trait at an argument.
              cargs := cargs.push (← parseTypeArg)
            if !(← acceptPunct ",") then break
          expectOp ">"
        context := context.push { subject := p, subjectTy, trait := .at asked 0 cargs.toList, equal := equal.toList }
        if !(← acceptPunct ",") then break
    -- A type parameter said to be a callable is that callable's type:
    -- `F: Fn<(A, B), Output = R, Effects = {E}>` is `fn(A, B) -> R / {E}`,
    -- wherever the implementation writes `F`. Where nothing is said of what
    -- it gives, that is a type parameter of its own.
    let mut callable : List (String × TypeExpr) := []
    let mut outputs : Array String := #[]
    for b in calls do
      unless params.contains b.subject do
        failAt s!"`{b.subject}: {b.trait}`: `{b.subject}` is not a type parameter of the implementation"
      if (callable.lookup b.subject).isSome then
        failAt s!"`{b.subject}` is said twice to be a callable"
      unless b.ranked.isEmpty do
        failAt s!"`{b.subject}: for<..> {b.trait}`: an implementation is not for a callable at every lifetime"
      for (name, _) in b.assoc do
        unless name == "Output" || name == "Effects" do
          failAt s!"`{b.subject}: {b.trait}`: `{name}` cannot be said of a callable here (`Output` and `Effects` can)"
      let takes := if b.kind == .runsIn then b.args.drop 1 else b.args
      let out ← match b.assoc.lookup "Output" with
        | some t => pure t
        | none =>
          let name := s!"%output{outputs.size}"
          outputs := outputs.push name
          pure (TypeExpr.name name [])
      let result := match b.assoc.lookup "Effects" with
        | some (.performs _ effects) => TypeExpr.performs out effects
        | _ => out
      callable := callable ++ [(b.subject, .fn takes result)]
    let params := params.filter (fun p => (callable.lookup p).isNone) ++ outputs.toList
    given := given.map fun
      | .typeAlias n ps body => .typeAlias n ps (substTypeExpr callable body)
      | item => item
    context := context.map (·.mapTypes (substTypeExpr callable))
    -- An argument that is one of the implementation's type parameters, the
    -- first time it is written, is that parameter. Any other is a type the
    -- argument has to be: `impl<T, R> Get<T> for (Column<T>, R)` is for the
    -- pairs whose first part is a `Column<T>`.
    -- (Of one for functions, what they perform is kept apart from the
    -- head: `fn(..P) -> R / {Console}` is for the functions of every number
    -- of arguments that perform `Console`.)
    let (target, row) ← match substTypeExpr callable target with
      | .fn ps (.performs r effs) =>
        if effs.any (·.1 == rowMark) then
          failAt "an implementation for functions says all they perform, `fn(..P) -> R / {E}`: not a row parameter"
        else pure (TypeExpr.fn ps r, effs)
      | t => pure (t, [])
    let (head, written) ← match target with
      | .tuple ts => pure (Traits.Head.tuple ts.length, ts)
      -- `impl<T: Show> Print for T`: for every type, written out for each
      -- that may have what is asked of `T` (`Syntax.Flat.expandBlankets`).
      | .name h [] => if params.contains h then pure (.blanket, [.name h []]) else pure (.named h, [])
      | .name h ts => pure (if h == consHead then .cons else .named h, ts)
      -- `impl<P, R> System for fn(P) -> R`: for the functions of one
      -- argument that perform nothing. `impl<T> Fetch for &mut T`.
      -- `fn(..P) -> R`: for functions of every number of arguments.
      | .fn [.name s [ps]] r => if s == spreadParams then pure (.anyFn, [ps, r]) else pure (.fn 1, [.name s [ps], r])
      | .fn ps r => pure (.fn ps.length, ps ++ [r])
      -- `impl<'a, T> Tr for &'a [T]`: for slices, the prelude's `SliceRef`
      -- (as `&[T]` is wherever a type is written).
      | .ref uniq (.name x [t]) life =>
        if x == sliceMark then pure (.named (if uniq then "SliceMut" else "SliceRef"), [.lifetime (life.getD elidedLife), t])
        else pure (.ref uniq, [.name x [t]])
      -- `impl<'a> Tr for &'a str`: for borrowed text, the prelude's `StrRef`
      -- (as `&str` is wherever a type is written).
      | .ref false (.name "str" []) life => pure (.named "StrRef", [.lifetime (life.getD elidedLife)])
      | .ref uniq t _ => pure (.ref uniq, [t])
      | _ => failAt "an implementation is for a type made with a name, a tuple, a function or a reference"
    -- (A lifetime not written, `&mut [A]`: one of the implementation's own,
    -- as any lifetime.)
    let params := if written.any (fun t => match t with | .lifetime n => n == elidedLife | _ => false) then params ++ [elidedLife] else params
    let mut names : Array String := #[]
    let mut fresh : Array String := #[]
    let mut fixed : Array (Nat × TypeExpr) := #[]
    for (t, j) in written.zipIdx do
      let plain := match t with
        | .name p [] | .lifetime p => if params.contains p && !names.contains p then some p else none
        | _ => none
      match plain with
      | some p => names := names.push p
      | none =>
        let name := s!"%fixed{j}"
        names := names.push name
        fresh := fresh.push name
        fixed := fixed.push (j, t)
    let args := names.toList
    let params := params ++ fresh.toList
    expectPunct "{"
    let mut methods : Array Item := given
    repeat
      if (← peek) == .punct "}" then break
      match ← peek with
      | .ident "fn" =>
        methods := methods.push (← withReader (fun c =>
          if c.records.contains head.spell then { c with records := "Self" :: c.records } else c)
          parseItem)
      | .ident "unsafe" =>
        -- `unsafe fn`: its body may name what is unsafe, as an `unsafe { .. }`
        -- block's may.
        advance
        match ← withReader (fun c =>
            if c.records.contains head.spell then { c with records := "Self" :: c.records } else c) parseItem with
        | .fn name ps annots ret b => methods := methods.push (.fn name ps annots ret b.unsafeBody)
        | _ => failAt "`unsafe` in an implementation is written before `fn`"
      | .ident "type" =>
        -- `type Item = i64;`: a type the trait leaves to the implementation.
        advance
        let name ← expectIdent
        -- `type Of<T> = [T];`: what it is at each type it is asked at.
        let takes ← parseGenerics
        expectPunct "="
        -- `type Effects = {Log};`: a row, kept as the type of a callable
        -- that takes nothing, gives nothing and performs it.
        let body ← if (← peek) == .punct "{" then do
            pure (TypeExpr.fn [] (.performs (.tuple []) (← parseRow)))
          else parseType
        let _ ← acceptPunct ";"
        -- (A type parameter said to be a callable is that callable here too.)
        methods := methods.push (.typeAlias name takes (substTypeExpr callable body))
      | .ident "const" =>
        -- `const NAME: Type = value;`: the trait's function of that name,
        -- which takes nothing and gives the value.
        advance
        let name ← expectIdent
        expectPunct ":"
        let ty ← parseType
        expectPunct "="
        let body ← valueFn
        let _ ← acceptPunct ";"
        methods := methods.push (Item.fn name [] [] (some ty) body)
      | _ => failAt "expected `fn`: an implementation gives the trait's functions"
    expectPunct "}"
    -- `Self` is the type the implementation is for.
    let self := selfTypeOf head (args.map fun a => (paramOf a).asType) row
    -- (A type parameter said to be a callable is that callable in the
    -- functions too: `<L as Fetch<F>>::fetch(..)`.)
    let called := fun (t : TypeExpr) => substTypeExpr callable t
    let calledBody := fun (b : Flat.Body) =>
      if callable.isEmpty then b else
      match Flat.mapTypes (fun t => pure (called t)) b with
      | .ok b => b
      | .error _ => b
    -- (A lifetime of the implementation, `impl<'a, A> .. for &'a A`, is in
    -- its functions' types the one the type it is for has at each use, which
    -- is not named there: as `Self`'s is.)
    let implLives := (params.map paramOf).filter (·.kind == .life) |>.map (·.name)
    let rec unnamed (mine : List String) : TypeExpr → TypeExpr
      | .lifetime x => if implLives.contains x && !mine.contains x then .lifetime "'_" else .lifetime x
      | .ref uniq t (some l) => .ref uniq (unnamed mine t) (if implLives.contains l && !mine.contains l then none else some l)
      | t => t.mapParts (unnamed mine)
    let written := methods.toList.map fun
      | .fn name ps annots ret body =>
        let fix := unnamed (genericParams ps) ∘ TypeExpr.withSelf self ∘ called
        Item.fn name ps (annots.map (·.map fix)) (ret.map fix)
          ((Flat.selfRewrite head.spell (some (tr, .tuple [self]))).body (calledBody body))
      | other => other
    pure (.impl { params := params.map paramOf, trait := (.at tr 0 (trArgs.toList.map (substTypeExpr callable))), head := head, args := args, context := context.toList, methods := written, uses := uses.toList, fixed := fixed.toList, row })
  | .ident "coerce" =>
    let at_ ← peekTok
    advance
    let name ← match ← peek with
      | .ident s => do
        advance
        pure s
      | .op s => do
        advance
        pure s
      | _ => failAt "expected the name of a function"
    let _ ← acceptPunct ";"
    pure (.coerce name (some ⟨at_.line, at_.col⟩))
  | .ident kind =>
    if fixityKinds.contains kind then
      advance
      advance
      let name ← match ← peek with
        | .ident s | .op s => pure s
        | _ => pure ""
      advance
      let mut fn := name
      if ← acceptPunct "=" then
        fn ← expectPath
      -- `infix 4 == ref eq`: an operand not copied, the operands borrowed
      -- and compared by the function after `ref` (`Attr.byRef`).
      if (← peek) == .ident "ref" then
        advance
        let by_ ← expectPath
        let _ ← acceptPunct ";"
        return .attr .byRef [fn, by_]
      let _ ← acceptPunct ";"
      pure .fixity
    else failAt "expected a declaration"
  | _ => failAt "expected a declaration"

/-- What follows `use`: a path, perhaps renamed with `as`, `*` for every name
of a module, or names in braces that share what is before them. -/
private partial def parseUseTree (before : List String) : P (List Item) := do
  if ← acceptPunct "{" then
    let out ← listUntil (atPunct "}") (parseUseTree before)
    expectPunct "}"
    pure out.flatten
  else if (← peek) == .op "*" then
    advance
    pure [.import before none true]
  else
    -- An operator is a name like any other.
    if let .op s := ← peek then
      advance
      return [.import (before ++ [s]) none false]
    let seg ← expectIdent
    if ← acceptPunct "::" then parseUseTree (before ++ [seg])
    else
      let rename ← if (← peek) == .ident "as" then do
          advance
          some <$> expectIdent
        else pure none
      -- `use a::{self}` is `use a`.
      let path := if seg == "self" && !before.isEmpty then before else before ++ [seg]
      pure [.import path rename false]

/-- The fields of a struct or of an enum's constructor: none, `(A, B)`, or
`{ a: A, b: B }`. Each may be `pub`. Gives the types, the names if they were
written with names, and how far each is `pub`. -/
private partial def parseFieldDecls : P (List TypeExpr × List String × List (Option PubScope)) := do
  if ← acceptPunct "(" then
    let mut types : Array TypeExpr := #[]
    let mut pubs : Array (Option PubScope) := #[]
    repeat
      if (← peek) == .punct ")" then break
      pubs := pubs.push (← acceptPub)
      match ← peek, ← peek 1 with
      | .ident _, .punct ":" =>
        advance
        advance
      | _, _ => pure ()
      types := types.push (← parseType)
      if !(← acceptPunct ",") then break
    expectPunct ")"
    pure (types.toList, [], pubs.toList)
  else if ← acceptPunct "{" then
    let mut types : Array TypeExpr := #[]
    let mut names : Array String := #[]
    let mut pubs : Array (Option PubScope) := #[]
    repeat
      if (← peek) == .punct "}" then break
      pubs := pubs.push (← acceptPub)
      let field ← expectIdent
      if names.contains field then failAt s!"field `{field}` is declared twice"
      names := names.push field
      expectPunct ":"
      types := types.push (← parseType)
      if !(← acceptPunct ",") then break
    expectPunct "}"
    pure (types.toList, names.toList, pubs.toList)
  else pure ([], [], [])

/-- A trait: its functions, each as the types it takes and gives, and beside
them what else it says. A function written with a body, its parameters named
and typed, is given to every implementation that does not write it. -/
private partial def parseTrait : P (List Item) := do
  advance
  let name ← expectIdent
  -- (`trait Add<R = Self>`: what a use that does not write `R` has; `Self`
  -- is the type the trait is of there.)
  let (params, pbounds, pdefaults, variadic) ← parseGenericsFull
  unless (pbounds.filter (·.trait != knownTrait)).isEmpty do
    failAt "what is asked of a type parameter is written on a function"
  if variadic.isSome then
    failAt "`..T` is a declared type's: a trait takes its arguments as it says"
  let mut supers : Array String := #[]
  if ← acceptPunct ":" then
    repeat
      supers := supers.push (← expectPath)
      if ← isOp "+" then advance else break
  expectPunct "{"
  let mut methods : Array MethodDecl := #[]
  let mut unsafeMethods : Array String := #[]
  let mut defaults : Array Item := #[]
  let mut assocs : Array String := #[]
  let mut langs : Array Item := #[]
  repeat
    if (← peek) == .punct "}" then break
    if (← peek) == .ident "type" then
      advance
      let a ← expectIdent
      assocs := assocs.push a
      -- `type Of<T>;`: a type for each type it is asked at. How many it
      -- takes is seen where an implementation says what it is.
      let takes ← parseGenerics
      -- `type Effects: EffectRow;`: what is said of it is read and not kept;
      -- a row is known by where the trait's functions use it.
      if ← acceptPunct ":" then
        let _ ← expectPath
      -- `type Components = ();`: what an implementation has if it does not
      -- say. (`type Effects: EffectRow = {};`: a row, kept as an
      -- implementation's is.)
      if ← acceptPunct "=" then
        let body ← if (← peek) == .punct "{" then do
            pure (TypeExpr.fn [] (.performs (.tuple []) (← parseRow)))
          else parseType
        defaults := defaults.push (.typeAlias a takes body)
      let _ ← acceptPunct ";"
      continue
    if (← peek) == .ident "const" then
      -- `const NAME: Type;`: a value each implementation says. It is a
      -- function of the trait that takes nothing, and naming it calls it.
      advance
      let c ← expectIdent
      expectPunct ":"
      let ty ← parseType
      methods := methods.push { name := c, params := [], ret := some ty, constant := true }
      if ← acceptPunct "=" then
        -- What an implementation has if it does not say.
        defaults := defaults.push (Item.fn c [] [] none (← valueFn))
      let _ ← acceptPunct ";"
      continue
    -- `#[lang(key)] fn ..`: the trait's function the compiler knows by
    -- `key` (`Attr.lang`).
    let mut langKey : Option String := none
    if (← peek) == .punct "#" then
      advance
      expectPunct "["
      unless (← expectIdent) == "lang" do failAt "a trait's function is marked only `#[lang(key)]`"
      expectPunct "("
      langKey := some (← expectIdent)
      expectPunct ")"
      expectPunct "]"
    -- `unsafe fn`: one that can be called only where `unsafe` is written.
    let isUnsafe ← if (← peek) == .ident "unsafe" then do advance; pure true else pure false
    match ← peek with
    | .ident "fn" => advance
    | _ => failAt "expected `fn`: a trait lists the functions a type must have"
    let m ← match ← peek with
      | .op s => do
        advance
        pure s
      | _ => expectIdent
    -- `fn single<T>(..)`: type parameters of the function's own.
    let own ← parseGenerics
    expectPunct "("
    let mut types : Array TypeExpr := #[]
    let mut names : Array (Option String) := #[]
    repeat
      if (← peek) == .punct ")" then break
      match ← peek, ← peek 1 with
      | .ident x, .punct ":" =>
        advance
        advance
        names := names.push (some x)
      | _, _ => names := names.push none
      types := types.push (← parseType)
      if !(← acceptPunct ",") then break
    expectPunct ")"
    -- `-> R`, `-> R / {E}`, or `/ {E}` alone for a function that gives `()`.
    let ret ← if (← acceptPunct "->") || (← peek) == .op "/" then some <$> parseResult else pure none
    -- `where T: Use<[0, *]>`: how often it uses a value of a type parameter
    -- of its own, carried among them.
    let mut uses : Array (String × Nat × Option Nat) := #[]
    if (← peek) == .ident "where" then
      advance
      repeat
        let p ← expectIdent
        expectPunct ":"
        for b in ← parseBoundsOf p do
          match b.trait, b.quantity with
          | "Use", some (lower, upper) => uses := uses.push (p, lower, upper)
          | _, _ => failAt "a trait's function says here only how often it uses a type parameter of its own: `T: Use<[0, *]>`"
        if !(← acceptPunct ",") then break
    methods := methods.push { name := m, params := types.toList, ret, generics := generics own, uses := uses.toList }
    if isUnsafe then unsafeMethods := unsafeMethods.push m
    if let some k := langKey then langs := langs.push (.attr .lang [k, m, name])
    if (← peek) == .punct "{" then
      -- A body: what an implementation gets if it does not write its own.
      let pats ← names.toList.mapM fun
        | some x => pure (Pattern.var (.text x))
        | none => failAt s!"`{m}` has a body, so its parameters have names: `{m}(a: Self)`"
      advance
      let body ← bodyOf do pure #[← mkC pats (← parseStmts)]
      expectPunct "}"
      defaults := defaults.push (Item.fn m [] [] none { body with label := some (.text m) })
    let _ ← acceptPunct ";"
  expectPunct "}"
  let info : List Item :=
    if supers.isEmpty && defaults.isEmpty && params.isEmpty && assocs.isEmpty then []
    else [.traitInfo name supers.toList defaults.toList params assocs.toList pdefaults]
  pure (.trait name methods.toList :: info ++ unsafeMethods.toList.map (fun m => .attr .unsafeMethod [name, m]) ++ langs.toList)

/-- The whole number an array's length written as a type stands for
(`numberType`). -/
private partial def lengthOf : TypeExpr → Option Nat
  | .name "%lang::Z" [] => some 0
  | .name "%lang::B0" [t] => (lengthOf t).map (2 * ·)
  | .name "%lang::B1" [t] => (lengthOf t).map (2 * · + 1)
  | _ => none

/-- How a `#[repr(C)]` struct's name is told among the records a text is
read with (`collectRecords`): a struct of any text of the program's, by its
last name. -/
def reprMark (name : String) : String := s!"%reprC:{name}"

/-- How C takes and gives a value of a type (`extern "C"`): a whole
number's width (with a sign if positive), a double (1000), a float (1001),
an address (`cPointerKind`); or a struct by value, by its name (`.inr`),
where it is a `#[repr(C)]` struct (`reprs`, `reprMark`). None for what C
has no value of. -/
private def cKindOf (reprs : List String) : Nat → TypeExpr → Option (Int ⊕ String)
  | _, .name "i64" [] => some (.inl 64)
  | _, .name "f64" [] => some (.inl 1000)
  | _, .name "f32" [] => some (.inl 1001)
  | _, .name "%lang::Ptr" [_] => some (.inl cPointerKind)
  | _, .name "%lang::PtrMut" [_] => some (.inl cPointerKind)
  | fuel, .name t [] =>
    match scalars.lookup t, cTypes.lookup (lastSegment t), fuel with
    | some (some w), _, _ => some (.inl w)
    | _, some as, fuel + 1 => cKindOf reprs fuel (.name as [])
    -- (Glorious's `Bool` is not C's: `std::c::c_bool` is.)
    | none, none, _ => if reprs.contains (reprMark (lastSegment t)) then some (.inr t) else none
    | _, _, _ => none
  | _, _ => none

/-- A type with C's names for its types (`cTypes`) the types they are: as
an `extern` block's are, so are a `#[repr(C)]` struct's and an `extern "C"
fn`'s, without being imported. -/
private partial def cNamed : TypeExpr → TypeExpr
  | .name t args => match cTypes.lookup t, args with
    | some s, [] => .name s []
    | _, _ => .name t (args.map cNamed)
  | t => t

/-- The shape (`cShape`) of a field of a `#[repr(C)]` struct, as what works
it out: a scalar's written out, a struct's its own `T::c_shape()`. -/
private partial def cShapeExpr (reprs : List String) (fuel : Nat) : TypeExpr → Option Flat.Gen.Expr
  | .name "%lang::Fixed" [t, n] => do
    let e ← cShapeExpr reprs fuel t
    let k ← lengthOf n
    pure (.call 0 (.name (some langQual) (.text "c_shape_array")) [e, .int k])
  | .name "char" [] => some (.int (cScalarShape 4 false))
  -- (`std::c::c_bool`: C's `bool`, a byte.)
  | .name t [] => if lastSegment t == "c_bool" then some (.int (cScalarShape 1 false)) else scalarShape fuel (.name t [])
  | t => scalarShape fuel t
where
  scalarShape (fuel : Nat) (t : TypeExpr) : Option Flat.Gen.Expr := match cKindOf reprs fuel t with
    | some (.inl k) =>
      if k == 1000 then some (.int (cScalarShape 8 true))
      else if k == 1001 then some (.int (cScalarShape 4 true))
      else if k == cPointerKind then some (.int (cScalarShape 8 false))
      else some (.int (cScalarShape (k.natAbs / 8) false))
    | some (.inr name) => some (.call 0 (.name none (.text s!"{name}::c_shape")) [])
    | none => none

/-- What is written before a declaration in `#[..]`, and the declaration:
`next` reads the declaration. A function of its own, as the one below is,
so that Lean reads each in a second and not all three in ten. -/
private partial def parseAttributed (next : P (List Item)) : P (List Item) := do
  -- `#[name]`, `#[name(arg)]`, `#[name = "text"]` before a declaration;
  -- `#![name]` of the whole text.
  advance
  let inner ← isOp "!"
  if inner then advance
  expectPunct "["
  let name ← expectIdent
  let mut arg : String := ""
  let mut more : Array String := #[]
  if ← acceptPunct "(" then
    arg ← expectIdent
    -- (`#[link(name = "m")]`: what is said of the name, with it.)
    if ← acceptPunct "=" then
      match ← peek with
      | .str codes =>
        advance
        arg := s!"{arg}={String.ofList (codes.map Char.ofNat)}"
      | _ => failAt "expected a text: `#[link(name = \"m\")]`"
    -- (`#[derive(Clone, Debug)]`: refused below, by its name;
    -- `#[lang(Result, Ok, Err)]`: the keys of an `enum`'s constructors.)
    while ← acceptPunct "," do
      more := more.push (← expectIdent)
    expectPunct ")"
  else if ← acceptPunct "=" then
    match ← peek with
    | .str codes =>
      advance
      arg := String.ofList (codes.map Char.ofNat)
    | _ => failAt "expected a text: `#[export_name = \"name\"]`"
  expectPunct "]"
  if inner then
    unless name == "no_std" || name == "no_implicit_prelude" do
      failAt s!"`#![{name}]` is not known: `#![no_std]` and `#![no_implicit_prelude]` are"
    return [.attr .bare []]
  -- `#[fallback] impl ..`: the implementation a type nothing decides is
  -- taken to have, where the trait is asked of it.
  if name == "intrinsic" then
    let items ← withReader (fun ctx => { ctx with intrinsic := true }) next
    return items ++ items.filterMap fun
      | .fn n .. | .pub _ (.fn n ..) => some (.attr .intrinsic [n])
      | _ => none
  if name == "fallback" then
    let items ← next
    return items.map fun
      | .impl whole@{ params := ps, .. } => .impl { whole with params := (ps ++ [{ name := fallbackMark }]) }
      | item => item
  -- `#[lang(key)]`: the declaration the compiler knows by `key`, whatever
  -- it is named (`Attr.lang`); of an `enum`, its constructors' keys after.
  if name == "lang" then
    if arg.isEmpty then failAt "`#[lang(key)]` says the key"
    let items ← next
    -- (Not a top-level `let`'s function: the `let` is what is marked.)
    let marks := items.filterMap fun item =>
      match (match item with | .pub _ i => i | i => i) with
      | .fn n .. => if isLetFn n then none else some (Item.attr .lang [arg, n])
      | .alias n .. | .struct n .. | .trait n _ | .typeAlias n .. | .effect n .. =>
        some (Item.attr .lang [arg, n])
      | .enum n _ ctors =>
        some (Item.attr .lang ([arg, n] ++ (more.toList.zip (ctors.map (·.1))).flatMap fun (k, c) => [k, c]))
      | _ => none
    if marks.isEmpty then failAt "`#[lang(key)]` is written before a declaration"
    return items ++ marks
  -- `#[prelude]` on a library declaration: every module of a program has
  -- it, after what the module declares and brings and the prelude; an
  -- `enum` with its constructors, an effect with its operations.
  if name == "prelude" then
    let items ← next
    return items ++ items.filterMap fun item =>
      match (match item with | .pub _ i => i | i => i) with
      | .fn n .. | .alias n .. | .struct n .. | .trait n _ | .typeAlias n .. => some (Item.attr .prelude [n])
      | .enum n _ ctors => some (Item.attr .prelude (n :: ctors.map (·.1)))
      | .effect n _ ops => some (Item.attr .prelude (n :: ops.map (·.name)))
      | _ => none
  let known := match name, arg with
    | "non_exhaustive", "" => true
    | "repr", "C" => true
    | "repr", "transparent" => true
    | "export_name", a => a != ""
    | "link", a => a.startsWith "name=" && a.length > 5
    | _, _ => false
  unless known do
    failAt s!"`#[{name}]` is not known: `#[non_exhaustive]`, `#[repr(C)]`, `#[repr(transparent)]`, `#[export_name = \"..\"]` and `#[link(name = \"..\")]` are"
  -- `#[link(name = "m")]` before an `extern` block: the library its
  -- functions are in, linked with the program (`-lm`).
  if name == "link" then
    let a ← peek
    let b ← peek 1
    unless a == .ident "extern" || ((a == .ident "pub" || a == .ident "unsafe") && b == .ident "extern") do
      failAt "`#[link(name = \"..\")]` is written before an `extern` block"
    let items ← next
    return items ++ [.attr .link [(arg.drop 5).toString]]
  -- `#[export_name = "name"]` before an `extern "C" fn`: the symbol C knows
  -- it by.
  if name == "export_name" then
    let items ← next
    unless items.any (· matches .attr .cExport _) do
      failAt "`#[export_name = \"..\"]` is written before an `extern \"C\" fn` with a body"
    return items.map fun
      | .attr .cExport (f :: _ :: rest) => .attr .cExport (f :: arg :: rest)
      | item => item
  -- (The calls written for it are numbered from where it is, as a
  -- literal's are, apart from the numbers of what is written: a generic
  -- one is given how to destroy what it is generic in.)
  let base := (← read).base
  let opened ← get
  let numbered := fun (offset : Nat) =>
    if opened < 100000 then base + opened + 700000 + offset
    else 900000000000000000 + (base / 1000000) * 10000000000 + opened * 100 + offset
  -- (C's names for its types are, in a `#[repr(C)]` struct's fields as in
  -- an `extern` block, the types they are, without being imported.)
  let itemAt ← peekTok
  let items := (← next).map fun item =>
    if name == "repr" && arg == "C" then match item with
      | .struct n [] fields => .struct n [] (fields.map cNamed)
      | .pub p (.struct n [] fields) => .pub p (.struct n [] (fields.map cNamed))
      | item => item
    else item
  let subject := items.findSome? fun item =>
    let item := match item with
      | .pub _ i => i
      | i => i
    match item with
    | .enum n _ _ => some n
    | .struct n _ _ => some n
    | .fn n _ _ _ _ => some n
    | _ => none
  -- `#[repr(C)]` on a struct of whole numbers, floats and addresses: the
  -- struct can be written to memory and read from it as C lays it out,
  -- by `Type::c_write(value, at)`, `Type::c_read(at)` and `Type::c_size()`.
  let mut made : List Item := []
  if name == "repr" && arg == "C" then
    let plain := items.map fun
      | .pub _ i => i
      | i => i
    let found := plain.findSome? fun
      | .struct n [] fields => some (n, fields)
      | _ => none
    if let some (n, fields) := found then
      let names := (plain.findSome? fun
        | .fieldNames owner names _ => if owner == n && !names.isEmpty then some names else none
        | _ => none)
      let call1 := fun (f : String) (id : Nat) (x : Flat.Gen.Expr) => Flat.Gen.Expr.call id (.name (some langQual) (.text f)) [x]
      -- How a field lies in memory: its bytes, how a value of it is made
      -- the bits there, how the bits are made a value of it, and how they
      -- are read (so many bits, without a sign if below zero).
      -- (Each made into a call numbered as it is given.)
      let rec lies (fuel : Nat) : TypeExpr → Option (Nat × (Nat → Flat.Gen.Expr → Flat.Gen.Expr) × (Nat → Flat.Gen.Expr → Flat.Gen.Expr) × Int)
        | .name "i64" [] => some (8, fun _ x => x, fun _ x => x, 64)
        | .name "f64" [] => some (8, call1 "f64_bits", call1 "f64_of", 64)
        | .name "f32" [] => some (4, call1 "f32_bits", call1 "f32_of", -32)
        | .name "%lang::Ptr" [_] =>
          some (8, fun _ x => .proj x 0, call1 "Ptr", -64)
        | .name "%lang::PtrMut" [_] =>
          some (8, fun _ x => .proj x 0, call1 "PtrMut", -64)
        | .name t [] =>
          match scalars.lookup t, cTypes.lookup (lastSegment t), fuel with
          -- (A whole number's bits are itself, of its type.)
          | some (some w), _, _ => some (w.natAbs / 8, fun _ x => x, fun _ x => x, w)
          | _, some as, fuel + 1 => lies fuel (.name as [])
          | _, _, _ => none
        | _ => none
      let laid := fields.map (lies 4)
      if laid.all Option.isSome && !fields.isEmpty then
        -- Each field at the next place that is a multiple of its size;
        -- the whole a multiple of the largest.
        let mut at_ : Nat := 0
        let mut most : Nat := 1
        let mut places : Array (Nat × (Nat → Flat.Gen.Expr → Flat.Gen.Expr) × (Nat → Flat.Gen.Expr → Flat.Gen.Expr) × Int × Nat) := #[]
        for l in laid do
          if let some (size, into, back, how) := l then
            at_ := (at_ + size - 1) / size * size
            places := places.push (at_, into, back, how, size)
            at_ := at_ + size
            most := max most size
        let size := (at_ + most - 1) / most * most
        -- (The calls of field `k`'s write numbered from `8 * k`, of its read
        -- from `8 * k + 4`.)
        let place := fun (off first : Nat) =>
          .call (numbered first) (.name (some langQual) (.text "int_add")) [.name none (.text "%at"), call1 "usize_of" (numbered (first + 1)) (.int off)]
        let vars := (List.range fields.length).map fun i => s!"%f{i}"
        let taken : Pattern := match names with
          | some ns =>
            .ctor (.text n) none (.marked .record [] :: (ns.zip vars).map fun (f, v) => .marked (.field f) [.var (.text v)])
          | none => .ctor (.text n) none (vars.map (Pattern.var ∘ .text))
        let writes : List Flat.Gen.Stmt := ((places.toList.zip vars).zipIdx).map fun (((off, into, _, _, bytes), v), k) =>
          .expr (.call (numbered (8 * k + 2)) (.name (some langQual) (.text "ptr_write"))
            [place off (8 * k), .int (8 * bytes), into (numbered (8 * k + 3)) (.name none (.text v))])
        let reads : List Flat.Gen.Expr := (places.toList.zipIdx).map fun ((off, _, back, how, _), k) =>
          back (numbered (8 * k + 7)) (.call (numbered (8 * k + 6)) (.name (some langQual) (.text "ptr_read")) [place off (8 * k + 4), .int how])
        let built : Flat.Gen.Expr := match names with
          | some ns =>
            .call 0 (.name none (.text n))
              (.mark .record :: (ns.zip reads).map fun (f, r) => .call 0 (.mark (.field f)) [r])
          | none => .call 0 (.name none (.text n)) reads
        let self := TypeExpr.name n []
        let usize := TypeExpr.name "usize" []
        made := [
          Item.fnOf s!"{n}::c_size" [] (some usize) [.mk [] [.expr (call1 "usize_of" (numbered (8 * fields.length)) (.int size))]],
          Item.fnOf s!"{n}::c_write" [some self, some usize] (some (.tuple []))
            [.mk [taken, .var (.text "%at")] (writes ++ [.expr (.tuple [])])],
          .unsafeFn s!"{n}::c_write",
          Item.fnOf s!"{n}::c_read" [some usize] (some self) [.mk [.var (.text "%at")] [.expr built]],
          .unsafeFn s!"{n}::c_read"]
      -- Its shape as C lays it out (`T::c_shape()`, worked out at compile
      -- time): what a foreign call is told of it where it is passed by
      -- value.
      -- (Else the first field that is not, by its name and type, where the
      -- struct is.)
      let reprs := (← read).records
      let some shapes := fields.mapM (cShapeExpr reprs 4)
        | let bad := (fields.zipIdx.find? fun (t, _) => (cShapeExpr reprs 4 t).isNone).getD (.hole, 0)
          let field := match names with
            | some ns => s!"`{ns.getD bad.2 (toString bad.2)}`"
            | none => s!"{bad.2}"
          throw s!"{itemAt.line}:{itemAt.col}: field {field} of `{n}` is a `{bad.1.spell}`: a `#[repr(C)]` struct's fields are whole numbers, floats, addresses (`*const T`, `*mut T`), arrays of them and `#[repr(C)]` structs"
      let start := Flat.Gen.Expr.int (cShape 0 1 0 0)
      let fold := shapes.foldl (fun acc s => Flat.Gen.Expr.call 0 (.name (some langQual) (.text "c_shape_then")) [acc, s]) start
      let shapeFn := s!"{n}::c_shape"
      let shape : Item := .fn shapeFn [] [] (some (.name "i64" []))
        { Flat.ofClauses [.mk [] [.expr (.call 0 (.name (some langQual) (.text "c_shape_end")) [fold])]] with comptime := some (.named shapeFn) }
      made := made ++ [shape, .attr .own [shapeFn, n, "c_shape"], .attr .reprC [n]]
    -- (What it has of its own is as visible as it is.)
    let parent := items.findSome? fun
      | .pub p (.struct ..) => some p
      | _ => none
    if let some p := parent then
      made := made.map fun
        | item@(.fn ..) => .pub p item
        | item => item
  match subject with
  | some _ => pure (items ++ made)
  | none => failAt s!"`#[{name}]` is written before a type or a function"

/-- `extern "C" fn name(..) -> R { .. }`, read by `next` after `extern "C"`:
a function written in the language that C can call, by its name or its
`#[export_name]`. Beside it, what its C signature is (`name$c_signature`,
worked out at compile time: what C gives it and what it gives, each as
`cKindOf` says it, a struct by its shape, then 0) and, where C gives it
whole numbers and addresses alone, the function the Rust VM gives them to
(`name$c_entry`). -/
private partial def parseExternFn (next : P (List Item)) : P (List Item) := do
  -- (Its calls numbered from where it is, apart from the numbers of what is
  -- written, as an attribute's are: those of a generic function are given
  -- how to destroy what it is generic in.)
  let base := (← read).base
  let opened ← get
  let numbered := fun (offset : Nat) =>
    if opened < 100000 then base + opened + 400000 + offset
    else 800000000000000000 + (base / 1000000) * 10000000000 + opened * 100 + offset
  let items := (← next).map fun (item : Item) => match item with
    | .fn g tps annots ret b => Item.fn g tps (annots.map fun (a : Option TypeExpr) => a.map cNamed) (ret.map cNamed) b
    | item => item
  let found := items.findSome? fun
    | .fn g tps annots ret _ => some (g, tps, annots, ret)
    | _ => none
  let some (g, tps, annots, ret) := found
    | failAt "expected a function after `extern \"C\"`"
  unless tps.isEmpty do failAt s!"`{g}`: an `extern \"C\" fn` is not generic"
  let nm := fun (s : String) => Flat.Gen.Expr.name none (.text s)
  let said := "an `extern \"C\" fn` takes and gives whole numbers, floats, addresses (`*const T`, `*mut T`) and `#[repr(C)]` structs"
  let reprs := (← read).records
  let kindOf : TypeExpr → Option (Int ⊕ String) := fun t => match t with
    | .tuple [] => some (.inl 0)
    | t => cKindOf reprs 4 t
  let some params := annots.mapM id | failAt s!"{said}: `{g}`'s parameters are written with their types"
  let some kinds := params.mapM kindOf | failAt s!"{said}: `{g}` takes another"
  let retT := ret.getD (.tuple [])
  let some retKind := kindOf retT | failAt s!"{said}: `{g}` gives another"
  let kindExpr : (Int ⊕ String) → Flat.Gen.Expr := fun
    | .inl k => .int k
    | .inr t => .call 0 (nm s!"{t}::c_shape") []
  let sigName := s!"{g}$c_signature"
  let signature : Item := .fn sigName [] [] none
    { Flat.ofClauses [.mk [] [.expr (.tuple ((retKind :: kinds).map kindExpr ++ [Flat.Gen.Expr.int 0]))]] with comptime := some (.named sigName) }
  -- (On the Rust VM, C's whole numbers and addresses given to the function
  -- as its types have them.)
  let plain : (Int ⊕ String) → Bool := fun
    | .inl k => k != 1000 && k != 1001
    | .inr _ => false
  let entryName := s!"{g}$c_entry"
  let usize := TypeExpr.name "usize" []
  let entry : List Item :=
    if (retKind :: kinds).all plain then
      let given : List (TypeExpr × Flat.Gen.Expr) := (params.zipIdx).map fun ((t : TypeExpr), (i : Nat)) => match t with
        | .name "%lang::Ptr" [_] => (usize, Flat.Gen.Expr.call (numbered (2 * i)) (.name (some langQual) (.text "ptr_at")) [nm s!"%a{i}"])
        | .name "%lang::PtrMut" [_] => (usize, .call (numbered (2 * i)) (.name (some langQual) (.text "ptr_mut_at")) [nm s!"%a{i}"])
        | t => (t, nm s!"%a{i}")
      let called := Flat.Gen.Expr.call (numbered (2 * params.length)) (nm g) (given.map (·.2))
      let (gives, body) : TypeExpr × Flat.Gen.Expr := match retT with
        | .name "%lang::Ptr" [_] => (usize, Flat.Gen.Expr.call (numbered (2 * params.length + 1)) (.name (some langQual) (.text "ptr_address")) [called])
        | .name "%lang::PtrMut" [_] => (usize, .call (numbered (2 * params.length + 1)) (.name (some langQual) (.text "ptr_mut_address")) [called])
        | t => (t, called)
      let pats := (List.range params.length).map fun i => Pattern.var (.text s!"%a{i}")
      [Item.fnOf entryName (given.map fun (t, _) => some t) (some gives) [.mk pats [.expr body]], Item.unsafeFn entryName]
    else []
  -- (Where C gives or takes a float or a struct by value, the Rust VM has no
  -- way to give it what C passes: `c_callback` of it says so there, by
  -- this mark, `Elab`; natively its bridge is given.)
  let native : List Item := if entry.isEmpty then [Item.fnOf s!"{g}$c_native" [] (some (.tuple [])) [.mk [] [.expr (.tuple [])]]] else []
  pure (items ++ [signature] ++ entry ++ native
    ++ [Item.attr .cExport [g, g, sigName, if entry.isEmpty then "" else entryName, ""]])

/-- `extern "C" { .. }`: the functions it declares; `extern "C" fn` with a
body, read by `next`: `parseExternFn`. -/
private partial def parseExtern (next : P (List Item)) : P (List Item) := do
  -- `extern "C" { fn name(a: usize) -> i32; }`: functions that are not
  -- written in the language, each called by its name as C has it.
  advance
  if let .str _ := ← peek then advance
  if (← peek) == .ident "fn" then return ← parseExternFn next
  expectPunct "{"
  let mut items : Array Item := #[]
  repeat
    if (← peek) == .punct "}" then break
    unless (← peek) == .ident "fn" do failAt "expected `fn`: a foreign function"
    advance
    let name ← expectIdent
    expectPunct "("
    -- (Each with where it is written: what names the calls made of it, of
    -- functions generic in what a pointer points to, whose callers say how
    -- that is destroyed.)
    let params ← listUntil (atPunct ")") do
      let _ ← expectIdent
      expectPunct ":"
      let id := (← read).base + (← get) + 1
      pure (id, ← parseType)
    expectPunct ")"
    let retId := (← read).base + (← get) + 1
    let ret ← if ← acceptPunct "->" then parseType else pure (.tuple [])
    expectPunct ";"
    -- How a type is given to C and taken from it: the type the function
    -- is declared with, how a value of it is made the bits C takes, how
    -- what C gives is made a value of it, what C gives (so many bits; 1000
    -- a double, 1001 a float), and where C takes it (0 with the whole
    -- numbers and addresses, 1 as a double, 2 as a float).
    let call1 := fun (f : String) (x : Flat.Gen.Expr) => Flat.Gen.Expr.call 0 (.name (some langQual) (.text f)) [x]
    let rec kind (site : Nat) (fuel : Nat) : TypeExpr →
        P (TypeExpr × (Flat.Gen.Expr → Flat.Gen.Expr) × (Flat.Gen.Expr → Flat.Gen.Expr) × Int × Nat) := fun t =>
      match t with
      | .name "i64" [] => pure (t, id, id, 64, 0)
      | .name "f64" [] => pure (t, call1 "f64_bits", call1 "f64_of", 1000, 1)
      | .name "f32" [] => pure (t, call1 "f32_bits", call1 "f32_of", 1001, 2)
      | .name "%lang::Ptr" [_] =>
        pure (t, fun x => .call site (.name (some langQual) (.text "ptr_address")) [x],
          fun r => .call site (.name (some langQual) (.text "ptr_at")) [r], 64, 0)
      | .name "%lang::PtrMut" [_] =>
        pure (t, fun x => .call site (.name (some langQual) (.text "ptr_mut_address")) [x],
          fun r => .call site (.name (some langQual) (.text "ptr_mut_at")) [r], 64, 0)
      | .name name [] =>
        match scalars.lookup name, cTypes.lookup (lastSegment name), fuel with
        -- (A whole number is given as it is, of its type.)
        | some (some w), _, _ => pure (t, id, id, w, 0)
        -- C's own names for its types are the types they are here.
        | _, some as, fuel + 1 => kind site fuel (.name as [])
        | _, _, _ => failAt s!"a foreign function takes and gives whole numbers, floats, addresses (`i64`, a type such as `i32`, `usize` or `f64`, `*const T`, `*mut T`) and `#[repr(C)]` structs, not `{name}`"
      | _ => failAt "a foreign function takes and gives whole numbers, floats, addresses (`i64`, a type such as `i32`, `usize` or `f64`, `*const T`, `*mut T`) and `#[repr(C)]` structs"
    -- A `#[repr(C)]` struct is given to C by value from memory of its own,
    -- where it is written as C lays it out (`c_given`), with its shape
    -- (`T::c_shape()`): where C keeps it is the foreign call's to work out
    -- (`3`). One C gives is written by C to memory (`c_room`), given to the
    -- call before what C takes, and read from it (`c_taken`).
    let reprs := (← read).records
    let nm := fun (s : String) => Flat.Gen.Expr.name none (.text s)
    let mut args : Array Flat.Gen.Expr := #[]
    let mut declared : Array TypeExpr := #[]
    let mut classes : Nat := 0
    let mut place : Nat := 1
    let mut pre : Array Flat.Gen.Stmt := #[]
    let mut post : Array Flat.Gen.Stmt := #[]
    for ((pid, p), i) in params.zipIdx do
      if let some (.inr t) := cKindOf reprs 4 p then
        declared := declared.push p
        pre := pre.push (.let_ (.var (.text s!"%s{i}")) (.call 0 (nm s!"{t}::c_shape") []))
        pre := pre.push (.let_ (.var (.text s!"%p{i}")) (.call pid (.name (some langQual) (.text "c_given")) [nm s!"%s{i}", nm s!"%a{i}"]))
        post := post.push (.expr (.call 0 (.name (some langQual) (.text "mem_free")) [nm s!"%p{i}"]))
        args := args ++ #[nm s!"%s{i}", nm s!"%p{i}"]
        classes := classes + 3 * place
      else
        let (ty, into, _, _, cls) ← kind pid 4 p
        declared := declared.push ty
        args := args.push (into (nm s!"%a{i}"))
        classes := classes + cls * place
      place := place * 4
    let symbol := name.toUTF8.toList.map fun b => Flat.Gen.Expr.int b.toNat
    let foreign := fun (bits : Int) (first : List Flat.Gen.Expr) =>
      Flat.Gen.Expr.call 0 (nm foreignCall) (symbol ++ [.int 0, .int bits, .int classes] ++ first ++ args.toList)
    let (retTy, body) ← match ret, cKindOf reprs 4 ret with
      | .tuple [], _ =>
        pure (TypeExpr.tuple [], pre.toList ++ [.expr (foreign 0 [])] ++ post.toList ++ [.expr (.tuple [])])
      | _, some (.inr t) =>
        let room : List Flat.Gen.Stmt := [.let_ (.var (.text "%rs")) (.call 0 (nm s!"{t}::c_shape") []),
          .let_ (.var (.text "%rp")) (.call 0 (.name (some langQual) (.text "c_room")) [nm "%rs"])]
        pure (ret, pre.toList ++ room ++ [.expr (foreign cStructKind [nm "%rs", nm "%rp"])] ++ post.toList
          ++ [.expr (.call retId (.name (some langQual) (.text "c_taken")) [nm "%rp"])])
      | t, _ => do
        let (ty, _, back, bits, _) ← kind retId 4 t
        if post.isEmpty then pure (ty, pre.toList ++ [.expr (back (foreign bits []))])
        else pure (ty, pre.toList ++ [.let_ (.var (.text "%r")) (back (foreign bits []))] ++ post.toList ++ [.expr (nm "%r")])
    let pats := (List.range params.length).map fun i => Pattern.var (.text s!"%a{i}")
    items := items.push (Item.fnOf name (declared.toList.map some) (some retTy) [.mk pats body])
    items := items.push (.unsafeFn name)
  expectPunct "}"
  pure items.toList

/-- Each constant, `const NAME: T = value;`, with a function that works its
value out (`NAME$const`, run at compile time): which the name stands for,
the value as written where it is written out (a pattern can be a name for
one) or a call of the function, the resolver says, knowing which names are
constructors (`Modules.resolveItemF`). The function is placed where the
constant is written, `at_`, where that is known. -/
private def constItems (items : List Item) (at_ : Option Token := none) : List Item :=
  let one := fun (name : String) (b : Flat.Body) (e : Flat.ExprId) (item : Item) (wrap : Item → Item) =>
    match b.expr e with
    | .call _ f #[value] =>
      if b.isMark f .comptime then
        let fn := constFnName name
        let s : Flat.Gen.Stmt := .expr (.copy b value)
        let s := match at_ with
          | some t => .located t.line t.col s
          | none => s
        [wrap item, wrap (.fn fn [] [] none { Flat.ofClauses [.mk [] [s]] with comptime := some (.named name), at_ := b.at_ })]
      else [item]
    | _ => [item]
  items.flatMap fun
    | item@(.alias name b e) => one name b e item id
    | .pub parent item@(.alias name b e) => one name b e item (.pub parent)
    | item => [item]

/-- A declaration, and with it what was written beside it. -/
private partial def parseItemGroup : P (List Item) := do
  match ← peek with
  | .punct "#" =>
    parseAttributed parseItemGroup
  | .ident "pub" =>
    let parent := (← acceptPub).getD .all
    -- `pub extern "C" { .. }`: each of its functions is `pub`.
    if (← peek) == .ident "extern" then
      -- (`pub extern "C" fn`: exported, C's to link against.)
      return (← parseItemGroup).map fun
        | .fn name ps annots ret clauses => .pub parent (.fn name ps annots ret clauses)
        | .attr .cExport [f, sym, sig, entry, _] => .attr .cExport [f, sym, sig, entry, "pub"]
        | item => item
    -- `pub use a::{b, c}` is `pub` for each; with a declaration, for it and
    -- not for what is written out beside it.
    match ← parseItemGroup with
    | items@(.import _ _ _ :: _) => pure (items.map (.pub parent))
    -- (A constant's function is as visible as it is: its uses call it.)
    | item :: more => pure (.pub parent item :: more.map fun
        | .fn n ps annots ret clauses => if clauses.comptime.isSome || isLetFn n then .pub parent (.fn n ps annots ret clauses) else .fn n ps annots ret clauses
        | other => other)
    | [] => pure []
  | .ident "mod" =>
    advance
    let name ← expectIdent
    if ← acceptPunct ";" then return [.module name none]
    expectPunct "{"
    -- A module has its own operators: those it declares and those it brings
    -- in, and the prelude's.
    let ctx ← read
    let inner := ctx.path ++ [name]
    let fix := (ctx.tables.lookup inner).getD ctx.fix
    -- The functions written in blocks of this module are the module's.
    let madeBefore := (← getThe (Array Item)).size
    let items ← withReader (fun r => { r with path := inner, fix }) do
      let mut items : Array Item := #[]
      repeat
        if (← peek) == .punct "}" then break
        items := items ++ (← parseItemGroup).toArray
      pure items
    expectPunct "}"
    let made ← getThe (Array Item)
    modifyThe (Array Item) (·.extract 0 madeBefore)
    pure [.module name (some (items.toList ++ (made.extract madeBefore made.size).toList))]
  | .ident "use" =>
    advance
    let items ← parseUseTree []
    expectPunct ";"
    pure items
  | .ident "unsafe" =>
    -- `unsafe fn`: a function that can be named only where `unsafe` is written.
    advance
    match ← parseItemGroup with
    | items@(.fn name _ _ _ _ :: _) => pure (items ++ [.unsafeFn name])
    -- `unsafe trait`: one whose implementations promise more than the
    -- checker sees; `unsafe impl` is the promise.
    | items@(.trait name _ :: _) => pure (items ++ [.attr .unsafeTrait [name]])
    | items@(.impl { trait := tr, head := head, .. } :: _) =>
      pure (items ++ [.attr .unsafeImpl [tr.base, head.spell]])
    | _ => failAt "`unsafe` is written before `fn`, `trait` or `impl`, or before a block"
  | .ident "extern" =>
    parseExtern parseItemGroup
  | .ident "struct" =>
    advance
    let name ← expectIdent
    -- What is asked of a type parameter, `struct W<T: Show>` or `where T:
    -- Show` before or after the fields, is asked where a `W` is built.
    let (params, bounds, defaults, variadic) ← parseGenericsFull
    let before := (← parseWhere).all
    let (fields, names, pubs) ← parseFieldDecls
    let after := (← parseWhere).all
    let _ ← acceptPunct ";"
    let asked := bounds ++ before ++ after
    pure ([.struct name params fields, .fieldNames name names pubs]
      ++ (if asked.isEmpty then [] else [.bounds name asked])
      ++ defaultsOf name defaults variadic)
  | .ident "enum" =>
    advance
    let name ← expectIdent
    let (params, bounds, defaults, variadic) ← parseGenericsFull
    let more := (← parseWhere).all
    let asked := bounds ++ more
    expectPunct "{"
    let mut ctors : Array (String × List TypeExpr) := #[]
    let mut named : Array Item := #[]
    repeat
      if (← peek) == .punct "}" then break
      let c ← expectIdent
      let (fields, names, _) ← parseFieldDecls
      ctors := ctors.push (c, fields)
      -- A constructor's fields are as visible as the type.
      -- (Kept for one without names too: how many fields it has is what
      -- `..` in a pattern stands for the rest of.)
      named := named.push (.fieldNames c names (fields.map fun _ => some .all))
      if !(← acceptPunct ",") then break
    expectPunct "}"
    pure (.enum name params ctors.toList :: named.toList
      ++ (if asked.isEmpty then [] else [.bounds name asked])
      ++ defaultsOf name defaults variadic)
  | .ident "type" =>
    advance
    let name ← expectIdent
    let params ← parseGenerics
    expectPunct "="
    let body ← parseType
    let _ ← acceptPunct ";"
    pure [.typeAlias name params body]
  | .ident "fn" =>
    let (item, bounds) ← parseFn
    match item, bounds with
    | .fn name _ _ _ _, _ :: _ => pure [item, .bounds name bounds]
    | _, _ => pure [item]
  | .ident "trait" => parseTrait
  | .ident "let" =>
    -- A top-level `let`, with the function that computes its value where
    -- it is used (`letFnName`), placed where the `let` is: its type is its
    -- value's, as a constant's (`Check.valueFn`).
    -- (Not one written out as a name, a number, or a call of a name of
    -- such, a constructor's: that is what each use of it is, as written.)
    let at_ ← peekTok
    match ← parseItem with
    | item@(.alias name b e) =>
      match b.expr e with
      | .call _ _ #[v] =>
        let rec plain (fuel : Nat) (x : Flat.ExprId) : Bool :=
          match fuel with
          | 0 => false
          | fuel + 1 => match b.expr x with
            | .int _ => true
            | .name none (.text n) => n.front.isAlpha
            | .tuple es => es.all (plain fuel)
            | .call _ f args =>
              if b.isMark f .ascribe then (args[0]?).any (plain fuel)
              else match b.expr f with
                | .name none (.text n) => n.front.isAlpha && args.all (plain fuel)
                | _ => false
            | _ => false
        if plain 64 v then return [.alias name b v]
        pure [item, .fn (letFnName name) [] [] none { Flat.ofClauses [.mk [] [.located at_.line at_.col (.expr (.copy b v))]] with at_ := some ⟨at_.line, at_.col⟩ }]
      | _ => pure [item]
    | item => pure [item]
  | _ =>
    let at_ ← peekTok
    match ← parseItem with
    -- The functions of `impl Type { .. }` are this module's.
    | .module name (some items) => if name == inherentMark then pure (constItems items) else pure [.module name (some items)]
    | item => pure (constItems [item] (some at_))

private partial def parseItems : P (List Item) := do
  let mut out : Array Item := #[]
  repeat
    if (← peek) == .eof then break
    out := out ++ (← parseItemGroup).toArray
  pure out.toList

/-- What earlier parses of a text made of each group of its items, each a
job (`Jobs`) of the token the group began at, whose own input is its tokens
and the one after, read with what the text declares: where it ended, its
items, and the functions written in its blocks. -/
abbrev ItemsKept := Jobs.Table (Nat × List Item × Array Item)

/-- The tokens from `i` to `j`, and the one after, with `seed`. -/
def tokensHash (toks : Array Token) (i j : Nat) (seed : UInt64) : UInt64 := Id.run do
  let mut h := seed
  for k in [i:min (j + 1) toks.size] do
    h := mixHash h (hash toks[k]!)
  h

/-- A text's operators, as what its items are read with. -/
def fixKey (f : Fixities) : UInt64 :=
  hash (f.infixes.map (fun (o, p, a) => (o, p, match a with
    | .left => (0 : Nat)
    | .right => 1
    | .non => 2)), f.prefixes, f.bound)

/-- `parseItems`, each group of items taken from `kept` where it began at the
same token, its tokens and the one after the same, read with the same: the
items are numbered by where their tokens are, so they are what parsing them
again would give. Each group's items as `unmutItems` makes them, which goes
item by item; the functions written in blocks as parsed. Gives
each group, for the next. -/
private partial def parseItemsKept (kept : ItemsKept) : P (List Item × ItemsKept) := do
  let ctx ← read
  let reads : Array (Jobs.Id × UInt64) := #[(⟨Jobs.Stage.textsDeclare, 0⟩, hash (ctx.records, ctx.base, ctx.path,
    ctx.fixed, fixKey ctx.fix, ctx.tables.map fun (p, f) => (p, fixKey f)))]
  let mut out : Array Item := #[]
  let mut made : ItemsKept := {}
  repeat
    if (← peek) == .eof then break
    let i ← getThe Nat
    let taken := (kept[i.toUInt64]?).bind (·.find? fun k =>
      k.out.1 ≤ ctx.toks.size && k.reads == reads && tokensHash ctx.toks i k.out.1 0 == k.own)
    if let some k := taken then
      let (j, items, locals) := k.out
      set (σ := Nat) j
      modifyThe (Array Item) (· ++ locals)
      out := out ++ items.toArray
      made := made.put i.toUInt64 k
      continue
    let before := (← getThe (Array Item)).size
    let group := unmutItems (← parseItemGroup)
    let j ← getThe Nat
    let m ← getThe (Array Item)
    out := out ++ group.toArray
    let own := tokensHash ctx.toks i j 0
    made := made.put i.toUInt64 { own, reads, hash := mixHash own (hash reads), out := (j, group, m.extract before m.size) }
  pure (out.toList, made)

/-- The constructors a token stream declares with named fields: `struct Name
{ a: A }` and, inside an enum, `Name { a: A }`. -/
private def collectRecords (toks : Array Token) : List String := Id.run do
  let tok := fun (i : Nat) => (toks[i]?.map (·.tok)).getD .eof
  -- Past `<...>`, if it starts at `i`.
  let pastGenerics := fun (i : Nat) => Id.run do
    if tok i != .op "<" then return i
    let mut j := i + 1
    let mut depth := 1
    while j < toks.size && depth != 0 do
      match tok j with
      | .op "<" => depth := depth + 1
      | .op ">" => depth := depth - 1
      | _ => pure ()
      j := j + 1
    j
  -- Past `where ..`, if it starts at `i`: up to the brace, bracket or `;`
  -- that ends it.
  let pastWhere := fun (i : Nat) => Id.run do
    if tok i != .ident "where" then return i
    let mut j := i + 1
    let mut depth := 0
    while j < toks.size do
      match tok j with
      | .op "<" => depth := depth + 1
      | .op ">" => depth := depth - 1
      | .punct "{" | .punct ";" => if depth == 0 then break
      | _ => pure ()
      j := j + 1
    j
  let mut out : List String := []
  for i in [0:toks.size] do
    match tok i, tok (i + 1) with
    | .ident "struct", .ident name =>
      if tok (pastWhere (pastGenerics (i + 2))) == .punct "{" then out := name :: out
      -- (`#[repr(C)]` before it, `pub` between: one C may be given by
      -- value, `reprMark`.)
      let k := if i ≥ 1 && tok (i - 1) == .ident "pub" then i - 1 else i
      if k ≥ 7 && tok (k - 7) == .punct "#" && tok (k - 6) == .punct "[" && tok (k - 5) == .ident "repr"
          && tok (k - 4) == .punct "(" && tok (k - 3) == .ident "C" && tok (k - 2) == .punct ")" && tok (k - 1) == .punct "]" then
        out := reprMark name :: out
    | .ident "enum", .ident _ =>
      -- Each constructor at the top of the enum's braces that has braces.
      let mut j := pastWhere (pastGenerics (i + 2))
      if tok j == .punct "{" then
        let mut depth := 0
        j := j + 1
        while j < toks.size do
          match tok j with
          | .punct "}" => if depth == 0 then break else depth := depth - 1
          | .punct "(" => depth := depth + 1
          | .punct ")" => depth := depth - 1
          | .punct "{" => depth := depth + 1
          | .ident c => if depth == 0 && tok (j + 1) == .punct "{" then out := c :: out
          | _ => pure ()
          j := j + 1
    | _, _ => pure ()
  out

/-- Collect the fixity declarations of a token stream. With `refuseConflicts`
(the tokens of one module, from no fixities), two declarations of one
operator's infix fixity, or of its prefix one, that say different things
are refused (specification 14: conflicting explicit fixities are errors). -/
private def collectFixities (toks : Array Token) (fix : Fixities)
    (here : Nat → Bool := fun _ => true) (refuseConflicts : Bool := false) : Except String Fixities := do
  let mut fix := fix
  for i in [0:toks.size] do
    match toks[i]?.map (·.tok), toks[i + 1]?.map (·.tok), toks[i + 2]?.map (·.tok) with
    | some (.ident kind), some (.int prec), some nameTok =>
      if fixityKinds.contains kind && here i then
        let line := (toks[i]?.getD default).line
        let name ← match nameTok with
          | .ident s => pure s
          | .op s => pure s
          | _ => throw s!"{line}: a fixity declaration needs an operator name"
        if prec > 255 then
          throw s!"{line}: a precedence is from 0 to 255, and `{name}` is given {prec}"
        let conflict := fun (before : String) =>
          s!"{line}: `{kind} {prec} {name}` conflicts with `{before} {name}` declared before in this module: an operator has one infix fixity and one prefix fixity"
        if kind == "prefix" then
          if refuseConflicts then
            if let some p := fix.prefixes.lookup name then
              unless p == prec do throw (conflict s!"prefix {p}")
          fix := { fix with prefixes := (name, prec) :: fix.prefixes }
        else
          let assoc := if kind == "infixl" then Assoc.left
            else if kind == "infixr" then Assoc.right else Assoc.non
          if refuseConflicts then
            if let some (p, a) := fix.infixes.lookup name then
              unless p == prec && a == assoc do
                let k := match a with
                  | .left => "infixl"
                  | .right => "infixr"
                  | .non => "infix"
                throw (conflict s!"{k} {p}")
          fix := { fix with infixes := (name, prec, assoc) :: fix.infixes }
        -- `= function`: the function the operator stands for in this place.
        match toks[i + 3]?.map (·.tok), toks[i + 4]?.map (·.tok) with
        | some (Tok.punct "="), some (Tok.ident f) =>
          -- (the function may be written with the module it is in)
          let mut path := f
          let mut j := i + 5
          while (toks[j]?.map (·.tok)) == some (Tok.punct "::") do
            match toks[j + 1]?.map (·.tok) with
            | some (Tok.ident g) =>
              path := path ++ "::" ++ g
              j := j + 2
            | _ => break
          fix := { fix with bound := (name, kind == "prefix", path) :: fix.bound }
        | _, _ => pure ()
    | _, _, _ => pure ()
  pure fix

/-- What a text declares that has to be known before any text of the program
is parsed: its operators, added to `fix`, and its constructors with named
fields. -/
def declaredSyntax (fix : Fixities) (src : String) (lexed : Option (Array Token) := none) :
    Except String (Fixities × List String) := do
  let toks ← match lexed with
    | some toks => pure toks
    | none => lex src
  pure (← collectFixities toks fix, collectRecords toks)

/-- The module each token of a text is written in, as a path from the text's
own module. -/
private def tokenModules (toks : Array Token) : Array (List String) := Id.run do
  let tok := fun (i : Nat) => (toks[i]?.map (·.tok)).getD .eof
  let mut out : Array (List String) := #[]
  let mut inside : List (String × Nat) := []
  let mut depth := 0
  for i in [0:toks.size] do
    match tok i, tok (i + 1), tok (i + 2) with
    | .ident "mod", .ident name, .punct "{" =>
      out := out.push (inside.map (·.1)).reverse
      inside := (name, depth + 1) :: inside
    | .punct "{", _, _ =>
      depth := depth + 1
      out := out.push (inside.map (·.1)).reverse
    | .punct "}", _, _ =>
      if (inside.head?.map (·.2)) == some depth then inside := inside.drop 1
      depth := depth - 1
      out := out.push (inside.map (·.1)).reverse
    | _, _, _ => out := out.push (inside.map (·.1)).reverse
  out

/-- The modules a text says are files of their own, `mod name;`: each as its
path from the module the text is, through the modules written in the text. -/
def fileModules (src : String) : Except String (List (List String)) := do
  -- (A text that never writes `mod` declares none: not read as tokens.)
  if (src.splitOn "mod").length == 1 then return []
  let toks ← lex src
  let tok := fun (i : Nat) => (toks[i]?.map (·.tok)).getD .eof
  let at_ := tokenModules toks
  pure ((List.range toks.size).filterMap fun i =>
    match tok i, tok (i + 1), tok (i + 2) with
    | .ident "mod", .ident name, .punct ";" => some ((at_[i]?).getD [] ++ [name])
    | _, _, _ => none)

/-- What a `use` written from token `i` on brings: each path, and whether it
is everything of a module. -/
private partial def useLeaves (tok : Nat → Tok) (i : Nat) (before : List String) :
    List (List String × Bool) × Nat :=
  match tok i with
  | .punct "{" => Id.run do
    let mut out : List (List String × Bool) := []
    let mut at_ := i + 1
    let mut fuel := 256
    while fuel > 0 && tok at_ != .punct "}" && tok at_ != .eof do
      fuel := fuel - 1
      let (more, next) := useLeaves tok at_ before
      out := out ++ more
      at_ := if tok next == .punct "," then next + 1 else next
    (out, at_ + 1)
  | .op "*" => ([(before, true)], i + 1)
  | .op s => ([(before ++ [s], false)], i + 1)
  | .ident seg =>
    if tok (i + 1) == .punct "::" then useLeaves tok (i + 2) (before ++ [seg])
    else
      let path := if seg == "self" && !before.isEmpty then before else before ++ [seg]
      ([(path, false)], if tok (i + 1) == .ident "as" then i + 3 else i + 1)
  | _ => ([], i + 1)

/-- What one text of a program says that has to be known before any text is
parsed: the operators each of its modules declares, what each brings in with
`use`, its constructors with named fields, and every name written in it. -/
structure TextSyntax where
  own : List (List String × Fixities)
  uses : List (List String × List String × Bool)
  records : List String
  names : List String

/-- That, for the text that is the module `base`. -/
def textSyntax (base : List String) (src : String) (lexed : Option (Array Token) := none) :
    Except String TextSyntax := do
  let toks ← match lexed with
    | some toks => pure toks
    | none => lex src
  let mods := tokenModules toks
  let tok := fun (i : Nat) => (toks[i]?.map (·.tok)).getD .eof
  let mut own : List (List String × Fixities) := []
  let mut uses : List (List String × List String × Bool) := []
  for rel in ([] :: mods.toList).eraseDups do
    own := own ++ [(base ++ rel, ← collectFixities toks {} (fun i => mods[i]? == some rel) (refuseConflicts := true))]
  for i in [0:toks.size] do
    if tok i == .ident "use" then
      let first := i == 0 || match tok (i - 1) with
        | .punct ";" | .punct "}" | .punct "{" | .punct ")" | .ident "pub" => true
        | _ => false
      if first then
        uses := uses ++ (useLeaves tok (i + 1) []).1.map fun (p, glob) => (base ++ mods[i]?.getD [], p, glob)
  let names := toks.toList.filterMap fun t =>
    match t.tok with
    | .ident s => some s
    | _ => none
  pure { own, uses, records := collectRecords toks, names }

/-- The operators of each module of a program. An operator's fixity holds in
the module that declares it, and in one that brings in, with `use`, the
function the operator stands for; the prelude's hold in every module. `texts`
is what each of the program's texts says, in the program's order. -/
def joinFixities (prelude : Fixities) (texts : List TextSyntax) :
    Except String (List (List String × Fixities)) := do
  let own := texts.flatMap (·.own)
  let uses := texts.flatMap (·.uses)
  own.mapM fun (m, mine) => do
    let mut fix := mine
    for (user, path, glob) in uses do
      if user == m then
        let (segs, name) := if glob then (path, none) else (path.dropLast, path.getLast?)
        let target := match segs with
          | "crate" :: rest => rest
          | "self" :: rest => m ++ rest
          | "super" :: rest => m.dropLast ++ rest
          | _ => if (own.lookup (m ++ segs)).isSome then m ++ segs else segs
        if let some theirs := own.lookup target then
          for (op, prec, assoc) in theirs.infixes do
            if glob || name == some op || name == some (theirs.function op false) then
              match fix.infixes.lookup op with
              | some (p, a) =>
                unless p == prec && a == assoc do
                  throw s!"the operator `{op}` is brought in with one fixity where it already has another"
              | none =>
                fix := { fix with
                  infixes := (op, prec, assoc) :: fix.infixes
                  bound := (theirs.bound.filter fun (o, pre, _) => o == op && !pre) ++ fix.bound }
          for (op, prec) in theirs.prefixes do
            if glob || name == some op || name == some (theirs.function op true) then
              match fix.prefixes.lookup op with
              | some p =>
                unless p == prec do
                  throw s!"the operator `{op}` is brought in with one fixity where it already has another"
              | none =>
                fix := { fix with
                  prefixes := (op, prec) :: fix.prefixes
                  bound := (theirs.bound.filter fun (o, pre, _) => o == op && pre) ++ fix.bound }
    pure (m, { infixes := fix.infixes ++ prelude.infixes, prefixes := fix.prefixes ++ prelude.prefixes,
               bound := fix.bound ++ prelude.bound })

/-! ## Lists of types as parameters

`impl<H, ..R> Count for (H, ..R) where (..R): Count { .. }` is one
implementation for tuples of every length: `(H, ..R)` is a tuple's first and
the rest. What its functions spread of a list of values, `let (h, ..rest) =
t`, `(x, ..rest)`, `f(..rest)`, is the prelude's spreads, as long as the
implementation's list. A `..` in square brackets is an array's rest, and one
before no list is a pattern's, as before. -/

/-- The tokens with each implementation that has a list of types as a
parameter, `impl<H, ..R> Trait for (H, ..R)`, made one implementation for
every length (`consOnly`); refused where its list is used one by one. -/
def expandPacks (toks : Array Token) : Except String (Array Token) := do
  let tok := fun (i : Nat) => (toks[i]?.map (·.tok)).getD .eof
  let isDots := fun (i : Nat) => tok i == .punct "." && tok (i + 1) == .punct "."
  let mut out : Array Token := #[]
  let mut i := 0
  while i < toks.size do
    -- `impl<..`: the names after `..` in its parameters.
    if tok i == .ident "impl" && tok (i + 1) == .op "<" then
      let mut j := i + 2
      let mut packs : List String := []
      let mut depth := 1
      while j < toks.size && depth != 0 do
        match tok j with
        | .op "<" => depth := depth + 1
        | .op ">" => depth := depth - 1
        | _ => pure ()
        if depth == 1 && isDots j then
          if let .ident x := tok (j + 2) then packs := packs ++ [x]
        j := j + 1
      if packs.isEmpty then
        out := out.push toks[i]!
        i := i + 1
        continue
      -- The implementation runs to the `}` that closes its body.
      -- (Braces inside `<..>`, an effect row's `Effects = {Threads}` in a
      -- condition, are not its body's.)
      let mut e := j
      let mut braces := 0
      let mut opened := false
      let mut angle : Int := 0
      while e < toks.size && !(opened && braces == 0) do
        match tok e with
        | .op "<" => if !opened then angle := angle + 1
        | .op ">" => if !opened then angle := angle - 1
        | .op ">>" => if !opened then angle := angle - 2
        | .punct "{" => if opened || angle <= 0 then braces := braces + 1; opened := true
        | .punct "}" => if opened then braces := braces - 1
        | _ => pure ()
        e := e + 1
      let body := toks.extract i e
      -- One whose lists are only the rest of a tuple, `(H, ..R)` or
      -- `(..R)`, is one implementation for every length: the rest is a type
      -- parameter of its own (`Traits.consHead`). (Its lists of values
      -- spread written with the prelude's spreads, `spreadValues`.)
      if let some once := consOnly (spreadValues body (j - i) packs) (j - i) packs then
        out := out ++ once
        i := e
        continue
      let at_ := toks[i]!
      throw s!"{at_.line}:{at_.col}: this implementation uses its list of types `..{packs.headD ""}` one by one (what is in it, `(..Option<R>)`; what each element has, `..R: Trait`; two lists in one tuple; or a list of values spread elsewhere than first or last of a tuple): write it for the list's first and rest, `impl<H, ..R> Trait for (H, ..R)`, each element a step of its own"
    else
      out := out.push toks[i]!
      i := i + 1
  return out
where
  /-- An implementation (`body`, its parameters ending before `params`)
  whose lists of types are each a tuple, read as one: `..R` among its
  parameters written `R`, and what is spread read by the parser as types
  (`(H, ..R)`, `(..G, X)`, `Fn<(..P)>`: `parseType`, `parsePack`). None if
  it spreads a list of values (`spreadValues` writes those it can),
  something of a list's elements (`(..Option<T>)`), or asks something of
  each element (`..S: Get<T>`): those are refused (`expandPacks`). -/
  consOnly (body : Array Token) (params : Nat) (packs : List String) : Option (Array Token) := Id.run do
    let tok := fun (i : Nat) => (body[i]?.map (·.tok)).getD .eof
    let dots := fun (k : Nat) => tok k == .punct "." && tok (k + 1) == .punct "."
      && tok (k + 2) != .punct "." && !(k > 0 && tok (k - 1) == .punct ".")
    for k in [0:body.size] do
      unless dots k do continue
      -- (Among the parameters, one declared: `<..T`, `, ..T`.)
      if k < params && k > 0 && (tok (k - 1) == .op "<" || tok (k - 1) == .punct ",") then continue
      -- (`..` alone: the parts of a tuple pattern not written.)
      if tok (k + 2) == .punct ")" || tok (k + 2) == .punct "," then continue
      -- (Of each element, after `where`: written out.)
      if let .ident _ := tok (k + 2) then
        if tok (k + 3) == .punct ":" then return none
      -- What is spread, to the next `,` or closing bracket.
      let mut j := k + 2
      let mut depth : Int := 0
      while j < body.size && !(depth == 0 &&
          (tok j == .punct "," || tok j == .punct ")" || tok j == .op ">" || tok j == .punct "]"
            || tok j == .punct "{")) do
        match tok j with
        | .punct "(" | .punct "[" | .op "<" => depth := depth + 1
        | .punct ")" | .punct "]" | .op ">" => depth := depth - 1
        | .op ">>" => depth := depth - 2
        | _ => pure ()
        j := j + 1
      -- One name: a list of types, spread; of values, written out.
      if j == k + 3 then
        match tok (k + 2) with
        | .ident x => if packs.contains x then continue else return none
        | _ => return none
      -- Else each list it names is itself spread whole, `(..R)`, or is what
      -- is asked of, `..R::Got<'a>`: what the list's implementation of the
      -- trait gives.
      for m in [k + 2:j] do
        if let .ident x := tok m then
          let whole := m ≥ 3 && tok (m - 3) == .punct "(" && dots (m - 2) && tok (m + 1) == .punct ")"
          let asked := m == k + 2 && tok (m + 1) == .punct "::"
          if packs.contains x && !whole && !asked then return none
    -- The parameters, without `..` before those declared.
    let mut out : Array Token := #[]
    let mut k := 0
    while k < params do
      if dots k && k > 0 && (tok (k - 1) == .op "<" || tok (k - 1) == .punct ",") then k := k + 2
      else
        out := out.push body[k]!
        k := k + 1
    pure (some (out ++ body.extract params body.size))
  /-- What an implementation for every length spreads of a list of values,
  written with the prelude's `spread_split`, `spread_cons` and
  `spread_snoc`, which are written out for the length each use has where the
  implementations are known (`Elab.Specialize`), and `R: Spread` asked of
  each of its lists of types for that: `let (p, ..r) = e` is `let (p, r) =
  spread_split(e)`, `let (..r) = e` is `let r = e`, `(a, ..e)` is
  `spread_cons(a, e)`, `(..e, a)` is `spread_snoc(e, a)`, and `(..e)` is
  `(e)`. Others are left as they are (`consOnly` turns them away). -/
  spreadValues (body : Array Token) (params : Nat) (packs : List String) : Array Token := Id.run do
    -- (Not for one whose type is a list alone, `(..R)`: its first and rest
    -- are not said.)
    let headTok := fun (i : Nat) => (body[i]?.map (·.tok)).getD .eof
    let mut f := params
    while f < body.size && headTok f != .ident "for" do f := f + 1
    if headTok (f + 1) == .punct "(" && headTok (f + 2) == .punct "." && headTok (f + 3) == .punct "."
        && headTok (f + 5) == .punct ")" then
      return body
    let mut toks := body
    let mut changed := false
    for _ in [0:body.size] do
      match spreadOne toks params packs with
      | some t =>
        toks := t
        changed := true
      | none => break
    if !changed then return body
    -- (`R: Spread` for each list, after what is asked of the rest: before the
    -- body's `{`, the first outside `<..>`.)
    let tok := fun (i : Nat) => (toks[i]?.map (·.tok)).getD .eof
    let mut b := params
    let mut angle : Int := 0
    let mut hasWhere := false
    while b < toks.size do
      match tok b with
      | .op "<" => angle := angle + 1
      | .op ">" => angle := angle - 1
      | .op ">>" => angle := angle - 2
      | .ident "where" => if angle <= 0 then hasWhere := true
      | .punct "{" => if angle <= 0 then break
      | _ => pure ()
      b := b + 1
    let at_ := toks[b]?.getD default
    let mk := fun (t : Tok) => { at_ with tok := t }
    let mut added : Array Token := if hasWhere then #[] else #[mk (.ident "where")]
    for (p, k) in packs.zipIdx do
      if hasWhere || k > 0 then added := added.push (mk (.punct ","))
      added := added ++ #[mk (.ident p), mk (.punct ":"), mk (.ident langQual), mk (.punct "::"), mk (.ident "Spread")]
    return toks.extract 0 b ++ added ++ toks.extract b toks.size
  /-- The first list of values spread that `spreadValues` writes otherwise,
  written so; none if none is left. -/
  spreadOne (toks : Array Token) (params : Nat) (packs : List String) : Option (Array Token) := Id.run do
    let tok := fun (i : Nat) => (toks[i]?.map (·.tok)).getD .eof
    let dots := fun (k : Nat) => tok k == .punct "." && tok (k + 1) == .punct "."
      && tok (k + 2) != .punct "." && !(k > 0 && tok (k - 1) == .punct ".")
    let keywords := ["for", "as", "return", "in", "else", "where", "let", "mut"]
    let mk := fun (at_ : Token) (t : Tok) => { at_ with tok := t }
    -- (Only in the functions' bodies, inside the implementation's braces
    -- and theirs: what is outside is types.)
    let mut braces : Nat := 0
    let mut depthAt : Array Nat := Array.mkEmpty toks.size
    for i in [0:toks.size] do
      depthAt := depthAt.push braces
      match tok i with
      | .punct "{" => braces := braces + 1
      | .punct "}" => braces := braces - 1
      | _ => pure ()
    for k in [params:toks.size] do
      unless dots k && (depthAt[k]?.getD 0) ≥ 2 do continue
      -- (`..` alone, a list of types, or what is asked of each: not values.)
      if tok (k + 2) == .punct ")" || tok (k + 2) == .punct "," then continue
      if let .ident x := tok (k + 2) then
        if packs.contains x then continue
      -- The bracket it is in, and where that closes.
      let mut o := k
      let mut depth : Nat := 0
      let mut found := false
      while o > 0 do
        o := o - 1
        match tok o with
        | .punct ")" | .punct "]" | .punct "}" => depth := depth + 1
        | .punct "(" | .punct "[" | .punct "{" =>
          if depth == 0 then
            found := true
            break
          depth := depth - 1
        | _ => pure ()
      unless found && tok o == .punct "(" do continue
      let mut c := o + 1
      depth := 0
      let mut parts : Array (Nat × Nat) := #[]
      let mut start := o + 1
      while c < toks.size do
        match tok c with
        | .punct "(" | .punct "[" | .punct "{" => depth := depth + 1
        | .punct ")" | .punct "]" | .punct "}" =>
          if depth == 0 then break
          depth := depth - 1
        | .punct "," => if depth == 0 then
            parts := parts.push (start, c)
            start := c + 1
        | _ => pure ()
        c := c + 1
      if start < c then parts := parts.push (start, c)
      let spread := fun ((s, _) : Nat × Nat) => dots s
      let at_ := toks[o]!
      let piece := fun ((s, e) : Nat × Nat) => toks.extract s e
      let inner := fun ((s, e) : Nat × Nat) => toks.extract (s + 2) e
      let paren := fun (a : Array Token) => #[mk at_ (.punct "(")] ++ a ++ #[mk at_ (.punct ")")]
      -- (As long as the implementation's one list: none where it has more.)
      let some list := (match packs with | [p] => some p | _ => none) | continue
      let named := fun (f : String) =>
        (#[mk at_ (.ident s!"{f}_as"), mk at_ (.op "<"), mk at_ (.ident list), mk at_ (.op ">")] : Array Token)
      let call := fun (f : String) (a b : Array Token) =>
        named f ++ #[mk at_ (.punct "(")] ++ a ++ #[mk at_ (.punct ",")] ++ b ++ #[mk at_ (.punct ")")]
      -- A pattern of a `let`: what it is given split first.
      if o > 0 && (tok (o - 1) == .ident "let" || tok (o - 1) == .ident "mut") then
        unless tok (c + 1) == .punct "=" do continue
        -- (What is given, to the `;` that ends the statement.)
        let mut e := c + 2
        depth := 0
        while e < toks.size do
          match tok e with
          | .punct "(" | .punct "[" | .punct "{" => depth := depth + 1
          | .punct ")" | .punct "]" | .punct "}" =>
            if depth == 0 then break
            depth := depth - 1
          | .punct ";" => if depth == 0 then break
          | _ => pure ()
          e := e + 1
        let given := toks.extract (c + 2) e
        match parts.toList with
        | [r] =>
          if spread r then
            return some (toks.extract 0 o ++ inner r ++ #[mk at_ (.punct "=")] ++ given ++ toks.extract e toks.size)
        | [p, r] =>
          if !spread p && spread r then
            return some (toks.extract 0 o ++ paren (piece p ++ #[mk at_ (.punct ",")] ++ inner r)
              ++ #[mk at_ (.punct "=")] ++ named "spread_split" ++ paren given ++ toks.extract e toks.size)
        | _ => pure ()
        continue
      -- A call given a tuple's parts and nothing else, `f(..t)` or
      -- `(*f)(..t)`: `spread_call`.
      let callee : Option Nat := if o == 0 then none else
        match tok (o - 1) with
        | .ident w => if keywords.contains w then none else some (o - 1)
        | .punct ")" => Id.run do
          let mut m := o - 1
          let mut depth : Nat := 0
          while m > 0 do
            m := m - 1
            match tok m with
            | .punct ")" => depth := depth + 1
            | .punct "(" =>
              if depth == 0 then return some m
              depth := depth - 1
            | _ => pure ()
          return none
        | _ => none
      if let some from_ := callee then
        if let [r] := parts.toList then
          if spread r then
            return some (toks.extract 0 from_ ++ named "spread_call" ++ paren (toks.extract from_ o
              ++ #[mk at_ (.punct ",")] ++ inner r) ++ toks.extract (c + 1) toks.size)
        continue
      if o > 0 then
        match tok (o - 1) with
        | .punct "]" | .op ">" => continue
        | _ => pure ()
      -- A tuple: the one list spread first, last or alone.
      let spreads := parts.filter spread
      unless spreads.size == 1 do continue
      let some at' := parts.findIdx? spread | continue
      let front := parts.extract 0 at'
      let back := parts.extract (at' + 1) parts.size
      let rest := paren (inner parts[at']!)
      let made ← if back.isEmpty then
          pure (front.foldr (fun p acc => call "spread_cons" (piece p) acc) rest)
        else if front.isEmpty then
          pure (back.foldl (fun acc p => call "spread_snoc" acc (piece p)) rest)
        else continue
      return some (toks.extract 0 o ++ made ++ toks.extract (c + 1) toks.size)
    return none

/-! ## What the compiler writes of each type: its `Reflect`

Each declared struct and enum is given `impl Reflect for T`, written as text
and read as the program's is, after the module's items: its description
(`INFO`: its name, kind, whether it is `pub`, each constructor's fields
with their names, types and whether each is `pub`), and how a value is
described and a field set from text, field by field. A field of a type the
program describes is described by its type's; a reference or a callable is
opaque. (A type whose declaration is refused, a field's type not known,
is not checked, nor its `Reflect`.) -/

/-- A text in Glorious, quoted. -/
def quoted (s : String) : String :=
  "\"" ++ (s.toList.map fun c => if c == '"' then "\\\"" else if c == '\\' then "\\\\" else c.toString).foldl (· ++ ·) "" ++ "\""

/-- Is a field's type one a value of can be described: not a reference, a
callable, or a type left to be found. -/
partial def describable (t : TypeExpr) : Bool :=
  match t with
  | .name _ args => args.all describable
  | .tuple _ => false
  | _ => false

/-- The text of `impl Reflect for` a declared type, or nothing. What it
names of the library it names by the keys the library marks it with
(`%lang::key`, `langQual`), whatever the program has in scope; the trait's
functions it writes are those of the trait so marked. -/
def reflectText (name : String) (params : List TypeParam) (isPub : Bool)
    (ctors : List (String × List TypeExpr × List String × List Bool)) (enum : Bool) : Option String := Id.run do
  let lib := fun (key : String) => s!"{langQual}::{key}"
  let flag := fun (b : Bool) => lib (if b then "true" else "false")
  -- (`if(c) { a } else { b }`, by the functions the library marks so.)
  let ifElse := fun (c a b : String) => s!"{lib "else"}({lib "if"}({c}) \{ {a} }, \{ {b} })"
  let tys := (params.filter (·.kind == .type)).map (·.name)
  let head := if params.isEmpty then name else s!"{name}<{", ".intercalate (params.map (·.name))}>"
  let generics := if params.isEmpty then "" else s!"<{", ".intercalate (params.map TypeParam.written)}>"
  let bounds := if tys.isEmpty then "" else " where " ++ ", ".intercalate (tys.map (· ++ s!": {lib "Reflect"}"))
  let fieldInfo := fun (n : String) (t : TypeExpr) (p : Bool) =>
    s!"{lib "field_info"}({quoted n}, {quoted t.spell}, {flag p})"
  let variants := ctors.map fun (c, fs, ns, ps) =>
    s!"{lib "variant_info"}({quoted c}, [{", ".intercalate ((fs.zip (ns.zip ps)).map fun (t, n, p) => fieldInfo n t p)}])"
  let kind := lib (if enum then "KindEnum" else "KindStruct")
  let info := s!"{lib "type_info_of"}({quoted name}, {kind}, {flag isPub}, [{", ".intercalate variants}])"
  -- (Each constructor's pattern, its fields bound `f0`, `f1`, ..)
  let pattern := fun (c0 : String) (fs : List TypeExpr) (ns : List String) =>
    -- (An enum's constructor by its type's name: another type of the
    -- module may have one of the same name.)
    let c := if enum then s!"{name}::{c0}" else c0
    let named := !ns.isEmpty && !(ns.headD "").all Char.isDigit
    if fs.isEmpty then c
    else if named then s!"{c} \{ {", ".intercalate ((ns.zipIdx).map fun (n, k) => s!"{n}: f{k}")} }"
    else s!"{c}({", ".intercalate ((List.range fs.length).map (s!"f{·}"))})"
  -- (Whether a field is described or set: it is `pub`, or `all` is asked.)
  let shown := fun (p : Bool) => if p then flag true else "all"
  let describeArm := fun (c : String) (fs : List TypeExpr) (ns : List String) (ps : List Bool) =>
    let parts := (fs.zip (ns.zip ps)).zipIdx.map fun ((t, n, p), k) =>
      let value := if describable t then s!"{lib "reflect_describe"}(f{k}, all, token)" else s!"{lib "OpaqueValue"}({quoted t.spell})"
      ifElse (shown p) s!"{lib "reflect_field"}(&mut fields, {quoted n}, {value})" "()" ++ ";"
    s!"{pattern c fs ns} => let mut fields = {lib "reflect_fields"}(); {" ".intercalate parts} {lib "StructValue"}({quoted c}, fields)"
  let setArm := fun (c : String) (fs : List TypeExpr) (ns : List String) (ps : List Bool) =>
    let none := s!"{lib "reflect_no_field"}(path, {quoted c})"
    let chain := ((fs.zip (ns.zip ps)).zipIdx.foldr (init := none) fun ((t, n, p), k) rest =>
      let set := if describable t then s!"{lib "reflect_set"}(f{k}, text, all, token)"
        else s!"{lib "reflect_refused"}({quoted ("`" ++ n ++ "` is not set from text")})"
      let refused := s!"{lib "reflect_refused"}({quoted ("`" ++ n ++ "` is private: set it with `set_field_unchecked`")})"
      ifElse s!"{lib "reflect_is"}(path, {quoted n})" (ifElse (shown p) set refused) rest)
    s!"{pattern c fs ns} => {chain}"
  let arms := fun (f : String → List TypeExpr → List String → List Bool → String) =>
    ", ".intercalate (ctors.map fun (c, fs, ns, ps) => f c fs ns ps)
  let described := lib "Described"
  let hidden := s!"{lib "OpaqueValue"}({quoted name})"
  let describeBody := ifElse s!"{lib "reflect_shown"}(all, {flag isPub})" s!"{lib "match"}(v) \{ {arms describeArm} }" hidden
  some s!"impl{generics} {lib "Reflect"} for {head}{bounds} \{
    const INFO: {lib "TypeInfo"} = {info};
    fn describe_as(v: &{head}, all: {lib "Bool"}, token: {lib "Unchecked"}) -> {described} \{ {describeBody} }
    fn set_from(v: &mut {head}, path: &str, text: &str, all: {lib "Bool"}, token: {lib "Unchecked"}) -> {lib "Result"}< {described}, {lib "String"}> \{ {lib "match"}(v) \{ {arms setArm} } }
}
"

/-- The `Reflect` of each declared type of a module's items, as text. -/
def reflectTexts (items : List Item) : List String := Id.run do
  let mut out : List String := []
  for (item, k) in items.zipIdx do
    let (isPub, inner) : Bool × Item := match item with
      | .pub _ i => (true, i)
      | i => (false, i)
    -- (The names of its constructors' fields, written beside it.)
    let beside : List (String × List String × List Bool) :=
      ((items.drop (k + 1)).takeWhile fun
        | .fieldNames c _ _ => !c.startsWith "%"
        | _ => false).filterMap fun
        | .fieldNames c ns ps => some (c, ns, ps.map Option.isSome)
        | _ => none
    let fieldsOf := fun (c : String) (n : Nat) =>
      -- (A constructor's fields without names are named by their places.)
      let places := (List.range n).map toString
      match beside.find? (·.1 == c) with
      | some (_, ns, ps) => (if ns.length == n then ns else places, if ps.length == n then ps else List.replicate n false)
      | none => (places, List.replicate n false)
    match inner with
    | .struct n ps fs =>
      let (ns, pubs) := fieldsOf n fs.length
      if let some t := reflectText n ps isPub [(n, fs, ns, pubs)] false then out := out ++ [t]
    | .enum n ps cs =>
      let ctors := cs.map fun (c, fs) => let (ns, pubs) := fieldsOf c fs.length; (c, fs, ns, pubs)
      if let some t := reflectText n ps isPub ctors true then out := out ++ [t]
    | _ => pure ()
  out

/-- Where the identities of a text's reflections begin, after its own: clear
of every text's (each has a million from its base), so that no call of a
reflection is known by the identity of one of the text's. -/
def reflectionBase : Nat := 1000000000000

/-- The modules `std::reflect` is written over: a `Reflect` of their types
would use `std::reflect`, which uses them, and modules use each other in no
circle. (`std::reflect` writes `Vec`'s itself.) -/
def reflectionFree : List (List String) := [["std", "vec"], ["std", "slice"], ["std", "iterator"], ["std", "value"]]

/-- Each declared type's `Reflect` among a module's items, read as its text
is; checked only where something asks it. -/
def reflectionsOf (fix : Fixities) (items : List Item) (base : Nat) (records : List String)
    (tables : List (List String × Fixities)) (path : List String) (fixed : Bool) : Except String (List Item) := do
  if reflectionFree.contains path then return []
  let texts := reflectTexts items
  if texts.isEmpty then return []
  -- (`%lang`, which no program's text can write, one name: what the text
  -- names of the library, `%lang::key`.)
  let lexed ← lex (String.join texts)
  let mut gtoks : Array Token := #[]
  let mut i := 0
  while i < lexed.size do
    let t := lexed[i]!
    if t.tok == .op "%" && (lexed[i + 1]?.map (·.tok)) == some (.ident "lang") then
      gtoks := gtoks.push { t with tok := .ident langQual }
      i := i + 2
    else
      gtoks := gtoks.push t
      i := i + 1
  let fix := if tables.isEmpty then fix else ((tables.lookup path).getD fix)
  let (gitems, ⟨_, glocal, _⟩) ← parseItems { toks := gtoks, fix, records, base, tables, path, fixed } ⟨0, #[], {}⟩
  pure ((gitems ++ glocal.toList).map fun
    | .impl whole => Item.impl { whole with askedOnly := true }
    | other => other)

/-- Parse a source text, given the fixities already in scope. Returns the items
and the fixities including those it declares. `base` keeps the identities of
this text's callable literals apart from those of a text parsed before it.
With `tables`, each module of the text has the operators the table gives it,
and the text is the module `path`. -/
def parseKept (fix : Fixities) (src : String) (base : Nat := 0) (records : List String := [])
    (tables : List (List String × Fixities) := []) (path : List String := [])
    (fixed : Bool := false) (lexed : Option (Array Token) := none)
    (reflect : Bool := true) (kept : Option ItemsKept := none) :
    Except String (List Item × Fixities × ItemsKept) := do
  let toks ← match lexed with
    | some toks => pure toks
    | none => lex src
  let toks ← expandPacks toks
  let fix ← if tables.isEmpty then collectFixities toks fix else pure ((tables.lookup path).getD fix)
  let ctx : PCtx := { toks, fix, records := collectRecords toks ++ records, base, tables, path, fixed }
  match kept with
  | some kept =>
    let ((items, groups), ⟨_, local_, _⟩) ← parseItemsKept kept ctx ⟨0, #[], {}⟩
    let made ← if reflect then reflectionsOf fix (items ++ local_.toList) (base + reflectionBase) (collectRecords toks ++ records) tables path fixed else pure []
    pure (items ++ unmutItems (local_.toList ++ made), fix, groups)
  | none =>
    let (items, ⟨_, local_, _⟩) ← parseItems ctx ⟨0, #[], {}⟩
    let items := items ++ local_.toList
    -- (Each declared type's `Reflect`, read as the text is, after its items;
    -- checked only where something asks it.)
    let made ← if reflect then reflectionsOf fix items (base + reflectionBase) (collectRecords toks ++ records) tables path fixed else pure []
    pure (unmutItems (items ++ made), fix, {})

/-- `parseKept`, nothing taken from an earlier parse. -/
def parse (fix : Fixities) (src : String) (base : Nat := 0) (records : List String := [])
    (tables : List (List String × Fixities) := []) (path : List String := [])
    (fixed : Bool := false) (lexed : Option (Array Token) := none)
    (reflect : Bool := true) :
    Except String (List Item × Fixities) := do
  let (items, fix, _) ← parseKept fix src base records tables path fixed lexed reflect
  pure (items, fix)

end Glorious.Syntax
