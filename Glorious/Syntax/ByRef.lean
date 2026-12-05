module

public import Glorious.Syntax.Flat

/-!
# Patterns that bind by reference

`&mut Circle(r) => ..`: the callable takes the reference, looks at what it
points to to choose a clause, and in the clause each name of the pattern is a
borrow of the part it names. Written out here once for two readers: the
resolver, for what a program writes, with names not yet resolved; and the
checker, for patterns of a value it finds a match of a reference has
(`Check.checkArgsIn`), with names resolved, in a body of their own. What each knows of names is
`RefNames`.
-/

public section

namespace Glorious.Syntax

/-- Is this pattern one that binds by reference, and for writing? -/
def byRef? : Pattern → Option (Bool × Pattern)
  | .marked (.byRef uniq) [p] => some (uniq, p)
  | _ => none

/-- What the writing out needs to know of the names in patterns. -/
structure RefNames (m : Type → Type) where
  /-- What a name in a pattern is: `0` a new name, `1` a constructor, `2` a
  constant. -/
  kind : Ident → m Nat
  /-- A constructor pattern's constructor, as a step names it, and its fields'
  patterns, every one written (records in order, `..` written out). -/
  ctor : Ident → Option String → List Pattern → m (String × List Pattern)
  /-- The constructor a shape asks for, as it is named where it is asked, if
  this is one. -/
  ctorTest : Ident → Option String → m (Option (Option String × Ident))
  /-- A number not given out before. -/
  fresh : m Nat

variable {m : Type → Type} [Monad m] [MonadExceptOf String m]

/-- A pattern as the test of a value's shape that it is, its names left out;
and for each name, the way to the part it names: through tuples by number,
through constructors by constructor and number. -/
partial def shapeOf (rn : RefNames m) (way : List PathStep) : Pattern → m (Pattern × List (Ident × List PathStep))
  | .wild w => pure (.wild w, [])
  | .int n => pure (.int n, [])
  | .scalar t n => pure (.scalar t n, [])
  -- (`..` of a tuple: the parts it stands for, found once types are.)
  | p@(.marked .rest [.int _]) => pure (p, [])
  | .var x => do
    -- A constructor or a constant is a test; a new name names this part.
    if (← rn.kind x) != 0 then pure (.var x, []) else pure (.wild false, [(x, way)])
  | .tuple args => do
    let mut pats : Array Pattern := #[]
    let mut names : List (Ident × List PathStep) := []
    for (p, i) in args.zipIdx do
      let (p, ns) ← shapeOf rn (way ++ [.field (.text (toString i))]) p
      pats := pats.push p
      names := names ++ ns
    pure (.tuple pats.toList, names)
  | .marked _ _ => throw "a pattern that binds by reference is written once, around the whole pattern"
  | .array .. => throw "an array pattern does not bind by reference"
  | .ctor name qual args => do
    let (global, args) ← rn.ctor name qual args
    let mut pats : Array Pattern := #[]
    let mut names : List (Ident × List PathStep) := []
    for (p, i) in args.zipIdx do
      let (p, ns) ← shapeOf rn (way ++ [.ctor global i]) p
      pats := pats.push p
      names := names ++ ns
    pure (.ctor name qual pats.toList, names)

/-- What a shape asks of a value: at each path of field numbers where it names
a constructor, that constructor. None if it asks for a number, which has to be
read to be compared. -/
partial def shapeTests (rn : RefNames m) (path : List Nat) :
    Pattern → m (Option (List (List Nat × (Option String × Ident))))
  | .wild _ | .marked .rest [.int _] => pure (some [])
  | .int _ | .scalar .. | .marked _ _ | .array .. => pure none
  | .var x => do
    match ← rn.kind x, x with
    | 0, _ => pure (some [])
    | 1, c => pure ((← rn.ctorTest c none).map fun e => [(path, e)])
    | _, _ => pure none
  | .tuple args => parts [] args
  | .ctor name qual args => do
    let some named ← rn.ctorTest name qual | return none
    parts [(path, named)] args
where
  /-- Each part's tests after `out`, none where one has none. -/
  parts (out : List (List Nat × (Option String × Ident))) (args : List Pattern) :
      m (Option (List (List Nat × (Option String × Ident)))) := do
    let mut out := out
    for (p, i) in args.zipIdx do
      match ← shapeTests rn (path ++ [i]) p with
      | some more => out := out ++ more
      | none => return none
    pure (some out)

/-- The clauses of a callable in which a parameter binds by reference,
`&mut Circle(r) => ..`: the callable takes the reference, looks at what it
points to to choose a clause, and in the clause each name of the pattern is a
borrow of the part it names, through the reference. So a part of one of a
type's several constructors can be borrowed, once the value is known to be
made by that one. Clauses without such a parameter are as they are; the
clause that takes the references and asks the cells is made in the body. -/
def Flat.byReference [MonadStateOf Flat.Body m] (rn : RefNames m) (clauses : Array Flat.ClauseId) :
    m (Array Flat.ClauseId) := do
  let b ← getThe Flat.Body
  let cls := clauses.toList.map b.clause
  let arity := match cls.head? with
    | some c => c.pats.length
    | none => 0
  let places := (List.range arity).filter fun i => cls.any fun c => ((c.pats[i]?).bind byRef?).isSome
  if places.isEmpty then return clauses
  let push := fun (n : Flat.FExpr) => (modifyGet fun (b : Flat.Body) => b.add n : m Flat.ExprId)
  let pushS := fun (n : Flat.FStmt) => (modifyGet fun (b : Flat.Body) => (b.stmts.size, { b with stmts := b.stmts.push n }) : m Flat.StmtId)
  let pushC := fun (n : Flat.FClause) => (modifyGet fun (b : Flat.Body) => (b.clauses.size, { b with clauses := b.clauses.push n }) : m Flat.ClauseId)
  let k ← rn.fresh
  let outer ← (List.range arity).mapM fun i =>
    (modifyGet fun (b : Flat.Body) => b.newLocal s!"%given{k}_{i}" : m Ident)
  for x in outer do modify fun (b : Flat.Body) => b.noteMade x .given
  -- What the clauses ask of what each reference points to: each constructor
  -- at each place.
  let mut asked : List (Nat × List (List Nat × (Option String × Ident))) := []
  let mut byTest := true
  let same := fun (a b : List Nat × (Option String × Ident)) => a.1 == b.1 && a.2 == b.2
  for c in cls do
    for (p, i) in c.pats.zip (List.range arity) do
      if places.contains i then
        if let some (_, p) := byRef? p then
          let (shape, _) ← shapeOf rn [] p
          match ← shapeTests rn [] shape with
          | some found =>
            let so := (asked.lookup i).getD []
            let more := found.filter fun f => !so.any (same f)
            asked := (i, so ++ more) :: asked.filter (·.1 != i)
          | none => byTest := false
  let mut inner : Array Flat.ClauseId := #[]
  for c in cls do
    let ⟨pats, body⟩ := c
    unless pats.length == arity do
      throw "the clauses of a callable take different numbers of arguments"
    let mut tests : Array Pattern := #[]
    let mut binds : Array Flat.StmtId := #[]
    for (p, i) in pats.zip (List.range arity) do
      if places.contains i then
        match byRef? p with
        | some (uniq, p) =>
          let (test, names) ← shapeOf rn [] p
          if byTest then
            let mine := ((← shapeTests rn [] test).getD [])
            tests := tests.push (.tuple (((asked.lookup i).getD []).map fun a =>
              if mine.any (same a) then Pattern.int 1 else Pattern.wild false))
          else tests := tests.push test
          for (x, way) in names do
            let id := 900000000 + (← rn.fresh)
            if way.isEmpty then
              -- The whole of what is pointed to: the reference itself, lent.
              let given ← push (.name none outer[i]!)
              binds := binds.push (← pushS (.let_ (.var x) (← push (.reborrow uniq given))))
            else
              binds := binds.push (← pushS (.let_ (.var x) (← push (.refField id uniq outer[i]! way true))))
        | none =>
          -- A clause that takes the reference as it is, or lets it go.
          match p with
          | .wild w => tests := tests.push (.wild w)
          | .var x =>
            if (← rn.kind x) != 0 then
              throw "where one clause binds a parameter by reference, `&mut Pattern`, every clause does, or takes the reference whole"
            tests := tests.push (.wild false)
            binds := binds.push (← pushS (.let_ (.var x) (← push (.name none outer[i]!))))
          | _ =>
            throw "where one clause binds a parameter by reference, `&mut Pattern`, every clause does, or takes the reference whole"
      else tests := tests.push p
    -- (Chosen by looking at a copy of what is pointed to: the copy is not
    -- the clause's, and what its patterns let go is not destroyed.)
    let observed ← if byTest then pure #[] else pure #[← pushS (.expr (← push (.mark .observed)))]
    inner := inner.push (← pushC ⟨tests.toList, observed ++ binds ++ body⟩)
  -- Asked of the cells, the clauses' tests are of numbers, which say nothing
  -- of whether every case is covered: the patterns as written say that, to
  -- the checker; and a last clause, never reached, stands for the rest.
  let shapes ← if byTest then do
      let mut rows : Array Flat.ClauseId := #[]
      for c in cls do
        let mut row : Array Pattern := #[]
        for (p, i) in c.pats.zip (List.range arity) do
          match (if places.contains i then byRef? p else none) with
          | some (_, p) => row := row.push (← shapeOf rn [] p).1
          | none => row := row.push (if places.contains i then Pattern.wild false else p)
        rows := rows.push (← pushC ⟨row.toList, #[]⟩)
      let mut args : Array Flat.ExprId := #[]
      for (x, i) in outer.zip (List.range arity) do
        let n ← push (.name none x)
        args := args.push (← if places.contains i then push (.deref n) else pure n)
      let callable ← push (.closure 0 rows)
      let call ← push (.call 0 (← push (.mark .shapes)) (args.push callable))
      pure #[← pushS (.expr call)]
    else pure #[]
  if byTest then
    let never ← push (.tailCall 0 (← push (.name none Known.never)) #[])
    inner := inner.push (← pushC ⟨List.replicate arity (Pattern.wild false), #[← pushS (.expr never)]⟩)
  let mut args : Array Flat.ExprId := #[]
  for (x, i) in outer.zip (List.range arity) do
    if !places.contains i then args := args.push (← push (.name none x))
    else if byTest then
      let tests ← ((asked.lookup i).getD []).mapM fun (path, (q, c)) => do
        let mark ← push (.mark .ctorIs)
        let parts := #[← push (.name none x)] ++ (← path.toArray.mapM fun (n : Nat) => push (.int (n : Int)))
        push (.call 0 mark (parts.push (← push (.name q c))))
      args := args.push (← push (.tuple tests.toArray))
    else args := args.push (← push (.deref (← push (.name none x))))
  let callable ← push (.closure 0 inner)
  let run ← pushS (.expr (← push (.call 0 callable args)))
  pure #[← pushC ⟨outer.map Pattern.var, shapes ++ #[run]⟩]

section
variable [MonadStateOf Flat.Body m]

mutual

/-- A pattern with each `&P` that is inside it, and not the whole of it,
replaced by a new local of the body: the pattern, and each local with the
pattern it stands for. -/
partial def liftRefs (top : Bool) : Pattern → m (Pattern × List (Ident × Pattern))
  | .tuple ps => do
    let (ps, refs) ← liftRefsAll ps
    pure (.tuple ps, refs)
  | .marked (.byRef uniq) args => do
    if top then return (.marked (.byRef uniq) args, [])
    let x ← modifyGetThe Flat.Body (·.newLocal "%ref")
    return (.var x, [(x, .marked (.byRef uniq) args)])
  | .ctor name qual args => do
    let (args, refs) ← liftRefsAll args
    pure (.ctor name qual args, refs)
  | .array args rest => do
    let (args, refs) ← liftRefsAll args
    pure (.array args rest, refs)
  | p => pure (p, [])

partial def liftRefsAll (ps : List Pattern) : m (List Pattern × List (Ident × Pattern)) := do
  let mut out : Array Pattern := #[]
  let mut refs : List (Ident × Pattern) := []
  for p in ps do
    let (p, more) ← liftRefs false p
    out := out.push p
    refs := refs ++ more
  pure (out.toList, refs)

end

/-- A pattern with each `&P` in it written `P`: what the clauses ask, for
seeing that they take every case. -/
partial def throughRefs : Pattern → Pattern
  | .tuple ps => .tuple (ps.map throughRefs)
  | .marked (.byRef _) [p] => throughRefs p
  | .ctor name qual args => .ctor name qual (args.map throughRefs)
  | .array args rest => .array (args.map throughRefs) rest
  | p => p

/-- A pattern as it is apart from the names it binds, each of `refs` (what
`liftRefs` put for a `&P`) written `&`: two clauses whose patterns are the
same so differ only in what they ask of the references inside. -/
partial def patternShape (refs : List Ident) : Pattern → String
  | .wild _ => "_"
  | .int n => toString n
  | .scalar t n => s!"{n}{t}"
  | .var x =>
    if refs.contains x then "&" else
    match x with
    | .text x => s!"({x})"
    | .loc i => s!"({i})"
    | .glob i => s!"(#{i})"
  | .tuple ps => "(" ++ ",".intercalate (ps.map (patternShape refs)) ++ ")"
  | .ctor name qual args =>
    s!"{qual.getD ""}::{repr name}(" ++ ",".intercalate (args.map (patternShape refs)) ++ ")"
  | .marked m args => s!"{m.shown}(" ++ ",".intercalate (args.map (patternShape refs)) ++ ")"
  | .array args rest => s!"[{(rest.map (·.1)).getD args.length}](" ++ ",".intercalate (args.map (patternShape refs)) ++ ")"

/-- Clauses in which a pattern for a value has `&P` inside it, `Some(&Leaf(n))
=> ..`, where the value holds a reference: the reference is bound first, and
what it points to is then asked of it by clauses of its own (those bind by
reference, `byReference`). Where none of those is for what it points to, the
clauses that follow are tried, with the value the callable was given: so
that value is one that can be looked at again. Clauses without such a
pattern are as they are. For the resolver, what a program writes; for the
checker, a pattern of a value that it finds meets a reference inside what is
matched, Rust's default binding mode (`Check.checkArgsIn`). -/
partial def Flat.nestedRefs (rn : RefNames m) (clauses : Array Flat.ClauseId) (within : Bool := false) :
    m (Array Flat.ClauseId) := do
  let push := fun (n : Flat.FExpr) => (modifyGet fun (b : Flat.Body) => b.add n : m Flat.ExprId)
  let pushS := fun (n : Flat.FStmt) => (modifyGet fun (b : Flat.Body) => (b.stmts.size, { b with stmts := b.stmts.push n }) : m Flat.StmtId)
  let pushC := fun (n : Flat.FClause) => (modifyGet fun (b : Flat.Body) => (b.clauses.size, { b with clauses := b.clauses.push n }) : m Flat.ClauseId)
  let b ← getThe Flat.Body
  let arity := (clauses[0]?.map fun c => (b.clause c).pats.length).getD 0
  -- The clauses up to the first with a reference inside a pattern.
  let mut before : Array Flat.ClauseId := #[]
  let mut rest := clauses.toList
  let mut first : Option (List Pattern × List (Ident × Pattern) × Array Flat.StmtId) := none
  while first.isNone && !rest.isEmpty do
    match rest with
    | c :: more =>
      let ⟨pats, body⟩ := b.clause c
      let mut skeleton : Array Pattern := #[]
      let mut refs : List (Ident × Pattern) := []
      for p in pats do
        let (p, found) ← liftRefs true p
        skeleton := skeleton.push p
        refs := refs ++ found
      rest := more
      if refs.isEmpty then before := before.push c
      else first := some (skeleton.toList, refs, body)
    | [] => pure ()
  let some (skeleton, refs, body) := first | return clauses
  -- The clauses after it that ask the same of the value, and differ only
  -- in what they ask of the references.
  let shape := skeleton.map (patternShape (refs.map (·.1)))
  let mut group : Array (List (Ident × Pattern) × Array Flat.StmtId) := #[(refs, body)]
  let mut going := true
  while going do
    match rest with
    | c :: more =>
      let ⟨pats, body⟩ := b.clause c
      let mut theirs : Array Pattern := #[]
      let mut found : List (Ident × Pattern) := []
      for p in pats do
        let (p, f) ← liftRefs true p
        theirs := theirs.push p
        found := found ++ f
      if !found.isEmpty && theirs.toList.map (patternShape (found.map (·.1))) == shape && found.length == refs.length then
        group := group.push (found, body)
        rest := more
      else going := false
    | [] => going := false
  -- What is tried where none of them is for what the references point to:
  -- the clauses that follow, given the value again.
  let given ← (List.range arity).mapM fun _ => (modifyGetThe Flat.Body (·.newLocal "%again") : m Ident)
  for x in given do modifyThe Flat.Body (·.noteMade x .again)
  let later ← modifyGetThe Flat.Body (·.newLocal "%later")
  let after ← Flat.nestedRefs rn rest.toArray true
  let never := fun (_ : Unit) => (do push (.tailCall 0 (← push (.name none Known.never)) #[]) : m Flat.ExprId)
  -- (The clauses that follow are tried only for what is left: that all of
  -- them together take every case is asked once, of all as written.)
  let after ← if after.isEmpty then pure after
    else pure (after.push (← pushC ⟨given.map fun _ => Pattern.wild false, #[← pushS (.expr (← never ()))]⟩))
  let names := refs.map (·.1)
  -- (Where nothing follows, what is left is nothing: the clauses as written
  -- are asked whether they take every case, not these.)
  let left := fun (_ : Unit) => (do
    if after.isEmpty then never ()
    else push (.call 0 (← push (.name none later)) (← given.toArray.mapM fun x => push (.name none x))) : m Flat.ExprId)
  let mut inner : Array Flat.ClauseId := #[]
  for (found, body) in group do
    inner := inner.push (← pushC ⟨found.map (·.2), body⟩)
  inner := inner.push (← pushC ⟨names.map fun _ => Pattern.wild false, #[← pushS (.expr (← left ()))]⟩)
  let written ← Flat.byReference rn inner
  let innerCall ← push (.call 0 (← push (.closure 0 written)) (← names.toArray.mapM fun x => push (.name none x)))
  let chosen ← pushC ⟨skeleton, #[← pushS (.expr innerCall)]⟩
  let outer := before ++ #[chosen, ← pushC ⟨given.map fun _ => Pattern.wild false, #[← pushS (.expr (← left ()))]⟩]
  -- Whether the clauses as written take every case: asked of what the
  -- callable is given, each pattern reaching through the references in it.
  let asked ← if within then pure [] else do
    let rows ← clauses.mapM fun c => pushC ⟨(b.clause c).pats.map fun p =>
        match byRef? p with
        | some _ => Pattern.wild false
        | none => throughRefs p, #[]⟩
    let args ← given.toArray.mapM fun x => push (.name none x)
    let call ← push (.call 0 (← push (.mark .shapes)) (args.push (← push (.closure 0 rows))))
    pure [← pushS (.expr call)]
  -- (Asked after the clauses are gone through: what the value is, and so
  -- where it holds references, is known from them by then.)
  let run ← push (.call 0 (← push (.closure 0 outer)) (← given.toArray.mapM fun x => push (.name none x)))
  let result ← modifyGetThe Flat.Body (·.newLocal "%result")
  let lets ← if after.isEmpty then pure [] else pure [← pushS (.let_ (.var later) (← push (.closure 0 after)))]
  let tail ← if asked.isEmpty then pure [← pushS (.expr run)]
    else pure ([← pushS (.let_ (.var result) run)] ++ asked ++ [← pushS (.expr (← push (.name none result)))])
  pure #[← pushC ⟨given.map Pattern.var, (lets ++ tail).toArray⟩]

end

end Glorious.Syntax
