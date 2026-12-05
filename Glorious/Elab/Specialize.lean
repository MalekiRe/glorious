module

public import Glorious.Elab.Base
public import Glorious.Syntax.Resolve
public import Glorious.Addr

/-!
# What is written into a program once it is checked

The constants worked out once the copies for implementations are made
(`Elab.untraitFn`), the fields of a struct split into variables of their
own, and what the checker decided written into the bodies.
-/

public section

namespace Glorious.Elab

open Glorious.Syntax

/-! ## Constants worked out once

After the copies are made, a trait's constant at a known type is a call of a
function that takes nothing: `<B1<B0<Z>> as Known>::VALUE` is a function
that adds one to twice another. Such a function whose body is integer
arithmetic of numbers and of such calls has its number worked out here, and
every call of it is that number. A result that does not fit in 64 bits is
left to go wrong when the program runs, as it would have. -/

/-- A function's one clause, if its body is one expression: its patterns and
the expression. -/
def oneExpr (b : Flat.Body) : Option (List Pattern × Flat.ExprId) :=
  match b.roots with
  | #[c] =>
    let ⟨pats, body⟩ := b.clause c
    match body with
    | #[s] =>
      match b.stmt s with
      | .expr e => some (pats, e)
      | .located _ _ inner =>
        match b.stmt inner with
        | .expr e => some (pats, e)
        | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- The number an expression stands for, given the numbers of the names in
`env` and the functions `fns`, if it is one: numbers, `int_add`, `int_sub`
and `int_mul` of numbers, and calls of functions whose one clause takes plain
names and is one expression. `fuel` bounds the calls followed. -/
partial def foldInt (names : Syntax.Names) (fns : Std.HashMap String Flat.Body) (env : List (Ident × Int)) (fuel : Nat)
    (b : Flat.Body) (e : Flat.ExprId) : Option Int :=
  match b.expr e with
  | .int n => some n
  | .name none x => env.lookup x
  | .call _ fe args => do
    if fuel == 0 then none
    -- (A type written for a value, or for a function's parameters, says
    -- nothing of its number.)
    if b.mark? fe == some .ascribe || b.mark? fe == some .inst then
      match args[0]? with
      | some a => foldInt names fns env (fuel - 1) b a
      | none => none
    else
      let f ← b.bare? fe
      let vals ← args.toList.mapM (foldInt names fns env (fuel - 1) b)
      let fits := fun (n : Int) =>
        if -9223372036854775808 ≤ n && n ≤ 9223372036854775807 then some n else none
      match vals with
      | [x, y] =>
        if f.is Known.intAdd then fits (x + y)
        else if f.is Known.intSub then fits (x - y)
        else if f.is Known.intMul then fits (x * y)
        else called f vals
      | _ => called f vals
  | _ => none
where
  /-- A call of a function whose one clause takes plain names and is one
  expression, worked out. -/
  called (f : Ident) (vals : List Int) : Option Int := do
    let f ← names.global? f
    let fb ← fns[f]?
    let (pats, body) ← oneExpr fb
    let params ← pats.mapM fun
      | .var x => some x
      | _ => none
    if params.length != vals.length then none
    else foldInt names fns (params.zip vals) (fuel - 1) fb body

/-- Each call of a function that takes nothing and works out to a number
(`known`) written as that number. -/
def foldRewrite (names : Syntax.Names) (known : Std.HashMap String Int) : Flat.FRewrite where
  onExpr _ b e :=
    match b.expr e with
    | .call id fe args =>
      match (b.bare? fe).bind names.global?, args.toList with
      | some f, [] => known[f]?.map fun n => Flat.pushExpr (.int n)
      | f, inner :: rest =>
        if f.isNone && (b.mark? fe).isNone then none else
        match b.expr inner with
        | .call _ g #[] =>
          match (b.bare? g).bind names.global? >>= (known[·]?) with
          | some n =>
            if b.mark? fe == some .inst then some (Flat.pushExpr (.int n))
            else some (do
              let v ← Flat.pushExpr (.int n)
              Flat.pushExprAs (.call id fe (#[v] ++ rest.toArray)) (b.idOf e))
          | none => none
        | _ => none
      | _, _ => none
    | _ => none

/-- A program with every call of a function that takes nothing and works out
to a number written as that number. (Not a constant's function, worked out
at its type once the program is lowered, `Comptime`: what is folded here is
an `i64`'s arithmetic.) -/
def foldConstants (names : Syntax.Names) (items : List Syntax.Item) : List Syntax.Item :=
  let fns : Std.HashMap String Flat.Body := items.foldl (init := {}) fun m item => match item with
    | .fn name _ _ _ b => m.insertIfNew name b
    | _ => m
  let known : Std.HashMap String Int := items.foldl (init := {}) fun m item => match item with
    | .fn name _ _ _ b =>
      if b.comptime.isSome then m else
      match oneExpr b with
      | some ([], body) => match foldInt names fns [] 64 b body with
        | some n => m.insertIfNew name n
        | none => m
      | _ => m
    | _ => m
  if known.isEmpty then items else
  items.map fun
    | .fn name ps annots ret b =>
      -- (Only the functions that call one are written again.)
      let calls := fun (n : Flat.FExpr) => match n with
        | .call _ fe #[] => ((b.bare? fe).bind names.global?).any known.contains
        | _ => false
      if b.roots.any (b.anyClause calls) then .fn name ps annots ret ((foldRewrite names known).body b)
      else .fn name ps annots ret b
    | item => item

/-! ## `..` in a tuple pattern

How many parts the `..` of `(first, ..)` stands for is known once the
tuple's type is. The checker says so, and the program is then read with that
many `_` written in its place. -/


/-! ## A variable whose fields are borrowed apart

`let mut x = (a, b)`, or `let mut c = C { n: a, m: b }` of a struct without
`Drop`, whose fields are borrowed one by one (`&mut x.0`, `&mut c.n`) and that
is otherwise only read, written or read and written by field, is kept as one
variable per field (`x.0`, `c.n`). Then two of its fields can be lent at once,
each a cell of its own, which is what Core's rules for borrows can show (a lend
of a cell takes the whole cell). Reading the variable reads every field;
assigning it assigns each. One that is a dot call's receiver, `c.run()`, is
not split: the call may borrow it whole, which is not known until its
function's type is. -/

/-- What a variable that is split holds: its fields' names in order, and how a
whole value is made from them and taken apart into them. -/
structure Split where
  fields : List String
  make : Array Flat.ExprId → Flat.Build Flat.ExprId
  apart : List Pattern → Pattern
  /-- The variable of each field (`Split.vars`). -/
  vars : Array Ident := #[]

/-- Which field a step names: by its name, or by its number. -/
def Split.index (sp : Split) : Ident → Option Nat
  | .text s =>
    match sp.fields.idxOf? s with
    | some i => some i
    | none => s.toNat?.bind fun i => if i < sp.fields.length then some i else none
  | _ => none

/-- The variable of field `i`. -/
def Split.var (sp : Split) (i : Nat) : Ident := sp.vars[i]!

/-- The split with a variable of its own for each field of `x`, shown as
`x.f`. -/
def Split.withVars (sp : Split) (x : Ident) (b : Flat.Body) : Split × Flat.Body :=
  sp.fields.foldl (fun (sp, b) f =>
    let (v, b) := b.newLocal s!"{b.shown x}.{f}"
    ({ sp with vars := sp.vars.push v }, b)) ({ sp with vars := #[] }, b)

/-- What follows the making of `x`, with its fields as variables of their
own, up to where a name `x` is made again. -/
def splitRewrite (x : Ident) (sp : Split) : Flat.FRewrite where
  onExpr _ b e :=
    match b.expr e with
    | .proj e' i =>
      if b.bare? e' == some x && i < sp.fields.length then some (Flat.pushExpr (.name none (sp.var i))) else none
    | .fieldOf _ e' s =>
      match sp.index s, b.bare? e' == some x with
      | some i, true => some (Flat.pushExpr (.name none (sp.var i)))
      -- (No field of it: a dot call of a type's own function, `x.f()`, the
      -- checker's to find, which may borrow it whole; kept.)
      | none, true => some (pure e)
      | _, _ => none
    | .refField id uniq y (s :: path) star =>
      match (Syntax.PathStep.field? s).bind sp.index, y == x && !star with
      | some i, true =>
        some (Flat.pushExpr (if path.isEmpty then .ref uniq (sp.var i) else .refField id uniq (sp.var i) path false))
      | _, _ => none
    | .name none y =>
      if y == x then some (do
        let parts ← (List.range sp.fields.length).toArray.mapM fun i => Flat.pushExpr (.name none (sp.var i))
        sp.make parts)
      else none
    -- (A dot call's receiver, `x.f()`: borrowed whole where the function
    -- takes a reference, which is not known yet; kept, so the variable is
    -- not split.)
    | .call _ m #[r] =>
      if b.mark? m == some .receiver && b.bare? r == some x then some (pure e) else none
    | _ => none
  onClause _ b c :=
    if ((b.clause c).pats.flatMap Elab.patVars).contains x then some (pure c) else none
  onStmts go b ss :=
    match ss with
    | s :: rest =>
      match b.stmt s with
      | .located l c inner => some (do
        match ← go.stmts (inner :: rest) with
        | first :: more => pure ((← Flat.pushStmt (.located l c first)) :: more)
        | [] => pure [])
      | .let_ pat value =>
        if (Elab.patVars pat).contains x then some (do pure ((← Flat.pushStmt (.let_ pat (← go.ex value))) :: rest)) else none
      | .letMut y value =>
        if y == x then some (do pure ((← Flat.pushStmt (.letMut y (← go.ex value))) :: rest)) else none
      | .assign target value =>
        if b.bare? target != some x then none else some (do
          -- (Assigning the whole: its parts, each to its variable.)
          let parts ← (List.range sp.fields.length).mapM fun i =>
            modifyGet fun (b : Flat.Body) => b.newLocal s!"%{b.shown (sp.var i)}"
          let first ← Flat.pushStmt (.let_ (sp.apart (parts.map Pattern.var)) (← go.ex value))
          let mut assigns : List Flat.StmtId := []
          for (p, i) in parts.zipIdx do
            let t ← Flat.pushExpr (.name none (sp.var i))
            let v ← Flat.pushExpr (.name none p)
            assigns := assigns ++ [← Flat.pushStmt (.assign t v)]
          pure (first :: assigns ++ (← go.stmts rest)))
      | _ => none
    | [] => none

open Flat in
/-- Does `x` have a field borrowed in these statements, before it is made again? -/
partial def fieldBorrowed (b : Body) (x : Ident) (stmts : List StmtId) : Bool :=
  let rec inExpr (e : ExprId) : Bool :=
    match b.expr e with
    | .refField _ _ y (_ :: _) false => y == x
    | .call _ f args | .tailCall _ f args => inExpr f || args.any inExpr
    | .tuple args => args.any inExpr
    | .proj e _ | .deref e | .reborrow _ e | .fieldOf _ e _ => inExpr e
    | .closure _ clauses | .handle _ clauses =>
      (match b.expr e with | .handle s _ => inExpr s | _ => false) ||
      clauses.any fun c =>
        let ⟨pats, body⟩ := b.clause c
        !(pats.flatMap Elab.patVars).contains x && fieldBorrowed b x body.toList
    | .labelScope _ body => fieldBorrowed b x body.toList
    | _ => false
  match stmts with
  | [] => false
  | s :: rest =>
    match b.stmt s with
    | .located _ _ inner => fieldBorrowed b x (inner :: rest)
    | .let_ pat value => inExpr value || (!(Elab.patVars pat).contains x && fieldBorrowed b x rest)
    | .letMut y value => inExpr value || (y != x && fieldBorrowed b x rest)
    | .assign target value => inExpr target || inExpr value || fieldBorrowed b x rest
    | .expr e | .defer e => inExpr e || fieldBorrowed b x rest

/-- The structs whose variables can be split: each constructor with its
fields' names, for those without `Drop` (whose value is taken apart only by
its own `drop`). -/
abbrev Structs := List (String × List String)

/-- How a variable made by this value would be split, if it can be. -/
def splitOf (structs : Structs) (b : Flat.Body) (e : Flat.ExprId) : Option (Split × Array Flat.ExprId) :=
  match b.expr e with
  | .tuple es =>
    if es.size ≥ 2 then
      some (⟨(List.range es.size).map toString, fun vs => Flat.pushExpr (.tuple vs), .tuple, #[]⟩, es)
    else none
  | .call _ f args =>
    match b.expr f with
    | .name q (.text s) =>
      match structs.lookup s with
      | some names =>
        if names.length ≥ 2 && names.length == args.size then
          some (⟨names, fun vs => do Flat.pushExpr (.call 0 (← Flat.pushExpr (.name q (.text s))) vs), fun ps => .ctor (.text s) q ps, #[]⟩, args)
        else none
      | none => none
    | _ => none
  | _ => none

/-- Every variable whose fields are borrowed, and that is used no other way
than its fields and its whole value are, made one variable per field. -/
def splitFieldsRewrite (structs : Structs) : Flat.FRewrite where
  onStmts go b ss :=
    match ss with
    | s :: rest =>
      match b.stmt s with
      | .located l c inner =>
        match b.stmt inner with
        | .letMut x value =>
          (splitOf structs b value).bind fun (sp, es) =>
            if !fieldBorrowed b x rest then none else
            let (sp, b) := sp.withVars x b
            let (b', split) := (splitRewrite x sp).stmts b rest
            -- (Kept as it is where it is used some other way: borrowed whole, say.)
            if (b'.fvStmts [] split).contains x then none else
            some (do
              set b'
              let mut lets : List Flat.StmtId := []
              for (e, i) in es.toList.zipIdx do
                let v ← Flat.pushStmt (.letMut (sp.var i) (← go.ex e))
                lets := lets ++ [← Flat.pushStmt (.located l c v)]
              pure (lets ++ (← go.stmts split)))
        | _ => none
      | _ => none
    | [] => none

/-- A program's items with its variables whose fields are borrowed apart made
one variable per field (`splitFieldVars`); `all` are every item of the
program, for the structs and what has `Drop`. -/
def splitFieldItems (all items : List Syntax.Item) : List Syntax.Item :=
  let unwrap := fun (item : Syntax.Item) => match item with
    | .pub _ inner => inner
    | other => other
  let dropped := all.filterMap fun item => match unwrap item with
    | .impl { trait := tr, head := head, .. } => if tr == Syntax.dropKey then some head.spell else none
    | _ => none
  let structs : Structs := all.filterMap fun item => match unwrap item with
    | (.fieldNames ctor names _) => if dropped.contains ctor then none else some (ctor, names)
    | _ => none
  -- (Only a body with a field borrowed, `fieldBorrowed`, has one to split.)
  let borrowed := fun (n : Flat.FExpr) => match n with
    | .refField _ _ _ (_ :: _) false => true
    | _ => false
  let split := fun (b : Flat.Body) =>
    if b.exprs.any borrowed then (splitFieldsRewrite structs).body b else b
  items.map fun
    | .fn name ps annots ret b => .fn name ps annots ret (split b)
    | .impl whole@{ methods := methods, .. } => .impl { whole with methods := (methods.map fun
        | .fn m mps annots ret b => .fn m mps annots ret (split b)
        | item => item) }
    | item => item

/-! ## What the checker decided, written into a flat body -/


/-- A clause whose patterns bind `x` that starts by keeping it in a variable,
written at the place of its first statement (`letMutRewriteF`); a `let x`
the compiler wrote at no place, as of a pattern by reference
(`Flat.byReference`), `let mut x`, and so one at `at_` (a value the front
end named for the statement there, in a block of the statement's own). -/
def heldFirst (names : Syntax.Names) (x : Ident) (at_ : Option (Nat × Nat) := none) : Flat.FRewrite where
  -- (`if(e is Some(n)) { .. &n .. }`: the names an `is` among a call's
  -- arguments binds are the blocks' given to the call, `Blocks.packs`: kept
  -- in a variable where each starts, as a clause's are.)
  onExpr go b e :=
    if at_.isSome then none else
    match b.expr e with
    | .call id f args =>
      -- (Where the `is` is read, the values it finds built under their
      -- names, `Syntax.packName`.)
      let rec packs (fuel : Nat) (a : Flat.ExprId) : Bool := match fuel with
        | 0 => false
        | fuel + 1 =>
          (match b.expr a with
            | .call _ g _ => (((b.bare? g).bind names.global?).bind names.packOf?).any (·.contains (b.shown x))
            | _ => false) || (b.children a).any (packs fuel)
      -- (The test, `(clauses)(e)`, the clauses building what the `is`
      -- finds; or the block that is a `while`'s test, `{ e is Some(x) }`.)
      let tests := fun (a : Flat.ExprId) => match b.expr a with
        | .call _ g _ => match b.expr g with
          | .closure .. => packs 64 g
          | _ => false
        | _ => false
      let binds := fun (a : Flat.ExprId) => match b.expr a with
        | .closure _ #[c] =>
          let ⟨ps, body⟩ := b.clause c
          if !ps.isEmpty then false else
          let rec exprOf (s : Flat.StmtId) (fuel : Nat) : Option Flat.ExprId := match fuel, b.stmt s with
            | _, .expr e => some e
            | fuel + 1, .located _ _ inner => exprOf inner fuel
            | _, _ => none
          match body.toList with
          | [s] => (exprOf s 8).any tests
          | _ => false
        | _ => tests a
      if !args.any binds then none else some (do
        let tested := args.map binds
        let args ← args.mapM go.ex
        let args ← args.zipIdx.mapM fun (a, i) => do
          let b ← get
          match b.expr a with
          | .closure cid #[c] =>
            let ⟨ps, body⟩ := b.clause c
            if !ps.isEmpty || tested[i]?.getD false then pure a else
            let made := ((← Flat.heldStmts [x] body.toList) ++ body.toList).toArray
            Flat.pushExprAs (.closure cid #[← Flat.pushClause ⟨[], made⟩]) (b.idOf a)
          | _ => pure a
        Flat.pushExprAs (.call id (← go.ex f) args) (b.idOf e))
    | _ => none
  onStmts go b ss :=
    match ss with
    | s :: rest =>
      -- (Through the places a statement is located at, `located l c
      -- (located l c (let ..))` of a name made where a statement is.)
      let rec letOf (s : Flat.StmtId) (fuel : Nat) : Option Flat.ExprId := match fuel, b.stmt s with
        | _, .let_ (.var y) value => if y == x then some value else none
        | fuel + 1, .located _ _ inner => letOf inner fuel
        | _, _ => none
      match b.stmt s with
      | .let_ (.var _) _ =>
        (letOf s 8).map fun value => do pure ((← Flat.pushStmt (.letMut x (← go.ex value))) :: (← go.stmts rest))
      | .located l c inner =>
        if at_ != some (l, c) then none else
        (letOf inner 8).map fun value => do
          let held ← Flat.pushStmt (.letMut x (← go.ex value))
          pure ((← Flat.pushStmt (.located l c held)) :: (← go.stmts rest))
      | _ => none
    | [] => none
  onClause go b c :=
    let ⟨pats, body⟩ := b.clause c
    let vars := pats.flatMap patVars
    if !vars.contains x then none else some (do
      let body ← go.stmts body.toList
      match body with
      | first :: _ =>
        match (← get).stmt first with
        | .located l c _ =>
          let held ← Flat.pushStmt (.letMut x (← Flat.pushExpr (.name none x)))
          let held ← Flat.pushStmt (.located l c held)
          -- (After those kept so already of names bound before it, so that
          -- they are destroyed in the order Rust's are, the last first.)
          let b ← get
          let before := fun (s : Flat.StmtId) => match b.stmt s with
            | .located _ _ i => match b.stmt i with
              | .letMut y _ => vars.idxOf y < vars.idxOf x
              | _ => false
            | _ => false
          let (kept, rest) := body.span before
          Flat.pushClause ⟨pats, (kept ++ held :: rest).toArray⟩
        | _ => Flat.pushClause ⟨pats, body.toArray⟩
      | [] => Flat.pushClause ⟨pats, #[]⟩)

/-- A value with a `drop` to run that one path uses and another does not is
kept in a variable, as `let mut` keeps it: where it was not used, the variable
destroys it. The checker says which `let`: the `let x` at `line:col` written
`let mut x`; a name a pattern binds kept in a variable straight after, or
where a clause of the statement there that binds it starts. At place `0:0`,
a clause that takes `x` as a parameter (or a name its patterns bind) starts
by keeping it in a variable, written at the place of its first statement,
and a `let x` the compiler wrote at no place is `let mut x` (`heldFirst`). -/
def letMutRewriteF (names : Syntax.Names) (line col : Nat) (x : Ident) : Flat.FRewrite where
  onStmts go b ss :=
    match ss with
    | s :: rest =>
      match b.stmt s with
      | .located l c inner =>
        if l != line || c != col then none else
        match b.stmt inner with
        | .let_ pat value =>
          -- (One that binds another, with a value that names `x` first
          -- inside it, `{ let x = ..; .. }`: there.)
          if !(patVars pat).contains x then some (do pure ((← (heldFirst names x (some (l, c))).st s) :: (← go.stmts rest))) else
          some (do
            let value ← go.ex value
            let rest ← go.stmts rest
            match pat with
            | .var y =>
              if y == x then pure ((← Flat.pushStmt (.located l c (← Flat.pushStmt (.letMut y value)))) :: rest)
              else pure ((← Flat.pushStmt (.located l c (← Flat.pushStmt (.let_ pat value)))) :: rest)
            | _ =>
              let first ← Flat.pushStmt (.located l c (← Flat.pushStmt (.let_ pat value)))
              if (patVars pat).contains x then
                let held ← Flat.pushStmt (.letMut x (← Flat.pushExpr (.name none x)))
                pure (first :: (← Flat.pushStmt (.located l c held)) :: rest)
              else pure (first :: rest))
        -- (A name a clause in the statement binds, `A(name, n) => ..` of a
        -- `match`: kept in a variable where the clause starts.)
        | _ => some (do pure ((← (heldFirst names x (some (l, c))).st s) :: (← go.stmts rest)))
      | .let_ (.var y) _ =>
        if line != 0 || col != 0 || y != x then none else (heldFirst names x).onStmts go b ss
      | _ => none
    | [] => none
  onClause go b c :=
    if line != 0 || col != 0 then none else (heldFirst names x).onClause go b c
  onExpr go b e :=
    if line != 0 || col != 0 then none else (heldFirst names x).onExpr go b e

/-- Every function of an item with what the checker decided written in, each
under the name it is checked by. -/
partial def Item.decide (f : String → List (Option TypeExpr) → Flat.Body → Flat.Body) : Syntax.Item → Syntax.Item
  | .fn name ps annots ret b => .fn name ps annots ret (f name annots b)
  | .impl whole@{ trait := tr, head := head, methods := methods, .. } => .impl { whole with methods := (methods.map fun
    | .fn m mps annots ret b => .fn m mps annots ret (f (implFnName tr.spelled head m) annots b)
    | item => Item.decide f item) }
  | .traitInfo n supers defaults ps assocs pd => .traitInfo n supers (defaults.map fun
    | .fn m mps annots ret b => .fn m mps annots ret (f "" annots b)
    | item => item) ps assocs pd
  | .module name (some body) => .module name (some (body.map (Item.decide f)))
  | .pub parent item => .pub parent (Item.decide f item)
  | item => item

/-! ## Borrows of a field

A reference can be to a part of what a variable holds: the machine narrows a
reference to a field of what it points to (`focus`). So a borrow of a field,
`&mut x.0`, is a borrow of `x` narrowed to the field, and one of a field of
what a reference points to is that reference narrowed. The field stays where
it is: nothing is copied out to be lent and put back after, so nothing reads
an old copy. The checker says, for each borrow, what is gone through to
reach the field, and writes it out (`unfieldBody`) in the bodies it gives
the elaborator.
-/

/-- What the checker found about fields: for each borrow of one, whether it
goes through a reference, the way to the field by number, and what is gone
through; and for each field read by name, which field it is. -/
structure FieldInfo where
  shapes : Std.HashMap Nat (Bool × List Nat × List (FieldStep × Nat))
  reads : Std.HashMap Nat Nat
  /-- The blocks given what an `is` found, each with the names it then has. -/
  packs : Std.HashMap Nat (List Ident) := {}
  /-- The fields read by name of what a named reference points to. -/
  derefs : Std.HashSet Nat := {}

/-- The borrows of fields written out, and every field read by name: see
above. What the checker found says how. -/
def unfieldRewrite (info : FieldInfo) : Flat.FRewrite where
  onExpr go b e :=
    match b.expr e with
    | .fieldOf id x _ =>
      -- The checker said which field the name is.
      match info.reads[id]? with
      | some i => some (do
        let x' ← go.ex x
        -- (Known as the read was, `Body.idOf`: what is found of a read is
        -- kept by it, `Elab.takenSite`.)
        let same := fun (n : Flat.FExpr) => (modifyGet fun (bb : Flat.Body) => bb.add n (some (b.idOf e)) : Flat.Build Flat.ExprId)
        -- Of what a reference points to, if the checker found it so.
        if info.derefs.contains (id + Syntax.derefTwice) then
          same (.proj (← Flat.pushExpr (.deref (← Flat.pushExpr (.deref x')))) i)
        else if info.derefs.contains id then same (.proj (← Flat.pushExpr (.deref x')) i)
        else same (.proj x' i))
      | none => none
    | .closure id clauses =>
      -- A block given what an `is` found takes it apart under its names.
      match info.packs[id]? with
      | none => none
      | some names => some (do
        let cs := clauses.toList.map b.clause
        match cs with
        | [⟨[], body⟩] =>
          let body' ← body.mapM go.st
          -- A block that is run where it is written.
          if names == [.text Syntax.nowMark] then
            let c ← Flat.pushClause ⟨[], body'⟩
            let cl ← Flat.pushExprAs (.closure id #[c]) (b.idOf e)
            Flat.pushExpr (.call 0 cl #[])
          else
            let c ← Flat.pushClause ⟨[.tuple (names.map Pattern.var)], body'⟩
            Flat.pushExprAs (.closure id #[c]) (b.idOf e)
        | _ =>
          -- Clauses of one tuple given several arguments: the tuple's parts are
          -- the parameters.
          if names == [.text Syntax.spreadMark] then
            let cs' ← clauses.mapM fun c => do
              match b.clause c with
              | ⟨[.tuple parts], body⟩ => Flat.pushClause ⟨parts, ← body.mapM go.st⟩
              | _ => go.clause c
            Flat.pushExprAs (.closure id cs') (b.idOf e)
          -- A block that is run where it is written.
          else if names == [.text Syntax.nowMark] then
            let cl ← Flat.pushExprAs (.closure id (← clauses.mapM go.clause)) (b.idOf e)
            Flat.pushExpr (.call 0 cl #[])
          else Flat.pushExprAs (.closure id (← clauses.mapM go.clause)) (b.idOf e))
    | .refField id uniq x _ _ =>
      match info.shapes[id]? with
      | none => none
      | some (viaRef, path, shape) =>
        -- A step into one of a type's several constructors is followed by
        -- the constructor's name.
        let stepOf := fun (n : Nat) (step : FieldStep) =>
          match step with
          | { several := true, ctor := some c, .. } => [Flat.Gen.Expr.int (Int.ofNat n), .name none (.text c)]
          | _ => [Flat.Gen.Expr.int (Int.ofNat n)]
        -- Of what a reference points to, that reference; of a variable, a
        -- borrow of the variable.
        let base := if viaRef then Flat.Gen.Expr.name none x else .ref uniq x
        -- (A step past a reference the field before holds: what is focused
        -- so far is read for that reference, and focused from.)
        let (base, steps) := (path.zip (shape ++ path.map fun _ => (({} : FieldStep), 0))).foldl
          (fun (acc : Flat.Gen.Expr × List Flat.Gen.Expr) (n, step, _) =>
            if step.derefs > 0 then
              -- (One dereference for each reference gone through.)
              let first := Flat.Gen.Expr.deref (.call 0 (.mark .focus) (acc.1 :: acc.2))
              ((List.range (step.derefs - 1)).foldl (fun e _ => Flat.Gen.Expr.deref e) first, stepOf n step)
            else (acc.1, acc.2 ++ stepOf n step)) (base, [])
        some (Flat.Gen.Expr.call 0 (.mark .focus) (base :: steps)).run
    | _ => none

/-- A function's body with every borrow of a field, and every field read by
name, written out: see above. What the checker found says how. -/
def unfieldBody (info : FieldInfo) (body : Flat.Body) : Flat.Body :=
  -- (Only a function with something in it the checker found of.)
  let found := fun (n : Flat.FExpr) => match n with
    | .fieldOf id _ _ => info.reads.contains id
    | .refField id _ _ _ _ => info.shapes.contains id
    | .closure id _ => info.packs.contains id
    | _ => false
  if body.roots.any (body.anyClause found) then (unfieldRewrite info).body body else body

/-- Each block written without parameters where a callable taking one
argument is expected (`taking`, by the block's number) written so: it takes
the argument without naming it, `{ _ => .. }`, and lets it go. -/
def givenBody (taking : Std.HashSet Nat) (body : Flat.Body) : Flat.Body :=
  let rw : Flat.FRewrite :=
    { onExpr := fun go b e => match b.expr e with
        | .closure id #[c] =>
          if !taking.contains id then none else
          match b.clause c with
          | ⟨[], stmts⟩ => some (do
            let stmts ← stmts.mapM go.st
            let c' ← Flat.pushClause ⟨[.wild false], stmts⟩
            modifyGet fun (bb : Flat.Body) => bb.add (.closure id #[c']) (some (b.idOf e)))
          | _ => none
        | _ => none }
  if taking.isEmpty then body else rw.body body

/-- Each whole number the checker found to be of a scalar type in the body
of `name` made that scalar, `u8_of(200)`, and each text where `&str` is
wanted its bytes (`lits`, by the function and the node's identity): Core's
types say which whole numbers are what. -/
def scalarBody (names : Syntax.Names) (lits : Std.HashMap (Syntax.FnName × Nat) LitAs) (name : Syntax.FnName) (body : Flat.Body) : Flat.Body :=
  let rw : Flat.FRewrite :=
    { onExpr := fun _ body e => (lits[(name, body.idOf e)]?).map fun t => do
        -- (A text where `&str` is wanted: its UTF-8 bytes, from the
        -- program's start, borrowed.)
        match t with
        | .text =>
          let bytes := (String.ofList (((body.textCodes names e).getD []).map Char.ofNat)).toUTF8.toList
          let at_ ← Flat.pushExpr (.call 0 (← Flat.pushExpr (.name none Known.staticBytes))
            (← bytes.toArray.mapM fun b => Flat.pushExpr (.int b.toNat)))
          return ← Flat.pushExprAs (.call 0 (← Flat.pushExpr (.name none Known.strAt))
            #[at_, ← Flat.pushExpr (.int bytes.length)]) (body.idOf e)
        | .scalar t =>
          -- (A float written without a suffix, made an `f32`: its bits at
          -- that width, `%float(f64_of(bits), bits32)`.)
          if let .call _ f #[_, narrow] := body.expr e then
            if body.mark? f == some .float then
              return ← Flat.pushExprAs (.call 0 (← Flat.pushExpr (.name none (names.ident s!"{t}_of"))) #[← Flat.pushExpr (body.expr narrow)]) (body.idOf e)
          -- (128 bits without a sign are held as the same bits with one,
          -- as a literal written `..u128` is, `Parse.typedInt`.)
          let lit ← Flat.pushExpr (match body.expr e with
            | .int v => if t == "u128" && v ≥ 170141183460469231731687303715884105728
                then .int (v - 340282366920938463463374607431768211456) else .int v
            | other => other)
          Flat.pushExprAs (.call 0 (← Flat.pushExpr (.name none (names.ident s!"{t}_of"))) #[lit]) (body.idOf e) }
  rw.body body

/-- Each `x as T` the checker found of a float (`casts`: by the identity of
the `int_as` call, the operation for it, `int_as_float`, `float_as_int` or
`float_as_float`) written as a call of it: Core's types do not tell a float
from a whole number of its width, the checker's do (`Check.floatCasts`). -/
def floatAsBody (names : Syntax.Names) (casts : Std.HashMap Nat String) (body : Flat.Body) : Flat.Body :=
  let rw : Flat.FRewrite :=
    { onExpr := fun go b e => match b.expr e with
        | .call id _ args => (casts[b.idOf e]?).map fun g => do
            let args ← args.mapM go.ex
            Flat.pushExprAs (.call id (← Flat.pushExpr (.name none (names.ident g))) args) (b.idOf e)
        | _ => none }
  if casts.isEmpty then body else rw.body body

/-- A function's body with each local the checker found to be a place
(`Blocks.places`) kept in a cell where it is bound: the `let` at its place
written `let mut` (`letMutRewriteF`), a name a clause binds kept in one
where the clause starts (`heldFirst`). -/
def promote (b : Blocks) (name : String) (body : Flat.Body) : Flat.Body :=
  ((((b.names.fn? name).bind (b.places[·]?))).getD []).foldl (fun body (l, c, x) => (letMutRewriteF b.names l c x).body body) body

/-- A program as the checker read it: each function's body the checker's
(`Blocks.bodies`), with what it found written where it found it, its places
made cells (`promote`). -/
def decidedProgram (b : Blocks) (items : List Syntax.Item) : List Syntax.Item :=
  items.map (Item.decide fun name _ body => promote b name ((((b.names.fn? name).bind (b.bodies[·]?))).getD body))

end Glorious.Elab
