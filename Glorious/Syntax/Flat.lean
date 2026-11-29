module

public import Glorious.Syntax.Ast

/-!
# A declaration's body, flat

A function's clauses as trees: each pass over a program rebuilds every node it
passes through. Flat, a body's expressions, statements and clauses are each
one array, and a node names its parts by their places in those (`ExprId`,
...). Every expression has a place of its own in its body, by which what is
decided of it can be said beside it rather than written into a copy of the
tree. Each declaration has a body of its own, so that its places do not move
when another declaration changes, and a body is the same value wherever the
same text is (per-declaration caching).

Patterns and types stay trees: they are small, and are read whole. There
are no expression trees: what the compiler writes of its own it pushes into
a body as it writes it (`Gen`).
-/

public section

namespace Glorious.Syntax.Flat

/-- A node with each node directly in it made by `fe`, a callable's clauses by
`fc` and a block's statements by `fb`; the rest as it is. -/
@[specialize] def FExpr.mapIds {m : Type → Type} [Monad m] (fe : ExprId → m ExprId)
    (fc : ClauseId → m ClauseId) (fb : Array StmtId → m (Array StmtId)) : FExpr → m FExpr
  | .call id f args => do pure (.call id (← fe f) (← args.mapM fe))
  | .tailCall id f args => do pure (.tailCall id (← fe f) (← args.mapM fe))
  | .tuple args => do pure (.tuple (← args.mapM fe))
  | .proj x i => do pure (.proj (← fe x) i)
  | .closure id cs => do pure (.closure id (← cs.mapM fc))
  | .handle s cs => do pure (.handle (← fe s) (← cs.mapM fc))
  | .labelScope l body => do pure (.labelScope l (← fb body))
  | .deref x => do pure (.deref (← fe x))
  | .reborrow u x => do pure (.reborrow u (← fe x))
  | .fieldOf id x n => do pure (.fieldOf id (← fe x) n)
  | n => pure n

/-- A statement with its expressions made by `fe`, the statement it places by
`fs` and a `let`'s pattern by `fp`. -/
@[specialize] def FStmt.mapIds {m : Type → Type} [Monad m] (fe : ExprId → m ExprId)
    (fs : StmtId → m StmtId) (fp : Pattern → Pattern := id) : FStmt → m FStmt
  | .let_ p v => do pure (.let_ (fp p) (← fe v))
  | .expr v => do pure (.expr (← fe v))
  | .defer v => do pure (.defer (← fe v))
  | .letMut x v => do pure (.letMut x (← fe v))
  | .assign t v => do pure (.assign (← fe t) (← fe v))
  | .located l c inner => do pure (.located l c (← fs inner))

namespace Body

@[inline] def expr (b : Body) (e : ExprId) : FExpr := b.exprs[e]!
@[inline] def stmt (b : Body) (s : StmtId) : FStmt := b.stmts[s]!
@[inline] def clause (b : Body) (c : ClauseId) : FClause := b.clauses[c]!

/-- The statement under its places (`located`), with the place of the
innermost. -/
partial def unlocated (b : Body) (s : StmtId) : StmtId :=
  match b.stmt s with
  | .located _ _ inner => b.unlocated inner
  | _ => s

/-- The expressions a statement has (`Stmt.exprs`). -/
partial def stmtExprs (b : Body) (s : StmtId) : Array ExprId :=
  match b.stmt s with
  | .let_ _ v | .expr v | .defer v | .letMut _ v => #[v]
  | .assign t v => #[t, v]
  | .located _ _ s => b.stmtExprs s

/-- The expressions directly inside an expression, outside any block
(`Expr.direct`). -/
def direct (b : Body) (e : ExprId) : Array ExprId :=
  match b.expr e with
  | .call _ f args | .tailCall _ f args => #[f] ++ args
  | .tuple args => args
  | .proj e _ | .deref e | .reborrow _ e | .fieldOf _ e _ => #[e]
  | .handle subject _ => #[subject]
  | _ => #[]

/-- `direct`'s expressions folded from the left, without making the array. -/
@[inline] def foldDirect {α : Type} (b : Body) (f : α → ExprId → α) (init : α) (e : ExprId) : α :=
  match b.expr e with
  | .call _ g args | .tailCall _ g args => args.foldl f (f init g)
  | .tuple args => args.foldl f init
  | .proj x _ | .deref x | .reborrow _ x | .fieldOf _ x _ | .handle x _ => f init x
  | _ => init

/-- `direct`'s expressions folded from the right, without making the array. -/
@[inline] def foldrDirect {α : Type} (b : Body) (f : ExprId → α → α) (init : α) (e : ExprId) : α :=
  match b.expr e with
  | .call _ g args | .tailCall _ g args => f g (args.foldr f init)
  | .tuple args => args.foldr f init
  | .proj x _ | .deref x | .reborrow _ x | .fieldOf _ x _ | .handle x _ => f x init
  | _ => init

/-- The body with each of its own clauses begun by `%unsafe`: what follows
may name what is unsafe (`unsafe fn`). -/
def unsafeBody (b : Body) : Body :=
  let (e, b) := b.add (.mark .unsafe_)
  let s := b.stmts.size
  { b with stmts := b.stmts.push (.expr e),
           clauses := b.roots.foldl (fun cs c => cs.modify c fun ⟨pats, body⟩ => ⟨pats, #[s] ++ body⟩) b.clauses }

/-- The mark an expression is, if it is one (`Syntax.Mark`). -/
@[inline] def mark? (b : Body) (e : ExprId) : Option Mark :=
  match b.expr e with
  | .mark m => some m
  | _ => none

/-- The type written where `e` is, among expressions (`FExpr.type`); `_`
where it is none. -/
@[inline] def typeAt (b : Body) (e : ExprId) : TypeExpr :=
  match b.expr e with
  | .type t => t
  | _ => .hole

/-- Is the expression a call marked `m`, `%as(value, type)`? Its arguments. -/
@[inline] def marked? (b : Body) (m : Mark) (e : ExprId) : Option (Array ExprId) :=
  match b.expr e with
  | .call _ f args => if b.mark? f == some m then some args else none
  | _ => none

/-- The name an expression is, if it is one. -/
@[inline] def name? (b : Body) (e : ExprId) : Option (Option String × Ident) :=
  match b.expr e with
  | .name q x => some (q, x)
  | _ => none

/-- The name an expression is, if it is one written without a path. -/
@[inline] def bare? (b : Body) (e : ExprId) : Option Ident :=
  match b.expr e with
  | .name none x => some x
  | _ => none

/-- The expressions one level down, blocks' too. -/
def children (b : Body) (e : ExprId) : List ExprId :=
  (b.direct e).toList ++ match b.expr e with
    | .closure _ cs | .handle _ cs => cs.toList.flatMap fun c => (b.clause c).body.toList.flatMap fun s => (b.stmtExprs s).toList
    | .labelScope _ body => body.toList.flatMap fun s => (b.stmtExprs s).toList
    | _ => []

mutual

/-- Is `p` true of an expression or of one inside it, blocks' too? -/
partial def anyExpr (b : Body) (p : FExpr → Bool) (e : ExprId) : Bool :=
  let n := b.expr e
  p n || match n with
    | .closure _ cs => cs.any (b.anyClause p)
    | .handle s cs => b.anyExpr p s || cs.any (b.anyClause p)
    | .labelScope _ body => body.any (b.anyStmt p)
    | _ => b.foldDirect (fun a x => a || b.anyExpr p x) false e

partial def anyClause (b : Body) (p : FExpr → Bool) (c : ClauseId) : Bool :=
  (b.clause c).body.any (b.anyStmt p)

partial def anyStmt (b : Body) (p : FExpr → Bool) (s : StmtId) : Bool :=
  (b.stmtExprs s).any (b.anyExpr p)

end

mutual

/-- The first expression `p` is true of, in an expression or inside it,
blocks' too. -/
partial def findExpr (b : Body) (p : FExpr → Bool) (e : ExprId) : Option ExprId :=
  let n := b.expr e
  if p n then some e else match n with
    | .closure _ cs => cs.toList.findSome? (b.findClause p)
    | .handle s cs => b.findExpr p s <|> cs.toList.findSome? (b.findClause p)
    | .labelScope _ body => body.toList.findSome? (b.findStmt p)
    | _ => b.foldDirect (fun a x => a <|> b.findExpr p x) none e

partial def findClause (b : Body) (p : FExpr → Bool) (c : ClauseId) : Option ExprId :=
  (b.clause c).body.toList.findSome? (b.findStmt p)

partial def findStmt (b : Body) (p : FExpr → Bool) (s : StmtId) : Option ExprId :=
  (b.stmtExprs s).toList.findSome? (b.findExpr p)

end

end Body

/-! ## Writing a body

What the compiler writes of its own is pushed into the body being built as
it is written, as Zig's AstGen adds each node: `Gen.Expr`, `Gen.Stmt` and
`Gen.Clause` are the writing of a node, made where they are run, not a tree
made first and laid flat after. -/

/-- The nodes made so far. -/
abbrev Build := StateM Body

def pushExpr (e : FExpr) : Build ExprId := modifyGet fun b => b.add e
/-- `e` written again: the node it was, known by its identity (`Body.ids`). -/
def pushExprAs (e : FExpr) (id : Nat) : Build ExprId := modifyGet fun b => b.add e (some id)
def pushStmt (s : FStmt) : Build StmtId := modifyGet fun b => (b.stmts.size, { b with stmts := b.stmts.push s })
def pushClause (c : FClause) : Build ClauseId := modifyGet fun b => (b.clauses.size, { b with clauses := b.clauses.push c })

/-- An expression the compiler writes: pushed into the body when run. -/
@[expose] def Gen.Expr := Build ExprId
/-- A statement the compiler writes. -/
@[expose] def Gen.Stmt := Build StmtId
/-- A clause the compiler writes. -/
@[expose] def Gen.Clause := Build ClauseId

instance : Inhabited Gen.Expr := ⟨show Build ExprId from pushExpr (.int 0)⟩

namespace Gen

/-- The node pushed. -/
@[inline] def Expr.run (e : Gen.Expr) : Build ExprId := e
@[inline] def Stmt.run (s : Gen.Stmt) : Build StmtId := s
@[inline] def Clause.run (c : Gen.Clause) : Build ClauseId := c

/-- An expression already in the body. -/
@[inline] def Expr.at_ (e : ExprId) : Gen.Expr := (pure e : Build ExprId)
def Expr.int (n : Int) : Gen.Expr := pushExpr (.int n)
def Expr.name (q : Option String) (x : Ident) : Gen.Expr := pushExpr (.name q x)
def Expr.label (x : Ident) : Gen.Expr := pushExpr (.label x)
def Expr.call (id : Nat) (f : Gen.Expr) (args : List Gen.Expr) : Gen.Expr := show Build ExprId from do
  let f ← f.run
  let args ← args.toArray.mapM (·.run)
  pushExpr (.call id f args)
def Expr.tailCall (id : Nat) (f : Gen.Expr) (args : List Gen.Expr) : Gen.Expr := show Build ExprId from do
  let f ← f.run
  let args ← args.toArray.mapM (·.run)
  pushExpr (.tailCall id f args)
def Expr.tuple (args : List Gen.Expr) : Gen.Expr := show Build ExprId from do
  pushExpr (.tuple (← args.toArray.mapM (·.run)))
def Expr.proj (e : Gen.Expr) (i : Nat) : Gen.Expr := show Build ExprId from do pushExpr (.proj (← e.run) i)
def Expr.closure (id : Nat) (cs : List Gen.Clause) : Gen.Expr := show Build ExprId from do
  pushExpr (.closure id (← cs.toArray.mapM (·.run)))
def Expr.handle (s : Gen.Expr) (arms : List Gen.Clause) : Gen.Expr := show Build ExprId from do
  let s ← s.run
  pushExpr (.handle s (← arms.toArray.mapM (·.run)))
def Expr.labelScope (x : Ident) (body : List Gen.Stmt) : Gen.Expr := show Build ExprId from do
  pushExpr (.labelScope x (← body.toArray.mapM (·.run)))
def Expr.ref (uniq : Bool) (x : Ident) : Gen.Expr := pushExpr (.ref uniq x)
def Expr.deref (e : Gen.Expr) : Gen.Expr := show Build ExprId from do pushExpr (.deref (← e.run))
def Expr.reborrow (uniq : Bool) (e : Gen.Expr) : Gen.Expr := show Build ExprId from do pushExpr (.reborrow uniq (← e.run))
def Expr.refField (id : Nat) (uniq : Bool) (x : Ident) (path : List PathStep) (star : Bool) : Gen.Expr :=
  pushExpr (.refField id uniq x path star)
def Expr.fieldOf (id : Nat) (e : Gen.Expr) (x : Ident) : Gen.Expr := show Build ExprId from do
  pushExpr (.fieldOf id (← e.run) x)
def Expr.mark (m : Mark) : Gen.Expr := pushExpr (.mark m)
def Expr.type (t : TypeExpr) : Gen.Expr := pushExpr (.type t)

def Stmt.let_ (p : Pattern) (v : Gen.Expr) : Gen.Stmt := show Build StmtId from do pushStmt (.let_ p (← v.run))
def Stmt.expr (e : Gen.Expr) : Gen.Stmt := show Build StmtId from do pushStmt (.expr (← e.run))
def Stmt.defer (e : Gen.Expr) : Gen.Stmt := show Build StmtId from do pushStmt (.defer (← e.run))
def Stmt.letMut (x : Ident) (v : Gen.Expr) : Gen.Stmt := show Build StmtId from do pushStmt (.letMut x (← v.run))
def Stmt.assign (t v : Gen.Expr) : Gen.Stmt := show Build StmtId from do
  let t ← t.run
  pushStmt (.assign t (← v.run))
def Stmt.located (l c : Nat) (s : Gen.Stmt) : Gen.Stmt := show Build StmtId from do pushStmt (.located l c (← s.run))

def Clause.mk (pats : List Pattern) (body : List Gen.Stmt) : Gen.Clause := show Build ClauseId from do
  pushClause ⟨pats, ← body.toArray.mapM (·.run)⟩

end Gen

/-- The body with a text for every local it names, those it has not shown
as their numbers: a local made after is none of them. (A body the compiler
writes of its own, `ofClauses`, `ofExpr`, names the locals it was made
with.) -/
def Body.padLocals (b : Body) : Body := Id.run do
  let mut top := b.locals.size
  let see := fun (top : Nat) (x : Ident) => match x with
    | .loc i => max top (i + 1)
    | _ => top
  let rec pat (top : Nat) : Pattern → Nat
    | .var x => see top x
    | .ctor _ _ ps | .tuple ps | .marked _ ps | .array ps _ => ps.foldl pat top
    | _ => top
  for n in b.exprs do
    top := match n with
      | .name _ x | .label x | .labelScope x _ | .ref _ x | .refField _ _ x _ _ => see top x
      | _ => top
  for s in b.stmts do
    top := match s with
      | .letMut x _ => see top x
      | .let_ p _ => pat top p
      | _ => top
  for c in b.clauses do
    top := c.pats.foldl pat top
  if top == b.locals.size then return b
  pure { b with locals := b.locals ++ ((List.range' b.locals.size (top - b.locals.size)).map fun i => s!"%local{i}").toArray }

/-- Clauses written as a body of their own. -/
def ofClauses (clauses : List Gen.Clause) (locals : Array String := #[]) : Body :=
  let (roots, b) := (clauses.toArray.mapM (fun (c : Gen.Clause) => c.run)).run { locals }
  { b with roots }.padLocals

/-- An expression written as a body of its own, and its place there. -/
def ofExpr (e : Gen.Expr) : Body × ExprId :=
  let (id, b) := e.run.run {}
  (b.padLocals, id)

mutual

/-- The expression `e` of `src` written again into the body being built,
every node of it anew (a second place for what is read once). -/
partial def copyExpr (src : Body) (e : ExprId) : Build ExprId := do
  pushExpr (← (src.expr e).mapIds (copyExpr src) (copyClause src) (·.mapM (copyStmt src)))

partial def copyStmt (src : Body) (s : StmtId) : Build StmtId := do
  pushStmt (← (src.stmt s).mapIds (copyExpr src) (copyStmt src))

partial def copyClause (src : Body) (c : ClauseId) : Build ClauseId := do
  let ⟨pats, body⟩ := src.clause c
  pushClause ⟨pats, ← body.mapM (copyStmt src)⟩

end

/-- The expression `e` of `src`, written again into the body being built. -/
def Gen.Expr.copy (src : Body) (e : ExprId) : Gen.Expr := copyExpr src e

instance : Inhabited Item := ⟨.fixity⟩

/-- The value of a scalar type made of an integer, `5u8`: the prelude's
`u8_of(5)` (`scalarMakers`). -/
def Gen.scalarValue (type : String) (n : Int) : Gen.Expr :=
  .call 0 (.name (some "%prelude") (.text (type ++ "_of"))) [.int n]

/-- A text written out, `"abc"`, as the parser writes it before it is
anything: its characters, one after another, as the constructors of a type
no program can name (`textItem`). Where it is checked it is a `&'static
str`, its bytes where the program has them from its start; a program that
is not checked writes it as its characters. -/
def Gen.textValue (codes : List Nat) : Gen.Expr :=
  codes.foldr (fun (c : Nat) rest =>
      .call 0 (.name (some "%prelude::%Text") (.text textCharName)) [Gen.scalarValue "char" (c : Int), rest])
    (.name (some "%prelude::%Text") (.text textEndName))

namespace Body

/-- Is `f` the mark `m`? -/
@[inline] def isMark (b : Body) (f : ExprId) (m : Mark) : Bool :=
  match b.expr f with
  | .mark m' => m' == m
  | _ => false

/-- What a name given to a value stands for, apart from the type it was
written with: `let yes: Bool = Ok(());` stands for `Ok(())`. -/
partial def aliasValue (b : Body) (e : ExprId) : ExprId :=
  match b.expr e with
  | .call _ f args =>
    if (b.isMark f .ascribe && args.size ≥ 1) || (b.isMark f .comptime && args.size == 1) then b.aliasValue args[0]!
    else e
  | _ => e

/-- Was the name given a value written with its type? -/
def aliasTyped (b : Body) (e : ExprId) : Bool :=
  match b.expr e with
  | .call _ f args => b.isMark f .ascribe && args.size ≥ 1
  | _ => false

/-- The type an expression is where a type is written among expressions
(`FExpr.type`); `_` where it is none. -/
def typeWritten (b : Body) (e : ExprId) : TypeExpr :=
  match b.expr e with
  | .type t => t
  | _ => .hole

/-- A constant expression read as a pattern. -/
partial def exprToPat (names : Names) (b : Body) (e : ExprId) : Except String Pattern :=
  match b.expr e with
  | .int n => pure (.int n)
  | .name q x => pure (match q, names.global? x with
    | some _, some _ => .ctor x q []
    | _, _ => .var x)
  | .call _ f args =>
    -- A constant written with its type is its value; a path, what it names.
    if (b.isMark f .ascribe && args.size ≥ 1) || (b.isMark f .path && args.size == 1) then
      b.exprToPat names args[0]!
    else match b.expr f with
      -- (A scalar's value, the prelude's `u8_of(5)`: the scalar.)
      | .name q g => do
        let some x := names.global? g | throw "this constant cannot be used as a pattern"
        if let (some t, #[a]) := (scalarMakers[x]?, args) then
          if let .int n := b.expr a then return .scalar t n
        pure (.ctor g q (← args.toList.mapM (b.exprToPat names)))
      | _ => throw "this constant cannot be used as a pattern"
  | .tuple args => do pure (.tuple (← args.toList.mapM (b.exprToPat names)))
  | _ => throw "this constant cannot be used as a pattern"

end Body

/-! ## A body without what nothing reaches

A pass writes what it makes after what was there; what it made anew of is
then reached by nothing. `compact` copies what the roots reach, in order,
into a body of its own. -/

mutual

partial def compactExpr (src : Body) (e : ExprId) : Build ExprId := do
  pushExprAs (← (src.expr e).mapIds (compactExpr src) (compactClause src) (·.mapM (compactStmt src))) (src.idOf e)

partial def compactStmt (src : Body) (s : StmtId) : Build StmtId := do
  pushStmt (← (src.stmt s).mapIds (compactExpr src) (compactStmt src))

partial def compactClause (src : Body) (c : ClauseId) : Build ClauseId := do
  let ⟨pats, body⟩ := src.clause c
  pushClause ⟨pats, ← body.mapM (compactStmt src)⟩

end

/-- The body with only what its roots reach. -/
def Body.compact (b : Body) : Body :=
  let (roots, nb) := (b.roots.mapM (compactClause b)).run {}
  { nb with roots, idTop := max nb.idTop (max b.idTop b.exprs.size), made := b.made, comptime := b.comptime, label := b.label, values := b.values, locals := b.locals, packed := b.packed }

end Glorious.Syntax.Flat

/-! ## Items -/

namespace Glorious.Syntax

open Flat

/-- A function the compiler writes, its clauses pushed into its body. -/
def Item.fnOf (name : String) (annots : List (Option TypeExpr))
    (ret : Option TypeExpr) (clauses : List Gen.Clause) (locals : Array String := #[]) : Item :=
  .fn name [] annots ret (ofClauses clauses locals)

/-- A constant or another name of a constructor the compiler writes. -/
def Item.aliasOf (name : String) (value : Gen.Expr) : Item :=
  let (b, e) := ofExpr value
  .alias name b e

/-- The item as what it declares: every function in it, at any depth,
without its clauses (whose bodies `Item.bodies` gives). -/
partial def Item.declared : Item → Item
  | .fn n ps annots ret _ => .fn n ps annots ret {}
  | .impl whole@{ methods := ms, .. } => .impl { whole with methods := (ms.map Item.declared) }
  | .traitInfo n supers ds ps assocs pd => .traitInfo n supers (ds.map Item.declared) ps assocs pd
  | .module n body => .module n (body.map (·.map Item.declared))
  | .pub parent item => .pub parent item.declared
  | item => item

/-- Every body in an item: its functions' at any depth, and a constant's. -/
partial def Item.allBodies : Item → List Body
  | .fn _ _ _ _ b => [b]
  | .alias _ b _ => [b]
  | .impl { methods := ms, .. } => ms.flatMap Item.allBodies
  | .traitInfo _ _ ds _ _ _ => ds.flatMap Item.allBodies
  | .module _ (some body) => body.flatMap Item.allBodies
  | .pub _ item => item.allBodies
  | _ => []

/-- The bodies of an item's functions, each under the name the function is
checked by: its own, or an implementation's (`implFnName`). -/
partial def Item.bodies : Item → List (String × Body)
  | .fn n _ _ _ b => [(n, b)]
  | .impl { trait := tr, head := head, methods := ms, .. } => ms.filterMap fun
    | .fn m _ _ _ b => some (implFnName tr.spelled head m, b)
    | _ => none
  | .pub _ item => item.bodies
  | _ => []

/-- Every function of these items with its body made by `f`: in
implementations, traits' defaults and modules too. -/
partial def Item.mapBodies (f : Body → Body) : Item → Item
  | .fn n ps annots ret b => .fn n ps annots ret (f b)
  | .impl whole@{ methods := ms, .. } => .impl { whole with methods := (ms.map (·.mapBodies f)) }
  | .traitInfo n supers ds ps assocs pd => .traitInfo n supers (ds.map (·.mapBodies f)) ps assocs pd
  | .module n (some body) => .module n (some (body.map (·.mapBodies f)))
  | .pub parent item => .pub parent (item.mapBodies f)
  | item => item

/-- Every body of these items with only what its roots reach; a constant's
too. -/
partial def Item.compact : Item → Item
  | .alias n b e => let (e, nb) := (compactExpr b e).run {}; .alias n nb e
  | .impl whole@{ methods := ms, .. } => .impl { whole with methods := (ms.map Item.compact) }
  | .traitInfo n supers ds ps assocs pd => .traitInfo n supers (ds.map Item.compact) ps assocs pd
  | .module n (some body) => .module n (some (body.map Item.compact))
  | .pub parent item => .pub parent item.compact
  | .fn n ps annots ret b => .fn n ps annots ret b.compact
  | item => item

end Glorious.Syntax
