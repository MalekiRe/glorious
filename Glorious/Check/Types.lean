module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Glorious.Syntax.Ast
public import Glorious.Syntax.ByRef
public import Glorious.Syntax.FlatOps
public import Glorious.Elab.Base
public import Glorious.Traits
public import Glorious.Trace
public import Glorious.Check.PMap

public section

namespace Glorious.Check

open Syntax

/-! ## Types -/

/-- A type's head, as types are made of one: its name, for what is said,
and its number in the table of names (`Syntax.Names`); two heads are one
where the numbers are, so that telling heads apart is an integer's
equality. -/
structure TyHead where
  name : String
  id : Nat
  deriving Inhabited

instance : BEq TyHead := ⟨fun a b => a.id == b.id⟩
instance : Hashable TyHead := ⟨fun h => hash h.id⟩

/-- The head of a name every table has (`Syntax.builtinNames`). -/
def TyHead.builtin (n : String) : TyHead := ⟨n, (Syntax.builtinId? n).getD 0⟩

/-- The builtin heads, matched by their numbers alone: `i64`, how a
reference borrows (`&mut`, `&`), a lifetime's mark and that of what a
function gives back at one, an array of so many, the prelude's numbers. -/
@[expose, match_pattern] def TyHead.intH (n : String) : TyHead := ⟨n, 1⟩
@[expose, match_pattern] def TyHead.uniqH (n : String) : TyHead := ⟨n, 2⟩
@[expose, match_pattern] def TyHead.sharedH (n : String) : TyHead := ⟨n, 3⟩
@[expose, match_pattern] def TyHead.lifeH (n : String) : TyHead := ⟨n, 4⟩
@[expose, match_pattern] def TyHead.givenH (n : String) : TyHead := ⟨n, 5⟩
@[expose, match_pattern] def TyHead.fixedH (n : String) : TyHead := ⟨n, 11⟩
@[expose, match_pattern] def TyHead.zH (n : String) : TyHead := ⟨n, 12⟩
@[expose, match_pattern] def TyHead.b0H (n : String) : TyHead := ⟨n, 13⟩
@[expose, match_pattern] def TyHead.b1H (n : String) : TyHead := ⟨n, 14⟩
instance : ToString TyHead := ⟨(·.name)⟩
-- (What is said of a head's name, as of its text.)
@[inline] def TyHead.startsWith (h : TyHead) (s : String) : Bool := h.name.startsWith s
@[inline] def TyHead.endsWith (h : TyHead) (s : String) : Bool := h.name.endsWith s


/-- A type the function being checked is generic in, known by what it is
(not a name spelled for it): a type parameter, or a type made from them that
a condition of an implementation is said of. -/
inductive Rigid where
  /-- The type parameter `name` of `owner` (`T` of `f`). -/
  | param (name : String) (owner : FnName)
  /-- A type made from `owner`'s type parameters that a condition of its
  implementation is said of, `where (A, B): Apart`: the trait at its
  arguments, and the type as written (`keyTy`). -/
  | cond (owner : FnName) (key : Syntax.TraitKey) (ty : Syntax.TypeExpr)
  deriving BEq, Hashable, Inhabited

/-- As a trait key's argument has it (`keyTy`). -/
def Rigid.written : Rigid → Syntax.TypeExpr
  | .param name owner => .rigid name owner.name
  | .cond owner key ty => .condition owner.name key.base key.nth key.args ty

/-- How messages name it: a type parameter by its name. -/
def Rigid.shown : Rigid → String
  | .param name _ => name
  | .cond .. => "a type its conditions are said of"

inductive Ty where
  /-- A type not yet known. -/
  | var (id : Nat)
  /-- A named type: `i64`, a declared type applied to arguments, or a function's
  own type parameter. -/
  | con (name : TyHead) (args : List Ty)
  | tuple (args : List Ty)
  /-- A callable, with the effects it may perform: the named effects and, if the
  row is open, a variable standing for any others. `cap` identifies what the
  callable has captured, so that the scopes it depends on can be found. -/
  | fn (params : List Ty) (ret : Ty) (effs : List (TyHead × List Ty)) (tail : Option Nat)
      (cap : Nat)
  /-- A reference to a mutable variable; `cap` identifies which it may refer to
  and the borrow it comes from. `how` is `Ty.uniq` for `&mut`, `Ty.shared` for
  `&`, or a variable where a function works with either. -/
  | ref (how : Ty) (t : Ty) (cap : Nat)
  /-- A type the function being checked is generic in (`Rigid`). -/
  | rigid (r : Rigid)
with
  /-- Its number in the table of types (`Syntax.Node.id`): its head's and
  its parts' numbers, what it performs and holds not part of it, made with
  it, so that a type made twice is the one number and two are told apart,
  or hashed, by it. 0 where an unknown is in it: unknowns stay variables
  outside the table until they are decided (`zonk`), as Zig's `InternPool`
  has a type once it is decided. -/
  @[computed_field] node : Ty → UInt64
    | .var _ => 0
    -- (As `Syntax.Node.conId` and the others make it, with no list of the
    -- parts' numbers made: 0 where one is.)
    | .con h args =>
      let acc := args.foldl (fun (acc : UInt64) a => if acc == 0 || a.node == 0 then 0 else mixHash acc (hash a.node))
        (mixHash 11 (hash h.id))
      if acc == 0 then 0 else Syntax.Node.number acc
    | .tuple args =>
      let acc := args.foldl (fun (acc : UInt64) a => if acc == 0 || a.node == 0 then 0 else mixHash acc (hash a.node)) 12
      if acc == 0 then 0 else Syntax.Node.number acc
    | .fn ps r _ _ _ =>
      let acc := ps.foldl (fun (acc : UInt64) a => if acc == 0 || a.node == 0 then 0 else mixHash acc (hash a.node)) 13
      if acc == 0 || r.node == 0 then 0 else Syntax.Node.number (mixHash acc (hash r.node))
    | .ref how t _ =>
      if how.node == 0 || t.node == 0 then 0
      else Syntax.Node.refId (how.node == Syntax.Node.conId 2 []) t.node
    | .rigid r => match r with
      | .param name owner => (Syntax.Node.param name owner.id).id
      | .cond owner key ty => (Syntax.Node.cond owner.id key.id ty).id

/-- A set of effects, possibly open. -/
structure Row where
  effs : List (TyHead × List Ty)
  tail : Option Nat

def Ty.int : Ty := .con (.builtin "i64") []

def Ty.unit : Ty := .tuple []

/-- How a reference borrows: for writing too, with nothing else using the
variable meanwhile, or for reading only, alongside other readers. -/
def Ty.uniq : Ty := .con (.builtin "&mut") []

def Ty.shared : Ty := .con (.builtin "&") []

def Ty.func (params : List Ty) (ret : Ty) (row : Row) (cap : Nat) : Ty :=
  .fn params ret row.effs row.tail cap

/-- A lifetime, where a type is expected: as an argument of a declared type.
It is a capture variable, as a reference's is, and says what a value of the
type may be holding borrows of. -/
def Ty.life (cap : Nat) : Ty := .ref (.con (.builtin "'") []) (.tuple []) cap

/-- A row, where a type is expected: as an argument of a declared type's row
parameter (`S<{Log | e}>`). It is the type of a callable that takes nothing,
gives nothing and performs the row, as a row parameter of a function and a
row a trait leaves are held; it captures nothing (`cap`, `'static`'s). -/
def Ty.rowArg (row : Row) (cap : Nat) : Ty := .fn [] (.tuple []) row.effs row.tail cap

/-- A type with each of its parts made anew: the types directly in it by `ty`,
a callable's row tail by `tail`, and what callables and references capture by
`cap`. -/
@[specialize] def Ty.mapM {m : Type → Type} [Monad m] (ty : Ty → m Ty)
    (tail : Option Nat → m (Option Nat) := pure) (cap : Nat → m Nat := pure) : Ty → m Ty
  | .con n args => do pure (.con n (← args.mapM ty))
  | .tuple args => do pure (.tuple (← args.mapM ty))
  | .fn ps r effs t c => do
    pure (.fn (← ps.mapM ty) (← ty r) (← effs.mapM fun (e, args) => do pure (e, ← args.mapM ty))
      (← tail t) (← cap c))
  | .ref how t c => do pure (.ref (← ty how) (← ty t) (← cap c))
  | t => pure t

/-- Whether a type has a callable in it, or a row (`Ty.rowArg`): what its
number (`Ty.node`) does not tell apart. -/
partial def Ty.holdsFn : Ty → Bool
  | .fn .. => true
  | .con _ args | .tuple args => args.any Ty.holdsFn
  | .ref _ t _ => t.holdsFn
  | .var _ | .rigid _ => false

/-- The types directly in a type, a callable's effects' last. -/
def Ty.parts : Ty → List Ty
  | .con _ args | .tuple args => args
  | .fn ps r effs _ _ => ps ++ [r] ++ effs.flatMap (·.2)
  | .ref how t _ => [how, t]
  | .var _ | .rigid _ => []

/-- Something a callable has captured: a label, by the brand of its scope, or a
value of some type. -/
inductive Captured where
  | brand (id : Nat)
  | ty (t : Ty)
  /-- A resumption: whatever holds it can be used only once. -/
  | once
  /-- A resumption that has to be resumed. -/
  | must
  /-- A borrow of a mutable variable, by its identity: whatever holds it keeps
  the borrow going. -/
  | loan (id : Nat)
  /-- A mutable variable, by the brand of its block, that a callable reads or
  assigns when it runs. -/
  | touch (brand : Nat) (write : Bool)
  /-- A borrow, by its identity, that a callable makes while it runs. The
  callable does not hold it; a computation suspended inside the callable
  does. -/
  | inner (id : Nat)

/-- A type with some of its variables generalised. `edges` records what the
generalised capture variables capture, to be repeated at each use. -/
structure Scheme where
  tvars : List Nat
  rvars : List Nat
  cvars : List Nat
  edges : List (Nat × Captured)
  /-- Types that must be free to use more than once, with the reason. -/
  dups : List (Ty × Syntax.Said)
  ty : Ty
  /-- Types whose values must be free to go unused, with the reason. -/
  drops : List (Ty × Syntax.Said) := []
  /-- Types of callables that must come back when called: they may hold no
  label to jump to. With the reason. -/
  stays : List (Ty × Syntax.Said) := []
  /-- Types of callables that must borrow nothing (`F: 'static`): a thread's,
  run after the block a borrow would be of may have ended. With the reason. -/
  statics : List (Ty × Syntax.Said) := []
  /-- The types that say which instance of an effect each operation performed
  or handled in the function is, and which those of the functions it calls
  are: one after another, in the order of the function's text. A use of the
  function has them at its own types. -/
  sites : List Ty := []
  /-- The traits the function needs of its type parameters, in the order it is
  given the evidence: each a trait (at its arguments, as spelled) and one of
  `tvars`. -/
  bounds : List (String × Ty) := []
  /-- The callables in the type that are for every lifetime: see `St.ranked`. -/
  ranked : List (Nat × List (Nat × String)) := []
  /-- Types a callable lets go of whatever they are: each use has to be at
  one with nothing to destroy. With what to say where it is not. -/
  quiets : List (Ty × Syntax.Said) := []
  /-- Types left to implementations that the type mentions: see `St.assocUses`. -/
  assocs : List (TyHead × Ty × TyHead × Ty) := []
  /-- Rows of effects the function performs that are left to implementations:
  each, as the type of a callable that performs it, with the row it is
  performed in. A function over two streams performs what both do, and what
  that is is known where the streams are. -/
  incls : List (Ty × Ty) := []

/-- How a type depends on one of its parameters, for telling when a value of
the type at one argument will do where the type at another is wanted. -/
inductive Variance where
  /-- Not at all: the parameter is not used. -/
  | bi
  /-- The same way round: a longer lifetime will do for a shorter. -/
  | co
  /-- The other way round. -/
  | contra
  /-- Neither: the arguments must be the same. -/
  | inv
  deriving BEq

def Variance.flip : Variance → Variance
  | .co => .contra
  | .contra => .co
  | v => v

/-- The dependence through a position that depends `outer` on something that
depends `inner` on the parameter. -/
def Variance.through (outer inner : Variance) : Variance :=
  match outer, inner with
  | .bi, _ => .bi
  | _, .bi => .bi
  | .inv, _ => .inv
  | _, .inv => .inv
  | .co, v => v
  | .contra, v => v.flip

/-- Both dependences at once. -/
def Variance.both : Variance → Variance → Variance
  | .bi, v => v
  | v, .bi => v
  | .co, .co => .co
  | .contra, .contra => .contra
  | _, _ => .inv

structure TypeDecl where
  arity : Nat
  ctors : List String
  /-- Which of its parameters are lifetimes. -/
  kinds : List Bool := []
  /-- How it depends on each parameter, found from its fields. -/
  variances : List Variance := []
  /-- Which of its parameters are rows of effects (`e: EffectRow`): an
  argument there is a row, held as the type of a callable that takes
  nothing, gives nothing and performs it (`Ty.rowArg`). -/
  rows : List Bool := []

structure CtorSig where
  owner : String
  tvars : List Nat
  fields : List Ty
  result : Ty
  /-- The capture variables that stand for the type's lifetime parameters,
  in order, and which of the type's parameters are lifetimes. -/
  cvars : List Nat := []
  kinds : List Bool := []
  /-- The row variables that stand for the type's row parameters, in order,
  and which of the type's parameters are rows. -/
  rvars : List Nat := []
  rows : List Bool := []

structure OpSig where
  /-- The effect it is of, by its head. -/
  effect : TyHead
  tvars : List Nat
  payload : List Ty
  /-- What the operation returns to its performer; none if it never returns. -/
  result : Option Ty
  /-- Declared `[1, 1]`: its resumption has to be resumed. -/
  must : Bool := false
  /-- For each parameter of the effect, in order: the capture variable it is
  in the types above if it is a lifetime, none if it is a type. -/
  lifetimes : List (Option Nat) := []
  /-- The lifetimes of its own, written or not (`read<'a>(&'a Path)`,
  `size(&i64)`): each performance and each arm has its own. -/
  caps : List Nat := []

/-- An effect: a variable for each of its parameters, a lifetime's standing
for nothing, and which of them are lifetimes. -/
structure EffectDecl where
  tvars : List Nat
  ops : List String
  lifetimes : List Bool := []

/-- What a count of uses is of (`Check.usesLater`): the statements as they
are; those of a variable that gives its value away without what it holds
read by parts (`Flat.lessPartsStmts` of the name); a clause of a
callable as it will be elaborated, with the coercions in it; or a handler's
arm, as it is, whose names are placed where its statements start, as the
elaborator places a clause's (`untraitClause`). -/
inductive UsesKind where
  | plain
  | lessParts (x : Ident)
  | clause (c : Flat.ClauseId) (site : Option Elab.Site)
  | arm

/-- What a local name stands for. -/
inductive Binding where
  /-- A value. `id` tells this binding from any other of the same name. -/
  | val (t : Ty) (id : Nat := 0)
  /-- A mutable variable holding a `t`; `brand` identifies its block. -/
  | cell (t : Ty) (brand : Nat)
  /-- A label whose scope yields a `t`; `brand` identifies the scope. -/
  | label (t : Ty) (brand : Nat)
  /-- A local callable, usable at several types. -/
  | poly (s : Scheme)

abbrev Scope := List (Ident × Binding)

/-- What a handler's arm has the computation it resumes under, in its scope:
no local of the program's. -/
def resumedKey : Ident := .text "%resumed"

/-- A count of uses to make once the function is read (`Check.usesLater`). -/
structure UsesLater where
  pos : Option Syntax.Here
  outer : Scope
  binds : Scope
  body : List Flat.StmtId
  kind : UsesKind

/-- A borrow. `&x` and `&mut x` borrow a mutable variable; a `&mut` reference
used as a value is not copied but lent, which borrows from the reference. -/
structure Loan where
  id : Nat
  /-- The variable borrowed, by the brand of its block. -/
  root : Option Nat
  uniq : Bool
  /-- For a reference that was lent: its capture variable, and that of the
  reference given in its place. -/
  parent : Option (Nat × Nat)
  /-- The field borrowed, by the way to it through what the variable holds;
  empty for the whole variable. -/
  path : List Nat := []

/-- What is done to a mutable variable. -/
inductive Using where
  | read
  | write
  /-- Given away: what a variable that is never changed holds, taken once. -/
  | move
  /-- `&x`. -/
  | share
  /-- `&mut x`. -/
  | lend

/-- Something that a borrow still in use can forbid. -/
inductive UseKind where
  /-- A mutable variable, or with a `path` the field of it that is used. -/
  | var (brand : Nat) (name : Ident) (how : Using) (path : List Nat := [])
  /-- Reading or writing through a reference, or lending it; with a `path`,
  only the field of what it points to that is reached that way. -/
  | through (cap : Nat) (name : String) (write : Bool) (path : List Nat := [])
  /-- A call, which may run any callable that these types hold. `handed`:
  pairs `(j, i)` of the types' places (the callee's first) where what is
  given at `j` is given on to the callable at `i` and is nowhere else while
  it runs (`handedOver`). -/
  | call (what : String) (tys : List Ty) (handed : List (Nat × Nat) := [])

/-- A use, with what was still to be used when it happened: the names the rest
of the computation mentions, and the values the expression around it had
already computed. -/
structure Use where
  owner : FnName
  pos : Option Syntax.Here
  kind : UseKind
  scope : Scope
  later : List Ident
  temps : List (Ty × Nat)
  /-- Names whose value has a `drop` to run where their block ends, each
  with its binding's id: used there, unless the binding is found to give
  its value away (`St.givenIds`). -/
  liveIf : List (Ident × Nat) := []
  /-- The text of the locals of the body it is in, to show them
  (`Flat.Body.locals`). -/
  locals : Array String := #[]

/-- How the use's body shows `x`. -/
def Use.shown (u : Use) (x : Ident) : String := ({ locals := u.locals } : Flat.Body).shown x

/-- The names used later where `u` happens: those the rest mentions, and
those whose value has a `drop` to run where their block ends, but for the
bindings `gone` that give it away. -/
def Use.laterIn (u : Use) (gone : List Nat) : List Ident :=
  u.later ++ (u.liveIf.filter fun (_, id) => !gone.contains id).map (·.1)

/-- A coverage check to run once the types involved are known. `what` names the
clauses and ends with the verb of the message. -/
structure Pending where
  /-- Where the clauses are, as a prefix for the message. -/
  pos : Option Syntax.Here
  what : String
  tys : List Ty
  rows : List (List Pattern)

/-- A trait's function: which trait, which of its functions, and its type with
a variable standing for the type that has the trait. -/
structure MethodSig where
  /-- The trait, by its head. -/
  trait : TyHead
  index : Nat
  self : Nat
  params : List Ty
  ret : Ty
  /-- Its lifetimes as written, by their capture variables; `'_` is the one
  every unwritten lifetime is. -/
  lifetimes : List (Nat × String) := []
  /-- The variables that stand in its types for the trait's own type
  parameters, and for the types the trait leaves to an implementation. -/
  tparams : List Nat := []
  assocs : List (TyHead × Nat) := []
  /-- What the function may perform: nothing, unless the trait says. -/
  row : Row := ⟨[], none⟩
  /-- The rows the trait leaves to an implementation, `type Effects:
  EffectRow;`: each by name, as the row variable that stands for it. Such a
  row is also among `assocs`, as the type of a callable that takes nothing,
  gives nothing and performs the row. -/
  rowAssocs : List (TyHead × Nat) := []
  /-- The type parameters of its own, `fn single<T>(..)`: each by name, as
  the variable that stands for it. A use has each anew. -/
  mparams : List (String × Nat) := []
  /-- Where its types ask a type the trait leaves to implementations at
  types, `Of<T>`: the name, what it is asked at, and the variable that
  stands for the answer there. -/
  gats : List (TyHead × List Ty × Nat) := []
  /-- How often it uses a value of a type parameter of its own, where it
  says, `fn twice<T>(Self, T) -> (T, T) where T: Use<[0, *]>`. -/
  uses : List (String × Nat × Option Nat) := []

structure ImplDecl where
  /-- Its trait at the arguments it gives it, numbered where two are written
  alike for one type, `Get#1<T>`. -/
  trait : Syntax.TraitKey
  head : Traits.Head
  /-- How often its functions use a value of a type parameter, where it
  says: `T: Use<[0, *]>`. -/
  uses : List (String × Nat × Option Nat) := []
  /-- A copy for one type of one for every type: its type parameter
  (`Syntax.ImplOf.blanket`). -/
  blanket : Option String := none
  /-- Checked only where something asks it (`Syntax.ImplOf.askedOnly`). -/
  askedOnly : Bool := false
  /-- The head's arguments, each one of its type parameters by name. -/
  params : List String
  /-- The conditions: each a trait, by its head, and which of the head's
  arguments must have it. -/
  context : List (TyHead × Nat)
  methods : List Item
  /-- The function that makes it a value (`Syntax.implDictName`). -/
  dictFn : FnName
  /-- The arguments it gives its trait, `impl From<i64> for ..`. -/
  targs : List Ty := []
  /-- The types its trait leaves to it, `type Item = ..`, which may mention
  its type parameters: each of those by name, as the variable in `pvars`. -/
  assocs : List (TyHead × Ty) := []
  /-- The arguments of the head that are fixed, where the implementation was
  written for another name of the type: `impl T for Option<A>` is for
  `Result<A, ()>`. -/
  fixed : List (Nat × Ty) := []
  /-- What its conditions say of types left to the implementations of a
  trait, `where I: Iterator<Item = A>`: which of the head's arguments, the
  trait, the type's name, and what it is. -/
  equal : List (Nat × TyHead × TyHead × Ty × List Ty) := []
  pvars : List (String × Nat) := []
  /-- Whether the arguments it gives its trait mention its own type
  parameters, `impl<T> From<T> for Wrap<T>`: it is then the one
  implementation of the trait for its type, at whatever arguments the
  type's own make them. -/
  generic : Bool := false
  /-- Its conditions that are not a trait of one of the head's arguments
  alone: a trait at arguments, or of a type parameter inside an argument
  (`where R: Get<T>`, `where H: Same<T>`). Each the trait, its arguments and
  the type it is asked of, in the implementation's own type parameters. -/
  extra : List (TyHead × List Ty × Ty) := []
  /-- For a type it says that takes types, `type Of<T> = [T];`: what stands
  in `assocs` for what it takes, each a variable, or for a lifetime
  (`type Item<'a> = &'a T;`, marked `true`) a capture variable. -/
  gatParams : List (TyHead × List (Bool × Nat)) := []
  /-- What its conditions say of a type left to an implementation of a type
  that is not one of the head's arguments, `(A, B): Tuple<Nested = L>`:
  the type asked of, the trait, the name and what it is, in its own type
  parameters. Met where the implementation is used, not assumed in it. -/
  extraEqual : List (Ty × TyHead × TyHead × Ty) := []
  /-- Its type parameters as declared, each with what it is. -/
  typeParams : List Syntax.TypeParam := []
  /-- Its row parameters, `impl<e: EffectRow> .. for Job<e>`: each by name,
  with the variable in `pvars` that is the head's argument there, and the
  row variable its types have for the row (`Scopes.implRows`). -/
  rvars : List (String × Nat × Nat) := []
  /-- Of one for functions, what they perform, in its own type parameters
  (`Syntax.ImplOf.row`): nothing where nothing is written. -/
  row : List (TyHead × List Ty) := []

/-- A trait needed of a type at a call: of the type a trait's function is used
at, or of a type parameter of the function called. -/
structure Bound where
  /-- The trait, at the arguments of the implementation it is of once that
  is known (`Get#1<T>`). -/
  trait : Syntax.TraitKey
  ty : Ty
  call : Nat
  owner : FnName
  pos : Option Syntax.Here
  /-- The arguments the trait is asked at, once the bound is one of an
  implementation's own name (`Get<T>` at `i64`). -/
  args : List Ty := []
  /-- Where it is among the bounds met together: a call's evidence is in
  the order its bounds were asked, whichever is met first. -/
  ord : Nat := 0

/-- Entries numbered from `base` on, in pieces of 64. Where the checker tries
something it may have to take back, it keeps what it knew; a write to a
plain array that is kept elsewhere too copies all of it, and the checker's
arrays are as long as the program and its library together. Here a write
copies one piece, and the list of the pieces. -/
structure Seg (α : Type) where
  base : Nat := 0
  pieces : Array (Array α) := #[]
  count : Nat := 0

namespace Seg

variable {α : Type}

@[inline] def get? (s : Seg α) (i : Nat) : Option α :=
  if i < s.count then (s.pieces.getD (i >>> 6) #[])[i &&& 63]? else none

def push (s : Seg α) (x : α) : Seg α :=
  if s.count &&& 63 == 0 then
    { s with pieces := s.pieces.push ((Array.mkEmpty 64).push x), count := s.count + 1 }
  else { s with pieces := s.pieces.modify (s.count >>> 6) (·.push x), count := s.count + 1 }

def modify (s : Seg α) (i : Nat) (f : α → α) : Seg α :=
  if i < s.count then { s with pieces := s.pieces.modify (i >>> 6) (·.modify (i &&& 63) f) } else s

end Seg

/-- A store of entries numbered as they are made. It is in segments: what is
made after a `jumpTo` starts one of its own, so that two checks that go on
from one state can each number from a place of its own, and what each made
be put on another's (`Check.putOut`). Mostly there is one. -/
structure Store (α : Type) where
  /-- The segments before the last, in the order of where they start. -/
  older : Array (Seg α) := #[]
  last : Seg α := {}

namespace Store

variable {α : Type}

/-- The number the next entry made has. -/
@[inline] def size (s : Store α) : Nat := s.last.base + s.last.count

/-- The place of the last segment that starts at or before `i`, the segments
being in the order of where they start: by halves. -/
@[inline] def baseAt (older : Array (Seg α)) (k : Nat) (d : Nat) : Nat :=
  if h : k < older.size then older[k].base else d

/-- (The answer is below `hi`, and at or after `lo` if there is one.) -/
def olderSearch (older : Array (Seg α)) (i lo hi : Nat) : Nat :=
  if lo + 1 < hi then
    let mid := (lo + hi) / 2
    if baseAt older mid 0 ≤ i then olderSearch older i mid hi else olderSearch older i lo mid
  else lo
termination_by hi - lo

@[inline] def olderAt (older : Array (Seg α)) (i : Nat) : Option Nat :=
  -- (Most are found in the first segment — the prelude — or the last ones.)
  if h0 : 0 < older.size then
    let s0 := older[0]
    if i < s0.base + s0.count && s0.base ≤ i then some 0
    else if baseAt older (older.size - 1) 0 ≤ i then some (older.size - 1)
    else
      let lo := olderSearch older i 0 older.size
      if baseAt older lo (i + 1) ≤ i then some lo else none
  else none

@[specialize] def olderGet? (older : Array (Seg α)) (i : Nat) : Option α :=
  match olderAt older i with
  | some k => (older[k]?).bind fun seg => seg.get? (i - seg.base)
  | none => none

@[inline] def get? (s : Store α) (i : Nat) : Option α :=
  if i ≥ s.last.base then s.last.get? (i - s.last.base) else olderGet? s.older i

@[inline] def getD (s : Store α) (i : Nat) (d : α) : α := (s.get? i).getD d

def push (s : Store α) (x : α) : Store α := { s with last := s.last.push x }

def modify (s : Store α) (i : Nat) (f : α → α) : Store α :=
  if i ≥ s.last.base then { s with last := s.last.modify (i - s.last.base) f }
  else
    match olderAt s.older i with
    | some k => { s with older := s.older.modify k fun seg => seg.modify (i - seg.base) f }
    | none => s

def set! (s : Store α) (i : Nat) (x : α) : Store α := s.modify i fun _ => x

/-- Every segment, the last too, in order. -/
def segs (s : Store α) : Array (Seg α) := s.older.push s.last

/-- Each entry with its number. -/
def entries (s : Store α) : List (Nat × α) :=
  s.segs.toList.flatMap fun seg =>
    seg.pieces.toList.zipIdx.flatMap fun (piece, c) =>
      piece.toList.zipIdx.map fun (x, j) => (seg.base + 64 * c + j, x)

/-- What is made next has a number from `n` on, in a segment of its own:
the numbers passed over are never made. -/
def jumpTo (s : Store α) (n : Nat) : Store α :=
  if n ≤ s.size then s
  else if s.last.count == 0 then { s with last := { base := n } }
  else { older := s.older.push s.last, last := { base := n } }

end Store

/-- A function to check: its name, what is written of it, and its clauses. -/
structure FnDecl where
  name : String
  /-- The same, as the table names it. -/
  fn : FnName
  params : List TypeParam
  annots : List (Option TypeExpr)
  ret : Option TypeExpr
  /-- Its clauses, flat: `body.roots`. -/
  body : Flat.Body
  /-- For a function an implementation gives: the implementation, and the
  trait's function it is. -/
  impl : Option (ImplDecl × MethodSig) := none
  /-- What is written of its type parameters. -/
  bounds : List Syntax.Bound := []

/-- A use of a function inside the group it is inferred with: its bounds are
not known until the group is done. `call` is zero where it is not called. -/
structure GroupUse where
  call : Nat
  callee : FnName
  owner : FnName
  pos : Option Syntax.Here

/-- The types of the table (`Syntax.Names.nodes`) by their numbers, as a job
left it: put on another's (`Check.putOut`), each the same wherever it was
made. -/
structure TyIds where
  map : Std.HashMap UInt64 Syntax.Node := {}
  deriving Inhabited

/-- A type as a key, what it performs and holds not part of it (`tyKey`):
its node's number, or, where an unknown is still in it, a number made of its
structure, the unknown by its variable (unknowns stay out of the table until
they are decided). -/
inductive TyKey where
  | node (id : UInt64)
  | open (h : UInt64)
  deriving BEq, Hashable, Inhabited

structure St where
  /-- Reading a program for what can be found of it (`glorious signatures`):
  a group that is refused is let be, and the rest are checked. -/
  lenient : Bool := false
  /-- Only the bodies `main` reaches of the unit it is in are checked
  (`watch`, to run before the rest is): `checkItems`. -/
  reachOnly : Bool := false
  /-- For each value bound by a pattern, how many borrows had been made
  when it was: one made later it does not hold (`holderOf`). -/
  bindLoans : PMap Nat Nat := {}
  tys : Store (Option Ty) := {}
  /-- The table of types (`Syntax.Names.nodes`): each by its number. -/
  tyIds : TyIds := {}
  rows : Store (Option Row) := {}
  /-- Capture variables of function types written in declarations. -/
  monoCaps : List Nat := []
  /-- Capture variables, merged as function types are unified. -/
  caps : Store (Option Nat) := {}
  /-- What each capture variable is known to capture. -/
  capEdges : Store (Nat × Captured) := {}
  /-- For each capture variable that stands for itself, the places in
  `capEdges` of what it captures, whichever variable of its class the edge
  was made on: so that what one captures is found without going through
  every edge of the program. -/
  capOut : Store (Array Nat) := {}
  /-- For each of `capEdges`, the name captured, where a callable written in
  the program captured a name. -/
  capEdgeNames : Store (Option (Ident × Nat)) := {}
  brands : Nat := 0
  /-- Capture variables already visited by the search in progress. -/
  seen : Std.HashSet Nat := {}
  /-- Types that must be free to use more than once, with the reason; checked
  once the types are known. -/
  dups : Array (Ty × Syntax.Said) := #[]
  /-- The same, for types that later functions can still affect. -/
  lateDups : Array (Ty × Syntax.Said) := #[]
  /-- Each dot call whose receiver, a name, was of a type not known where
  the function takes a reference: the type it is given as, and the type the
  function takes (`checkLateReceivers`). -/
  lateReceivers : Array (FnName × Nat × Ty × Ty) := #[]
  /-- Whether the types being read are a function's signature: a callable
  among them written without what it performs performs nothing, as in a
  declaration, so that its body decides nothing of the signature. -/
  closedRows : Bool := false
  /-- Types whose values must be free to go unused, with the reason; checked
  once the types are known. -/
  drops : Array (Ty × Syntax.Said) := #[]
  lateDrops : Array (Ty × Syntax.Said) := #[]
  /-- Types of callables that must come back when called, with the reason. -/
  stays : Array (Ty × Syntax.Said) := #[]
  /-- What must borrow nothing, as `stays` are: from the functions called. -/
  statics : Array (Ty × Syntax.Said) := #[]
  lateStays : Array (Ty × Syntax.Said) := #[]
  /-- What `impl Use<[lower, upper]>` says of a declared type: whether a value
  has to be used, and whether it can be used only once. -/
  useDecls : Std.HashMap TyHead (Bool × Bool) := {}
  /-- Whether the program declares anything that has to be used. Without it
  nothing can have to be, and nothing is checked. -/
  anyMust : Bool := false
  /-- Values the expression being checked has computed, has no name for, and
  has not yet passed on. -/
  anon : List Ty := []
  /-- The lifetimes the function being checked declares: each stands for
  itself there, and is no other. With its name. -/
  rigidCaps : List (Nat × String) := []
  /-- Whether what is being fitted is what a body ends with, to the type the
  body is to give. -/
  givingBack : Bool := false
  /-- The variables, by their blocks' brands, that are never changed and whose
  value is given away where they are: reading one is a use of the value, as
  of a name's, and not a copy. -/
  movedCells : List Nat := []
  /-- The names that hold a value and are borrowed, by their bindings'
  brands (`placeVal`): each a place from where it is first borrowed, put
  among `cells`, given away where it is used. -/
  placedVals : List Nat := []
  /-- Each `let x` that is a place (`placedVals`), by its function and where
  it is: written `let mut x` for the elaborator. -/
  placedLets : Array (FnName × Nat × Nat × Ident) := #[]
  /-- The brands of the bindings `placedLets` says. -/
  placedLetIds : List Nat := []
  /-- Each name made a place (`placeVal`): its function, the name and its
  binding's brand. One no `let` binds is a clause's: kept in a variable
  where the clause starts. -/
  placedNames : Array (FnName × Ident × Nat) := #[]
  /-- The names holding values read so far in the group, by their bindings'
  brands, with what of each was read (the whole, or a field read out of
  it) and where (`armPath`): one borrowed after, where both can run, is
  borrowed after that is given away, which only what is copied can be. -/
  valReads : PMap Nat (List (Ty × List (Nat × Nat))) := {}
  /-- The arms what is read now is in, outermost first: each of a set of
  which one runs, and which of them (a clause of a callable, `2 * id`, or
  a branch of `if(c) { .. } else { .. }`, `2 * call + 1`, `altArms`). -/
  armPath : List (Nat × Nat) := []
  /-- The callables that are the branches of an `if` with an `else`, by
  their function and identity: of which set, and which. -/
  altArms : Std.HashMap (String × Nat) (Nat × Nat) := {}
  /-- A dot call's receiver's own function, as found by reading the
  receiver on a copy (`dotAltFor`), by the receiver's node: found once in
  a body. Each link of a chain of calls read the chain below it so, and
  each of those its own: twice as many reads for each link. Empty for each
  function's body: nodes are numbered in a body, so another's are not these. -/
  altFound : PMap Nat (Option String) := {}
  /-- Where such variables are, as the count of uses knows a binding: one of
  them may hold a value with `Drop` that some paths use and others do not,
  since its cleanup asks whether it was. -/
  flagged : List (FnName × Option Syntax.Here × Ident) := []
  /-- For each of them, where its cleanup would go: it is put there only if
  some path does not use the value, which is known once the function's
  uses are counted. -/
  givenSites : List ((FnName × Option Syntax.Here × Ident) × Elab.DropSite × Ty × Option Syntax.Here) := []
  /-- Among what callables hold, by place in `capEdges`: the values of such
  variables. A callable that holds one need not be called for its `drop`'s
  sake, since the variable's cleanup destroys what was not given away. -/
  givenEdges : Std.HashSet Nat := {}
  /-- The callables that are where a variable's value goes: each by what it
  captures with, and the variable. -/
  givers : List (Nat × Nat) := []
  /-- What was read out of such a variable: a value that holds a resumption
  cannot be, since the machine's read is a copy and a resumption is not
  copied. -/
  givenReads : Array (Ty × Syntax.Said) := #[]
  /-- The values a field was taken out of, leaving the rest: their types and
  where. One with `Drop` is taken apart only where it is declared. -/
  aparts : Array (Ty × Option Syntax.Here × Option Nat) := #[]
  /-- The bounds written between them: the first lasts at least as long as
  the second. -/
  outlives : List (Nat × Nat) := []
  /-- `'static`, once it has been written. -/
  staticCap : Option Nat := none
  /-- What is known of the program's modules: see `ModuleInfo`. -/
  modules : Syntax.ModuleInfo := {}
  /-- The names of the fields of each constructor declared with names, by
  the numbers the table gives them. -/
  fieldNames : Std.HashMap TyHead (List Nat) := {}
  /-- The type parameters of the function being checked, each as what it
  stands for while it is. -/
  rigidParams : List (String × Ty) := []
  /-- Each whole number written where a scalar type is wanted, by its
  function and its node's identity there (`Flat.Body.idOf`), with the type:
  made that scalar in Core. -/
  scalarLits : List (FnName × Nat × Elab.LitAs) := []
  /-- Each whole number written where nothing said its type yet: its function,
  its node (none of a pattern's), the unknown its type is, the number and
  where it is written. Its type is what the program decides, or `i32` where
  nothing does (`settleIntLits`). -/
  intLits : Array (FnName × Option Nat × Ty × Int × Option Syntax.Here) := #[]
  /-- The unknowns that are such a number's type: one made one of them is
  made of the set too, and none is made a type that is not one of whole
  numbers (`bindTy`). -/
  litVars : Std.HashSet Nat := {}
  /-- What it decided of how the program is read, where it found it
  (`Elab.Adjust`). -/
  adjust : List Elab.Adjust := []
  /-- The result a call is wanted to have, by the call (`applyTy`). -/
  wantResult : Option (Nat × Ty) := none
  /-- For each trait, how many type parameters it has and the names of the
  types it leaves to implementations. -/
  traitShape : Std.HashMap TyHead (Nat × List TyHead) := {}
  /-- For each trait, which of its type parameters (by place among them) are
  the type it is of where a use does not write them: `R` of
  `trait Add<R = Self>`. -/
  selfDefaults : Std.HashMap TyHead (List Nat) := {}
  /-- A type a trait leaves to its implementations, at a use: the trait, what
  it is asked of (the type, and after it the trait's arguments if it has
  some), which type, the variable that stands for it, the function this is in,
  and where. Once the type asked of is known, the variable is the type its
  implementation says; until then the same question has the same answer. -/
  assocUses : Array (TyHead × Ty × TyHead × Ty × FnName × Option Syntax.Here) := #[]
  /-- What is written of each function's type parameters by way of ordinary
  traits, with the trait's arguments as types: the function, the type
  parameter, the trait, the arguments. -/
  writtenArgs : List (String × String × String × List Ty) := []
  /-- A bound said of a type, not a type parameter (`Syntax.Bound.subjectTy`):
  the function, the bound's name, the type. -/
  writtenSubjects : List (String × String × Ty) := []
  /-- The counts of uses of the function being read, made once it is
  (`Check.usesLater`, `countUsesNow`). -/
  usesLater : Array UsesLater := #[]
  /-- The type of each expression of the function being read, by the
  node's identity (`Flat.Body.idOf`), as read (`inferExpr`). -/
  nodeTys : Array (Nat × Ty) := #[]
  /-- The node of the callee named of the call being read, whose type at
  the call `applyTy` keeps (`nodeTys`). -/
  calleeAt : Option Nat := none
  /-- Nodes (`Flat.Body.idOf`) of reference/field reads that appear directly in
  callee position (`(*r)(..)`, `(m.f)(..)`, `m.f(..)`): calling borrows the
  callable rather than copying it out. -/
  calleeReads : Std.HashSet Nat := {}
  /-- Field-read IDs (`.fieldOf id ..`) in callee position, for delayed
  `runProjections` reads. -/
  calleeFieldIds : Std.HashSet Nat := {}
  /-- What each type variable of the scheme last instantiated was made
  (`instantiate`). -/
  lastInst : List (Nat × Ty) := []
  /-- At each call of a named function of the function being read, by the
  callee's node: what each of the callee's type parameters is there, in
  the order it writes them (`typeParams`). -/
  callInsts : Array (Nat × List (Syntax.InstKey × Option Ty)) := #[]
  /-- Of each function read, `callInsts` written (`Ty.writtenRigid`). -/
  bodyInsts : PMap FnName (Array (Nat × List (Syntax.InstKey × Option Ty))) := {}
  /-- Of each function read, the type of each of its expressions whose type
  is known whole (`Ty.written`), by the node's identity: what the
  elaborator's `let`s are of. -/
  bodyTys : PMap FnName (Array (Nat × Ty)) := {}
  /-- The declarations refused, each with the names it declares and what is
  said: what names them is not checked (`Check.checkItems`). -/
  declFailed : Array (List String × Syntax.Said) := #[]
  /-- The escapes to look for once the function is read (`checkEscape`):
  the brand, what is said, the roots, the effects, where. -/
  escapesLater : Array (Nat × String × List (String × Ty) × Row × Option Syntax.Here) := #[]
  /-- Where the innermost statement being read is, with what follows it:
  where what is found of its scopes once the function is read is said. -/
  within : Option Syntax.Here := none
  /-- For each trait, the traits a type must have to have it. -/
  supers : Std.HashMap TyHead (List TyHead) := {}
  /-- Callable types that are for every lifetime: by the capture variable of
  the callable, the lifetimes it is for, each with its name. Applied, it is
  at new lifetimes each time; given, it must do for any. -/
  ranked : List (Nat × List (Nat × String)) := []
  /-- While a function is read that has no body to find its lifetimes from, a
  trait's: the one lifetime every unwritten lifetime of it is. -/
  elided : Option Nat := none
  /-- While a function's result is read: the lifetime an unwritten one in
  what a type parameter's trait leaves is (`Q::Got<'_>`), the lifetime of
  the reference it is first given, as Rust's elision says. (Such a type is
  not known in the function, so its body cannot tie it to what it borrows.) -/
  projElided : Option Nat := none
  /-- The blocks given what an `is` found, each with the names it then has. -/
  packs : Array (Nat × List Ident) := #[]
  /-- The callables a function is given that run in one environment it is
  given whole: the environment's name, each callable with how many arguments
  it takes, whether one of them has to be called, the other names in scope,
  and the function's body. At most one of them can be called on a path. -/
  envGroups : Array (String × List (Ident × Nat) × Bool × List Ident × Flat.Body × List Flat.StmtId) := #[]
  /-- Environments that are there only once a callable has run, `After = E2`:
  the environment, the callables that leave it, those that run in it, the
  other names in scope, and the function's body. None of those that run in
  it is called before one of those that leave it. -/
  envAfter : Array (String × List (Ident × Nat) × List (Ident × Nat) × List Ident × Flat.Body × List Flat.StmtId) := #[]
  /-- Environments some callables are given whole and others are lent: the
  environment, those given it, those lent it, the other names in scope, and
  the function's body. None lent it can be called once one given it has been. -/
  envLent : Array (String × List (Ident × Nat) × List (Ident × Nat) × List Ident × Flat.Body × List Flat.StmtId) := #[]
  /-- For a function whose callables run in an environment given whole:
  which of its parameters they are, for each such environment. -/
  fnGroups : List (FnName × List (List Nat)) := []
  /-- For each function, its parameters said to run in an environment
  (`F: RunsIn<E, ..>`), each with whether it is given one argument of a
  type parameter's type (`G: RunsIn<E, (X,)>`): a block given for such a
  one runs in the place of what it is given, if that is a block given to
  run in an environment too. -/
  fnRunsIn : List (FnName × List (Nat × Bool)) := []
  /-- For each function, the parameters for whose blocks the count of uses
  follows its body (`Uses.callValue`): each with the environment it is given
  whole, or none where it is said to be used exactly once (spec-freeze.md §5
  Q14 rule 6). -/
  fnFollowed : Std.HashMap Nat (List (Nat × Option String)) := {}
  /-- Blocks given where a callable that runs in an environment is wanted. -/
  envBlocks : Std.HashSet Nat := {}
  /-- Of those, the blocks that run in the place of what they are given. -/
  inPlace : Std.HashSet Nat := {}
  /-- Of such functions, those of whose callables one is certainly called. -/
  envMust : List FnName := []
  /-- Blocks given to such a function at one call, of which one certainly
  runs: where, the function, and the capture variable of each block. What
  has to be used and is held by one has to be held by every one. -/
  envHeld : Array (Option Syntax.Here × String × List Nat) := #[]
  /-- The fields read by name of what a named reference points to. -/
  derefReads : Array Nat := #[]
  /-- The row parameters of the functions checked, each held as the row of a
  callable type: once everything is settled, each is still a row nobody
  knows, and no two of a function's are one. -/
  rowChecks : List (FnName × List (String × Ty)) := []
  /-- What is asked of the type parameters of a declared type, where a value
  of it is built: for each such type, a trait and which parameter. -/
  typeBounds : Std.HashMap TyHead (List (TyHead × Nat)) := {}
  /-- The type parameters each function of a module declares, in the order
  written, as its type has them; none for one its type does not mention. -/
  typeParams : Std.HashMap FnName (List (Option Nat)) := {}
  /-- The names of those, in the same order. -/
  typeParamNames : Std.HashMap FnName (List String) := {}
  /-- The types a call writes for the type parameters of the function it
  calls, `f<A, B>(..)`, until the function is found. -/
  instWith : Option (List Ty) := none
  /-- For each field read by name, which field it is: for the elaborator. -/
  fieldReads : Array (Nat × Nat) := #[]
  /-- Borrows of a field, to settle once the type is known: the borrow, the
  type of what the variable holds, the way to the field, and where. -/
  fieldSites : Array (Nat × Bool × Ty × List Nat × List (Option String) × String × Option Syntax.Here) := #[]
  /-- For each, what is gone through to reach the field: at each step the
  constructor, or none for a tuple, and how many fields it has. -/
  fieldTable : Array (Nat × Bool × List Nat × List (Elab.FieldStep × Nat)) := #[]
  /-- Every call of a callee with a type, by the call's identity, and whether
  the callee was then seen to perform nothing: its effects were a variable of
  its own that none of its parameters mention. -/
  calls : Array (Nat × Ty × Bool) := #[]
  /-- Effect variables made by using a generalised type: nothing supplies
  effects to one unless a parameter of that type mentions it. -/
  instRows : List Nat := []
  /-- Blocks that do not name what they are given, given a block that was not
  run: the block, the capture variable and type of what it is given, the names
  it mentions, and a message. What the other block held that this one does not
  mention is let go. -/
  unrunGiven : Array (Nat × Nat × Ty × List (Ident × Nat) × Syntax.Said × Nat) := #[]
  /-- Captures, by their place in `capEdges`, of a block that runs in place of
  another: what both mention is held once, by the other. -/
  sharedEdges : Std.HashSet Nat := {}
  /-- Of those, the ones taken to be given one particular block, to be
  confirmed when the whole program is known. -/
  assumedLinks : Array (Nat × Nat × Ty × Syntax.Said) := #[]
  /-- Values that are let go if a call does not come back: the call, the type,
  and the message. -/
  abandoned : Array (Nat × Ty × Syntax.Said) := #[]
  /-- The calls that certainly come back if they end at all: the callee
  performs nothing and can jump to no label. -/
  sure : Std.HashSet Nat := {}
  /-- Bindings whose use on every path is still to be looked at, once the
  types of the function they are in are known: where, the name, its type (of
  the part looked at, where it is a part's), the whole's type, the other
  names in scope, and the code the name is in scope of. -/
  lowerChecks : Array (Option Syntax.Here × Ident × Ty × Ty × List Ident × Flat.Body × List Flat.StmtId × Option (Nat × Nat)) := #[]

  /-- What the count of uses reads of what is declared, kept as it is
  declared and found in one look: the bodies of functions, the names of
  constructors, the aliases, whether each operation gives something back,
  the operations whoever handles must resume, and the blocks run where they
  are written. Each is what its list says, the first of a name where the
  list has two. -/
  runFns : Std.HashMap Nat Flat.Body := {}
  /-- The bodies of a unit's functions as written, which the count of uses
  follows until one is checked and its body is in `runFns`. -/
  declFns : Std.HashMap Nat Flat.Body := {}
  /-- Each function's body as the checker read it, with what it wrote where
  it found it, and the variables it made places: what the elaborator
  elaborates (`Elab.Blocks.bodies`). -/
  decidedFns : Std.HashMap Nat Flat.Body := {}
  runCtors : Std.HashSet Nat := {}
  runAliases : Std.HashMap Nat (Flat.Body × Flat.ExprId) := {}
  runOps : Std.HashMap Nat Bool := {}
  runExact : Std.HashSet Nat := {}
  runNow : Std.HashSet Nat := {}
  /-- Calls whose callee has effects not yet known: the callee's row, the row
  permitted where it is called, and a description of the call. -/
  rowIncl : Array (Row × Row × Syntax.Said) := #[]
  types : Std.HashMap TyHead TypeDecl := {}
  ctors : Std.HashMap TyHead CtorSig := {}
  /-- Each operation, by the number the table gives its name. -/
  ops : Std.HashMap Nat OpSig := {}
  effects : Std.HashMap TyHead EffectDecl := {}
  /-- Each constant's value: its body and the value's place there. -/
  aliases : Std.HashMap TyHead (Flat.Body × Flat.ExprId) := {}
  fns : PMap FnName Scheme := {}
  /-- How many captures there were when the group being checked began, and
  what each it changed of those was (`checkGroup`): what a group finds of a
  capture made before it is its own, and is put back when it is done. -/
  capsBase : Nat := 0
  capUndo : Array (Nat × Option Nat × Array Nat) := #[]
  /-- What each body checked needs of its callers, where its signature is
  what they are checked with (`fns`): to be within it (`schemeWithin`). -/
  bodySchemes : PMap FnName Scheme := {}
  /-- How a call of a function is made, where its body found more of that
  than its signature says: the signature, with the instances of effects at
  its sites and the types it leaves to implementations (`withBodyParts`). -/
  fnCalls : PMap FnName Scheme := {}
  /-- The functions being inferred together, with their types so far. -/
  group : List (FnName × Ty) := []
  /-- The functions of the group whose signatures are written whole: each
  call of one inside the group is at lifetimes of its own. -/
  groupSigned : List FnName := []
  /-- How each function of the group being checked takes its first argument,
  where its signature writes it: `0` whole, `1` by a shared reference, `2` by
  a `&mut` one (`receiverKinds`, before the function has a type). -/
  groupFirst : List (FnName × Nat) := []
  /-- The functions of the group whose bodies are checked so far: what
  another performs where it calls one not yet checked is that one's body's
  to say (`settleRows`). -/
  groupChecked : List FnName := []
  /-- The type parameters of the function being checked that it says may be
  used any number of times, `T: Use<[_, *]>`: copied, so nothing of theirs
  is destroyed. -/
  copyParams : List String := []
  pending : Array Pending := #[]
  /-- Field reads whose subject was not yet known: subject, index, field type,
  where the read is, and the read's node where it has one (else 0): one of
  what turns out to be a reference is read through it. -/
  projections : Array (Ty × Nat × Ty × Option Syntax.Here × Nat) := #[]
  /-- Fields read by name from values whose type was not known yet: the
  value's type, the name, the field's type, the read, and where. -/
  namedReads : Array (Ty × Ident × Ty × Nat × Option Syntax.Here) := #[]
  /-- Where the statement being checked starts, what messages raised only
  later are said at. -/
  pos : Option Syntax.Here := none
  /-- The capture variable of each callable literal, by the literal's identity. -/
  blockCaps : Array (Nat × Nat) := #[]
  /-- The roots of the capture variables of `blockCaps`, and perhaps some
  that were roots once: kept as they are joined (`unifyCap`). -/
  blockRoots : Std.HashSet Nat := {}
  blockRootsAt : Nat := 0
  /-- Blocks written without parameters where a callable taking one argument
  is expected. -/
  given : Array Nat := #[]
  /-- Those of them given a callable that takes no arguments, which is how a
  block that was not run is handed on: the block's identity and the capture
  variable of what it is given. -/
  unrun : Array (Nat × Nat) := #[]
  /-- The functions declared as coercions, in the order declared. -/
  coercing : List FnName := []
  /-- The coercions applied, each with the place it is applied at. -/
  coercions : Array (Elab.Site × Ident) := #[]
  /-- The function being checked. -/
  owner : FnName := FnName.none
  /-- The names the computation still mentions after the expression being checked. -/
  later : List Ident := []
  /-- Names bound in the blocks being read whose values have a `drop` to run
  where their block ends: what they hold is held till then. -/
  dropLive : List (Ident × Nat) := []
  /-- The bindings found, once their statements are read, to give their
  value away: a name of one is not used where its block ends. -/
  givenIds : List Nat := []
  /-- The mutable variables whose statements are being read, whether they
  give their value away found once they are (`closeCell`). -/
  openCells : List Nat := []
  /-- Each read of an open variable's value: the variable, its type, what
  is said if it is not given away, and the use recorded. -/
  cellTakes : Array (Nat × Ty × Syntax.Said × Nat) := #[]
  /-- Each callable that uses an open variable's value: the variable, the
  callable's capture, the type, the name. -/
  cellCaptures : Array (Nat × Nat × Ty × Ident) := #[]
  /-- Each callable that uses an open variable's value, as the move it is
  if the variable gives its value away. -/
  cellHeld : Array (Nat × Use) := #[]
  /-- The reads of a mutable variable whose value is given away there and
  that the variable is assigned again after, nothing between looking at it
  (`markMovedRefills`): by the identity of the name read. -/
  refillMoves : List Nat := []
  /-- The assignments that fill such a variable again, by the identity of
  their target: the statements from the one with the read up to the
  assignment, what runs while the variable holds nothing. -/
  refillAssigns : List (Nat × List Flat.StmtId) := []
  /-- The values the expression being checked has computed and not yet used,
  each with how many borrows had been made when it was computed. -/
  temps : List (Ty × Nat) := []
  loans : Store Loan := {}
  /-- Mutable variables, by the brand of their block: the name, and the type held. -/
  cells : Array (Nat × String × Ty) := #[]
  /-- The patterns being looked at are only to say which cases clauses take:
  one for a value may be met by a reference to such a value, which the
  clauses reach through. -/
  shapes : Bool := false
  /-- Where each name was bound, for the cleanup of the parts of its value
  that are never read: the binding, and the place the elaborator knows it
  by. -/
  bindSites : List (Nat × Nat × Nat) := []
  /-- Values let go where nothing destroys them: the fields left when one is
  taken out of a value that has no name to clean up under. One with a `drop`
  is refused. -/
  leftBehind : Array (Ty × Syntax.Said) := #[]
  /-- Values whose parts are read more than once in all, each part a value
  of its own: not one that holds a resumption, of which the machine counts
  every read as a use of the whole. -/
  takenApart : Array (Ty × Syntax.Said) := #[]
  /-- A part of a name's value read, `x.f`: the binding, the value's type,
  which field, as it is written, and where. What it lets go of is seen once
  every part read of that name is known. -/
  partReads : Array (Nat × Ident × Ty × Nat × Ident × Option Syntax.Here) := #[]
  /-- Uses to check against the borrows once the types are known. -/
  uses : Array Use := #[]
  /-- Where a callable that uses a variable's value is written: from there
  on the value may go whenever the callable runs, so nothing that could
  look at the variable may still be callable. -/
  heldMoves : Array Use := #[]
  /-- The functions of each trait, in order. -/
  traits : Std.HashMap TyHead (List String) := {}
  methods : Std.HashMap TyHead MethodSig := {}
  impls : Array ImplDecl := #[]
  /-- The implementations of each trait, by the trait's name without its
  arguments: their places in `impls`. -/
  implsByBase : Std.HashMap TyHead (Array Nat) := {}
  /-- The same by the trait's name without its arguments and the type's head. -/
  implsByHead : Std.HashMap (TyHead × Traits.Head) (Array Nat) := {}
  /-- What fitting found of a trait at a type made of named types and tuples
  alone, while one group's bounds are settled: by the function, the trait,
  the type and arguments spelled, and what the function is given
  (`solveFitting`, `leavesFitting`). -/
  solvedFit : PMap (FnName × Syntax.TraitKey × List UInt64 × Traits.Givens Syntax.TraitKey) (Option Traits.Dict) := {}
  /-- How each type's values are destroyed, as found in a group: by the type
  as the solver has it and what the function is given. -/
  destroyFit : Std.HashMap (Traits.STy × Traits.Givens Syntax.TraitKey) (Option Traits.Dict) := {}
  leavesFit : PMap (FnName × Syntax.TraitKey × List UInt64) (List (Syntax.TraitKey × Nat × Ty × List Ty)) := {}
  /-- What the implementation whose function is being checked says of types
  made of its type parameters, `(..R): Registers<S>`: the trait at its
  arguments and the type, spelled, as this function names them. -/
  implConds : List (Syntax.TraitKey × TyKey) := []
  /-- What a trait leaves to the implementation for a type all known, by the
  trait, the name and the type spelled: found once in a function's check
  (`settleAssocs`), not again for each question that comes to it (a list of
  sixteen's each made of the rest's). -/
  assocMemo : Std.HashMap (TyHead × TyHead × TyKey) Ty := {}
  /-- The number of each type object numbered already (`internTy`), kept with
  it: a type all known stays so, so the same object is the same number. -/
  tyMemo : Std.HashMap USize (Ty × UInt64) := {}
  /-- Dictionaries made for a group's calls, by the object each was found as. -/
  dictShared : PMap USize (Traits.Dict × Elab.DictE) := {}
  /-- Each implementation fitted in this group's bounds, by the dictionary
  object found (`solveFittingNow`): what its type parameters are there, by
  their numbers (`ImplDecl.pvars`). (The object kept with them, so no other
  comes to be where it is.) -/
  fitParams : Std.HashMap USize (Traits.Dict × List (Nat × Ty)) := {}
  /-- Each elaborator's dictionary object of an implementation: those of
  its type parameters known where it was found, by name, written
  (`Elab.TraitInfo.dictTypes`). -/
  dictTypes : Std.HashMap USize (List (String × Syntax.TypeExpr)) := {}
  /-- A type a function's body reads from what a trait leaves to the
  implementation of one of its bounds, by its variable: which of those the
  function is given, the name, and what it is asked at where it takes
  types (`settleScheme`); written so in the body's types
  (`Syntax.projAtName`). -/
  projAt : Std.HashMap Nat (Nat × String × List Ty) := {}
  /-- The functions whose bodies a count of uses followed (`pathUses`), by
  their numbers, in the order followed, `0` (no name's) where one was not
  finished: what a group's check read of bodies besides its own. Each
  group's own (`checkGroupKept`): not put on the state after it. -/
  followed : Array Nat := #[]
  /-- Whether `pathUses` should record followed functions into `St.followed`
  (only needed by incremental `checkGroupKept`). -/
  trackFollowed : Bool := false
  /-- Each dictionary made in a group's bounds by what it is (its function
  and its parts, each one object): one object for each, however often it is
  found. -/
  dictByShape : Std.HashMap (FnName × List USize) Elab.DictE := {}
  /-- `leavesFit` by where the type and its arguments are, kept with them so
  that no other object comes to be there. -/
  leavesAt : PMap (FnName × Syntax.TraitKey × USize × List USize) (Ty × List Ty × List (Syntax.TraitKey × Nat × Ty × List Ty)) := {}
  /-- The implementations as `Traits.solve` sees them, in the same order. -/
  kimpls : Traits.ImplIndex Syntax.TraitKey := {}
  /-- The bounds of the scheme last instantiated, at that use. -/
  lastBounds : List (String × Ty) := []
  /-- Has some implementation a condition that is more than a trait of one
  of its head's arguments, or do two implementations of one trait for one
  type differ only in what the arguments have to be? Then which
  implementation meets a bound is found by fitting types, here, and not by
  `Traits.solve`. -/
  patterned : Bool := false
  /-- The same of its `sites`. -/
  lastSites : List Ty := []
  /-- Where the function being checked performs or handles an operation of
  an effect that has type parameters, or calls a function that does: the
  function, the call's number, which of the three (`op`, `handle`, `call`),
  the effect or the function called, and the types that say which instance. -/
  instSites : Array (FnName × Nat × Elab.SiteKind × Nat × List Ty) := #[]
  /-- The same once a function is done: for each, its places with where each
  one's types are among the function's `sites`; and those types, where they
  are known without knowing who calls the function. -/
  siteTable : List (FnName × List (Nat × Elab.SiteKind × Nat × Nat × Nat)) := []
  siteTypes : List (FnName × List (Option Syntax.TypeExpr)) := []
  /-- Bounds to meet once the types of the group being inferred are known. -/
  bounds : Array Bound := #[]
  groupUses : Array GroupUse := #[]
  /-- A function's own type parameters that bounds were needed of, each with
  the number it has for `Traits.solve`. -/
  rigidKeys : Store Rigid := {}
  /-- The number of each of `rigidKeys`. -/
  rigidAt : PMap Rigid Nat := {}
  /-- The numbers of the conditions said of a type made from type parameters
  (`Rigid.cond`), by the trait at its arguments and the type, of every
  owner. -/
  conditionsAt : Std.HashMap (Syntax.TraitKey × Syntax.TypeExpr) (List Nat) := {}
  /-- Where the statement being checked starts. -/
  at_ : Nat × Nat := (0, 0)
  /-- In a block an expression makes, before any statement in it written
  with a place: what a `let` there lets go is found with no place, as the
  elaborator finds it (`Elab.untraitStmts`). -/
  noPlace : Bool := false
  /-- Variables whose value is destroyed if its type turns out to have `Drop`:
  the place, the type, and where to report a failure. -/
  dropCands : Array (Elab.DropSite × Ty × Option Syntax.Here) := #[]
  /-- The functions that can be named only where `unsafe` is written, and
  whether what is being checked is in a block written `unsafe { .. }`. -/
  unsafeFns : Std.HashSet Nat := {}
  /-- A trait's functions declared `unsafe fn`, by their names. -/
  unsafeMethods : Std.HashSet TyHead := {}
  unsafeBlock : Bool := false
  dropSites : Array (Elab.DropSite × Nat) := #[]
  /-- Where the patterns being read are, and how many `_` they have had so
  far: a value a `_` lets go is destroyed, and is known to the elaborator by
  that place and number. None while patterns are read whose `_` are not
  counted the same way there. -/
  wildAt : Option (Nat × Nat) := none
  wildCount : Nat := 0
  /-- Whether the pattern being read is a `let`'s. -/
  wildLet : Bool := false
  /-- The names bound by the pattern of a `let`, by their bindings. -/
  letBinds : List Nat := []
  /-- Names of which parts were read before their type was known: where each
  would be destroyed if it stays whole, its type, the parts read, and where. -/
  lateKeeps : Array (Elab.DropSite × Ty × List (Ty × Nat) × Option Syntax.Here) := #[]
  /-- Types that have to have nothing to destroy, and what to say if one has. -/
  quiets : Array (Ty × Syntax.Said) := #[]
  /-- While a trait's functions are read: the types it leaves to
  implementations, and where one is asked at types, as `MethodSig.gats`. -/
  gatScope : List String := []
  /-- Reading what an implementation says one of its trait's types is: a type
  that names another trait's type of one of its parameters is kept as written
  (`Syntax.projMark`). -/
  projecting : List Nat := []
  /-- The items being checked are the program's own, after the library's: what
  is asked again with the program rewritten (a value of a type parameter kept
  in a variable) is asked only of these. -/
  ownItems : Bool := false
  /-- While an effect's operations are read: the traits written of each of its
  type parameters, by which `S::Out` is told apart where several traits leave
  an `Out`. -/
  paramTraits : List (String × TyHead × List TypeExpr) := []
  gatOccs : Array (String × List Ty × Nat) := #[]
  /-- A type a trait leaves at a lifetime, not yet known (`L::Item<'a>` where
  `L` is a type parameter): by its variable, the lifetimes it was asked at.
  It may hold whatever they borrow. -/
  gatHolds : Array (Nat × List Nat) := #[]
  /-- How many `Drop`s have been asked for, to name each. -/
  dropAsked : Nat := 0
  /-- What was refused, where only what can be found is asked (`lenient`). -/
  refusals : Array (Option Nat × Syntax.Said) := #[]
  /-- How each call's bounds are met, for the elaborator. -/
  dictTable : Array (Nat × List Elab.DictE) := #[]
  /-- The functions of copies of implementations for every type not yet
  checked, by the implementation's dictionary function: checked once
  something uses the implementation (`checkItems`, at a unit's end). -/
  pendingCopies : Array (FnName × FnDecl) := #[]
  methodCalls : Array (Nat × Nat) := #[]
  fnBounds : List (FnName × Nat) := []
  /-- The body of the function being checked, flat: what an `ExprId` the
  checker is given is a place of. What the checker reads that was not
  written (a block called where it is written, a receiver given otherwise) is
  added to it. -/
  body : Flat.Body := {}
  /-- The bodies of the functions declared so far, by the names they are
  checked by (an implementation's by `implFnName`): what an implementation's
  function is checked from, its declaration having none. -/
  fnBodies : Std.HashMap FnName Flat.Body := {}

/-- (One result made at each step, not a pair inside an `Except`. What fails
goes back to the state it began with, `try` as over `Except`: the whole state
is what is saved.) -/
abbrev M := EStateM Syntax.Said St

instance : EStateM.Backtrackable St St := ⟨id, fun _ saved => saved⟩

/-- `act` run from `s`: what it gives and the state after, or why it stopped. -/
@[inline] def M.runE {α : Type} (act : M α) (s : St) : Except Syntax.Said (α × St) :=
  match act.run s with
  | .ok a s => .ok (a, s)
  | .error e _ => .error e

/-- `act`, timed under `GLORIOUS_TRACE`; the state it is given is not held
while it runs (`Trace.clock`), so traced it is changed in place as untraced:
held, every array it grew was copied, and a traced compile took ten times
as long, the most where the state is largest. -/
def timedM {α : Type} (label : String) (act : M α) : M α := fun s =>
  let (t0, s) := Trace.clock s
  Trace.span label t0 (act.run s)

/-- `act`, or where it stops, `handle` with why, from the state it stopped
at: unlike `tryCatch`, the state it began with is not held while it runs
(`EStateM.Backtrackable`), so it is changed in place. For an action that
changes nothing before it can stop, the same. -/
@[inline] def tryKeep {α : Type} (act : M α) (handle : Syntax.Said → M α) : M α := fun s =>
  match act s with
  | .ok a s => .ok a s
  | .error e s => handle e s

/-- A message is what stops the checker, with nothing found. -/
instance : MonadExceptOf String M where
  throw msg := throwThe Syntax.Said { msg }
  tryCatch act handle := tryCatchThe Syntax.Said act fun e => handle e.render

/-- `msg`, said at `h`. -/
@[inline] def whyAt (h : Option Syntax.Here) (msg : String) : Syntax.Said := { msg, at_ := h }

/-- Stop, saying `msg` at `h`. -/
def throwAt {α : Type} (h : Option Syntax.Here) (msg : String) : M α := throwThe Syntax.Said { msg, at_ := h }

/-- `onError`, changing what the error says of itself too. -/
@[inline] def onSaid {α : Type} (act : M α) (f : Syntax.Said → Syntax.Said) : M α := fun s =>
  match act s with
  | .ok a s => .ok a s
  | .error e s => .error (f e) s

/-- Run `act`, and change an error it ends in with `f`. Unlike `try`, which
keeps the state from before to go back to, nothing holds that state while
`act` runs: so what `act` changes is changed in place, and not copied. -/
@[inline] def onError {α : Type} (act : M α) (f : String → String) : M α := fun s =>
  match act s with
  | .ok a s => .ok a s
  | .error e s => .error (e.map f) s

/-! ### The body being checked -/

open Flat in
/-- The expression at a place of the body being checked. -/
@[inline] def node (e : ExprId) : M FExpr := return (← get).body.expr e

/-- Nodes made in the body being checked. -/
def build {α : Type} (act : Flat.Build α) : M α :=
  modifyGet fun s =>
    let (a, b) := act.run s.body
    (a, { s with body := b })

open Flat in
def pushE (n : FExpr) : M ExprId := build (pushExpr n)

/-- What the checker writes, made a part of the body being checked. -/
def flatIn (e : Flat.Gen.Expr) : M Flat.ExprId := build e.run

/-- `act` checked with another body (a constant's), the one being checked
after as it was. -/
def withBody {α : Type} (b : Flat.Body) (act : M α) : M α := do
  -- (And what was found of receivers, which is by the body's nodes,
  -- `St.altFound`.)
  let (before, found) := ((← get).body, (← get).altFound)
  modify fun s => { s with body := b, altFound := {} }
  tryKeep (do
      let r ← act
      modify fun s => { s with body := before, altFound := found }
      pure r) fun e => do
    modify fun s => { s with body := before, altFound := found }
    throwThe Syntax.Said e

/-- The head the table names `x`, if it names one. -/
def St.head? (s : St) (x : String) : Option TyHead := (s.modules.names.ids[x]?).map (⟨x, ·⟩)

/-- The head the table names `x`, which it does: every name declared is in
it (`Driver.namesOf`); one it does not name is no name's. -/
def St.headOf (s : St) (x : String) : TyHead :=
  match s.modules.names.ids[x]? with
  | some i => ⟨x, i⟩
  | none => dbgTrace s!"compiler defect: `{x}` is not in the table of names" fun _ => ⟨x, 0⟩

/-- The implementations of a trait, by its name without arguments. -/
def implsOfBase (tr : TyHead) : M (List ImplDecl) := do
  let s ← get
  pure ((s.implsByBase.getD tr #[]).toList.filterMap fun i => s.impls[i]?)

/-- Those for types of this head. -/
def implsOfHead (tr : TyHead) (head : Traits.Head) : M (List ImplDecl) := do
  let s ← get
  pure ((s.implsByHead.getD (tr, head) #[]).toList.filterMap fun i => s.impls[i]?)

/-- Has a trait more than one implementation for types of this head? -/
def severalFor (tr : TyHead) : Option Traits.Head → M Bool
  | some head => do pure (((← get).implsByHead.getD (tr, head) #[]).size > 1)
  | none => pure false

instance {α : Type} : Inhabited (M α) := ⟨throw "checker: unreachable"⟩

def freshTy : M Ty := do
  -- (in one step: the state is not held twice, so the array is not copied)
  modifyGet fun s => (.var s.tys.size, { s with tys := s.tys.push none })

def freshRowVar : M Nat := do
  -- (in one step: the state is not held twice, so the array is not copied)
  modifyGet fun s => (s.rows.size, { s with rows := s.rows.push none })

def freshRow : M Row := do
  pure ⟨[], some (← freshRowVar)⟩

def freshCap : M Nat := do
  -- (in one step: the state is not held twice, so the array is not copied)
  modifyGet fun s => (s.caps.size, { s with caps := s.caps.push none, capOut := s.capOut.push #[] })

def freshBrand : M Nat := do
  modifyGet fun s => (s.brands, { s with brands := s.brands + 1 })

/-- The representative of a capture variable. -/
partial def findCap (c : Nat) : M Nat := do
  match (← get).caps.get? c with
  | some (some parent) => findCap parent
  | _ => pure c

/-- Of a capture made before the group being checked, what it was, kept to
be put back (`St.capUndo`). -/
def keepCap (c : Nat) : M Unit := do
  let s ← get
  if c < s.capsBase && !(s.capUndo.any (·.1 == c)) then
    modify fun s => { s with capUndo := s.capUndo.push (c, (s.caps.get? c).join, s.capOut.getD c #[]) }

def unifyCap (a b : Nat) : M Unit := do
  let ra ← findCap a
  let rb ← findCap b
  unless ra == rb do
    keepCap ra
    keepCap rb
    let s ← get
    -- A lifetime a function declares stays what it is: it can be what an
    -- unknown one turns out to be, but not another declared one.
    match s.rigidCaps.lookup ra, s.rigidCaps.lookup rb with
    | some x, some y =>
      throwThe Syntax.Said { msg := s!"lifetime `{x}` is not `{y}`: a reference that lasts for one is used where one that lasts for the other is wanted", kinds := [.lifetime] }
    -- (What the one that gives way captured is the other's from now on.)
    -- (Each array is taken out before the store is written, so that the
    -- store is the only holder of itself and is changed where it is.)
    | some _, none => modify fun s =>
        let moved := s.capOut.getD rb #[]
        let out := s.capOut.set! rb #[]
        { s with caps := s.caps.set! rb (some ra), capOut := out.modify ra (· ++ moved),
                 blockRoots := if s.blockRoots.contains rb then s.blockRoots.insert ra else s.blockRoots }
    | none, some _ => modify fun s =>
        let moved := s.capOut.getD ra #[]
        let out := s.capOut.set! ra #[]
        { s with caps := s.caps.set! ra (some rb), capOut := out.modify rb (· ++ moved),
                 blockRoots := if s.blockRoots.contains ra then s.blockRoots.insert rb else s.blockRoots }
    -- (Of two unknown, the newer gives way: a check that only joins what it
    -- made to what it began with changes nothing it began with but what the
    -- older captures, which only grows (`Check.jobOut`).)
    | none, none =>
      let (old, new) := if ra < rb then (ra, rb) else (rb, ra)
      modify fun s =>
        let moved := s.capOut.getD new #[]
        let out := s.capOut.set! new #[]
        { s with caps := s.caps.set! new (some old), capOut := out.modify old (· ++ moved),
                 blockRoots := if s.blockRoots.contains new then s.blockRoots.insert old else s.blockRoots }

def captures (cap : Nat) (what : Captured) (name : Option (Ident × Nat) := none) : M Unit := do
  let root ← findCap cap
  keepCap root
  modify fun s =>
    let at_ := s.capEdges.size
    { s with capEdges := s.capEdges.push (cap, what), capEdgeNames := s.capEdgeNames.push name,
             capOut := s.capOut.modify root (·.push at_) }

/-- What a capture variable captures: the edges made on any variable of its
class, in the order they were made. `root` stands for itself. -/
def edgesFrom (root : Nat) : M (Array (Nat × Captured)) := do
  let s ← get
  pure ((s.capOut.getD root #[]).filterMap fun i => s.capEdges.get? i)

/-- What a capture variable captures (`edgesFrom`), where its class is not
`seen` yet in this walk, which it is from now on; none where it is or where
it captures nothing. -/
def unseenEdges (cap : Nat) : M (Option (Array (Nat × Captured))) := do
  let root ← findCap cap
  let s ← get
  let out := s.capOut.getD root #[]
  if out.isEmpty || s.seen.contains root then return none
  let edges := out.filterMap fun i => s.capEdges.get? i
  modify fun s => { s with seen := s.seen.insert root }
  pure (some edges)

/-- A function of the library, which is checked once for every program. -/
def libraryOwner (owner : FnName) : Bool := owner.library

/-- The function the table names `x`, if it names one (`Syntax.Names`). -/
def St.fn? (s : St) (x : String) : Option FnName := s.modules.names.fn? x

/-- What a body names, as the head the table numbers it: by its number,
or (a name not numbered yet) its text; none of a local. -/
def St.headI? (s : St) : Ident → Option TyHead
  | .glob i => some ⟨s.modules.names.textOf i, i⟩
  | .text x => s.head? x
  | .loc _ => none

/-- The same, as a function. -/
def St.fnI? (s : St) (x : Ident) : Option FnName :=
  (s.headI? x).map fun h => ⟨h.name, h.id, ((s.modules.names.infos[h.id]?).map (·.library)).getD false⟩

/-- A numbered key's trait, by its head (`TraitKey.trait`). -/
def _root_.Glorious.Syntax.TraitKey.head (k : Syntax.TraitKey) : TyHead := ⟨k.base, k.trait⟩

/-- The effect `e`, where it is one. -/
def St.effectOf? (s : St) (e : String) : Option EffectDecl := (s.head? e).bind (s.effects[·]?)

/-- Does performing any operation of the effect `e` come back, once: is each
of its operations declared `[1, 1]`, so that whoever handles it resumes it?
(One with no quantity is `[0, 1]`, spec-freeze.md Δ19.) -/
def St.comesBack (s : St) (e : TyHead) : Bool := Id.run do
  let mut any := false
  for (_, op) in s.ops do
    if op.effect == e then
      unless op.must && op.result.isSome do return false
      any := true
  pure any

/-- What is asked of the parameters of the type or effect `t`. -/
def St.typeBoundsOf? (s : St) (t : String) : Option (List (TyHead × Nat)) := (s.head? t).bind (s.typeBounds[·]?)

/-- The functions of the trait `tr`, where it is one. -/
def St.traitFns? (s : St) (tr : String) : Option (List String) := (s.head? tr).bind (s.traits[·]?)

/-- Is `f` unsafe (`unsafe fn`)? -/
def St.unsafeFn (s : St) (f : String) : Bool := (s.head? f).any (s.unsafeFns.contains ·.id)

/-- How the body being read shows the name `x`: a declared one as the
table has it. -/
def shown (x : Ident) : M String := return (← get).body.shown x (← get).modules.names

/-- The text of what the program declares that a body names, by the
table: none of a local. -/
def St.global? (s : St) (x : Ident) : Option String := s.modules.names.global? x

/-- How the table names `text` in a body (`Names.ident`). -/
def St.ident (s : St) (text : String) : Ident := s.modules.names.ident text

/-- The function the table names `x`: every function a program writes, and
every implementation gives, is in it (`Driver.namesOf`). -/
def fnName (x : String) : M FnName := do
  match (← get).modules.names.fn? x with
  | some f => pure f
  | none => throw s!"`{x}` is not in the table of names; this is a compiler defect"

/-- The head the table names `n` (`Syntax.Names`): every type a program
declares, and every name its bodies name, is in it (`Driver.namesOf`). -/
def headOf (n : String) : M TyHead := do
  match (← get).modules.names.ids[n]? with
  | some i => pure ⟨n, i⟩
  | none => throw s!"`{n}` is not in the table of names; this is a compiler defect"

/-- Follow a type variable to what it stands for. -/
partial def find (t : Ty) : M Ty := do
  match t with
  | .var id =>
    match (← get).tys.get? id with
    | some (some t') => find t'
    | _ => pure t
  -- (A tuple's first and a rest that is known: the tuple; all but its last
  -- known and its last, the same.)
  | .con n [first, rest] =>
    if n == .builtin Syntax.consHead then
      match ← find rest with
      | .tuple more => pure (.tuple (first :: more))
      | _ => pure t
    else if n == .builtin Syntax.snocHead then
      match ← find first with
      | .tuple init => pure (.tuple (init ++ [rest]))
      | _ => pure t
    else pure t
  -- (A callable's arguments as many as a tuple has, once the tuple is known.)
  | .fn [.con n [whole]] r effs tail cap =>
    if n == .builtin Syntax.spreadParams then
      match ← find whole with
      | .tuple ps => pure (.fn ps r effs tail cap)
      | _ => pure t
    else pure t
  | _ => pure t

/-- The name of a type's head, through references. -/
def headName : Nat → Ty → M (Option String)
  | fuel + 1, t => do
    match ← find t with
    | .ref _ inner _ => headName fuel inner
    | .con n _ => pure (some n.name)
    | _ => pure none
  | 0, t => do
    match ← find t with
    | .con n _ => pure (some n.name)
    | _ => pure none

/-- Expand a row's tail as far as it is known. -/
partial def flattenRow (r : Row) : M Row := do
  match r.tail with
  | none => pure r
  | some id =>
    match (← get).rows.get? id with
    | some (some r') => do
      let rest ← flattenRow r'
      pure ⟨r.effs ++ rest.effs, rest.tail⟩
    | _ => pure r

/-- Two types written the same, once what is known of them is filled in:
by their numbers where both are decided (`Ty.node`). -/
partial def Ty.same (a b : Ty) : Bool :=
  if a.node != 0 && b.node != 0 then a.node == b.node else match a, b with
  | .var i, .var j => i == j
  | .rigid r, .rigid s => r == s
  | .con n as, .con m bs => n == m && as.length == bs.length && (as.zip bs).all fun (x, y) => x.same y
  | .tuple as, .tuple bs => as.length == bs.length && (as.zip bs).all fun (x, y) => x.same y
  | .fn ps r _ _ _, .fn qs s _ _ _ =>
    ps.length == qs.length && r.same s && (ps.zip qs).all fun (x, y) => x.same y
  | .ref h x _, .ref g y _ => h.same g && x.same y
  | _, _ => false

/-- The head of a lifetime's mark, `'`: how a reference that is a lifetime
borrows (`Ty.life`). -/
def lifeHead : TyHead := .builtin "'"

/-- What a named type is made with, as an implementation is for one: a
declared type, or a tuple of one or more as its first and the rest
(`Syntax.consHead`). -/
def TyHead.implHead (n : TyHead) : Traits.Head :=
  if n == .builtin Syntax.consHead then .cons else .named n.name

/-- A decided type as the table has it (`Ty.node`): its head's and parts'
numbers. -/
def Ty.asNode : Ty → Option Syntax.Node
  | .con h args => some (.con h.id (args.map (·.node)).toArray)
  | .tuple args => some (.tuple (args.map (·.node)).toArray)
  | .fn ps r _ _ _ => some (.fn (ps.map (·.node)).toArray r.node)
  | .ref (.con h []) t _ => some (.ref (h.id == 2) t.node)
  | .rigid (.param name owner) => some (.param name owner.id)
  | .rigid (.cond owner key ty) => some (.cond owner.id key.id ty)
  | _ => none

/-- The number of a type (`Syntax.Node.id`), which the table
(`Syntax.Names.nodes`) has once this is done. -/
def internNode (n : Syntax.Node) : M UInt64 := do
  let id := n.id
  unless (← get).tyIds.map.contains id do
    modify fun s => { s with tyIds := { map := s.tyIds.map.insert id n } }
  pure id

/-- A type and each part of it that is decided, entered in the table
(`internNode`): what the checker keeps of a program refers to them. -/
partial def registerTy (t : Ty) : M Unit := do
  if t.node != 0 then
    if (← get).tyIds.map.contains t.node then return
    if let some n := t.asNode then discard <| internNode n
  for p in t.parts do registerTy p

/-- The key with its number in the table (`Syntax.Names.numberKey`): of the
trait, which and its arguments, where each has one. -/
def numberKey (k : Syntax.TraitKey) : M Syntax.TraitKey := do
  if k.id < Syntax.TraitKey.writtenFrom then return k
  let s ← get
  let (t, k) := ({ s.modules.names with nodes := s.tyIds.map } : Syntax.Names).numberKey k
  set { s with tyIds := { map := t.nodes } }
  pure k

/-- The trait itself, at no arguments, numbered. -/
def plainKey (base : String) : M Syntax.TraitKey := numberKey (.of base)

/-- The named type's head an implementation's is (`TyHead.implHead`'s
other way). -/
def headOfImpl : Traits.Head → M TyHead
  | .named n => headOf n
  | .cons => pure (.builtin Syntax.consHead)
  | h => headOf h.spell

/-- What a type is made with, as an implementation is for one, and its
arguments: a declared type's own; a tuple and its parts; a function, what
it is given and then what it gives; a reference and what it is to. A type
the function is generic in has none: no implementation is for it. -/
def Ty.head : Ty → Option (Traits.Head × List Ty)
  | .con n args => some (n.implHead, args)
  | .tuple parts => some (.tuple parts.length, parts)
  | .fn ps r _ _ _ => some (.fn ps.length, ps ++ [r])
  | .ref (.con (.uniqH _) []) t _ => some (.ref true, [t])
  | .ref _ t _ => some (.ref false, [t])
  | .rigid _ | .var _ => none

/-- The head a type has as the implementations of a trait are for, and its
arguments: `Ty.head`, but a tuple of one or more that has none of the
trait for its length is its first and the tuple of the rest
(`Traits.consHead`), where the trait has one for `(H, ..R)`. -/
def headFor (tr : TyHead) (t : Ty) : M (Option (Traits.Head × List Ty)) := do
  let s ← get
  let none_ := fun (h : Traits.Head) => (s.implsByHead.getD (tr, h) #[]).isEmpty
  match t with
  | .tuple (first :: rest) =>
    if none_ (.tuple (rest.length + 1)) && !none_ .cons then
      pure (some (.cons, [first, .tuple rest]))
    else pure t.head
  -- (A function, where the trait has one for every number of arguments.)
  | .fn ps r _ _ _ =>
    if none_ (.fn ps.length) && !none_ .anyFn then
      pure (some (.anyFn, [.tuple ps, r]))
    else pure t.head
  | _ => pure t.head

/-- A type written with a list of a tuple's types beside one written out:
the parts to match pairwise. `(H, ..R)` (`Syntax.consHead`) and a tuple of
one or more, `H` with its first and `R` with the rest; `(..G, X)`
(`Syntax.snocHead`), `G` with all but its last; `fn(..P) -> R`
(`Syntax.spreadParams`) and a function, `P` with the tuple of what it is
given. Either way round. -/
def Ty.listView (a b : Ty) : Option (List Ty × List Ty) :=
  let one := fun (a b : Ty) => match a, b with
    | .con n [h, r], .tuple (x :: xs) =>
      if n == .builtin Syntax.consHead then some ([h, r], [x, .tuple xs])
      else if n == .builtin Syntax.snocHead then some ([h, r], [.tuple (x :: xs).dropLast, (x :: xs).getLast (by simp)])
      else none
    | .fn [.con n [p]] r _ _ _, .fn qs s _ _ _ =>
      if n == .builtin Syntax.spreadParams then some ([p, r], [.tuple qs, s]) else none
    | _, _ => none
  match one a b with
  | some v => some v
  | none => (one b a).map fun (x, y) => (y, x)

mutual

/-- Does a pattern fit a type: is there something for each of the pattern's
own variables (`vars`) to be that makes the two the same? Every other
variable, in either, is only itself. What each variable is, is added to
`found`. -/
partial def Ty.fits (vars : List Nat) (pattern term : Ty) (found : List (Nat × Ty)) :
    Option (List (Nat × Ty)) :=
  match Ty.listView pattern term with
  | some (ps, ts) => Ty.fitsAll vars ps ts found
  | none =>
  match pattern, term with
  | .var v, t =>
    if vars.contains v then
      match found.lookup v with
      | some was => if was.same t then some found else none
      | none => some ((v, t) :: found)
    else match t with
      | .var w => if v == w then some found else none
      | _ => none
  | .rigid r, .rigid s => if r == s then some found else none
  | .con n as, .con m bs => if n == m && as.length == bs.length then Ty.fitsAll vars as bs found else none
  | .tuple as, .tuple bs => if as.length == bs.length then Ty.fitsAll vars as bs found else none
  | .fn ps r _ _ _, .fn qs s _ _ _ =>
    if ps.length == qs.length then Ty.fitsAll vars (r :: ps) (s :: qs) found else none
  -- (`&` and `&mut` are two.)
  | .ref h x _, .ref k y _ => (Ty.fits vars h k found).bind (Ty.fits vars x y)
  | _, _ => none

partial def Ty.fitsAll (vars : List Nat) (patterns terms : List Ty) (found : List (Nat × Ty)) :
    Option (List (Nat × Ty)) :=
  match patterns, terms with
  | [], [] => some found
  | p :: ps, t :: ts => (Ty.fits vars p t found).bind (Ty.fitsAll vars ps ts)
  | _, _ => none

end

mutual

/-- Can two types be made the same by what their variables are? What each
would have to be is added to `found`. (Used of two implementations' heads,
to see whether some type could be both's.) -/
partial def Ty.meets (a b : Ty) (found : List (Nat × Ty)) : Option (List (Nat × Ty)) :=
  let rec walk (t : Ty) (fuel : Nat) : Ty :=
    match fuel, t with
    | fuel + 1, .var v => match found.lookup v with
      | some u => walk u fuel
      | none => t
    | _, t => t
  match Ty.listView (walk a 64) (walk b 64) with
  | some (xs, ys) => Ty.meetAll xs ys found
  | none =>
  match walk a 64, walk b 64 with
  | .var v, .var w => if v == w then some found else some ((v, .var w) :: found)
  | .var v, t => some ((v, t) :: found)
  | t, .var w => some ((w, t) :: found)
  | .rigid r, .rigid s => if r == s then some found else none
  | .con n as, .con m bs => if n == m && as.length == bs.length then Ty.meetAll as bs found else none
  | .tuple as, .tuple bs => if as.length == bs.length then Ty.meetAll as bs found else none
  | .fn ps r _ _ _, .fn qs s _ _ _ =>
    if ps.length == qs.length then Ty.meetAll (r :: ps) (s :: qs) found else none
  | .ref h x _, .ref k y _ => (Ty.meets h k found).bind (Ty.meets x y)
  | _, _ => none

partial def Ty.meetAll (as bs : List Ty) (found : List (Nat × Ty)) : Option (List (Nat × Ty)) :=
  match as, bs with
  | [], [] => some found
  | a :: as, b :: bs => (Ty.meets a b found).bind (Ty.meetAll as bs)
  | _, _ => none

end

/-- Is everything in a type known: no variable, and no type parameter of the
function it is in? -/
partial def Ty.ground : Ty → Bool
  | .var _ | .rigid _ => false
  | .con n args => n != lifeHead && args.all Ty.ground
  | .tuple args => args.all Ty.ground
  | .fn ps r _ _ _ => r.ground && ps.all Ty.ground
  | .ref _ t _ => t.ground

/-- The unknowns a type mentions. -/
partial def Ty.vars : Ty → List Nat
  | .con _ args | .tuple args => args.flatMap Ty.vars
  | .fn ps r _ _ _ => (r :: ps).flatMap Ty.vars
  | .ref h x _ => h.vars ++ x.vars
  | .rigid _ => []
  | .var v => [v]

/-- Of a function's type, the parameters whose value it can only give on,
whole, to a callable it is given, and that callable: the place of each, the
callee's first, `(j, i)`. The parameter is of a type `S` the function is
generic in that it may not copy (`dups`), mentioned only there and as the one
parameter of that callable, `match(subject: S, arms: fn(S) -> R)`: it has no
other value of `S` to give the callable, and nothing else to put it in, so
the callable runs with the value given and nothing else holds it. What the
value borrows is then held, while the callable runs, by what the callable's
clause binds of it, and by nothing outside. -/
def handedOver (sch : Scheme) : List (Nat × Nat) :=
  match sch.ty with
  | .fn ps r _ _ _ =>
    let all := sch.ty.vars
    ps.zipIdx.filterMap fun (p, j) => match p with
      | .var v =>
        if sch.tvars.contains v && (all.filter (· == v)).length == 2 && !(r.vars.contains v)
            && !(sch.dups.any fun (t, _) => t.vars.contains v) then
          ps.zipIdx.findSome? fun (q, i) => match q with
            | .fn [.var w] _ _ _ _ => if w == v && i != j then some (j + 1, i + 1) else none
            | _ => none
        else none
      | _ => none
  | _ => []

/-- The type parameters of a function a type mentions, by name. -/
partial def Ty.rigidNames : Ty → List Rigid
  | .con _ args | .tuple args => args.flatMap Ty.rigidNames
  | .fn ps r _ _ _ => (r :: ps).flatMap Ty.rigidNames
  | .ref h x _ => h.rigidNames ++ x.rigidNames
  | .rigid r => [r]
  | .var _ => []

/-- A type with each of those that `named` says a variable in its place. -/
partial def Ty.openRigids (named : List (Rigid × Ty)) : Ty → Ty
  | .con n args => .con n (args.map (Ty.openRigids named))
  | .tuple args => .tuple (args.map (Ty.openRigids named))
  | .fn ps r effs tail cap => .fn (ps.map (Ty.openRigids named)) (r.openRigids named) effs tail cap
  | .ref h x cap => .ref (h.openRigids named) (x.openRigids named) cap
  | .rigid r => (named.lookup r).getD (.rigid r)
  | .var v => .var v

/-- Could a pattern come to fit a type, once what is not yet known of the
type is, and whatever a function's own type parameters in it are? Yes
unless the two are made with different names somewhere. -/
partial def Ty.mayFit (pattern term : Ty) : Bool :=
  match Ty.listView pattern term with
  | some (ps, ts) => ps.length == ts.length && (ps.zip ts).all fun (x, y) => x.mayFit y
  | none =>
  match pattern, term with
  | .var _, _ => true
  | _, .var _ => true
  | .rigid _, _ | _, .rigid _ => true
  | .con n as, .con m bs =>
    (m == lifeHead && bs.isEmpty) || (n == lifeHead && as.isEmpty)
      || (n == m && as.length == bs.length && (as.zip bs).all fun (x, y) => x.mayFit y)
  | _, .con m [] => m == lifeHead
  | .con n [], _ => n == lifeHead
  | .tuple as, .tuple bs => as.length == bs.length && (as.zip bs).all fun (x, y) => x.mayFit y
  | .fn ps r _ _ _, .fn qs s _ _ _ =>
    ps.length == qs.length && r.mayFit s && (ps.zip qs).all fun (x, y) => x.mayFit y
  | .ref h x _, .ref k y _ => h.mayFit k && x.mayFit y
  | _, _ => false

/-- A type as it would be written, if nothing in it is unknown or a type
parameter: the instance of an effect it names can then be an effect of its
own. -/
partial def Ty.written : Ty → Option Syntax.TypeExpr
  | .var _ | .rigid _ => none
  | .con n args =>
    if n == lifeHead then none
    else (args.mapM Ty.written).map (Syntax.TypeExpr.name n.name)
  | .tuple args => (args.mapM Ty.written).map .tuple
  | .fn ps r _ _ _ => do pure (.fn (← ps.mapM Ty.written) (← r.written))
  | .ref how t _ =>
    match how with
    | .con (.uniqH _) [] => t.written.map (.ref true · none)
    | _ => t.written.map (.ref false · none)

/-- A type as `Ty.written` has it, a type parameter of the function
`TypeExpr.param` and one it was found general in `TypeExpr.general`; each
variable that is a type read from the implementation of one of the
function's bounds (`projs`, `St.projAt`) `TypeExpr.proj`: what the
elaborator's `let`s are of (`St.bodyTys`). -/
partial def Ty.writtenRigid (projs : Std.HashMap Nat (Nat × String × List Ty) := {}) : Ty → Option Syntax.TypeExpr
  | .var n => match projs[n]? with
    | some (j, x, asked) => do pure (.proj j x (← asked.mapM (Ty.writtenRigid projs)))
    | none => some (.general n)
  | .rigid (.param name _) => some (.param name)
  | .rigid _ => none
  -- (A lifetime as itself: what Core's types make of one.)
  | .con n args =>
    if n == lifeHead then some (.lifetime "'")
    else (args.mapM (Ty.writtenRigid projs)).map (Syntax.TypeExpr.name n.name)
  | .tuple args => (args.mapM (Ty.writtenRigid projs)).map .tuple
  -- (With what it performs, each effect at its arguments; and where more
  -- is not known, the code around's, `performsOpen`.)
  | .fn ps r effs tail _ => do
    let effs ← effs.mapM fun (e, args) => do pure (e.name, ← args.mapM (Ty.writtenRigid projs))
    let r ← r.writtenRigid projs
    pure (.fn (← ps.mapM (Ty.writtenRigid projs)) (if tail.isSome then .performsOpen r effs else .performs r effs))
  | .ref how t _ =>
    match how with
    | .con (.uniqH _) [] => (t.writtenRigid projs).map (.ref true · none)
    | _ => (t.writtenRigid projs).map (.ref false · none)

/-- A row with each instance of an effect once (of types filled in). -/
def dedupe (effs : List (TyHead × List Ty)) : List (TyHead × List Ty) :=
  effs.foldl (fun acc e =>
    if acc.any (fun o => o.1 == e.1 && o.2.length == e.2.length && (o.2.zip e.2).all fun (x, y) => x.same y)
    then acc else acc ++ [e]) []

mutual

/-- Replace every known variable in a type. -/
partial def zonk (t : Ty) : M Ty := do
  match ← find t with
  | .fn ps r effs tail cap => do
    let row ← zonkRow ⟨effs, tail⟩
    pure (.fn (← ps.mapM zonk) (← zonk r) row.effs row.tail (← findCap cap))
  | t => t.mapM zonk (cap := findCap)

partial def zonkRow (r : Row) : M Row := do
  let r ← flattenRow r
  let effs ← r.effs.mapM fun (n, args) => do
    pure (n, ← args.mapM zonk)
  pure ⟨dedupe effs, r.tail⟩

end

/-! ## Printing -/

/-- A function's own type parameter is stored with a mark and its owner; show
only the name as written. (And a name the compiler gave a program's
declaration of its own, `Z%0`, as written: `Syntax.shownFnName`.) -/
def bareName (n : String) : String :=
  let base := (n.splitOn "@").headD n
  if base.startsWith "'" then (base.drop 1).toString else Syntax.shownFnName base

/-- The whole number a type of the prelude stands for, if it is one of those:
`B1<B0<B1<Z>>>` is five. -/
partial def numberOf : Ty → Option Nat
  | .con (.zH _) [] => some 0
  | .con (.b0H _) [n] => (numberOf n).map (2 * ·)
  | .con (.b1H _) [n] => (numberOf n).map (2 * · + 1)
  | _ => none

mutual

partial def showTy : Ty → String
  | .var _ => "_"
  | .rigid r => if r.shown == Syntax.neverParam then "!" else r.shown
  | .con n [] => if bareName n.name == Syntax.neverParam then "!" else if n == .builtin "Z" then "0" else bareName n.name
  | .con n args =>
    -- (A length is shown as the number, and an array with one as written.)
    match numberOf (.con n args), n.name, args with
    | some k, _, _ => toString k
    | none, "Fixed", [element, length] => s!"[{showTy element}; {showTy length}]"
    -- (Borrowed text and elements as Rust writes them: `&str`, `&[T]`.)
    | none, "StrRef", [_] => "&str"
    | none, "SliceRef", [_, element] => s!"&[{showTy element}]"
    | none, "SliceMut", [_, element] => s!"&mut [{showTy element}]"
    -- (Several rows together, as written: `{| e, <I as Iterator>::Effects}`.)
    | none, "%union", parts => "{| " ++ ", ".intercalate (parts.map showTy) ++ "}"
    | none, _, _ => s!"{bareName n.name}<{", ".intercalate (args.map showTy)}>"
  | .tuple [one] => s!"({showTy one},)"
  | .tuple args => s!"({", ".intercalate (args.map showTy)})"
  | .fn ps r effs _ _ =>
    let sig := s!"fn({", ".intercalate (ps.map showTy)}) -> {showTy r}"
    if effs.isEmpty then sig else s!"{sig} / {showEffs effs}"
  | .ref (.con (.uniqH _) []) t _ => s!"&mut {showTy t}"
  | .ref (.con (.lifeH _) []) _ _ => "'_"
  | .ref _ t _ => s!"&{showTy t}"

partial def showEffs (effs : List (TyHead × List Ty)) : String :=
  let one := fun (e : TyHead × List Ty) =>
    if e.2.isEmpty then e.1.name else s!"{e.1}<{", ".intercalate (e.2.map showTy)}>"
  "{" ++ ", ".intercalate (effs.map one) ++ "}"

end

/-! ## Free variables, substitution, generalisation -/

mutual

partial def freeTys : Ty → List Nat
  | .var id => [id]
  | .rigid _ => []
  | .con _ args | .tuple args => args.flatMap freeTys
  | .fn ps r effs _ _ =>
    ps.flatMap freeTys ++ freeTys r ++ effs.flatMap (fun e => e.2.flatMap freeTys)
  | .ref how t _ => freeTys how ++ freeTys t

partial def freeRows : Ty → List Nat
  | .var _ | .rigid _ => []
  | .con _ args | .tuple args => args.flatMap freeRows
  | .fn ps r effs tail _ =>
    ps.flatMap freeRows ++ freeRows r ++ effs.flatMap (fun e => e.2.flatMap freeRows)
      ++ tail.toList
  | .ref _ t _ => freeRows t

end

partial def freeCaps : Ty → List Nat
  | .var _ | .rigid _ => []
  | .con _ args | .tuple args => args.flatMap freeCaps
  | .fn ps r effs _ cap =>
    cap :: (ps.flatMap freeCaps ++ freeCaps r ++ effs.flatMap (fun e => e.2.flatMap freeCaps))
  | .ref _ t cap => cap :: freeCaps t

/-- Replace variables: type variables by types, row and capture variables by
variables of their own kind. -/
partial def subst (tm : List (Nat × Ty)) (rm cm : List (Nat × Nat)) : Ty → Ty
  | .var id => (tm.lookup id).getD (.var id)
  | t =>
    let row := fun (id : Nat) => (rm.lookup id).getD id
    let cap := fun (c : Nat) => (cm.lookup c).getD c
    Id.run (t.mapM (pure ∘ subst tm rm cm) (pure ∘ Option.map row) (pure ∘ cap))

/-- Replace row variables by rows: a declared type's row parameter by what
its argument there performs (`Ty.rowArg`). -/
partial def substRows (rm : List (Nat × Row)) : Ty → Ty
  | .fn ps r effs tail cap =>
    let ps := ps.map (substRows rm)
    let r := substRows rm r
    let effs := effs.map fun (e, args) => (e, args.map (substRows rm))
    match tail.bind (fun k => rm.lookup k) with
    | some row => .fn ps r (dedupe (effs ++ row.effs)) row.tail cap
    | none => .fn ps r effs tail cap
  | t => Id.run (t.mapM (pure ∘ substRows rm))

/-- A constructor's field types in a value of its type applied to `args`,
which are types and, where the type has lifetime parameters, lifetimes, and
where it has row parameters, rows (`Ty.rowArg`). A row not yet known is
left the declaration's own: `fieldsAtM` finds it. -/
def CtorSig.fieldsAt (sig : CtorSig) (args : List Ty) : List Ty :=
  if sig.cvars.isEmpty && sig.rvars.isEmpty then sig.fields.map (subst (sig.tvars.zip args) [] [])
  else
    let paired := (args.zipIdx.map fun (a, j) => ((sig.kinds.getD j false, sig.rows.getD j false), a))
    let types := paired.filterMap fun ((life, row), a) => if life || row then none else some a
    let caps := (paired.filter (·.1.1)).map fun (_, a) =>
      match a with
      | .ref _ _ cap => some cap
      | _ => none
    let cm := (sig.cvars.zip caps).filterMap fun (c, cap) => cap.map fun cap => (c, cap)
    let rows := (paired.filter (·.1.2)).map fun (_, a) =>
      match a with
      | .fn [] _ effs tail _ => some (⟨effs, tail⟩ : Row)
      | _ => none
    let rm := (sig.rvars.zip rows).filterMap fun (k, row) => row.map (k, ·)
    sig.fields.map (substRows rm ∘ subst (sig.tvars.zip types) [] cm)

/-- The same, with each row argument found: one still unknown is made a
row of its own, so that no field is left with the declaration's. -/
def CtorSig.fieldsAtM (sig : CtorSig) (args : List Ty) : M (List Ty) := do
  if sig.rvars.isEmpty then return sig.fieldsAt args
  let args ← args.zipIdx.mapM fun (a, j) => do
    unless sig.rows.getD j false do return a
    match ← find a with
    | .var id =>
      let carrier := Ty.rowArg ⟨[], some (← freshRowVar)⟩ (← freshCap)
      modify fun s => { s with tys := s.tys.set! id (some carrier) }
      pure carrier
    | t => pure t
  pure (sig.fieldsAt args)

/-- Arguments for an effect, all new: a type for each type parameter, a
lifetime for each lifetime. -/
def EffectDecl.fresh (d : EffectDecl) : M (List Ty) := do
  (d.tvars.zip (d.lifetimes ++ d.tvars.map fun _ => false)).mapM fun (_, life) => do
    if life then pure (Ty.life (← freshCap)) else freshTy

/-- What a type a trait leaves at types is, `said` with what it takes,
`takes`, as `asked`: types for its type parameters, and for a lifetime the
lifetime asked. `own` is the implementation's own type parameters. -/
def gatAt (own : List (Nat × Ty)) (takes : List (Bool × Nat)) (asked : List Ty) (said : Ty) : Ty :=
  let pairs := takes.zip asked
  let tm := pairs.filterMap fun ((life, id), t) => if life then none else some (id, t)
  let cm := pairs.filterMap fun ((life, id), t) =>
    match life, t with
    | true, .ref _ _ c => some (id, c)
    | _, _ => none
  subst (own ++ tm) [] cm said

/-- A type with each `Syntax.projMark` in it a new variable, asked of its
trait for the type it names: what an implementation says one of its trait's
types is, at one use of it. -/
partial def unproject : Ty → M Ty
  | .con n args => do
    if n == .builtin Syntax.projMark then
      match args with
      | [self, .con tr [], .con name []] =>
        let self ← unproject self
        let a ← freshTy
        modify fun s => { s with assocUses := s.assocUses.push (tr, self, name, a, s.owner, s.pos) }
        pure a
      | _ => pure (.con n args)
    else pure (.con n (← args.mapM unproject))
  | t => t.mapM unproject

/-- A type with every capture variable replaced by a new one. -/
def freshenCaps (t : Ty) : M Ty := do
  let t ← zonk t
  let cm ← (freeCaps t).eraseDups.mapM fun c => do pure (c, ← freshCap)
  pure (subst [] [] cm t)

def instantiate (s : Scheme) (via : Option String := none) (fixed : List (Nat × Ty) := []) :
    M Ty := do
  -- (`fixed`: the type parameters the call wrote types for.)
  let tm ← s.tvars.mapM fun id => do
    match fixed.lookup id with
    | some t => pure (id, t)
    | none => pure (id, ← freshTy)
  modify fun st => { st with lastInst := tm }
  let rm ← s.rvars.mapM fun id => do
    pure (id, ← freshRowVar)
  if (← get).anyMust then
    modify fun st => { st with instRows := rm.map (·.2) ++ st.instRows }
  let cm ← s.cvars.mapM fun id => do
    pure (id, ← freshCap)
  for (cap, what) in s.edges do
    captures ((cm.lookup cap).getD cap) (match what with
      | .ty t => .ty (subst tm rm cm t)
      | .brand b => .brand b
      | .once => .once
      | .must => .must
      | .loan l => .loan l
      | .touch b w => .touch b w
      | .inner l => .inner l)
  let pos := (← get).pos
  for (t, why) in s.drops do
    let why := match via with
      | some f => whyAt pos s!"`{f}` may leave what it is given unused"
      | none => why
    modify fun st => { st with drops := st.drops.push (subst tm rm cm t, why) }
  for (t, why) in s.stays do
    let why := match via with
      | some f => whyAt pos s!"`{f}` holds a value that has to be used while it calls what it is given"
      | none => why
    modify fun st => { st with stays := st.stays.push (subst tm rm cm t, why) }
  for (t, why) in s.statics do
    modify fun st => { st with statics := st.statics.push (subst tm rm cm t, why.at pos) }
  for (t, why) in s.quiets do
    modify fun st => { st with quiets := st.quiets.push (subst tm rm cm t, why.at pos) }
  for (t, why) in s.dups do
    -- At a use, the reason is the function's need rather than its inner detail.
    let why := match via with
      | some f => { whyAt pos s!"`{f}` may use what it is given more than once" with kinds := why.kinds.filter (· == .copies) }
      | none => why
    modify fun st => { st with dups := st.dups.push (subst tm rm cm t, why) }
  modify fun st => { st with lastBounds := s.bounds.map fun (tr, t) => (tr, subst tm rm cm t)
                             lastSites := s.sites.map (subst tm rm cm) }
  for (cap, lifetimes) in s.ranked do
    let here := ((cm.lookup cap).getD cap, lifetimes.map fun (q, name) => ((cm.lookup q).getD q, name))
    modify fun st => { st with ranked := here :: st.ranked }
  for (tr, subject, name, a) in s.assocs do
    let use := (tr, subst tm rm cm subject, name, subst tm rm cm a)
    modify fun st =>
      { st with assocUses := st.assocUses.push (use.1, use.2.1, use.2.2.1, use.2.2.2, st.owner, st.pos) }
  for (callee, amb) in s.incls do
    if let (.fn _ _ effs tail _, .fn _ _ effs' tail' _) := (subst tm rm cm callee, subst tm rm cm amb) then
      let what := match via with
        | some f => s!"`{f}`"
        | none => "this"
      modify fun st => { st with rowIncl := st.rowIncl.push (⟨effs, tail⟩, ⟨effs', tail'⟩, whyAt st.pos what) }
  pure (subst tm rm cm s.ty)

/-- Replace a function's own type parameters, which stood for themselves while
its body was checked, by variables. -/
partial def openParams (seen : List (Rigid × Ty)) : Ty → M (Ty × List (Rigid × Ty))
  | .var id => pure (.var id, seen)
  | .rigid r =>
    match seen.lookup r with
    | some t => pure (t, seen)
    | none => do
      let t ← freshTy
      pure (t, (r, t) :: seen)
  | .con n args => do
    let (args, seen) ← openAll seen args
    pure (.con n args, seen)
  | .tuple args => do
    let (args, seen) ← openAll seen args
    pure (.tuple args, seen)
  | .fn ps r effs tail cap => do
    let (ps, seen) ← openAll seen ps
    let (r, seen) ← openParams seen r
    let mut seen := seen
    let mut effs' : Array (TyHead × List Ty) := #[]
    for (n, args) in effs do
      let (args, s) ← openAll seen args
      seen := s
      effs' := effs'.push (n, args)
    pure (.fn ps r effs'.toList tail cap, seen)
  | .ref how t cap => do
    let (t, seen) ← openParams seen t
    pure (.ref how t cap, seen)
where
  openAll (seen : List (Rigid × Ty)) (ts : List Ty) : M (List Ty × List (Rigid × Ty)) := do
    let mut seen := seen
    let mut out : Array Ty := #[]
    for t in ts do
      let (t, s) ← openParams seen t
      seen := s
      out := out.push t
    pure (out.toList, seen)

/-- Whether a lifetime holds nothing a caller could see of `root`'s: none the
type has, none written or fixed, and all it holds, through other lifetimes,
the same or `root` itself (what `transmute` gives, a borrow of nothing in
particular; or a borrow of what holds it). -/
partial def capHoldsNothing (typeCaps fixed : Std.HashSet Nat) (fuel : Nat) (c : Nat) (root : Nat) : M Bool := do
  match fuel with
  | 0 => pure false
  | fuel + 1 =>
    let r ← findCap c
    -- (What holds what holds it holds nothing more.)
    if r == root then return true
    let s ← get
    if typeCaps.contains r || fixed.contains r || s.rigidCaps.any (·.1 == r) then return false
    for i in s.capOut.getD r #[] do
      match s.capEdges.get? i with
      | some (_, .ty target) =>
        let target ← zonk target
        unless (freeTys target).isEmpty do return false
        for c' in freeCaps target do
          unless ← capHoldsNothing typeCaps fixed fuel c' root do return false
      -- (That it is a borrow, which what it is of says; a borrow made while
      -- it runs, its own.)
      | some (_, .loan _) | some (_, .inner _) => pure ()
      | some _ => return false
      | none => pure ()
    pure true

/-- Generalise every variable of a type that nothing else depends on: not a
declaration's inferred type, and not any of the types in `keep`. The capture
variables generalised are those of the type and those they capture in turn,
together with what each captures. -/
def generalize (t : Ty) (keep : List Ty := []) (top : Bool := true) : M Scheme := do
  -- A function's own type parameters become variables only once the whole
  -- function is done; inside it they stay fixed.
  let t ← if top then (·.1) <$> openParams [] (← zonk t) else pure t
  let t ← zonk t
  let s ← get
  -- (Sets, and nothing appended to a list: what declarations fix is as much
  -- as the program and its library declare, and this runs for every
  -- function and every callable written in one.)
  let mut fixedTys : Std.HashSet Nat := {}
  let mut fixedRows : Std.HashSet Nat := {}
  let mut fixedCaps : Std.HashSet Nat := {}
  for id in s.monoCaps do
    fixedCaps := fixedCaps.insert (← findCap id)
  -- A local callable is used at one type where a trait is needed of it: the
  -- evidence is found for the function it is written in, once.
  let bounded := if top then [] else s.bounds.toList.map (·.ty)
  for m in keep ++ bounded do
    let m ← zonk m
    fixedTys := (freeTys m).foldl (·.insert ·) fixedTys
    fixedRows := (freeRows m).foldl (·.insert ·) fixedRows
    fixedCaps := (freeCaps m).foldl (·.insert ·) fixedCaps
  -- What must be free to use more than once is part of the function's
  -- contract, so the capture variables it mentions are generalised too.
  let mut dups : Array (Ty × Syntax.Said) := #[]
  for (d, why) in s.dups do
    dups := dups.push (← zonk d, why)
  let mut drops : Array (Ty × Syntax.Said) := #[]
  for (d, why) in s.drops do
    drops := drops.push (← zonk d, why)
  let mut stays : Array (Ty × Syntax.Said) := #[]
  for (d, why) in s.stays do
    stays := stays.push (← zonk d, why)
  let mut statics : Array (Ty × Syntax.Said) := #[]
  for (d, why) in s.statics do
    statics := statics.push (← zonk d, why)
-- Capture variables reachable from the type through what they capture,
  -- and what each captures: found from the type outwards, not by going
  -- through every edge of the program.
  --
  -- What is needed of a type is part of the function's contract only where
  -- it is about something whoever uses the function decides: one of the
  -- type variables the function is general in, or something its type
  -- holds. The capture variables such a need mentions are then the
  -- function's too. A need about what the function made for itself was
  -- settled when the function was checked: passed on, every use of the
  -- function would ask it again, with a copy of all it mentions, and so
  -- would every use of whatever used it.
  let general := (freeTys t).eraseDups.filter (!fixedTys.contains ·)
  let generalSet : Std.HashSet Nat := general.foldl (·.insert ·) {}
  let needs := (dups.toList ++ drops.toList ++ stays.toList).map (·.1)
  let mut pending := needs.map fun d => (freeTys d, freeCaps d)
  -- (`reach` in the order found, and the same as a set to ask of: what a
  -- type holds can be a great deal, and each was looked for in a list.)
  let mut reach : List Nat := (freeCaps t).eraseDups
  let typeCaps : Std.HashSet Nat := reach.foldl (·.insert ·) {}
  let mut reached : Std.HashSet Nat := reach.foldl (·.insert ·) {}
  let mut todo := reach
  let mut found : Array (Nat × Nat × Captured) := #[]
  let mut more := true
  while more do
    more := false
    while !todo.isEmpty do
      let mut next : List Nat := []
      let mut nextSet : Std.HashSet Nat := {}
      for c in todo do
        let root ← findCap c
        for i in s.capOut.getD root #[] do
          match s.capEdges.get? i with
          | some (_, .ty target) =>
            -- What a block shares with the block it runs in place of, the
            -- other holds: it is no part of what this one's type says it holds.
            if s.sharedEdges.contains i then continue
            let target ← zonk target
            -- (A borrow of nothing in particular: of a lifetime the type does
            -- not have, that nothing holds and nothing fixes, as `transmute`
            -- gives one. It holds nothing a caller could see.)
            let mut empty := true
            for c in freeCaps target do
              let r ← findCap c
              if reached.contains r || fixedCaps.contains r || !(← capHoldsNothing typeCaps fixedCaps 16 r root) then
                empty := false
            if empty && !(freeCaps target).isEmpty && (freeTys target).isEmpty then continue
            found := found.push (i, root, .ty target)
            for c in freeCaps target do
              unless reached.contains c || nextSet.contains c do
                next := c :: next
                nextSet := nextSet.insert c
          -- (A borrow made while it runs is of its own: no caller's borrow is
          -- it, so no caller asks it.)
          | some (_, .inner _) => pure ()
          | some (_, what) => found := found.push (i, root, what)
          | none => pure ()
      reach := reach ++ next
      reached := next.foldl (·.insert ·) reached
      todo := next
    -- The needs that are about what has been reached so far.
    let mut rest : List (List Nat × List Nat) := []
    let mut todoSet : Std.HashSet Nat := {}
    for (tys, caps) in pending do
      if tys.any generalSet.contains || caps.any reached.contains then
        for c in caps do
          unless reached.contains c || todoSet.contains c do
            todo := c :: todo
            todoSet := todoSet.insert c
        more := true
      else rest := (tys, caps) :: rest
    pending := rest
    reach := reach ++ todo
    reached := todo.foldl (·.insert ·) reached
  -- (In the order the edges were made.)
  let all := (found.qsort fun a b => a.1 < b.1).map fun (_, root, what) => (root, what)
  let cvars := reach.filter (!fixedCaps.contains ·)
  let cset : Std.HashSet Nat := cvars.foldl (·.insert ·) {}
  let tvars := general
  let callers := fun (d : Ty) => (freeTys d).any generalSet.contains || (freeCaps d).any cset.contains
  -- A need of what the function made for itself, a callable that holds
  -- one it was given (a block that calls `body`, given to `loop`): what
  -- that holds of the caller's is needed in turn, as the caller's.
  let lift := fun (needs : Array (Ty × Syntax.Said)) => do
    let mut out : Array (Ty × Syntax.Said) := #[]
    for (d, why) in needs do
      if callers d then out := out.push (d, why); continue
      let mut seen : Std.HashSet Nat := {}
      let mut todo := (freeCaps d).eraseDups
      while !todo.isEmpty do
        let mut next : List Nat := []
        for c in todo do
          let root ← findCap c
          if seen.contains root then continue
          seen := seen.insert root
          for i in s.capOut.getD root #[] do
            if s.sharedEdges.contains i then continue
            if let some (_, .ty target) := s.capEdges.get? i then
              let target ← zonk target
              if callers target then out := out.push (target, why)
              else next := next ++ freeCaps target
        todo := next
    pure out
  let mine ← lift dups
  let unused ← lift drops
  let held ← lift stays
  let borrowless ← lift statics
  pure { tvars, rvars := (freeRows t).eraseDups.filter (!fixedRows.contains ·), cvars,
         edges := all.toList.filter (cset.contains ·.1), dups := mine.toList, ty := t,
         drops := unused.toList, stays := held.toList, statics := borrowless.toList }

/-- Does the type have one of a function's own type parameters in it? -/
partial def Ty.hasRigid : Ty → Bool
  | .rigid _ => true
  | .con n args => n == lifeHead || args.any Ty.hasRigid
  | .tuple args => args.any Ty.hasRigid
  | .ref _ t _ => Ty.hasRigid t
  | _ => false

/-- The functions of their own of the types a dot call may be of, as the
resolver found them. (A call in a function an implementation takes from its
trait is the trait's, its number moved on by `10000000000` times one more
than the implementation's place: its alternatives are the trait's call's.) -/
def dotAltsOf (modules : Syntax.ModuleInfo) (call : Nat) : Option (List String) :=
  modules.dotAlts.lookup call <|> (if call ≥ 10000000000 then modules.dotAlts.lookup (call % 10000000000) else none)

end Glorious.Check
