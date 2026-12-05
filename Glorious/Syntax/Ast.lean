module

public import Glorious.Traits

/-!
# Surface syntax

What the parser produces. Nothing here is trusted: the elaborator turns it into
Core, and Core is what has a semantics.
-/

public section

namespace Glorious.Syntax

/-- What the compiler marks an expression or a pattern with, beyond what it
is written as: the callee of a call, `%as(value, type)`, or a pattern's,
`%refmut(Pattern)`, each a node of its own kind, not a name. -/
inductive Mark where
  /-- What a dotted call is called on, kept marked until every function's
  declaration has been seen: `value.f(a)` borrows `value` if `f` is written to
  take a reference first. -/
  | receiver
  /-- `&mut base.0`, where `base` is not a name but an expression that gives a
  reference, leaves the parser's reading of an expression as the call
  `%through(base, (steps), uniq)`. Where its statement is done being read, the
  reference is given a name of its own first, and the borrow is through that. -/
  | through
  /-- `&value` where the value has no name. -/
  | borrow
  /-- `&mut value` where the value has no name. -/
  | borrowMut
  /-- A value made where a dot call is made on it, `half(4).is_ok()`: given
  a name of its own for the statement, let go where the statement ends
  (`Flat.nameBorrowsStmt`), and the name given, the checker to say how the
  call takes it. -/
  | held
  /-- `subject is Pattern` leaves the parser as the call `%is(subject, { Pattern
  => })`. Where names are resolved, and so which names of the pattern are new,
  it becomes a pattern callable applied to the subject: on a match `Ok` of the
  values of those names, else `Err(())`. -/
  | is_
  /-- Whether what a reference points to was built by a constructor, at a path
  of field numbers: `%ctor_is(r, 0, 1, Some)`. The compiler writes this where a
  pattern binds by reference; it reads nothing out of the cell. -/
  | ctorIs
  /-- `let x: Type = value` leaves the parser as `let x = %as(value, type)`,
  the type written as an expression so that it can sit among expressions: see
  `FExpr.type`. The checker makes the value that type; after it the value
  stands alone. -/
  | ascribe
  /-- `move x`: the value of `x`, which is then not to be used again. -/
  | move
  /-- `%copied(x.f)`: a part of a name read by copying it, of a type that is
  copied, written by the checker where it finds every part of the name read
  so (`Check.copiedReads`): no use of the name, as Rust's copy of a `Copy`
  field is not. -/
  | copied
  /-- `x = C(.., %refilled(x), ..)`: what the mutable variable `x` holds
  taken out where what is assigned to it is built of it by constructors, and
  put back by the assignment, written by the checker (`Check.markRefills`):
  nothing of it is given away or let go, as Rust's move of `x` that the
  assignment makes whole again is not. -/
  | refilled
  /-- The statement a block written `unsafe { .. }` begins with: what follows
  it in the block may name what is unsafe. -/
  | unsafe_
  /-- The first statement of a clause that only looks at a copy of what a
  reference points to, to choose itself (`byReference`): what its patterns take
  is not the clause's, and nothing of it is destroyed. -/
  | observed
  /-- The reference to a field of what a reference points to: the reference, and
  the fields to go through by number. -/
  | focus
  /-- A callable with what destroys it if it is let go: `%destroyed(callable,
  { .. })`, where the block destroys what the callable captured, by its names. -/
  | destroyed
  /-- `f<A, B>(args)`: the call, and beside it the types written, as a value
  written with its type is: `%inst(f(args), (A, B))`. -/
  | inst
  /-- What the clauses of a callable that binds by reference ask of the
  values they are given, as patterns, `%shapes(values.., { rows })`: the
  checker's to read (that they cover every case), nothing to run. -/
  | shapes
  /-- The first argument of a value built by its fields' names, `Point(%record,
  %field:y(2), %field:x(1))`, until the names are resolved and it is built
  in the declared order. -/
  | record
  /-- The value given for the field `name` there. -/
  | field (name : String)
  /-- Said of a constant's value, `const NAME: T = value;`: worked out once,
  at compile time, by a function of its own (`constFnName`, `NAME$const`),
  whose result is then what every use of the name reads. -/
  | comptime
  /-- Said of a top-level `let`'s value, `let NAME: T = value;`: computed
  again where it is used, by a function of its own (`letFnName`,
  `NAME$let`), unless it is written out (a number, a constructor, a tuple of
  such), which is then what every use of the name is. -/
  | global
  /-- A name written through another, `Owner::NAME`, and not called, kept
  with a number of its own: if it turns out to be a value a trait leaves to
  implementations, it is that trait's function called with nothing. -/
  | path
  /-- `&mut Pattern` and `&Pattern`: what a reference points to is matched,
  and the pattern's names are references to its parts, until names are
  resolved. -/
  | byRef (uniq : Bool)
  /-- `..` in a pattern written with field names, or a tuple's. -/
  | rest
  /-- `let name` in a pattern: `name` is a new name there, not the constant
  or constructor of that name. -/
  | letBind
  /-- A floating point number written without a suffix,
  `%float(f64_of(bits), bits32)`: an `f64`, or an `f32` where one is wanted
  of it, its bits at that width the second (none where it is too large for
  one) (3.2). -/
  | float
  /-- `mut name` in a pattern: what it binds is a variable, as `let mut`
  makes one (`unmutItems`). -/
  | mutBind
  /-- An infix operator's right operand written as a call with a trailing
  block, `x else if(c) { .. }`, left by the parser as `%lazy({ call })`:
  where names are resolved it is that callable if the operator's function
  declares a callable at that parameter, and else the call itself. -/
  | lazy
  deriving Inhabited, Hashable, BEq, Repr

/-- How a mark is shown: `%as`. -/
def Mark.shown : Mark → String
  | .shapes => "%shapes"
  | .record => "%record"
  | .field name => s!"%field:{name}"
  | .comptime => "%comptime"
  | .global => "%global"
  | .path => "%path"
  | .byRef uniq => if uniq then "%refmut" else "%ref"
  | .rest => "%rest"
  | .letBind => "%let"
  | .mutBind => "%mut"
  | .receiver => "%receiver"
  | .through => "%through"
  | .borrow => "%borrow"
  | .borrowMut => "%borrow_mut"
  | .held => "%named"
  | .is_ => "%is"
  | .ctorIs => "%ctor_is"
  | .ascribe => "%as"
  | .float => "%float"
  | .move => "%move"
  | .copied => "%copied"
  | .refilled => "%refilled"
  | .unsafe_ => "%unsafe"
  | .observed => "%observed"
  | .focus => "%focus"
  | .destroyed => "%destroyed"
  | .inst => "%inst"
  | .lazy => "%lazy"

/-- A name in a body. As the parser writes it, its text. Once names are
resolved, a local is its binding's number in its body (`Flat.Body.locals`
has its text, only to be shown) and what the program declares is still its
text. -/
inductive Ident where
  | text (s : String)
  | loc (i : Nat)
  /-- What the program declares, by its number in the table of names
  (`Names`): as each name a body names is, once the table is made
  (`Flat.Body.numbered`), as Zig's semantic analysis interns the names its
  input has as text. -/
  | glob (i : Nat)
  deriving BEq, Hashable, Inhabited, Repr

/-- The text of a name not resolved or not numbered yet. -/
def Ident.text? : Ident → Option String
  | .text s => some s
  | _ => none

/-- The number of what the program declares. -/
def Ident.glob? : Ident → Option Nat
  | .glob i => some i
  | _ => none

/-- A surface pattern. A bare name is a binder unless it resolves to a
constructor or a declared constant.

A pattern written with field names, `Point { x, y: p, .. }`, leaves the parser
as `Point(%record, %field:x(x), %field:y(p), %rest)`; where the program's names
are resolved, and the declaration known, it becomes `Point(x, p)`. -/
inductive Pattern where
  /-- `_`: matches anything, binds nothing. `written`: the program wrote
  it; one the compiler writes (the clause that fails an `is`, a text
  pattern's) is not said to be a clause never reached. -/
  | wild (written : Bool)
  | var (name : Ident)
  | int (n : Int)
  | ctor (name : Ident) (qual : Option String) (args : List Pattern)
  | tuple (args : List Pattern)
  /-- A pattern the compiler marks, `%refmut(Pattern)`, until names are
  resolved (`Mark`). -/
  | marked (m : Mark) (args : List Pattern)
  /-- `[a, b, c]`: an array of so many, by its parts (a `[T; 3]` is taken
  apart as a tuple of them). With `..` (`rest`): after how many of them it
  is, and the identity of its `[` and where that is (`id`, `line`, `col`):
  any array of at least so many, a whole clause's pattern until its clause
  is written out (`Parse.restClausesOf`). -/
  | array (args : List Pattern) (rest : Option (Nat × Nat × Nat × Nat))
  /-- A scalar written as a pattern, `'a'` or `5u8`: its type and the
  integer it is held as. -/
  | scalar (type : String) (n : Int)
  deriving Inhabited, Hashable

/-- A type as written in the source. -/
inductive TypeExpr where
  /-- A named type applied to arguments, a generic parameter, or, in a
  declaration, a bare field name whose type is to be inferred. -/
  | name (name : String) (args : List TypeExpr)
  /-- A lifetime where a type's argument is written, `'a` of `Ref<'a, T>`
  (`'_` where none is named). -/
  | lifetime (name : String)
  | tuple (args : List TypeExpr)
  /-- `fn(A, B) -> R`. Its effects are inferred, unless the result says them. -/
  | fn (params : List TypeExpr) (ret : TypeExpr)
  /-- `R / {E, F<T>}`, written as the result of a callable: what it gives and
  the effects it performs, all of them. `/ {}` is a callable that performs
  nothing. -/
  | performs (ret : TypeExpr) (effects : List (String × List TypeExpr))
  /-- `&T` or `&mut T`, or with a lifetime `&'a T`, `&'a mut T`. -/
  | ref (uniq : Bool) (t : TypeExpr) (life : Option String)
  /-- `!`. -/
  | never
  /-- `_`: to be inferred. -/
  | hole
  /-- Of a type the checker writes for the elaborator: the function's own
  type parameter `name`. -/
  | param (name : String)
  /-- The same, of one the checker found the function general in where
  nothing decides it, by its variable. -/
  | general (id : Nat)
  /-- The same: a type read from what a trait leaves to the implementation
  the function is given for its `j`th bound, under `name`, at the types it
  is asked at. -/
  | proj (j : Nat) (name : String) (args : List TypeExpr)
  /-- In what an implementation says a type that takes types is,
  `type Of<T> = [T];`: the `i`th it is asked at. -/
  | asked (i : Nat)
  /-- A callable's result and effects, as `performs`, where it performs more
  than those that is not known there: the code around's, as of a function
  whose type leaves it to the code around. -/
  | performsOpen (ret : TypeExpr) (effects : List (String × List TypeExpr))
  /-- Of a type as the checker tells trait keys apart: the type parameter
  `name` of `owner`. -/
  | rigid (name : String) (owner : String)
  /-- The same: a type made from `owner`'s type parameters that a condition
  of its implementation is said of, the trait (`base`, which of those
  written alike, its arguments) and the type as written. -/
  | condition (owner : String) (base : String) (nth : Nat) (args : List TypeExpr) (ty : TypeExpr)
  /-- `T::Name`, of a type parameter `T` (or `Self`): what a trait of the
  parameter leaves to its implementation under `name`, at the types
  `args` where it takes types. -/
  | paramAssoc (param : String) (name : String) (args : List TypeExpr)
  deriving Inhabited, Hashable, BEq

/-- Which type parameter of a function called the checker says the type of
at a call (`Check.St.callInsts`): one of its own, by name; the `Self` of a
trait's function; or a trait's function's own type parameter, by name. -/
inductive InstKey where
  | param (name : String)
  | self
  | method (name : String)
  deriving Inhabited, Hashable, BEq

/-- What a type parameter stands for. -/
inductive ParamKind where
  /-- A type, `T`. -/
  | type
  /-- A lifetime, `'a`. -/
  | life
  /-- A row of effects, `e: EffectRow`. -/
  | row
  /-- A lifetime said of after `where` that the list does not declare (`'b`
  of `where 'b: 'a`): only what it outlives is said, which the checker
  refuses as of a lifetime it does not know. -/
  | undeclared
  deriving Inhabited, Hashable, BEq, Repr

/-- A type parameter as it is declared: its name, what it stands for, and
of a lifetime, those it is said to outlive (`'b: 'a`, among the parameters
or after `where`). -/
structure TypeParam where
  name : String
  kind : ParamKind := .type
  outlives : List String := []
  deriving Inhabited, Hashable, BEq, Repr

/-- A step of a path to a field (`refField`): a field by its name or a
part by its number, as written (`left`, `0`); or the `i`-th field of one of
a type's several constructors, only where a value was just found to be made
by that constructor (`&mut Circle(r) => ..`, `ByRef`). -/
inductive PathStep where
  | field (name : Ident)
  | ctor (ctor : String) (i : Nat)
  deriving BEq, Hashable, Repr, Inhabited

/-- The name a step reads, where it reads one by its name or number. -/
def PathStep.field? : PathStep → Option Ident
  | .field x => some x
  | .ctor .. => none

/-- A field written by its number, `x.0`: the number (as written: the
parser's text of a number). -/
def Ident.part? : Ident → Option Nat
  | .text s => s.toNat?
  | _ => none

/-- Where something is in the source: what a message is said at. (No text
of its own: a message says it only as `Said.render` writes it.) -/
structure Here where
  line : Nat
  col : Nat
  deriving BEq, Hashable, Inhabited

/-- What the table says of a name (`Names`): its text, and whether it is
the library's (of a module of `std`, `core` or `alloc`, or an
implementation's function written there). -/
structure NameInfo where
  text : String
  library : Bool := false
  /-- Of a copy the elaborator makes of a function (for the implementations
  it is given, `f⟨2,3⟩'`, or for an effect's instance, `take@<i64>`): the
  number of the function it is a copy of. -/
  copyOf : Option Nat := none
  /-- Of a pack of what an `is` found (`packName`): the names it holds. -/
  pack : Option (List String) := none
  /-- Of a name written after a dot, `v.f()`: the types' own functions of
  that name (`ModuleInfo.ownNamed`), by their numbers. -/
  own : List Nat := []
  /-- Of a type's own function: the type's number (`ModuleInfo.owners`). -/
  ownOf : Option Nat := none
  deriving Inhabited, Hashable, BEq

/-- The names every compile's table has first, at these numbers: no name;
the types the language has (`i64`, the marks of how a reference borrows,
`&mut` and `&`, and of a lifetime, `'`, and of what a function gives back at
one, `'given`; a tuple seen as its first and the rest and as all but its last
and its last; a callable's arguments as a tuple's; what a trait leaves to an
implementation, and at types; arrays of so many; the prelude's numbers; the
type of what does not return) and the scalars (`Syntax.scalars`); and the
traits the checker declares itself, how a value is destroyed and `Drop`,
with their functions. -/
def builtinNames : Array String :=
  #["", "i64", "&mut", "&", "'", "'given", "%Cons", "%Snoc", "%Spread", "%proj", "%gat", "Fixed",
    "Z", "B0", "B1", "%never",
    "i8", "i16", "i32", "isize", "i128", "u8", "u16", "u32", "u64", "usize", "u128", "f32", "f64", "bool", "char",
    "%Destroy", "%destroy", "Drop", "drop",
    -- (The prelude's functions the compiler itself calls or looks for, and
    -- those it writes no body for: each the same number in every table.)
    "if", "else", "index", "element_at", "place_at", "deref", "deref_mut", "replace", "swap",
    "cancel", "overwrite", "read_out", "transmute", "static_bytes", "str_at",
    "fixed_make", "fixed_at", "fixed_len_at", "fixed_len", "fixed_get", "fixed_set", "fixed_fill",
    "int_add", "int_sub", "int_mul",
    "spread_split", "spread_split_as", "spread_cons", "spread_cons_as",
    "spread_snoc", "spread_snoc_as", "spread_call", "spread_call_as",
    "eq", "ne", "lt", "gt", "le", "ge", "c_callback", "%unresolved", "%undestroyed", "foreign_call", "PtrMut",
    -- (The machine's operations, `Elab.prims` and `Elab.hosts`, the
    -- scalars' casts among them.)
    "int_lt", "int_eq", "int_div", "int_rem", "int_fit", "f64_add", "f64_sub", "f64_mul",
    "f64_div", "f64_lt", "f64_eq", "f64_of_int", "f64_to_int", "f64_narrow", "f64_widen",
    "f64_of_decimal", "f64_digits", "f64_exp10", "f64_sqrt", "f64_round", "wide_add", "wide_sub",
    "wide_mul", "int_and", "int_or", "int_xor", "int_shl", "int_shr", "uw_add", "uw_sub", "uw_mul",
    "uw_div", "uw_rem", "uw_lt", "uw_shl", "uw_shr", "int_below", "host_write", "host_read",
    "ptr_read", "ptr_write", "heap_new", "heap_take", "heap_put", "heap_machine_coming",
    "host_fn_name", "host_put", "host_line", "mem_alloc", "mem_free", "mem_copy", "size_of_at",
    "align_of_at", "ptr_ref_at", "ptr_mut_ref_at", "fixed_ptr", "i8_of", "i16_of", "i32_of",
    "isize_of", "i128_of", "u8_of", "u16_of", "u32_of", "u64_of", "usize_of", "u128_of", "f32_of",
    "f64_of", "bool_of", "char_of", "i8_bits", "i16_bits", "i32_bits", "isize_bits", "i128_bits",
    "u8_bits", "u16_bits", "u32_bits", "u64_bits", "usize_bits", "u128_bits", "f32_bits",
    "f64_bits", "bool_bits", "char_bits", "int_as", "int_wrapping_add", "int_wrapping_mul", "mem_realloc", "ptr_offset_bytes",
    "int_as_float", "float_as_int", "float_as_float", "mem_alloc_unset", "mem_realloc_unset", "mem_differ",
    "atomic_load", "atomic_store", "atomic_rmw", "atomic_cmpxchg", "atomic_fence", "futex_wait", "futex_wake",
    "os_thread_spawn", "os_thread_join", "os_available_parallelism", "os_thread_id", "os_yield_now",
    "par_join", "par_scope_spawn", "par_scope_wait",
    "%union"]

/-- A type as an entry of the table (`Names.nodes`): its head's number and
its parts' numbers, what it performs and holds not part of it (as
`TypeExpr.keyed`); a function's own type parameter by its name and the
function's number; a type made of an implementation's type parameters that
a condition of it is said of, by the implementation's function, the trait
key's identity and the type as written; and a trait key, by its trait's
number, which and its arguments' numbers. Only a type with no unknown in it
is one (as Zig's `InternPool` has a type once a semantic analysis decides
it). Its number is made of what it is (`Node.id`): a type made twice, in
any job or compile, is the one number. -/
inductive Node where
  | con (head : Nat) (args : Array UInt64)
  | tuple (args : Array UInt64)
  | fn (params : Array UInt64) (ret : UInt64)
  | ref (uniq : Bool) (inner : UInt64)
  | param (name : String) (owner : Nat)
  | cond (owner : Nat) (key : Nat) (ty : TypeExpr)
  | trait (base : Nat) (nth : Nat) (args : Array UInt64)
  deriving BEq, Hashable, Inhabited

/-- A number of the table from what a node is made of: never 0. -/
@[inline] def Node.number (h : UInt64) : UInt64 :=
  if h == 0 then 1 else h

/-- The number of a named type at its arguments' numbers (`Node.id`, made so
without the node, as `Check.Ty.node` makes it). -/
@[inline] def Node.conId (head : Nat) (args : List UInt64) : UInt64 :=
  Node.number (args.foldl (fun h a => mixHash h (hash a)) (mixHash 11 (hash head)))

/-- The number of a tuple of these. -/
@[inline] def Node.tupleId (args : List UInt64) : UInt64 :=
  Node.number (args.foldl (fun h a => mixHash h (hash a)) 12)

/-- The number of a callable taking these and giving that. -/
@[inline] def Node.fnId (ps : List UInt64) (r : UInt64) : UInt64 :=
  Node.number (mixHash (ps.foldl (fun h a => mixHash h (hash a)) 13) (hash r))

/-- The number of a reference, for writing (`uniq`) or not, to that. -/
@[inline] def Node.refId (uniq : Bool) (inner : UInt64) : UInt64 :=
  Node.number (mixHash (if uniq then 14 else 15) (hash inner))

/-- A node's number: made of what it is, its head's and its parts' numbers,
so that it is the same wherever the type is made (side by side in jobs, or
in another compile), and none is needed of another. Never 0, which says a
type has an unknown in it (`Check.Ty.node`). -/
def Node.id : Node → UInt64
  | .con head args => Node.conId head args.toList
  | .tuple args => Node.tupleId args.toList
  | .fn ps r => Node.fnId ps.toList r
  | .ref uniq inner => Node.refId uniq inner
  | .param name owner => Node.number (mixHash (mixHash 16 (hash name)) (hash owner))
  | .cond owner key ty => Node.number (mixHash (mixHash (mixHash 17 (hash owner)) (hash key)) (hash ty))
  | .trait base nth args =>
    Node.number (args.foldl (fun h a => mixHash h (hash a)) (mixHash (mixHash 18 (hash base)) (hash nth)))

/-- The trait keys every compile's table has first: how a value is
destroyed, and `Drop` (`destroyKey`, `dropKey`). -/
def builtinKeys : Array Node :=
  #[.trait ((builtinNames.idxOf? "%Destroy").getD 0) 0 #[], .trait ((builtinNames.idxOf? "Drop").getD 0) 0 #[]]

/-- The table of a compile's names: each function's, type's, constructor's,
trait's, effect's and operation's, by its place, the number it is known by;
and the types the checker decided, each by its number (`Node`). Only added
to, so that a number means one name, or one type, in every compile that goes
on from it (what one keeps for the next refers to the numbers). -/
structure Names where
  infos : Array NameInfo := builtinNames.map ({ text := · })
  ids : Std.HashMap String Nat := builtinNames.zipIdx.foldl (fun m (n, i) => m.insertIfNew n i) {}
  /-- Each type by its number (`Node.id`, `Check.internNode`): the
  checker's, as it left the table (`Check.finish`). -/
  nodes : Std.HashMap UInt64 Node := builtinKeys.foldl (fun m k => m.insert k.id k) {}
  deriving Inhabited

/-- No table, not even the builtin names: what a table is left as while it is
taken out to grow in place. -/
def Names.taken : Names := { infos := #[], ids := {}, nodes := {} }

/-- The number of the builtin name `n` (`builtinNames`), none where it is
not one. -/
def builtinId? (n : String) : Option Nat := builtinNames.idxOf? n

/-- The numbers of the machine's operations and what else only computes
(`Check.intrinsics`), which every table has at those numbers. -/
def intrinsicIds (names : List String) : Std.HashSet Nat :=
  names.foldl (fun s n => match builtinId? n with
    | some i => s.insert i
    | none => s) {}

/-- The builtin name `n` as a body names it, numbered (`builtinNames`). -/
def known (n : String) : Ident := .glob ((builtinId? n).getD 0)

-- The names the compiler itself names, numbered (`builtinNames`): each
-- compared by its number.
namespace Known
def if_ : Ident := known "if"
def else_ : Ident := known "else"
def index : Ident := known "index"
def elementAt : Ident := known "element_at"
def placeAt : Ident := known "place_at"
def deref : Ident := known "deref"
def derefMut : Ident := known "deref_mut"
def replace : Ident := known "replace"
def swap : Ident := known "swap"
def cancel : Ident := known "cancel"
def overwrite : Ident := known "overwrite"
def readOut : Ident := known "read_out"
def transmute : Ident := known "transmute"
def staticBytes : Ident := known "static_bytes"
def strAt : Ident := known "str_at"
def fixedAt : Ident := known "fixed_at"
def fixedLen : Ident := known "fixed_len"
def intAdd : Ident := known "int_add"
def intAs : Ident := known "int_as"
def intSub : Ident := known "int_sub"
def intMul : Ident := known "int_mul"
def eq : Ident := known "eq"
def ne : Ident := known "ne"
def lt : Ident := known "lt"
def gt : Ident := known "gt"
def le : Ident := known "le"
def ge : Ident := known "ge"
def cCallback : Ident := known "c_callback"
def unresolved : Ident := known "%unresolved"
def undestroyed : Ident := known "%undestroyed"
def never : Ident := known "%never"
def drop : Ident := known "drop"
def ptrMut : Ident := known "PtrMut"
def foreignCall : Ident := known "foreign_call"
end Known

/-- Is `x` the name `n`, as a body names it numbered (`Known`) or, before
names are numbered, as written? -/
@[inline] def Ident.is (x : Ident) (n : Ident) : Bool :=
  x == n || match x, n with
    | .text s, .glob i => builtinNames[i]? == some s
    | _, _ => false

/-- `text` as a body names it once the table numbers it: by its number
where the table has it. -/
def Names.ident (t : Names) (text : String) : Ident :=
  match t.ids[text]? with
  | some i => .glob i
  | none => .text text

/-- The text of the name numbered `i`. -/
def Names.textOf (t : Names) (i : Nat) : String := ((t.infos[i]?).map (·.text)).getD ""

/-- The number the table gives what a body names: none of a local, or of a
name it does not have. -/
def Names.idOf (t : Names) : Ident → Option Nat
  | .glob i => some i
  | .text s => t.ids[s]?
  | .loc _ => none

/-- The text of what a body names that the program declares, numbered or
not yet: none of a local. -/
def Names.global? (t : Names) : Ident → Option String
  | .text s => some s
  | .glob i => some (t.textOf i)
  | .loc _ => none

instance : Hashable Names := ⟨fun t => hash t.infos⟩

/-- `text` in the table, with what is said of it where it is new. -/
def Names.intern (t : Names) (text : String) (library : Bool := false) (copyOf : Option Nat := none) : Names :=
  match t.ids[text]? with
  -- (A builtin name the library declares: the library's.)
  -- (And a name a table kept from before has, as this one says it: the
  -- library's, a copy of another, `Names.rebase`.)
  | some i =>
    let had := (t.infos[i]?).getD { text }
    if (library && !had.library) || (copyOf.isSome && had.copyOf.isNone) then
      { t with infos := t.infos.modify i fun info =>
          { info with library := info.library || library, copyOf := info.copyOf <|> copyOf } }
    else t
  | none => { infos := t.infos.push { text, library, copyOf }, ids := t.ids.insert text t.infos.size }

/-- The table with `text` in it, and its number. -/
def Names.number (t : Names) (text : String) : Names × Nat :=
  let t := t.intern text
  (t, (t.ids[text]?).getD 0)

/-- `text`'s entry with `f` done to it, `text` added first where it is not
in the table. -/
def Names.update (t : Names) (text : String) (f : NameInfo → NameInfo) : Names :=
  let t := t.intern text
  match t.ids[text]? with
  | some i => { t with infos := t.infos.modify i f }
  | none => t

/-- The types' own functions named `x` after a dot, by their numbers. -/
def Names.ownNamed (t : Names) : Ident → List Nat
  | .glob i => (t.infos[i]?).elim [] (·.own)
  | _ => []

/-- The type whose own function `f` is, by its number. -/
def Names.ownOf? (t : Names) (f : Nat) : Option Nat := (t.infos[f]?).bind (·.ownOf)

/-- The names a pack of what an `is` found holds, if `text` is one. -/
def Names.packOf? (t : Names) (text : String) : Option (List String) :=
  (t.ids[text]?).bind fun i => (t.infos[i]?).bind (·.pack)

/-- The function `text` is a copy of, through copies of copies (itself, of
one that is no copy or not in the table). -/
def Names.root (t : Names) (text : String) : String := Id.run do
  let mut at_ := t.ids[text]?
  let mut out := text
  for _ in [0:64] do
    match at_.bind (t.infos[·]?) with
    | some info =>
      out := info.text
      match info.copyOf with
      | some j => at_ := some j
      | none => break
    | none => break
  pure out

/-- Does `t` begin with every name of `s`, at the same numbers? (By their
texts: what else a table says of a name is the compile's, `Names.rebase`.) -/
def Names.extends (t s : Names) : Bool :=
  s.infos.size ≤ t.infos.size && (s.infos.zip t.infos).all fun (a, b) => a.text == b.text

/-- The table with each name at its number, and nothing else said of it:
what a compile goes on from, saying of each name again what its program
does (`Driver.namesOf`), so that a name keeps its number from one compile
to the next. -/
def Names.rebase (t : Names) : Names :=
  { t with infos := t.infos.map fun info => { text := info.text } }

/-- A function as a compile names it (a body's owner, what a stage keeps of
it between compiles): its name, for what is said, and its number in the
table (`Names`); two are one where the numbers are. Whether it is the
library's is the table's. -/
structure FnName where
  name : String
  id : Nat
  library : Bool
  deriving Inhabited

instance : BEq FnName := ⟨fun a b => a.id == b.id⟩
instance : Hashable FnName := ⟨fun f => hash f.id⟩

/-- The function the table names `text`, if it does. -/
def Names.fn? (t : Names) (text : String) : Option FnName :=
  (t.ids[text]?).map fun i => ⟨text, i, ((t.infos[i]?).map (·.library)).getD false⟩

/-- The function numbered `i`. -/
def Names.fnAt (t : Names) (i : Nat) : FnName :=
  ⟨t.textOf i, i, ((t.infos[i]?).map (·.library)).getD false⟩

/-- The function what a body names is, by its number or text: none of a
local or of what the table does not name. -/
def Names.fnOf? (t : Names) (x : Ident) : Option FnName := (t.idOf x).map t.fnAt

/-- `text` in the table (`Names.intern`), as the function it names. -/
def Names.internFn (t : Names) (text : String) (library : Bool := false) (copyOf : Option Nat := none) : Names × FnName :=
  let t := t.intern text library copyOf
  (t, (t.fn? text).getD ⟨text, 0, library⟩)

/-- The one that is no function: what no body is of. -/
def FnName.none : FnName := ⟨"", 0, false⟩

/-- How a body names the function `f`. -/
def FnName.ident (f : FnName) : Ident := .glob f.id

instance : ToString FnName := ⟨(·.name)⟩
@[inline] def FnName.startsWith (f : FnName) (s : String) : Bool := f.name.startsWith s
@[inline] def FnName.endsWith (f : FnName) (s : String) : Bool := f.name.endsWith s
@[inline] def FnName.isEmpty (f : FnName) : Bool := f.name.isEmpty

/-- What a message the checker stops with is of, where what says it more
reads that: a type that would contain itself, an effect not handled there,
lifetimes that do not fit, a mismatch (`unifyAt`), a function used in its
group at another type, a field a type does not have, a value copied by
reading through a reference (to choose a clause). -/
inductive SaidKind where
  | occurs | unhandled | lifetime | mismatch | recursiveUse | noField | throughRef | toChooseClause | copies
  deriving BEq

/-- What a type said in a mismatch is made with, as what says more of the
mismatch reads it: a callable given nothing (`fn() -> R`, a block), a
named type given arguments, by its name as shown; or something else. -/
inductive SaidHead where
  | other
  | thunk
  | named (name : String)
  deriving BEq, Inhabited

/-- What a function is worked out at compile time for (`Body.comptime`): the
constant `shown` (`const NAME: T = value;`), or a `const { .. }` block. -/
inductive ConstOf where
  | named (shown : String)
  | block
  deriving Inhabited, Hashable, BEq, Repr

/-- How messages say such a function. -/
def ConstOf.said : ConstOf → String
  | .named shown => s!"the constant `{shown}`"
  | .block => "a `const { .. }` block (worked out at compile time, from constants and functions alone)"

/-- What a compile says where it stops (the checker, names, the elaborator): why, and what it found to decide,
where it stops for that; `result` where what does not fit is a clause's
result; what it is of (`kinds`), and of a mismatch what the types expected
and found are made with. -/
structure Said where
  msg : String
  result : Bool := false
  kinds : List SaidKind := []
  /-- Of a mismatch: what the types expected and found are made with. -/
  expectedHead : SaidHead := .other
  foundHead : SaidHead := .other
  /-- Where it is said (none: of no one place), and of which function's
  body (none: of none), written in front of it as `Said.render` writes it. -/
  at_ : Option Here := none
  inFn : Option String := none
  /-- Where that function works out a constant: which (`Said.withConsts`). -/
  inConst : Option ConstOf := none

instance : Coe String Said := ⟨fun msg => { msg }⟩

/-- A function's name as the program writes it: a function written inside
another, `inner%1000007` (`%` and the number that tells it apart from
others of its name), as `inner`, in each segment of a path. -/
def shownFnName (name : String) : String :=
  "::".intercalate ((name.splitOn "::").map fun seg =>
    match seg.splitOn "%" with
    | [written, n] => if !written.isEmpty && !n.isEmpty && n.all Char.isDigit then written else seg
    | _ => seg)

/-- As it is said: where, of which function, and what. -/
def Said.render (s : Said) : String :=
  let at_ := match s.at_ with
    | some h => s!"{h.line}:{h.col}: "
    | none => ""
  let fn := match s.inFn with
    | some f => s!"in {(s.inConst.map (·.said)).getD s!"`{shownFnName f}`"}: "
    | none => ""
  at_ ++ fn ++ s.msg

/-- Within another message: as it is said, where it is too. -/
instance : ToString Said := ⟨Said.render⟩

/-- Said with what the function it is of works out at compile time, where
it is a constant's (`consts`, by the function's name). -/
def Said.withConsts (s : Said) (consts : String → Option ConstOf) : Said :=
  match s.inFn with
  | some f => { s with inConst := consts f }
  | none => s

/-- Said at `h` where it says no place yet. -/
def Said.at (s : Said) (h : Option Here) : Said :=
  if s.at_.isSome then s else { s with at_ := h }

/-- Said of `f`'s body where it says no function yet. -/
def Said.ofFn (s : Said) (f : String) : Said :=
  if s.inFn.isSome then s else { s with inFn := some f }

/-- The same, said otherwise: what it found kept. -/
def Said.map (s : Said) (f : String → String) : Said := { s with msg := f s.msg }



/-- The values an `is` found, under the names it found them by: `%is:a,b` is
the name of what builds them and of their type. A block that is given them
without naming them has those names. The names are said beside it in the
table (`NameInfo.pack`), not read back from it. -/
def packName (names : List String) : String := "%is:" ++ ",".intercalate names


/-- The scalar types beside `i64`. A value of each is held as an integer: an
integer type's own value, the code of a character, the bits of a floating
point number. With an integer type is the width `int_fit` is asked whether a
value fits: so many bits with a sign if positive, without one if negative.
A `u128` is held as the integer with the same 128 bits, read with a sign. -/
def scalars : List (String × Option Int) :=
  [("i8", some 8), ("i16", some 16), ("i32", some 32), ("isize", some 64), ("i128", some 128),
   ("u8", some (-8)), ("u16", some (-16)), ("u32", some (-32)), ("u64", some (-64)),
   ("usize", some (-64)), ("u128", some (-128)),
   ("f32", none), ("f64", none), ("char", none)]

/-- The bits a scalar type is held in, with a sign if positive (Core's
`Ty.scalar`): a float or a `char` as the bits it is held in. (An `f64`'s
bits are held as the integer with the same 64 bits read with a sign, as the
float operations give them: so it is read back from memory.) -/
def scalarBits (t : String) : Int :=
  ((scalars.lookup t).bind id).getD (if t == "f64" then 64 else -32)

def isScalar (name : String) : Bool :=
  -- (Asked of every type name there is: told by its first letter before the
  -- table is looked through.)
  match name.front with
  | 'i' | 'u' | 'f' | 'c' => (scalars.lookup name).isSome
  | _ => false

/-- How far a `pub` item or field can be named (2.2): `pub`, anywhere;
`pub(crate)`, in the whole of what it is written in, the program or the
library; `pub(super)`, in the module its module is written in and in every
module written in that one. -/
inductive PubScope where
  | all
  | crate
  | super
  deriving BEq, Hashable, Inhabited, Repr

/-- Is the module at `p` the library's (its prelude, `std`, `core`,
`alloc`), and not the program's: what `pub(crate)` tells apart. -/
def libraryPath (p : List String) : Bool :=
  ["%prelude", "std", "core", "alloc"].any (p.head? == some ·)

/-- Does what the module at `home` declares `pub` as `scope` says reach the
module at `viewer`? -/
def PubScope.reaches : PubScope → List String → List String → Bool
  | .all, _, _ => true
  | .crate, home, viewer => libraryPath home == libraryPath viewer
  | .super, home, viewer => !home.isEmpty && home.dropLast.isPrefixOf viewer

/-- May the module whose key is `here` (`"::"` between its names) read a
field of a constructor of the module whose key is `home`, the field `pub` as
`scope` says (none: not `pub`)? -/
def fieldSeen (scope : Option PubScope) (home here : String) : Bool :=
  let path := fun (k : String) => if k.isEmpty then [] else k.splitOn "::"
  here == home || scope.any (·.reaches (path home) (path here))

/-- What the checker is told of a program's modules, which it otherwise does
not see: the module each function is written in, and for each constructor with
fields its module and how far each field is `pub`. A field that is not can be
read or borrowed only in the constructor's module (`fieldSeen`). -/
structure ModuleInfo where
  homes : List (String × String) := []
  fieldVis : List (String × String × List (Option PubScope)) := []
  /-- The two constructors of the prelude's text, the end and a character
  before the rest, by the names they have in the whole program: for showing a
  text as text. -/
  text : Option (String × String) := none
  /-- Does the first module declare a name the prelude has? The prelude's
  own names are then not what they are without the program. -/
  shadowed : Bool := false
  /-- The functions that are `pub`. -/
  pubFns : List String := []
  /-- The types that are not `pub`, each with its module. -/
  privTypes : List (String × String) := []
  /-- For each module, the coercions that apply in it: those it declares, and
  those of functions it brings in with `use`. -/
  coercions : List (String × List String) := []
  /-- `value.f(a)` where `f` is a function in scope and also the function of
  some type's own: the call and those, by their names in the whole program.
  The checker chooses the type's own where the value is of that type and the
  function in scope does not fit it. -/
  dotAlts : List (Nat × List String) := []
  /-- For each module, by its key, the modules whose names it uses. -/
  unitUses : List (String × List String) := []
  /-- Each type's own function (`Type::f`) with the type, by their names in
  the whole program. -/
  owners : List (String × String) := []
  /-- The types' own functions by the name after the type's, `f` of
  `Type::f`: each by its name in the whole program. -/
  ownNamed : List (String × List String) := []
  /-- The modules of the library (`std`, `core`, `alloc`), by their keys. -/
  libraryUnits : List String := []
  /-- The packs of what an `is` found, each by its name with the names it
  holds (`packName`). -/
  packs : List (String × List String) := []
  /-- The module each declared type and trait is written in, by its name in
  the whole program. -/
  typeHomes : List (String × String) := []
  /-- The table of the compile's names (`Names`). -/
  names : Names := {}
  /-- Each function a comparison operator stands for with the one that
  compares by reference, where the library declares it (`compareBy`). -/
  compares : List (String × String) := []
  deriving Hashable

/-- The type whose own function `f` is, by its name in the whole program. -/
def ModuleInfo.ownerOf (m : ModuleInfo) (f : String) : Option String := m.owners.lookup f

/-- How the constructors of a text are named where values are shown: no
program can write these names. -/
def textEndName : String := "%end"

/-- The function that compares what two references are to where the
library declares the comparison `f` so (`Attr.byRef`), each by its name in
the whole program. -/
def ModuleInfo.compareBy (m : ModuleInfo) (f : String) : Option String := m.compares.lookup f

/-- The name of a trait's function where another trait of its module has a
function of the same name: the trait's and its own (`Debug::fmt`). -/
def sharedMethodName (trait m : String) : String := s!"{trait}::{m}"

/-- `[T]` as the parser reads it: a slice's elements, a type only behind a
reference, `&[T]` (`Modules.resolveType` makes it the prelude's
`SliceRef`). -/
def sliceMark : String := "%slice"

/-- What the compiler writes to name a declaration of the library by the
key the library marks it with, `#[lang(key)]` (`Attr.lang`): `%lang::key`,
the declaration so marked whatever it is named and whatever is in scope. No
program can write it. -/
def langQual : String := "%lang"

/-- `%lang::key` as one path. -/
def langPath (key : String) : String := s!"{langQual}::{key}"

/-- The key of what runs `main` (`#[lang(run_main)]`): the function, given
`main`, that answers what `main` may perform beside what it handles itself
(spec-freeze.md §5 Q5). -/
def runMainKey : String := "run_main"

/-- The function the compiler writes that a program starts at, where the
library has what runs `main`: `run_main(main)`. No program can name it. -/
def entryName : String := "main%run"

/-- The identity of the call `run_main(main)` the compiler writes as what a
program starts at: one of its own, apart from the calls a text has (numbered
from where they are written), as the implementations a call gets are found
by its identity. -/
def entryCallId : Nat := 4000000001

/-- The trait of the library a type that stands for a whole number has: the
number is its `VALUE`. -/
def knownTrait : String := langPath "Known"

/-- A type parameter of an implementation that says the implementation is
the one a type nothing decides is taken to have: `#[fallback] impl ..`. -/
def fallbackMark : String := "%fallback"


/-- The type under which a type left to implementations is asked at types,
`F::Of<i64>`: the type it is asked of, and then those. -/
def gatMark : String := "%gat"

/-- `<T as Trait>::Name` kept as written in what an implementation says one of
its trait's types is, where `T` is one of its type parameters: answered at
each use of the implementation, once `T` is known there. -/
def projMark : String := "%proj"

/-- A row an implementation leaves that is several rows together, `type
Effects = {| e, <I as Iterator>::Effects};`: what each of its parts
performs, held as a type (`Check.Ty.rowArg` each), until they are known. -/
def unionMark : String := "%union"


/-- The implementation, as a value, of a trait with no functions: `()`,
whichever implementation it is. -/
def markerDict : String := "%marker"


/-- The host operations that are unsafe, by name: a call of a foreign
function, and reading and writing memory at an address. -/
def foreignCall : String := "foreign_call"

/-- C's names for its types, and the types they are on the one target there
is: x86-64 Linux. -/
def cTypes : List (String × String) :=
  [("c_char", "i8"), ("c_schar", "i8"), ("c_uchar", "u8"), ("c_short", "i16"), ("c_ushort", "u16"),
   ("c_int", "i32"), ("c_uint", "u32"), ("c_long", "i64"), ("c_ulong", "u64"),
   ("c_longlong", "i64"), ("c_ulonglong", "u64"), ("c_size_t", "usize"), ("c_ssize_t", "isize"),
   ("c_float", "f32"), ("c_double", "f64")]

/-! C's shapes and kinds (`#[repr(C)]`, `extern "C"`): how a value goes
to C and comes back by the x86-64 System V convention. -/

/-- A type's shape as C lays it out, one number: its size, its alignment,
and which of its first sixteen bytes hold whole numbers and addresses
(`ints`) and which floats (`floats`), a bit each. What the library's
`c_shape_then` makes of a struct's fields and `T::c_shape()` gives. -/
def cShape (size align ints floats : Nat) : Nat :=
  size + align * 2 ^ 20 + ints % 2 ^ 16 * 2 ^ 28 + floats % 2 ^ 16 * 2 ^ 44
def cShapeSize (s : Nat) : Nat := s % 2 ^ 20
def cShapeAlign (s : Nat) : Nat := s / 2 ^ 20 % 2 ^ 8
def cShapeInts (s : Nat) : Nat := s / 2 ^ 28 % 2 ^ 16
def cShapeFloats (s : Nat) : Nat := s / 2 ^ 44 % 2 ^ 16
/-- The shape of a scalar of `n` bytes, a float or not. -/
def cScalarShape (n : Nat) (float : Bool) : Nat :=
  let bytes := 2 ^ (min n 16) - 1
  if float then cShape n n 0 bytes else cShape n n bytes 0

/-- What a C function gives or takes, besides a whole number's width (so
many bits, with a sign if positive), a double (1000) and a float (1001): a
struct by value, its shape given beside (`cStructKind`, as what a foreign
call gives); an address (`cPointerKind`, in a C signature); and a shape
itself, every one of which is at least `cShapeLeast`. -/
def cStructKind : Int := 2000
def cPointerKind : Int := 2002
def cShapeLeast : Nat := 2 ^ 20

/-- What a name `let name` binds is written as, told from a constant of its
spelling (`Pattern.marked .letBind`). -/
def letSuffix : String := "%let"

def textCharName : String := "%char"

/-- A name without the module it is in: how a value is shown. -/
def lastSegment (name : String) : String :=
  match name.splitOn "::" with
  | [] => name
  | parts => parts.getLast!

/-- The function of an implementation: `method` of `trait` for `head`. -/
def implFnName (trait : String) (head : Traits.Head) (method : String) : String := s!"{trait}::{method}@{head.spell}"

/-- The function that makes an implementation a value. -/
def implDictName (trait : String) (head : Traits.Head) : String := s!"impl {trait} for {head.spell}"

/-- The functions the elaborator writes of how a type's values are
destroyed (`Elab.destroyFns`): its own `Drop` and then its parts', and its
parts alone. -/
def destroyFromName (head : Traits.Head) : String := "%destroy from " ++ head.spell
def destroyFieldsName (head : Traits.Head) : String := "%fields " ++ head.spell

/-- A written type with each type directly in it made by `f`. -/
def TypeExpr.mapParts (f : TypeExpr → TypeExpr) : TypeExpr → TypeExpr
  | .name x args => .name x (args.map f)
  | .tuple args => .tuple (args.map f)
  | .fn ps r => .fn (ps.map f) (f r)
  | .performs r effects => .performs (f r) (effects.map fun (e, args) => (e, args.map f))
  | .performsOpen r effects => .performsOpen (f r) (effects.map fun (e, args) => (e, args.map f))
  | .ref uniq t life => .ref uniq (f t) life
  | .proj j x args => .proj j x (args.map f)
  | .paramAssoc p x args => .paramAssoc p x (args.map f)
  | t => t

/-- The types directly in a written type. -/
def TypeExpr.parts : TypeExpr → List TypeExpr
  | .name _ args | .tuple args | .proj _ _ args | .paramAssoc _ _ args => args
  | .fn ps r => ps ++ [r]
  | .performs r effects | .performsOpen r effects => r :: effects.flatMap (·.2)
  | .ref _ t _ => [t]
  | _ => []

/-- A type with `Self` written out as the type an implementation is for. -/
partial def TypeExpr.withSelf (self : TypeExpr) : TypeExpr → TypeExpr
  | .name "Self" [] => self
  | t => t.mapParts (withSelf self)

/-- A type with each of the named parameters replaced. -/
partial def substTypeExpr (m : List (String × TypeExpr)) : TypeExpr → TypeExpr
  | .name x [] => (m.lookup x).getD (.name x [])
  | .lifetime x => (m.lookup x).getD (.lifetime x)
  | .ref uniq t life =>
    -- A lifetime parameter is replaced by the lifetime it is given.
    let life := match life.bind fun l => m.lookup l with
      | some (TypeExpr.lifetime l) => some l
      | _ => life
    .ref uniq (substTypeExpr m t) life
  | t => t.mapParts (substTypeExpr m)

/-- A type as it is written in the name of a trait at its arguments,
`From<Option<i64>>`: one spelling for one type. -/
partial def TypeExpr.spell : TypeExpr → String
  | .name x [] => x
  | .lifetime x => x
  | .name x args => s!"{x}<{", ".intercalate (args.map spell)}>"
  | .tuple args => s!"({", ".intercalate (args.map spell)})"
  | .fn ps r => s!"fn({", ".intercalate (ps.map spell)}) -> {spell r}"
  | .performs r _ | .performsOpen r _ => spell r
  | .ref uniq t _ => (if uniq then "&mut " else "&") ++ spell t
  | .never => "!"
  | .hole => "_"
  | .param x => x
  | .general n => s!"?{n}"
  | .rigid x owner => s!"'{x}@{owner}"
  | .paramAssoc p x [] => s!"{p}::{x}"
  | .paramAssoc p x args => s!"{p}::{x}<{", ".intercalate (args.map spell)}>"
  | .condition owner base nth args ty =>
    let named := if nth == 0 then base else s!"{base}#{nth}"
    let key := if args.isEmpty then named else s!"{named}<{", ".intercalate (args.map spell)}>"
    s!"'%condition:{owner}:{key}:{spell ty}"
  | .proj j x [] => s!"<#{j}>::{x}"
  | .proj j x args => s!"<#{j}>::{x}<{", ".intercalate (args.map spell)}>"
  | .asked i => s!"#{i}"

/-- A trait at its arguments, as an implementation of it is known, and a
bound that asks for one: `From<i64>`, or the second of two implementations
of `Get` written alike for one type, `Get#1<T>` (`fillDefaults`). Without
arguments and number it is the trait itself. -/
structure TraitKey where
  /-- The trait's own name. -/
  base : String
  /-- Which of the implementations written alike for one type, from 0. -/
  nth : Nat := 0
  /-- The arguments it is at, as they tell one key from another
  (`TypeExpr.keyed`; a type not known yet is the name of its variable,
  `?3`). -/
  args : List TypeExpr := []
  /-- The same as written, lifetimes and all: what an implementation gives
  its trait (not part of what the key is). -/
  written : List TypeExpr := []
  /-- Its identity: its number in the table of names (`Names.nodes`, the
  trait's, which and its arguments' numbers: `Names.numberKey`), where it
  has one; until then (as the front end writes it), or where an argument is
  not known yet, a number from `writtenFrom` on made of the trait, which
  and the arguments (`TraitKey.idOf`). Two keys are one where the numbers
  are. Made with the key (`of`, `at`), so that no key is made without it. -/
  id : Nat
  /-- The number the table gives the trait's name, once the key is
  numbered (`Names.numberKey`); 0 until then. -/
  trait : Nat := 0
  deriving Inhabited

/-- Where the numbers of keys made of what is written start: past every
number the table gives. -/
def TraitKey.writtenFrom : Nat := 1 <<< 64

/-- The identity of the key of `base`'s `nth` at `args` (keyed), as written. -/
def TraitKey.idOf (base : String) (nth : Nat) (args : List TypeExpr) : Nat :=
  TraitKey.writtenFrom + (mixHash (mixHash (hash base) (hash nth)) (hash args)).toNat

instance : BEq TraitKey := ⟨fun a b => a.id == b.id⟩
instance : Hashable TraitKey := ⟨(hash ·.id)⟩

/-- A type as it tells one key from another: what it is written as, without
the lifetimes of its references and what its callables perform (what
`TypeExpr.spell` shows of it). -/
partial def TypeExpr.keyed : TypeExpr → TypeExpr
  | .ref uniq t _ => .ref uniq t.keyed none
  | .performs r _ => r.keyed
  | t => t.mapParts TypeExpr.keyed

/-- The trait itself, at no arguments. -/
def TraitKey.of (base : String) : TraitKey := { base, id := TraitKey.idOf base 0 [] }

/-- The trait at arguments, the `nth` implementation written alike. -/
def TraitKey.at (base : String) (nth : Nat) (args : List TypeExpr) : TraitKey :=
  let keyed := args.map TypeExpr.keyed
  { base, nth, args := keyed, written := args, id := TraitKey.idOf base nth keyed }

/-- The same trait at arguments written anew, each by `f`. -/
def TraitKey.mapWritten (k : TraitKey) (f : TypeExpr → TypeExpr) : TraitKey :=
  .at k.base k.nth (k.written.map f)

/-- Is it the trait itself, at no arguments? -/
def TraitKey.plain (k : TraitKey) : Bool := k.nth == 0 && k.args.isEmpty

/-- As it is written: `From<i64>`. -/
def TraitKey.shown (k : TraitKey) : String :=
  if k.args.isEmpty then k.base else s!"{k.base}<{", ".intercalate (k.args.map (·.spell))}>"

/-- As one name, for what is named after it in Core (the dictionary of an
implementation, `implDictName`): `Get#1<T>`. -/
def TraitKey.spelled (k : TraitKey) : String :=
  let named := if k.nth == 0 then k.base else s!"{k.base}#{k.nth}"
  if k.args.isEmpty then named else s!"{named}<{", ".intercalate (k.args.map (·.spell))}>"

instance : ToString TraitKey := ⟨TraitKey.spelled⟩

/-- The number of `n`, which the table has once this is done. -/
def Names.internNode (t : Names) (n : Node) : Names × UInt64 :=
  ({ t with nodes := t.nodes.insertIfNew n.id n }, n.id)

/-- A type as a key's argument writes it (`TypeExpr.keyed`), as its number in
the table; none where it names what the table does not (a type not known
yet, `?3`, or a type parameter of what is being declared). -/
partial def Names.typeNode (t : Names) : TypeExpr → Option (Names × UInt64)
  | .name x args => do
    let i ← t.ids[x]?
    let (t, parts) ← args.foldlM (fun (t, out) a => do
      let (t, j) ← t.typeNode a
      pure (t, out.push j)) (t, #[])
    some (t.internNode (.con i parts))
  | .tuple args => do
    let (t, parts) ← args.foldlM (fun (t, out) a => do
      let (t, j) ← t.typeNode a
      pure (t, out.push j)) (t, #[])
    some (t.internNode (.tuple parts))
  | .fn ps r => do
    let (t, parts) ← ps.foldlM (fun (t, out) a => do
      let (t, j) ← t.typeNode a
      pure (t, out.push j)) (t, #[])
    let (t, out) ← t.typeNode r
    some (t.internNode (.fn parts out))
  | .ref uniq inner _ => do
    let (t, j) ← t.typeNode inner
    some (t.internNode (.ref uniq j))
  | .rigid name owner => do
    let o ← t.ids[owner]?
    some (t.internNode (.param name o))
  | _ => none

/-- The key with its number in the table (`TraitKey.id`), where its trait
and every argument have one; as it was, where not. -/
def Names.numberKey (t : Names) (k : TraitKey) : Names × TraitKey :=
  match t.ids[k.base]? with
  | none => (t, k)
  | some b =>
    let k := { k with trait := b }
    let numbered := k.args.foldlM (fun (t, out) a => do
      let (t, j) ← t.typeNode a
      pure (t, out.push j)) (t, (#[] : Array UInt64))
    match numbered with
    | some (t, args) =>
      let (t, i) := t.internNode (.trait b k.nth args)
      (t, { k with id := i.toNat })
    | none => (t, k)


/-- The type a tuple of one or more is as its first and the tuple of the
rest, `(H, ..R)` (`Traits.consHead`, the same name). -/
def consHead : String := "%Cons"

/-- The type a tuple of one or more is as the tuple of all but its last and
its last, `(..G, X)`. -/
def snocHead : String := "%Snoc"

/-- `..P` as a callable's arguments, `Fn<(..P)>`: as many as the tuple `P`
has, of its types. -/
def spreadParams : String := "%Spread"

/-- The type an implementation is for, from the name it is made with and its
arguments: see `Ty.head` in the checker for the names. Of one for every
type, `impl<T: Show> Print for T`, its one argument `T`. Of one for
functions, they perform `row` (`ImplOf.row`). -/
def selfTypeOf (head : Traits.Head) (args : List TypeExpr) (row : List (String × List TypeExpr) := []) : TypeExpr :=
  let result := fun (r : TypeExpr) => if row.isEmpty then r else .performs r row
  match head, args with
  | .tuple _, _ => .tuple args
  | .fn _, _ => .fn args.dropLast (result (args.getLast?.getD (.tuple [])))
  -- (`fn(..P) -> R`: the functions of as many arguments as `P` has.)
  | .anyFn, [ps, r] => .fn [.name spreadParams [ps]] (result r)
  | .ref uniq, _ => .ref uniq (args.headD (.tuple [])) none
  | .blanket, _ => args.headD (.tuple [])
  | h, _ => .name h.spell args

/-- The function that works out the constant `name` at compile time (its
body says it is one, `Body.comptime`). -/
def constFnName (name : String) : String := name ++ "$const"

/-- The function that computes the top-level `let` `name` where it is used
(`Mark.global`). -/
def letFnName (name : String) : String := name ++ "$let"

/-- Is this the function of a top-level `let` (`letFnName`)? -/
def isLetFn (name : String) : Bool := name.endsWith "$let"



/-- The trait every type has of being destroyed, and its one function. The
compiler's own: where a value is let go, its type's function is called, and a
function that lets go of a value of a type it is generic in is given that
type's, as it is given any trait's functions. -/
def destroyTrait : String := "%Destroy"

/-- The same, as a key (`TraitKey`). -/
def destroyKey : TraitKey := { base := destroyTrait, id := builtinKeys[0]!.id.toNat, trait := (builtinId? destroyTrait).getD 0 }

/-- `Drop`'s key, as the table has it first (`builtinKeys`). -/
def dropKey : TraitKey := { base := "Drop", id := builtinKeys[1]!.id.toNat, trait := (builtinId? "Drop").getD 0 }

/-- The prelude's intrinsics that make a whole number a scalar as it is,
`u8_of`, each by the name it is declared with, with the type it makes: what
a scalar's value is written with (`scalarValue`), and read as. -/
def scalarMakers : Std.HashMap String String :=
  scalars.foldl (fun m (t, _) => m.insert (t ++ "_of") t) {}

/-- The same as a pattern. -/
def textPattern (codes : List Nat) : Pattern :=
  codes.foldr (fun (c : Nat) rest =>
      .ctor (.text textCharName) (some "%prelude::%Text") [.scalar "char" (c : Int), rest])
    (.ctor (.text textEndName) (some "%prelude::%Text") [])

/-- `self_name()` in an implementation for every type: in its copy for each
type, the type's name, as a text (what Rust's `type_name::<Self>()` names
the type by, without its path). -/
def selfNameFn : String := "self_name"

/-- The prelude's trait of a type with one runtime representation, no
payload and no finalizer (the specification's `nil_represented`): written
out for each type that is (`writeNils`). -/
def nilTrait : String := "NilRepresented"

def destroyFn : String := "%destroy"

/-- The types every program can destroy that no program declares: `i64`,
callables, references, the scalars and tuples of up to 64 (`Check.declareTraits`). -/
def destroyHeads : List Traits.Head :=
  [.named "i64", .callable, .reference] ++ scalars.map (fun (n, _) => .named n) ++ (List.range 65).map .tuple

/-- The names of how `head`'s values are destroyed: the implementation's
value and function, and the elaborator's functions (`destroyFromName`,
`destroyFieldsName`). -/
def destroyNames (head : Traits.Head) : List String :=
  [implDictName destroyTrait head, implFnName destroyTrait head destroyFn, destroyFromName head, destroyFieldsName head]


/-- Said of a block, as `spreadMark` is: it is written where a value that is
no callable is wanted, so it is run there and is its value. -/
def nowMark : String := "%now"

/-- Said of a block, where the names of what an `is` found are said: its
clauses each take one tuple, and it is given where a callable of that many
arguments is wanted, so each clause takes the arguments as its tuple's parts. -/
def spreadMark : String := "%spread"

/-- `<T as Trait>::Name`, the type or row the trait leaves to `T`'s
implementation under that name, is the type `%assocOf<T, Trait, Name>`. -/
def assocOfMark : String := "%assocOf"

/-- In a written row, the row parameter that stands for the rest of it. -/
def rowMark : String := "%row"

/-- The type parameter a function written `-> !` gives: whatever is wanted. -/
def neverParam : String := "%never"

/-- What the parser wraps the functions of `impl Type { .. }` in, on their way
to the module the implementation is written in. -/
def inherentMark : String := "%inherent"

/-- `Type<A>::f(..)`: the type written before `::`, the first of the types
a call is written with (`%ownAt(Type<A>)`, `Mark.inst`), until the front
end finds which of `f`'s type parameters it sets (`Flat.ownAtCalls`). -/
def ownAtMark : String := "%ownAt"

/-- Is this name a lifetime's, `'a`, as it is written? The parser's: what
it reads it as is said after (`TypeParam.kind`, `TypeExpr.lifetime`,
`BoundKind.outlives`). -/
def isLifetime (p : String) : Bool := p.startsWith "'"

/-- A type parameter as it is written in a list of them. -/
def TypeParam.written (p : TypeParam) : String :=
  match p.kind with
  | .row => s!"{p.name}: EffectRow"
  | _ => if p.outlives.isEmpty then p.name else s!"{p.name}: {" + ".intercalate p.outlives}"

/-- The names of the types and lifetimes a parameter list declares, in
order: what a use gives arguments for (a row's is not among them). -/
def genericParams (ps : List TypeParam) : List String :=
  ps.filterMap fun p => if p.kind == .type || p.kind == .life then some p.name else none

/-- The parameter where a type's argument is written: a lifetime as one,
`'a`, a type by its name. -/
def TypeParam.asType (p : TypeParam) : TypeExpr :=
  if p.kind == .life then .lifetime p.name else .name p.name []

/-- An argument of an implementation's head, one of its parameters by name,
written as a type (`TypeParam.asType`). -/
def argOf (ps : List TypeParam) (a : String) : TypeExpr :=
  match ps.find? (·.name == a) with
  | some p => p.asType
  | none => .name a []

/-- The types and lifetimes a parameter list declares, in order, each with
what it is. -/
def generics (ps : List TypeParam) : List TypeParam :=
  ps.filter fun p => p.kind == .type || p.kind == .life

/-- The names of the types alone a parameter list declares. -/
def typeParamNames (ps : List TypeParam) : List String :=
  ps.filterMap fun p => if p.kind == .type then some p.name else none

/-- Of the types and lifetimes a list declares, which are lifetimes. -/
def lifeKinds (ps : List TypeParam) : List Bool :=
  (generics ps).map (·.kind == .life)

/-- The rows a parameter list declares. -/
def rowParams (ps : List TypeParam) : List String :=
  ps.filterMap fun p => if p.kind == .row then some p.name else none

/-- The parameters a declared type's use gives arguments for, in order: its
types, lifetimes and rows of effects (`struct S<e: EffectRow>`, `S<{Log}>`).
A function's rows are not given: they are found. -/
def typeArgParams (ps : List TypeParam) : List TypeParam :=
  ps.filter fun p => p.kind == .type || p.kind == .life || p.kind == .row

/-- Each lifetime said to outlive another, `'b: 'a`, as the two. -/
def outlivesOf (ps : List TypeParam) : List (String × String) :=
  ps.flatMap fun p => p.outlives.map (p.name, ·)

/-- The list with what `where` says of its lifetimes, `'b: 'a`, said of
each. -/
def TypeParam.outliving (ps : List TypeParam) (pairs : List (String × String)) : List TypeParam :=
  ps.map (fun p => { p with outlives := p.outlives ++ (pairs.filter (·.1 == p.name)).map (·.2) })
    ++ (pairs.filter fun (l, _) => !ps.any (·.name == l)).map fun (l, s) =>
      { name := l, kind := .undeclared, outlives := [s] }

/-- An operation of an effect. -/
structure OpDecl where
  name : String
  payload : List TypeExpr
  /-- The type the operation returns to its performer, if written. -/
  result : Option TypeExpr
  /-- Declared `-> !`: the operation never returns. -/
  terminal : Bool
  /-- How often its resumption is to be used, where written before the name:
  the fewest times and the most, none for no limit. -/
  quantity : Option (Nat × Option Nat) := none
  /-- Lifetimes of its own, `read<'a>(Path<'a>)`: each performance has its
  own. -/
  lifetimes : List String := []

inductive Assoc where
  | left
  | right
  | non
  deriving BEq

/-- Operator fixities declared by the program. -/
structure Fixities where
  infixes : List (String × Nat × Assoc) := []
  prefixes : List (String × Nat) := []
  /-- The function an operator stands for where a declaration says, `prefix 9
  - = negate`: the operator, whether as a prefix, and the function. One
  symbol can so be one function before a value and another between two. -/
  bound : List (String × Bool × String) := []
  deriving BEq

/-- The function an operator stands for: itself, unless a declaration says. -/
def Fixities.function (fix : Fixities) (op : String) (asPrefix : Bool) : String :=
  match fix.bound.find? fun (o, p, _) => o == op && p == asPrefix with
  | some (_, _, f) => f
  | none => op

/-- A whole number as a type, for the length of a `[T; N]`: its bits from the
lowest, `B1<B0<B1<Z>>>` for five. Each number is one type. -/
partial def numberType : Nat → TypeExpr
  | 0 => .name "%lang::Z" []
  | n => .name (if n % 2 == 0 then "%lang::B0" else "%lang::B1") [numberType (n / 2)]

/-- What a bound is, as the parser reads it: a trait asked of a type
parameter, or one of the language's own (`Fn<..>`, `RunsIn<..>`, `Use<..>`,
`Environment`, `Label`, `Returns`), or a lifetime it lasts as long as
(`T: 'a`). -/
inductive BoundKind where
  | trait | fn | runsIn | use | environment | label | returns | outlives
  deriving BEq, Hashable, Inhabited, Repr

/-- The kind of the bound written `T: name`, as the parser reads it. -/
def BoundKind.ofWritten (name : String) : BoundKind :=
  match name with
  | "Fn" => .fn
  | "RunsIn" => .runsIn
  | "Use" => .use
  | "Environment" => .environment
  | "Label" => .label
  | "Returns" => .returns
  | _ => if name.startsWith "'" then .outlives else .trait

/-- A bound of the language's own, not a trait of the program's. -/
def BoundKind.sealed : BoundKind → Bool
  | .trait => false
  | _ => true

/-- A callable's bound: `Fn`, `RunsIn` or `Label`. -/
def BoundKind.callable : BoundKind → Bool
  | .fn | .runsIn | .label => true
  | _ => false

/-- `subject: Trait<args, Name = Type>` written of a type parameter of a
function. The compiler's own: `F: Fn<(A, B), Output = R, Effects = {E}>`, a
callable taking those and giving that, its arguments here taken out of their
tuple; `F: RunsIn<Access, (A, B), Output = R>`, such a callable that runs in
the environment `Access` names (`E`, `&E` or `&mut E`), the access first among
`args`; `E: Environment<'e>`; and `E: Use<[lower, upper]>`, how often the
environment is used. -/
structure Bound where
  subject : String
  /-- Said of a type and not of a type parameter (`subject` then only tells
  it from others): what a default's signature asks of a type made of
  `Self`, `<Self::Components as Registers<S>>::Out` of
  `Self::Components: Registers<S>`. -/
  subjectTy : Option TypeExpr := none
  trait : String
  args : List TypeExpr := []
  assoc : List (String × TypeExpr) := []
  quantity : Option (Nat × Option Nat) := none
  /-- `for<'a>` before a callable bound: the lifetimes it is asked for at
  every one of. -/
  ranked : List String := []
  /-- What it is (`BoundKind`), as the parser read it. -/
  kind : BoundKind := .trait

/-- `for<'a, 'b> fn(&'a T) -> &'a T`, a callable that takes any lifetimes for
those named, is the type `%for<'a, 'b, fn(&'a T) -> &'a T>`. -/
def rankedMark : String := "%for"

namespace Flat

/-- Where a node is in its body's arrays. -/
abbrev ExprId := Nat
abbrev StmtId := Nat
abbrev ClauseId := Nat

deriving instance BEq for Pattern

/-- An expression, its parts by place in its body. -/
inductive FExpr where
  | int (n : Int)
  /-- A variable, function, constructor, operation or constant, optionally qualified. -/
  | name (qual : Option String) (name : Ident)
  /-- The label `@name` as a value. -/
  | label (name : Ident)
  /-- A call. One written in the source has an identity that is not zero, by
  which the checker can tell the elaborator about its arguments.

  A value built by field names, `Point { y: 2, x: 1 }`, leaves the parser as
  the call `Point(%record, %field:y(2), %field:x(1))`; where the program's
  names are resolved it becomes `Point(1, 2)`, computed in the order written. -/
  | call (id : Nat) (f : ExprId) (args : Array ExprId)
  /-- `tail f(args)`. -/
  | tailCall (id : Nat) (f : ExprId) (args : Array ExprId)
  | tuple (args : Array ExprId)
  /-- `e.N`. -/
  | proj (e : ExprId) (idx : Nat)
  /-- A callable literal: one or more clauses. A plain block is one clause with
  no parameters. A literal written in braces has an identity that is not zero,
  by which the checker can tell the elaborator about it. -/
  | closure (id : Nat) (clauses : Array ClauseId)
  /-- `handle subject { arms }`. -/
  | handle (subject : ExprId) (arms : Array ClauseId)
  /-- `@name { body }`. -/
  | labelScope (name : Ident) (body : Array StmtId)
  /-- `&x` or `&mut x`: a shared or a unique reference to a mutable variable. -/
  | ref (uniq : Bool) (name : Ident)
  /-- `*e`: the value a reference points to. -/
  | deref (e : ExprId)
  /-- `&mut *e` or `&*e`: a reference borrowed from the reference `e`. -/
  | reborrow (uniq : Bool) (e : ExprId)
  /-- `&x.0` or `&mut x.left.0`: a reference to a field of what a mutable
  variable holds, or of what a reference points to, the field found by going
  through `path`, each step a field's number or its name. With `star` it was
  written `&(*x).0`, which only a reference can be. `id` tells this borrow from
  every other. -/
  | refField (id : Nat) (uniq : Bool) (name : Ident) (path : List PathStep) (star : Bool)
  /-- `e.name`: the field of that name. `id` tells this read from every other. -/
  | fieldOf (id : Nat) (e : ExprId) (name : Ident)
  /-- A mark, the callee of the call it is said of: `%as(value, type)`. -/
  | mark (m : Mark)
  /-- A type among expressions, where one is written: `%as(value, type)`. -/
  | type (t : TypeExpr)
  deriving Inhabited, Hashable, BEq

/-- A statement, its parts by place in its body. -/
inductive FStmt where
  | let_ (pat : Pattern) (value : ExprId)
  | expr (e : ExprId)
  /-- `defer e;`: run `e` when the rest of the block is left, by any path. -/
  | defer (e : ExprId)
  /-- `let mut x = e;`: a variable that can be assigned and borrowed. -/
  | letMut (name : Ident) (value : ExprId)
  /-- `x = e;` or `*p = e;`. -/
  | assign (target : ExprId) (value : ExprId)
  /-- A statement together with where it starts in the source. -/
  | located (line col : Nat) (s : StmtId)
  deriving Inhabited, Hashable, BEq

/-- A clause: its patterns, and its body's statements by place. -/
structure FClause where
  pats : List Pattern
  body : Array StmtId
  deriving Inhabited, Hashable, BEq

/-- What a local the front end makes is for, where something reads that
(`Body.made`): the value a dot call is made on, named for the call
(`Mark.held`, of the call numbered `call`); what a field is borrowed
through (`Mark.through`); a value clauses that bind by reference are given
(`ByRef`), or are given again after one reached through a reference in it
and was not for what it found; an operand of a comparison, named for it
(`Flat.receiverExpr`). -/
inductive MadeAs where
  | receiver (call : Nat)
  | through
  | given
  | again
  | compared
  deriving Inhabited, Hashable, BEq, Repr

/-- A declaration's body: its nodes, each kind in an array of its own, and
its own clauses (`roots`). -/
structure Body where
  exprs : Array FExpr := #[]
  stmts : Array FStmt := #[]
  clauses : Array FClause := #[]
  roots : Array ClauseId := #[]
  /-- Each node's identity, which no writing of the body again moves (as
  Rust's `HirId`): a node made anew is known by its place where it is made;
  one written again where it changed keeps the one it was made from; one a
  decision writes from what it carries is known in a space of the
  decision's own (`Body.pushAt`). What the checker finds of a node is kept
  by it (`Check.St.scalarLits`), so the elaborator, whose body has not the
  nodes the checker made to read it, finds it. -/
  ids : Array Nat := #[]
  /-- Above every identity a node of the body has had: what a node made
  without one is known by, so that no two are known alike, also once the
  body is written again with fewer (`Flat.Body.compact`). -/
  idTop : Nat := 0
  /-- The locals the front end made that something reads what they are
  for of, with that. -/
  made : Array (Ident × MadeAs) := #[]
  /-- Of the function a constant or a `const { .. }` block is worked out
  by, which (said where the parser makes it). -/
  comptime : Option ConstOf := none
  /-- Of the value of a top-level `let` or `const`, and of the function a
  constant is worked out by, where it is written: what is said of it is
  said there. -/
  at_ : Option Here := none
  /-- Of a function's body, the name it was written with, which its label
  `@f` is (said where the parser reads it): its name in the program is
  another, `m::f`, `T::f`, or of one written in a block, a name of its
  own. Once names are resolved, the local the label is. -/
  label : Option Ident := none
  /-- The names it names that are constructors or constants, not variables,
  as the resolver found them: what a pass after it asks of a name
  (`isValueName`). -/
  values : Array Ident := #[]
  /-- The text of each local, by its number (`Ident.loc`): only to be
  shown. -/
  locals : Array String := #[]
  /-- Of each block written after an `is` among a call's arguments (by its
  identity), the locals it has the names that `is` binds as, where it is
  given what the `is` found (`Check.checkArg`). -/
  packed : Array (Nat × List (String × Ident)) := #[]
  /-- Of a function of `impl<..> Type<..> { .. }`, the type it is a
  function of, at its type parameters: what `Type<A>::f(..)` matches the
  type written against (`Flat.ownAtCalls`). -/
  ownSelf : Option TypeExpr := none
  deriving Hashable, BEq

/-- What the local `x` the front end made is for, where that is read. -/
def Body.madeAs? (b : Body) (x : Ident) : Option MadeAs := (b.made.find? (·.1 == x)).map (·.2)

/-- Is `x` a constructor or a constant where the body names it, as the
resolver found? -/
def Body.isValueName (b : Body) (x : Ident) : Bool := b.values.contains x

/-- `x` made for `what`. -/
def Body.noteMade (b : Body) (x : Ident) (what : MadeAs) : Body := { b with made := b.made.push (x, what) }

/-- A new local, shown as `text`. -/
def Body.newLocal (b : Body) (text : String) : Ident × Body :=
  (.loc b.locals.size, { b with locals := b.locals.push text })

/-- How the name `x` is shown: a local's text, or the name's. -/
def Body.shown (b : Body) (x : Ident) (names : Names := {}) : String :=
  match x with
  | .text s => s
  | .loc i => b.locals.getD i s!"%local{i}"
  | .glob i => ((names.infos[i]?).map (·.text)).getD s!"%global{i}"

/-- Above the identities of the nodes the checker makes to read a body:
those the elaborator makes, which the checker's types are not of, are
known from here on (`Check.Blocks`), so that no node of the one is
taken for one of the other's. -/
def elabIdBase : Nat := 1 <<< 41

/-- Where the identities of the blocks the checker writes for a function
named as a value start (`Elab.etaNode`), each with its call after it: a
block's identity says it is one. -/
def etaBase : Nat := 700000000000000

/-- Is the block numbered `id` one written for a function named as a value? -/
def isEtaBlock (id : Nat) : Bool := etaBase ≤ id && id < 3 * etaBase

/-- The identity under which the checker keeps a function's own type among
its expressions' (`Check.St.bodyTys`): no node's. -/
def selfNode : Nat := 1 <<< 62

/-- The identity under which the checker keeps an implementation's
function's `Self`, of the implementation's type parameters: no node's. -/
def implSelfNode : Nat := selfNode - 1

/-- The identity under which the checker keeps the type of what runs a
handled computation (a callable of nothing that performs what is handled),
the node `id` being the computation: no node's. -/
def thunkNode (id : Nat) : Nat := selfNode + 1 + id

/-- The identity of the node `e` (`Body.ids`). -/
@[inline] def Body.idOf (b : Body) (e : ExprId) : Nat := b.ids.getD e e

/-- `n` added, known by `id`, or by its place. -/
@[inline] def Body.add (b : Body) (n : FExpr) (id : Option Nat := none) : ExprId × Body :=
  let e := b.exprs.size
  -- (A body made without them, its nodes known by their places.)
  let ids := if b.ids.size == e then b.ids else b.ids ++ (List.range' b.ids.size (e - b.ids.size)).toArray
  let top := max b.idTop e
  let i := id.getD top
  -- (One known in a space of its own, from `selfNode` on, `Elab.refPatsNode`,
  -- raises nothing: what is made anew is not known in that space.)
  (e, { b with exprs := b.exprs.push n, ids := ids.push i, idTop := if i ≥ selfNode then top else max top (i + 1) })

end Flat

/-- A condition of an implementation, after `where` or in `impl<T: Show>`:
a trait asked of one of its type parameters, or of a type made of them. -/
structure Cond where
  /-- The type parameter it is of; where it is of a type made of them
  (`subjectTy`), a name of its own, `%subject{k}`. -/
  subject : String
  /-- The type it is of, where that is no type parameter: `(A, B): Apart`. -/
  subjectTy : Option TypeExpr := none
  /-- The trait, at the arguments written: `R: Get<T>`. -/
  trait : TraitKey
  /-- What it says the trait leaves to the implementation for it:
  `I: Iterator<Item = A>`. -/
  equal : List (String × TypeExpr) := []
  deriving Inhabited, Hashable

/-- `subject: trait`, of a type parameter, at no arguments. -/
def Cond.of (subject trait : String) : Cond := { subject, trait := .of trait }

/-- The same condition with each type in it written anew by `f`. -/
def Cond.mapTypes (c : Cond) (f : TypeExpr → TypeExpr) : Cond :=
  { c with subjectTy := c.subjectTy.map f, trait := c.trait.mapWritten f,
           equal := c.equal.map fun (n, t) => (n, f t) }

/-- The same, in a monad. -/
def Cond.mapTypesM {m : Type → Type} [Monad m] (c : Cond) (f : TypeExpr → m TypeExpr) : m Cond := do
  pure { c with subjectTy := ← c.subjectTy.mapM f, trait := .at c.trait.base c.trait.nth (← c.trait.written.mapM f),
                equal := ← c.equal.mapM fun (n, t) => do pure (n, ← f t) }

/-- A trait's function as the trait declares it: `fn name<generics>(params)
-> ret where B: Use<[..]>`. -/
structure MethodDecl where
  name : String
  params : List TypeExpr
  ret : Option TypeExpr
  /-- Its own type parameters, `fn map<B>(..)`. -/
  generics : List TypeParam := []
  /-- How often it uses a value of one of them, where it says:
  `B: Use<[0, *]>`. -/
  uses : List (String × Nat × Option Nat) := []
  /-- Written `const NAME: Type;`: a value each implementation says, which
  naming calls. -/
  constant : Bool := false
  deriving Inhabited, Hashable

/-- `impl<params> Trait<..> for Head<args> where context { methods }`: the
trait's functions for every type made with `head`, on the conditions in
`context`. (`α` is `Item`: what it gives.) -/
structure ImplOf (α : Type) where
  params : List TypeParam
  /-- The trait, at the arguments the implementation gives it. -/
  trait : TraitKey
  head : Traits.Head
  args : List String
  context : List Cond
  methods : List α
  /-- How often its functions use a value of a type parameter, where it
  says: `T: Use<[0, *]>`. -/
  uses : List (String × Nat × Option Nat) := []
  /-- The arguments of the head it fixes, by their place: `impl T for
  Option<Int>`, or one written for another name of a type. -/
  fixed : List (Nat × TypeExpr) := []
  /-- A copy, for one type, of an implementation for every type,
  `impl<T: Show> Print for T`: its type parameter `T` (`expandBlankets`). -/
  blanket : Option String := none
  /-- One the compiler wrote that is checked only where something asks it
  (`Reflect`, `Layout`). -/
  askedOnly : Bool := false
  /-- Of one for functions, what they perform, as written after the
  result: `impl<..P, R> Tr for fn(..P) -> R / {Console}`. None where nothing
  is written: functions that perform nothing. -/
  row : List (String × List TypeExpr) := []
  deriving Hashable

/-- What an attribute says of what it is written beside (`Item.attr`), and
what the item's names are of. -/
inductive Attr where
  /-- `#[intrinsic]` on a function: one of the machine's own. Its name. -/
  | intrinsic
  /-- `unsafe trait`: its implementations promise more than the checker
  sees. The trait. -/
  | unsafeTrait
  /-- `unsafe impl Trait for Type`: the promise. The trait and the type. -/
  | unsafeImpl
  /-- `impl !Trait for Type {}`: no implementation says otherwise. The trait
  and the type. -/
  | negativeImpl
  /-- A trait's `unsafe fn`. The trait and the function. -/
  | unsafeMethod
  /-- `#![no_std]` or `#![no_implicit_prelude]`: the text is read without
  the library's names. -/
  | bare
  /-- What a type has of its own, said where it is declared: a function or
  constant of `impl Type { .. }`, a constructor named with its type. The
  name it has, the type, and its own name. -/
  | own
  /-- `extern "C" fn` written in the language: a function C can call. The
  function, the symbol C knows it by (`#[export_name]`, else its name), the
  function that gives its C signature (`cSignatureOf`), the function C's
  whole numbers are given to on the Rust VM (`""` where there is none,
  `cEntryOf`), and `"pub"` where it is (exported, in `glorious headers`). -/
  | cExport
  /-- `#[repr(C)]` on a struct: its name, for `glorious headers`. -/
  | reprC
  /-- `#[link(name = "m")]` on an `extern` block: the library, linked with
  `-lm` natively. -/
  | link
  /-- `#[lang(key, ..)]` on a library declaration: the key the compiler
  knows it by (`langQual`), whatever it is named. The key and the name it is
  declared with; of a trait's function, the trait's name after; of an
  `enum`, each of its constructors' keys and names after, in order. -/
  | lang
  /-- `#[prelude]` on a library declaration: what every module of a program
  has, after what it declares and brings and the prelude. Its name, and an
  `enum`'s constructors' or an effect's operations' after. -/
  | prelude
  /-- `infix 4 == ref eq`: a comparison an operand of which is not copied
  is the function after `ref` of the two operands borrowed. The function
  the operator stands for and that one, as written. -/
  | byRef
  deriving Inhabited, Hashable, BEq, Repr

/-- What a type parameter is where a use does not write it, `struct S<T,
U = Vec<T>>` or `trait Add<R = Self>`: its place among the parameters
(`at_`), how many lifetimes come before it (a use that writes no lifetime
finds it by its place among the types), the parameters before it, which
it may name, and the type. -/
structure TypeDefault where
  at_ : Nat
  lives : Nat := 0
  earlier : List TypeParam
  ty : TypeExpr
  deriving Hashable, Inhabited

inductive Item where
  /-- An enum: its type parameters and its constructors with their fields. -/
  | enum (name : String) (params : List TypeParam) (ctors : List (String × List TypeExpr))
  /-- A struct with positional fields. -/
  | struct (name : String) (params : List TypeParam) (fields : List TypeExpr)
  | effect (name : String) (params : List TypeParam) (ops : List OpDecl)
  /-- A function: its type parameters, the annotation on each parameter and on
  the result where written, and its clauses, a flat body (`Flat.Body`). -/
  | fn (name : String) (params : List TypeParam) (annots : List (Option TypeExpr))
      (ret : Option TypeExpr) (body : Flat.Body)
  /-- `let Name = expr;`: a constructor alias or a constant, its value in a
  body of its own. -/
  | alias (name : String) (body : Flat.Body) (value : Flat.ExprId)
  /-- A fixity declaration; already collected before parsing. -/
  | fixity
  /-- `coerce name`: the function `name` is applied without being written, where
  a value of its parameter's type is found and one of its result's type
  expected. Where it is written, for what is said of it. -/
  | coerce (name : String) (at_ : Option Here)
  /-- `trait Name { fn method(A, B) -> R; ... }`: functions a type may have.
  `Self` in a method's types is the type that has them. -/
  | trait (name : String) (methods : List MethodDecl)
  /-- `impl<T, ...> Trait for Head<T, ...> where T: Other, ... { fn ... }`: the
  trait's functions for every type made with `Head`, on the conditions after
  `where`, each a type parameter and a trait it must have. -/
  | impl (i : ImplOf Item)
  /-- `impl Use<[lower, upper]> for Head {}`: how often a value of a declared
  type is to be used; no upper bound is `infinity`. -/
  | use (head : String) (lower : Nat) (upper : Option Nat)
  /-- The names of a constructor's fields, if it was declared with names, and
  for each field how far it is `pub` (none: not). Written out beside the
  declaration. -/
  | fieldNames (ctor : String) (names : List String) (pubs : List (Option PubScope))
  /-- `type Name<T> = Type;`: another way to write a type, not a new one. -/
  | typeAlias (name : String) (params : List TypeParam) (body : TypeExpr)
  /-- What a declared type's parameters are where a use does not write
  them, and the place of a last one written `..T`, which takes the rest of
  a use's arguments as one tuple: beside the declaration. -/
  | typeDefaults (type : String) (defaults : List TypeDefault) (variadic : Option Nat)
  /-- What an attribute says (`Attr`), of the names it is of. -/
  | attr (a : Attr) (names : List String)
  /-- What the resolver writes before the items of each module but the
  prelude's, with the module's key: each module is a unit of the program,
  checked after those it uses (`Driver.unitsOf`). -/
  | unit (key : String)
  /-- What a trait has beside its functions: the traits a type must have to
  have it (`trait Ord: Eq`), the functions it gives a body, which an
  implementation that does not give them gets, its own type parameters
  (`trait From<T>`), and the types an implementation is to say (`type Item;`). -/
  | traitInfo (name : String) (supers : List String) (defaults : List Item)
      (params : List TypeParam) (assocs : List String) (paramDefaults : List TypeDefault)
  /-- What is written of the type parameters of the function `fn`, beside
  the function. -/
  | bounds (fn : String) (bounds : List Bound)
  /-- `pub item`, `pub(crate) item`, `pub(super) item`: the item can be named
  from outside its module, as far as `scope` says. -/
  | pub (scope : PubScope) (item : Item)
  /-- A function that can be named only where `unsafe` is written. -/
  | unsafeFn (name : String)
  /-- `mod name { items }`, or `mod name;` for a module in a file of its own. -/
  | module (name : String) (body : Option (List Item))
  /-- `use a::b::name;`, `use a::b::name as other;` or `use a::b::*;`: names of
  another module, to be written here without their path. `use a::{b, c}` is one
  of these for each. -/
  | import (path : List String) (rename : Option String) (glob : Bool)

deriving instance Hashable for OpDecl, Bound, Item

/-- The items without the functions declared `#[intrinsic]`: a call of one is
the machine's operation, and its declaration is the checker's alone. -/
def Item.withoutIntrinsics (items : List Item) : List Item :=
  let own := items.filterMap fun
    | .attr .intrinsic [n] => some n
    | _ => none
  if own.isEmpty then items else items.filter fun
    | .fn n .. => !own.contains n
    | _ => true

/-- Every name a pattern could bind. -/
partial def patternNames : Pattern → List Ident
  | .var x => [x]
  | .ctor _ _ args | .marked _ args | .array args _ => args.flatMap patternNames
  | .tuple args => args.flatMap patternNames
  | _ => []

/-- A pattern with `Self` written out as the type an implementation is for. -/
partial def selfPattern (self : String) : Pattern → Pattern
  | .ctor name qual args =>
    .ctor (if name == .text "Self" then .text self else name) (if qual == some "Self" then some self else qual)
      (args.map (selfPattern self))
  | .tuple args => .tuple (args.map (selfPattern self))
  | .marked m args => .marked m (args.map (selfPattern self))
  | .array args rest => .array (args.map (selfPattern self)) rest
  | p => p

/-- How a name is used in what follows where it is bound: borrowed with `&`,
changed or borrowed with `&mut`, a field of it borrowed, bound again. -/
structure NameUse where
  shared : Bool := false
  changed : Bool := false
  fielded : Bool := false
  rebound : Bool := false
  /-- Its value is used where it is bound: in no callable written there. -/
  valued : Bool := false
  /-- Its value is used in a callable, which may run later, again or never. -/
  valuedInside : Bool := false
  /-- A part of it is read where it is, `x.f`: a look at it, as through a
  borrow, and not a use of the whole. -/
  looked : Bool := false
  /-- An element of it is read, `x[i]`: through a borrow, where it is not
  used otherwise. -/
  indexed : Bool := false
  deriving Inhabited

def NameUse.or (a b : NameUse) : NameUse :=
  ⟨a.shared || b.shared, a.changed || b.changed, a.fielded || b.fielded, a.rebound || b.rebound,
    a.valued || b.valued, a.valuedInside || b.valuedInside, a.looked || b.looked, a.indexed || b.indexed⟩

/-- What a callable's uses are to the code it is written in. -/
def NameUse.inside (u : NameUse) : NameUse :=
  -- (A name bound again in a callable is another name there: this one is
  -- still itself after it.)
  { u with valued := false, valuedInside := u.valued || u.valuedInside, rebound := false }

/-- Added to a field read's identity among the reads through a reference
(`derefReads`) where it is through two: a field of the element of a
`Vec<&T>`, read through the element's reference, `names[0].0`. -/
def derefTwice : Nat := 1152921504606846976

/-- The place of a field read by name before the type it is read from was
known: found from the name once the type is. -/
def partUnknown : Nat := 1000000000

/-- The names `mut name` binds in a pattern, and the pattern with each a
plain name. -/
partial def unmutPat : Pattern → Pattern × List Ident
  | .marked .mutBind [.var x] => (.var x, [x])
  | .marked m args =>
    let parts := args.map unmutPat
    (.marked m (parts.map (·.1)), parts.flatMap (·.2))
  | .ctor c q args =>
    let parts := args.map unmutPat
    (.ctor c q (parts.map (·.1)), parts.flatMap (·.2))
  | .tuple args =>
    let parts := args.map unmutPat
    (.tuple (parts.map (·.1)), parts.flatMap (·.2))
  | .array args rest =>
    let parts := args.map unmutPat
    (.array (parts.map (·.1)) rest, parts.flatMap (·.2))
  | p => (p, [])

/-- The type of a text written out as the parser writes it (`textValue`):
the prelude's, of names no program can write. -/
def textItem : Item :=
  .enum "%Text" [] [(textEndName, []), (textCharName, [.name "char" [], .name "%Text" []])]

end Glorious.Syntax
