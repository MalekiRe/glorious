module

public import Glorious.Syntax.Ast
public import Glorious.Syntax.FlatOps
public import Glorious.Syntax.Lexer
public import Glorious.Value
public import Glorious.Trace

/-!
# Parser

Recursive descent with precedence climbing. Operators and their fixities are
declared by the program, so they are collected from the token stream first.

Braces in expression position always denote a callable: `{ x => body }` and
`{ P => a, Q => b }` take one argument, a plain block `{ body }` takes none
unless one is expected of it, which the checker decides. `coerce name` declares
the function `name` a coercion. A
callable of several arguments is written `fn(x, y) { body }`. A block written
directly after a call is passed as its last argument, and `f { body }` calls `f`
with the block.
-/

public section

namespace Glorious.Syntax.Parse

structure PCtx where
  toks : Array Token
  fix : Fixities
  /-- The constructors declared with named fields, in any module: found
  before parsing, since `Point { x: 1 }` is otherwise a call given a block. -/
  records : List String := []
  /-- Added to the identity of each callable literal, so that the literals of
  texts parsed separately stay distinct. -/
  base : Nat
  /-- The parameters of the function being read that are numbers, `const N:
  Int`: such a name written as a value is the number. -/
  consts : List String := []
  /-- Whether the program has arrays of a length their type says, `[T; N]`:
  `[a, b, c]` is then whichever of the two kinds is wanted of it. -/
  fixed : Bool := false
  /-- The operators of each module of the program, where they are not the
  same in every module, and the module being read. -/
  tables : List (List String × Fixities) := []
  path : List String := []
  /-- The type parameters of the function being read, and what is written of
  them: a `const { .. }` block in it is a function of the module generic in
  them, worked out at compile time at the types each copy is made at. -/
  enclosing : List TypeParam × List Bound := ([], [])
  /-- Whether the function being read is a machine intrinsic (`#[intrinsic]`),
  declared with `;` for a body. -/
  intrinsic : Bool := false

/-- What the parser holds as it reads: where it is, the functions written
inside blocks so far (on their way to the module the block is in), and the
body of the declaration being read, which what it reads is put in as it is
read (`Flat.Body`). -/
structure PState where
  pos : Nat
  made : Array Item
  body : Flat.Body

/-- What the parser does: given what it reads from and what it holds, it fails
or gives a value with what it then holds. One monad of its own and not four
stacked: what Lean compiles of this file is a third the size. -/
@[expose] def P (α : Type) : Type := PCtx → PState → Except String (α × PState)

instance : Monad P where
  pure a := fun _ s => .ok (a, s)
  bind x f := fun ctx s =>
    match x ctx s with
    | .ok (a, s) => f a ctx s
    | .error e => .error e

instance : MonadReaderOf PCtx P where
  read := fun ctx s => .ok (ctx, s)

instance : MonadWithReaderOf PCtx P where
  withReader f x := fun ctx s => x (f ctx) s

instance : MonadStateOf (Array Item) P where
  get := fun _ s => .ok (s.made, s)
  set made := fun _ s => .ok ((), { s with made })
  modifyGet f := fun _ s =>
    -- (Taken out first, so that it is changed in place.)
    let made := s.made
    let s := { s with made := #[] }
    let (a, made) := f made
    .ok (a, { s with made })

instance : MonadStateOf Flat.Body P where
  get := fun _ s => .ok (s.body, s)
  set body := fun _ s => .ok ((), { s with body })
  modifyGet f := fun _ s =>
    let body := s.body
    let s := { s with body := {} }
    let (a, body) := f body
    .ok (a, { s with body })

/-- (Declared last: `get` and `set` with nothing said are of where the
parser is.) -/
instance : MonadStateOf Nat P where
  get := fun _ s => .ok (s.pos, s)
  set pos := fun _ s => .ok ((), { s with pos })
  modifyGet f := fun _ s =>
    let (a, pos) := f s.pos
    .ok (a, { s with pos })

/-- What is tried and fails leaves the parser where it was. -/
instance : MonadExceptOf String P where
  throw e := fun _ _ => .error e
  tryCatch x handle := fun ctx s =>
    match x ctx s with
    | .ok r => .ok r
    | .error e => handle e ctx s

instance {α : Type} : Inhabited (P α) := ⟨throw "parser: unreachable"⟩

def peekTok (k : Nat := 0) : P Token := do
  let ctx ← read
  let i ← get
  pure (ctx.toks[i + k]?.getD ⟨.eof, 0, 0⟩)

def peek (k : Nat := 0) : P Tok := do
  pure (← peekTok k).tok

def advance : P Unit := modify (· + 1)

/-- Was what was just closed written with a comma before its closing bracket?
`(x,)` is a tuple of one part, and `(x)` is `x` in brackets. -/
def closedAfterComma : P Bool := do
  let ctx ← read
  let i ← get
  pure (i ≥ 2 && (ctx.toks[i - 2]?.map (·.tok)) == some (.punct ","))

def failAt {α : Type} (msg : String) : P α := do
  let t ← peekTok
  throw s!"{t.line}:{t.col}: {msg}, found {t.tok.describe}"

def expectPunct (s : String) : P Unit := do
  if (← peek) == .punct s then advance else failAt s!"expected `{s}`"

def acceptPunct (s : String) : P Bool := do
  if (← peek) == .punct s then
    advance
    pure true
  else pure false

def expectIdent : P String := do
  match ← peek with
  | .ident s =>
    advance
    pure s
  | _ => failAt "expected a name"

/-- The rest of a path `a::b::c` whose first name was read: all its names. -/
partial def parsePathRest (first : String) : P (List String) := do
  match ← peek, ← peek 1 with
  | .punct "::", .ident y =>
    advance
    advance
    pure (first :: (← parsePathRest y))
  | _, _ => pure [first]

/-- A name, perhaps with the path of the module it is in, as one string. -/
def expectPath : P String := do
  pure ("::".intercalate (← parsePathRest (← expectIdent)))

/-- A path as the name at its end and what is before it. -/
def splitPath (segs : List String) : Option String × String :=
  match segs.reverse with
  | [] => (none, "")
  | [x] => (none, x)
  | x :: before => (some ("::".intercalate before.reverse), x)

/-- A whole number as written, with its sign: it has to fit in the widest
type of whole numbers there is (`i128` or `u128`). Whether it fits the type
it is of is the checker's to say, once that is known (`literalAt`,
`settleIntLits`): `let x: u64 = 18446744073709551615;`. -/
def plainInt (neg : Bool) (n : Nat) : P Int := do
  let v : Int := if neg then -(n : Int) else n
  unless Glorious.fits v 128 || Glorious.fits v (-128) do failAt s!"`{v}` does not fit in 128 bits"
  pure v

/-- A whole number written with a type, `5u8`: it has to fit, and is then a
value of that type. The type (none of an `i64`) and the number. -/
def typedInt (neg : Bool) (n : Nat) (suffix : String) : P (Option String × Int) := do
  let v : Int := if neg then -(n : Int) else n
  if suffix == "i64" then
    unless Glorious.fits v 64 do failAt s!"`{v}` does not fit in `i64`"
    return (none, v)
  match scalars.lookup suffix with
  | some (some width) =>
    unless Glorious.fits v width do failAt s!"`{v}` does not fit in `{suffix}`"
    -- 128 bits without a sign are held as the same bits with one.
    let held := if width == -128 && v ≥ 170141183460469231731687303715884105728
      then v - 340282366920938463463374607431768211456 else v
    pure (some suffix, held)
  | _ => failAt s!"`{suffix}` is not a type of whole numbers"

/-- The bits of the number `digits × 10^exp10` (negated with `neg`) of the
format, rounded once to it; none where it is too large to hold. -/
def floatBitsOf (format : Ieee.Format) (neg : Bool) (digits : Nat) (exp10 : Int) : Option Int :=
  let d : Int := if neg then -(digits : Int) else digits
  let bits := if digits == 0 then format.zeroBits neg else Ieee.ofDecimal format d exp10
  if bits == format.infBits neg then none else some (Ieee.ofBits bits)

/-- A number with a point or an exponent: the nearest number its type holds,
as its type and its bits. One too large to hold is an
error. -/
def floatBits (neg : Bool) (digits : Nat) (exp10 : Int) (suffix : String) :
    P (String × Int) := do
  let format ← if suffix == "" || suffix == "f64" then pure Ieee.binary64
    else if suffix == "f32" then pure Ieee.binary32
    else failAt s!"`{suffix}` is not a floating point type"
  let some bits := floatBitsOf format neg digits exp10 | failAt "this number is too large for its type"
  pure (if suffix == "f32" then "f32" else "f64", bits)

/-! ## The body being read

What is read is put in the body of the declaration it is in as it is read:
each expression, statement and clause a node there, named by its place. -/

open Flat (ExprId StmtId ClauseId FExpr FStmt FClause)

/-- Something made with the body being read. -/
def build {α : Type} (x : Flat.Build α) : P α := modifyGetThe Flat.Body fun b => x.run b

def mk (e : FExpr) : P ExprId := build (Flat.pushExpr e)
def mkS (s : FStmt) : P StmtId := build (Flat.pushStmt s)
def mkC (pats : List Pattern) (body : Array StmtId) : P ClauseId := build (Flat.pushClause ⟨pats, body⟩)

/-- What an expression read is. -/
def node (e : ExprId) : P FExpr := do pure ((← getThe Flat.Body).expr e)

def mkName (qual : Option String) (x : String) : P ExprId := mk (.name qual (.text x))

/-- A call of the function named `f`. -/
def callOf (id : Nat) (qual : Option String) (f : String) (args : Array ExprId) : P ExprId := do
  mk (.call id (← mkName qual f) args)

/-- The call marked `m` of `args`, `%as(value, type)`. -/
def markOf (id : Nat) (m : Syntax.Mark) (args : Array ExprId) : P ExprId := do
  mk (.call id (← mk (.mark m)) args)

/-- A value the parser writes of its own: a scalar, a text. -/
def gen (e : Flat.Gen.Expr) : P ExprId := build e.run

/-- Another copy of an expression read, for a second place it is written in:
no node is in two places. -/
def copy (e : ExprId) : P ExprId := do build (Flat.copyExpr (← getThe Flat.Body) e)

/-- A declaration's clauses read into a body of their own. -/
def bodyOf (clauses : P (Array ClauseId)) : P Flat.Body := do
  let outer ← modifyGetThe Flat.Body fun b => (b, {})
  let roots ← clauses
  let b ← modifyGetThe Flat.Body fun b => (b, outer)
  -- (Without what the reading made and left: what is kept is what is
  -- written.)
  pure { b with roots }.compact

/-- An expression read into a body of its own: a constant's value. -/
def valueOf (value : P ExprId) : P (Flat.Body × ExprId) := do
  let outer ← modifyGetThe Flat.Body fun b => (b, {})
  let e ← value
  let b ← modifyGetThe Flat.Body fun b => (b, outer)
  pure (b, e)

/-- What the library marks with `key` (`#[lang(key)]`), which the compiler
writes a literal, an index or a pattern with, whatever the program has in
scope (`langQual`). -/
def langFn (key : String) : P ExprId := mkName (some langQual) key

/-- `a[i]`, if this is one: the array and the place. -/
def indexed? (e : ExprId) : P (Option (Nat × ExprId × ExprId)) := do
  match ← node e with
  | .call id f #[a, i] =>
    match ← node f with
    | .name (some q) (.text "index") => pure (if q == langQual then some (id, a, i) else none)
    | _ => pure none
  | _ => pure none

/-- A literal other than a plain whole number, if one is next, perhaps after
a `-` already read. -/
def scalarLiteral (neg : Bool) : P (Option ExprId) := do
  match ← peek with
  | .typed n suffix =>
    let (name, v) ← typedInt neg n suffix
    advance
    some <$> gen (match name with
      | some name => Flat.Gen.scalarValue name v
      -- (`5i64`: the number, of the type written.)
      | none => Flat.Gen.Expr.call 0 (Flat.pushExpr (.mark .ascribe)) [.int v, Flat.pushExpr (.type (.name "i64" []))])
  | .float digits exp10 suffix =>
    let (name, bits) ← floatBits neg digits exp10 suffix
    advance
    let value ← gen (Flat.Gen.scalarValue name bits)
    if suffix != "" then return some value
    -- Without a suffix, an `f32` where one is wanted of it (3.2): its bits
    -- at that width beside, rounded once from what is written, where it
    -- is not too large for it, `%float(f64_of(bits), bits32)`.
    let narrow ← match floatBitsOf Ieee.binary32 neg digits exp10 with
      | some b => pure #[← mk (.int b)]
      | none => pure #[]
    some <$> markOf 0 .float (#[value] ++ narrow)
  | .char code =>
    if neg then failAt "a character has no sign"
    advance
    some <$> gen (Flat.Gen.scalarValue "char" code)
  | .str codes =>
    if neg then failAt "a text has no sign"
    advance
    some <$> gen (Flat.Gen.textValue codes)
  | .bytes codes =>
    if neg then failAt "bytes have no sign"
    -- (`b"hi"`: a `[u8; 2]` of them, numbered by the text's place and the
    -- token, in a space of its own.)
    let at_ ← get
    let base := (← read).base
    advance
    let bytes ← codes.mapM fun (c : Nat) => gen (Flat.Gen.scalarValue "u8" (c : Int))
    let made := 850000000000000000 + (base / 1000000) * 100000000000 + at_ * 1000 + 999
    some <$> mk (.call made (← mkName (some langQual) "fixed_make") bytes.toArray)
  | _ => pure none

/-- A literal other than a plain whole number as a pattern, if one is
next, perhaps after a `-` already read: a scalar, or a text's characters. -/
def literalPattern (neg : Bool) : P (Option Pattern) := do
  match ← peek with
  | .typed n suffix =>
    let (t, v) ← typedInt neg n suffix
    advance
    pure (some (match t with
      | some t => .scalar t v
      | none => .int v))
  | .char code =>
    if neg then failAt "a character has no sign"
    advance
    pure (some (.scalar "char" code))
  | .str codes =>
    if neg then failAt "a text has no sign"
    advance
    pure (some (textPattern codes))
  | _ => pure none

/-- What a field is a field of: a named variable, a named reference written
`(*p)`, or what an expression that gives a reference points to. -/
inductive FieldRoot where
  | named (x : Ident) (star : Bool)
  | through (base : ExprId)

/-- `root.a.0` as its root and the way to the field, if it is a field. -/
partial def fieldRoot (e : ExprId) : P (Option (FieldRoot × List PathStep)) := do
  match ← node e with
  | .proj e idx => step e (.text (toString idx))
  | .fieldOf _ e name => step e name
  | _ => pure none
where
  step (e : ExprId) (s : Ident) : P (Option (FieldRoot × List PathStep)) := do
    match ← node e with
    | .name none x => pure (some (.named x false, [.field s]))
    | .deref inner =>
      match ← node inner with
      | .name none x => pure (some (.named x true, [.field s]))
      | _ => pure (some (.through inner, [.field s]))
    | .proj _ _ | .fieldOf _ _ _ => pure ((← fieldRoot e).map fun (root, path) => (root, path ++ [.field s]))
    | _ => pure (some (.through e, [.field s]))

/-- A borrow of a field: of a variable or a named reference as it is, of what
an expression points to as a mark for its statement to settle. -/
def fieldBorrow (id : Nat) (uniq : Bool) (root : FieldRoot) (path : List PathStep) : P ExprId := do
  match root with
  | .named x star => mk (.refField id uniq x path star)
  | .through base =>
    let steps ← mk (.tuple (← (path.filterMap PathStep.field?).toArray.mapM fun s => mk (.name none s)))
    markOf id .through #[base, steps, ← mk (.int (if uniq then 1 else 0))]

/-- `&a[i]` and `&mut a[i]`: a reference to the element where it is, if `a`
is a place: a variable, a field, what a reference points to, or an element
in turn. Of anything else the element is a value with no name. -/
partial def elementBorrow (uniq : Bool) (e : ExprId) : P (Option ExprId) := do
  let some (id, a, i) ← indexed? e | return none
  let base ← match ← node a with
    | .name none x => some <$> mk (.ref uniq x)
    | .deref r => some <$> mk (.reborrow uniq r)
    | _ =>
      match ← fieldRoot a with
      | some (root, path) => some <$> fieldBorrow (id + 800000) uniq root path
      | none => elementBorrow uniq a
  -- (For writing, the place is worked out before the array is borrowed:
  -- `a[len(a) - 1]` reads `a` to say where.)
  match base with
  | some b =>
    if uniq then some <$> mk (.call id (← langFn "place_at") #[i, b])
    else some <$> mk (.call id (← langFn "element_at") #[b, i])
  | none => pure none

/-- What a statement's expression leaves to settle: the references to be
named first, whether anything that does something has been come to, and
whether a reference would be computed out of turn. -/
structure Hoist where
  lets : Array (Ident × ExprId) := #[]
  seen : Bool := false
  bad : Bool := false

/-- Is this a place that computing does nothing for: a variable, or a field
of one? -/
partial def placePath (e : ExprId) : P Bool := do
  match ← node e with
  | .name none _ => pure true
  | .fieldOf _ x _ | .proj x _ => placePath x
  | _ => pure false

/-- Is a borrow through an expression written anywhere in this, outside the
statements of a block or a callable? -/
partial def hasThrough (b : Flat.Body) (e : ExprId) : Bool :=
  match b.expr e with
  | .call _ f args =>
    (match b.expr f with
      | .mark .through => true
      | _ => hasThrough b f) || args.any (hasThrough b)
  | _ => b.foldDirect (fun a x => a || hasThrough b x) false e

/-- Each borrow through an expression made, in place, a borrow through a
name, the expressions to be given those names noted in the order they are
computed. Nothing that does something may come before one: its reference is
computed before the statement it is in. -/
partial def hoistExpr (h : Hoist) (e : ExprId) : P Hoist := do
  match ← node e with
  | .call id f args =>
    if let .mark .through := ← node f then
      if let #[base, steps, uniq] := args then
        if let (.tuple steps, .int uniq) := (← node steps, ← node uniq) then
          let before := h.seen
          let h ← hoistExpr { h with seen := false } base
          let name := Ident.text s!"%through{id}"
          modifyThe Flat.Body (·.noteMade name .through)
          let path ← steps.toList.filterMapM fun s => do
            match ← node s with
            | .name none (.text s) => pure (some (PathStep.field (.text s)))
            | _ => pure none
          modifyThe Flat.Body fun b => { b with exprs := b.exprs.set! e (.refField id (uniq == 1) name path true) }
          return { h with lets := h.lets.push (name, base), seen := before, bad := h.bad || before }
      return h
    if let .mark _ := ← node f then
      let h ← args.foldlM hoistExpr h
      return { h with seen := true }
    if let .name none _ := ← node f then
      let h ← args.foldlM hoistExpr h
      return { h with seen := true }
    -- (A function named through a path, `Vec::push`: naming it computes
    -- nothing. Nor does the receiver of a dot call that is a place, a
    -- variable or a field of one, `c.map.remove(&c.nodes[i].key)`: the
    -- call borrows it, or reads it, when it is made, after its arguments,
    -- as Rust's two-phase borrow of a receiver is used only then.)
    let h ← match ← node f with
      | .name (some _) _ => pure h
      | .fieldOf _ r _ => if ← placePath r then pure h else hoistExpr h f
      | _ => hoistExpr h f
    let h ← args.foldlM hoistExpr h
    pure { h with seen := true }
  | .tailCall _ f args =>
    let h ← (#[f] ++ args).foldlM hoistExpr h
    pure { h with seen := true }
  | .tuple es => es.foldlM hoistExpr h
  | .proj e _ | .fieldOf _ e _ | .reborrow _ e => hoistExpr h e
  | .deref e => pure { (← hoistExpr h e) with seen := true }
  | .handle subject _ =>
    -- What is handled is computed under the handler, not before it.
    pure { h with seen := true, bad := h.bad || hasThrough (← getThe Flat.Body) subject }
  | .name _ _ => pure { h with seen := true }
  | _ => pure h

/-- A statement, and before it the references its borrows go through, each
given a name. In an assignment the place is found before the value is
computed. None if a reference would be computed out of turn. -/
def hoistStmt (s : FStmt) : P (Option (List FStmt)) := do
  let h ← match s with
    | .let_ _ e | .letMut _ e | .expr e => hoistExpr {} e
    | .assign target value => do hoistExpr { (← hoistExpr {} target) with seen := true } value
    | .defer e => pure { bad := hasThrough (← getThe Flat.Body) e }
    | .located .. => pure {}
  if h.bad then return none
  pure (some (h.lets.toList.map (fun (name, base) => FStmt.let_ (.var name) base) ++ [s]))

/-- Does the block starting at token `i` have clauses (`... => ...`) rather than statements? -/
partial def scanClauseForm (toks : Array Token) (i depth : Nat) : Bool :=
  match toks[i]? with
  | none => false
  | some t =>
    match t.tok with
    | .eof => false
    | .punct "(" => scanClauseForm toks (i + 1) (depth + 1)
    | .punct "{" => scanClauseForm toks (i + 1) (depth + 1)
    | .punct ")" => if depth == 0 then false else scanClauseForm toks (i + 1) (depth - 1)
    | .punct "}" => if depth == 0 then false else scanClauseForm toks (i + 1) (depth - 1)
    | .punct "=>" => if depth == 0 then true else scanClauseForm toks (i + 1) depth
    | .punct ";" => if depth == 0 then false else scanClauseForm toks (i + 1) depth
    | _ => scanClauseForm toks (i + 1) depth

def infixOf (t : Tok) : P (Option (String × Nat × Assoc)) := do
  let fix := (← read).fix
  let name? := match t with
    | .op s => some s
    | .ident s => some s
    | _ => none
  match name? with
  | some s => pure ((fix.infixes.lookup s).map fun (prec, assoc) => (s, prec, assoc))
  | none => pure none

def isOp (s : String) : P Bool := do
  pure ((← peek) == .op s)

def expectOp (s : String) : P Unit := do
  if (← peek) == .op s then advance else failAt s!"expected `{s}`"

/-- Items separated by commas, up to where `closed` says the list ends (not
taken). -/
partial def listUntil {α : Type} (closed : P Bool) (one : P α) : P (List α) := do
  let mut out : Array α := #[]
  repeat
    if ← closed then break
    out := out.push (← one)
    if !(← acceptPunct ",") then break
  pure out.toList

/-- Is the next token the punctuation `s`? -/
def atPunct (s : String) : P Bool := do pure ((← peek) == .punct s)

/-- `<a, b>`, if written. -/
def angledList {α : Type} (one : P α) : P (List α) := do
  if !(← isOp "<") then return []
  advance
  let out ← listUntil (isOp ">") one
  expectOp ">"
  pure out

/-- `<'a, 'b>` after `for`. -/
def parseLifetimes : P (List String) :=
  angledList do
    let l ← expectIdent
    unless l.startsWith "'" do failAt "expected a lifetime: `for<'a>`"
    pure l

mutual

/-- A type's argument: a type, a lifetime (`Ref<'a, T>`, `f<'a, T>`,
`Q::Got<'_>`), or a row of effects (`Inspect<I, A, {Log | e}>`), kept as
the type of a callable that takes nothing, gives nothing and performs it. -/
partial def parseTypeArg : P TypeExpr := do
  if let .ident x ← peek then
    if x.startsWith "'" then
      advance
      return .lifetime x
  if (← peek) == .punct "{" then
    advance
    return .fn [] (.performs (.tuple []) (← parseEffects true))
  parseType

partial def parseType : P TypeExpr := do
  match ← peek with
  | .ident "impl" =>
    failAt "`impl Trait` is a parameter's type, standing for a type parameter of its own with the trait; a result's is not built: write the type"
  | .ident "dyn" =>
    if let .ident _ ← peek 1 then
      failAt "`dyn Trait` is not read: values of several types are an `enum` of them, or the callables that do what is wanted of each"
    pure (.name (← expectPath) [])
  | .op "!" =>
    advance
    pure .never
  | .op "<" =>
    -- `<T as Trait>::Name`: what the trait leaves to `T`'s implementation.
    advance
    let self ← parseType
    unless (← peek) == .ident "as" do failAt "expected `as`: `<Type as Trait>::Name`"
    advance
    let trait ← expectPath
    -- (`<B as Bundle<S>>::Had`: the trait at its arguments.)
    let targs ← angledList parseTypeArg
    expectOp ">"
    expectPunct "::"
    let name ← expectIdent
    -- (`<R as Item>::Got<'a>`: what it leaves at its own parameters.)
    let nargs ← angledList parseTypeArg
    pure (.name assocOfMark [self, .name trait targs, .name name nargs])
  | .op "&" =>
    advance
    parseRefRest
  | .op "&&" =>
    -- `&&T` (and `&&'a mut T`), which the lexer reads as one symbol.
    advance
    pure (.ref false (← parseRefRest) none)
  | .ident "_" =>
    advance
    pure .hole
  | .ident "fn" =>
    advance
    expectPunct "("
    -- `fn(..P) -> R`: as many arguments as the tuple `P` has.
    let params ← if (← peek) == .punct "." && (← peek 1) == .punct "." then do
        advance
        advance
        let whole ← parseType
        expectPunct ")"
        pure [TypeExpr.name spreadParams [whole]]
      else parseTypeList ")"
    let ret ← if ← acceptPunct "->" then parseResult else pure (.tuple [])
    pure (.fn params ret)
  | .ident x =>
    -- (A lifetime is a type's argument, `Ref<'a, T>`, or what a reference
    -- lasts, `&'a T`: not a type of its own.)
    if x.startsWith "'" then
      failAt s!"`{x}` is a lifetime, not a type: it is written in `&{x} T` or as a type's argument, `Ref<{x}, T>`"
    advance
    if x == "for" && (← isOp "<") then
      -- `for<'a> fn(&'a T) -> R`: a callable for every such lifetime.
      let lifetimes ← parseLifetimes
      return .name rankedMark (lifetimes.map .lifetime ++ [← parseType])
    let x := "::".intercalate (← parsePathRest x)
    -- (`'_`: a lifetime left to be found, kept in its place: of what a
    -- trait leaves, `Q::Got<'_>`, it says where the lifetime goes.)
    let args ← angledList parseTypeArg
    pure (.name x args)
  | .int n =>
    -- A whole number where a type is written: the type that stands for it.
    advance
    pure (numberType n)
  | .punct "(" =>
    advance
    -- (`..T` among them: the parts of the tuple `T`, first or last.)
    let mut spread : Option (Nat × TypeExpr) := none
    let mut parts : Array TypeExpr := #[]
    repeat
      if (← peek) == .punct ")" then break
      if (← peek) == .punct "." && (← peek 1) == .punct "." then
        advance
        advance
        if spread.isSome then failAt "a tuple type spreads one list: `(H, ..R)` or `(..G, X)`"
        spread := some (parts.size, ← parseType)
      else
        if let (.ident _, .punct ":") := (← peek, ← peek 1) then
          advance
          advance
        parts := parts.push (← parseType)
      if !(← acceptPunct ",") then break
    expectPunct ")"
    match spread with
    | some (at_, rest) =>
      if at_ == parts.size then
        pure (parts.foldr (fun p acc => TypeExpr.name consHead [p, acc]) rest)
      else if at_ == 0 then
        pure (parts.foldl (fun acc p => TypeExpr.name snocHead [acc, p]) rest)
      else failAt "a tuple type spreads its list first or last: `(H, ..R)` or `(..G, X)`"
    | none =>
    match parts.toList with
    | [t] => if ← closedAfterComma then pure (.tuple [t]) else pure t
    | args => pure (.tuple args)
  | .punct "[" =>
    -- `[T]`: an array of `T`.
    advance
    let element ← parseType
    -- `[T; N]`: an array of exactly `N` of them, `N` a number or a
    -- parameter that stands for one.
    if ← acceptPunct ";" then
      let length ← parseType
      expectPunct "]"
      return .name "%lang::Fixed" [element, length]
    expectPunct "]"
    pure (.name sliceMark [element])
  | .op "*" =>
    -- `*const T`, `*mut T`: an address, with what is said to be there.
    advance
    match ← peek with
    | .ident "const" =>
      advance
      pure (.name "%lang::Ptr" [← parseType])
    | .ident "mut" =>
      advance
      pure (.name "%lang::PtrMut" [← parseType])
    | _ => failAt "expected `const` or `mut`: `*const T`, `*mut T`"
  | _ => failAt "expected a type"

/-- What follows `->` in a callable: its result, which may be left out when
it is unit, and then `/ {Effect, ...}` if what it performs is to be said. -/
partial def parseResult : P TypeExpr := do
  let startsType := match ← peek with
    | .ident _ => true
    | .punct "(" => true
    | .punct "[" => true
    | .op "!" => true
    | .op "&" => true
    | .op "&&" => true
    | .op "*" => true
    | .op "<" => true
    | _ => false
  let ret ← if startsType then parseType else pure (.tuple [])
  if (← peek) == .op "/" then
    advance
    -- One effect may be written without braces.
    let braced ← acceptPunct "{"
    pure (.performs ret (← parseEffects braced))
  else pure ret

/-- Effects, `E, F<T> | e` up to and including the `}` if `braced`, and
otherwise one. -/
partial def parseEffects (braced : Bool) : P (List (String × List TypeExpr)) := do
  let mut effects : Array (String × List TypeExpr) := #[]
  repeat
    if braced && (← peek) == .punct "}" then break
    -- `| e`: and whatever the row parameter `e` stands for.
    if braced && ((← peek) == .op "|" || (← peek) == .punct "|") then
      advance
      -- (Several, with commas: the row has each of them in it.)
      repeat
        effects := effects.push (rowMark, [← if ← isOp "<" then parseType else do pure (.name (← expectPath) [])])
        if !(← acceptPunct ",") then break
      break
    let name ← expectPath
    effects := effects.push (name, ← parseTypeArgs)
    if !braced then break
    if (← peek) == .op "|" || (← peek) == .punct "|" then continue
    if !(← acceptPunct ",") then break
  if braced then expectPunct "}"
  pure effects.toList

/-- `<A, B>`, if written. -/
partial def parseTypeArgs : P (List TypeExpr) := angledList parseTypeArg

/-- What follows `&`: a lifetime, `mut`, and the type. -/
partial def parseRefRest : P TypeExpr := do
  let life ← match ← peek with
    | .ident x =>
      if x.startsWith "'" then
        advance
        pure (some x)
      else pure none
    | _ => pure none
  let uniq := (← peek) == .ident "mut"
  if uniq then advance
  pure (.ref uniq (← parseType) life)

/-- Types separated by commas up to and including the closing punctuation. An
item may be written `name: Type`. -/
partial def parseTypeList (close : String) : P (List TypeExpr) := do
  let out ← listUntil (atPunct close) do
    if let (.ident _, .punct ":") := (← peek, ← peek 1) then
      advance
      advance
    parseType
  expectPunct close
  pure out

end



def fixityKinds : List String := ["infixl", "infixr", "infix", "prefix"]

/-- `[lower, upper]`: how often something is to be used. `infinity` is no upper
bound. -/
def parseQuantity : P (Nat × Option Nat) := do
  expectPunct "["
  let lower ← match ← peek with
    | .int n => do
      advance
      pure n
    | _ => failAt "expected the fewest uses, a number"
  expectPunct ","
  let upper ← match ← peek with
    | .int n => do
      advance
      pure (some n)
    | .ident "infinity" => do
      advance
      pure none
    | .op "*" => do
      advance
      pure none
    | _ => failAt "expected the most uses, a number, `*` or `infinity`"
  expectPunct "]"
  if let some n := upper then
    if n < lower then failAt "the most uses cannot be fewer than the fewest"
  pure (lower, upper)

/-- A row of effects in braces, `{E, F<T>}`. -/
partial def parseRow : P (List (String × List TypeExpr)) := do
  expectPunct "{"
  parseEffects true

/-- The arguments of a callable as a bound writes them: `()`, `(A,)`,
`(A, B)`. One argument has the comma, so that it is not `A` in brackets. -/
partial def parsePack : P (List TypeExpr) := do
  expectPunct "("
  let mut out : Array TypeExpr := #[]
  let mut comma := false
  repeat
    if (← peek) == .punct ")" then break
    -- `Fn<(..P)>`: as many as the tuple `P` has; `Fn<(H, ..R)>`, as the
    -- tuple of `H` first and the rest `R`.
    if (← peek) == .punct "." && (← peek 1) == .punct "." then
      advance
      advance
      let whole := out.foldr (fun h rest => TypeExpr.name consHead [h, rest]) (← parseType)
      out := #[.name spreadParams [whole]]
      comma := true
      let _ ← acceptPunct ","
      break
    out := out.push (← parseType)
    comma := ← acceptPunct ","
    if !comma then break
  if out.size == 1 && !comma then
    failAt "a callable of one argument is written `Fn<(T,)>`: without the comma `(T)` is `T` in brackets"
  expectPunct ")"
  pure out.toList

/-- `, Name = Type` as often as it is written, up to the closing `>`. -/
partial def parseAssoc : P (List (String × TypeExpr)) := do
  let mut out : Array (String × TypeExpr) := #[]
  while ← acceptPunct "," do
    let name ← expectIdent
    expectPunct "="
    if name == "Effects" then out := out.push (name, .performs (.tuple []) (← parseRow))
    else out := out.push (name, ← parseType)
  match ← peek with
  | .op ">" => advance
  | _ => failAt "expected `>`"
  pure out.toList

/-- What is written after `Name:` of a type parameter: bounds joined by `+`. -/
partial def parseBoundsOf (subject : String) : P (List Bound) := do
  let mut out : Array Bound := #[]
  repeat
    let mut tr ← expectPath
    -- `for<'a>` before a callable: it is asked for at every such lifetime.
    let mut ranked : List String := []
    if tr == "for" && (← isOp "<") then
      ranked ← parseLifetimes
      tr ← expectPath
      unless tr == "Fn" || tr == "RunsIn" do failAt "`for<..>` is written before `Fn` or `RunsIn`"
    if tr == "Fn" then
      if !(← isOp "<") then failAt "expected `<`: `Fn<(A, B), Output = R>`"
      advance
      let pack ← parsePack
      out := out.push { subject, trait := tr, args := pack, assoc := ← parseAssoc, ranked, kind := .fn }
    else if tr == "RunsIn" then
      if !(← isOp "<") then failAt "expected `<`: `RunsIn<E, (A, B), Output = R>`"
      advance
      let access ← parseType
      expectPunct ","
      let pack ← parsePack
      out := out.push { subject, trait := tr, args := access :: pack, assoc := ← parseAssoc, ranked, kind := .runsIn }
    else if tr == "Use" then
      if !(← isOp "<") then failAt "expected `<`: `Use<[1, 1]>`"
      advance
      let quantity ← parseQuantity
      -- (The language has three classes, specification 7.1; a bound asks
      -- for one of them.)
      unless quantity == (0, none) || quantity == (0, some 1) || quantity == (1, some 1) do
        let at_ ← peekTok
        let most := match quantity.2 with
          | some n => toString n
          | none => "*"
        throw s!"{at_.line}:{at_.col}: `{subject}: Use<[{quantity.1}, {most}]>` is none of the three classes a type has: any number of uses (`[0, *]`), at most one (`[0, 1]`) or exactly one (`[1, 1]`)"
      if ← isOp ">" then advance else failAt "expected `>`"
      out := out.push { subject, trait := tr, quantity := some quantity, kind := .use }
    else
      let mut args : Array TypeExpr := #[]
      let mut said : Array (String × TypeExpr) := #[]
      if ← isOp "<" then
        advance
        repeat
          if ← isOp ">" then break
          -- `Item = Type`: what the trait leaves to an implementation is
          -- said to be that type (or row, `Effects = {Log}`).
          match ← peek, ← peek 1 with
          | .ident name, .punct "=" =>
            advance
            advance
            said := said.push (name, ← parseTypeArg)
          | _, _ => args := args.push (← parseTypeArg)
          if !(← acceptPunct ",") then break
        if ← isOp ">" then advance else failAt "expected `>`"
      out := out.push { subject, trait := tr, args := args.toList, assoc := said.toList, kind := .ofWritten tr }
    if ← isOp "+" then advance else break
  pure out.toList

/-- Generic parameters `<'a, 'b: 'a, T, F: Fn<(T,)>>`, if present: type
parameters and lifetimes, a lifetime perhaps with one it lasts at least as
long as, a type parameter perhaps with what is asked of it. -/
partial def parseGenericsFull :
    P (List TypeParam × List Bound × List TypeDefault × Option Nat) := do
  if !(← isOp "<") then return ([], [], [], none)
  advance
  let mut out : Array TypeParam := #[]
  let mut bounds : Array Bound := #[]
  -- `T = Type`: what the parameter is where it is not written, with its
  -- place and the parameters before it, which the type may mention.
  let mut defaults : Array TypeDefault := #[]
  let mut variadic : Option Nat := none
  repeat
    if ← isOp ">" then break
    -- `const N: i64`: a parameter that stands for a whole number. It is a
    -- type parameter whose type is known to stand for one.
    if (← peek) == .ident "const" then
      advance
      let x ← expectIdent
      expectPunct ":"
      let _ ← parseType
      out := out.push { name := x }
      bounds := bounds.push { subject := x, trait := knownTrait }
      if !(← acceptPunct ",") then break
      continue
    -- `..T`, last: the rest of the arguments a use writes, as one tuple.
    if (← peek) == .punct "." && (← peek 1) == .punct "." then
      advance
      advance
      let x ← expectIdent
      variadic := some (genericParams out.toList).length
      out := out.push { name := x }
      unless ← isOp ">" do failAt "`..T` takes the rest of the arguments: it is the last parameter"
      break
    let x ← expectIdent
    let before := out.toList
    out := out.push { name := x, kind := if isLifetime x then .life else .type }
    if (← peek) == .punct ":" then
      advance
      if isLifetime x then
        let y ← expectIdent
        unless isLifetime y do failAt "expected a lifetime: `'b: 'a`"
        out := out.pop.push { name := x, kind := .life, outlives := [y] }
      else if (← peek) == .ident "EffectRow" then
        -- `e: EffectRow`: a parameter that stands for a row of effects.
        advance
        out := out.pop.push { name := x, kind := .row }
      else bounds := bounds ++ (← parseBoundsOf x).toArray
    if ← acceptPunct "=" then
      let earlier := generics before
      defaults := defaults.push { at_ := earlier.length, lives := (earlier.filter (·.kind == .life)).length,
                                  earlier, ty := ← parseType }
    else unless defaults.isEmpty do
      failAt "a parameter that is always written comes before those that need not be"
    if !(← acceptPunct ",") then break
  expectOp ">"
  pure (out.toList, bounds.toList, defaults.toList, variadic)

partial def parseGenericsWith : P (List TypeParam × List Bound) := do
  let (params, bounds, defaults, variadic) ← parseGenericsFull
  if variadic.isSome then
    failAt "`..T` is a declared type's: a function takes its arguments as it says"
  unless defaults.isEmpty do
    failAt "what a parameter is where it is not written, `T = Type`, is said of a declared type's"
  pure (params, bounds)

partial def parseGenerics : P (List TypeParam) := do
  let (params, bounds) ← parseGenericsWith
  -- (That a `const N: i64` stands for a number is asked where its number
  -- is: `where N: Known` on an implementation that reads it.)
  let bounds := bounds.filter (·.trait != knownTrait)
  unless bounds.isEmpty do failAt "what is asked of a type parameter is written on a function"
  pure params

/-- What `where` says after a function's result, if it is there: each
lifetime said to outlive another (`'b: 'a`), the bounds of type parameters
(`F: Fn<(T,)>`), and those of what a trait of a type parameter leaves to its
implementation, with the parameter and the name (`I::Item: Ord`). -/
structure Wheres where
  outlives : List (String × String) := []
  bounds : List Bound := []
  projected : List (String × String × List Bound) := []

/-- The bounds whole, each of what a trait leaves as written, `I::Item`:
where only a declaration's are asked. -/
def Wheres.all (w : Wheres) : List Bound :=
  w.bounds ++ w.projected.flatMap fun (p, n, bs) => bs.map ({ · with subject := s!"{p}::{n}" })

/-- `where 'b: 'a, F: Fn<(T,)>, I::Item: Ord, ...` after a function's
result, if present. -/
partial def parseWhere : P Wheres := do
  if (← peek) != .ident "where" then return {}
  advance
  let mut out : Wheres := {}
  repeat
    let x ← expectIdent
    -- (`I::Item: Ord`: of what a trait of `I` leaves to its implementation.)
    if (← peek) == .punct "::" then
      advance
      let name ← expectIdent
      expectPunct ":"
      out := { out with projected := out.projected ++ [(x, name, (← parseBoundsOf s!"{name}Of{x}"))] }
    else
      expectPunct ":"
      if x.startsWith "'" then
        let y ← expectIdent
        unless y.startsWith "'" do failAt "expected a lifetime: `where 'b: 'a`"
        out := { out with outlives := out.outlives ++ [(x, y)] }
      else out := { out with bounds := out.bounds ++ (← parseBoundsOf x) }
    if !(← acceptPunct ",") then break
  pure out

/-- `pub`, if it is next: how far what follows is seen, `pub(crate)` and
`pub(super)` less far (`PubScope`). -/
def acceptPub : P (Option PubScope) := do
  if (← peek) != .ident "pub" then return none
  advance
  if (← peek) == .punct "(" then
    advance
    let scope ← expectIdent
    unless scope == "crate" || scope == "super" do
      failAt "expected `pub(crate)` or `pub(super)`"
    expectPunct ")"
    return some (if scope == "super" then .super else .crate)
  pure (some .all)

/-- Where the numbers of what an exact array pattern among patterns with a
rest is read with start (`restClausesOf`): past any a token or a reflection
has. -/
def exactBase : Nat := 2000000000000

/-- A pattern of a clause, as one for an array of exactly `j` elements taken
as a tuple of them: nothing if the pattern is for no such array. -/
def asTupleOf (j : Nat) : Pattern → Option Pattern
  | .wild _ => some (.wild false)
  | .var x => some (.var x)
  | .array args none => if args.length == j then some (.tuple args) else none
  | .array args (some (k, _, _, _)) =>
    let named := args.length - 1
    if named ≤ j then
      some (.tuple (args.take k ++ List.replicate (j - named) (Pattern.wild false) ++ args.drop (k + 1)))
    else none
  | _ => none

/-- Clauses with those whose pattern is an array with a rest, `[first,
..rest] => body`, written out. Such a clause takes any array; it asks the
prelude whether the array has as many elements as the pattern names, takes
those off its ends, and the clauses after it are for an array that has not:

    whole => { RestFits(a) => let (first, a) = rest_first(a); let rest = a; body,
               RestShort(back) => { the clauses after, never => .. }(back)
             }(rest_fits(whole, 1))

An array with fewer elements than the pattern names has to be some other
clause's. Whether it is, is the checker's to say, and it cannot of an array:
so for each such length the clauses' patterns for it are written as patterns
of a tuple of so many, in a callable nothing calls, which the checker
refuses if they do not cover every case. With that, `never` is not reached.

The identities of the calls and callables this makes are those of the
pattern's own tokens and the `=>` after it, which nothing else has. -/
partial def restClausesOf (all : List Pattern) (total : Nat) : List ClauseId → P (List ClauseId)
  | [] => pure []
  | c :: following => do
    let ⟨pats, body⟩ := (← getThe Flat.Body).clause c
    let some (.array args rest) := (match pats with | [p] => some p | _ => none)
      | return c :: (← restClausesOf all total following)
    -- (An array pattern of exactly so many, among patterns with a rest: of
    -- a slice too, which it takes if it has exactly so many. Its calls and
    -- callables are known by numbers of their own, past any a token has,
    -- from where the clauses end and its place among them.)
    let exact := if (all.any fun p => match p with
        | .array _ (some _) => true
        | _ => false) && rest.isNone then some args.length else none
    let parts : Option (Nat × Nat × Nat × Nat) ← match rest, exact with
      | some p, _ => pure (some p)
      | none, some n =>
        let place := total - following.length - 1
        let id := exactBase + ((← read).base + (← get)) * 4096 + place * 256
        pure (some (n, id, 0, 0))
      | none, none => pure none
    let some (k, id, line, col) := parts
      | return c :: (← restClausesOf all total following)
    let isExact := exact.isSome && rest.isNone
    let rest := if isExact then .wild false else args[k]?.getD (.wild false)
    let first := args.take k
    let last := if isExact then [] else args.drop (k + 1)
    let count := first.length + last.length
    let named := fun (j : Nat) => s!"%rest{id}:{j}"
    let callPrelude := fun (id : Nat) (f : String) (args : Array ExprId) => do
      mk (.call id (← langFn f) args)
    -- Without an element named, the pattern is the array.
    if count == 0 && !isExact then return (← mkC [rest] body) :: (← restClausesOf all total following)
    -- (Each statement has a place of its own in the pattern: what it lets
    -- go of is known by it.)
    let located := fun (col : Nat) (s : FStmt) => do
      if line == 0 then mkS s else mkS (.located line col (← mkS s))
    -- (Each element is named; one whose pattern asks something of it is
    -- matched after, through the reference it is, as Rust's patterns of a
    -- slice bind: where it does not match, the clauses after are tried.)
    let simple := fun (p : Pattern) => match p with
      | .wild _ | .var _ => true
      | _ => false
    let elem := fun (p : Pattern) (j : Nat) => if simple p then p else .var (.text s!"%rest{id}:e{j}")
    let firsts ← first.zipIdx.toArray.mapM fun (p, j) => do
      located (col + 1 + j) (.let_ (.tuple [elem p j, .var (.text (named (j + 1)))])
        (← callPrelude (id + 4 + j) "rest_first" #[← mkName none (named j)]))
    -- (The last element comes off first.)
    let lasts ← last.reverse.zipIdx.toArray.mapM fun (p, j) => do
      located (col + 1 + k + j) (.let_ (.tuple [.var (.text (named (k + j + 1))), elem p (k + j)])
        (← callPrelude (id + 4 + k + j) "rest_last" #[← mkName none (named (k + j))]))
    let whole := named count
    let taken := s!"%rest{id}:whole"
    let afterName := s!"%rest{id}:after"
    let lastAt : List (Pattern × Nat) := last.reverse.zipIdx.map fun pj => (pj.1, k + pj.2)
    let asking : List (Pattern × Nat) := (first.zipIdx ++ lastAt).filter fun pj => !simple pj.1
    let matched ← if asking.isEmpty then pure body else do
      let byRef := fun (p : Pattern) => match p with
        | .marked (.byRef _) [_] => p
        | _ => .marked (.byRef false) [p]
      let pats := asking.map fun (pj : Pattern × Nat) => byRef pj.1
      let these ← mkC pats body
      let others ← mkC (asking.map fun _ => Pattern.wild false)
        #[← mkS (.expr (← mk (.call 0 (← mkName none afterName) #[← mkName none taken])))]
      let cl ← mk (.closure (2 * exactBase + id) #[these, others])
      let given ← asking.toArray.mapM fun (pj : Pattern × Nat) => mkName none s!"%rest{id}:e{pj.2}"
      pure #[← mkS (.expr (← mk (.call 0 cl given)))]
    let fits ← mkC [.ctor (.text "RestFits") (some langQual) [.var (.text (named 0))]]
      (firsts ++ lasts ++ #[← located (col + 1 + count) (.let_ rest (← mkName none whole))] ++ matched)
    -- (Of exactly so many, every other length is the clauses' after it.)
    let covered ← if isExact then pure #[] else (List.range count).toArray.mapM fun j => do
      let clauses ← (all.filterMap (asTupleOf j)).toArray.mapM fun p => do
        mkC [p] #[← mkS (.expr (← mk (.tuple #[])))]
      -- (No clause for the length: a callable that covers nothing of what
      -- it is given, a number alone.)
      let clauses ← if clauses.isEmpty then
          pure #[← mkC [.int 0] #[← mkS (.expr (← mk (.tuple #[])))]]
        else pure clauses
      mkS (.let_ (.wild false) (← mk (.closure (id + 4 + count + j) clauses)))
    let never := s!"%rest{id}:never"
    let unreached ← mkC [.var (.text never)]
      (covered.push (← mkS (.expr (← callPrelude (id + 3) "rest_unreached" #[← mkName none never]))))
    let back := s!"%rest{id}:back"
    let after ← mk (.closure (id + 2) ((← restClausesOf all total following).toArray.push unreached))
    let short ← mkC [.ctor (.text "RestShort") (some langQual) [.var (.text back)]]
      #[← mkS (.expr (← mk (.call 0 (← mkName none afterName) #[← mkName none back])))]
    let both ← mk (.closure (id + 1) #[fits, short])
    let fitsCall ← callPrelude id (if isExact then "rest_exact" else "rest_fits") #[← mkName none taken, ← mk (.int count)]
    -- (What it asks is known before the clauses are looked at: their
    -- patterns are of what it is of.)
    let asked := s!"%rest{id}:asked"
    pure [← mkC [.var (.text taken)] #[← mkS (.let_ (.var (.text afterName)) after), ← mkS (.let_ (.var (.text asked)) fitsCall),
      ← mkS (.expr (← mk (.call 0 both #[← mkName none asked])))]]

def restClauses (clauses : List ClauseId) : P (List ClauseId) := do
  let b ← getThe Flat.Body
  let pats := clauses.filterMap fun c => match (b.clause c).pats with
    | [p] => some p
    | _ => none
  restClausesOf pats clauses.length clauses

/-- The characters of a text written as a pattern (`textPattern`), if the
pattern is one. -/
partial def textOfPattern : Pattern → Option (List Nat)
  | .ctor (.text n) (some q) [] =>
    if q == "%prelude::%Text" && n == textEndName then some [] else none
  | .ctor (.text n) (some q) [.scalar "char" c, rest] =>
    if q == "%prelude::%Text" && n == textCharName then (textOfPattern rest).map (c.toNat :: ·) else none
  | _ => none

/-- Whether a pattern has a text in it. -/
partial def hasTextPattern (p : Pattern) : Bool :=
  (textOfPattern p).isSome || match p with
    | .ctor _ _ args | .tuple args | .marked _ args | .array args _ => args.any hasTextPattern
    | _ => false

/-- A pattern with each text in it taken out, left to right: the `k`-th put
as `made k`; and the texts. -/
partial def textsOut (made : Nat → Pattern) (p : Pattern) : StateM (Array (List Nat)) Pattern := do
  match textOfPattern p with
  | some codes =>
    let k := (← get).size
    modify (·.push codes)
    pure (made k)
  | none =>
    match p with
    | .ctor c q args => pure (.ctor c q (← args.mapM (textsOut made)))
    | .tuple args => pure (.tuple (← args.mapM (textsOut made)))
    | .marked m args => pure (.marked m (← args.mapM (textsOut made)))
    | .array args r => pure (.array (← args.mapM (textsOut made)) r)
    | p => pure p

/-- Where the identities of the calls and callables a clause with a text
pattern is written as start (`textClausesOf`): past any a token, a
reflection or an exact array pattern has, 256 for each clause's first
token. -/
def textBase : Nat := 750000000000000000

/-- Clauses with the first whose pattern has a text in it, `"a" => body` or
`("a", n) => body`, written out as a clause that takes anything, as Rust's
`match` on `&str` reads: a text is compared, `==`, with the text written,
and where it is not that one, the clauses after are tried, given the whole:

    whole => if(whole == "a") { body } else { match(whole) { the clauses after, never => .. } }

and of a text inside a pattern, the pattern is tried first through a
reference to the whole, its texts named and compared, its names references
(what is not copied is not taken for the test, and is all there for the
clauses after where it fails); where it holds, the whole is matched again,
its texts let be, for what the pattern's names bind, which it does:

    whole => if(match(&whole) { &(t0, n) => *t0 == "a", _ => false }) {
               match(whole) { (_, n) => body, other => never }
             } else { match(whole) { .. } }

(Each by `match`, which says of what its clauses are before they are read:
`n.f` of a field of what `n` binds.) No text is every text: whether the
clauses cover every value is whether those without a text do (a value with
texts no pattern has is matched by the same of them as one with the texts
it has), so their patterns are tried too (`cover`, at the first),
`match(&whole) { &p => (), .. }`, which the checker refuses if they do not
cover every value of the type, as `restClausesOf`'s; with that, `never` is
not reached. The statements written have the places of the pattern's first
token and the one after it, which no statement has; the whole is borrowed,
so the first is placed (`Elab.heldFirst`). -/
partial def textClausesOf (cover : Option (List Pattern)) :
    List (ClauseId × Nat × Nat × Nat) → P (List ClauseId)
  | [] => pure []
  | (c, line, col, tok) :: following => do
    let ⟨pats, body⟩ := (← getThe Flat.Body).clause c
    let some p := (match pats with | [p] => some p | _ => none)
      | return c :: (← textClausesOf cover following)
    if !hasTextPattern p then return c :: (← textClausesOf cover following)
    let fix := (← read).fix
    let id := fun (k : Nat) => textBase + tok * 256 + k
    let whole := s!"%text{tok}"
    let located := fun (k : Nat) (s : FStmt) => do mkS (.located line (col + k) (← mkS s))
    let opCall := fun (k : Nat) (op : String) (args : Array ExprId) => do
      let (qual, f) := splitPath ((fix.function op false).splitOn "::")
      callOf (id k) qual f args
    -- (`match(subject) { clauses }`, by the call `k` and the callable `k + 1`;
    -- `match`, `if`, `else`, `and` and `false` what the library marks so.)
    let matchOf := fun (k : Nat) (subject : ExprId) (clauses : List ClauseId) => do
      callOf (id k) (some langQual) "match" #[subject, ← mk (.closure (id (k + 1)) (← restClauses clauses).toArray)]
    let borrowed := fun (k : Nat) => do markOf (id k) .borrow #[← mkName none whole]
    let unreached := fun (k : Nat) => do
      let never := s!"%text{tok}:never{k}"
      mkC [.var (.text never)] #[← mkS (.expr (← callOf (id k) (some langQual) "rest_unreached" #[← mkName none never]))]
    let (bare, texts) := (textsOut (fun _ => .wild false) p).run #[]
    if texts.size > 50 then failAt "a pattern has at most 50 texts"
    let (test, thenBody) ← match textOfPattern p with
      | some codes => pure (← opCall 2 "==" #[← mkName none whole, ← gen (Flat.Gen.textValue codes)], body)
      | none =>
        let named := fun (k : Nat) => s!"%text{tok}:{k}"
        let (tested, _) := (textsOut (fun k => .var (.text (named k))) (unmutPat p).1).run #[]
        let compared ← texts.toList.zipIdx.mapM fun (codes, k) => do
          opCall (40 + 4 * k) "==" #[← mk (.deref (← mkName none (named k))), ← gen (Flat.Gen.textValue codes)]
        let guard ← match compared with
          | [] => failAt "a pattern with a text has a text"
          | first :: more => more.zipIdx.foldlM (fun acc (t, k) => do
              callOf (id (41 + 4 * k)) (some langQual) "and" #[acc, ← mk (.closure (id (42 + 4 * k)) #[← mkC [] #[← mkS (.expr t)]])]) first
        let yes ← mkC [.marked (.byRef false) [tested]] #[← mkS (.expr guard)]
        let no ← mkC [.wild false] #[← mkS (.expr (← langFn "false"))]
        let test ← matchOf 3 (← borrowed 5) [yes, no]
        let bound ← mkC [bare] body
        pure (test, #[← mkS (.expr (← matchOf 6 (← mkName none whole) [bound, ← unreached 8]))])
    let thenFn ← mk (.closure (id 9) #[← mkC [] thenBody])
    let rest ← textClausesOf none following
    let otherwise ← matchOf 10 (← mkName none whole) (rest ++ [← unreached 12])
    let elseFn ← mk (.closure (id 13) #[← mkC [] #[← mkS (.expr otherwise)]])
    let chosen ← callOf (id 1) (some langQual) "else" #[← callOf (id 0) (some langQual) "if" #[test, thenFn], elseFn]
    let mut stmts := #[]
    if let some all := cover then
      let unit ← all.mapM fun q => do mkC [.marked (.byRef false) [(unmutPat q).1]] #[← mkS (.expr (← mk (.tuple #[])))]
      stmts := stmts.push (← located 0 (.expr (← matchOf 14 (← borrowed 16) unit)))
    stmts := stmts.push (← located 1 (.expr chosen))
    pure [← mkC [.var (.text whole)] stmts]

/-- Clauses read, each with where its first token is and that token's
identity, written out: those with a text pattern (`textClausesOf`), and
those with an array pattern with a rest (`restClauses`). `texts`: whether
a text pattern can be among them (a callable's clauses, not a handler's
arms). -/
def textClauses (texts : Bool) (clauses : List (ClauseId × Nat × Nat × Nat)) : P (List ClauseId) := do
  let b ← getThe Flat.Body
  let pats := clauses.filterMap fun (c, _) => match (b.clause c).pats with
    | [p] => some p
    | _ => none
  if !pats.any hasTextPattern then return ← restClauses (clauses.map (·.1))
  unless texts do failAt "a handler's arm has no text pattern: compare in the arm"
  let cover := pats.filter (!hasTextPattern ·)
  if cover.isEmpty then
    failAt "a text pattern is of one text, not every one: end with a clause for the others, `_ => ..`"
  if cover.any fun p => match p with | .array _ (some _) => true | _ => false then
    failAt "a text pattern and an array pattern with `..` are not among one `match`'s clauses: match the array in a clause of its own"
  restClauses (← textClausesOf (some cover) clauses)

end Glorious.Syntax.Parse
