module

public import Glorious.Float

/-!
# Runtime values and operands

Core and bytecode share one notion of runtime value and one notion of operand.
An activation's environment only grows, so an operand names a local by its
position in that environment.
-/

@[expose] public section

namespace Glorious

/-- A step from a value to one of its fields: the field's number, and the
constructor the value has to have been built by for the field to be the one
meant, where a type has several. -/
structure PathStep where
  tag : Option Nat
  field : Nat

/-- Does a value built by constructor `built` have the field a step means? -/
def PathStep.fits (s : PathStep) (built : Nat) : Bool :=
  match s.tag with
  | none => true
  | some t => t == built

/-- A runtime value. -/
inductive Value where
  /-- An integer. Arithmetic keeps it within 64 bits; see `checked`. -/
  | int (n : Int)
  /-- A `struct` or `enum` value: a constructor tag and its fields. -/
  | data (tag : Nat) (fields : List Value)
  /-- A callable: the index of its function and the values it captured. -/
  | clo (fn : Nat) (captures : List Value)
  /-- A resumption: the identity of a captured continuation. -/
  | cont (id : Nat)
  /-- A label: the identity of a label scope. -/
  | label (id : Nat)
  /-- A reference: the address of a memory cell, which borrow of the cell it
  is, and the way from what the cell holds to the part of it the reference is
  to: the steps to take, none for the whole. The cell's own reference
  is borrow zero. Nothing the machine does depends on the borrow: it is there
  so that what it means for a borrow to be respected can be said. -/
  | ref (addr : Nat) (borrow : Nat) (path : List PathStep)

/-- Where the names of the types no program declares start, above every one
a program does. -/
def builtinNames : Nat := 4611686018427387904

/-- The name of the type the types for the typed lowering give what nothing
determined (a type parameter a function holds no value of where it is
called, as one read from a shared cell): no type declares it, so it is held
by the machine, whatever it is. -/
def anyName : Nat := builtinNames + 1

/-- `[T; N]`: the constructor that builds one of `n` elements is
`fixedBase + n`, above every constructor a program declares; its type is
`fixedName` at the element's type and the length, the type `lenBase + n`
for `n`. -/
def fixedBase : Nat := 6917529027641081856
def fixedName : Nat := builtinNames + 2
/-- A line of text the program wrote (host operations 21 and 22): its
fields are its characters' codes. No program builds one. -/
def textLineTag : Nat := fixedBase - 1
def lenBase : Nat := builtinNames + 3

/-- The locals of one activation, oldest first. -/
abbrev Env := List Value

/-- An operand: something that is already a value once locals are looked up. -/
inductive Atom where
  /-- The local at position `i` of the current environment. -/
  | var (i : Nat)
  | int (n : Int)
  deriving Hashable, BEq

/-- A field path into a local: `var.path₀.path₁...`. -/
structure Place where
  var : Nat
  path : List Nat
  deriving Hashable, BEq

/-- An operation on whole numbers of one type (`Prim.int`). -/
inductive IntOp where
  | add | sub | mul
  /-- Towards zero; and what is left. Wrong of a divisor of zero. -/
  | div | rem
  /-- `1` if the first is smaller (or the two equal), else `0`. -/
  | lt | eq
  /-- Bit by bit, on the type's bits. -/
  | and | or | xor
  /-- Moved up by the second, wrong if a bit that is set is lost; moved down
  (with its sign, for a type with one). -/
  | shl | shr
  /-- The first, if it is at least zero and below the second: a place in
  something of that many places. -/
  | below
  /-- Added, and multiplied, kept to the type's bits: what does not fit
  wraps around, as Rust's `wrapping_add` and `wrapping_mul` do. -/
  | wadd | wmul
  deriving Hashable, BEq, Repr, Inhabited

/-- Machine intrinsics. Their meaning is shared by both machines. -/
inductive Prim where
  /-- An operation on whole numbers of a type `w` bits wide, with a sign if
  `w` is positive (`Syntax.scalars`' widths), each operand and the result
  one of the type: a result that does not fit is wrong. The typed lowering
  says `w` from the operands' type; 0 is "not said" (a program not checked,
  whose whole numbers are `i64`s), taken as 64 bits with a sign. A `u128` is held as the integer with the same bits read with a
  sign (`decodeW`). -/
  | int (op : IntOp) (w : Int)
  /-- A whole number of a type `src` bits wide as one of `dst` bits (`x as
  T`): wrong if it does not fit. Widths as `int`'s. -/
  | conv (src dst : Int)
  /-- `x as T` where `x` or `T` is a float, as Rust's `as`: `kind` 0, a
  whole number of `src` bits as the float of `dst` bits nearest it; 1, a
  float of `src` bits as a whole number of `dst` bits, what is after its
  point dropped, the type's bound nearest where it does not fit, 0 of a NaN;
  2, a float as one of the other width (nearest; exactly the other way). A
  float's width is `Syntax.scalarBits`': 64 of `f64`, -32 of `f32`; a whole
  number's as `int`'s. Widths said by the typed lowering. -/
  | floatAs (kind : Nat) (src dst : Int)
  /-- Floating point: an integer is the bits of a 64-bit IEEE 754 number, and
  the result of each is the true result rounded to nearest, ties to even. -/
  | f64Add
  | f64Sub
  | f64Mul
  | f64Div
  /-- `1` if the first number is smaller, else `0`; `0` if either is a NaN. -/
  | f64Lt
  /-- `1` if the numbers are equal, else `0`; `0` if either is a NaN. -/
  | f64Eq
  /-- The number nearest the first integer. The second is not read. -/
  | f64OfInt
  /-- The number without what is after its point. No meaning for infinity, a
  NaN, or what does not fit. The second is not read. -/
  | f64ToInt
  /-- The bits of the 32-bit number nearest. The second is not read. -/
  | f64Narrow
  /-- The 64-bit number a 32-bit one is. The second is not read. -/
  | f64Widen
  /-- The number nearest the first integer times ten to the second. -/
  | f64OfDecimal
  /-- The number to as many digits as the second integer says, 1 to 17: the
  digits as an integer, without the sign. No meaning for infinity or a NaN. -/
  | f64Digits
  /-- With `f64Digits`: the power of ten its digits are to be multiplied by. -/
  | f64Exp10
  /-- The square root. The second is not read. -/
  | f64Sqrt
  /-- The number without what is after its point, the way the second integer
  says: 0 down, 1 up, 2 towards zero, 3 to the nearest. -/
  | f64Round
  /-- A float or a character as the bits it is held in (`into`: the bits as
  it), or the bits as it: the value as it is, of another type. -/
  | cast (bits : Int) (into : Bool)
  /-- Of `[T; N]`: `0` one made of an array of exactly the length given,
  `1` an array made of one, `2` the element at a place, `3` one with
  another element at a place, `4` its length. -/
  | fixed (op : Nat)
  deriving Hashable, BEq

/-- A computation that produces a value without transferring control. -/
inductive Rhs where
  | atom (a : Atom)
  | prim (p : Prim) (args : List Atom)
  | construct (tag : Nat) (args : List Atom)
  /-- Read a field path out of a local. -/
  | place (pl : Place)
  | closure (fn : Nat) (captures : List Atom)
  deriving Hashable, BEq

namespace Value

/-- The unit value: the empty tuple. -/
def unit : Value := .data 0 []

/-- Follow a field path into a value. -/
def follow : Value → List Nat → Option Value
  | v, [] => some v
  | .data _ fields, i :: path =>
    match fields[i]? with
    | some field => field.follow path
    | none => none
  | .int _, _ :: _ => none
  | .clo _ _, _ :: _ => none
  | .cont _, _ :: _ => none
  | .label _, _ :: _ => none
  | .ref _ _ _, _ :: _ => none

/-- The part of a value that steps lead to. There is none where a field is
not there, or where the value was built by another constructor than a step
expects. -/
def part : Value → List PathStep → Option Value
  | v, [] => some v
  | .data tag fields, s :: path =>
    match s.fits tag, fields[s.field]? with
    | true, some field => field.part path
    | _, _ => none
  | .int _, _ :: _ => none
  | .clo _ _, _ :: _ => none
  | .cont _, _ :: _ => none
  | .label _, _ :: _ => none
  | .ref _ _ _, _ :: _ => none

/-- A value with the part that steps lead to replaced. -/
def putPart : Value → List PathStep → Value → Option Value
  | _, [], w => some w
  | .data tag fields, s :: path, w =>
    match s.fits tag, fields[s.field]? with
    | true, some field =>
      match field.putPart path w with
      | some field' => some (.data tag (fields.set s.field field'))
      | none => none
    | _, _ => none
  | .int _, _ :: _, _ => none
  | .clo _ _, _ :: _, _ => none
  | .cont _, _ :: _, _ => none
  | .label _, _ :: _, _ => none
  | .ref _ _ _, _ :: _, _ => none

/-- Is this value built by constructor `tag` with exactly `arity` fields? -/
def isCtor (v : Value) (tag arity : Nat) : Bool :=
  match v with
  | .data t fields => tag == t && arity == fields.length
  | .int _ | .clo _ _ | .cont _ | .label _ | .ref _ _ _ => false

/-- Is this value the integer `n`? -/
def isInt (v : Value) (n : Int) : Bool :=
  match v with
  | .int m => n == m
  | .data _ _ | .clo _ _ | .cont _ | .label _ | .ref _ _ _ => false

end Value

namespace Place

def eval (ρ : Env) (pl : Place) : Option Value :=
  match ρ[pl.var]? with
  | some v => v.follow pl.path
  | none => none

/-- The place of field `i` of this place. -/
def child (pl : Place) (i : Nat) : Place := ⟨pl.var, pl.path ++ [i]⟩

end Place

/-- Integers are 64-bit and arithmetic is checked: a result outside this range
has no meaning. -/
def checked (n : Int) : Option Value :=
  if -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 then some (.int n) else none

/-- An integer within 128 bits. What holds an integer on either machine holds
this much; `checked` is what the integers of `i64` are kept to. -/
def checkedWide (n : Int) : Option Value :=
  if -170141183460469231731687303715884105728 ≤ n ∧ n ≤ 170141183460469231731687303715884105727
  then some (.int n) else none

/-- The 128 bits of an integer, read without a sign. -/
def unsigned (a : Int) : Nat := (a % 340282366920938463463374607431768211456).toNat

/-- The integer whose 128 bits these are, if they fit in 128. -/
def ofUnsigned (n : Nat) : Option Value :=
  if n < 170141183460469231731687303715884105728 then some (.int n)
  else if n < 340282366920938463463374607431768211456 then
    some (.int ((n : Int) - 340282366920938463463374607431768211456))
  else none

/-- Does an integer fit in a width: so many bits with a sign if the width is
positive, without one if it is negative? -/
def fits (a width : Int) : Bool :=
  if width > 0 then -(2 ^ (width.toNat - 1) : Int) ≤ a && a < 2 ^ (width.toNat - 1)
  else if width < 0 then 0 ≤ a && a < 2 ^ (-width).toNat
  else false

/-- An integer that may have no meaning, as a value. -/
def checkedOpt : Option Int → Option Value
  | some n => checked n
  | none => none

/-- The value a whole number of a type `w` bits wide is: a `u128`'s bits
read without a sign. (`w` 0, not said: 64 with a sign.) -/
def decodeW (w : Int) (a : Int) : Int := if w == -128 then (unsigned a : Int) else a

/-- A whole number as one of a type `w` bits wide, if it fits. -/
def encodeW (w : Int) (r : Int) : Option Value :=
  let w := if w == 0 then 64 else w
  if fits r w then
    some (.int (if w == -128 && 170141183460469231731687303715884105728 ≤ r
      then r - 340282366920938463463374607431768211456 else r))
  else none

/-- Bit by bit on a type `w` bits wide. -/
def bitwise (w : Int) (f : Nat → Nat → Nat) (a b : Int) : Option Value :=
  let n := if w == 0 then 64 else w.natAbs
  let m : Int := 2 ^ n
  let ub := fun (x : Int) => (x % m).toNat
  let r : Int := f (ub a) (ub b)
  -- (Read back with a sign where the type has one.)
  encodeW w (if w ≥ 0 && 2 ^ (n - 1) ≤ r then r - m else r)

/-- A whole number kept to the bits of a type `w` bits wide, read back with
a sign where the type has one. -/
def wrapped (w : Int) (r : Int) : Option Value :=
  let n := if w == 0 then 64 else w.natAbs
  let m : Int := 2 ^ n
  let u := r % m
  encodeW w (if w ≥ 0 && 2 ^ (n - 1) ≤ u then u - m else u)

def IntOp.eval (w : Int) (op : IntOp) (a b : Int) : Option Value :=
  let x := decodeW w a
  let y := decodeW w b
  match op with
  | .add => encodeW w (x + y)
  | .sub => encodeW w (x - y)
  | .mul => encodeW w (x * y)
  | .div => if y = 0 then none else encodeW w (Int.tdiv x y)
  | .rem => if y = 0 then none else encodeW w (Int.tmod x y)
  | .lt => some (.int (if x < y then 1 else 0))
  | .eq => some (.int (if x = y then 1 else 0))
  | .and => bitwise w (· &&& ·) a b
  | .or => bitwise w (· ||| ·) a b
  | .xor => bitwise w (· ^^^ ·) a b
  | .shl => if 0 ≤ y ∧ y < (if w == 0 then 64 else w.natAbs) then encodeW w (x * 2 ^ y.toNat) else none
  | .shr => if 0 ≤ y then encodeW w (x >>> y.toNat) else none
  | .below => if 0 ≤ x ∧ x < y then encodeW w x else none
  | .wadd => wrapped w (x + y)
  | .wmul => wrapped w (x * y)

/-- The least and the greatest whole number of a type `w` bits wide. -/
def bounds (w : Int) : Int × Int :=
  let w := if w == 0 then 64 else w
  if w > 0 then (-(2 ^ (w.toNat - 1) : Int), 2 ^ (w.toNat - 1) - 1)
  else (0, 2 ^ (-w).toNat - 1)

/-- `Prim.floatAs`: the value `a` holds as the type of `dst` bits. -/
def floatAsEval (kind : Nat) (src dst : Int) (a : Int) : Option Value :=
  -- (A width not said, 0, is 64. A float of either width as what it stands
  -- for; held as its bits, an `f32`'s without a sign.)
  let src := if src == 0 then 64 else src
  let dst := if dst == 0 then 64 else dst
  let num := fun (w : Int) (x : Int) => if w == 64 then Ieee.f64 x else Ieee.binary32.decode (Ieee.toBits x % 4294967296)
  let held := fun (w : Int) (bits : Nat) => if w == 64 then Ieee.ofBits bits else ((bits % 4294967296 : Nat) : Int)
  match kind with
  | 0 =>
    let fmt := if dst == 64 then Ieee.binary64 else Ieee.binary32
    some (.int (held dst (Ieee.ofInt fmt (decodeW src a))))
  | 1 =>
    let (lo, hi) := bounds dst
    let whole : Int := match num src a with
      | .nan => 0
      | .inf neg => if neg then lo else hi
      | n => let w := (Ieee.toInt n).getD 0; if w < lo then lo else if hi < w then hi else w
    encodeW dst whole
  | _ =>
    if src == dst then some (.int a)
    else if dst == 64 then checked (Ieee.f64Widen a) else checked (Ieee.f64Narrow a)

def Prim.eval : Prim → List Value → Option Value
  | .cast _ _, [.int a] => some (.int a)
  | .int op w, [.int a, .int b] => op.eval w a b
  | .conv src dst, [.int a] => encodeW dst (decodeW src a)
  | .floatAs kind src dst, [.int a] => floatAsEval kind src dst a
  | .f64Add, [.int a, .int b] => checked (Ieee.f64Add a b)
  | .f64Sub, [.int a, .int b] => checked (Ieee.f64Sub a b)
  | .f64Mul, [.int a, .int b] => checked (Ieee.f64Mul a b)
  | .f64Div, [.int a, .int b] => checked (Ieee.f64Div a b)
  | .f64Lt, [.int a, .int b] => checked (Ieee.f64Lt a b)
  | .f64Eq, [.int a, .int b] => checked (Ieee.f64Eq a b)
  | .f64OfInt, [.int a, .int _] => checked (Ieee.f64OfInt a)
  | .f64ToInt, [.int a, .int _] => checkedOpt (Ieee.f64ToInt a)
  | .f64Narrow, [.int a, .int _] => checked (Ieee.f64Narrow a)
  | .f64Widen, [.int a, .int _] => checked (Ieee.f64Widen a)
  | .f64OfDecimal, [.int a, .int b] => checked (Ieee.f64OfDecimal a b)
  | .f64Digits, [.int a, .int b] => checkedOpt (Ieee.f64Digits a b)
  | .f64Exp10, [.int a, .int b] => checkedOpt (Ieee.f64Exp10 a b)
  | .f64Sqrt, [.int a, .int _] => checked (Ieee.f64Sqrt a)
  | .f64Round, [.int a, .int b] => checkedOpt (Ieee.f64Round a b)
  -- (`[x; n]`: `n` of one value.)
  | .fixed 0, [x, .int n] => if 0 ≤ n then some (.data (fixedBase + n.toNat) (List.replicate n.toNat x)) else none
  | .fixed 2, [.data _ fields, .int i] => if 0 ≤ i then fields[i.toNat]? else none
  | .fixed 4, [.data _ fields] => some (.int fields.length)
  | .fixed 3, [.data tag fields, .int i, v] =>
    if 0 ≤ i ∧ i.toNat < fields.length then some (.data tag (fields.set i.toNat v)) else none
  | _, _ => none

def Atom.eval (ρ : Env) : Atom → Option Value
  | .var i => ρ[i]?
  | .int n => some (.int n)

def evalAtoms (ρ : Env) : List Atom → Option (List Value)
  | [] => some []
  | a :: as =>
    match a.eval ρ, evalAtoms ρ as with
    | some v, some vs => some (v :: vs)
    | _, _ => none

def Rhs.eval (ρ : Env) : Rhs → Option Value
  | .atom a | .place a => a.eval ρ
  | .prim p args =>
    match evalAtoms ρ args with
    | some vs => p.eval vs
    | none => none
  | .construct tag args =>
    match evalAtoms ρ args with
    | some vs => some (.data tag vs)
    | none => none
  | .closure fn captures =>
    match evalAtoms ρ captures with
    | some vs => some (.clo fn vs)
    | none => none

end Glorious
