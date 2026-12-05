module

public import Glorious.Syntax.Ast

/-!
# The prelude

Written in Glorious, in the files of `library/prelude/`, read when the
compiler is built (`include_str`), as the library's are (`Glorious.Std`); what
is written out for each scalar type and array length is written here. None
of these names is known to the compiler: conditionals,
matching, boolean operators, arithmetic operators and loops are ordinary
functions over the kernel.

Arithmetic and comparison are traits, which the checker resolves. A program
run without the checker has no traits, so for it there is a second prelude in
which the operators are `i64`'s alone.
-/

public section

namespace Glorious.Prelude

private def core : String := include_str "../library/prelude/core.glorious"

/-- The machine's operations, each with its type. -/
private def intrinsics : String := include_str "../library/prelude/intrinsics.glorious"

/-- The operators as traits, with what `i64` has of them. -/
private def operators : String := include_str "../library/prelude/operators.glorious"

/-- The operators of `i64` alone: for a program that is not checked. -/
private def intOperators : String := include_str "../library/prelude/int_operators.glorious"

private def world : String := include_str "../library/prelude/world.glorious"

/-- Iteration and `Vec`. -/
private def collections : String := include_str "../library/prelude/vec.glorious"

/-- `String`, and writing values as text: `Display`, `Debug`, `Formatter`. -/
private def strings : String := include_str "../library/prelude/string.glorious"

/-- What a type of whole numbers has: the machine's operations at the
type, each result one of it (the operation checks). A literal of the type
written for the operations that need one (`0{t}`). -/
private def wholeNumber (t : String) (width : Int) : String :=
  let op := fun (prim : String) => "{ " ++ s!"{prim}(a, b)" ++ " }"
  let test := fun (e : String) => "{ " ++ e ++ " }"
  let neg := if width > 0 then s!"impl Neg for {t} \{ fn negate(a: {t}) -> {t} {test s!"int_sub(0{t}, a)"} }\n" else ""
  -- (Written as text through the widest type of its sign; one that 64 bits
  -- hold with a sign, in them.)
  let shown := if width == -128 then "write_unsigned(out, *x)"
    else if width == -64 then s!"let v = *x; if(v <= 9223372036854775807{t}) \{ write_small(out, v as i64) } else \{ write_whole(out, v as i128) }"
    else if width ≤ 64 then "write_small(out, *x as i64)" else "write_whole(out, *x as i128)"
  -- (Its least and greatest values and its bits, as Rust's `i8::MIN`.)
  let bits := width.natAbs
  let (least, most) : Int × Int := if width > 0 then (-(2 ^ (bits - 1) : Int), 2 ^ (bits - 1) - 1) else (0, 2 ^ bits - 1)
  s!"
impl {t} \{
    pub const MIN: {t} = {least}{t};
    pub const MAX: {t} = {most}{t};
    pub const BITS: u32 = {bits}u32;
    pub fn from_str_radix(text: &str, radix: u32) -> Result<{t}, IntParseError> \{ int_parse(text, radix, {least}{t}, {most}{t}) }
    pub fn format_radix(value: {t}, radix: u32) -> Result<String, RadixError> \{ int_format_radix(value, radix) }
}
impl FromStr for {t} \{ type Err = IntParseError; fn from_str(text: &str) -> Result<{t}, IntParseError> \{ int_parse(text, 10u32, {least}{t}, {most}{t}) } }
impl Add for {t} \{ type Output = {t}; fn +(a: {t}, b: {t}) -> {t} {op "int_add"} }
impl Sub for {t} \{ fn -(a: {t}, b: {t}) -> {t} {op "int_sub"} }
impl Mul for {t} \{ fn *(a: {t}, b: {t}) -> {t} {op "int_mul"} }
impl Div for {t} \{ fn /(a: {t}, b: {t}) -> {t} {op "int_div"} }
impl Rem for {t} \{ fn %(a: {t}, b: {t}) -> {t} {op "int_rem"} }
{neg}impl Eq for {t} \{ fn ==(a: {t}, b: {t}) -> Bool {test "bool(int_eq(a, b))"} }
impl Ord for {t} \{ fn <(a: {t}, b: {t}) -> Bool {test "bool(int_lt(a, b))"} }
impl Bits for {t} \{
    fn bit_and(a: {t}, b: {t}) -> {t} {op "int_and"}
    fn bit_or(a: {t}, b: {t}) -> {t} {op "int_or"}
    fn bit_xor(a: {t}, b: {t}) -> {t} {op "int_xor"}
    fn shl(a: {t}, n: i64) -> {t} {test s!"int_shl(a, n as {t})"}
    fn shr(a: {t}, n: i64) -> {t} {test s!"int_shr(a, n as {t})"}
}
impl Step for {t} \{ fn step_up(a: {t}) -> {t} {test s!"int_add(a, 1{t})"} }
impl ToInt for {t} \{ fn int(x: {t}) -> i64 {test "x as i64"} }
impl Whole for {t} \{
    fn whole(x: {t}) -> i128 {test "x as i128"}
    fn of_whole(n: i128) -> {t} {test s!"n as {t}"}
}
impl Display for {t} \{ fn fmt(x: &{t}, out: &mut Formatter) \{ {shown} } }
impl Debug for {t} \{ fn fmt(x: &{t}, out: &mut Formatter) \{ {shown} } }
impl Clone for {t} \{ fn clone(v: &{t}) -> {t} \{ *v } }
{if t == "i64" then "" else s!"fn {t}(n: i64) -> {t} {test s!"n as {t}"}\n"}"

/-- Each scalar type's value written as a whole number (what the elaborator
makes a literal of the type with, `Syntax.scalarMakers`); a float's and a
character's bits, and back. -/
private def casts : String :=
  String.join (Syntax.scalars.map fun (t, _) => s!"#[intrinsic] fn {t}_of(n: i64) -> {t};\n")
    ++ String.join (["f64", "f32", "char"].map fun t => s!"#[intrinsic] fn {t}_bits(x: {t}) -> i64;\n")

/-- The scalar types: what each has. -/
private def scalars : String :=
  (include_str "../library/prelude/scalars.glorious") ++ String.join ((("i64", some 64) :: Syntax.scalars).filterMap fun (t, width) => width.map fun w =>
    wholeNumber t w)

/-- A `[T; N]` as a tuple of its elements, for each length up to eight: what
`let [a, b, c] = xs` takes `xs` apart with. Written out for each length,
since a length is a type and a tuple of so many is another. -/
private def fixedElements : String :=
  let number := fun (n : Nat) =>
    let rec bits (fuel k : Nat) : String :=
      match fuel, k with
      | _, 0 => "Z"
      | 0, _ => "Z"
      | fuel + 1, k => (if k % 2 == 0 then "B0<" else "B1<") ++ bits fuel (k / 2) ++ ">"
    bits 64 n
  let one := fun (n : Nat) =>
    let places := List.range n
    let tuple := fun (xs : List String) => match xs with
      | [] => "()"
      | [x] => s!"({x},)"
      | xs => s!"({", ".intercalate xs})"
    -- (Each element read out where it is, and the array let go of without
    -- being destroyed: its elements are the tuple's now.)
    let reads := places.map fun i => s!"let x{i} = unsafe \{ read_out(fixed_at(&a, {i})) }; "
    s!"impl<T> Elements for Fixed<T, {number n}> \{
    type Each = {tuple (places.map fun _ => "T")};
    fn elements(a: Fixed<T, {number n}>) -> {tuple (places.map fun _ => "T")} \{ {String.join reads}let _: () = unsafe \{ transmute(a) }; {tuple (places.map fun i => s!"x{i}")} }
}
"
  "
// A `[T; N]` as a tuple of its elements: `let [a, b, c] = xs`.
trait Elements { type Each; #[lang(elements)] fn elements(Self) -> Each }
" ++ String.join ((List.range 9).map one)


private def layouts : String := include_str "../library/prelude/layouts.glorious"

def source : String := intrinsics ++ casts ++ core ++ operators ++ scalars ++ world ++ collections ++ strings ++ fixedElements ++ layouts

/-- The prelude of a program run without the checker. -/
def unchecked : String := intrinsics ++ casts ++ core ++ intOperators ++ world


end Glorious.Prelude
