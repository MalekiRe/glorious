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

/-- Writing out, an effect (`Console`), and what runs `main` answering it. -/
private def console : String := include_str "../library/prelude/console.glorious"

/-- Iteration, `Vec`, and what slices have beside their elements. -/
private def collections : String := (include_str "../library/prelude/vec.glorious") ++ (include_str "../library/prelude/slices.glorious")

/-- `String`, and writing values as text: `Display`, `Debug`, `Formatter`. -/
private def strings : String := include_str "../library/prelude/string.glorious"

/-- A type of whole numbers' own functions beside its operators, Rust's
(`checked_add`, `count_ones`, `to_be_bytes`, ..): each a `whole_*` of
`integers.glorious` given the type's bounds and bits. `un` is the type
without a sign of as many bits, `sg` the one with. -/
private def wholeMethods (t : String) (width : Int) : String :=
  let bits := width.natAbs
  let signed := width > 0
  let (least, most) : Int × Int := if signed then (-(2 ^ (bits - 1) : Int), 2 ^ (bits - 1) - 1) else (0, 2 ^ bits - 1)
  let pairs := [("i8", "u8"), ("i16", "u16"), ("i32", "u32"), ("i64", "u64"), ("i128", "u128"), ("isize", "usize")]
  let un := if signed then ((pairs.lookup t).getD t) else t
  let sg := if signed then t else ((pairs.find? (·.2 == t)).map (·.1)).getD t
  let umost : Int := 2 ^ bits - 1
  let k := s!"{least}{t}, {most}{t}"
  let kb := s!"{k}, {bits}u32"
  let n := bits / 8
  let m := fun (sig body : String) => s!"    pub fn {sig} \{ {body} }\n"
  let bytes := fun (order : List Nat) => "[" ++ ", ".intercalate (order.map fun i => s!"whole_byte(x, {i}u32, {kb})") ++ "]"
  let common := String.join [
    m s!"min_value() -> {t}" s!"{least}{t}",
    m s!"max_value() -> {t}" s!"{most}{t}",
    m "bits() -> u32" s!"{bits}u32",
    m s!"min(a: {t}, b: {t}) -> {t}" s!"if(b < a) \{ b } else \{ a }",
    m s!"max(a: {t}, b: {t}) -> {t}" s!"if(b < a) \{ a } else \{ b }",
    m s!"clamp(a: {t}, low: {t}, high: {t}) -> {t}" s!"if(high < low) \{ abort(\"`clamp` of a least value above the greatest\") } else \{ if(a < low) \{ low } else \{ if(high < a) \{ high } else \{ a } } }",
    m s!"checked_add(a: {t}, b: {t}) -> Option<{t}>" s!"whole_checked_add(a, b, {k})",
    m s!"checked_sub(a: {t}, b: {t}) -> Option<{t}>" s!"whole_checked_sub(a, b, {k})",
    m s!"checked_mul(a: {t}, b: {t}) -> Option<{t}>" s!"whole_checked_mul(a, b, {k})",
    m s!"checked_div(a: {t}, b: {t}) -> Option<{t}>" s!"whole_checked_div(a, b, {k})",
    m s!"checked_rem(a: {t}, b: {t}) -> Option<{t}>" s!"whole_checked_rem(a, b, {k})",
    m s!"checked_div_euclid(a: {t}, b: {t}) -> Option<{t}>" s!"whole_checked_div_euclid(a, b, {k})",
    m s!"checked_rem_euclid(a: {t}, b: {t}) -> Option<{t}>" s!"whole_checked_rem_euclid(a, b, {k})",
    m s!"checked_neg(a: {t}) -> Option<{t}>" s!"whole_checked_neg(a, {k})",
    m s!"checked_shl(a: {t}, count: u32) -> Option<{t}>" s!"whole_checked_shl(a, count, {least}{t}, {bits}u32)",
    m s!"checked_shr(a: {t}, count: u32) -> Option<{t}>" s!"whole_checked_shr(a, count, {bits}u32)",
    m s!"checked_pow(a: {t}, exponent: u32) -> Option<{t}>" s!"whole_checked_pow(a, exponent, {k})",
    m s!"wrapping_add(a: {t}, b: {t}) -> {t}" "int_wrapping_add(a, b)",
    m s!"wrapping_sub(a: {t}, b: {t}) -> {t}" s!"whole_wrapping_sub(a, b, {k})",
    m s!"wrapping_mul(a: {t}, b: {t}) -> {t}" "int_wrapping_mul(a, b)",
    m s!"wrapping_div(a: {t}, b: {t}) -> {t}" s!"whole_wrapping_div(a, b, {k})",
    m s!"wrapping_rem(a: {t}, b: {t}) -> {t}" s!"whole_wrapping_rem(a, b, {k})",
    m s!"wrapping_neg(a: {t}) -> {t}" s!"whole_wrapping_neg(a, {k})",
    m s!"wrapping_shl(a: {t}, count: u32) -> {t}" s!"whole_wrapping_shl(a, count, {least}{t}, {bits}u32)",
    m s!"wrapping_shr(a: {t}, count: u32) -> {t}" s!"whole_wrapping_shr(a, count, {bits}u32)",
    m s!"wrapping_pow(a: {t}, exponent: u32) -> {t}" "whole_wrapping_pow(a, exponent)",
    m s!"saturating_add(a: {t}, b: {t}) -> {t}" s!"whole_saturating_add(a, b, {k})",
    m s!"saturating_sub(a: {t}, b: {t}) -> {t}" s!"whole_saturating_sub(a, b, {k})",
    m s!"saturating_mul(a: {t}, b: {t}) -> {t}" s!"whole_saturating_mul(a, b, {k})",
    m s!"saturating_div(a: {t}, b: {t}) -> {t}" s!"whole_saturating_div(a, b, {k})",
    m s!"saturating_pow(a: {t}, exponent: u32) -> {t}" s!"whole_saturating_pow(a, exponent, {k})",
    m s!"overflowing_add(a: {t}, b: {t}) -> ({t}, Bool)" s!"(int_wrapping_add(a, b), whole_checked_add(a, b, {k}).is_none())",
    m s!"overflowing_sub(a: {t}, b: {t}) -> ({t}, Bool)" s!"(whole_wrapping_sub(a, b, {k}), whole_checked_sub(a, b, {k}).is_none())",
    m s!"overflowing_mul(a: {t}, b: {t}) -> ({t}, Bool)" s!"(int_wrapping_mul(a, b), whole_checked_mul(a, b, {k}).is_none())",
    m s!"overflowing_div(a: {t}, b: {t}) -> ({t}, Bool)" s!"(whole_wrapping_div(a, b, {k}), whole_div_over(a, b, {k}))",
    m s!"overflowing_rem(a: {t}, b: {t}) -> ({t}, Bool)" s!"(whole_wrapping_rem(a, b, {k}), whole_div_over(a, b, {k}))",
    m s!"overflowing_neg(a: {t}) -> ({t}, Bool)" s!"(whole_wrapping_neg(a, {k}), whole_checked_neg(a, {k}).is_none())",
    m s!"overflowing_shl(a: {t}, count: u32) -> ({t}, Bool)" s!"(whole_wrapping_shl(a, count, {least}{t}, {bits}u32), count >= {bits}u32)",
    m s!"overflowing_shr(a: {t}, count: u32) -> ({t}, Bool)" s!"(whole_wrapping_shr(a, count, {bits}u32), count >= {bits}u32)",
    m s!"overflowing_pow(a: {t}, exponent: u32) -> ({t}, Bool)" s!"(whole_wrapping_pow(a, exponent), whole_checked_pow(a, exponent, {k}).is_none())",
    m s!"pow(a: {t}, exponent: u32) -> {t}" "whole_pow(a, exponent)",
    m s!"div_euclid(a: {t}, b: {t}) -> {t}" "whole_div_euclid(a, b)",
    m s!"rem_euclid(a: {t}, b: {t}) -> {t}" "whole_rem_euclid(a, b)",
    m s!"count_ones(a: {t}) -> u32" s!"whole_count_ones(a, {k})",
    m s!"count_zeros(a: {t}) -> u32" s!"{bits}u32 - whole_count_ones(a, {k})",
    m s!"leading_zeros(a: {t}) -> u32" s!"whole_leading_zeros(a, {bits}u32)",
    m s!"trailing_zeros(a: {t}) -> u32" s!"whole_trailing_zeros(a, {kb})",
    m s!"leading_ones(a: {t}) -> u32" s!"whole_leading_zeros(int_xor(a, whole_ones({k})), {bits}u32)",
    m s!"trailing_ones(a: {t}) -> u32" s!"whole_trailing_zeros(int_xor(a, whole_ones({k})), {kb})",
    m s!"rotate_left(a: {t}, count: u32) -> {t}" s!"whole_rotate_left(a, count, {kb})",
    m s!"rotate_right(a: {t}, count: u32) -> {t}" s!"whole_rotate_right(a, count, {kb})",
    m s!"reverse_bits(a: {t}) -> {t}" s!"whole_reverse_bits(a, {kb})",
    m s!"swap_bytes(x: {t}) -> {t}" s!"whole_swap_bytes(x, {kb})",
    -- (Every target is little-endian.)
    m s!"to_be(x: {t}) -> {t}" s!"whole_swap_bytes(x, {kb})",
    m s!"from_be(x: {t}) -> {t}" s!"whole_swap_bytes(x, {kb})",
    m s!"to_le(x: {t}) -> {t}" "x",
    m s!"from_le(x: {t}) -> {t}" "x",
    m s!"to_le_bytes(x: {t}) -> [u8; {n}]" (bytes (List.range n)),
    m s!"to_be_bytes(x: {t}) -> [u8; {n}]" (bytes (List.range n).reverse),
    m s!"to_ne_bytes(x: {t}) -> [u8; {n}]" (bytes (List.range n)),
    m s!"from_le_bytes(b: [u8; {n}]) -> {t}" s!"whole_from_bytes(&b, false, {kb})",
    m s!"from_be_bytes(b: [u8; {n}]) -> {t}" s!"whole_from_bytes(&b, true, {kb})",
    m s!"from_ne_bytes(b: [u8; {n}]) -> {t}" s!"whole_from_bytes(&b, false, {kb})",
    m s!"is_power_of_two(a: {t}) -> Bool" "whole_is_power_of_two(a)",
    m s!"checked_next_power_of_two(a: {t}) -> Option<{t}>" s!"whole_checked_next_power_of_two(a, {least}{t}, {bits}u32)",
    m s!"checked_ilog(a: {t}, base: {t}) -> Option<u32>" "whole_checked_ilog(a, base)",
    m s!"checked_ilog2(a: {t}) -> Option<u32>" s!"whole_checked_ilog2(a, {bits}u32)",
    m s!"checked_ilog10(a: {t}) -> Option<u32>" s!"whole_checked_ilog(a, 10{t})",
    m s!"ilog(a: {t}, base: {t}) -> u32" "whole_log_of(whole_checked_ilog(a, base))",
    m s!"ilog2(a: {t}) -> u32" s!"whole_log_of(whole_checked_ilog2(a, {bits}u32))",
    m s!"ilog10(a: {t}) -> u32" s!"whole_log_of(whole_checked_ilog(a, 10{t}))",
    m s!"isqrt(a: {t}) -> {t}" s!"whole_some(whole_checked_isqrt(a, {least}{t}, {bits}u32), \"argument of integer square root cannot be negative\")",
    m s!"abs_diff(a: {t}, b: {t}) -> {un}" s!"whole_abs_diff(a, b, {k}, {umost}{un})"]
  let own := if signed then String.join [
    m s!"abs(a: {t}) -> {t}" "whole_abs(a)",
    m s!"checked_abs(a: {t}) -> Option<{t}>" s!"whole_checked_abs(a, {k})",
    m s!"wrapping_abs(a: {t}) -> {t}" s!"whole_wrapping_abs(a, {k})",
    m s!"saturating_abs(a: {t}) -> {t}" s!"if(a == {least}{t}) \{ {most}{t} } else \{ whole_abs(a) }",
    m s!"overflowing_abs(a: {t}) -> ({t}, Bool)" s!"(whole_wrapping_abs(a, {k}), a == {least}{t})",
    m s!"saturating_neg(a: {t}) -> {t}" s!"if(a == {least}{t}) \{ {most}{t} } else \{ 0{t} - a }",
    m s!"checked_isqrt(a: {t}) -> Option<{t}>" s!"whole_checked_isqrt(a, {least}{t}, {bits}u32)",
    m s!"unsigned_abs(a: {t}) -> {un}" s!"whole_unsigned_abs(a, {k})",
    m s!"cast_unsigned(a: {t}) -> {un}" s!"whole_unsign(a, {k})",
    m s!"signum(a: {t}) -> {t}" "whole_signum(a)",
    m s!"is_positive(a: {t}) -> Bool" s!"a > 0{t}",
    m s!"is_negative(a: {t}) -> Bool" s!"a < 0{t}"]
  else String.join [
    m s!"cast_signed(a: {t}) -> {sg}" s!"whole_sign(a, {-(2 ^ (bits - 1) : Int)}{sg}, {2 ^ (bits - 1) - 1}{sg})",
    m s!"next_power_of_two(a: {t}) -> {t}" s!"whole_some(whole_checked_next_power_of_two(a, 0{t}, {bits}u32), \"the next power of two does not fit\")",
    m s!"div_ceil(a: {t}, b: {t}) -> {t}" "whole_div_ceil(a, b)"]
  common ++ own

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
{wholeMethods t width}}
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
  (include_str "../library/prelude/scalars.glorious") ++ (include_str "../library/prelude/integers.glorious") ++ (include_str "../library/prelude/floats.glorious") ++ String.join ((("i64", some 64) :: Syntax.scalars).filterMap fun (t, width) => width.map fun w =>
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

def source : String := intrinsics ++ casts ++ core ++ operators ++ scalars ++ world ++ collections ++ strings ++ console ++ fixedElements ++ layouts

/-- The prelude of a program run without the checker. -/
def unchecked : String := intrinsics ++ casts ++ core ++ intOperators ++ world ++
  -- (No effects are checked: writing is the machine's at once.)
  "fn print<T>(value: T) where T: Use<[1, 1]> { host_write(value) }\n"


end Glorious.Prelude
