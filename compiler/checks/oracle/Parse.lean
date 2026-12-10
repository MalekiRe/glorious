import Glorious
open Glorious Glorious.Syntax

/-! Whether the compiler's parser reads each file named, with the prelude's
operators and the file's own: `ok` and an outline of its items, one a line
(`compiler/checks/parsecheck.glorious` writes the same of the tools' syntax tree), or
`error` and where (`line:col`, or `line` alone). Run with
`lake env lean --run compiler/checks/oracle/Parse.lean FILES`. -/

/-- A function the parser writes: one written in a block (`name%N`), the
one that works out a constant (`NAME$const`) or a top-level `let`
(`NAME$let`), those of `#[repr(C)]` (`T::c_size`, `T::c_write`,
`T::c_read`, `T::c_shape`), those of an `extern "C" fn` (`f$c_signature`,
`f$c_entry`, `f$c_native`). -/
def made (n : String) : Bool :=
  n.endsWith "$const" || n.endsWith "$let" || n.endsWith "::c_size" || n.endsWith "::c_write" || n.endsWith "::c_read"
    || n.endsWith "::c_shape" || n.endsWith "$c_signature" || n.endsWith "$c_entry" || n.endsWith "$c_native"
    || (match n.splitOn "%" with
        | [_, after] => !after.isEmpty && after.all Char.isDigit
        | _ => false)

/-- Each item written at the top of a file, as its kind and name; what the
parser writes beside them (field names, bounds, attributes, the functions of
constants and of blocks) left out. -/
partial def outline : Item → List String
  | .fn n .. => if made n then [] else [s!"fn {n}"]
  | .alias n .. => [s!"const {n}"]
  | .struct n .. => [s!"struct {n}"]
  | .enum n .. => [s!"enum {n}"]
  | .effect n .. => [s!"effect {n}"]
  | .trait n _ => [s!"trait {n}"]
  | .typeAlias n .. => [s!"type {n}"]
  | .impl i => [s!"impl {i.trait.base}"]
  | .use .. => ["impl Use"]
  | .attr .negativeImpl (tr :: _) => [s!"impl !{tr}"]
  | .module n body =>
    if n == inherentMark then (body.getD []).flatMap outline else [s!"mod {n}"]
  | .import path rename glob =>
    let p := "::".intercalate path
    [s!"use {if glob then p ++ "::*" else p}{match rename with | some r => s!" as {r}" | none => ""}"]
  | .coerce n _ => [s!"coerce {n}"]
  | .fixity => ["fixity"]
  -- (`infix 4 == ref eq`: a fixity whose operands are borrowed.)
  | .attr .byRef _ => ["fixity"]
  | .pub _ i => outline i
  | _ => []

/-- Where an error is: what its message starts with, `line:col:` or `line:`. -/
def position (e : String) : String :=
  let digits := fun (s : String) => s.takeWhile Char.isDigit |>.toString
  let line := digits e
  if line.isEmpty then "?" else
  let rest := (e.drop (line.length)).toString
  if rest.startsWith ":" then
    let col := digits (rest.drop 1).toString
    if !col.isEmpty && ((rest.drop (1 + col.length)).toString.startsWith ":") then s!"{line}:{col}" else line
  else line

def main (args : List String) : IO Unit := do
  let fix ← match readPrelude.get with
    | .ok (_, fix) => pure fix
    | .error e => throw (IO.userError e)
  for path in args do
    IO.println s!"== {path}"
    let src ← IO.FS.readFile path
    match parse fix src (reflect := false) with
    | .ok (items, _) =>
      IO.println "ok"
      for line in items.flatMap outline do IO.println line
    | .error e => IO.println s!"error {position e}  {e.replace "\n" " "}"
