module

public import Glorious.Elab
public import Glorious.Core.Semantics
public import Glorious.Lower.Typed

/-!
# Constants, worked out at compile time

A constant, `const NAME: T = value;`, is a function of its own,
`NAME$const`, which every use of the name calls. Once the program is lowered
by its types, each such function is run on the Core machine, the proved one,
before the program is: what it gives is written back as the function's body,
a value built from nothing, so what runs is a value and not the work of
making it. It runs lowered, so that its whole numbers are of their types
(`Prim.int`'s width): `200u8 + 100` goes wrong there as where the program
runs. What goes wrong in it, a failed `assert`, a division by nothing, more
steps than are given, is said where the program is compiled, with what it
wrote.
-/

public section

namespace Glorious.Comptime

open Glorious.Core

/-- One step of Core that builds a value from nothing, binding the next
local: a right-hand side, or where one of the program's static blocks is
(`MemOp.staticAt`). -/
inductive Made where
  | rhs (r : Rhs)
  | static (i : Nat)

/-- What the memory was when a constant was worked out: where each of the
program's static blocks is and its size, and the blocks then live. -/
structure Places where
  statics : Array (Nat × Nat) := #[]
  blocks : Std.HashMap Nat Nat := {}

/-- The static block an address is in, and how far into it: one it is
inside first, else one it is just past the end of (an empty text's). -/
def Places.static (P : Places) (n : Int) : Option (Nat × Nat) :=
  if n < memBase then none else
  let n := n.toNat
  let within := P.statics.toList.zipIdx.find? fun ((at_, size), _) => at_ ≤ n && n < at_ + size
  let past := P.statics.toList.zipIdx.find? fun ((at_, size), _) => n == at_ + size
  (within <|> past).map fun ((at_, _), i) => (i, n - at_)

/-- Whether an address is in a block of memory made while the constant was
worked out, which is not there when the program runs. -/
def Places.made (P : Places) (n : Int) : Bool :=
  memBase ≤ n && P.blocks.fold (fun found at_ size => found || (at_ ≤ n.toNat && n.toNat < at_ + size)) false

/-- The memory a program starts with: where its static blocks are. -/
def Places.ofProgram (p : Program) (blocks : Std.HashMap Nat Nat) : Places :=
  let m := Memory.withStatics p.statics
  { statics := (m.statics.toList.zip p.statics).toArray.map fun (at_, bytes) => (at_, bytes.length), blocks }

/-- Core that builds a value from nothing: the steps, in order, and the
atom that is the value. `next` is the place of the next local. An address
in one of the program's static blocks (a text's bytes) is that block's,
wherever it is when the program runs. An error for what exists only while a
program runs: a callable, a reference, a resumption, a label, an address of
memory made while it was worked out. -/
partial def reify (P : Places) (v : Value) (next : Nat) : Except String (List Made × Atom × Nat) :=
  match v with
  | .int n =>
    match P.static n with
    | some (i, 0) => pure ([.static i], .var next, next + 1)
    | some (i, k) => pure ([.static i, .rhs (.prim (.int .add 0) [.var next, .int k])], .var (next + 1), next + 2)
    | none =>
      if P.made n then throw "memory made while it was worked out, which is not there when the program runs"
      else pure ([], .int n, next)
  | .data tag fields => do
    let mut steps : List Made := []
    let mut atoms : List Atom := []
    let mut at_ := next
    for f in fields do
      let (ss, a, after) ← reify P f at_
      steps := steps ++ ss
      atoms := atoms ++ [a]
      at_ := after
    pure (steps ++ [.rhs (.construct tag atoms)], .var at_, at_ + 1)
  | .clo .. | .cont _ | .label _ => throw "a callable"
  | .ref .. => throw "a reference"

/-- The body that builds the value of `steps` and `a`. -/
def literal (steps : List Made) (a : Atom) : Tm :=
  steps.foldr (fun s t => match s with
    | .rhs r => .let_ r t
    | .static i => .mem .staticAt [.int i] t) (.ret a)

/-- The types of a literal's (`literal`) locals, from the first `first`, of
the type of the value it gives: each part of a value is of the type of the
field it is in. The hints of its `let`s, in order. -/
def literalHints (C : Lower.Types) (ret : Lower.Ty) (steps : List Made) (a : Atom) (first : Nat) :
    Except String (List Lower.Hint) := do
  let mut tys : Std.HashMap Nat Lower.Ty := {}
  if let .var i := a then tys := tys.insert i ret
  -- (From the value down to its parts, each after what it is part of.)
  for (s, k) in steps.zipIdx.reverse do
    let i := first + k
    match s with
    | .rhs (.construct tag args) =>
      let some σ := tys[i]? | throw s!"local {i}: of no type"
      let some fields := Lower.ctorFieldsOf C tag σ | throw s!"local {i}: constructor {tag} not of its type"
      for (arg, τ) in args.zip fields do
        if let .var j := arg then tys := tys.insert j τ
    | .rhs (.prim _ args) =>
      -- (An address into a static block: the address's type.)
      let σ := tys.getD i (.scalar (-64))
      tys := tys.insert i σ
      for arg in args do
        if let .var j := arg then tys := tys.insert j σ
    | _ => pure ()
  steps.zipIdx.filterMapM fun (s, k) => match s with
    | .rhs _ => do
      let some σ := tys[first + k]? | throw s!"local {first + k}: of no type"
      pure (some (.ty σ))
    | .static _ => pure none

/-- How a constant is said: by its name, or as the block it is. -/
def constName : Syntax.ConstOf → String
  | .named shown => s!"the constant `{shown}`"
  | .block => "a `const { .. }` block"

/-- Run function `fn` of the program, given `()` `arity` times, for at most
`fuel` steps: the value and the memory blocks live when it ended, or what
went wrong, with what it wrote (`display`). When `baseMem` is provided, it is
reused instead of rebuilding `Memory.withStatics p.statics` on every constant. -/
def runConst (p : Program) (fn : Nat) (fuel : Nat) (display : Value → String) (arity : Nat := 0)
    (baseMem : Option Memory := none) :
    Except String (Value × Std.HashMap Nat Nat) := do
  -- (Given `()` for each place a copy at known types keeps.)
  let units := (List.range arity).map fun _ => Rhs.construct 0 []
  let main := units.foldr (fun r t => Tm.let_ r t)
    (.let_ (.closure fn []) (.call (.var arity) ((List.range arity).map Atom.var) (.ret (.var (arity + 1)))))
  let q := { p with main }
  let rec go : Nat → Config → Except String (Value × Std.HashMap Nat Nat)
    | 0, _ => throw s!"it did not finish in {fuel} steps"
    | n + 1, cfg =>
      match stepIO q cfg with
      | .next cfg' => go n cfg'
      -- (What it wrote would be written when the program is compiled, not
      -- when it runs: refused, as working a constant out performs nothing
      -- (13.1).)
      | .halt r =>
        if r.world.output.isEmpty && r.world.line.isEmpty then pure (r.value, cfg.state.store.mem.blocks)
        else
          let wrote := "; ".intercalate (r.world.output.map display)
          let shown := if wrote.isEmpty then "" else " (" ++ wrote ++ ")"
          throw s!"it writes{shown}, and a constant is worked out when the program is compiled, where nothing can be written: call what writes from a function instead"
      | .stuck =>
        let wrote := cfg.world.output.map display
        throw (if wrote.isEmpty then "it went wrong"
          else s!"it went wrong, having written: {"; ".intercalate wrote}")
  let st0 : State := match baseMem with
    | some mem => ⟨q.main, [], [], { conts := [], labels := 0, cells := #[], mem }⟩
    | none => init q
  go fuel ⟨st0, { input := [], output := [], names := q.names }⟩

/-- The characters of a text, the prelude's `StrChar`s ending in `StrEnd`. -/
partial def textOf (names : Array String) : Value → Option (List Nat)
  -- (A line written by `host_line`.)
  | .data tag fields@(_ :: _) =>
    if tag == textLineTag then fields.mapM (fun | .int c => some c.toNat | _ => none)
    else match fields with
      | [.int c, rest] => if (names[tag]?.getD "").endsWith Syntax.textCharName then (textOf names rest).map (c.toNat :: ·) else none
      | _ => none
  | .data tag [] => if (names[tag]?.getD "").endsWith Syntax.textEndName then some [] else none
  | _ => none

/-- A value as what a constant wrote is said: a text as its characters. -/
partial def shown (names : Array String) (v : Value) : String :=
  match textOf names v with
  | some codes => String.ofList (codes.map Char.ofNat)
  | none => match v with
  | .int n => toString n
  | .data tag fields =>
    if fixedBase ≤ tag then
      let codes := fields.filterMap fun | .int n => some n | _ => none
      if codes.length == fields.length then String.ofList (codes.map fun n => Char.ofNat n.toNat)
      else s!"[{", ".intercalate (fields.map (shown names))}]"
    else
      let name := names[tag]?.getD s!"#{tag}"
      if fields.isEmpty then name else s!"{name}({", ".intercalate (fields.map (shown names))})"
  | _ => "<value>"

/-- Each constant's function (`Elab.Output.consts`) worked out in `p`, in
order of their numbers, with what it gives in its place, as `put` writes the
body for it at its arity: the program then. One given a place a copy at
known types keeps takes only `_` or a name there (given `()`). -/
def workOut (p : Program) (consts : Std.HashMap Nat (Syntax.ConstOf × Bool)) (display : Value → String)
    (put : Nat → Nat → List Made → Atom → Except String (List Clause)) (fuel : Nat := 1000000) :
    Except String Program := do
  if consts.isEmpty then return p
  let baseMem := Memory.withStatics p.statics
  let baseStatics := (baseMem.statics.toList.zip p.statics).toArray.map fun (at_, bytes) => (at_, bytes.length)
  let mut fns := p.fns
  for (i, (const, copy)) in consts.toList.mergeSort (fun a b => a.1 ≤ b.1) do
    let name := constName const
    let some f := fns[i]? | continue
    let arity := (f.clauses.head?.map (·.pats.length)).getD 0
    let plain := f.clauses.all fun c => c.pats.all fun
      | .wild | .bind => true
      | _ => false
    unless arity == 0 || (copy && plain) do continue
    let q := { p with fns }
    let (v, blocks) ← match runConst q i fuel display arity (some baseMem) with
      | .ok r => pure r
      | .error e => throw s!"{name} could not be worked out at compile time: {e}"
    let (steps, a, _) ← match reify { statics := baseStatics, blocks } v arity with
      | .ok r => pure r
      | .error what => throw s!"{name} gives a value that holds {what}, which is there only while a program runs: it cannot be worked out at compile time"
    fns := fns.set! i { clauses := ← put i arity steps a }
  pure { p with fns }

/-- The program, not lowered, with each constant worked out: what a program
that is not checked runs, whose whole numbers are `i64`s. -/
def evaluate (p : Program) (consts : Std.HashMap Nat (Syntax.ConstOf × Bool)) (display : Value → String) :
    Except String Program :=
  workOut p consts display fun _ arity steps a =>
    pure [{ pats := (List.range arity).map fun _ => .wild, body := literal steps a }]

/-- The program lowered by its types (`Lower.lowered`) with each constant
worked out, its value's body lowered at the constant's signature with the
types of its parts from the value's. A constant with no signature is used
nowhere, and not worked out. -/
def evaluateLowered (C : Lower.Types) (p : Program) (consts : Std.HashMap Nat (Syntax.ConstOf × Bool))
    (display : Value → String) : Except String Program := do
  let C := C.withIndex
  let consts := consts.filter fun i _ => !(C.sigsOf i).isEmpty
  if consts.isEmpty then return p
  let p ← workOut p consts display fun i arity steps a => do
    let [e] := C.sigsOf i | throw s!"function {i}, a constant, has more than one signature; this is a compiler defect"
    let hints ← (literalHints C e.sig.ret steps a arity).mapError fun why =>
      s!"function {i}, a constant: its value's types are not found ({why}); this is a compiler defect"
    let clause : Clause := { pats := (List.range arity).map fun _ => .wild, body := literal steps a }
    ((Lower.lowerClauses C { e with hints := [hints] } [clause]).run' {}).run' {}
  -- (The boxes its values' layouts name, each once.)
  let mut boxes := p.boxes
  for (i, _) in consts.toList do
    let some f := p.fns[i]? | continue
    for (k, l) in ← (Lower.clauseBoxes f.clauses).run' {} do
      unless boxes.any (·.1 == k) do boxes := boxes.push (k, l)
  pure { p with boxes }

end Glorious.Comptime
