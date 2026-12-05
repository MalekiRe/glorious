module

public import Glorious.Core.Ast
public import Glorious.Core.Blocks
public import Glorious.Bytecode.Encode
public import Glorious.Syntax.Ast

/-!
# Native code from lowered Core

A program lowered by its types (`Lower.lowered`), as a module of LLVM IR,
which clang compiles and links with the runtime (`vm/src/rt3.rs`). This is
the ABI of `docs/abi-3.md`: every value laid out by its type, with no runtime
object unless its type says so.

- A local is a slot in the function's frame, of its layout's size and
  alignment (an `alloca`; LLVM keeps what it can in registers). A whole
  number is read from its slot as an `i64`, or an `i128` where its layout
  holds more than an `i64` does, and written back in its own width.
- A function takes its captures' address, then its arguments: a whole
  number as itself, a reference as its address, an address and a whole
  number (a slice) as the two, anything else as the
  address of the caller's slot, which the callee copies. What it may assume
  of a reference's address is said on it (`FnLays.attrs`: `noalias`,
  `noalias readonly`). It gives a whole number or an address as itself, an
  aggregate into a slot of the caller's (`sret`).
- A callable is two words: its code, and the address of its captures, laid
  out as a tuple of them in a block of its own (none where it captures
  nothing). A value of a type that holds itself is the address of its block.
- What the machine cannot go on from (overflow, a division by zero, no
  clause that matches) calls `glo3_wrong`, which says the program went wrong.

What is not built yet is said, and the program is not built: memory cells,
borrows, memory operations, labels, cleanups and handlers.
-/

@[expose] public section

namespace Glorious.Native

open Core

/-- A machine and system a program is built for (`glorious native
--target`): its name (Rust's target triple, which the runtime is built
for), what LLVM is told of it, and its system (`linux`, `macos` or
`windows`). -/
structure Target where
  triple : String
  llvmTriple : String
  dataLayout : String
  os : String

/-- The targets native code is built for. (The data layouts are clang's for
each triple; macOS's versions the oldest Rust's runtime runs on.) -/
def targets : Array Target := #[
  { triple := "x86_64-unknown-linux-gnu", llvmTriple := "x86_64-unknown-linux-gnu", os := "linux",
    dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128" },
  { triple := "aarch64-unknown-linux-gnu", llvmTriple := "aarch64-unknown-linux-gnu", os := "linux",
    dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32" },
  { triple := "x86_64-apple-darwin", llvmTriple := "x86_64-apple-macosx10.12.0", os := "macos",
    dataLayout := "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128" },
  { triple := "aarch64-apple-darwin", llvmTriple := "arm64-apple-macosx11.0.0", os := "macos",
    dataLayout := "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32" },
  { triple := "x86_64-pc-windows-msvc", llvmTriple := "x86_64-pc-windows-msvc", os := "windows",
    dataLayout := "e-m:w-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128" }]

def Target.find? (triple : String) : Option Target := targets.find? (·.triple == triple)

/-- The function being written, and what the module needs besides. -/
structure St where
  lines : Array String := #[]
  fresh : Nat := 0
  /-- Where an activation that unwinds goes: the function's `%unwind`, or,
  in a function written in place of its call, what that call does. -/
  unwindTo : String := "unwind"
  /-- The function being written, where it has no captures: its code, and
  its parameters' slots and layouts (`tm`'s `selfCall`). -/
  self : Option (String × Array String × Array Laid × Array String × List (Nat × Laid)) := none
  /-- Whether a last call of the function being written went back to its
  start (`selfCall`): it is a loop. -/
  looped : Bool := false
  /-- Whether the function being written gives its value through a
  destination (`%dps.dst`, at first `%dps.root`): a call of itself whose
  value is a field of a box built right after, that box what it gives
  (`consCall`), was written as the box built first, its field the
  destination from then on, and a jump back to its start. Each way it gives
  a value writes it there and gives the root (`destRets`). -/
  dps : Bool := false
  /-- Whether no call of itself is written so (`dps`): it has a call in its
  last place, which writing its value after would make not one. -/
  noDps : Bool := false
  /-- The handlers whose thunk is being written in this function, the
  innermost first: for each operation, the label of its arm and the slot of
  its arguments (each field's place and layout); and of one run in place
  (`handled`), the slot of its record, which a jump past it uninstalls, its
  captures, and the arm run in place of each operation it serves. An
  operation raised in their thunk goes straight there, and one performed
  there to the arm. `none` is a scope an operation may not leave so (a
  guard, whose cleanup unwinding runs). -/
  statics : List (Option (List (Nat × String × String × List (Nat × Laid)) × Option (String × String × List (Nat × Nat)))) := []
  /-- The function being written, and those written in place in it, the
  innermost first: none is written in place in itself. -/
  inlining : List Nat := []
  /-- How many of those were written in place for being small, not for
  being written here only (`smallFn`): what is in place in them is
  written wherever they are. -/
  shared : Nat := 0
  /-- Each layout written out (`Bytecode.Encode.lay`) for the runtime, which
  reads a value by it: the bytes of each, by its number. -/
  descs : Array (List Nat) := #[]
  /-- Slots the function's entry makes besides its locals' (captures of
  closures that do not outlive the frame). -/
  entry : Array String := #[]
  /-- The captures' blocks in slots of the function being written (closures
  that do not outlive their frame): nothing to free where one is given up. -/
  stackEnvs : Std.HashSet String := {}
  /-- Definitions the module needs besides its functions (labels' functions,
  tables of operations). -/
  extra : Array String := #[]
  /-- The C functions the program calls, declared. -/
  cdecls : Array String := #[]
  /-- Copies of functions written for where some of their parameters and
  captures are closures of known code (`Frame.keyOf`): each's function and,
  by local, the code known there (each one of these too); and how deep that
  goes. A copy calls the code it knows directly, which LLVM can then write
  in place. -/
  keys : Array (Nat × List (Nat × Nat)) := #[]
  keyIx : Std.HashMap (Nat × List (Nat × Nat)) Nat := {}
  keyDepth : Array Nat := #[]
  /-- The debugger's metadata (`glorious native -g`, `Debug`), by number:
  each node written, and the plain ones by what they say, written once. -/
  mds : Array String := #[]
  metaIx : Std.HashMap String Nat := {}
  /-- The location each instruction written is said to be at (`!dbg`), ""
  where none is: no instruction of a function without debug information
  has one, so that without `-g` nothing is written of it. -/
  loc : String := ""
  /-- The scope locations are in (a subprogram or a lexical block), and
  where what is written is written in place of a call (`, inlinedAt: !N`,
  or ""). -/
  scope : Nat := 0
  inlinedAt : String := ""
  /-- The names declared in the scope, innermost first: a name declared
  again opens a scope of its own, so that the debugger shows the later. -/
  declared : List String := []
  /-- The file of the scope, and the top-level function its code is of
  (`Core.Spots.owner`). -/
  dfile : Nat := 0
  owner : String := ""
  /-- The file of each function's source, by its path, and of each box its
  pointer's type (recursive types, `Debug.ty`); of each function written
  in place with a scope of its own, its subprogram. -/
  files : Std.HashMap String Nat := {}
  boxTypes : Std.HashMap String Nat := {}
  /-- Each layout's type, once made (`Debug.ty`). -/
  tys : Std.HashMap Lay Nat := {}
  inlinedSubs : Std.HashMap Nat (Nat × Nat) := {}
  /-- The compile unit, once made. -/
  cu : Nat := 0
  /-- Of the function being written (`function`; none aside, `reusing`):
  the slots that hold a block a clause took apart (`freeTaken`), with its
  size and alignment and how many constructions were written to take it
  (`build`). What is left in them is freed as the activation ends or goes
  back to its start (`freeReused`). -/
  reuse : Array (Nat × Nat × String × Nat) := #[]
  reusing : Bool := false
  /-- The places in `reuse` of the slots of clauses written before the one
  being written, not on its way: no construction here takes them. -/
  reuseGone : Std.HashSet Nat := {}

abbrev E := StateT St (Except String)

def emit (s : String) : E Unit := modify fun st =>
  { st with lines := st.lines.push (if st.loc.isEmpty then s!"  {s}" else s!"  {s}, !dbg {st.loc}") }

def label (l : String) : E Unit := modify fun st => { st with lines := st.lines.push s!"{l}:" }

def fresh (pre : String := "t") : E String :=
  modifyGet fun st => (s!"%{pre}{st.fresh}", { st with fresh := st.fresh + 1 })

def freshLabel (pre : String) : E String :=
  modifyGet fun st => (s!"{pre}{st.fresh}", { st with fresh := st.fresh + 1 })

def unsupported {α : Type} (what : String) : E α := throw s!"not built natively yet: {what}"

/-! ## Layouts as LLVM sees them -/

/-- Whether a whole number of this layout is held as an `i128` (more than
an `i64` holds), not an `i64`. -/
def wide : Lay → Bool
  | .int n s => 8 < n || (n == 8 && !s)
  | _ => false

def valTy (l : Lay) : String := if wide l then "i128" else "i64"

/-- Whether a field of this layout is an address: a reference, or a raw
pointer (`*mut T`, whose one field is its address). -/
def isAddr : Lay → Bool
  | .addr | .pointer => true
  | .fields _ [(0, .pointer)] => true
  | _ => false

/-- An address and a whole number by value (`scalarTy`). -/
def pairTy : String := "{ptr, i64}"

/-- What a value of the layout is passed and given as: a whole number, an
address, or (none) the address of a slot it is in. -/
def scalarTy : Lay → Option String
  | .int n _ => some s!"i{8 * n}"
  | .addr | .pointer | .boxed _ | .held => some "ptr"
  -- (A callable's two words, its code and its captures, by value: what
  -- calls it can then be seen through.)
  | .callable => some "{ptr, ptr}"
  -- (An address and a whole number, a slice `&[T]` as Rust's: by value,
  -- each word an argument of its own, `paramDecl`, so that what is
  -- assumed of the address can be said of it.)
  | .fields _ [(0, a), (8, .int 8 _)] => if isAddr a then some pairTy else none
  | _ => none

/-- The alignment a scalar of LLVM type `ty` has where the program keeps
one (a slot, a field, an element): its size, as the layouts say
(`Lower.Layout`); a callable's two words, a word's. -/
def alignOf (ty : String) : Nat :=
  match ty with
  | "i1" | "i8" => 1
  | "i16" => 2
  | "i32" => 4
  | "i128" => 16
  | _ => 8

def isNothing (l : Laid) : Bool := match l.lay with | .nothing => true | _ => false

/-- What a function gives, as LLVM's return type: its value where that is a
whole number or an address (an aggregate goes into a slot it is given),
with whether it is unwinding (`docs/abi-3.md` §4: a label applied, an
operation raised) first: `{i1, T}`, or `i1` alone. Whether it is unwinding
is then in the same register whatever the function gives, and the slot an
aggregate is given into is the last argument: so a label's function, which
gives nothing but unwinding, can stand for any callable. -/
def retTy (l : Laid) : String :=
  match scalarTy l.lay with
  | some t => s!"\{i1, {t}}"
  | none => "i1"

def sret (l : Laid) : Bool := (scalarTy l.lay).isNone && !isNothing l && l.size > 0

/-- The type of each argument after the captures' address. -/
def argTy (l : Laid) : String := (scalarTy l.lay).getD "ptr"

/-- A parameter `name` of layout `l` as a definition declares it, with the
attributes `attr` (`FnLays.attrs`; none where ""): an address and a whole
number (`pairTy`) as two, `name.0` and `name.1`, the address's attributes
on the first, which `joinParam` makes `name` again. -/
def paramDecl (l : Laid) (name : String) (attr : String := "") : String :=
  let a := if attr.isEmpty then "" else s!" {attr}"
  if scalarTy l.lay == some pairTy then s!"ptr{a} {name}.0, i64 {name}.1" else s!"{argTy l}{a} {name}"

/-- At a definition's entry: parameter `name` as the rest of it reads it,
from what `paramDecl` declared. -/
def joinParam (l : Laid) (name : String) : E Unit := do
  if scalarTy l.lay == some pairTy then
    emit s!"{name}.h = insertvalue {pairTy} poison, ptr {name}.0, 0"
    emit s!"{name} = insertvalue {pairTy} {name}.h, i64 {name}.1, 1"

/-- An argument (`ty v`) of a parameter of layout `l` as a call passes it:
an address and a whole number as two (`paramDecl`). -/
def spreadArg (l : Laid) (a : String) : E String := do
  unless scalarTy l.lay == some pairTy do return a
  let pre := pairTy ++ " "
  unless a.startsWith pre do throw s!"an address and a whole number passed as `{a}`"
  let v := String.ofList (a.toList.drop pre.length)
  let x ← fresh
  emit s!"{x} = extractvalue {pairTy} {v}, 0"
  let y ← fresh
  emit s!"{y} = extractvalue {pairTy} {v}, 1"
  pure s!"ptr {x}, i64 {y}"

/-- The layout's description for the runtime: its bytes as a global. -/
def descOf (bx : String → Nat) (l : Lay) : E String := do
  let bytes := Bytecode.Encode.lay bx l
  let st ← get
  match st.descs.idxOf? bytes with
  | some i => pure s!"@desc{i}"
  | none =>
    set { st with descs := st.descs.push bytes }
    pure s!"@desc{st.descs.size}"

/-! ## Reading and writing slots -/

/-- The address `off` bytes into `base`. -/
def at_ (base : String) (off : Nat) : E String := do
  if off == 0 then return base
  let p ← fresh
  emit s!"{p} = getelementptr inbounds i8, ptr {base}, i64 {off}"
  pure p

/-- A whole number of layout `l` read from `p`, as `want`. -/
def loadInt (p : String) (l : Lay) (want : String) : E String := do
  if l == .pointer then
    -- (A pointer's address, as a number.)
    let q ← fresh
    emit s!"{q} = load ptr, ptr {p}, align 8"
    let raw ← fresh
    emit s!"{raw} = ptrtoint ptr {q} to i64"
    return ← conv raw 64 false want
  let .int n s := l | throw s!"a whole number read as {l.show}"
  let raw ← fresh
  emit s!"{raw} = load i{8 * n}, ptr {p}, align {n}"
  conv raw (8 * n) s want
where
  conv (v : String) (bits : Nat) (signed : Bool) (want : String) : E String := do
    let w := (want.drop 1).toNat!
    if bits == w then return v
    let r ← fresh
    if bits < w then emit s!"{r} = {if signed then "sext" else "zext"} i{bits} {v} to {want}"
    else emit s!"{r} = trunc i{bits} {v} to {want}"
    pure r

/-- A whole number `v` (held as `ty`) written to `p` in layout `l`'s width. -/
def storeInt (p : String) (l : Lay) (v ty : String) : E Unit := do
  if l == .pointer then
    -- (A number made a pointer's address.)
    let w := (ty.drop 1).toNat!
    let x ← if w == 64 then pure v else do
      let r ← fresh
      emit s!"{r} = {if w < 64 then "zext" else "trunc"} {ty} {v} to i64"
      pure r
    let q ← fresh
    emit s!"{q} = inttoptr i64 {x} to ptr"
    emit s!"store ptr {q}, ptr {p}, align 8"
    return
  let .int n _ := l | throw s!"a whole number written as {l.show}"
  let w := (ty.drop 1).toNat!
  if 8 * n == w then emit s!"store {ty} {v}, ptr {p}, align {alignOf ty}"
  else
    let r ← fresh
    if 8 * n < w then emit s!"{r} = trunc {ty} {v} to i{8 * n}"
    else emit s!"{r} = sext {ty} {v} to i{8 * n}"
    emit s!"store i{8 * n} {r}, ptr {p}, align {n}"

/-- `n` bytes copied, from and to places at a multiple of `align` (a
layout's, where the bytes are a value of it): LLVM then moves words. -/
def copyBytes (to src : String) (n : Nat) (align : Nat := 1) : E Unit := do
  if n > 0 then emit s!"call void @llvm.memcpy.p0.p0.i64(ptr align {align} {to}, ptr align {align} {src}, i64 {n}, i1 false)"

/-- What the program cannot go on from. -/
def wrong : E Unit := do
  emit "call void @glo3_wrong()"
  emit "unreachable"

/-- Go on at `ok` if `cond`, else the program went wrong. -/
def check (cond : String) : E Unit := do
  let ok ← freshLabel "ok"
  let bad ← freshLabel "bad"
  emit s!"br i1 {cond}, label %{ok}, label %{bad}"
  label bad
  wrong
  label ok

/-- The tag byte at `p` of a value of `n` constructors: the place of its
constructor among them, below `n`, as LLVM is told (`!range`), so that a
test of the last that is left is none, and a test of each is a jump table. -/
def loadTag (p : String) (n : Nat) : E String := do
  let b ← fresh
  if 0 < n && n < 256 then emit s!"{b} = load i8, ptr {p}, align 1, !range !\{i8 0, i8 {n}}"
  else emit s!"{b} = load i8, ptr {p}, align 1"
  pure b

/-! ## A function's clauses -/

/-- Where the clause being written has each local, and their layouts; the
locals bound to a known function with what it captured (for direct calls). -/
structure Frame where
  slots : Array String
  lays : Array Laid
  known : Std.HashMap Nat (Nat × String) := {}
  /-- The locals that are references to a slot that holds a closure of a
  known copy (`refBase`), which nothing writes while they are: a closure
  read through one is of that copy. -/
  refKeyOf : Std.HashMap Nat Nat := {}
  /-- Of those, the copy of the code each is known to run (`St.keys`). -/
  keyOf : Std.HashMap Nat Nat := {}
  /-- The locals that may outlive the frame (`escaping`). -/
  outlive : Std.HashSet Nat := {}
  /-- The locals that are resumptions (an arm's last parameter). -/
  resumptions : Std.HashSet Nat := {}
  /-- The locals bound to a number written in the program (a literal of a
  type, `prim(conv)` of it): what a C call's name and kinds are read from. -/
  consts : Std.HashMap Nat Int := {}
  /-- Of a function written in place of a call (`tm`'s `inlined`): where
  what it gives goes, the label after it and the slot (a scalar's; an
  aggregate's is the call's own). -/
  leave : Option (String × String) := none
  /-- Whether what is given to `leave` is what the activation gives, as it
  is: a call of the function itself there may then go back to its start. -/
  retLike : Bool := false
  /-- Where its locals are made in the source, and their names
  (`Core.Spots`): empty where the debugger is told nothing of it (`-g` not
  given, or code of the prelude's or the library's), and nothing said of
  it changes where what is written is said to be. -/
  spots : Spots := {}
  /-- The first local a binding form of the clause makes (after its
  arguments, captures and what its patterns bind). -/
  base : Nat := 0

/-- What the program's resumptive operations are: each performed, with the
layout of what it is resumed with; and each arm that serves one, with the
place of its resumption among its parameters (its last). -/
structure Effects where
  resumedAt : Std.HashMap Nat Laid := {}
  /-- How many arguments each is performed with. -/
  arity : Std.HashMap Nat Nat := {}
  resumptions : Std.HashSet (Nat × Nat) := {}

/-- A condition on what a function is given, under which what it gives back
holds one of its parameters (or captures): the callable at a place among
them gives back its own parameter (`param`), or what it holds itself
(`held`: of a callable given at that place, what its captures give back). -/
inductive Returns where
  | param (k j : Nat)
  | held (k : Nat)
  deriving BEq, Hashable, Inhabited

/-- What may outlive the call of each function, of its parameters and then
its captures (by place among them): what each may outlive it by. -/
structure Escapes where
  /-- Those that may, whatever the function is given. -/
  always : Std.HashSet (Nat × Nat) := {}
  /-- Those that may where a callable the function is given (by its place
  among the parameters and captures) lets its own parameter (the second)
  outlive its call: given to it, or to what it is given to. -/
  calls : Std.HashMap (Nat × Nat) (List (Nat × Nat)) := {}
  /-- Those it may give back, held by what it gives, whatever it is given. -/
  back : Std.HashSet (Nat × Nat) := {}
  /-- Those it may give back where a callable it is given does
  (`Returns`). -/
  backIf : Std.HashMap (Nat × Nat) (List Returns) := {}

/-- Whether a value of the layout may hold a callable's captures: a callable,
or what reaches one (an address, a box, what the machine holds). -/
partial def mayHold : Lay → Bool
  | .callable | .addr | .pointer | .boxed _ | .held => true
  | .fields _ fs => fs.any (mayHold ·.2)
  | .tagged cs => cs.any (·.2.any (mayHold ·.2))
  | .int .. | .nothing => false

/-! ## What the debugger is told (`glorious native -g`)

With `-g`, the module has debug information, as LLVM's metadata: a compile
unit; a subprogram of each function written in a file of the program's
(none of the prelude's or the library's, which the debugger steps over); on
each instruction, the line and column of the statement it is of
(`Core.Spots`); and each local the source names, a variable of its slot,
of the type its layout says (`Debug.ty`). Said to be Rust's
(`DW_LANG_Rust`), whose structs, enums and tuples are laid out as these
are, so that the debugger shows a value as Rust's. A function written in
place of a call (`tm`'s `inlineAt`) is a lexical block of the one it is
written in where it is of the same top-level function (a block, an arm of
a `match`), else a subprogram of its own written in place
(`inlinedAt`). -/

/-- What `module` is told of the program's source, for the debugger. -/
structure Debug where
  /-- The file the program is (the compile unit's). -/
  main : String
  /-- The file each top-level function (`Core.Spots.owner`) is written in;
  none: the prelude's or the library's. -/
  fileOf : String → Option String
  /-- Each function's description (`Driver.Compiled.fnNames`). -/
  fnNames : Array String := #[]
  ctorNames : Array String := #[]
  /-- Of each constructor, by its tag: its type's name and its fields'. -/
  ctorTypes : Array (String × List String) := #[]

/-- What the module's functions are: each's signature's layouts. -/
structure Prog where
  sigs : Array (Option FnLays)
  /-- How a closure of each function that says so is destroyed. -/
  drops : List (Nat × Nat) := []
  /-- What may outlive the call of each function (`escapingParams`). -/
  esc : Escapes := {}
  /-- Whether the program asks a callable's name (host operation 9): each
  function's then before its code (`namePrefix`). -/
  asksNames : Bool := false
  /-- Each function's name, as the program names it. -/
  fnName : Nat → String := fun _ => ""
  /-- The parameters, and then captures, of each function that may be
  written through, by it or what it gives them to (`writtenParams`). -/
  written : Std.HashSet (Nat × Nat) := {}
  arity : Nat → Nat := fun _ => 0
  fns : Array Fn := #[]
  /-- Those that never give back a value (`divergingFns`). -/
  cold : Std.HashSet Nat := {}
  /-- The resumptive operations, and the arms' resumptions (`effectsOf`). -/
  effects : Effects := {}
  /-- Of each arm that resumes once, last (`directArms`), the function that
  is it run in place: what it would resume with is what it gives. -/
  direct : Std.HashMap Nat Nat := {}
  /-- Of each operation that such an arm serves, the layouts that arm takes
  its arguments at: a perform of it calls the arm with them. -/
  directTakes : Std.HashMap Nat (Array Laid) := {}
  /-- The functions that perform nothing, install no handler and give up
  no callable, and call only such functions (`quietFns`): an arm of these
  run in place needs no handlers taken off while it runs. -/
  quiet : Std.HashSet Nat := {}
  /-- Of each function that may, the operations run in place
  (`directTakes`) it may perform, itself or by the closures it makes
  (`performedBy`). -/
  performs : Std.HashMap Nat (List Nat) := {}
  /-- Those named at one place only (`namedAt`): a block, an arm, written
  in place where it is called at a larger size than the rest. -/
  once : Std.HashSet Nat := {}
  /-- Those that name themselves (`selfNamed`): a loop, which written in
  place would be its first round only, the rest still called. -/
  loops : Std.HashSet Nat := {}
  /-- Those on a cycle of naming (`cyclicFns`). -/
  cyclic : Std.HashSet Nat := {}
  boxes : Array (String × Laid)
  boxIx : String → Nat
  /-- The symbol of the C-callable bridge of each `extern "C" fn` (`bridge`),
  by its function and its VM entry's (`Attr.cExport`): what `c_callback` of
  one gives natively. -/
  bridges : Std.HashMap Nat String := {}
  /-- What the debugger is told of the source (`-g`; none: nothing). -/
  debug : Option Debug := none

def Frame.lay (F : Frame) (i : Nat) : E Laid :=
  match F.lays[i]? with
  | some l => pure l
  | none => throw s!"local {i} has no layout"

def Frame.slot (F : Frame) (i : Nat) : E String :=
  match F.slots[i]? with
  | some s => pure s
  | none => throw s!"local {i} has no slot"

namespace Debug

/-- A metadata node, written once whatever asks for it again: its number. -/
def node (body : String) : E Nat := do
  let st ← get
  match st.metaIx[body]? with
  | some i => pure i
  | none =>
    set { st with mds := st.mds.push body, metaIx := st.metaIx.insert body st.mds.size }
    pure st.mds.size

/-- A metadata node of its own (`distinct`). -/
def distinct (body : String) : E Nat :=
  modifyGet fun st => (st.mds.size, { st with mds := st.mds.push s!"distinct {body}" })

/-- A string as metadata writes it. -/
def quote (s : String) : String :=
  String.join (s.toList.map fun c => if c == '"' then "\\22" else if c == '\\' then "\\5C" else c.toString)

/-- The file at `path`. -/
def file (path : String) : E Nat := do
  if let some i := (← get).files[path]? then return i
  let p : System.FilePath := path
  let i ← node s!"!DIFile(filename: \"{quote ((p.fileName).getD path)}\", directory: \"{quote ((p.parent.map (·.toString)).getD ".")}\")"
  modify fun st => { st with files := st.files.insert path i }
  pure i

/-- A name without the marks of a copy (`f⟨2,5⟩'`). -/
def bare (s : String) : String := (s.splitOn "⟨").headD s

/-- The size and alignment of a value of the layout. -/
partial def sizeAlign : Lay → Nat × Nat
  | .int n _ => (n, n)
  | .fields _ fs => ends fs 1
  | .tagged cs =>
    let (s, a) := cs.foldl (fun (s, a) (_, fs) => let (s', a') := ends fs 1; (max s s', max a a')) (1, 1)
    (alignUp s a, a)
  | .addr | .pointer | .boxed _ | .held => (8, 8)
  | .callable => (16, 8)
  | .nothing => (0, 1)
where
  ends (fs : List (Nat × Lay)) (a0 : Nat) : Nat × Nat :=
    let (e, a) := fs.foldl (fun (e, a) (off, l) => let (s, al) := sizeAlign l; (max e (off + s), max a al)) (0, a0)
    (alignUp e a, a)

/-- The name of the type of constructor `tag`. -/
def typeOf (D : Debug) (tag : Nat) : String :=
  match D.ctorTypes[tag]? with
  | some (t, _) => if t.isEmpty then (D.ctorNames[tag]?).getD s!"#{tag}" else t
  | none => (D.ctorNames[tag]?).getD s!"#{tag}"

/-- How the debugger names a type of the layout. -/
partial def name (P : Prog) (D : Debug) : Lay → String
  | .int n s => s!"{if s then "i" else "u"}{8 * n}"
  | .fields 0 fs => "(" ++ ", ".intercalate (fs.map fun (_, l) => name P D l) ++ ")"
  | .fields tag _ => typeOf D tag
  | .tagged ((tag, _) :: _) => typeOf D tag
  | .tagged [] | .nothing => "!"
  | .addr => "&u8"
  | .pointer => "*mut u8"
  | .boxed k => match ((P.boxes.find? (·.1 == k)).map (·.2.lay) : Option Lay) with
    | some (.fields tag _) | some (.tagged ((tag, _) :: _)) => s!"Box<{if tag == 0 then k else typeOf D tag}>"
    | _ => s!"Box<{k}>"
  | .callable => "fn"
  | .held => "held"

/-- A pointer, named so, to a value of type `to`. -/
def pointer (nm : String) (to : Nat) : E Nat :=
  node s!"!DIDerivedType(tag: DW_TAG_pointer_type, name: \"{quote nm}\", baseType: !{to}, size: 64, align: 64)"

def byte : E Nat := node "!DIBasicType(name: \"u8\", size: 8, encoding: DW_ATE_unsigned)"

/-- A struct of these members (each its name, type, layout and offset). -/
def struct (nm : String) (size align : Nat) (members : List (String × Nat × Lay × Nat)) : E Nat := do
  let ms ← members.mapM fun (m, t, l, off) => do
    let (s, a) := sizeAlign l
    node s!"!DIDerivedType(tag: DW_TAG_member, name: \"{quote m}\", baseType: !{t}, size: {8 * s}, align: {8 * a}, offset: {8 * off})"
  node s!"!DICompositeType(tag: DW_TAG_structure_type, name: \"{quote nm}\", size: {8 * size}, align: {8 * align}, elements: !\{{", ".intercalate (ms.map (s!"!{·}"))}})"

/-- The type of a value of the layout: a struct's fields named as written
(else `__0`, `__1`, .. as Rust's tuple structs), an enum a variant part
on its tag byte, a box a pointer to what it holds. -/
partial def ty (P : Prog) (D : Debug) (l : Lay) : E Nat := do
  if let some i := (← get).tys[l]? then return i
  let i ← match l with
    | .int n s => node s!"!DIBasicType(name: \"{name P D l}\", size: {8 * n}, encoding: {if s then "DW_ATE_signed" else "DW_ATE_unsigned"})"
    | .held => node "!DIBasicType(name: \"held\", size: 64, encoding: DW_ATE_unsigned)"
    | .addr | .pointer => pointer (name P D l) (← byte)
    | .callable =>
      let p ← pointer "*mut u8" (← byte)
      struct "fn" 16 8 [("code", p, .pointer, 0), ("env", p, .pointer, 8)]
    | .nothing | .tagged [] => struct "!" 0 1 []
    | .boxed k =>
      -- (A type that holds itself: its pointer's number first, what it
      -- points to made after, naming it.)
      if let some i := (← get).boxTypes[k]? then pure i
      else
        let i ← modifyGet fun st => (st.mds.size, { st with mds := st.mds.push "", boxTypes := st.boxTypes.insert k st.mds.size })
        let inner ← match P.boxes.find? (·.1 == k) with
          | some (_, bl) => ty P D bl.lay
          | none => byte
        modify fun st => { st with mds := st.mds.set! i s!"!DIDerivedType(tag: DW_TAG_pointer_type, name: \"{quote (name P D l)}\", baseType: !{inner}, size: 64, align: 64)" }
        pure i
    | .fields tag fs =>
      let (size, align) := sizeAlign l
      struct (name P D l) size align (← members tag fs)
    | .tagged cs =>
      let (size, align) := sizeAlign l
      let disc ← distinct s!"!DIDerivedType(tag: DW_TAG_member, baseType: !{← byte}, size: 8, align: 8, flags: DIFlagArtificial)"
      let variants ← cs.zipIdx.mapM fun ((tag, fs), k) => do
        let v ← struct ((D.ctorNames[tag]?).getD s!"#{tag}") size align (← members tag fs)
        node s!"!DIDerivedType(tag: DW_TAG_member, name: \"{quote ((D.ctorNames[tag]?).getD s!"#{tag}")}\", baseType: !{v}, size: {8 * size}, align: {8 * align}, extraData: i8 {k})"
      let part ← distinct s!"!DICompositeType(tag: DW_TAG_variant_part, size: {8 * size}, align: {8 * align}, elements: !\{{", ".intercalate (variants.map (s!"!{·}"))}}, discriminator: !{disc})"
      node s!"!DICompositeType(tag: DW_TAG_structure_type, name: \"{quote (name P D l)}\", size: {8 * size}, align: {8 * align}, elements: !\{!{part}})"
  modify fun st => { st with tys := st.tys.insert l i }
  pure i
where
  /-- A constructor's fields as members, by their names where it has them. -/
  members (tag : Nat) (fs : List (Nat × Lay)) : E (List (String × Nat × Lay × Nat)) := do
    let names := ((D.ctorTypes[tag]?).map (·.2)).getD []
    fs.zipIdx.mapM fun ((off, fl), j) => do
      let m := if names.length == fs.length && tag != 0 then names[j]! else s!"__{j}"
      pure (m, ← ty P D fl, fl, off)

/-- A location in the scope now. -/
def loc (line col : Nat) : E String := do
  let st ← get
  pure s!"!{← node s!"!DILocation(line: {line}, column: {col}, scope: !{st.scope}{st.inlinedAt})"}"

/-- What is written from here on said to be of local `n`'s statement
(where the frame says where it is). -/
def spotAt (F : Frame) (n : Nat) : E Unit := do
  if F.spots.at_.isEmpty then return
  let some (line, col) := F.spots.at_[n]? | return
  if line == 0 then return
  let l ← loc line col
  modify fun st => { st with loc := l }

/-- Local `n`, where the source names it, declared a variable of its slot
(`arg`: the function's parameter so numbered). A name declared again in the
scope opens a lexical block from here on. -/
def declare (P : Prog) (F : Frame) (n : Nat) (arg : Option Nat := none) : E Unit := do
  if F.spots.at_.isEmpty then return
  let some D := P.debug | return
  for (i, nm, cell) in F.spots.names do
    unless i == n do continue
    let l ← F.lay n
    if l.size == 0 then continue
    let slot ← F.slot n
    let target := (F.spots.targets.find? (·.1 == n)).map (·.2)
    let (t, expr) ← match cell, l.lay, target with
      | true, _, some tl => pure (← ty P D tl.lay, "!DIExpression(DW_OP_deref)")
      | false, .addr, some tl => pure (← pointer s!"&{name P D tl.lay}" (← ty P D tl.lay), "!DIExpression()")
      | _, _, _ => pure (← ty P D l.lay, "!DIExpression()")
    let (line, col) := (F.spots.at_[n]?).getD (0, 0)
    if (← get).declared.contains nm then
      let st ← get
      let blk ← distinct s!"!DILexicalBlock(scope: !{st.scope}, file: !{st.dfile}, line: {line}, column: {col})"
      modify fun st => { st with scope := blk, declared := [] }
    modify fun st => { st with declared := nm :: st.declared }
    let st ← get
    let argNo := match arg with
      | some k => s!", arg: {k}"
      | none => ""
    let var ← node s!"!DILocalVariable(name: \"{quote nm}\"{argNo}, scope: !{st.scope}, file: !{st.dfile}, line: {line}, type: !{t})"
    let at_ ← loc line col
    modify fun st => { st with lines := st.lines.push s!"  call void @llvm.dbg.declare(metadata ptr {slot}, metadata !{var}, metadata {expr}), !dbg {at_}" }

/-- How the debugger names function `fi`, of the top-level function `owner`:
its own name, or a callable's after the one it is written in. -/
def fnName (P : Prog) (D : Debug) (fi : Nat) (owner : String) : String :=
  let own := P.fnName fi
  if !own.isEmpty then bare own
  else
    let d := (D.fnNames[fi]?).getD ""
    if d.startsWith "`" then bare (d.replace "`" "")
    else if d.startsWith "a callable" || d.isEmpty then s!"{bare owner}::\{closure}"
    else s!"{bare owner}::\{{(((d.splitOn " in `").headD d).replace "`" "").replace "%moved:" ""}}"

/-- A subprogram of function `fi` (`G`), where it is written in a file of
the program's: it, and its file. -/
def subprogram (P : Prog) (fi : Nat) (G : Fn) : E (Option (Nat × Nat)) := do
  let some D := P.debug | return none
  let some c := G.clauses.head? | return none
  let some path := D.fileOf c.spots.owner | return none
  let f ← file path
  let line := (G.clauses.findSome? fun c => (c.spots.at_.find? (·.1 != 0)).map (·.1)).getD 0
  let ty ← node "!DISubroutineType(types: !{null})"
  let sp ← distinct s!"!DISubprogram(name: \"{quote (fnName P D fi c.spots.owner)}\", scope: !{f}, file: !{f}, line: {line}, type: !{ty}, scopeLine: {line}, spFlags: DISPFlagLocalToUnit | DISPFlagDefinition, unit: !{(← get).cu})"
  pure (some (sp, f))

/-- Of a clause written in a scope of function `fi`'s: its spots where the
debugger is told of it (they are its locals', one more than they). -/
def spotsOf (P : Prog) (c : Clause) : Spots :=
  if P.debug.isNone || c.spots.at_.size != c.lays.size + 1 then {} else c.spots

end Debug

/-- A function's name, before its code (LLVM's prefix data): its characters,
then how many, so that `glo3_fn_name_at` finds them back from the code
alone, and nothing names the function to keep it. -/
def namePrefix (n : String) : String :=
  let cs := n.toList.map (·.toNat)
  let arr := if cs.isEmpty then s!"[0 x i32] zeroinitializer"
    else s!"[{cs.length} x i32] [{", ".intercalate (cs.map (s!"i32 {·}"))}]"
  s!" prefix <\{ [{cs.length} x i32], i64 }> <\{ {arr}, i64 {cs.length} }>"

/-- Of a copy's place in what a copy knows: a reference to a slot that
holds a closure of the copy `k - refBase` (`Frame.refKeyOf`), not a
closure of copy `k`. -/
def refBase : Nat := 1000000000

/-- Of a copy's place in what a copy knows: the operation `j - handlerBase`
served, where the copy is entered, by the innermost handler run in place
on the stack, whose arm for it is the function `k` (`handled`): the copy
looks, and where it is so (`function`), its performs of it call the arm. -/
def handlerBase : Nat := 2 * refBase

/-- The copy of `fn` for code known at some of its locals, numbered:
`fn` itself where none is, or where they nest too deep to be worth it. -/
def internKey (fn : Nat) (spec : List (Nat × Nat)) : E Nat := do
  let spec := (spec.toArray.qsort (fun a b => a.1 < b.1)).toList
  let st ← get
  let depth : Nat := spec.foldl (fun d (j, k) => if j ≥ handlerBase then d else max d ((st.keyDepth[k % refBase]?).getD 0 + 1)) 0
  let spec := if depth > 3 then [] else spec
  if let some k := st.keyIx[(fn, spec)]? then return k
  let k := st.keys.size
  modify fun st => { st with keys := st.keys.push (fn, spec), keyIx := st.keyIx.insert (fn, spec) k,
                             keyDepth := st.keyDepth.push (if spec.isEmpty then 0 else depth) }
  pure k

/-- The code of a copy (`St.keys`). -/
def keyName (k : Nat) : E String := do
  match (← get).keys[k]? with
  | some (fn, []) => pure s!"@f{fn}"
  | some _ => pure s!"@c{k}"
  | none => throw s!"no copy {k}"

/-- The copies known of the operands, by the place each is at among the
locals of the callee (from `base` on). -/
def knownSpec (F : Frame) (base : Nat) (as : List Atom) : List (Nat × Nat) :=
  as.zipIdx.filterMap fun (a, i) => match a with
    | .var v => match F.keyOf[v]? with
      | some k => some (base + i, k)
      | none => (F.refKeyOf[v]?).map fun k => (base + i, refBase + k)
    | .int _ => none

/-- An operand as a whole number, held as `want`. -/
def intAtom (F : Frame) (a : Atom) (want : String) : E String := do
  match a with
  | .int n => pure s!"{n}"
  | .var i => loadInt (← F.slot i) (← F.lay i).lay want

/-- The address of what a box at `p` holds. -/
def unbox (p : String) : E String := do
  let q ← fresh
  emit s!"{q} = load ptr, ptr {p}, align 8"
  pure q

def boxLaid (P : Prog) (k : String) : E Laid :=
  match P.boxes.find? (·.1 == k) with
  | some (_, l) => pure l
  | none => throw s!"no box {k}"

/-- Of what a box holds (laid out as `l`), the place among its constructors
of the one a box holds as a null pointer, with no block made for it: the
first without fields, of several (as Rust's niche puts `None` of an
`Option<Box<T>>`; `glo3`'s `value_at` reads it back so). -/
def nullCtor : Lay → Option Nat
  | .tagged cs => if cs.length < 2 then none else cs.findIdx? (·.2.isEmpty)
  | _ => none

/-- The tag byte of what box pointer `q` holds, of constructors `cs` the
`z`th of which it holds as null (`nullCtor`): of two, the other where it is
not null, without reading the block. -/
def boxTag (q : String) (cs : List (Nat × List (Nat × Lay))) (z : Nat) : E String := do
  let c ← fresh
  emit s!"{c} = icmp eq ptr {q}, null"
  let b ← fresh
  if cs.length == 2 then
    emit s!"{b} = select i1 {c}, i8 {z}, i8 {1 - z}"
    return b
  let nul ← freshLabel "null"
  let blk ← freshLabel "block"
  let join ← freshLabel "tagged"
  emit s!"br i1 {c}, label %{nul}, label %{blk}"
  label blk
  let b0 ← loadTag q cs.length
  emit s!"br label %{join}"
  label nul
  emit s!"br label %{join}"
  label join
  emit s!"{b} = phi i8 [{z}, %{nul}], [{b0}, %{blk}]"
  pure b

/-- A step to a field: of the constructor the value was tested to be built
by, where that is known, and the field's number. -/
abbrev Step := Option Nat × Nat

def steps (path : List Nat) : List Step := path.map (none, ·)

/-- The layout the steps lead to from one of `l`, where some value of it has
the fields (in a value of several constructors, by any of those that have
each field, which have to lead to the same). -/
partial def stepsLay (P : Prog) (l : Lay) : List Step → Option Lay
  | [] => some l
  | (built, i) :: rest =>
    match l with
    | .boxed k => (P.boxes.find? (·.1 == k)).bind fun (_, bl) => stepsLay P bl.lay ((built, i) :: rest)
    | .fields _ fs => (fs[i]?).bind fun (_, fl) => stepsLay P fl rest
    | .tagged cs =>
      match built with
      | some tag => ((cs.lookup tag).bind (·[i]?)).bind fun (_, fl) => stepsLay P fl rest
      | none =>
        match (cs.filterMap fun (_, fs) => (fs[i]?).bind fun (_, fl) => stepsLay P fl rest).eraseDups with
        | [one] => some one
        | _ => none
    | _ => none

/-- The address and layout of the field `path` leads to in what is at `p`
laid out as `l` (through boxes; in a value of several constructors, the
field of the one the step says, or that its tag says). -/
partial def follow (P : Prog) (p : String) (l : Lay) : List Step → E (String × Lay)
  | [] => pure (p, l)
  | (built, i) :: rest => do
    match l with
    | .boxed k => follow P (← unbox p) (← boxLaid P k).lay ((built, i) :: rest)
    | .fields _ fs =>
      let some (off, fl) := fs[i]? | throw s!"no field {i} in {l.show}"
      follow P (← at_ p off) fl rest
    | .tagged cs =>
      match built with
      | some tag =>
        let some (off, fl) := (cs.lookup tag).bind (·[i]?) | throw s!"no field {i} of {tag} in {l.show}"
        follow P (← at_ p off) fl rest
      | none =>
        -- (The offset of field `i` in each constructor that has one, chosen
        -- by the tag; their fields have to be laid out alike.)
        let has := cs.filterMap fun (_, fs) => fs[i]?
        match has with
        | [] => throw s!"no field {i} in {l.show}"
        | (off, fl) :: others =>
          unless others.all (·.2 == fl) do
            -- (Fields laid out otherwise: the rest followed in each
            -- constructor's, where it leads somewhere, to where they all
            -- lead; by its tag, the address kept in a slot; in another
            -- constructor, wrong.)
            let some final := stepsLay P l ((none, i) :: rest)
              | unsupported s!"a field of one of several constructors not tested ({l.show})"
            let at_slot ← fresh "field"
            modify fun st => { st with entry := st.entry.push s!"  {at_slot} = alloca [8 x i8], align 8" }
            let tag ← loadTag p cs.length
            let done ← freshLabel "reached"
            let none_ ← freshLabel "notthere"
            let mut arms : List (Nat × Nat × Lay × String) := []
            for ((_, fs), k) in cs.zipIdx do
              if let some (o, cfl) := fs[i]? then
                if stepsLay P cfl rest == some final then
                  arms := arms ++ [(k, o, cfl, ← freshLabel "ctor")]
            emit s!"switch i8 {tag}, label %{none_} [{" ".intercalate (arms.map fun (k, _, _, lbl) => s!"i8 {k}, label %{lbl}")}]"
            label none_
            wrong
            for (_, o, cfl, lbl) in arms do
              label lbl
              let (q, _) ← follow P (← at_ p o) cfl rest
              emit s!"store ptr {q}, ptr {at_slot}, align 8"
              emit s!"br label %{done}"
            label done
            let q ← fresh
            emit s!"{q} = load ptr, ptr {at_slot}, align 8"
            return (q, final)
          if others.all (·.1 == off) then follow P (← at_ p off) fl rest
          else
            let tag ← loadTag p cs.length
            let mut offv := s!"{off}"
            for ((_, fs), k) in cs.zipIdx do
              if let some (o, _) := fs[i]? then
                let c ← fresh
                emit s!"{c} = icmp eq i8 {tag}, {k}"
                let s ← fresh
                emit s!"{s} = select i1 {c}, i64 {o}, i64 {offv}"
                offv := s
            let q ← fresh
            emit s!"{q} = getelementptr inbounds i8, ptr {p}, i64 {offv}"
            follow P q fl rest
    | _ => throw s!"a field of what is not data ({l.show})"

/-- Local `i` written at `p` as layout `dl`: its bytes, or where both are
whole numbers of other widths, its value in `dl`'s. -/
def moveInto (F : Frame) (p : String) (dl : Lay) (i : Nat) : E Unit := do
  let sl ← F.lay i
  match sl.lay, dl with
  | .int n _, .int m _ =>
    if n == m then copyBytes p (← F.slot i) n
    else storeInt p dl (← loadInt (← F.slot i) sl.lay "i128") "i128"
  | _, _ => copyBytes p (← F.slot i) sl.size sl.align

/-- Write an operand of layout `l` (an int literal, or a local whose slot is
copied) at `p`. -/
def put (F : Frame) (p : String) (l : Laid) (a : Atom) : E Unit := do
  match a with
  | .int n =>
    match l.lay with
    | .int _ _ => storeInt p l.lay s!"{n}" (valTy l.lay)
    | .addr | .pointer | .boxed _ | .held => emit s!"store ptr inttoptr (i64 {n} to ptr), ptr {p}, align 8"
    | _ => throw s!"the number {n} written as {l.lay.show}"
  | .var i => moveInto F p l.lay i

/-- An operand written at `p` as a field of layout `fl`. -/
def putField (F : Frame) (p : String) (fl : Lay) (a : Atom) : E Unit := do
  match a with
  | .int n =>
    match fl with
    | .int _ _ => storeInt p fl s!"{n}" (valTy fl)
    | _ => emit s!"store ptr inttoptr (i64 {n} to ptr), ptr {p}, align 8"
  | .var i => moveInto F p fl i

/-- A value built by constructor `tag` of `args`, written at `p` laid out as
`l` (into a new block, where `l` is a box: one of the same size a clause
took apart, where one is left, `St.reuse`). -/
partial def build (P : Prog) (F : Frame) (p : String) (l : Lay) (tag : Nat) (args : List Atom) : E Unit := do
  match l with
  | .boxed k =>
    let inner ← boxLaid P k
    -- (The constructor a box holds as null: no block.)
    if let (.tagged cs, some z) := (inner.lay, nullCtor inner.lay) then
      if (cs[z]?).any (·.1 == tag) then
        emit s!"store ptr null, ptr {p}, align 8"
        return
    let size := max inner.size 1
    let st ← get
    -- (Of the blocks taken apart on the way here (not in a clause before,
    -- `St.reuseGone`), the one fewest constructions took, the innermost of
    -- those.)
    let mine := st.reuse.zipIdx.filter fun ((s, a, _, _), i) => s == size && a == inner.align && !st.reuseGone.contains i
    let b ← match mine.foldl (fun best c => match best with
        | some b => if c.1.2.2.2 <= b.1.2.2.2 then some c else some b
        | none => some c) none with
      | some ((s, a, slot, uses), i) =>
        set { st with reuse := st.reuse.set! i (s, a, slot, uses + 1) }
        -- (The block, where it is still there on this way; else a new one.)
        let b0 ← fresh
        emit s!"{b0} = load ptr, ptr {slot}, align 8"
        let some_ ← fresh
        emit s!"{some_} = icmp ne ptr {b0}, null"
        let take ← freshLabel "reuse"
        let new ← freshLabel "new"
        let join ← freshLabel "block"
        emit s!"br i1 {some_}, label %{take}, label %{new}"
        label take
        emit s!"store ptr null, ptr {slot}, align 8"
        emit s!"br label %{join}"
        label new
        let b1 ← fresh
        emit s!"{b1} = call ptr @glo3_alloc(i64 {size}, i64 {inner.align})"
        emit s!"br label %{join}"
        label join
        let b ← fresh
        emit s!"{b} = phi ptr [{b0}, %{take}], [{b1}, %{new}]"
        pure b
      | none =>
        let b ← fresh
        emit s!"{b} = call ptr @glo3_alloc(i64 {size}, i64 {inner.align})"
        pure b
    build P F b inner.lay tag args
    emit s!"store ptr {b}, ptr {p}, align 8"
  | .fields _ fs =>
    for ((off, fl), a) in fs.zip args do
      putField F (← at_ p off) fl a
  | .tagged cs =>
    let some k := (cs.map (·.1)).idxOf? tag | throw s!"constructor {tag} is not one of {l.show}"
    emit s!"store i8 {k}, ptr {p}, align 1"
    let some (_, fs) := cs[k]? | throw "no constructor"
    for ((off, fl), a) in fs.zip args do
      putField F (← at_ p off) fl a
  | .nothing => pure ()
  | _ => throw s!"a constructor's value laid out as {l.show} (constructor {tag}, {args.length} fields, in {(← get).inlining})"

/-! ## Primitives -/

/-- `a op b` with LLVM's overflow check, as `ty`: the program goes wrong on
overflow. -/
def checkedOp (op ty a b : String) : E String := do
  let r ← fresh
  emit s!"{r} = call \{{ty}, i1} @llvm.{op}.with.overflow.{ty}({ty} {a}, {ty} {b})"
  let v ← fresh
  emit s!"{v} = extractvalue \{{ty}, i1} {r}, 0"
  let o ← fresh
  emit s!"{o} = extractvalue \{{ty}, i1} {r}, 1"
  let ok ← fresh
  emit s!"{ok} = xor i1 {o}, true"
  check ok
  pure v

def bool (c ty : String) : E String := do
  let r ← fresh
  emit s!"{r} = zext i1 {c} to {ty}"
  pure r

def toF64 (v : String) : E String := do
  let r ← fresh
  emit s!"{r} = bitcast i64 {v} to double"
  pure r

def ofF64 (v : String) : E String := do
  let r ← fresh
  emit s!"{r} = bitcast double {v} to i64"
  pure r

/-- The LLVM type of a whole number `w` bits wide (`Prim.int`'s widths). -/
def widthTy (w : Int) : String := s!"i{if w == 0 then 64 else w.natAbs}"

/-- A primitive's value, and what it is held as. -/
def prim (F : Frame) (p : Prim) (args : List Atom) : E (String × String) := do
  let two := fun (ty : String) => do
    match args with
    | [a, b] => pure (← intAtom F a ty, ← intAtom F b ty)
    | _ => throw "a primitive of two given another number"
  match p with
  | .int op w =>
    -- In the type's own width: each result one of the type.
    let ty := widthTy w
    let signed := w ≥ 0
    let (a, b) ← two ty
    let cmp := fun (pred : String) (x y : String) => do
      let c ← fresh
      emit s!"{c} = icmp {pred} {ty} {x}, {y}"
      pure c
    match op with
    | .add | .sub | .mul =>
      let name := (if signed then "s" else "u") ++ (match op with | .add => "add" | .sub => "sub" | _ => "mul")
      pure (← checkedOp name ty a b, ty)
    | .div | .rem =>
      check (← cmp "ne" b "0")
      if signed then
        -- (By -1: the negation, which does not fit for the least; what is
        -- left, nothing. LLVM's division by -1 of the least has no meaning.)
        let m1 ← cmp "eq" b "-1"
        let safe ← fresh
        emit s!"{safe} = select i1 {m1}, {ty} 1, {ty} {b}"
        let q ← fresh
        emit s!"{q} = {if op == .div then "sdiv" else "srem"} {ty} {a}, {safe}"
        if op == .div then
          -- (The negation's overflow is wrong only where it is the result.)
          let o ← fresh
          emit s!"{o} = call \{{ty}, i1} @llvm.ssub.with.overflow.{ty}({ty} 0, {ty} {a})"
          let neg ← fresh
          emit s!"{neg} = extractvalue \{{ty}, i1} {o}, 0"
          let over ← fresh
          emit s!"{over} = extractvalue \{{ty}, i1} {o}, 1"
          let bad ← fresh
          emit s!"{bad} = and i1 {m1}, {over}"
          let fine ← fresh
          emit s!"{fine} = xor i1 {bad}, true"
          check fine
          let r ← fresh
          emit s!"{r} = select i1 {m1}, {ty} {neg}, {ty} {q}"
          pure (r, ty)
        else
          let r ← fresh
          emit s!"{r} = select i1 {m1}, {ty} 0, {ty} {q}"
          pure (r, ty)
      else
        let r ← fresh
        emit s!"{r} = {if op == .div then "udiv" else "urem"} {ty} {a}, {b}"
        pure (r, ty)
    | .lt | .eq =>
      let c ← cmp (if op == .eq then "eq" else if signed then "slt" else "ult") a b
      pure (← bool c "i32", "i32")
    | .and | .or | .xor =>
      let r ← fresh
      emit s!"{r} = {match op with | .and => "and" | .or => "or" | _ => "xor"} {ty} {a}, {b}"
      pure (r, ty)
    | .shl =>
      let n := if w == 0 then 64 else w.natAbs
      check (← cmp "ult" b s!"{n}")
      let r ← fresh
      emit s!"{r} = shl {ty} {a}, {b}"
      let back ← fresh
      emit s!"{back} = {if signed then "ashr" else "lshr"} {ty} {r}, {b}"
      check (← cmp "eq" back a)
      pure (r, ty)
    | .shr =>
      let n := if w == 0 then 64 else w.natAbs
      if signed then check (← cmp "sge" b "0")
      let big ← cmp "uge" b s!"{n}"
      let s ← fresh
      emit s!"{s} = select i1 {big}, {ty} {n - 1}, {ty} {b}"
      let r0 ← fresh
      emit s!"{r0} = {if signed then "ashr" else "lshr"} {ty} {a}, {s}"
      if signed then pure (r0, ty)
      else
        let r ← fresh
        emit s!"{r} = select i1 {big}, {ty} 0, {ty} {r0}"
        pure (r, ty)
    | .wadd | .wmul =>
      let r ← fresh
      emit s!"{r} = {if op == .wadd then "add" else "mul"} {ty} {a}, {b}"
      pure (r, ty)
    | .below =>
      if signed then check (← cmp "sge" a "0")
      check (← cmp (if signed then "slt" else "ult") a b)
      pure (a, ty)
  | .conv src dst =>
    -- (Through 129 bits, which hold every value of every type: back where
    -- it came from only if it fits.)
    let [a] := args | throw "`as` of other than one"
    let x ← intAtom F a (widthTy src)
    let wide ← fresh
    emit s!"{wide} = {if src ≥ 0 then "sext" else "zext"} {widthTy src} {x} to i129"
    let t ← fresh
    emit s!"{t} = trunc i129 {wide} to {widthTy dst}"
    let back ← fresh
    emit s!"{back} = {if dst ≥ 0 then "sext" else "zext"} {widthTy dst} {t} to i129"
    let c ← fresh
    emit s!"{c} = icmp eq i129 {back}, {wide}"
    check c
    pure (t, widthTy dst)
  | .floatAs kind src dst =>
    -- (A float as LLVM's: `double` of 64 bits, `float` of 32, held as its
    -- bits. A width not said, 0, is 64.)
    let [a] := args | throw "`as` of other than one"
    let src := if src == 0 then 64 else src
    let dst := if dst == 0 then 64 else dst
    let fty := fun (w : Int) => if w == 64 then "double" else "float"
    let float := fun (w : Int) => do
      let x ← intAtom F a (widthTy w)
      let f ← fresh
      emit s!"{f} = bitcast {widthTy w} {x} to {fty w}"
      pure f
    let held := fun (w : Int) (f : String) => do
      let r ← fresh
      emit s!"{r} = bitcast {fty w} {f} to {widthTy w}"
      pure (r, widthTy w)
    match kind with
    | 0 =>
      let x ← intAtom F a (widthTy src)
      let f ← fresh
      emit s!"{f} = {if src ≥ 0 then "sitofp" else "uitofp"} {widthTy src} {x} to {fty dst}"
      held dst f
    | 1 =>
      -- (Through `double`, which holds every `float`: what is after the
      -- point dropped where it fits, else the bound beyond which it is, 0
      -- of a NaN, as Rust's `as`. The bounds are powers of two, exact.)
      let f ← float src
      let d ← if src == 64 then pure f else do
        let d ← fresh
        emit s!"{d} = fpext float {f} to double"
        pure d
      let ty := widthTy dst
      let n := if dst == 0 then 64 else dst.natAbs
      let signed := dst ≥ 0
      let pow := fun (k : Nat) (neg : Bool) => "0x" ++ String.ofList (Nat.toDigits 16 ((if neg then 2 ^ 63 else 0) + (1023 + k) * 2 ^ 52))
      let fcmp := fun (pred c : String) => do
        let r ← fresh
        emit s!"{r} = fcmp {pred} double {d}, {c}"
        pure r
      let sel := fun (c v x : String) => do
        let r ← fresh
        emit s!"{r} = select i1 {c}, {ty} {v}, {ty} {x}"
        pure r
      let t ← fresh
      emit s!"{t} = {if signed then "fptosi" else "fptoui"} double {d} to {ty}"
      let above ← fcmp "oge" (pow (if signed then n - 1 else n) false)
      let below ← if signed then fcmp "olt" (pow (n - 1) true) else fcmp "olt" "0.0"
      let r ← sel above (if signed then s!"{2 ^ (n - 1) - 1}" else "-1") t
      let r ← sel below (if signed then s!"-{2 ^ (n - 1)}" else "0") r
      let r ← sel (← fcmp "uno" d) "0" r
      pure (r, ty)
    | _ =>
      if src == dst then return (← intAtom F a (widthTy src), widthTy src)
      let f ← float src
      let g ← fresh
      emit s!"{g} = {if dst == 64 then "fpext float" else "fptrunc double"} {f} to {fty dst}"
      held dst g
  | .cast _ _ =>
    match args with
    | [a] => pure (← intAtom F a "i128", "i128")
    | _ => throw "a cast of other than one"
  | .f64Add | .f64Sub | .f64Mul | .f64Div =>
    let (a, b) ← two "i64"
    let fa ← toF64 a
    let fb ← toF64 b
    let r ← fresh
    emit s!"{r} = {match p with | .f64Add => "fadd" | .f64Sub => "fsub" | .f64Mul => "fmul" | _ => "fdiv"} double {fa}, {fb}"
    pure (← ofF64 r, "i64")
  | .f64Lt | .f64Eq =>
    let (a, b) ← two "i64"
    let fa ← toF64 a
    let fb ← toF64 b
    let c ← fresh
    emit s!"{c} = fcmp {if p == .f64Lt then "olt" else "oeq"} double {fa}, {fb}"
    pure (← bool c "i64", "i64")
  | .f64OfInt =>
    let (a, _) ← two "i128"
    let r ← fresh
    emit s!"{r} = sitofp i128 {a} to double"
    pure (← ofF64 r, "i64")
  | .f64Sqrt =>
    let (a, _) ← two "i64"
    let fa ← toF64 a
    let r ← fresh
    emit s!"{r} = call double @llvm.sqrt.f64(double {fa})"
    pure (← ofF64 r, "i64")
  | .f64Widen =>
    let (a, _) ← two "i64"
    let t ← fresh
    emit s!"{t} = trunc i64 {a} to i32"
    let f ← fresh
    emit s!"{f} = bitcast i32 {t} to float"
    let d ← fresh
    emit s!"{d} = fpext float {f} to double"
    pure (← ofF64 d, "i64")
  | .f64Narrow =>
    let (a, _) ← two "i64"
    let fa ← toF64 a
    let f ← fresh
    emit s!"{f} = fptrunc double {fa} to float"
    let i ← fresh
    emit s!"{i} = bitcast float {f} to i32"
    let r ← fresh
    emit s!"{r} = zext i32 {i} to i64"
    pure (r, "i64")
  | .f64ToInt | .f64OfDecimal | .f64Digits | .f64Exp10 | .f64Round =>
    -- (What the runtime works out as the machines do: `vm/src/rt3.rs`.)
    -- (Its operands, and what it gives, by address: C's systems do not
    -- agree on how a 128-bit whole number is passed.)
    let (a, b) ← two "i128"
    let code := match p with | .f64ToInt => 0 | .f64OfDecimal => 1 | .f64Digits => 2 | .f64Exp10 => 3 | _ => 4
    let s ← fresh "fl"
    modify fun st => { st with entry := st.entry.push s!"  {s} = alloca [2 x i128], align 16" }
    emit s!"store i128 {a}, ptr {s}, align 16"
    let s1 ← fresh
    emit s!"{s1} = getelementptr inbounds i8, ptr {s}, i64 16"
    emit s!"store i128 {b}, ptr {s1}, align 16"
    emit s!"call void @glo3_float(i64 {code}, ptr {s})"
    let r ← fresh
    emit s!"{r} = load i128, ptr {s}, align 16"
    pure (r, "i128")
  | .fixed _ => unsupported "an array primitive"

/-! ## Tests and patterns -/

/-- Go on if the value at `pl` was built by constructor `tag` (it has
`arity` fields), else to `fail`. -/
def testCtor (P : Prog) (F : Frame) (v : Nat) (path : List Step) (tag : Nat) (fail : String) : E Unit := do
  let (p, l) ← follow P (← F.slot v) (← F.lay v).lay path
  let (p, l, boxed) ← match l with
    | .boxed k => do pure (← unbox p, (← boxLaid P k).lay, true)
    | l => pure (p, l, false)
  -- (A box that holds a constructor as null: that one is the null pointer;
  -- of two, the other is any other.)
  if let (true, .tagged cs, some z) := (boxed, l, nullCtor l) then
    if let some k := (cs.map (·.1)).idxOf? tag then
      if k == z || cs.length == 2 then
        let c ← fresh
        emit s!"{c} = icmp {if k == z then "eq" else "ne"} ptr {p}, null"
        let ok ← freshLabel "is"
        emit s!"br i1 {c}, label %{ok}, label %{fail}"
        label ok
        return
      let c ← fresh
      emit s!"{c} = icmp ne ptr {p}, null"
      let block ← freshLabel "block"
      emit s!"br i1 {c}, label %{block}, label %{fail}"
      label block
  match l with
  | .fields t _ =>
    if t != tag then
      emit s!"br label %{fail}"
      let ok ← freshLabel "dead"
      label ok
  | .tagged cs =>
    match (cs.map (·.1)).idxOf? tag with
    | some k =>
      let b ← loadTag p cs.length
      let c ← fresh
      emit s!"{c} = icmp eq i8 {b}, {k}"
      let ok ← freshLabel "is"
      emit s!"br i1 {c}, label %{ok}, label %{fail}"
      label ok
    | none =>
      emit s!"br label %{fail}"
      let ok ← freshLabel "dead"
      label ok
  | _ => throw s!"a constructor asked of {l.show}"

def testInt (P : Prog) (F : Frame) (v : Nat) (path : List Step) (n : Int) (fail : String) : E Unit := do
  let (p, l) ← follow P (← F.slot v) (← F.lay v).lay path
  let ty := valTy l
  let v ← loadInt p l ty
  let c ← fresh
  emit s!"{c} = icmp eq {ty} {v}, {n}"
  let ok ← freshLabel "is"
  emit s!"br i1 {c}, label %{ok}, label %{fail}"
  label ok

mutual

partial def patTests (P : Prog) (F : Frame) (fail : String) (v : Nat) (path : List Step) : Pat → E Unit
  | .wild | .bind => pure ()
  | .int n => testInt P F v path n fail
  | .ctor tag ps => do
    testCtor P F v path tag fail
    for (q, j) in ps.zipIdx do
      patTests P F fail v (path ++ [(some tag, j)]) q

end

/-- The places a clause's patterns bind, in order: each argument's number,
and the steps into it. -/
partial def patBinds (v : Nat) (path : List Step) : Pat → List (Nat × List Step)
  | .bind => [(v, path)]
  | .ctor tag ps => (ps.zipIdx.map fun (q, j) => patBinds v (path ++ [(some tag, j)]) q).flatten
  | _ => []

/-- The layouts of a tuple of `ls`, each field's offset with it. -/
def tupleOf (ls : Array Laid) : List (Nat × Laid) × Nat × Nat :=
  let (at_, size, align) := placeFields 0 ls.toList
  ((at_.zip ls.toList).map fun ((o, _), l) => (o, l), alignUp size align, align)

/-- The layouts of a function's captures of layouts `ls`, as its code reads
them from their address (`closure`): each field's offset from it, how many
bytes from it they take, and their alignment. Of an alignment above 8 they
are 8 past a multiple of it, the fields placed so: the 8 bytes before them,
in a block of the heap or a fiber, then are a word (`closure`). -/
def capsOf (ls : Array Laid) : List (Nat × Laid) × Nat × Nat :=
  let (fields, size, align) := tupleOf ls
  if align ≤ 8 then (fields, size, align) else
  let (at_, end_, _) := placeFields 8 ls.toList
  ((at_.zip ls.toList).map fun ((o, _), l) => (o - 8, l), alignUp end_ align - 8, align)

/-- How far past a multiple of their alignment (and of 16) captures of
alignment `align` are (`capsOf`). -/
def capsAt (align : Nat) : Nat := if align ≤ 8 then 0 else 8

/-! ## Which closures outlive their frame -/

/-- The locals of a clause that may outlive its frame, given what may
outlive the calls of each function (`E`): a local kept somewhere not known,
given to what is not known, or to a parameter that may outlive its call
(`out`); a local given back, or held by one that is, which outlives the
frame but no more than what it is given back to (`given`); and a local
that does where a callable the function is given lets the parameter it is
given to (`conds`: the local, the callable's place among the parameters and
captures, the parameter). A value made of locals, a field of one, a local
a pattern binds in one and a closure each hold those locals: they outlive
the frame where it does; not a value that cannot hold a callable's
captures (`mayHold` of its layout, of `lays`; `retHolds` of what the
function gives). The parameters and captures (the first `np + nc`) and what
the patterns bind of them (up to `start`) are the caller's: given to a call
in the activation's last place they outlive the frame, and no more than
the callee lets them. `aliases` are the locals the clause's patterns bind,
each with the argument it is in. Only a callable's captures care: a
closure that does not outlive its frame has them in a slot of the frame,
not a block. -/
partial def escapes (E : Escapes) (arity : Nat → Nat) (destroyed : Nat → Bool) (lays : Array Laid) (plain : Array Bool) (retHolds : Bool)
    (np nc start : Nat) (aliases : List (Nat × Nat)) (body : Tm) :
    Std.HashSet Nat × Std.HashSet Nat × List (Nat × Nat × Nat) × Std.HashMap Nat (List Returns) :=
  -- (`result` stands for what the activation gives back.)
  let result := start + 1000000000
  let (out, held, heldIf, conds) := go result start {} {} aliases [] [] body
  -- (Where a condition says a value may be held, it is, for this frame:
  -- what it is given is not known here.)
  let every := held ++ heldIf.map fun (c, i, _) => (c, i)
  -- (What a closure captured outlives the frame where the closure does, or
  -- where it is called in the frame's place: its captures go on in the
  -- callee's.)
  let tailed := lastCalled body start
  let out := every.foldl (fun o (c, i) => if tailed.contains c then o.insert i else o) out
  let out := close every out
  let conds := closeConds every conds
  let given := (close every (({} : Std.HashSet Nat).insert result)).erase result
  (out, given, conds, givenIf held heldIf result)
where
  vars (as : List Atom) : List Nat := as.filterMap fun a => match a with | .var i => some i | _ => none
  /-- Whether local `n` may hold a callable's captures. -/
  holds (n : Nat) : Bool := n ≥ start + 1000000000 && retHolds ||
    n < start + 1000000000 && !(plain[n]?).getD false && ((lays[n]?).map (mayHold ·.lay)).getD true
  /-- The callable at `a`, where its code is known: its function and
  captures. -/
  callee (known : Std.HashMap Nat (Nat × List Atom)) (a : Atom) : Option (Nat × List Atom) :=
    match a with
    | .var v => known[v]?
    | .int _ => none
  /-- Whether the callable `a` lets its parameter `j` outlive its call: none
  where it may; else the conditions on what the function is given under
  which it does (none at all: it does not). -/
  lets (known : Std.HashMap Nat (Nat × List Atom)) (a : Atom) (j : Nat) : Nat → Option (List (Nat × Nat))
    | 0 => none
    | depth + 1 => match a with
      | .int _ => some []
      | .var v => match known[v]? with
        | some (h, caps) =>
          if E.always.contains (h, j) then none else
          let nph := arity h
          (E.calls.getD (h, j) []).foldlM (fun acc (k, j') =>
            if k < nph then none
            else match caps[k - nph]? with
              | some a' => (lets known a' j' depth).map (acc ++ ·)
              | none => none) []
        | none => if v < np + nc then some [(v, j)] else none
  /-- What the callable `a` gives back of its parameter `j`'s value, given
  `i`: held by what it gives (`.inl`, unconditionally; `.inr`, under a
  condition on what this function is given), or nothing. -/
  givesParam (known : Std.HashMap Nat (Nat × List Atom)) (a : Atom) (j : Nat) (depth : Nat) : Option (Option Returns) :=
    match depth, a with
    | 0, _ => some none
    | _, .int _ => none
    | depth + 1, .var v => match known[v]? with
      | some (h, caps) =>
        if E.back.contains (h, j) then some none else
        let nph := arity h
        -- (Each condition it gives it back on, made one on what this function
        -- is given; two, or one not on that, are taken as none: it does.)
        let add := fun (acc : Option (Option Returns)) (c : Option (Option Returns)) => match acc, c with
          | _, none => acc
          | none, c => c
          | some (some r), some (some r') => if r == r' then acc else some none
          | _, some _ => some none
        (E.backIf.getD (h, j) []).foldl (fun acc r => add acc (match r with
            | .param k j' =>
              if k < nph then some none
              else match caps[k - nph]? with
                | some a' => givesParam known a' j' depth
                | none => some none
            | .held k =>
              -- (What a callable it holds gives back of what it holds: of one
              -- this function is given, on that; else taken to.)
              if k < nph then some none
              else match caps[k - nph]? with
                | some (.var w) => if (known[w]?).isNone && w < np + nc then some (some (.held w)) else some none
                | some (.int _) => none
                | none => some none)) none
      | none => if v < np + nc then some (some (.param v j)) else some none
  /-- What the callable `a` gives back of what its captures hold: each
  capture it may give back, unconditionally or on a condition. -/
  givesHeld (known : Std.HashMap Nat (Nat × List Atom)) (a : Atom) : List (Nat × Option Returns) :=
    match a with
    | .int _ => []
    | .var v => match known[v]? with
      | some (h, caps) =>
        let nph := arity h
        caps.zipIdx.filterMap fun (c, k) => match c with
          | .var w =>
            if E.back.contains (h, nph + k) then some (w, none)
            else if (E.backIf.getD (h, nph + k) []).isEmpty then none
            else match givesParam known (.var v) (nph + k) 4 with
              | some r => some (w, r)
              | none => none
          | .int _ => none
      | none => if v < np + nc then [(v, some (.held v))] else [(v, none)]
  /-- What giving `args` to `f` does: those given to a parameter that may
  outlive the call outlive this frame; those given to one given back are
  held by `into`, where what is given back goes (on a condition, where it
  is one on what this function is given); those given to one that may
  outlive the call where a callable does, so where that is one this
  function is given. -/
  given (known : Std.HashMap Nat (Nat × List Atom)) (out : Std.HashSet Nat) (held : List (Nat × Nat))
      (heldIf : List (Nat × Nat × Returns)) (conds : List (Nat × Nat × Nat)) (into : Nat) (f : Atom) (args : List Atom) :
      Std.HashSet Nat × List (Nat × Nat) × List (Nat × Nat × Returns) × List (Nat × Nat × Nat) :=
    let keep := holds into
    match f with
    | .var c =>
      match known[c]? with
      | some (fn, caps) =>
        let np' := arity fn
        let atomAt := fun (k : Nat) => if k < np' then args[k]? else caps[k - np']?
        args.zipIdx.foldl (fun (out, held, heldIf, conds) (a, j) => match a with
          | .var i =>
            -- (What it gives back.)
            let (held, heldIf) := if !keep then (held, heldIf)
              else if E.back.contains (fn, j) then (held ++ [(into, i)], heldIf)
              else (E.backIf.getD (fn, j) []).foldl (fun (held, heldIf) r => match r with
                | .param k j' => match atomAt k with
                  | some a' => match givesParam known a' j' 4 with
                    | some none => (held ++ [(into, i)], heldIf)
                    | some (some r') => (held, heldIf ++ [(into, i, r')])
                    | none => (held, heldIf)
                  | none => (held ++ [(into, i)], heldIf)
                | .held k => match atomAt k with
                  | some a' => (givesHeld known a').foldl (fun (held, heldIf) (w, r') => match r' with
                      | none => (held ++ [(into, w)], heldIf)
                      | some r' => (held, heldIf ++ [(into, w, r')])) (held, heldIf)
                  | none => (held ++ [(into, i)], heldIf)) (held, heldIf)
            -- (What outlives its call.)
            if E.always.contains (fn, j) then (out.insert i, held, heldIf, conds) else
            let each := (E.calls.getD (fn, j) []).foldlM (fun acc (k, j') =>
              match atomAt k with
              | some a' => (lets known a' j' 4).map (acc ++ ·)
              | none => none) []
            match each with
            | none => (out.insert i, held, heldIf, conds)
            | some cs => (out, held, heldIf, conds ++ cs.map fun (k, j') => (i, k, j'))
          | _ => (out, held, heldIf, conds)) (out, held, heldIf, conds)
      | none =>
        if c < np + nc then
          -- (A callable the function is given: what it lets outlive its
          -- call, it is given; what it gives back may hold what it is
          -- given, and what it holds, where it does.)
          let heldIf := if keep then heldIf ++ [(into, c, .held c)] else heldIf
          args.zipIdx.foldl (fun (out, held, heldIf, conds) (a, j) => match a with
            | .var i => (out, held, if keep then heldIf ++ [(into, i, .param c j)] else heldIf, conds ++ [(i, c, j)])
            | _ => (out, held, heldIf, conds)) (out, held, heldIf, conds)
        else (out.insertMany (vars args), held, heldIf, conds)
    | .int _ => (out, held, heldIf, conds)
  /-- The local called in the activation's last place, if any. -/
  lastCalled : Tm → Nat → List Nat
    | .tail (.var c) _, _ => [c]
    | .let_ _ b, n | .call _ _ b, n | .host _ _ b, n | .mem _ _ b, n | .perform _ _ b, n
    | .handle _ _ _ _ b, n | .label _ b, n | .guard _ _ b, n | .cancel _ b, n | .cell _ _ b, n
    | .cellL _ _ _ b, n | .lend _ _ _ _ _ b, n => lastCalled b (n + 1)
    | _, _ => []
  /-- Which locals each holds, of what holds which. -/
  heldBy (held : List (Nat × Nat)) : Std.HashMap Nat (List Nat) :=
    held.foldl (fun m (c, i) => m.insert c (i :: m.getD c [])) {}
  /-- `out` with what each of it holds, and what that holds. -/
  close (held : List (Nat × Nat)) (out : Std.HashSet Nat) : Std.HashSet Nat := Id.run do
    let adj := heldBy held
    let mut seen := out
    let mut todo := out.toList
    while !todo.isEmpty do
      let c := todo.head!
      todo := todo.tail!
      for i in adj.getD c [] do
        unless seen.contains i do
          seen := seen.insert i
          todo := i :: todo
    pure seen
  /-- The conditions under which a local outlives the frame, said too of
  what it holds. -/
  closeConds (held : List (Nat × Nat)) (conds : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) := Id.run do
    let adj := heldBy held
    let mut at_ : Std.HashMap Nat (Std.HashSet (Nat × Nat)) := {}
    let mut todo : List (Nat × Nat × Nat) := []
    for (i, k, j) in conds do
      let had := at_.getD i {}
      unless had.contains (k, j) do
        at_ := at_.insert i (had.insert (k, j))
        todo := (i, k, j) :: todo
    while !todo.isEmpty do
      let (c, k, j) := todo.head!
      todo := todo.tail!
      for i in adj.getD c [] do
        let had := at_.getD i {}
        unless had.contains (k, j) do
          at_ := at_.insert i (had.insert (k, j))
          todo := (i, k, j) :: todo
    pure (at_.fold (fun l i ks => ks.fold (fun l (k, j) => (i, k, j) :: l) l) [])
  /-- What the activation gives back only on a condition: of each local, the
  conditions on the ways to it, any of which it is given back on (a way
  with two is taken to be on the first). -/
  givenIf (held : List (Nat × Nat)) (heldIf : List (Nat × Nat × Returns)) (result : Nat) : Std.HashMap Nat (List Returns) := Id.run do
    let sure := close held (({} : Std.HashSet Nat).insert result)
    let adj := heldBy (held ++ heldIf.map fun (c, i, _) => (c, i))
    let mut m : Std.HashMap Nat (List Returns) := {}
    let mut todo : List (Nat × Returns) := []
    for (c, i, r) in heldIf do
      if sure.contains c && !sure.contains i && !(m.getD i []).contains r then
        m := m.insert i ((m.getD i []) ++ [r])
        todo := (i, r) :: todo
    while !todo.isEmpty do
      let (c, r) := todo.head!
      todo := todo.tail!
      for i in adj.getD c [] do
        unless sure.contains i || (m.getD i []).contains r do
          m := m.insert i ((m.getD i []) ++ [r])
          todo := (i, r) :: todo
    pure m
  /-- The locals that outlive the frame, which local holds which (on a
  condition too), and the conditions some outlive it on. -/
  go (result n : Nat) (known : Std.HashMap Nat (Nat × List Atom)) (out : Std.HashSet Nat) (held : List (Nat × Nat))
      (heldIf : List (Nat × Nat × Returns)) (conds : List (Nat × Nat × Nat)) :
      Tm → Std.HashSet Nat × List (Nat × Nat) × List (Nat × Nat × Returns) × List (Nat × Nat × Nat)
    | .ret (.var i) => (out, if retHolds then held ++ [(result, i)] else held, heldIf, conds)
    | .ret _ => (out, held, heldIf, conds)
    | .let_ rhs body =>
      let keep := fun (is : List Nat) => if holds n then held ++ is.map (n, ·) else held
      match rhs with
      | .closure fn caps =>
        -- (A capture the closure's function lets outlive it outlives this;
        -- and each capture of one that says how it is destroyed: giving it
        -- up gives them to that function, which is not looked into.)
        let np' := arity fn
        let out := caps.zipIdx.foldl (fun o (a, k) => match a with
          | .var i => if destroyed fn || E.always.contains (fn, np' + k) || E.calls.contains (fn, np' + k) then o.insert i else o
          | _ => o) out
        go result (n + 1) (known.insert n (fn, caps)) out (held ++ (vars caps).map (n, ·)) heldIf conds body
      | .construct _ args => go result (n + 1) known out (keep (vars args)) heldIf conds body
      | .atom (.var i) => go result (n + 1) known out (keep [i]) heldIf conds body
      | .place pl => go result (n + 1) known out (keep [pl.var]) heldIf conds body
      | _ => go result (n + 1) known out held heldIf conds body
    | .call f args body =>
      let (out, held, heldIf, conds) := given known out held heldIf conds n f args
      go result (n + 1) known out held heldIf conds body
    -- (What this frame made, given to the call in the activation's place,
    -- outlives the frame: the callee goes on in its stead. What it was
    -- given goes on as far as the callee lets it.)
    | .tail f args =>
      let mine := (vars args).filter (· ≥ start)
      let theirs := args.map fun a => match a with
        | .var i => if i ≥ start then Atom.int 0 else a
        | a => a
      given known (out.insertMany mine) held heldIf conds result f theirs
    | .host _ args body | .mem _ args body | .perform _ args body => go result (n + 1) known (out.insertMany (vars args)) held heldIf conds body
    | .raise _ args => (out.insertMany (vars args), held, heldIf, conds)
    -- (A handler's captures are in a slot of this frame, and what a scope
    -- runs is called in it.)
    | .handle _ _ _ _ body | .label _ body | .guard _ _ body => go result (n + 1) known out held heldIf conds body
    | .handleTail .. | .labelTail _ | .guardTail .. => (out, held, heldIf, conds)
    -- (Giving up a callable reads its captures where they are, and gives
    -- them to what destroys them, if anything: of a closure made here, they
    -- outlive the frame for that.)
    | .cancel _ body => go result (n + 1) known out held heldIf conds body
    -- (A cell is a slot of this frame, which what it holds is put in and
    -- taken from by address, which is not followed; what its scope runs is
    -- called in this frame, given the cell's reference.)
    | .cell i th body | .cellL _ i th body =>
      let (out, held, heldIf, conds) := given known (out.insertMany (vars [i])) held heldIf conds n th []
      go result (n + 1) known out held heldIf conds body
    | .cellTail i th | .cellTailL _ i th => given known (out.insertMany (vars [i])) held heldIf conds result th []
    | .lend _ r th pre post body =>
      let (out, held, heldIf, conds) := given known out held heldIf conds n th (pre ++ [r] ++ post)
      go result (n + 1) known out held heldIf conds body
    -- (Blocks are made for the machines only, `Core.Blocks`; the native
    -- writer refuses one, `tm`.)
    | .case args _ _ | .caseTail args _ | .repeat _ _ args _ => (out.insertMany (vars args), held, heldIf, conds)

/-- The locals of a clause that may outlive its frame (`escapes`): what a
condition is on is not known here. -/
def escaping (E : Escapes) (arity : Nat → Nat) (destroyed : Nat → Bool) (lays : Array Laid) (plain : Array Bool) (ret : Laid)
    (retPlain : Bool) (np nc start : Nat) (aliases : List (Nat × Nat)) (body : Tm) : Std.HashSet Nat :=
  let (out, given, conds, _) := escapes E arity destroyed lays plain (mayHold ret.lay && !retPlain) np nc start aliases body
  (out.insertMany given.toList).insertMany (conds.map (·.1))

/-- The locals a clause's patterns bind, each with the argument it is in. -/
def aliasesOf (c : Clause) (from_ : Nat) : List (Nat × Nat) :=
  ((c.pats.zipIdx.map fun (q, j) => patBinds j [] q).flatten.zipIdx.map fun ((v, _), b) => (from_ + b, v))

/-- The functions that never give back a value: each clause comes to an
element of an array of none (`abort`'s end), or calls one of these. Their
code is cold, and not written in place. -/
partial def effectsOf (p : Core.Program) : Effects := Id.run do
  let mut resumedAt : Std.HashMap Nat Laid := {}
  let mut arity : Std.HashMap Nat Nat := {}
  let mut arms : List (Nat × Nat) := []
  for (F, fi) in p.fns.toList.zipIdx do
    let some s := (p.sigs[fi]?).join | continue
    for c in F.clauses do
      let binds := (c.pats.zipIdx.map fun (q, j) => patBinds j [] q).flatten.length
      let (r, a) := go c.lays (s.params.size + s.caps.size + binds) resumedAt arms c.body
      resumedAt := r
      arms := a
      arity := counts arity c.body
  let mut resumptions : Std.HashSet (Nat × Nat) := {}
  for (op, arm) in arms do
    if resumedAt.contains op then
      if let some s := (p.sigs[arm]?).join then
        if s.params.size > 0 then resumptions := resumptions.insert (arm, s.params.size - 1)
  pure { resumedAt, arity, resumptions }
where
  counts (m : Std.HashMap Nat Nat) : Tm → Std.HashMap Nat Nat
    | .perform op args b => counts (m.insert op args.length) b
    | .let_ _ b | .call _ _ b | .host _ _ b | .mem _ _ b | .label _ b | .guard _ _ b | .handle _ _ _ _ b
    | .cancel _ b | .cell _ _ b | .cellL _ _ _ b | .lend _ _ _ _ _ b => counts m b
    | _ => m
  go (lays : Array Laid) (n : Nat) (r : Std.HashMap Nat Laid) (arms : List (Nat × Nat)) : Tm → Std.HashMap Nat Laid × List (Nat × Nat)
    | .perform op _ b =>
      let r := match lays[n]? with | some l => r.insert op l | none => r
      go lays (n + 1) r arms b
    | .handle _ ops _ _ b => go lays (n + 1) r (arms ++ ops) b
    | .handleTail _ ops _ _ => (r, arms ++ ops)
    | .let_ _ b | .call _ _ b | .host _ _ b | .mem _ _ b | .label _ b | .guard _ _ b
    | .cancel _ b | .cell _ _ b | .cellL _ _ _ b | .lend _ _ _ _ _ b => go lays (n + 1) r arms b
    | _ => (r, arms)

partial def divergingFns (p : Core.Program) : Std.HashSet Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  let mut more := true
  while more do
    more := false
    for (F, fi) in p.fns.toList.zipIdx do
      if out.contains fi || F.clauses.isEmpty then continue
      let some s := (p.sigs[fi]?).join | continue
      let np := s.params.size + s.caps.size
      if F.clauses.all fun c =>
          let binds := (c.pats.zipIdx.map fun (q, j) => patBinds j [] q).flatten.length
          ends out c.lays (np + binds) {} {} c.body then
        out := out.insert fi
        more := true
  pure out
where
  /-- Whether `body` (its locals from `n` on) never comes back: `known` are
  the closures made in it, `empties` the elements of arrays of none. -/
  ends (out : Std.HashSet Nat) (lays : Array Laid) (n : Nat) (known : Std.HashMap Nat Nat) (empties : Std.HashSet Nat) : Tm → Bool
    | .ret (.var v) => empties.contains v
    | .let_ (.closure fn _) b => ends out lays (n + 1) (known.insert n fn) empties b
    | .let_ (.prim (.fixed 2) [.var a, _]) b =>
      let empty := match lays[a]? with | some l => l.size == 0 | _ => false
      ends out lays (n + 1) known (if empty then empties.insert n else empties) b
    | .call (.var c) _ b => (known[c]?).any out.contains || ends out lays (n + 1) known empties b
    | .tail (.var c) _ => (known[c]?).any out.contains
    -- (A cell's scope is its thunk called.)
    | .cellL _ _ (.var c) b | .cell _ (.var c) b => (known[c]?).any out.contains || ends out lays (n + 1) known empties b
    | .cellTailL _ _ (.var c) | .cellTail _ (.var c) => (known[c]?).any out.contains
    | .let_ _ b | .host _ _ b | .mem _ _ b => ends out lays (n + 1) known empties b
    | _ => false

/-- The parameters, then captures, that may outlive the call they are
given to, of every function; and those that may only in what it gives
back: worked out until nothing more is found. -/
partial def escapingParams (p : Core.Program) : Escapes := Id.run do
  let arity := fun (fn : Nat) => match (p.sigs[fn]?).join with
    | some s => s.params.size
    | none => 0
  let destroyed := fun (fn : Nat) => (p.drops.lookup fn).isSome
  let mut E : Escapes := {}
  let mut more := true
  while more do
    more := false
    for (F, fi) in p.fns.toList.zipIdx do
      let some s := (p.sigs[fi]?).join | continue
      let np := s.params.size
      let nc := s.caps.size
      for c in F.clauses do
        let binds := (c.pats.zipIdx.map fun (q, j) => patBinds j [] q).flatten.length
        let start := np + nc + binds
        let (out, given, conds, givenIf) := escapes E arity destroyed c.lays c.plain (mayHold s.ret.lay && !s.retPlain) np nc start (aliasesOf c (np + nc)) c.body
        -- (Its arguments, then its captures.)
        for j in List.range (np + nc) do
          if out.contains j && !E.always.contains (fi, j) then
            E := { E with always := E.always.insert (fi, j) }
            more := true
          if given.contains j && !givenIf.contains j && !E.back.contains (fi, j) then
            E := { E with back := E.back.insert (fi, j) }
            more := true
          for r in givenIf.getD j [] do
            let had := E.backIf.getD (fi, j) []
            unless had.contains r || E.back.contains (fi, j) do
              E := { E with backIf := E.backIf.insert (fi, j) (had ++ [r]) }
              more := true
          for (_, k, j') in conds.filter (·.1 == j) do
            let had := E.calls.getD (fi, j) []
            unless had.contains (k, j') do
              E := { E with calls := E.calls.insert (fi, j) (had ++ [(k, j')]) }
              more := true
  pure E

/-- The parameters, and then captures, of each function that may be written
through: a reference given to it that it writes what it is to through
(`MemOp` other than a read), or gives to what may (a function that does, a
callable not known, the host), keeps in a value, a cell or what it gives
back. Worked out until nothing more is found. A closure read through a
reference no function writes through is the one it was (`Frame.refKeyOf`). -/
partial def writtenParams (p : Core.Program) : Std.HashSet (Nat × Nat) := Id.run do
  let arity := fun (fn : Nat) => match (p.sigs[fn]?).join with
    | some s => s.params.size
    | none => 0
  let mut W : Std.HashSet (Nat × Nat) := {}
  let mut more := true
  while more do
    more := false
    for (F, fi) in p.fns.toList.zipIdx do
      let some s := (p.sigs[fi]?).join | continue
      let np := s.params.size
      let nc := s.caps.size
      for c in F.clauses do
        let binds := (c.pats.zipIdx.map fun (q, j) => patBinds j [] q).flatten.length
        let start := np + nc + binds
        let (direct, alias) := go W arity start {} [] (aliasesOf c (np + nc)) c.body
        -- (What an alias of a local is written through, it is.)
        let mut ws := direct
        let mut grew := true
        while grew do
          grew := false
          for (a, i) in alias do
            if ws.contains a && !ws.contains i then
              ws := ws.insert i
              grew := true
        for j in List.range (np + nc) do
          if ws.contains j && !W.contains (fi, j) then
            W := W.insert (fi, j)
            more := true
  pure W
where
  vars (as : List Atom) : List Nat := as.filterMap fun a => match a with | .var i => some i | _ => none
  /-- What giving `args` to `f` writes, of what this clause has. -/
  given (W : Std.HashSet (Nat × Nat)) (known : Std.HashMap Nat Nat) (ws : Std.HashSet Nat) (f : Atom) (args : List Atom) :
      Std.HashSet Nat :=
    let fn? := match f with | .var i => known[i]? | _ => none
    args.zipIdx.foldl (fun ws (a, j) => match a with
      | .var i => match fn? with
        | some fn => if W.contains (fn, j) then ws.insert i else ws
        | none => ws.insert i
      | _ => ws) ws
  /-- The locals written through, and which local is another's alias. -/
  go (W : Std.HashSet (Nat × Nat)) (arity : Nat → Nat) (n : Nat) (known : Std.HashMap Nat Nat)
      (ws : List Nat) (alias : List (Nat × Nat)) : Tm → Std.HashSet Nat × List (Nat × Nat)
    | t => Id.run do
      let mut ws : Std.HashSet Nat := ws.foldl (·.insert ·) {}
      let mut alias := alias
      let mut known := known
      let mut n := n
      let mut t := t
      let mut fuel := 1000000
      while fuel > 0 do
        fuel := fuel - 1
        match t with
        | .ret (.var i) => ws := ws.insert i; break
        | .ret _ => break
        | .let_ rhs body =>
          match rhs with
          | .closure fn caps =>
            let np' := arity fn
            ws := caps.zipIdx.foldl (fun ws (a, k) => match a with
              | .var i => if W.contains (fn, np' + k) then ws.insert i else ws
              | _ => ws) ws
            known := known.insert n fn
          | .construct _ args => ws := ws.insertMany (vars args)
          | .atom (.var i) => alias := (n, i) :: alias
          | .place pl => alias := (n, pl.var) :: alias
          | _ => pure ()
          n := n + 1; t := body
        | .call f args body => ws := given W known ws f args; n := n + 1; t := body
        | .tail f args => ws := given W known ws f args; break
        | .mem op args body =>
          match op, args with
          | .loadL _, _ | .tagL _, _ => pure ()
          | _, _ => ws := ws.insertMany (vars args)
          n := n + 1; t := body
        | .host _ args body | .perform _ args body => ws := ws.insertMany (vars args); n := n + 1; t := body
        | .raise _ args => ws := ws.insertMany (vars args); break
        | .handle _ _ caps _ body => ws := ws.insertMany (vars caps); n := n + 1; t := body
        | .handleTail _ _ caps _ => ws := ws.insertMany (vars caps); break
        | .label _ body | .guard _ _ body | .cancel _ body => n := n + 1; t := body
        | .labelTail _ | .guardTail .. => break
        | .cell i _ body | .cellL _ i _ body => ws := ws.insertMany (vars [i]); n := n + 1; t := body
        | .cellTail i _ | .cellTailL _ i _ => ws := ws.insertMany (vars [i]); break
        | .lend _ r th pre post body => ws := given W known ws th (pre ++ [r] ++ post); n := n + 1; t := body
        | .case args _ _ | .caseTail args _ | .repeat _ _ args _ => ws := ws.insertMany (vars args); break
      pure (ws, alias)

/-! ## Calls -/

/-- An argument as the callee takes it, of layout `l`. -/
def arg (F : Frame) (l : Laid) (a : Atom) : E String := do
  match scalarTy l.lay, a with
  | some "ptr", .int n => pure s!"ptr inttoptr (i64 {n} to ptr)"
  | some ty, .int n => pure s!"{ty} {n}"
  | some ty, .var i => do
    let sl ← F.lay i
    match sl.lay, l.lay with
    | .int n _, .int m _ =>
      if n != m then
        -- (A whole number of another width: its value in the callee's.)
        let v ← loadInt (← F.slot i) sl.lay "i128"
        let r ← fresh
        emit s!"{r} = trunc i128 {v} to {ty}"
        return s!"{ty} {r}"
    | _, _ => pure ()
    let r ← fresh
    emit s!"{r} = load {ty}, ptr {← F.slot i}, align {alignOf ty}"
    pure s!"{ty} {r}"
  | none, .var i => do pure s!"ptr {← F.slot i}"
  | none, .int _ => pure "ptr null"

/-- The layouts a call's arguments have where nothing better is known: each
local's own, an integer an `i64`. -/
def argLays (F : Frame) (args : List Atom) : E (List Laid) :=
  args.mapM fun a => match a with
    | .var i => F.lay i
    | .int _ => pure ⟨.int 8 true, 8, 8⟩

/-- The function and captures a callable local is known to be, or how to
reach its code and captures. -/
def callee (F : Frame) (f : Atom) : E (Option Nat × String × String) := do
  match f with
  | .var i =>
    match F.known[i]? with
    | some (fn, env) =>
      match F.keyOf[i]? with
      | some k => pure (some fn, ← keyName k, env)
      | none => pure (some fn, s!"@f{fn}", env)
    | none =>
      let s ← F.slot i
      let code ← fresh
      emit s!"{code} = load ptr, ptr {s}, align 8"
      let ep ← at_ s 8
      let env ← fresh
      emit s!"{env} = load ptr, ptr {ep}, align 8"
      pure (none, code, env)
  | .int _ => throw "a number called"

/-- What a copy of `fn` made here knows of the handlers around it: where
the innermost handler on the stack is one run in place written here
(`St.statics`) that serves an operation `fn` may perform (`P.performs`),
or any where `always`, its arms (`handlerBase`), by operation; else
nothing. -/
def handlerSpec (P : Prog) (fn : Nat) (always : Bool := false) : E (List (Nat × Nat)) := do
  let ops := (P.performs[fn]?).getD []
  if !always && ops.isEmpty then return []
  let rec innermost : List (Option (List (Nat × String × String × List (Nat × Laid)) × Option (String × String × List (Nat × Nat))))
      → Option (List (Nat × Nat))
    | [] => none
    | some (_, some (_, _, ds)) :: _ => some ds
    | _ :: rest => innermost rest
  match innermost (← get).statics with
  | some ds => pure (if always || ds.any (ops.contains ·.1) then ds.map fun (o, g) => (handlerBase + o, g) else [])
  | none => pure []

/-- The code a call of the copy `k` calls: where it knows the arms of the
innermost handler (`function`) and the innermost handler here is known to
be one with those arms (`handlerSpec`), its code that knows, which does
not look; else its entry, which does. -/
def knownEntry (P : Prog) (k : Nat) : E String := do
  let name ← keyName k
  let some (g, spec) := (← get).keys[k]? | return name
  let hs := spec.filter (·.1 ≥ handlerBase)
  if hs.isEmpty then return name
  pure (if (← handlerSpec P g true) == hs then name ++ ".k" else name)

/-- What a copy of `fn` made here knows of the handlers around it, where it
is given the closures `spec` (`knownSpec`): as `handlerSpec` says, or where
`fn` performs nothing itself but one of them is a copy that knows the arms
of the innermost handler here, those arms (a loop given its body, which
then calls the body's code that knows them, `knownEntry`, and looks once). -/
def handlerSpecFor (P : Prog) (fn : Nat) (spec : List (Nat × Nat)) : E (List (Nat × Nat)) := do
  let hs ← handlerSpec P fn
  if !hs.isEmpty then return hs
  let all ← handlerSpec P fn true
  if all.isEmpty then return []
  let keys := (← get).keys
  let knows := spec.any fun (j, k) => j < handlerBase &&
    ((keys[k % refBase]?).map fun (_, s) => s.filter (·.1 ≥ handlerBase)) == some all
  pure (if knows then all else [])

/-- Of a known function given closures of known code: the copy that knows
them too, and what it is a copy of. -/
def calledKey (P : Prog) (F : Frame) (f : Atom) (args : List Atom) : E (Option Nat) := do
  let .var c := f | return none
  let some (fn, _) := F.known[c]? | return none
  let keys := (← get).keys
  let own := match F.keyOf[c]? with
    | some k => ((keys[k]?).map (·.2)).getD []
    | none => []
  match knownSpec F 0 args with
  | [] => pure F.keyOf[c]?
  | argSpec =>
    let spec := own ++ argSpec
    let hs ← if own.any (·.1 ≥ handlerBase) then pure [] else handlerSpecFor P fn spec
    some <$> internKey fn (spec ++ hs)

/-- A call of the code `code` with captures `env` (of function `fn?`, where
known) with arguments made by `args` (given the layouts the callee takes them
at), its result of layout `res` into `out` where it is an aggregate: the
call's raw result (`retTy`). With `tail`, it is the activation's last;
`fromFrame` says an argument is the address of a slot of this frame. -/
def callCode (P : Prog) (fn? : Option Nat) (code env : String) (lays : List Laid) (args : List Laid → E (List String))
    (res : Laid) (out : String) (tail fromFrame : Bool) : E String := do
  let (ps, r) ← match fn?.bind fun fn => (P.sigs[fn]?).join with
    | some s => pure (s.params.toList, s.ret)
    | none => pure (lays, res)
  let as ← args ps
  let as ← as.zipIdx.mapM fun (a, j) => match ps[j]? with
    | some l => spreadArg l a
    | none => pure a
  let post := if sret r then [s!"ptr {out}"] else []
  let all := ", ".intercalate ([s!"ptr {env}"] ++ as ++ post)
  let kw := if tail && !fromFrame then "tail call" else "call"
  let raw ← fresh
  emit s!"{raw} = {kw} fastcc {retTy r} {code}({all})"
  pure raw

def callWith (P : Prog) (F : Frame) (f : Atom) (lays : List Laid) (args : List Laid → E (List String))
    (res : Laid) (out : String) (tail fromFrame : Bool) : E String := do
  let (fn?, code, env) ← callee F f
  callCode P fn? code env lays args res out tail fromFrame

/-- Whether a call's raw result says it is unwinding. -/
def statusOf (r : Laid) (res : String) : E String := do
  if (scalarTy r.lay).isNone then return res
  let s ← fresh
  emit s!"{s} = extractvalue {retTy r} {res}, 0"
  pure s

/-- The value of a call's raw result, where it gives one. -/
def valueOf (r : Laid) (res : String) : E (Option String) := do
  match scalarTy r.lay with
  | none => pure none
  | some _ =>
    let v ← fresh
    emit s!"{v} = extractvalue {retTy r} {res}, 1"
    pure (some v)

/-- Go on where the call is not unwinding; where it is, this activation
unwinds too (`%unwind`). -/
def unwindIf (s : String) : E Unit := do
  let ok ← freshLabel "on"
  emit s!"br i1 {s}, label %{(← get).unwindTo}, label %{ok}"
  label ok

/-- The layout a callee gives where it is known; else `res`. -/
def givesOf (P : Prog) (F : Frame) (f : Atom) (res : Laid) : Laid :=
  match f with
  | .var i => match (F.known[i]?).bind fun (fn, _) => (P.sigs[fn]?).join with
    | some s => s.ret
    | none => res
  | _ => res

/-- How many bytes a call in the activation's last place may hand on
through the scratch block (`@glo3_scratch`). -/
def scratchSize : Nat := 65536

/-- A callable's captures, from its slot. -/
def loadEnv (s : String) : E String := do
  let e ← fresh
  emit s!"{e} = load ptr, ptr {← at_ s 8}, align 8"
  pure e

/-- A call of `f` with `args`. In the activation's last place, what the
callee is given from this frame (its captures, an aggregate argument) is
copied to the scratch block first, which the callee copies into its own
slots before it does anything else: the call can then be in this
activation's place. -/
def call (P : Prog) (F : Frame) (f : Atom) (args : List Atom) (res : Laid) (out : String) (tail : Bool) : E String := do
  let lays ← argLays F args
  let (fn?, code, env) ← callee F f
  let code ← match ← calledKey P F f args with
    | some k => knownEntry P k
    | none => pure code
  -- (The captures, where they are in a slot of this frame: how many bytes,
  -- and how far past a multiple of 16 they go, `capsAt`.)
  let envSize := match f with
    | .var c => match F.known[c]? with
      | some (fn, e) => if e != "null" && !F.outlive.contains c then
          ((P.sigs[fn]?).join.map fun s => let (_, n, a) := capsOf s.caps; (n, capsAt a)) else none
      | none => none
    | _ => none
  let aggs := (lays.zip args).filter fun (l, a) => (scalarTy l.lay).isNone && l.size > 0 && a matches .var _
  let total := (envSize.map (fun (n, k) => k + n)).getD 0 + aggs.foldl (fun n (l, _) => n + alignUp l.size 16 + 16) 0
  if !tail || total == 0 then
    let fromFrame := !aggs.isEmpty || envSize.isSome
    return ← callCode P fn? code env lays (fun ps => (ps.zip args).mapM fun (l, a) => arg F l a) res out tail fromFrame
  if total > scratchSize then
    return ← callCode P fn? code env lays (fun ps => (ps.zip args).mapM fun (l, a) => arg F l a) res out false true
  let mut pos := 0
  let env ← match envSize with
    | some (n, k) => do
      let e ← at_ "@glo3_scratch" k
      copyBytes e env n; pos := alignUp (k + n) 16; pure e
    | none => pure env
  let mut moved : Std.HashMap Nat String := {}
  for (l, a) in aggs do
    if let .var i := a then
      let q ← at_ "@glo3_scratch" pos
      copyBytes q (← F.slot i) l.size l.align
      moved := moved.insert i q
      pos := pos + alignUp l.size 16
  let copied := moved
  callCode P fn? code env lays (fun ps => (ps.zip args).mapM fun (l, a) => do
      match a, scalarTy l.lay with
      | .var i, none => match copied[i]? with
        | some q => pure s!"ptr {q}"
        | none => arg F l a
      | _, _ => arg F l a) res out true false

/-- Write a given value `v` (as LLVM gave it, of layout `l`) to slot `p`. -/
def storeGiven (p : String) (l : Laid) (v : String) : E Unit := do
  match scalarTy l.lay with
  | some ty => emit s!"store {ty} {v}, ptr {p}, align {alignOf ty}"
  | none => pure ()

/-! ## Arrays (`[T; N]`): their elements one after another -/

/-- The elements of an array laid out as `l`: how many, how far apart, and
each one's layout. -/
def elemsOf (l : Lay) (size : Nat) : E (Nat × Nat × Lay) :=
  match l with
  | .fields _ fs =>
    let n := fs.length
    let stride := match fs with
      | (o0, _) :: (o1, _) :: _ => o1 - o0
      | _ => size
    let el := (fs.head?.map (·.2)).getD (.fields 0 [])
    pure (n, stride, el)
  | _ => throw s!"an array laid out as {l.show}"

/-- The address of element `i` (checked to be a place in it) of the array at
`base`. -/
def elemAt (F : Frame) (base : String) (n stride : Nat) (i : Atom) : E String := do
  let j ← intAtom F i "i64"
  let c ← fresh
  emit s!"{c} = icmp ult i64 {j}, {n}"
  check c
  let off ← fresh
  emit s!"{off} = mul i64 {j}, {stride}"
  let q ← fresh
  emit s!"{q} = getelementptr inbounds i8, ptr {base}, i64 {off}"
  pure q

/-- Array primitive `k` (`Prim.fixed`), its result in slot `p` of layout `l`. -/
def fixedOp (F : Frame) (k : Nat) (args : List Atom) (p : String) (l : Laid) : E Unit := do
  match k, args with
  | 0, [x, _] =>
    -- (`[x; n]`: each element a copy of `x`, as many as the type says.)
    let (n, stride, el) ← elemsOf l.lay l.size
    if n ≤ 16 then
      for j in List.range n do
        putField F (← at_ p (j * stride)) el x
    else
      let i ← fresh "i"
      let top ← freshLabel "fill"
      let body ← freshLabel "filling"
      let done ← freshLabel "filled"
      let pre ← freshLabel "fillfrom"
      emit s!"br label %{pre}"
      label pre
      emit s!"br label %{top}"
      label top
      let next ← fresh
      emit s!"{i} = phi i64 [0, %{pre}], [{next}, %{body}]"
      let c ← fresh
      emit s!"{c} = icmp ult i64 {i}, {n}"
      emit s!"br i1 {c}, label %{body}, label %{done}"
      label body
      let off ← fresh
      emit s!"{off} = mul i64 {i}, {stride}"
      let q ← fresh
      emit s!"{q} = getelementptr inbounds i8, ptr {p}, i64 {off}"
      putField F q el x
      emit s!"{next} = add i64 {i}, 1"
      emit s!"br label %{top}"
      label done
  | 2, [.var a, i] =>
    let al ← F.lay a
    let (n, stride, _) ← elemsOf al.lay al.size
    copyBytes p (← elemAt F (← F.slot a) n stride i) l.size l.align
  | 3, [.var a, i, v] =>
    let al ← F.lay a
    let (n, stride, el) ← elemsOf al.lay al.size
    copyBytes p (← F.slot a) al.size al.align
    putField F (← elemAt F p n stride i) el v
  | 4, [.var a] =>
    let al ← F.lay a
    let (n, _, _) ← elemsOf al.lay al.size
    storeInt p l.lay s!"{n}" "i64"
  | k, _ => unsupported s!"array primitive {k}"

/-! ## Memory -/

/-- The address a reference operand holds. -/
def refOf (F : Frame) (a : Atom) : E String := do
  match a with
  | .var i =>
    let q ← fresh
    emit s!"{q} = load ptr, ptr {← F.slot i}, align 8"
    pure q
  | .int n => pure s!"inttoptr (i64 {n} to ptr)"

/-- An address held as a whole number. -/
def addrOf (F : Frame) (a : Atom) : E String := do
  -- (Read from its slot as the pointer it is: where what was written there
  -- is an address the program was given (`storeAddr`), LLVM still knows
  -- what it points into, which a number made a pointer again loses.)
  if let .var i := a then
    let l ← F.lay i
    if l.lay matches .int 8 _ then
      let q ← fresh
      emit s!"{q} = load ptr, ptr {← F.slot i}, align 8"
      return q
  let v ← intAtom F a "i64"
  let q ← fresh
  emit s!"{q} = inttoptr i64 {v} to ptr"
  pure q

def addrInt (p : String) : E String := do
  let q ← fresh
  emit s!"{q} = ptrtoint ptr {p} to i64"
  pure q

/-- An address `q` written to slot `p` of layout `l`, a whole number of 8
bytes: as the pointer it is (`addrOf`). -/
def storeAddr (p : String) (l : Laid) (q : String) : E Unit := do
  if l.lay matches .int 8 _ then emit s!"store ptr {q}, ptr {p}, align 8"
  else storeInt p l.lay (← addrInt q) "i64"

/-- The constructor of what is laid out as `l` at `p`. -/
def tagOf (P : Prog) (p : String) (l : Lay) : E String := do
  match l with
  | .boxed k =>
    let inner := (← boxLaid P k).lay
    let q ← unbox p
    match inner, nullCtor inner with
    | .tagged cs, some z => ofByte cs (← boxTag q cs z)
    | inner, _ => tagOf' q inner
  | l => tagOf' p l
where
  tagOf' (p : String) : Lay → E String
    | .fields t _ => pure s!"{t}"
    | .tagged cs => do ofByte cs (← loadTag p cs.length)
    | _ => pure "-1"
  /-- The constructor tag byte `b` says, of `cs`. -/
  ofByte (cs : List (Nat × List (Nat × Lay))) (b : String) : E String := do
    -- (Of constructors numbered one after another, the first's number
    -- and the place: LLVM then sees each test as one of the byte.)
    if let (first, _) :: _ := cs then
      if cs.zipIdx.all (fun ((tag, _), k) => tag == first + k) then
        let w ← fresh
        emit s!"{w} = zext i8 {b} to i64"
        let v ← fresh
        emit s!"{v} = add nuw nsw i64 {w}, {first}"
        return v
    let mut v := "-1"
    for ((tag, _), k) in cs.zipIdx do
      let c ← fresh
      emit s!"{c} = icmp eq i8 {b}, {k}"
      let s ← fresh
      emit s!"{s} = select i1 {c}, i64 {tag}, i64 {v}"
      v := s
    pure v

/-- The constructor of what the steps lead to from `p` laid out as `l`; at
a step into one of several constructors not said, of the one the value's
tag says, each followed on its own way (where the rest does not lead
anywhere in one, -1: tests of a pattern are all asked before any is
looked at). -/
partial def tagAt (P : Prog) (p : String) (l : Lay) : List Step → E String
  | [] => tagOf P p l
  | (built, i) :: rest => do
    match l with
    | .boxed k =>
      let inner := (← boxLaid P k).lay
      let q ← unbox p
      if (nullCtor inner).isNone then return ← tagAt P q inner ((built, i) :: rest)
      -- (Null, the constructor without fields: the steps lead nowhere.)
      let slot ← fresh "tag"
      modify fun st => { st with entry := st.entry.push s!"  {slot} = alloca [8 x i8], align 8" }
      let c ← fresh
      emit s!"{c} = icmp eq ptr {q}, null"
      let nul ← freshLabel "null"
      let blk ← freshLabel "block"
      let done ← freshLabel "tagged"
      emit s!"br i1 {c}, label %{nul}, label %{blk}"
      label nul
      emit s!"store i64 -1, ptr {slot}, align 8"
      emit s!"br label %{done}"
      label blk
      emit s!"store i64 {← tagAt P q inner ((built, i) :: rest)}, ptr {slot}, align 8"
      emit s!"br label %{done}"
      label done
      let v ← fresh
      emit s!"{v} = load i64, ptr {slot}, align 8"
      pure v
    | .fields _ fs =>
      let some (off, fl) := fs[i]? | throw s!"no field {i} in {l.show}"
      tagAt P (← at_ p off) fl rest
    | .tagged cs =>
      match built with
      | some tag =>
        let some (off, fl) := (cs.lookup tag).bind (·[i]?) | throw s!"no field {i} of {tag} in {l.show}"
        tagAt P (← at_ p off) fl rest
      | none =>
        let arms := cs.zipIdx.filterMap fun ((_, fs), k) => (fs[i]?).bind fun (o, fl) =>
          (stepsLay P fl rest).map fun _ => (k, o, fl)
        let slot ← fresh "tag"
        modify fun st => { st with entry := st.entry.push s!"  {slot} = alloca [8 x i8], align 8" }
        let b ← loadTag p cs.length
        let done ← freshLabel "tagged"
        let none_ ← freshLabel "notthere"
        let labels ← arms.mapM fun _ => freshLabel "ctor"
        emit s!"switch i8 {b}, label %{none_} [{" ".intercalate ((arms.zip labels).map fun ((k, _, _), lbl) => s!"i8 {k}, label %{lbl}")}]"
        -- (Not there: no constructor's, as asked of a value that is not
        -- data.)
        label none_
        emit s!"store i64 -1, ptr {slot}, align 8"
        emit s!"br label %{done}"
        for ((_, o, fl), lbl) in arms.zip labels do
          label lbl
          let v ← tagAt P (← at_ p o) fl rest
          emit s!"store i64 {v}, ptr {slot}, align 8"
          emit s!"br label %{done}"
        label done
        let v ← fresh
        emit s!"{v} = load i64, ptr {slot}, align 8"
        pure v
    | _ => throw s!"a field of what is not data ({l.show})"

/-- Where what a cell is to hold is, and its size: a local's slot, or a
number's (of 8 bytes, as a cell of numbers is read). -/
def heldAt (F : Frame) (a : Atom) : E (String × Nat) := do
  match a with
  | .var v => pure (← F.slot v, (← F.lay v).size)
  | .int k =>
    let il : Laid := ⟨.int 8 true, 8, 8⟩
    let q ← fresh "held"
    modify fun st => { st with entry := st.entry.push s!"  {q} = alloca [8 x i8], align 8" }
    storeInt q il.lay s!"{k}" "i64"
    pure (q, 8)

/-- A memory operation, its result written to slot `p` of layout `l`. -/
def memOp (P : Prog) (F : Frame) (op : MemOp) (args : List Atom) (p : String) (l : Laid) : E Unit := do
  match op, args with
  | .loadL _, [r] => copyBytes p (← refOf F r) l.size l.align
  | .storeL fl, [r, v] =>
    let q ← refOf F r
    match v with
    | .var i => copyBytes q (← F.slot i) (← F.lay i).size
    | .int n => putField F q fl (.int n)
  | .swapL fl, [r, v] =>
    let q ← refOf F r
    copyBytes p q l.size l.align
    match v with
    | .var i => copyBytes q (← F.slot i) (← F.lay i).size
    | .int n => putField F q fl (.int n)
  | .tagL fl, r :: path =>
    let path ← path.mapM fun a => match a with
      | .int i => pure i.toNat
      | .var _ => unsupported "a tag asked through a place not written"
    storeInt p l.lay (← tagAt P (← refOf F r) fl (steps path)) "i64"
  | .focusL fl, r :: i :: rest =>
    let base ← refOf F r
    let (base, fl) ← match fl with
      | .boxed k => do pure (← unbox base, (← boxLaid P k).lay)
      | fl => pure (base, fl)
    let q ← match fl, i, rest with
      | .fields _ fs, .int j, _ =>
        match fs[j.toNat]? with
        | some (off, _) => at_ base off
        | none => throw s!"no field {j} in {fl.show}"
      -- (A place in a `[T; N]` found when the program runs.)
      | .fields _ fs, .var _, _ =>
        let stride := match fs with
          | (o0, _) :: (o1, _) :: _ => o1 - o0
          | _ => l.size
        let j ← intAtom F i "i64"
        let n ← fresh
        emit s!"{n} = icmp ult i64 {j}, {fs.length}"
        check n
        let off ← fresh
        emit s!"{off} = mul i64 {j}, {stride}"
        let q ← fresh
        emit s!"{q} = getelementptr inbounds i8, ptr {base}, i64 {off}"
        pure q
      | .tagged cs, .int j, [.int built] =>
        match (cs.lookup built.toNat).bind (·[j.toNat]?) with
        | some (off, _) => at_ base off
        | none => throw s!"no field {j} of constructor {built} in {fl.show}"
      | _, _, _ => unsupported s!"a place in {fl.show}"
    emit s!"store ptr {q}, ptr {p}, align 8"
  | .alloc, [size, align] =>
    -- (Zero, as the machines' is: `mem_alloc` says so.)
    let b ← fresh
    emit s!"{b} = call ptr @glo3_alloc_zeroed(i64 {← intAtom F size "i64"}, i64 {← intAtom F align "i64"})"
    storeAddr p l b
  | .allocUnset, [size, align] =>
    -- (Not zero: the program writes each byte before it reads it.)
    let b ← fresh
    emit s!"{b} = call ptr @glo3_alloc(i64 {← intAtom F size "i64"}, i64 {← intAtom F align "i64"})"
    storeAddr p l b
  | .reallocUnset, [a, size, align] =>
    let b ← fresh
    emit s!"{b} = call ptr @glo3_realloc_unset(ptr {← addrOf F a}, i64 {← intAtom F size "i64"}, i64 {← intAtom F align "i64"})"
    storeAddr p l b
  | .differ, [a, b, n] =>
    let r ← fresh
    emit s!"{r} = call i32 @memcmp(ptr {← addrOf F a}, ptr {← addrOf F b}, i64 {← intAtom F n "i64"})"
    let d ← fresh
    emit s!"{d} = icmp ne i32 {r}, 0"
    let x ← fresh
    emit s!"{x} = zext i1 {d} to i64"
    storeInt p l.lay x "i64"
  | .free, [a] => emit s!"call void @glo3_free(ptr {← addrOf F a})"
  | .offset, [.var q, n] =>
    -- (A pointer on from a pointer: what it reaches stays known to LLVM.)
    let b ← fresh
    emit s!"{b} = load ptr, ptr {← F.slot q}, align 8"
    let c ← fresh
    emit s!"{c} = getelementptr i8, ptr {b}, i64 {← intAtom F n "i64"}"
    emit s!"store ptr {c}, ptr {p}, align 8"
  | .realloc, [a, size, align] =>
    let b ← fresh
    emit s!"{b} = call ptr @glo3_realloc(ptr {← addrOf F a}, i64 {← intAtom F size "i64"}, i64 {← intAtom F align "i64"})"
    storeAddr p l b
  | .readBits, [a, .int w] =>
    let q ← addrOf F a
    let bits := w.natAbs
    let v ← fresh
    emit s!"{v} = load i{bits}, ptr {q}, align 1"
    let x ← fresh
    emit s!"{x} = {if w > 0 then "sext" else "zext"} i{bits} {v} to i128"
    storeInt p l.lay x "i128"
  | .writeBits, [a, .int w, v] =>
    let q ← addrOf F a
    let bits := w.natAbs
    let x ← intAtom F v "i128"
    let t ← fresh
    emit s!"{t} = trunc i128 {x} to i{bits}"
    emit s!"store i{bits} {t}, ptr {q}, align 1"
  | .copy, [to, src, n] =>
    emit s!"call void @llvm.memmove.p0.p0.i64(ptr align 1 {← addrOf F to}, ptr align 1 {← addrOf F src}, i64 {← intAtom F n "i64"}, i1 false)"
  | .staticAt, [.int i] => storeAddr p l s!"@static{i}"
  | .addressOf, [r, .int _] =>
    -- (A pointer: its one field the address.)
    let q ← refOf F r
    match l.lay with
    | .fields _ ((off, fl) :: _) =>
      if fl == .pointer || fl matches .int 8 _ then emit s!"store ptr {q}, ptr {← at_ p off}, align 8"
      else storeInt (← at_ p off) fl (← addrInt q) "i64"
    | _ => throw s!"an address laid out as {l.lay.show}"
  | op, _ => unsupported s!"memory operation {op.name}"

/-! ## C -/

/-- The C functions that take more after their first few (`...`), with how
many those are: what comes after is passed as C passes what such a function
takes (on the stack, on macOS on Apple silicon). -/
def variadic : List (String × Nat) := [
  ("open", 2), ("openat", 3), ("fcntl", 2), ("ioctl", 2), ("prctl", 1), ("ptrace", 1), ("syscall", 1),
  ("printf", 1), ("fprintf", 2), ("dprintf", 2), ("sprintf", 2), ("snprintf", 3),
  ("scanf", 1), ("fscanf", 2), ("sscanf", 2), ("execl", 2), ("execlp", 2), ("execle", 2), ("syslog", 2)]

/-- Where C keeps a struct of shape `s` (`Syntax.cShape`) by the x86-64
System V convention: in memory (none: more than sixteen bytes), or one
register for each eightbyte of it, `true` where that is a float one (it
holds floats and no whole number or address). -/
def cPieces (s : Nat) : Option (List Bool) :=
  let size := Syntax.cShapeSize s
  if size > 16 || size == 0 then none
  else some ((List.range ((size + 7) / 8)).map fun j =>
    Syntax.cShapeInts s / 2 ^ (8 * j) % 256 == 0 && Syntax.cShapeFloats s / 2 ^ (8 * j) % 256 != 0)

/-- The LLVM type of an eightbyte, and of a struct C keeps in registers. -/
def pieceTy (float : Bool) : String := if float then "double" else "i64"
def piecesTy : List Bool → String
  | [f] => pieceTy f
  | ps => "{" ++ ", ".intercalate (ps.map pieceTy) ++ "}"

/-- A struct of shape `s` in memory as C takes it, `[size x i8]`. -/
def cBytes (s : Nat) : String := s!"[{max (Syntax.cShapeSize s) 1} x i8]"

/-- A call of a C function (host operation 2): its name's characters up to
a 0, the width of what it gives (0 nothing, 1000 a double, 1001 a float,
`Syntax.cStructKind` a struct, else a whole number's bits, with a sign if
positive), in base four how each argument is taken (0 a whole number or an
address, 1 a double, 2 a float, 3 a struct: two values, its shape and the
address of its bytes), then, of a struct it gives, its shape and where it is
to be written, then the arguments; what it gives into slot `p` of layout
`l`. A struct goes where the x86-64 System V convention puts it: in
registers, an eightbyte in each, where it is sixteen bytes or fewer and
enough are left, else in memory (`byval`); one given in memory is written
where the caller says (`sret`). -/
def foreign (F : Frame) (args : List Atom) (p : String) (l : Laid) : E Unit := do
  let lits := args.map fun a => match a with
    | .int n => some n
    | .var v => F.consts[v]?
  let some end_ := lits.findIdx? (· == some 0) | unsupported "a C function whose name is not written"
  let name ← (lits.take end_).mapM fun c => match c with
    | some c => pure (Char.ofNat c.toNat)
    | none => unsupported "a C function whose name is not written"
  let name := String.ofList name
  let (some width, some classes) := (lits[end_ + 1]?.join, lits[end_ + 2]?.join)
    | unsupported "a C call whose types are not written"
  let constOf := fun (a : Atom) => match a with
    | .int n => some n
    | .var v => F.consts[v]?
  -- (An address given as a whole number, as a pointer.)
  let addrPtr := addrOf F
  let mut given := args.drop (end_ + 3)
  -- (A struct C gives: its shape, and where it is written.)
  let mut retShape : Option (Nat × String) := none
  if width == Syntax.cStructKind then
    match given with
    | s :: a :: rest =>
      let some sh := constOf s | unsupported "a struct C gives whose shape is not known when the program is built"
      retShape := some (sh.toNat, ← addrPtr a)
      given := rest
    | _ => unsupported "a C call whose types are not written"
  -- (A C function that takes more after its first few, `...`: what comes
  -- after those is passed as such, a float as a double.)
  let fixed := (variadic.find? (·.1 == name)).map (·.2)
  let mut cls := classes.toNat
  let mut tys : Array String := #[]
  let mut vals : Array String := #[]
  -- (The registers C's whole numbers and floats are passed in taken so far.)
  let mut ints := 0
  let mut floats := 0
  if let some (sh, q) := retShape then
    if (cPieces sh).isNone then
      let a := max (Syntax.cShapeAlign sh) 8
      tys := tys.push s!"ptr sret({cBytes sh}) align {a}"
      vals := vals.push s!"ptr sret({cBytes sh}) align {a} {q}"
      ints := 1
  let mut rest := given
  repeat
    let a :: more := rest | break
    let k := cls % 4
    cls := cls / 4
    rest := more
    let extra := match fixed with | some n => decide (n ≤ tys.size) | none => false
    if k == 3 then
      let adr :: more := more | unsupported "a C call whose struct is not given"
      rest := more
      let some sh := constOf a | unsupported "a struct given to C whose shape is not known when the program is built"
      let sh := sh.toNat
      let q ← addrPtr adr
      let fits := match cPieces sh with
        | some ps => decide (ints + (ps.filter (!·)).length ≤ 6 && floats + (ps.filter id).length ≤ 8)
        | none => false
      match cPieces sh, fits with
      | some ps, true =>
        for (f, j) in ps.zipIdx do
          let r ← fresh
          emit s!"{r} = load {pieceTy f}, ptr {← at_ q (8 * j)}, align 8"
          tys := tys.push (pieceTy f)
          vals := vals.push s!"{pieceTy f} {r}"
          if f then floats := floats + 1 else ints := ints + 1
      | _, _ =>
        let al := max (Syntax.cShapeAlign sh) 8
        tys := tys.push s!"ptr byval({cBytes sh}) align {al}"
        vals := vals.push s!"ptr byval({cBytes sh}) align {al} {q}"
    else if k == 0 then
      tys := tys.push "i64"
      vals := vals.push s!"i64 {← intAtom F a "i64"}"
      ints := ints + 1
    else if k == 1 then
      let d ← toF64 (← intAtom F a "i64")
      tys := tys.push "double"
      vals := vals.push s!"double {d}"
      floats := floats + 1
    else
      let w ← intAtom F a "i64"
      let t32 ← fresh
      emit s!"{t32} = trunc i64 {w} to i32"
      let f ← fresh
      emit s!"{f} = bitcast i32 {t32} to float"
      floats := floats + 1
      if extra then
        let d ← fresh
        emit s!"{d} = fpext float {f} to double"
        tys := tys.push "double"
        vals := vals.push s!"double {d}"
      else
        tys := tys.push "float"
        vals := vals.push s!"float {f}"
  let rt := match retShape with
    | some (sh, _) => ((cPieces sh).map piecesTy).getD "void"
    | none => if width == 0 then "void" else if width == 1000 then "double" else if width == 1001 then "float" else "i64"
  let params := match fixed with
    | some n => ", ".intercalate (tys.toList.take n ++ ["..."])
    | none => ", ".intercalate tys.toList
  -- (How a call names it: a variadic one with its type.)
  let callee := match fixed with
    | some _ => s!"{rt} ({params}) @{name}"
    | none => s!"{rt} @{name}"
  -- (Declared as this call takes it; a name is declared once.)
  let decl := s!"declare {rt} @{name}({params})"
  modify fun st => if st.cdecls.any (·.startsWith s!"declare {rt} @{name}(") || st.cdecls.contains decl then st
    else { st with cdecls := st.cdecls.push decl }
  -- (What was written here comes before what C writes, and C's before what
  -- is written here next.)
  emit "call void @glo3_flush()"
  let args := ", ".intercalate vals.toList
  if rt == "void" then
    emit s!"call {callee}({args})"
  else if let some (sh, q) := retShape then
    -- (Each eightbyte from its register to its place.)
    let r ← fresh
    emit s!"{r} = call {callee}({args})"
    let ps := ((cPieces sh).getD [])
    for (f, j) in ps.zipIdx do
      let v ← if ps.length == 1 then pure r else do
        let v ← fresh
        emit s!"{v} = extractvalue {rt} {r}, {j}"
        pure v
      emit s!"store {pieceTy f} {v}, ptr {← at_ q (8 * j)}, align 8"
  else
    let r ← fresh
    emit s!"{r} = call {callee}({args})"
    let v ← match rt with
      | "double" => ofF64 r
      | "float" => do
        let i ← fresh
        emit s!"{i} = bitcast float {r} to i32"
        let z ← fresh
        emit s!"{z} = zext i32 {i} to i64"
        pure z
      | _ =>
        let bits := width.natAbs
        if bits ≥ 64 || bits == 0 then pure r
        else do
          let t ← fresh
          emit s!"{t} = trunc i64 {r} to i{bits}"
          let x ← fresh
          emit s!"{x} = {if width > 0 then "sext" else "zext"} i{bits} {t} to i64"
          pure x
    if let .int _ _ := l.lay then
      storeInt p l.lay v "i64"
  emit "call i32 @fflush(ptr null)"

/-- A callable's captures `env` given up (`closure` says where they are):
nothing where there are none or they are in a slot of a frame, which their
address says; else the runtime looks at the word before them
(`glo3_give_up`): a fiber's cleanups run where it is a resumption (only in
a program that has any, `fibers`), unwinding on where they leave for a
scope outside; freed where they are a block of the heap (and only that
asked, `glo3_env_release`, in a program with no resumption). -/
def releaseEnv (env : String) (fibers : Bool) : E Unit := do
  let given ← freshLabel "given"
  let done ← freshLabel "released"
  -- (At a multiple of 16, none among them: a slot of a frame.)
  let a ← fresh
  emit s!"{a} = ptrtoint ptr {env} to i64"
  let b ← fresh
  emit s!"{b} = and i64 {a}, 8"
  let inFrame ← fresh
  emit s!"{inFrame} = icmp eq i64 {b}, 0"
  emit s!"br i1 {inFrame}, label %{done}, label %{given}"
  label given
  if fibers then
    let u ← fresh
    emit s!"{u} = call i1 @glo3_give_up(ptr {env})"
    unwindIf u
  else
    emit s!"call i1 @glo3_env_release(ptr {env})"
  emit s!"br label %{done}"
  label done

/-- Whether a term asks the host for operation `id`. -/
partial def asks (id : Nat) : Tm → Bool
  | .host h _ b => h == id || asks id b
  | .let_ _ b | .call _ _ b | .mem _ _ b | .perform _ _ b | .label _ b | .guard _ _ b
  | .handle _ _ _ _ b | .cancel _ b | .cell _ _ b | .cellL _ _ _ b | .lend _ _ _ _ _ b => asks id b
  | _ => false

/-! ## A clause's computation -/

/-- A slot of the frame, made at its entry, for captures of `size` bytes at
alignment `align` (`capsOf`): at a multiple of 16, or, of an alignment
above 8, 8 past a multiple of it after a word 0 (`closure`). -/
def capsSlot (size align : Nat) : E String := do
  let env ← fresh "caps"
  let entry ← if align ≤ 8 then pure #[s!"  {env} = alloca [{max size 1} x i8], align 16"] else do
    let block ← fresh "capsb"
    pure #[s!"  {block} = alloca [{8 + max size 1} x i8], align {align}",
           s!"  {env} = getelementptr inbounds i8, ptr {block}, i64 8",
           s!"  store i64 0, ptr {block}, align 8"]
  modify fun st => { st with entry := st.entry ++ entry }
  pure env

/-- A closure of `fn` with `caps`, made as local `n`: its captures' block,
or slot where it does not outlive the frame. Where they are is told by
their address and the word before them (`releaseEnv`, the runtime's
`glo3_env_release`): at a multiple of 16, in a slot (`capsSlot`); else 8
past one, the word before them 0 in a slot, 1 of a fiber (a resumption's),
and in a block of the heap how far before them it starts
(`glo3_env_alloc`). The address alone is what LLVM can tell of a slot
without following memory: where a callable is given up, a slot is known to
be no block, and its address goes nowhere for that; and a slot is as a
value's, nothing before or after it. -/
def closure (P : Prog) (F : Frame) (n fn : Nat) (caps : List Atom) : E String := do
  if caps.isEmpty then return "null"
  let ls ← match (P.sigs[fn]?).join with
    | some s => pure s.caps
    | none => (argLays F caps).map (·.toArray)
  let (fields, size, align) := capsOf ls
  let env ← if F.outlive.contains n then do
      let env ← fresh "env"
      emit s!"{env} = call ptr @glo3_env_alloc(i64 {max size 1}, i64 {align})"
      pure env
    else do
      let env ← capsSlot size align
      modify fun st => { st with stackEnvs := st.stackEnvs.insert env }
      pure env
  for ((off, l), a) in fields.zip caps do
    put F (← at_ env off) l a
  pure env

/-- Give back the operand `a` as the function's result (of layout `ret`,
into `out` where it is an aggregate), not unwinding. -/
def giveBack (F : Frame) (ret : Laid) (out : String) (a : Atom) : E Unit := do
  match scalarTy ret.lay with
  | some ty =>
    let v ← match a with
      | .int k => pure (if ty == "ptr" then s!"inttoptr (i64 {k} to ptr)" else s!"{k}")
      | .var i => do
        let r ← fresh
        emit s!"{r} = load {ty}, ptr {← F.slot i}, align {alignOf ty}"
        pure r
    let r1 ← fresh
    emit s!"{r1} = insertvalue {retTy ret} poison, i1 false, 0"
    let r2 ← fresh
    emit s!"{r2} = insertvalue {retTy ret} {r1}, {ty} {v}, 1"
    emit s!"ret {retTy ret} {r2}"
  | none =>
    if sret ret then
      match a with
      | .var i => copyBytes out (← F.slot i) ret.size ret.align
      | .int _ => throw "a number given as an aggregate"
    emit "ret i1 false"

/-- A slot of the frame, made at its entry. -/
def entrySlot (l : Laid) (pre : String := "tmp") : E String := do
  let s ← fresh pre
  modify fun st => { st with entry := st.entry.push s!"  {s} = alloca [{max l.size 1} x i8], align {max l.align 1}" }
  pure s

/-- A call's raw result `raw` (of the callee's layout `r`) into slot `p` of
layout `l`: unwinding goes on unwinding; one that gives nothing does not
come back. Whether the computation goes on. -/
def settleCall (r : Laid) (raw p : String) (l : Laid) : E Bool := do
  unwindIf (← statusOf r raw)
  if isNothing r || isNothing l then
    emit "unreachable"
    return false
  if let some v ← valueOf r raw then storeGiven p l v
  pure true

/-- What a call of `f` gives, where its layout is known; else `res`. -/
def gives (P : Prog) (F : Frame) (f : Atom) (res : Laid) : Laid := givesOf P F f res

/-- A module-level definition a clause asks for (a label's function, a
table of operations). -/
def define (lines : Array String) : E Unit :=
  modify fun st => { st with extra := st.extra ++ lines ++ #[""] }

/-- The handler run in place whose record is at `r` (`handled`)
uninstalled: the one installed before it is the innermost again. -/
def uninstall (r : String) : E Unit := do
  let prev ← fresh
  emit s!"{prev} = load ptr, ptr {r}, align 8"
  emit s!"store ptr {prev}, ptr @glo3_handlers, align 8"

/-- Whether local `j` is read anywhere in a term. -/
partial def tmUses (j : Nat) : Tm → Bool
  | .ret a => at_ a
  | .let_ rhs b => rhsUses rhs || tmUses j b
  | .call f as b | .perform _ (f :: as) b => at_ f || as.any at_ || tmUses j b
  | .perform _ [] b => tmUses j b
  | .tail f as => at_ f || as.any at_
  | .handle _ _ cs th b => cs.any at_ || at_ th || tmUses j b
  | .raise _ as => as.any at_
  | .label th b | .cancel th b => at_ th || tmUses j b
  | .handleTail _ _ cs th => cs.any at_ || at_ th
  | .labelTail th => at_ th
  | .guard c th b | .cell c th b | .cellL _ c th b => at_ c || at_ th || tmUses j b
  | .guardTail c th | .cellTail c th | .cellTailL _ c th => at_ c || at_ th
  | .lend _ r th pre post b => at_ r || at_ th || pre.any at_ || post.any at_ || tmUses j b
  | .mem _ as b | .host _ as b => as.any at_ || tmUses j b
  | .case as cs b => as.any at_ || cs.any (tmUses j ·.body) || tmUses j b
  | .caseTail as cs => as.any at_ || cs.any (tmUses j ·.body)
  | .repeat _ _ cs b => cs.any at_ || tmUses j b
where
  at_ : Atom → Bool
    | .var i => i == j
    | .int _ => false
  rhsUses : Rhs → Bool
    | .atom a => at_ a
    | .prim _ as | .construct _ as | .closure _ as => as.any at_
    | .place pl => pl.var == j

/-- An arm's body whose resumption `k` (its last parameter) is resumed once,
in its last place, on every way it gives a value, and read nowhere else (the
elaborator's `op(x) => value`, and `op(x, k) => .. k(value)`), with that
last call made a giving back of what it resumes with: the arm run in place
of its operation's performing (`handled`). None where it is not so: it gives
the handler's value instead, or keeps or gives up its resumption. -/
partial def resumedLast (k : Nat) (t : Tm) : Option Tm :=
  let step := fun (mk : Tm → Tm) (b : Tm) =>
    if tmUses k (mk (.ret (.int 0))) then none else (resumedLast k b).map mk
  match t with
  | .tail (.var c) [a] => if c == k && !tmUses k (.ret a) then some (.ret a) else none
  | .raise .. => if tmUses k t then none else some t
  | .let_ r b => step (.let_ r) b
  | .call f as b => step (.call f as) b
  | .perform o as b => step (.perform o as) b
  | .handle r ops cs th b => step (.handle r ops cs th) b
  | .label th b => step (.label th) b
  | .guard c th b => step (.guard c th) b
  | .cancel a b => step (.cancel a) b
  | .cell i th b => step (.cell i th) b
  | .cellL l i th b => step (.cellL l i th) b
  | .lend u r th pre post b => step (.lend u r th pre post) b
  | .mem op as b => step (.mem op as) b
  | .host id as b => step (.host id as) b
  | _ => none

/-- How big a term is: its nodes. -/
def tmSize : Tm → Nat
  | .let_ _ b | .call _ _ b | .host _ _ b | .mem _ _ b | .perform _ _ b | .handle _ _ _ _ b | .label _ b
  | .guard _ _ b | .cancel _ b | .cell _ _ b | .cellL _ _ _ b | .lend _ _ _ _ _ b => 1 + tmSize b
  | _ => 1

/-- The functions that make a closure of themselves: each a loop, or one
round of recursion. -/
def selfNamed (p : Core.Program) : Std.HashSet Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  for (F, fi) in p.fns.toList.zipIdx do
    if F.clauses.any (fun c => (namedAt.go {} c.body).contains fi) then out := out.insert fi
  pure out


/-- Whether function `g` names `root`, itself or through a block named
once in it, so many deep. -/
partial def namesThrough (P : Prog) (root g : Nat) : Nat → Bool
  | 0 => false
  | d + 1 => match P.fns[g]? with
    | some G => G.clauses.any fun c =>
      let named := namedAt.go {} c.body
      named.contains root || named.fold (fun b h _ => b || (P.once.contains h && namesThrough P root h d)) false
    | none => false

/-- How big a function is: its clauses' terms. -/
def fnSize (F : Fn) : Nat := F.clauses.foldl (fun n c => n + tmSize c.body) 0


/-- Where a pattern tests a constructor: the steps to each. -/
partial def ctorNodes (path : List Step) : Pat → List (List Step)
  | .ctor tag ps => path :: (ps.zipIdx.map fun (q, k) => ctorNodes (path ++ [(some tag, k)]) q).flatten
  | _ => []

/-- What a clause's patterns take apart that is in a box of its own (a value
of a type that holds itself, `Lay.boxed`), freed once what they bind is
copied out: the clause owns what it is given (the checker lets a value of
such a type be used once, and not be copied out through a reference), and
having taken it apart keeps nothing of the box. Not where the body reads
the argument whole. In a function being written (`St.reusing`), each is
kept in a slot of its own instead, for a value of a box of the same size
the activation builds after (`build`), and freed as it ends where none
did (`freeReused`). -/
def freeTaken (P : Prog) (F : Frame) (c : Clause) : E Unit := do
  let mut boxes : Array (String × Lay) := #[]
  for (q, j) in c.pats.zipIdx do
    if tmUses j c.body then continue
    for path in ctorNodes [] q do
      let (p, l) ← follow P (← F.slot j) (← F.lay j).lay path
      if let .boxed _ := l then
        let b ← fresh
        emit s!"{b} = load ptr, ptr {p}, align 8"
        boxes := boxes.push (b, l)
  for (b, l) in boxes do
    match (← get).reusing, l with
    | true, .boxed k =>
      let inner ← boxLaid P k
      let slot ← fresh "taken"
      modify fun st => { st with entry := st.entry ++ #[s!"  {slot} = alloca ptr, align 8", s!"  store ptr null, ptr {slot}, align 8"],
                                 reuse := st.reuse.push (max inner.size 1, inner.align, slot, 0) }
      emit s!"store ptr {b}, ptr {slot}, align 8"
    | _, _ => emit s!"call void @glo3_free(ptr {b})"

/-- A clause written, its slots of blocks taken apart (`reuse` from `had`
on) off the way of the clauses after it (`St.reuseGone`). -/
def clauseDone (had : Nat) : E Unit :=
  modify fun st => { st with reuseGone := (List.range' had (st.reuse.size - had)).foldl (·.insert ·) st.reuseGone }

/-- A function's lines with what is left in its slots of blocks taken apart
(`St.reuse`) freed, and the slots emptied, before each way out of the
activation (a return, a call in its last place) and each way back to its
start (`br label %top`, but the entry's). -/
def freeReused (slots : Array String) (lines : Array String) : Array String := Id.run do
  if slots.isEmpty then return lines
  let mut out : Array String := #[]
  let mut n := 0
  let mut entered := false
  for (line, i) in lines.zipIdx do
    let tailCall := (line.splitOn " = tail call ").length > 1
    let afterTail := i > 0 && (lines[i - 1]!.splitOn " = tail call ").length > 1
    let back := line.startsWith "  br label %top"
    let leaves := tailCall || (line.startsWith "  ret " && !afterTail) || (back && entered)
    if back then entered := true
    if leaves then
      for s in slots do
        out := out ++ #[s!"  %spare{n} = load ptr, ptr {s}, align 8", s!"  call void @glo3_free(ptr %spare{n})",
          s!"  store ptr null, ptr {s}, align 8"]
        n := n + 1
    out := out.push line
  pure out

/-- The computation of a clause, its locals from `n` on. `ret` is what the
function gives, into `out` where it is an aggregate. (For the debugger:
the local the form before made declared, where the source names it, and
what is written said to be of this form's statement.) -/
partial def tm (P : Prog) (F : Frame) (n : Nat) (ret : Laid) (out : String) (t : Tm) : E Unit := do
  unless F.spots.at_.isEmpty do
    if n > F.base then Debug.declare P F (n - 1)
    Debug.spotAt F n
  match t with
  | .ret a => match F.leave with
    | some (join, slot) => do
      unless isNothing ret do put F slot ret a
      emit s!"br label %{join}"
    | none => giveBack F ret out a
  | .let_ rhs body => do
    let p ← F.slot n
    let l ← F.lay n
    let mut F := F
    match rhs with
    | .atom (.int k) | .prim (.conv _ _) [.int k] | .prim (.cast _ _) [.int k] => F := { F with consts := F.consts.insert n k }
    | _ => pure ()
    match rhs with
    | .atom a => put F p l a
    | .prim (.fixed k) args => fixedOp F k args p l
    | .prim pr args =>
      let (v, ty) ← prim F pr args
      storeInt p l.lay v ty
    | .construct tag args => build P F p l.lay tag args
    | .place pl =>
      let (q, _) ← follow P (← F.slot pl.var) (← F.lay pl.var).lay (steps pl.path)
      copyBytes p q l.size l.align
    | .closure fn caps =>
      let env ← closure P F n fn caps
      -- (Of captures whose code is known: a copy that knows it.)
      let known := knownSpec F (P.arity fn) caps
      let k ← internKey fn (known ++ (← handlerSpecFor P fn known))
      emit s!"store ptr {← keyName k}, ptr {p}, align 8"
      emit s!"store ptr {env}, ptr {← at_ p 8}, align 8"
      F := { F with known := F.known.insert n (fn, env), keyOf := F.keyOf.insert n k }
    tm P F (n + 1) ret out body
  | .call f args body => do
    if ← consCall F n f args body then return
    let p ← F.slot n
    let l ← F.lay n
    -- (A call whose value is what this gives: written in place, what it
    -- gives is given on as it is.)
    let retLike := match body with
      | .ret (.var m) => m == n && (F.leave.isNone || F.retLike)
      | _ => false
    let raw ← match ← inlined F f args l p retLike with
      | some raw => pure raw
      | none => call P F f args l p false
    -- (A call of a function that gives a number written out, a constant
    -- worked out at compile time: the number, as a C call's kinds are read,
    -- `T::c_shape()`.)
    let F := match f, args with
      | .var c, [] => match (F.known[c]?).bind fun (g, _) => P.fns[g]? with
        | some { clauses := [{ body := .ret (.int k), .. }] } => { F with consts := F.consts.insert n k }
        | _ => F
      | _, _ => F
    if ← settleCall (gives P F f l) raw p l then tm P F (n + 1) ret out body
  | .tail f args => do
    match F.leave with
    | some (join, slot) => do
      -- (In a function written in place, the last call is a call.)
      if F.retLike then
        if ← selfCall F f args then return
      let raw ← match ← inlined F f args ret slot F.retLike with
        | some raw => pure raw
        | none => call P F f args ret slot false
      if ← settleCall (gives P F f ret) raw slot ret then emit s!"br label %{join}"
    | none => do
      match ← inlinable F f args with
      | some (g, k, env) =>
        if ((P.sigs[g]?).join.map (·.ret)) == some ret then
          -- (Written in place, in this one's: what it gives is what this
          -- gives, and what it calls last is in this activation's place.)
          inlineBody F g k env args ret out none
          return
      | none => pure ()
      if ← selfCall F f args then return
      -- (What it gives, unwinding or not, is what this gives.)
      let raw ← call P F f args ret out true
      emit s!"ret {retTy ret} {raw}"
  | .lend _ r thunk pre post body => do
    let p ← F.slot n
    let l ← F.lay n
    let raw ← call P F thunk (pre ++ [r] ++ post) l p false
    if ← settleCall (gives P F thunk l) raw p l then tm P F (n + 1) ret out body
  | .host id args body => do
    let p ← F.slot n
    let l ← F.lay n
    match id, args with
    | 0, [.var i] =>
      let d ← descOf P.boxIx (← F.lay i).lay
      emit s!"call void @glo3_write(ptr {← F.slot i}, ptr {d})"
    | 0, [.int k] =>
      let il : Laid := ⟨.int 8 true, 8, 8⟩
      let q ← entrySlot il
      storeInt q il.lay s!"{k}" "i64"
      emit s!"call void @glo3_write(ptr {q}, ptr {← descOf P.boxIx il.lay})"
    | 1, [] => emit s!"call void @glo3_read(ptr {p})"
    | 2, args => foreign F args p l
    | 14, [a] => put F p l a
    | 21, [a] => emit s!"call void @glo3_char(i64 {← intAtom F a "i64"})"
    | 22, [] => emit "call void @glo3_line()"
    | 5, [.var f, .int n] =>
      match (F.known[f]?).bind fun (g, _) => P.bridges[g]? with
      | some sym =>
        -- (Of an `extern "C" fn`: its bridge, which C calls as its
        -- signature says.)
        let a ← fresh
        emit s!"{a} = ptrtoint ptr @\"{sym}\" to i64"
        storeInt p l.lay a "i64"
      | none =>
        -- (Code C calls, written when the program runs, `glo3_callback`: the
        -- callable called through the adapter for its arity.)
        let s ← F.slot f
        let code ← fresh
        emit s!"{code} = load ptr, ptr {s}, align 8"
        let env ← loadEnv s
        let a ← fresh
        emit s!"{a} = call i64 @glo3_callback(ptr @glo3_adapt{n}, ptr {code}, ptr {env})"
        storeInt p l.lay a "i64"
    | 6, [v, _] =>
      let (q, size) ← heldAt F v
      let c ← fresh
      emit s!"{c} = call i64 @glo3_heap_new(ptr {q}, i64 {size})"
      storeInt p l.lay c "i64"
    | 7, [cell, _] => emit s!"call void @glo3_heap_take(i64 {← intAtom F cell "i64"}, ptr {p}, i64 {l.size})"
    | 8, [cell, v, _] =>
      let (q, size) ← heldAt F v
      emit s!"call void @glo3_heap_put(i64 {← intAtom F cell "i64"}, ptr {q}, i64 {size})"
    | 10, [] => emit "call void @glo3_heap_coming()"
    | 9, [.var f, i] =>
      -- (Character `i` of the name of the function a callable is of, by its
      -- code, `@glo3_fn_name_at`; the callable back.)
      match l.lay with
      | .fields _ [(o0, cl), (o1, _)] =>
        let s ← F.slot f
        let code ← fresh
        emit s!"{code} = load ptr, ptr {s}, align 8"
        let c ← fresh
        emit s!"{c} = call i64 @glo3_fn_name_at(ptr {code}, i64 {← intAtom F i "i64"})"
        storeInt (← at_ p o0) cl c "i64"
        copyBytes (← at_ p o1) s (← F.lay f).size
      | _ => throw s!"a function's name laid out as {l.lay.show}"
    | _, _ => unsupported s!"host operation {id}"
    tm P F (n + 1) ret out body
  | .mem op args body => do
    memOp P F op args (← F.slot n) (← F.lay n)
    -- (A closure read through a reference to one of a known copy: of it.)
    let mut F := F
    if let (.loadL _, [.var r]) := (op, args) then
      if let some k := F.refKeyOf[r]? then
        if let (some (fn, _), .callable) := ((← get).keys[k]?, (← F.lay n).lay) then
          let env ← loadEnv (← F.slot n)
          F := { F with known := F.known.insert n (fn, env), keyOf := F.keyOf.insert n k }
    tm P F (n + 1) ret out body
  | .cellL cl init thunk body => do
    let p ← F.slot n
    let l ← F.lay n
    if ← intoSlot (fun dest dl => cellCall F cl init thunk dest dl) p l then tm P F (n + 1) ret out body
  | .cellTailL cl init thunk => tailScoped (fun dest dl => cellCall F cl init thunk dest dl)
  | .label thunk body => do
    let p ← F.slot n
    let l ← F.lay n
    if ← labelScope F thunk p l then tm P F (n + 1) ret out body
  | .labelTail thunk => tailScoped (fun dest dl => labelScope F thunk dest dl)
  | .guard cleanup thunk body => do
    let p ← F.slot n
    let l ← F.lay n
    if ← guarded F cleanup thunk p l then tm P F (n + 1) ret out body
  | .guardTail cleanup thunk => tailScoped (fun dest dl => guarded F cleanup thunk dest dl)
  | .handle hret ops caps thunk body => do
    let p ← F.slot n
    let l ← F.lay n
    if ← handled F hret ops caps thunk p l none then tm P F (n + 1) ret out body
  | .handleTail hret ops caps thunk => do
    match F.leave with
    | some (join, slot) => do
      if ← handled F hret ops caps thunk slot ret none then emit s!"br label %{join}"
    | none => do
      -- (The completion, or the arm, is this activation's last call.)
      let p ← entrySlot ret
      let _ ← handled F hret ops caps thunk p ret (some out)
  | .raise op args => do
    -- (Raised in the thunk of a handler of it written here: straight to its
    -- arm, its arguments in the arm's slot; the handlers run in place it
    -- passes, its own too, uninstalled: the outermost's before is the
    -- innermost there.)
    let rec nearest (past : Option String) : List (Option (List (Nat × String × String × List (Nat × Laid)) × Option (String × String × List (Nat × Nat))))
        → Option (String × String × List (Nat × Laid) × Option String)
      | [] => none
      | none :: _ => none
      | some (hs, r) :: rest =>
        let past := (r.map (·.1)).orElse fun _ => past
        match hs.find? (·.1 == op) with
        | some (_, lbl, slot, fs) => some (lbl, slot, fs, past)
        | none => nearest past rest
    if let some (lbl, slot, fs, past) := nearest none (← get).statics then
      for ((off, fl), a) in fs.zip args do
        if fl.size > 0 then put F (← at_ slot off) fl a
      if let some r := past then uninstall r
      emit s!"br label %{lbl}"
      return
    -- The operation's arguments, as a tuple, for the arm that serves it.
    let ls ← argLays F args
    let (fields, size, align) := tupleOf ls.toArray
    -- (Of nothing: no block. The arm reads none of it.)
    let pay ← if size == 0 then pure "null" else do
      let pay ← fresh
      emit s!"{pay} = call ptr @glo3_alloc(i64 {size}, i64 {align})"
      pure pay
    for ((off, fl), a) in fields.zip args do
      if fl.size > 0 then put F (← at_ pay off) fl a
    emit s!"call void @glo3_raise(i64 {op}, ptr {pay})"
    emit s!"br label %{(← get).unwindTo}"
  | .perform op args body => do
    let p ← F.slot n
    let l ← F.lay n
    -- (Performed in the thunk of a handler run in place written here, the
    -- nearest of it: its arm called, known, as from there; where it
    -- performs nothing and calls nothing that may (`P.quiet`), with
    -- nothing to say so.)
    let rec served : List (Option (List (Nat × String × String × List (Nat × Laid)) × Option (String × String × List (Nat × Nat))))
        → Option (String × String × Nat)
      | [] => none
      | none :: _ => none
      | some (_, some (r, env, ds)) :: rest => match ds.lookup op with
        | some g => some (r, env, g)
        | none => served rest
      | some (_, none) :: rest => served rest
    if let some (r, env, g) := served (← get).statics then
      let quiet := P.quiet.contains g
      let top ← if quiet then pure "" else do
        let top ← fresh "top"
        emit s!"{top} = load ptr, ptr @glo3_handlers, align 8"
        uninstall r
        pure top
      let raw ← callCode P (some g) s!"@f{g}" env []
        (fun ps => do pure ((← (ps.zip args).mapM fun (pl, a) => arg F pl a) ++ ["{ptr, ptr} zeroinitializer"])) l p false true
      unless quiet do emit s!"store ptr {top}, ptr @glo3_handlers, align 8"
      let s ← statusOf l raw
      let unw ← freshLabel "armunwound"
      let gave ← freshLabel "armgave"
      emit s!"br i1 {s}, label %{unw}, label %{gave}"
      label unw
      let scope ← fresh
      emit s!"{scope} = load i64, ptr {← at_ r 24}, align 8"
      emit s!"call void @glo3_arm_left(i64 {scope})"
      emit s!"br label %{(← get).unwindTo}"
      label gave
      if let some v ← valueOf l raw then storeGiven p l v
      return ← tm P F (n + 1) ret out body
    let next ← freshLabel "resumed"
    if let some takes := P.directTakes[op]? then
      -- (Served by the nearest handler: where that is one run in place, on
      -- this stack (`@glo3_near`) or another's (`glo3_far`), its arm is
      -- called here, as from there; else it is a fiber's, below.)
      let top ← fresh "top"
      emit s!"{top} = load ptr, ptr @glo3_handlers, align 8"
      let found ← fresh
      emit s!"{found} = call fastcc \{ptr, ptr} @glo3_near(ptr {top}, i64 {op})"
      let rec1 ← fresh
      emit s!"{rec1} = extractvalue \{ptr, ptr} {found}, 0"
      let code1 ← fresh
      emit s!"{code1} = extractvalue \{ptr, ptr} {found}, 1"
      let here ← fresh
      emit s!"{here} = icmp ne ptr {rec1}, null"
      let near ← freshLabel "near"
      let far ← freshLabel "far"
      let farHit ← freshLabel "farhit"
      let fiber ← freshLabel "fiber"
      let armL ← freshLabel "arm"
      emit s!"br i1 {here}, label %{near}, label %{far}"
      label near
      uninstall rec1
      emit s!"br label %{armL}"
      label far
      let save ← entrySlot ⟨.nothing, 40, 8⟩ "far"
      let rec2 ← fresh
      emit s!"{rec2} = call ptr @glo3_far(i64 {op}, ptr {save})"
      let there ← fresh
      emit s!"{there} = icmp ne ptr {rec2}, null"
      emit s!"br i1 {there}, label %{farHit}, label %{fiber}"
      label farHit
      let code2 ← fresh
      emit s!"{code2} = load ptr, ptr {← at_ save 32}, align 8"
      emit s!"br label %{armL}"
      label armL
      let rec_ ← fresh "handler"
      emit s!"{rec_} = phi ptr [{rec1}, %{near}], [{rec2}, %{farHit}]"
      let code ← fresh
      emit s!"{code} = phi ptr [{code1}, %{near}], [{code2}, %{farHit}]"
      let isFar ← fresh
      emit s!"{isFar} = phi i1 [false, %{near}], [true, %{farHit}]"
      let caps ← fresh
      emit s!"{caps} = load ptr, ptr {← at_ rec_ 16}, align 8"
      -- (The arm's resumption is none: it gives what it resumes with.)
      let raw ← callCode P none code caps (takes.toList ++ [⟨.callable, 16, 8⟩])
        (fun ps => do pure ((← (ps.zip args).mapM fun (pl, a) => arg F pl a) ++ ["{ptr, ptr} zeroinitializer"])) l p false true
      let back ← freshLabel "back"
      let restore ← freshLabel "restore"
      let after ← freshLabel "served"
      emit s!"br i1 {isFar}, label %{back}, label %{restore}"
      label back
      emit s!"call void @glo3_far_back(ptr {save})"
      emit s!"br label %{after}"
      label restore
      emit s!"store ptr {top}, ptr @glo3_handlers, align 8"
      emit s!"br label %{after}"
      label after
      let s ← statusOf l raw
      let unw ← freshLabel "armunwound"
      let gave ← freshLabel "armgave"
      emit s!"br i1 {s}, label %{unw}, label %{gave}"
      -- (The arm left without resuming: what it interrupted is let go to its
      -- handler, its cleanups not run, as a resumption no one resumes or
      -- cancels is; an operation it raised goes to that handler's scope
      -- first, past the handlers between: they are not around the arm.)
      label unw
      let scope ← fresh
      emit s!"{scope} = load i64, ptr {← at_ rec_ 24}, align 8"
      emit s!"call void @glo3_arm_left(i64 {scope})"
      emit s!"br label %{(← get).unwindTo}"
      label gave
      if let some v ← valueOf l raw then storeGiven p l v
      emit s!"br label %{next}"
      label fiber
    -- (Its arguments in a block of this frame, the fiber suspended for its
    -- handler, which reads them before it resumes; what it is resumed
    -- with written over them (`@resume`): the frame is there until then.
    -- None: it is cancelled, and unwinds.)
    let ls ← argLays F args
    let (fields, size, align) := tupleOf ls.toArray
    let pay ← entrySlot ⟨.nothing, max (max size l.size) 1, max (max align l.align) 1⟩ "pay"
    for ((off, fl), a) in fields.zip args do
      if fl.size > 0 then put F (← at_ pay off) fl a
    let r ← fresh
    emit s!"{r} = call ptr @glo3_perform(i64 {op}, ptr {pay})"
    let gone ← fresh
    emit s!"{gone} = icmp eq ptr {r}, null"
    unwindIf gone
    copyBytes p r l.size l.align
    emit s!"br label %{next}"
    label next
    tm P F (n + 1) ret out body
  | .cancel k body => do
    -- Giving up a callable: what a closure of a function that says how it
    -- is destroyed captured is given to that function (`Program.drops`).
    match k with
    | .var c =>
      match F.known[c]? with
      | some (fn, env) =>
        if let some d := P.drops.lookup fn then
          let caps := ((P.sigs[fn]?).join.map (·.caps)).getD #[]
          let (cf, _, _) := capsOf caps
          let u : Laid := ⟨.fields 0 [], 0, 1⟩
          let unit ← entrySlot u
          let raw ← callCode P (some d) s!"@f{d}" "null" caps.toList (fun ps => (ps.zip cf).mapM fun (pl, (off, _)) => do
              let q ← at_ env off
              match scalarTy pl.lay with
              | some ty =>
                let x ← fresh
                emit s!"{x} = load {ty}, ptr {q}, align {alignOf ty}"
                pure s!"{ty} {x}"
              | none => pure s!"ptr {q}") u unit false false
          unwindIf (← statusOf (((P.sigs[d]?).join.map (·.ret)).getD u) raw)
        -- (And its captures freed, where they are in a block of the heap:
        -- one made here that outlives the frame, or one given, which the
        -- word before them tells.)
        if env != "null" && !(← get).stackEnvs.contains env then
          releaseEnv env false
      | none =>
        if F.resumptions.contains c || P.drops.isEmpty then
          -- (A resumption given up: its fiber's cleanups run. Of another
          -- callable, its captures freed where they are a block of the
          -- heap.)
          releaseEnv (← loadEnv (← F.slot c)) !P.effects.resumedAt.isEmpty
        else
          -- (Not known here: told by its code, `@glo3_drop_callable`.)
          let s ← F.slot c
          let code ← fresh
          emit s!"{code} = load ptr, ptr {s}, align 8"
          let u ← fresh
          emit s!"{u} = call fastcc i1 @glo3_drop_callable(ptr {code}, ptr {← loadEnv s})"
          unwindIf u
    | .int _ => pure ()
    tm P F (n + 1) ret out body
  | .cell .. | .cellTail .. => unsupported "a cell not laid out"
  | .case .. | .caseTail .. | .repeat .. => unsupported "a block (made for the machines only)"
where
  /-- A scope's value into slot `p`: whether the computation goes on. -/
  intoSlot (body : String → Laid → E Bool) (p : String) (l : Laid) : E Bool := body p l
  /-- The known function a call of `f` with `args` runs, where it is
  small enough to write in place of the call and is not being written
  already: it, the copy of it, and its captures. -/
  inlinable (F : Frame) (f : Atom) (args : List Atom) : E (Option (Nat × Nat × String)) := do
    let .var c := f | return none
    let some (g, env) := F.known[c]? | return none
    let keys := (← get).keys
    let own := match F.keyOf[c]? with
      | some k => ((keys[k]?).map (·.2)).getD []
      | none => []
    unless ← smallFn g (own ++ knownSpec F 0 args) do return none
    let some s := (P.sigs[g]?).join | return none
    if s.params.size != args.length then return none
    if s.caps.size > 0 && env == "null" then return none
    -- (Each argument as the callee takes it, a local of the same layout.)
    for (a, l) in args.zip s.params.toList do
      match a with
      | .var v => if (← F.lay v) != l then return none
      | .int _ => if (scalarTy l.lay).isNone then return none
    let k ← match ← calledKey P F f args with
      | some k => pure k
      | none => internKey g []
    -- (A copy that knows the innermost handler's arms, written where they
    -- are not known so: called, its entry looks.)
    let hs := ((((← get).keys[k]?).map (·.2)).getD []).filter (·.1 ≥ handlerBase)
    unless hs.isEmpty do
      if (← handlerSpec P g true) != hs then return none
    pure (some (g, k, env))
  /-- A call written in place, where it can be (`inlinable`): its raw
  result, as the call's would be. -/
  inlined (F : Frame) (f : Atom) (args : List Atom) (l : Laid) (p : String) (retLike : Bool := false) : E (Option String) := do
    let some (g, k, env) ← inlinable F f args | return none
    let some s := (P.sigs[g]?).join | return none
    let _ := l
    some <$> joined s.ret p fun slot leave => inlineBody F g k env args s.ret slot leave retLike
  /-- A function written in place that gives `r` (an aggregate into `p`),
  by `body` given where its value goes and the label after it: the raw
  result a call of it would give. -/
  joined (r : Laid) (p : String) (body : String → Option (String × String) → E Unit) : E String := do
    let slot ← if sret r then pure p else entrySlot r "given"
    -- (Whether it unwinds, as which way it came: each way's own block, so
    -- that a phi says it.)
    let ok ← freshLabel "gave"
    let unw ← freshLabel "unwound"
    let join ← freshLabel "joined"
    let before := (← get).unwindTo
    modify fun st => { st with unwindTo := unw }
    body slot (some (ok, slot))
    modify fun st => { st with unwindTo := before }
    label ok
    emit s!"br label %{join}"
    label unw
    emit s!"br label %{join}"
    label join
    let st ← fresh "st"
    emit s!"{st} = phi i1 [false, %{ok}], [true, %{unw}]"
    match scalarTy r.lay with
    | some ty =>
      let v ← fresh
      emit s!"{v} = load {ty}, ptr {slot}, align {alignOf ty}"
      let r1 ← fresh
      emit s!"{r1} = insertvalue {retTy r} poison, i1 {st}, 0"
      let r2 ← fresh
      emit s!"{r2} = insertvalue {retTy r} {r1}, {ty} {v}, 1"
      pure r2
    | none => pure st
  /-- The clauses of `g` (the copy `k`, its captures at `env`) given
  `args`, written here: what it gives as `ret` into `out`, or to `leave`. -/
  inlineBody (F : Frame) (g k : Nat) (env : String) (args : List Atom) (ret : Laid) (out : String)
      (leave : Option (String × String)) (retLike : Bool := false) : E Unit := do
    let some s := (P.sigs[g]?).join | throw s!"no signature of {g}"
    -- (Its arguments where they are; a number in a slot of its own.)
    let mut params : Array String := #[]
    for (a, l) in args.zip s.params.toList do
      match a with
      | .var v => params := params.push (← F.slot v)
      | .int _ =>
        let q ← entrySlot l "arg"
        put F q l a
        params := params.push q
    -- (What it knows of the closures it is given.)
    let mut known : Std.HashMap Nat (Nat × String) := {}
    let mut keyOf : Std.HashMap Nat Nat := {}
    for (a, j) in args.zipIdx do
      if let .var v := a then
        if let some kn := F.known[v]? then
          known := known.insert j kn
          if let some kk := F.keyOf[v]? then keyOf := keyOf.insert j kk
    inlineAt g k env params known keyOf ret out leave retLike
  /-- A function written beside the one being written (`define`), by
  `body`, which gives its lines. -/
  aside (body : E (Array String)) : E Unit := do
    let saved ← get
    modify fun st => { st with lines := #[], fresh := 0, entry := #[], stackEnvs := {}, statics := [], unwindTo := "unwind", self := none, loc := "",
                               reuse := #[], reuseGone := {}, reusing := false, looped := false }
    let lines ← body
    modify fun st => { st with lines := saved.lines, fresh := saved.fresh, entry := saved.entry, statics := saved.statics,
                               unwindTo := saved.unwindTo, self := saved.self, loc := saved.loc, reuse := saved.reuse, reuseGone := saved.reuseGone, reusing := saved.reusing,
                               looped := saved.looped }
    define lines
  /-- The lines of a function being written aside: its head, its entry's
  slots after its first label, its body, its end. -/
  asideLines (head : String) : E (Array String) := do
    let st ← get
    pure (#[head] ++ st.lines.take 1 ++ st.entry ++ st.lines.drop 1 ++ #["}"])
  /-- An arm or completion `g` called with its captures at `caps` and its
  arguments the fields of the block `at_` (each by its parameter's
  layout), and, after, `extra` (a value as LLVM takes it): its raw result. -/
  callFrom (g : Nat) (caps blk : String) (extra : List String) (l : Laid) (out : String) : E String := do
    let ps := match (P.sigs[g]?).join with | some s => s.params | none => #[]
    let n := ps.size - extra.length
    let (pf, _, _) := tupleOf (ps.extract 0 n)
    let mut given : Array String := #[]
    for (pl, (off, _)) in (ps.toList.take n).zip pf do
      let q ← at_ blk off
      match scalarTy pl.lay with
      | some ty =>
        let x ← fresh
        emit s!"{x} = load {ty}, ptr {q}, align {alignOf ty}"
        given := given.push s!"{ty} {x}"
      | none =>
        -- (An aggregate copied out first: the block is given back.)
        let c ← entrySlot pl "arg"
        copyBytes c q pl.size pl.align
        given := given.push s!"ptr {c}"
    let all := given.toList ++ extra
    callCode P (some g) s!"@f{g}" caps ps.toList (fun _ => pure all) l out false false
  /-- `handle` of resumptive operations: its thunk run on a fiber of its own
  (`docs/abi-3.md` §5), driven by a function written for it (`@drive`):
  the fiber's value given to the completion, an operation it performed to
  its arm with a resumption (`@resume`, the fiber), one it unwound with to
  its arm where it is a terminal one of this handler's, and one this
  handler does not serve performed on, the fiber resumed with what that
  gives. Its captures, its thunk and where its value goes are in a block of
  its own: a resumption may be used after the handler's frame is gone. -/
  fiberHandled (F : Frame) (hret : Nat) (ops : List (Nat × Nat)) (caps : List Atom) (thunk : Atom) (p : String) (l : Laid)
      (tailOut : Option String) : E Bool := do
    let capLays ← argLays F caps
    let (fields, size, align) := capsOf capLays.toArray
    let given := match (P.sigs[hret]?).join with
      | some s => s.params[0]?.getD l
      | none => l
    -- (The captures in the fiber's block, after what it gives: freed with
    -- the fiber, once the handler is done with it.)
    let base := max align 16
    let capsFrom := alignUp (24 + max given.size 1) base + capsAt align
    let data ← fresh "data"
    emit s!"{data} = call ptr @glo3_alloc(i64 {capsFrom + size}, i64 {base})"
    let env ← if caps.isEmpty then pure "null" else do
      let e ← at_ data capsFrom
      for ((off, fl), a) in fields.zip caps do
        put F (← at_ e off) fl a
      pure e
    let (_, code, tenv) ← callee F thunk
    emit s!"store ptr {code}, ptr {data}, align 8"
    emit s!"store ptr {tenv}, ptr {← at_ data 8}, align 8"
    emit s!"store ptr {env}, ptr {← at_ data 16}, align 8"
    let k ← modifyGet fun st => (st.extra.size, st)
    let id := s!"{k}_{(← get).fresh}"
    let body := s!"@fbody{id}"
    let drive := s!"@drive{id}"
    let post := if sret l then ", ptr %out" else ""
    -- The fiber's body: the thunk called, what it gives kept.
    aside do
      label "entry"
      let d ← fresh "data"
      emit s!"{d} = call ptr @glo3_fiber_data(ptr %f)"
      let c ← fresh
      emit s!"{c} = load ptr, ptr {d}, align 8"
      let e ← fresh
      emit s!"{e} = load ptr, ptr {← at_ d 8}, align 8"
      let res ← at_ d 24
      let raw ← callCode P none c e [] (fun _ => pure []) given res false false
      let s ← statusOf given raw
      if let some v ← valueOf given raw then storeGiven res given v
      emit s!"call void @glo3_fiber_finish(ptr %f, i1 {s})"
      emit "unreachable"
      asideLines s!"define internal void {body}(ptr %f) \{"
    -- A resumption of each operation it serves: what it is resumed with
    -- written in the performer's block of its arguments, which it has
    -- read (`.perform`), the fiber run, and driven again.
    for (o, _) in ops do
      if let some vl := P.effects.resumedAt[o]? then
        aside do
          label "entry"
          joinParam vl "%a0"
          let blk ← fresh "resumed"
          emit s!"{blk} = call ptr @glo3_fiber_payload(ptr %env)"
          match scalarTy vl.lay with
          | some ty => emit s!"store {ty} %a0, ptr {blk}, align {alignOf ty}"
          | none => copyBytes blk "%a0" vl.size vl.align
          let st ← fresh
          emit s!"{st} = call i64 @glo3_fiber_run(ptr %env, ptr {blk})"
          let raw ← fresh
          emit s!"{raw} = call fastcc {retTy l} {drive}(ptr %env, i64 {st}{post})"
          emit s!"ret {retTy l} {raw}"
          asideLines s!"define internal fastcc {retTy l} @resume{id}_{o}(ptr %env, {paramDecl vl "%a0"}{post}){if P.asksNames then namePrefix "" else ""} \{"
    -- The driver.
    aside do
      label "entry"
      let d ← fresh "data"
      emit s!"{d} = call ptr @glo3_fiber_data(ptr %f)"
      let inData ← fresh "caps"
      emit s!"{inData} = load ptr, ptr {← at_ d 16}, align 8"
      -- (Copied to this activation: an arm may resume the fiber, which may
      -- end and be freed, captures and all, while the arm still runs.)
      let cp ← if caps.isEmpty then pure inData else do
        let c ← capsSlot size align
        copyBytes c inData size (if align ≤ 8 then 16 else 8)
        pure c
      let unw := match scalarTy l.lay with
        | some ty => s!"ret {retTy l} \{ i1 true, {ty} poison }"
        | none => "ret i1 true"
      emit s!"switch i64 %st, label %gone [i64 1, label %done i64 3, label %unwound i64 2, label %performed]"
      label "gone"
      wrong
      -- (Its value, to the completion.)
      label "done"
      let gv ← entrySlot given "given"
      copyBytes gv (← at_ d 24) given.size given.align
      let raw ← callFrom hret cp gv [] l "%out"
      emit "call void @glo3_fiber_free(ptr %f)"
      emit s!"ret {retTy l} {raw}"
      -- (Unwound: to a terminal arm of this handler, or on.)
      label "unwound"
      let tg ← fresh
      emit s!"{tg} = call i64 @glo3_target()"
      let isOp ← fresh
      emit s!"{isOp} = icmp eq i64 {tg}, -1"
      emit s!"br i1 {isOp}, label %raised, label %on"
      label "on"
      emit "call void @glo3_fiber_free(ptr %f)"
      emit unw
      label "raised"
      let op ← fresh
      emit s!"{op} = call i64 @glo3_op()"
      let terminal := ops.filter fun (o, _) => !P.effects.resumedAt.contains o
      emit s!"switch i64 {op}, label %on [{" ".intercalate (terminal.map fun (o, _) => s!"i64 {o}, label %terminal{o}")}]"
      for (o, arm) in terminal do
        label s!"terminal{o}"
        let pay ← fresh
        emit s!"{pay} = call ptr @glo3_payload()"
        emit "call void @glo3_clear()"
        let raw ← callFrom arm cp pay [] l "%out"
        -- (Its arguments' block, read by the arm, given back; and the
        -- fiber, the arm done with its captures.)
        emit s!"call void @glo3_free(ptr {pay})"
        emit "call void @glo3_fiber_free(ptr %f)"
        emit s!"ret {retTy l} {raw}"
      -- (Performed: to its arm with the resumption, or on to the handler
      -- outside, and the fiber resumed with what that gives.)
      label "performed"
      let pop ← fresh
      emit s!"{pop} = call i64 @glo3_fiber_op(ptr %f)"
      let pay ← fresh
      emit s!"{pay} = call ptr @glo3_fiber_payload(ptr %f)"
      let served := ops.filter fun (o, _) => P.effects.resumedAt.contains o
      emit s!"switch i64 {pop}, label %forward [{" ".intercalate (served.map fun (o, _) => s!"i64 {o}, label %resumptive{o}")}]"
      for (o, arm) in served do
        label s!"resumptive{o}"
        let takes := ((P.sigs[arm]?).join.map (·.params.size)).getD 0
        if takes > (P.effects.arity[o]?).getD 0 then
          let k1 ← fresh
          emit s!"{k1} = insertvalue \{ptr, ptr} poison, ptr @resume{id}_{o}, 0"
          let k2 ← fresh
          emit s!"{k2} = insertvalue \{ptr, ptr} {k1}, ptr %f, 1"
          -- (The arguments read from the performer's block before the arm
          -- runs: what it resumes with is written over them.)
          let raw ← callFrom arm cp pay [s!"\{ptr, ptr} {k2}"] l "%out"
          emit s!"ret {retTy l} {raw}"
        else
          -- (An arm that takes no resumption: the fiber given up, its
          -- cleanups run, first. Its arguments read before, from the
          -- performer's block, which goes with the fiber.)
          let ps := ((P.sigs[arm]?).join.map (·.params)).getD #[]
          let (pf, psize, palign) := tupleOf ps
          let kept ← entrySlot ⟨.nothing, max psize 1, max palign 1⟩ "args"
          copyBytes kept pay psize
          let u ← fresh
          emit s!"{u} = call i1 @glo3_cancel_callable(ptr %f)"
          let gave ← freshLabel "cancelled"
          emit s!"br i1 {u}, label %on, label %{gave}"
          label gave
          let _ := pf
          let raw ← callFrom arm cp kept [] l "%out"
          emit s!"ret {retTy l} {raw}"
      label "forward"
      let r ← fresh
      emit s!"{r} = call ptr @glo3_perform(i64 {pop}, ptr {pay})"
      let gone ← fresh
      emit s!"{gone} = icmp eq ptr {r}, null"
      emit s!"br i1 {gone}, label %cancelled, label %resumed"
      label "cancelled"
      -- (Cancelled outside: this fiber cancelled too, then on unwinding.)
      let u ← fresh
      emit s!"{u} = call i1 @glo3_cancel_callable(ptr %f)"
      emit "call void @glo3_unwind_cancel()"
      emit unw
      label "resumed"
      let st2 ← fresh
      emit s!"{st2} = call i64 @glo3_fiber_run(ptr %f, ptr {r})"
      let raw ← fresh
      emit s!"{raw} = tail call fastcc {retTy l} {drive}(ptr %f, i64 {st2}{post})"
      emit s!"ret {retTy l} {raw}"
      asideLines s!"define internal fastcc {retTy l} {drive}(ptr %f, i64 %st{post}) \{"
    -- Here: the fiber made, run, and driven. (With the operations it
    -- serves performed: what a handler run in place outside it does not
    -- serve from within it, `glo3_far`.)
    let served := ops.filterMap fun (o, _) => if P.effects.resumedAt.contains o then some s!"i64 {o}" else none
    let table := s!"@serves{id}"
    define #[s!"{table} = private constant [{served.length} x i64] [{", ".intercalate served}]"]
    let f ← fresh "fiber"
    emit s!"{f} = call ptr @glo3_fiber_new(ptr {body}, ptr {data}, ptr {table}, i64 {served.length})"
    let st ← fresh
    emit s!"{st} = call i64 @glo3_fiber_run(ptr {f}, ptr null)"
    let dest := tailOut.getD p
    let raw ← fresh
    let outArg := if sret l then s!", ptr {dest}" else ""
    emit s!"{raw} = call fastcc {retTy l} {drive}(ptr {f}, i64 {st}{outArg})"
    match tailOut with
    | some _ => emit s!"ret {retTy l} {raw}"; pure false
    | none => settleCall l raw p l
  /-- An arm or completion `g` of a handler, of captures `caps` at `env`,
  written in place given its arguments in `slots`: in the activation's last
  place, giving back what it gives; else its value into `p` of layout `l`.
  Whether the computation goes on. -/
  placed (F : Frame) (tailOut : Option String) (p : String) (g : Nat) (caps : List Atom) (env : String)
      (slots : Array String) (l : Laid) : E Bool := do
    let some s := (P.sigs[g]?).join | throw s!"no signature of {g}"
    let k ← internKey g (knownSpec F s.params.size caps)
    match tailOut with
    | some out =>
      inlineAt g k env slots {} {} l out F.leave
      pure false
    | none =>
      let raw ← joined s.ret p fun slot leave => inlineAt g k env slots {} {} s.ret slot leave
      settleCall s.ret raw p l
  /-- Whether the arm or completion `g` can be written in place: small, and
  in the activation's last place giving what it gives. -/
  placeable (tailOut : Option String) (g : Nat) (l : Laid) : E Bool := do
    unless ← smallFn g do return false
    match tailOut, (P.sigs[g]?).join with
    | some _, some s => pure (s.ret == l)
    | none, some _ => pure true
    | _, none => pure false
  /-- Of a call of the function being written itself, with no captures, its
  arguments each of its parameter's layout: the captures of the closure
  called. -/
  selfCallable (F : Frame) (f : Atom) (args : List Atom) : E (Option String) := do
    let some (name, slots, lays, capSlots, _) := (← get).self | return none
    let .var c := f | return none
    let some (fn, env) := F.known[c]? | return none
    if !capSlots.isEmpty && env == "null" then return none
    let code ← keyName (← match ← calledKey P F f args with
      | some k => pure k
      | none => internKey fn [])
    if code != name || args.length != slots.size then return none
    for (a, l) in args.zip lays.toList do
      match a with
      | .var v => if (← F.lay v) != l then return none
      | .int _ => if (scalarTy l.lay).isNone then return none
    pure (some env)
  /-- A last call of the function being written itself, with no captures:
  its arguments into its parameters' slots and back to its start, a loop.
  Whether it was one. -/
  selfCall (F : Frame) (f : Atom) (args : List Atom) : E Bool := do
    let some env ← selfCallable F f args | return false
    let some (_, slots, lays, capSlots, capFields) := (← get).self | return false
    -- (Each first into a slot of its own: one may be another's parameter.)
    let mut next : Array String := #[]
    for (a, l) in args.zip lays.toList do
      let q ← entrySlot l "next"
      put F q l a
      next := next.push q
    for ((q, slot), l) in (next.zip slots).zip lays do
      copyBytes slot q l.size l.align
    -- (And its captures, those of the closure called: in its block, not
    -- in this frame's slots.)
    for (slot, (off, l)) in capSlots.zip capFields.toArray do
      copyBytes slot (← at_ env off) l.size l.align
    emit "br label %top"
    modify fun st => { st with looped := true }
    pure true
  /-- A call (its value local `n`) of the function being written itself,
  whose value is a field of a box built right after (`body`: what that
  reads of locals not given to the call, then the box), that box what the
  function gives, as Rust's loop down a tree's `&mut` places is: the box
  built first, its field written later, by what the function gives from
  then on (`St.dps`), and the call a jump back to its start. Whether it was
  one. -/
  consCall (F : Frame) (n : Nat) (f : Atom) (args : List Atom) (body : Tm) : E Bool := do
    let (reads, last) := readsOf [] body
    let .let_ (.construct tag cargs) (.ret (.var m)) := last | return false
    let st ← get
    let built := n + 1 + reads.length
    unless m == built && (F.leave.isNone || F.retLike) && st.reusing && !st.noDps do return false
    unless reads.all (fun rhs => match rhs with
        | .atom a => a != .var n
        | .place pl => pl.var != n && !args.contains (.var pl.var)
        | _ => false) do return false
    unless (cargs.filter (· == .var n)).length == 1 do return false
    let some j := cargs.findIdx? (· == .var n) | return false
    let bl ← F.lay built
    let .boxed k := bl.lay | return false
    let some off := match (← boxLaid P k).lay with
        | .tagged cs => ((cs.lookup tag).bind (·[j]?)).bind fun (o, fl) => if fl == bl.lay then some o else none
        | _ => none
      | return false
    if (← F.lay n).lay != bl.lay then return false
    if (← selfCallable F f args).isNone then return false
    unless st.dps do
      modify fun st => { st with dps := true, entry := st.entry ++ #["  %dps.root = alloca ptr, align 8", "  %dps.dst = alloca ptr, align 8",
                                                                     "  store ptr %dps.root, ptr %dps.dst, align 8"] }
    for (rhs, i) in reads.zipIdx do
      let q ← F.slot (n + 1 + i)
      match rhs with
      | .atom a => put F q (← F.lay (n + 1 + i)) a
      | .place pl =>
        let (src, _) ← follow P (← F.slot pl.var) (← F.lay pl.var).lay (steps pl.path)
        copyBytes q src (← F.lay (n + 1 + i)).size (← F.lay (n + 1 + i)).align
      | _ => pure ()
    let p ← F.slot built
    build P F p bl.lay tag cargs
    let b ← fresh
    emit s!"{b} = load ptr, ptr {p}, align 8"
    let d ← fresh
    emit s!"{d} = load ptr, ptr %dps.dst, align 8"
    emit s!"store ptr {b}, ptr {d}, align 8"
    emit s!"store ptr {← at_ b off}, ptr %dps.dst, align 8"
    selfCall F f args
  /-- The reads (`let` of an operand or a place) `t` begins with, and what
  is after them. -/
  readsOf (acc : List Rhs) : Tm → List Rhs × Tm
    | .let_ rhs@(.atom _) b | .let_ rhs@(.place _) b => readsOf (acc ++ [rhs]) b
    | t => (acc, t)
  /-- Whether a copy's known closure (its key, `knownSpec`) is of a block:
  a function named at one place only. -/
  blockKey (k : Nat) : E Bool := do
    let k := if k ≥ refBase then k - refBase else k
    pure (((← get).keys[k]?).any (P.once.contains ·.1))
  /-- Whether the copy `k` of `g` is written for this place only: `g` a
  block, or given one (`knownSpec`, a block named here). -/
  writtenOnce (g k : Nat) : E Bool := do
    if P.once.contains g then return true
    let spec := (((← get).keys[k]?).map (·.2)).getD []
    spec.anyM fun (j, kk) => if j ≥ handlerBase then pure false else blockKey kk
  /-- Whether `g`, given the known closures `spec`, is written in place: not
  a loop, not on its way to no end, and either small (no larger than a
  call), or written for this place only where all it is in is too (a
  block, or a function given one: its copy would be this place's alone,
  `writtenOnce`), or a block that goes on to the function being written.
  One whose parameters native code is told of (`FnLays.attrs`: a `&mut`,
  a `&`) is called instead of written for this place only: LLVM, writing
  it in place, keeps what it was told as scopes of what may alias, which
  written here would be lost. -/
  smallFn (g : Nat) (spec : List (Nat × Nat) := []) : E Bool := do
    let st ← get
    -- (One written in place already may be again, in what it was given,
    -- where it is on no cycle of naming: that goes on only as far as the
    -- program's text.)
    if (st.inlining.contains g && P.cyclic.contains g) || st.inlining.length > 30 || P.cold.contains g || P.loops.contains g then return false
    match P.fns[g]? with
    | some G =>
      let givenBlock ← spec.anyM fun (j, k) => if j ≥ handlerBase then pure false else blockKey k
      let only := P.once.contains g || givenBlock
      let told := ((P.sigs[g]?).join.map fun s => s.attrs.any (!·.isEmpty)).getD false
      -- (A block that goes on to the function being written, a loop's
      -- next round, at any size: written in place, that call is a jump
      -- back to its start, `selfCall`.)
      let root := st.inlining.getLastD g
      -- (One term, a call handed on, is no larger than the call of it.)
      pure (fnSize G ≤ 1 || (only && st.shared == 0 && !told) || (P.once.contains g && namesThrough P root g 4))
    | none => pure false
  /-- The clauses of `g` (the copy `k`, its captures at `env`), its
  arguments in slots `params`, written here (`inlineBody`). -/
  inlineAt (g k : Nat) (env : String) (params : Array String) (known0 : Std.HashMap Nat (Nat × String))
      (keyOf0 : Std.HashMap Nat Nat) (ret : Laid) (out : String) (leave : Option (String × String))
      (retLike : Bool := false) : E Unit := do
    let some s := (P.sigs[g]?).join | throw s!"no signature of {g}"
    let some G := P.fns[g]? | throw s!"no function {g}"
    let np := s.params.size
    let nc := s.caps.size
    let wasShared := (← get).shared
    let only ← writtenOnce g k
    modify fun st => { st with inlining := g :: st.inlining, shared := wasShared + (if only then 0 else 1) }
    let mut shared := params
    let (fields, _, _) := capsOf s.caps
    for (off, _) in fields do
      shared := shared.push (← at_ env off)
    -- (What it knows of the closures it is given or captured.)
    let mut known := known0
    let mut keyOf := keyOf0
    let spec := (((← get).keys[k]?).map (·.2)).getD []
    let mut refKeyOf : Std.HashMap Nat Nat := {}
    for (j, kk) in spec do
      if kk ≥ refBase then refKeyOf := refKeyOf.insert j (kk - refBase)
      else if let (some slot, some (kf, _)) := (shared[j]?, (← get).keys[kk]?) then
        let e ← fresh "kenv"
        emit s!"{e} = load ptr, ptr {← at_ slot 8}, align 8"
        known := known.insert j (kf, e)
        keyOf := keyOf.insert j kk
    -- (For the debugger, where the function being written has a scope: a
    -- scope of its own, a lexical block of this one where it is of the same
    -- top-level function, else its subprogram written here, `Debug`; none
    -- where it is the prelude's or the library's, said to be the call.)
    let before ← get
    let mut told := false
    if let (false, some D, some c0) := (before.loc.isEmpty, P.debug, G.clauses.head?) then
      if (D.fileOf c0.spots.owner).isSome then
        told := true
        let (line, col) := (G.clauses.findSome? fun c => c.spots.at_.find? (·.1 != 0)).getD (0, 0)
        if c0.spots.owner == before.owner then
          let blk ← Debug.distinct s!"!DILexicalBlock(scope: !{before.scope}, file: !{before.dfile}, line: {line}, column: {col})"
          modify fun st => { st with scope := blk, declared := [] }
        else
          let sub ← match before.inlinedSubs[g]? with
            | some sf => pure (some sf)
            | none => Debug.subprogram P g G
          if let some (sp, f) := sub then
            modify fun st => { st with scope := sp, dfile := f, owner := c0.spots.owner, declared := [],
                                       inlinedAt := s!", inlinedAt: {before.loc}", inlinedSubs := st.inlinedSubs.insert g (sp, f) }
    let inScope := (← get).scope
    let pre ← freshLabel "in"
    let mut frames : Array Frame := #[]
    for c in G.clauses do
      let binds := (c.pats.zipIdx.map fun (q, j) => patBinds j [] q).flatten.length
      let mut own : Array String := #[]
      for l in c.lays.extract (np + nc) c.lays.size do
        own := own.push (← entrySlot l "l")
      let outlive := escaping P.esc P.arity (fun fn => (P.drops.lookup fn).isSome) c.lays c.plain s.ret s.retPlain np nc (np + nc + binds) (aliasesOf c (np + nc)) c.body
      let resumptions : Std.HashSet Nat := if np > 0 && P.effects.resumptions.contains (g, np - 1) then ({} : Std.HashSet Nat).insert (np - 1) else {}
      frames := frames.push { slots := shared ++ own, lays := c.lays, known, keyOf, refKeyOf, leave, retLike, resumptions, outlive,
                              spots := if told then Debug.spotsOf P c else {}, base := np + nc + binds }
    emit s!"br label %{pre}c0"
    for ((c, i), Fr) in G.clauses.zipIdx.zip frames.toList do
      label s!"{pre}c{i}"
      let fail := s!"{pre}c{i + 1}"
      modify fun st => { st with scope := inScope, declared := [] }
      Debug.spotAt Fr 0
      for (q, j) in c.pats.zipIdx do
        patTests P Fr fail j [] q
      let binds := (c.pats.zipIdx.map fun (q, j) => patBinds j [] q).flatten
      for ((v, path), b) in binds.zipIdx do
        let at_ := np + nc + b
        let (q, _) ← follow P (← Fr.slot v) (← Fr.lay v).lay path
        copyBytes (← Fr.slot at_) q (← Fr.lay at_).size
      let had := (← get).reuse.size
      freeTaken P Fr c
      for j in List.range Fr.base do Debug.declare P Fr j
      tm P Fr (np + nc + binds.length) ret out c.body
      clauseDone had
    label s!"{pre}c{G.clauses.length}"
    wrong
    modify fun st => { st with inlining := st.inlining.drop 1, shared := wasShared, loc := before.loc, scope := before.scope,
                               inlinedAt := before.inlinedAt, declared := before.declared, owner := before.owner, dfile := before.dfile }
  /-- A scope that is the activation's last: its value given back. -/
  tailScoped (body : String → Laid → E Bool) : E Unit := do
    if let some (join, slot) := F.leave then
      if ← body slot ret then emit s!"br label %{join}"
      return
    let p ← entrySlot ret
    if ← body p ret then
      match scalarTy ret.lay with
      | some ty =>
        let v ← fresh
        emit s!"{v} = load {ty}, ptr {p}, align {alignOf ty}"
        let r1 ← fresh
        emit s!"{r1} = insertvalue {retTy ret} poison, i1 false, 0"
        let r2 ← fresh
        emit s!"{r2} = insertvalue {retTy ret} {r1}, {ty} {v}, 1"
        emit s!"ret {retTy ret} {r2}"
      | none =>
        if sret ret then copyBytes out p ret.size ret.align
        emit "ret i1 false"
  /-- The scope of a new cell of layout `cl` holding `init`: `thunk` called
  with its address. (A slot of the frame, that never moves.) -/
  cellCall (F : Frame) (cl : Laid) (init thunk : Atom) (p : String) (l : Laid) : E Bool := do
    let c ← entrySlot cl "cell"
    put F c cl init
    -- (A cell that holds a closure of a known copy, which the scope never
    -- writes: the scope's copy that knows it reads that one through it.)
    if let (.var v, .var t, .callable) := (init, thunk, cl.lay) then
      if let (some k, some (g, env)) := (F.keyOf[v]?, F.known[t]?) then
        if !P.written.contains (g, 0) then
          let keys := (← get).keys
          let own := match F.keyOf[t]? with
            | some kt => ((keys[kt]?).map (·.2)).getD []
            | none => []
          let key ← internKey g (own ++ [(0, refBase + k)])
          let raw ← callCode P (some g) (← keyName key) env [⟨.addr, 8, 8⟩] (fun _ => pure [s!"ptr {c}"]) l p false true
          return ← settleCall (gives P F thunk l) raw p l
    let raw ← callWith P F thunk [⟨.addr, 8, 8⟩] (fun _ => pure [s!"ptr {c}"]) l p false true
    settleCall (gives P F thunk l) raw p l
  /-- A label's scope: `thunk` given the label, a callable that when applied
  writes its argument into the scope's slot and unwinds to the scope. -/
  labelScope (F : Frame) (thunk : Atom) (p : String) (l : Laid) : E Bool := do
    -- (A thunk that never reads its label: no scope to unwind to, the
    -- thunk run, in place where it can be.)
    if let .var c := thunk then
      if let some (g, env) := F.known[c]? then
        if let (some G, some s) := (P.fns[g]?, (P.sigs[g]?).join) then
          if G.clauses.all (fun cl => (match cl.pats with | .bind :: _ => false | _ => true) && !tmUses 0 cl.body) then
            let r := gives P F thunk l
            let raw ← if ← smallFn g then do
                let dummy ← entrySlot ⟨.callable, 16, 8⟩ "nolabel"
                let k ← match ← calledKey P F thunk [] with
                  | some k => pure k
                  | none => internKey g []
                joined s.ret p fun slot leave => inlineAt g k env #[dummy] {} {} s.ret slot leave
              else
                callWith P F thunk [⟨.callable, 16, 8⟩] (fun _ => pure ["{ptr, ptr} zeroinitializer"]) l p false true
            return ← settleCall r raw p l
    -- (Its identity: the next of this thread's scopes, counted in the
    -- module, never 0, and never the operations' mark.)
    let before ← fresh "scopes"
    emit s!"{before} = load i64, ptr @glo3_scopes, align 8"
    let id ← fresh "scope"
    emit s!"{id} = add i64 {before}, 1"
    emit s!"store i64 {id}, ptr @glo3_scopes, align 8"
    let rec_ ← entrySlot ⟨.nothing, 16, 8⟩ "label"
    emit s!"store i64 {id}, ptr {rec_}, align 8"
    emit s!"store ptr {p}, ptr {← at_ rec_ 8}, align 8"
    -- (What applying the label is: a function of the scope's layout.)
    let k ← modifyGet fun st => (st.extra.size, st)
    let name := s!"@label{k}_{(← get).fresh}"
    let write := match scalarTy l.lay with
      | some ty =>
        if ty == pairTy then #["  store ptr %a0.0, ptr %slot, align 8", "  %slot1 = getelementptr inbounds i8, ptr %slot, i64 8",
          "  store i64 %a0.1, ptr %slot1, align 8"]
        else #[s!"  store {ty} %a0, ptr %slot, align {alignOf ty}"]
      | none => if l.size > 0 then #[s!"  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %slot, ptr align 1 %a0, i64 {l.size}, i1 false)"] else #[]
    define (#[s!"define internal fastcc i1 {name}(ptr %env, {paramDecl l "%a0"}){if P.asksNames then namePrefix "" else ""} \{",
      "  %at = getelementptr inbounds i8, ptr %env, i64 8",
      "  %slot = load ptr, ptr %at, align 8"] ++ write ++ #[
      "  %id = load i64, ptr %env, align 8",
      "  call void @glo3_unwind_to(i64 %id)",
      "  ret i1 true", "}"])
    let lab ← entrySlot ⟨.callable, 16, 8⟩ "labelfn"
    emit s!"store ptr {name}, ptr {lab}, align 8"
    emit s!"store ptr {rec_}, ptr {← at_ lab 8}, align 8"
    let r := gives P F thunk l
    let lv ← fresh "label"
    emit s!"{lv} = load \{ptr, ptr}, ptr {lab}, align 8"
    let raw ← callWith P F thunk [⟨.callable, 16, 8⟩] (fun _ => pure [s!"\{ptr, ptr} {lv}"]) l p false true
    let s ← statusOf r raw
    let mine ← freshLabel "mine"
    let other ← freshLabel "other"
    let normal ← freshLabel "given"
    let done ← freshLabel "scoped"
    emit s!"br i1 {s}, label %{other}, label %{normal}"
    label other
    let tg ← fresh
    emit s!"{tg} = call i64 @glo3_target()"
    let c ← fresh
    emit s!"{c} = icmp eq i64 {tg}, {id}"
    emit s!"br i1 {c}, label %{mine}, label %{(← get).unwindTo}"
    label mine
    emit "call void @glo3_clear()"
    emit s!"br label %{done}"
    label normal
    if isNothing r then emit "unreachable"
    else
      if let some v ← valueOf r raw then storeGiven p l v
      emit s!"br label %{done}"
    label done
    pure !(isNothing l)
  /-- `thunk`'s value into `p`, then `cleanup` run, however `thunk` is left. -/
  guarded (F : Frame) (cleanup thunk : Atom) (p : String) (l : Laid) : E Bool := do
    let r := gives P F thunk l
    modify fun st => { st with statics := none :: st.statics }
    -- (The thunk called: its code is called here alone, which LLVM writes
    -- in place as a matter of course. The cleanup, called on both ways
    -- out, is written in place where it can be (`inlined`), as a call's
    -- is: what it reaches of this frame, its cells, is then where LLVM
    -- keeps it in registers; given to a call, it is in memory throughout.)
    let raw ← call P F thunk [] l p false
    modify fun st => { st with statics := st.statics.drop 1 }
    let s ← statusOf r raw
    let leaving ← freshLabel "leaving"
    let normal ← freshLabel "left"
    emit s!"br i1 {s}, label %{leaving}, label %{normal}"
    label leaving
    -- (Not where a computation is let go, `glo3_arm_left`.)
    unless P.direct.isEmpty do
      let ab ← fresh
      emit s!"{ab} = call i1 @glo3_abandoning()"
      let clean ← freshLabel "cleanup"
      emit s!"br i1 {ab}, label %{(← get).unwindTo}, label %{clean}"
      label clean
    -- (What is unwinding is kept while the cleanup runs.)
    let kept ← fresh
    emit s!"{kept} = call ptr @glo3_save()"
    let unit ← entrySlot ⟨.fields 0 [], 0, 1⟩
    let u : Laid := ⟨.fields 0 [], 0, 1⟩
    let craw ← match ← inlined F cleanup [] u unit with
      | some raw => pure raw
      | none => call P F cleanup [] u unit false
    -- (A cleanup that leaves itself, `defer @out(2)`: what was unwinding
    -- is given up, its arguments' block with it.)
    let cs ← statusOf (gives P F cleanup u) craw
    let superseded ← freshLabel "superseded"
    let cleaned ← freshLabel "cleaned"
    emit s!"br i1 {cs}, label %{superseded}, label %{cleaned}"
    label superseded
    emit s!"call void @glo3_discard(ptr {kept})"
    emit s!"br label %{(← get).unwindTo}"
    label cleaned
    emit s!"call void @glo3_restore(ptr {kept})"
    emit s!"br label %{(← get).unwindTo}"
    label normal
    if isNothing r then
      emit "unreachable"
      return false
    if let some v ← valueOf r raw then storeGiven p l v
    let craw ← match ← inlined F cleanup [] u unit with
      | some raw => pure raw
      | none => call P F cleanup [] u unit false
    unwindIf (← statusOf (gives P F cleanup u) craw)
    pure !(isNothing l)
  /-- `thunk` run under a handler of the operations `ops`: its value given
  to `hret`, or a terminal operation's arguments to its arm. A handler of
  resumptive operations whose arms each resume once, last (`P.direct`), is
  run in place: a record of it (`Direct` in the runtime: the one before
  it, its captures, its scope and each operation's arm run in place) in a
  slot of this frame is the innermost of this stack's
  (`@glo3_handlers`) while the thunk runs, and a perform calls the arm
  (`tm`'s `.perform`). Any other is a fiber's (`fiberHandled`). -/
  handled (F : Frame) (hret : Nat) (ops : List (Nat × Nat)) (caps : List Atom) (thunk : Atom) (p : String) (l : Laid)
      (tailOut : Option String) : E Bool := do
    -- (By operation, as a copy that knows them looks for them.)
    let resumptive := ((ops.filter fun (o, _) => P.effects.resumedAt.contains o).toArray.qsort (·.1 < ·.1)).toList
    unless resumptive.all (fun (_, arm) => P.direct.contains arm) do
      return ← fiberHandled F hret ops caps thunk p l tailOut
    let ops := ops.filter fun (o, _) => !P.effects.resumedAt.contains o
    -- (In the activation's last place, what the arm or completion gives is
    -- what this gives: `ret` its result, `l` this function's.)
    let finish := fun (r : Laid) (raw : String) => do
      match tailOut with
      | some _ => emit s!"ret {retTy l} {raw}"; pure false
      | none => settleCall r raw p l
    let dest := tailOut.getD p
    -- The arms' and the completion's captures, one block for all.
    let capLays ← argLays F caps
    let (fields, size, align) := capsOf capLays.toArray
    let env ← if caps.isEmpty then pure "null" else do
      let e ← capsSlot size align
      for ((off, fl), a) in fields.zip caps do
        put F (← at_ e off) fl a
      pure e
    -- (In the last place, the captures go on from the scratch block, as
    -- `call` hands them on; what goes with them, after them, `past`.)
    let tailEnv := fun (env : String) => do
      if tailOut.isSome && env != "null" then
        let e ← at_ "@glo3_scratch" (capsAt align)
        copyBytes e env size
        pure e
      else pure env
    let past := alignUp (capsAt align + size) 16
    let record ← if resumptive.isEmpty then pure none else do
      let r ← entrySlot ⟨.nothing, 32 + 16 * resumptive.length, 8⟩ "handler"
      let top ← fresh "top"
      emit s!"{top} = load ptr, ptr @glo3_handlers, align 8"
      emit s!"store ptr {top}, ptr {r}, align 8"
      emit s!"store i64 {resumptive.length}, ptr {← at_ r 8}, align 8"
      emit s!"store ptr {env}, ptr {← at_ r 16}, align 8"
      -- (Its scope's identity, as a label's.)
      let before ← fresh "scopes"
      emit s!"{before} = load i64, ptr @glo3_scopes, align 8"
      let id ← fresh "scope"
      emit s!"{id} = add i64 {before}, 1"
      emit s!"store i64 {id}, ptr @glo3_scopes, align 8"
      emit s!"store i64 {id}, ptr {← at_ r 24}, align 8"
      for ((o, arm), i) in resumptive.zipIdx do
        emit s!"store i64 {o}, ptr {← at_ r (32 + 16 * i)}, align 8"
        emit s!"store ptr @f{P.direct.getD arm arm}, ptr {← at_ r (40 + 16 * i)}, align 8"
      emit s!"store ptr {r}, ptr @glo3_handlers, align 8"
      pure (some (r, id))
    -- (What the thunk gives, as the completion takes it.)
    let given := match (P.sigs[hret]?).join with
      | some s => s.params[0]?.getD l
      | none => l
    let v ← entrySlot given "given"
    let r := gives P F thunk given
    -- (Each arm's label, and a slot of its arguments.)
    let arms ← ops.mapM fun (o, arm) => do
      let ps := match (P.sigs[arm]?).join with
        | some s => s.params
        | none => #[]
      let (pf, paySize, payAlign) := tupleOf ps
      let slot ← if paySize > 0 then entrySlot ⟨.nothing, paySize, payAlign⟩ "pay" else pure "null"
      pure (o, arm, ← freshLabel "arm", slot, pf, paySize)
    let inPlace := record.map fun (rc, _) => (rc, env, resumptive.map fun (o, arm) => (o, P.direct.getD arm arm))
    modify fun st => { st with statics := some (arms.map (fun (o, _, lbl, slot, pf, _) => (o, lbl, slot, pf)), inPlace) :: st.statics }
    let raw ← match ← inlined F thunk [] given v with
      | some raw => pure raw
      | none =>
        -- (Of a thunk of known code that may perform what this serves in
        -- place: the copy that knows its arms, `handlerSpec`.)
        let mut F := F
        if let .var c := thunk then
          if let some (g, _) := F.known[c]? then
            let hs ← handlerSpec P g
            unless hs.isEmpty do
              let keys := (← get).keys
              let own := match F.keyOf[c]? with
                | some k => (((keys[k]?).map (·.2)).getD []).filter (·.1 < handlerBase)
                | none => []
              F := { F with keyOf := F.keyOf.insert c (← internKey g (own ++ hs)) }
        call P F thunk [] given v false
    modify fun st => { st with statics := st.statics.drop 1 }
    if let some (rc, _) := record then uninstall rc
    let s ← statusOf r raw
    let leaving ← freshLabel "raised"
    let normal ← freshLabel "completed"
    let done ← freshLabel "handled"
    emit s!"br i1 {s}, label %{leaving}, label %{normal}"
    label leaving
    -- (An operation unwinds to the nearest handler of it, frame by frame:
    -- this one, if it is one of its operations. No list of the handlers
    -- installed is kept.)
    -- (What one of its arms let go ends here; an operation one of them
    -- raised, from where it was performed, is raised on from here, past
    -- this handler.)
    if let some (_, id) := record then
      let past ← fresh
      emit s!"{past} = call i1 @glo3_handler_left(i64 {id})"
      let here ← freshLabel "unwound"
      emit s!"br i1 {past}, label %{(← get).unwindTo}, label %{here}"
      label here
    let tg ← fresh
    emit s!"{tg} = call i64 @glo3_target()"
    let c ← fresh
    emit s!"{c} = icmp eq i64 {tg}, -1"
    let raised ← freshLabel "operation"
    emit s!"br i1 {c}, label %{raised}, label %{(← get).unwindTo}"
    label raised
    let op ← fresh
    emit s!"{op} = call i64 @glo3_op()"
    let mine ← freshLabel "mine"
    emit s!"switch i64 {op}, label %{(← get).unwindTo} [{" ".intercalate (ops.map fun (o, _) => s!"i64 {o}, label %{mine}")}]"
    label mine
    let dynPay ← fresh
    emit s!"{dynPay} = call ptr @glo3_payload()"
    emit "call void @glo3_clear()"
    let dyns ← arms.mapM fun _ => freshLabel "raisedhere"
    let none_ ← freshLabel "unhandled"
    emit s!"switch i64 {op}, label %{none_} [{" ".intercalate ((arms.zip dyns).map fun ((o, _), d) => s!"i64 {o}, label %{d}")}]"
    label none_
    wrong
    -- (Unwound to: the arguments' block into the arm's slot, and given back.)
    for ((_, _, lbl, slot, _, paySize), d) in arms.zip dyns do
      label d
      if paySize > 0 then
        copyBytes slot dynPay paySize
        emit s!"call void @glo3_free(ptr {dynPay})"
      emit s!"br label %{lbl}"
    for (_, arm, lbl, pay, pf, _) in arms do
      label lbl
      let ps := match (P.sigs[arm]?).join with
        | some s => s.params
        | none => #[]
      if ← placeable tailOut arm l then
        -- (Written in place: its arguments where they are in the slot.)
        let mut slots : Array String := #[]
        for (_, (off, _)) in ps.toList.zip pf do
          slots := slots.push (← at_ pay off)
        if ← placed F tailOut p arm caps env slots l then emit s!"br label %{done}"
        continue
      let armEnv ← tailEnv env
      let given ← (ps.toList.zip pf).mapM fun (pl, (off, _)) => do
          let q ← at_ pay off
          match scalarTy pl.lay with
          | some ty =>
            let x ← fresh
            emit s!"{x} = load {ty}, ptr {q}, align {alignOf ty}"
            pure s!"{ty} {x}"
          | none => pure s!"ptr {q}"
      -- (In the last place, an aggregate argument goes on from the scratch
      -- block: the slot is this frame's.)
      let given ← if tailOut.isSome then (ps.toList.zip (given.zip pf)).mapM fun (pl, (g, (off, _))) => do
          match scalarTy pl.lay with
          | some _ => pure g
          | none => do
            let q ← at_ "@glo3_scratch" (past + off)
            copyBytes q (← at_ pay off) pl.size pl.align
            pure s!"ptr {q}"
        else pure given
      let raw ← callCode P (some arm) s!"@f{arm}" armEnv ps.toList (fun _ => pure given) l dest tailOut.isSome false
      if ← finish (((P.sigs[arm]?).join.map (·.ret)).getD l) raw then
        emit s!"br label %{done}"
    label normal
    if isNothing r then
      emit "unreachable"
    else
      if let some x ← valueOf r raw then storeGiven v given x
      if ← placeable tailOut hret l then
        if ← placed F tailOut p hret caps env #[v] l then emit s!"br label %{done}"
        label done
        if tailOut.isSome then emit "unreachable"
        return !(isNothing l)
      let retEnv ← tailEnv env
      -- (What the thunk gave, from the scratch block after the captures.)
      let v ← if tailOut.isSome && given.size > 0 && (scalarTy given.lay).isNone then do
          let q ← at_ "@glo3_scratch" past
          copyBytes q v given.size given.align
          pure q
        else pure v
      let raw ← callCode P (some hret) s!"@f{hret}" retEnv [given] (fun ps => (ps.zip [v]).mapM fun (pl, q) => do
          match scalarTy pl.lay with
          | some ty =>
            let x ← fresh
            emit s!"{x} = load {ty}, ptr {q}, align {alignOf ty}"
            pure s!"{ty} {x}"
          | none => pure s!"ptr {q}") l dest tailOut.isSome false
      if ← finish (((P.sigs[hret]?).join.map (·.ret)).getD l) raw then
        emit s!"br label %{done}"
    label done
    if tailOut.isSome then emit "unreachable"
    pure !(isNothing l)

/-! ## Functions and the module -/

/-- Slots of the frame, made at its entry with the rest (allocas there,
which LLVM keeps in registers; not after `%top`, which a call of the
function itself goes back to). -/
def slotsFor (pre : String) (ls : Array Laid) : E (Array String) :=
  ls.zipIdx.mapM fun (l, i) => do
    let s := s!"%{pre}{i}"
    modify fun st => { st with entry := st.entry.push s!"  {s} = alloca [{max l.size 1} x i8], align {max l.align 1}" }
    pure s

/-- A function's lines, given through a destination (`St.dps`): each way it
gives a value (`ret`, of LLVM's type `ty`, not unwinding) writes it where
the destination is, and gives the root. -/
def destRets (ty : String) (lines : Array String) : Array String := Id.run do
  let pre := s!"  ret {ty} %"
  let mut out : Array String := #[]
  let mut n := 0
  for line in lines do
    if line.startsWith pre then
      let raw := "%" ++ (((line.drop pre.length).toString.splitOn ",").headD "")
      out := out ++ #[s!"  %dps.v{n} = extractvalue {ty} {raw}, 1", s!"  %dps.d{n} = load ptr, ptr %dps.dst, align 8",
        s!"  store ptr %dps.v{n}, ptr %dps.d{n}, align 8", s!"  %dps.r{n} = load ptr, ptr %dps.root, align 8",
        s!"  %dps.x{n} = insertvalue {ty} {raw}, ptr %dps.r{n}, 1", s!"  ret {ty} %dps.x{n}"]
      n := n + 1
    else out := out.push line
  pure out

/-- One function lowered at its signature (`noDps`: with no call of itself
written through a destination, `St.dps`). -/
partial def function (P : Prog) (fi : Nat) (F : Fn) (s : FnLays) (name : String := s!"@f{fi}")
    (spec : List (Nat × Nat) := []) (noDps : Bool := false) : E (Array String) := do
  let saved ← get
  modify fun st => { st with lines := #[], fresh := 0, entry := #[], stackEnvs := {}, inlining := [fi], shared := 0, unwindTo := "unwind", statics := [],
                             reuse := #[], reuseGone := {}, reusing := true, looped := false, dps := false, noDps }
  let np := s.params.size
  let nc := s.caps.size
  let ps := s.params.toList.zipIdx.map fun (l, j) => paramDecl l s!"%a{j}" ((s.attrs[j]?).getD "")
  let given := s.params.toList.zipIdx.map fun (l, j) => paramDecl l s!"%a{j}"
  let post := if sret s.ret then ["ptr %out"] else []
  let named := if P.asksNames then namePrefix (P.fnName fi) else ""
  -- (For the debugger: its subprogram, where it has one, `Debug`.)
  let sub ← Debug.subprogram P fi F
  let sp := (sub.map (·.1)).getD 0
  -- (Its arguments and captures copied to their slots at no line, as C's
  -- are: the debugger's breakpoint on the function is after them.)
  let mut start := ""
  if let some (sp, f) := sub then
    let line := (F.clauses.findSome? fun c => (c.spots.at_.find? (·.1 != 0)).map (·.1)).getD 0
    modify fun st => { st with scope := sp, dfile := f, inlinedAt := "", declared := [], owner := ((F.clauses.head?).map (·.spots.owner)).getD "" }
    start ← Debug.loc line 0
  modify fun st => { st with loc := "" }
  let headOf := fun (nm : String) (dbg : Bool) =>
    s!"define internal fastcc {retTy s.ret} {nm}({", ".intercalate (["ptr %env"] ++ ps ++ post)}){if P.cold.contains fi then " cold noinline" else if P.once.contains fi then " inlinehint" else ""}{named}{if dbg && sub.isSome then s!" !dbg !{sp}" else ""} \{"
  -- (A copy that knows the arms of the innermost handler where it is
  -- entered, `handlerBase`: its performs of them call the arms where it
  -- is. Its entry `name` looks that it is so, and goes on to the code that
  -- knows (`name.k`), or elsewhere to the copy that does not know; where
  -- it is known so, the code that knows is called (`knownEntry`).)
  let hs := (spec.filter (·.1 ≥ handlerBase)).map fun (j, g) => (j - handlerBase, g)
  let main := if hs.isEmpty then name else name ++ ".k"
  let head := headOf main true
  let mut wrapper : Array String := #[]
  label "entry"
  for (l, j) in s.params.toList.zipIdx do joinParam l s!"%a{j}"
  unless hs.isEmpty do
    let plain ← keyName (← internKey fi (spec.filter (·.1 < handlerBase)))
    let elsewhere ← freshLabel "elsewhere"
    let htop ← fresh "htop"
    emit s!"{htop} = load ptr, ptr @glo3_handlers, align 8"
    let some_ ← fresh
    emit s!"{some_} = icmp ne ptr {htop}, null"
    let look ← freshLabel "look"
    emit s!"br i1 {some_}, label %{look}, label %{elsewhere}"
    label look
    let n ← fresh
    emit s!"{n} = load i64, ptr {← at_ htop 8}, align 8"
    let mut ok ← fresh
    emit s!"{ok} = icmp eq i64 {n}, {hs.length}"
    for ((o, g), i) in hs.zipIdx do
      let look ← freshLabel "look"
      emit s!"br i1 {ok}, label %{look}, label %{elsewhere}"
      label look
      let ho ← fresh
      emit s!"{ho} = load i64, ptr {← at_ htop (32 + 16 * i)}, align 8"
      let hc ← fresh
      emit s!"{hc} = load ptr, ptr {← at_ htop (40 + 16 * i)}, align 8"
      let a ← fresh
      emit s!"{a} = icmp eq i64 {ho}, {o}"
      let b ← fresh
      emit s!"{b} = icmp eq ptr {hc}, @f{g}"
      ok ← fresh
      emit s!"{ok} = and i1 {a}, {b}"
    let there ← freshLabel "known"
    emit s!"br i1 {ok}, label %{there}, label %{elsewhere}"
    label elsewhere
    let raw ← fresh
    emit s!"{raw} = tail call fastcc {retTy s.ret} {plain}({", ".intercalate (["ptr %env"] ++ given ++ post)})"
    emit s!"ret {retTy s.ret} {raw}"
    label there
    let raw ← fresh
    emit s!"{raw} = tail call fastcc {retTy s.ret} {main}({", ".intercalate (["ptr %env"] ++ given ++ post)})"
    emit s!"ret {retTy s.ret} {raw}"
    wrapper := #[headOf name false] ++ (← get).lines ++ #["}", ""]
    modify fun st => { st with lines := #[] }
    label "entry"
    for (l, j) in s.params.toList.zipIdx do joinParam l s!"%a{j}"
    let htop ← fresh "htop"
    emit s!"{htop} = load ptr, ptr @glo3_handlers, align 8"
    let henv ← fresh "henv"
    emit s!"{henv} = load ptr, ptr {← at_ htop 16}, align 8"
    modify fun st => { st with statics := [some ([], some (htop, henv, hs))] }
  -- The arguments and captures, in slots every clause reads.
  let shared ← slotsFor "s" (s.params ++ s.caps)
  for (l, j) in s.params.toList.zipIdx do
    let slot := shared[j]!
    match scalarTy l.lay with
    | some ty => emit s!"store {ty} %a{j}, ptr {slot}, align {alignOf ty}"
    | none => copyBytes slot s!"%a{j}" l.size l.align
  let (fields, _, _) := capsOf s.caps
  for ((off, l), j) in fields.zipIdx do
    copyBytes shared[np + j]! (← at_ "%env" off) l.size l.align
  -- (Where a last call of itself goes back to.)
  emit "br label %top"
  label "top"
  modify fun st => { st with loc := start }
  modify fun st => { st with self := some (name, shared.extract 0 np, s.params, shared.extract np (np + nc), fields) }
  -- (Of a copy: the captures of each closure whose code it knows.)
  let mut known : Std.HashMap Nat (Nat × String) := {}
  let mut keyOf : Std.HashMap Nat Nat := {}
  let mut refKeyOf : Std.HashMap Nat Nat := {}
  for (j, k) in spec do
    if k ≥ refBase then refKeyOf := refKeyOf.insert j (k - refBase)
    else if let (some slot, some (kf, _)) := (shared[j]?, (← get).keys[k]?) then
      let e ← fresh "kenv"
      emit s!"{e} = load ptr, ptr {← at_ slot 8}, align 8"
      known := known.insert j (kf, e)
      keyOf := keyOf.insert j k
  -- Each clause's own locals.
  let mut frames : Array Frame := #[]
  for (c, k) in F.clauses.zipIdx do
    let binds := (c.pats.zipIdx.map fun (q, j) => patBinds j [] q).flatten.length
    let lays := c.lays
    let own ← slotsFor s!"c{k}l" (lays.extract (np + nc) lays.size)
    let resumptions : Std.HashSet Nat := if P.effects.resumptions.contains (fi, np - 1) && np > 0 then ({} : Std.HashSet Nat).insert (np - 1) else {}
    frames := frames.push { slots := shared ++ own, lays, known, keyOf, refKeyOf, resumptions, outlive := escaping P.esc P.arity (fun fn => (P.drops.lookup fn).isSome) c.lays c.plain s.ret s.retPlain np nc (np + nc + binds) (aliasesOf c (np + nc)) c.body,
                            spots := if sub.isSome then Debug.spotsOf P c else {}, base := np + nc + binds }
  emit "br label %clause0"
  for ((c, k), Fr) in F.clauses.zipIdx.zip frames.toList do
    label s!"clause{k}"
    let fail := s!"clause{k + 1}"
    if sub.isSome then modify fun st => { st with scope := sp, declared := [] }
    Debug.spotAt Fr 0
    for (q, j) in c.pats.zipIdx do
      patTests P Fr fail j [] q
    let binds := (c.pats.zipIdx.map fun (q, j) => patBinds j [] q).flatten
    for ((v, path), b) in binds.zipIdx do
      let at_ := np + nc + b
      let (q, _) ← follow P (← Fr.slot v) (← Fr.lay v).lay path
      copyBytes (← Fr.slot at_) q (← Fr.lay at_).size
    let had := (← get).reuse.size
    freeTaken P Fr c
    for j in List.range Fr.base do Debug.declare P Fr j (if j < np then some (j + 1) else none)
    tm P Fr (np + nc + binds.length) s.ret "%out" c.body
    clauseDone had
  label s!"clause{F.clauses.length}"
  wrong
  -- Unwinding: this activation is left, saying so.
  label "unwind"
  match scalarTy s.ret.lay with
  | some ty => emit s!"ret {retTy s.ret} \{ i1 true, {ty} poison }"
  | none => emit "ret i1 true"
  let st ← get
  modify fun st => { st with loc := "", reuse := #[], reuseGone := {}, reusing := false, dps := false, noDps := false }
  -- (Given through a destination, where no call is in its last place, which
  -- would no longer be; else written again without.)
  if st.dps && st.lines.any (fun l => (l.splitOn " = tail call ").length > 1) then
    set saved
    return ← function P fi F s name spec true
  -- (The captures' slots, made at the entry with the rest; what is left of
  -- the blocks taken apart freed on the way out.)
  let lines := freeReused (st.reuse.map (·.2.2.1)) st.lines
  let lines := if st.dps then destRets (retTy s.ret) lines else lines
  let body := lines.take 1 ++ st.entry ++ lines.drop 1
  -- (A loop, whose every last call of itself is a jump back to its start
  -- (`selfCall`), so that no line names it: hinted for LLVM to write in
  -- place wherever it is called, as a block called once is (`inlinehint`).
  -- Its variables are cells of the function it is in, given to it by
  -- address; in place, LLVM keeps them in registers. Called, they are read
  -- and written in memory each round. (Not `alwaysinline`: forced, LLVM
  -- wrote sort's partition loops in place otherwise, 0.13% more.)
  let head := if st.looped && !P.cold.contains fi && !P.once.contains fi && !lines.any (fun l => names name l || names main l) then
      -- (After its parameters, the first `)`: none is in a type of one.)
      match head.splitOn ")" with
      | ps :: rest => ps ++ ") inlinehint" ++ ")".intercalate rest
      | [] => head
    else head
  pure (wrapper ++ #[head] ++ body ++ #["}"])
where
  /-- Whether an LLVM line names the global `g` (not one whose name it
  begins). -/
  names (g : String) (line : String) : Bool :=
    (line.splitOn g).drop 1 |>.any fun rest => !(rest.front.isAlphanum || rest.front == '_' || rest.front == '.')

/-- LLVM's string of bytes. -/
def bytesLit (bs : List Nat) : String :=
  "c\"" ++ String.join (bs.map fun b =>
    let h := "0123456789ABCDEF".toList
    s!"\\{h[b / 16]!}{h[b % 16]!}") ++ "\""

/-- The functions a program's `main` (the function `entry`) reaches: of
closures made, of handlers' completions and arms, and what destroys a
closure of one reached. -/
partial def reachedFns (p : Core.Program) (entry : Nat) : Std.HashSet Nat := Id.run do
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert entry
  let mut todo : List Nat := [entry]
  while !todo.isEmpty do
    let f := todo.head!
    todo := todo.tail!
    let mut next : List Nat := (p.drops.lookup f).toList
    if let some F := p.fns[f]? then
      for c in F.clauses do next := next ++ refs c.body
    for g in next do
      unless seen.contains g do
        seen := seen.insert g
        todo := g :: todo
  pure seen
where
  refs : Tm → List Nat
    | .let_ (.closure f _) b => f :: refs b
    | .handle r ops _ _ b => r :: ops.map (·.2) ++ refs b
    | .handleTail r ops _ _ => r :: ops.map (·.2)
    | .let_ _ b | .call _ _ b | .host _ _ b | .mem _ _ b | .perform _ _ b | .label _ b | .guard _ _ b
    | .cancel _ b | .cell _ _ b | .cellL _ _ _ b | .lend _ _ _ _ _ b => refs b
    | _ => []

/-- Of each function, the operations of `ops` it may perform: itself, or by
a closure it makes, a handler's arm or completion it names among them. -/
partial def performedBy (p : Core.Program) (ops : Std.HashSet Nat) : Std.HashMap Nat (List Nat) := Id.run do
  if ops.isEmpty then return {}
  let mut out : Std.HashMap Nat (List Nat) := {}
  let mut makers : Std.HashMap Nat (List Nat) := {}
  for (F, fi) in p.fns.toList.zipIdx do
    for c in F.clauses do
      for o in performed c.body do
        if ops.contains o && !(out.getD fi []).contains o then out := out.insert fi (o :: out.getD fi [])
      for g in reachedFns.refs c.body do
        makers := makers.insert g (fi :: makers.getD g [])
  let mut todo := out.toList.map (·.1)
  while !todo.isEmpty do
    let g := todo.head!
    todo := todo.tail!
    let gs := out.getD g []
    for f in makers.getD g [] do
      let fs := out.getD f []
      let more := gs.filter (!fs.contains ·)
      unless more.isEmpty do
        out := out.insert f (fs ++ more)
        todo := f :: todo
  pure out
where
  performed : Tm → List Nat
    | .perform o _ b => o :: performed b
    | .let_ _ b | .call _ _ b | .host _ _ b | .mem _ _ b | .label _ b | .guard _ _ b | .handle _ _ _ _ b
    | .cancel _ b | .cell _ _ b | .cellL _ _ _ b | .lend _ _ _ _ _ b => performed b
    | _ => []

/-- Of the functions `roots` and the closures they make, those that perform
nothing, install no handler, give up no callable (a resumption's cleanups
may perform), and call only closures of such functions made in their own
clauses: what they do does not depend on the handlers around them. The
largest such set: a function that calls itself may be one. -/
partial def quietFns (p : Core.Program) (roots : List Nat) : Std.HashSet Nat := Id.run do
  -- (The functions looked at: the roots and the closures they make.)
  let mut seen : Std.HashSet Nat := {}
  let mut todo := roots
  while !todo.isEmpty do
    let f := todo.head!
    todo := todo.tail!
    if seen.contains f then continue
    seen := seen.insert f
    if let some F := p.fns[f]? then
      for c in F.clauses do todo := made c.body ++ todo
  let mut q := seen
  let mut changed := true
  while changed do
    changed := false
    for fi in seen do
      unless q.contains fi do continue
      let fine := match p.fns[fi]?, (p.sigs[fi]?).join with
        | some F, some s => F.clauses.all fun c =>
          let binds := (c.pats.zipIdx.map fun (pt, j) => patBinds j [] pt).flatten.length
          ok q {} (s.params.size + s.caps.size + binds) c.body
        | _, _ => false
      unless fine do
        q := q.erase fi
        changed := true
  pure q
where
  made : Tm → List Nat
    | .let_ (.closure f _) b => f :: made b
    | .let_ _ b | .call _ _ b | .host _ _ b | .mem _ _ b | .label _ b | .guard _ _ b
    | .cell _ _ b | .cellL _ _ _ b | .lend _ _ _ _ _ b => made b
    | _ => []
  ok (q : Std.HashSet Nat) (known : Std.HashMap Nat Nat) (n : Nat) : Tm → Bool
    | .ret _ | .raise .. => true
    | .let_ (.closure fn _) b => ok q (known.insert n fn) (n + 1) b
    | .let_ _ b | .host _ _ b | .mem _ _ b => ok q known (n + 1) b
    | .call f _ b => calls q known f && ok q known (n + 1) b
    | .tail f _ | .labelTail f | .cellTail _ f | .cellTailL _ _ f => calls q known f
    | .guardTail c f => calls q known c && calls q known f
    | .label f b | .cell _ f b | .cellL _ _ f b | .lend _ _ f _ _ b => calls q known f && ok q known (n + 1) b
    | .guard c f b => calls q known c && calls q known f && ok q known (n + 1) b
    | _ => false
  calls (q : Std.HashSet Nat) (known : Std.HashMap Nat Nat) : Atom → Bool
    | .var v => (known[v]?).any q.contains
    | .int _ => false

/-- The arms of handlers that resume once, last, on every way they give a
value (`resumedLast`), each made a function of its own run in place of its
operation's performing: the program with those functions after its own (at
the arm's signature, giving what it resumes with), each arm's, and of each
operation one serves, the layouts its arguments are taken at. -/
partial def directArms (p : Core.Program) (eff : Effects) : Core.Program × Std.HashMap Nat Nat × Std.HashMap Nat (Array Laid) := Id.run do
  let mut arms : List (Nat × Nat) := []
  for F in p.fns do
    for c in F.clauses do arms := arms ++ served c.body
  arms := arms ++ served p.main
  let n := p.fns.size
  let mut fns := p.fns
  let mut sigs := p.sigs ++ Array.replicate (n - p.sigs.size) none
  let mut names := p.names ++ Array.replicate (n - p.names.size) ""
  let mut direct : Std.HashMap Nat Nat := {}
  let mut takes : Std.HashMap Nat (Array Laid) := {}
  for (o, arm) in arms do
    if direct.contains arm then
      continue
    let some vl := eff.resumedAt[o]? | continue
    let (some s, some F) := ((p.sigs[arm]?).join, p.fns[arm]?) | continue
    let np := s.params.size
    if np == 0 then continue
    -- (Each arm of an operation run in place takes its arguments as the
    -- first does: a perform calls whichever with them.)
    let given := s.params.extract 0 (np - 1)
    if (takes[o]?).any (· != given) then continue
    let some clauses := F.clauses.mapM (fun c => (resumedLast (np - 1) c.body).map fun b => { c with body := b })
      | continue
    direct := direct.insert arm fns.size
    takes := takes.insert o given
    fns := fns.push { clauses }
    sigs := sigs.push (some { s with ret := vl, retPlain := false })
    names := names.push ((p.names[arm]?).getD "")
  pure ({ p with fns, sigs, names }, direct, takes)
where
  served : Tm → List (Nat × Nat)
    | .handle _ ops _ _ b => ops ++ served b
    | .handleTail _ ops _ _ => ops
    | .let_ _ b | .call _ _ b | .host _ _ b | .mem _ _ b | .perform _ _ b | .label _ b | .guard _ _ b
    | .cancel _ b | .cell _ _ b | .cellL _ _ _ b | .lend _ _ _ _ _ b => served b
    | _ => []

/-- The numbers a function gives that builds a tuple of numbers from
nothing: a constant worked out at compile time (`Comptime.literal`), as an
`extern "C" fn`'s signature is (`Parser.parseExternFn`). -/
def literalInts (F : Fn) : Option (List Int) :=
  match F.clauses with
  | [{ body := .let_ (.construct _ as) (.ret _), .. }] => as.mapM fun | .int k => some k | _ => none
  | _ => none

/-- An `extern "C" fn` written in the language, as C calls it: `sym`, which
takes and gives what its C signature says (`kinds`: what it gives, then
what it takes, then 0, each as `Syntax.cKindOf` says it, a struct by its
shape) where the x86-64 System V convention passes it, writes each value C
gives into a slot as the function's
layout has it (a `#[repr(C)]` struct's is C's), calls the function, and
gives back what it gives as C takes it. The runtime is made ready first,
where C calls it in a program of its own (`glo3_enter`); what the function
wrote is flushed before C goes on. One that unwinds (an operation no
handler takes, a label) cannot be told to C: the program says so and stops
(`glo3_export_unwound`), as a `c_callback` does. -/
def bridge (P : Prog) (g : Nat) (sym : String) (kinds : List Int) (pub : Bool) (names boxes : Nat) : E (Array String) := do
  let some s := (P.sigs[g]?).join | throw s!"`{sym}` has no signature"
  let (retK, ks) := match kinds with
    | r :: rest => (r, rest.dropLast)
    | [] => (0, [])
  unless ks.length == s.params.size do throw s!"`{sym}`: its C signature does not say what it takes"
  modify fun st => { st with lines := #[], fresh := 0, entry := #[], stackEnvs := {} }
  label "entry"
  emit "call void @glo3_handlers_from(ptr @glo3_handlers_at)"
  emit s!"call void @glo3_enter(ptr @names, i64 {names}, ptr @boxes, i64 {boxes})"
  let shape? := fun (k : Int) => if Syntax.cShapeLeast ≤ k then some k.toNat else none
  let mut params : Array String := #[]
  let mut ints := 0
  let mut floats := 0
  let retMem := match shape? retK with
    | some sh => (cPieces sh).isNone
    | none => false
  if let some sh := shape? retK then
    if retMem then
      params := params.push s!"ptr sret({cBytes sh}) align {max (Syntax.cShapeAlign sh) 8} %ret"
      ints := 1
  let mut gargs : Array String := #[]
  for ((k, pl), i) in (ks.zip s.params.toList).zipIdx do
    let slot ← fresh "arg"
    emit s!"{slot} = alloca [{alignUp (max pl.size 16) 8} x i8], align {max pl.align 8}"
    match shape? k with
    | some sh =>
      let fits := match cPieces sh with
        | some ps => decide (ints + (ps.filter (!·)).length ≤ 6 && floats + (ps.filter id).length ≤ 8)
        | none => false
      match cPieces sh, fits with
      | some ps, true =>
        for (f, j) in ps.zipIdx do
          params := params.push s!"{pieceTy f} %a{i}_{j}"
          emit s!"store {pieceTy f} %a{i}_{j}, ptr {← at_ slot (8 * j)}, align 8"
          if f then floats := floats + 1 else ints := ints + 1
      | _, _ =>
        params := params.push s!"ptr byval({cBytes sh}) align {max (Syntax.cShapeAlign sh) 8} %a{i}"
        copyBytes slot s!"%a{i}" (Syntax.cShapeSize sh)
    | none =>
      let (ty, attr) :=
        if k == 1000 then ("double", "") else if k == 1001 then ("float", "")
        else if k == Syntax.cPointerKind then ("ptr", "")
        else (s!"i{k.natAbs}", if k.natAbs < 32 then (if 0 < k then " signext" else " zeroext") else "")
      if ty == "double" || ty == "float" then floats := floats + 1 else ints := ints + 1
      params := params.push s!"{ty}{attr} %a{i}"
      emit s!"store {ty} %a{i}, ptr {slot}, align 8"
    -- (As the function takes it: a scalar as itself, else its slot.)
    match scalarTy pl.lay with
    | some ty =>
      let v ← fresh
      emit s!"{v} = load {ty}, ptr {slot}, align {alignOf ty}"
      gargs := gargs.push s!"{ty} {v}"
    | none => gargs := gargs.push s!"ptr {slot}"
  let rs ← fresh "given"
  emit s!"{rs} = alloca [{alignUp (max s.ret.size 16) 8} x i8], align {max s.ret.align 8}"
  let raw ← callCode P (some g) s!"@f{g}" "null" s.params.toList (fun _ => pure gargs.toList) s.ret rs false false
  let st ← statusOf s.ret raw
  let ok ← freshLabel "given"
  let bad ← freshLabel "unwound"
  emit s!"br i1 {st}, label %{bad}, label %{ok}"
  label bad
  emit "call void @glo3_export_unwound()"
  emit "unreachable"
  label ok
  if let some v ← valueOf s.ret raw then storeGiven rs s.ret v
  emit "call void @glo3_flush()"
  -- (What it gives, as C takes it.)
  let cret ← match shape? retK with
    | some sh =>
      match cPieces sh with
      | none =>
        copyBytes "%ret" rs (Syntax.cShapeSize sh)
        emit "ret void"
        pure "void"
      | some ps =>
        let ty := piecesTy ps
        let mut agg := "poison"
        for (f, j) in ps.zipIdx do
          let v ← fresh
          emit s!"{v} = load {pieceTy f}, ptr {← at_ rs (8 * j)}, align 8"
          if ps.length == 1 then agg := v
          else
            let a ← fresh
            emit s!"{a} = insertvalue {ty} {agg}, {pieceTy f} {v}, {j}"
            agg := a
        emit s!"ret {ty} {agg}"
        pure ty
    | none =>
      if retK == 0 then
        emit "ret void"
        pure "void"
      else
        let (ty, attr) :=
          if retK == 1000 then ("double", "") else if retK == 1001 then ("float", "")
          else if retK == Syntax.cPointerKind then ("ptr", "")
          else (s!"i{retK.natAbs}", if retK.natAbs < 32 then (if 0 < retK then "signext " else "zeroext ") else "")
        let v ← fresh
        emit s!"{v} = load {ty}, ptr {rs}, align 8"
        emit s!"ret {ty} {v}"
        pure s!"{attr}{ty}"
  let linkage := if pub then "" else "internal "
  pure (#[s!"; {sym}: C's way into @f{g}", s!"define {linkage}{cret} @\"{sym}\"({", ".intercalate params.toList}) \{"]
    ++ (← get).lines ++ #["}", ""])

/-- The module of a lowered program: every function with a signature that
`main` reaches, and an entry that runs `main` and shows what it gives. For
`target`, it says so (its triple and data layout); with none, it is for
the machine clang is on. With `debug`, what the debugger is told of the
source (`Debug`); without, nothing of it is written. With `exports` (each
`extern "C" fn`: its function, symbol, signature's function, VM entry and
whether it is `pub`), a bridge C calls for each (`bridge`); a `library`
has no entry: C calls those. -/
def module (p : Core.Program) (ctorNames : Array String) (target : Option Target := none)
    (debug : Option Debug := none) (exports : List (Nat × String × Nat × Option Nat × Bool) := [])
    (library : Bool := false) : Except String String := do
  -- (The arms run in place, as functions of their own after the program's.)
  let effects := effectsOf p
  let (p, direct, directTakes) := directArms p effects
  let bx : Std.HashMap String Nat := p.boxes.zipIdx.foldl (fun m ((k, _), i) => m.insert k i) {}
  let arity := fun (fn : Nat) => match (p.sigs[fn]?).join with
    | some s => s.params.size
    | none => 0
  let esc := escapingParams p
  let written := writtenParams p
  let once := (namedAt p).fold (fun s f k => if k == 1 then s.insert f else s) {}
  let asksNames := p.fns.any (·.clauses.any (asks 9 ·.body)) || asks 9 p.main
  let bridges : Std.HashMap Nat String := exports.foldl (fun m (g, sym, _, entry, _) =>
    let m := m.insert g sym
    match entry with
    | some e => m.insert e sym
    | none => m) {}
  let P : Prog := { sigs := p.sigs, drops := p.drops, esc, written, asksNames, fnName := fun fi => (p.names[fi]?).getD "", arity, fns := p.fns, cold := divergingFns p, once, loops := selfNamed p, cyclic := cyclicFns p, effects, direct, directTakes, quiet := quietFns p (direct.fold (fun l _ g => g :: l) []), performs := performedBy p (directTakes.fold (fun s o _ => s.insert o) {}), boxes := p.boxes, boxIx := fun k => bx.getD k 0, debug, bridges }
  -- (`main` calls its function: what it gives is the program's. A library
  -- has none.)
  let entry ← if library then pure none else match p.main with
    | .let_ (.closure f []) (.tail (.var 0) []) => pure (some f)
    | _ => throw "not built natively yet: a `main` that is not a call of its function"
  -- (Only the functions `main` and C reach are written: LLVM would drop the
  -- rest, after reading them.)
  let reach : Std.HashSet Nat := (entry.toList ++ exports.map (·.1)).foldl (fun s f => s.union (reachedFns p f)) {}
  let reach := direct.fold (fun s arm g => if s.contains arm then s.insert g else s) reach
  let names := Bytecode.Encode.list Bytecode.Encode.string ctorNames.toList
  let boxes := Bytecode.Encode.list (fun ((_, l) : String × Laid) =>
    Bytecode.Encode.nat l.size ++ Bytecode.Encode.nat l.align ++ Bytecode.Encode.lay P.boxIx l.lay) p.boxes.toList
  let namesLen := names.length
  let boxesLen := boxes.length
  let go : E (Array String) := do
    -- (The compile unit, of the program's file.)
    if let some D := debug then
      let f ← Debug.file D.main
      let cu ← Debug.distinct s!"!DICompileUnit(language: DW_LANG_Rust, file: !{f}, producer: \"glorious\", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug)"
      modify fun st => { st with cu }
    let mut out : Array String := #[]
    for (F, fi) in p.fns.toList.zipIdx do
      unless reach.contains fi do continue
      if let some s := (p.sigs[fi]?).join then
        let body ← try function P fi F s
          catch e => throw s!"{e} (in `{(p.names[fi]?).getD s!"function {fi}"}`)"
        out := out ++ #[s!"; @f{fi}: {(p.names[fi]?).getD ""}"] ++ body ++ #[""]
    -- (The copies asked for, and those they ask for in turn.)
    let mut k := 0
    while k < (← get).keys.size do
      if let some (fi, spec@(_ :: _)) := (← get).keys[k]? then
        if let (some F, some s) := (p.fns[fi]?, (p.sigs[fi]?).join) then
          out := out ++ #[s!"; @c{k}: a copy of @f{fi}"] ++ (← function P fi F s s!"@c{k}" spec) ++ #[""]
      k := k + 1
    -- (A callable given up where it is not known: by its code, its
    -- function's drop given what it captured; else, a resumption, its
    -- fiber's cleanups run. Each copy of a function is its function.)
    unless P.drops.isEmpty do
      modify fun st => { st with lines := #[], fresh := 0, entry := #[], stackEnvs := {} }
      label "entry"
      let mut codes : List (String × Nat) := []
      for (fn, _) in P.drops do
        if reach.contains fn then codes := codes ++ [(s!"@f{fn}", fn)]
      let keys := (← get).keys
      for ((fi, spec), ck) in keys.toList.zipIdx do
        if !spec.isEmpty && (P.drops.lookup fi).isSome then codes := codes ++ [(s!"@c{ck}", fi)]
      for ((name, fn), i) in codes.zipIdx do
        let c ← fresh
        emit s!"{c} = icmp eq ptr %code, {name}"
        emit s!"br i1 {c}, label %drop{i}, label %next{i}"
        label s!"drop{i}"
        if let some d := P.drops.lookup fn then
          let caps := ((P.sigs[fn]?).join.map (·.caps)).getD #[]
          let (cf, _, _) := capsOf caps
          let u : Laid := ⟨.fields 0 [], 0, 1⟩
          let unit ← entrySlot u
          let raw ← callCode P (some d) s!"@f{d}" "null" caps.toList (fun ps => (ps.zip cf).mapM fun (pl, (off, _)) => do
              let q ← at_ "%env" off
              match scalarTy pl.lay with
              | some ty =>
                let x ← fresh
                emit s!"{x} = load {ty}, ptr {q}, align {alignOf ty}"
                pure s!"{ty} {x}"
              | none => pure s!"ptr {q}") u unit false false
          let st ← statusOf (((P.sigs[d]?).join.map (·.ret)).getD u) raw
          emit "call i1 @glo3_env_release(ptr %env)"
          emit s!"ret i1 {st}"
        label s!"next{i}"
      -- (Captures in a block of the heap freed; of a resumption, its
      -- fiber's cleanups run: as the word before them says, `releaseEnv`.)
      emit "%a = ptrtoint ptr %env to i64"
      emit "%b = and i64 %a, 8"
      emit "%inframe = icmp eq i64 %b, 0"
      emit "br i1 %inframe, label %released, label %given"
      label "given"
      emit "%u = call i1 @glo3_give_up(ptr %env)"
      emit "ret i1 %u"
      label "released"
      emit "ret i1 false"
      let st ← get
      out := out ++ #["define internal fastcc i1 @glo3_drop_callable(ptr %code, ptr %env) {"] ++ st.lines.take 1 ++ st.entry ++ st.lines.drop 1 ++ #["}", ""]
    -- (How C calls a callable of so many whole numbers that gives one,
    -- `glo3_callback`: told where it unwound.)
    for n in List.range 6 do
      let ps := (List.range n).map (s!"i64 %a{·}")
      out := out ++ #[s!"define internal i64 @glo3_adapt{n}(ptr %code, ptr %env, i64 %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4, ptr %unwound) \{",
        s!"  %r = call fastcc \{i1, i64} %code({", ".intercalate ("ptr %env" :: ps)})",
        "  %u = extractvalue {i1, i64} %r, 0", "  %b = zext i1 %u to i8", "  store i8 %b, ptr %unwound, align 1",
        "  %v = extractvalue {i1, i64} %r, 1", "  ret i64 %v", "}", ""]
    -- (Character `i` of the name of the function code is of, each copy its
    -- function's; -1 past its end, and for code of no function named. Only
    -- where the program asks a callable's name, host operation 9: the
    -- table names every function, which keeps each in the module.)
    -- (Read from before the code, where every callable's code has its
    -- name, `namePrefix`; -1 past its end, and of no code.)
    out := out ++ (if !P.asksNames then #["define internal i64 @glo3_fn_name_at(ptr %code, i64 %i) {", "entry:", "  ret i64 -1", "}"] else #[
      "define internal i64 @glo3_fn_name_at(ptr %code, i64 %i) {",
      "entry:",
      "  %none = icmp eq ptr %code, null",
      "  br i1 %none, label %past, label %named",
      "named:",
      "  %lenat = getelementptr inbounds i8, ptr %code, i64 -8",
      "  %len = load i64, ptr %lenat, align 1",
      "  %in = icmp ult i64 %i, %len",
      "  br i1 %in, label %char, label %past",
      "char:",
      "  %back = sub i64 %len, %i",
      "  %off = mul i64 %back, -4",
      "  %at = getelementptr inbounds i8, ptr %lenat, i64 %off",
      "  %c = load i32, ptr %at, align 1",
      "  %w = zext i32 %c to i64",
      "  ret i64 %w",
      "past:",
      "  ret i64 -1",
      "}"])
    out := out.push ""
    -- (C's way into each `extern "C" fn`.)
    for (g, sym, sig, _, pub) in exports do
      let some kinds := (p.fns[sig]?).bind literalInts
        | throw s!"the C signature of `{sym}` is not worked out"
      out := out ++ (← bridge P g sym kinds pub namesLen boxesLen)
    let some entry := entry | pure (out ++ (← get).extra)
    -- The entry: the program's function called, what it gives shown.
    let some s := (p.sigs[entry]?).join | throw "main has no signature"
    modify fun st => { st with lines := #[], fresh := 0 }
    label "entry"
    -- (What `main` gives is kept till the program ends, what it holds
    -- with it, `@glo3_main_result`: nothing is destroyed after `main`.)
    emit s!"%v = call ptr @glo3_alloc(i64 {max s.ret.size 1}, i64 {max s.ret.align 1})"
    emit "store ptr %v, ptr @glo3_main_result, align 8"
    let raw ← callCode P (some entry) s!"@f{entry}" "null" [] (fun _ => pure []) s.ret "%v" false false
    -- (Unwinding out of `main`: what no handler or label took.)
    let st ← statusOf s.ret raw
    emit s!"br i1 {st}, label %unwind, label %given"
    label "unwind"
    wrong
    label "given"
    if let some v ← valueOf s.ret raw then storeGiven "%v" s.ret v
    let d ← descOf P.boxIx s.ret.lay
    emit s!"call void @glo3_result(ptr %v, ptr {d})"
    emit "ret void"
    out := out ++ #["define void @glo3_entry() {"] ++ (← get).lines ++ #["}", ""]
    pure (out ++ (← get).extra)
  let (fns, st) ← go.run {}
  let globals := #[
    s!"@glo3_scratch = private global [{scratchSize} x i8] zeroinitializer, align 16",
    "@glo3_main_result = global ptr null, align 8",
    s!"@names = private constant [{names.length} x i8] {bytesLit names}",
    s!"@boxes = private constant [{boxes.length} x i8] {bytesLit boxes}"]
    ++ st.descs.zipIdx.map (fun (d, i) => s!"@desc{i} = private constant [{d.length} x i8] {bytesLit d}")
    ++ p.statics.toArray.zipIdx.map fun (bs, i) => s!"@static{i} = private global [{max bs.length 1} x i8] {bytesLit (if bs.isEmpty then [0] else bs)}"
  let decls := #[
    "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)",
    "declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)",
    "declare void @glo3_free(ptr allocptr nocapture) allockind(\"free\") \"alloc-family\"=\"glo3\"",
    -- (What it grows a block by is zero, as the machines' is: not C's
    -- `realloc` to LLVM, which would take those bytes for undefined.)
    "declare noalias ptr @glo3_realloc(ptr, i64, i64)",
    "declare void @glo3_flush()",
    "declare i32 @fflush(ptr)",
    "declare double @llvm.sqrt.f64(double)",
    "declare void @glo3_wrong() noreturn cold",
    -- (An allocation LLVM knows as one: one nothing reads is not made.)
    "declare noalias ptr @glo3_alloc(i64, i64 allocalign) allockind(\"alloc,uninitialized,aligned\") allocsize(0) \"alloc-family\"=\"glo3\"",
    "declare noalias ptr @glo3_alloc_zeroed(i64, i64 allocalign) allockind(\"alloc,zeroed,aligned\") allocsize(0) \"alloc-family\"=\"glo3\"",
    "declare void @glo3_float(i64, ptr)",
    "declare void @glo3_write(ptr, ptr)",
    "declare void @glo3_read(ptr)",
    "declare void @glo3_char(i64)",
    "declare void @glo3_line()",
    "declare void @glo3_result(ptr, ptr)",
    "@glo3_scopes = internal thread_local(localexec) global i64 0, align 8",
    "declare void @glo3_unwind_to(i64)",
    "declare i64 @glo3_target()",
    "declare void @glo3_clear()",
    "declare ptr @glo3_save()",
    "declare void @glo3_restore(ptr)",
    "declare void @glo3_discard(ptr)",
    "declare void @glo3_raise(i64, ptr)",
    "declare i64 @glo3_op()",
    "declare ptr @glo3_payload()",
    "declare ptr @glo3_fiber_new(ptr, ptr, ptr, i64)",
    "declare i64 @glo3_callback(ptr, ptr, ptr)",
    "declare i64 @glo3_heap_new(ptr, i64)",
    "declare void @glo3_heap_take(i64, ptr, i64)",
    "declare void @glo3_heap_put(i64, ptr, i64)",
    "declare void @glo3_heap_coming()",
    "declare ptr @glo3_fiber_data(ptr)",
    "declare i64 @glo3_fiber_run(ptr, ptr)",
    -- (A `bool` as C takes it: widened by the caller, as macOS on Apple
    -- silicon asks.)
    "declare void @glo3_fiber_finish(ptr, i1 zeroext) noreturn",
    "declare ptr @glo3_perform(i64, ptr)",
    "declare i64 @glo3_fiber_op(ptr)",
    "declare ptr @glo3_fiber_payload(ptr)",
    "declare void @glo3_fiber_free(ptr)",
    "declare i1 @glo3_cancel_callable(ptr)",
    "declare ptr @glo3_env_alloc(i64, i64)",
    "declare i1 @glo3_env_release(ptr)",
    "declare i1 @glo3_give_up(ptr)",
    "declare noalias ptr @glo3_realloc_unset(ptr, i64, i64)",
    "declare i32 @memcmp(ptr nocapture, ptr nocapture, i64) nounwind willreturn memory(argmem: read)",
    "declare void @glo3_unwind_cancel()",
    -- (Handlers run in place, `handled`: the running stack's innermost, in
    -- a slot of the module's the runtime is given; one of an operation
    -- among them, from the innermost out, its record and its arm's code, or
    -- none.)
    "@glo3_handlers = internal thread_local(localexec) global ptr null, align 8",
    "declare ptr @llvm.threadlocal.address.p0(ptr)",
    "define internal ptr @glo3_handlers_at() {",
    "  %a = call ptr @llvm.threadlocal.address.p0(ptr @glo3_handlers)",
    "  ret ptr %a",
    "}",
    "declare void @glo3_handlers_from(ptr)",
    "define internal fastcc {ptr, ptr} @glo3_near(ptr %top, i64 %op) alwaysinline {",
    "entry:",
    "  br label %handler",
    "handler:",
    "  %h = phi ptr [%top, %entry], [%prev, %next]",
    "  %none = icmp eq ptr %h, null",
    "  br i1 %none, label %missed, label %arms",
    "arms:",
    "  %nat = getelementptr inbounds i8, ptr %h, i64 8",
    "  %n = load i64, ptr %nat, align 8",
    "  br label %arm",
    "arm:",
    "  %i = phi i64 [0, %arms], [%i1, %other]",
    "  %more = icmp ult i64 %i, %n",
    "  br i1 %more, label %look, label %next",
    "look:",
    "  %off = shl i64 %i, 4",
    "  %at0 = getelementptr inbounds i8, ptr %h, i64 32",
    "  %at = getelementptr inbounds i8, ptr %at0, i64 %off",
    "  %o = load i64, ptr %at, align 8",
    "  %hit = icmp eq i64 %o, %op",
    "  br i1 %hit, label %found, label %other",
    "other:",
    "  %i1 = add i64 %i, 1",
    "  br label %arm",
    "next:",
    "  %prev = load ptr, ptr %h, align 8",
    "  br label %handler",
    "found:",
    "  %codeat = getelementptr inbounds i8, ptr %at, i64 8",
    "  %code = load ptr, ptr %codeat, align 8",
    "  %r0 = insertvalue {ptr, ptr} poison, ptr %h, 0",
    "  %r1 = insertvalue {ptr, ptr} %r0, ptr %code, 1",
    "  ret {ptr, ptr} %r1",
    "missed:",
    "  ret {ptr, ptr} zeroinitializer",
    "}",
    "declare ptr @glo3_far(i64, ptr)",
    "declare void @glo3_far_back(ptr)",
    "declare void @glo3_arm_left(i64)",
    "declare zeroext i1 @glo3_handler_left(i64)",
    "declare zeroext i1 @glo3_abandoning()",
    "declare i32 @glo3_start(ptr, i64, ptr, i64, ptr, i32, ptr)",
    "declare void @glo3_enter(ptr, i64, ptr, i64)",
    "declare void @glo3_export_unwound() noreturn cold"]
    ++ (["sadd", "ssub", "smul", "uadd", "usub", "umul"].flatMap fun op =>
      ["i8", "i16", "i32", "i64", "i128"].map fun ty => s!"declare \{{ty}, i1} @llvm.{op}.with.overflow.{ty}({ty}, {ty})")
  let main := if library then #[] else #["define i32 @main(i32 %argc, ptr %argv) {",
    "  call void @glo3_handlers_from(ptr @glo3_handlers_at)",
    s!"  %r = call i32 @glo3_start(ptr @names, i64 {names.length}, ptr @boxes, i64 {boxes.length}, ptr @glo3_entry, i32 %argc, ptr %argv)",
    "  ret i32 %r", "}"]
  -- (A C function the runtime or the module declares too, by its name, is
  -- not declared again: `memcmp`, which `mem_differ` calls.)
  let named := fun (d : String) => ((d.splitOn "(").head?.getD d).splitOn "@" |>.getLast?
  let cdecls := st.cdecls.filter fun d => !decls.any fun d' => named d' == named d
  let header := match target with
    | some t => #[s!"target datalayout = \"{t.dataLayout}\"", s!"target triple = \"{t.llvmTriple}\"", ""]
    | none => #[]
  -- (What the debugger is told: the metadata, the compile unit, and which
  -- debug information it is, CodeView on Windows.)
  let dbg := match debug with
    | none => #[]
    | some _ =>
      let n := st.mds.size
      let version := match target with
        | some t => if t.os == "windows" then "!{i32 2, !\"CodeView\", i32 1}"
          else if t.os == "macos" then "!{i32 7, !\"Dwarf Version\", i32 4}" else "!{i32 7, !\"Dwarf Version\", i32 5}"
        | none => "!{i32 7, !\"Dwarf Version\", i32 5}"
      #["", "declare void @llvm.dbg.declare(metadata, metadata, metadata)", "",
        s!"!llvm.dbg.cu = !\{!{st.cu}}", s!"!llvm.module.flags = !\{!{n}, !{n + 1}}"]
        ++ st.mds.zipIdx.map (fun (m, i) => s!"!{i} = {m}")
        ++ #[s!"!{n} = {version}", s!"!{n + 1} = !\{i32 2, !\"Debug Info Version\", i32 3}"]
  pure ("\n".intercalate (header ++ globals ++ #[""] ++ decls ++ cdecls ++ #[""] ++ fns ++ main ++ dbg).toList ++ "\n")

end Glorious.Native
