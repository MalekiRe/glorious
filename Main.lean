module

public import Glorious.Driver
public import Glorious.Lower.Typed
public import Glorious.Target
public import Glorious.Store
public import Std.Async.TCP
public import Glorious.Cases
public import Glorious.Checks
public import Glorious.Bytecode.Encode
public import Glorious.Native
public import Glorious.Formal.FromCompiler

/-!
# Command line

* `glorious run FILE [INPUT...]` runs a program on the bytecode machine, printing
  what it writes as it writes it. The integers after the file are its input.
* `glorious check FILE [INPUT...]` runs it on both machines and reports whether
  they agree.
* `glorious build FILE OUT` compiles it to a bytecode file for the Rust VM.
* `glorious serve` compiles for the other commands, keeping what it can
  between compiles; `run` and `build` ask it where it runs.
* `glorious watch FILE [INPUT...]` compiles and runs it again on every change.
* `glorious exe FILE OUT` writes an executable of the program's own with no
  other tool: the VM with the program at its end, loaded ahead of time (it
  is interpreted). Needs the VM built.
* `glorious native [-g] FILE OUT [--target TRIPLE]` builds it as a program of
  its own: its lowered Core as LLVM IR (`Glorious/Native.lean`,
  `docs/abi-3.md`), compiled by clang and linked with the runtime
  (`vm/src/rt3.rs`), with wild where it is installed; `OUT.ll` is the IR.
  Needs `clang`, and the VM built (`cargo build --release` in `vm`). For
  another machine (`x86_64-unknown-linux-gnu`, `aarch64-unknown-linux-gnu`,
  `x86_64-apple-darwin`, `aarch64-apple-darwin`, `x86_64-pc-windows-msvc`):
  the object `OUT.o` (`OUT.obj` for Windows), the runtime built for it
  (`cargo build --release --lib --target TRIPLE`, which it runs where that
  is not built), and linked where a linker for it is found; else it says
  what command links them.
  With `--lib`, `OUT` is a static library for C to link against (with
  `-lpthread -ldl -lm`): the runtime and the program's `extern "C" fn`s,
  which C calls, and no `main` (the program need not write one).
  `FILE.ll`: the IR a `glorious native` or `glorious natives` wrote, built
  without compiling the program again.
* `glorious natives` writes, of each program named on a line of its input
  (`STEM.glorious`, or `STEM.gbc` beside it), the IR `glorious native`
  writes, to `STEM.ll`: compiled side by side in one process, the prelude
  checked once for all of them. It says each line again when it is done.
* `glorious headers FILE OUT.h` writes a C header declaring the program's
  `#[repr(C)]` structs and its `pub extern "C" fn`s.
  With `-g`, with debug information (`Native.Debug`): a debugger breaks on
  a line of the program, names its functions and lines in a backtrace, and
  shows its locals; built without optimizing, as C's `-g` is.
* `glorious cases DIR` writes every test program, with its bytecode where it
  compiles, for what runs them from outside.
* `glorious library DIR` checks the prelude and the library once, from
  nothing, into `DIR`, for many compiles of programs each compiled once
  (`ci/expect.sh`, `conformance/run.sh`): each told `GLORIOUS_SHARED=DIR`
  takes them from there, whether or not `GLORIOUS_FRESH` is set, and keeps
  nothing for a later compile.
* `glorious formal [--dump] FILE` runs the Lean-verified formal Core checkers
  (`checkProgram`, `checkUseProgram`, `checkRegionsProgram`) on the compiler's
  emitted Core (`Compiled.checked`) via `Glorious.Formal.FromCompiler`.
* `glorious selftest [VM]` runs the test programs on the Core machine and the
  Lean bytecode machine, and on the Rust VM if its path is given; then what
  `Glorious/Checks.lean` asks; then says how many of the programs compile,
  are typed and are lowered. The programs are gone through side by side,
  `GLORIOUS_JOBS` at a time (default: as many as there are cores); `glorious
  cases` too.
-/

public section

open Glorious

/-- Run a machine until it stops, counting steps. -/
partial def runToEnd {σ : Type} (step : σ → Step σ Result) (s : σ) (steps : Nat := 0) :
    Step σ Result × Nat :=
  match step s with
  | .next s' => runToEnd step s' (steps + 1)
  | r => (r, steps + 1)

@[noinline] unsafe def sameOutputImpl (a b : List Value) : Bool := ptrEq a b

/-- Is this the very output seen before (so nothing was written since)?
Answered `false` where it cannot be told, and then what is new is looked for. -/
@[implemented_by sameOutputImpl] def sameOutput (a b : List Value) : Bool := let _ := (a, b); false

/-- Run the bytecode machine, printing each value as soon as it is written.
(The output is walked only where the step wrote some: most write none.) -/
partial def runStreaming (names : Array String) (bytecode : Bytecode.Program)
    (c : Bytecode.Config) (printed : Nat) (seen : List Value := []) : IO (Step Bytecode.Config Result) := do
  let out := c.world.output
  let printed ← if sameOutput out seen then pure printed else do
    for v in out.drop printed do
      IO.println (showValue names v)
    pure out.length
  match Bytecode.stepIO bytecode c with
  | .next c' => runStreaming names bytecode c' printed out
  | r => pure r

/-- The configuration at which a Core program has no next step. -/
partial def stuckAt (p : Core.Program) (cfg : Core.Config) : Core.Config :=
  match Core.stepIO p cfg with
  | .next cfg' => stuckAt p cfg'
  | _ => cfg

/-- What a compile refused, each error a line of its own with `pre` before
it (`Check.sortedErrors`). -/
def errorLines (pre e : String) : String := "\n".intercalate ((e.splitOn "\n").map (pre ++ ·))

def usage : String :=
  "usage: glorious run FILE [INPUT...]\n       glorious check FILE [INPUT...]\n" ++
  "       glorious watch FILE [INPUT...]   (compile and run again on every change)\n" ++
  "       glorious build FILE OUT\n" ++
  "       glorious formal [--dump] FILE\n" ++
  "       glorious selftest [VM]"

/-- How many locals each function starts with, its arguments and what its
closure captured, and one more; zero where its types do not say. What runs
the bytecode does not need this: it is for what rewrites it. -/
def startLocals (c : Compiled) : List Nat :=
  -- (Each function's first signature, found once: not looked for among
  -- them all for each function.)
  let first : Std.HashMap Nat Nat := match c.types.get with
    | some types => types.sigs.foldl (init := {}) fun m entry =>
      m.insertIfNew entry.fn (entry.sig.params.length + entry.sig.caps.length + 1)
    | none => {}
  (List.range c.core.fns.size).map fun i => first.getD i 0

/-- The bytes of a compiled program's bytecode file. -/
def bytecodeBytes (c : Compiled) : ByteArray :=
  ⟨((Bytecode.Encode.file c.ctorNames.toList (compile c.core)
    ++ Bytecode.Encode.list Bytecode.Encode.nat (startLocals c)).map Nat.toUInt8).toArray⟩

def writeBytecode (c : Compiled) (out : System.FilePath) : IO Unit :=
  IO.FS.writeBinFile out (bytecodeBytes c)

/-- What the commands that go through every test program ask of one: all of
it found by compiling the program once. -/
structure Outcome where
  /-- What the Lean machines give, or why the program does not compile; empty
  where they were not asked. -/
  lean : String := ""
  /-- Why it does not compile. -/
  error : Option String := none
  /-- Its bytecode file. -/
  bytes : Option ByteArray := none
  /-- Whether its Core's types were found (`Hints`), and whether it is
  lowered by them (`Lower.lowered`). -/
  typed : Bool := false
  lowered : Bool := false
  /-- Run on the Core machine: the cleanups installed, those started, and those
  left in resumptions never taken (`Core.cleanup_accounting`). -/
  cleanups : Option (Nat × Nat × Nat) := none
  deriving Inhabited

/-- Compile a test program, and with `run` run it on the Lean machines. -/
def outcome (run : Bool) (c : Case) (files : List (List String × String)) (few : Bool := false) : Outcome :=
  match compileSource c.src true files few with
  | .error e => { lean := errorLines "error: " e, error := some e }
  | .ok compiled =>
    -- (An example, a program as long as it needs, is given more steps, and
    -- more again on bytecode.)
    { lean := if run then evalCompiled compiled c.input (fuel := if few then 500000 else 200000) (vmScale := if few then 200 else 20) else ""
      lowered := compiled.lowered
      bytes := some (bytecodeBytes compiled)
      typed := compiled.types.get.isSome
      cleanups := if run then cleanupsOf compiled.core c.input else none }

/-- What every program starts from, the prelude and the library checked,
found before the programs are gone through side by side: each would find it
again for itself otherwise. -/
def warm : IO Unit := do
  let ok := fun (t : Thunk (Except String (Nat × Check.St))) =>
    Task.spawn fun _ => match t.get with
      | .ok _ => true
      | .error _ => false
  for t in [ok checkedPrelude, ok checkedStd] do
    let _ ← IO.wait t

/-- How many programs are compiled at a time: `GLORIOUS_JOBS`, else `JOBS`, or as many
as the machine has cores. -/
def compileJobs : IO Nat := do
  let cores := (System.Platform.Internal.getHardwareConcurrency ()).toNat
  let gj := (← IO.getEnv "GLORIOUS_JOBS").bind String.toNat?
  let j := (← IO.getEnv "JOBS").bind String.toNat?
  pure (max 1 ((gj.orElse fun _ => j).getD cores))

/-- `f` of each of a list, `compileJobs` at a time, in the list's order:
each of that many threads takes the next not yet taken when it is done with
one, so that no more are begun than are being worked on. (Not one task each:
where a task waits for another, as a compile waits for its own parts, the
runtime starts one more beside it, and the programs, given all at once,
would nearly all be begun at once, each holding what it has made so far.) -/
def sideBySideIO {α β : Type} [Inhabited β] (xs : Array α) (f : α → IO β) : IO (Array β) := do
  let next ← IO.mkRef 0
  let lanes ← (Array.range (min (← compileJobs) xs.size)).mapM fun _ => IO.asTask (prio := .dedicated) do
    let mut got : Array (Nat × β) := #[]
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      let some x := xs[i]? | break
      got := got.push (i, ← f x)
    pure got
  let mut out := Array.replicate xs.size default
  for lane in lanes do
    for (i, y) in ← IO.ofExcept (← IO.wait lane) do
      out := out.set! i y
  pure out

/-- The same thing found for each of a list, side by side (`sideBySideIO`). -/
def sideBySide {α β : Type} [Inhabited β] (xs : List α) (f : α → β) : IO (Array β) :=
  sideBySideIO xs.toArray fun x => pure (f x)

/-- The same, saying how long each took, in milliseconds: for finding what
is slow. -/
def sideBySideTimed {α β : Type} [Inhabited β] (xs : List α) (f : α → β) : IO (Array (β × Nat)) :=
  sideBySideIO xs.toArray fun x => do
    let before ← IO.monoMsNow
    let y := f x
    let after ← IO.monoMsNow
    pure (y, after - before)

/-- What was found of each, put back in the order of the list: `order` is
the list's entries with their places, in the order they were gone through. -/
def placed {α β : Type} [Inhabited β] (order : List (α × Nat)) (found : Array β) (n : Nat) : Array β :=
  (order.zip found.toList).foldl (fun acc ((_, i), b) => acc.set! i b) (Array.replicate n default)

/-- How long, in milliseconds, a program's run on the Lean machines takes
for it to be one `GLORIOUS_SLOW` runs on them in turn. -/
def slowMs : Nat := 30000

/-- How many programs the Rust VM is run on at a time. -/
def vmJobs : IO Nat := do
  pure (((← IO.getEnv "GLORIOUS_JOBS").bind String.toNat?).getD 16)

/-- The expectation at the top of an example file: an optional `// input: ...`
line, then `// expect:` followed by one comment line per line of output. -/
def parseExpectation (src : String) : Option (List Int × String) := Id.run do
  let mut input : List Int := []
  let mut expect : Array String := #[]
  let mut found := false
  for line in src.splitOn "\n" do
    if !line.startsWith "//" then break
    if line.startsWith "// input:" then
      input := ((line.drop 9).toString.splitOn " ").filterMap String.toInt?
    else if line.startsWith "// expect:" then
      found := true
    else if found then
      expect := expect.push (line.drop 3).toString
  if found then some (input, "\n".intercalate expect.toList) else none

/-- Where the bytes `bs` stop being UTF-8: the place of the first byte that
begins no character, or begins one its bytes do not finish (one too long,
a surrogate's, past U+10FFFF); none where they are UTF-8 throughout. -/
def notUtf8At (bs : ByteArray) : Option Nat := Id.run do
  let mut i := 0
  while i < bs.size do
    let b := bs[i]!.toNat
    -- (How many bytes follow, and the least and most the second may be.)
    let (more, lo, hi) :=
      if b < 0x80 then (0, 0x80, 0xBF)
      else if 0xC2 ≤ b && b ≤ 0xDF then (1, 0x80, 0xBF)
      else if b == 0xE0 then (2, 0xA0, 0xBF)
      else if b == 0xED then (2, 0x80, 0x9F)
      else if 0xE1 ≤ b && b ≤ 0xEF then (2, 0x80, 0xBF)
      else if b == 0xF0 then (3, 0x90, 0xBF)
      else if 0xF1 ≤ b && b ≤ 0xF3 then (3, 0x80, 0xBF)
      else if b == 0xF4 then (3, 0x80, 0x8F)
      else (4, 0, 0)
    if more == 4 || (more > 0 && i + more ≥ bs.size) then return some i
    for k in [1:more + 1] do
      let c := bs[i + k]!.toNat
      if (k == 1 && (c < lo || c > hi)) || (k > 1 && (c < 0x80 || c > 0xBF)) then return some i
    i := i + more + 1
  pure none

/-- A program's text, from `file`; where it is not UTF-8, refused at the
line and column of the first byte that is not (columns counted in
characters, as the lexer counts them). -/
def readSource (file : System.FilePath) : IO String := do
  let bs ← IO.FS.readBinFile file
  match String.fromUTF8? bs with
  | some text => pure text
  | none =>
    let at_ := (notUtf8At bs).getD bs.size
    let before := (String.fromUTF8? (bs.extract 0 at_)).getD ""
    let lines := before.splitOn "\n"
    let col := ((lines.getLast?.getD "").length) + 1
    throw (IO.userError s!"{file}: {lines.length}:{col}: the text is not UTF-8 here: the byte 0x{String.ofList (Nat.toDigits 16 bs[at_]!.toNat)} begins no character, or one its bytes do not finish")

/-- The texts of the modules of the program at `path` that are files of their
own, each with its path as a module. The module `child` of a module whose
modules are in the directory `D` is the file `D/child/child.glorious`, and its
own modules are in `D/child`. -/
partial def moduleFiles (path : System.FilePath) : IO (List (List String × String)) := do
  let root := path.parent.getD "."
  let rec load (here : List String) (src : String) : IO (List (List String × String)) := do
    let named ← match Syntax.fileModules src with
      | .ok named => pure named
      | .error _ => pure []
    let mut out : List (List String × String) := []
    for rel in named do
      let whole := here ++ rel
      let name := whole.getLast!
      let dir := whole.foldl (fun (dir : System.FilePath) (seg : String) => dir / seg) root
      let file := dir / s!"{name}.glorious"
      if ← file.pathExists then
        let text ← readSource file
        out := out ++ [(whole, text)] ++ (← load whole text)
    pure out
  load [] (← readSource path)

instance : Nonempty Syntax.Fixities := ⟨{}⟩

/-- What some compiles keep is kept in this many files, by its keys
(`shardOf`): each written on a thread of its own, and only those something
was made anew in. -/
def keptShards : Nat := 8

def shardOf (k : UInt64) : Nat := (k % keptShards.toUInt64).toNat

/-- What compiles are writing to keep, waited for before the process ends. -/
initialize keeping : IO.Ref (Array (Task (Except IO.Error Unit))) ← IO.mkRef #[]

/-- Wait for what is being kept to be written: until none is left, as one
may start others. -/
def waitKept : IO Unit := do
  let mut waited := 0
  while waited < (← keeping.get).size do
    let _ ← IO.wait (← keeping.get)[waited]!
    waited := waited + 1
  keeping.set #[]

/-- Write what is kept on a thread of its own: what was compiled is used, and
run, while it is written. -/
def keep (act : IO Unit) : IO Unit := do
  let t ← IO.asTask act
  keeping.modify (·.push t)

/-- A stage's jobs (`Jobs.Table`), as `saveJobs` kept them in `dir`: none
where `fresh` (`GLORIOUS_FRESH`) is set. -/
def loadJobs {α : Type} (fresh : Bool) (dir : System.FilePath) (name : String) : IO (Jobs.Table α) := do
  if fresh then return {}
  Trace.timedIO s!"load: {name}" do
    let mut all : Jobs.Table α := {}
    for i in [0:keptShards] do
      if let some part ← Store.load (α := List (UInt64 × Array (Jobs.Kept α))) (dir / s!"{name}.{i}") name then
        all := part.foldl (fun m (k, v) => m.insert k v) all
    pure all

/-- A stage's jobs (`Jobs.Table`) kept as `keptShards` files `name.i`, each
job in the one its id falls to: a file written again, on a thread of its
own, only where a job made falls to it that is not kept, with those kept
after the ones made (`Jobs.Table.merge`). -/
def saveJobs {α : Type} (dir : System.FilePath) (name : String) (made kept : Jobs.Table α) : IO Unit := do
  for i in [0:keptShards] do
    let mine := made.filter fun k _ => shardOf (hash k) == i
    if mine.toList.any fun (k, vs) => vs.any fun v =>
        !((kept[k]?).any (·.any fun w => w.own == v.own && w.reads == v.reads)) then
      let all := Jobs.Table.merge (kept.filter fun k _ => shardOf (hash k) == i) mine
      keep <| Trace.timedIO s!"save: {name}" (Store.save (dir / s!"{name}.{i}") name all.toList (chain := 64))

/-- What `file` keeps, if this compiler wrote it from `key` and `fresh`
(`GLORIOUS_FRESH`) is not set; `none_` otherwise. -/
def keptIn {α : Type} [Nonempty α] (fresh : Bool) (file : System.FilePath) (key : String) (none_ : α) :
    IO α := do
  if fresh then pure none_ else pure ((← Trace.timedIO s!"load: {key}" (Store.load file key)).getD none_)

/-- `GLORIOUS_SHARED=DIR`: a compile that is one of many, each of a program
compiled once (the error cases, the conformance cases): the prelude and the
library as `glorious library DIR` checked them, read from `DIR` whether or
not `GLORIOUS_FRESH` is set, and nothing kept for a later compile. -/
def sharedDir : IO (Option System.FilePath) := do
  pure ((← IO.getEnv "GLORIOUS_SHARED").map System.FilePath.mk)

/-- What a compile of any program starts from, as earlier processes of this
compiler kept it in the library's directory (nothing where `fresh`), or as
`glorious library` wrote it to `GLORIOUS_SHARED` (`sharedDir`): the
library's modules as checked, the prelude and the library checked (with the
library and without), and the prelude parsed. -/
def libraryKeptIn (fresh : Bool) :
    IO (Check.Kept × List (Bool × (Nat × Check.St)) × Option (List Syntax.Item × Syntax.Fixities)) := do
  let shared ← sharedDir
  let library ← match shared with
    | some d => pure d
    | none => Target.libraryDir
  let libraryFresh := fresh && shared.isNone
  -- (And what any program kept of the library's modules, checked first.)
  let libraryKept ← keptIn libraryFresh (library / "units") "units" ({} : Check.Kept)
  -- (The prelude and library as checked, by an earlier process of this
  -- compiler, for any program.)
  let firsts ← [true, false].filterMapM fun std => do
    pure (((← keptIn libraryFresh (library / s!"first-{std}") "first" ([] : List (Nat × Check.St))).head?).map
      (std, ·))
  -- (The prelude as any earlier process of this compiler parsed it.)
  let preludeKept ← if libraryFresh then pure none else
    Store.load (α := List Syntax.Item × Syntax.Fixities) (library / "prelude") "prelude"
  pure (libraryKept, firsts, preludeKept)

/-- Keep in the library's directory what a compile of any program starts
from (`libraryKeptIn`) that was made anew: the prelude parsed (where
`preludeKept` is none), the prelude or the library checked (`made`), and
the library's modules, and a program's modules that are files, as checked
(`units`), with those kept before (`kept`), where one is new. Each written
on a thread of its own. -/
def keepLibrary (kept units : Check.Kept) (made : List (Bool × (Nat × Check.St)))
    (preludeKept : Option (List Syntax.Item × Syntax.Fixities)) : IO Unit := do
  let library ← Target.libraryDir
  if preludeKept.isNone then
    if let .ok parsed := readPrelude.get then
      keep <| Trace.timedIO "save: prelude" (Store.save (library / "prelude") "prelude" parsed)
  for (std, first) in made do
    keep <| Trace.timedIO "save: first" (Store.save (library / s!"first-{std}") "first" [first])
  unless units.toList.all (fun (k, vs) => vs.all fun v => (kept[k]?).any (·.any (·.own == v.own))) do
    keep <| Trace.timedIO "save: units" (Store.save (library / "units") "units" (Jobs.Table.merge kept units))

/-- Compile the program at `path`, with the modules it has in other files,
taking what earlier compiles kept (`GLORIOUS_FRESH` set: nothing is read;
`GLORIOUS_SHARED`, `sharedDir`: the prelude and library from there). -/
def compileFile (path : String) (reachOnly : Bool := false) : IO (Except String Compiled) := do
  let fresh := (← IO.getEnv "GLORIOUS_FRESH").isSome
  let dir ← Target.dirOf path
  let shared ← sharedDir
  let (libraryKept, firsts, preludeKept) ← libraryKeptIn fresh
  -- (Each stage's results as the last compiles of the program made them.)
  let stages : Stages :=
    { texts := ← loadJobs fresh dir "texts", parsed := ← loadJobs fresh dir "parsed"
      items := ← loadJobs fresh dir "items", units := ← loadJobs fresh dir "resolved"
      front := ← loadJobs fresh dir "front", groups := ← loadJobs fresh dir "groups"
      lower := ← loadJobs fresh dir "lower", elaborated := ← loadJobs fresh dir "elab"
      typed := ← loadJobs fresh dir "typed", hints := ← loadJobs fresh dir "hints"
      names := ← keptIn fresh (dir / "names") "names" ({} : Syntax.Names) }
  let text ← readSource path
  let files ← moduleFiles path
  let result ← Trace.timedIO "compile" (IO.lazyPure fun _ =>
    compileSource text true files (few := true) libraryKept firsts preludeKept (reachOnly := reachOnly)
      (stages := some stages))
  -- (Of a compile of what `main` reaches alone, nothing is kept: the one
  -- after it, of everything, keeps what it makes.)
  if let .ok c := result then unless reachOnly || shared.isSome do keep <| Trace.timedIO "save what is kept" do
    -- (The program's own unit's state is not kept: a compile of the same
    -- texts takes the program built, and one of others checks it anew.
    -- The states before it are kept with the library, for any program.
    -- Each written on a thread of its own, beside the stages' below.)
    keepLibrary libraryKept c.libraryKept c.firstMade.toList preludeKept
    -- (Each stage's results, where something was made anew. The groups of
    -- earlier versions of the program are kept too, for an edit taken back:
    -- up to 4096.)
    let made := c.made
    saveJobs dir "texts" made.texts stages.texts
    saveJobs dir "parsed" made.parsed stages.parsed
    saveJobs dir "items" made.items stages.items
    saveJobs dir "resolved" made.units stages.units
    saveJobs dir "front" made.front stages.front
    saveJobs dir "groups" made.groups stages.groups
    saveJobs dir "lower" made.lower stages.lower
    saveJobs dir "elab" made.elaborated stages.elaborated
    saveJobs dir "typed" made.typed stages.typed
    saveJobs dir "hints" made.hints stages.hints
    -- (And the table of names the results kept number by, where it went on.)
    unless stages.names.extends made.names do
      keep <| Trace.timedIO "save: names" (Store.save (dir / "names") "names" made.names)
    -- (The builds of other programs, the oldest written first, taken away
    -- past `GLORIOUS_CACHE_MB`, 4096 where it is not said.)
    let cap := (((← IO.getEnv "GLORIOUS_CACHE_MB").bind String.toNat?).getD 4096) * (1 <<< 20)
    keep <| Store.collect ((← Target.cacheDir) / "build") cap dir
    -- (`GLORIOUS_CORE`: the Core that was compiled, with what destroys what.)
    if (← IO.getEnv "GLORIOUS_CORE").isSome then
      IO.eprintln (Core.showCore c.fnNames c.core)
      IO.eprintln s!"drops: {c.core.drops}"
    -- (`GLORIOUS_LOWER`: whether the program is lowered by its types, or why not.)
    if (← IO.getEnv "GLORIOUS_LOWER").isSome then
      match c.types.get with
      | none => IO.eprintln "not lowered: no types"
      | some C =>
        match (Lower.lowered C c.checked).run' {} with
        | .ok _ => IO.eprintln "lowered"
        | .error e =>
          -- (The function named, where it is said.)
          let e := match (e.splitOn "(in function ").getLast?.bind (fun r => (r.takeWhile Char.isDigit).toNat?) with
            | some fn => s!"{e}: `{c.fnNames[fn]?.getD ""}`"
            | none => e
          IO.eprintln s!"not lowered: {e}"
        -- (And the functions with no signature, left as they are; and those
        -- one of whose signatures has what nothing decided.)
        let C := C.withIndex
        let undecidedIn := (List.range c.checked.fns.size).filter fun f =>
          (C.sigsOf f).any fun e => (((e.sig.params ++ [e.sig.ret]).anyM (Lower.undecided C)).run' {}).toOption == some true
        unless undecidedIn.isEmpty do
          IO.eprintln s!"with what nothing decided: {undecidedIn.map fun f => c.fnNames[f]?.getD (toString f)}"
        let unsigned := (List.range c.checked.fns.size).filter fun f => (C.sigsOf f).isEmpty
        unless unsigned.isEmpty do
          IO.eprintln s!"no signature: {unsigned.map fun f => c.fnNames[f]?.getD (toString f)}"
  pure result

/-- The program at `path` built: what the last compile kept in the build
directory, if it was made from the same texts by the same compiler, and
otherwise compiled and kept (`GLORIOUS_FRESH` set: compiled whatever is kept). -/
def buildFile (path : String) : IO (Except String Target.Built) := do
  let dir ← Target.dirOf path
  let key ← Trace.timedIO "key of the texts" do Target.keyOf (← readSource path) (← moduleFiles path)
  if (← IO.getEnv "GLORIOUS_FRESH").isNone then
    if let some b ← Trace.timedIO "read the program" (Target.read dir key) then return .ok b
  match ← Trace.timedIO "compile file" (compileFile path) with
  | .error e => pure (.error e)
  | .ok c =>
    let b := Trace.timed "bytecode" fun _ => Target.Built.of c (startLocals c)
    -- (Written while it runs; not where it is compiled once, `sharedDir`.)
    if (← sharedDir).isNone then keep <| Trace.timedIO "write the program" (Target.write dir key b)
    pure (.ok b)

/-! ## The compile server

`glorious serve` keeps one process for compiling: what any compile finds
once and for all (the prelude checked, the library's texts read) is found
once, and later what it keeps of each program. Where one runs, `run` and
`build` ask it for the program built, and run what it gives as they would on
their own; where none runs, or one of another compiler, they build it
themselves. -/

/-- Where a running server says it is: its port and the compiler it is. -/
def serverFile : IO System.FilePath := do
  pure ((← Target.cacheDir) / "server")

/-- This compiler: its file, by size and time. -/
def compilerIdentity : IO String := do
  let exe ← IO.appPath
  let info ← exe.metadata
  pure s!"{exe} {info.byteSize} {info.modified.sec}.{info.modified.nsec}"

def loopback (port : UInt16) : Std.Net.SocketAddress :=
  .v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, port⟩

/-- A message: its length in eight bytes, then it. -/
def frame (payload : ByteArray) : ByteArray := Id.run do
  let n := payload.size
  let mut out := ByteArray.empty
  for k in [0:8] do
    out := out.push ((n >>> (8 * (7 - k))) % 256).toUInt8
  pure (out ++ payload)

/-- Read one message. -/
partial def receive (c : Std.Async.TCP.Socket.Client) : IO (Option ByteArray) := do
  let rec fill (have_ : ByteArray) (want : Nat) : IO (Option ByteArray) := do
    if have_.size ≥ want then return some have_
    match ← (c.recv? 65536).block with
    | some more => fill (have_ ++ more) want
    | none => return none
  let some head ← fill ByteArray.empty 8 | return none
  let n := (List.range 8).foldl (fun acc k => acc * 256 + (head.get! k).toNat) 0
  let some whole ← fill head (8 + n) | return none
  pure (some (whole.extract 8 (8 + n)))

def bytesOf (bs : List Nat) : ByteArray := ⟨(bs.map Nat.toUInt8).toArray⟩

/-- Serve compiles until killed. -/
partial def serve : IO UInt32 := do
  let server ← Std.Async.TCP.Socket.Server.mk
  server.bind (loopback 0)
  server.listen 16
  let port := (← server.getSockName).port
  let file ← serverFile
  if let some dir := file.parent then IO.FS.createDirAll dir
  IO.FS.writeFile file s!"{port}\n{← compilerIdentity}"
  IO.println s!"glorious: serving compiles on port {port}"
  (← IO.getStdout).flush
  repeat
    let client ← server.accept.block
    try
      let some request ← receive client | continue
      let reply : ByteArray ← match String.fromUTF8? request with
        | none => pure (frame (bytesOf [1] ++ "an unreadable request".toUTF8))
        | some path =>
          match ← buildFile path with
          -- (Written where the asker reads it.)
          | .ok _ => do waitKept; pure (frame (bytesOf [0]))
          | .error e => pure (frame (bytesOf [1] ++ e.toUTF8))
      (client.send reply).block
      client.shutdown.block
    catch e => IO.eprintln s!"glorious serve: {e}"
  pure 0

/-- The program at `path` built by the running server, if one of this
compiler runs; none if none does or it cannot be reached. -/
def buildByServer (path : String) : IO (Option (Except String Target.Built)) := do
  if (← IO.getEnv "GLORIOUS_FRESH").isSome || (← IO.getEnv "GLORIOUS_TARGET").isSome then return none
  let file ← serverFile
  unless ← file.pathExists do return none
  let lines := (← IO.FS.readFile file).splitOn "\n"
  let some port := (lines.headD "").toNat? | return none
  unless (lines.drop 1).headD "" == (← compilerIdentity) do return none
  try
    let client ← Std.Async.TCP.Socket.Client.mk
    (client.connect (loopback port.toUInt16)).block
    let whole ← IO.FS.realPath path
    (client.send (frame whole.toString.toUTF8)).block
    let some reply ← receive client | return none
    let bytes := reply.toList.map (·.toNat)
    match bytes with
    | [0] => do
      let built ← Target.read (← Target.dirOf whole.toString)
        (← Target.keyOf (← readSource whole) (← moduleFiles whole))
      pure (built.map Except.ok)
    | 1 :: rest => pure (some (.error ((String.fromUTF8? (bytesOf rest)).getD "the server's error is unreadable")))
    | _ => pure none
  catch _ => pure none

/-- The bytes of a built program's bytecode file. -/
def builtBytes (b : Target.Built) : ByteArray :=
  ⟨((Bytecode.Encode.file b.ctorNames.toList b.bytecode
    ++ Bytecode.Encode.list Bytecode.Encode.nat b.startLocals).map Nat.toUInt8).toArray⟩

/-- The program at `path` built: by the running server if there is one, and
otherwise here. -/
def buildAsked (path : String) : IO (Except String Target.Built) := do
  match ← Trace.timedIO "ask the server" (buildByServer path) with
  | some result => pure result
  | none => buildFile path

/-- The example programs that state what they must print. -/
def exampleCases (dir : System.FilePath) :
    IO (List (Case × List (List String × String))) := do
  if !(← dir.pathExists) then return []
  let entries := (← dir.readDir).qsort (fun a b => a.fileName < b.fileName)
  let mut out : Array (Case × List (List String × String)) := #[]
  for entry in entries do
    if entry.fileName.endsWith ".glorious" then
      let src ← readSource entry.path
      if let some (input, expect) := parseExpectation src then
        out := out.push ({ src, input, expect }, ← moduleFiles entry.path)
  pure out.toList

/-- Does what a program gave match what it should: the same, or, of one
said to be refused (`error containing: ..`), an error that says that. -/
def expectMatches (expect got : String) : Bool :=
  if expect.startsWith "error containing: " then
    got.startsWith "error: " && (got.splitOn (expect.drop "error containing: ".length).toString).length > 1
  else got == expect

/-- What one of the jobs of `selftest` found: a program's outcome, or
whether a check holds. -/
instance : Inhabited (Sum Outcome Bool) := ⟨.inr false⟩

/-- Run every test program and every example on the Rust VM if its path is
given, and on the Lean machines too where `GLORIOUS_LEAN` is set. Each is
compiled once; the programs are gone through side by side, and what failed is
said in the order they are in. Then how many compile, are typed and are
lowered. -/
def selftest (vm : Option String) : IO UInt32 := do
  let tmp : System.FilePath := (← IO.getEnv "TMPDIR").getD "/tmp"
  let stamp ← IO.monoMsNow
  -- What runs the programs on the Rust VM is started now, while this process
  -- holds little: started once it holds the programs, the system may not
  -- have the memory to copy it. It is told where they are when they are.
  let runner : Option (IO.Process.Child ⟨.piped, .piped, .piped⟩) ← vm.mapM fun vm => do
    IO.Process.spawn
      { cmd := "sh", env := #[("VM", some (← IO.FS.realPath vm).toString)]
        args := #["-c", s!"read dir && cd \"$dir\" && ls | grep '[.]sh$' | xargs -P {← vmJobs} -n 1 sh"]
        stdin := .piped, stdout := .piped, stderr := .piped }
  -- (`GLORIOUS_COVEY=n`: a part of `covey`'s programs, one in every `n`,
  -- another part each time, so that every program is run once in `n` runs:
  -- for a quick look at a change. They are most of the time of a run, and
  -- the whole suite still runs every one.)
  let covey ← exampleCases "covey"
  let covey ← match (← IO.getEnv "GLORIOUS_COVEY").bind String.toNat? with
    | some n =>
      if n ≤ 1 then pure covey else do
        let file := (← Target.libraryDir) / "selftest-covey-part"
        let part := ((← (do pure (some (← IO.FS.readFile file))) <|> pure none).bind (·.trimAscii.toString.toNat?)).getD 0 % n
        IO.FS.createDirAll (← Target.libraryDir)
        IO.FS.writeFile file (toString ((part + 1) % n))
        IO.eprintln s!"covey: part {part + 1} of {n}"
        pure (covey.zipIdx.filterMap fun (c, i) => if i % n == part then some c else none)
    | none => pure covey
  let examples := (← exampleCases "examples") ++ covey
  -- (The programs that take the Lean machines too long come last, and are
  -- run on the Rust VM alone.)
  -- (`GLORIOUS_ONLY=text`: only the programs whose source has the text in
  -- it, for trying a change on those first; `GLORIOUS_ONLY=examples`: the
  -- examples alone; `GLORIOUS_ONLY=cases`: the test programs alone.)
  let only := (← IO.getEnv "GLORIOUS_ONLY").getD ""
  let keep := fun (c : Case) => only.isEmpty || only == "examples" || only == "cases" || (c.src.splitOn only).length > 1
  let cases := if only == "examples" then [] else cases.filter keep
  let examples := if only == "cases" then [] else examples.filter (keep ·.1)
  let longCases := if only.isEmpty then longCases else longCases.filter keep
  let quick := (cases.map (·, [])) ++ examples
  let all := quick ++ longCases.map (·, [])
  -- `GLORIOUS_TIMES`: how long each part of this takes.
  let times := (← IO.getEnv "GLORIOUS_TIMES").isSome
  let started ← IO.monoMsNow
  let lap := fun (what : String) => do
    if times then IO.eprintln s!"{what}: at {(← IO.monoMsNow) - started} ms"
  warm
  lap "the prelude and library checked"
  -- (The examples first, and the long ones among them: the others, which
  -- are quick, fill in around them.)
  let order := (all.zipIdx.filter fun (_, i) => cases.length ≤ i) ++ (all.zipIdx.filter fun (_, i) => i < cases.length)
  -- (`GLORIOUS_SLOW=n`: of the programs the Lean machines took long over
  -- the last time they ran them, one in every `n`, another part each
  -- time, is run on them: every one is so once in `n` runs. Each is still
  -- compiled and run on the Rust VM, and what it gives held to what it
  -- should; and every other program runs on all three each time.)
  let slowFile := (← Target.libraryDir) / "selftest-slow"
  let slowBefore : Std.HashMap UInt64 Nat :=
    Std.HashMap.ofList ((← Store.load (α := List (UInt64 × Nat)) slowFile "slow").getD [])
  let leanSkipped : Std.HashSet UInt64 ← match (← IO.getEnv "GLORIOUS_SLOW").bind String.toNat? with
    | some n =>
      if n ≤ 1 then pure {} else do
        -- (Of the examples: a test program's time is mostly waiting for
        -- the others, all run side by side.)
        let slow := ((examples.filterMap fun (c, _) =>
          let h := hash c.src
          if (slowBefore.getD h 0) ≥ slowMs then some h else none).toArray.qsort (· < ·)).toList
        let file := (← Target.libraryDir) / "selftest-slow-part"
        let part := ((← (do pure (some (← IO.FS.readFile file))) <|> pure none).bind (·.trimAscii.toString.toNat?)).getD 0 % n
        IO.FS.createDirAll (← Target.libraryDir)
        IO.FS.writeFile file (toString ((part + 1) % n))
        let skipped := slow.zipIdx.filterMap fun (h, k) => if k % n == part then none else some h
        IO.eprintln s!"slow on the Lean machines: part {part + 1} of {n} ({slow.length - skipped.length} of {slow.length} run on them)"
        pure (Std.HashSet.ofList skipped)
    | none => pure {}
  -- (The Lean machines run the programs only where `GLORIOUS_LEAN` is set:
  -- without it each program is compiled, what the compiler refuses held to
  -- what it should be, and what it gives held on the Rust VM alone.)
  let leanOn := (← IO.getEnv "GLORIOUS_LEAN").isSome
  let onLean := fun (i : Nat) (c : Case) => leanOn && i < quick.length && !leanSkipped.contains (hash c.src)
  let run := fun (((c, files), i) : (Case × List (List String × String)) × Nat) =>
    -- (An example is compiled as the command compiles a file.)
    outcome (onLean i c) c files (cases.length ≤ i && i < quick.length)
  -- The checks (not where only some programs are asked for,
  -- `GLORIOUS_ONLY=text`), the programs, and what is unsafe, which runs on
  -- the Rust VM alone: all side by side, the checks first (some check the
  -- whole prelude again, the longest of all), so that none is left to the
  -- end alone.
  let checksAsked := only.isEmpty || only == "examples" || only == "cases"
  let checkJobs : List (Unit → Sum Outcome Bool) :=
    if checksAsked then Checks.all.map fun (_, check) => fun (_ : Unit) => .inr (check ()) else []
  let foreignJobs : List (Unit → Sum Outcome Bool) :=
    if vm.isSome then foreignCases.map fun c => fun (_ : Unit) => .inl (outcome false c []) else []
  let programJobs : List (Unit → Sum Outcome Bool) := order.map fun x => fun (_ : Unit) => .inl (run x)
  let jobs := checkJobs ++ programJobs ++ foreignJobs
  let timedAll ← sideBySideTimed jobs fun (job : Unit → Sum Outcome Bool) => job ()
  let outcomeOf := fun (r : Sum Outcome Bool × Nat) => match r.1 with
    | .inl o => o
    | .inr _ => default
  let held : Array Bool := (timedAll.extract 0 checkJobs.length).map fun r => match r.1 with
    | .inr b => b
    | .inl _ => false
  let timed := (timedAll.extract checkJobs.length (checkJobs.length + order.length)).map fun r => (outcomeOf r, r.2)
  let foreign := (timedAll.extract (checkJobs.length + order.length) timedAll.size).map outcomeOf
  if times then
    let slow := ((order.zip timed.toList).toArray.qsort fun a b => a.2.2 > b.2.2).toList.take 8
    for (((c, _), _), (_, ms)) in slow do
      IO.eprintln s!"{ms} ms: {((c.src.take 100).toString.replace "\n" " ")}"
  let found := placed order (timed.map (·.1)) all.length
  -- (How long each run on the Lean machines took, kept for the next run;
  -- of one not run on them, what was kept before.)
  -- (Of the programs not in this run, what was kept before stays.)
  let slowNow := (order.zip timed.toList).foldl (fun (m : Std.HashMap UInt64 Nat) (((c, _), i), (_, ms)) =>
    if onLean i c then m.insert (hash c.src) ms else m) slowBefore
  Store.save slowFile "slow" slowNow.toList
  lap "programs compiled and run on the Lean machines, and the checks"
  let mut failures : Array (Nat × String) := #[]
  for ((c, _), i) in all.zipIdx do
    let got := (found[i]?.map (·.lean)).getD ""
    if onLean i c then
      if !expectMatches c.expect got then
        failures := failures.push (2 * i, s!"lean machines: expected\n{c.expect}\ngot\n{got}\nfor\n{c.src}\n")
    else if i < quick.length then
      -- (One not run on the Lean machines this time: what the compiler
      -- said, where it refused it, is still held to what it should be.)
      if let some e := found[i]?.bind (·.error) then
        if !expectMatches c.expect (errorLines "error: " e) then
          failures := failures.push (2 * i, s!"compiler: expected\n{c.expect}\ngot\nerror: {e}\nfor\n{c.src}\n")
    else if let some e := found[i]?.bind (·.error) then
      failures := failures.push (2 * i, s!"does not compile: {e}\nfor\n{c.src}\n")
  for (c, i) in foreignCases.zipIdx do
    match foreign[i]? with
    | some o =>
      if let some e := o.error then
        failures := failures.push (2 * (all.length + i), s!"foreign: {e}\nfor\n{c.src}\n")
    | none => pure ()
  if let some runner := runner then
    -- Each program's bytecode, what it is given, what it should give, and
    -- whether going wrong counts as `went wrong` or shows as it is.
    let runs : Array (Nat × ByteArray × Case × Bool) :=
      (all.zipIdx.filterMap fun ((c, _), i) =>
        (found[i]?.bind (·.bytes)).map fun bytes => (2 * i + 1, bytes, c, true)).toArray
      ++ (foreignCases.zipIdx.filterMap fun (c, i) =>
        (foreign[i]?.bind (·.bytes)).map fun bytes => (2 * (all.length + i) + 1, bytes, c, false)).toArray
    -- All are started by one process that holds little: one started from
    -- here for each program waits for this one's memory to be copied, a
    -- hundredth of a second each time and one at a time.
    let dir := tmp / s!"glorious-selftest-{stamp}"
    IO.FS.createDirAll dir
    for ((_, bytes, c, _), k) in runs.toList.zipIdx do
      IO.FS.writeBinFile (dir / s!"{k}.gbc") bytes
      let given := " ".intercalate (c.input.map toString)
      IO.FS.writeFile (dir / s!"{k}.sh")
        s!"\"$VM\" {k}.gbc {given} > {k}.out 2> {k}.err\necho $? > {k}.rc\n"
    runner.stdin.putStrLn dir.toString
    runner.stdin.flush
    let (_, runner) ← runner.takeStdin
    let stderr ← runner.stderr.readToEnd
    if (← runner.wait) != 0 then
      failures := failures.push (0, s!"rust vm: the programs could not be run: {stderr}\n")
    for ((at_, _, c, plain), k) in runs.toList.zipIdx do
      let out ← IO.FS.readFile (dir / s!"{k}.out")
      let code := (← IO.FS.readFile (dir / s!"{k}.rc")).trimAscii.toString
      let got := if plain && code != "0" then "went wrong\n" else out
      -- (A program that writes nothing and gives `()` shows nothing at all.)
      if got != (if c.expect.isEmpty then "" else c.expect ++ "\n") then
        let err ← IO.FS.readFile (dir / s!"{k}.err")
        failures := failures.push (at_, s!"rust vm: expected\n{c.expect}\ngot\n{got}\n{err}for\n{c.src}\n")
    IO.FS.removeDirAll dir
  lap "programs run on the Rust VM"
  -- What else is asked of the front end: see `Glorious/Checks.lean`.
  for ((n, _), i) in Checks.all.zipIdx do
    unless !checksAsked || held[i]?.getD false do
      failures := failures.push (2 * (all.length + foreignCases.length) + n,
        s!"check {n} (`Glorious/Checks.lean`, `tests/checks.cases`) does not hold\n")
  for (_, said) in failures.qsort (fun a b => a.1 < b.1) do
    IO.eprintln said
  let ran := all.length + (if vm.isSome then foreignCases.length else 0)
  let machines := match leanOn, vm.isSome with
    | true, true => "Core, Lean bytecode and Rust VM"
    | true, false => "Core and Lean bytecode"
    | false, true => "the Rust VM"
    | false, false => "no machine (compiled only)"
  let machines := if leanSkipped.isEmpty then machines else s!"{machines} ({leanSkipped.size} slow ones on the Rust VM alone)"
  IO.println s!"{ran} programs ({examples.length} examples) on {machines}, and {Checks.all.length} checks: {failures.size} failures"
  let count := fun (f : Outcome → Bool) => (found.filter f).size
  IO.println s!"{count (·.bytes.isSome)} compile; {count (·.typed)} typed; {count (·.lowered)} lowered"
  if (← IO.getEnv "GLORIOUS_UNTYPED").isSome then
    for (o, (c, _)) in found.toList.zip all do
      if o.bytes.isSome && !o.typed then IO.eprintln s!"UNTYPED\n{c.src}\nEND"
  let installs := count fun o => match o.cleanups with
    | some (n, _, _) => decide (n > 0)
    | none => false
  let lost := count fun o => match o.cleanups with
    | some (_, _, h) => decide (h > 0)
    | none => false
  IO.println s!"{installs} programs install cleanups on the Core machine; {lost} leave one in a resumption never taken"
  pure (if failures.isEmpty then 0 else 1)

/-- The signature of each function a program writes, as the checker found it
(name, type parameters, parameters, result, effects, asks), and each trait's
functions as declared; with `library`, the prelude's and library's too. -/
def signatures (path : String) (library : Bool) : IO UInt32 := do
  match compileSource (← readSource path) true (← moduleFiles path) (lenient := true) with
    | .ok c =>
      let st := (c.checkKept.toList.flatMap fun (_, vs) => vs.toList.map (·.out)).foldl (fun (best : Option Check.St) s =>
        match best with
        | some b => if s.fns.toList.length > b.fns.toList.length then some s else some b
        | none => some s) none
      match st with
      | some st =>
        for (name, w) in Check.writtenSignatures st library do
          match w with
          | .ok w =>
            IO.println s!"{name} ¦ {", ".intercalate w.generics} ¦ {" ;; ".intercalate w.params} ¦ {w.ret} ¦ {w.effects} ¦ {" ;; ".intercalate w.asks}"
          | .error e => IO.println s!"{name} ¦ ERROR ¦ {e}"
        for r in st.refusals do
          IO.println s!"REFUSED ¦ {r}"
        for (name, w) in Check.writtenMethods st do
          match w with
          | .ok w =>
            IO.println s!"TRAIT {name} ¦ {", ".intercalate w.generics} ¦ {" ;; ".intercalate w.params} ¦ {w.ret} ¦ {w.effects} ¦ "
          | .error e => IO.println s!"TRAIT {name} ¦ ERROR ¦ {e}"
        pure 0
      | none => IO.eprintln "nothing was checked"; pure 1
    | .error e =>
      IO.eprintln (errorLines s!"{path}: " e)
      pure 1

def parseInput (args : List String) : Except String (List Int) :=
  args.mapM fun a =>
    match a.toInt? with
    | some n => pure n
    | none => throw s!"input `{a}` is not an integer"

/-- Where the VM and its library are: `GLORIOUS_VM_DIR`, or where the
repository builds them. -/
def vmDir : IO System.FilePath := do
  match ← IO.getEnv "GLORIOUS_VM_DIR" with
  | some d => pure (System.FilePath.mk d)
  | none =>
    let root := ((((← IO.appPath).parent.bind (·.parent)).bind (·.parent)).bind (·.parent)).getD "."
    pure (root / "vm" / "target" / "release")

/-- A program's bytecode run on the Rust VM, where it is built: it compiles
the bytecode to machine code, and runs in a third of the time of the Lean
machine, which the suite holds it to. What its `main` gives is shown, unless
that is `()`; where it went wrong, it says nothing, and its code is 2. None
where there is no VM, or `GLORIOUS_MACHINE=lean` asks for the Lean machine. -/
def runOnVm (bytes : ByteArray) (input : List Int) : IO (Option UInt32) := do
  let vm := (← vmDir) / "glorious-vm"
  if (← IO.getEnv "GLORIOUS_MACHINE") == some "lean" || !(← vm.pathExists) then return none
  let file := (← IO.getEnv "TMPDIR").getD "/tmp" ++ s!"/glorious-run-{← IO.monoNanosNow}.gbc"
  Trace.timedIO "write the bytecode" (IO.FS.writeBinFile file bytes)
  let child ← IO.Process.spawn
    { cmd := vm.toString, args := #[file] ++ (input.map toString).toArray, env := #[("GLORIOUS_RUN", some "1")] }
  let rc ← Trace.timedIO "run" child.wait
  IO.FS.removeFile file
  pure (some rc)

/-- Compile the program at `path` again whenever its text or a module of it
changes, and run it, each compile as `compileFile` makes one: from what the
build directory keeps. -/
partial def watch (path : String) (input : List Int) : IO UInt32 := do
  let mut last : List String := []
  repeat
    let texts ← try
        let src ← readSource path
        let files ← moduleFiles path
        pure (some (src, files))
      catch _ => pure none
    if let some (src, files) := texts then
      let now := src :: files.map (·.2)
      if now != last then
        last := now
        let start ← IO.monoMsNow
        -- (What `main` reaches checked first, and run; then the rest, and
        -- what it refuses said after.)
        match ← compileFile path (reachOnly := true) with
        | .error e => IO.eprintln (errorLines s!"{path}: " e)
        | .ok c =>
          let compiled ← IO.monoMsNow
          IO.println s!"-- compiled in {compiled - start} ms"
          let wrong := fun (_ : Unit) =>
            IO.eprintln s!"the program went wrong: {explainStuck c (stuckAt c.core (Core.initIO c.core input))}"
          match ← runOnVm (bytecodeBytes c) input with
          | some 2 => wrong ()
          | some _ => pure ()
          | none =>
            let bytecode := compile c.core
            match ← runStreaming c.ctorNames bytecode (Bytecode.initIO bytecode input) 0 with
            | .halt r => IO.println (showValue c.ctorNames r.value)
            | _ => wrong ()
          (← IO.getStdout).flush
          if let .error e ← compileFile path then IO.eprintln (errorLines s!"{path}: " e)
        (← IO.getStdout).flush
    IO.sleep 100
  pure 0

/-- How big a function LLVM's inliner takes in native builds (clang's
usual is 225). -/
def inlineThreshold : Nat := 3000
/-- LLVM's inliner's budget for a function named at one place only
(`Native.namedAt`, marked `inlinehint`): a block of the function it is
named in, an arm, a loop's body, the scope of a `let mut`, made a function
of its own by how Glorious is written. Written back in place, its loop's
variables are the frame's again, which LLVM keeps in registers. -/
def onceThreshold : Nat := 20000

/-- `--target TRIPLE` taken out of a command's arguments: the last one
given, and the rest. -/
def takeTarget : List String → Option String × List String
  | "--target" :: t :: rest => let (t', r) := takeTarget rest; (some (t'.getD t), r)
  | a :: rest => let (t, r) := takeTarget rest; (t, a :: r)
  | [] => (none, [])

/-- Where the runtime built for `t` is: beside the VM's own build
(`vmDir`), where cargo builds for a target. -/
def runtimeLib (t : Native.Target) : IO System.FilePath := do
  let dir := ((← vmDir).parent.getD ".") / t.triple / "release"
  pure (dir / (if t.os == "windows" then "glorious_vm.lib" else "libglorious_vm.a"))

/-- Whether a command is on the path. -/
def onPath (cmd : String) : IO Bool := do
  try
    let w ← IO.Process.output { cmd := "sh", args := #["-c", s!"command -v {cmd}"] }
    pure (w.exitCode == 0 && !w.stdout.trimAscii.isEmpty)
  catch _ => pure false

/-- What links the object `obj` and the runtime `lib` into the program `out`
for `t`, with the system's libraries the runtime needs (as `rustc --print
native-static-libs` says), and whether that can be run here: a cross
compiler's `gcc` for Linux; clang, on a Mac or with the SDK `SDKROOT`
names (with lld), for macOS; `lld-link` with the libraries MSVC's
environment names (`LIB`) for Windows. -/
def linkCommand (t : Native.Target) (obj lib out : String) (links : Array String := #[]) : IO (String × Array String × Bool) := do
  match t.os with
  | "windows" =>
    -- (A program for Windows is named `.exe`.)
    let exe := if out.endsWith ".exe" then out else out ++ ".exe"
    let args := #["/nologo", s!"/out:{exe}", "/subsystem:console", obj, lib] ++ links.map (fun l => (l.drop 2).toString ++ ".lib") ++ #["kernel32.lib", "ntdll.lib",
      "userenv.lib", "ws2_32.lib", "dbghelp.lib", "synchronization.lib", "/defaultlib:msvcrt"]
    pure ("lld-link", args, (← onPath "lld-link") && (← IO.getEnv "LIB").isSome)
  | "macos" =>
    let sdk ← IO.getEnv "SDKROOT"
    let sys := match sdk with
      | some s => if System.Platform.isOSX then #[] else #["-isysroot", s, "-fuse-ld=lld"]
      | none => #[]
    pure ("clang", #[s!"--target={t.llvmTriple}"] ++ sys ++ #[obj, lib, "-o", out] ++ links ++ #["-lSystem", "-lc", "-lm"],
      System.Platform.isOSX || sdk.isSome)
  | _ =>
    let gcc := s!"{(t.triple.splitOn "-").headD ""}-linux-gnu-gcc"
    pure (gcc, #[obj, lib, "-o", out] ++ links ++ #["-lpthread", "-ldl", "-lm"], ← onPath gcc)

/-- `glorious native` for another machine than this one: the IR at
`out.ll` compiled for `t`, the runtime built for it where it is not, and
the two linked where a linker for `t` is found; else what links them said. -/
def nativeCross (t : Native.Target) (out : String) (tuning : Array String) (links : Array String := #[]) : IO UInt32 := do
  let lib ← runtimeLib t
  unless ← lib.pathExists do
    let vm := (((← vmDir).parent).bind (·.parent)).getD "."
    IO.eprintln s!"building the runtime for {t.triple} (cargo build --release --lib --target {t.triple}, in {vm})"
    let b ← IO.Process.output { cmd := "cargo", args := #["build", "--release", "--lib", "--target", t.triple], cwd := vm }
    if b.exitCode != 0 then
      IO.eprintln s!"cargo: {b.stderr}"
      return 1
  let obj := out ++ (if t.os == "windows" then ".obj" else ".o")
  let cc ← IO.Process.output
    { cmd := "clang", args := #[s!"--target={t.llvmTriple}", "-c"] ++ tuning ++ #[out ++ ".ll", "-o", obj] }
  if cc.exitCode != 0 then
    IO.eprintln s!"clang: {cc.stderr}"
    return 1
  let (cmd, args, found) ← linkCommand t obj lib.toString out links
  if found then
    let ld ← IO.Process.output { cmd, args }
    if ld.exitCode != 0 then
      IO.eprintln s!"{cmd}: {ld.stderr}{ld.stdout}"
      return 1
    return 0
  IO.println s!"{obj}: the program for {t.triple}; {lib}: its runtime. No linker for {t.triple} here: on a machine with one, link them with"
  IO.println s!"  {" ".intercalate (cmd :: args.toList)}"
  pure 0

/-- What the debugger is told of the program at `path` (`Native.Debug`):
the file each function is written in, by the unit it is in
(`Compiled.fnUnits`): the program's own file, a module's file (an inline
module, the file it is written in), none of the prelude's or the
library's. -/
def debugOf (c : Compiled) (path : String) : IO Native.Debug := do
  let main ← IO.FS.realPath path
  let root := main.parent.getD "."
  let files := (← moduleFiles path).map (·.1)
  let fileOf := fun (owner : String) =>
    match c.fnUnits[Native.Debug.bare owner]? with
    | none => none
    | some k =>
      let unit := if k.isEmpty then [] else k.splitOn "::"
      if unit.head?.any (fun r => r == "std" || r == "core" || r == "alloc" || r.startsWith "%") then none
      else
        -- (The longest of the modules it is in that is a file of its own,
        -- as `moduleFiles` finds it.)
        match (List.range unit.length).reverse.find? (fun n => files.contains (unit.take (n + 1))) with
        | some n =>
          let whole := unit.take (n + 1)
          some ((whole.foldl (fun (dir : System.FilePath) (seg : String) => dir / seg) root) / s!"{whole.getLast!}.glorious").toString
        | none => some main.toString
  pure { main := main.toString, fileOf, fnNames := c.fnNames, ctorNames := c.ctorNames, ctorTypes := c.ctorTypes }

/-- The `extern "C" fn`s of a compiled program as the native writer takes
them (`Native.module`): each's function, symbol, signature's function, VM
entry and whether it is `pub`, by the functions' numbers. -/
def nativeExports (c : Compiled) : Except String (List (Nat × String × Nat × Option Nat × Bool)) :=
  c.cExports.mapM fun
    | [f, sym, sig, entry, pub] => do
      -- (A function's name as the compile shows it, `Elab`: in backquotes.)
      let ix := fun (n : String) => match c.fnNames.idxOf? s!"`{n}`" with
        | some i => pure i
        | none => throw s!"the `extern \"C\" fn` `{Syntax.lastSegment f}` is not built"
      let e ← if entry.isEmpty then pure none else some <$> ix entry
      pure (← ix f, sym, ← ix sig, e, pub == "pub")
    | _ => throw "an `extern \"C\" fn` said wrong; this is a compiler defect"

/-- The IR `glorious native` writes of a compiled program (`Native.module`),
with the libraries its `extern` blocks are in (`#[link(name = "m")]`) named
on a line before it (`; link: m z`), for a build from the IR alone; or why
it cannot be written. -/
def nativeIR (c : Compiled) (target : Option Native.Target) (dbg : Option Native.Debug) (library : Bool) :
    Except String String := do
  let ir ← nativeExports c >>= fun exports => Native.module c.core c.ctorNames target dbg exports library
  pure (if c.cLinks.isEmpty then ir else s!"; link: {" ".intercalate c.cLinks}\n{ir}")

/-- The libraries an IR `nativeIR` wrote names, as the linker is told them
(`-lm`). -/
def irLinks (ir : String) : Array String :=
  if !ir.startsWith "; link: " then #[] else
    ((((ir.takeWhile (· != '\n')).toString.drop 8).toString.splitOn " ").filter (!·.isEmpty)).toArray.map (s!"-l{·}")

/-- `glorious native` of the IR `ir` (`nativeIR`): the program `out`, its IR
`out.ll`, as `native` says. -/
def nativeBuild (ir out : String) (target : Option Native.Target) (debug library : Bool) : IO UInt32 := do
    let sanitizer ← IO.getEnv "GLORIOUS_SANITIZE"
    -- (ThreadSanitizer and AddressSanitizer look only at the functions
    -- marked for them, which clang marks compiling C but not in IR it is
    -- given: under one, every function the module defines is, the mark
    -- before what is attached.)
    let mark := match sanitizer with
      | some "thread" => some "sanitize_thread"
      | some "address" => some "sanitize_address"
      | _ => none
    -- (The libraries its `extern` blocks are in, `#[link(name = "m")]`.)
    let links := irLinks ir
    let ir := match mark with
      | none => ir
      | some m => "\n".intercalate ((ir.splitOn "\n").map fun l =>
        if !(l.startsWith "define " && l.endsWith " {") then l else
        match l.splitOn " !dbg " with
        | [front, back] => s!"{front} {m} !dbg {back}"
        | _ => s!"{l.dropEnd 2} {m} \{")
    IO.FS.writeFile (out ++ ".ll") ir
    -- (LLVM's inliner told to take bigger functions than C's usual: each
    -- block of a Glorious program is a function of its own, and a loop's
    -- body is one only writing it in place makes plain.)
    let optEnv ← IO.getEnv "GLORIOUS_OPT"
    let tuning := if debug then #["-O0", "-g", "-Wno-override-module"]
      else if optEnv == some "0" then #["-O0", "-Wno-override-module"]
      else if optEnv == some "1" then #["-O1", "-Wno-override-module"]
      else #["-O2", "-mllvm", s!"-inline-threshold={inlineThreshold}", "-mllvm",
        s!"-inlinehint-threshold={onceThreshold}", "-Wno-override-module"]
    if library then
      -- (The program's object put in a copy of the runtime's archive.)
      let lib ← match target with
        | some t => if t.triple != System.Platform.target then runtimeLib t else pure ((← vmDir) / "libglorious_vm.a")
        | none => pure ((← vmDir) / "libglorious_vm.a")
      let obj := out ++ ".o"
      let cc ← IO.Process.output
        { cmd := "clang", args := (target.map fun t => #[s!"--target={t.llvmTriple}"]).getD #[] ++ #["-c", "-fPIC"] ++ tuning ++ #[out ++ ".ll", "-o", obj] }
      if cc.exitCode != 0 then
        IO.eprintln s!"clang: {cc.stderr}"
        return 1
      IO.FS.writeBinFile out (← IO.FS.readBinFile lib)
      let ar ← IO.Process.output { cmd := (if ← onPath "llvm-ar" then "llvm-ar" else "ar"), args := #["rs", out, obj] }
      if ar.exitCode != 0 then
        IO.eprintln s!"ar: {ar.stderr}"
        return 1
      IO.FS.removeFile obj
      unless links.isEmpty do
        IO.println s!"{out}: link it with {" ".intercalate links.toList} -lpthread -ldl -lm"
      return 0
    if let some t := target then
      if t.triple != System.Platform.target then
        return ← nativeCross t out tuning links
    let dir ← vmDir
    -- Linked with wild where it is installed (much faster than the
    -- system's linker), else with clang's own; under a sanitizer too, whose
    -- runtime and reports wild links as the system's linker does.
    let wild ← try
        let w ← IO.Process.output { cmd := "sh", args := #["-c", "command -v wild"] }
        pure (if w.exitCode == 0 && !w.stdout.trimAscii.isEmpty then
          #[s!"--ld-path={w.stdout.trimAscii}"] else #[])
      catch _ => pure #[]
    -- (`GLORIOUS_SANITIZE=address`: with clang's AddressSanitizer, for
    -- `vm/check-memory.sh`; `thread`: ThreadSanitizer.)
    let sanitize := match sanitizer with
      | some k => #[s!"-fsanitize={k}", "-g"]
      | none => #[]
    -- Split large modules into balanced compilation units (~150k-300k IR lines
    -- each) and compile them in parallel with clang (`jobs` at a time), caching
    -- per-unit objects by content hash.
    let jobs ← compileJobs
    let maxParts := max (jobs * 2) 32
    let parts := if debug || jobs ≤ 1 then #[ir] else Trace.timed "native: split" fun _ => Native.splitModule ir maxParts
    if parts.size > 1 then
      let objDir := (← Target.cacheDir) / "build" / "obj"
      IO.FS.createDirAll objDir
      let flagKey := " ".intercalate (tuning ++ sanitize).toList
      let outTag := toString (hash out)
      let results ← Trace.timedIO "native: clang" <| sideBySideIO parts.zipIdx fun (part, idx) => do
        let h1 := hash (flagKey ++ "\n" ++ part)
        let h2 := hash (part.length, hash (part.drop (part.length / 2)).toString)
        let objPath := objDir / s!"{h1}-{h2}.o"
        if ← objPath.pathExists then
          return Except.ok objPath.toString
        let partLL := s!"{out}.p{idx}.ll"
        let tmpObj := s!"{objPath}.tmp.{outTag}.{idx}"
        IO.FS.writeFile partLL part
        let cc ← IO.Process.output
          { cmd := "clang", args := #["-c"] ++ tuning ++ sanitize ++ #[partLL, "-o", tmpObj] }
        try IO.FS.removeFile partLL catch _ => pure ()
        if cc.exitCode != 0 then
          try IO.FS.removeFile tmpObj catch _ => pure ()
          return Except.error cc.stderr
        try IO.FS.rename tmpObj objPath catch _ =>
          try IO.FS.removeFile tmpObj catch _ => pure ()
        pure (Except.ok objPath.toString)
      let mut objs : Array String := Array.mkEmpty parts.size
      for r in results do
        match r with
        | .ok p => objs := objs.push p
        | .error e =>
          IO.eprintln s!"clang: {e}"
          return 1
      let ld ← Trace.timedIO "native: link" <| IO.Process.output
        { cmd := "clang",
          args := sanitize ++ wild ++ objs ++
            #[(dir / "libglorious_vm.a").toString, "-o", out] ++ links ++ #["-lpthread", "-ldl", "-lm"] }
      if ld.exitCode != 0 then
        IO.eprintln s!"clang: {ld.stderr}"
        return 1
      return 0
    let cc ← Trace.timedIO "native: clang" <| IO.Process.output
      { cmd := "clang",
        args := tuning ++ sanitize
          ++ wild ++ #[out ++ ".ll",
          (dir / "libglorious_vm.a").toString, "-o", out] ++ links ++ #["-lpthread", "-ldl", "-lm"] }
    if cc.exitCode != 0 then
      IO.eprintln s!"clang: {cc.stderr}"
      return 1
    pure 0

/-- `glorious native`: the program at `path` as a program of its own,
`out`, for `target` (none: this machine), its LLVM IR `out.ll`; with
`debug`, with debug information, not optimized (`-g`). With `library`, a
static library C links against instead (`ar`): the program's `extern "C"
fn`s and the runtime, no `main`. A `path` that ends `.ll` is the IR a
`glorious native` or `glorious natives` wrote: that is built, not compiled
again. -/
def native (path out : String) (target : Option Native.Target) (debug : Bool := false) (library : Bool := false) : IO UInt32 := do
  if path.endsWith ".ll" then
    return ← nativeBuild (← IO.FS.readFile path) out target debug library
  match ← compileFile path with
  | .error e =>
    IO.eprintln (errorLines s!"{path}: " e)
    pure 1
  | .ok c =>
    let dbg ← if debug then some <$> debugOf c path else pure none
    match Trace.timed "native: ir" fun _ => nativeIR c target dbg library with
    | .ok ir => nativeBuild ir out target debug library
    | .error e =>
      IO.eprintln s!"{path}: {e}"
      pure 1

/-- `glorious natives`: of each program named on a line of standard input
(`STEM.glorious`, or the bytecode `STEM.gbc` `glorious cases` wrote beside
it), the IR `glorious native STEM.glorious` writes, written to `STEM.ll`,
for `glorious native STEM.ll OUT` to build: the programs compiled side by
side in one process (`compileJobs` at a time), each as `compileFile`
compiles it, from what earlier processes kept of the library (`libraryKeptIn`)
and what the compiles before it in this one checked of it, not from
nothing each. Each line is said again once its IR is written, or found not
to be (where it is not, no `STEM.ll` is left, and `glorious native` of the
program itself says why). No more than twice as many IRs as are compiled at
a time are left that nothing built and removed: the rest wait for room. -/
def natives : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut lines : Array String := #[]
  repeat
    let l ← stdin.getLine
    if l.isEmpty then break
    let l := l.trimAscii.toString
    unless l.isEmpty do lines := lines.push l
  let (libraryKept, firsts, preludeKept) ← libraryKeptIn (← IO.getEnv "GLORIOUS_FRESH").isSome
  -- (The prelude checked first, where no earlier process kept it checked:
  -- found once, not by each of the programs side by side.)
  if (firsts.lookup false).isNone then
    let _ ← IO.wait (Task.spawn fun _ => checkedPrelude.get.isOk)
  let units ← IO.mkRef libraryKept
  let made ← IO.mkRef ([] : List (Bool × (Nat × Check.St)))
  let ahead := 2 * (← compileJobs)
  let waiting ← IO.mkRef (#[] : Array String)
  let stdout ← IO.getStdout
  let _ ← sideBySideIO lines fun line => do
    let stem := if line.endsWith ".gbc" then (line.dropEnd 4).toString
      else if line.endsWith ".glorious" then (line.dropEnd 9).toString else line
    let path := stem ++ ".glorious"
    let ll := stem ++ ".ll"
    let ir ← try
        let src ← readSource path
        let files ← moduleFiles path
        match compileSource src true files (few := true) (← units.get) firsts preludeKept with
        | .ok c =>
          units.modify (Jobs.Table.merge · c.libraryKept)
          if let some (std, first) := c.firstMade then
            made.modify fun m => if (m.lookup std).isSome then m else (std, first) :: m
          pure (nativeIR c none none false).toOption
        | .error _ => pure none
      catch _ => pure none
    match ir with
    | some ir =>
      repeat
        let left ← (← waiting.get).filterM fun (p : String) => System.FilePath.pathExists p
        waiting.set left
        if left.size < ahead then break
        IO.sleep 50
      IO.FS.writeFile ll ir
      waiting.modify (·.push ll)
    | none => if ← System.FilePath.pathExists ll then IO.FS.removeFile ll
    stdout.putStrLn line
    stdout.flush
  -- (What a later process starts from, kept as `compileFile` keeps it:
  -- nothing under `GLORIOUS_SHARED`.)
  if (← sharedDir).isNone then keepLibrary libraryKept (← units.get) (← made.get) preludeKept
  pure 0

/-- `glorious headers`: a C header for the program at `path`, `out`: its
`#[repr(C)]` structs and its `pub extern "C" fn`s (`CHeader.render`). -/
def headers (path out : String) : IO UInt32 := do
  match ← compileFile path with
  | .error e =>
    IO.eprintln (errorLines s!"{path}: " e)
    pure 1
  | .ok c =>
    let stem := ((System.FilePath.mk out).fileName.getD "glorious").toUpper.map fun ch => if ch.isAlphanum then ch else '_'
    IO.FS.writeFile out (c.cHeader.render s!"GLORIOUS_{stem}")
    pure 0

def main (args : List String) : IO UInt32 := do
  -- (What could not be read, as any refusal: said, and ended with 1.)
  let code ← try Trace.timedIO "glorious" (command args) catch e => do IO.eprintln e; pure 1
  -- (What a compile keeps is written while the program it made runs.)
  Trace.timedIO "wait for what is kept" waitKept
  Trace.report
  -- (Ended here, not by returning: the ways of finding a certificate not
  -- taken, each on a thread of its own, would be waited for to the end.)
  (← IO.getStdout).flush
  (← IO.getStderr).flush
  IO.Process.exit code.toUInt8
where
  command (args : List String) : IO UInt32 := do
  match args with
  -- (How many cleanups the Core machine installed, started, and left in a
  -- resumption never taken, running the program: `Core.cleanup_accounting`.)
  | ["cleanups", path] => do
    match cleanups (← readSource path) with
    | some (installed, started, held) =>
      IO.println s!"{installed} installed, {started} started, {held} left in resumptions never taken"
      pure 0
    | none => IO.println "does not compile, or does not finish"; pure 1
  -- (The signature of each function the program writes, as the checker
  -- found it: name, type parameters, parameters, result, effects, asks.)
  | ["signatures", path] => signatures path false
  | ["signatures", "--library", path] => signatures path true
  -- (Why a program goes wrong, compiled without the checks: what the
  -- `diagnose` cases of `tests/checks.cases` ask.)
  | ["eval", path] => do
    -- (What the test suite gives of an example: both Lean machines, with
    -- its steps.)
    match ← compileFile path with
    | .ok c => IO.println (evalCompiled c [] (fuel := 500000) (vmScale := 200)); pure 0
    | .error e => IO.eprintln e; pure 1
  | ["core", path] => do
    -- (A program's Core, as compiled with the checks.)
    match compileSource (← readSource path) with
    | .ok c => IO.println (Core.showCore c.fnNames c.core); pure 0
    | .error e => IO.eprintln e; pure 1
  | ["diagnose", path] => do
    let src ← readSource path
    -- (`GLORIOUS_CORE`: its Core, as compiled without the checks.)
    if (← IO.getEnv "GLORIOUS_CORE").isSome then
      if let .ok c := compileSource src (check := false) then IO.eprintln (Core.showCore c.fnNames c.core)
    IO.println (diagnose src)
    pure 0
  | ["sigs", path] =>
    match ← compileFile path with
    | .ok c =>
      match c.types.get with
      | some types =>
        for e in types.sigs do
          IO.println s!"{c.fnNames[e.fn]?.getD ""} ({e.fn}): {Hints.showSig e.sig}"
        pure 0
      | none =>
        IO.println "no types"
        pure 1
    | .error e =>
      IO.eprintln (errorLines s!"{path}: " e)
      pure 1
  | "native" :: rest =>
    -- A program of its own: its lowered Core made LLVM IR (`Native`),
    -- compiled and linked with the runtime (`vmDir`); for another machine
    -- with `--target TRIPLE`; with debug information with `-g`.
    -- `--lib`: a static library C links against.
    let debug := rest.contains "-g"
    let library := rest.contains "--lib"
    match takeTarget (rest.filter fun a => a != "-g" && a != "--lib") with
    | (none, [path, out]) => native path out none debug library
    | (some t, [path, out]) =>
      match Native.Target.find? t with
      | some tg => native path out (some tg) debug library
      | none =>
        IO.eprintln s!"no target {t}: one of {", ".intercalate (Native.targets.toList.map (·.triple))}"
        pure 64
    | _ =>
      IO.eprintln usage
      pure 64
  -- A C header of what the program gives C: its `#[repr(C)]` structs and
  -- `pub extern "C" fn`s.
  | ["headers", path, out] => headers path out
  | ["exe", path, out] =>
    -- An executable of the program's own with no other tool: the VM with
    -- the program at its end, loaded by it.
    match ← compileFile path with
    | .ok c => do
      let dir ← vmDir
      let gbc := out ++ ".gbc"
      writeBytecode c gbc
      let made ← IO.Process.output
        { cmd := (dir / "glorious-vm").toString, args := #["--bundle", gbc, out] }
      IO.FS.removeFile gbc
      if made.exitCode != 0 then
        IO.eprintln s!"glorious-vm: {made.stderr}"
        return 1
      pure 0
    | .error e =>
      IO.eprintln (errorLines s!"{path}: " e)
      pure 1
  | ["natives"] => natives
  | ["library", dir] => do
    -- The prelude and library checked, from nothing, once for the many
    -- compiles told to take them from `dir` (`GLORIOUS_SHARED`): each would
    -- check them again for itself otherwise. Where the prelude is refused,
    -- nothing is written, and each compile says why for itself; where only
    -- the library is refused, the prelude is still written so programs that
    -- do not check the whole library reuse it.
    IO.FS.createDirAll dir
    warm
    let .ok parsed := readPrelude.get | return 1
    let .ok firstPrelude := checkedPrelude.get | return 1
    Store.save (System.FilePath.mk dir / "first-false") "first" [firstPrelude]
    Store.save (System.FilePath.mk dir / "prelude") "prelude" parsed
    if let .ok firstStd := checkedStd.get then
      Store.save (System.FilePath.mk dir / "first-true") "first" [firstStd]
    pure 0
  | ["cases", dir] => do
    -- Every test program as files, for what runs them from outside: the
    -- bytecode where the program compiles, what it is given, what it gives.
    IO.FS.createDirAll dir
    let all := Glorious.cases ++ Glorious.foreignCases ++ Glorious.longCases
    warm
    let found ← sideBySide all fun c => outcome false c []
    let mut n := 0
    let mut built := 0
    for (c, i) in all.zipIdx do
      n := n + 1
      let stem := s!"{dir}/{n}"
      IO.FS.writeFile s!"{stem}.glorious" c.src
      IO.FS.writeFile s!"{stem}.in" (" ".intercalate (c.input.map toString))
      IO.FS.writeFile s!"{stem}.out" c.expect
      if let some bytes := found[i]?.bind (·.bytes) then
        IO.FS.writeBinFile s!"{stem}.gbc" bytes
        built := built + 1
    IO.println s!"{n} programs, {built} built, in {dir}"
    pure 0
  | ["formal", path] =>
    match ← compileFile path with
    | .ok c =>
      match c.types.get with
      | none =>
        IO.eprintln s!"{path}: compiler produced no Lower.Types metadata"
        pure 1
      | some types =>
        let r := Formal.FromCompiler.verifyCompiled c.checked types
        IO.println (Formal.FromCompiler.formatReport path r)
        pure (if r.layer1Ok then 0 else 1)
    | .error e =>
      IO.eprintln (errorLines s!"{path}: " e)
      pure 1
  | ["formal", "--dump", path] =>
    match ← compileFile path with
    | .ok c =>
      match c.types.get with
      | none =>
        IO.eprintln s!"{path}: compiler produced no Lower.Types metadata"
        pure 1
      | some types =>
        IO.println (Formal.FromCompiler.dumpSummary c.checked types)
        let r := Formal.FromCompiler.verifyCompiled c.checked types
        IO.println (Formal.FromCompiler.formatReport path r)
        pure (if r.layer1Ok then 0 else 1)
    | .error e =>
      IO.eprintln (errorLines s!"{path}: " e)
      pure 1
  | ["selftest"] => selftest none
  | ["selftest", vm] => selftest (some vm)
  | ["build", path, out] =>
    match ← buildAsked path with
    | .ok b =>
      IO.FS.writeBinFile out (builtBytes b)
      pure 0
    | .error e =>
      IO.eprintln (errorLines s!"{path}: " e)
      pure 1
  | ["serve"] => serve
  | "watch" :: path :: rest =>
    match parseInput rest with
    | .ok input => watch path input
    | .error e =>
      IO.eprintln e
      pure 64
  | command :: path :: rest =>
    let input ← match parseInput rest with
      | .ok input => pure input
      | .error e =>
        IO.eprintln e
        return 64
    if command == "run" then
      let b ← match ← buildAsked path with
        | .ok b => pure b
        | .error e =>
          IO.eprintln (errorLines s!"{path}: " e)
          return 1
      if let some rc ← runOnVm (Trace.timed "bytes of the program" fun _ => builtBytes b) input then
        unless rc == 2 do return rc
        -- (It went wrong: where, and why, as below.)
        match ← compileFile path with
        | .ok c =>
          IO.eprintln s!"the program went wrong: {explainStuck c (stuckAt c.core (Core.initIO c.core input))}"
        | .error e => IO.eprintln s!"the program went wrong; compiled again: {e}"
        return 2
      match ← Trace.timedIO "run" (runStreaming b.ctorNames b.bytecode (Bytecode.initIO b.bytecode input) 0) with
      | .halt r =>
        -- (A `main` that gives nothing, `fn main() { .. }`, shows nothing.)
        let shown := showValue b.ctorNames r.value
        unless shown == "()" do IO.println shown
        return 0
      | _ =>
        -- The bytecode went wrong, so the Core program does too: find where
        -- and say why (the Core program made again, where it was kept).
        match ← compileFile path with
        | .ok c =>
          IO.eprintln s!"the program went wrong: {explainStuck c (stuckAt c.core (Core.initIO c.core input))}"
        | .error e => IO.eprintln s!"the program went wrong; compiled again: {e}"
        return 2
    let c ← match ← compileFile path with
      | .ok c => pure c
      | .error e =>
        IO.eprintln (errorLines s!"{path}: " e)
        return 1
    let bytecode := compile c.core
    if command == "check" then
      let (onCore, coreSteps) := runToEnd (Core.stepIO c.core) (Core.initIO c.core input)
      let (onVm, vmSteps) := runToEnd (Bytecode.stepIO bytecode) (Bytecode.initIO bytecode input)
      let a := showOutcome c.ctorNames onCore
      let b := showOutcome c.ctorNames onVm
      IO.println s!"core ({coreSteps} steps):\n{a}"
      IO.println s!"bytecode ({vmSteps} steps):\n{b}"
      if a == "went wrong" then
        IO.eprintln s!"the program went wrong: {explainStuck c (stuckAt c.core (Core.initIO c.core input))}"
      if a == b then pure 0
      else
        IO.eprintln "the two machines disagree"
        pure 3
    else
      IO.eprintln usage
      pure 64
  | _ =>
    IO.eprintln usage
    pure 64
