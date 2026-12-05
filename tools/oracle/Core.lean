import Glorious
open Glorious

/-! The Core of each program named, as the compiler hands it to the bytecode
compiler, and the bytecode file the compiler makes of it: for
`tools/corecheck.glorious` (`tools/oracle/core.sh`) to compile the same Core
and compare. Run with
`lake env lean --run tools/oracle/Core.lean FILES... OUT_DIR`. Of each
`D/NAME.glorious` it writes, in `OUT_DIR`:

* `NAME.core`, the Core after its passes (`Core.Program.forMachines`): what
  `compile` lays out as code;
* `NAME.pre.core`, the Core before them, as `compile` is given it;
* `NAME.typed`, the Core before that, as elaborated (`Compiled.checked`,
  its blocks of bytes gathered: `Program.internStatics`), with the types
  the typed lowering lowers it by (`Lower.lowered`), which make
  `NAME.pre.core` of it; its `starts` empty, as the types say them;
* `NAME.gbc`, the bytecode file, as `glorious build` writes it;
* or `NAME.err`, why the program does not compile.

The exchange format. Tokens, each a word of no white space, with a space or
a line's end between them. A number is decimal (`-` before one below zero);
a text is `x` and its UTF-8 bytes in hex, two digits a byte (`x` alone the
empty text); a list is how many items it has and the items. The file is,
in order:

    core 1
    ctors TEXTS             the constructors' names, for printing values
    names TEXTS             each function's name (`Program.names`)
    starts NUMS             each function's locals at its start (`startLocals`)
    lays N LAY...           the layouts named below, each once, a layout's
                            own layouts before it; one is named by its
                            place in this list (`LREF`)
    boxes N (TEXT LAID)...
    statics N NUMS...
    drops N (NUM NUM)...
    sigs N SIG...           `-` (none) or `s LAIDS LAIDS LAID BOOL`: params,
                            caps, ret, retPlain
    mainLays LAIDS
    fns N (M CLAUSE...)...  each function its clauses
    main TM

where

    LAY    = `int` BYTES BOOL | `fields` TAG N (AT LREF)...
           | `tagged` N (TAG N (AT LREF)...)... | `addr` | `pointer`
           | `boxed` TEXT | `callable` | `held` | `nothing`
    LAID   = SIZE ALIGN LREF
    BOOL   = 0 | 1
    ATOM   = `vI` (local I) | `#N` (the whole number N)
    ATOMS  = N ATOM...
    PAT    = `_` | `b` | `n` NUM | `c` TAG N PAT...
    CLAUSE = N PAT... TM LAIDS N BOOL...   (patterns, body, lays, plain)
    RHS    = `atom` ATOM | `prim` PRIM ATOMS | `con` TAG ATOMS
           | `place` VAR NUMS | `clo` FN ATOMS
    PRIM   = `int` OP W | `conv` SRC DST | `cast` BITS BOOL | `fixed` OP
           | `f64Add` and the rest of the floating ones by their names
    OP     = `add` ... `wmul` (`IntOp`'s names)
    MEMOP  = `load` ... `offset` (`MemOp`'s names) | `loadL` LREF | `storeL` LREF
           | `swapL` LREF | `tagL` LREF | `focusL` LREF
    OPS    = N (OP FN)...
    TM     = `ret` ATOM | `let` RHS TM | `call` ATOM ATOMS TM | `tail` ATOM ATOMS
           | `handle` FN OPS ATOMS ATOM TM | `raise` OP ATOMS | `perform` OP ATOMS TM
           | `label` ATOM TM | `handleTail` FN OPS ATOMS ATOM | `labelTail` ATOM
           | `guard` ATOM ATOM TM | `guardTail` ATOM ATOM | `cancel` ATOM TM
           | `cell` ATOM ATOM TM | `cellTail` ATOM ATOM | `cellL` LAID ATOM ATOM TM
           | `cellTailL` LAID ATOM ATOM | `lend` BOOL ATOM ATOM ATOMS ATOMS TM
           | `mem` MEMOP ATOMS TM | `host` ID ATOMS TM | `case` ATOMS N CLAUSE... TM
           | `caseTail` ATOMS N CLAUSE... | `repeat` FN OPS ATOMS TM

Each Tm is on a line of its own. -/

/-- The texts of the modules of the program at `path` that are files of
their own, as `glorious` finds them (`Main.moduleFiles`). -/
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
        let text ← IO.FS.readFile file
        out := out ++ [(whole, text)] ++ (← load whole text)
    pure out
  load [] (← IO.FS.readFile path)

/-- As `Main.startLocals`. -/
def startLocals (c : Compiled) : List Nat :=
  let first : Std.HashMap Nat Nat := match c.types.get with
    | some types => types.sigs.foldl (init := {}) fun m entry =>
      m.insertIfNew entry.fn (entry.sig.params.length + entry.sig.caps.length + 1)
    | none => {}
  (List.range c.core.fns.size).map fun i => first.getD i 0

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n]!

def text (s : String) : String :=
  "x" ++ String.ofList (s.toUTF8.toList.flatMap fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

/-- What is written, and the layouts named so far, each by its place. -/
structure W where
  out : Array String := #[]
  lays : Array String := #[]
  at_ : Std.HashMap Lay Nat := {}

abbrev M := StateM W

def put (s : String) : M Unit := modify fun w => { w with out := w.out.push s }

mutual
partial def layRef (l : Lay) : M Nat := do
  if let some i := (← get).at_[l]? then return i
  let s ← match l with
    | .int n s => pure s!"int {n} {if s then 1 else 0}"
    | .fields tag fs => pure s!"fields {tag} {← fields fs}"
    | .tagged cs => do
      let mut parts := #[s!"tagged {cs.length}"]
      for (tag, fs) in cs do parts := parts.push s!"{tag} {← fields fs}"
      pure (" ".intercalate parts.toList)
    | .addr => pure "addr"
    | .pointer => pure "pointer"
    | .boxed k => pure s!"boxed {text k}"
    | .callable => pure "callable"
    | .held => pure "held"
    | .nothing => pure "nothing"
  modify fun w => { w with lays := w.lays.push s, at_ := w.at_.insert l w.lays.size }
  pure ((← get).lays.size - 1)

partial def fields (fs : List (Nat × Lay)) : M String := do
  let mut parts := #[toString fs.length]
  for (o, l) in fs do parts := parts.push s!"{o} {← layRef l}"
  pure (" ".intercalate parts.toList)
end

def laid (l : Laid) : M String := do pure s!"{l.size} {l.align} {← layRef l.lay}"

def laids (ls : Array Laid) : M String := do
  let mut parts := #[toString ls.size]
  for l in ls do parts := parts.push (← laid l)
  pure (" ".intercalate parts.toList)

def flag (b : Bool) : String := if b then "1" else "0"

def atom : Atom → String
  | .var i => s!"v{i}"
  | .int n => s!"#{n}"

def atoms (as : List Atom) : String := " ".intercalate (toString as.length :: as.map atom)

def nums (ns : List Nat) : String := " ".intercalate (toString ns.length :: ns.map toString)

def intOp : IntOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .rem => "rem" | .lt => "lt" | .eq => "eq"
  | .and => "and" | .or => "or" | .xor => "xor" | .shl => "shl" | .shr => "shr" | .below => "below"
  | .wadd => "wadd" | .wmul => "wmul"

def prim : Prim → String
  | .int op w => s!"int {intOp op} {w}"
  | .conv s d => s!"conv {s} {d}"
  | .cast b into => s!"cast {b} {flag into}"
  | .fixed op => s!"fixed {op}"
  | .f64Add => "f64Add" | .f64Sub => "f64Sub" | .f64Mul => "f64Mul" | .f64Div => "f64Div"
  | .f64Lt => "f64Lt" | .f64Eq => "f64Eq" | .f64OfInt => "f64OfInt" | .f64ToInt => "f64ToInt"
  | .f64Narrow => "f64Narrow" | .f64Widen => "f64Widen" | .f64OfDecimal => "f64OfDecimal"
  | .f64Digits => "f64Digits" | .f64Exp10 => "f64Exp10" | .f64Sqrt => "f64Sqrt" | .f64Round => "f64Round"

def rhs : Rhs → String
  | .atom a => s!"atom {atom a}"
  | .prim p as => s!"prim {prim p} {atoms as}"
  | .construct t as => s!"con {t} {atoms as}"
  | .place pl => s!"place {pl.var} {nums pl.path}"
  | .closure f as => s!"clo {f} {atoms as}"

def memOp : MemOp → M String
  | .load => pure "load" | .store => pure "store" | .swap => pure "swap" | .tag => pure "tag"
  | .focus => pure "focus" | .alloc => pure "alloc" | .free => pure "free" | .offset => pure "offset"
  | .realloc => pure "realloc" | .readBits => pure "readBits" | .writeBits => pure "writeBits"
  | .copy => pure "copy" | .sizeOf => pure "sizeOf" | .alignOf => pure "alignOf" | .deref => pure "deref"
  | .staticAt => pure "staticAt" | .addressOf => pure "addressOf"
  | .loadL l => do pure s!"loadL {← layRef l}"
  | .storeL l => do pure s!"storeL {← layRef l}"
  | .swapL l => do pure s!"swapL {← layRef l}"
  | .tagL l => do pure s!"tagL {← layRef l}"
  | .focusL l => do pure s!"focusL {← layRef l}"

def ops (os : List (Nat × Nat)) : String :=
  " ".intercalate (toString os.length :: os.map fun (o, f) => s!"{o} {f}")

partial def pat : Core.Pat → String
  | .wild => "_"
  | .bind => "b"
  | .int n => s!"n {n}"
  | .ctor tag ps => " ".intercalate (s!"c {tag} {ps.length}" :: ps.map pat)

mutual
partial def tm : Core.Tm → M Unit
  | .ret a => put s!"ret {atom a}"
  | .let_ r b => do put s!"let {rhs r}"; tm b
  | .call f as b => do put s!"call {atom f} {atoms as}"; tm b
  | .tail f as => put s!"tail {atom f} {atoms as}"
  | .handle r os cs th b => do put s!"handle {r} {ops os} {atoms cs} {atom th}"; tm b
  | .raise op as => put s!"raise {op} {atoms as}"
  | .perform op as b => do put s!"perform {op} {atoms as}"; tm b
  | .label th b => do put s!"label {atom th}"; tm b
  | .handleTail r os cs th => put s!"handleTail {r} {ops os} {atoms cs} {atom th}"
  | .labelTail th => put s!"labelTail {atom th}"
  | .guard c th b => do put s!"guard {atom c} {atom th}"; tm b
  | .guardTail c th => put s!"guardTail {atom c} {atom th}"
  | .cancel k b => do put s!"cancel {atom k}"; tm b
  | .cell i th b => do put s!"cell {atom i} {atom th}"; tm b
  | .cellTail i th => put s!"cellTail {atom i} {atom th}"
  | .cellL l i th b => do put s!"cellL {← laid l} {atom i} {atom th}"; tm b
  | .cellTailL l i th => do put s!"cellTailL {← laid l} {atom i} {atom th}"
  | .lend u r th pre post b => do put s!"lend {flag u} {atom r} {atom th} {atoms pre} {atoms post}"; tm b
  | .mem op as b => do put s!"mem {← memOp op} {atoms as}"; tm b
  | .host id as b => do put s!"host {id} {atoms as}"; tm b
  | .case as cs b => do put s!"case {atoms as} {cs.length}"; for c in cs do clause c
                        tm b
  | .caseTail as cs => do put s!"caseTail {atoms as} {cs.length}"; for c in cs do clause c
  | .repeat r os cs b => do put s!"repeat {r} {ops os} {atoms cs}"; tm b

partial def clause (c : Core.Clause) : M Unit := do
  put (" ".intercalate (toString c.pats.length :: c.pats.map pat))
  tm c.body
  put s!"{← laids c.lays} {nums (c.plain.toList.map fun b => if b then 1 else 0)}"
end

/-- A program in the exchange format. -/
def program (ctors : Array String) (starts : List Nat) (p : Core.Program) : String := Id.run do
  let body : M Unit := do
    put s!"boxes {p.boxes.size}"
    for (k, l) in p.boxes do put s!"{text k} {← laid l}"
    put s!"statics {p.statics.length}"
    for s in p.statics do put (nums s)
    put s!"drops {p.drops.length}"
    for (a, b) in p.drops do put s!"{a} {b}"
    put s!"sigs {p.sigs.size}"
    for s in p.sigs do
      match s with
      | none => put "-"
      | some s => put s!"s {← laids s.params} {← laids s.caps} {← laid s.ret} {flag s.retPlain}"
    put s!"mainLays {← laids p.mainLays}"
    put s!"fns {p.fns.size}"
    for F in p.fns do
      put (toString F.clauses.length)
      for c in F.clauses do clause c
    put "main"
    tm p.main
  let ((), w) := body.run {}
  let head := #["core 1", " ".intercalate ("ctors" :: toString ctors.size :: ctors.toList.map text),
    " ".intercalate ("names" :: toString p.names.size :: p.names.toList.map text),
    s!"starts {nums starts}", s!"lays {w.lays.size}"]
  "\n".intercalate (head ++ w.lays ++ w.out).toList ++ "\n"

/-! The types the typed lowering reads (`Lower.Types`), written after the
untyped Core in `NAME.typed`: each type once in a table, a type's own types
before it, named by its place (`TREF`).

    types
    tys N TY...
    sigs N (`entry` FN TREFS TREFS TREF ROW TREFS N (M HINT...)...)...
                            each function at a signature: captures,
                            parameters, result, operations, type arguments,
                            and each clause's hints, a hint a line
    datas N (NAME TREFS N (TAG TREFS)...)...
    pointers NUMS
    ops N (OP TREFS TREFS RES)...  (`-` or a TREF: what it is resumed with)
    mainHints N HINT...

where

    TY   = `int` | `scalar` BITS | `tuple` TREFS | `data` NAME TREFS
         | `fn` TREFS TREF ROW BOOL ENV | `ref` TREF | `never`
    ENV  = `-` | TREFS
    ROW  = N (OP TREFS)...
    HINT = `ty` TREF | `handler` TREF ROW | `inst` TREF TREFS -/

structure TW where
  out : Array String := #[]
  tys : Array String := #[]
  at_ : Std.HashMap Lower.Ty Nat := {}

abbrev TM := StateM TW

def tput (s : String) : TM Unit := modify fun w => { w with out := w.out.push s }

mutual
partial def tyRef (t : Lower.Ty) : TM Nat := do
  if let some i := (← get).at_[t]? then return i
  let s ← match t with
    | .int => pure "int"
    | .scalar b => pure s!"scalar {b}"
    | .tuple fs => pure s!"tuple {← tyRefs fs}"
    | .data n args => pure s!"data {n} {← tyRefs args}"
    | .fn ps r eff once env => do
      let e ← match env with
        | none => pure "-"
        | some ts => tyRefs ts
      pure s!"fn {← tyRefs ps} {← tyRef r} {← row eff} {flag once} {e}"
    | .ref t => pure s!"ref {← tyRef t}"
    | .never => pure "never"
  modify fun w => { w with tys := w.tys.push s, at_ := w.at_.insert t w.tys.size }
  pure ((← get).tys.size - 1)

partial def tyRefs (ts : List Lower.Ty) : TM String := do
  let mut parts := #[toString ts.length]
  for t in ts do parts := parts.push (toString (← tyRef t))
  pure (" ".intercalate parts.toList)

partial def row (r : Lower.Row) : TM String := do
  let mut parts := #[toString r.length]
  for (op, ts) in r do parts := parts.push s!"{op} {← tyRefs ts}"
  pure (" ".intercalate parts.toList)
end

def hint : Lower.Hint → TM String
  | .ty t => do pure s!"ty {← tyRef t}"
  | .handler t r => do pure s!"handler {← tyRef t} {← row r}"
  | .inst t ts => do pure s!"inst {← tyRef t} {← tyRefs ts}"

def hints (hs : List Lower.Hint) : TM Unit := do
  tput (toString hs.length)
  for h in hs do tput (← hint h)

/-- The types section of `NAME.typed`. -/
def typesText : Option Lower.Types → String
  | none => "types -\n"
  | some C =>
    let body : TM Unit := do
      tput s!"sigs {C.sigs.size}"
      for e in C.sigs do
        let s := e.sig
        tput s!"entry {e.fn} {← tyRefs s.caps} {← tyRefs s.params} {← tyRef s.ret} {← row s.eff} {← tyRefs s.targs} {e.hints.length}"
        for hs in e.hints do hints hs
      tput s!"datas {C.datas.length}"
      for d in C.datas do
        let mut parts := #[toString d.name, ← tyRefs d.args, toString d.ctors.length]
        for (tag, fs) in d.ctors do parts := parts.push s!"{tag} {← tyRefs fs}"
        tput (" ".intercalate parts.toList)
      tput s!"pointers {nums C.pointers}"
      tput s!"ops {C.ops.length}"
      for o in C.ops do
        let res ← match o.result with
          | none => pure "-"
          | some t => do pure (toString (← tyRef t))
        tput s!"{o.op} {← tyRefs o.args} {← tyRefs o.payload} {res}"
      tput "mainHints"
      hints C.mainHints
    let ((), w) := body.run {}
    "\n".intercalate (#["types", s!"tys {w.tys.size}"] ++ w.tys ++ w.out).toList ++ "\n"

def main (args : List String) : IO Unit := do
  let some outDir := args.getLast? | throw (IO.userError "usage: Core.lean FILES... OUT_DIR")
  IO.FS.createDirAll outDir
  for path in args.dropLast do
    let stem := (System.FilePath.mk path).fileStem.getD path
    let out := System.FilePath.mk outDir / stem
    let src ← IO.FS.readFile path
    let files ← moduleFiles path
    match compileSource src true files with
    | .error e => IO.FS.writeFile (out.toString ++ ".err") (e ++ "\n")
    | .ok c =>
      let starts := startLocals c
      IO.FS.writeFile (out.toString ++ ".typed") (program c.ctorNames [] c.checked ++ typesText c.types.get)
      IO.FS.writeFile (out.toString ++ ".pre.core") (program c.ctorNames starts c.core)
      IO.FS.writeFile (out.toString ++ ".core") (program c.ctorNames starts c.core.forMachines)
      let bytes := Bytecode.Encode.file c.ctorNames.toList (compile c.core)
        ++ Bytecode.Encode.list Bytecode.Encode.nat starts
      IO.FS.writeBinFile (out.toString ++ ".gbc") ⟨(bytes.map Nat.toUInt8).toArray⟩
