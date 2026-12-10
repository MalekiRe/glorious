import Glorious
open Glorious Glorious.Syntax

/-! What the compiler's checker finds of the types of each program named,
for `compiler/checks/oracle/types.sh` to compare with `compiler/checks/typecheck.glorious
--oracle` (`compiler/front/types`). Of each file, after `== PATH`:

* where the checker accepts the program (a compile as `glorious
  signatures` makes one, `lenient`, refusing nothing), for each function
  of the program's own (not the prelude's nor the library's), a line
  `fn NAME: TYPE`, its type as the checker found it (`Check.showTy` of its
  scheme, what it is general in `_`); then of each a line `row NAME:
  EFFECTS`, what it performs as its signature is written
  (`Check.writtenSignatures`' `effects`, `{}` for nothing; none where its
  signature cannot be written); then for each `let` a line
  `let LINE:COL NAME: TYPE`, at the place of its statement, each name it
  binds (a name, or names in tuples) with the type the checker found of
  the value (`St.bodyTys`, by the node's identity); a type not known whole
  `?`. Then `ok`.
* otherwise `error` and the first error as `glorious run` says it.

A `let` the compiler writes of its own (where the text at its place is not
`let`) is left out. Run with `lake env lean --run compiler/checks/oracle/Types.lean
FILES`, or linked as `compiler/checks/oracle/types.sh` does. -/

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

/-- The byte the place `line:col` is at (both from 1, the column in
characters), if the text has it. -/
def offsetOf (text : String) (line col : Nat) : Option String :=
  let lines := text.splitOn "\n"
  match lines[line - 1]? with
  | some l => if line == 0 || col == 0 then none else some (String.ofList (l.toList.drop (col - 1)))
  | none => none

/-- A type as the checker shows it, what is known of it filled in. -/
def shownTy (st : Check.St) (t : Check.Ty) : String :=
  match (Check.zonk t).runE st with
  | .ok (t, _) => Check.showTy t
  | .error _ => "?"

/-- The names a pattern binds, with the parts of `t` they are of. -/
partial def bound (st : Check.St) (b : Flat.Body) (p : Pattern) (t : Option Check.Ty) : List (String × String) :=
  match p with
  | .var x =>
    let name := b.shown x
    -- (A variable split into one per field, `l.a`: not as written.)
    if name.startsWith "%" || name.contains '.' then [] else [(name, (t.map (shownTy st)).getD "?")]
  | .tuple ps =>
    let parts : List (Option Check.Ty) := match t.map fun t => (Check.zonk t).runE st with
      | some (.ok (.tuple ts, _)) => if ts.length == ps.length then ts.map some else ps.map fun _ => none
      | _ => ps.map fun _ => none
    (ps.zip parts).flatMap fun (p, t) => bound st b p t
  | _ => []

/-- The names of the functions the prelude, or the library, has, checked
once for every program. -/
def firstFns (std : Bool) : Std.HashSet String :=
  match (if std then checkedStd else checkedPrelude).get with
  | .ok (_, st) => st.fns.fold (fun s n _ => s.insert n.name) {}
  | .error _ => {}

def report (st : Check.St) (src : String) (std : Bool) : IO Unit := do
  let first := firstFns false
  let library := if std then firstFns true else {}
  let own := st.fns.toList.filter fun (name, _) =>
    !Check.libraryOwner name && !first.contains name.name && !library.contains name.name && !name.name.startsWith "%"
  let own := own.toArray.qsort (fun a b => a.1.name < b.1.name)
  for (name, scheme) in own do
    IO.println s!"fn {name.name}: {shownTy st scheme.ty}"
  -- (What each performs, as its signature is written, `Written.effects`.)
  let written : Std.HashMap String Check.Written := (Check.writtenSignatures st).foldl (fun m (n, w) =>
    match w with
    | .ok w => m.insert n w
    | .error _ => m) {}
  for (name, _) in own do
    if let some w := written[name.name]? then
      let effects := if w.effects.isEmpty then "{}" else w.effects
      IO.println s!"row {name.name}: {effects}"
  let mut lines : Array (Nat × Nat × String) := #[]
  for (name, _) in own do
    let some body := st.decidedFns[name.id]? | continue
    let tys : Std.HashMap Nat Check.Ty := ((st.bodyTys[name]?).getD #[]).foldl (fun m (n, t) => m.insert n t) {}
    for s in body.stmts do
      let .located line col inner := s | continue
      let (pat, v) ← match body.stmts[inner]? with
        | some (.let_ p v) => pure (p, v)
        | some (.letMut x v) => pure (.var x, v)
        | _ => continue
      unless (offsetOf src line col).any (·.startsWith "let") do continue
      for (x, t) in bound st body pat (tys[body.idOf v]?) do
        lines := lines.push (line, col, s!"let {line}:{col} {x}: {t}")
  let sorted := lines.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))
  let mut last := ""
  for (_, _, l) in sorted do
    if l != last then IO.println l
    last := l

def main (args : List String) : IO Unit := do
  for path in args do
    IO.println s!"== {path}"
    let src ← IO.FS.readFile path
    let files ← moduleFiles path
    let firstLine := fun (e : String) => (e.splitOn "\n").headD e
    match compileSource src true files (lenient := true) with
    | .error e =>
      -- (A program refused, as it is refused where it is compiled: the
      -- lenient check's error may be another.)
      match compileSource src true files with
      | .error e => IO.println s!"error {firstLine e}"
      | .ok _ => IO.println s!"error {firstLine e}"
    | .ok c =>
      let st := (c.checkKept.toList.flatMap fun (_, vs) => vs.toList.map (·.out)).foldl (fun (best : Option Check.St) s =>
        match best with
        | some b => if s.fns.size > b.fns.size then some s else some b
        | none => some s) none
      match st with
      | none => IO.println "error nothing was checked"
      | some st =>
        if st.refusals.isEmpty then
          report st src (usesStd src files)
          IO.println "ok"
        else
          match compileSource src true files with
          | .error e => IO.println s!"error {firstLine e}"
          | .ok _ => match st.refusals[0]? with
            | some (_, e) => IO.println s!"error {firstLine e.render}"
            | none => pure ()
