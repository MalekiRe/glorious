import Glorious
open Glorious Glorious.Syntax

/-! What the compiler's checker finds of the uses and borrows of each
program named, for `compiler/checks/oracle/uses.sh` to compare with
`compiler/checks/usecheck.glorious --oracle` (`compiler/front/uses`). Of each file,
after `== PATH`:

* where the checker accepts the program (a compile as `glorious
  signatures` makes one, `lenient`, refusing nothing), of each function of
  the program's own (not the prelude's nor the library's), as its body is
  once checked (`St.decidedFns`):
  - for each name a `let` or `let mut` binds, at the place of its
    statement, `uses LINE:COL NAME: N`, how often the statements after it
    in its block use it, `Check.usesStmts`: 0, 1, or 2 for more (a callable
    that mentions it one use, an arm of a handler that may run again two);
  - of those used more than once so, `most LINE:COL NAME: N`, the most it
    is used along any one path (`Check.pathUsesWith`, the count that says
    whether a value used once may be), `?` where the count gives up;
  - each `let` whose name is borrowed and so kept in a variable
    (`St.adjust`'s `place`, `Elab.promote`), `place LINE:COL NAME`;
  - each place where a value with a `drop` to run is destroyed
    (`St.dropSites`), `drop LINE:COL KIND NAME`: what the name holds at the
    end of its block (`name`), what a pattern of a `let` bound
    (`let`), a part never read (`part.I`), what a variable flagged for
    giving it away on some path holds (`given`), a statement's value
    (`stmt`), what assigning lets go of (`assign`), what `*r = v` lets go
    of (`deref`);
  then `ok`. Lines in order of place, then text; only those of the first
  file (a place of a module's file is not one of it).
* otherwise `error` and the first error as `glorious run` says it.

A `let` the compiler writes of its own (where the text at its place is not
`let`) is left out, and a name it makes up (`%..`, `x.f`). Run with `lake
env lean --run compiler/checks/oracle/Uses.lean FILES`, or linked as `uses.sh`
does. -/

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

/-- The text from the place `line:col` on (both from 1, the column in
characters), if the text has it. -/
def offsetOf (text : String) (line col : Nat) : Option String :=
  let lines := text.splitOn "\n"
  match lines[line - 1]? with
  | some l => if line == 0 || col == 0 then none else some (String.ofList (l.toList.drop (col - 1)))
  | none => none

/-- The names of the functions the prelude, or the library, has, checked
once for every program. -/
def firstFns (std : Bool) : Std.HashSet String :=
  match (if std then checkedStd else checkedPrelude).get with
  | .ok (_, st) => st.fns.fold (fun s n _ => s.insert n.name) {}
  | .error _ => {}

/-- Every run of statements of a body: each clause's, each label's scope. -/
def runsOf (b : Flat.Body) : List (Array Flat.StmtId) :=
  b.clauses.toList.map (·.body) ++ b.exprs.toList.filterMap fun
    | .labelScope _ body => some body
    | _ => none

/-- A statement under its places, with the outermost place. -/
partial def placed (b : Flat.Body) (s : Flat.StmtId) (at_ : Option (Nat × Nat) := none) :
    Option (Nat × Nat) × Flat.StmtId :=
  match b.stmt s with
  | .located l c inner => placed b inner (at_.orElse fun _ => some (l, c))
  | _ => (at_, s)

def siteText (b : Flat.Body) (names : Syntax.Names) : Elab.SiteName → Option String
  | .name x => some s!"name {b.shown x names}"
  | .letBound x => some s!"let {b.shown x names}"
  | .part x i => some s!"part.{i} {b.shown x names}"
  | .given x => some s!"given {b.shown x names}"
  | .stmt => some "stmt _"
  | .deref => some "deref _"
  | _ => none

/-- The names of the functions a file declares at its top level, `fn f` or
`pub fn f` at the start of a line: of the program's own, though the prelude
or the library has one of the name (which the program's hides, and whose
name says it is the library's). -/
def declaredFns (src : String) : List String :=
  (src.splitOn "\n").filterMap fun line =>
    let cs := line.toList
    let rest := if line.startsWith "pub fn " then some (cs.drop 7) else if line.startsWith "fn " then some (cs.drop 3) else none
    rest.map fun r => String.ofList (r.takeWhile fun c => c.isAlphanum || c == '_')

def report (st : Check.St) (src : String) (std : Bool) : IO Unit := do
  let first := firstFns false
  let library := if std then firstFns true else {}
  let declared := declaredFns src
  let own := st.fns.toList.filter fun (name, _) =>
    !name.name.startsWith "%" && (declared.contains name.name
      || (!Check.libraryOwner name && !first.contains name.name && !library.contains name.name))
  let resumptive := fun (name : Ident) =>
    match (st.headI? name).bind (st.ops[·.id]?) with
    | some sig => sig.result.isSome
    | none => false
  let ctx : Check.ACtx :=
    { names := st.modules.names, fns := {}, declFns := st.declFns, ctors := st.runCtors, aliases := st.runAliases,
      ops := st.runOps, quiet := Check.quietIds, exact := st.runExact, now := st.runNow }
  let isLet := fun (line col : Nat) => (offsetOf src line col).any (·.startsWith "let")
  let mut lines : Array (Nat × Nat × String) := #[]
  for (name, _) in own do
    let some b := st.decidedFns[name.id]? | continue
    for run in runsOf b do
      let run := run.toList
      for (s, i) in run.zipIdx do
        let (at_, inner) := placed b s
        let some (line, col) := at_ | continue
        let xs : List Ident := match b.stmt inner with
          | .let_ p _ => Check.binders ctx p
          | .letMut x _ => [x]
          | _ => []
        if xs.isEmpty || !isLet line col then continue
        let rest := run.drop (i + 1)
        for x in xs do
          let shown := b.shown x st.modules.names
          if shown.startsWith "%" || shown.contains '.' then continue
          let n := Check.usesStmts b resumptive x rest
          lines := lines.push (line, col, s!"uses {line}:{col} {shown}: {n}")
          if n ≥ 2 then
            let (most, _) := Check.pathUsesWith ctx [] x b rest
            let m := match most with
              | some m => toString m
              | none => "?"
            lines := lines.push (line, col, s!"most {line}:{col} {shown}: {m}")
  let mine := fun (owner : FnName) => own.any (·.1 == owner)
  for d in st.adjust do
    if let .place owner l c x := d then
      if mine owner && l != 0 && isLet l c then
        let b := (st.decidedFns[owner.id]?).getD {}
        lines := lines.push (l, c, s!"place {l}:{c} {b.shown x st.modules.names}")
  for (site, _) in st.dropSites do
    if mine site.owner && site.line != 0 then
      let b := (st.decidedFns[site.owner.id]?).getD {}
      let what := if site.assign then some "assign _" else siteText b st.modules.names site.name
      if let some what := what then
        unless what.contains '%' do
          lines := lines.push (site.line, site.col, s!"drop {site.line}:{site.col} {what}")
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
