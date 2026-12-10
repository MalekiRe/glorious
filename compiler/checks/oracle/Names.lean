import Glorious
open Glorious Glorious.Syntax

/-! What the compiler makes of the names of each program named, for
`compiler/checks/oracle/names.sh` to compare with `compiler/checks/namecheck.glorious --oracle`:

* `ok`, or `refused` and the first error the compiler says of the program
  (`line:col: in `f`: message` where it says those): what a compile as
  `glorious run` does it says, as far as its names are concerned. Only
  what finds names is done (`checkNames`): the program parsed, its names
  resolved (`Modules.resolve`), checked (the checker finds what a name
  left as written is, and the fields a field names, as it infers types:
  its errors are of both) and what it declares collected (`Elab.collect`,
  which says what is declared twice); not elaborated nor lowered, so a
  program refused there only is `ok` here;
* where the names of the program could be resolved (`Modules.resolve`),
  for each module of the program's own (not the prelude's, nor the
  library's), each declaration the module's items name, one a line,
  `use MODULE GLOBAL`: what a name written in an expression, a type or a
  pattern means, by its name in the whole program (`a::b::name`, the first
  module's and the prelude's names bare). What is named after a dot (a
  method, a field) is left out, as are the names the compiler writes itself:
  only a declaration whose own name is a word written in the module's file
  counts. The path a `use` writes is not a use: the resolver keeps nothing of
  it.

`compiler/checks/oracle/names.sh` links it with the compiler's library as a program
of its own; `lake env lean --run compiler/checks/oracle/Names.lean FILES` runs it
interpreted, some fifty times slower. -/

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

/-- The names a type is written with. -/
partial def tyNames : TypeExpr → List String
  | .name x args => x :: args.flatMap tyNames
  | .tuple args => args.flatMap tyNames
  | .fn ps r => ps.flatMap tyNames ++ tyNames r
  | .performs r es | .performsOpen r es => tyNames r ++ es.flatMap fun (e, as) => e :: as.flatMap tyNames
  | .ref _ t _ => tyNames t
  | .proj _ _ args | .paramAssoc _ _ args => args.flatMap tyNames
  | .condition _ _ _ args t => args.flatMap tyNames ++ tyNames t
  | _ => []

/-- The names a pattern is written with: its constructors and constants. -/
partial def patNames (declared : Std.HashSet String) : Pattern → List String
  | .var (.text x) => [x]
  | .ctor (.text c) q args =>
    (if declared.contains c then [c] else q.toList) ++ args.flatMap (patNames declared)
  | .ctor _ _ args | .tuple args | .marked _ args | .array args _ => args.flatMap (patNames declared)
  | _ => []

open Flat in
mutual
/-- The names a body writes, from its clauses: what a dot call calls left
out. (`fuel`: a body is a tree, its parts by place.) -/
partial def exprNames (d : Std.HashSet String) (b : Body) (e : ExprId) : List String :=
  match b.exprs[e]? with
  -- (What the compiler writes of the prelude, `a[i]` and the like: not
  -- written.)
  | some (.name (some "%prelude") _) => []
  | some (.name q (.text x)) => if d.contains x then [x] else q.toList
  | some (.call _ f args) | some (.tailCall _ f args) =>
    let dot := match args[0]?.bind (b.exprs[·]?) with
      | some (.call _ m _) => match b.exprs[m]? with
        | some (.mark .receiver) => true
        | _ => false
      | _ => false
    (if dot then [] else exprNames d b f) ++ args.toList.flatMap (exprNames d b)
  | some (.tuple args) => args.toList.flatMap (exprNames d b)
  | some (.proj x _) | some (.deref x) | some (.reborrow _ x) | some (.fieldOf _ x _) => exprNames d b x
  | some (.closure _ cs) => cs.toList.flatMap (clauseNames d b)
  | some (.handle s cs) => exprNames d b s ++ cs.toList.flatMap (clauseNames d b)
  | some (.labelScope _ ss) => ss.toList.flatMap (stmtNames d b)
  | some (.type t) => tyNames t
  | _ => []

partial def clauseNames (d : Std.HashSet String) (b : Body) (c : ClauseId) : List String :=
  match b.clauses[c]? with
  | some cl => cl.pats.flatMap (patNames d) ++ cl.body.toList.flatMap (stmtNames d b)
  | none => []

partial def stmtNames (d : Std.HashSet String) (b : Body) (s : StmtId) : List String :=
  match b.stmts[s]? with
  | some (.let_ p v) => patNames d p ++ exprNames d b v
  | some (.expr v) | some (.defer v) | some (.letMut _ v) => exprNames d b v
  | some (.assign t v) => exprNames d b t ++ exprNames d b v
  | some (.located _ _ inner) => stmtNames d b inner
  | none => []
end

open Flat in
def bodyNames (d : Std.HashSet String) (b : Body) (roots : List ClauseId) (exprs : List ExprId) : List String :=
  roots.flatMap (clauseNames d b) ++ exprs.flatMap (exprNames d b)

/-- What an item declares, by its names in the whole program. -/
partial def declares : Item → List String
  | .fn n .. | .alias n .. | .typeAlias n .. => [n]
  | .enum n _ cs => n :: cs.map (·.1)
  | .struct n .. => [n]
  | .effect n _ ops => n :: ops.map (·.name)
  | .trait n ms => n :: ms.map (·.name)
  | .traitInfo n .. => [n]
  | .pub _ i => declares i
  | _ => []

/-- The names an item writes. -/
partial def itemNames (declared : Std.HashSet String) : Item → List String
  | .fn _ _ annots ret b => annots.flatMap (fun a => (a.map tyNames).getD []) ++ ((ret.map tyNames).getD [])
      ++ bodyNames declared b b.roots.toList []
  | .alias _ b v => bodyNames declared b b.roots.toList [v]
  | .enum _ _ cs => cs.flatMap fun (_, fs) => fs.flatMap tyNames
  | .struct _ _ fs => fs.flatMap tyNames
  | .effect _ _ ops => ops.flatMap fun op => op.payload.flatMap tyNames ++ ((op.result.map tyNames).getD [])
  | .trait _ ms => ms.flatMap fun m => m.params.flatMap tyNames ++ ((m.ret.map tyNames).getD [])
  | .traitInfo _ supers defaults _ _ _ => supers ++ defaults.flatMap (itemNames declared)
  | .impl i =>
    let head := match i.head with
      | .named h => [h]
      | _ => []
    i.trait.base :: head ++ i.trait.written.flatMap tyNames ++ i.fixed.flatMap (tyNames ·.2)
      ++ i.context.flatMap (fun c => c.trait.base :: c.trait.written.flatMap tyNames ++ c.equal.flatMap (tyNames ·.2))
      ++ i.methods.flatMap (itemNames declared)
  | .typeAlias _ _ t => tyNames t
  | .coerce g _ => [g]
  | .typeDefaults _ ds _ => ds.flatMap (tyNames ·.ty)
  | .use h .. => [h]
  | .bounds _ bs => bs.flatMap fun b => b.trait :: b.args.flatMap tyNames ++ b.assoc.flatMap (tyNames ·.2)
  | .pub _ i => itemNames declared i
  | _ => []

/-- The words of a text: its identifiers. -/
def words (text : String) : Std.HashSet String :=
  match lex text with
  | .ok toks => toks.foldl (fun s t => match t.tok with
      | .ident x => s.insert x
      | _ => s) {}
  | .error _ => {}

def lastSegment' (g : String) : String := (g.splitOn "::").getLastD g

def library (key : String) : Bool :=
  ["std", "core", "alloc"].any fun r => key == r || key.startsWith (r ++ "::")

/-- What `compileSource` says of a program whose names `Modules.resolve`
resolved (`resolved`), as far as names are found: as it does it, as far
as its check, then what the program declares collected as the elaborator
does it. -/
def checkNames (src : String) (files : List (List String × String)) (resolved : Modules.Resolved) :
    Except String Unit := do
  checkUnsafeImpls resolved.items
  let (firstItems, unitItems) := unitsOfFlat resolved.items resolved.info.unitUses
  let resolved := { resolved with items :=
    firstItems ++ unitItems.flatMap (fun (k, is) => Syntax.Item.unit k :: is) }
  let front : Syntax.Flat.FrontJobs := { kept := {}, keep := false }
  let (all, front) ← Syntax.Flat.expandAliases resolved.items front
  let (all, _) := Syntax.Flat.fillDefaults all front
  let withStd := usesStd src files && !hasText src "#![no_std]"
    && (neededStd (src :: files.map (·.2))).isNone
    && !((src :: files.map (·.2)).any mentionsReflection)
  let first : Except String (Nat × Check.St) := if withStd then checkedStd.get else checkedPrelude.get
  let all := match first with
    | .ok (count, _) => all.take count ++ withoutUnreached resolved.info (all.drop count)
    | .error _ => all
  let all := match first with
    | .ok (count, _) => all.take count ++ Elab.splitFieldItems all (all.drop count)
    | .error _ => Elab.splitFieldItems all all
  let all := all.map Syntax.Item.compact
  let seed := mixHash (hash withStd) (hash true)
  let unitList := match first with
    | .ok (count, _) => (unitsOfFlat (all.drop count) resolved.info.unitUses).2
    | .error _ => []
  let units := unitList.map (·.2)
  let library := unitList.length - 1
  let infoKeys := unitList.zipIdx.map fun ((k, is), i) =>
    (unitInfoKey resolved.info ((unitList.take i).map (·.1)) k is, hash k)
  let names :=
    let tableOf := fun (st : Check.St) => { st.modules.names with nodes := st.tyIds.map }
    let fromFirst := match first with
      | .ok (_, st) => tableOf st
      | .error _ => {}
    let own := (unitList.getLast?.map (·.1)).getD ""
    let libraryItems := (all.foldl (fun (acc : Array Syntax.Item × Bool) item => match item with
      | .unit k => (acc.1.push item, k == own)
      | _ => if acc.2 then acc else (acc.1.push item, acc.2)) (#[], false)).1.toList
    namesOf all resolved.info (namesOf libraryItems resolved.info fromFirst.rebase)
  let resolved := { resolved with info := { resolved.info with names } }
  let all := all.map (Syntax.Flat.Item.numbered names)
  let first := first.map fun (count, st) => ((withoutUnitMarksFlat (all.take count)).length, st)
  let all := withoutUnitMarksFlat all
  let cut := fun (rest : List Syntax.Item) =>
    if (units.map List.length).sum == rest.length then
      ((units.foldl (fun (acc : List (List Syntax.Item) × List Syntax.Item) (u : List Syntax.Item) =>
        (acc.1 ++ [acc.2.take u.length], acc.2.drop u.length)) ([], rest)).1).zip infoKeys
    else [(rest, hash resolved.info, hash "program")]
  let checked := match resolved.info.shadowed, first with
    | false, .ok (count, first) =>
      Check.checkUnitsKept first (cut (all.drop count)) resolved.info (mixHash seed (hash count)) {}
        (library := if (units.map List.length).sum == (all.drop count).length then library else 0)
        (groupsKept := none)
    | true, .ok (count, _) =>
      Check.checkUnitsKept {} ((all.take count, hash resolved.info.text, hash "prelude") :: cut (all.drop count))
        resolved.info (mixHash seed 77) {} (own := false)
    | _, _ => ((Check.checkProgram all resolved.info).map (·, [], [], #[])).mapError (fun e => ({ msg := e } : Syntax.Said))
  match checked with
  | .ok (blocks, _) =>
    -- (Traits and implementations are lowered into functions first, named
    -- after both: what they declare is not declared twice with the rest.)
    let all := (Syntax.Item.withoutIntrinsics all).filter fun
      | .trait .. | .impl _ => false
      | _ => true
    discard <| Elab.collectDeclared blocks.names all
  | .error e =>
    let consts : Std.HashMap String Syntax.ConstOf := all.foldl (fun m item =>
      (Syntax.Item.bodies item).foldl (fun m (n, b) => match b.comptime with
        | some c => m.insert n c
        | none => m) m) {}
    throw (e.withConsts (consts[·]?)).render

def main (args : List String) : IO Unit := do
  for path in args do
    IO.println s!"== {path}"
    let src ← IO.FS.readFile path
    let files ← moduleFiles path
    match parseProgram src files (few := true) with
    | .error e =>
      -- (A module that has no file is a name not found; else the text is
      -- not read, which `compiler/checks/oracle/parse.sh` compares.)
      if (e.splitOn "has no file").length > 1 then IO.println s!"error {e}" else IO.println "error syntax"
    | .ok (prelude, items, _, _, _) =>
      match Modules.resolve prelude items with
      | .error e => for line in e.splitOn "\n" do IO.println s!"error {line}"
      | .ok r =>
        match checkNames src files r with
        | .ok _ => IO.println "ok"
        | .error e => for line in e.splitOn "\n" do IO.println s!"error {line}"
        let declared : Std.HashSet String := r.items.foldl (fun s i => (declares i).foldl (·.insert ·) s) {}
        -- (Each module's items, after the mark with its key.)
        let mut unit : Option String := none
        let mut out : Std.HashSet String := {}
        let texts := ([], src) :: files
        let mut wordsOf : Std.HashMap String (Std.HashSet String) := {}
        for item in r.items do
          if let .unit k := item then
            unit := some k
            continue
          let some k := unit | continue
          if library k then continue
          -- (A module written inside a file is of that file.)
          let segs := if k.isEmpty then [] else k.splitOn "::"
          let file := ((List.range (segs.length + 1)).reverse.findSome? fun n =>
            texts.find? (·.1 == segs.take n)).map (·.2)
          let ws ← match wordsOf[k]? with
            | some ws => pure ws
            | none =>
              let ws := words (file.getD "")
              wordsOf := wordsOf.insert k ws
              pure ws
          for g in itemNames declared item do
            -- (A scalar type is the machine's, no declaration: the name the
            -- prelude's function of it has, `usize(n)`, is another.)
            let scalar := g == "i64" || Syntax.scalars.any (·.1 == g)
            if declared.contains g && !scalar && ws.contains (lastSegment' g) then
              out := out.insert s!"use {if k.isEmpty then "crate" else k} {g}"
        for line in out.toList.toArray.qsort (· < ·) do IO.println line
