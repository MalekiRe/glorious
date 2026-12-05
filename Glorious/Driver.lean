module

public import Glorious.Trace
public import Glorious.Syntax.Parser
public import Glorious.Syntax.Resolve
public import Glorious.Syntax.Modules
public import Glorious.Elab
public import Glorious.Elab.Instances
public import Glorious.Elab.Specialize
public import Glorious.Elab.Lower
public import Glorious.Comptime
public import Glorious.Check
public import Glorious.Hints
public import Glorious.Core.Show
public import Glorious.Lower.Typed
public import Glorious.Prelude
public import Glorious.Std
public import Glorious.Compile
public import Glorious.Core.Semantics
public import Glorious.Core.Cleanup
public import Glorious.Bytecode.Semantics
public import Glorious.Bytecode.Encode

/-!
# Driver

Source text to Core, and helpers to run a program on both machines.
-/

public section

namespace Glorious

/-- What is read of a text before any text is parsed: what it declares. -/
structure TextRead where
  said : Syntax.TextSyntax

/-- Texts as earlier compiles read them, each a job (`Jobs`) of its path
whose own input is its text: one that is the same is not lexed again. -/
abbrev Texts := Jobs.Table TextRead

/-- Modules' items as earlier compiles parsed them, each a job of its path
(`parseRead`). -/
abbrev Parsed := Jobs.Table (List Syntax.Item)

/-- Each stage's jobs (`Jobs.Table`), as compiles of a program kept them:
what a compile takes from the ones before (`compileSource`'s `stages`), and
makes for the next (`Compiled.made`). -/
structure Stages where
  /-- Each text as read (`Texts`). -/
  texts : Texts := {}
  /-- Each module's items, as parsed (`Parsed`). -/
  parsed : Parsed := {}
  /-- Each group of the program's own text's items, as parsed
  (`Syntax.ItemsKept`). -/
  items : Syntax.ItemsKept := {}
  /-- Each module's items, as name resolution made them
  (`Syntax.Modules.UnitsKept`). -/
  units : Syntax.Modules.UnitsKept := {}
  /-- What the front end's passes made of each item (`Syntax.Flat.FrontJobs`). -/
  front : Jobs.Table (List Syntax.Item) := {}
  /-- What the checker's jobs of the program's own units added
  (`Check.Deltas`). -/
  groups : Check.Deltas := {}
  /-- Each function as lowered (`Elab.LowerKept`). -/
  lower : Elab.LowerJobs := {}
  /-- What elaborating each top-level function made (`Elab.ElabOut`). -/
  elaborated : Elab.ElabJobs := {}
  /-- Each function's hints at each signature (`Hints.HintsJobs`). -/
  hints : Hints.HintsJobs := {}
  /-- Each function as lowered by its types at each signature
  (`Lower.TypedJobs`). -/
  typed : Lower.TypedJobs := {}
  /-- The table of names the compile went on from (`Syntax.Names`): the
  next goes on from it, so that what is kept means what it did. -/
  names : Syntax.Names := {}

/-- What C is told of a program (`glorious headers`, `cHeaderOf`): its
`#[repr(C)]` structs (name, fields' types, fields' names) and its `pub
extern "C" fn`s (symbol, what each takes, what it gives). -/
structure CHeader where
  structs : List (String × List Syntax.TypeExpr × List String) := []
  fns : List (String × List Syntax.TypeExpr × Syntax.TypeExpr) := []

structure Compiled where
  /-- What the machines run: `checked` lowered by its types (`Lower.lowered`),
  where it can be; otherwise `checked` itself. -/
  core : Core.Program
  /-- The Core as elaborated, before it is lowered. -/
  checked : Core.Program := core
  /-- Whether `core` is `checked` lowered. -/
  lowered : Bool := false
  ctorNames : Array String
  fnNames : Array String
  opNames : Array String
  /-- Each `extern "C" fn` written in the program (`Attr.cExport`): its
  function, symbol, signature's function, VM entry and whether it is `pub`. -/
  cExports : List (List String) := []
  /-- The libraries its `extern` blocks are in (`#[link(name = ..)]`). -/
  cLinks : List String := []
  /-- What C is told of it (`glorious headers`). -/
  cHeader : CHeader := {}
  /-- The types of `checked`'s functions (`Hints`): what the typed lowering
  works from. -/
  types : Thunk (Option Lower.Types) := Thunk.pure none
  /-- What the checker kept, for a later compile of the program in the same
  process (`Check.Kept`). -/
  checkKept : Check.Kept := {}
  /-- The prelude (and library) as checked, where this compile checked it:
  for a later process, by whether the library is in. -/
  firstMade : Option (Bool × (Nat × Check.St)) := none
  /-- What the checker kept of the library's modules, for any program that
  begins with them. -/
  libraryKept : Check.Kept := {}
  /-- Each stage's results, where `stages` was given: for the next compile of
  the program. -/
  made : Stages := {}
  /-- Of each constructor, by its tag: its type's name and its fields'
  (`Elab.Output.ctorTypes`). -/
  ctorTypes : Array (String × List String) := #[]
  /-- The unit each function the program writes is in (`fnUnitsOf`). -/
  fnUnits : Std.HashMap String String := {}
  /-- The functions that work out a constant (`Elab.Output.consts`), worked
  out when the program is lowered (`Compiled.lower`). -/
  consts : Std.HashMap Nat (Syntax.ConstOf × Bool) := {}

/-- What of a program's modules a unit's check reads besides its own items:
the coercions that apply in it, the dot calls among its calls the resolver
found more than one function for, and which fields of the constructors of it
and of the units before it are `pub`. -/
def unitInfoKey (info : Syntax.ModuleInfo) (before : List String) (unit : String)
    (items : List Syntax.Item) : UInt64 :=
  -- (The calls of its bodies, where they are kept.)
  let ids : Std.HashSet Nat := items.foldl (fun set i =>
    i.allBodies.foldl (fun set b => b.exprs.foldl (fun set n => match n with
      | .call id _ _ | .tailCall id _ _ => set.insert id
      | _ => set) set) set) {}
  let alts := info.dotAlts.filter fun (id, _) => ids.contains id
  let seen := unit :: before
  let vis := info.fieldVis.filter fun (_, home, _) => seen.contains home
  hash (unit, info.coercions.lookup unit, alts, vis, info.text, info.shadowed)

/-- Every name a body writes, bound or not, and every field or function named
after a dot, read off its nodes where they are kept: more than it can mean,
never less. -/
def namesInBody (acc : List String) (b : Syntax.Flat.Body) : List String :=
  b.exprs.foldl (fun acc n => match n with
    | .name _ x | .ref _ x => b.shown x :: acc
    | .refField _ _ x path _ => b.shown x :: path.map (fun | .field f => b.shown f | .ctor c _ => c) ++ acc
    | .fieldOf _ _ x => b.shown x :: acc
    | _ => acc) acc

/-- The calls an item's bodies make, by their numbers. -/
partial def callIdsIn : Syntax.Item → List Nat
  | .fn _ _ _ _ b | .alias _ b _ => b.exprs.toList.filterMap fun
    | .call id _ _ | .tailCall id _ _ => some id
    | _ => none
  | .impl { methods := methods, .. } => methods.flatMap callIdsIn
  | .traitInfo _ _ defaults _ _ _ => defaults.flatMap callIdsIn
  | .pub _ item => callIdsIn item
  | .module _ (some body) => body.flatMap callIdsIn
  | _ => []

/-- The names written in an item that is not one of the library's functions. -/
partial def namesInItem (acc : List String) : Syntax.Item → List String
  | .fn _ _ _ _ b => namesInBody acc b
  | .impl { methods := methods, .. } => methods.foldl namesInItem acc
  | .traitInfo _ _ defaults _ _ _ => defaults.foldl namesInItem acc
  | .alias _ b _ => namesInBody acc b
  | (.coerce name _) => name :: acc
  | .pub _ item => namesInItem acc item
  | .module _ (some body) => body.foldl namesInItem acc
  | _ => acc

/-- The library's modules read for one program, without the functions none of
the program's text can reach: each is kept if what is kept names it (by its
name in the whole program, as the resolver wrote it), or names after a dot
what it is the type's own function of (`ModuleInfo.ownNamed`), or has it
among a dot call's alternatives (`ModuleInfo.dotAlts`). (They are known to
be well typed: the library is checked whole by the tests. A function its
text names but nothing calls is kept, and so checked, as it was.) -/
partial def withoutUnreached (info : Syntax.ModuleInfo) (items : List Syntax.Item) : List Syntax.Item := Id.run do
  -- (Which are in a module of the library: by the mark before them.)
  let (inLibrary, _) := items.foldl (fun (acc : Array Bool × Bool) item => match item with
    | .unit k => (acc.1.push false, info.libraryUnits.contains k)
    | _ => (acc.1.push acc.2, acc.2)) (#[], false)
  let isLibraryFn : Syntax.Item × Nat → Option String
    | (.fn name _ _ _ _, k) => if inLibrary.getD k false then some name else none
    | _ => none
  -- (A type's own functions by the name written after a dot; a dot call's
  -- alternatives by its call.)
  let owned : Std.HashMap String (List String) := info.ownNamed.foldl (fun m (f, gs) => m.insert f gs) {}
  let alts : Std.HashMap Nat (List String) := info.dotAlts.foldl (fun m (i, gs) => m.insert i gs) {}
  let reads := fun (item : Syntax.Item) =>
    let named := namesInItem [] item
    named ++ named.flatMap (owned.getD · []) ++ (callIdsIn item).flatMap (alts.getD · [])
  let mut wanted : Std.HashSet String := {}
  let indexed := items.zipIdx
  for (item, k) in indexed do
    if (isLibraryFn (item, k)).isNone then
      for n in reads item do wanted := wanted.insert n
  let mut kept : Std.HashSet Nat := {}
  let mut changed := true
  while changed do
    changed := false
    for (item, k) in indexed do
      if let some name := isLibraryFn (item, k) then
        if !kept.contains k && wanted.contains name then
          kept := kept.insert k
          changed := true
          for n in reads item do wanted := wanted.insert n
  pure <| indexed.filterMap fun (item, k) =>
    if (isLibraryFn (item, k)).isSome && !kept.contains k then none else some item

/-- Does `text` have `pat` in it, byte for byte. -/
def hasText (text pat : String) : Bool := Id.run do
  let t := text.toUTF8
  let p := pat.toUTF8
  if p.size == 0 then return true
  if p.size > t.size then return false
  let first := p[0]!
  for i in [0:t.size - p.size + 1] do
    if t[i]! == first then
      let mut ok := true
      for j in [1:p.size] do
        if t[i + j]! != p[j]! then
          ok := false
          break
      if ok then return true
  return false
/-- What the library marks `#[prelude]` (`Attr.prelude`), each name with
its module's last name: read off the library's texts, as what a text
mentions is (an `enum`'s constructors and an effect's operations with it),
so that what is read is known before any text is parsed. -/
def libraryPreludeNames : List (String × String) := Id.run do
  let ident := fun (s : String) => (s.trimAscii.toString.takeWhile fun c => c.isAlphanum || c == '_').toString
  let mut out : Array (String × String) := #[]
  for (path, text) in Std.texts do
    let some m := (if path.length == 2 then path.getLast? else none) | continue
    let lines := text.splitOn "\n"
    for (line, k) in lines.zipIdx do
      unless line.trimAscii.toString == "#[prelude]" do continue
      let decl := (lines[k + 1]?.getD "").trimAscii.toString
      let decl := if decl.startsWith "pub " then (decl.drop 4).toString else decl
      let kind := ident decl
      let rest := (decl.drop kind.length).toString
      let name := ident rest
      out := out.push (name, m)
      -- (An `enum`'s constructors, an effect's operations, between braces.)
      if kind == "enum" || kind == "effect" then
        let inner := ((rest.splitOn "{").getD 1 "").splitOn "}" |>.headD ""
        for part in inner.splitOn (if kind == "enum" then "," else ";") do
          let n := ident part
          unless n.isEmpty do out := out.push (n, m)
  pure out.toList


/-- The modules of the names of the library's prelude a text writes
(`Syntax.Modules.libraryPrelude`) as names of their own, and neither
declares nor brings itself: the program then reads the library, and those.
(What is read, not what a name means: a name the text declares is its own
whatever is read.) One pass over the text's words. -/
def preludeModules (text : String) : List String := Id.run do
  -- (Over the bytes: a word is of ASCII letters, digits and `_`, and the
  -- bytes of any other character are none of those, as the character is
  -- not. Each word made once, from its bytes.)
  let isWord := fun (b : UInt8) => (b ≥ 48 && b ≤ 57) || (b ≥ 65 && b ≤ 90) || (b ≥ 97 && b ≤ 122) || b == 95
  let decls := ["fn", "enum", "struct", "type", "trait", "effect", "const", "let"]
  let bytes := text.toUTF8
  let n := bytes.size
  let mut mentioned : Std.HashSet String := {}
  let mut own : Std.HashSet String := {}
  let mut before : UInt8 := 32
  let mut start := 0
  let mut inWord := false
  let mut afterPath := false
  let mut prev := ""
  let mut inUse := false
  for i in [0:n + 1] do
    let b := if i < n then bytes[i]! else 32
    if isWord b then
      if !inWord then
        inWord := true
        start := i
        afterPath := before == 58 || before == 46
    else
      if inWord then
        inWord := false
        let word := String.fromUTF8! (bytes.extract start i)
        if word == "use" then
          prev := word
          inUse := true
        else
          if inUse || afterPath || decls.contains prev then own := own.insert word
          else mentioned := mentioned.insert word
          prev := word
      if b == 59 then inUse := false
      if b != 32 && b != 10 then before := b
  pure ((libraryPreludeNames.filter fun (name, _) =>
    mentioned.contains name && !own.contains name).map (·.2)).eraseDups

def mentionsPrelude (text : String) : Bool := !(preludeModules text).isEmpty

/-- Does a program have the standard library: does it name `std`, and have no
module `std` of its own? -/
def usesStd (src : String) (files : List (List String × String)) : Bool :=
  let named := fun (text : String) =>
    hasText text "std" || hasText text "core::" || hasText text "alloc::"
  let own := fun (text : String) =>
    hasText text "mod std {" || hasText text "mod std{"
  (named src || mentionsPrelude src || files.any fun (_, text) => named text || mentionsPrelude text)
    && !own src && !files.any fun (path, _) => path.head? == some "std"

/-- An `unsafe trait` is implemented with `unsafe impl`, and nothing else is. -/
partial def checkUnsafeImpls (items : List Syntax.Item) : Except String Unit := do
  let rec flat : List Syntax.Item → List Syntax.Item
    | [] => []
    | .pub _ i :: rest => flat (i :: rest)
    | .module _ (some body) :: rest => flat body ++ flat rest
    | i :: rest => i :: flat rest
  let all := flat items
  let shown := Syntax.lastSegment
  let traits := all.filterMap fun
    | .attr .unsafeTrait [name] => some name
    | _ => none
  let promised := all.filterMap fun
    | .attr .unsafeImpl [tr, head] => some (tr, head)
    | _ => none
  -- `impl !Trait for Type {}`: no implementation says otherwise.
  let denied := all.filterMap fun
    | .attr .negativeImpl [tr, head] => some (tr, head)
    | _ => none
  for item in all do
    if let .impl { trait := tr, head := head, .. } := item then
      let tr := tr.base
      let head := head.spell
      if denied.contains (tr, head) then
        throw s!"`{shown head}` is said not to have `{shown tr}` (`impl !{shown tr} for {shown head}`), and an implementation says it does"
  for item in all do
    if let .impl { trait := tr, head := head, .. } := item then
      let tr := tr.base
      let head := head.spell
      let said := promised.contains (tr, head)
      if traits.contains tr && !said then
        throw s!"`{shown tr}` is an `unsafe trait`: its implementation for `{shown head}` is written `unsafe impl {shown tr} for {shown head}`"
      if !traits.contains tr && said then
        throw s!"`unsafe impl {shown tr} for {shown head}`: `{shown tr}` is not an `unsafe trait`"

/-- The prelude read, once. -/
def readPrelude : Thunk (Except String (List Syntax.Item × Syntax.Fixities)) := Thunk.mk fun _ =>
  match Syntax.parse {} Prelude.source (reflect := false) with
  | .ok (items, fix) => .ok (Syntax.textItem :: items, fix)
  | .error e => .error s!"prelude: {e}"

/-- The constructors with named fields the prelude declares: known to every
text, as the prelude's names are (`IoError { code: 2 }`). -/
def preludeRecords : Thunk (List String) := Thunk.mk fun _ =>
  match Syntax.textSyntax [] Prelude.source with
  | .ok t => t.records
  | .error _ => []

/-- The library's texts read, once: what each says before it is parsed, the
operators of each of its modules in a program that declares none, every
name written in the texts, and each text parsed. A program that names the
library reads them the same, unless it has a constructor with named fields
whose name the library's texts write, or brings an operator into one of the
library's modules: then they are read again for that program. -/
structure StdRead where
  said : List Syntax.TextSyntax
  names : Std.HashSet String
  tables : List (List String × Syntax.Fixities)
  parsed : Array (List Syntax.Item)

def readStd : Thunk (Except String StdRead) := Thunk.mk fun _ => do
  let (_, fix) ← readPrelude.get
  let syn ← Std.texts.mapM fun (path, text) => Syntax.textSyntax path text
  let records := preludeRecords.get ++ syn.flatMap (·.records)
  let tables ← Syntax.joinFixities fix ((← Syntax.textSyntax [] "") :: syn)
  let mut parsed : Array (List Syntax.Item) := #[]
  for ((path, text), k) in Std.texts.zipIdx do
    match Syntax.parse fix text (base := 1000000 * (k + 2)) (records := records) (tables := tables)
        (path := path) (fixed := true) (reflect := false) with
    | .ok (items, _) => parsed := parsed.push items
    | .error e => throw s!"module `{"::".intercalate path}`: {e}"
  let names := syn.foldl (fun set s => s.names.foldl (fun set n => set.insert n) set) {}
  pure { said := syn, names := names, tables := tables, parsed := parsed }

/-- Where a scan for names of the library is (`libraryNames`). -/
structure LibScan where
  word : String := ""
  last : String := ""
  /-- The root the last word was, where only colons came after it. -/
  root : Option String := none
  colons : Nat := 0
  /-- The root whose module the word being read names. -/
  module : Option String := none
  many : Bool := false
  named : List (List String) := []

/-- How a text names the library: whether some way says more than one
module, or all (`std::{a, b}`, `std::*`, `use std;`), and each
`root::module` it writes. One pass over the characters. -/
def libraryNames (text : String) : Bool × List (List String) :=
  let roots := ["std", "core", "alloc"]
  let isWord := fun (c : Char) => c.isAlphanum || c == '_'
  let s := (text.push ' ').foldl (init := ({} : LibScan)) fun s c =>
    if isWord c then
      if s.word.isEmpty then
        { s with word := s.word.push c, module := if s.colons == 2 then s.root else none }
      else { s with word := s.word.push c }
    else
      -- (A word ends.)
      let s := if s.word.isEmpty then s else
        { s with
          named := match s.module with
            | some r => [r, s.word] :: s.named
            | none => s.named
          many := s.many || (c == ';' && s.last == "use" && roots.contains s.word)
          root := if roots.contains s.word then some s.word else none
          last := s.word, word := "", module := none, colons := 0 }
      if c == ':' && s.root.isSome && s.colons < 2 then { s with colons := s.colons + 1 }
      else if s.colons == 2 && (c == '{' || c == '*') then { s with many := true, colons := 0, root := none }
      else { s with colons := 0, root := none }
  (s.many, s.named.reverse)

/-- The library's modules a program needs: those its texts name after
`std::`, `core::` or `alloc::`, and those that these name in turn; with the
texts of the three roots cut down to them. Nothing where the texts name the
library some other way (`use std::{a, b}`), and all of it is then read. -/
def neededStd (texts : List String) : Option (List (List String × String)) :=
  let roots := ["std", "core", "alloc"]
  let scanned := texts.map libraryNames
  if scanned.any (·.1) then none
  else
    let named := fun (text : String) => (libraryNames text).2
    let rec close (fuel : Nat) (have_ todo : List (List String)) : List (List String) :=
      match fuel, todo with
      | 0, _ => have_
      | _, [] => have_
      | fuel + 1, path :: rest =>
        if have_.contains path then close fuel have_ rest
        else match Std.texts.lookup path with
          | some text => close fuel (path :: have_) (named text ++ rest)
          | none => close fuel have_ rest
    -- (The modules of the library's prelude a text writes names of.)
    let prelude := (texts.flatMap preludeModules).eraseDups.map (["std", ·])
    let needed := close 4096 [] (prelude ++ scanned.flatMap (·.2))
    -- (With the modules inside each, and what those name.)
    let inside := fun (have_ : List (List String)) =>
      (Std.texts.filter fun (path, _) => have_.any fun p => p.length < path.length && p.isPrefixOf path)
    let needed := close 4096 needed
      (((inside needed).map (·.1)) ++ (inside needed).flatMap fun (_, text) => named text)
    let needed := needed ++ ((inside needed).map (·.1)).filter (!needed.contains ·)
    if needed.isEmpty then some []
    else
      -- (A root says only which of its modules there are.)
      let rootOf := fun (r : String) =>
        (needed.filter fun path => path.head? == some r && path.length == 2).foldl (fun text path =>
          text ++ s!"pub mod {path.getLastD ""};\n") ""
      let usedRoots := roots.filter fun r => needed.any (·.head? == some r)
      some (usedRoots.map (fun r => ([r], rootOf r))
        ++ Std.texts.filter fun (path, _) => needed.contains path)

/-- The library's texts, each lexed once in a process, where it is first
read: a compile reads a module's tokens three times (for its fixities, its
syntax and its items). -/
def stdLexed : List (List String × Thunk (Except String (Array Syntax.Token))) :=
  Std.texts.map fun (path, text) => (path, Thunk.mk fun _ => Syntax.lex text)

/-- A library module's tokens, if this is its text as the library has it (a
compile that reads only some modules reads a root that names only those). -/
def stdTokens (path : List String) (text : String) : Option (Array Syntax.Token) :=
  if (Std.texts.lookup path) != some text then none else
  (stdLexed.lookup path).bind fun th => match th.get with
    | .ok toks => some toks
    | .error _ => none

/-- A program's own texts lexed: the first module's under the empty path. -/
def lexTexts (src : String) (files : List (List String × String)) :
    Except String (List (List String × Array Syntax.Token)) :=
  (([], src) :: files).mapM fun (path, text) => do pure (path, ← Syntax.lex text)

/-- A text read so: as `kept` has it, or from its tokens. -/
def readText (fix : Syntax.Fixities) (kept : Texts) (path : List String) (text : String)
    (toks : Option (Array Syntax.Token)) : Except String (UInt64 × Jobs.Kept TextRead) := do
  let (_, k) ← kept.runE (hash path) (hash text) #[] fun _ => do
    let toks ← match toks with
      | some t => pure t
      | none => Syntax.lex text
    let _ ← Syntax.declaredSyntax fix text toks
    pure ⟨← Syntax.textSyntax path text toks⟩
  pure (hash path, k)

/-- What parsing a module reads of the other texts: the constructors with
named fields, and its module's operators. (Its own input is its text, where
its callables are numbered from, whether arrays have lengths, and whether
reflection is written; the prelude's operators are this compiler's, as is
what keeps it.) -/
def parseRead (records : List String) (tables : List (List String × Syntax.Fixities))
    (path : List String) : Jobs.Id × UInt64 :=
  (⟨Jobs.Stage.textsDeclare, 0⟩, hash (records, (tables.lookup path).map Syntax.fixKey))

/-- Does a text name reflection, `std::reflect`, through which alone
anything asks a type's `Reflect`. -/
def mentionsReflection (text : String) : Bool := hasText text "std::reflect"

/-- A type `main` is written with, as the program's start writes it: of
`main`'s type parameters, each type `()` and each lifetime `'static`, and
each of its rows' parameters `fill`, what it is where nothing else decides
it. -/
partial def closedForMain (ps : List Syntax.TypeParam) (fill : List (String × List Syntax.TypeExpr)) :
    Syntax.TypeExpr → Syntax.TypeExpr
  | .name n args =>
    if args.isEmpty && ps.any (fun p => p.name == n && p.kind == .type) then .tuple []
    else .name n (args.map (closedForMain ps fill))
  | .lifetime l => if ps.any (·.name == l) then .lifetime "'static" else .lifetime l
  | .tuple ts => .tuple (ts.map (closedForMain ps fill))
  | .fn args r => .fn (args.map (closedForMain ps fill)) (closedForMain ps fill r)
  | .performs r effs =>
    let param := fun (n : String) => n == Syntax.rowMark || ps.any (fun p => p.name == n && p.kind == .row)
    let own := effs.filterMap fun (n, args) => if param n then none else some (n, args.map (closedForMain ps fill))
    let more := if effs.any (param ·.1) then fill.filter fun (n, _) => !own.any (·.1 == n) else []
    .performs (closedForMain ps fill r) (own ++ more)
  | .ref u t l => .ref u (closedForMain ps fill t) (l.map fun l => if ps.any (·.name == l) then "'static" else l)
  | t => t

/-- What a program starts at, where the library has what runs `main`
(`#[lang(run_main)]`, spec-freeze.md §5 Q5): `run_main(main)`, which gives
what `main` gives. A row parameter of `main` is what `run_main` answers
(`Console`) that `main`'s own row does not say: `main` performs it, and
nothing else decides it. -/
def entryItem (ps : List Syntax.TypeParam) (ret : Option Syntax.TypeExpr) : Syntax.Item :=
  let (r, row) := match ret with
    | some (.performs t effs) => (t, effs)
    | some t => (t, [])
    | none => (.tuple [], [])
  let fill := if row.any (Syntax.lastSegment ·.1 == "Console") then [] else [("Console", [])]
  Syntax.Item.fnOf Syntax.entryName [] (some (closedForMain ps fill r))
    [.mk [] [.expr (.call Syntax.entryCallId (.name (some Syntax.langQual) (.text Syntax.runMainKey)) [.name none (.text "main")])]]

/-- The prelude and a program as written: the first module's text, and the
texts of the modules that are files of their own, each with its path. Where
the program says `mod name;` the items of that module's text are put. -/
def parseProgram (src : String) (files : List (List String × String)) (check : Bool := true)
    (few : Bool := false) (lexed : List (List String × Array Syntax.Token) := [])
    (parsedKept : Parsed := {}) (preludeKept : Option (List Syntax.Item × Syntax.Fixities) := none)
    (texts : Texts := {}) (itemsKept : Option Syntax.ItemsKept := none) :
    Except String (List Syntax.Item × List Syntax.Item × List (UInt64 × Jobs.Kept (List Syntax.Item))
      × List (UInt64 × Jobs.Kept TextRead) × Syntax.ItemsKept) := do
  -- (The program's own texts lexed once, where they were not already.)
  let lexed ← if !lexed.isEmpty then pure lexed else lexTexts src files
  let tokensOf := fun (path : List String) => lexed.lookup path
  -- The library's texts are files of the program, before its own.
  -- (`#![no_std]`: without the library, whatever the text mentions.)
  let std := usesStd src files && !hasText src "#![no_std]"
  let own := files
  -- (`few`: only the library's modules the program needs, read and checked
  -- with it, where it is one program that is compiled: the whole library
  -- read once serves many.)
  let needed := if few && std then neededStd (src :: own.map (·.2)) else none
  let library := needed.getD Std.texts
  let files := if std then library ++ files else files
  -- (The prelude as an earlier process of this compiler parsed it, where
  -- one did: `preludeKept`.)
  let (prelude, fix) ← Trace.timed "parse: the prelude" fun _ => if check then (match preludeKept with | some p => pure p | none => readPrelude.get) else
    match Syntax.parse {} Prelude.unchecked (reflect := false) with
    | .ok (items, fix) => pure (Syntax.textItem :: items, fix)
    | .error e => throw s!"prelude: {e}"
  -- The library's texts as they were read once, where the program names it.
  let read ← if std && check && needed.isNone then
      (do pure (some (← readStd.get)) : Except String (Option StdRead))
    else pure none
  -- Operators and the constructors with named fields are known to every
  -- text, whichever declares them.
  let ownRead ← Trace.timed "parse: what each text declares" fun _ => (([], src) :: own).mapM fun (path, text) =>
    readText fix texts path text (tokensOf path)
  let said := ownRead.map (·.2.out.said)
  let unread ← Trace.timed "parse: what the library declares" fun _ => match read with
    | some _ => pure []
    | none => (if std then library else []).mapM fun (path, text) => readText fix texts path text (stdTokens path text)
  let librarySaid := match read with
    | some r => r.said
    | none => unread.map (·.2.out.said)
  let ordered := said.take 1 ++ librarySaid ++ said.drop 1
  let records := (if check then preludeRecords.get else []) ++ ordered.flatMap (·.records)
  -- An operator's fixity is its module's.
  let tables ← Syntax.joinFixities fix ordered
  -- The library as it was read once is the library as this program reads
  -- it, if none of the program's own constructors with named fields is a
  -- name the library writes, and its modules have the operators they had.
  -- (Each type's `Reflect` is written only where a text names reflection:
  -- otherwise nothing could ask it, and it would be read and declared for
  -- nothing. The prelude's types always have theirs.)
  let reflect := check && ((src :: own.map (·.2)) ++ library.map (·.2)).any mentionsReflection
  let kept : Option StdRead := read.bind fun r =>
    let mine := said.flatMap (·.records)
    if mine.any r.names.contains then none
    else if r.tables.all fun (p, table) => p.isEmpty || tables.lookup p == some table then some r
    else none
  -- A program's own arrays are of a length their type says, `[T; N]`:
  -- there is no growable array.
  let fixed := true
  -- (Each group of its items as an earlier compile parsed it, where it is
  -- where it was, written alike: `itemsKept`.)
  let (items, _, itemsMade) ← Trace.timed "parse: the program's text" fun _ => Syntax.parseKept fix src (base := 1000000) (records := records) (tables := tables)
    (fixed := fixed) (lexed := tokensOf []) (reflect := reflect) (kept := itemsKept)
  -- (A library C calls, `glorious native --lib`, that writes no `main`: one
  -- that does nothing, so it is a program; its `extern "C" fn`s are what
  -- C reaches.)
  let items := if items.any (fun | .attr .cExport _ => true | _ => false)
      && !items.any (fun | .fn "main" .. | .pub _ (.fn "main" ..) => true | _ => false) then
      items ++ [Syntax.Item.fnOf "main" [] (some (.tuple [])) [.mk [] [.expr (.tuple [])]]]
    else items
  -- (Where the library has what runs `main`, the checker's: the program
  -- starts at it, given `main`.)
  let items := if !check then items else match items.findSome? (fun
      | .fn "main" ps _ ret _ | .pub _ (.fn "main" ps _ ret _) => some (ps, ret)
      | _ => none) with
    | some (ps, ret) => items ++ [entryItem ps ret]
    | none => items
  let declares := items.any fun
    | .module "std" _ | .pub _ (.module "std" _) => true
    | _ => false
  -- (`core` and `alloc` are the library's too: its other names for the same.)
  let items := if std && !declares then
      items ++ (["std", "core", "alloc"].filter fun r => library.any (·.1 == [r])).map fun r =>
        Syntax.Item.pub .all (.module r none)
    else items
  -- (A module's items as an earlier compile parsed them from the same, where
  -- one did, `parsedKept`; and each module's items, for the next.)
  let rec fill (fuel : Nat) (path : List String) (items : List Syntax.Item) :
      StateT (List (UInt64 × Jobs.Kept (List Syntax.Item))) (Except String) (List Syntax.Item) :=
    items.mapM fun item => do
      let (wrap, inner) : (Syntax.Item → Syntax.Item) × Syntax.Item := match item with
        | .pub parent i => (Syntax.Item.pub parent, i)
        | i => (id, i)
      match inner, fuel with
      | .module name none, fuel + 1 =>
        let here := path ++ [name]
        let shown := "::".intercalate here
        match files.findIdx? (·.1 == here) with
        | some k =>
          let parsed ← match (if k < library.length then kept.bind (·.parsed[k]?) else none) with
            | some items =>
              -- (Read once without each type's `Reflect`: theirs, where the
              -- program names reflection.)
              if reflect then
                match Syntax.reflectionsOf fix items (1000000 * (k + 2) + Syntax.reflectionBase) records tables here true with
                | .ok made => pure (items ++ made)
                | .error e => throw s!"module `{shown}`: {e}"
              else pure items
            | none =>
              let text := ((files[k]?).map (·.2)).getD ""
              let base := 1000000 * (k + 2)
              -- (Every module's arrays are of a length their type says.)
              let fixed := true
              let (items, job) ← parsedKept.runE (hash here) (hash (text, base, fixed, reflect))
                  #[parseRead records tables here] fun _ =>
                match Trace.timed s!"parse: module {shown}" fun _ => Syntax.parse fix text (base := base) (records := records)
                    (tables := tables) (path := here) (fixed := fixed)
                    (lexed := if k < library.length then stdTokens here text else tokensOf here) (reflect := reflect) with
                | .ok (items, _) => pure items
                | .error e => throw s!"module `{shown}`: {e}"
              modify ((hash here, job) :: ·)
              pure items
          pure (wrap (.module name (some (← fill fuel here parsed))))
        | none => throw s!"module `{shown}` has no file"
      | .module name (some body), fuel + 1 =>
        pure (wrap (.module name (some (← fill fuel (path ++ [name]) body))))
      | _, _ => pure item
  let (items, made) ← (fill 64 [] items).run []
  pure (prelude, items, made, ownRead ++ unread, itemsMade)

/-- A program's items as the resolver gives them, each module's after a mark
(`Syntax.Item.unit`), put in an order that has every module after those it
uses, the prelude's items first and the library's modules before the
program's: the items before the first mark, and each module's key and items. -/
def unitsOfBy {α : Type} (mark : α → Option String) (items : List α) (uses : List (String × List String)) :
    List α × List (String × List α) := Id.run do
  let first := items.takeWhile fun i => (mark i).isNone
  let mut units : Array (String × Array α) := #[]
  for i in items.drop first.length do
    match mark i with
    | some k => units := units.push (k, #[])
    | none =>
      if units.size > 0 then
        units := units.modify (units.size - 1) fun (k, is) => (k, is.push i)
  let all := units.toList.map fun (k, is) => (k, is.toList)
  -- Each after what it uses, in the order written where that does not say.
  let rec visit (fuel : Nat) (done : List String) (k : String) : List String :=
    match fuel with
    | 0 => done
    | fuel + 1 =>
      if done.contains k then done
      else
        let deps := (uses.lookup k).getD []
        let done := deps.foldl (visit fuel) done
        if done.contains k then done else done ++ [k]
  let order := (all.map (·.1)).foldl (visit (all.length + 1)) []
  pure (first, order.filterMap fun k => (all.lookup k).map (k, ·))

/-- The unit a mark item begins. -/
def unitMarkOf : Syntax.Item → Option String
  | .unit k => some k
  | _ => none

def unitsOfFlat (items : List Syntax.Item) (uses : List (String × List String)) :
    List Syntax.Item × List (String × List Syntax.Item) :=
  unitsOfBy unitMarkOf items uses

/-- The table of names (`Syntax.Names`) gone on from `base` with each
function of `items`: each written, and each an implementation gives
(`Syntax.implFnName`). One is the library's where it is in a module of the
library (`ModuleInfo.libraryUnits`, the module said by the mark before
it), or is an implementation's function for a type declared there. -/
def namesOf (items : List Syntax.Item) (info : Syntax.ModuleInfo) (base : Syntax.Names) : Syntax.Names := Id.run do
  let rec flat : List Syntax.Item → List Syntax.Item
    | [] => []
    | .pub _ i :: rest => flat (i :: rest)
    | .module _ (some body) :: rest => flat body ++ flat rest
    | i :: rest => i :: flat rest
  let items := flat items
  -- (The types and traits declared in a module of the library.)
  let mut library := false
  let mut libraryTypes : Std.HashSet String := {}
  for item in items do
    match item with
    | .unit k => library := info.libraryUnits.contains k
    | .struct n _ _ | .enum n _ _ | .trait n _ | .traitInfo n .. => if library then libraryTypes := libraryTypes.insert n
    | _ => pure ()
  let mut names := base
  -- (What the checker and the elaborator make of implementations, first:
  -- the value of a trait with no functions, how each type every program
  -- has is destroyed.)
  names := (Syntax.markerDict :: Syntax.destroyHeads.flatMap Syntax.destroyNames).foldl (fun t n => t.intern n) names
  library := false
  -- (And every name a body names that it does not bind: a pack of what an
  -- `is` found is a type of its own, `Syntax.packName`.)
  let free := fun (names : Syntax.Names) (b : Syntax.Flat.Body) =>
    ((b.fvClauses b.roots).filterMap (·.text?)).foldl (fun t x => t.intern x false) names
  for item in items do
    match item with
    | .unit k => library := info.libraryUnits.contains k
    | .struct n _ _ => names := (Syntax.destroyNames (.named n)).foldl (fun t d => t.intern d library) (names.intern n library)
    | .enum n _ cs =>
      names := (Syntax.destroyNames (.named n)).foldl (fun t d => t.intern d library)
        (cs.foldl (fun t (c, _) => t.intern c library) (names.intern n library))
    | .trait n ms => names := ms.foldl (fun t m => t.intern m.name library) (names.intern n library)
    | .traitInfo n _ ds _ assocs _ =>
      names := assocs.foldl (fun t a => t.intern a library) (names.intern n library)
      for d in ds do
        if let .fn f _ _ _ b := d then names := free (names.intern f library) b
    | .effect n _ ops => names := ops.foldl (fun t op => t.intern op.name library) (names.intern n library)
    -- (A field's name, and the name after a dot of a type's own function:
    -- members a body names by their numbers. In the order written, as
    -- every name is: a table made of more items numbers the first alike.)
    | .fieldNames _ fs _ => names := fs.foldl (fun t f => t.intern f) names
    | .attr .own [_, _, own] => names := names.intern own library
    | .alias n b _ => names := free (names.intern n library) b
    | .fn n _ _ _ b => names := free (names.intern n library) b
    | .impl im =>
      let forLibrary := libraryTypes.contains im.trait.base || match im.head with
        | .named n => libraryTypes.contains n
        | _ => false
      names := names.intern (Syntax.implDictName im.trait.spelled im.head) (library || forLibrary)
      for d in im.methods do
        match d with
        | .fn m _ _ _ b => names := free (names.intern (Syntax.implFnName im.trait.spelled im.head m) (library || forLibrary)) b
        | .typeAlias a .. => names := names.intern a library
        | _ => pure ()
    | _ => pure ()
  -- (Each pack of what an `is` found, with the names it holds.)
  for (n, held) in info.packs do names := names.update n ({ · with pack := some held })
  -- (A type's own function with its type; a name written after a dot with
  -- the types' own functions of that name: each in the table already.)
  for (g, ty) in info.owners do
    if let (some i, some _) := (names.ids[ty]?, names.ids[g]?) then names := names.update g ({ · with ownOf := some i })
  for (f, gs) in info.ownNamed do
    if names.ids.contains f then
      let own := gs.filterMap (names.ids[·]?)
      names := names.update f ({ · with own })
  pure names

/-- The items without the marks of units. -/
def withoutUnitMarksFlat (items : List Syntax.Item) : List Syntax.Item :=
  items.filter fun
    | .unit _ => false
    | _ => true

/-- Of each function written in a unit (a module, the program's own `""`;
none in the prelude, which has no mark), the unit's key: by its name as the
elaborator has it (`Elab.Output`'s top-level functions), an
implementation's by `Syntax.implFnName`. What the debugger is told a
function's file is (`Native.Debug`). -/
def fnUnitsOf (items : List Syntax.Item) : Std.HashMap String String := Id.run do
  let mut unit : Option String := none
  let mut out : Std.HashMap String String := {}
  let mut todo := items
  while true do
    match todo with
    | [] => break
    | item :: rest =>
      todo := rest
      match item, unit with
      | .unit k, _ => unit := some k
      | .pub _ i, _ => todo := i :: todo
      | .module _ (some body), _ => todo := body ++ todo
      | .fn n _ _ _ _, some k => out := out.insert n k
      | .impl im, some k =>
        for d in im.methods do
          if let .fn m _ _ _ _ := d then out := out.insert (Syntax.implFnName im.trait.spelled im.head m) k
      | _, _ => pure ()
  pure out

/-- The prelude's items, as parsed (`readPrelude`), checked: how many items
it is, and what the checker knows after it. -/
def checkPrelude (prelude : List Syntax.Item) : Except String (Nat × Check.St) := do
  let resolved ← Syntax.Modules.resolve prelude []
  let all := withoutUnitMarksFlat (Syntax.Flat.fillDefaults (← Syntax.Flat.expandAliases resolved.items).1).1
  -- (Compacted, as a program's are before they are checked: what the
  -- check records of an expression is by its place in the body.)
  let all := all.map Syntax.Item.compact
  let names := namesOf all resolved.info {}
  let all := all.map (Syntax.Flat.Item.numbered names)
  return (all.length, ← Check.checkFirst all { resolved.info with names })

/-- The prelude, with the standard library if `std`, checked: how many items
it is, and what the checker knows after it. A program that declares no name
the prelude has is checked from there, against what the prelude declares. -/
def checkFirstPart (std : Bool) : Except String (Nat × Check.St) := do
  if !std then
    let (prelude, _) ← readPrelude.get
    return ← checkPrelude prelude
  let (prelude, items, _, _, _) ← parseProgram "// std" []
  let resolved ← Syntax.Modules.resolve prelude items
  -- (Its modules in the order a program has them, marks and all, so that
  -- what a program has first is these, item for item.)
  let (first, units) := unitsOfFlat resolved.items resolved.info.unitUses
  let items := first ++ units.flatMap (fun (k, is) => Syntax.Item.unit k :: is)
  let all := (Syntax.Flat.fillDefaults (← Syntax.Flat.expandAliases items).1).1
  -- (Without the first module's mark, at the end: it has nothing.)
  let all := match all.getLast? with
    | some (.unit "") => all.dropLast
    | _ => all
  let info := { resolved.info with names := namesOf all resolved.info {} }
  pure (all.length, ← Check.checkFirst ((withoutUnitMarksFlat all).map fun i => Syntax.Flat.Item.numbered info.names i.compact) info)

/-- Each of those, checked once in a process. -/
def checkedPrelude : Thunk (Except String (Nat × Check.St)) := Thunk.mk fun _ => checkFirstPart false
def checkedStd : Thunk (Except String (Nat × Check.St)) := Thunk.mk fun _ => checkFirstPart true

/-- Elaborate. (The constants are worked out once the program is lowered
by its types, `Compiled.lower`.) -/
def elaborate (items : List Syntax.Item) (blocks : Option Elab.Blocks)
    (root : String := "main") (kept : Option Elab.ElabJobs := none) (names : Syntax.Names := {}) :
    Except String Elab.Output :=
  Elab.elabProgram items blocks root kept names

/-- The program lowered by its types: what the machines run; taking what an
earlier compile kept of each function's lowering (`kept`). A checked program
always has its types; one that is not lowered by them is refused. -/
def Compiled.lower (kept : Option Lower.TypedJobs) (c : Compiled) : Except String Compiled := do
  -- (The static blocks gathered first: the same for the program lowered.)
  let c := { c with core := c.core.internStatics }
  -- (A program not checked has no types, and runs on the Core machine as
  -- it is: what `diagnose` shows going wrong. Its constants worked out so,
  -- its whole numbers `i64`s.)
  let some C := c.types.get | do
    let core ← Comptime.evaluate c.core c.consts (Comptime.shown c.ctorNames)
    return { c with core, checked := core }
  match Trace.timed "lower by types" fun _ => (Lower.lowered C c.core kept).run' {} with
  | .ok (core, copies, typedMade) =>
    -- (Each constant worked out on the program lowered, its whole numbers
    -- of their types, and written back as its value.)
    let core ← Trace.timed "constants" fun _ => Comptime.evaluateLowered C core c.consts (Comptime.shown c.ctorNames)
    pure { c with core, checked := c.core, lowered := true, made := { c.made with typed := typedMade }
                  -- (A copy is numbered after every function of the program,
                  -- its callables' too, which have no names: its name is
                  -- put after theirs.)
                  fnNames := c.fnNames ++ Array.replicate (c.core.fns.size - c.fnNames.size) ""
                    ++ (copies.map fun fn => (c.fnNames[fn]?).getD "").toArray }
  | .error e => throw s!"the program is not lowered by its types ({e}); this is a compiler defect"

/-- The items, those in `pub` and in modules among them. -/
partial def flatItems (items : List Syntax.Item) : List Syntax.Item :=
  items.flatMap fun
    | .pub _ i => flatItems [i]
    | .module _ (some is) => flatItems is
    | i => [i]

/-- The `extern "C" fn`s of the items (`Attr.cExport`), and the libraries
named by `#[link]`, each once. -/
def cAttrs (items : List Syntax.Item) : List (List String) × List String :=
  (flatItems items).foldl (fun (es, ls) item => match item with
    | .attr .cExport ns => (es ++ [ns], ls)
    | .attr .link [l] => (es, if ls.contains l then ls else ls ++ [l])
    | _ => (es, ls)) ([], [])

/-- What C is told of the program (`glorious headers`): each `#[repr(C)]`
struct, by its name, with its fields' types and names; each `pub extern "C"
fn`, by its symbol, with what it takes and gives. -/
def cHeaderOf (items : List Syntax.Item) (exports : List (List String)) : CHeader :=
  let flat := flatItems items
  let reprs := flat.filterMap fun | .attr .reprC [n] => some n | _ => none
  let structs := flat.filterMap fun
    | .struct n [] fields =>
      if reprs.contains n then
        let names := (flat.findSome? fun
          | .fieldNames owner ns _ => if owner == n && !ns.isEmpty then some ns else none
          | _ => none).getD ((List.range fields.length).map (s!"_{·}"))
        some (n, fields, names)
      else none
    | _ => none
  let fns := exports.filterMap fun
    | [f, sym, _, _, "pub"] => flat.findSome? fun
      | .fn g _ annots ret _ => if g == f then some (sym, annots.map (·.getD (.tuple [])), ret.getD (.tuple [])) else none
      | _ => none
    | _ => none
  { structs, fns }

/-- A type as C writes it: of a field or parameter named `name` (an
array's length goes after the name). -/
partial def cTypeOf (t : Syntax.TypeExpr) (name : String) : String :=
  let named := fun (c : String) => if name.isEmpty then c else s!"{c} {name}"
  -- (The prelude's types by their last names, as they are resolved.)
  let rec len : Syntax.TypeExpr → Nat
    | .name b [t] => if Syntax.lastSegment b == "B0" then 2 * len t else if Syntax.lastSegment b == "B1" then 2 * len t + 1 else 0
    | _ => 0
  match t with
  | .tuple [] => named "void"
  | .name t [p] =>
    match Syntax.lastSegment t with
    | "Ptr" => cTypeOf p "" ++ (if name.isEmpty then " const*" else s!" const* {name}")
    | "PtrMut" => cTypeOf p "" ++ (if name.isEmpty then "*" else s!"* {name}")
    | _ => named "void"
  | .name t [e, n] =>
    if Syntax.lastSegment t == "Fixed" then cTypeOf e s!"{name}[{len n}]" else named "void"
  | .name t _ =>
    let last := Syntax.lastSegment t
    let c := match last with
      | "i8" => "int8_t" | "i16" => "int16_t" | "i32" => "int32_t" | "i64" => "int64_t"
      | "u8" => "uint8_t" | "u16" => "uint16_t" | "u32" => "uint32_t" | "u64" => "uint64_t"
      | "isize" => "intptr_t" | "usize" => "size_t" | "i128" => "__int128" | "u128" => "unsigned __int128"
      | "f32" => "float" | "f64" => "double" | "char" => "uint32_t"
      | "c_char" => "char" | "c_schar" => "signed char" | "c_uchar" => "unsigned char"
      | "c_short" => "short" | "c_ushort" => "unsigned short" | "c_int" => "int" | "c_uint" => "unsigned int"
      | "c_long" => "long" | "c_ulong" => "unsigned long" | "c_longlong" => "long long"
      | "c_ulonglong" => "unsigned long long" | "c_size_t" => "size_t" | "c_ssize_t" => "ptrdiff_t"
      | "c_float" => "float" | "c_double" => "double" | "c_bool" => "bool"
      | s => s!"struct {s}"
    named c
  | _ => named "void"

/-- The header: the structs, each after those it holds, then the functions. -/
def CHeader.render (h : CHeader) (guard : String) : String := Id.run do
  let shown := fun (n : String) => Syntax.lastSegment n
  -- (The structs a type holds by value.)
  let rec held : Syntax.TypeExpr → List String
    | .name f [e, _] => if shown f == "Fixed" then held e else []
    | .name t [] => if h.structs.any (·.1 == t) && shown t != "c_bool" then [t] else []
    | _ => []
  let mut done : List String := []
  let mut out : Array String := #[s!"#ifndef {guard}", s!"#define {guard}", "",
    "/* What a Glorious program gives C: written by `glorious headers`. */", "",
    "#include <stdbool.h>", "#include <stddef.h>", "#include <stdint.h>", ""]
  -- (`std::c::c_bool` is C's `bool`.)
  let structs := h.structs.filter fun (n, _, _) => shown n != "c_bool"
  for (n, _, _) in structs do
    out := out.push s!"typedef struct {shown n} {shown n};"
  out := out.push ""
  let mut left := structs
  for _ in [0:h.structs.length + 1] do
    let (ready, wait) := left.partition fun (_, fields, _) => (fields.flatMap held).all (done.contains ·)
    for (n, fields, names) in ready do
      out := out.push s!"struct {shown n} \{"
      for (t, f) in fields.zip names do
        out := out.push s!"    {cTypeOf t f};"
      out := out ++ #["};", ""]
      done := done ++ [n]
    left := wait
  for (sym, ps, r) in h.fns do
    let params := if ps.isEmpty then "void" else ", ".intercalate (ps.zipIdx.map fun (t, i) => cTypeOf t s!"a{i}")
    out := out.push s!"{cTypeOf r sym}({params});"
  out := out ++ #["", s!"#endif"]
  "\n".intercalate out.toList ++ "\n"

/-- Parse, check and elaborate a program together with the prelude, find its
Core's types and lower it by them. With `check := false` the check is
skipped, so that programs which go wrong can still be run, and it is not
lowered. -/
def compileSource (src : String) (check : Bool := true)
    (files : List (List String × String) := []) (few : Bool := false)
    (checkKept : Check.Kept := {})
    (firsts : List (Bool × (Nat × Check.St)) := [])
    (preludeKept : Option (List Syntax.Item × Syntax.Fixities) := none)
    (lenient : Bool := false) (reachOnly : Bool := false) (stages : Option Stages := none) :
    Except String Compiled := (Compiled.lower (stages.map (·.typed)) =<< do
  let m := stages.getD {}
  let texts := m.texts
  -- (Each text lexed, once: each that an earlier compile read as it is,
  -- `texts`, not.)
  let lexed ← Trace.timed "lex" fun _ =>
    ((([], src) :: files).filter fun (path, text) => (texts.find? (hash path) (hash text) fun _ => none).isNone).mapM fun (path, text) => do
      pure (path, ← Syntax.lex text)
  let (prelude, items, parsedMade, textsMade, itemsMade) ← Trace.timed "parse" fun _ =>
    parseProgram src files check few lexed m.parsed preludeKept texts (stages.map (·.items))
  -- Every name is given its meaning: the modules become one list of items,
  -- each module a unit, after those it uses.
  -- (Resolved, and all that follows, from flat bodies.)
  -- (Each item as an earlier compile made it, where what it was made from is
  -- the same: `Syntax.Flat.FrontJobs`.)
  let front : Syntax.Flat.FrontJobs := { kept := m.front, keep := stages.isSome }
  let resolved ← Trace.timed "resolve names" fun _ => Syntax.Modules.resolve prelude items (stages.map (·.units))
  checkUnsafeImpls resolved.items
  let (firstItems, unitItems) := unitsOfFlat resolved.items resolved.info.unitUses
  let resolved := { resolved with items :=
    firstItems ++ unitItems.flatMap (fun (k, is) => Syntax.Item.unit k :: is) }
  -- (Which unit each function is written in, for the debugger.)
  let fnUnits := fnUnitsOf resolved.items
  -- How a constructor is named where a value is shown: without its module,
  -- and the two of the prelude's text under names that mark them.
  let shownName := fun (name : String) =>
    match resolved.info.text with
    | some (textEnd, textChar) =>
      if name == textEnd then Syntax.textEndName
      else if name == textChar then Syntax.textCharName
      else Syntax.lastSegment name
    | none => Syntax.lastSegment name
  -- A type alias is written out wherever it is used.
  let (all, front) ← Trace.timed "expand aliases" fun _ => Syntax.Flat.expandAliases resolved.items front
  -- An implementation that does not write a function its trait gives a body
  -- has that body.
  let (all, front) := Trace.timed "fill defaults, write out blankets" fun _ => Syntax.Flat.fillDefaults all front
  -- (The library read for this program alone is checked with it.)
  let withStd := usesStd src files && !hasText src "#![no_std]"
    && !(few && (neededStd (src :: files.map (·.2))).isSome)
    -- (Where reflection is named, the library's types have their
    -- `Reflect`, which the library checked once has not.)
    && !((src :: files.map (·.2)).any mentionsReflection)
  -- (Taken from what an earlier process kept, where it is given.)
  let keptFirst := firsts.lookup withStd
  let first : Except String (Nat × Check.St) := match keptFirst, withStd with
    | some f, _ => .ok f
    | none, true => checkedStd.get
    | none, false => checkedPrelude.get
  -- (What a later process can take instead of checking it again.)
  let firstMade := match keptFirst, first with
    | none, .ok f => some (withStd, f)
    | _, _ => none
  -- (The library's modules read for this program alone: without what it
  -- cannot reach.)
  let all := match first with
    | .ok (count, _) => if few && check then all.take count ++ withoutUnreached resolved.info (all.drop count) else all
    | .error _ => all
  -- (The program's own tuple variables whose fields are borrowed apart: a
  -- variable per field. The library, checked once for every program, is as
  -- it was checked.)
  let all := Trace.timed "split fields borrowed apart" fun _ => match first with
    | .ok (count, _) => all.take count ++ Elab.splitFieldItems all (all.drop count)
    | .error _ => Elab.splitFieldItems all all
  -- (What nothing reaches of the bodies left out: what is checked, kept and
  -- hashed from here on is what is written.)
  let all := Trace.timed "compact" fun _ => all.map Syntax.Item.compact
  -- (`kept`: what an earlier check of the same program kept, in the same
  -- process: the steps whose inputs did not change are not checked again.)
  let seed := mixHash (hash withStd) (hash few)
  -- (Each unit's items, in order, for the checker; and the items whole.)
  let unitList := match first with
    | .ok (count, _) => (unitsOfFlat (all.drop count) resolved.info.unitUses).2
    | .error _ => []
  let units := unitList.map (fun (u : String × List Syntax.Item) => u.2)
  -- (The library's modules among them, which come first, and the program's
  -- modules that are files of their own: every unit but the program's,
  -- which come before it. Kept for any program, which starts from them
  -- where it begins with the same.)
  let library := unitList.length - 1
  let infoKeys := Trace.timed "units' keys" fun _ => unitList.zipIdx.map fun ((k, is), i) =>
    (unitInfoKey resolved.info ((unitList.take i).map (·.1)) k is, hash k)
  -- (The table of names: gone on from the one what is kept was made with,
  -- the longest of those that go on from the first part's.)
  let names := Trace.timed "names" fun _ =>
    -- (With the types the check numbered, `Check.St.tyIds`.)
    let tableOf := fun (st : Check.St) => { st.modules.names with nodes := st.tyIds.map }
    let fromFirst := match first with
      | .ok (_, st) => tableOf st
      | .error _ => {}
    -- (The library's names first, numbered as for any program: every unit's
    -- but the program's own, which what is kept of the library's units
    -- numbers by. Then the program's, gone on from the table the last
    -- compile of it kept, where that numbered the library's alike: a name
    -- keeps its number from one compile to the next, and one added is a
    -- number of its own.)
    let own := (unitList.getLast?.map (·.1)).getD ""
    let libraryItems := (all.foldl (fun (acc : Array Syntax.Item × Bool) item => match item with
      | .unit k => (acc.1.push item, k == own)
      | _ => if acc.2 then acc else (acc.1.push item, acc.2)) (#[], false)).1.toList
    let fromLibrary := namesOf libraryItems resolved.info fromFirst.rebase
    let base := match stages with
      | some m => if m.names.extends fromLibrary then m.names.rebase else fromLibrary
      | none => fromLibrary
    namesOf all resolved.info base
  let resolved := { resolved with info := { resolved.info with names } }
  -- (And each unit's key by the numbers the table gives the names its items
  -- name: what is kept of a unit's check holds names by their numbers, and
  -- a number is where the table has the name, which every item before it
  -- decides, not only the unit's own and those before it among the units.
  -- A library function newly reached, in a module before it or in its own,
  -- moves the names after it: a unit's declarations kept from before were
  -- then of numbers that are now other names', and its types unknown.)
  let infoKeys := Trace.timed "units' numbers" fun _ => (unitList.zip infoKeys).map fun ((_, is), (info, unit)) =>
    let texts := (namesOf is resolved.info {}).infos.toList.map (·.text)
    (mixHash info (hash (texts.map (names.ids[·]?))), unit)
  -- (Each name a body names that the table has, by its number from here on.)
  let all := Trace.timed "number names" fun _ => all.map (Syntax.Flat.Item.numbered names)
  -- (And what the prelude and library checked first count, without marks.)
  let first := first.map fun (count, st) => ((withoutUnitMarksFlat (all.take count)).length, st)
  let all := withoutUnitMarksFlat all
  -- (What C is to see of the program: its `extern "C" fn`s, and the
  -- libraries its `extern` blocks are in.)
  let (cExports, cLinks) := cAttrs all
  let cHeader := cHeaderOf all cExports
  -- (Each unit's items as the items now are: read again after the checker
  -- asked for something to be written otherwise, each has as many items.)
  let cut := fun (rest : List Syntax.Item) =>
    if (units.map List.length).sum == rest.length then
      ((units.foldl (fun (acc : List (List Syntax.Item) × List Syntax.Item) (u : List Syntax.Item) =>
        (acc.1 ++ [acc.2.take u.length], acc.2.drop u.length)) ([], rest)).1).zip infoKeys
    else [(rest, hash resolved.info, hash "program")]
  let checkOnce := fun (all : List Syntax.Item) =>
    match check, resolved.info.shadowed, first with
    | true, false, .ok (count, first) =>
      Check.checkUnitsKept { first with lenient, reachOnly } (cut (all.drop count)) resolved.info (mixHash seed (hash count)) checkKept
        (library := if (units.map List.length).sum == (all.drop count).length then library else 0)
        (groupsKept := stages.map Stages.groups)
    -- (A program that declares a name the prelude has: the prelude checked
    -- with it, as the first unit, and nothing taken as the program's own.)
    | true, true, .ok (count, _) =>
      Check.checkUnitsKept {} ((all.take count, hash resolved.info.text, hash "prelude") :: cut (all.drop count))
        resolved.info (mixHash seed 77) checkKept (own := false)
    | _, _, _ => ((Check.checkProgram all resolved.info).map (·, [], [], #[])).mapError (fun e => ({ msg := e } : Syntax.Said))
  -- (What the checker finds of how the program is read once it knows
  -- types it writes where it finds it, and the elaborator alike
  -- (`Elab.decidedProgram`).)
  let checkWith := fun (all : List Syntax.Item) => (all, checkOnce all)
  let (all, checked) := Trace.timed "check" fun _ => checkWith all
  -- (Dot calls the checker chose a type's own function for, by the value's
  -- type: written so for what follows.)
  let all := Trace.timed "what the checker decided, written in" fun _ => match checked with
    | .ok (blocks, _) =>
      Elab.decidedProgram blocks all
    | .error _ => all
  let (blocks, checkMade, libraryMade, groupsMade) ← match checked with
    | .ok (blocks, made, shared, groups) => pure (some blocks, made, shared, groups)
    | .error e =>
      -- (Of a constant's function, said as the constant.)
      let consts : Std.HashMap String Syntax.ConstOf := all.foldl (fun m item =>
        (Syntax.Item.bodies item).foldl (fun m (n, b) => match b.comptime with
          | some c => m.insert n c
          | none => m) m) {}
      if check then throw (e.withConsts (consts[·]?)).render else pure (none, [], [], #[])
  -- (Where only what the checker found is asked, that is all.)
  if lenient then
    return { core := { fns := #[], main := .ret (.int 0) }, ctorNames := #[], fnNames := #[], opNames := #[], checkKept := Jobs.Table.ofMade checkMade }
  -- (A call of an intrinsic is the machine's operation: its declaration was
  -- the checker's alone.)
  let first := first.map fun (count, st) => ((Syntax.Item.withoutIntrinsics (all.take count)).length, st)
  let all := Syntax.Item.withoutIntrinsics all
  -- Lifetimes were the checker's to read; and, of what is declared, the
  -- typer's.
  let written := Elab.declaredOf all
  let all := Trace.timed "erase lifetimes" fun _ => Elab.eraseLifetimes all
-- From here on the program has no traits: the checker said how each bound
  -- is met, and each is now a value passed where it is needed. Lowered only
  -- as far as what is elaborated reaches (`Elab.Lower`).
  let lowering ← match blocks with
    | some b => do pure (some (← Trace.timed "lower: each function's way" fun _ => Elab.lowering b written all))
    | none => pure none
  let blocks := match lowering with
    | some L => some L.blocks
    | none => blocks
  -- What nothing reaches is not part of the program that runs. But what the
  -- program's own functions say is looked at wherever they are: one that
  -- `main` does not reach is elaborated too, for what the elaborator alone
  -- refuses, and then left out.
  -- (A coercion is reached with the function it is applied in.)
  -- (And each constant the program declares, used or not: it is worked
  -- out, and what goes wrong in it said, as rustc evaluates every constant
  -- item of the crate.)
  let ownConsts : List String := match first with
    | .ok (count, _) =>
      let own : Std.HashSet String := (written.drop count).foldl (init := {}) fun s item => match item with
        | Syntax.Item.fn name _ _ _ _ => s.insert name
        | _ => s
      all.filterMap fun
        | Syntax.Item.fn name ps _ _ b => if own.contains name && ps.isEmpty && b.comptime.isSome then some name else none
        | _ => none
    | .error _ => []
  -- (What the program starts at: what runs `main`, given it, where the
  -- library has one, `Syntax.entryName`.)
  let start := if all.any (fun | .fn n .. => n == Syntax.entryName | _ => false) then Syntax.entryName else "main"
  let roots := [start] ++ ownConsts ++ cExports.flatMap fun
    | f :: _ :: sig :: entry :: _ => [f, sig] ++ (if entry.isEmpty then [] else [entry])
    | _ => []
  let (all, lowered) ← Trace.timed "lower what main reaches" fun _ => do
    match lowering with
    | some L =>
      let st ← Trace.timed "lower: reach" fun _ => L.reach { L.start with kept := m.lower } (roots.filterMap L.names.fn?)
      -- (And the coercions applied in what they reach.)
      let items := Trace.timed "lower: items" fun _ => L.items st
      pure (Trace.timed "lower: reachable" fun _ => Elab.reachable st.names roots items, some st)
    | none => pure (Elab.reachable resolved.info.names roots all, none)
  -- (Only they and what they reach: what `main` reaches is elaborated below.
  -- Taken from the first of them, as a program is from `main`; beside what
  -- follows, on a thread of its own, and what it refuses said first.)
  -- (Where only what `main` reaches was checked, that is all that is
  -- elaborated: the rest waits for the compile after.)
  let missing := match check && !reachOnly, lowering with
    | true, some L =>
      let named := fun (items : List Syntax.Item) => items.filterMap fun
        | Syntax.Item.fn name _ _ _ _ => some name
        | _ => none
      let own := match first with
        | .ok (count, _) => named (written.drop count)
        | .error _ => []
      let reached : Std.HashSet String := all.foldl (init := {}) fun s item => match item with
        | Syntax.Item.fn name _ _ _ _ => s.insert name
        | _ => s
      -- (Those still there once traits are lowered: one made into copies is
      -- elaborated as each copy is. Not one given implementations, which is
      -- made only as copies for those it is given: checked, it is made where
      -- it is used.)
      own.filter fun f => !reached.contains f && (L.names.fn? f).any fun g =>
        L.fns.contains g && (L.blocks.traits.boundedAt[g]?).getD 0 == 0
    | _, _ => []
  let aside : Task (Except String Unit) := Task.spawn fun _ =>
    match missing.isEmpty, lowering, lowered with
    | false, some L, some st => do
      let st' ← L.reach st (missing.filterMap L.names.fn?)

      match Trace.timed "elaborate what main does not reach" fun _ =>
          elaborate (Elab.reachable st'.names missing (L.items st')) blocks (names := st'.names)
            (root := missing.headD "main") with
      | .error e => .error e
      | .ok _ => .ok ()
    | _, _, _ => .ok ()
  -- (With the implementations as written, for what they say a type's
  -- associated types are: lowered, they are functions.)
  let declared := Trace.timed "what is declared" fun _ => Elab.withDeclared written (Elab.declaredOf all)
    ++ written.filter fun | .impl _ => true | _ => false
  -- (What a compile gives, from what was elaborated, with Core's types.)
  let compiled := fun (out : Elab.Output) (types : Option Lower.Types) (hints : Hints.HintsJobs) =>
    ({ core := out.program, ctorNames := out.ctorNames.map shownName, fnNames := out.fnNames
       cExports, cLinks, cHeader
       ctorTypes := out.ctorTypes.map (fun (t, fs) => (shownName t, fs)), fnUnits, consts := out.consts
       opNames := out.opNames, types := Thunk.pure types, checkKept := Jobs.Table.ofMade checkMade
       firstMade, libraryKept := Jobs.Table.ofMade libraryMade
       made := { texts := Jobs.Table.ofMade textsMade, parsed := Jobs.Table.ofMade parsedMade, items := itemsMade
                 units := Jobs.Table.ofMade resolved.unitsMade, front := Jobs.Table.ofMade front.made.toList
                 groups := Jobs.Table.ofMade groupsMade.toList, elaborated := out.made, hints
                 lower := match lowered with
                   | some st => st.keptMade
                   | none => {}
                 names := match lowered with
                   | some st => st.names
                   | none => resolved.info.names } } : Compiled)
  let build := fun (blocks : Option Elab.Blocks) => do
    let out ← match Trace.timed "elaborate" fun _ => elaborate all blocks (root := start) (kept := stages.map Stages.elaborated)
        (names := match lowered with
          | some st => st.names
          | none => resolved.info.names) with
      | .ok out => do aside.get; pure out
      | .error e => do aside.get; throw e
    -- Core's types, for the lowering, found forward from the checker's
    -- (`Hints`). Where they are not found, the program runs as it is.
    let nodeTys := (blocks.map (·.nodeTys)).getD {}
    -- (The table with the lowering's copies, each with what it is of.)
    let names := match lowered with
      | some st => st.names
      | none => resolved.info.names
    let nodeInsts := (blocks.map (·.nodeInsts)).getD {}
    let (implTypes, projTypes) := match lowering, lowered with
      | some L, some st => (st.implTypes L.blocks.traits, st.projTypes L.blocks.traits)
      | _, _ => ({}, {})
    let found : Except String (Lower.Types × Hints.HintsJobs) :=
      Trace.timed "types" fun _ => Hints.typesOf declared out names nodeTys nodeInsts implTypes projTypes
        (kept := stages.map Stages.hints) (roots := cExports.filterMap (·.head?) ++ ownConsts)
    let hintsMade := match found with
      | .ok (_, made) => made
      | .error _ => {}
    let types : Except String (Option Lower.Types) := if !check then .ok none else
      match found.map (·.1) with
      | .ok types =>
        if Trace.typesTraced then dbgTrace (Core.showCore out.fnNames out.program ++ "\n" ++ Hints.showSigs types) fun _ => .ok (some types)
        else .ok (some types)
      -- (A checked program has its Core's types: what runs is laid out by
      -- them. One whose are not found is the compiler's defect, said.)
      | .error e =>
        let why := s!"the types of the program's Core are not found ({e}); this is a compiler defect"
        -- (`GLORIOUS_TRACE=types`: the Core whose types were not found.)
        if Trace.typesTraced then dbgTrace (Core.showCore out.fnNames out.program) fun _ => .error why
        else .error why
    pure (compiled out (← types) hintsMade)
  build blocks)

/-- The characters of a text, if the value is one: a text written out in a
program that is not checked (`Syntax.textItem`), or a line written; whose
constructors are shown under names no program can write. -/
partial def textOf (names : Array String) : Value → Option (List Nat)
  -- (A line written by `host_line`.)
  | .data tag fields =>
    if tag == textLineTag then fields.mapM (fun | .int c => some c.toNat | _ => none) else
    match fields with
    | [] => if names[tag]? == some Syntax.textEndName then some [] else none
    | [.int c, rest] => if names[tag]? == some Syntax.textCharName then (textOf names rest).map (c.toNat :: ·) else none
    | _ => none
  | _ => none

/-- Characters as a string; a code that is no character is U+FFFD. -/
def textString (codes : List Nat) : String :=
  String.ofList (codes.map fun c =>
    if c < 0xD800 || (0xE000 ≤ c && c ≤ 0x10FFFF) then Char.ofNat c else Char.ofNat 0xFFFD)

/-- A text inside another value: in quotes. -/
def quoted (s : String) : String :=
  "\"" ++ s.foldl (fun acc c =>
    acc ++ (if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
      else String.singleton c)) "" ++ "\""

partial def showInner (names : Array String) : Value → String
  | .int n => toString n
  | .data tag fields =>
    match textOf names (.data tag fields) with
    | some codes => quoted (textString codes)
    | none =>
      let args := ", ".intercalate (fields.map (showInner names))
      if tag == 0 then s!"({args})"
      else if fixedBase ≤ tag then s!"[{args}]"
      else
        let name := names[tag]?.getD s!"#{tag}"
        if fields.isEmpty then name else s!"{name}({args})"
  | .clo fn _ => s!"<fn {fn}>"
  | .cont id => s!"<resumption {id}>"
  | .label id => s!"<label {id}>"
  | .ref addr _ _ => s!"<ref {addr}>"

/-- A value as it is shown. A text is shown as its characters; inside another
value, in quotes. -/
def showValue (names : Array String) (v : Value) : String :=
  match textOf names v with
  | some codes => textString codes
  | none => showInner names v

/-- Everything the program wrote, one value per line, then its result: a
result of `()` shows nothing, as on the Rust VM and natively. -/
def showResult (names : Array String) (r : Result) : String :=
  let result := showValue names r.value
  "\n".intercalate (r.world.output.map (showValue names) ++ (if result == "()" then [] else [result]))

def showOutcome {σ : Type} (names : Array String) : Step σ Result → String
  | .halt r => showResult names r
  | .stuck => "went wrong"
  | .next _ => "out of fuel"

/-- Run a compiled program on both machines with the given input: what it
wrote followed by its value, or what went wrong; both, if they disagree. -/
def evalCompiled (c : Compiled) (input : List Int := []) (fuel : Nat := 200000) (vmScale : Nat := 20) : String :=
  let bytecode := compile c.core
  -- (Core run with its blocks written in place, as the bytecode is.)
  let core := c.core.forMachines
  let onCore := showOutcome c.ctorNames
    (Machine.exec (Core.stepIO core) fuel (Core.initIO core input))
  let onVm := showOutcome c.ctorNames
    (Machine.exec (Bytecode.stepIO bytecode) (fuel * vmScale) (Bytecode.initIO bytecode input))
  -- (A program the Core machine does not finish in its steps, and bytecode
  -- does in `vmScale` times as many: as long programs are, run on bytecode
  -- alone.)
  if onCore == onVm || (onCore == "out of fuel" && onVm != "out of fuel") then onVm
  else s!"MISMATCH: Core gives {onCore}, bytecode gives {onVm}"

/--
Compile a program and run it on both machines with the given input. The result
is what it wrote followed by its value, or a description of what went wrong; if
the machines disagree, both are shown.
-/
def evalSource (src : String) (input : List Int := []) (fuel : Nat := 200000) : String :=
  match compileSource src with
  | .error e => s!"error: {e}"
  | .ok c => evalCompiled c input fuel

/-- Is `sub` this term or one it goes on to? -/
partial def tmHas (t sub : Core.Tm) : Bool :=
  t == sub || match t with
    | .let_ _ b | .call _ _ b | .handle _ _ _ _ b | .perform _ _ b | .label _ b | .guard _ _ b
    | .cancel _ b | .cell _ _ b | .cellL _ _ _ b | .lend _ _ _ _ _ b | .mem _ _ b | .host _ _ b => tmHas b sub
    | .case _ cs b => cs.any (tmHas ·.body sub) || tmHas b sub
    | .caseTail _ cs => cs.any (tmHas ·.body sub)
    | .repeat _ _ _ b => tmHas b sub
    | _ => false

/-- Why a Core configuration has no next step, in the program's own terms. This
is a diagnosis for the user and is not part of the semantics. -/
def explainStuck (c : Compiled) (cfg : Core.Config) : String :=
  let s := cfg.state
  let shown (vs : List Value) := ", ".intercalate (vs.map (showValue c.ctorNames))
  let fnName (fn : Nat) := c.fnNames[fn]?.getD s!"function {fn}"
  let opName (op : Nat) := c.opNames[op]?.getD s!"operation {op}"
  let unbound := "a local is read that has no value; this is a compiler defect"
  let enter (fn : Nat) (vs : List Value) : String :=
    match c.core.fns[fn]? with
    | none => s!"function {fn} does not exist; this is a compiler defect"
    | some _ => s!"no clause of {fnName fn} matches the arguments ({shown vs})"
  let applied (f : Atom) (args : Option (List Value)) : String :=
    match f.eval s.env, args with
    | some (.clo fn _), some vs => enter fn vs
    | some (.cont _), some [_] =>
      "a resumption is used a second time: it was already resumed or cancelled"
    | some (.cont _), some vs =>
      s!"a resumption takes exactly one argument, but is given {vs.length}"
    | some (.label _), some [_] => "a label is applied after its scope has ended"
    | some (.label _), some vs => s!"a label takes exactly one argument, but is given {vs.length}"
    | some v, some _ => s!"`{showValue c.ctorNames v}` is called, but it is not callable"
    | _, _ => unbound
  let performed (op : Nat) : String :=
    match findHandler Core.Frame.asHandler op s.stack with
    | none => s!"operation `{opName op}` is performed, but no handler for it is installed"
    | some _ => s!"the handler for `{opName op}` could not be entered"
  match s.tm with
  | .ret a =>
    match a.eval s.env with
    | none => unbound
    | some v =>
      match s.stack.dropWhile (fun fr => (Core.Frame.asLabel fr).isSome) with
      | .handler _ h :: _ => enter h.ret [v]
      | _ => "a result could not be delivered"
  | .let_ rhs _ =>
    match rhs with
    | .prim p args =>
      match evalAtoms s.env args with
      | some vs =>
        if vs.all (fun v => match v with | .int _ => true | _ => false) then
          let second : Int := match vs with
            | [_, .int b] => b
            | _ => 1
          let first : Int := match vs with
            | .int a :: _ => a
            | _ => 0
          -- (A width as a type has it: so many bits, with a sign or without.)
          let bitsOf := fun (w : Int) => if w < 0 then s!"{w.natAbs} bits without a sign"
            else if w == 0 then "64 bits" else s!"{w} bits"
          match p with
          | .int .add w | .int .sub w | .int .mul w =>
            s!"integer overflow: the result of an operation on ({shown vs}) does not fit in {bitsOf w}"
          | .int .div _ | .int .rem _ =>
            if second == 0 then s!"division by zero: ({shown vs})"
            else s!"integer overflow: the result of an operation on ({shown vs}) does not fit its type"
          | .conv _ dst => s!"`{first}` does not fit its type, which has {bitsOf dst}"
          | .int .below _ => s!"place `{first}` is asked of something that has {second}"
          | _ => s!"an operation on ({shown vs}) has no result: it would not fit, or there is none"
        else match vs with
          | [.data tag fields, .int i] =>
            if fixedBase ≤ tag then s!"place `{i}` is asked of an array of {fields.length}"
            else s!"an arithmetic intrinsic is applied to ({shown vs})"
          | _ => s!"an arithmetic intrinsic is applied to ({shown vs})"
      | none => unbound
    | .place pl =>
      -- (In the function whose code it is, where one is found.)
      -- (Said only where one function has the code: the same code may be
      -- in several.)
      let within := match c.core.fns.toList.zipIdx.filter fun (f, _) => f.clauses.any (tmHas ·.body s.tm) with
        | [(_, k)] => some s!" (in {fnName k})"
        | _ => none
      match s.env[pl.var]? with
      | some v => s!"`{showValue c.ctorNames v}` does not have the field being read{within.getD ""}"
      | none => unbound
    | _ => unbound
  | .call f args _ | .tail f args => applied f (evalAtoms s.env args)
  | .handle _ _ _ thunk _ | .handleTail _ _ _ thunk => applied thunk (some [])
  | .label thunk _ | .labelTail thunk => applied thunk (some [.label s.store.labels])
  | .guard _ thunk _ | .guardTail _ thunk => applied thunk (some [])
  | .raise op _ | .perform op _ _ => performed op
  | .cancel _ _ => "`cancel` is applied to something that is not a usable resumption"
  | .case args _ _ | .caseTail args _ =>
    match evalAtoms s.env args with
    | some vs => s!"no clause of a block matches ({shown vs})"
    | none => unbound
  | .repeat .. => unbound
  | .cell _ thunk _ | .cellTail _ thunk => applied thunk (some [.ref s.store.cells.size 0 []])
  | .cellL l init _ _ | .cellTailL l init _ =>
    let v := (init.eval s.env).map (showValue c.ctorNames) |>.getD "?"
    s!"a cell of memory could not be made: `{v}` is not laid out as {l.lay.show}"
  | .lend _ r thunk pre post _ =>
    match r.eval s.env with
    | some (.ref a _ path) =>
      applied thunk (do
        pure ((← evalAtoms s.env pre) ++ .ref a (s.store.labels + 1) path
          :: (← evalAtoms s.env post)))
    | some v => s!"`{showValue c.ctorNames v}` is lent, but it is not a reference"
    | none => unbound
  | .mem op args _ =>
    match evalAtoms s.env args with
    | some (.ref _ _ _ :: _) => "a reference is used after the cell it points to was freed"
    | some vs => s!"a memory operation ({op.name}) is applied to ({shown vs}), which is not a reference"
    | none => unbound
  | .host id _ _ =>
    if id ≥ 6 then "a shared cell is used that is not there, or holds nothing"
    else if id ≥ 2 then "a foreign function or memory at an address has no meaning on this machine: build the program and run it on the Rust VM"
    else s!"host operation {id} rejected its arguments"

/-- Run a program on the Core machine and, if it goes wrong, say why. -/
def diagnose (src : String) (input : List Int := []) (fuel : Nat := 200000) : String :=
  match compileSource src (check := false) with
  | .error e => s!"error: {e}"
  | .ok c =>
    let rec go : Nat → Core.Config → String
      | 0, _ => "out of fuel"
      | n + 1, cfg =>
        match Core.stepIO c.core cfg with
        | .next cfg' => go n cfg'
        | .halt _ => "did not go wrong"
        | .stuck => explainStuck c cfg
    go fuel (Core.initIO c.core input)

/-- A program run on the bytecode machine to its end: `seen` of each state
before its step, carried along, and `last` of it and the state the last step
leaves. None where it does not compile, is stuck or runs out of `fuel`. -/
def runBytecode {α β : Type} (src : String) (input : List Int) (fuel : Nat) (init : α)
    (seen : α → Bytecode.Config → α) (last : α → Bytecode.Config → β) : Option β :=
  match compileSource src with
  | .error _ => none
  | .ok c =>
    let bytecode := compile c.core
    let rec go : Nat → Bytecode.Config → α → Option β
      | 0, _, _ => none
      | n + 1, cfg, acc =>
        let acc := seen acc cfg
        match Bytecode.stepIO bytecode cfg with
        | .next cfg' => go n cfg' acc
        | .halt _ => some (last acc cfg)
        | .stuck => none
    go fuel (Bytecode.initIO bytecode input) init

/-- The deepest the bytecode machine's stack gets while running a program. -/
def peakStack (src : String) (input : List Int := []) (fuel : Nat := 4000000) : Option Nat :=
  runBytecode src input fuel 0 (fun peak cfg => max peak cfg.state.frames.length) fun peak _ => peak

/-- How many memory cells are still live when a program finishes, cells and
blocks of memory alike. The step that ends the program also leaves the scopes
still on the stack, so their cells do not count; nor do the program's static
blocks, which live as long as it does (the library's, which `run_main` brings
into every program). -/
def liveCells (src : String) (input : List Int := []) (fuel : Nat := 4000000) : Option Nat :=
  runBytecode src input fuel () (fun _ _ => ()) fun _ cfg =>
    let leaving := cfg.state.frames.filterMap fun
      | .cell a => some a
      | _ => none
    let cells := cfg.state.store.cells
    let statics := cfg.state.store.mem.statics
    ((List.range cells.size).filter fun a => (cells[a]?.getD none).isSome && !leaving.contains a).length
      + (cfg.state.store.mem.blocks.keys.filter fun a => !leaving.contains a && !statics.contains a).length

/-- The cleanups of a finished program: how many guards it installed, how many
cleanups it started, and how many guards were left in resumptions never taken.
`Core.cleanup_accounting` proves the first is the sum of the other two. -/
def cleanupsOf (core : Core.Program) (input : List Int := []) (fuel : Nat := 4000000) :
    Option (Nat × Nat × Nat) :=
  let rec go : Nat → Nat → Nat → Core.Config → Option (Nat × Nat × Nat)
    | 0, _, _, _ => none
    | n + 1, installed, started, cfg =>
      match Core.stepIO core cfg with
      | .next cfg' =>
        go n (installed + Core.installs cfg.state) (started + Core.starts cfg.state) cfg'
      | .halt _ => some (installed, started, Core.held cfg.state.store.conts)
      | .stuck => none
  go fuel 0 0 (Core.initIO core input)

/-- The same, of a program's text. -/
def cleanups (src : String) (input : List Int := []) (fuel : Nat := 4000000) :
    Option (Nat × Nat × Nat) :=
  match compileSource src with
  | .error _ => none
  | .ok c => cleanupsOf c.core input fuel

end Glorious
