module

public import Glorious.Elab.Base

/-!
# Instances of an effect as effects of their own

`effect Store<C> { take() -> [C] }` is a family: `Store<i64>` and `Store<String>`
are two effects, each handled by the nearest handler of exactly that one. Core
knows an operation by a number, so before a program is elaborated each
instance it uses is made an effect of its own, with operations of its own:
`take@<i64>`, `take@<String>`.

A function that performs `Store<C>` for a `C` of its caller's choosing is
written out once for each choice: the checker says, for every call in a
function, which types say which instance (`Blocks.sites`), in terms a caller
of the function fills in in turn. So the copies are found from the functions
that need no caller to say: `main` first.

Nothing is done to a program in which no family has two instances.
-/

public section

namespace Glorious.Elab

open Glorious.Syntax

def instName (x key : String) : String := s!"{x}@<{key}>"

/-- A type with each associated type of a parameter `σ` gives, `S::Out`,
written as that of the type given, `<Seven as _>::Out` (`assocOfMark`): an
instance's operations have no parameters left to ask it of. -/
partial def assocsAt (σ : List (String × TypeExpr)) : TypeExpr → TypeExpr
  | .paramAssoc p x [] => match σ.lookup p with
    | some t => .name assocOfMark [t, .name "" [], .name x []]
    | none => .paramAssoc p x []
  | t => t.mapParts (assocsAt σ)

/-- What a function's text is rewritten by: its places, the types of this
copy of it, the families with several instances, the functions that are
copied, which effect each operation is of (each by its number), and the
function with this copy. -/
structure Copy where
  table : List (Nat × SiteKind × Nat × Nat × Nat)
  types : List TypeExpr
  several : Std.HashSet Nat
  copied : Std.HashSet Nat
  opOf : Std.HashMap Nat Nat
  self : Nat × Ident
  /-- The table, by which a body's names are read, with every instance in
  it (`Instances.names`). -/
  names : Syntax.Names := {}

def Copy.key (c : Copy) (off len : Nat) : String :=
  ", ".intercalate (((c.types.drop off).take len).map TypeExpr.spell)

/-- The callee at the call numbered `id`, the function or operation
numbered `x`, as this copy has it. -/
def Copy.callee (c : Copy) (id : Nat) (x : Nat) : Option Ident :=
  let here := c.table.filter fun (i, _, _, _, _) => i == id && id != 0
  let inst := fun (off len : Nat) => c.names.ident (instName (c.names.textOf x) (c.key off len))
  match here.find? fun (_, kind, e, _, _) => kind == .op && c.opOf[x]? == some e && c.several.contains e with
  | some (_, _, _, off, len) => some (inst off len)
  | none =>
    match here.find? fun (_, kind, f, _, _) => kind == .call && f == x && c.copied.contains x with
    | some (_, _, _, off, len) => some (inst off len)
    | none => if x == c.self.1 then some c.self.2 else none

/-- A function's body for one copy: each call with the instance's callee,
each handler's arms of an effect it handles an instance of named so. -/
def copyRewrite (c : Copy) : Flat.FRewrite where
  onExpr go b e :=
    let named := fun (id : Nat) (f : Flat.ExprId) (args : Array Flat.ExprId) (tail : Bool) =>
      match b.expr f with
      | .name q n => (c.names.idOf n).map fun x => (do
        let f' ← Flat.pushExprAs (.name q ((c.callee id x).getD n)) (b.idOf f)
        let args' ← args.mapM go.ex
        Flat.pushExprAs (if tail then .tailCall id f' args' else .call id f' args') (b.idOf e))
      | _ => none
    match b.expr e with
    | .call id f args => named id f args false
    | .tailCall id f args => named id f args true
    | .handle subject arms =>
      let id := b.subjectCall subject
      -- The effects this handler handles an instance of, with which.
      let handled := c.table.filterMap fun (i, kind, e, off, len) =>
        if i == id && id != 0 && kind == .handle && c.several.contains e then some (e, c.key off len) else none
      some (do
        let subject' ← go.ex subject
        let arms' ← arms.mapM fun arm => do
          let ⟨pats, body⟩ := (← get).clause arm
          match pats with
          | [.ctor xn q ps] =>
            let x := (c.names.idOf xn).getD 0
            let pats' := match (c.opOf[x]?).bind fun e => handled.lookup e with
              | some key => [Pattern.ctor (c.names.ident (instName (c.names.textOf x) key)) q ps]
              | none => pats
            let body' ← body.mapM go.st
            Flat.pushClause ⟨pats', body'⟩
          | _ => go.clause arm
        Flat.pushExprAs (.handle subject' arms') (b.idOf e))
    | _ => none

/-- How each item is written for the instances of effects: worked out once
for the whole program (`instancesOf`), each item then on its own. -/
structure Instances where
  /-- The functions a function is written as, by name: itself, or a copy for
  each instance it is called at, or none (one that is copied and nothing
  calls). -/
  names : String → List String
  /-- A function written as those. -/
  fn : Syntax.Item → List Syntax.Item
  /-- Any other item: an effect with several instances, one for each. -/
  other : Syntax.Item → List Syntax.Item
  /-- The table of names, with each copy for an instance in it: a
  function's as a copy of the function. -/
  table : Syntax.Names

/-- Each instance of an effect a program uses made an effect of its own, and
each function that is about an instance of its caller's choosing written out
for each choice. `written` has the effects with the types they declare. -/
partial def instancesOf (b : Blocks) (written : List Item) : Except String Instances := do
  let same : Instances := { names := fun f => [f], fn := fun i => [i], other := fun i => [i], table := b.names }
  let rec bare : Item → Item
    | .pub _ i => bare i
    | i => i
  let siteTypes : Std.HashMap Nat (List (Option TypeExpr)) := b.siteTypes.foldl (fun m (f, ts) => m.insertIfNew f.id ts) {}
  let sites : Std.HashMap Nat (List (Nat × SiteKind × Nat × Nat × Nat)) := b.sites.foldl (fun m (f, ts) => m.insertIfNew f.id ts) {}
  let typesOf := fun (f : Nat) => siteTypes.getD f []
  let tableOf := fun (f : Nat) => sites.getD f []
  -- A function is copied if some type of its places waits for a caller.
  let copied : Std.HashSet Nat := b.sites.foldl (fun s (f, _) => if (typesOf f.id).any Option.isNone then s.insert f.id else s) {}
  -- From the functions that wait for nobody, every copy that is called: each
  -- the function, the copy's name and its types.
  let roots : List (Nat × String × List TypeExpr) := b.sites.filterMap fun (f, _) =>
    if copied.contains f.id then none else some (f.id, f.name, (typesOf f.id).filterMap id)
  let rec reach (fuel : Nat) (todo done : List (Nat × String × List TypeExpr)) :
      Except String (List (Nat × String × List TypeExpr)) :=
    match fuel, todo with
    | _, [] => pure done
    | 0, _ => throw "a function that performs an effect of its caller's choosing is used at ever more types: it calls itself at a type that holds the one it was called at"
    | fuel + 1, (f, name, types) :: rest =>
      if done.any (·.2.1 == name) then reach fuel rest done
      else
        let more := (tableOf f).filterMap fun (_, kind, g, off, len) =>
          if kind == .call && copied.contains g then
            let slice := (types.drop off).take len
            some (g, instName (b.names.textOf g) (", ".intercalate (slice.map TypeExpr.spell)), slice)
          else none
        reach fuel (more ++ rest) ((f, name, types) :: done)
  let all ← reach 100000 roots []
  -- (`main`, where nothing reaches a copy of it, which no one calls: a root
  -- too, a type of its places nothing decides `()`, as what nothing decides
  -- is; else it would be no function at all. Its instances are not counted
  -- as the program's: they are of nothing that decides them.)
  let mainRoot := (b.sites.find? (·.1.name == "main")).bind fun (f, _) =>
    if copied.contains f.id && !all.any (·.1 == f.id) then some (f.id, f.name, (typesOf f.id).map (·.getD (.tuple []))) else none
  -- The instances of each family, by how their types are written.
  let foundIn := fun (all : List (Nat × String × List TypeExpr)) => Id.run do
    let mut found : Std.HashMap Nat (List (String × List TypeExpr)) := {}
    for (f, _, types) in all do
      for (_, kind, e, off, len) in tableOf f do
        if kind == .op || kind == .handle then
          let slice := (types.drop off).take len
          let key := ", ".intercalate (slice.map TypeExpr.spell)
          let known := found.getD e []
          unless known.any (·.1 == key) do
            found := found.insert e (known ++ [(key, slice)])
    found
  let several : Std.HashSet Nat := (foundIn all).fold (fun s e known => if known.length > 1 then s.insert e else s) {}
  if several.isEmpty then return same
  let all ← match mainRoot with
    | some r => reach 100000 [r] all
    | none => pure all
  let found := foundIn all
  let effects := written.filterMap fun i =>
    match bare i with
    | .effect name ps ops => some (name, ps, ops)
    | _ => none
  let idOf := fun (x : String) => (b.names.ids[x]?).getD 0
  let opOf : Std.HashMap Nat Nat := effects.foldl (fun m (name, _, ops) => ops.foldl (fun m o => m.insert (idOf o.name) (idOf name)) m) {}
  -- (Each copy in the table: a function's as a copy of it, after it; an
  -- instance's effect and operations.)
  let mut table := b.names
  for (f, name, _) in all do
    let lib := ((b.names.infos[f]?).map (·.library)).getD false
    table := table.intern name lib (if name == b.names.textOf f then none else some f)
  for (name, _, ops) in effects do
    if several.contains (idOf name) then
      for (key, _) in found.getD (idOf name) [] do
        table := ops.foldl (fun t o => t.intern (instName o.name key)) (table.intern (instName name key))
  let names := table
  let copyOf := fun (f : Nat) (name : String) (types : List TypeExpr) (item : Syntax.Item) =>
    let c : Copy := ⟨tableOf f, types, several, copied, opOf, (f, names.ident name), names⟩
    match item with
    | .fn _ ps annots ret body => Syntax.Item.fn name ps annots ret ((copyRewrite c).body body)
    | other => other
  let rec bareF : Syntax.Item → Syntax.Item
    | .pub _ i => bareF i
    | i => i
  let mineOf := fun (name : String) => all.filter (·.1 == idOf name)
  pure
    { table
      names := fun name =>
        match mineOf name with
        -- (No place of its own: as it is, unless it is one that is copied
        -- and nothing calls.)
        | [] => if copied.contains (idOf name) then [] else [name]
        | mine => mine.map (·.2.1)
      fn := fun item =>
        match item with
        | .fn name ps annots ret body =>
          match mineOf name with
          | [] => if copied.contains (idOf name) then [] else [item]
          | mine => mine.map fun (f, copy, types) => copyOf f copy types (.fn name ps annots ret body)
        | _ => [item]
      other := fun item =>
        match bareF item with
        | (.effect name ps ops) =>
          if several.contains (idOf name) then
            -- One effect for each instance, with the family's types written in.
            let typed := (effects.find? (·.1 == name)).map fun (_, ps, ops) => (ps, ops)
            let (ps, ops) := typed.getD (ps, ops)
            let places := (ps.filter (·.kind matches .type | .row)).map (·.name)
            (found.getD (idOf name) []).map fun (key, types) =>
              let σ := places.zip types
              let written := fun (te : TypeExpr) => substTypeExpr σ (assocsAt σ te)
              (.effect (instName name key) (ps.filter (·.kind == .life)) (ops.map fun o =>
                { o with name := instName o.name key, payload := o.payload.map written
                         result := o.result.map written }))
          else [item]
        | _ => [item] }

end Glorious.Elab
