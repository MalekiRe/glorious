module

public import Glorious.Check.Types

public section

namespace Glorious.Check

open Syntax

/-! ## Unification -/

/-- Is this the name of a type of whole numbers? -/
def wholeName (n : TyHead) : Bool :=
  n == .builtin "i64" || (Syntax.scalars.lookup n.name).any Option.isSome

/-- Does the type variable `id` occur inside `t` (following current bindings),
without allocating a zonked type or variable list? -/
partial def occursIn (id : Nat) (t : Ty) : M Bool := do
  match ← find t with
  | .var v => pure (v == id)
  | .rigid _ => pure false
  | .con _ args | .tuple args => args.anyM (occursIn id)
  | .ref how inner _ => do
    if ← occursIn id how then return true
    occursIn id inner
  | .fn ps r effs tail _ => do
    if ← ps.anyM (occursIn id) then return true
    if ← occursIn id r then return true
    if ← effs.anyM (fun (_, args) => args.anyM (occursIn id)) then return true
    match tail with
    | none => pure false
    | some rv => occursInRow id rv
where
  occursInRow (id : Nat) (rv : Nat) : M Bool := do
    let row ← flattenRow ⟨[], some rv⟩
    row.effs.anyM fun (_, args) => args.anyM (occursIn id)

def bindTy (id : Nat) (t : Ty) : M Unit := do
  if ← occursIn id t then
    throwThe Syntax.Said { msg := "this would need a type that contains itself", kinds := [.occurs] }
  -- (A whole number's type is one of whole numbers, as Rust's `{integer}`.)
  if (← get).litVars.contains id then
    match ← find t with
    | .var w => modify fun s => { s with litVars := s.litVars.insert w }
    | .con n [] => unless wholeName n do throw s!"`{"{integer}"}` is not `{showTy (← zonk t)}`"
    | _ => throw s!"`{"{integer}"}` is not `{showTy (← zonk t)}`"
  modify fun s => { s with tys := s.tys.set! id (some t) }

/-- An unknown that is the type of a whole number written where nothing
says its type (`St.intLits`). -/
def freshIntLit : M Ty := do
  let t ← freshTy
  if let .var id := t then modify fun s => { s with litVars := s.litVars.insert id }
  pure t

/-- Whether a type is a whole number's written where nothing said its type
that is still unknown. -/
def intLitVar (t : Ty) : M Bool := do
  let .var v ← find t | return false
  pure ((← get).litVars.contains v)

def bindRow (id : Nat) (r : Row) : M Unit :=
  modify fun s => { s with rows := s.rows.set! id (some r) }

/-- Can two types never be the same, whatever what is still unknown in them
turns out to be? Two instances of an effect whose arguments are apart are two
effects (`Store<i64>`, `Store<String>`); a function's own type parameters are
each apart from the other and from every type that is not a parameter. -/
partial def apart (a b : Ty) : M Bool := do
  match ← find a, ← find b with
  | .var _, _ => pure false
  | _, .var _ => pure false
  | .rigid r, .rigid s => pure (r != s)
  | .con n as, .con m bs =>
    if n != m || as.length != bs.length then pure true else anyApart as bs
  | .tuple as, .tuple bs => if as.length != bs.length then pure true else anyApart as bs
  | .con n [h, r], .tuple bs | .tuple bs, .con n [h, r] =>
    if n == .builtin Syntax.consHead then
      match bs with
      | [] => pure true
      | x :: xs => do pure ((← apart h x) || (← apart r (.tuple xs)))
    else if n == .builtin Syntax.snocHead then
      match bs.getLast? with
      | none => pure true
      | some y => do pure ((← apart h (.tuple bs.dropLast)) || (← apart r y))
    else pure true
  | .fn ps r _ _ _, .fn qs s _ _ _ =>
    if ps.length != qs.length then pure true else anyApart (r :: ps) (s :: qs)
  | .ref _ x _, .ref _ y _ => apart x y
  | _, _ => pure true
where
  anyApart (as bs : List Ty) : M Bool := (as.zip bs).anyM fun (x, y) => apart x y

/-- Are the two written the same, as far as each is known? -/
partial def sameTy (a b : Ty) : M Bool := do
  match ← find a, ← find b with
  | .var i, .var j => pure (i == j)
  | .rigid r, .rigid s => pure (r == s)
  | .con n as, .con m bs => if n != m || as.length != bs.length then pure false else all as bs
  | .tuple as, .tuple bs => if as.length != bs.length then pure false else all as bs
  | .fn ps r _ _ _, .fn qs s _ _ _ =>
    if ps.length != qs.length then pure false else all (r :: ps) (s :: qs)
  | .ref _ x _, .ref _ y _ => sameTy x y
  | _, _ => pure false
where
  all (as bs : List Ty) : M Bool := (as.zip bs).allM fun (x, y) => sameTy x y

/-- The instance of an effect among those of a row that one named here is:
the one written the same; or, failing that, the one it could be. Where it
could be either of two that are themselves apart, which is meant has to be
said. None if every instance of the effect in the row is another. -/
def findInstance (effs : List (TyHead × List Ty)) (e : TyHead × List Ty) :
    M (Option (Nat × List Ty)) := do
  let named := (effs.zipIdx.filter fun ((n, args), _) => n == e.1 && args.length == e.2.length)
  let mut could : List (Nat × List Ty) := []
  for ((_, args), i) in named do
    if ← (args.zip e.2).allM fun (x, y) => sameTy x y then return some (i, args)
    unless ← (args.zip e.2).anyM fun (x, y) => apart x y do could := could ++ [(i, args)]
  match could with
  | [] => pure none
  | [one] => pure (some one)
  | first :: rest =>
    for (_, other) in rest do
      if ← (first.2.zip other).anyM fun (x, y) => apart x y then
        throw s!"which `{e.1}` is meant is not known here, and there are several: write the operation with its types, as in `operation<Type>(..)`"
    pure (some first)

mutual

partial def unify (a b : Ty) : M Unit := do
  let a ← find a
  let b ← find b
  match a, b with
  | .var i, .var j => if i == j then pure () else bindTy i b
  | .var i, _ => bindTy i b
  | _, .var j => bindTy j a
  | .rigid r, .rigid s => if r == s then pure () else mismatch a b
  | .con n as, .con m bs =>
    if n == m && as.length == bs.length then unifyAll as bs else mismatch a b
  | .tuple as, .tuple bs => if as.length == bs.length then unifyAll as bs else mismatch a b
  -- (A tuple's first and the rest, `(H, ..R)`, and a tuple of one or more.)
  | .con n [h, r], .tuple (x :: xs) =>
    if n == .builtin Syntax.consHead then do unify h x; unify r (.tuple xs)
    else if n == .builtin Syntax.snocHead then do unify h (.tuple (x :: xs).dropLast); unify r ((x :: xs).getLast (by simp))
    else mismatch a b
  | .tuple (x :: xs), .con n [h, r] =>
    if n == .builtin Syntax.consHead then do unify x h; unify (.tuple xs) r
    else if n == .builtin Syntax.snocHead then do unify (.tuple (x :: xs).dropLast) h; unify ((x :: xs).getLast (by simp)) r
    else mismatch a b
  -- (A callable's arguments as many as a tuple has, `Fn<(..P)>`.)
  | .fn [.con n [whole]] r e1 t1 c1, .fn qs s e2 t2 c2 =>
    if n == .builtin Syntax.spreadParams then do
      match qs with
      | [.con m [other]] => if m == n then unify whole other else unify whole (.tuple qs)
      | _ => unify whole (.tuple qs)
      unify r s
      unifyRow ⟨e1, t1⟩ ⟨e2, t2⟩
      unifyCap c1 c2
    else if qs.length == 1 then do
      unifyAll [.con n [whole]] qs
      unify r s
      unifyRow ⟨e1, t1⟩ ⟨e2, t2⟩
      unifyCap c1 c2
    else mismatch a b
  | .fn ps r e1 t1 c1, .fn [.con n [whole]] s e2 t2 c2 =>
    if n == .builtin Syntax.spreadParams then do
      unify (.tuple ps) whole
      unify r s
      unifyRow ⟨e1, t1⟩ ⟨e2, t2⟩
      unifyCap c1 c2
    else if ps.length == 1 then do
      unifyAll ps [.con n [whole]]
      unify r s
      unifyRow ⟨e1, t1⟩ ⟨e2, t2⟩
      unifyCap c1 c2
    else mismatch a b
  | .fn ps r e1 t1 c1, .fn qs s e2 t2 c2 =>
    if ps.length == qs.length then do
      unifyAll ps qs
      unify r s
      unifyRow ⟨e1, t1⟩ ⟨e2, t2⟩
      unifyCap c1 c2
    else mismatch a b
  | .ref h1 x c1, .ref h2 y c2 => do
    try unify h1 h2
    catch _ => mismatch a b
    unify x y
    unifyCap c1 c2
  -- (A row of several rows, `Syntax.unionMark`, and a row: what each of
  -- them performs.)
  | .con n parts, .fn [] _ e t _ =>
    if n == .builtin Syntax.unionMark then unifyUnion parts ⟨e, t⟩ else mismatch a b
  | .fn [] _ e t _, .con n parts =>
    if n == .builtin Syntax.unionMark then unifyUnion parts ⟨e, t⟩ else mismatch a b
  | _, _ => mismatch a b

partial def mismatch (a b : Ty) : M Unit := do
  throw s!"`{showTy (← zonk a)}` is not `{showTy (← zonk b)}`"

/-- A row that is what several rows perform together (`Syntax.unionMark`):
their effects, and where more than one of them is open, each of them in it,
as a row written with several after `|` has each. -/
partial def unifyUnion (parts : List Ty) (row : Row) : M Unit := do
  let rec rowsOf (fuel : Nat) (t : Ty) : M (List Row) := do
    match fuel, ← find t with
    | _, .fn [] _ e tail _ => pure [⟨e, tail⟩]
    | fuel + 1, .con n inner =>
      if n == .builtin Syntax.unionMark then inner.flatMapM (rowsOf fuel)
      else throw s!"`{showTy (← zonk t)}` is not a row of effects"
    | _, .var v =>
      let k ← freshRowVar
      bindTy v (Ty.rowArg ⟨[], some k⟩ (← freshCap))
      pure [⟨[], some k⟩]
    | _, other => throw s!"`{showTy (← zonk other)}` is not a row of effects"
  let rows ← (← parts.flatMapM (rowsOf 8)).mapM flattenRow
  let effs := rows.flatMap (·.effs)
  match (rows.filterMap (·.tail)).eraseDups with
  | [] => unifyRow ⟨effs, none⟩ row
  | [t] => unifyRow ⟨effs, some t⟩ row
  | _ =>
    for r in rows do
      modify fun s => { s with rowIncl := s.rowIncl.push (r, row, whyAt s.pos "what is written after `|`") }

partial def unifyAll (as bs : List Ty) : M Unit := do
  for (a, b) in as.zip bs do
    unify a b

/-- Unify two effect rows as sets of effects. -/
partial def unifyRow (r1 r2 : Row) : M Unit := do
  let r1 ← flattenRow r1
  let r2 ← flattenRow r2
  let e1 ← collapse r1.effs
  let e2 ← collapse r2.effs
  -- Each effect of the one with the instance of it the other has, if any.
  let mut taken : List Nat := []
  let mut only1 : List (TyHead × List Ty) := []
  for (n, args) in e1 do
    let left := e2.zipIdx.filterMap fun (e, i) => if taken.contains i then none else some e
    match ← findInstance left (n, args) with
    | some (k, args') =>
      unifyAll args args'
      -- (`k` counts among those not yet taken.)
      let at_ := ((List.range e2.length).filter (!taken.contains ·))[k]?.getD k
      taken := at_ :: taken
    | none => only1 := only1 ++ [(n, args)]
  let only2 := e2.zipIdx.filterMap fun (e, i) => if taken.contains i then none else some e
  let unhandled := fun (e : TyHead × List Ty) =>
    (throwThe Syntax.Said { msg := s!"effect `{e.1}` is not handled here", kinds := [.unhandled] } : M Unit)
  match r1.tail, r2.tail with
  | none, none =>
    match only1 ++ only2 with
    | e :: _ => unhandled e
    | [] => pure ()
  | some i, none =>
    match only1 with
    | e :: _ => unhandled e
    | [] => bindRow i ⟨only2, none⟩
  | none, some j =>
    match only2 with
    | e :: _ => unhandled e
    | [] => bindRow j ⟨only1, none⟩
  | some i, some j =>
    if i == j then
      match only1 ++ only2 with
      | e :: _ => unhandled e
      | [] => pure ()
    -- (Where one side has nothing the other lacks, its variable stands for
    -- the other's row, and the other's is let be: what a check bound of the
    -- variables it began with is what it did not make, and one that only
    -- adds is put on another's (`putOut`). Of two with
    -- nothing the other lacks, the newer stands for the older.)
    else if only1.isEmpty && only2.isEmpty then
      if i < j then bindRow j ⟨[], some i⟩ else bindRow i ⟨[], some j⟩
    else if only1.isEmpty then bindRow i ⟨only2, some j⟩
    else if only2.isEmpty then bindRow j ⟨only1, some i⟩
    else do
      let k ← freshRowVar
      bindRow i ⟨only2, some k⟩
      bindRow j ⟨only1, some k⟩

/-- A row names each instance of an effect once. -/
partial def collapse (effs : List (TyHead × List Ty)) : M (List (TyHead × List Ty)) := do
  let mut out : List (TyHead × List Ty) := []
  for (n, args) in effs do
    let again ← out.anyM fun (m, args') =>
      if m == n && args.length == args'.length then (args.zip args').allM fun (x, y) => sameTy x y
      else pure false
    unless again do out := out ++ [(n, args)]
  pure out

end

/-- Each unknown a type mentions made what `f` makes of it. -/
partial def Ty.mapVars (f : Nat → Ty) : Ty → Ty
  | .var v => f v
  | .rigid r => .rigid r
  | .con n args => .con n (args.map (Ty.mapVars f))
  | .tuple args => .tuple (args.map (Ty.mapVars f))
  | .fn ps r e t o => .fn (ps.map (Ty.mapVars f)) (Ty.mapVars f r) (e.map fun (h, xs) => (h, xs.map (Ty.mapVars f))) t o
  | .ref h x c => .ref (Ty.mapVars f h) (Ty.mapVars f x) c

/-- A type as a message shows it: a whole number's unknown (`St.intLits`)
as Rust shows one, `{integer}`. -/
def zonkShown (t : Ty) : M Ty := do
  let t ← zonk t
  let lits := (← get).litVars
  pure (t.mapVars fun v => if lits.contains v then .con (.builtin "{integer}") [] else .var v)

/-- Unify, reporting a failure as a mismatch between what was expected and found. -/
def unifyAt (what : String) (expected actual : Ty) : M Unit := do
  tryKeep (unify expected actual) fun e => do
    let detail := if e.kinds.any ([.occurs, .unhandled, .lifetime].contains ·) then s!" ({e.msg})" else ""
    let (expected, actual) := (← zonkShown expected, ← zonkShown actual)
    let (wanted, given) := (showTy expected, showTy actual)
    let headOf := fun (t : Ty) => match t with
      | .fn [] .. => Syntax.SaidHead.thunk
      | .con n (_ :: _) => .named (bareName n.name)
      | _ => .other
    throwThe Syntax.Said { msg := s!"{what}: expected `{wanted}`, found `{given}`{detail}"
                           kinds := .mismatch :: e.kinds
                           expectedHead := headOf expected, foundHead := headOf actual }

/-! ## The effects of a callee

A callee may perform fewer effects than are permitted where it is called. Its
named effects are required of the caller at once. If the rest of its effects is
still unknown, the call is remembered, and at the end of the function each
unknown is given the most that every place it is called from permits. Making a
callee's effects equal to its caller's instead would wrongly tie together two
calls of one function value made under different handlers.
-/

/-- The named effects of a callee must be permitted where it is called. -/
def includeNamed (callee amb : Row) (what : Syntax.Said) : M Unit := do
  let c ← flattenRow callee
  for (e, args) in ← collapse c.effs do
    let a ← flattenRow amb
    try
      match ← findInstance a.effs (e, args) with
      | some (_, args') => unifyAll args args'
      | none => unifyRow amb ⟨[(e, args)], some (← freshRowVar)⟩
    catch err => throwThe Syntax.Said (what.map (· ++ s!" cannot be called here: {err}"))

/-- The callee's unknown remaining effects, unless they are the caller's own. -/
def openTail (callee amb : Row) : M (Option Nat) := do
  let c ← flattenRow callee
  let a ← flattenRow amb
  match c.tail with
  | none => pure none
  | some ρ => pure (if a.tail == some ρ then none else some ρ)

/-- The rows a function is given by whoever uses it: its row parameters. -/
def paramTails : M (List (Nat × String)) := do
  let mut out : List (Nat × String) := []
  for (_, rowParams) in (← get).rowChecks do
    for (e, carrier) in rowParams do
      if let .fn [] _ [] (some k) _ ← find carrier then
        let r ← flattenRow ⟨[], some k⟩
        if r.effs.isEmpty then
          if let some ρ := r.tail then out := (ρ, e) :: out
  pure out

/-- The rows of effects that are someone else's to say: a function's row
parameters, and those left to implementations not yet known, which is what a
trait says a type parameter performs. Each stays a row of its own, and is
not made the row of where it is performed: two of them performed in one
function are then two, and the function performs both. -/
def assocTails : M (List Nat) := do
  let mut out : List Nat := (← paramTails).map (·.1)
  for (_, _, _, a, _, _) in (← get).assocUses do
    if let .fn [] _ [] (some k) _ ← find a then
      let r ← flattenRow ⟨[], some k⟩
      if r.effs.isEmpty then
        if let some ρ := r.tail then out := ρ :: out
  pure out

def includeRow (callee amb : Row) (what : String) : M Unit := do
  includeNamed callee amb what
  if (← openTail callee amb).isSome then
    modify fun s => { s with rowIncl := s.rowIncl.push (callee, amb, whyAt s.pos what) }

/--
Work through the remembered calls. Named effects are always passed on. With
`bind`, an unknown that `bind` accepts is then decided, newest first, since an
inner unknown should give way before an outer one: if every place it is called
from has the same remaining effects, it gets the named effects common to them
all; otherwise, and only when `final`, it is made equal to each in turn.
-/
partial def settleRows (bind : Option (Nat → Bool)) (final : Bool)
    (keep : Option (List Nat) := none) : M Unit := do
  let pending := (← get).rowIncl
  modify fun s => { s with rowIncl := #[] }
  let mut left : Array (Row × Row × Syntax.Said × Nat) := #[]
  for (callee, amb, what) in pending do
    includeNamed callee amb what
    if let some ρ ← openTail callee amb then left := left.push (callee, amb, what, ρ)
  let restore : M Unit :=
    modify fun s => { s with rowIncl := left.map (fun (c, a, w, _) => (c, a, w)) ++ s.rowIncl }
  match bind with
  | none => restore
  | some ok =>
    let held ← assocTails
    -- (What a function of the group performs, called before its body is
    -- checked, is what its body performs: not decided by where it is
    -- called. Called inside a loop, it would be given the loop's effect,
    -- which its body does not perform.)
    let s ← get
    let mut unchecked : List Nat := []
    for (f, t) in s.group do
      unless s.groupChecked.contains f do unchecked := unchecked ++ freeRows (← zonk t)
    let candidates := ((left.toList.map (·.2.2.2)).eraseDups.filter fun ρ =>
      ok ρ && !held.contains ρ && !unchecked.contains ρ).mergeSort (· ≥ ·)
    -- (One called only where nothing named is performed but another
    -- unknown's effects first: that it is that unknown decides least. A
    -- function called inside a loop of its own, `while({ .. }) { f(..) }`,
    -- is otherwise given the loop's effect, which the loop handles.)
    let mut plain : List Nat := []
    for ρ in candidates do
      let ambs ← (left.toList.filter (·.2.2.2 == ρ)).mapM fun (_, amb, _, _) => flattenRow amb
      if ambs.all (·.effs.isEmpty) then plain := plain ++ [ρ]
    let candidates := plain ++ candidates.filter (!plain.contains ·)
    let mut ambTails : List Nat := []
    for (_, amb, _, _) in left do
      if let some t := (← flattenRow amb).tail then
        unless ambTails.contains t do ambTails := t :: ambTails
    for ρ in candidates do
      -- A purely local unknown row variable that neither appears in any
      -- surrounding/signature type (`keep`) nor receives effects from another
      -- pending inclusion (`ambTails`) performs nothing: closing it to `{}`
      -- avoids attributing ambient effects such as `LoopControl` to a local
      -- generator or closure that never performs them.
      if let some kept := keep then
        if !kept.contains ρ && !ambTails.contains ρ then
          modify fun s => { s with rows := s.rows.set! ρ (some ⟨[], none⟩) }
          restore
          return ← settleRows bind final keep
      let mine := left.toList.filter (·.2.2.2 == ρ)
      let ambs ← mine.mapM fun (_, amb, _, _) => flattenRow amb
      match ambs with
      | [] => pure ()
      | first :: _ =>
        if ambs.all (·.tail == first.tail) && first.tail != some ρ then
          let common ← (← collapse first.effs).filterM fun e =>
            ambs.allM fun a => do pure (← findInstance a.effs e).isSome
          modify fun s => { s with rows := s.rows.set! ρ (some ⟨common, first.tail⟩) }
          restore
          return ← settleRows bind final keep
        else if final then
          for (callee, amb, what, _) in mine do
            try unifyRow callee amb
            catch err => throwThe Syntax.Said (what.map (· ++ s!" cannot be called here: {err}"))
          restore
          return ← settleRows bind final keep
    restore

end Glorious.Check
