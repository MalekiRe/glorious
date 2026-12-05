module

public import Glorious.Trace
public import Glorious.Check.Expr

public section

namespace Glorious.Check

open Syntax

/-! ## Programs -/

/-! ## Traits

A bound is a trait needed of a type. Where the type is made with a name, an
implementation meets it, on its conditions; where it is one the function is
generic in, the function is given the evidence, and so needs the bound of
whoever calls it. -/

/-- Whose a function's type parameters are. Its own; or, for functions that
call each other, the group's: a parameter two of them write with one name
is then one type to both, which is what lets one call the other with what
it was given. -/
def rigidOwner (decls : List FnDecl) (d : FnDecl) : FnName :=
  if d.impl.isSome then d.fn else
  match decls.filter (·.impl.isNone) with
  | first :: _ :: _ => first.fn
  | _ => d.fn

/-- The number a condition said in `owner` of a type made from type
parameters is known by, `'%condition:owner:key:type`, kept also under
`key:type` (`conditionKeys`). -/
def conditionKey (owner : FnName) (key : Syntax.TraitKey) (t : Ty) : M (Option Nat) := do
  let written ← keyTy t
  let r := Rigid.cond owner key written
  let known := (← get).rigidAt.contains r
  let k ← keyOf (.rigid r)
  unless known do
    if let some i := (← get).rigidAt[r]? then
      modify fun s => { s with conditionsAt := s.conditionsAt.alter (key, written) fun
        | some is => some (i :: is)
        | none => some [i] }
  pure k

/-- The numbers under which a condition of an implementation on a type made
from its type parameters, `where (A, (B, ())): Fetch<W>`, is known in the
implementation's functions: one for each function it was said in. -/
def conditionKeys (key : Syntax.TraitKey) (t : Ty) : M (List Nat) := do
  let said := (key, ← keyTy (← zonk t))
  let found := (((← get).conditionsAt[said]?).getD []).reverse.map (2 * · + 1)
  if !found.isEmpty then return found
  -- (Of what a trait leaves to an implementation, not known here: the
  -- condition written of it, `where <H as Assoc>::Out: Act`.)
  let some p ← projectionOf t | return []
  let said := (key, ← keyTy p)
  pure ((((← get).conditionsAt[said]?).getD []).reverse.map (2 * · + 1))


/-- The conditions written of what a trait leaves to an implementation,
`where <H as Assoc>::Out: Act`, where `t` is that. -/
def projectedCondition (key : Syntax.TraitKey) (t : Ty) : M (List Nat) := do
  match ← find t with
  | .con n _ => if n == .builtin Syntax.projMark then conditionKeys key t else pure []
  | .var _ => if (← projectionOf t).isSome then conditionKeys key t else pure []
  | _ => pure []

/-- The type an implementation is for, as it writes it: `W<T>`, `(H, R)`. -/
def implShown (im : ImplDecl) : String :=
  match im.head with
  | .tuple _ => s!"({", ".intercalate im.params})"
  | h => if im.params.isEmpty then h.spell else s!"{h.spell}<{", ".intercalate im.params}>"

/-- How often an implementation chosen for a type uses a value of each of its
type parameters, as its where says, `T: Use<[0, *]>`, at most once where it
says nothing: asked of what each is there. -/
def askUses (im : ImplDecl) (at_ : List (Nat × Ty)) (pos : Option Syntax.Here) : M Unit := do
  if im.trait == Syntax.destroyKey then return
  for (p, id) in im.pvars do
    if let some t := at_.lookup id then
      let (lower, upper) := (im.uses.lookup p).getD (0, some 1)
      if lower == 0 || upper.isNone then
        -- (Said as the implementation writes its type, which names the
        -- parameter: not the type here, which would be spelled each time.)
        let whose := (whyAt pos s!"the implementation of `{im.trait.shown}` for `{implShown im}`")
        if lower == 0 then
          modify fun s => { s with drops := s.drops.push (t, whose.map (· ++ s!" may leave a `{p}` unused")) }
        if upper.isNone then
          modify fun s => { s with dups := s.dups.push (t, whose.map (· ++ s!" may use a `{p}` more than once")) }

/-- The bounds on types a function is generic in that a bound comes down to,
each with the number of its type. This is only to say what a function needs
and to explain a failure: the evidence itself is `Traits.solve`'s. -/
partial def leaves (pos : Option Syntax.Here) (trait : Syntax.TraitKey) (t : Ty) : M (List (Syntax.TraitKey × Nat × Ty)) := do
  let t ← find t
  -- (What a trait leaves to an implementation, not known here, of which a
  -- condition is written: that condition.)
  if let k :: _ ← projectedCondition trait t then return [(trait, k, t)]
  match ← keyOf t with
  | some k => pure [(trait, k, t)]
  | none =>
    let missing : M (List (Syntax.TraitKey × Nat × Ty)) := do
      throwThe Syntax.Said (whyAt pos s!"`{showTy (← zonk t)}` does not implement `{← respelled trait}`")
    -- (Its head's: a name, a tuple, a callable, a reference; of how a
    -- value is destroyed, one for every callable and every reference.)
    let head ← match t with
      | .fn .. => pure (if trait == Syntax.destroyKey then some (.callable, []) else t.head)
      | .ref .. => pure (if trait == Syntax.destroyKey then some (.reference, []) else t.head)
      | t => headFor trait.head t
    match head with
    | some (n, args) =>
      match (← get).kimpls.find trait n args.length with
      | some (i, I) =>
        if let some im := (← get).impls[i]? then askUses im (← implAt im args) pos
        let mut out : List (Syntax.TraitKey × Nat × Ty) := []
        for (tr', j) in I.context do
          out := out ++ (← leaves pos tr' (args[j]?.getD .unit))
        pure out
      | none => missing
    | none => missing

/-- `toDictE`, each dictionary object made once in a group's bounds: the same
one found for many calls (as `solveFitting` finds them) is the same value,
not a copy for each, in what the program is elaborated with and what is
kept of the checker. -/
partial def toDictEShared (impls : Array ImplDecl) (marker : String → Bool) (d : Traits.Dict) : M Elab.DictE := do
  if let some (_, e) := (← get).dictShared[addrOf d]? then return e
  let e ← match d with
    | .given k => pure (Elab.DictE.param k)
    | .impl i subs => do
      -- (Of a trait with no functions, every implementation is the same
      -- value, `()`: one, `Syntax.markerDict`, whatever its conditions are
      -- met by, which are not looked at.)
      if (impls[i]?.map fun im => marker im.trait.base).getD false then
        pure (Elab.DictE.impl (← fnName Syntax.markerDict) [])
      else
      let fn := (impls[i]?.map (·.dictFn)).getD default
      let subs ← subs.mapM (toDictEShared impls marker)
      let key := (fn, subs.map addrOf)
      match (← get).dictByShape[key]? with
      | some e => pure e
      | none =>
        let e := Elab.DictE.impl fn subs
        modify fun s => { s with dictByShape := s.dictByShape.insert key e }
        pure e
  -- (What the implementation's type parameters are, where known: what its
  -- functions are written out at.)
  if let (.impl i _, some (_, at_)) := (d, (← get).fitParams[addrOf d]?) then
    if let some im := impls[i]? then
      -- (Those known whatever the function it is found in is given; none
      -- where the one object is found at others, `impl<B> Join<B> for ()` of
      -- `B` two types: what its number does not tell apart.)
      let written ← at_.filterMapM fun (k, t) => do
        let t ← zonk t
        if !(freeTys t).isEmpty || t.hasRigid then return none
        pure ((im.pvars.find? (·.2 == k)).bind fun (x, _) => t.writtenRigid.map (x, ·))
      match (← get).dictTypes[addrOf e]? with
      | some had => if had != written then modify fun s => { s with dictTypes := s.dictTypes.insert (addrOf e) [] }
      | none => modify fun s => { s with dictTypes := s.dictTypes.insert (addrOf e) written }
  modify fun s => { s with dictShared := s.dictShared.insert (addrOf d) (d, e) }
  pure e

/-- What the functions an implementation is for perform, as it says
(`ImplDecl.row`), at its type parameters `at_`: nothing, of one that says
none or is for other types. -/
def implRowAt (im : ImplDecl) (at_ : List (Nat × Ty)) : Row :=
  ⟨im.row.map fun (e, args) => (e, args.map (subst at_ [] [])), none⟩

partial def toDictE (impls : Array ImplDecl) : Traits.Dict → Elab.DictE
  | .given k => .param k
  | .impl i subs => .impl ((impls[i]?.map (·.dictFn)).getD default) (subs.map (toDictE impls))

instance : Inhabited Traits.STy := ⟨.var 0⟩

/-- A field's type as `Traits.solve` knows types, for finding how the field is
destroyed: a parameter of the declared type is known by its place among the
type's parameters. -/
partial def fieldSTy (tvars places : List Nat) : Ty → Traits.STy
  | .var id =>
    match (tvars.idxOf? id).bind (places[·]?) with
    | some j => .var j
    | none => .con .reference []
  | .con n args => .con n.implHead (args.map (fieldSTy tvars places))
  | .tuple args => .con (.tuple args.length) (args.map (fieldSTy tvars places))
  | .fn _ _ _ _ _ => .con .callable []
  | .ref _ _ _ => .con .reference []
  | .rigid _ => .con .opaque []

/-- The name of the implementation a condition of another comes down to: the
trait itself, or the one chosen by fitting where there is a choice. -/
def subKey (trait : TyHead) (ty : Ty) (args : List Ty) : M Syntax.TraitKey := do
  let several ← severalFor trait ((← headFor trait (← find ty)).map (·.1))
  if args.isEmpty && !several then plainKey trait.name else implKey trait ty args

/-- A condition's type and the trait's arguments with what traits leave to
implementations in them, `<H as Touches>::List`, found where it can be. -/
def unprojectedCondition (subject : Ty) (cargs : List Ty) : M (Ty × List Ty) := do
  let before := (← get).assocUses.size
  let subject ← unproject subject
  let cargs ← cargs.mapM unproject
  if (← get).assocUses.size != before then settleAssocsAll
  pure (subject, cargs)

/-- A type all known, with the lifetimes of its references and what its
callables perform and hold, as a number made of its structure: the same for
the same type, as `fitKey`'s memos ask. Not a node of the table of types
(`tyKey`): its lifetimes are capture variables, which no decided type has.
None where a part is not known yet. -/
partial def internTy (t : Ty) : M (Option UInt64) := do
  if let some (_, n) := (← get).tyMemo[addrOf t]? then return some n
  let r ← internTyAt t
  if let some n := r then
    modify fun s => { s with tyMemo := s.tyMemo.insert (addrOf t) (t, n) }
  pure r
where
  internTyAt : Ty → M (Option UInt64)
  | .con n args => do
    let some parts ← internAll args | return none
    poolId (mixHash 1 (hash n.id)) parts
  | .tuple args => do
    let some parts ← internAll args | return none
    poolId 2 parts
  | .ref how inner cap => do
    let .con h [] ← find how | return none
    let some i ← internTy (← find inner) | return none
    poolId (mixHash 3 (hash (h.id, ← findCap cap))) [i]
  -- (A callable: what it takes and gives, what it performs, and what it
  -- holds, by the record of that.)
  | .fn ps r effs tail cap => do
    let some parts ← internAll ps | return none
    let some out ← internTy (← find r) | return none
    let row ← flattenRow ⟨effs, tail⟩
    let mut said : Array UInt64 := #[]
    for (e, as) in row.effs do
      let some ss ← internAll as | return none
      let some n ← poolId (mixHash 4 (hash e.id)) ss | return none
      said := said.push n
    poolId (mixHash 5 (hash (← findCap cap, row.tail))) (parts ++ [out] ++ said.toList)
  | _ => pure none
  internAll (ts : List Ty) : M (Option (List UInt64)) := do
    let mut out := #[]
    for t in ts do
      let some s ← internTy (← find t) | return none
      out := out.push s
    pure (some out.toList)
  poolId (head : UInt64) (parts : List UInt64) : M (Option UInt64) :=
    pure (some (parts.foldl mixHash head))

/-- The type and arguments so numbered, where each can be. -/
def fitKey (ty : Ty) (args : List Ty) : M (Option (List UInt64)) := internTy.internAll (ty :: args)

/-- A type's shape as far as destroying it goes: a part that nothing
decides, and that the function is not given how to destroy, holds nothing
to destroy. -/
def destroyShape (givens : Traits.Givens Syntax.TraitKey) : Traits.STy → Traits.STy
  | .var k => if givens.contains (Syntax.destroyKey, k) then .var k else .con .reference []
  | .con n args => .con n (args.map (destroyShape givens))

/-- A trait's implementation for every type as itself, `impl<T: Eq + Hash>
Query<T> for T` (`Head.blanket`, `Syntax.expandBlankets`), with its place:
where it is the trait's one, its one type parameter that `T`, and no
condition kept apart (`ImplDecl.extra`): what it asks is asked of `T`. -/
def blanketOf (trait : TyHead) : M (Option (Nat × ImplDecl)) := do
  let s ← get
  let #[i] := s.implsByHead.getD (trait, .blanket) #[] | return none
  let some im := s.impls[i]? | return none
  pure (if im.pvars.length == 1 && im.extra.isEmpty then some (i, im) else none)

/-- Is the implementation for every type the one any type the function is
generic in turns out to be has? So where none of the trait's other
implementations fits a type and arguments it fits (each for some types
written of its own, not one of the copies written out of it for each type,
`ImplDecl.blanket`, which is it at that type): as Rust's coherence has it.
(Each other one's conditions are not asked, as Rust does not.) -/
def blanketAlone (im : ImplDecl) : M Bool := do
  for other in ← implsOfBase im.trait.head do
    if other.head == .blanket || other.blanket.isSome then continue
    let saved ← get
    let overlaps ← try
        let t ← freshTy
        let mine ← implAt im [t]
        let hargs ← other.params.mapM fun _ => freshTy
        let theirs ← implAt other hargs
        for (j, want) in other.fixed do
          if let some got := hargs[j]? then unify (← fixedAt theirs want) got
        -- (The type it is for, where it is made with a name or is a tuple:
        -- else only the trait's arguments are compared, which says more
        -- overlap than there is.)
        match other.head with
        | .named _ => unify t (.con (← headOfImpl other.head) hargs)
        | .tuple _ => unify t (.tuple hargs)
        | _ => pure ()
        for (a, b) in im.targs.zip other.targs do
          unify (← fixedAt mine a) (← fixedAt theirs b)
        pure true
      catch _ => pure false
    set saved
    if overlaps then return false
  pure true

/-- The implementation for every type fitted to a use of it at a type and
the trait's arguments (`fitHead`), where it is the one: of a type the
function is generic in (`rigid`), where it is the one any such type has
(`blanketAlone`); of another, where nothing in it or the arguments is left
to decide, which the type's head has no implementation of the trait to fit
(asked after that). Nothing is decided where it does not fit. -/
def blanketAt (key : Syntax.TraitKey) (ty : Ty) (args : List Ty) : M (Option (Nat × ImplDecl × List (Nat × Ty))) := do
  let some (i, im) ← blanketOf key.head | return none
  match ← find ty with
  | .rigid (.param ..) => unless ← blanketAlone im do return none
  | .var _ | .rigid _ => return none
  | t =>
    if !(freeTys (← zonk t)).isEmpty then return none
    for a in args do
      if !(freeTys (← zonk a)).isEmpty then return none
  let saved ← get
  match ← fitHead im [ty] args with
  | some at_ => pure (some (i, im, at_))
  | none => set saved; pure none

/-- Whether the trait's implementation for every type meets a need of it
of a type parameter (`k` its number) by what is written of the parameter
(`written`, each trait with the number of its type): each trait it asks of
`T`, but how one is destroyed, which every type parameter is given; and
whether it is the one any type has and fits (`blanketAt`). Nothing is
decided by asking. -/
def blanketMeets (key : Syntax.TraitKey) (k : Nat) (t : Ty) (args : List Ty)
    (written : List (Syntax.TraitKey × Nat × Ty)) : M Bool := do
  let some (_, im) ← blanketOf key.head | return false
  let had := fun (c : TyHead) => c == .builtin Syntax.destroyTrait
    || written.any fun w => w.1.trait == c.id && w.2.1 == k
  unless im.context.all (had ·.1) do return false
  let saved ← get
  let fits := (← blanketAt key t args).isSome
  set saved
  pure fits

/-- Whether `small`, a type all known, is `big` or a part of it (both
zonked). -/
partial def tyInside (small big : Ty) : Bool :=
  small.node != 0 && (big.node == small.node || match big with
    | .con _ args | .tuple args => args.any (tyInside small ·)
    | .fn ps r _ _ _ => ps.any (tyInside small ·) || tyInside small r
    | .ref _ t _ => tyInside small t
    | _ => false)

/-- Of an implementation `i` found for `t`, the type of one asked before on
the way to it (`through`: each implementation found there, with the type it
was found for) by the same implementation that is `t` or inside it: its
conditions ask the trait again of a type at least as large, by itself, and
so on without end (`impl<T> Tr for T where W<T>: Tr` of `i64` asks it of
`W<i64>`, then of `W<W<i64>>`). -/
def recursesAt (through : List (Nat × Ty)) (i : Nat) (t : Ty) : M (Option Ty) := do
  if !through.any (·.1 == i) then return none
  let t ← zonk t
  for (j, t0) in through do
    if j == i then
      let t0 ← zonk t0
      if tyInside t0 t then return some t0
  pure none

mutual

/-- How a bound is met, where implementations are chosen by fitting types
(`St.patterned`): as `Traits.solve` finds it, but each condition of the
implementation found is looked for the same way, with the trait's arguments
and the type the implementation says. Not proved, as `Traits.solve` is: what
it finds is checked with the program's Core. -/
partial def solveFitting (givens : Traits.Givens Syntax.TraitKey) (fuel : Nat) (key : Syntax.TraitKey) (ty : Ty)
    (args : List Ty) (through : List (Nat × Ty) := []) : M (Option Traits.Dict) := do
  if fuel == 0 || key == Syntax.destroyKey then return ← solveFittingNow givens fuel key ty args through
  -- (Found once in a group where the type is all known.)
  let some spelled ← fitKey ty args | solveFittingNow givens fuel key ty args through
  let k := ((← get).owner, key, spelled, givens)
  if let some d := (← get).solvedFit[k]? then return d
  let d ← solveFittingNow givens fuel key ty args through
  modify fun s => { s with solvedFit := s.solvedFit.insert k d }
  pure d

partial def solveFittingNow (givens : Traits.Givens Syntax.TraitKey) (fuel : Nat) (key : Syntax.TraitKey) (ty : Ty)
    (args : List Ty) (through : List (Nat × Ty) := []) : M (Option Traits.Dict) := do
  if fuel == 0 then return none
  let ty ← find ty
  if key == Syntax.destroyKey then
    -- How a value is destroyed: as before, by the type's shape alone.
    -- (Found once for each type in a group: the same dictionary object for
    -- each, so that it is written out once.)
    let sty := destroyShape givens (← toSTy ty)
    if let some d := (← get).destroyFit[(sty, givens)]? then return d
    let d := Traits.solveIx (← get).kimpls givens 100000 key sty
    modify fun s => { s with destroyFit := s.destroyFit.insert (sty, givens) d }
    return d
  for k in ← projectedCondition key ty do
    if let some g := Traits.findGiven key k givens then return some (.given g)
  -- (Of a type the function is generic in, what it is given; else, by the
  -- trait's implementation for every type, where that is the one any type
  -- has, of what it is given of the type: `blanketAt`.)
  let generic ← keyOf ty
  if let some k := generic then
    if let some g := Traits.findGiven key k givens then return some (.given g)
  else
    -- (What the function is given of a type made from its type parameters.)
    for k in ← conditionKeys key ty do
      if let some g := Traits.findGiven key k givens then return some (.given g)
  -- (The type's own, else the trait's implementation for every type: of a
  -- type whose head has none that fits. The state is kept to go back to
  -- only where there is one, so that it is not copied for every bound.)
  let blanket := (← blanketOf key.head).isSome
  let saved ← if blanket && generic.isNone then some <$> get else pure none
  let own : Option (Nat × ImplDecl × List (Nat × Ty) × List Ty) ← if generic.isSome then pure none else do
    let some (h, hargs) ← headFor key.head ty | pure none
    let some (i, _) := (← get).kimpls.find key h hargs.length | pure none
    let some im := (← get).impls[i]? | pure none
    let some at_ ← fitHead im hargs args | pure none
    pure (some (i, im, at_, hargs))
  let found ← match own with
    | some f => pure (some f)
    | none =>
      if !blanket then pure none else do
      if let some s := saved then set s
      pure ((← blanketAt key ty args).map fun (i, im, at_) => (i, im, at_, [ty]))
  let some (i, im, at_, hargs) := found | return none
  -- (A function that performs other than what the implementation for
  -- functions says is not one it is for.)
  if let .fn _ _ effs tail _ := ty then
    try unifyRow ⟨effs, tail⟩ (implRowAt im at_) catch _ => return none
  -- (Conditions that ask the trait again by this implementation, of a
  -- type that holds this one, end nowhere: none, said by `leavesFitting`.)
  if (← recursesAt through i ty).isSome then return none
  let through := (i, ty) :: through
  unless ← fitConditions im at_ hargs (← get).owner none do return none
  let mut subs : List Traits.Dict := []
  for (tr, j) in im.context do
    let some arg := hargs[j]? | return none
    let some d ← solveFitting givens (fuel - 1) (← subKey tr arg []) arg [] through
      | return none
    subs := subs ++ [d]
  for (tr, cargs, subject) in im.extra do
    -- (A condition of a type a trait leaves to implementations,
    -- `<H as Touches>::List: Concat<..>`: of what that is here.)
    let (subject, cargs) ← unprojectedCondition (subst at_ [] [] subject) (cargs.map (subst at_ [] []))
    let some d ← solveFitting givens (fuel - 1) (← subKey tr subject cargs) subject cargs through
      | return none
    subs := subs ++ [d]
  let d : Traits.Dict := .impl i subs
  modify fun s => { s with fitParams := s.fitParams.insert (addrOf d) (d, at_) }
  pure (some d)

end

mutual

/-- `leaves`, where implementations are chosen by fitting types. -/
partial def leavesFitting (pos : Option Syntax.Here) (key : Syntax.TraitKey) (t : Ty) (args : List Ty) (owner : FnName := FnName.none)
    (via : List (String × Ty) := []) (asking : List ((Syntax.TraitKey × List UInt64) × Ty) := [])
    (through : List (Nat × Ty) := []) : M (List (Syntax.TraitKey × Nat × Ty × List Ty)) := do
  if key == Syntax.destroyKey then
    -- (A type of nothing still to be found, and no type parameter: how it
    -- is destroyed asks nothing of anyone. What destroys it is found when
    -- the program is written, by its shape.)
    let z ← zonk t
    if (freeTys z).isEmpty && !z.hasRigid then return []
    return ← leavesFittingNow pos key t args owner via asking through
  -- (Found once in a group where the type is all known; what is refused is
  -- said each time, with where it was asked. The same objects asked again,
  -- as the rest of a list is by each of its entries' implementations, are
  -- found by where they are, before they are spelled.)
  let t' ← find t
  let args' ← args.mapM find
  let at_ := (owner, key, addrOf t', args'.map addrOf)
  if let some (_, _, ls) := (← get).leavesAt[at_]? then return ls
  let some spelled ← fitKey t args | leavesFittingNow pos key t args owner via asking through
  let k := (owner, key, spelled)
  if let some ls := (← get).leavesFit[k]? then
    modify fun s => { s with leavesAt := s.leavesAt.insert at_ (t', args', ls) }
    return ls
  -- (One asked again while it is being found: implementations whose
  -- conditions ask each other, which no answer ends.)
  let here := (key, spelled)
  if asking.any (·.1 == here) then
    let chain ← ((here, t) :: asking).reverse.mapM fun ((k, _), ty) => do pure s!"{k} of {showTy (← zonk ty)}"
    throwThe Syntax.Said (whyAt pos s!"`{key.shown}` of `{showTy (← zonk t)}` asks itself: its implementation's conditions come back to it ({" -> ".intercalate chain})")
  let ls ← leavesFittingNow pos key t args owner via ((here, t) :: asking) through
  modify fun s => { s with leavesFit := s.leavesFit.insert k ls, leavesAt := s.leavesAt.insert at_ (t', args', ls) }
  pure ls

partial def leavesFittingNow (pos : Option Syntax.Here) (key : Syntax.TraitKey) (t : Ty) (args : List Ty) (owner : FnName := FnName.none)
    (via : List (String × Ty) := []) (asking : List ((Syntax.TraitKey × List UInt64) × Ty) := [])
    (through : List (Nat × Ty) := []) : M (List (Syntax.TraitKey × Nat × Ty × List Ty)) := do
  let t ← find t
  -- (How a value is destroyed is found by the type's shape alone, as
  -- `solveFitting` finds it: no condition is left of what it finds.)
  if key == Syntax.destroyKey then
    if (← solveFitting [] 1 key t []).isSome then return []
    -- (Nor is it asked of a callable, which is given up whole, as it is
    -- not of a bound's own type.)
    if let .fn .. := t then return []
  if let k :: _ ← projectedCondition key t then return [(key, k, t, args)]
  if let some k ← keyOf t then return [(key, k, t, args)]
  -- (What the function is given of a type made from its type parameters:
  -- one made of none has none.)
  let t' ← zonk t
  if Ty.hasRigid t' then
    if let some i := (← get).rigidAt[Rigid.cond owner key (← keyTy t')]? then return [(key, 2 * i + 1, t, args)]
  -- (What it was asked for, where it is a condition of another: said only
  -- where it is refused.)
  let missing : M (List (Syntax.TraitKey × Nat × Ty × List Ty)) := do
    let mut ws : List String := []
    for (tr, ty) in via do ws := ws ++ [s!"`{tr}` of `{showTy (← zonk ty)}`"]
    let because := match ws with
      | [] => ""
      | ws => s!", which {", which ".intercalate (ws.map (· ++ " needs"))}"
    throwThe Syntax.Said (whyAt pos s!"`{showTy (← zonk t)}` does not implement `{(← respelled key).shown}`{because}")
  -- (The type's own, else the trait's implementation for every type: of a
  -- type whose head has none that fits, `solveFittingNow`.)
  let blanket := (← blanketOf key.head).isSome
  let saved ← if blanket then some <$> get else pure none
  let own : Option (Nat × ImplDecl × List (Nat × Ty) × List Ty) ← do
    let some (h, hargs) ← headFor key.head t | pure none
    let some (i, _) := (← get).kimpls.find key h hargs.length | pure none
    let some im := (← get).impls[i]? | pure none
    let some at_ ← fitHead im hargs args | pure none
    pure (some (i, im, at_, hargs))
  let found ← match own with
    | some f => pure (some f)
    | none =>
      if let some s := saved then set s
      if !blanket then pure none
      else pure ((← blanketAt key t args).map fun (i, im, at_) => (i, im, at_, [t]))
  let some (i, im, at_, hargs) := found | missing
  if let .fn _ _ effs tail _ := t then
    let row := implRowAt im at_
    try unifyRow ⟨effs, tail⟩ row
    catch _ =>
      let said := if row.effs.isEmpty then "none" else s!"`{showEffs row.effs}`"
      throwThe Syntax.Said (whyAt pos s!"`{showTy (← zonk t)}` performs effects, and `{key.shown}` is implemented for functions that perform {said}")
  -- (Its conditions ask the trait again by this implementation, of a type
  -- that holds this one: they end nowhere.)
  if let some t0 ← recursesAt through i t then
    throwThe Syntax.Said (whyAt pos s!"`{(← respelled key).shown}` of `{showTy (← zonk t0)}` asks it, by the same implementation, of `{showTy (← zonk t)}`, which holds it: the implementation's conditions ask it of ever larger types, without end")
  let through := (i, t) :: through
  unless ← fitConditions im at_ hargs owner pos do return ← missing
  askUses im at_ pos
  let mut out : List (Syntax.TraitKey × Nat × Ty × List Ty) := []
  let this := (key.base, t)
  for (tr, j) in im.context do
    let arg := hargs[j]?.getD .unit
    out := out ++ (← leavesFitting pos (← subKey tr arg []) arg [] owner (this :: via) asking through)
  for (tr, cargs, subject) in im.extra do
    let (subject, cargs) ← unprojectedCondition (subst at_ [] [] subject) (cargs.map (subst at_ [] []))
    out := out ++ (← leavesFitting pos (← subKey tr subject cargs) subject cargs owner (this :: via) asking through)
  pure out

end

/-- A dot call of a trait's function, of a value whose type does not
implement the trait but has a function of the name of its own, or is a
reference to a value whose type implements it, found only once the
bounds are met: refused, asking for the function by its name or for
`(*r).name(..)` (what the call gives was typed as the trait's function's
when it was read). -/
def dotOwnInstead (call : Nat) (trait : Syntax.TraitKey) (ty : Ty) (said : Syntax.Said) : M Unit := do
  if let some alts := dotAltsOf (← get).modules call then
    if let some h ← headName 8 ty then
      let modules := (← get).modules
      if let some alt := alts.find? fun alt => modules.ownerOf alt == some h then
        -- (Found only once the call was read, and what it gives typed as
        -- the trait's function's: said where the call is.)
        throwThe Syntax.Said (said.map (· ++ s!": `{h}` has a function `{Syntax.lastSegment alt}` of its own, found only after the call was read: write `{bareName alt}(receiver, ..)`"))
    if let .ref _ inner _ ← find ty then
      if let some h ← headName 8 inner then
        if (← get).kimpls.has (← plainKey trait.base) (.named h) then
          -- (Found only once the call was read, and what it gives typed as
          -- the reference's: read through it where the call is.)
          throwThe Syntax.Said (said.map (· ++ s!": the receiver is a reference to a `{h}`, which has it, found only after the call was read: write `(*receiver).name(..)`"))

/-- A dot call's receiver, a name whose type was not known where the call
is (`lateReceivers`), once the bounds of types whose heads are known have
decided what they do, `F: Runs<O>` of `O`: where it is a value that is
copied, and the function takes a reference to read it, given a copy of it,
borrowed (`Elab.receiverCopyNode`); one not copied refused, its type
asked for where it is bound, as Rust asks; else given as it is. -/
def checkLateReceivers : M Unit := do
  let rs := (← get).lateReceivers
  modify fun s => { s with lateReceivers := #[] }
  for (owner, call, given, wanted) in rs do
    match ← find given, ← find wanted with
    | .var _, _ | .ref .., _ => unify given wanted
    | _, .ref how _ _ =>
      let uniq := match ← find how with
        | .con (.uniqH _) [] => true
        | _ => false
      -- (Of what is copied, borrowed to be read: a copy of it, borrowed,
      -- written where it is, `Elab.receiverCopyNode`. Else its type is
      -- what was wanted where the call is, as Rust asks.)
      modify fun s => { s with seen := {} }
      let copied := !uniq && (← tyHasDrop [] given).isNone && !(← tyOwnsOnce [] given)
      unless copied do
        throw "the receiver's type is not known where the call is, and the function borrows it: say its type where the receiver is bound (`let x: Type = ..`)"
      if let .ref _ inner _ ← find wanted then unify given inner
      -- (Written where it is in the body as read, and in the one the count
      -- of uses follows.)
      let write := fun (m : Std.HashMap Nat Flat.Body) => match m[owner.id]? with
        | some b => m.insert owner.id ((Elab.receiverCopyNode call b).getD b)
        | none => m
      modify fun s => { s with runFns := write s.runFns, decidedFns := write s.decidedFns }
    | _, _ => unify given wanted

/-- A bound as its trait's implementations for the type it now has are told
apart: one whose type was not known when the bounds were keyed, or that
waited, keyed as it would have been then, where its trait has several
implementations for that type's head. (One whose name says the trait's
arguments, `Get<Value>`, and that does not have them apart, is found by its
name.) -/
def rekey (b : Bound) : M Bound := do
  -- (One spelled with what was not decided when it was asked, a whole
  -- number's, `Add<?3>` of `x + 1`: spelled again once it is. One spelled
  -- otherwise, as its implementation is, `Add<StrRef<'a>>`, stays so.)
  let b ← if (b.trait.shown.splitOn "?").length > 1 then
      if !b.args.isEmpty then
        if ← b.args.allM fun a => do pure (← zonk a).ground then
          pure { b with trait := ← traitKey b.trait.head.name b.args }
        else pure b
      else if (← zonk b.ty).ground then pure { b with trait := ← implKey b.trait.head b.ty b.args }
      else pure b
    else pure b
  let several ← severalFor b.trait.head ((← headFor b.trait.head (← find b.ty)).map (·.1))
  if (← get).patterned && several && b.trait.nth == 0
      && (!b.args.isEmpty || b.trait.plain) then
    pure { b with trait := ← implKey b.trait.head b.ty b.args }
  else pure b

/-- One function of a group given its type, once the group's bounds are
met (`settleBounds`): with the traits at arguments its bounds name, the
conditions on types made from its implementation's parameters, and what
it is given, each with this function's added. -/
def settleScheme (decls : List FnDecl) (defs : List (FnName × Ty))
    (instSites : Array (FnName × Nat × Elab.SiteKind × Nat × List Ty)) (leafs : Array (Syntax.TraitKey × Nat × Ty))
    (heldIncl : List (Ty × Ty)) (d : FnDecl) (keyed : List (Syntax.TraitKey × Syntax.TraitKey × List Ty))
    (compound : List (FnName × Syntax.TraitKey × TyKey × Ty)) (givensOf : List (FnName × Traits.Givens Syntax.TraitKey)) :
    M (List (Syntax.TraitKey × Syntax.TraitKey × List Ty) × List (FnName × Syntax.TraitKey × TyKey × Ty)
      × List (FnName × Traits.Givens Syntax.TraitKey)) := do
  let mut keyed := keyed
  let mut compound := compound
  let mut givensOf := givensOf
  let t0 ← zonk ((defs.lookup d.fn).getD .unit)
  let (t1, seen) ← openParams [] t0
  -- A type parameter the function's type does not mention is one of its
  -- parameters all the same: a call says it (`f<Read>()`), and what is
  -- written of it holds (`A: Access`).
  let mut unmentioned : List Nat := []
  let mut seen := seen
  if d.impl.isNone then
    -- (Not one said to be a callable or a label: that is its type, and
    -- the parameter's name is not in the function's type for that reason.)
    let intrinsic := d.bounds.filterMap fun b =>
      if b.kind.sealed then some b.subject else none
    for p in (d.params.filter (·.kind matches .type | .row)).map (·.name) do
      let key := Rigid.param p (rigidOwner decls d)
      if !intrinsic.contains p && (seen.lookup key).isNone then
        let fresh ← freshTy
        if let .var id := fresh then unmentioned := unmentioned ++ [id]
        seen := seen ++ [(key, fresh)]
  -- What the body needs of a type parameter it wrote, to be let go or to
  -- be used more than once, it needs of the type the parameter is at each
  -- use: said of the parameter as the function's type has it.
  let (beforeDups, beforeDrops, beforeStays, beforeStatics) ← do
    let s ← get
    pure (s.dups, s.drops, s.stays, s.statics)
  let mut opened : Array (Array (Ty × Syntax.Said)) := #[]
  for needs in [beforeDups, beforeDrops, beforeStays] do
    let mut out : Array (Ty × Syntax.Said) := #[]
    for (need, why) in needs do
      let (need, seen') ← openParams seen (← zonk need)
      seen := seen'
      out := out.push (need, why)
    opened := opened.push out
  modify fun s =>
    { s with dups := opened.getD 0 #[], drops := opened.getD 1 #[], stays := opened.getD 2 #[] }
  -- What a function needs of what its caller gives is what its signature
  -- says, not what its body is found to do: `T: Use<[fewest, most]>` of a
  -- type parameter, and where nothing is said, one that it may let go but
  -- not use twice, as Rust's `T` is. A callable it is given, it may call
  -- any number of times and let go, as Rust's `Fn`: a callable type
  -- parameter said `Use<[.., 1]>` is called at most once. The body's needs
  -- are held to that; the function's type says that and no more.
  let mut said : Array (Ty × Bool × Bool) := #[]
  let quantityOf := fun (p : String) =>
    (d.bounds.find? fun b => b.kind == .use && b.subject == p).bind (·.quantity)
  -- (An implementation's function: of the implementation's type
  -- parameters, what the implementation says, `impl<T> .. where T:
  -- Use<[0, *]>`, as of its own.)
  for p in (d.params.filter (·.kind == .type)).map (·.name) do
    if let some param := seen.lookup (Rigid.param p (rigidOwner decls d)) then
      let written := quantityOf p
      let (lower, upper) := written.getD (0, some 1)
      -- (What is needed of a reference to a `T` is not needed of a `T`.)
      let mentions := fun (need : Ty) => show M Bool from match param with
        | .var id => tyHoldsVar [] id need
        | _ => pure false
      -- (A type parameter of none of what it is given: nothing of one is the
      -- function's to let go or to use twice, `fn empty<T>() -> [T]`.)
      let given ← match ← find t1 with
        | .fn ps _ _ _ _ => match param with
          | .var id => ps.anyM fun q => tyHoldsVar [] id q
          | _ => pure true
        | _ => pure true
      if written.isNone && !given then continue
      let nothing := s!"`{p}` says nothing of how often it is used, so"
      if lower ≥ 1 then
        if let some (_, why) ← (opened.getD 1 #[]).findM? fun (need, _) => mentions need then
          if written.isNone then
            throwThe Syntax.Said ({ msg := s!"{nothing} a `{p}` has to be used, but {why}: write `{p}: Use<[0, 1]>` for one that can go unused", inFn := some d.name } : Syntax.Said)
          throwThe Syntax.Said ({ msg := s!"`{p}: Use<[{lower}, ..]>` says a `{p}` has to be used, but {why}", inFn := some d.name } : Syntax.Said)
      if upper.isSome then
        let said_ := if written.isSome then s!"`{p}: Use<[.., 1]>` says" else nothing
        if let some (_, why) ← (opened.getD 0 #[]).findM? fun (need, _) => mentions need then
          let whereTo := match d.impl with
            | some (_, sig) => if sig.mparams.any (·.1 == p) then " in the trait's function" else ""
            | none => ""
          let hint := if written.isNone then s!": write `{p}: Use<[0, *]>`{whereTo} for one that can be used any number of times" else ""
          throwThe Syntax.Said ({ msg := s!"{said_} a `{p}` is used at most once, but {why}{hint}", inFn := some d.name } : Syntax.Said)
      said := said.push (param, lower == 0, upper.isNone)
  -- (A callable it is given: as many times as it likes, or none, unless
  -- its type parameter says how often, `F: Use<[1, 1]>` for once.)
  let mut envNeeds : List ((Ty × Syntax.Said) × Bool) := []
  let mut saidStays : Array (Ty × Syntax.Said) := #[]
  let mut saidStatics : Array (Ty × Syntax.Said) := #[]
  let mut envStays : List (Ty × Syntax.Said) := []
  if let .fn ps _ _ _ _ ← find t1 then
      for ((q, annot), place) in (ps.zip d.annots).zipIdx do
        if let .fn _ _ _ _ cap ← find q then
          let named := match annot with
            | some (.name f []) => some f
            | _ => none
          -- (`F: 'static`: what it is given borrows nothing.)
          if named.any fun f => d.bounds.any fun b => b.subject == f && b.trait == "'static" then
            saidStatics := saidStatics.push (q, s!"`{named.getD "F"}: 'static` says it borrows nothing, as a thread's does, which runs after the block a borrow would be of may have ended: give it what it uses (`let m = mine;` in its block)")
          let written := named.bind quantityOf
          let (lower, upper) := written.getD (0, none)
          let root ← findCap cap
          let isIt := fun (need : Ty) => show M Bool from do
            match ← find need with
            | .fn _ _ _ _ c => pure ((← findCap c) == root)
            | _ => pure false
          let f := named.getD "the callable"
          -- (What its own `Use` says, the body is held to, as of any type
          -- parameter: of one that runs in an environment too, spec-freeze.md
          -- §5 Q14 rule 5. Where none is written, nothing here.)
          if lower ≥ 1 then
            if let some (_, why) ← (opened.getD 1 #[]).findM? fun (need, _) => isIt need then
              throwThe Syntax.Said ({ msg := s!"`{f}: Use<[{lower}, ..]>` says it has to be called or given on, but {why}", inFn := some d.name } : Syntax.Said)
          if upper.isSome then
            if let some (_, why) ← (opened.getD 0 #[]).findM? fun (need, _) => isIt need then
              throwThe Syntax.Said ({ msg := s!"`{f}: Use<[.., 1]>` says it is called at most once, but {why}", inFn := some d.name } : Syntax.Said)
          -- (One that runs in an environment the function is given: as the
          -- environment's rules say. Given it whole, it is called at most
          -- once, and goes unused unless the environment is to be used and
          -- it alone runs in it; lent it, `&E`, any number of times.)
          if let some b := named.bind fun f => d.bounds.find? fun b => b.kind == .runsIn && b.subject == f then
            let (env, lent) := match b.args.head? with
              | some (.name e []) => (some e, false)
              | some (.ref _ (.name e []) _) => (some e, true)
              | _ => (none, true)
            let members := (d.bounds.filter fun o => o.kind == .runsIn && match o.args.head? with
              | some (.name e []) => some e == env
              | _ => false).length
            let must := env.any fun e => d.bounds.any fun o =>
              o.kind == .use && o.subject == e && (o.quantity.any fun (lower, _) => lower ≥ 1)
            -- (Or as its own `Use` says, `F: Use<[1, 1]>` of one always called
            -- or given on.)
            let (drops, dups) := match written with
              | some (lower, upper) => (lower == 0, upper.isNone)
              | none => (lent || !(must && members == 1), lent)
            if dups then envNeeds := envNeeds ++ [((q, (s!"`{f}` may be called any number of times" : Syntax.Said)), true)]
            if drops then envNeeds := envNeeds ++ [((q, (s!"`{f}` runs in an environment, and may not be the one that runs" : Syntax.Said)), false)]
            if named.any fun f => d.bounds.any fun b => b.kind == .returns && b.subject == f then
              envStays := envStays ++ [(q, ("it is said to come back when called" : Syntax.Said))]
            else if let some (_, why) ← (opened.getD 2 #[]).findM? fun (need, _) => isIt need then
              throwThe Syntax.Said ((why.map (· ++ s!", and what it is given may jump to a label and not come back: write `{f}: Returns`")).ofFn d.name)
            continue
          said := said.push (q, lower == 0, upper.isNone)
          -- (One the function calls while it holds a value that has to be
          -- used has to come back: `F: Returns`. Any other may jump to a
          -- label it was made under.)
          let returns := named.any fun f => d.bounds.any fun b => b.kind == .returns && b.subject == f
          if returns then saidStays := saidStays.push (q, "it is said to come back when called")
          else if let some (_, why) ← (opened.getD 2 #[]).findM? fun (need, _) => isIt need then
            let hint := match named with
              | some f => s!"write `{f}: Returns`"
              | none => s!"say so of a type parameter for parameter {place + 1}, `F: Fn<..>, F: Returns`"
            throwThe Syntax.Said ((why.map (· ++ s!", and what it is given may jump to a label and not come back: {hint}")).ofFn d.name)
  let saidDrops := said.filterMap fun (param, drops, _) =>
    if drops then some (param, ("its type parameter is said to be one that can go unused" : Syntax.Said)) else none
  let saidDups := said.filterMap fun (param, _, dups) =>
    if dups then some (param, ("its type parameter is said to be one that can be used more than once" : Syntax.Said)) else none
  let envDups := (envNeeds.filter (·.2)).map (·.1)
  let envDrops := (envNeeds.filter (!·.2)).map (·.1)
  modify fun s =>
    { s with drops := saidDrops ++ envDrops.toArray, dups := saidDups ++ envDups.toArray
             stays := saidStays ++ envStays.toArray, statics := saidStatics }
  let scheme ← generalize t1 [] false
  modify fun s => { s with dups := beforeDups, drops := beforeDrops, stays := beforeStays, statics := beforeStatics }
  -- What a lifetime is said to hold of a type parameter, it holds of the
  -- type the parameter is at each use.
  let mut edges : Array (Nat × Captured) := #[]
  for (cap, what) in scheme.edges do
    match what with
    | .ty target => edges := edges.push (cap, .ty (← openParams seen target).1)
    | other => edges := edges.push (cap, other)
  let mut ranked : List (Nat × List (Nat × String)) := []
  for (cap, lifetimes) in (← get).ranked do
    let root ← findCap cap
    if scheme.cvars.contains root && !ranked.any (·.1 == root) then
      ranked := (root, ← lifetimes.mapM fun (q, name) => do pure (← findCap q, name)) :: ranked
  -- Which instance of an effect each operation of the function is about,
  -- as the function's type has its type parameters.
  let mut vector : Array Ty := #[]
  let mut table : Array (Nat × Elab.SiteKind × Nat × Nat × Nat) := #[]
  for (owner, id, kind, name, tys) in instSites do
    if owner == d.fn then
      let mut whose : Array Ty := #[]
      for ty in tys do
        let (ty, seen') ← openParams seen (← zonk ty)
        seen := seen'
        whose := whose.push ty
      table := table.push (id, kind, name, vector.size, whose.size)
      vector := vector ++ whose
  unless table.isEmpty do
    modify fun s =>
      { s with siteTable := (d.fn, table.toList) :: s.siteTable
               siteTypes := (d.fn, vector.toList.map Ty.written) :: s.siteTypes }
  let scheme := { scheme with edges := edges.toList, ranked, sites := vector.toList
                              tvars := scheme.tvars ++ unmentioned }
  -- The type parameters as written, for a call that writes types for them.
  let rigidAt := rigidOwner decls d
  let named := (d.params.filter (·.kind matches .type | .row)).map (·.name)
  let written := named.map fun p =>
    match seen.lookup (Rigid.param p rigidAt) with
    | some (.var id) => if scheme.tvars.contains id then some id else none
    | _ => none
  modify fun s => { s with typeParams := s.typeParams.insert d.fn written
                           typeParamNames := if s.typeParamNames.contains d.fn then s.typeParamNames else s.typeParamNames.insert d.fn named }
  -- A type parameter may be in the function's type only as what a trait's
  -- type is said to be, `X: Graph<Node = N>`: it is one of the function's
  -- all the same, and what is written of it holds.
  for (_, subject, _, a, owner, _) in (← get).assocUses do
    if owner == d.fn then
      let (_, seen') ← openParams seen (← zonk subject)
      let (_, seen'') ← openParams seen' (← zonk a)
      seen := seen''
  let mine : List (Syntax.TraitKey × Nat × Ty) ← match d.impl with
    | some (im, _) =>
      -- (As it is now: another of its functions may have found more that
      -- it assumes.)
      let im := ((← implsOfHead im.trait.head im.head).find? (·.dictFn == im.dictFn)).getD im
      -- An implementation says what it assumes.
      let plain ← im.context.mapM fun (tr, j) => do
        let t := .rigid (.param ((im.params[j]?).getD "") d.fn)
        pure (← plainKey tr.name, ((← keyOf t).getD 0), t)
      -- Those kept apart: the trait at its arguments, of a type
      -- parameter, as this function names the implementation's.
      let own := im.pvars.map fun (p, id) => (id, Ty.rigid (.param p d.fn))
      let apart ← im.extra.mapM fun (tr, cargs, subject) => do
        let t := subst own [] [] subject
        let key ← if cargs.isEmpty then plainKey tr.name else traitKey tr.name (cargs.map (subst own [] []))
        match ← keyOf t with
        | some k => pure (key, k, t)
        | none =>
          -- Of a type made from them, `(A, B): Apart`: whoever uses the
          -- implementation has to meet it. In here it is known by a
          -- number of its own, which a need of the trait of that very
          -- type is met by.
          let own ← conditionKey d.fn key t
          pure (key, own.getD 0, t)
      for (key, _, t) in apart do
        if (← keyOf t).isNone then
          compound := (d.fn, key, ← tyKey t, Ty.rigid (.cond d.fn key (← keyTy t))) :: compound
      pure (plain ++ apart)
    | none =>
      let inferred := leafs.toList.filter fun (_, _, k) =>
        match k with
        | .var id => scheme.tvars.contains id
        | .rigid r => (seen.lookup r).isSome
        | _ => false
      -- How each type parameter it is given values of is destroyed: by
      -- its signature, whether or not its body lets one go, so that what
      -- the function asks of its callers is what its signature says.
      let mut inferred := inferred
      -- (A coercion is given nothing: what it lets go of a type it is
      -- generic in, or what what it calls does, is not destroyed.)
      if (← get).coercing.contains d.fn then
        inferred := inferred.filter (·.1 != Syntax.destroyKey)
      else
        -- (Last, in the order of the type parameters, whatever order the
        -- body asked them in: as the signature alone gives them.)
        let byBody := inferred.filter (·.1 == Syntax.destroyKey)
        inferred := inferred.filter (·.1 != Syntax.destroyKey)
        -- (Each one its type has, as Rust gives every type parameter how
        -- its values are dropped: what the body does with one is not
        -- asked. Not `main`'s: nothing calls it to give them, and what
        -- nothing decides of its types is `()`.)
        let isMain := (← get).fn? "main" == some d.fn
        for p in (if isMain then [] else typeParamNames d.params) do
          let t := Ty.rigid (.param p (rigidOwner decls d))
          if (seen.lookup (Rigid.param p (rigidOwner decls d))).isSome then
            let k := (← keyOf t).getD 0
            inferred := inferred ++ [(Syntax.destroyKey, k, t)]
        -- (And of each type its signature says a trait leaves to an
        -- implementation, `<I as Iterator>::Item`: what the function is
        -- given values of as much as its type parameters.)
        for (_, _, _, a, owner, _) in (← get).assocUses do
          if owner == d.fn then
            let t ← find a
            if let .var id := t then
              if scheme.tvars.contains id then
                let k := (← keyOf t).getD 0
                unless inferred.any (fun (tr, k', _) => tr == Syntax.destroyKey && k' == k) do
                  inferred := inferred ++ [(Syntax.destroyKey, k, t)]
        for b in byBody do
          unless inferred.any (fun (tr, k', _) => tr == Syntax.destroyKey && k' == b.2.1) do
            inferred := inferred ++ [b]
      -- Where traits are written of the function's type parameters, they
      -- are all a type parameter has: what the body needs of one must be
      -- among them, or among the traits those need.
      let ordinary := d.bounds.filter fun b =>
        (!b.kind.sealed || b.kind == .label)
      if ordinary.isEmpty then pure inferred
      else
        let mut written : List (Syntax.TraitKey × Nat × Ty) := []
        let mut fittedKeys : Array (Syntax.TraitKey × Nat) := #[]
        let mut blanketKeys : Array (Syntax.TraitKey × Nat) := #[]
        for (b, at_) in ordinary.zipIdx do
          -- (Said of a type made of the parameters, the type.)
          let ofType := (← get).writtenSubjects.findSome? fun (f, n, t) =>
            if f == d.name && n == b.subject then some t else none
          let t := ofType.getD (Ty.rigid (.param b.subject (rigidOwner decls d)))
          if ofType.isSome || (seen.lookup (Rigid.param b.subject (rigidOwner decls d))).isSome then
            let k := (← keyOf t).getD 0
            -- The trait at the arguments written, if it takes some: this
            -- bound's, where the trait is asked of the type more than
            -- once (`F: Family<i64>, F: Family<String>`).
            let nth := ((ordinary.take at_).filter fun o => o.subject == b.subject && o.trait == b.trait).length
            let theirs := (← get).writtenArgs.filterMap fun (f, subject, tr, args) =>
              if f == d.name && subject == b.subject && tr == b.trait then some args else none
            let args := (theirs[nth]?).getD (theirs.headD [])
            let key ← traitKey b.trait args
            let plain ← plainKey b.trait
            unless args.isEmpty || keyed.any (·.1 == key) do keyed := (key, plain, args) :: keyed
            for tr in key :: (← supersOf plain) do
              unless written.any (fun w => w.1 == tr && w.2.1 == k) do
                written := written ++ [(tr, k, t)]
        for (tr, k, t) in inferred do
          let named := match t with
            | .rigid r => some r.shown
            | .con n [] => some (bareName n.name)
            | _ => none
          if let some n := named then
            -- (How a type parameter is destroyed is never written.)
            unless tr == Syntax.destroyKey || written.any (fun w => w.1 == tr && w.2.1 == k) do
              -- (A trait whose implementation for every type asks of a type
              -- what is written of this one, and is the one any type has:
              -- met by it here, of what the function is given, as Rust's
              -- `impl<T: Eq + Hash> Query<T> for T` is, `blanketAt`.)
              let args := ((keyed.find? (·.1 == tr)).map (·.2.2)).getD []
              if ← blanketMeets tr k t args written then blanketKeys := blanketKeys.push (tr, k)
              else
              -- A need of the trait at arguments nothing has decided yet is
              -- the written one's, where they fit (`T: Unlinks<?>` with
              -- `T: Unlinks<T>` written): as Rust takes a `where` bound.
              let mut fitted := false
              if let some (_, _, args) := keyed.find? (·.1 == tr) then
                for w in written do
                  if !fitted && w.1.trait == tr.trait && w.2.1 == k then
                    if let some (_, _, wargs) := keyed.find? (·.1 == w.1) then
                      if wargs.length == args.length then
                        let saved ← get
                        try
                          for (a, b) in args.zip wargs do unify a b
                          fitted := true
                        catch _ => set saved
              -- (Its dictionary is the written one's: the need is met by it,
              -- its key spelled again, `settleBounds`.)
              if fitted then fittedKeys := fittedKeys.push (tr, k)
              else
                throwThe Syntax.Said ({ msg := s!"`{bareName n}` is not said to have `{tr}`: write `{bareName n}: {tr}`", inFn := some d.name } : Syntax.Said)
        pure (written ++ inferred.filter fun (tr, k, _) =>
          !written.any (fun w => w.1 == tr && w.2.1 == k) && !fittedKeys.contains (tr, k) && !blanketKeys.contains (tr, k))
  -- As the function's type has them: a trait with arguments is asked of
  -- the type together with them, so that each use says them anew.
  let mut bounds : List (String × Ty) := []
  for (tr, _, k) in mine do
    let self ← match k with
      | .rigid r => pure ((seen.lookup r).getD k)
      | k => do pure (← openParams seen (← zonk k)).1
    match keyed.find? (·.1 == tr) with
    | some (_, base, args) =>
      let args ← args.mapM fun a => do pure (← openParams seen (← zonk a)).1
      bounds := bounds ++ [(base.spelled, Ty.tuple (self :: args))]
    | none => bounds := bounds ++ [(tr.spelled, self)]
  -- (Each type its body reads from what a trait leaves to an
  -- implementation of one of its own bounds, `<X as System<E, S>>::Prepared`:
  -- by which of the implementations it is given, `St.projAt`.)
  for (tr, subject, name, a, owner, _) in (← get).assocUses do
    if owner == d.fn then
      if let .var v ← find a then
        -- (Its subject is the type with the trait's arguments, `(X, E, S)`;
        -- or, asked at types, `S::Holding<i64>`, the type and those.)
        let (subject, asked) ← match ← find subject with
          | .con mark (self :: asked) =>
            if mark == .builtin Syntax.gatMark then pure (self, asked) else pure (subject, [])
          | t => pure (t, [])
        let subject ← match ← find subject with
          | .tuple (self :: _) => tyKey self
          | t => tyKey t
        let mut at_ : List Nat := []
        for ((key, _, ty), j) in mine.zipIdx do
          if key.trait == tr.id && (← tyKey ty) == subject then at_ := at_ ++ [j]
        -- (Of two questions with one answer, `S::Holding<T1>` given where
        -- `S::Holding<i64>` is wanted, the one asked at what is known.)
        if let [j] := at_ then
          let asked ← asked.mapM zonk
          let free := fun (ts : List Ty) => (ts.flatMap freeTys).length
          let better ← match (← get).projAt[v]? with
            | some (_, _, had) => do pure (decide (free asked < free (← had.mapM zonk)))
            | none => pure true
          if better then modify fun s => { s with projAt := s.projAt.insert v (j, name.name, asked) }
  -- The types left to implementations that the function's type mentions.
  let mut assocs : List (TyHead × Ty × TyHead × Ty) := []
  for (tr, subject, name, a, owner, _) in (← get).assocUses do
    if owner == d.fn then
      assocs := assocs ++ [(tr, (← openParams seen (← zonk subject)).1, name,
        (← openParams seen (← zonk a)).1)]
  -- A type left to an implementation that the function's type does not
  -- mention is still found anew at each use.
  let mut incls : List (Ty × Ty) := []
  for (callee, amb) in heldIncl do
    incls := incls ++ [((← openParams seen (← zonk callee)).1, (← openParams seen (← zonk amb)).1)]
  let carried := assocs.map (·.2.2.2) ++ incls.flatMap fun (c, a) => [c, a]
  let found := ((assocs.flatMap fun (_, subject, _, _) => freeTys subject) ++ carried.flatMap freeTys).eraseDups
  let scheme := { scheme with assocs, incls, tvars := (scheme.tvars ++ found).eraseDups,
                              rvars := (scheme.rvars ++ carried.flatMap freeRows).eraseDups }
  givensOf := (d.fn, mine.map fun (tr, k, _) => (tr, k)) :: givensOf
  modify fun s =>
    { s with
      fns := s.fns.insert d.fn { scheme with bounds := bounds }
      fnBounds := (d.fn, mine.length) :: s.fnBounds }
  pure (keyed, compound, givensOf)

/-- Each whole number written where nothing said its type (`St.intLits`):
of the type the program decided, which has to be one of whole numbers the
number fits, or else `i32`. Where it is written it is made that type in
Core (`scalarLits`). -/
def settleIntLits : M Unit := do
  -- (Until none moves: a pass that decides one by what meets a bound stops
  -- there, and those left are made `i32` by the next.)
  let mut going := true
  while going do going ← decideIntLits
  let lits := (← get).intLits
  modify fun s => { s with intLits := #[], litVars := {} }
  for (owner, e, t, n, pos) in lits do
    let t ← find t
    let fail := fun (why : String) =>
      throwThe Syntax.Said ((whyAt pos why).ofFn owner.name)
    match t with
    | .con name [] =>
      -- (Of `i64`, the number as the parser read it, which fits 128 bits:
      -- it has to fit 64. One of another type, `5u128`, is made it from
      -- the number it reads.)
      if name == .builtin "i64" then
        unless Glorious.fits n 64 do fail s!"`{n}` does not fit in `i64`"
      else match Syntax.scalars.lookup name.name with
        | some (some width) =>
          unless Glorious.fits n width do fail s!"`{n}` does not fit in `{name.name}`"
          if let some e := e then
            modify fun s => { s with scalarLits := (owner, e, .scalar name.name) :: s.scalarLits }
        | _ => fail s!"a whole number is written where a `{showTy (← zonk t)}` is wanted"
    | _ => fail s!"a whole number is written where a `{showTy (← zonk t)}` is wanted"

/-- Meet the bounds of the group just inferred, and give each of its functions
its type. A bound on a type the function is generic in becomes something the
function is given; every other is met by `Traits.solve`. -/
def settleBounds (decls : List FnDecl) (defs : List (FnName × Ty)) : M Unit := do
  modify fun s => { s with solvedFit := {}, leavesFit := {}, leavesAt := {}, tyMemo := {}, dictShared := {}, dictByShape := {}, destroyFit := {}, fitParams := {} }
  -- A name of which parts were read before its type was known, which is now:
  -- if the type has a `drop` of its own and the parts read can be used any
  -- number of times, the value stayed whole and is destroyed when its block
  -- is left. A part that has to be destroyed cannot be moved out of it.
  for (site, t, reads, pos) in (← get).lateKeeps do
    if let .con n _ ← find t then
      if (← get).kimpls.has Syntax.dropKey n.implHead
          && (← get).fn? (Syntax.implFnName "Drop" n.implHead "drop") != some site.owner then
        for (subject, idx) in reads do
          let plain ← match ← (try fieldType subject idx catch _ => pure none) with
            | some ft => do
              let ft ← zonk ft
              modify fun st => { st with seen := {} }
              pure ((freeTys ft).isEmpty && (freeCaps ft).isEmpty && !hasParam ft
                && !(← tyOwnsOnce [] ft) && (← tyHasDrop [] ft).isNone)
            | none => pure false
          unless plain do
            throwThe Syntax.Said ((whyAt pos s!"a field that has to be destroyed is moved out of a `{bareName n.name}`, which has a `drop` of its own to run: say the value's type where it is taken, so that this is seen there").ofFn site.owner.name)
        modify fun st => { st with dropCands := st.dropCands.push (site, t, pos) }
  modify fun s => { s with lateKeeps := #[] }
  -- A callable that lets go of what it is given whatever its type, used at
  -- a type with something to destroy: nothing would.
  let mut later : Array (Ty × Syntax.Said) := #[]
  for (t, why) in (← get).quiets do
    let t ← zonk t
    if !(freeTys t).isEmpty then later := later.push (t, why)
    else if ← needsDestroying [] t then throwThe Syntax.Said why
  modify fun s => { s with quiets := later }
  let copyParamsOf : List (FnName × List String) := decls.map fun d =>
    (d.fn, d.bounds.filterMap fun b =>
      if b.kind == .use && (b.quantity.any fun (_, hi) => hi.isNone) then some b.subject else none)
  let mut pending := (← get).bounds
  let uses := (← get).groupUses
  let cands := (← get).dropCands
  let instSites := (← get).instSites
  modify fun s => { s with bounds := #[], groupUses := #[], dropCands := #[], instSites := #[] }
  -- A variable whose value's type has `Drop` needs the implementation, to run
  -- its function when the value is destroyed.
  -- A value that is let go is destroyed by its type's function, if its type
  -- is one that has something to destroy, or is not yet known: then the
  -- function it is let go in is given how.
  for (site, ty, pos) in cands do
    -- (A coercion is given nothing: what it lets go of a type it is
    -- generic in is not destroyed.)
    let ty ← zonk ty
    let copied := (copyParamsOf.lookup site.owner).getD []
    if (← get).coercing.contains site.owner && !(← needsDestroying [] ty (copied := copied)) then continue
    -- (A statement's value of a type nothing decides, as a jump's: nothing
    -- looks at it, and there is none to destroy.)
    if site.name == .stmt then
      if let .var _ ← find ty then continue
    -- (What a callable captures is destroyed by it only where its type is
    -- known to need that: a function is not asked how to destroy what
    -- its callables capture of a type it is generic in.)
    if let .capture _ := site.name then
      -- (Or of a type the program's own function is generic in, not a
      -- reference or a callable: the function is then given how to
      -- destroy it, and the callable captures that.)
      let generic := (← get).ownItems && hasParam ty && !libraryOwner site.owner
        && (match ← find ty with
          | .ref .. => false
          | .fn .. => false
          | _ => true)
      unless generic || ((freeTys ty).isEmpty && !hasParam ty && (← needsDestroying [] ty (callables := true))) do continue
    -- A callable is destroyed by giving it up, which is done where nothing
    -- may be performed (a cleanup, or what destroys another callable); and
    -- giving one up is allowed only where what it performs could be. An
    -- effect whose operations each come back (`[1, 1]`) and that what runs
    -- `main` answers can be performed anywhere: it strands nothing.
    if let .fn _ _ effs _ _ ← find ty then
      if !effs.isEmpty && (← needsDestroying [] ty (copied := copied)) && !(← strandingEffs effs).isEmpty then
        let name := site.name.shown (← get).body
        throwThe Syntax.Said ((whyAt pos s!"`{name}` is let go here, and giving it up destroys what it holds (a `drop` runs, or the cleanups of the computation it suspended); but it performs operations, and it can be given up only where they could be performed, which is not where it is let go. Call it, or give it up before with `cancel({name})`").ofFn site.owner.name)
    else if let some eff ← strandedHeld [] ty (copied := copied) then
      let name := site.name.shown (← get).body
      throwThe Syntax.Said ((whyAt pos s!"`{name}` is let go here, and giving it up cancels the computation a resumption in it suspended (its cleanups and `drop`s run); but that computation performs `{eff}`, and it can be given up only where that could be performed, which is not where it is let go. Resume it to its end, or give it up before where `{eff}` is handled (`close_generator`, `cancel`)").ofFn site.owner.name)
    if (← needsDestroying [] ty (callables := true)) || !(freeTys ty).isEmpty || hasParam ty then
      let id := 2000000000 + (← get).dropAsked
      modify fun s => { s with dropAsked := s.dropAsked + 1, dropSites := s.dropSites.push (site, id) }
      pending := pending.push { trait := Syntax.destroyKey, ty, call := id, owner := site.owner, pos }
  -- What is gone through to reach each borrowed field, for the elaborator.
  let sites := (← get).fieldSites
  modify fun s => { s with fieldSites := #[] }
  for (id, viaRef, ty, path, chosen, owner, pos) in sites do
    -- (the way to the field is by number by now)
    let mut cur ← zonk ty
    let mut steps : Array (Elab.FieldStep × Nat) := #[]
    for (idx, said) in path.zip (chosen ++ path.map fun _ => none) do
      -- (Past a reference a field before holds, or what is reached through
      -- is a reference to one: the step is marked `*` for each, and taken
      -- from what the last points to.)
      let mut past := 0
      if !steps.isEmpty then
        for _ in [0:8] do
          if let .ref _ inner _ := cur then
            cur ← zonk inner
            past := past + 1
      match cur with
      | .tuple ts =>
        steps := steps.push ({ derefs := past }, ts.length)
        cur := ts.getD idx .unit
      | .con n args =>
        let declared := (← get).types
        let ctor := match said with
          | some c => some c
          | none =>
            match declared[n]? with
            | some decl => match decl.ctors with
              | [c] => some c
              | _ => none
            | none => none
        let st ← get
        match ctor.bind fun c => ((st.head? c).bind (st.ctors[·]?)).map fun sig => (c, sig) with
        | some (c, sig) =>
          let fields ← sig.fieldsAtM args
          -- `#` marks one of several constructors: its fields are taken by
          -- matching, since which a value has cannot be read off it.
          let several := match declared[n]? with
            | some decl => decl.ctors.length != 1
            | none => true
          steps := steps.push ({ derefs := past, ctor := some c, several := said.isSome && several }, fields.length)
          cur ← zonk (fields.getD idx .unit)
        | none =>
          throwThe Syntax.Said ((whyAt pos s!"a field of a `{showTy cur}` cannot be borrowed: it has more than one constructor").ofFn owner)
      | _ =>
        throwThe Syntax.Said ((whyAt pos "the type whose field is borrowed here is not known: say what it is").ofFn owner)
    modify fun s => { s with fieldTable := s.fieldTable.push (id, viaRef, path, steps.toList) }
  -- A row parameter is whatever whoever calls says it is: the function
  -- cannot have found it to hold an effect, or to be another's row.
  let rowChecks := (← get).rowChecks
  for (owner, rowParams) in rowChecks do
    let mut rowsSeen : List Nat := []
    for (e, carrier) in rowParams do
      match ← zonk carrier with
      | .fn _ _ [] (some k) _ =>
        if rowsSeen.contains k then
          throwThe Syntax.Said ({ msg := s!"the row `{e}` is taken to be the same as another row parameter: what the function does with them makes them one", inFn := some owner.name } : Syntax.Said)
        rowsSeen := k :: rowsSeen
      | .fn _ _ effs _ _ =>
        throwThe Syntax.Said ({ msg := s!"the row `{e}` is whatever the caller chooses, and what is written needs it to hold {showEffs effs}", inFn := some owner.name } : Syntax.Said)
      | _ => pure ()
  -- An implementation for another name of a type, `impl T for Option<A>`,
  -- is one for the type with some of its arguments fixed: a type it is asked
  -- of has those.
  let mut undecided : List Nat := []
  for round in [0, 1] do
    -- A trait asked of a type that nothing in the group decided, even
    -- once the implementations the others fit have said what they do,
    -- where one of the trait's implementations is the one to fall back
    -- on: the type is that implementation's, or another of the trait's
    -- that has every other trait asked of the type. (`[a, b]` is an array
    -- where nothing says it is one of exactly two.)
    if round == 1 then
      -- (First the arguments a decided type's one implementation gives its
      -- trait are those asked for, which may decide another type: an array
      -- of exactly two arrays says what the two are. As deep as written.)
      for _ in List.range 8 do
        for b in pending do
          let (self, wanted) ← subjectOfKey b.trait b.ty
          if wanted.isEmpty then continue
          let found ← match ← find self with
            | .con h args => pure (some (h.implHead, args))
            | _ => pure none
          if let some (h, args) := found then
            let mine ← implsOfHead b.trait.head h
            if let [im] := mine then
              let at_ ← implAt im args
              for (given, want) in im.targs.zip wanted do
                try unify want (← fixedAt at_ given) catch _ => pure ()
      for b in pending do
        let (self, _) ← subjectOfKey b.trait b.ty
        if let .var v ← find self then
          let mine ← implsOfBase b.trait.head
          let (first, others) := mine.partition fun im => im.pvars.any (·.1 == Syntax.fallbackMark)
          if first.isEmpty then continue
          -- (The other traits asked of the same type.)
          let mut asked : List String := []
          for other in pending do
            let (theirs, _) ← subjectOfKey other.trait other.ty
            if let .var w ← find theirs then
              if w == v && other.trait != Syntax.destroyKey
                  && other.trait.trait != b.trait.trait then
                asked := other.trait.base :: asked
          let st ← get
          let byBase := st.implsByBase
          let impls := st.impls
          let fitsAll := fun (head : Traits.Head) => asked.all fun tr =>
            -- (A trait no one declares has no implementation: what asks it is
            -- refused where it is met.)
            ((st.head? tr).map fun h => (byBase.getD h #[]).any fun i => (impls[i]?.map (·.head)) == some head).getD false
          match (first ++ others).find? (fun im => fitsAll im.head) with
          | some { head := .named n, params, .. } => unify self (.con (← headOf n) (← params.mapM fun _ => freshTy))
          | _ => pure ()
    for (b, at_) in pending.toList.zipIdx do
      -- (The second time, those whose type was not decided the first.)
      if round == 1 && !undecided.contains at_ then continue
      if round == 0 then
        if let .var _ ← find (← subjectOfKey b.trait b.ty).1 then undecided := at_ :: undecided
      let goal ← zonk b.ty
      let fitting := (← get).patterned
      let named ← match goal with
        | .con h args => pure (some (h.implHead, args))
        | .tuple _ => headFor b.trait.head goal
        | _ => pure (if fitting then goal.head else none)
      if let some (h, args) := named then
        -- (Where the type has several implementations of the trait, the one
        -- chosen makes the arguments fit when it is chosen.)
        let several ← severalFor b.trait.head (some h)
        for im in ← implsOfHead b.trait.head h do
          if im.trait == b.trait && !several then
            -- (The implementation's own type parameters are this type's
            -- arguments here, not what another use of it made them.)
            let at_ ← implAt im args
            for (j, want) in im.fixed do
              if let some got := args[j]? then
                let want ← fixedAt at_ want
                -- (A type made of the function's own type parameters may
                -- have the trait by what the function assumes, not by this.)
                if Ty.hasRigid got then
                  try unify want got catch _ => pure ()
                else
                try unify want got
                catch _ =>
                  let fits ← zonk want
                  let whole ← match goal with
                    | .tuple _ => pure (some (Ty.tuple (args.set j fits)))
                    | .con .. => do pure (some (.con (← headOfImpl h) (args.set j fits)))
                    -- (A callable's or a reference's, not made of a name.)
                    | _ => pure none
                  let why ← match whole with
                    | some whole => pure s!"`{b.trait}` is implemented for `{showTy (← zonkShown whole)}`, not for `{showTy (← zonkShown goal)}`"
                    | none => pure s!"`{b.trait}` is not implemented for `{showTy (← zonkShown goal)}`: its implementation for such a type asks `{showTy (← zonkShown fits)}` where it has `{showTy (← zonkShown got)}`"
                  throwThe Syntax.Said ((whyAt b.pos why).ofFn b.owner.name)
            -- What the implementation's conditions say of a type left to
            -- another trait's implementations is asked of the arguments.
            for (j, asked, name, said, cargs) in im.equal do
              if let some subject := args[j]? then
                let subject := if cargs.isEmpty then subject else Ty.tuple (subject :: cargs.map (subst at_ [] []))
                let use := (asked, subject, name, ← implSubst im at_ said, b.owner, b.pos)
                modify fun s => { s with assocUses := s.assocUses.push use }
            for (whole, asked, name, said) in im.extraEqual do
              let use := (asked, subst at_ [] [] whole, name, ← implSubst im at_ said, b.owner, b.pos)
              modify fun s => { s with assocUses := s.assocUses.push use }
  -- A trait with arguments is asked of a type together with them: from here
  -- on it is the trait at those arguments, asked of the type.
  timedM "bounds: settle" settleAssocs
  -- (What an implementation found only now performs is passed on.)
  let mut keepRows : List Nat := []
  for (_, dt) in defs do
    keepRows := keepRows ++ freeRows (← zonk dt)
  settleRows (some fun _ => true) true (some keepRows)
  let mut keyed : List (Syntax.TraitKey × Syntax.TraitKey × List Ty) := []
  let mut split : Array Bound := #[]
  for b in pending do
    let (self, args) ← subjectOfKey b.trait b.ty
    -- (Where a type has several implementations of the trait, which one
    -- is chosen by fitting, arguments or none.)
    let several ← do
      pure ((← get).patterned && (← severalFor b.trait.head ((← headFor b.trait.head (← find self)).map (·.1))))
    if args.isEmpty && !several then split := split.push b
    else
      let key ← tryKeep (implKey b.trait.head self args) fun e =>
        throwThe Syntax.Said ((e.at b.pos).ofFn b.owner.name)
      unless keyed.any (·.1 == key) do keyed := (key, b.trait, args) :: keyed
      split := split.push { b with trait := key, ty := self, args := args }
  pending := split
  -- (The numbers an implementation's conditions on types made from its type
  -- parameters are known by in its functions, before what those need is
  -- looked for.)
  for d in decls do
    if let some (im, _) := d.impl then
      let own := im.pvars.map fun (p, id) => (id, Ty.rigid (.param p d.fn))
      for (tr, cargs, subject) in im.extra do
        let t := subst own [] [] subject
        if (← keyOf t).isNone then
          let key ← if cargs.isEmpty then plainKey tr.name else traitKey tr.name (cargs.map (subst own [] []))
          let _ ← conditionKey d.fn key t
  -- What the group's functions need of the types they are generic in.
  let mut leafs : Array (Syntax.TraitKey × Nat × Ty) := #[]
  -- (Those of a type whose head is known first: what their implementations
  -- say may decide what the others are of, `F: Into<S>` the `S` of a block
  -- named in place of a function that needs `S: Col`.)
  let mut known : Array (Option Bound) := #[]
  let mut unknown : Array (Option Bound) := #[]
  for b in pending do
    match ← find b.ty with
    | .var _ => unknown := unknown.push b
    | _ => known := known.push b
  -- (Bounds of a receiver found to be read through its reference: of what
  -- it points to, `dotOwnInstead`.)
  for b in known ++ #[none] ++ unknown do
    -- (Between: what those of known types decided of receivers.)
    let some b := b | checkLateReceivers; continue
    -- (Of a whole number's type not decided yet: met in the rounds, once
    -- it is; such a type is never one the function is generic in.)
    let mut vars := (← zonk b.ty).vars
    for a in b.args ++ (b.trait.args.flatMap keyIds).map Ty.var do vars := vars ++ (← zonk a).vars
    if ← vars.anyM fun v => intLitVar (.var v) then continue
    let b ← rekey b
    -- (How to destroy a type that nothing decides is not asked for.)
    let patterned := (← get).patterned
    let leavesOf := fun (ty : Ty) => (if patterned && b.trait != Syntax.destroyKey then leavesFitting b.pos b.trait ty b.args b.owner
        else (·.map fun (tr, k, t) => (tr, k, t, [])) <$> leaves b.pos b.trait ty : M _)
    let ls ← tryKeep (timedM "bounds: leaves" (leavesOf b.ty)) fun e =>
      if b.trait == Syntax.destroyKey then pure [] else do
        dotOwnInstead b.call b.trait b.ty e
        throwThe Syntax.Said (e.ofFn b.owner.name)
    for (tr, k, t, args) in ls do
      -- (One at arguments, `S: Get<Value>` that a condition comes down to,
      -- is said with them in the function's type, as one written is.)
      unless args.isEmpty || keyed.any (·.1 == tr) do keyed := (tr, ← plainKey tr.base, args) :: keyed
      unless leafs.any (fun x => x.1 == tr && x.2.1 == k) do leafs := leafs.push (tr, k, t)
  -- What a type parameter's trait says it performs stays a row of its own:
  -- that it is among what a function performs goes with the function's type,
  -- and is seen to where the function is used.
  let mut heldIncl : List (Ty × Ty) := []
  unless decls.isEmpty do
    let held ← assocTails
    let given ← paramTails
    let mut rest : Array (Row × Row × Syntax.Said) := #[]
    -- (The rests of rows nothing but these inclusions decides: not a
    -- parameter's, not in a type of the group's functions, no callee's
    -- rest, and where any of them is performed only one row parameter of
    -- the function is, `e: EffectRow`: not a row a trait leaves to an
    -- implementation, which a callable handed to another function may be
    -- performed under.)
    let mut flat : List (Row × Row) := []
    for (callee, amb, _) in (← get).rowIncl do
      flat := flat ++ [(← flattenRow callee, ← flattenRow amb)]
    let mut typed : List Nat := []
    for (_, t) in (← get).group do typed := typed ++ freeRows (← zonk t)
    let lone := fun (ρ e : Nat) => (given.lookup e).isSome && !held.contains ρ && !typed.contains ρ &&
      flat.all fun (c, a) => c.tail != some ρ && (a.tail != some ρ || c.tail == some e)
    for (callee, amb, what) in (← get).rowIncl do
      let c ← flattenRow callee
      if c.tail.any held.contains then
        let cap ← freshCap
        let a ← flattenRow amb
        -- (Its rest that of where it is performed: nothing more to ask,
        -- its named effects passed on already.)
        if a.tail == c.tail then continue
        -- (Where it is performed has a rest that only this decides: a
        -- callable's that is made and never called, `let c = { while({ ..
        -- }) { k() } }`. That rest is then what is performed there, and no
        -- more: nothing is asked of the function's row, and so of its
        -- callers, for what such a callable alone handles.)
        if let (some ρa, some e) := (a.tail, c.tail) then
          if lone ρa e then
            modify fun s => { s with rows := s.rows.set! ρa (some ⟨[], some e⟩) }
            continue
        -- Where it is performed has to be able to have it: a row written
        -- without it, or as another parameter's alone, cannot.
        -- (A row written closed is kept to where the function is used: it
        -- is then for types whose implementations perform nothing more,
        -- which is how `impl Iterator` for what wraps a generator says it.)
        if let some e := c.tail.bind fun ρ => given.lookup ρ then
          if a.tail.isNone || a.tail.any held.contains then
            throwThe Syntax.Said (what.map (· ++ s!" performs the row `{e}`, which is whatever the caller chooses, and the row written here does not have it: write it after `|`, with any other after a comma"))
        if a.tail.any held.contains then
          throwThe Syntax.Said (what.map (· ++ s!" performs what the implementation for a type parameter says it does, and the row written here has another's alone: write each after `|`, as `| <A as Trait>::Effects, <B as Trait>::Effects`"))
        heldIncl := heldIncl ++ [(Ty.func [] .unit c cap, Ty.func [] .unit a cap)]
      else rest := rest.push (callee, amb, what)
    modify fun s => { s with rowIncl := rest }
  modify fun s => { s with rowChecks := [] }
  let mut givensOf : List (FnName × Traits.Givens Syntax.TraitKey) := []
  -- Conditions of an implementation on a type made from its parameters,
  -- `(A, B): Apart`, by the function and the trait at its arguments: the
  -- type as written, and the number it is known by in the function.
  let mut compound : List (FnName × Syntax.TraitKey × TyKey × Ty) := []
  for d in decls do
    let (k, c, g) ← settleScheme decls defs instSites leafs heldIncl d keyed compound givensOf
    keyed := k
    compound := c
    givensOf := g
  let impls := (← get).impls
  let kimpls := (← get).kimpls
  let methodless : Std.HashSet String := (← get).traits.fold (init := {}) fun m t fns =>
    if fns.isEmpty && t.name != Syntax.destroyTrait then m.insert t.name else m
  let marker := fun (t : String) => methodless.contains t
  let mut table : List (Nat × List (Nat × Elab.DictE)) := []
  let record := fun (table : List (Nat × List (Nat × Elab.DictE))) (call : Nat) (ord : Nat) (d : Elab.DictE) =>
    match table.lookup call with
    | some ds => (call, ds ++ [(ord, d)]) :: table.filter (·.1 != call)
    | none => (call, [(ord, d)]) :: table
  -- (A bound of a type not all decided waits for the others: meeting them
  -- may decide it. In the last round, what is left is refused.)
  let mut waiting := pending.toList.zipIdx.map fun (b, i) => { b with ord := i }
  let mut round := 0
  -- (Rounds go on while one meets any: a type left to an implementation of
  -- a type left to another, as deep as it is written, is found one level a
  -- round. The last is the first that met none, or the hundredth.)
  let mut before := waiting.length + 1
  let mut last := false
  while !waiting.isEmpty do
   round := round + 1
   -- (Stuck: a trait's arguments not decided that are its type where a use
   -- does not say, `x + y` of `Add<R = Self>`, are that, and the rounds go
   -- on; if there are none, this is the last.)
   if !last && (waiting.length == before || round > 100) then
     let mut moved := false
     for b in waiting do
       if ← defaultTraitArgs b.trait b.ty b.args then moved := true
     -- (Then a whole number nothing said the type of: `decideIntLits`.)
     if !moved then
       moved ← decideIntLits waiting (meets := some fun key ty args => do
         if (← get).patterned then pure (← solveFitting [] 4000 key ty args).isSome
         else pure (Traits.solveIx (← get).kimpls [] 100000 key (← toSTy ty)).isSome)
     if moved && round <= 100 then
       before := waiting.length + 1
       settleAssocsAll
     else last := true
   before := waiting.length
   -- (What the bounds met so far said a type left to an implementation is.)
   if round > 1 then timedM "bounds: rounds settle" settleAssocsAll
   let now := waiting
   waiting := []
   for b in now do
    let givens := (givensOf.lookup b.owner).getD []
    -- (What is given how to destroy a value of a type may let one go, and
    -- giving it up cancels a computation it holds suspended: as where a
    -- value is let go, that computation's operations have to be ones that
    -- strand nothing.)
    if b.trait == Syntax.destroyKey then
      let copied := (copyParamsOf.lookup b.owner).getD []
      if let some eff ← strandedHeld [] b.ty (copied := copied) then
        throwThe Syntax.Said ((whyAt b.pos s!"a `{showTy (← zonk b.ty)}` may be let go by what is called here, and giving it up cancels the computation a resumption in it suspended (its cleanups and `drop`s run); but that computation performs `{eff}`, which is not handled where it would be given up. Resume it to its end, or give it up yourself where `{eff}` is handled (`close_generator`, `cancel`)").ofFn b.owner.name)
    -- (A need at arguments decided since, by a written bound, `T: Unlinks<?>`
    -- with `T: Unlinks<T>` written: that bound's, its key spelled again.)
    let b ← if b.args.isEmpty || givens.any (·.1 == b.trait) then pure b else do
      let again ← traitKey b.trait.head.name b.args
      match ← keyOf b.ty with
      | some k => pure (if givens.contains (again, k) then { b with trait := again } else b)
      | none => pure b
    -- (Of one keyed by the implementation for its type while what it is at
    -- was not decided, `Add<?3>` of `x + 1`: keyed again once it is.)
    let b ← timedM "bounds: rekey" (rekey b)
    -- What `Traits.coherent` asks of the assumptions.
    unless Traits.distinct givens do
      throwThe Syntax.Said ((whyAt b.pos s!"a bound is assumed twice; this is a compiler defect").ofFn b.owner.name)
    -- How a value is destroyed: a part of its type that nothing decides, and
    -- the function is not given, has nothing to destroy.
    let sty ← if b.trait == Syntax.destroyKey then do pure (destroyShape givens (← toSTy b.ty))
      else toSTy b.ty
    -- (A need of the trait of a type the implementation said has it: met by
    -- what it said.)
    -- (Spelled only where it is asked: most are met before.)
    let saidOf : M (Option (FnName × Syntax.TraitKey × TyKey × Ty)) := do
      if compound.isEmpty then return none
      let asked ← tyKey b.ty
      pure (compound.find? fun (owner, key, ty, _) =>
        owner == b.owner && key.trait == b.trait.trait && ty == asked)
    let solve := fun (trait : Syntax.TraitKey) (ty : Ty) (sty : Traits.STy) => do
      -- (As deep as a condition's conditions go: a list of sixteen, each
      -- apart from those after it, goes some hundreds deep.)
      if (← get).patterned && b.trait != Syntax.destroyKey then solveFitting givens 4000 trait ty b.args
      else
        -- (Of what a trait leaves to an implementation, not known here: the
        -- condition written of it.)
        let given ← (← projectedCondition trait ty).findSomeM? fun k => do
          pure ((Traits.findGiven trait k givens).map Traits.Dict.given)
        pure (given <|> Traits.solveIx kimpls givens 100000 trait sty)
    let solved ← match ← timedM "bounds: solve" (solve b.trait b.ty sty) with
      | some d => pure (some d)
      | none =>
        match ← saidOf with
        | some (_, key, _, cond) => solve key cond (← toSTy cond)
        | none =>
          -- (Asked of a whole number's type before it was decided, `x.insert(e, 10)`:
          -- keyed as the implementation for the type it was decided to be is.)
          if !(← zonk b.ty).ground then pure none else
          match ← (try (some <$> implKey b.trait.head b.ty b.args) catch _ => pure none) with
          | some key => if key == b.trait then pure none else solve key b.ty sty
          | none => pure none
    match solved with
    | some d => table := record table b.call b.ord (← timedM "bounds: dict" (toDictEShared impls marker d))
    | none =>
      -- (How a value of a type nothing here decides is destroyed: as one
      -- with nothing to destroy, as a part nothing decides is. Its place
      -- among what the call is given is kept: the callee takes one there.)
      if b.trait == Syntax.destroyKey then
        -- (A callable's is its own, given where it is given up.)
        let callable ← match ← find b.ty with
          | .fn .. => pure true
          | _ => pure false
        unless callable do
          if let some d := Traits.solveIx kimpls givens 100000 b.trait (.con .reference []) then
            table := record table b.call b.ord (← toDictEShared impls marker d)
        continue
      -- (Or what it is at: `Add<(?1, ?2)>` of `1 + (2, 3)`.)
      let mut decided := (← zonk b.ty).ground
      for a in b.args ++ (b.trait.args.flatMap keyIds).map Ty.var do
        decided := decided && (← zonk a).ground
      if !last && !decided then
        waiting := waiting ++ [b]
        continue
      -- (A dot call of a trait's function, of a value whose type does not
      -- implement the trait but has a function of the name of its own:
      -- refused, saying so.)
      dotOwnInstead b.call b.trait b.ty (whyAt b.pos s!"`{b.trait}` is not implemented")
      -- (Said with the conditions that come down to what is missing, as of
      -- a bound met before the rounds: `which `Show` of `Maybe<..>` needs`.)
      if (← get).patterned && b.trait != Syntax.destroyKey then
        let _ ← tryKeep (leavesFitting b.pos b.trait b.ty b.args b.owner) fun e => throwThe Syntax.Said (e.ofFn b.owner.name)
      let ls ← tryKeep (leaves b.pos b.trait b.ty) fun e => throwThe Syntax.Said (e.ofFn b.owner.name)
      for (tr, k, t) in ls do
        unless givens.contains (tr, k) do
          let named := match t with
            | .rigid r => some r.shown
            | .con n [] => some (bareName n.name)
            | _ => none
          match named with
          | some n =>
            let hint := if (decls.find? (·.fn == b.owner)).any (·.impl.isSome) then
              s!": add `where {bareName n}: {tr}` to the implementation" else ""
            throwThe Syntax.Said ((whyAt b.pos s!"`{bareName n}` is not known to implement `{tr}`{hint}").ofFn b.owner.name)
          | _ =>
            throwThe Syntax.Said ((whyAt b.pos s!"`{tr}` is needed of a type that nothing here decides").ofFn b.owner.name)
      let shownArgs ← b.args.mapM fun a => do pure (showTy (← zonk a))
      let at_ := if shownArgs.isEmpty then "" else s!" at {", ".intercalate shownArgs}"
      throwThe Syntax.Said ((whyAt b.pos s!"no implementation of `{b.trait}` was found for `{showTy (← zonk b.ty)}`{at_}; this is a compiler defect").ofFn b.owner.name)
  -- (Each whole number nothing decided the type of: `i32`, and made that.)
  settleIntLits
  -- (And the types of the places of each function as its uses see them:
  -- a whole number's among them decided, not one its callers decide.)
  for d in decls do
    if let some sc := (← get).fns[d.fn]? then
      let sites ← sc.sites.mapM zonk
      modify fun s => { s with fns := s.fns.insert d.fn { sc with sites } }
  -- A use of one of the group's functions inside the group passes on what the
  -- function it is in was given.
  for u in uses do
    let theirs := (givensOf.lookup u.callee).getD []
    unless theirs.isEmpty do
      if u.call == 0 then
        throwThe Syntax.Said ((whyAt u.pos s!"`{u.callee}` needs a trait of a type it is used at, so it is called where it is named: write a block that calls it").ofFn u.owner.name)
      let mine := (givensOf.lookup u.owner).getD []
      for g in theirs do
        match mine.idxOf? g with
        | some i => table := record table u.call (pending.size + i) (.param i)
        | none =>
          throwThe Syntax.Said ((whyAt u.pos s!"`{u.callee}` needs `{g.1}` of a type that `{u.owner}` is not given").ofFn u.owner.name)
  let sorted := table.map fun (call, ds) => (call, ((ds.toArray.qsort (·.1 < ·.1)).map (·.2)).toList)
  modify fun s => { s with dictTable := s.dictTable ++ sorted.toArray, solvedFit := {}, leavesFit := {} }

end Glorious.Check
