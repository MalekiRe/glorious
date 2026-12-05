module

public import Glorious.Check.Group
public import Glorious.Check.Job
public import Glorious.Elab.Specialize

public section

namespace Glorious.Check

open Syntax

/-- What checks of a program keep for the next (`Jobs`): the checker's state
after each unit whole, a job of the unit whose own input is everything it
was made from, in order (the units before it and its items). What each of
its jobs added is kept besides (`Deltas`). -/
abbrev Kept := Jobs.Table St

/-- The states one check made, each with its job. -/
abbrev KeptMade := List (UInt64 × Jobs.Kept St)

/-- The state the job `id` kept, made from `own`. -/
def Kept.state? (kept : Kept) (id own : UInt64) : Option St :=
  (kept.find? id own fun _ => none).map (·.out)

/-- A state made, as the job `id` made from `own`. -/
def keptAs (id own : UInt64) (st : St) : UInt64 × Jobs.Kept St := (id, { own, hash := own, out := st })

/-- A state to keep, without the bodies of the functions: those are the
program's as it is now, which `adopt` keeps. -/
def noBodies (st : St) : St := { st with body := {}, fnBodies := {} }

/-- A group of functions, as what its check is made from. -/
def groupKey (key : UInt64) (group : List FnDecl) : UInt64 :=
  group.foldl (fun h d => mixHash h (hash (d.name, d.params, d.annots, d.ret, d.body, d.bounds))) key

/-- A state kept from an earlier check, with the functions of the
implementations declared after the first `before` replaced by `written`
(each implementation's trait and functions, in the order written), where
those line up: none where they do not. -/
def withImplBodies (st : St) (before : Nat) (written : List (Syntax.TraitKey × List Item)) : Option St :=
  let given := st.impls.toList.drop before
  if written.length ≤ given.length && (written.zip given).all (fun (w, im) =>
      w.1.base == im.trait.base && w.1.nth == im.trait.nth && w.1.args == im.trait.args) then
    let replaced : List ImplDecl := given.zipIdx.map fun (im, k) =>
      match written[k]? with
      | some w => { im with methods := w.2 }
      | none => im
    some { st with impls := ((st.impls.toList.take before) ++ replaced).toArray }
  else none

/-- Take a state kept from an earlier compile as this one's, but for what is
this program's: what the resolver said of its modules (the dot calls'
alternatives and the rest), and whether its own items are checked. -/
def adopt (st : St) : M Unit := do
  let now ← get
  set { st with modules := now.modules, ownItems := now.ownItems, fnBodies := now.fnBodies }

/-- The functions an implementation gives, as functions to check. -/
def implFnDecls (im : ImplDecl) : M (List FnDecl) := do
  let mut out : List FnDecl := []
  for item in im.methods do
    if let .fn m written annots ret clauses := item then
      if let some sig := (((← get).head? m).bind ((← get).methods[·]?)) then
        -- (Its type parameters: the head's arguments, and then those that
        -- are only inside one, or among the trait's own; and the lifetimes
        -- it writes of its own, `fn at<'a>(..)`.)
        let inner := (im.pvars.map (·.1)).filter (!im.params.contains ·)
        let lifetimes := written.filter (·.kind == .life)
        -- (How often its functions use a value of a type parameter, where the
        -- implementation says it.)
        let uses := im.uses.map fun (p, lo, hi) =>
          ({ subject := p, trait := "Use", quantity := some (lo, hi), kind := .use } : Syntax.Bound)
        -- (And of the trait's function's own, what the trait says.)
        let uses := uses ++ sig.uses.map fun (p, lo, hi) =>
          ({ subject := p, trait := "Use", quantity := some (lo, hi), kind := .use } : Syntax.Bound)
        let name := Syntax.implFnName im.trait.spelled im.head m
        let fn ← fnName name
        -- (Its body, where the declaration has none: by its name.)
        let kept := (← get).fnBodies[fn]?
        let body := if clauses.roots.isEmpty then kept.getD {} else clauses
        out := out ++ [{ name, fn,
                         params := (im.params ++ inner ++ sig.mparams.map (·.1)).map (fun n =>
                           { name := n, kind := ((im.typeParams.find? (·.name == n)).map (·.kind)).getD .type }) ++ lifetimes, annots,
                         ret, body, impl := some (im, sig), bounds := uses }]
  pure out

/-- Each `let` of the group that is a place (`St.placedLets`), and each name
a clause binds that is one, said for the elaborator to make it a cell
(`St.adjust`, `Elab.promote`): what is checked already, not checked
again. -/
def placeLets (decls : List FnDecl) : M Unit := do
  let s ← get
  let lets := s.placedLets.toList.filter fun p => decls.any (·.fn == p.1)
  -- (A name a clause binds: kept in a variable where the clause starts,
  -- `Elab.heldFirst`.)
  let params := (s.placedNames.toList.filter fun (owner, _, id) =>
      decls.any (·.fn == owner) && !s.placedLetIds.contains id).map (fun (owner, x, _) => (owner, 0, 0, x))
  let mine := lets ++ params.eraseDups
  if mine.isEmpty then return
  let ds := mine.map fun (owner, l, c, x) => Elab.Adjust.place owner l c x
  modify fun s => { s with adjust := s.adjust ++ ds }

/-- Check a group: what can be known only once types are is written where
it is found (`Elab.Adjust`), and written in the bodies later checks
follow (`placeLets`). Nothing is checked again. -/
def checkWritten (decls : List FnDecl) : M Unit := do
  -- (Refused, said from the state the group began from: what it had
  -- recorded is not another's to meet.)
  tryKeep (do checkGroup decls; placeLets decls) fun e => throwThe Syntax.Said e

/-- `x`, or its refusal: what it did kept, the state not put
back (which would hold it twice, and copy what it changes). -/
def attempt {α : Type} (x : M α) : M (Except Syntax.Said α) := fun s =>
  match x s with
  | .ok a s => .ok (.ok a) s
  | .error e s => .ok (.error e) s

/-- A group checked; where only what can be found of a program is asked
(`St.lenient`), one that is refused is let be. -/
def checkMaybe (decls : List FnDecl) : M Unit := do
  if (← get).lenient then
    tryCatchThe Syntax.Said (checkWritten decls) fun e => do
      modify fun s => { s with refusals := s.refusals.push (none, e) }
  else checkWritten decls

/-- How far apart the ids of jobs checked at once start. -/
def runGap : Nat := 1 <<< 28

/-- The state the `j`-th of jobs checked at once is checked from, its ids
numbered from a place of its own: the `j`-th from `j` gaps on. -/
def jumpedFor (s : St) (j : Nat) (gap : Nat := runGap) : St :=
  if j == 0 then s else
  let at_ := fun (n : Nat) => n + j * gap
  { s with
    tys := s.tys.jumpTo (at_ s.tys.size), rows := s.rows.jumpTo (at_ s.rows.size)
    caps := s.caps.jumpTo (at_ s.caps.size), capOut := s.capOut.jumpTo (at_ s.caps.size)
    capEdges := s.capEdges.jumpTo (at_ s.capEdges.size)
    capEdgeNames := s.capEdgeNames.jumpTo (at_ s.capEdges.size)
    loans := s.loans.jumpTo (at_ s.loans.size), rigidKeys := s.rigidKeys.jumpTo (at_ s.rigidKeys.size)
    brands := at_ s.brands, dropAsked := at_ s.dropAsked }

/-- Did the `j`-th job stay below where the next one's ids start? -/
def stayedBelow (s from_ : St) (j : Nat) (gap : Nat := runGap) : Bool :=
  let below := fun (now start : Nat) => now ≤ start + (j + 1) * gap
  below s.tys.size from_.tys.size && below s.rows.size from_.rows.size
    && below s.caps.size from_.caps.size && below s.capEdges.size from_.capEdges.size
    && below s.loans.size from_.loans.size && below s.rigidKeys.size from_.rigidKeys.size
    && below s.brands from_.brands && below s.dropAsked from_.dropAsked

/-- The captures of a type, in the order it has them, with those of what a
callable performs. -/
partial def capsOf : Ty → List Nat
  | .ref how t c => capsOf how ++ capsOf t ++ [c]
  | .fn ps r effs _ c => ps.flatMap capsOf ++ capsOf r ++ effs.flatMap (·.2.flatMap capsOf) ++ [c]
  | .con _ args | .tuple args => args.flatMap capsOf
  | .var _ | .rigid _ => []

/-- What a lifetime or callable of a function's type holds in the end, as
callers see it (`Shape`): a lifetime of the type, by its place among the
type's; a value of a type with variables; a borrow made while it runs; a
label; what has to be used once or used; a variable it reads or writes. -/
inductive Held where
  | life (k : Nat)
  | ty (t : Ty)
  | inner | brand | once | must
  | touch (write : Bool)

/-- Whether two types look alike to callers, as `showTy` writes them: their
variables any, what callables perform in any order, captures not part of it. -/
partial def Ty.alike : Ty → Ty → Bool
  | .var _, .var _ => true
  | .rigid a, .rigid b => a.shown == b.shown
  | .con n as, .con m bs => n == m && as.length == bs.length && (as.zip bs).all fun (a, b) => a.alike b
  | .tuple as, .tuple bs => as.length == bs.length && (as.zip bs).all fun (a, b) => a.alike b
  | .fn ps r effs _ _, .fn qs s effs' _ _ =>
    ps.length == qs.length && (ps.zip qs).all (fun (a, b) => a.alike b) && r.alike s
      && effs.length == effs'.length
      && effs.all fun (e, as) => effs'.any fun (e', bs) =>
        e == e' && as.length == bs.length && (as.zip bs).all fun (a, b) => a.alike b
  | .ref how t _, .ref how' t' _ =>
    let kind := fun (h : Ty) => match h with
      | .con (.uniqH _) [] => 0
      | .con (.lifeH _) [] => 1
      | _ => 2
    kind how == kind how' && (kind how == 1 || t.alike t')
  | _, _ => false

instance : BEq Held where
  beq
    | .life a, .life b => a == b
    | .ty a, .ty b => a.alike b
    | .inner, .inner | .brand, .brand | .once, .once | .must, .must => true
    | .touch a, .touch b => a == b
    | _, _ => false

/-- A function's type as callers see it: the type; the traits its bounds ask,
in order of name; how many types it uses more than once, lets go of unused
and calls while holding what has to be used; and for each capture of the
type, what it holds in the end, through captures the type does not have.
The same of a signature and of the body it says, whichever variables each
was given. A borrow a callable makes while it runs (`inner`) is the
function's own, and not a caller's to see where it performs nothing: then
none can be held across a suspension. -/
structure Shape where
  ty : Ty
  bounds : List String
  counts : List Nat
  held : List (List Held)

def shapeOf (s : Scheme) : Shape :=
  let caps := capsOf s.ty
  let place := fun (c : Nat) => caps.idxOf? c
  let quiet := match s.ty with
    | .fn _ _ effs tail _ => effs.isEmpty && tail.isNone
    | _ => false
  let rec holds (fuel : Nat) (seen : List Nat) (c : Nat) : List Held :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      (s.edges.filter (·.1 == c)).flatMap fun (_, w) => match w with
        | .ty (.ref (.con (.lifeH _) []) (.tuple []) c') => match place c' with
          | some k => [.life k]
          | none => if seen.contains c' then [] else holds fuel (c' :: seen) c'
        -- (A value held whose type is a reference with a lifetime of the
        -- type's own: as that lifetime held, which is what a signature says
        -- of a borrow of what it is given.)
        -- (Of a lifetime the type does not have, what that one holds: a
        -- borrow made in the body, of what the type's lifetimes borrow.)
        | .ty t => match capsOf t with
          -- (A value of a type with no variable and no lifetime holds
          -- nothing of the caller's: an `i64` a callable keeps.)
          | [] => if (freeTys t).isEmpty then [] else [.ty t]
          | cs => if cs.all (fun c' => (place c').isSome) then cs.filterMap fun c' => (place c').map .life
            else cs.flatMap fun c' => match place c' with
              | some k => [.life k]
              | none => if seen.contains c' then [] else holds fuel (c' :: seen) c'
        | .inner _ => if quiet then [] else [.inner]
        | .brand _ => [.brand]
        | .once => [.once]
        | .must => [.must]
        -- (That it is a borrow, not a value: what it is a borrow of says it.)
        | .loan _ => []
        | .touch _ w => [.touch w]
  { ty := s.ty, bounds := (s.bounds.map (·.1)).mergeSort (· ≤ ·)
    counts := [s.dups.length, s.drops.length, s.stays.length]
    held := caps.map fun c => (holds 32 [c] c).foldl (fun acc h => if acc.contains h then acc else acc ++ [h]) [] }

/-- Whether what a function's body was found to need of its callers is no
more than its signature says (`shapeOf` each): the same type; of the
traits it asks, those the signature asks; as many types to use more than
once, to let go and to come back, or fewer; and of what each of its
lifetimes and callables holds, what the signature says or less. So callers
checked with the signature are checked with all the body needs. -/
def schemeWithin (body sig : Scheme) : Bool :=
  -- (What holds a reference holds what it is to holds, as Rust's implied
  -- bounds have it: `&'a mut Q<'w>` held, `'w` is.)
  let caps := capsOf sig.ty
  let rec implied : Ty → List (Nat × List Nat)
    | .ref how t c => (c, capsOf t) :: implied how ++ implied t
    | .fn ps r _ _ _ => ps.flatMap implied ++ implied r
    | .con _ args | .tuple args => args.flatMap implied
    | .var _ | .rigid _ => []
  let within : List (Nat × List Nat) := (implied sig.ty).filterMap fun (c, inner) =>
    (caps.idxOf? c).map fun k => (k, inner.filterMap fun c' => caps.idxOf? c')
  let close := fun (h : List Held) => h ++ h.flatMap fun
    | .life k => ((within.lookup k).getD []).map .life
    | _ => []
  let b := shapeOf body
  let s := shapeOf sig
  -- (The traits asked are the signature's, in its order: a caller gives a
  -- dictionary for each, where the signature says.)
  b.ty.alike s.ty && b.bounds.all s.bounds.contains && body.bounds.map (·.1) == sig.bounds.map (·.1)
    && (b.counts.zip s.counts).all (fun (x, y) => x ≤ y) && b.held.length == s.held.length
    -- (A lifetime is any place the signature has it: `'a` twice.)
    && ((b.held.zip s.held).zipIdx).all fun ((h, h'), i) =>
      let same := caps.zipIdx.filterMap fun (c, j) => if caps[i]? == some c then some (Held.life j) else none
      h.all (close (.life i :: same ++ h')).contains

/-- A function's type with what calls of a label it is given give left out:
a jump gives nothing back, and whatever is wanted where it is made. -/
def withoutLabelResults (d : FnDecl) (s : Scheme) : Scheme :=
  let labels := d.annots.zipIdx.filterMap fun
    | (some (.name f []), i) => if d.bounds.any (fun b => b.kind == .label && b.subject == f) then some i else none
    | _ => none
  if labels.isEmpty then s else
  match s.ty with
  | .fn ps r effs tail cap =>
    { s with ty := .fn (ps.zipIdx.map fun (p, i) => match p with
        | .fn qs _ es t c => if labels.contains i then .fn qs .unit es t c else p
        | p => p) r effs tail cap }
  | _ => s

/-- What a body needs that its signature does not say, as an error: what to
write (`schemeWithin`). -/
def beyondSignature (name : String) (sig body : Scheme) : String :=
  let traits := body.bounds.filterMap fun (tr, _) =>
    if (body.bounds.filter (·.1 == tr)).length > (sig.bounds.filter (·.1 == tr)).length then some tr else none
  let what :=
    if !body.ty.alike sig.ty then s!"its body is found to have the type `{showTy body.ty}`, and its signature says `{showTy sig.ty}`"
    else if !traits.isEmpty then
      s!"its body asks {", ".intercalate (traits.eraseDups.map (s!"`{·}`"))} of a type its signature says nothing of: write it after `where`"
    else if body.dups.length > sig.dups.length then
      "its body uses something it is given more than once, which its signature does not say: write `T: Use<[0, *]>` of its type parameter"
    else if body.drops.length > sig.drops.length then
      "its body lets go of something it is given unused, which its signature does not say: write `T: Use<[0, 1]>` of its type parameter"
    else if body.stays.length > sig.stays.length then
      "its body calls a callable it is given while it holds what has to be used: write `F: Returns` of its type parameter"
    else "what it gives back borrows or holds what its signature does not say: write its lifetimes"
  s!"in `{Syntax.shownFnName name}`: {what}"

/-- A type with its variables and captures numbered (to see where two differ). -/
partial def showTyCaps : Ty → String
  | .var id => s!"?{id}"
  | .rigid r => r.written.spell
  | .con n args => if args.isEmpty then n.name else s!"{n}<{", ".intercalate (args.map showTyCaps)}>"
  | .tuple args => s!"({", ".intercalate (args.map showTyCaps)})"
  | .fn ps r _ _ cap => s!"fn^{cap}({", ".intercalate (ps.map showTyCaps)}) -> {showTyCaps r}"
  | .ref how t cap => s!"&^{cap}[{showTyCaps how}] {showTyCaps t}"

/-- What a scheme holds callers to, written out (to see where two differ). -/
def schemeDetail (s : Scheme) : String :=
  let dups := s.dups.map fun (t, w) => (showTy t, w)
  let drops := s.drops.map fun (t, w) => (showTy t, w)
  let what := fun (c : Captured) => match c with
    | .brand b => s!"brand {b}"
    | .ty t => s!"ty {showTy t}"
    | .once => "once"
    | .must => "must"
    | .loan l => s!"loan {l}"
    | .touch b w => s!"touch {b} {w}"
    | .inner l => s!"inner {l}"
  s!"bounds {s.bounds.map fun (tr, t) => (tr, showTy t)} dups {dups} drops {drops} edges {s.edges.map fun (c, w) => (c, what w)} cvars {s.cvars} tvars {s.tvars} ty {showTyCaps s.ty}"

/-- Groups each a job of its own, all from the state the signatures left, its
ids from a place of its own (`jumpedFor`, where `jump`): each run as soon as
the jobs of the groups it calls (`callees`, by place) are done, since what
it counts of the uses of a value given to one of them follows into their
bodies and reads which of their calls certainly come back (`St.sure`). What
each added (`jobOut`) is put on in their order (`putOut`); one that numbered
past its room is checked again after them. -/
def checkJobs {α β : Type} (groups : List α) (callees : List (List Nat))
    (one : α → M (Array β)) (carry : Nat → St → St → St) (jump : Bool := true) :
    M (Array β) := do
  match groups with
  | [] => return #[]
  | [g] => return ← timedM "job: group" (one g)
  | _ => pure ()
  -- (When `jump` is set, groups can be scheduled in topological waves and
  -- batched into at most 16 parallel chunks per wave, matching `runsOf`. Each
  -- chunk runs its groups sequentially in place on a unique `St`, avoiding
  -- thousands of cold copies of `start`'s maps/arrays and thousands of
  -- `jobOut`/`putOut` merges; merging each wave before the next also gives
  -- subsequent waves all callee `fnCalls`/`typeParams`/`sure` automatically.)
  if jump then
    let flat := callees.all List.isEmpty
    let waves : Array (Array α) :=
      if flat then #[groups.toArray]
      else Id.run do
        let gArr := groups.toArray
        let mut levelOf : Array Nat := Array.mkEmpty gArr.size
        let mut maxLv : Nat := 0
        for (mine, p) in callees.zipIdx do
          let lv := mine.foldl (fun acc j => if j < p then max acc ((levelOf[j]?).getD 0 + 1) else acc) 0
          levelOf := levelOf.push lv
          if lv > maxLv then maxLv := lv
        let mut buckets : Array (Array α) := Array.replicate (maxLv + 1) #[]
        for (g, i) in gArr.zipIdx do
          let lv := (levelOf[i]?).getD 0
          buckets := buckets.modify lv (·.push g)
        pure buckets
    let mut made := #[]
    for wave in waves do
      if wave.isEmpty then continue
      -- (Already-batched flat inputs from `checkEach` keep their chunks;
      -- otherwise split each wave into at most 16 round-robin chunks.)
      let batches : Array (Array α) :=
        if flat && wave.size ≤ 16 then wave.map fun g => #[g]
        else
          let n := min 16 (wave.size / 4 + 1)
          if n ≤ 1 then #[wave]
          else Id.run do
            let mut bs : Array (Array α) := Array.replicate n #[]
            for (g, i) in wave.zipIdx do
              bs := bs.modify (i % n) (·.push g)
            pure (bs.filter (!·.isEmpty))
      if batches.size == 1 then
        for g in wave do
          let mine ← timedM "job: group" (one g)
          made := made ++ mine
      else
        let start ← get
        let mut tasks : Array (Task (Except Syntax.Said (Array β × St))) := Array.mkEmpty batches.size
        for (batch, b) in batches.zipIdx do
          let from_ := jumpedFor start (b + 1)
          let task := Task.spawn (prio := .dedicated) fun _ =>
            Trace.timed "job: group" fun _ =>
              (batch.foldlM (fun acc g => do pure (acc ++ (← one g))) #[]).runE from_
          tasks := tasks.push task
        for (batch, b) in batches.zipIdx do
          let here ← modifyGet fun s => (s, {})
          let got := Trace.timed "job: wait" fun _ => (tasks[b]?).map Task.get
          let put := match got with
            | some (.ok (mine, after)) =>
              if stayedBelow after start (b + 1) then
                some (mine, Trace.timed "job: put on" fun _ => putOut here (jobOut start after))
              else none
            | _ => none
          match put with
          | some (mine, st) =>
            set st
            made := made ++ mine
          | none =>
            set here
            for g in batch do
              let again ← timedM "job: again" (one g)
              made := made ++ again
    return made
  let start ← get
  let mut tasks : Array (Task (Except Syntax.Said (Array β × St × Array Nat))) := #[]
  for (g, mine) in groups.zip callees do
    let waits := mine.filterMap (tasks[·]?)
    let task := Task.mapList (prio := .dedicated) (fun (done : List (Except Syntax.Said (Array β × St × Array Nat))) =>
      -- (How a call of each of them is made, as its body found: `carry`.)
      let carried := (mine.zip done).foldl (fun (acc : St) (j, r) => match r with
        | .ok (_, after, _) => carry j acc after
        | .error _ => acc) start
      -- (Which calls of its callees come back: only the newly added entries.)
      let sure := done.foldl (fun (acc : Std.HashSet Nat) r => match r with
        | .ok (_, _, added) => if added.isEmpty then acc else added.foldl (·.insert ·) acc
        | .error _ => acc) start.sure
      let from_ := carried
      match Trace.timed "job: group" fun _ => (one g).runE { from_ with sure } with
      | .ok (mine, after) => .ok (mine, after, (Out.out start.sure after.sure : Array Nat))
      | .error e => .error e) waits
    tasks := tasks.push task
  let mut made := #[]
  for (g, p) in groups.zipIdx do
    let here ← modifyGet fun s => (s, {})
    let got := Trace.timed "job: wait" fun _ => (tasks[p]?).map Task.get
    let put := match got with
      | some (.ok (mine, after, _)) =>
        some (mine, Trace.timed "job: put on" fun _ => putOut here (jobOut start after))
      | _ => none
    match put with
    | some (mine, st) =>
      set st
      made := made ++ mine
    | none =>
      set here
      let again ← timedM "job: again" (one g)
      made := made ++ again
  pure made

/-- Some at most 16 runs of the list, one after another, of about as many
each. -/
def runsOf {α : Type} (xs : List α) : List (List α) :=
  let n := min 16 (xs.length / 4 + 1)
  let size := (xs.length + n - 1) / n
  (List.range n).filterMap fun t => match (xs.drop (t * size)).take size with
    | [] => none
    | run => some run

/-- Things none of which reads another, checked by `one`: a few runs of them,
each a job (`checkJobs`). -/
def checkEach {α β : Type} (xs : List α) (one : α → M (Array β)) (jump : Bool := true) :
    M (Array β) := do
  let runs := runsOf xs
  checkJobs runs (runs.map fun _ => []) (jump := jump)
    (fun run => run.foldlM (fun acc x => do pure (acc ++ (← one x))) #[]) (fun _ into _ => into)

/-- What the checker's jobs of the program's own units added (`JobOut`):
the declarations of a unit, its signatures, and each group, each a job
(`Jobs`) of what it declares, whose own input is its text, reading where it
is checked from and what it read of the rest of its unit
(`checkGroupKept`). -/
abbrev Deltas := Jobs.Table JobOut

/-- Where the regions of a unit's groups are counted from, for a count that
stood at `n` when they began: `n` rounded up to a multiple of 2^24, so that
a few more made before them (a function added, a signature changed) leave
where each group numbers from as it was, and what an earlier compile kept of
the group still fits. -/
def regionBase (n : Nat) : Nat :=
  let q := 1 <<< 24
  (n + q - 1) / q * q

/-- Where each count stood for a unit's groups, as they number from it
(`regionBase`): what a group's job reads of where it is checked from. -/
def regionsFrom (s : St) : UInt64 :=
  hash ([s.tys.size, s.rows.size, s.caps.size, s.capEdges.size, s.loans.size, s.rigidKeys.size, s.brands,
    s.dropAsked].map regionBase)

/-- Is there room for the `i`-th group of a unit that began at `pre` to
number from where it does (`jumpedTo`): no more made already? -/
def jumpRoom (s pre : St) (i : Nat) : Bool :=
  let at_ := fun (n : Nat) => regionBase n + (i + 1) * runGap
  let room := fun (now was : Nat) => now ≤ at_ was
  room s.tys.size pre.tys.size && room s.rows.size pre.rows.size && room s.caps.size pre.caps.size
    && room s.capEdges.size pre.capEdges.size && room s.loans.size pre.loans.size
    && room s.rigidKeys.size pre.rigidKeys.size
    && room s.brands pre.brands && room s.dropAsked pre.dropAsked

/-- The state with what is made next numbered from where the `i`-th group
of a unit that began at `pre` numbers from, `runGap` after the one before,
where there is room (`jumpRoom`). -/
def jumpedTo (s pre : St) (i : Nat) : St :=
  let at_ := fun (n : Nat) => regionBase n + (i + 1) * runGap
  { s with
    tys := s.tys.jumpTo (at_ pre.tys.size), rows := s.rows.jumpTo (at_ pre.rows.size)
    caps := s.caps.jumpTo (at_ pre.caps.size), capOut := s.capOut.jumpTo (at_ pre.caps.size)
    capEdges := s.capEdges.jumpTo (at_ pre.capEdges.size)
    capEdgeNames := s.capEdgeNames.jumpTo (at_ pre.capEdges.size)
    loans := s.loans.jumpTo (at_ pre.loans.size), rigidKeys := s.rigidKeys.jumpTo (at_ pre.rigidKeys.size)
    brands := at_ pre.brands, dropAsked := at_ pre.dropAsked }

/-- What a function shows the functions that call it: its scheme written
out whole, and what the checker keeps of it by its name for its callers
(the arguments it runs in place or together, whether it must be run, its
type parameters as written, whether it is `unsafe`, its rows). -/
def interfaceOf (c : FnName) : M UInt64 := do
  let s ← get
  let shown := fun (xs : List (Ty × Syntax.Said)) => xs.map fun (t, w) => (showTy t, w)
  let sch := match s.fnCalls[c]?.orElse fun _ => s.fns[c]? with
    | some sc => s!"{schemeDetail sc} {shown sc.stays} {shown sc.statics} {sc.sites.map showTy} {sc.ranked} {shown sc.quiets} {sc.assocs.map fun ((a, t, b, u) : TyHead × Ty × TyHead × Ty) => (a.id, showTy t, b.id, showTy u)} {sc.incls.map fun ((t, u) : Ty × Ty) => (showTy t, showTy u)} {sc.rvars} {showTyCaps sc.ty}"
    | none => ""
  let rows := (s.rowChecks.filter (·.1 == c)).map fun (_, ps) => ps.map fun ((n, t) : String × Ty) => (n, showTy t)
  pure (hash (sch, s.fnRunsIn.lookup c, s.fnFollowed[c.id]?, s.fnGroups.lookup c, s.envMust.contains c, s.typeParams[c]?,
    s.unsafeFns.contains c.id, rows))

/-- What a function's body is, as the count of uses follows it. -/
def bodyKey (f : FnName) : M UInt64 := do
  pure (hash ((← get).declFns[f.id]?))

/-- What a group read of the rest of its unit, as it is now: what a
function it calls shows it (`interfaceOf`), a body its count of uses
followed (`bodyKey`), or (`from_`) where it is checked from. -/
def readNow (from_ : UInt64) (id : Jobs.Id) : M (Option UInt64) := do
  if id.stage == Jobs.Stage.interface then some <$> interfaceOf ⟨"", id.key.toNat, false⟩
  else if id.stage == Jobs.Stage.body then some <$> bodyKey ⟨"", id.key.toNat, false⟩
  else if id.stage == Jobs.Stage.checkFrom then pure (some from_)
  else pure none

/-- A group of a unit begun at `pre`, the `i`-th, its job `key` (what it
declares), its own input `own` (the unit's declarations and the group
whole), checked from `from_`: what an earlier compile found it added
(`kept`), put on the state, where what it read of the rest of the unit is as
it was (`readNow`): what each function it calls shows it (`interfaceOf`),
not how its body is written, and the bodies its count of uses followed.
Else checked. Each group numbers from a place of its own (`jumpedTo`), so
what it added does not depend on what the groups before it made. Gives what
it added, as its job, with what it read. `callees`: the unit's functions it
calls; `locals`: the unit's functions. -/
def checkGroupKept (kept : Deltas) (pre : St) (key own from_ : UInt64) (i : Nat) (g : List FnDecl)
    (callees : List FnName) (locals : Std.HashSet FnName) : M (Array (UInt64 × Jobs.Kept JobOut)) := do
  unless jumpRoom (← get) pre i do
    checkMaybe g
    return #[]
  -- (In place: the state is not held twice, so its stores are not copied.
  -- What it follows is its own, not put on the state after: `St.followed`.)
  modify fun s => { jumpedTo s pre i with followed := #[] }
  if let some k ← timedM "group: reads hold" (kept.findM? key own (readNow from_)) then
    -- (Taken out of the state, so that it is held once while what the group
    -- added is put on, in place.)
    let cur ← modifyGet fun s => (s, {})
    set (Trace.timed "group: reused" fun _ => putOut cur k.out)
    return #[(key, k)]
  modify fun s => { s with trackFollowed := true }
  let st ← get
  tryKeep (checkMaybe g) fun e => do
    modify fun s => { s with trackFollowed := false }
    throwThe Syntax.Said e
  modify fun s => { s with trackFollowed := false }
  let after ← get
  -- (One that made more than its room: what it added is not kept.)
  unless jumpRoom after pre (i + 1) do return #[]
  let followed := (after.followed.extract st.followed.size after.followed.size).toList.eraseDups
  if followed.contains 0 then return #[]
  let mut reads : Array (Jobs.Id × UInt64) := #[(⟨Jobs.Stage.checkFrom, 0⟩, from_)]
  for c in callees do reads := reads.push (⟨Jobs.Stage.interface, c.id.toUInt64⟩, ← interfaceOf c)
  for f in followed do
    -- (Of the unit's: as the set has it, by its number.)
    if let some f := locals.get? ⟨"", f, false⟩ then reads := reads.push (⟨Jobs.Stage.body, f.id.toUInt64⟩, ← bodyKey f)
  pure #[(key, { own, reads, hash := mixHash own (hash reads), out := Trace.timed "group: out" fun _ => jobOut st after })]

/-- Every name a type mentions. -/
partial def typeExprNames : TypeExpr → List String
  | .name x args => x :: args.flatMap typeExprNames
  | .tuple args => args.flatMap typeExprNames
  | .fn ps r => ps.flatMap typeExprNames ++ typeExprNames r
  | .performs r effs => typeExprNames r ++ effs.flatMap fun (e, args) => e :: args.flatMap typeExprNames
  | .ref _ t _ => typeExprNames t
  | _ => []

/-- Errors said together: each once, in the order of where they are in the
text (`line:col:` first; one that says no place, first of all), a line
each (`errorLines` writes each as an error). -/
def sortedErrors (errors : List Syntax.Said) (consts : String → Option Syntax.ConstOf := fun _ => none) : String :=
  let errors := errors.map (·.withConsts consts)
  let place := fun (e : Syntax.Said) => match e.at_ with
    | some h => (h.line, h.col)
    | none => (0, 0)
  let sorted := errors.mergeSort fun a b =>
    let (la, ca) := place a
    let (lb, cb) := place b
    la < lb || (la == lb && ca ≤ cb)
  "\n".intercalate (sorted.map (·.render)).eraseDups

/-- Check items, the unit `unit`. With `kept` from an earlier check of a
program that began alike (`seed`: what was checked before them), the state
after all of them, where it is kept under a key of every item whole: then
nothing else is looked at. Else each job (the declarations, the signatures,
each group, each copy) is taken from `deltas` where what it reads is as it
was (`checkGroupKept`). Gives the state after it, to keep, with what each job
added. -/
def checkItems (fitems : List Syntax.Item) (seed : UInt64 := 0) (kept : Kept := {}) (deltas : Option Deltas := none)
    (unit : UInt64 := 0) :
    M (KeptMade × Array (UInt64 × Jobs.Kept JobOut)) := do
  -- The items as they declare, and their functions' bodies by name.
  let items := fitems.map Syntax.Item.declared
  let bodies := fitems.flatMap Syntax.Item.bodies
  let ownBodies := fun (_ : Unit) => (modify fun s =>
    { s with fnBodies := bodies.foldl (fun m (n, b) => match s.fn? n with
        | some f => m.insert f b
        | none => m) s.fnBodies } : M Unit)
  ownBodies ()
  let bodyOf : Std.HashMap String Flat.Body := bodies.foldl (fun m (n, b) => m.insertIfNew n b) {}
  -- (What each function that works out a constant works out, for what is
  -- said of it.)
  let constOf := fun (f : String) => (bodyOf[f]?).bind (·.comptime)
  let written := items.filterMap fun
    | .bounds fn bounds => some (fn, bounds)
    | _ => none
  let decls : List FnDecl ← items.filterMapM fun
    | .fn name params annots ret _ => do
      pure (some { name, fn := ← fnName name, params, annots, ret, body := (bodyOf[name]?).getD {}, bounds := (written.lookup name).getD [] })
    | _ => pure none
  -- (The machine's operations, `#[intrinsic]`: each has the type its
  -- signature says, which is declared with the rest; it has no body.)
  let intrinsic := items.filterMap fun
    | .attr .intrinsic [n] => some n
    | _ => none
  let (machine, decls) := decls.partition (intrinsic.contains ·.name)
  -- What is asked of a declared type's parameters: a trait without arguments
  -- of its own, of the parameter at a place.
  let asked := items.filterMap fun
    | .struct name params _ => (written.lookup name).map (name, params, ·)
    | .enum name params _ => (written.lookup name).map (name, params, ·)
    | .effect name params _ => (written.lookup name).map (name, params, ·)
    | _ => none
  modify fun s =>
    { s with typeBounds := asked.foldl (init := s.typeBounds) fun m (name, params, bounds) =>
        m.insertIfNew (s.headOf name) (bounds.filterMap fun b =>
          if b.kind == .outlives || !b.args.isEmpty then none
          -- (A trait not declared: none's, refused below.)
          else (s.head? b.trait).bind fun h => ((genericParams params).idxOf? b.subject).map (h, ·)) }
  let names := decls.map (·.fn)
  -- (A name that stands for an expression, a constant's, mentions what that
  -- does: the function that works the constant out.)
  let st0 ← get
  let gl := fun (x : Ident) => match x with
    | .glob _ => st0.fnI? x
    | _ => none
  let aliasList := items.filterMap fun
    | .alias name b e => (st0.fn? name).map (·, (b.fvExpr [] e).filterMap gl)
    | .pub _ (.alias name b e) => (st0.fn? name).map (·, (b.fvExpr [] e).filterMap gl)
    | _ => none
  let aliasOf : Std.HashMap FnName (List FnName) := Elab.firstOf aliasList
  -- (A top-level `let` or `const` whose value needs itself, by way of
  -- others or of the functions its value calls, `NAME$let` among them, has
  -- no value (spec §20): refused, with the way round, before it is written
  -- out where it is used, which would not end.)
  let bodyOf : Std.HashMap FnName Flat.Body := decls.foldl (fun m d => m.insert d.fn d.body) {}
  let cycle : Option (List FnName) := Id.run do
    -- (What each names, found once.)
    let mut named : Std.HashMap FnName (List FnName) := aliasOf
    -- (From each in the order they are written: the way round is said from
    -- the first of it written.)
    for (a, _) in aliasList do
      let mut stack : List (FnName × List FnName) := [(a, [a])]
      let mut seen : Std.HashSet FnName := {}
      repeat
        let (x, path) :: rest := stack | break
        stack := rest
        let next ← match named.get? x, bodyOf.get? x with
          | some ns, _ => pure ns
          | none, some b =>
            let ns := (b.fvClauses b.roots).filterMap gl
            named := named.insert x ns
            pure ns
          | none, none => pure []
        for y in next do
          if y == a then return some (path ++ [a])
          if (aliasOf.contains y || bodyOf.contains y) && !seen.contains y then
            seen := seen.insert y
            stack := (y, path ++ [y]) :: stack
    pure none
  if let some way := cycle then
    let shown := (way.filter aliasOf.contains).map fun f => s!"`{Syntax.lastSegment f.name}`"
    -- (Said where the first `let` or constant of it is written, by its
    -- function: a `let`'s is on the way, a constant's beside its name.)
    let placed := fun (f : FnName) => (bodyOf.get? f).bind fun b => (b.roots[0]?).bind fun c =>
      match b.firstPlace (b.clause c).2.toList with
      | (0, _) => none
      | (l, col) => some (⟨l, col⟩ : Syntax.Here)
    let place := way.findSome? fun f =>
      if Syntax.isLetFn f.name then placed f
      else if aliasOf.contains f then (st0.fn? (Syntax.constFnName f.name)).bind placed
      else none
    throwAt place s!"the value of {shown.headD ""} needs itself, so it has none: {" → ".intercalate shown}"
  let nameSet : Std.HashSet FnName := names.foldl (·.insert ·) {}
  -- (And the functions a dot call in it may turn out to be of, the types'
  -- own of the name: one is checked before what may call it.)
  let modules := (← get).modules
  -- (What each function mentions, found once for each.)
  -- (What it names, and apart, the types' own of the name of each dot call
  -- in it: those order the groups, and do not make one, `groups` below.)
  let mentionedBoth : Std.HashMap FnName (List FnName × List FnName) := decls.foldl (fun m d =>
    let fvs := (d.body.fvClauses d.body.roots).filterMap gl
    let alts := if modules.dotAlts.isEmpty then [] else
      (d.body.callIdsClauses d.body.roots).flatMap
        fun id => ((dotAltsOf modules id).getD []).filterMap st0.fn?
    let named := ((fvs ++ fvs.flatMap fun x => aliasOf.getD x []).filter nameSet.contains).eraseDups
    if m.contains d.fn then m
    else m.insert d.fn (named, (named ++ alts.filter nameSet.contains).eraseDups)) {}
  let named := fun (name : FnName) => ((mentionedBoth.get? name).map (·.1)).getD []
  let mentions := fun (name : FnName) => ((mentionedBoth.get? name).map (·.2)).getD []
  let coercing ← items.filterMapM fun
    | .coerce name _ => do
      match st0.fn? name with
      | some f => if nameSet.contains f then pure (some f) else throw s!"`coerce {name}`: there is no function `{name}`"
      | none => throw s!"`coerce {name}`: there is no function `{name}`"
    | _ => pure none
  -- A coercion can be applied in any function, so the coercions are checked
  -- before all the others: all, that is, but the functions the coercions are
  -- themselves built from, in which none is applied.
  let builtFrom := Id.run do
    let mut seen := coercing
    if !coercing.isEmpty then
      for _ in [0:names.length] do
        let more := (seen ++ seen.flatMap mentions).eraseDups
        if more.length == seen.length then break
        seen := more
    pure seen
  let deps := fun (name : FnName) =>
    if builtFrom.contains name then mentions name else (mentions name ++ coercing).eraseDups
  let namedDeps := fun (name : FnName) =>
    if builtFrom.contains name then named name else (named name ++ coercing).eraseDups
  do
    -- (The unit whole, as an earlier compile left it: every step taken from
    -- there at once. A unit that is the same keeps only this; what each of
    -- its jobs added is kept besides, `deltas`.)
    let wholeStep := mixHash unit 10
    let whole := mixHash seed (hash fitems)
    if let some st := kept.state? wholeStep whole then
      adopt st
      ownBodies ()
      return ([keptAs wholeStep whole st], #[])
    let before := (← get).impls.size
    let mut groupDeltas : Array (UInt64 × Jobs.Kept JobOut) := #[]
    -- (A function is declared by checking it, with its group: what is
    -- declared first is the rest, so a function added, or a signature
    -- changed, keeps what was found of the declarations and the groups
    -- before it.)
    let fnNames : Std.HashSet String := decls.foldl (fun s d => s.insert d.name) {}
    let declared := items.filter fun
      | .fn n .. => intrinsic.contains n
      | .pub _ (.fn ..) => false
      | .bounds f _ => !fnNames.contains f
      | _ => true
    let key := mixHash seed (hash (declared.map Item.declared))
    -- (A state kept from before has the implementations that program
    -- declared, each with its functions whole; the declarations do not
    -- depend on the bodies, so the ones put in their place are this
    -- program's, in the order its implementations are written. Where they
    -- do not line up, nothing kept is taken.)
    let written : List (Syntax.TraitKey × List Item) := items.filterMap fun
      | .impl { trait := tr, methods := methods, .. } => some (tr, methods)
      | _ => none
    let ours := fun (st : St) => withImplBodies st before written
    -- (What declaring added, as an earlier compile found it, with this
    -- program's bodies put in: where it numbered from is part of what it
    -- reads.)
    let here ← get
    let declJob := mixHash unit 1
    let declOwn := hash (declared.map Item.declared)
    let declReads : Array (Jobs.Id × UInt64) := #[(⟨Jobs.Stage.checkFrom, 0⟩, mixHash seed (hash [here.tys.size,
      here.rows.size, here.caps.size, here.capEdges.size, here.loans.size, here.rigidKeys.size, here.brands,
      here.dropAsked, here.impls.size]))]
    let declKept := fun (d : JobOut) => { own := declOwn, reads := declReads, hash := mixHash declOwn (hash declReads), out := d : Jobs.Kept JobOut }
    let taken := match deltas with
      | some kept => (kept.find? declJob declOwn fun id => (declReads.find? fun (r : Jobs.Id × UInt64) => r.1 == id).map Prod.snd) |>.bind fun k =>
        (ours (putOut here k.out)).map (k.out, ·)
      | none => none
    match taken with
    | some (d, st) =>
      set st
      ownBodies ()
      groupDeltas := groupDeltas.push (declJob, declKept d)
    | none =>
      timedM "unit: declare" do
        -- (`'static`, one for every body.)
        let _ ← staticLifetime
        declare items fun xs f => do let _ ← checkEach (β := Unit) xs fun x => do f x; pure #[]
        computeVariances
        declareTraits items fun xs f => checkEach xs f
        checkUseDecls
        for d in machine do checkGroup [d] (signature := true)
      if deltas.isSome then
        groupDeltas := groupDeltas.push (declJob, declKept (jobOut here (← get)))
    -- (Each trait what is said of a declared type's parameters names is
    -- declared, as a function's have to be.)
    for (name, _, bounds) in asked do
      for b in bounds do
        let plain := b.kind != .outlives && b.kind != .environment && b.kind != .use && b.kind != .returns && !b.kind.sealed
        let st ← get
        if plain && !((st.head? b.trait).any st.traitShape.contains) then
          throw s!"`{Syntax.lastSegment name}`: `{b.subject}: {b.trait}`: unknown trait `{b.trait}`"
    modify fun s =>
      { s with declFns := decls.foldl (fun m d => m.insertIfNew d.fn.id d.body) s.declFns }
    -- (What names a declaration refused, or a function that does, is not
    -- checked: what it would say follows from that. Said with the rest.)
    let failedDecls := (← get).declFailed
    let declErrors := failedDecls.toList.map (·.2)
    let decls := if failedDecls.isEmpty then decls else Id.run do
      let bad : Std.HashSet String := .ofList (failedDecls.toList.flatMap (·.1))
      let namesOf := fun (d : FnDecl) =>
        (d.annots.filterMap id ++ d.ret.toList).flatMap typeExprNames
          ++ ((d.body.fvClauses d.body.roots).filterMap gl).map (·.name)
          ++ d.body.exprs.toList.flatMap fun | .type t => typeExprNames t | _ => []
      let mut blocked : Std.HashSet FnName := {}
      for d in decls do
        if (namesOf d).any bad.contains then blocked := blocked.insert d.fn
      let mut grew := true
      while grew do
        grew := false
        for d in decls do
          unless blocked.contains d.fn do
            if (mentions d.fn).any blocked.contains then
              blocked := blocked.insert d.fn
              grew := true
      pure (decls.filter (!blocked.contains ·.fn))
    let declBy : Std.HashMap FnName FnDecl := decls.foldl (fun m d => if m.contains d.fn then m else m.insert d.fn d) {}
    -- The groups are the functions that call each other by name; a dot call
    -- may be of any type's function of its name, and those are checked
    -- first, where they can be: they order the groups, they do not join
    -- two in one (in which each would be used at one type), as a dot call
    -- of `next` made `abort` and every `get` one.
    let groups := Trace.timed "unit: order" fun _ => Id.run do
      let comps := (components names namedDeps).toArray
      let compOf : Std.HashMap FnName Nat := comps.zipIdx.foldl (fun m (c, i) =>
        c.foldl (fun m n => m.insert n i) m) {}
      let rep := fun (i : Nat) => ((comps[i]?).bind List.head?).getD default
      let repIdx : Std.HashMap FnName Nat := comps.zipIdx.foldl (fun m (_, i) => m.insert (rep i) i) {}
      let after := fun (r : FnName) =>
        let i := repIdx.getD r 0
        ((((comps[i]?).getD []).flatMap deps).filterMap fun n => (compOf[n]?).bind fun j =>
          if j == i then none else some (rep j)).eraseDups
      let ordered := components ((List.range comps.size).map rep) after
      -- (Groups ordered only through a dot call into a cycle: in the order
      -- the calls by name give.)
      ordered.flatMap (fun reps => (reps.filterMap repIdx.get?).mergeSort (· ≤ ·)) |>.map fun i =>
        ((comps[i]?).getD []).filterMap fun n => declBy[n]?
    -- Each group a job (`checkJobs`): those `main` reaches first, then the
    -- rest, each callees first (the order `components` gives). What a
    -- reached one calls is reached, so the first band waits on nothing of
    -- the second.
    let groupOf : Std.HashMap FnName Nat := groups.zipIdx.foldl (fun m (g, i) =>
      g.foldl (fun m d => m.insert d.fn i) m) {}
    let main? := st0.fn? "main"
    let reachedFromMain : Std.HashSet FnName := if !(main?.any names.contains) then {} else Id.run do
      let mut seen : Std.HashSet FnName := {}
      let mut todo := main?.toList
      while !todo.isEmpty do
        match todo with
        | n :: more =>
          todo := more
          unless seen.contains n do
            seen := seen.insert n
            todo := deps n ++ todo
        | [] => pure ()
      pure seen
    let band := fun (g : List FnDecl) => if g.any (reachedFromMain.contains ·.fn) then 0 else 1
    let sorted := (groups.zipIdx.map fun (g, i) => (band g, i, g)).mergeSort
      fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)
    -- (Each group's key of what it is checked from, where what each added
    -- is kept (`checkGroupKept`): the declarations, the group whole, and the
    -- groups it calls into, each by its own such key.)
    let declKey := key
    -- (Only hash group bodies for incremental reuse keys when `deltas` is
    -- requested: fresh compiles never read `readKeys`, `ownKeyAt`, or `sigKey`.)
    let ownGroupKey : Array UInt64 := if deltas.isSome then
        Trace.timed "unit: own keys" fun _ => (groups.map fun g => groupKey declKey g).toArray
      else #[]
    let readKeys : Array UInt64 := if deltas.isSome then
        groups.zipIdx.foldl (fun (acc : Array UInt64) (g, i) =>
          let callees := (g.foldl (fun l d => (deps d.fn).foldl (fun l n =>
            match groupOf[n]? with
            | some j => if j < i then j :: l else l
            | none => l) l) []).eraseDups.mergeSort
          acc.push (callees.foldl (fun h j => mixHash h ((acc[j]?).getD 0)) ((ownGroupKey[i]?).getD 0))) #[]
      else #[]
    -- (Of the groups themselves: the declarations and the group whole; what
    -- each reads of the others is said with what it added, `checkGroupKept`.)
    let ownKeyAt : Array UInt64 := if deltas.isSome then
        (sorted.map fun (_, i, _) => (ownGroupKey[i]?).getD 0).toArray
      else #[]
    let calleesAt : Array (List FnName) := (sorted.map fun (_, i, g) =>
      (g.flatMap fun d => (deps d.fn).filter fun n => match groupOf[n]? with
        | some j => j != i
        | none => false).eraseDups).toArray
    let localFns : Std.HashSet FnName := names.foldl (·.insert ·) {}
    let groups := sorted.map (·.2.2)
    -- (The groups each calls, by their places.)
    let placeOf : Std.HashMap FnName Nat := groups.zipIdx.foldl (fun m (g, j) =>
      g.foldl (fun m d => m.insert d.fn j) m) {}
    let calleePlaces : Array (List Nat) := (groups.zipIdx.map fun (g, j) =>
      (g.flatMap fun d => (deps d.fn).filterMap fun n => placeOf[n]?).eraseDups.filter (· != j)).toArray
    -- The functions of the copies of an implementation for every type
    -- (`impl<T> Requires for T`, one for each type the unit declares), where
    -- no coercion is: checked only where something uses them, so that what
    -- was found of them is kept where only a function's body changed. (Also
    -- those that name the unit's own functions, `put_one` in a copy of
    -- `impl<T, S> Put<S> for T` written where `put_one` is: one for a type
    -- nothing puts is no more checked than one written in a later unit.)
    let blanket := fun (im : ImplDecl) => im.blanket.isSome
    -- (And those the compiler writes that nothing may ask, `Reflect`.)
    let packed := fun (im : ImplDecl) => im.askedOnly
    let mut copies : Array (FnName × FnDecl) := #[]
    for im in ((← get).impls.toList.drop before).filter (fun im => blanket im || packed im) do
      for d in ← implFnDecls im do copies := copies.push (im.dictFn, d)
    let earlyCopies : Array (FnName × FnDecl) := if coercing.isEmpty then copies else #[]
    let early := earlyCopies.toList.map (·.2)
    -- (Checked only where something uses them, at the end of this unit or
    -- of a later one: most are of types no bound asks them of. What a kept
    -- state had of this unit's is put back as they are now.)
    let earlySet : Std.HashSet String := early.foldl (fun s d => s.insert d.name) {}
    let refreshCopies : M Unit := modify fun s =>
      { s with pendingCopies := (s.pendingCopies.filter fun (_, d) => !earlySet.contains d.name) ++ earlyCopies }
    refreshCopies
    let rest := groups.zipIdx.toArray
    -- (What the unit's declarations say of types left to implementations,
    -- `type Kind = OneToMany`, answered where they ask it, before any body.)
    settleAssocsAll
    -- Each function's type as its signature says, first.
    -- (Only retain `pre` and compute `sigKey` when `deltas` is requested:
    -- holding `pre` across `checkJobs` keeps a second reference to the entire
    -- `St`, forcing copy-on-write on every array/map/store mutation.)
    let preOpt : Option St ← if deltas.isSome then some <$> get else pure none
    let from_ := match preOpt with
      | some pre => hash [pre.tys.size, pre.rows.size, pre.caps.size, pre.capEdges.size, pre.loans.size,
          pre.rigidKeys.size, pre.brands, pre.dropAsked]
      | none => 0
    -- (What the signatures added is kept too, under a key of them all and
    -- of the declarations, their bodies not in it: put on where it fits;
    -- with the types the bodies were found to have, from which the next
    -- compile's are checked first.)
    -- (And the values of the constants, whose types are their values',
    -- found with the signatures, below.)
    let sigKey := if deltas.isSome then
        mixHash 2 (rest.foldl (fun h (g, _) => g.foldl (fun h d =>
          mixHash h (hash (d.name, d.params, d.annots, d.ret, d.bounds, if d.body.comptime.isSome || Syntax.isLetFn d.name then hash d.body else 0))) h) (mixHash declKey from_))
      else 0
    let sigJob := mixHash unit 2
    let sigKept := fun (d : JobOut) => { own := sigKey, hash := sigKey, out := d : Jobs.Kept JobOut }
    let mut sigsKept : Option JobOut := none
    if let some kept := deltas then
      if let some k := kept.find? sigJob sigKey fun _ => none then
        modify (putOut · k.out)
        sigsKept := some k.out
    -- (A constant's type is its value's, which no signature says: its value
    -- is checked with the signatures, a job of its own that the bodies that
    -- name it read.)
    let constGroup := fun (g : List FnDecl) => g.all fun d => d.body.comptime.isSome || Syntax.isLetFn d.name
    let refusedFrom := (← get).refusals.size
    if sigsKept.isNone then
      -- (Each from its own text, a job: none reads another's. Uses `tryKeep`
      -- so `St` is not held twice across every signature check; on the rare
      -- error path, per-group working fields are reset.)
      let _ ← checkEach (β := Unit) (rest.toList.flatMap (·.1)) fun d => do
        tryKeep (checkGroup [d] (signature := true)) fun _ => do
          modify fun s =>
            { s with
              caps := s.capUndo.foldl (fun cs (c, was, _) => cs.set! c was) s.caps
              capOut := s.capUndo.foldl (fun os (c, _, out) => os.set! c out) s.capOut
              capsBase := 0, capUndo := #[],
              group := [], groupSigned := [], groupFirst := [], groupChecked := [],
              closedRows := false, rigidParams := [], rigidCaps := [], copyParams := [],
              paramTraits := [], elided := none, projElided := none, instWith := none,
              wantResult := none, calleeAt := none, givingBack := false, shapes := false,
              noPlace := false, within := none, pos := none, implConds := [],
              lastInst := [], lastBounds := [], lastSites := [],
              dups := #[], drops := #[], stays := #[], statics := #[], bounds := #[],
              assocUses := #[], calls := #[], lowerChecks := #[], usesLater := #[],
              escapesLater := #[], nodeTys := #[], callInsts := #[], intLits := #[],
              abandoned := #[], envGroups := #[], envAfter := #[], envLent := #[],
              envHeld := #[], unrunGiven := #[], partReads := #[], aparts := #[],
              pending := #[], projections := #[], namedReads := #[], rowIncl := #[],
              gatOccs := #[], gatHolds := #[], givenReads := #[], leftBehind := #[],
              takenApart := #[], groupUses := #[], anon := [], temps := [], later := [],
              dropLive := [], openCells := [], cellTakes := #[], cellCaptures := #[],
              cellHeld := #[], rowChecks := s.rowChecks.filter (·.1 != d.fn) }
        pure #[]
      -- (Each constant's value a job, run once those of the constants it
      -- names are done: their types are what it reads of them.)
      let consts := rest.filter fun (g, _) => constGroup g
      let constPlace : Std.HashMap Nat Nat := consts.zipIdx.foldl (fun m ((_, k), j) => m.insert k j) {}
      let carryConst := fun (j : Nat) (into after : St) => match consts[j]? with
        | some (g, _) => g.foldl (fun (s : St) (d : FnDecl) =>
            let f := d.fn
            let s := match after.fns[f]? with
              | some sc => { s with fns := s.fns.insert f sc }
              | none => s
            let s := match after.bodySchemes[f]? with
              | some sc => { s with bodySchemes := s.bodySchemes.insert f sc }
              | none => s
            match after.fnCalls[d.fn]? with
            | some c => { s with fnCalls := s.fnCalls.insert d.fn c }
            | none => s) into
        | none => into
      let _ ← checkJobs (β := Unit) consts.toList (consts.toList.map fun (_, k) => ((calleePlaces[k]?).getD []).filterMap fun j =>
            constPlace[j]?) (fun (g, k) => do
          if let .error e ← attempt (checkMaybe g) then
            modify fun s => { s with refusals := s.refusals.push (some k, e) }
          pure #[]) carryConst
    -- Then every body checked from those, each group a job (`checkJobs`),
    -- once: each is to need no more of its callers than its signature
    -- says, as Rust's (`schemeWithin`), and what each refuses is said, but
    -- of one that calls a refused one.
    -- (Each group kept as the signatures are, `checkGroupKept`: what it
    -- read of the others, held or not, says whether it is checked again.)
    -- (Where only what `main` reaches is asked, `St.reachOnly` (`watch`, to
    -- run before the rest is checked): of the unit `main` is in, the bodies
    -- of the groups it reaches. The others' are checked by the compile
    -- after, and nothing of this one is kept as the unit's.)
    let reachOnly := (← get).reachOnly && main?.any names.contains
    let skipped := fun (g : List FnDecl) => reachOnly && band g != 0
    let fromStOpt : Option St ← if deltas.isSome then some <$> get else pure none
    let mainFn := (← get).fn? "main"
    let sigFns : Std.HashMap FnName Scheme :=
      let fns := (← get).fns
      rest.foldl (init := {}) fun m (g, _) => g.foldl (fun m d =>
        match fns[d.fn]? with | some sc => m.insert d.fn sc | none => m) m
    let sigFrom := match fromStOpt with
      | some fromSt => mixHash 1 (regionsFrom fromSt)
      | none => 0
    let one := fun ((g, k) : List FnDecl × Nat) => do
      if skipped g then return #[]
      let got : Except Syntax.Said (Array (UInt64 × Jobs.Kept JobOut)) ← attempt (match deltas, fromStOpt with
          | some kept, some fromSt => checkGroupKept kept fromSt (mixHash unit (hash (g.map (·.fn.id)))) ((ownKeyAt[k]?).getD 0)
              (mixHash sigFrom (hash k)) k g ((calleesAt[k]?).getD []) localFns
          | _, _ => do checkMaybe g; pure #[])
      match got with
      | .ok made => pure made
      | .error e =>
        modify fun s => { s with refusals := s.refusals.push (some k, e) }
        pure #[]
    let bodies := rest.filter fun (g, _) => !constGroup g
    -- (What a group's job reads of the jobs of the groups it calls: how a
    -- call of each of their functions is made, as its body found
    -- (`St.fnCalls`), with the numbers of its type parameters.)
    let carryCalls := fun (j : Nat) (into after : St) => match bodies[j]? with
      | some (g, _) => g.foldl (fun (s : St) (d : FnDecl) =>
          let s := match after.fnCalls[d.fn]? with
            | some c => { s with fnCalls := s.fnCalls.insert d.fn c }
            | none => s
          match after.typeParams[d.fn]? with
          | some ids => { s with typeParams := s.typeParams.insert d.fn ids }
          | none => s) into
      | none => into
    let bodyPlace : Std.HashMap Nat Nat := bodies.zipIdx.foldl (fun m ((_, k), j) => m.insert k j) {}
    unless rest.isEmpty do
      let checked ← checkJobs bodies.toList (bodies.toList.map fun (_, k) => ((calleePlaces[k]?).getD []).filterMap fun j =>
            bodyPlace[j]?) one carryCalls (jump := deltas.isNone)
      let now ← get
      let refused : Std.HashSet Nat := (now.refusals.extract refusedFrom now.refusals.size).foldl
        (fun s (k, _) => match k with
          | some k => s.insert k
          | none => s) {}
      -- (A constant's type is its value's, which no signature says.)
      -- (And `main`'s that writes no row: it performs what its body
      -- does, among what runs it answers, which its signature says.)
      let isSettled := fun (g : List FnDecl) => g.all fun d =>
        d.body.comptime.isSome || Syntax.isLetFn d.name
        || (mainFn == some d.fn && !(d.ret matches some (.performs ..))) || match sigFns[d.fn]?, now.bodySchemes[d.fn]? with
        | some a, some b => schemeWithin (withoutLabelResults d b) (withoutLabelResults d a)
        | _, _ => false
      let firstRefused := rest.toList.find? fun (_, k) => refused.contains k
      let before := rest.toList.takeWhile fun (_, k) => !refused.contains k
      -- A body that needs more of its callers than its signature says: said,
      -- as Rust's is, with what to write.
      let mut beyond : Array Syntax.Said := #[]
      for (g, _) in before do
        unless skipped g || isSettled g do
          for d in g do
            match sigFns[d.fn]?, now.bodySchemes[d.fn]? with
            | some a, some b =>
              unless schemeWithin (withoutLabelResults d b) (withoutLabelResults d a) do
                beyond := beyond.push (beyondSignature d.name a b)
            | _, _ => beyond := beyond.push s!"in `{Syntax.shownFnName d.name}`: its signature says too little to check its callers with: write it whole"
      unless beyond.isEmpty do throw (sortedErrors (declErrors ++ beyond.toList) constOf)
      if firstRefused.isSome then
        -- What each refused group said, from its one check; one that calls
        -- a refused one is not asked: what it would say follows from that.
        let said : Std.HashMap Nat Syntax.Said := (now.refusals.extract refusedFrom now.refusals.size).foldl
          (fun m (k, e) => match k with
            | some k => if m.contains k then m else m.insert k e
            | none => m) {}
        let mut errors : Array Syntax.Said := #[]
        let mut failed : Std.HashSet FnName := {}
        for (g, k) in rest do
          if ((calleesAt[k]?).getD []).any failed.contains then
            for d in g do failed := failed.insert d.fn
            continue
          if let some e := said[k]? then
            errors := errors.push e
            for d in g do failed := failed.insert d.fn
        throw (sortedErrors (declErrors ++ errors.toList) constOf)
      if deltas.isSome then
        match sigsKept, preOpt, fromStOpt with
        | some d, _, _ => groupDeltas := groupDeltas.push (sigJob, sigKept d)
        | none, some pre, some fromSt => groupDeltas := groupDeltas.push (sigJob, sigKept (jobOut pre fromSt))
        | _, _, _ => pure ()
      groupDeltas := groupDeltas ++ checked
    unless declErrors.isEmpty do throw (sortedErrors declErrors constOf)
    -- The functions implementations give, each on its own: any function may
    -- call them, but only through a trait, whose types are declared.
    -- (Those of one that leaves a type to be found were checked with the
    -- rest, before what may use it.)
    let earlyNames := early.map (·.name)
    let mut implGroups : Array (List FnDecl) := #[]
    for im in (← get).impls.toList.drop before do
      for d in ← implFnDecls im do
        unless earlyNames.contains d.name do implGroups := implGroups.push [d]
    -- (None reads another: each a job.)
    let _ ← timedM "unit: impl groups" (checkEach (β := Unit) implGroups.toList fun g => do checkMaybe g; pure #[])
    for c in coercing do
      unless (((← get).fnBounds.lookup c).getD 0) == 0 do
        throw s!"`coerce {c.name}`: a coercion cannot need a trait of a type it is used at"
    -- The copies of implementations for every type that something now
    -- uses: checked, and then those that they use, until none is left that
    -- is used.
    -- (What the table names, gone through once for each entry made since the
    -- last look, and once for each dictionary however often it is shared.)
    let mut asking := true
    -- (Each copy checked is kept as the groups are, numbered after them.)
    let mut copyAt := groups.length + 1
    let mut used : Std.HashSet FnName := {}
    let mut seen : Std.HashSet USize := {}
    let mut scanned := 0
    while asking do
      let table := (← get).dictTable
      let mut todo : Array Elab.DictE := #[]
      for k in [scanned:table.size] do
        if let some (_, ds) := table[k]? then todo := todo ++ ds.toArray
      scanned := table.size
      while !todo.isEmpty do
        let d := todo.back!
        todo := todo.pop
        unless seen.contains (addrOf d) do
          seen := seen.insert (addrOf d)
          if let .impl f subs := d then
            used := used.insert f
            todo := todo ++ subs.toArray
      let (ready, rest) := (← get).pendingCopies.partition fun (f, _) => used.contains f
      if ready.isEmpty then asking := false
      else
        modify fun s => { s with pendingCopies := rest }
        match deltas, preOpt with
        | some kept, some pre =>
          -- (A copy's key: the declarations, the copy, the copies checked
          -- with it, and the keys of the unit's groups it names.)
          let batch := hash (ready.toList.map fun (f, d) => (f, groupKey 0 [d]))
          let keyOfCopy := fun (d : FnDecl) (at_ : Nat) =>
            let callees := ((d.body.fvClauses d.body.roots).filterMap fun n => (gl n).bind (groupOf[·]?)).eraseDups.mergeSort
            let read := callees.foldl (fun h j => mixHash h ((readKeys[j]?).getD 0)) (mixHash (groupKey declKey [d]) batch)
            mixHash read (mixHash (regionsFrom pre) (hash at_))
          -- (Numbered from a place none checked before has reached: the
          -- groups number from where the signatures left the unit, and a
          -- copy without room of its own would be checked in place, from
          -- the same state as the others of its batch, its variables
          -- theirs.)
          let mut start := copyAt
          while !jumpRoom (← get) pre start do start := start + 1
          groupDeltas := groupDeltas ++ (← checkEach ready.toList.zipIdx (jump := false) fun ((_, d), j) =>
            checkGroupKept kept pre (mixHash unit (hash d.name)) (groupKey 0 [d]) (keyOfCopy d (start + j)) (start + j) [d] [] localFns)
          copyAt := start + ready.size
        | _, _ => let _ ← checkEach (β := Unit) (ready.toList.map fun (_, d) => [d]) fun g => do checkMaybe g; pure #[]
    timedM "unit: late" do
      checkDups (← get).lateDups
      checkDrops (← get).lateDrops
      checkStays (← get).lateStays
    modify fun s => { s with lateDups := #[], lateDrops := #[], lateStays := #[] }
    let wholeSt := noBodies (← get)
    pure (if reachOnly then [] else [keptAs wholeStep whole wholeSt], groupDeltas)

/-- The declared types a type is made of. -/
partial def namedIn : Ty → List String
  | .var _ | .rigid _ => []
  | .con name args => name.name :: args.flatMap namedIn
  | .tuple args => args.flatMap namedIn
  | .fn params ret effs _ _ =>
    params.flatMap namedIn ++ namedIn ret ++ effs.flatMap fun (_, args) => args.flatMap namedIn
  | .ref _ t _ => namedIn t


/-- The types an implementation gives what its trait leaves to it, as
written for the elaborator: its type parameters `TypeExpr.param`, what a
type it says takes types is asked at `TypeExpr.asked`, and a type read from
what a trait leaves to the implementation of one of its conditions by
which of those it is (`TypeExpr.proj`, in the order its dictionary has
them, `context` then `extra`). None where one is not so found. -/
partial def implAssocs (im : ImplDecl) : List (String × Syntax.TypeExpr) :=
  -- (A projection's subject is the type with the trait's arguments,
  -- `(L, E, S)` of `<L as Takes<E, S>>::Taken`: so each condition's.)
  let subjects : List (String × Ty) :=
    (im.context.map fun (tr, j) => (tr.name, match (im.params[j]?).bind (fun p => im.pvars.lookup p) with
      | some id => Ty.tuple [Ty.var id]
      | none => .unit)) ++ im.extra.map fun (tr, cargs, subject) => (tr.name, Ty.tuple (subject :: cargs))
  let rec write (takes : List (Bool × Nat)) : Ty → Option Syntax.TypeExpr
    | .var id => match im.pvars.find? (·.2 == id) with
      | some (x, _) => some (.param x)
      | none => match takes.findIdx? (· == (false, id)) with
        | some i => some (.asked i)
        | none => some (.general id)
    | .con n [subject, .con tr [], .con x []] =>
      if n == .builtin Syntax.projMark then
        -- (Asked at types, `H::Got<'a>`: the type and those.)
        let (subject, asked) := match subject with
          | .con m (s :: asked) => if m == TyHead.builtin Syntax.gatMark then (s, asked) else (subject, [])
          | s => (s, [])
        let subject' := match subject with
          | .tuple _ => subject
          | t => .tuple [t]
        match subjects.findIdx? fun ((tr', s) : String × Ty) => tr' == tr.name && s.same subject' with
        | some j => do pure (.proj j x.name (← asked.mapM (write takes)))
        | none => none
      else do pure (.name n.name [← write takes subject, .name tr.name [], .name x.name []])
    | .con n args =>
      if n == lifeHead then some (.lifetime "'")
      else do pure (.name n.name (← args.mapM (write takes)))
    | .tuple args => do pure (.tuple (← args.mapM (write takes)))
    | .fn ps r effs tail _ => do
      let effs ← effs.mapM fun (e, args) => do pure (e.name, ← args.mapM (fun a => a.writtenRigid))
      let r ← write takes r
      pure (.fn (← ps.mapM (write takes)) (if tail.isSome then .performsOpen r effs else .performs r effs))
    | .ref how t _ => do
      let uniq := match how with
        | .con (.uniqH _) [] => true
        | _ => false
      pure (.ref uniq (← write takes t) none)
    | .rigid (.param name _) => some (.param name)
    | .rigid _ => none
  im.assocs.filterMap fun (x, t) => (write ((im.gatParams.lookup x).getD []) t).map (x.name, ·)

/-- Of each `x as T` in a body (an `int_as` call) where `x` or `T` is a float
and the other a scalar, by the call's identity: the machine's operation
that converts as Rust's `as` does (`Elab.floatAsBody`), by the types the
checker found of the call and of `x` (`tys`, `St.bodyTys`). -/
def floatCasts (b : Flat.Body) (tys : Array (Nat × Ty)) : M (Std.HashMap Nat String) := do
  let isAs := fun (f : Flat.ExprId) => ((b.name? f).map (·.2)).any (·.is Known.intAs)
  if !b.exprs.any (fun n => match n with | .call _ f #[_] => isAs f | _ => false) then return {}
  let tyOf : Std.HashMap Nat Ty := tys.foldl (fun m (n, t) => m.insert n t) {}
  -- (Some float, some whole number or another scalar, none otherwise.)
  let kind := fun (n : Nat) => (do
    let some t := tyOf[n]? | return none
    match ← zonk t with
    | .con h [] => pure (some (h.name == "f64" || h.name == "f32"))
    | _ => pure none : M (Option Bool))
  let mut out : Std.HashMap Nat String := {}
  for i in [0:b.exprs.size] do
    if let .call _ f #[x] := b.exprs[i]! then
      if isAs f then
        match ← kind (b.idOf x), ← kind (b.idOf i) with
        | some false, some true => out := out.insert (b.idOf i) "int_as_float"
        | some true, some false => out := out.insert (b.idOf i) "float_as_int"
        | some true, some true => out := out.insert (b.idOf i) "float_as_float"
        | _, _ => pure ()
  pure out
/-- What `as` makes: whole numbers, floats, `bool`, `char` and raw pointers. -/
def asMakes : List String := ["i8", "i16", "i32", "i64", "isize", "i128", "u8", "u16", "u32", "u64", "usize", "u128",
  "f32", "f64", "bool", "char", "Bool", "Ptr", "PtrMut"]

/-- Whether `as` may make a `t` (zonked): one of `asMakes`, or a type not
known here, a type parameter or one nothing decided, which is held to it
where it is decided (`forgedInstances`). -/
def asMay (t : Ty) : Bool :=
  match t with
  | .con h _ => asMakes.contains (bareName h.name)
  | .var _ | .rigid _ => true
  | _ => false

/-- Where the expression at `i` of `b` is: the innermost statement with a
place that has it. -/
def placeOfExpr (b : Flat.Body) (i : Nat) : Option Syntax.Here := Id.run do
  let node := b.exprs[i]!
  let mut at_ : Option (Nat × Nat) := none
  for s in [0:b.stmts.size] do
    if let .located l c inner := b.stmts[s]! then
      if b.anyStmt (· == node) inner && at_.all (fun (l0, c0) => l0 < l || (l0 == l && c0 < c)) then at_ := some (l, c)
  at_.map fun (l, c) => ⟨l, c⟩

/-- Of each `x as T` in a body (an `int_as` call), the first whose `T` is
not a number, `bool`, `char` or raw pointer (or a type parameter, which the
library's own numbers are): what `as` would forge, a callable, a reference,
a value of a type with something its functions keep true, from bits alone.
That is `transmute`'s, and `unsafe`; `as` makes none, as Rust's does not. -/
def forgedCast (b : Flat.Body) (tys : Array (Nat × Ty)) : M (Option (String × Option Syntax.Here)) := do
  let isAs := fun (f : Flat.ExprId) => ((b.name? f).map (·.2)).any (·.is Known.intAs)
  if !b.exprs.any (fun n => match n with | .call _ f #[_] => isAs f | _ => false) then return none
  let tyOf : Std.HashMap Nat Ty := tys.foldl (fun m (n, t) => m.insert n t) {}
  for i in [0:b.exprs.size] do
    if let .call _ f #[_] := b.exprs[i]! then
      if isAs f then
        let some t := tyOf[b.idOf i]? | continue
        let t ← zonk t
        unless asMay t do return some (showTy t, placeOfExpr b i)
  pure none

/-- A type parameter `as` makes is held to `asMakes` where it is decided.
Of each function, the type parameters an `x as T` in it makes: by its own
`as` (`forgedCast` lets a type parameter through), or by a call that gives
one of them to such a parameter of the function it calls. A call that makes
such a parameter a type `as` would forge is refused there, naming it: what
`fn make<T>(n: usize) -> T { n as T }` gives at `make<fn() -> i64>` is a
callable made from bits. A trait's implementation's function is called by
what the trait's solver decides, not by its name: what its type parameters
are is not held at a call, so its own `as` of one is refused. -/
def forgedInstances : M Unit := do
  let s ← get
  -- (The functions of implementations of traits.)
  let mut dispatched : Std.HashSet FnName := {}
  for im in s.impls do
    for m in (s.traitFns? im.trait.base).getD [] do
      if let some f := s.fn? (Syntax.implFnName im.trait.spelled im.head m) then dispatched := dispatched.insert f
  -- (By function, the parameters its own `as` makes; and each call of a
  -- named function with what it makes each of the callee's parameters.)
  let mut makes : Std.HashMap FnName (List String) := {}
  let mut calls : Array (FnName × Flat.Body × Nat × FnName × List (String × Ty)) := #[]
  for (i, b) in s.decidedFns.toList do
    let some f := s.fnI? (.glob i) | continue
    let isAs := fun (e : Flat.ExprId) => ((b.name? e).map (·.2)).any (·.is Known.intAs)
    let insts := ((s.bodyInsts[f]?).getD #[]).filter fun (_, ks) => ks.any fun (k, _) => match k with
      | .param _ => true
      | _ => false
    let hasAs := b.exprs.any (fun n => match n with | .call _ e #[_] => isAs e | _ => false)
    if !hasAs && insts.isEmpty then continue
    if hasAs then
      let tyOf : Std.HashMap Nat Ty := ((s.bodyTys[f]?).getD #[]).foldl (fun m (n, t) => m.insert n t) {}
      for j in [0:b.exprs.size] do
        if let .call _ e #[_] := b.exprs[j]! then
          if isAs e then
            if let some t := tyOf[b.idOf j]? then
              if let .rigid (.param n _) ← zonk t then
                if dispatched.contains f then
                  throwThe Syntax.Said
                    { msg := s!"`as` makes `{n}`, a type parameter of a trait's implementation: what it is where the implementation is used is not checked, and `as` makes a number, `bool`, `char` or raw pointer, not whatever type it may be (a value made from bits alone would be forged)"
                      at_ := placeOfExpr b j, inFn := some f.name }
                unless ((makes[f]?).getD []).contains n do makes := makes.insert f (n :: (makes[f]?).getD [])
    if insts.isEmpty then continue
    let mut index : Std.HashMap Nat Nat := {}
    for j in [0:b.exprs.size] do index := index.insert (b.idOf j) j
    for (node, ks) in insts do
      let some j := index[node]? | continue
      let some (_, x) := b.name? j | continue
      let some g := s.fnI? x | continue
      let mut ps : List (String × Ty) := []
      for (k, t) in ks do
        if let (.param p, some t) := (k, t) then ps := ps ++ [(p, ← zonk t)]
      calls := calls.push (f, b, j, g, ps)
  -- (Through calls, until none adds one.)
  let mut going := true
  while going do
    going := false
    for (f, _, _, g, ps) in calls do
      let made := (makes[g]?).getD []
      for (p, t) in ps do
        if made.contains p then
          if let .rigid (.param n _) := t then
            unless ((makes[f]?).getD []).contains n do
              makes := makes.insert f (n :: (makes[f]?).getD [])
              going := true
  for (f, b, j, g, ps) in calls do
    let made := (makes[g]?).getD []
    for (p, t) in ps do
      if made.contains p then
        if !asMay t then
          throwThe Syntax.Said
            { msg := s!"`{Syntax.lastSegment g.name}` makes its `{p}` with `as`, and here `{p}` is `{showTy t}`: `as` makes a number, `bool`, `char` or raw pointer; a value of it made from bits alone would be forged (that is `transmute`'s, in `unsafe`)"
              at_ := placeOfExpr b j, inFn := some f.name }
        if let .rigid (.param n _) := t then
          if dispatched.contains f then
            throwThe Syntax.Said
              { msg := s!"`{Syntax.lastSegment g.name}` makes its `{p}` with `as`, and here `{p}` is `{n}`, a type parameter of a trait's implementation: what it is where the implementation is used is not checked, and `as` makes a number, `bool`, `char` or raw pointer, not whatever type it may be (a value made from bits alone would be forged)"
                at_ := placeOfExpr b j, inFn := some f.name }


/-- What the checker tells the elaborator, once every item is checked. -/
def finish : M Elab.Blocks := fun st => Trace.timed "check: finish" fun _ => (show M Elab.Blocks from do
    -- One who calls a `pub` function has to be able to write its type.
    let info := (← get).modules
    for f in info.pubFns do
      if let some scheme := (((← get).fn? f).bind ((← get).fns[·]?)) then
        let t ← zonk (← instantiate scheme)
        for n in namedIn t do
          -- (A type's own function is named through the type: where the
          -- type cannot be written, neither can the function, `pub` or not.)
          if info.ownerOf f == some n then continue
          if let some home := info.privTypes.lookup n then
            if info.homes.lookup f == some home then
              throw s!"`{Syntax.lastSegment f}` is `pub`, but its type, `{showTy t}`, has `{Syntax.lastSegment n}` in it, which is private to its module: one who calls `{Syntax.lastSegment f}` could not write that type (`pub struct` with fields that are not `pub` keeps what is inside private)"
    unless (((((← get).fn? "main").bind ((← get).fnBounds.lookup ·))).getD 0) == 0 do
      throw "`main` needs a trait of a type that nothing decides"
    match (((← get).fn? ("main")).bind ((← get).fns[·]?)) with
    | none => pure ()
    | some scheme =>
      match ← zonk (← instantiate scheme) with
      | .fn ps r effs _ _ =>
        unless ps.isEmpty do throw "`main` takes no arguments"
        -- (What runs it answers some: spec-freeze.md §5 Q5.)
        let beyond := beyondRow effs ((← hostRow).getD [])
        unless beyond.isEmpty do
          throw s!"`main` performs effects that nothing handles: {showEffs beyond}"
        -- Nothing uses what the program gives.
        modify fun s => { s with pos := none, drops := #[] }
        mustDrop r "the result of `main` is let go when the program ends"
        checkDrops (← get).drops
      | _ => pure ()
    let s ← get
    let mut links : List (Nat × Nat) := []
    -- (The blocks given to run in an environment, by the root of what they
    -- capture: found once, not for each block that was not run.)
    let mut byRoot : Std.HashMap Nat (List Nat) := {}
    for (owner, c) in s.blockCaps do
      if owner != 0 && s.envBlocks.contains owner then
        let root ← findCap c
        let had := byRoot.getD root []
        unless had.contains owner do byRoot := byRoot.insert root (owner :: had)
    for (id, cap) in s.unrun do
      let root ← findCap cap
      let owners := (byRoot.getD root []).filter (· != id)
      if let [owner] := owners then links := (id, owner) :: links
    -- A block taken to be given one particular block, where in the end it
    -- may be given another, lets go of whatever it is given.
    let mut unlinked : Array (Ty × Syntax.Said) := #[]
    for (id, owner, input, why) in s.assumedLinks do
      unless links.contains (id, owner) do unlinked := unlinked.push (input, why)
    -- (What such a block lets go of, nothing destroys.)
    checkDrops unlinked (callables := true)
    -- (Each function's arity, found once.)
    let arityBy : Std.HashMap String Nat := s.methods.fold (fun m n sig => m.insert n.name sig.params.length) {}
    let implEs := (s.impls.toList.map fun im =>
      let names := (s.traitFns? im.trait.base).getD []
      (⟨im.dictFn, names.map fun m =>
        (let f := Syntax.implFnName im.trait.spelled im.head m; (s.fn? f).getD ⟨f, 0, false⟩,
          if im.trait == Syntax.destroyKey then 1
          else arityBy.getD m 0), im.trait.base⟩ :
        Elab.ImplE)) ++ [({ dictFn := ← fnName Syntax.markerDict, methods := [] } : Elab.ImplE)]
    -- How each type is destroyed, for the elaborator to write the function:
    -- its own `Drop` first, if it has one, and then for each constructor
    -- which fields are destroyed, each by how its type is.
    let mut destroys : Array Elab.Destroy := #[]
    for im in s.impls do
      if im.trait == Syntax.destroyKey then
        let givens : Traits.Givens Syntax.TraitKey ← im.context.mapM fun (c, j) => do pure (← plainKey c.name, j)
        let place := fun (j : Nat) => (im.context.idxOf? (.builtin Syntax.destroyTrait, j)).map Elab.DictE.param
        let arity := im.params.length
        let hook := if s.kimpls.has Syntax.dropKey im.head then
            (Traits.solveIx s.kimpls givens 1000 Syntax.dropKey
              (.con im.head ((List.range arity).map Traits.STy.var))).map (toDictE s.impls)
          else none
        let mut ctors : List (String × List (Option Elab.DictE)) := []
        -- (A `[T; N]`: each of its elements.)
        if im.head == .named "Fixed" then ctors := [("%each", [place 0])]
        else if let .tuple _ := im.head then
          ctors := [("", (List.range arity).map place)]
        else if let some decl := (match im.head with | .named n => ((s.head? n).bind (s.types[·]?)) | _ => none) then
          for c in decl.ctors do
            if let some sig := ((s.head? c).bind (s.ctors[·]?)) then
              -- A field's type, as the solver knows types: a parameter of
              -- the type by its place among them.
              let places := (List.range arity).filter fun j => sig.kinds[j]? != some true && sig.rows[j]? != some true
              let sty := fieldSTy sig.tvars places
              let mut parts : List (Option Elab.DictE) := []
              for f in sig.fields do
                let plain := (freeTys f).isEmpty && !(← needsDestroying [] f (callables := true))
                parts := parts ++ [if plain then none
                  else (Traits.solveIx s.kimpls givens 1000 Syntax.destroyKey (sty f)).map (toDictE s.impls)]
              ctors := ctors ++ [(c, parts)]
        destroys := destroys.push ⟨im.head, im.context.length, hook, im.head == .named "Fixed", ctors⟩
    let traitInfo : Elab.TraitInfo :=
      { names := s.modules.names
        dicts := s.dictTable.toList
        methods := s.methodCalls.toList
        bounded := s.fnBounds
        impls := implEs
        drops := s.dropSites.toList
        destroys := destroys.toList
        dictTypes := s.dictTypes
        assocs := s.impls.foldl (fun m im => m.insert im.dictFn (implAssocs im)) {} }
    let places := s.adjust.foldl (fun (m : Std.HashMap FnName (List (Nat × Nat × Ident))) d => match d with
      | .place owner l c x => m.insert owner ((m.getD owner []) ++ [(l, c, x)])
      | _ => m) {}
    -- (Each body with the coercions applied in it written out where they
    -- are, as calls of them: some are found only once the bounds are met.)
    -- (And each literal found of a type made of it, `u8_of(200)`.)
    let cs := Elab.firstOf s.coercions.toList
    let lits : Std.HashMap (FnName × Nat) Elab.LitAs := s.scalarLits.foldl (fun m (f, e, t) => m.insert (f, e) t) {}
    let owners : Std.HashSet FnName := s.scalarLits.foldl (fun m (f, _, _) => m.insert f) {}
    -- (And each borrow of a field and field read by name written out,
    -- `Elab.unfieldBody`.)
    let info : Elab.FieldInfo :=
      { shapes := Elab.firstOf (s.fieldTable.toList.map fun (id, rest) => (id, rest))
        reads := Elab.firstOf s.fieldReads.toList
        packs := Elab.firstOf s.packs.toList
        derefs := .ofList s.derefReads.toList }
    let taking : Std.HashSet Nat := .ofList s.given.toList
    -- (And each `x as T` of a float written as the operation that converts
    -- it, `Elab.floatAsBody`.)
    let mut casts : Std.HashMap Nat (Std.HashMap Nat String) := {}
    for (i, b) in s.decidedFns.toList do
      if let some f := s.fnI? (.glob i) then
        let c ← floatCasts b ((s.bodyTys[f]?).getD #[])
        if let some (t, at_) ← forgedCast b ((s.bodyTys[f]?).getD #[]) then
          throwThe Syntax.Said { msg := s!"`as` makes a number, `bool`, `char` or raw pointer, not a `{t}`: a value of it made from bits alone would be forged (that is `transmute`'s, in `unsafe`)", at_, inFn := some f.name }
        if !c.isEmpty then casts := casts.insert i c
    forgedInstances
    let bodies := s.decidedFns.fold (fun m i b =>
      let f := s.fnI? (.glob i)
      let n := (f.map (·.name)).getD ""
      -- (What is made from here on known apart from what the checker made.)
      let b := { b with idTop := max b.idTop Syntax.Flat.elabIdBase }
      let b := match f with
        | some f => if owners.contains f then Elab.scalarBody s.modules.names lits f b else b
        | none => b
      let b := match casts[i]? with
        | some c => Elab.floatAsBody s.modules.names c b
        | none => b
      let b := if cs.isEmpty then b else Elab.coerceFn cs n b
      match f with
      | some f => m.insert f (Elab.givenBody taking (Elab.unfieldBody info b))
      | none => m) {}
    -- (Each expression's type as the program has it once checked: what a
    -- trait or a later group decided of it too.)
    -- (What each type read from an implementation that takes types is
    -- asked at, as the program has it once checked.)
    let mut projAt : Std.HashMap Nat (Nat × String × List Ty) := {}
    for (v, (j, x, asked)) in s.projAt.toList do
      projAt := projAt.insert v (j, x, ← asked.mapM zonk)
    let mut nodeTys : Std.HashMap FnName (Std.HashMap Nat Syntax.TypeExpr) := {}
    for (n, tys) in s.bodyTys.toList do
      let mut m : Std.HashMap Nat Syntax.TypeExpr := {}
      for (e, t) in tys do
        let t ← zonk t
        -- (Each decided type entered in the table, as each key's is.)
        registerTy t
        if let some w := t.writtenRigid projAt then m := m.insert e w
      nodeTys := nodeTys.insert n m
    -- (And each function's type.)
    for (_, sc) in (← get).fns.toList do registerTy (← zonk sc.ty)
    let mut nodeInsts : Std.HashMap FnName (Std.HashMap Nat (List (Syntax.InstKey × Option Syntax.TypeExpr))) := {}
    for (n, is) in s.bodyInsts.toList do
      let mut m : Std.HashMap Nat (List (Syntax.InstKey × Option Syntax.TypeExpr)) := {}
      for (e, ts) in is do
        m := m.insert e (← ts.mapM fun (p, t) => do
          match t with
          | some t => pure (p, (← zonk t).writtenRigid projAt)
          | none => pure (p, none))
      nodeInsts := nodeInsts.insert n m
    pure { names := { (← get).modules.names with nodes := (← get).tyIds.map }
           bodies, places, nodeTys, nodeInsts
           traits := traitInfo.index
           sites := s.siteTable, siteTypes := s.siteTypes }).run st

/-- The state with the types of the table of names (`Syntax.Names.nodes`) it
does not have yet: what an earlier compile went on to, which this one goes
on from. -/
def withTable (s : St) (modules : Syntax.ModuleInfo) : St :=
  { s with tyIds := { map := modules.names.nodes.fold (fun m i n => m.insertIfNew i n) s.tyIds.map } }

/-- Check a whole program. Gives what the elaborator needs to know about its
blocks: which take an argument they do not name, and for each that is handed a
block which was not run, the identity of that block if it can only be one. The
elaborator then lets those two share what they capture. -/
def checkProgram (items : List Syntax.Item) (modules : Syntax.ModuleInfo := {}) :
    Except String Elab.Blocks := do
  let action : M Elab.Blocks := do
    modify fun s => { withTable s modules with modules }
    let _ ← checkItems items
    finish
  let (blocks, _) ← (action.runE {}).mapError (·.render)
  pure blocks

/-- What is known once some items are checked: for a program that is checked
after them, against what they declare. -/
def checkFirst (items : List Syntax.Item) (modules : Syntax.ModuleInfo := {}) :
    Except String St := do
  let action : M Unit := do
    modify fun s => { withTable s modules with modules }
    let _ ← checkItems items
  let (_, st) ← (action.runE {}).mapError (·.render)
  pure st

/-- Like `checkFirst`, starting from an already-checked state `first` (used by
checks that append extra items to the prelude without re-checking it). -/
def checkFirstFrom (first : St) (items : List Syntax.Item) (modules : Syntax.ModuleInfo := {}) :
    Except String St := do
  let action : M Unit := do
    modify fun s => { withTable s modules with modules, ownItems := false }
    let _ ← checkItems items
  let (_, st) ← (action.runE first).mapError (·.render)
  pure st

/-- Check a program's units, each a module, in the order given, which has a
module after those it uses: each unit's declarations and groups are checked
after the units before it, and keyed by what they and those were made from
(and, with each unit, what it reads of the program's modules besides its own
items), so what an earlier check kept of a unit is taken from there where
neither it nor any unit before it changed. Each unit with its id: its key's
hash, of which its steps are jobs (`Kept`). -/
def checkUnitsKept (first : St) (units : List (List Syntax.Item × UInt64 × UInt64)) (modules : Syntax.ModuleInfo)
    (seed : UInt64) (kept : Kept) (own : Bool := true) (library : Nat := 0)
    (groupsKept : Option Deltas := none) :
    Except Syntax.Said (Elab.Blocks × KeptMade × KeptMade × Array (UInt64 × Jobs.Kept JobOut)) := do
  -- (What each unit's jobs added, kept where asked.)
  let deltasOf := fun (_ : Nat) => groupsKept
  let action : M (Elab.Blocks × KeptMade × KeptMade × Array (UInt64 × Jobs.Kept JobOut)) := do
    modify fun s => { withTable s modules with modules, ownItems := own }
    let mut groupsMade : Array (UInt64 × Jobs.Kept JobOut) := #[]
    let mut key := seed
    let mut made : KeptMade := []
    -- (What the first `library` units made: the library's modules, which
    -- every program that begins with them can take.)
    let mut shared : KeptMade := []
    for ((u, info, unit), k) in units.zipIdx do
      let before ← modifyGet fun s => (s, {})
      let ((mine, ds), after) ← match Trace.timed s!"check unit {k}" fun _ =>
          (checkItems u (mixHash key info) kept (deltasOf k) (unit := unit)).runE before with
        | .ok r => pure r
        | .error e => throwThe Syntax.Said e
      set after
      groupsMade := groupsMade ++ ds
      if let some (_, k) := mine.head? then key := k.own
      made := mine ++ made
      if k < library then shared := mine ++ shared
    pure (← finish, made, shared, groupsMade)
  let (r, _) ← action.runE first
  pure r

end Glorious.Check
