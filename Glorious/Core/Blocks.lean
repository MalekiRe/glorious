module

public import Glorious.Core.Ast

/-!
# Blocks: functions named at one place, written where they are called

`if`, `else`, `match`, a loop's body: what the language makes control flow
of is a closure given to a function, and a closure is a function of its
own, which the program makes and calls. A function the program names at one
place only (a closure made once, nowhere else, `namedOnce`) that is called
where it is made, its closure known there, is a block of the function it is
made in: here the call of it is made a `Tm.case`, its clauses written in
place, run in this environment. No closure is made for the call, and the
machines run it with no activation of its own.

Nothing here knows any function by name: what is a block is what the
program's text names once.

In the clauses of a block whose value the function goes on with
(`Tm.case`, not `Tm.caseTail`), nothing ends the activation: each last call
is made a call and what it gives given back (`untail`), so that the
activation's locals are still there when the block gives its value (what
the Rust VM relies on, `Instr::Block`).

The clauses' locals: the block's environment's, then what its patterns
bind and its own, numbered on (`rename`); their layouts the same
(`Clause.lays`).
-/

@[expose] public section

namespace Glorious.Core

/-- How many places of the program name each function: as a closure made,
a handler's completion or arm. -/
partial def namedAt (p : Program) : Std.HashMap Nat Nat := Id.run do
  let mut out : Std.HashMap Nat Nat := {}
  for F in p.fns do
    for c in F.clauses do
      out := go out c.body
  go out p.main
where
  bump (m : Std.HashMap Nat Nat) (f : Nat) : Std.HashMap Nat Nat := m.insert f (m.getD f 0 + 1)
  go (m : Std.HashMap Nat Nat) : Tm → Std.HashMap Nat Nat
    | .let_ (.closure f _) b => go (bump m f) b
    | .handle r ops _ _ b => go (ops.foldl (fun m (_, a) => bump m a) (bump m r)) b
    | .handleTail r ops _ _ => ops.foldl (fun m (_, a) => bump m a) (bump m r)
    | .case _ cs b => go (cs.foldl (fun m c => go m c.body) m) b
    | .caseTail _ cs => cs.foldl (fun m c => go m c.body) m
    | .repeat r ops _ b => go (ops.foldl (fun m (_, a) => bump m a) (bump m r)) b
    | .let_ _ b | .call _ _ b | .host _ _ b | .mem _ _ b | .perform _ _ b | .label _ b | .guard _ _ b
    | .cancel _ b | .cell _ _ b | .cellL _ _ _ b | .lend _ _ _ _ _ b => go m b
    | _ => m

/-- The functions on a cycle of naming (one makes a closure of the next):
those whose writing in place could go on without end. Strongly connected
components (Tarjan's, without recursion), each of more than one, or one
that names itself. -/
def cyclicFns (p : Program) : Std.HashSet Nat := Id.run do
  let n := p.fns.size
  let edges : Array (Array Nat) := p.fns.map fun F =>
    (F.clauses.foldl (fun m c => namedAt.go m c.body) {}).fold (fun a h _ => if h < n then a.push h else a) #[]
  let mut index : Array (Option Nat) := Array.replicate n none
  let mut low : Array Nat := Array.replicate n 0
  let mut onStack : Array Bool := Array.replicate n false
  let mut stack : Array Nat := #[]
  let mut next := 0
  let mut out : Std.HashSet Nat := {}
  for root in List.range n do
    if index[root]!.isSome then continue
    -- (Each frame: a function and how many of its edges are gone through.)
    let mut work : Array (Nat × Nat) := #[(root, 0)]
    index := index.set! root (some next)
    low := low.set! root next
    next := next + 1
    stack := stack.push root
    onStack := onStack.set! root true
    while !work.isEmpty do
      let (v, i) := work.back!
      let es := edges[v]!
      if h : i < es.size then
        work := work.set! (work.size - 1) (v, i + 1)
        let w := es[i]
        match index[w]! with
        | none =>
          index := index.set! w (some next)
          low := low.set! w next
          next := next + 1
          stack := stack.push w
          onStack := onStack.set! w true
          work := work.push (w, 0)
        | some iw => if onStack[w]! then low := low.set! v (min low[v]! iw)
      else
        work := work.pop
        if let some (u, _) := work.back? then low := low.set! u (min low[u]! low[v]!)
        if low[v]! == index[v]!.getD 0 then
          let mut comp : Array Nat := #[]
          let mut going := true
          while going do
            let w := stack.back!
            stack := stack.pop
            onStack := onStack.set! w false
            comp := comp.push w
            going := w != v
          if comp.size > 1 || edges[v]!.contains v then
            out := out.insertMany comp
  pure out

/-- How many locals a pattern binds. -/
partial def Pat.bindCount : Pat → Nat
  | .bind => 1
  | .ctor _ ps => (ps.map Pat.bindCount).sum
  | _ => 0

/-- Each local `i` of a computation made `f i`: an atom, or, where it is
read a field of (`Place`), the local it is (`v`). -/
partial def Tm.rename (f : Nat → Atom) (v : Nat → Nat) : Tm → Tm
  | .ret a => .ret (atom a)
  | .let_ rhs b => .let_ (rhsOf rhs) (b.rename f v)
  | .call g as b => .call (atom g) (as.map atom) (b.rename f v)
  | .tail g as => .tail (atom g) (as.map atom)
  | .handle r ops cs th b => .handle r ops (cs.map atom) (atom th) (b.rename f v)
  | .raise op as => .raise op (as.map atom)
  | .perform op as b => .perform op (as.map atom) (b.rename f v)
  | .label th b => .label (atom th) (b.rename f v)
  | .handleTail r ops cs th => .handleTail r ops (cs.map atom) (atom th)
  | .labelTail th => .labelTail (atom th)
  | .guard c th b => .guard (atom c) (atom th) (b.rename f v)
  | .guardTail c th => .guardTail (atom c) (atom th)
  | .cancel k b => .cancel (atom k) (b.rename f v)
  | .cell i th b => .cell (atom i) (atom th) (b.rename f v)
  | .cellTail i th => .cellTail (atom i) (atom th)
  | .cellL l i th b => .cellL l (atom i) (atom th) (b.rename f v)
  | .cellTailL l i th => .cellTailL l (atom i) (atom th)
  | .lend u r th pre post b => .lend u (atom r) (atom th) (pre.map atom) (post.map atom) (b.rename f v)
  | .mem op as b => .mem op (as.map atom) (b.rename f v)
  | .host id as b => .host id (as.map atom) (b.rename f v)
  | .case as cs b => .case (as.map atom) (cs.map fun c => { c with body := c.body.rename f v }) (b.rename f v)
  | .caseTail as cs => .caseTail (as.map atom) (cs.map fun c => { c with body := c.body.rename f v })
  | .repeat r ops cs b => .repeat r ops (cs.map atom) (b.rename f v)
where
  atom : Atom → Atom
    | .var i => f i
    | a => a
  rhsOf : Rhs → Rhs
    | .atom a => .atom (atom a)
    | .prim p as => .prim p (as.map atom)
    | .construct t as => .construct t (as.map atom)
    | .place pl => .place { pl with var := v pl.var }
    | .closure g cs => .closure g (cs.map atom)

/-- A clause's computation, its locals from `n` on, with nothing that ends the
activation: each last call a call whose value is given back, each scope in
the last place one whose value is (`ret` laid out as `l`, appended to the
clause's layouts `lays` for each such local). -/
partial def untail (n : Nat) (l : Laid) (lays : Array Laid) (plain : Array Bool) (retPlain : Bool) :
    Tm → Tm × Array Laid × Array Bool
  | .tail g as => (.call g as (.ret (.var n)), lays.push l, plain.push retPlain)
  | .handleTail r ops cs th => (.handle r ops cs th (.ret (.var n)), lays.push l, plain.push retPlain)
  | .labelTail th => (.label th (.ret (.var n)), lays.push l, plain.push retPlain)
  | .guardTail c th => (.guard c th (.ret (.var n)), lays.push l, plain.push retPlain)
  | .cellTail i th => (.cell i th (.ret (.var n)), lays.push l, plain.push retPlain)
  | .cellTailL cl i th => (.cellL cl i th (.ret (.var n)), lays.push l, plain.push retPlain)
  | .caseTail as cs =>
    let cs := cs.map fun c =>
      let binds := (c.pats.map patBinds).sum
      let (body, lays, plain) := untail (n + binds) l c.lays c.plain retPlain c.body
      { c with body, lays, plain }
    (.case as cs (.ret (.var n)), lays.push l, plain.push retPlain)
  -- (A block within: its clauses give back to it; only what goes on after
  -- it is in this one's last place.)
  | .case as cs b => step (.case as cs) b
  | .let_ r b => step (.let_ r) b
  | .call g as b => step (.call g as) b
  | .handle r ops cs th b => step (.handle r ops cs th) b
  | .perform op as b => step (.perform op as) b
  | .label th b => step (.label th) b
  | .guard c th b => step (.guard c th) b
  | .cancel k b => step (.cancel k) b
  | .cell i th b => step (.cell i th) b
  | .cellL cl i th b => step (.cellL cl i th) b
  | .lend u r th pre post b => step (.lend u r th pre post) b
  | .mem op as b => step (.mem op as) b
  | .host id as b => step (.host id as) b
  | t => (t, lays, plain)
where
  step (mk : Tm → Tm) (b : Tm) : Tm × Array Laid × Array Bool :=
    let (b, lays, plain) := untail (n + 1) l lays plain retPlain b
    (mk b, lays, plain)
  patBinds : Pat → Nat
    | .bind => 1
    | .ctor _ ps => (ps.map patBinds).sum
    | _ => 0

/-- How big a term is: its nodes along the way. -/
def Tm.size : Tm → Nat
  | .let_ _ b | .call _ _ b | .host _ _ b | .mem _ _ b | .perform _ _ b | .handle _ _ _ _ b | .label _ b
  | .guard _ _ b | .cancel _ b | .cell _ _ b | .cellL _ _ _ b | .lend _ _ _ _ _ b | .case _ _ b | .repeat _ _ _ b => 1 + b.size
  | _ => 1

/-- Whether local `j` is read anywhere in a term. -/
partial def Tm.uses (j : Nat) : Tm → Bool
  | .ret a => at_ a
  | .let_ rhs b => rhsUses rhs || b.uses j
  | .call f as b | .perform _ (f :: as) b => at_ f || as.any at_ || b.uses j
  | .perform _ [] b => b.uses j
  | .tail f as => at_ f || as.any at_
  | .handle _ _ cs th b => cs.any at_ || at_ th || b.uses j
  | .raise _ as => as.any at_
  | .label th b | .cancel th b => at_ th || b.uses j
  | .handleTail _ _ cs th => cs.any at_ || at_ th
  | .labelTail th => at_ th
  | .guard c th b | .cell c th b | .cellL _ c th b => at_ c || at_ th || b.uses j
  | .guardTail c th | .cellTail c th | .cellTailL _ c th => at_ c || at_ th
  | .lend _ r th pre post b => at_ r || at_ th || pre.any at_ || post.any at_ || b.uses j
  | .mem _ as b | .host _ as b => as.any at_ || b.uses j
  | .case as cs b => as.any at_ || cs.any (·.body.uses j) || b.uses j
  | .caseTail as cs => as.any at_ || cs.any (·.body.uses j)
  | .repeat _ _ cs b => cs.any at_ || b.uses j
where
  at_ : Atom → Bool
    | .var i => i == j
    | .int _ => false
  rhsUses : Rhs → Bool
    | .atom a => at_ a
    | .prim _ as | .construct _ as | .closure _ as => as.any at_
    | .place pl => pl.var == j

/-- Each closure made that nothing reads (its calls written in place) made
nothing: the unit, where it was, so the locals after keep their numbers. -/
partial def Tm.unmade (n : Nat) : Tm → Tm
  | .let_ (.closure g cs) b =>
    let b := b.unmade (n + 1)
    if b.uses n then .let_ (.closure g cs) b else .let_ (.construct 0 []) b
  | .let_ r b => .let_ r (b.unmade (n + 1))
  | .call f as b => .call f as (b.unmade (n + 1))
  | .handle r ops cs th b => .handle r ops cs th (b.unmade (n + 1))
  | .perform op as b => .perform op as (b.unmade (n + 1))
  | .label th b => .label th (b.unmade (n + 1))
  | .guard c th b => .guard c th (b.unmade (n + 1))
  | .cancel k b => .cancel k (b.unmade (n + 1))
  | .cell i th b => .cell i th (b.unmade (n + 1))
  | .cellL l i th b => .cellL l i th (b.unmade (n + 1))
  | .lend u r th pre post b => .lend u r th pre post (b.unmade (n + 1))
  | .mem op as b => .mem op as (b.unmade (n + 1))
  | .host id as b => .host id as (b.unmade (n + 1))
  | .case as cs b => .case as (clauses n cs) (b.unmade (n + 1))
  | .caseTail as cs => .caseTail as (clauses n cs)
  | .repeat r ops cs b => .repeat r ops cs (b.unmade n)
  | t => t
where
  clauses (n : Nat) (cs : List Clause) : List Clause :=
    cs.map fun c => { c with body := c.body.unmade (n + (c.pats.map Pat.bindCount).sum) }

/-- A block of one clause that tests nothing (each pattern `_` or a name)
is a stretch of straight code: its clause written where the block is, what
its patterns name the arguments themselves, and what it gives back the
value the block's result was (`flat`). -/
def Clause.plainOnly (c : Clause) : Bool :=
  c.pats.all (fun q => match q with | .wild | .bind => true | _ => false) && ends c.body
where
  /-- Whether the computation gives its value back by `ret` only (or not at
  all): not a loop's, whose value comes from its handler's arms. -/
  ends : Tm → Bool
    | .repeat .. => false
    | .let_ _ b | .call _ _ b | .handle _ _ _ _ b | .perform _ _ b | .label _ b | .guard _ _ b
    | .cancel _ b | .cell _ _ b | .cellL _ _ _ b | .lend _ _ _ _ _ b | .mem _ _ b | .host _ _ b
    | .case _ _ b => ends b
    | _ => true

/-- Each block's clause in a computation with `ins` (and `insP`) put among
its layouts at `n`: where locals are put before those numbered from `n`. -/
partial def Tm.relay (n : Nat) (ins : Array Laid) (insP : Array Bool) : Tm → Tm
  | .case as cs b => .case as (cs.map clause) (b.relay n ins insP)
  | .caseTail as cs => .caseTail as (cs.map clause)
  | .repeat r ops cs b => .repeat r ops cs (b.relay n ins insP)
  | .let_ r b => .let_ r (b.relay n ins insP)
  | .call f as b => .call f as (b.relay n ins insP)
  | .handle r ops cs th b => .handle r ops cs th (b.relay n ins insP)
  | .perform op as b => .perform op as (b.relay n ins insP)
  | .label th b => .label th (b.relay n ins insP)
  | .guard c th b => .guard c th (b.relay n ins insP)
  | .cancel k b => .cancel k (b.relay n ins insP)
  | .cell i th b => .cell i th (b.relay n ins insP)
  | .cellL l i th b => .cellL l i th (b.relay n ins insP)
  | .lend u r th pre post b => .lend u r th pre post (b.relay n ins insP)
  | .mem op as b => .mem op as (b.relay n ins insP)
  | .host id as b => .host id as (b.relay n ins insP)
  | t => t
where
  clause (c : Clause) : Clause :=
    { c with body := c.body.relay n ins insP
             lays := c.lays.extract 0 n ++ ins ++ c.lays.extract n c.lays.size
             plain := c.plain.extract 0 n ++ insP ++ c.plain.extract n c.plain.size }

/-- A clause's computation, its locals from `n` on laid out as `lays`, each
block of one clause that tests nothing written as straight code, its
locals among this one's (`Clause.plainOnly`): then the rest numbered on
after them. -/
partial def Tm.flat (n : Nat) (lays : Array Laid) (plain : Array Bool) : Tm → Tm × Array Laid × Array Bool
  | .case as [cl] b =>
    if cl.plainOnly then
      -- (The clause's own locals: what its patterns name, then its own, as
      -- many as its layouts have past the block's environment.)
      let k := cl.lays.size - n
      let names := (cl.pats.zip as).filterMap fun (q, a) => match q with | .bind => some a | _ => none
      let shift := fun (i : Nat) => if i ≥ n then i + k else i
      let b := (b.rename (fun i => .var (shift i)) shift).relay n (cl.lays.extract n cl.lays.size)
        (cl.plain.extract n cl.plain.size)
      let rlay := (lays[n]?).getD ⟨.nothing, 0, 1⟩
      let rplain := (plain[n]?).getD false
      let lays := lays.extract 0 n ++ cl.lays.extract n cl.lays.size ++ #[rlay] ++ lays.extract (n + 1) lays.size
      let plain := plain.extract 0 n ++ cl.plain.extract n cl.plain.size ++ #[rplain] ++ plain.extract (n + 1) plain.size
      let body := names.foldr (fun a t => .let_ (.atom a) t) (onto cl.body b)
      Tm.flat n lays plain body
    else
      let cl := clause n cl
      let (b, lays, plain) := Tm.flat (n + 1) lays plain b
      (.case as [cl] b, lays, plain)
  | .caseTail as [cl] =>
    if cl.plainOnly then
      let names := (cl.pats.zip as).filterMap fun (q, a) => match q with | .bind => some a | _ => none
      let lays := lays.extract 0 n ++ cl.lays.extract n cl.lays.size
      let plain := plain.extract 0 n ++ cl.plain.extract n cl.plain.size
      Tm.flat n lays plain (names.foldr (fun a t => .let_ (.atom a) t) cl.body)
    else (.caseTail as [clause n cl], lays, plain)
  | .case as cs b =>
    let (b, lays, plain) := Tm.flat (n + 1) lays plain b
    (.case as (cs.map (clause n)) b, lays, plain)
  | .caseTail as cs => (.caseTail as (cs.map (clause n)), lays, plain)
  | .repeat r ops cs b =>
    let (b, lays, plain) := Tm.flat n lays plain b
    (.repeat r ops cs b, lays, plain)
  | .let_ r b => step (.let_ r) b
  | .call f as b => step (.call f as) b
  | .handle r ops cs th b => step (.handle r ops cs th) b
  | .perform op as b => step (.perform op as) b
  | .label th b => step (.label th) b
  | .guard c th b => step (.guard c th) b
  | .cancel k b => step (.cancel k) b
  | .cell i th b => step (.cell i th) b
  | .cellL l i th b => step (.cellL l i th) b
  | .lend u r th pre post b => step (.lend u r th pre post) b
  | .mem op as b => step (.mem op as) b
  | .host id as b => step (.host id as) b
  | t => (t, lays, plain)
where
  step (mk : Tm → Tm) (b : Tm) : Tm × Array Laid × Array Bool :=
    let (b, lays, plain) := Tm.flat (n + 1) lays plain b
    (mk b, lays, plain)
  /-- A block's clause, its own blocks written so. -/
  clause (n : Nat) (cl : Clause) : Clause :=
    let (body, lays, plain) := Tm.flat (n + (cl.pats.map Pat.bindCount).sum) cl.lays cl.plain cl.body
    { cl with body, lays, plain }
  /-- A clause's computation, what it gives back the value `b` goes on with
  (its first local). -/
  onto (t b : Tm) : Tm :=
    match t with
    | .ret a => .let_ (.atom a) b
    | .let_ r t => .let_ r (onto t b)
    | .call f as t => .call f as (onto t b)
    | .handle r ops cs th t => .handle r ops cs th (onto t b)
    | .perform op as t => .perform op as (onto t b)
    | .label th t => .label th (onto t b)
    | .guard c th t => .guard c th (onto t b)
    | .cancel k t => .cancel k (onto t b)
    | .cell i th t => .cell i th (onto t b)
    | .cellL l i th t => .cellL l i th (onto t b)
    | .lend u r th pre post t => .lend u r th pre post (onto t b)
    | .mem op as t => .mem op as (onto t b)
    | .host id as t => .host id as (onto t b)
    | .case as cs t => .case as cs (onto t b)
    -- (What ends otherwise, a raise, goes on to nothing.)
    | t => t

/-- Each block's clause in a computation with the layout at `n` taken out:
where the local numbered `n` is no more, those after it one lower. -/
partial def Tm.unrelay (n : Nat) : Tm → Tm
  | .case as cs b => .case as (cs.map clause) (b.unrelay n)
  | .caseTail as cs => .caseTail as (cs.map clause)
  | .repeat r ops cs b => .repeat r ops cs (b.unrelay n)
  | .let_ r b => .let_ r (b.unrelay n)
  | .call f as b => .call f as (b.unrelay n)
  | .handle r ops cs th b => .handle r ops cs th (b.unrelay n)
  | .perform op as b => .perform op as (b.unrelay n)
  | .label th b => .label th (b.unrelay n)
  | .guard c th b => .guard c th (b.unrelay n)
  | .cancel k b => .cancel k (b.unrelay n)
  | .cell i th b => .cell i th (b.unrelay n)
  | .cellL l i th b => .cellL l i th (b.unrelay n)
  | .lend u r th pre post b => .lend u r th pre post (b.unrelay n)
  | .mem op as b => .mem op as (b.unrelay n)
  | .host id as b => .host id as (b.unrelay n)
  | t => t
where
  clause (c : Clause) : Clause :=
    { c with body := c.body.unrelay n
             lays := c.lays.extract 0 n ++ c.lays.extract (n + 1) c.lays.size
             plain := c.plain.extract 0 n ++ c.plain.extract (n + 1) c.plain.size }

/-- Whether a pattern matches an atom, by what is known of the locals (each
the constructor it was built by, with its fields): `some` where that is
known, `none` where only running it can tell. -/
partial def Pat.knownMatch (ctors : Std.HashMap Nat (Nat × List Atom)) : Pat → Atom → Option Bool
  | .wild, _ | .bind, _ => some true
  | .int k, .int m => some (k == m)
  | .int _, .var v => if ctors.contains v then some false else none
  | .ctor _ _, .int _ => some false
  | .ctor t ps, .var v => match ctors[v]? with
    | some (t', fs) =>
      if t != t' || ps.length != fs.length then some false
      else (ps.zip fs).foldl (fun acc (q, a) => match acc, Pat.knownMatch ctors q a with
        | some false, _ | _, some false => some false
        | some true, some true => some true
        | _, _ => none) (some true)
    | none => none

/-- A pattern known to match an atom taken apart where what it tests is
known: the patterns and atoms it comes to, in the order it binds. -/
partial def Pat.spread (ctors : Std.HashMap Nat (Nat × List Atom)) : Pat → Atom → List (Pat × Atom)
  | .ctor _ ps, .var v => match ctors[v]? with
    | some (_, fs) => (ps.zip fs).flatMap fun (q, a) => Pat.spread ctors q a
    | none => [(.ctor 0 ps, .var v)]
  | .int _, a => [(.wild, a)]
  | q, a => [(q, a)]

/-- A clause's computation, its locals from `n` on laid out as `lays`,
simplified where what a local is is known (`simplify`): a block on values
built here goes to the clause that matches them, taking apart what it
tests (then straight code, `Tm.flat`); a copy is the local it copies; a
value made that nothing reads is not made. Each local taken out, those after
it one lower, their layouts with them. -/
partial def Tm.simplify (n : Nat) (lays : Array Laid) (plain : Array Bool) (ctors : Std.HashMap Nat (Nat × List Atom)) :
    Tm → Tm × Array Laid × Array Bool
  | .let_ (.atom (.var x)) b =>
    -- (A copy: what reads it reads what it copies.)
    let v := fun (i : Nat) => if i == n then x else if i > n then i - 1 else i
    drop n lays plain ctors ((b.rename (fun i => .var (v i)) v).unrelay n)
  | .let_ (.atom (.int k)) b =>
    if b.uses n then step (.let_ (.atom (.int k))) b
    else gone n lays plain ctors b
  -- (A computation of numbers only: its value, worked out here, as the
  -- machines would; where it goes wrong, an overflow, it stays.)
  | .let_ (.prim p args) b =>
    match (if args.all (fun a => match a with | .int _ => true | .var _ => false) then Rhs.eval [] (.prim p args) else none) with
    | some (.int k) => Tm.simplify n lays plain ctors (.let_ (.atom (.int k)) b)
    | _ => step (.let_ (.prim p args)) b
  | .let_ (.construct t args) b =>
    if b.uses n then
      let (b, lays, plain) := Tm.simplify (n + 1) lays plain (ctors.insert n (t, args)) b
      (.let_ (.construct t args) b, lays, plain)
    else gone n lays plain ctors b
  | .let_ (.closure g caps) b =>
    if b.uses n then step (.let_ (.closure g caps)) b
    else gone n lays plain ctors b
  -- (A block whose value a block takes apart at once, each clause of it
  -- giving a value built there: the second written at the end of each
  -- clause of the first, where what it is given is known.)
  | .case as cs (.case [.var r] cs2 b2) =>
    if r == n && !b2.uses n && cs.all (fun c => built (n + (c.pats.map Pat.bindCount).sum) {} c.body) then
      let sl := (lays[n + 1]?).getD ⟨.nothing, 0, 1⟩
      let sp := (plain[n + 1]?).getD false
      let cs := cs.map fun c => into c sl sp cs2
      -- (The second's value is the first's now, at `n`; what came after it
      -- one lower.)
      let v := fun (i : Nat) => if i > n then i - 1 else i
      let b2 := (b2.rename (fun i => .var (v i)) v).unrelay n
      let lays := lays.extract 0 n ++ #[sl] ++ lays.extract (n + 2) lays.size
      let plain := plain.extract 0 n ++ #[sp] ++ plain.extract (n + 2) plain.size
      Tm.simplify n lays plain ctors (.case as cs b2)
    else caseOn as cs (.case [.var r] cs2 b2) lays plain
  | .case as cs b => caseOn as cs b lays plain
  | .caseTail as cs =>
    match pick as cs with
    | some (as, cl) =>
      let (t, lays, plain) := Tm.flat n lays plain (.caseTail as [cl])
      if t == .caseTail as [cl] then (.caseTail as [clause cl], lays, plain)
      else Tm.simplify n lays plain ctors t
    | none => (.caseTail as (cs.map clause), lays, plain)
  | .repeat r ops cs b =>
    let (b, lays, plain) := Tm.simplify n lays plain ctors b
    (.repeat r ops cs b, lays, plain)
  | .let_ r b => step (.let_ r) b
  | .call f as b => step (.call f as) b
  | .handle r ops cs th b => step (.handle r ops cs th) b
  | .perform op as b => step (.perform op as) b
  | .label th b => step (.label th) b
  | .guard c th b => step (.guard c th) b
  | .cancel k b => step (.cancel k) b
  | .cell i th b => step (.cell i th) b
  | .cellL l i th b => step (.cellL l i th) b
  | .lend u r th pre post b => step (.lend u r th pre post) b
  | .mem op as b => step (.mem op as) b
  | .host id as b => step (.host id as) b
  | t => (t, lays, plain)
where
  /-- A block not taken apart with the one after it. -/
  caseOn (as : List Atom) (cs : List Clause) (b : Tm) (lays : Array Laid) (plain : Array Bool) : Tm × Array Laid × Array Bool :=
    match pick as cs with
    | some (as, cl) =>
      -- (Its clause known: straight code where it tests nothing now.)
      let (t, lays, plain) := Tm.flat n lays plain (.case as [cl] b)
      if t == .case as [cl] b then
        let (b, lays, plain) := Tm.simplify (n + 1) lays plain ctors b
        (.case as [clause cl] b, lays, plain)
      else Tm.simplify n lays plain ctors t
    | none =>
      let (b, lays, plain) := Tm.simplify (n + 1) lays plain ctors b
      (.case as (cs.map clause) b, lays, plain)
  /-- Whether a clause's computation, its locals from `k` on, gives back a
  value it builds (or gives none back). -/
  built (k : Nat) (cons : Std.HashSet Nat) : Tm → Bool
    | .let_ (.construct ..) b => built (k + 1) (cons.insert k) b
    | .ret (.var x) => cons.contains x
    | .raise .. => true
    | .let_ _ b | .call _ _ b | .handle _ _ _ _ b | .perform _ _ b | .label _ b | .guard _ _ b
    | .cancel _ b | .cell _ _ b | .cellL _ _ _ b | .lend _ _ _ _ _ b | .mem _ _ b | .host _ _ b
    | .case _ _ b => built (k + 1) cons b
    | _ => false
  /-- A clause with the block `cs2` (whose value is laid out as `sl`) taking
  apart what it gives back, at its end: what it gives the second's. -/
  into (c : Clause) (sl : Laid) (sp : Bool) (cs2 : List Clause) : Clause :=
    let k := c.lays.size
    let rec onto : Tm → Tm
      | .ret (.var a) =>
        let f := fun (x : Nat) => if x == n then Atom.var a else if x < n then .var x else .var (k + (x - (n + 1)))
        let v := fun (x : Nat) => match f x with | .var j => j | .int _ => x
        let cs2 := cs2.map fun c2 =>
          { c2 with body := c2.body.rename f v
                    lays := c.lays ++ c2.lays.extract (n + 1) c2.lays.size
                    plain := c.plain ++ c2.plain.extract (n + 1) c2.plain.size }
        .case [.var a] cs2 (.ret (.var k))
      | .let_ r b => .let_ r (onto b)
      | .call f as b => .call f as (onto b)
      | .handle r ops cs th b => .handle r ops cs th (onto b)
      | .perform op as b => .perform op as (onto b)
      | .label th b => .label th (onto b)
      | .guard g th b => .guard g th (onto b)
      | .cancel q b => .cancel q (onto b)
      | .cell i th b => .cell i th (onto b)
      | .cellL l i th b => .cellL l i th (onto b)
      | .lend u r th pre post b => .lend u r th pre post (onto b)
      | .mem op as b => .mem op as (onto b)
      | .host id as b => .host id as (onto b)
      | .case as cs b => .case as cs (onto b)
      | t => t
    { c with body := onto c.body, lays := c.lays.push sl, plain := c.plain.push sp }
  step (mk : Tm → Tm) (b : Tm) : Tm × Array Laid × Array Bool :=
    let (b, lays, plain) := Tm.simplify (n + 1) lays plain ctors b
    (mk b, lays, plain)
  /-- Local `n`, which nothing reads, taken out of `b`. -/
  gone (n : Nat) (lays : Array Laid) (plain : Array Bool) (ctors : Std.HashMap Nat (Nat × List Atom)) (b : Tm) :
      Tm × Array Laid × Array Bool :=
    let f := fun (i : Nat) => if i > n then Atom.var (i - 1) else .var i
    let v := fun (i : Nat) => if i > n then i - 1 else i
    drop n lays plain ctors ((b.rename f v).unrelay n)
  /-- `b`, its locals from `n` on now that the one at `n` is out. -/
  drop (n : Nat) (lays : Array Laid) (plain : Array Bool) (ctors : Std.HashMap Nat (Nat × List Atom)) (b : Tm) :
      Tm × Array Laid × Array Bool :=
    Tm.simplify n (lays.extract 0 n ++ lays.extract (n + 1) lays.size)
      (plain.extract 0 n ++ plain.extract (n + 1) plain.size) ctors b
  /-- The clause of a block known to match what it is given, and what it
  then tests given as what it was built of: where every clause before it is
  known not to match, and it is known to. -/
  pick (as : List Atom) (cs : List Clause) : Option (List Atom × Clause) := do
    let rec first : List Clause → Option Clause
      | [] => none
      | c :: rest =>
        let ms := (c.pats.zip as).map fun (q, a) => Pat.knownMatch ctors q a
        if c.pats.length != as.length then none
        else if ms.all (· == some true) then some c
        else if ms.any (· == some false) then first rest
        else none
    let c ← first cs
    -- (Only where something is taken apart: else it is as it was.)
    unless (c.pats.zip as).any (fun (q, a) => match q, a with | .ctor .., .var v => ctors.contains v | .int _, _ => true | _, _ => false) do none
    let spread := (c.pats.zip as).flatMap fun (q, a) => Pat.spread ctors q a
    pure (spread.map (·.2), { c with pats := spread.map (·.1) })
  clause (c : Clause) : Clause :=
    let (body, lays, plain) := Tm.simplify (n + (c.pats.map Pat.bindCount).sum) c.lays c.plain ctors c.body
    { c with body, lays, plain }

/-- What is known of a local: the closure of a function it is, with its
captures. -/
abbrev Known := Std.HashMap Nat (Nat × List Atom)

/-- The program, each call of a block it is called where made written in
place (`Tm.case`). -/
partial def Program.blocks (p : Program) (counts : Std.HashMap Nat Nat := namedAt p) : Program := Id.run do
  let once := fun (g : Nat) => counts.getD g 0 == 1
  let cyclic := cyclicFns p
  let mut fns := p.fns
  for (F, fi) in p.fns.toList.zipIdx do
    let some s := (p.sigs[fi]?).join | continue
    let np := s.params.size
    let nc := s.caps.size
    let clauses := F.clauses.map fun c =>
      let start := np + nc + (c.pats.map Pat.bindCount).sum
      let (body, lays, plain) := go once cyclic [fi] false {} start c.lays c.plain c.body
      let (body, lays, plain) := (body.unmade start).flat start lays plain
      -- (What is known of what is built here, and what nothing reads.)
      let (body, lays, plain) := body.simplify start lays plain {}
      { c with body, lays, plain }
    fns := fns.set! fi { F with clauses }
  pure { p with fns }
where
  /-- A computation of a clause whose layouts are `lays`, its locals from `n`
  on: each call of a block in it written in place, and its layouts with
  those of the blocks' locals. -/
  go (once : Nat → Bool) (cyclic : Std.HashSet Nat) (chain : List Nat) (shared : Bool) (known : Known) (n : Nat)
      (lays : Array Laid) (plain : Array Bool) : Tm → Tm × Array Laid × Array Bool
    | .let_ (.closure g caps) b =>
      let (b, lays, plain) := go once cyclic chain shared (known.insert n (g, caps)) (n + 1) lays plain b
      (.let_ (.closure g caps) b, lays, plain)
    -- (Numbers given to a block made locals first: what its clauses test
    -- and read fields of is a local.)
    | .call (.var c) args b =>
      match numbered once cyclic chain shared known n c args with
      | some (ints, args', l) =>
        let m := ints.length
        let shift := fun (i : Nat) => if i ≥ n then i + m else i
        let ls := Array.replicate m l
        let ps := Array.replicate m false
        let b := (b.rename (fun i => .var (shift i)) shift).relay n ls ps
        let lays := lays.extract 0 n ++ ls ++ lays.extract n lays.size
        let plain := plain.extract 0 n ++ ps ++ plain.extract n plain.size
        let t := ints.foldr (fun k t => .let_ (.atom (.int k)) t) (.call (.var c) args' b)
        go once cyclic chain shared known n lays plain t
      | none =>
      match block once cyclic chain shared known c args with
      | some (g, caps, only) =>
        let l := (lays[n]?).getD ⟨.nothing, 0, 1⟩
        let lp := (plain[n]?).getD false
        let cs := clausesAt g caps args n lays plain (some (l, lp))
        let cs := cs.map fun cl =>
          let start := n + (cl.pats.map Pat.bindCount).sum
          let (body, cl_lays, cl_plain) := go once cyclic (g :: chain) (shared || !only) known start cl.lays cl.plain cl.body
          { cl with body, lays := cl_lays, plain := cl_plain }
        let (b, lays, plain) := go once cyclic chain shared known (n + 1) lays plain b
        (.case args cs b, lays, plain)
      | none =>
        let (b, lays, plain) := go once cyclic chain shared known (n + 1) lays plain b
        (.call (.var c) args b, lays, plain)
    | .tail (.var c) args =>
      match numbered once cyclic chain shared known n c args with
      | some (ints, args', l) =>
        let m := ints.length
        let ls := Array.replicate m l
        let ps := Array.replicate m false
        let lays := lays.extract 0 n ++ ls ++ lays.extract n lays.size
        let plain := plain.extract 0 n ++ ps ++ plain.extract n plain.size
        let t := ints.foldr (fun k t => .let_ (.atom (.int k)) t) (.tail (.var c) args')
        go once cyclic chain shared known n lays plain t
      | none =>
      match block once cyclic chain shared known c args with
      | some (g, caps, only) =>
        let cs := clausesAt g caps args n lays plain none
        let cs := cs.map fun cl =>
          let start := n + (cl.pats.map Pat.bindCount).sum
          let (body, cl_lays, cl_plain) := go once cyclic (g :: chain) (shared || !only) known start cl.lays cl.plain cl.body
          { cl with body, lays := cl_lays, plain := cl_plain }
        (.caseTail args cs, lays, plain)
      | none => (.tail (.var c) args, lays, plain)
    | .let_ r b => step once cyclic chain shared known n lays plain (.let_ r) b
    | .call f as b => step once cyclic chain shared known n lays plain (.call f as) b
    | .handle r ops cs th b => step once cyclic chain shared known n lays plain (.handle r ops cs th) b
    | .perform op as b => step once cyclic chain shared known n lays plain (.perform op as) b
    | .label th b => step once cyclic chain shared known n lays plain (.label th) b
    | .guard c th b => step once cyclic chain shared known n lays plain (.guard c th) b
    | .cancel k b => step once cyclic chain shared known n lays plain (.cancel k) b
    | .cell i th b => step once cyclic chain shared known n lays plain (.cell i th) b
    | .cellL l i th b => step once cyclic chain shared known n lays plain (.cellL l i th) b
    | .lend u r th pre post b => step once cyclic chain shared known n lays plain (.lend u r th pre post) b
    | .mem op as b => step once cyclic chain shared known n lays plain (.mem op as) b
    | .host id as b => step once cyclic chain shared known n lays plain (.host id as) b
    -- (A loop's body runs in this environment.)
    | .repeat r ops cs b =>
      let (b, lays, plain) := go once cyclic chain shared known n lays plain b
      (.repeat r ops cs b, lays, plain)
    | t => (t, lays, plain)
  /-- Of a call of local `c`, in an environment of `n` locals, that is written
  in place but for the numbers it is given: those numbers, what it is given
  with each the local it is then made (numbered from `n`), and their layout.
  Only where the numbers are all of one layout (the parameters' at their
  places). -/
  numbered (once : Nat → Bool) (cyclic : Std.HashSet Nat) (chain : List Nat) (shared : Bool) (known : Known) (n c : Nat)
      (args : List Atom) : Option (List Int × List Atom × Laid) := do
    let ints := args.filterMap fun a => match a with | .int k => some k | .var _ => none
    if ints.isEmpty then none
    let (g, _) ← known[c]?
    let s ← (p.sigs[g]?).join
    let (args', _) := args.foldl (fun (acc : List Atom × Nat) a => match a with
      | .int _ => (acc.1 ++ [.var (n + acc.2)], acc.2 + 1)
      | a => (acc.1 ++ [a], acc.2)) ([], 0)
    let _ ← block once cyclic chain shared known c args'
    let laysAt := (args.zip s.params.toList).filterMap fun (a, l) => match a with | .int _ => some l | .var _ => none
    let l ← laysAt.head?
    unless laysAt.all (· == l) do none
    pure (ints, args', l)
  step (once : Nat → Bool) (cyclic : Std.HashSet Nat) (chain : List Nat) (shared : Bool) (known : Known) (n : Nat) (lays : Array Laid) (plain : Array Bool) (mk : Tm → Tm) (b : Tm) :
      Tm × Array Laid × Array Bool :=
    let (b, lays, plain) := go once cyclic chain shared known (n + 1) lays plain b
    (mk b, lays, plain)
  /-- What local `c`, called with `args`, is written in place as: the
function it is a closure of, its captures, and whether it is written for
this place only. That is a block (named at one place only), or a function
given one (its copy for what it is given would be this place's alone),
where all it is written in place in was too (`shared`); or a function of
one term, a call handed on, no larger than the call. Not one on a cycle of
naming already being written in place here (that could go on without
end), nor deeper than 30. Its arguments and captures locals (what a
block's places are read at), and it laid out. -/
  block (once : Nat → Bool) (cyclic : Std.HashSet Nat) (chain : List Nat) (shared : Bool) (known : Known) (c : Nat)
      (args : List Atom) : Option (Nat × List Atom × Bool) := do
    let (g, caps) ← known[c]?
    if chain.length > 30 || (chain.contains g && cyclic.contains g) then none
    let s ← (p.sigs[g]?).join
    unless s.params.size == args.length && s.caps.size == caps.length do none
    unless (args ++ caps).all (fun a => match a with | .var _ => true | .int _ => false) do none
    let G ← p.fns[g]?
    unless !G.clauses.isEmpty && G.clauses.all (fun cl => cl.lays.size ≥ s.params.size + s.caps.size) do none
    let givenBlock := args.any fun a => match a with
      | .var v => (known[v]?).any (once ·.1)
      | .int _ => false
    let only := once g || givenBlock
    -- (No larger than what it takes the place of: the closure made and the
    -- call of it.)
    let small := G.clauses.foldl (fun k cl => k + cl.body.size) 0 ≤ 12
    -- (Neither within what is written in place for being small: that
    -- could go on doubling; each place takes one function so.)
    unless (only || small) && !shared do none
    pure (g, caps, only && !shared)
  /-- The clauses of block `g`, captures `caps`, given `args`, in an
  environment of `n` locals laid out as `lays`: each local of its made one of
  that environment (`rename`), its layouts after the environment's; in the
  last place but `ret` (the block's value, laid out so), with nothing that
  ends the activation (`untail`). -/
  clausesAt (g : Nat) (caps args : List Atom) (n : Nat) (lays : Array Laid) (plain : Array Bool)
      (ret : Option (Laid × Bool)) : List Clause :=
    let G := (p.fns[g]?).getD { clauses := [] }
    let s := (p.sigs[g]?).join.getD { params := #[], caps := #[], ret := ⟨.nothing, 0, 1⟩ }
    let np := s.params.size
    let nc := s.caps.size
    let given := args ++ caps
    let f := fun (i : Nat) => if i < np + nc then (given[i]?).getD (.var i) else .var (n + (i - np - nc))
    let v := fun (i : Nat) => match f i with | .var j => j | .int _ => i
    G.clauses.map fun cl =>
      let body := cl.body.rename f v
      let cl_lays := lays.extract 0 n ++ cl.lays.extract (np + nc) cl.lays.size
      let cl_plain := plain.extract 0 n ++ cl.plain.extract (np + nc) cl.plain.size
      match ret with
      | none => { cl with body, lays := cl_lays, plain := cl_plain }
      | some (l, lp) =>
        let binds := (cl.pats.map Pat.bindCount).sum
        let (body, cl_lays, cl_plain) := untail (n + binds) l cl_lays cl_plain lp body
        { cl with body, lays := cl_lays, plain := cl_plain }

/-- The program, each function that is a handler around a computation as its
last, whose completion calls the function again with what it was given (so
installs the same handler around the same computation), made a loop under
the handler (`Tm.repeat`): the computation written in place, run again in
the same activation each time it gives a value, the handler kept. Nothing
here knows a function by name: `loop` in the library is one such, a
recursion of the same shape another. -/
partial def Program.loops (p : Program) : Program := Id.run do
  let mut fns := p.fns
  for (F, fi) in p.fns.toList.zipIdx do
    let some s := (p.sigs[fi]?).join | continue
    let [c] := F.clauses | continue
    unless s.caps.size == 0 do continue
    let np := s.params.size
    let start := np + (c.pats.map Pat.bindCount).sum
    match spine c.body start {} with
    | some (n, known, r, ops, cs, .var t) =>
      let some (th, tcaps) := known[t]? | continue
      unless againIn fi np cs r do continue
      let some ts := (p.sigs[th]?).join | continue
      let some T := p.fns[th]? | continue
      let [tc] := T.clauses | continue
      unless ts.params.size == 0 && ts.caps.size == tcaps.length && tc.lays.size ≥ ts.caps.size do continue
      let nc := ts.caps.size
      -- (The computation's locals after this activation's, its captures
      -- what it was made with here.)
      let f := fun (x : Nat) => if x < nc then (tcaps[x]?).getD (.var x) else .var (n + (x - nc))
      let v := fun (x : Nat) => match f x with | .var j => j | .int _ => x
      let body := tc.body.rename f v
      let lays := c.lays.extract 0 n ++ tc.lays.extract nc tc.lays.size
      let plain := c.plain.extract 0 n ++ tc.plain.extract nc tc.plain.size
      let (body, lays, plain) := untail (n + 0) ts.ret lays plain ts.retPlain body
      let body := rebuild c.body start (.repeat r ops cs body)
      fns := fns.set! fi { F with clauses := [{ c with body, lays, plain }] }
    | _ => continue
  pure { p with fns }
where
  /-- Of a computation that only makes values and then installs a handler
  as its last: how many locals there are then, the closures made, and the
  handler. -/
  spine : Tm → Nat → Known → Option (Nat × Known × Nat × List (Nat × Nat) × List Atom × Atom)
    | .let_ (.closure g caps) b, n, known => spine b (n + 1) (known.insert n (g, caps))
    | .let_ (.construct ..) b, n, known | .let_ (.atom _) b, n, known => spine b (n + 1) known
    | .handleTail r ops cs th, n, known => some (n, known, r, ops, cs, th)
    | _, _, _ => none
  /-- The computation with its last place `t`, its values made as they are. -/
  rebuild : Tm → Nat → Tm → Tm
    | .let_ rhs b, n, t => .let_ rhs (rebuild b (n + 1) t)
    | _, _, t => t
  /-- Whether completion `r`, given a value and captures `cs`, calls function
  `fi` again with what it was given: each of its `np` parameters the capture
  that was it. -/
  againIn (fi np : Nat) (cs : List Atom) (r : Nat) : Bool := Id.run do
    let some rs := (p.sigs[r]?).join | return false
    let some R := p.fns[r]? | return false
    let [rc] := R.clauses | return false
    unless rs.params.size == 1 && rs.caps.size == cs.length && rc.pats.length == 1 do return false
    let some (args, callee) := final rc.body (1 + cs.length + (rc.pats.map Pat.bindCount).sum) {} | return false
    unless callee == some fi && args.length == np do return false
    -- (Argument `i` the capture that was parameter `i`.)
    pure (args.zipIdx.all fun (a, i) => match a with
      | .var x => x ≥ 1 && x < 1 + cs.length && cs[x - 1]? == some (.var i)
      | .int _ => false)
  /-- Of a computation that only makes values and then calls a closure made
  in it with no captures last: what it is given, and its function. -/
  final : Tm → Nat → Std.HashMap Nat Nat → Option (List Atom × Option Nat)
    | .let_ (.closure g []) b, n, fs => final b (n + 1) (fs.insert n g)
    | .let_ (.construct ..) b, n, fs | .let_ (.atom _) b, n, fs => final b (n + 1) fs
    | .tail (.var c) args, _, fs => some (args, fs[c]?)
    | _, _, _ => none

/-- The program the machines run: its loops under a handler made so
(`Program.loops`), then its blocks written in place (`Program.blocks`). -/
def Program.forMachines (p : Program) : Program :=
  let counts := namedAt p
  p.loops.blocks counts

end Glorious.Core
