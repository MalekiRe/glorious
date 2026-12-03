module

public import Glorious.Core.Ast
public import Glorious.Core.Blocks
public import Glorious.Bytecode.Ast

/-!
# The compiler: Core to bytecode

A computation becomes straight-line code. A callable becomes its clauses laid
out one after another; each clause first tests its patterns, jumping to the
next clause on a mismatch, then loads its bindings, then runs its body.
-/

@[expose] public section

namespace Glorious

open Bytecode (Instr Code)

/-- A structural test a pattern imposes on a place. -/
inductive Test where
  | ctor (pl : Place) (tag arity : Nat)
  | int (pl : Place) (n : Int)

/-- The instruction performing a test, jumping to `fail` when it does not hold. -/
def Test.instr (fail : Nat) : Test → Instr
  | .ctor pl tag arity => .testCtor pl tag arity fail
  | .int pl n => .testInt pl n fail

mutual

/-- The tests a pattern imposes on the value at `pl`, outermost first. -/
def patTests : Core.Pat → Place → List Test
  | .wild, _ => []
  | .bind, _ => []
  | .int n, pl => [.int pl n]
  | .ctor tag ps, pl => .ctor pl tag ps.length :: patsTests ps pl.child

/-- The tests of a list of patterns, where pattern `j` applies to place `mk j`. -/
def patsTests : List Core.Pat → (Nat → Place) → List Test
  | [], _ => []
  | p :: ps, mk => patTests p (mk 0) ++ patsTests ps (fun j => mk (j + 1))

end

mutual

/-- The places a pattern binds, in binder order. -/
def patBinds : Core.Pat → Place → List Place
  | .wild, _ => []
  | .bind, pl => [pl]
  | .int _, _ => []
  | .ctor _ ps, pl => patsBinds ps pl.child

def patsBinds : List Core.Pat → (Nat → Place) → List Place
  | [], _ => []
  | p :: ps, mk => patBinds p (mk 0) ++ patsBinds ps (fun j => mk (j + 1))

end

/-- Argument `j` of a call is local `j` of the callee. -/
def argPlace (j : Nat) : Place := ⟨j, []⟩

def clauseTests (c : Core.Clause) : List Test := patsTests c.pats argPlace

def clauseBinds (c : Core.Clause) : List Place := patsBinds c.pats argPlace

/-- The place an argument of a block is tested at: the local it is (the
blocks made, `Core.Blocks`, are given locals only). -/
def atomPlace : Atom → Place
  | .var i => ⟨i, []⟩
  | .int _ => ⟨0, []⟩

/-- The closures known of locals: the function each is of, and its
captures. -/
abbrev KnownFns := Std.HashMap Nat (Nat × List Atom)

/-- Whether local `j` is read in a term only as what is called. -/
partial def calledOnly (j : Nat) : Core.Tm → Bool
  | .ret a => !at_ a
  | .let_ rhs b => !rhsUses rhs && calledOnly j b
  | .call f as b => (f == .var j || !at_ f) && !as.any at_ && calledOnly j b
  | .tail f as => (f == .var j || !at_ f) && !as.any at_
  | .perform _ as b | .mem _ as b | .host _ as b => !as.any at_ && calledOnly j b
  | .handle _ _ cs th b => !cs.any at_ && !at_ th && calledOnly j b
  | .raise _ as => !as.any at_
  | .label th b | .cancel th b => !at_ th && calledOnly j b
  | .handleTail _ _ cs th => !cs.any at_ && !at_ th
  | .labelTail th => !at_ th
  | .guard c th b | .cell c th b | .cellL _ c th b => !at_ c && !at_ th && calledOnly j b
  | .guardTail c th | .cellTail c th | .cellTailL _ c th => !at_ c && !at_ th
  | .lend _ r th pre post b => !at_ r && !at_ th && !pre.any at_ && !post.any at_ && calledOnly j b
  | .case as cs b => !as.any at_ && cs.all (calledOnly j ·.body) && calledOnly j b
  | .caseTail as cs => !as.any at_ && cs.all (calledOnly j ·.body)
  | .repeat _ _ cs b => !cs.any at_ && calledOnly j b
where
  at_ : Atom → Bool
    | .var i => i == j
    | .int _ => false
  rhsUses : Rhs → Bool
    | .atom a => at_ a
    | .prim _ as | .construct _ as | .closure _ as => as.any at_
    | .place pl => pl.var == j

mutual

/-- How long a computation's code is (`compileTm`), without writing it. -/
partial def tmLen : Core.Tm → Nat
  | .ret _ | .tail .. | .raise .. | .handleTail .. | .labelTail _ | .guardTail .. | .cellTail .. | .cellTailL .. => 1
  | .let_ _ b | .call _ _ b | .handle _ _ _ _ b | .perform _ _ b | .label _ b | .guard _ _ b | .cancel _ b
  | .cell _ _ b | .lend _ _ _ _ _ b | .cellL _ _ _ b | .mem _ _ b | .host _ _ b => 1 + tmLen b
  | .case args cs b => 1 + blockLen args cs + tmLen b
  | .caseTail args cs => blockLen args cs
  | .repeat _ _ _ b => 2 + tmLen b

/-- How long a block's code is (`compileBlock`). -/
partial def blockLen (args : List Atom) (cs : List Core.Clause) : Nat :=
  let at_ := args.map atomPlace
  let mk := fun (j : Nat) => (at_[j]?).getD ⟨0, []⟩
  cs.foldl (fun k c => k + clauseLen mk c) 1

/-- How long a clause's code is, its patterns tested at `mk j`. -/
partial def clauseLen (mk : Nat → Place) (c : Core.Clause) : Nat :=
  (patsTests c.pats mk).length + (patsBinds c.pats mk).length + tmLen c.body

end

mutual

/-- Lay a Core computation out as straight-line code from position `base`
of its function's code, its locals from `n` on (none known where `n` is
not). A call of a closure known here is a call of its function, given its
captures after the arguments (`callFn`); a closure only called is not made. -/
partial def compileTm (base : Nat) (n : Option Nat) (known : KnownFns) (me : Option (Nat × Nat × Nat) := none) : Core.Tm → Code
  | .ret a => [.ret a]
  | .let_ (.closure g caps) body =>
    match n with
    | some k =>
      let only := calledOnly k body
      .op (if only then .construct 0 [] else .closure g caps) :: compileTm (base + 1) (some (k + 1)) (known.insert k (g, caps)) me body
    | none => .op (.closure g caps) :: compileTm (base + 1) none known me body
  | .let_ rhs body => .op rhs :: next rhs body
  | .call f args body =>
    (match direct f with
      | some (g, caps) => .callFn g (args ++ caps)
      | none => .call f args) :: compileTm (base + 1) (n.map (· + 1)) known me body
  | .tail f args =>
    [match direct f, me with
      -- (The function itself, with the captures it has: back to its start,
      -- given these, a loop.)
      | some (g, caps), some (fi, np, nc) =>
        if g == fi && args.length == np && caps == (List.range nc).map (fun j => Atom.var (np + j)) then .again args nc
        else .tailFn g (args ++ caps)
      | some (g, caps), none => .tailFn g (args ++ caps)
      | none, _ => .tail f args]
  | .handle ret ops captures thunk body => .handle ret ops captures thunk :: compileTm (base + 1) (n.map (· + 1)) known me body
  | .raise op args => [.raise op args]
  | .perform op args body => .perform op args :: compileTm (base + 1) (n.map (· + 1)) known me body
  | .label thunk body => .label thunk :: compileTm (base + 1) (n.map (· + 1)) known me body
  | .handleTail ret ops captures thunk => [.handleTail ret ops captures thunk]
  | .labelTail thunk => [.labelTail thunk]
  | .guard cleanup thunk body => .guard cleanup thunk :: compileTm (base + 1) (n.map (· + 1)) known me body
  | .guardTail cleanup thunk => [.guardTail cleanup thunk]
  | .cancel k body => .cancel k :: compileTm (base + 1) (n.map (· + 1)) known me body
  | .cell init thunk body => .cell init thunk :: compileTm (base + 1) (n.map (· + 1)) known me body
  | .lend uniq r thunk pre post body => .lend uniq r thunk pre post :: compileTm (base + 1) (n.map (· + 1)) known me body
  | .cellTail init thunk => [.cellTail init thunk]
  | .cellL l init thunk body => .cellL l init thunk :: compileTm (base + 1) (n.map (· + 1)) known me body
  | .cellTailL l init thunk => [.cellTailL l init thunk]
  | .mem op args body => .mem op args :: compileTm (base + 1) (n.map (· + 1)) known me body
  | .host id args body => .host id args :: compileTm (base + 1) (n.map (· + 1)) known me body
  | .case args cs body =>
    -- (Nothing in a block's clauses ends the activation: no last call in
    -- them goes back to the start.)
    let block := compileBlock (base + 1) n known (args.map atomPlace) cs
    .enter block.length :: block ++ compileTm (base + 1 + block.length) (n.map (· + 1)) known me body
  | .caseTail args cs => compileBlock base n known (args.map atomPlace) cs me
  | .repeat r ops cs body =>
    -- (Its body, then what an arm's value is given back by: the local the
    -- return frame binds it as.)
    let code := compileTm (base + 1) n known me body
    .repeat r ops cs code.length :: code ++ [.ret (.var (n.getD 0))]
where
  direct : Atom → Option (Nat × List Atom)
    | .var c => known[c]?
    | .int _ => none
  next (_ : Rhs) (body : Core.Tm) : Code := compileTm (base + 1) (n.map (· + 1)) known me body

/-- A block's clauses from `base`, in an environment of `n` locals, their
patterns tested at `at_`, then where the last one's tests fail. -/
partial def compileBlock (base : Nat) (n : Option Nat) (known : KnownFns) (at_ : List Place) (cs : List Core.Clause)
    (me : Option (Nat × Nat × Nat) := none) : Code :=
  let mk := fun (j : Nat) => (at_[j]?).getD ⟨0, []⟩
  let rec go (base : Nat) : List Core.Clause → Code
    | [] => [.wrong]
    | c :: rest =>
      let code := compileClause base n known mk c (base + clauseLen mk c) me
      code ++ go (base + code.length) rest
  go base cs

/-- The code of one clause from `base`, its environment `n` locals before
what its patterns bind, its patterns tested at `mk j`. All tests run before
any binding is loaded, so a failed clause leaves the locals untouched. -/
partial def compileClause (base : Nat) (n : Option Nat) (known : KnownFns) (mk : Nat → Place) (c : Core.Clause) (fail : Nat)
    (me : Option (Nat × Nat × Nat) := none) : Code :=
  let tests := (patsTests c.pats mk).map (Test.instr fail)
  let binds := (patsBinds c.pats mk).map (fun pl => Instr.op (.place pl))
  tests ++ binds ++ compileTm (base + tests.length + binds.length) (n.map (· + binds.length)) known me c.body

end

/-- Lay clauses out from position `base`. A failed clause jumps to the start of
the next one; past the last clause there is no code. -/
def compileClauses (base : Nat) (n : Option Nat) (me : Option (Nat × Nat × Nat)) : List Core.Clause → Code
  | [] => []
  | c :: cs =>
    let len := clauseLen argPlace c
    compileClause base n {} argPlace c (base + len) me ++ compileClauses (base + len) n me cs

/-- Where each clause's code starts, from `base`, with its locals' layouts.
(A block's clauses have theirs in Core; the file has what lays a
function's frame out from each of its own clauses on.) -/
def clauseLays (base : Nat) : List Core.Clause → List (Nat × Array Laid)
  | [] => []
  | c :: cs =>
    let len := clauseLen argPlace c
    (base, c.lays) :: clauseLays (base + len) cs

/-- A function's code; `n` how many it is given and captured, where known. -/
def compileFn (me : Option (Nat × Nat × Nat)) (f : Core.Fn) : Bytecode.Fn :=
  { code := compileClauses 0 (me.map fun (_, np, nc) => np + nc) me f.clauses, lays := clauseLays 0 f.clauses }

/-- A program's bytecode, each block written in place (`Core.Program.blocks`). -/
def compile (p : Core.Program) : Bytecode.Program :=
  let p := p.forMachines
  { fns := p.fns.mapIdx fun i f => compileFn ((p.sigs[i]?).join.map fun s => (i, s.params.size, s.caps.size)) f
    main := compileTm 0 (some 0) {} none p.main, drops := p.drops, names := p.names, statics := p.statics
    mainLays := p.mainLays, boxes := p.boxes }

end Glorious
