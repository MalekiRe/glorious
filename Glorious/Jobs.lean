module

public import Std.Data.HashMap

/-!
# Keeping work between compiles: jobs by id

A compile is jobs, each one stage's work on one thing: a text lexed and
what it declares read, a module parsed, a unit resolved, an item through
the front passes, a group of functions checked, a function lowered,
elaborated, and lowered by its types. A job is known by its id, what the
thing is (a text's path, a unit's name, a function's number), not by what it
holds.

What a job made is kept for the next compile with what it was made from
(Zig's dependency tracking): its own input, as a hash (the thing's text),
and each job whose result it read, by id, with the hash that result had.
The next compile takes it where its own input hashes the same and every
result it read hashes as it did; else the job is done again, and so is
each job that read a result that changed: an edit does again the jobs
whose own text changed and those that depend on a changed result. A job
done again whose result comes out the same leaves those that read it as
they were.

Every stage keeps its jobs this one way (`Table`), and is saved and
loaded this one way.
-/

public section

namespace Glorious.Jobs

/-- What a job is: its stage, and the thing within it. What a job reads of
another is that job's result (`stage` its stage) or a part of it (one of the
stages below 0, said as numbers of their own). -/
structure Id where
  stage : Nat
  key : UInt64
  deriving BEq, Hashable, Inhabited, Repr

-- The stages, and what a job may read of others besides their results.
namespace Stage
def text : Nat := 0
def parsed : Nat := 1
def items : Nat := 2
def unit : Nat := 3
def front : Nat := 4
def group : Nat := 5
def lower : Nat := 6
def elaborated : Nat := 7
def typed : Nat := 8
/-- A function's place among those elaborated. -/
def fnPlace : Nat := 100
/-- What the program declares, as the elaborator reads it. -/
def declared : Nat := 101
/-- Where the elaborator's counts stood when a function's job began. -/
def elabAt : Nat := 102
/-- What every text declares that a module is parsed with: the constructors
with named fields, the operators of its module, and how it is read. -/
def textsDeclare : Nat := 103
/-- What every module declares, as resolution reads it. -/
def modulesDeclare : Nat := 104
/-- Where resolution's counts stood when a module's job began. -/
def resolveAt : Nat := 105
/-- What a front pass reads of the program besides the item. -/
def frontReads : Nat := 106
/-- What every function is lowered with (`Elab.Lowering.globalKey`). -/
def lowerWith : Nat := 107
/-- The copies asked before a function is lowered, in order. -/
def lowerAfter : Nat := 108
/-- What every function is lowered by its types with: the types declared. -/
def typedWith : Nat := 109
/-- Where a group of the checker begins: the state it is checked from. -/
def checkFrom : Nat := 110
/-- What the program declares, as finding Core's types reads it (`Hints`). -/
def hintsWith : Nat := 113
/-- What a function shows the functions that call it (`Check.interfaceOf`). -/
def interface : Nat := 111
/-- A function's body, as the count of uses follows it (`Check.bodyKey`). -/
def body : Nat := 112
end Stage

/-- What a job made, with what it was made from. -/
structure Kept (α : Type) where
  /-- Its own input, as a hash: the text of what it is of. -/
  own : UInt64
  /-- Each job whose result it read, with the hash that result had. -/
  reads : Array (Id × UInt64) := #[]
  /-- Its result's hash: what the jobs that read it compare. -/
  hash : UInt64
  out : α
  deriving Inhabited

/-- A stage's jobs as kept, by the thing each is of; each with a few of its
versions, newest first, for an edit taken back. -/
abbrev Table (α : Type) := Std.HashMap UInt64 (Array (Kept α))

/-- How many versions of one job are kept. -/
def versions : Nat := 4

/-- What the job of `key` made, where its own input is `own` and each result
it read is as it was (`now`: the hash a job's result has in this compile,
none where it has none). -/
def Table.find? {α : Type} (t : Table α) (key own : UInt64) (now : Id → Option UInt64) : Option (Kept α) :=
  (t[key]?).bind fun vs => vs.find? fun k => k.own == own && k.reads.all fun (id, h) => now id == some h

/-- The same, where what each read is now is found in a monad. -/
def Table.findM? {α : Type} {m : Type → Type} [Monad m] (t : Table α) (key own : UInt64)
    (now : Id → m (Option UInt64)) : m (Option (Kept α)) := do
  for k in (t[key]?).getD #[] do
    if k.own == own then
      if ← k.reads.allM fun (id, h) => do pure ((← now id) == some h) then return some k
  pure none

/-- The job of `key` as kept, where its own input is `own` and it read what
`reads` says it reads now: all known before it runs. -/
def Table.take? {α : Type} (t : Table α) (key own : UInt64) (reads : Array (Id × UInt64)) : Option (Kept α) :=
  (t[key]?).bind (·.find? fun k => k.own == own && k.reads == reads)

/-- The job of `key` whose own input is `own` and whose reads are all known
before it runs (`reads`, with what each is now): what `t` kept of it, else
what `make` makes; with the job, for the next compile. Its result's hash is
what it was made from (`hashOf`, where a job reads it). -/
def Table.run {α : Type} (t : Table α) (key own : UInt64) (reads : Array (Id × UInt64)) (make : Unit → α)
    (hashOf : α → UInt64 := fun _ => mixHash own (hash reads)) : α × Kept α :=
  match t.take? key own reads with
  | some k => (k.out, k)
  | none => let out := make (); (out, { own, reads, hash := hashOf out, out })

/-- The same, where making it may fail. -/
def Table.runE {α ε : Type} (t : Table α) (key own : UInt64) (reads : Array (Id × UInt64))
    (make : Unit → Except ε α) (hashOf : α → UInt64 := fun _ => mixHash own (hash reads)) :
    Except ε (α × Kept α) :=
  match t.take? key own reads with
  | some k => .ok (k.out, k)
  | none => do let out ← make (); pure (out, { own, reads, hash := hashOf out, out })

/-- `kept` with `k` as the newest version of `key`'s job, the same version
(same input, same reads) taken out, and no more than `versions`. -/
def Table.put {α : Type} (t : Table α) (key : UInt64) (k : Kept α) : Table α :=
  let old := ((t[key]?).getD #[]).filter fun v => !(v.own == k.own && v.reads == k.reads)
  t.insert key ((#[k] ++ old).extract 0 versions)

/-- Each job of `made` put in `kept` (`Table.put`). -/
def Table.merge {α : Type} (kept made : Table α) : Table α :=
  made.fold (fun t key vs => vs.foldr (fun v t => t.put key v) t) kept

/-- A table of the jobs made: each with its key. -/
def Table.ofMade {α : Type} (made : List (UInt64 × Kept α)) : Table α :=
  made.foldl (fun (t : Table α) (key, k) => t.put key k) {}

end Glorious.Jobs
