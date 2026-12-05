module

public import Glorious.Formal.Borrows

/-!
# Phase 3: Standalone Capability Model for `ThreadSafe`, Data-Race Freedom, and `Freeze`

This module defines a **standalone operational capability model** of Glorious's
`ThreadSafe`, `Freeze`, and `UnsafeCell` rules from `docs/parallelism-design.md`,
paired with direct corollaries of the static predicates in `Types.lean`
(`UseClass`, `Ctx.useOf`, `Ctx.freezeOf`, `Ctx.threadSafeOf`).

> **Scope note:** `Glorious.Core.Semantics` is currently sequential, so `ConcState`
> and `ConcStep` below model multi-threaded capability transfer and concurrent memory
> accesses abstractly rather than stepping a multi-threaded `Core.step` machine.

1. **Cell-kind classification & thread capabilities** (`LocKind`, `AccessKind`,
   `AccessKind.conflicts`, `ThreadPerm`, `ForkRecord`, `ConcState`, `ValidSplit`, `ConcStep`):
   - `LocKind.freeze`: immutable when shared (`Freeze`, no `UnsafeCell`).
   - `LocKind.unsafeCell`: unsynchronized interior mutability (`UnsafeCell<T>`, `!Freeze`, `!ThreadSafe`).
   - `LocKind.sync`: hardware/OS synchronized cells (`Atomic*`, `Mutex<T>`, `RwLock<T>`).
   - `ConcState.kind : Nat → LocKind` fixes the static cell kind of each address across
     execution, preventing incompatible `.freeze`/`.sync` splits of the same cell.
   - `ConcState.forks : List ForkRecord` tracks active parent–child fork ownership together
     with `splitExcls` (addresses whose `.excl a` was downgraded to `.shared a _` during
     `fork` and must be restored to `.excl a` on the parent when the parent joins its child).
2. **Thread-boundary rules (`par::join`, `os::scope`, `spawn_os`, `Mutex`)**:
   - Exclusive permissions (`&mut T` / owned `T`) are disjoint across active threads.
   - Shared permissions (`&T`) crossing thread boundaries require `ThreadPerm.isThreadSafe = true`
     (excluding `UnsafeCell`), and must agree with `ConcState.kind`.
   - `ValidSplit` governs `fork`, recording `ForkRecord` with `splitExcls` and forbidding
     re-propagation of any address in an active fork's `splitExcls` to a third thread.
   - `join` requires the actual parent `f.parent` recorded in `st.forks` (with `f.child`
     having no unjoined child forks of its own), reclaims `f.child`'s remaining capabilities,
     and **restores `.excl a`** for every `a ∈ f.splitExcls`.
   - `finish` terminates a thread, releases its capabilities, and cleans up any fork records
     involving it while preserving `ConcOk`.
3. **Main Theorems (zero `sorry`):**
   - `concOk_no_data_race`, `concStep_preserves_concOk`, `threadSafe_data_race_free`:
     multi-step data-race freedom under C11/Rust/LLVM conflict rules (ruling out both
     write-vs-any and sync-vs-plain-read races) and preservation of `ForksOk`.
   - `non_parent_cannot_join`, `non_parent_cannot_reclaim_split`: only the recorded parent
     of a forked child can join it or reclaim its downgraded exclusive capabilities.
   - `noalias_readonly_sound`: a live `.shared addr .freeze` capability rules out both
     unsynchronized `.write` and synchronized `.sync` accesses on `addr` by any active thread
     (modeling LLVM `noalias readonly` for `Freeze` types; depends on zero axioms).
   - `concOk_init_nonempty` and `conc_fork_read_join_write_witness`: concrete non-vacuity
     witnesses exhibiting `fork` (downgrading `.excl 0` to `.shared 0 .freeze`), concurrent
     reads with `noalias_readonly_sound`, parent `join` restoring `.excl 0`, and subsequent
     exclusive `localWrite` mutating address `0`.
   - Direct corollaries of `Types.lean` structural predicates: `arc_no_linear_leak`,
     `mutexGuard_thread_pinned`, `label_thread_pinned`, `cont_thread_pinned`.
-/

@[expose] public section

namespace Glorious.Formal

open Glorious Core

/-! ## Shared Heap Classification & Thread Capabilities -/

/-- Classification of a heap cell/address for concurrency soundness. -/
inductive LocKind where
  /-- Immutable when shared (`Freeze`, contains no `UnsafeCell`). -/
  | freeze
  /-- Unsynchronized interior mutability (`UnsafeCell<T>`, `!Freeze`, `!ThreadSafe`). -/
  | unsafeCell
  /-- Synchronized concurrent primitive (`Atomic*`, `Mutex<T>`, `RwLock<T>`). -/
  | sync
  deriving DecidableEq, Repr, BEq

/-- Derive the `LocKind` of a `FTy` from `ctx.freezeOf` and `ctx.threadSafeOf`. -/
def locKindOf (ctx : Ctx) (fuel : Nat) (t : FTy) : LocKind :=
  if ctx.freezeOf fuel t then .freeze
  else if ctx.threadSafeOf fuel t then .sync
  else .unsafeCell

/-- Memory access kind performed in a single thread step. -/
inductive AccessKind where
  /-- Unsynchronized read (`load`). -/
  | read
  /-- Unsynchronized write (`store` / `swap`). -/
  | write
  /-- Synchronized atomic / lock operation (`Atomic*`, `Mutex::lock`, `RwLock`). -/
  | sync
  deriving DecidableEq, Repr, BEq

/-- Whether two concurrent accesses on the same address conflict (form a data race).
    Under C11/Rust/LLVM memory models, only two plain reads or two synchronized
    operations are non-conflicting; any write-vs-any OR sync-vs-plain-read pair races. -/
def AccessKind.conflicts : AccessKind → AccessKind → Bool
  | .read, .read => false
  | .sync, .sync => false
  | _, _ => true

/-- A thread's capability on a heap address `addr`. -/
inductive ThreadPerm where
  /-- Exclusive access (`&mut T` or unique owned cell `T`). -/
  | excl (addr : Nat)
  /-- Shared access (`&T`) at location kind `k`. -/
  | shared (addr : Nat) (k : LocKind)
  deriving DecidableEq, Repr, BEq

/-- The address targeted by a `ThreadPerm`. -/
def ThreadPerm.addr : ThreadPerm → Nat
  | .excl a => a
  | .shared a _ => a

/-- Whether a `ThreadPerm` is legal to transfer/share across a `ThreadSafe` thread boundary
    (`par::join`, `os::scope`, `spawn_os`).
    Crucially, `shared a .unsafeCell` is FORBIDDEN because `UnsafeCell` is `!ThreadSafe`. -/
def ThreadPerm.isThreadSafe : ThreadPerm → Bool
  | .excl _ => true
  | .shared _ .freeze => true
  | .shared _ .sync => true
  | .shared _ .unsafeCell => false

/-- Connection to `Types.lean`: any `&T` that is `ThreadSafe` produces a `ThreadPerm.isThreadSafe` capability. -/
theorem ref_threadSafe_locKind {ctx : Ctx} {fuel : Nat} {rg : Rgn} {t : FTy}
    (hts : ctx.threadSafeOf fuel (.ref false rg t) = true) :
    (ThreadPerm.shared 0 (locKindOf ctx fuel t)).isThreadSafe = true := by
  have ht : ctx.threadSafeOf fuel t = true := by simpa [Ctx.threadSafeOf] using hts
  unfold locKindOf
  by_cases hf : ctx.freezeOf fuel t = true
  · simp [hf, ThreadPerm.isThreadSafe]
  · simp [hf, ht, ThreadPerm.isThreadSafe]

/-- `UnsafeCell` always maps to `LocKind.unsafeCell`, which is NOT `ThreadSafe`. -/
theorem unsafeCell_locKind {ctx : Ctx} {fuel id : Nat} {d : DataDecl}
    (hd : ctx.data? id = some d) (huc : d.isUnsafeCell = true) (hnt : d.trustedThreadSafe = false) :
    locKindOf ctx (fuel + 1) (.data id) = .unsafeCell := by
  have hnf : ctx.freezeOf (fuel + 1) (.data id) = false := by
    simp [Ctx.freezeOf, hd, huc]
  have hnts : ctx.threadSafeOf (fuel + 1) (.data id) = false := by
    cases hnot : d.isNotThreadSafe <;> simp [Ctx.threadSafeOf, hd, huc, hnt, hnot]
  simp [locKindOf, hnf, hnts]

/-- Memory accesses enabled by a thread's capability list `ps` on address `addr`. -/
inductive EnabledAccess (ps : List ThreadPerm) (addr : Nat) : AccessKind → Prop where
  | exclRead : .excl addr ∈ ps → EnabledAccess ps addr .read
  | exclWrite : .excl addr ∈ ps → EnabledAccess ps addr .write
  | exclSync : .excl addr ∈ ps → EnabledAccess ps addr .sync
  | freezeRead : .shared addr .freeze ∈ ps → EnabledAccess ps addr .read
  | syncOp : .shared addr .sync ∈ ps → EnabledAccess ps addr .sync
  | unsafeRead : .shared addr .unsafeCell ∈ ps → EnabledAccess ps addr .read
  | unsafeWrite : .shared addr .unsafeCell ∈ ps → EnabledAccess ps addr .write

/-! ## Multi-Threaded State, Data-Race Predicate, and Operational Semantics -/

/-- Record of an active structured fork (`par::join` / `os::scope`):
    - `parent`: thread ID that forked `child`
    - `child`: spawned child thread ID
    - `splitExcls`: addresses whose `.excl a` was downgraded to `.shared a _` during this
      fork and will be restored to `.excl a` on `parent` when `parent` joins `child`. -/
structure ForkRecord where
  parent : Nat
  child : Nat
  splitExcls : List Nat
  deriving DecidableEq, Repr

/-- Reclaim a joined child's capabilities onto its parent, filtering out temporary permissions
    on addresses in `splitExcls` and restoring `.excl a` for every `a ∈ splitExcls`. -/
def restorePerms (parentPerms childPerms : List ThreadPerm) (splitExcls : List Nat) : List ThreadPerm :=
  (parentPerms ++ childPerms).filter (fun p => !splitExcls.contains p.addr) ++
    splitExcls.map ThreadPerm.excl

/-- A multi-threaded machine configuration in the standalone capability model:
    - `active`: finite list of active thread IDs
    - `perms`: per-thread capability lists
    - `kind`: fixed global per-address cell kind (static type/kind of each cell, invariant across steps)
    - `heap`: shared cell store (values per address)
    - `nextTid`: next fresh thread ID
    - `forks`: active parent–child fork ownership records tracking downgraded `.excl` capabilities -/
structure ConcState where
  active : List Nat
  perms : Nat → List ThreadPerm
  kind : Nat → LocKind
  heap : Nat → Option Value
  nextTid : Nat
  forks : List ForkRecord := []

/-- **Formal Data-Race Definition:**
    Two distinct active threads `t1 ≠ t2` are simultaneously enabled to perform conflicting
    accesses (`k1.conflicts k2 = true`) to the same address `addr`.
    This rules out both write-vs-any races and sync-vs-plain-read races. -/
def DataRace (st : ConcState) : Prop :=
  ∃ t1 t2 addr k1 k2,
    t1 ∈ st.active ∧ t2 ∈ st.active ∧ t1 ≠ t2 ∧
    EnabledAccess (st.perms t1) addr k1 ∧
    EnabledAccess (st.perms t2) addr k2 ∧
    k1.conflicts k2 = true

/-- Permission splitting for `par::join` / `os::scope`:
    a parent's capability set `parent` is split into `(left, right)` under the global
    per-address cell-kind map `kind`, recording `splitExcls` (addresses whose `.excl a`
    was downgraded for the duration of the fork) such that:
    1. Every permission in `left` or `right` comes from `parent`, or downgrades an `.excl a`
       in `parent` to `.shared a k` matching `kind a = k` with `k ≠ .unsafeCell`.
    2. Exclusive permissions are disjoint between `left` and `right` (no aliasing).
    3. Every permission given to the spawned sibling `right` is `ThreadSafe` (no `UnsafeCell`).
    4. Any `shared a .unsafeCell` remaining on `left` cannot also be accessed from `right`.
    5. Every `a ∈ splitExcls` came from `.excl a ∈ parent`, is no longer held as `.excl a`
       on either `left` or `right`, and is not held as `.shared a .unsafeCell` on `left`. -/
structure ValidSplit (kind : Nat → LocKind) (parent left right : List ThreadPerm)
    (splitExcls : List Nat) : Prop where
  leftFrom : ∀ p ∈ left,
      p ∈ parent ∨ (∃ a k, p = .shared a k ∧ kind a = k ∧ k ≠ .unsafeCell ∧ .excl a ∈ parent)
  rightFrom : ∀ p ∈ right,
      p ∈ parent ∨ (∃ a k, p = .shared a k ∧ kind a = k ∧ k ≠ .unsafeCell ∧ .excl a ∈ parent)
  rightThreadSafe : ∀ p ∈ right, p.isThreadSafe = true
  exclDisjLeft : ∀ a, .excl a ∈ left → ∀ p ∈ right, p.addr ≠ a
  exclDisjRight : ∀ a, .excl a ∈ right → ∀ p ∈ left, p.addr ≠ a
  /-- Any thread-pinned `UnsafeCell` remaining on `left` cannot also be accessed from `right`. -/
  unsafeCellDisjLeft : ∀ a, .shared a .unsafeCell ∈ left → ∀ p ∈ right, p.addr ≠ a
  /-- Every address in `splitExcls` was exclusively owned by `parent` before the split. -/
  splitFromExcl : ∀ a ∈ splitExcls, .excl a ∈ parent
  /-- Neither branch retains `.excl a` while `a ∈ splitExcls` is split across parent and child. -/
  splitNoExclLeft : ∀ a ∈ splitExcls, .excl a ∉ left
  splitNoExclRight : ∀ a ∈ splitExcls, .excl a ∉ right
  /-- `left` cannot retain `.shared a .unsafeCell` for any `a ∈ splitExcls`. -/
  splitNoUnsafeLeft : ∀ a ∈ splitExcls, .shared a .unsafeCell ∉ left

/-- Multi-threaded operational step relation (`ConcStep`):
    - `localRead`: active thread `t` performs an enabled unsynchronized read (heap unchanged)
    - `localWrite`: active thread `t` performs an enabled unsynchronized write updating `heap addr`
    - `localSync`: active thread `t` performs a synchronized atomic/lock op updating `heap addr`
    - `fork`: active thread `t` forks fresh child `st.nextTid` (`par::join` / `os::scope`) via
      `ValidSplit`, recording `{ parent := t, child := st.nextTid, splitExcls := splitExcls }`
      and refusing to re-propagate any address in an active fork's `splitExcls` to the new child
    - `join`: the actual parent `f.parent` recorded in `f ∈ st.forks` joins `f.child` (provided
      `f.child` has no unjoined child forks of its own), reclaiming `f.child`'s remaining
      capabilities AND restoring `.excl a` for every `a ∈ f.splitExcls`
    - `finish`: active thread `tChild` terminates, releases its capabilities, removes `tChild`
      from `active`, and cleans up any fork records involving `tChild` -/
inductive ConcStep : ConcState → ConcState → Prop where
  | localRead {st : ConcState} {t addr : Nat} :
      t ∈ st.active →
      EnabledAccess (st.perms t) addr .read →
      ConcStep st st
  | localWrite {st : ConcState} {t addr : Nat} {v : Value} :
      t ∈ st.active →
      EnabledAccess (st.perms t) addr .write →
      ConcStep st { st with heap := fun a => if a == addr then some v else st.heap a }
  | localSync {st : ConcState} {t addr : Nat} {v : Value} :
      t ∈ st.active →
      EnabledAccess (st.perms t) addr .sync →
      ConcStep st { st with heap := fun a => if a == addr then some v else st.heap a }
  | fork {st : ConcState} {t : Nat} {left right : List ThreadPerm} {splitExcls : List Nat} :
      t ∈ st.active →
      st.nextTid ∉ st.active →
      ValidSplit st.kind (st.perms t) left right splitExcls →
      (∀ f ∈ st.forks, ∀ a ∈ f.splitExcls, ∀ p ∈ right, p.addr ≠ a) →
      ConcStep st
        { active := st.nextTid :: st.active
          perms := fun tid =>
            if tid == st.nextTid then right
            else if tid == t then left
            else st.perms tid
          kind := st.kind
          heap := st.heap
          nextTid := st.nextTid + 1
          forks := { parent := t, child := st.nextTid, splitExcls := splitExcls } :: st.forks }
  | join {st : ConcState} {f : ForkRecord} :
      f ∈ st.forks →
      f.parent ∈ st.active →
      f.child ∈ st.active →
      f.parent ≠ f.child →
      (∀ f' ∈ st.forks, f'.parent ≠ f.child) →
      ConcStep st
        { active := st.active.erase f.child
          perms := fun tid =>
            if tid == f.child then []
            else if tid == f.parent then
              restorePerms (st.perms f.parent) (st.perms f.child) f.splitExcls
            else st.perms tid
          kind := st.kind
          heap := st.heap
          nextTid := st.nextTid
          forks := st.forks.filter (fun f' => f' != f) }
  | finish {st : ConcState} {tChild : Nat} :
      tChild ∈ st.active →
      ConcStep st
        { active := st.active.erase tChild
          perms := fun tid => if tid == tChild then [] else st.perms tid
          kind := st.kind
          heap := st.heap
          nextTid := st.nextTid
          forks := st.forks.filter (fun f => f.child != tChild && f.parent != tChild) }

/-- Multi-step reflexive-transitive closure of `ConcStep`. -/
inductive ConcSteps : ConcState → ConcState → Prop where
  | refl (st : ConcState) : ConcSteps st st
  | step {s1 s2 s3 : ConcState} : ConcStep s1 s2 → ConcSteps s2 s3 → ConcSteps s1 s3

/-! ## Global Concurrency Invariant (`ConcOk`) & Data-Race Freedom -/

/-- Well-formedness invariant on active parent–child fork ownership records (`st.forks`):
    1. Every `f ∈ st.forks` connects two distinct active threads (`f.parent ≠ f.child`).
    2. Each forked child appears at most once in `st.forks` (`(st.forks.map ForkRecord.child).Nodup`),
       giving every child a unique parent authorized to join it.
    3. For every `f ∈ st.forks` and `a ∈ f.splitExcls`:
       - no active thread `t` other than `f.parent` or `f.child` holds any permission on `a`;
       - neither `f.parent` nor `f.child` holds `.excl a` or `.shared a .unsafeCell`;
       - `a` does not appear in `f'.splitExcls` for any distinct `f' ≠ f` in `st.forks`. -/
structure ForksOk (st : ConcState) : Prop where
  parentActive : ∀ f ∈ st.forks, f.parent ∈ st.active
  childActive : ∀ f ∈ st.forks, f.child ∈ st.active
  parentNeChild : ∀ f ∈ st.forks, f.parent ≠ f.child
  childrenNodup : (st.forks.map ForkRecord.child).Nodup
  splitExclusiveToPair : ∀ f ∈ st.forks, ∀ a ∈ f.splitExcls,
      ∀ t ∈ st.active, t ≠ f.parent → t ≠ f.child →
      ∀ p ∈ st.perms t, p.addr ≠ a
  splitNoExclOrUnsafe : ∀ f ∈ st.forks, ∀ a ∈ f.splitExcls,
      .excl a ∉ st.perms f.parent ∧
      .excl a ∉ st.perms f.child ∧
      .shared a .unsafeCell ∉ st.perms f.parent ∧
      .shared a .unsafeCell ∉ st.perms f.child
  splitDisjoint : ∀ f1 ∈ st.forks, ∀ f2 ∈ st.forks, f1 ≠ f2 →
      ∀ a ∈ f1.splitExcls, a ∉ f2.splitExcls

/-- **Global Concurrency Invariant (`ConcOk`):**
    1. **Exclusive Disjointness**: if active thread `t1` holds `.excl a`, then no other active
       thread `t2 ≠ t1` holds any permission on `a`.
    2. **UnsafeCell Thread-Pinning**: `.shared a .unsafeCell` is never held by two distinct
       active threads, and never coexists with any other thread's permission on `a`.
    3. **Kind Consistency**: every `.shared a k` held by any active thread agrees with the
       global static cell kind `st.kind a = k`.
    4. **Fork Ownership & Split-Exclusive Integrity**: `ForksOk st` holds on `st.forks`. -/
structure ConcOk (st : ConcState) : Prop where
  exclDisjoint : ∀ t1 t2 a,
      t1 ∈ st.active → t2 ∈ st.active → t1 ≠ t2 →
      .excl a ∈ st.perms t1 → ∀ p ∈ st.perms t2, p.addr ≠ a
  unsafeCellPinned : ∀ t1 t2 a,
      t1 ∈ st.active → t2 ∈ st.active → t1 ≠ t2 →
      .shared a .unsafeCell ∈ st.perms t1 → ∀ p ∈ st.perms t2, p.addr ≠ a
  kindConsistent : ∀ t ∈ st.active, ∀ a k,
      .shared a k ∈ st.perms t → st.kind a = k
  forksOk : ForksOk st

/-- Any single-threaded initial state with kind-consistent shared permissions satisfies `ConcOk`. -/
theorem concOk_init (initPerms : List ThreadPerm) (kind : Nat → LocKind) (heap : Nat → Option Value)
    (hkind : ∀ a k, .shared a k ∈ initPerms → kind a = k) :
    ConcOk ⟨[0], fun t => if t == 0 then initPerms else [], kind, heap, 1, []⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t1 t2 _ h1 h2 hne
    simp only [List.mem_singleton] at h1 h2
    exact absurd (h1.trans h2.symm) hne
  · intro t1 t2 _ h1 h2 hne
    simp only [List.mem_singleton] at h1 h2
    exact absurd (h1.trans h2.symm) hne
  · intro t ht a k hm
    simp only [List.mem_singleton] at ht
    subst ht
    simp only [beq_self_eq_true, ↓reduceIte] at hm
    exact hkind a k hm
  · refine ⟨?_, ?_, ?_, List.nodup_nil, ?_, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h

/-- Helper: every `EnabledAccess` yields a concrete `ThreadPerm` at `addr`. -/
theorem enabledAccess_perm {ps : List ThreadPerm} {addr : Nat} {k : AccessKind}
    (h : EnabledAccess ps addr k) :
    ∃ p ∈ ps, p.addr = addr := by
  cases h with
  | exclRead hm | exclWrite hm | exclSync hm => exact ⟨.excl addr, hm, rfl⟩
  | freezeRead hm => exact ⟨.shared addr .freeze, hm, rfl⟩
  | syncOp hm => exact ⟨.shared addr .sync, hm, rfl⟩
  | unsafeRead hm | unsafeWrite hm => exact ⟨.shared addr .unsafeCell, hm, rfl⟩

/-- Helper: an unsynchronized `write` requires either `.excl addr` or `.shared addr .unsafeCell`. -/
theorem enabledWrite_perm {ps : List ThreadPerm} {addr : Nat}
    (h : EnabledAccess ps addr .write) :
    .excl addr ∈ ps ∨ .shared addr .unsafeCell ∈ ps := by
  cases h with
  | exclWrite hm => exact Or.inl hm
  | unsafeWrite hm => exact Or.inr hm

/-- Helper: a synchronized `sync` access requires either `.excl addr` or `.shared addr .sync`. -/
theorem enabledSync_perm {ps : List ThreadPerm} {addr : Nat}
    (h : EnabledAccess ps addr .sync) :
    .excl addr ∈ ps ∨ .shared addr .sync ∈ ps := by
  cases h with
  | exclSync hm => exact Or.inl hm
  | syncOp hm => exact Or.inr hm

/-- Helper: an unsynchronized `read` requires `.excl addr`, `.shared addr .freeze`, or `.shared addr .unsafeCell`. -/
theorem enabledRead_perm {ps : List ThreadPerm} {addr : Nat}
    (h : EnabledAccess ps addr .read) :
    .excl addr ∈ ps ∨ .shared addr .freeze ∈ ps ∨ .shared addr .unsafeCell ∈ ps := by
  cases h with
  | exclRead hm => exact Or.inl hm
  | freezeRead hm => exact Or.inr (Or.inl hm)
  | unsafeRead hm => exact Or.inr (Or.inr hm)

/-- Helper: in a `ConcOk` state, an unsynchronized `write` cannot coexist with any access on another thread. -/
theorem concOk_no_write_conflict {st : ConcState} (hok : ConcOk st)
    {t1 t2 addr : Nat} {k2 : AccessKind}
    (h1 : t1 ∈ st.active) (h2 : t2 ∈ st.active) (hne : t1 ≠ t2)
    (ha1 : EnabledAccess (st.perms t1) addr .write)
    (ha2 : EnabledAccess (st.perms t2) addr k2) : False := by
  obtain ⟨p2, hp2, haddr2⟩ := enabledAccess_perm ha2
  rcases enabledWrite_perm ha1 with hexcl | huc
  · exact hok.exclDisjoint t1 t2 addr h1 h2 hne hexcl p2 hp2 haddr2
  · exact hok.unsafeCellPinned t1 t2 addr h1 h2 hne huc p2 hp2 haddr2

/-- Helper: in a `ConcOk` state, a synchronized `sync` op cannot coexist with a plain `read` on another thread. -/
theorem concOk_no_sync_read_conflict {st : ConcState} (hok : ConcOk st)
    {t1 t2 addr : Nat}
    (h1 : t1 ∈ st.active) (h2 : t2 ∈ st.active) (hne : t1 ≠ t2)
    (ha1 : EnabledAccess (st.perms t1) addr .sync)
    (ha2 : EnabledAccess (st.perms t2) addr .read) : False := by
  rcases enabledSync_perm ha1 with hex1 | hsync1
  · obtain ⟨p2, hp2, haddr2⟩ := enabledAccess_perm ha2
    exact hok.exclDisjoint t1 t2 addr h1 h2 hne hex1 p2 hp2 haddr2
  · rcases enabledRead_perm ha2 with hex2 | hfrz2 | huc2
    · exact hok.exclDisjoint t2 t1 addr h2 h1 (Ne.symm hne) hex2 (.shared addr .sync) hsync1 rfl
    · have hk1 : st.kind addr = .sync := hok.kindConsistent t1 h1 addr .sync hsync1
      have hk2 : st.kind addr = .freeze := hok.kindConsistent t2 h2 addr .freeze hfrz2
      have hcontra : LocKind.sync = .freeze := hk1.symm.trans hk2
      cases hcontra
    · exact hok.unsafeCellPinned t2 t1 addr h2 h1 (Ne.symm hne) huc2 (.shared addr .sync) hsync1 rfl

/-- **Single-State Data-Race Freedom (`concOk_no_data_race`):**
    No `ConcOk` state can exhibit a `DataRace`. -/
theorem concOk_no_data_race {st : ConcState} (hok : ConcOk st) : ¬ DataRace st := by
  rintro ⟨t1, t2, addr, k1, k2, h1, h2, hne, ha1, ha2, hconf⟩
  match k1, k2, ha1, ha2, hconf with
  | .read, .read, _, _, h => cases h
  | .read, .write, ha1, ha2, _ => exact concOk_no_write_conflict hok h2 h1 (Ne.symm hne) ha2 ha1
  | .read, .sync, ha1, ha2, _ => exact concOk_no_sync_read_conflict hok h2 h1 (Ne.symm hne) ha2 ha1
  | .write, _, ha1, ha2, _ => exact concOk_no_write_conflict hok h1 h2 hne ha1 ha2
  | .sync, .read, ha1, ha2, _ => exact concOk_no_sync_read_conflict hok h1 h2 hne ha1 ha2
  | .sync, .write, ha1, ha2, _ => exact concOk_no_write_conflict hok h2 h1 (Ne.symm hne) ha2 ha1
  | .sync, .sync, _, _, h => cases h

/-- Helper: any permission produced by `ValidSplit` derives from a parent permission on the same address. -/
theorem ValidSplit.parent_has_addr {kind : Nat → LocKind} {parent left right : List ThreadPerm}
    {splitExcls : List Nat} (hs : ValidSplit kind parent left right splitExcls) :
    (∀ p ∈ left, ∃ q ∈ parent, q.addr = p.addr) ∧
    (∀ p ∈ right, ∃ q ∈ parent, q.addr = p.addr) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases hs.leftFrom p hp with hm | ⟨a, k, rfl, _, _, hex⟩
    · exact ⟨p, hm, rfl⟩
    · exact ⟨.excl a, hex, rfl⟩
  · rcases hs.rightFrom p hp with hm | ⟨a, k, rfl, _, _, hex⟩
    · exact ⟨p, hm, rfl⟩
    · exact ⟨.excl a, hex, rfl⟩

/-- Helper: if `l.map f` has no duplicates, equal `f`-images in `l` imply equal elements. -/
theorem eq_of_map_nodup {α β : Type} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : f x = f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx'
    · rcases hy with rfl | hy'
      · rfl
      · exact absurd (hxy ▸ List.mem_map_of_mem hy') hnd.1
    · rcases hy with rfl | hy'
      · exact absurd (hxy.symm ▸ List.mem_map_of_mem hx') hnd.1
      · exact ih hnd.2 hx' hy'

/-- Helper: filtering a list preserves `Nodup` of its image under `f`. -/
theorem map_filter_nodup {α β : Type} {f : α → β} {p : α → Bool} {l : List α}
    (hnd : (l.map f).Nodup) : ((l.filter p).map f).Nodup :=
  hnd.sublist (List.filter_sublist.map f)

/-- Helper (constructive): if `x ≠ y` and `x ∈ l`, then `x ∈ l.erase y`. -/
theorem mem_erase_of_ne_nat {x y : Nat} {l : List Nat} (hne : x ≠ y) (hx : x ∈ l) :
    x ∈ l.erase y := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.erase_cons]
    by_cases hay : a = y
    · subst hay
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd rfl hne
      · exact hx'
    · simp only [beq_eq_false_iff_ne.mpr hay, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hx')

/-- Helper: membership characterization for `restorePerms`. -/
theorem mem_restorePerms_iff {parentPerms childPerms : List ThreadPerm}
    {splitExcls : List Nat} {p : ThreadPerm} :
    p ∈ restorePerms parentPerms childPerms splitExcls ↔
      ((p ∈ parentPerms ∨ p ∈ childPerms) ∧ p.addr ∉ splitExcls) ∨
      (∃ a ∈ splitExcls, p = .excl a) := by
  simp only [restorePerms, List.mem_append, List.mem_filter, List.mem_map,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  constructor
  · rintro (⟨hmem, hnot⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl ⟨hmem, hnot⟩
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (⟨hmem, hnot⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl ⟨hmem, hnot⟩
    · exact Or.inr ⟨a, ha, rfl⟩

/-- Helper: if `f ∈ st.forks` and `a ∈ f.splitExcls` in a `ConcOk` state, NO active thread
    holds `.excl a`. -/
theorem ForksOk.no_active_excl_of_split {st : ConcState} (hfok : ForksOk st)
    {f : ForkRecord} (hf : f ∈ st.forks) {a : Nat} (ha : a ∈ f.splitExcls)
    {t : Nat} (ht : t ∈ st.active) : ThreadPerm.excl a ∉ st.perms t := by
  intro hex
  by_cases htp : t = f.parent
  · subst htp
    exact (hfok.splitNoExclOrUnsafe f hf a ha).1 hex
  · by_cases htc : t = f.child
    · subst htc
      exact (hfok.splitNoExclOrUnsafe f hf a ha).2.1 hex
    · exact hfok.splitExclusiveToPair f hf a ha t ht htp htc (.excl a) hex rfl

/-- **`ConcStep` Preservation (`concStep_preserves_concOk`):**
    Every concurrent step (`localRead`, `localWrite`, `localSync`, `fork`, `join`, `finish`)
    preserves `ConcOk` (including `ForksOk`). -/
theorem concStep_preserves_concOk {st st' : ConcState}
    (hok : ConcOk st) (hstep : ConcStep st st') : ConcOk st' := by
  cases hstep with
  | localRead _ _ => exact hok
  | localWrite _ _ =>
    exact ⟨hok.exclDisjoint, hok.unsafeCellPinned, hok.kindConsistent,
      ⟨hok.forksOk.parentActive, hok.forksOk.childActive, hok.forksOk.parentNeChild,
       hok.forksOk.childrenNodup, hok.forksOk.splitExclusiveToPair,
       hok.forksOk.splitNoExclOrUnsafe, hok.forksOk.splitDisjoint⟩⟩
  | localSync _ _ =>
    exact ⟨hok.exclDisjoint, hok.unsafeCellPinned, hok.kindConsistent,
      ⟨hok.forksOk.parentActive, hok.forksOk.childActive, hok.forksOk.parentNeChild,
       hok.forksOk.childrenNodup, hok.forksOk.splitExclusiveToPair,
       hok.forksOk.splitNoExclOrUnsafe, hok.forksOk.splitDisjoint⟩⟩
  | fork ht hfresh hsplit hnoReprop =>
    rename_i t left right splitExcls
    let newRec : ForkRecord := { parent := t, child := st.nextTid, splitExcls := splitExcls }
    have htNeN : t ≠ st.nextTid := fun h => hfresh (h ▸ ht)
    have hsplitDisjOld : ∀ f' ∈ st.forks, ∀ a ∈ splitExcls, a ∉ f'.splitExcls := by
      intro f' hf' a ha ha'
      exact hok.forksOk.no_active_excl_of_split hf' ha' ht (hsplit.splitFromExcl a ha)
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `exclDisjoint`
      intro t1 t2 a h1 h2 hne hex1 p2 hp2
      simp only [List.mem_cons] at h1 h2
      by_cases h1n : t1 = st.nextTid
      · subst h1n
        simp only [beq_self_eq_true, ↓reduceIte] at hex1
        have h2neN : t2 ≠ st.nextTid := Ne.symm hne
        have h2act : t2 ∈ st.active := by rcases h2 with rfl | h2'; exact absurd rfl h2neN; exact h2'
        simp only [beq_eq_false_iff_ne.mpr h2neN, Bool.false_eq_true, ↓reduceIte] at hp2
        by_cases h2t : t2 = t
        · subst h2t
          simp only [beq_self_eq_true, ↓reduceIte] at hp2
          exact hsplit.exclDisjRight a hex1 p2 hp2
        · simp only [beq_eq_false_iff_ne.mpr h2t, Bool.false_eq_true, ↓reduceIte] at hp2
          rcases hsplit.rightFrom (.excl a) hex1 with hexP | ⟨_, _, hcon, _, _, _⟩
          · exact hok.exclDisjoint t t2 a ht h2act (Ne.symm h2t) hexP p2 hp2
          · cases hcon
      · simp only [beq_eq_false_iff_ne.mpr h1n, Bool.false_eq_true, ↓reduceIte] at hex1
        have h1act : t1 ∈ st.active := by rcases h1 with rfl | h1'; exact absurd rfl h1n; exact h1'
        by_cases h1t : t1 = t
        · subst h1t
          simp only [beq_self_eq_true, ↓reduceIte] at hex1
          by_cases h2n : t2 = st.nextTid
          · subst h2n
            simp only [beq_self_eq_true, ↓reduceIte] at hp2
            exact hsplit.exclDisjLeft a hex1 p2 hp2
          · have h2act : t2 ∈ st.active := by rcases h2 with rfl | h2'; exact absurd rfl h2n; exact h2'
            simp only [beq_eq_false_iff_ne.mpr h2n, beq_eq_false_iff_ne.mpr (Ne.symm hne), Bool.false_eq_true, ↓reduceIte] at hp2
            rcases hsplit.leftFrom (.excl a) hex1 with hexP | ⟨_, _, hcon, _, _, _⟩
            · exact hok.exclDisjoint t1 t2 a ht h2act hne hexP p2 hp2
            · cases hcon
        · simp only [beq_eq_false_iff_ne.mpr h1t, Bool.false_eq_true, ↓reduceIte] at hex1
          by_cases h2n : t2 = st.nextTid
          · subst h2n
            simp only [beq_self_eq_true, ↓reduceIte] at hp2
            obtain ⟨q, hq, hqa⟩ := hsplit.parent_has_addr.2 p2 hp2
            rw [← hqa]
            exact hok.exclDisjoint t1 t a h1act ht h1t hex1 q hq
          · have h2act : t2 ∈ st.active := by rcases h2 with rfl | h2'; exact absurd rfl h2n; exact h2'
            simp only [beq_eq_false_iff_ne.mpr h2n, Bool.false_eq_true, ↓reduceIte] at hp2
            by_cases h2t : t2 = t
            · subst h2t
              simp only [beq_self_eq_true, ↓reduceIte] at hp2
              obtain ⟨q, hq, hqa⟩ := hsplit.parent_has_addr.1 p2 hp2
              rw [← hqa]
              exact hok.exclDisjoint t1 t2 a h1act ht h1t hex1 q hq
            · simp only [beq_eq_false_iff_ne.mpr h2t, Bool.false_eq_true, ↓reduceIte] at hp2
              exact hok.exclDisjoint t1 t2 a h1act h2act hne hex1 p2 hp2
    · -- `unsafeCellPinned`
      intro t1 t2 a h1 h2 hne huc1 p2 hp2
      simp only [List.mem_cons] at h1 h2
      by_cases h1n : t1 = st.nextTid
      · subst h1n
        simp only [beq_self_eq_true, ↓reduceIte] at huc1
        have hts := hsplit.rightThreadSafe (.shared a .unsafeCell) huc1
        simp [ThreadPerm.isThreadSafe] at hts
      · simp only [beq_eq_false_iff_ne.mpr h1n, Bool.false_eq_true, ↓reduceIte] at huc1
        have h1act : t1 ∈ st.active := by rcases h1 with rfl | h1'; exact absurd rfl h1n; exact h1'
        by_cases h1t : t1 = t
        · subst h1t
          simp only [beq_self_eq_true, ↓reduceIte] at huc1
          have hucP : .shared a .unsafeCell ∈ st.perms t1 := by
            rcases hsplit.leftFrom (.shared a .unsafeCell) huc1 with hm | ⟨_, _, heq, _, hnk, _⟩
            · exact hm
            · cases heq; exact absurd rfl hnk
          by_cases h2n : t2 = st.nextTid
          · subst h2n
            simp only [beq_self_eq_true, ↓reduceIte] at hp2
            exact hsplit.unsafeCellDisjLeft a huc1 p2 hp2
          · have h2act : t2 ∈ st.active := by rcases h2 with rfl | h2'; exact absurd rfl h2n; exact h2'
            simp only [beq_eq_false_iff_ne.mpr h2n, beq_eq_false_iff_ne.mpr (Ne.symm hne), Bool.false_eq_true, ↓reduceIte] at hp2
            exact hok.unsafeCellPinned t1 t2 a ht h2act hne hucP p2 hp2
        · simp only [beq_eq_false_iff_ne.mpr h1t, Bool.false_eq_true, ↓reduceIte] at huc1
          by_cases h2n : t2 = st.nextTid
          · subst h2n
            simp only [beq_self_eq_true, ↓reduceIte] at hp2
            obtain ⟨q, hq, hqa⟩ := hsplit.parent_has_addr.2 p2 hp2
            rw [← hqa]
            exact hok.unsafeCellPinned t1 t a h1act ht h1t huc1 q hq
          · have h2act : t2 ∈ st.active := by rcases h2 with rfl | h2'; exact absurd rfl h2n; exact h2'
            simp only [beq_eq_false_iff_ne.mpr h2n, Bool.false_eq_true, ↓reduceIte] at hp2
            by_cases h2t : t2 = t
            · subst h2t
              simp only [beq_self_eq_true, ↓reduceIte] at hp2
              obtain ⟨q, hq, hqa⟩ := hsplit.parent_has_addr.1 p2 hp2
              rw [← hqa]
              exact hok.unsafeCellPinned t1 t2 a h1act ht h1t huc1 q hq
            · simp only [beq_eq_false_iff_ne.mpr h2t, Bool.false_eq_true, ↓reduceIte] at hp2
              exact hok.unsafeCellPinned t1 t2 a h1act h2act hne huc1 p2 hp2
    · -- `kindConsistent`
      intro t1 h1 a k hm
      simp only [List.mem_cons] at h1
      by_cases h1n : t1 = st.nextTid
      · subst h1n
        simp only [beq_self_eq_true, ↓reduceIte] at hm
        rcases hsplit.rightFrom (.shared a k) hm with hmp | ⟨_, _, heq, hkk, _, _⟩
        · exact hok.kindConsistent t ht a k hmp
        · cases heq; exact hkk
      · simp only [beq_eq_false_iff_ne.mpr h1n, Bool.false_eq_true, ↓reduceIte] at hm
        have h1act : t1 ∈ st.active := by rcases h1 with rfl | h1'; exact absurd rfl h1n; exact h1'
        by_cases h1t : t1 = t
        · subst h1t
          simp only [beq_self_eq_true, ↓reduceIte] at hm
          rcases hsplit.leftFrom (.shared a k) hm with hmp | ⟨_, _, heq, hkk, _, _⟩
          · exact hok.kindConsistent _ ht a k hmp
          · cases heq; exact hkk
        · simp only [beq_eq_false_iff_ne.mpr h1t, Bool.false_eq_true, ↓reduceIte] at hm
          exact hok.kindConsistent t1 h1act a k hm
    · -- `forksOk`
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- `parentActive`
        intro f hf
        simp only [List.mem_cons] at hf ⊢
        rcases hf with rfl | hf'
        · exact Or.inr ht
        · exact Or.inr (hok.forksOk.parentActive f hf')
      · -- `childActive`
        intro f hf
        simp only [List.mem_cons] at hf ⊢
        rcases hf with rfl | hf'
        · exact Or.inl rfl
        · exact Or.inr (hok.forksOk.childActive f hf')
      · -- `parentNeChild`
        intro f hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hf'
        · exact htNeN
        · exact hok.forksOk.parentNeChild f hf'
      · -- `childrenNodup`
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hok.forksOk.childrenNodup⟩
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨f', hf', hch⟩ := hmem
        exact hfresh (hch ▸ hok.forksOk.childActive f' hf')
      · -- `splitExclusiveToPair`
        intro f hf a ha u hu huP huC p hp
        simp only [List.mem_cons] at hf hu
        rcases hf with rfl | hf'
        · -- `f = newRec`
          have huNeN : u ≠ st.nextTid := huC
          have huAct : u ∈ st.active := by
            rcases hu with rfl | hu'; exact absurd rfl huNeN; exact hu'
          simp only [beq_eq_false_iff_ne.mpr huNeN, beq_eq_false_iff_ne.mpr huP,
            Bool.false_eq_true, ↓reduceIte] at hp
          exact hok.exclDisjoint t u a ht huAct (Ne.symm huP) (hsplit.splitFromExcl a ha) p hp
        · -- `f ∈ st.forks`
          by_cases hun : u = st.nextTid
          · subst hun
            simp only [beq_self_eq_true, ↓reduceIte] at hp
            exact hnoReprop f hf' a ha p hp
          · simp only [beq_eq_false_iff_ne.mpr hun, Bool.false_eq_true, ↓reduceIte] at hp
            have huAct : u ∈ st.active := by
              rcases hu with rfl | hu'; exact absurd rfl hun; exact hu'
            by_cases hut : u = t
            · subst hut
              simp only [beq_self_eq_true, ↓reduceIte] at hp
              obtain ⟨q, hq, hqa⟩ := hsplit.parent_has_addr.1 p hp
              rw [← hqa]
              exact hok.forksOk.splitExclusiveToPair f hf' a ha u ht huP huC q hq
            · simp only [beq_eq_false_iff_ne.mpr hut, Bool.false_eq_true, ↓reduceIte] at hp
              exact hok.forksOk.splitExclusiveToPair f hf' a ha u huAct huP huC p hp
      · -- `splitNoExclOrUnsafe`
        intro f hf a ha
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hf'
        · -- `f = newRec`
          simp only [beq_eq_false_iff_ne.mpr htNeN, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hsplit.splitNoExclLeft a ha, hsplit.splitNoExclRight a ha,
            hsplit.splitNoUnsafeLeft a ha, ?_⟩
          intro huc
          have hts := hsplit.rightThreadSafe (.shared a .unsafeCell) huc
          simp [ThreadPerm.isThreadSafe] at hts
        · -- `f ∈ st.forks`
          have hfpNeN : f.parent ≠ st.nextTid := fun h => hfresh (h ▸ hok.forksOk.parentActive f hf')
          have hfcNeN : f.child ≠ st.nextTid := fun h => hfresh (h ▸ hok.forksOk.childActive f hf')
          have hprev := hok.forksOk.splitNoExclOrUnsafe f hf' a ha
          simp only [beq_eq_false_iff_ne.mpr hfpNeN, beq_eq_false_iff_ne.mpr hfcNeN,
            Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_⟩
          · by_cases hfp : f.parent = t
            · subst hfp
              simp only [beq_self_eq_true, ↓reduceIte]
              intro hex
              rcases hsplit.leftFrom (.excl a) hex with hm | ⟨_, _, hcon, _, _, _⟩
              · exact hprev.1 hm
              · cases hcon
            · simp only [beq_eq_false_iff_ne.mpr hfp, Bool.false_eq_true, ↓reduceIte]
              exact hprev.1
          · by_cases hfc : f.child = t
            · subst hfc
              simp only [beq_self_eq_true, ↓reduceIte]
              intro hex
              rcases hsplit.leftFrom (.excl a) hex with hm | ⟨_, _, hcon, _, _, _⟩
              · exact hprev.2.1 hm
              · cases hcon
            · simp only [beq_eq_false_iff_ne.mpr hfc, Bool.false_eq_true, ↓reduceIte]
              exact hprev.2.1
          · by_cases hfp : f.parent = t
            · subst hfp
              simp only [beq_self_eq_true, ↓reduceIte]
              intro huc
              rcases hsplit.leftFrom (.shared a .unsafeCell) huc with hm | ⟨_, _, heq, _, hnk, _⟩
              · exact hprev.2.2.1 hm
              · cases heq; exact absurd rfl hnk
            · simp only [beq_eq_false_iff_ne.mpr hfp, Bool.false_eq_true, ↓reduceIte]
              exact hprev.2.2.1
          · by_cases hfc : f.child = t
            · subst hfc
              simp only [beq_self_eq_true, ↓reduceIte]
              intro huc
              rcases hsplit.leftFrom (.shared a .unsafeCell) huc with hm | ⟨_, _, heq, _, hnk, _⟩
              · exact hprev.2.2.2 hm
              · cases heq; exact absurd rfl hnk
            · simp only [beq_eq_false_iff_ne.mpr hfc, Bool.false_eq_true, ↓reduceIte]
              exact hprev.2.2.2
      · -- `splitDisjoint`
        intro f1 hf1 f2 hf2 hne a ha1 ha2
        simp only [List.mem_cons] at hf1 hf2
        rcases hf1 with rfl | hf1'
        · rcases hf2 with rfl | hf2'
          · exact hne rfl
          · exact hsplitDisjOld f2 hf2' a ha1 ha2
        · rcases hf2 with rfl | hf2'
          · exact hsplitDisjOld f1 hf1' a ha2 ha1
          · exact hok.forksOk.splitDisjoint f1 hf1' f2 hf2' hne a ha1 ha2
  | join hf htP htC hnePC hnoSub =>
    rename_i f
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `exclDisjoint`
      intro t1 t2 a h1 h2 hne hex1 p2 hp2
      have h1a : t1 ∈ st.active := List.mem_of_mem_erase h1
      have h2a : t2 ∈ st.active := List.mem_of_mem_erase h2
      by_cases h1c : t1 = f.child
      · subst h1c; simp at hex1
      · simp only [beq_eq_false_iff_ne.mpr h1c, Bool.false_eq_true, ↓reduceIte] at hex1
        by_cases h2c : t2 = f.child
        · subst h2c; simp at hp2
        · simp only [beq_eq_false_iff_ne.mpr h2c, Bool.false_eq_true, ↓reduceIte] at hp2
          by_cases h1p : t1 = f.parent
          · subst h1p
            simp only [beq_self_eq_true, ↓reduceIte, mem_restorePerms_iff] at hex1
            simp only [beq_eq_false_iff_ne.mpr (Ne.symm hne), Bool.false_eq_true, ↓reduceIte] at hp2
            rcases hex1 with ⟨hexP | hexC, _⟩ | ⟨b, hb, heq⟩
            · exact hok.exclDisjoint _ t2 a htP h2a hne hexP p2 hp2
            · exact hok.exclDisjoint f.child t2 a htC h2a (Ne.symm h2c) hexC p2 hp2
            · cases heq
              exact hok.forksOk.splitExclusiveToPair f hf a hb t2 h2a (Ne.symm hne) h2c p2 hp2
          · simp only [beq_eq_false_iff_ne.mpr h1p, Bool.false_eq_true, ↓reduceIte] at hex1
            by_cases h2p : t2 = f.parent
            · subst h2p
              simp only [beq_self_eq_true, ↓reduceIte, mem_restorePerms_iff] at hp2
              rcases hp2 with ⟨hpP | hpC, _⟩ | ⟨b, hb, rfl⟩
              · exact hok.exclDisjoint t1 _ a h1a htP hne hex1 p2 hpP
              · exact hok.exclDisjoint t1 f.child a h1a htC h1c hex1 p2 hpC
              · intro hba
                have hba' : b = a := hba
                subst hba'
                exact hok.forksOk.splitExclusiveToPair f hf b hb t1 h1a h1p h1c (.excl b) hex1 rfl
            · simp only [beq_eq_false_iff_ne.mpr h2p, Bool.false_eq_true, ↓reduceIte] at hp2
              exact hok.exclDisjoint t1 t2 a h1a h2a hne hex1 p2 hp2
    · -- `unsafeCellPinned`
      intro t1 t2 a h1 h2 hne huc1 p2 hp2
      have h1a : t1 ∈ st.active := List.mem_of_mem_erase h1
      have h2a : t2 ∈ st.active := List.mem_of_mem_erase h2
      by_cases h1c : t1 = f.child
      · subst h1c; simp at huc1
      · simp only [beq_eq_false_iff_ne.mpr h1c, Bool.false_eq_true, ↓reduceIte] at huc1
        by_cases h2c : t2 = f.child
        · subst h2c; simp at hp2
        · simp only [beq_eq_false_iff_ne.mpr h2c, Bool.false_eq_true, ↓reduceIte] at hp2
          by_cases h1p : t1 = f.parent
          · subst h1p
            simp only [beq_self_eq_true, ↓reduceIte, mem_restorePerms_iff] at huc1
            simp only [beq_eq_false_iff_ne.mpr (Ne.symm hne), Bool.false_eq_true, ↓reduceIte] at hp2
            rcases huc1 with ⟨hucP | hucC, _⟩ | ⟨_, _, hcon⟩
            · exact hok.unsafeCellPinned _ t2 a htP h2a hne hucP p2 hp2
            · exact hok.unsafeCellPinned f.child t2 a htC h2a (Ne.symm h2c) hucC p2 hp2
            · cases hcon
          · simp only [beq_eq_false_iff_ne.mpr h1p, Bool.false_eq_true, ↓reduceIte] at huc1
            by_cases h2p : t2 = f.parent
            · subst h2p
              simp only [beq_self_eq_true, ↓reduceIte, mem_restorePerms_iff] at hp2
              rcases hp2 with ⟨hpP | hpC, _⟩ | ⟨b, hb, rfl⟩
              · exact hok.unsafeCellPinned t1 _ a h1a htP hne huc1 p2 hpP
              · exact hok.unsafeCellPinned t1 f.child a h1a htC h1c huc1 p2 hpC
              · intro hba
                have hba' : b = a := hba
                subst hba'
                exact hok.forksOk.splitExclusiveToPair f hf b hb t1 h1a h1p h1c
                  (.shared b .unsafeCell) huc1 rfl
            · simp only [beq_eq_false_iff_ne.mpr h2p, Bool.false_eq_true, ↓reduceIte] at hp2
              exact hok.unsafeCellPinned t1 t2 a h1a h2a hne huc1 p2 hp2
    · -- `kindConsistent`
      intro t1 h1 a k hm
      have h1a : t1 ∈ st.active := List.mem_of_mem_erase h1
      by_cases h1c : t1 = f.child
      · subst h1c; simp at hm
      · simp only [beq_eq_false_iff_ne.mpr h1c, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases h1p : t1 = f.parent
        · subst h1p
          simp only [beq_self_eq_true, ↓reduceIte, mem_restorePerms_iff] at hm
          rcases hm with ⟨hmP | hmC, _⟩ | ⟨_, _, hcon⟩
          · exact hok.kindConsistent _ htP a k hmP
          · exact hok.kindConsistent f.child htC a k hmC
          · cases hcon
        · simp only [beq_eq_false_iff_ne.mpr h1p, Bool.false_eq_true, ↓reduceIte] at hm
          exact hok.kindConsistent t1 h1a a k hm
    · -- `forksOk`
      have hmemRem : ∀ f', f' ∈ st.forks.filter (fun f' => f' != f) →
          f' ∈ st.forks ∧ f' ≠ f ∧ f'.child ≠ f.child ∧ f'.parent ≠ f.child := by
        intro f' hf'
        simp only [List.mem_filter, bne_iff_ne] at hf'
        refine ⟨hf'.1, hf'.2, ?_, hnoSub f' hf'.1⟩
        intro hch
        exact hf'.2 (eq_of_map_nodup hok.forksOk.childrenNodup hf'.1 hf hch)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- `parentActive`
        intro f' hf'
        obtain ⟨hf'in, _, _, hneP⟩ := hmemRem f' hf'
        exact mem_erase_of_ne_nat hneP (hok.forksOk.parentActive f' hf'in)
      · -- `childActive`
        intro f' hf'
        obtain ⟨hf'in, _, hneC, _⟩ := hmemRem f' hf'
        exact mem_erase_of_ne_nat hneC (hok.forksOk.childActive f' hf'in)
      · -- `parentNeChild`
        intro f' hf'
        obtain ⟨hf'in, _, _, _⟩ := hmemRem f' hf'
        exact hok.forksOk.parentNeChild f' hf'in
      · -- `childrenNodup`
        exact map_filter_nodup hok.forksOk.childrenNodup
      · -- `splitExclusiveToPair`
        intro f' hf' b hb u hu huP huC p hp
        obtain ⟨hf'in, hneFF', hfcNeC, hfpNeC⟩ := hmemRem f' hf'
        have huAct : u ∈ st.active := List.mem_of_mem_erase hu
        by_cases huc : u = f.child
        · subst huc; simp at hp
        · simp only [beq_eq_false_iff_ne.mpr huc, Bool.false_eq_true, ↓reduceIte] at hp
          by_cases hup : u = f.parent
          · subst hup
            simp only [beq_self_eq_true, ↓reduceIte, mem_restorePerms_iff] at hp
            rcases hp with ⟨hpP | hpC, _⟩ | ⟨a, ha, rfl⟩
            · exact hok.forksOk.splitExclusiveToPair f' hf'in b hb f.parent htP huP huC p hpP
            · exact hok.forksOk.splitExclusiveToPair f' hf'in b hb f.child htC
                (Ne.symm hfpNeC) (Ne.symm hfcNeC) p hpC
            · intro hab
              have hab' : a = b := hab
              subst hab'
              exact hok.forksOk.splitDisjoint f hf f' hf'in (Ne.symm hneFF') a ha hb
          · simp only [beq_eq_false_iff_ne.mpr hup, Bool.false_eq_true, ↓reduceIte] at hp
            exact hok.forksOk.splitExclusiveToPair f' hf'in b hb u huAct huP huC p hp
      · -- `splitNoExclOrUnsafe`
        intro f' hf' b hb
        obtain ⟨hf'in, hneFF', hfcNeC, hfpNeC⟩ := hmemRem f' hf'
        have hprev := hok.forksOk.splitNoExclOrUnsafe f' hf'in b hb
        simp only [beq_eq_false_iff_ne.mpr hfpNeC, beq_eq_false_iff_ne.mpr hfcNeC,
          Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_⟩
        · by_cases hfp : f'.parent = f.parent
          · rw [hfp]; simp only [beq_self_eq_true, ↓reduceIte, mem_restorePerms_iff]
            rintro (⟨hpP | hpC, _⟩ | ⟨a, ha, heq⟩)
            · exact hprev.1 (hfp ▸ hpP)
            · exact hok.forksOk.splitExclusiveToPair f' hf'in b hb f.child htC
                (Ne.symm hfpNeC) (Ne.symm hfcNeC) (.excl b) hpC rfl
            · cases heq
              exact hok.forksOk.splitDisjoint f hf f' hf'in (Ne.symm hneFF') b ha hb
          · simp only [beq_eq_false_iff_ne.mpr hfp, Bool.false_eq_true, ↓reduceIte]
            exact hprev.1
        · by_cases hfc : f'.child = f.parent
          · rw [hfc]; simp only [beq_self_eq_true, ↓reduceIte, mem_restorePerms_iff]
            rintro (⟨hpP | hpC, _⟩ | ⟨a, ha, heq⟩)
            · exact hprev.2.1 (hfc ▸ hpP)
            · exact hok.forksOk.splitExclusiveToPair f' hf'in b hb f.child htC
                (Ne.symm hfpNeC) (Ne.symm hfcNeC) (.excl b) hpC rfl
            · cases heq
              exact hok.forksOk.splitDisjoint f hf f' hf'in (Ne.symm hneFF') b ha hb
          · simp only [beq_eq_false_iff_ne.mpr hfc, Bool.false_eq_true, ↓reduceIte]
            exact hprev.2.1
        · by_cases hfp : f'.parent = f.parent
          · rw [hfp]; simp only [beq_self_eq_true, ↓reduceIte, mem_restorePerms_iff]
            rintro (⟨hpP | hpC, _⟩ | ⟨_, _, hcon⟩)
            · exact hprev.2.2.1 (hfp ▸ hpP)
            · exact hok.forksOk.splitExclusiveToPair f' hf'in b hb f.child htC
                (Ne.symm hfpNeC) (Ne.symm hfcNeC) (.shared b .unsafeCell) hpC rfl
            · cases hcon
          · simp only [beq_eq_false_iff_ne.mpr hfp, Bool.false_eq_true, ↓reduceIte]
            exact hprev.2.2.1
        · by_cases hfc : f'.child = f.parent
          · rw [hfc]; simp only [beq_self_eq_true, ↓reduceIte, mem_restorePerms_iff]
            rintro (⟨hpP | hpC, _⟩ | ⟨_, _, hcon⟩)
            · exact hprev.2.2.2 (hfc ▸ hpP)
            · exact hok.forksOk.splitExclusiveToPair f' hf'in b hb f.child htC
                (Ne.symm hfpNeC) (Ne.symm hfcNeC) (.shared b .unsafeCell) hpC rfl
            · cases hcon
          · simp only [beq_eq_false_iff_ne.mpr hfc, Bool.false_eq_true, ↓reduceIte]
            exact hprev.2.2.2
      · -- `splitDisjoint`
        intro f1 hf1 f2 hf2 hne a ha1 ha2
        obtain ⟨hf1in, _, _, _⟩ := hmemRem f1 hf1
        obtain ⟨hf2in, _, _, _⟩ := hmemRem f2 hf2
        exact hok.forksOk.splitDisjoint f1 hf1in f2 hf2in hne a ha1 ha2
  | finish _htC =>
    rename_i tChild
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t1 t2 a h1 h2 hne hex1 p2 hp2
      have h1a : t1 ∈ st.active := List.mem_of_mem_erase h1
      have h2a : t2 ∈ st.active := List.mem_of_mem_erase h2
      by_cases h1c : t1 = tChild
      · subst h1c; simp at hex1
      · simp only [beq_eq_false_iff_ne.mpr h1c, Bool.false_eq_true, ↓reduceIte] at hex1
        by_cases h2c : t2 = tChild
        · subst h2c; simp at hp2
        · simp only [beq_eq_false_iff_ne.mpr h2c, Bool.false_eq_true, ↓reduceIte] at hp2
          exact hok.exclDisjoint t1 t2 a h1a h2a hne hex1 p2 hp2
    · intro t1 t2 a h1 h2 hne huc1 p2 hp2
      have h1a : t1 ∈ st.active := List.mem_of_mem_erase h1
      have h2a : t2 ∈ st.active := List.mem_of_mem_erase h2
      by_cases h1c : t1 = tChild
      · subst h1c; simp at huc1
      · simp only [beq_eq_false_iff_ne.mpr h1c, Bool.false_eq_true, ↓reduceIte] at huc1
        by_cases h2c : t2 = tChild
        · subst h2c; simp at hp2
        · simp only [beq_eq_false_iff_ne.mpr h2c, Bool.false_eq_true, ↓reduceIte] at hp2
          exact hok.unsafeCellPinned t1 t2 a h1a h2a hne huc1 p2 hp2
    · intro t1 h1 a k hm
      have h1a : t1 ∈ st.active := List.mem_of_mem_erase h1
      by_cases h1c : t1 = tChild
      · subst h1c; simp at hm
      · simp only [beq_eq_false_iff_ne.mpr h1c, Bool.false_eq_true, ↓reduceIte] at hm
        exact hok.kindConsistent t1 h1a a k hm
    · -- `forksOk`
      have hmemFin : ∀ f, f ∈ st.forks.filter (fun f => f.child != tChild && f.parent != tChild) →
          f ∈ st.forks ∧ f.child ≠ tChild ∧ f.parent ≠ tChild := by
        intro f hf
        simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hf
        exact ⟨hf.1, hf.2.1, hf.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro f hf
        obtain ⟨hfin, _, hneP⟩ := hmemFin f hf
        exact mem_erase_of_ne_nat hneP (hok.forksOk.parentActive f hfin)
      · intro f hf
        obtain ⟨hfin, hneC, _⟩ := hmemFin f hf
        exact mem_erase_of_ne_nat hneC (hok.forksOk.childActive f hfin)
      · intro f hf
        obtain ⟨hfin, _, _⟩ := hmemFin f hf
        exact hok.forksOk.parentNeChild f hfin
      · exact map_filter_nodup hok.forksOk.childrenNodup
      · intro f hf a ha u hu huP huC p hp
        obtain ⟨hfin, _, _⟩ := hmemFin f hf
        have huAct : u ∈ st.active := List.mem_of_mem_erase hu
        by_cases huc : u = tChild
        · subst huc; simp at hp
        · simp only [beq_eq_false_iff_ne.mpr huc, Bool.false_eq_true, ↓reduceIte] at hp
          exact hok.forksOk.splitExclusiveToPair f hfin a ha u huAct huP huC p hp
      · intro f hf a ha
        obtain ⟨hfin, hneC, hneP⟩ := hmemFin f hf
        simp only [beq_eq_false_iff_ne.mpr hneP, beq_eq_false_iff_ne.mpr hneC,
          Bool.false_eq_true, ↓reduceIte]
        exact hok.forksOk.splitNoExclOrUnsafe f hfin a ha
      · intro f1 hf1 f2 hf2 hne a ha1 ha2
        obtain ⟨hf1in, _, _⟩ := hmemFin f1 hf1
        obtain ⟨hf2in, _, _⟩ := hmemFin f2 hf2
        exact hok.forksOk.splitDisjoint f1 hf1in f2 hf2in hne a ha1 ha2

/-! ## Parent-Only Join Ownership Theorems -/

/-- **Parent-Only Join Ownership (`non_parent_cannot_join`):**
    In any `ConcOk` state where `f ∈ st.forks` records that `f.parent` forked `f.child`,
    no fork record `f' ∈ st.forks` can authorize a different thread `f'.parent ≠ f.parent`
    to join `f.child`. -/
theorem non_parent_cannot_join {st : ConcState} {f f' : ForkRecord}
    (hok : ConcOk st)
    (hf : f ∈ st.forks)
    (hf' : f' ∈ st.forks)
    (hchild : f'.child = f.child) :
    f'.parent = f.parent :=
  congrArg ForkRecord.parent (eq_of_map_nodup hok.forksOk.childrenNodup hf' hf hchild)

/-- **No Third-Party Reclamation (`non_parent_cannot_reclaim_split`):**
    In any `ConcOk` state with an active fork `f ∈ st.forks` and `a ∈ f.splitExcls`,
    no single `ConcStep` can grant `.excl a` to any active thread `tOther ≠ f.parent`. -/
theorem non_parent_cannot_reclaim_split {st st' : ConcState} {f : ForkRecord} {a tOther : Nat}
    (hok : ConcOk st)
    (hf : f ∈ st.forks)
    (ha : a ∈ f.splitExcls)
    (ht : tOther ∈ st.active)
    (hne : tOther ≠ f.parent)
    (hstep : ConcStep st st') :
    ThreadPerm.excl a ∉ st'.perms tOther := by
  have hnoExcl : ThreadPerm.excl a ∉ st.perms tOther :=
    hok.forksOk.no_active_excl_of_split hf ha ht
  cases hstep with
  | localRead _ _ => exact hnoExcl
  | localWrite _ _ => exact hnoExcl
  | localSync _ _ => exact hnoExcl
  | fork htF hfresh hsplit hnoReprop =>
    rename_i t left right splitExcls
    have htNeN : tOther ≠ st.nextTid := fun h => hfresh (h ▸ ht)
    simp only [beq_eq_false_iff_ne.mpr htNeN, Bool.false_eq_true, ↓reduceIte]
    by_cases hteq : tOther = t
    · subst hteq
      simp only [beq_self_eq_true, ↓reduceIte]
      intro hex
      rcases hsplit.leftFrom (.excl a) hex with hm | ⟨_, _, hcon, _, _, _⟩
      · exact hnoExcl hm
      · cases hcon
    · simp only [beq_eq_false_iff_ne.mpr hteq, Bool.false_eq_true, ↓reduceIte]
      exact hnoExcl
  | join hf' htP' htC' hnePC' hnoSub =>
    rename_i f'
    by_cases htc : tOther = f'.child
    · subst htc; simp
    · simp only [beq_eq_false_iff_ne.mpr htc, Bool.false_eq_true, ↓reduceIte]
      by_cases htp : tOther = f'.parent
      · simp only [htp, beq_self_eq_true, ↓reduceIte, mem_restorePerms_iff]
        have hneFF' : f ≠ f' := fun h => hne (h ▸ htp)
        have hfc'NeP : f'.child ≠ f.parent := fun h => hnoSub f hf h.symm
        have hfc'NeC : f'.child ≠ f.child := fun h =>
          hneFF' (eq_of_map_nodup hok.forksOk.childrenNodup hf hf' h.symm)
        rintro (⟨hpP | hpC, _⟩ | ⟨b, hb, heq⟩)
        · exact hnoExcl (htp ▸ hpP)
        · exact hok.forksOk.splitExclusiveToPair f hf a ha f'.child htC' hfc'NeP hfc'NeC
            (.excl a) hpC rfl
        · cases heq
          exact hok.forksOk.splitDisjoint f hf f' hf' hneFF' a ha hb
      · simp only [beq_eq_false_iff_ne.mpr htp, Bool.false_eq_true, ↓reduceIte]
        exact hnoExcl
  | finish htC' =>
    rename_i tChild
    by_cases htc : tOther = tChild
    · subst htc; simp
    · simp only [beq_eq_false_iff_ne.mpr htc, Bool.false_eq_true, ↓reduceIte]
      exact hnoExcl

/-! ## Main Concurrency Theorems -/

/-- **Theorem 1: Multi-Step `ThreadSafe` Data-Race Freedom (`threadSafe_data_race_free`):**
    From any `ConcOk` state in the capability model, every reachable state across arbitrary
    interleavings of reads, writes, synchronized ops, `fork`, `join`, and `finish` steps is
    data-race free (`¬ DataRace st'`), ruling out both write-vs-any and sync-vs-plain-read races. -/
theorem threadSafe_data_race_free {st st' : ConcState}
    (hok : ConcOk st) (hsteps : ConcSteps st st') : ¬ DataRace st' := by
  induction hsteps with
  | refl _ => exact concOk_no_data_race hok
  | step h1 _ ih => exact ih (concStep_preserves_concOk hok h1)

/-- **Theorem 2: `Arc<T>` Cannot Hold `Use<[1,1]>` Linear Resources (`arc_no_linear_leak`):**
    Direct corollary of the `Types.lean` structural predicates (`UseClass.mayDrop`, `Ctx.useOf`,
    `Ctx.threadSafeOf`): `ArcWellFormed` requires `mayDrop = true` (`Use<[0,1]>`) and
    `threadSafeOf = true`, which immediately excludes `UseClass.linear` (`[1,1]`). -/
def ArcWellFormed (ctx : Ctx) (fuel : Nat) (payloadTy : FTy) : Prop :=
  (ctx.useOf fuel payloadTy).mayDrop = true ∧
  ctx.threadSafeOf fuel payloadTy = true

theorem arc_no_linear_leak {ctx : Ctx} {fuel : Nat} {t : FTy}
    (harc : ArcWellFormed ctx fuel t) :
    ctx.useOf fuel t ≠ .linear := by
  intro hlin
  have hd := harc.1
  rw [hlin] at hd
  simp [UseClass.mayDrop] at hd

/-- **Theorem 3: Soundness of `noalias readonly` on `&T` for `Freeze` Types (`noalias_readonly_sound`):**
    Suppose active thread `t` holds a live shared reference `.shared addr .freeze` (and has
    no conflicting `.excl addr` or `.shared addr .unsafeCell` locally on `t`).
    Then **no active thread `t'` (neither `t` nor any other thread) can perform either an
    unsynchronized `.write` OR a synchronized `.sync` operation on `addr`.**
    In this capability model, this rules out both unsynchronized mutation and atomic interior
    mutation behind a `Freeze` `&T`, modeling LLVM `noalias readonly`. -/
theorem noalias_readonly_sound {st : ConcState} {t addr : Nat}
    (hok : ConcOk st)
    (ht : t ∈ st.active)
    (hshared : .shared addr .freeze ∈ st.perms t)
    (hlocal : .excl addr ∉ st.perms t ∧ .shared addr .unsafeCell ∉ st.perms t) :
    ∀ t' ∈ st.active,
      ¬ EnabledAccess (st.perms t') addr .write ∧
      ¬ EnabledAccess (st.perms t') addr .sync := by
  intro t' ht'
  refine ⟨?_, ?_⟩
  · intro hwrite
    by_cases heq : t' = t
    · subst heq
      rcases enabledWrite_perm hwrite with hex | huc
      · exact hlocal.1 hex
      · exact hlocal.2 huc
    · rcases enabledWrite_perm hwrite with hex | huc
      · exact hok.exclDisjoint t' t addr ht' ht heq hex (.shared addr .freeze) hshared rfl
      · exact hok.unsafeCellPinned t' t addr ht' ht heq huc (.shared addr .freeze) hshared rfl
  · intro hsync
    rcases enabledSync_perm hsync with hex | hsp
    · by_cases heq : t' = t
      · subst heq
        exact hlocal.1 hex
      · exact hok.exclDisjoint t' t addr ht' ht heq hex (.shared addr .freeze) hshared rfl
    · have hk1 : st.kind addr = .sync := hok.kindConsistent t' ht' addr .sync hsp
      have hk2 : st.kind addr = .freeze := hok.kindConsistent t ht addr .freeze hshared
      have hcontra : LocKind.sync = .freeze := hk1.symm.trans hk2
      cases hcontra

/-- **Non-Vacuity Witness (`concOk_init_nonempty`):**
    Exhibits a concrete single-threaded initial state `st0` holding `.shared 0 .freeze` and
    `.excl 1`, proves `ConcOk st0`, steps via `ConcStep.fork` to a two-thread state `st1`
    (sharing `.shared 0 .freeze` across threads `0` and `1` while downgrading `.excl 1` to
    `.shared 1 .sync` on thread `1` with `splitExcls = [1]`), proves `ConcOk st1` and
    `¬ DataRace st1`, and applies `noalias_readonly_sound` non-vacuously at address `0`. -/
theorem concOk_init_nonempty :
    ∃ (st0 st1 : ConcState),
      ConcOk st0 ∧
      ConcStep st0 st1 ∧
      ConcOk st1 ∧
      ¬ DataRace st1 ∧
      (∀ t' ∈ st1.active,
        ¬ EnabledAccess (st1.perms t') 0 .write ∧
        ¬ EnabledAccess (st1.perms t') 0 .sync) := by
  let kind : Nat → LocKind := fun a => if a == 0 then .freeze else .sync
  let initPerms : List ThreadPerm := [.shared 0 .freeze, .excl 1]
  let st0 : ConcState :=
    { active := [0]
      perms := fun t => if t == 0 then initPerms else []
      kind := kind
      heap := fun _ => none
      nextTid := 1
      forks := [] }
  have hok0 : ConcOk st0 :=
    concOk_init initPerms kind (fun _ => none) (by
      intro a k hm
      simp only [initPerms, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h2
      · cases h1; rfl
      · cases h2)
  let left : List ThreadPerm := [.shared 0 .freeze]
  let right : List ThreadPerm := [.shared 0 .freeze, .shared 1 .sync]
  let splitExcls : List Nat := [1]
  have hsplit : ValidSplit st0.kind (st0.perms 0) left right splitExcls := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [left, List.mem_singleton] at hp
      subst hp
      exact Or.inl (by simp [st0, initPerms])
    · intro p hp
      simp only [right, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Or.inl (by simp [st0, initPerms])
      · exact Or.inr ⟨1, .sync, rfl, rfl, (fun h => by cases h), by simp [st0, initPerms]⟩
    · intro p hp
      simp only [right, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl
    · intro a ha
      simp only [left, List.mem_singleton] at ha
      cases ha
    · intro a ha
      simp only [right, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h <;> cases h
    · intro a ha
      simp only [left, List.mem_singleton] at ha
      cases ha
    · intro a ha
      simp only [splitExcls, List.mem_singleton] at ha
      subst ha
      simp [st0, initPerms]
    · intro a ha hex
      simp only [splitExcls, List.mem_singleton] at ha
      subst ha
      simp [left] at hex
    · intro a ha hex
      simp only [splitExcls, List.mem_singleton] at ha
      subst ha
      simp [right] at hex
    · intro a ha huc
      simp only [splitExcls, List.mem_singleton] at ha
      subst ha
      simp [left] at huc
  let st1 : ConcState :=
    { active := st0.nextTid :: st0.active
      perms := fun tid =>
        if tid == st0.nextTid then right
        else if tid == 0 then left
        else st0.perms tid
      kind := st0.kind
      heap := st0.heap
      nextTid := st0.nextTid + 1
      forks := { parent := 0, child := st0.nextTid, splitExcls := splitExcls } :: st0.forks }
  have hstep : ConcStep st0 st1 :=
    ConcStep.fork (t := 0) (by simp [st0]) (by simp [st0]) hsplit (by intro _ h; cases h)
  have hok1 : ConcOk st1 := concStep_preserves_concOk hok0 hstep
  have hnd1 : ¬ DataRace st1 := concOk_no_data_race hok1
  have hro : ∀ t' ∈ st1.active,
      ¬ EnabledAccess (st1.perms t') 0 .write ∧
      ¬ EnabledAccess (st1.perms t') 0 .sync :=
    noalias_readonly_sound (t := 0) hok1 (by simp [st1, st0]) (by simp [st1, st0, left])
      ⟨by simp [st1, st0, left], by simp [st1, st0, left]⟩
  exact ⟨st0, st1, hok0, hstep, hok1, hnd1, hro⟩

/-- **End-to-End Structured Fork–Read–Join–Write Witness (`conc_fork_read_join_write_witness`):**
    Exhibits a concrete four-state execution `st0 → st1 → st2 → st3`:
    - `st0`: thread `0` holds `[.excl 0]` with `kind 0 = .freeze` (`ConcOk st0`).
    - `st0 → st1` (`fork`): thread `0` forks thread `1`, downgrading `.excl 0` into
      `.shared 0 .freeze` for BOTH thread `0` and thread `1` (`splitExcls = [0]`).
    - In `st1`: `ConcOk st1`, `¬ DataRace st1`, both threads can concurrently `.read`
      address `0`, and `noalias_readonly_sound` forbids any `.write` or `.sync` on `0`.
    - `st1 → st2` (`join`): parent thread `0` joins its child thread `1`, **restoring
      `.excl 0`** to thread `0` (`ThreadPerm.excl 0 ∈ st2.perms 0`) with `ConcOk st2`.
    - `st2 → st3` (`localWrite`): thread `0` mutates address `0` (`st3.heap 0 = some (.int 99)`)
      with `ConcOk st3`. -/
theorem conc_fork_read_join_write_witness :
    ∃ (st0 st1 st2 st3 : ConcState),
      ConcOk st0 ∧
      ConcStep st0 st1 ∧
      ConcOk st1 ∧
      ¬ DataRace st1 ∧
      EnabledAccess (st1.perms 0) 0 .read ∧
      EnabledAccess (st1.perms 1) 0 .read ∧
      (∀ t' ∈ st1.active,
        ¬ EnabledAccess (st1.perms t') 0 .write ∧
        ¬ EnabledAccess (st1.perms t') 0 .sync) ∧
      ConcStep st1 st2 ∧
      ThreadPerm.excl 0 ∈ st2.perms 0 ∧
      ConcOk st2 ∧
      ConcStep st2 st3 ∧
      st3.heap 0 = some (.int 99) ∧
      ConcOk st3 := by
  let kind : Nat → LocKind := fun _ => .freeze
  let initPerms : List ThreadPerm := [.excl 0]
  let st0 : ConcState :=
    { active := [0]
      perms := fun t => if t == 0 then initPerms else []
      kind := kind
      heap := fun _ => some (.int 0)
      nextTid := 1
      forks := [] }
  have hok0 : ConcOk st0 :=
    concOk_init initPerms kind (fun _ => some (.int 0)) (by
      intro a k hm
      simp only [initPerms, List.mem_singleton] at hm
      cases hm)
  let left : List ThreadPerm := [.shared 0 .freeze]
  let right : List ThreadPerm := [.shared 0 .freeze]
  let splitExcls : List Nat := [0]
  have hsplit : ValidSplit st0.kind (st0.perms 0) left right splitExcls := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [left, List.mem_singleton] at hp
      subst hp
      exact Or.inr ⟨0, .freeze, rfl, rfl, (fun h => by cases h), by simp [st0, initPerms]⟩
    · intro p hp
      simp only [right, List.mem_singleton] at hp
      subst hp
      exact Or.inr ⟨0, .freeze, rfl, rfl, (fun h => by cases h), by simp [st0, initPerms]⟩
    · intro p hp
      simp only [right, List.mem_singleton] at hp
      subst hp; rfl
    · intro a ha; simp [left] at ha
    · intro a ha; simp [right] at ha
    · intro a ha; simp [left] at ha
    · intro a ha
      simp only [splitExcls, List.mem_singleton] at ha
      subst ha; simp [st0, initPerms]
    · intro a ha hex
      simp only [splitExcls, List.mem_singleton] at ha
      subst ha; simp [left] at hex
    · intro a ha hex
      simp only [splitExcls, List.mem_singleton] at ha
      subst ha; simp [right] at hex
    · intro a ha huc
      simp only [splitExcls, List.mem_singleton] at ha
      subst ha; simp [left] at huc
  let f01 : ForkRecord := { parent := 0, child := 1, splitExcls := splitExcls }
  let st1 : ConcState :=
    { active := st0.nextTid :: st0.active
      perms := fun tid =>
        if tid == st0.nextTid then right
        else if tid == 0 then left
        else st0.perms tid
      kind := st0.kind
      heap := st0.heap
      nextTid := st0.nextTid + 1
      forks := { parent := 0, child := st0.nextTid, splitExcls := splitExcls } :: st0.forks }
  have hstep01 : ConcStep st0 st1 :=
    ConcStep.fork (t := 0) (by simp [st0]) (by simp [st0]) hsplit (by intro _ h; cases h)
  have hok1 : ConcOk st1 := concStep_preserves_concOk hok0 hstep01
  have hnd1 : ¬ DataRace st1 := concOk_no_data_race hok1
  have hread0 : EnabledAccess (st1.perms 0) 0 .read := .freezeRead (by simp [st1, st0, left])
  have hread1 : EnabledAccess (st1.perms 1) 0 .read := .freezeRead (by simp [st1, st0, right])
  have hro1 : ∀ t' ∈ st1.active,
      ¬ EnabledAccess (st1.perms t') 0 .write ∧
      ¬ EnabledAccess (st1.perms t') 0 .sync :=
    noalias_readonly_sound (t := 0) hok1 (by simp [st1, st0]) (by simp [st1, st0, left])
      ⟨by simp [st1, st0, left], by simp [st1, st0, left]⟩
  let st2 : ConcState :=
    { active := st1.active.erase f01.child
      perms := fun tid =>
        if tid == f01.child then []
        else if tid == f01.parent then
          restorePerms (st1.perms f01.parent) (st1.perms f01.child) f01.splitExcls
        else st1.perms tid
      kind := st1.kind
      heap := st1.heap
      nextTid := st1.nextTid
      forks := st1.forks.filter (fun f' => f' != f01) }
  have hstep12 : ConcStep st1 st2 :=
    ConcStep.join (f := f01)
      (by simp [st1, st0, f01])
      (by simp [st1, st0, f01])
      (by simp [st1, st0, f01])
      (by decide)
      (by
        intro f' hf'
        simp only [st1, st0, List.mem_singleton] at hf'
        subst hf'
        decide)
  have hok2 : ConcOk st2 := concStep_preserves_concOk hok1 hstep12
  have hexcl2 : ThreadPerm.excl 0 ∈ st2.perms 0 := by
    simp [st2, f01, restorePerms, splitExcls]
  let st3 : ConcState :=
    { st2 with heap := fun a => if a == 0 then some (.int 99) else st2.heap a }
  have hstep23 : ConcStep st2 st3 :=
    ConcStep.localWrite (t := 0) (addr := 0) (v := .int 99)
      (by simp [st2, st1, st0, f01])
      (.exclWrite hexcl2)
  have hok3 : ConcOk st3 := concStep_preserves_concOk hok2 hstep23
  have hheap3 : st3.heap 0 = some (.int 99) := by simp [st3]
  exact ⟨st0, st1, st2, st3, hok0, hstep01, hok1, hnd1, hread0, hread1, hro1,
    hstep12, hexcl2, hok2, hstep23, hheap3, hok3⟩

/-- **Theorem 4: `MutexGuard`, `Label`, and Continuations are Thread-Pinned (`!ThreadSafe`):**
    Direct corollaries of the `Types.lean` structural `Ctx.threadSafeOf` predicate:
    none of `isNotThreadSafe` data types (e.g., `MutexGuard`), scoped `Label`, or
    `ts = false` one-shot continuations satisfy `Ctx.threadSafeOf`. -/
theorem mutexGuard_thread_pinned {ctx : Ctx} {fuel id : Nat} {d : DataDecl}
    (hd : ctx.data? id = some d) (hnt : d.isNotThreadSafe = true) :
    ctx.threadSafeOf (fuel + 1) (.data id) = false := by
  simp [Ctx.threadSafeOf, hd, hnt]

theorem label_thread_pinned (ctx : Ctx) (fuel : Nat) (rg : Rgn) (τ : FTy) :
    ctx.threadSafeOf fuel (.label rg τ) = false := by
  simp [Ctx.threadSafeOf]

theorem cont_thread_pinned (ctx : Ctx) (fuel : Nat) (argTy retTy : FTy) (eff : Row) (u : UseClass) :
    ctx.threadSafeOf fuel (.fn [argTy] retTy eff u false) = false := by
  simp [Ctx.threadSafeOf]

end Glorious.Formal
