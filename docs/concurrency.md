# Threads and the memory model

**Status: normative for Glorious 1.0** (`docs/spec-freeze.md` §5: Q10,
"threads are specified for 1.0: the memory model becomes normative", and
Q16, thread safety and parallelism). This text is the specification of
threads: what a program may do with `std::thread`, what every conforming
implementation guarantees about it, and what is left to unsafe code. Where
the language specification (`glorious-language-specification.md`) and the
library specification (`glorious-standard-library-specification.md` §1,
§34: concurrency a separately versioned extension, no cross-thread
memory-model API) say otherwise, this text takes their place for
`std::thread`, as the amendments of spec-freeze.md §5 do for theirs. Where
this text and note Q16 differ, Q16 holds. The plan it comes from, and the
phases that build it, are `docs/parallelism-design.md`.

Sections 1-10 are normative ("must", "may", "is" state requirements); §11
says how stage 1 stands against them and is informative; §12 lists what
stays unstable at 1.0. The conformance cases are
`conformance/23-threads.cases`; a case header `§23.n` names section n of
this text (the specification's own chapter 23, the source register, states
no requirement).

## 1. What threads are

The language has one thread-safety trait, `ThreadSafe` (§5), which the
compiler derives; it has no thread, no lock and no atomic type. Those are
the library's: `std::thread`, written in Glorious over unsafe intrinsics
(atomic operations, futex waits and wakes, OS threads and a work-stealing
pool; Q16 2). The guarantees below are the contract of that library
together with the language rules that make them hold for every program that
uses it without `unsafe`: `ThreadSafe`, lifetimes (`F: 'static`, `G:
'scope`, specification §9), the `Use` classes (§7.1), `Returns` and labels
(§11), effect rows (§10) and the unsafe boundary (§15).

There are three kinds of thread:

| | a task of the pool (§4.3) | a thread of the system (§4.1, §4.2) | a thread of a cooperative scope (§3) |
|---|---|---|---|
| made by | `par::join(a, b)`, `par::Scope::spawn` in `par::scope` | `spawn_os(f)`; `os::Scope::spawn` in `os::scope` | `coop::scope(f)`, `s.spawn(f)`, `s.spawn_joined(f)`; `unsafe spawn_unchecked` |
| runs | at the same moment as other tasks, on a pool of OS threads, or one after another | at the same moment as every other thread | on its scope's OS thread, in turn with the other threads of its scope, each until it waits |
| `f` must be | `ThreadSafe`, `Returns`, of row `{}`, called once | `ThreadSafe`, `Returns`, of row `{}`, called once | of row `{Threads, Console}`, called once |
| may borrow | what outlives the call or scope (`'s`) | nothing (`spawn_os`: `'static`); what outlives the scope (`os::scope`: `'scope`) | nothing (`spawn`); anything (`spawn_joined`) |
| waited for by | `par::join`'s return; the end of `par::scope` | `join(h)` or never (`detach(h)`); the end of `os::scope` | `coop::join(h)`; the end of `coop::scope` |

A program's first thread, the one that runs `main`, is a thread of the
system.

## 2. Terms

- **Thread**: any of the three kinds of §1; a task of the pool is a thread
  for every rule below, whichever OS thread runs it.
- **Program order**: the order in which one thread performs its actions,
  as the specification's evaluation order (§5) gives it.
- **Memory location**: a scalar place (an integer, a float, a `Bool`, a
  `char`, a pointer or reference), wherever it is: in a local, a field, an
  element, a heap allocation.
- **Atomic operation**: an operation of an atomic type (§6.1) or of an
  atomic intrinsic. Every other access to a memory location is
  **non-atomic**.
- **Synchronising operation**: an atomic operation with an ordering other
  than `Relaxed`, a lock or unlock (§6.2), a spawn or a join (§4), a `send`
  or receive (§6.5).
- **Happens before**: the order of §6.6.
- **Data race**: two accesses to one memory location from two threads, at
  least one a write and at least one non-atomic, neither of which happens
  before the other (§7).
- **Frozen type**: a type that holds no `UnsafeCell` (`freezeTy`), so a
  `&T` to it is `noalias readonly`: nothing changes it while the reference
  is live.

## 3. Threads of a cooperative scope

`std::thread::coop` keeps the deterministic scopes: every thread of a
cooperative scope runs on the OS thread that entered the scope.
`Threads { block_until(fn() -> Bool) }` is the effect a thread of such a
scope waits by; the scope is a handler of it.

- `scope(f)` calls `f` once with a `&Scope` and gives `f`'s result once
  every thread spawned in the scope has finished. `f` may perform `Threads`
  and `Console`.
- `s.spawn(f)`, where `F: Fn<(), Output = T, Effects = {Threads, Console}>`,
  `F: 'static`, `F: Use<[1, 1]>`, makes a thread of the scope that will call
  `f` once, and gives a `Handle<'s, T>`. `f` borrows nothing: what it uses
  it owns, moved into it.
- `join(h)` waits until `h`'s thread has finished and gives its result
  (moved out of the thread).
- `s.spawn_joined(f)` runs `f` as a thread of the scope and waits for it
  before it returns `f`'s result: `f` may borrow what its caller has, since
  the thread ends before the borrow does.
- `yield_now()` lets the other threads that can go on run first;
  `wait_until(ready)` waits until `ready()` gives `true`; `recv(&r)` waits,
  by `block_until`, until a value has been sent on a channel (§6.5) or every
  sender is gone.

**Order.** The threads of a scope run one at a time. A thread runs, alone,
until it performs a `Threads` operation (`join`, `yield_now`, `wait_until`,
`recv`, `spawn_joined`). The scope then runs the first thread, in the order
the threads began to wait, whose condition holds; a spawned thread waits
from its spawn, with a condition that always holds. A spawned thread does
not start before its spawner waits. This order is part of the contract: a
program whose threads are all threads of cooperative scopes is as
deterministic as a program without threads (specification §18), and
everything the specification guarantees of one thread of control holds
between two `Threads` operations.

If every thread of a scope waits and no condition holds, the program stops
(§9).

A cooperative scope runs on one OS thread, so `ThreadSafe` is not asked of
what its threads capture; a thread of the scope that calls a blocking
operation of §6 (`Mutex::lock`, `recv` of `std::thread`, `join`) blocks
its whole scope. A guard held across a `Threads` operation can therefore
deadlock the scope (§9).

`unsafe fn spawn_unchecked(s, f)` makes a thread as `spawn` does, but `f`
may borrow what its caller has: the caller promises the borrows outlast the
thread, which it waits for before they end.

## 4. Threads of the system and tasks of the pool

Every callable these functions spawn or join is `ThreadSafe` (§5),
`Returns` (it comes back, and leaves for no label of another thread), of
outward row `{}` (it performs nothing a handler of another thread would
answer; §8) and `Use<[1, 1]>` (called once: it may give away what it owns).
Its result is `ThreadSafe`.

### 4.1 `spawn_os`

- `spawn_os(f)`, where `F: 'static`, starts a thread of the system that
  calls `f`, running at the same moment as every other thread, and gives a
  `JoinHandle<T>`. `f` borrows nothing of its spawner's; what it needs is
  moved into it (an `Arc` clone, a `Sender`, an owned value).
- `join(h)` waits until `h`'s thread has finished and gives its result,
  moved out of the thread.
- `JoinHandle<T>` is `Use<[1, 1]>`: every handle is joined or given to
  `detach(h)`, which lets the thread run on unwaited; `detach` asks
  `T: Use<[0, 1]>`, since the result is dropped where the thread ends.
- If a thread cannot be started, the program stops (§9).

### 4.2 `os::scope`

- `os::scope(f)` calls `f` once with a `&'scope Scope<'scope, 'env>` and
  gives `f`'s result once every thread spawned in the scope has finished.
- `Scope::spawn(s, g)`, where `G: 'scope`, starts a thread of the system
  that calls `g`; `g` may borrow what outlives the scope (`'env`), shared
  or, disjointly, mutably. It gives a `ScopedJoinHandle<'scope, T>`;
  `join(h)` waits for the thread and gives its result. A handle not joined
  is joined when the scope ends and its result dropped, so it may go
  unjoined only where `T: Use<[0, 1]>`.
- The scope joins every thread before it returns, so before any `'env`
  borrow ends. Nothing can keep a scope from doing so: a scope is not a
  value that can be forgotten, and no `Use<[1, 1]>` value is ever
  forgotten (§5.3).

### 4.3 `par::join` and `par::scope`

- `par::join(a, b)` runs `a` and `b`, possibly at the same moment on two
  threads of the pool, and gives both results once both have finished.
  `a` and `b` may borrow what outlives the call: shared borrows of the
  same data, or disjoint `&mut` (two halves from `split_at_mut`).
- `par::scope(f)` calls `f` once with a `&'s Scope<'s, 'env>`;
  `par::Scope::spawn(s, g)`, where `G: 's` and `g` gives `()`, adds a task
  to the pool; the scope returns once every task has finished.
- `par_iter`, `par_iter_mut` and `par_chunks_mut` of slices, with `map`,
  `for_each`, `reduce`, `sum` and `collect_vec`, split their slice and run
  the parts through `join`; `reduce` and `sum` combine the parts in the
  slice's order, so with an associative combining function the result is
  that of a sequential fold.
- An implementation may run the tasks of a `join` or a `scope` at the same
  moment, or one after another in any order. Every engine gives the same
  results to a program without a data race whose results do not depend on
  that order (§10). Stage 1's VM runs `a`, then `b`, and a scope's tasks in
  the order spawned.

## 5. `ThreadSafe`: what crosses from one thread to another

### 5.1 The trait

`unsafe trait ThreadSafe {}` is in the prelude. A value of a `ThreadSafe`
type may be moved to another thread, and a `&` to it shared with another
thread: it is Rust's `Send` and `Sync` together. The compiler derives it
structurally, as it derives `Use`; derivation is compiler-sealed, and a
program can only add `unsafe impl ThreadSafe for ..` lines (an `impl`
without `unsafe` is refused), which are unsafe code and answer for it.

| type | `ThreadSafe` when |
|---|---|
| scalars, `()`, `!`, `str` | always |
| struct, enum, tuple, array | every field of every constructor is |
| `&'a T`, `&'a mut T` | `T: ThreadSafe` |
| `Box<T>`, `Vec<T>`, `String` | `T: ThreadSafe` (the library's `unsafe impl`: they hold raw pointers) |
| `*const T`, `*mut T`, `UnsafeCell<T>` | never |
| resumptions, labels | never |
| a closure | every capture is, under §5.2 |
| a function item (no captures) | always |
| a type parameter `T` | only through a written `T: ThreadSafe` bound |

The only built-in negatives are raw pointers, `UnsafeCell`, resumptions and
labels: a type that holds one is not `ThreadSafe` unless an `unsafe impl`
says it is. So `Cell`, `RefCell`, `Rc` and the lock guards are not. The
library says `unsafe impl` for `Mutex<T>`, `RwLock<T>`, `Arc<T>`,
`Sender<T>` and `Receiver<T>` where `T: ThreadSafe`, and for `Condvar` and
the atomic types.

### 5.2 Captures

A capture by value is `ThreadSafe` if its type is; a borrow capture (`&x`,
`&mut x`) if `x`'s type is. **A callable that mentions a mutable place it
does not own is not `ThreadSafe`**, whatever the place's type: a `let mut`
variable, or a place reached through a `&mut` reference it captures without
owning it. Such a callable holds no unique loan of the place
(spec-freeze.md §5 Q3): each call reaches the live place, so two of them
over one place are accepted when called in turn, and from two threads would
race. `move (x) { .. }` moves the variable, or the reference, in, making
the capture a value capture, which the ordinary rules let only one callable
hold: two tasks given one `&mut` are refused, two given disjoint ones
(`split_at_mut`) are not. A `&` reference to a frozen value is captured
freely: what it reaches is only read.

### 5.3 What crosses, in short

| what | to a task or thread of the system | to a thread of a cooperative scope |
|---|---|---|
| an owned `ThreadSafe` value | yes, moved in; or back as the result | yes, moved in, or as the result |
| `&T`, `&mut T` of a `ThreadSafe` `T` | to a scope or `par::join` while it outlives them; to `spawn_os` only `&'static` | no (`spawn`); yes (`spawn_joined`) |
| a value shared by many threads | `Arc<T>` (`T: Use<[0, 1]>`), cloned explicitly for each | yes |
| a raw pointer, an `UnsafeCell` | no; yes through an `unsafe impl ThreadSafe` wrapper | yes |
| a resumption | no | no (`F: 'static`) |
| a label | no (`Returns`) | no: it cannot leave its scope |
| an effect | no: the outward row is `{}` | `Threads`, served by the scope, and `Console` |
| a fault | stops the whole program (§9) | stops the whole program |

A program that would send across what the table says "no" to is refused
before it runs.

`Arc<T>` is `Use<[0, 1]>`: `clone(&a)` (never implicit) adds a reference,
dropping one takes it away, and the last destroys the value. It asks
`T: Use<[0, 1]>`, and so do channels: a cycle of references or a queue left
unread can then lose only what may be dropped, never an exact-linear value.
Since nothing forgets a `Use<[1, 1]>` value, `JoinHandle`s and scopes are
always joined, which is what lets scoped threads and tasks borrow.

### 5.4 Freezing

`noalias` and `readonly` are unchanged by threads: `&T` is `noalias
readonly` exactly when `T` is frozen. `Mutex`, `RwLock`, `Condvar`, the
atomics and `Arc`'s count hold an `UnsafeCell`, so a reference to them never
is. Many threads holding `&T` of a frozen type only read it; disjoint
`&mut` is exactly `noalias`.

## 6. Synchronisation, and the order it gives

The types below are `std::thread`'s; their signatures are spec-freeze.md §5
Q16 3.

### 6.1 Atomics

`AtomicBool`, `AtomicU32`, `AtomicI64`, `AtomicU64`, `AtomicUsize` and
`AtomicPtr<T>`: `new`, `load`, `store`, `swap`, `fetch_add`, `fetch_sub`,
`fetch_and`, `fetch_or`, `fetch_xor`, `fetch_max`, `fetch_min`,
`compare_exchange` (`Ok` of what it held when it held `cur` and now holds
`new`, `Err` of what it held otherwise), `get_mut`, `into_inner`. Each
takes an `Ordering`: `Relaxed`, `Acquire`, `Release`, `AcqRel`, `SeqCst`,
with the meaning of C++20's `memory_order` of the same name (LLVM's
`monotonic`, `acquire`, `release`, `acq_rel`, `seq_cst`). Their operations
are atomic instructions, never plain loads and stores. A load, or the
failure ordering of `compare_exchange`, given `Release` or `AcqRel`, and a
store given `Acquire` or `AcqRel`, is a fault.

### 6.2 `Mutex` and `RwLock`

- `Mutex::new(v)`; `Mutex::lock(&m)` waits until no other guard of `m` is
  live and gives a `MutexGuard`, through which (`Deref`, `DerefMut`) the
  value is read and changed; dropping the guard unlocks. `try_lock` gives
  `None` instead of waiting. `get_mut(&mut m)` and `into_inner(m)` reach the
  value without locking: the borrow checker shows no other thread can.
- `with_lock(&m, f)` locks, calls `f(&mut value)` once, unlocks (also when
  `f` leaves for a label), and gives `f`'s result.
- `RwLock`: any number of read guards, or one write guard, at a time.
- Locks are not reentrant: locking a `Mutex` its own thread holds never
  returns (§9). A guard is not `ThreadSafe`: it is unlocked on the thread
  that locked.

### 6.3 `Condvar`

`Condvar::wait(&c, g)` unlocks `g`'s mutex, waits for a notification, locks
it again and gives the guard back; it may also return without one (a
spurious wakeup). `wait_while(&c, g, p)` waits until `p(&mut value)` gives
`false`. `notify_one` wakes one waiter, `notify_all` every waiter.

### 6.4 `Arc`

`Arc::new(v)`; `clone(&a)`; `Deref` to the value; `strong_count`;
`try_unwrap` (`Ok` of the value for the last reference); `get_mut` (`Some`
for the last reference). Shared values are only read through an `Arc`
unless they synchronise their own changes (a `Mutex`, an atomic).

### 6.5 Channels

`channel()` gives a `Sender<T>` and a `Receiver<T>` of one queue. `send(&s,
v)` adds `v` at the end, or gives `Err(v)` back when the receiver is gone;
`recv(&r)` waits until there is a value and gives `Some` of the first not yet
received, or gives `None` once every sender is gone and the queue is empty;
`try_recv(&r)` does not wait. Values one sender sent are received in the
order it sent them. `Sender` is `Clone`; both ends are `Use<[0, 1]>`.

### 6.6 The order

For every run of a program:

1. Atomic operations have the semantics of C++20's ([intro.races],
   [atomics.order]): the modification order of each atomic location,
   release sequences, synchronises-with, the single total order of
   `SeqCst` operations and fences, and the coherence rules are C++20's.
   There is no `consume`.
2. *Happens before* is the smallest transitive order that contains:
   program order; C++20's synchronises-with between atomic operations; and
   - each unlock of a `Mutex` and the next lock of it (the locks and
     unlocks of one mutex are totally ordered); an `RwLock`'s write unlock
     and every later lock of it, and a read unlock and the next write lock;
     `Condvar::wait` unlocks and locks as those do;
   - a spawn (`spawn_os`, `os::Scope::spawn`, the call of `par::join`,
     `par::Scope::spawn`, a cooperative `spawn`) and the first action of
     the thread it makes;
   - the last action of a thread and the return of what waits for it:
     `join`, a scoped `join`, the end of `os::scope` or `par::scope`,
     `par::join` (each of its two tasks), `coop::join`, `spawn_joined`;
   - a `send` and the receive that takes its value;
   - an `Arc` drop that leaves a reference and the destruction of the value
     by the last drop.
3. A non-atomic read of a location gives the value of the write to it that
   happens before the read with no other write to it in between. In a
   program without a data race (§7) that write is one and only one.
4. A value moved to another thread (captured, given back by a join, sent,
   left in a lock) is seen whole by the thread that takes it, with
   everything it owns (the elements of a `Vec`, the bytes of a `String`).
5. No value appears out of thin air (C++20's recommendation, which LLVM
   gives).

## 7. Data races, safe and unsafe

**A program without `unsafe` has no data race.** An implementation must
refuse every safe program that could have one. This holds because what two
threads can both reach is

1. a `&T` of a frozen `ThreadSafe` type, which neither changes (§5.4);
2. disjoint `&mut` borrows, which the borrow checker shows do not overlap;
3. memory behind an `UnsafeCell` that the library synchronises (the locks,
   the atomics, `Arc`'s count, channels), changed only under the order of
   §6;
4. or memory reached by raw pointers, `UnsafeCell`'s pointer, an `unsafe
   impl ThreadSafe`, `spawn_unchecked`, an intrinsic or C, which only
   `unsafe` code reaches (specification §15).

A callable that would read a mutable variable from another thread is not
`ThreadSafe` (§5.2); one that would leave for a label of another thread is
not `Returns`; one that would perform an effect another thread handles does
not have row `{}`.

**Unsafe code may race, and a data race is undefined behaviour**: a program
that has one has no meaning, on every engine. Unsafe code must keep these
rules:

- Memory reached from two threads is accessed atomically or with a
  happens-before (§6.6) between one thread's access and the other's.
- `ptr_read` and `ptr_write` are non-atomic: two threads writing one word
  without such an order is a race, even where the engine happens to give a
  plausible result.
- An `unsafe impl ThreadSafe for T` promises that `T` may be moved to and
  shared with other threads under these rules.
- The borrows given to `spawn_unchecked` outlast the thread: it is joined
  before they end.
- Futex waits and wakes order nothing beyond the atomics around them; C's
  own synchronisation (a `pthread_mutex_t` called through `extern "C"`)
  orders what C's memory model says.

## 8. Effects, handlers, labels and resumptions across threads

- Every thread has its own handlers, labels, resumptions and current
  fiber. An operation a thread performs is handled by a handler of that
  thread or not at all; the only operations that reach another computation
  are a cooperative thread's `Threads` operations and `Console`, which its
  scope handles on the same OS thread.
- The outward row of every spawned or joined callable of §4 is `{}`: its
  body handles inside what it performs. Host I/O goes through
  `std::host::console(..)` (`say`, `print`) or `run_host(..)` inside the
  body, which answer it on the thread.
- A resumption is not `ThreadSafe` (§5.1), so a computation captured in
  one thread is never resumed in another; a spawned or joined callable is
  `Returns`, so no thread leaves to a label of another.
- Output: each line `say` writes is written whole; lines of different
  threads do not mix within a line, and the order of their lines is not
  specified.

## 9. Faults, deadlock, and the end of a program

- **A fault in any thread stops the whole program** (an arithmetic overflow,
  `abort`, an index past the end, a failed `as`, a stack exhausted, an
  ordering a load or store does not take): every thread ends, the output
  written so far is flushed, and the exit status is a fault's
  (specification §18), never a success. There is no lock poisoning and no
  unwinding across threads.
- **Deadlock is not detected by default.** Threads of the system and tasks
  that wait for each other forever (a lock taken twice by its thread, two
  locks taken in opposite orders, a `join` of a thread that waits for its
  joiner) may hang. With `GLORIOUS_DEADLOCK=1` the runtime keeps a wait-for
  graph and stops such a program with a message and a fault's exit status.
- **A cooperative scope none of whose threads can go on** (every thread
  waits and no condition holds) is a stop, with a message and a fault's exit
  status: its handler sees it.
- **The end.** `main` returning ends the program. Scopes do not return
  before their threads have finished; detached threads are ended with the
  program, wherever they are, and what they had not done does not happen.

## 10. What is not guaranteed

- **Which thread goes first** among threads of the system and tasks: the
  order of their synchronising operations and of their output varies from
  run to run. Determinism (specification §18) holds for programs whose
  result does not depend on that order (counts under a `Mutex` or by
  `fetch_add`, results joined in a fixed order, `par` reductions with
  associative operations) and for threads of cooperative scopes (§3).
- **Fairness**: which waiting thread an unlock or a notification lets go
  on; spurious wakeups of `Condvar::wait`.
- **Parallelism**: tasks and threads of the system may run at the same
  moment; that they do, and on how many OS threads, is the implementation's
  (`available_parallelism()`).
- **Detached threads**: whether a detached thread runs at all before the
  program ends.

## 11. Stage 1 (informative)

How stage 1 stands against §1-§10. The model of Q16 is built in phases
(`docs/parallelism-design.md` §5): 1, this text and its cases; 2, the
intrinsics and the runtime; 3, the `ThreadSafe` checker; 4, the standard
library; 5, benchmarks and the rest of conformance. The cases of
`conformance/23-threads.cases` that need a later phase are known failures,
tagged with it (`conformance/README.md`).

- **Library.** `library/std/thread.glorious` is still the cell model this
  text replaces: one global lock over numbered cells (`CELLS` in
  `vm/src/rt3.rs`, the `Heap`'s mutex on the Rust VM), handles that are
  `Use<[0, *]>` and `share`d, `Mutex` with `lock(m, f)`, `Shared`,
  `AtomicInt` (a cell, not a hardware atomic), `spawn_os` with row
  `{Console}` and `join_os`, and the cooperative scopes at `std::thread`
  rather than `std::thread::coop`. Phase 4 replaces them and migrates their
  callers (covey's ECS moves from `unsafe spawn_unchecked` to `par::scope`).
- **Checker.** No `ThreadSafe` (phase 3). What keeps today's library safe
  is that its handles are cells and `spawn_os` takes `F: 'static`.
- **Engines.** Threads of the system run on the Rust VM (a machine per
  thread) and natively (`pthread_create` through `c_callback`); the proved
  machines give a thread C starts no meaning. The runtime's per-thread
  state (unwinding, scope numbers, the running fiber and free fiber stacks,
  stack bounds and the overflow handler's stack) is thread-local.
- **Deadlock.** Today's runtime detects every thread waiting on an empty
  cell (`Cells::stuck`) and stops; that goes with `CELLS` in phase 2, for
  `GLORIOUS_DEADLOCK=1`.
- **ThreadSanitizer.** `GLORIOUS_SANITIZE=thread glorious native` builds
  with it; the cells' lock is annotated. Phase 2 annotates atomics, futex
  waits, the pool's hand-offs and fiber switches.
- `available_parallelism()` gives 1.

## 12. Unstable at 1.0

Not frozen by this text:

- A `Par` effect (a user's handler as the scheduler of `par` tasks).
- `GLORIOUS_DEADLOCK=1`'s messages, and whether a deadlock is detected
  without it.
- The size of a thread's stack and of the pool, and how a stack is chosen.
- `consume` ordering, atomic types of other widths, and atomic accesses to
  memory not of an atomic type for safe code.
- Channels of more than one receiver, bounded channels, and `select`.
- A lint for guards held across cooperative `Threads` operations.
- What `available_parallelism()` counts.
