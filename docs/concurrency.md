# Threads and the memory model

**Status: normative for Glorious 1.0** (`docs/spec-freeze.md` §5, Q10:
"threads are specified for 1.0: the memory model becomes normative"). This
text is the specification of threads: what a program may do with
`std::thread`, what every conforming implementation guarantees about it, and
what is left to unsafe code. Where the language specification
(`glorious-language-specification.md`) and the library specification
(`glorious-standard-library-specification.md` §1, §34: concurrency a
separately versioned extension, no cross-thread memory-model API) say
otherwise, this text takes their place for `std::thread`, as the amendments
of spec-freeze.md §5 do for theirs.

Sections 1-10 are normative ("must", "may", "is" state requirements); §11
says how stage 1 meets them and is informative; §12 lists what stays
unstable at 1.0. The conformance cases are `conformance/23-threads.cases`;
a case header `§23.n` names section n of this text (the specification's own
chapter 23, the source register, states no requirement).

## 1. What threads are

The language has no thread, no `Send` or `Sync`, and no atomic type. Threads
are the library's: `std::thread`, written in Glorious over unsafe
intrinsics. The guarantees below are the contract of that library together
with the language rules that make them hold for every program that uses it
without `unsafe`: `F: 'static` (§9.1 of the specification), the `Use`
classes (§7.1), effect rows (§10) and the unsafe boundary (§15).

There are two kinds of thread:

| | a thread of a scope (§3) | a thread of the system (§4) |
|---|---|---|
| made by | `scope(f)`, `s.spawn(f)`, `s.spawn_joined(f)`; `unsafe spawn_unchecked` | `spawn_os(f)`, waited for by `join_os(t)` |
| runs | in turn with the other threads of its scope, each until it waits | at the same moment as every other thread |
| may perform | `Threads` only | nothing: the row of `f` is empty |
| may borrow | nothing (`spawn`); anything (`spawn_joined`, done before it returns) | nothing (`F: 'static`) |
| `f` is called | once (`F: Use<[1, 1]>`): it may give away what it owns | as its type says, possibly more than once: what it captures is duplicable |

A program's first thread, the one that runs `main`, is a thread of the
system.

## 2. Terms

- **Program order**: the order in which one thread performs its actions,
  as the specification's evaluation order (§5) gives it.
- **Cell**: a place, outside every thread, that holds at most one value. A
  value is moved into a cell whole (**put**) and out of it whole (**take**);
  a take of an empty cell waits until a put fills it. The handles `Mutex<T>`,
  `Shared<T>`, `AtomicInt`, `Sender<T>` and `Receiver<T>` each name one cell;
  they are `Use<[0, *]>` (copied freely), and `share(&h)` gives another
  handle to the same cell. A safe program cannot make a handle except
  through the library's constructors (their fields are private), so it
  cannot name a cell by a number.
- **Cell operation**: one of the library operations of §6. Each is
  indivisible: no other thread's operation on the same cell takes effect
  in the middle of it.
- **Happens before**: the order of §6.
- **Data race**: two accesses to one place from two threads, at least one a
  write, neither of which happens before the other.

## 3. Threads of a scope

`Threads { block_until(fn() -> Bool) }` is the effect a thread of a scope
waits by. A scope is a handler of it.

- `scope(f)` calls `f` once with a `&Scope` and gives `f`'s result once
  every thread spawned in the scope has finished. `f` may perform `Threads`.
- `s.spawn(f)`, where `F: Fn<(), Output = T, Effects = {Threads}>`, `F:
  'static`, `F: Use<[1, 1]>`, makes a thread of the scope that will call `f`
  once, and gives a `Handle<'s, T>`. `f` borrows nothing; what it uses it
  owns, moved into it, or is a handle (§5).
- `join(h)` waits until `h`'s thread has finished and gives its result
  (moved out of the thread).
- `s.spawn_joined(f)` runs `f` as a thread of the scope and waits for it
  before it returns `f`'s result: `f` may borrow what its caller has, since
  the thread ends before the borrow does.
- `yield_now()` lets the other threads that can go on run first;
  `wait_until(ready)` waits until `ready()` gives `true`; `recv(&r)` (§6)
  waits until a value has been sent.

**Order.** The threads of a scope run one at a time. A thread runs, alone,
until it performs a `Threads` operation (`join`, `yield_now`, `wait_until`,
`recv`, `spawn_joined`). The scope then runs the first thread, in the order
the threads began to wait, whose condition holds; a spawned thread waits
from its spawn, with a condition that always holds. A spawned thread does
not start before its spawner waits. This order is part of the contract:
a program whose threads are all threads of scopes is as deterministic as a
program without threads (specification §18), and everything the
specification guarantees of one thread of control holds between two
`Threads` operations.

If every thread of a scope waits and no condition holds, the program stops
(§9).

`unsafe fn spawn_unchecked(s, f)` makes a thread as `spawn` does, but `f`
may borrow what its caller has: the caller promises the borrows outlast the
thread, which it waits for with `join_cell` (or sees finished with
`cell_finished` and takes with `take_finished`) before they end. The result
cell's number it gives must be taken at the type `f` gives. `spawn_detached(f)`
calls `f` at once on the calling thread.

## 4. Threads of the system

- `spawn_os(f)`, where `F: Fn<(), Output = T>` and `F: 'static`, starts a
  thread that calls `f` and runs at the same moment as every other thread;
  it gives an `OsThread<T>`.
  - `f` borrows nothing of its spawner's (`F: 'static`). A handle captured
    and used through `&` inside `f` is a borrow of the spawner's variable:
    `f` rebinds it first (`let c = m;`).
  - `f` performs nothing: the bound has no `Effects`, so its row is empty,
    and no handler of the spawner serves it (§8).
  - The bound is not `Use<[1, 1]>`: as far as its type says `f` may be
    called more than once, so it cannot give away what it captured. A value
    that is not duplicable (a `String`, a resumption) is not captured: it
    reaches the thread through a cell, or is made inside it.
  - If the thread cannot be started, the program stops (§9).
- `join_os(t)` waits until `t`'s thread has given its result and ended, and
  gives the result (moved out of the thread). An `OsThread` is joined at
  most once.

## 5. What crosses from one thread to another

| what | to a thread of the system | to a thread of a scope |
|---|---|---|
| a copy of a `Use<[0, *]>` value | yes, captured | yes |
| an owned value of another type | only through a cell, or back as the result | yes, moved in (`F: Use<[1, 1]>`), or as the result |
| `&T`, `&mut T` | no (`F: 'static`), save `&'static` | no; yes for `spawn_joined` |
| a handle to a cell | yes: it is `Use<[0, *]>` | yes |
| a raw pointer | yes: it is `Use<[0, *]>`; going through it is unsafe (§7) | yes |
| a resumption | no | no |
| a label | no: it cannot leave its scope | no |
| an effect | no: the thread performs nothing | `Threads` only, served by the scope |
| a fault | stops the whole program (§9) | stops the whole program |

A program that would send across what the table says "no" to is refused
before it runs.

## 6. Cells, and the order they give

**The operations.** Each is one cell operation (§2).

- `Mutex::new(v)` makes a cell holding `v`. `lock(&m, f)` takes the value,
  calls `f(&mut value)` once, puts the value back and gives `f`'s result.
  `f` is `Returns` (it comes back and leaves for no label), performs
  nothing, and is called once, so the value is put back unless the program
  stops. While `f` runs, every other thread's operation on the cell waits.
- `Shared::new(v)`; `with_shared(&s, f)` calls `f(&value)` the same way:
  readers take turns, they do not read at the same moment.
- `AtomicInt::new(n)`; `load`, `store`, `fetch_add` (gives what it held),
  `compare_exchange(&a, old, new)` (puts `new` if it holds `old`; gives what
  it held).
- `channel()` gives a `Sender<T>` and a `Receiver<T>` of one cell. `send`
  adds a value at the end; `try_recv` gives the first value sent and not yet
  received, or `None`; `recv` (a `Threads` operation, for threads of a scope)
  waits until there is one and gives `Some` of it. Values are received in
  the order they were sent.

**The order.** For every run of a program:

1. All cell operations happen in one total order, consistent with the
   program order of each thread: cell operations are sequentially
   consistent.
2. *Happens before* is the smallest transitive order that contains:
   program order; a spawn and every action of the thread it makes; every
   action of a thread and the return of the `join`, `join_os` or
   `spawn_joined` that waits for it; and, for two operations on the same
   cell, the earlier one in the order of (1) and the later.
3. A read of a place gives the value of the write to it that happens last
   before the read. In a program without a data race (§7) that write is
   one and only one.
4. A value moved into a cell is moved whole, with everything it owns (the
   elements of a `Vec`, the bytes of a `String`): the thread that takes it
   sees what the putting thread had written to all of it.

There is no other synchronisation: no fence, no atomic access to memory, no
condition variable a program can name.

## 7. Data races, safe and unsafe

**A program without `unsafe` has no data race.** An implementation must
refuse every safe program that could have one, or run it without one. This
holds because:

1. a thread of the system is given copies of duplicable values and handles
   to cells, and borrows nothing (§4);
2. a thread of a scope is given what it owns, or borrows only while its
   spawner waits for it (`spawn_joined`), and runs alone between two
   `Threads` operations (§3);
3. so the places two threads can both reach are immutable (`&'static`
   data) or inside cells, and a cell's value is with one thread at a time
   (§6);
4. what remains is memory reached by raw pointers and addresses, which only
   `unsafe` code reads or writes (specification §15).

There are no `Send` or `Sync` traits: no safe type lets two threads reach
one place except through a cell, so none is needed. A library that adds
such a type (a queue changed in place, a buffer counted by reference) is
unsafe code and answers for the rules below.

**Unsafe code may race, and a data race is undefined behaviour**: a program
that has one has no meaning, on every engine. Raw memory (`ptr_read`,
`ptr_write`, `mem_*`), `spawn_unchecked`, `transmute` and C reach places
the checker does not see. Unsafe code must keep these rules:

- Memory reached by raw pointers from two threads is accessed by one thread
  at a time, with something that happens before (§6) between one thread's
  access and the other's: a cell operation, a spawn, a join.
- `ptr_read` and `ptr_write` are not atomic: two threads writing one word
  without such an order is a race, even where the engine happens to give a
  plausible result.
- The borrows given to `spawn_unchecked` outlast the thread: it is joined
  (`join_cell`, `take_finished`) before they end.
- A cell is taken at the type it was filled with.
- C's own synchronisation (a `pthread_mutex_t` called through
  `extern "C"`) orders what C's memory model says it orders; the
  implementation adds nothing to it and knows nothing of it.

## 8. Effects, handlers, labels and resumptions across threads

- Every thread has its own handlers, labels and resumptions. An operation a
  thread performs is handled by a handler of that thread or not at all; the
  only operations that reach another computation are a scope thread's
  `Threads` operations, which its scope handles.
- A thread of the system performs nothing: its row is empty. A thread of a
  scope performs `Threads` only.
- A resumption cannot be given to another thread (it is not duplicable, so
  a thread of the system cannot capture it, and `F: 'static` keeps it from a
  thread of a scope), nor can a label (it cannot leave its scope). So a
  computation captured in one thread is never resumed in another, and no
  thread leaves to a label of another.
- Output: each line `say` writes is written whole; lines of two threads of
  the system do not mix within a line, and the order of their lines is not
  specified. Writing output is an effect (spec-freeze.md §5 Q5); a thread's
  `f`, whose row is empty, then writes nothing, and gives what it would say
  back as its result or through a cell. (Stage 1 does not have Q5 yet, and
  a thread may `say`.)

## 9. Faults, deadlock, and the end of a program

- **A fault in any thread stops the whole program** (an arithmetic overflow,
  `abort`, an index past the end, a failed `as`, a stack exhausted): every
  thread ends, the output written so far is flushed, and the exit status is
  a fault's (specification §18), never a success.
- **Deadlock is a stop.** When every thread that can still act waits — on a
  cell another holds, for a thread that waits itself (`join`, `join_os`), on
  a scope none of whose conditions holds — the program stops, with a
  message and a fault's exit status; it does not hang. A thread blocked in C
  (its own `pthread_join`, a C lock) counts as acting, so a deadlock through
  C may hang: that is unsafe code.
- `lock` of a `Mutex` inside a `lock` of the same `Mutex`, on one thread, is
  such a deadlock.
- **The end.** `main` returning ends the program. A scope does not return
  before its threads have finished; threads of the system not joined are
  ended with the program, wherever they are, and what they had not done
  does not happen.

## 10. What is not guaranteed

- **Which thread goes first** among threads of the system: the order of
  their cell operations and of their output varies from run to run.
  Determinism (specification §18) holds for programs whose result does not
  depend on that order (counts under a `Mutex`, results joined in a fixed
  order) and for threads of scopes (§3).
- **Fairness**: which waiting thread a put lets go on.
- **Parallelism**: threads of the system may run at the same moment; that
  they do, and how many, is the implementation's
  (`available_parallelism()`).
- **Destruction of what is left in a cell**: a value still in a cell when the
  program ends, or when no handle to it is left, need not be destroyed; a
  program must not rely on its `drop` running.

## 11. Stage 1 (informative)

How stage 1 meets §1-§10, with the defects known.

- **Library.** `library/std/thread.glorious`. A scope is a queue of waiting
  threads, each a resumption with its condition, in a cell; a thread runs
  until `block_until`, then the first ready one in queue order runs.
  `spawn_os` turns `fn(arg) { put_cell(cell, Some(f())) }` into an address
  C can call (`c_callback`), counts a thread to come
  (`heap_machine_coming`) and calls `pthread_create` with the default
  attributes. Its result cell is emptied when it is made: `join_os` takes
  the result from it, waiting for the thread to put it, and only then calls
  `pthread_join`. So a thread joining another waits on a cell, which the
  runtime's deadlock detection sees.
- **Cells.** Every take and put of every cell is done under one lock: the
  runtime's `CELLS` mutex natively (`vm/src/rt3.rs`), the `Heap`'s mutex on
  the Rust VM (`vm/src/lib.rs`). That gives §6 (1)-(4) (a Rust `Mutex`'s
  unlock releases and its lock acquires). A take from an empty cell waits;
  when every counted thread waits on a cell that is still empty
  (`Cells::stuck`, `HeapCells::stuck`), the program goes wrong, exit
  status 2. A cell is never freed and what it holds is never destroyed.
  `AtomicInt` is a cell, not a hardware atomic.
- **Engines.** Threads of a scope run on every engine, the proved machines
  included. Threads of the system run on the Rust VM and natively; the
  proved machines give a thread C starts no meaning (it is a foreign call).
  Natively the thread runs the program's code directly (`called_back`
  notes its stack for overflow detection, runs, flushes, and counts the
  thread as gone). On the Rust VM each thread gets a machine of its own
  (its own locals, frames, resumptions, labels and output buffer); what
  machines share comes from the callback (`Kin`), values are counted with
  `Arc`, and the compiler holds `Value` and `Kin` to `Send + Sync`.
- **Per-thread runtime state**: unwinding state, scope numbers, the running
  fiber and free fiber stacks, stack bounds and the overflow handler's
  stack (`sigaltstack`) are thread-local; `@glo3_scopes` is `thread_local`
  in every native module.
- **Stacks.** The first thread has a 1 GiB stack; a thread C starts has the
  system's default. Running out of either is a stop with a message.
- **Faults.** Going wrong in any thread flushes output and exits with
  status 2 (`glo3_wrong`); a callable C called that unwinds says "the
  program went wrong in a thread C started" and exits 2. On the Rust VM a
  thread's output is buffered per machine and flushed when the thread ends;
  what the first machine had not flushed when another goes wrong is lost.
- **ThreadSanitizer.** `GLORIOUS_SANITIZE=thread glorious native` builds
  with it, every function of the program marked for it; the cells' lock
  tells it what it orders (`__tsan_acquire`/`__tsan_release`). Values moved
  through cells are not reported; a race on raw memory is.
- **Not yet as specified**: `available_parallelism()` gives 1 while threads
  of the system run at once; output is not an effect (Q5), so a thread may
  `say`; `as` from an integer to a function type is accepted in safe code
  (a callable forged from a number; `conformance/21-required.cases`
  `l41-no-forged-callable`).

## 12. Unstable at 1.0

Not frozen by this text:

- `Send`/`Sync`, and any safe type other than the cell handles that two
  threads reach (§7).
- Threads of the system that borrow what outlives them (Rust's scoped
  threads, `'env`).
- Whether, and when, a cell and what it holds are destroyed (§10).
- Atomic accesses and fences on raw memory for unsafe code (§6 has none).
- `recv` for threads of the system (they poll `try_recv`), and channels
  that close.
- What `available_parallelism()` counts.
