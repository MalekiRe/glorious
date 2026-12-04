# Concurrency: threads, what they share, what the runtime guarantees

The memory model of Glorious as implemented. The specification has none: the
library specification puts "networking and concurrency implementations" among
separately versioned extensions (`glorious-standard-library-specification.md`
§1) and excludes "cross-thread memory-model APIs" (§34); the language
specification has no thread, `Send`, `Sync` or atomic. What exists is
`library/std/thread.glorious`, the cells of the two runtimes
(`vm/src/rt3.rs` for native code, `vm/src/lib.rs` for the Rust VM), and the
checker's `F: 'static` rule. Status: **unstable** (`docs/stability.md` §14).

Probes T1-T11 are listed at the end; "run" is the Rust VM, "native" the
program built by `glorious native`.

## 1. Two kinds of thread

| | threads of a scope | threads of the system's |
|---|---|---|
| made by | `scope(f)`, `s.spawn(f)`, `s.spawn_joined(f)`, `unsafe spawn_unchecked` (`thread.glorious` 86-175) | `spawn_os(f)`, waited for by `join_os(t)` (`thread.glorious` 183-214) |
| run | one at a time, on the machine that runs the program, each until it waits (`thread.glorious` 1-10) | at the same moment, each on a system thread (`pthread_create`) (`thread.glorious` 191-208) |
| what `f` may perform | `{Threads}` only (`thread.glorious` 89, 113) | nothing (`F: Fn<(), Output = T>`, no `Effects`: `thread.glorious` 198; T2) |
| what `f` may borrow | nothing for `spawn` (`F: 'static`); anything for `spawn_joined`, which is done before it returns (`thread.glorious` 109-127) | nothing (`F: 'static`; T1) |
| how often `f` is called, to the checker | once (`F: Use<[1, 1]>`) | possibly more than once: what it captures must be copyable (T4) |
| engines | every engine, the Core machine included (`docs/decisions.md` "Threads of the system's (std::thread::spawn_os)") | the Rust VM and native code only: it is a foreign call (`docs/decisions.md` "What is unsafe") |

`available_parallelism()` returns 1 (`thread.glorious` 304-305) whichever kind
is used. `spawn_detached(f)` runs `f` at once, on the calling thread
(`thread.glorious` 177-181).

## 2. Threads of a scope

A scope is a handler of `Threads { block_until(fn() -> Bool) }`
(`thread.glorious` 17, 75-82). A thread runs until it performs
`block_until(ready)`; its handler then queues `ready` with the rest of the
thread and runs the first queued thread, in queue order, whose `ready`
says yes (`thread.glorious` 53-73). `join`, `yield_now`, `wait_until` and
`recv` are `block_until` (`thread.glorious` 138-149, 290-295). `scope` returns
once nothing is queued (`thread.glorious` 94-100). If every queued thread
waits, the program stops: "every thread of a scope waits for another: none
can go on" (`thread.glorious` 71).

So the model is sequential: threads interleave only at `Threads`
operations, and between two of them a thread is alone. Every guarantee of a
single-threaded program holds.

`spawn_unchecked` lets the spawned thread borrow what its caller has; that
the borrow outlives the thread is the caller's promise, which nothing
checks (`thread.glorious` 151-162; covey's graph joins every such thread
before its borrows end: `docs/decisions.md` "A graph's nodes on threads of
their own: where it is").

## 3. Threads of the system's

`spawn_os(f)` (`thread.glorious` 198-209) makes a cell for the result, turns
`fn(arg) { put_cell(cell, Some(f())) }` into an address C can call
(`c_callback`), counts a thread to come (`heap_machine_coming`, host
operation 10), and calls `pthread_create` with the default attributes.
`join_os(t)` (`thread.glorious` 211-214) calls `pthread_join` and takes the
result out of the cell.

**What the checker asks of `f`.**

- `F: 'static`: it borrows nothing of the spawner's (`docs/decisions.md` "A
  thread borrows nothing: `F: 'static` checked at the call"; T1). A captured
  handle used through `&` inside `f` counts as a borrow of the spawner's
  variable, so the handle is rebound inside first: `fn() -> i64 { let c = b;
  fetch_add(&c, 5) }` (T5; `tests/foreign.cases` 113-130 does the same).
- No effects: the bound has no `Effects`, so the row is empty (T2). A
  handler of the spawner does not serve the thread.
- Not `Use<[1, 1]>`: `spawn_os` may call `f` more than once as far as its
  type says, so `f` cannot give away what it captured: a `String` cannot be
  moved into a thread (T4: "a `Vec` has a `drop`, which would then run once
  for each") and a resumption cannot either (T3). An owned value reaches a
  thread through a cell (`Mutex::new(v)`, `share`), or is made inside it.
- The result `T` comes back through the cell; nothing is asked of it.

**On each engine.**

- Native: the thread runs the program's code directly. What C calls is
  `called_back` (`rt3.rs` 793-821): on a thread other than the one that made
  the callback, it notes the thread's stack for overflow detection, runs the
  callable, flushes, and counts the thread as gone (`rt3.rs` 797-809).
- Rust VM: the thread gets a machine of its own, `sibling`: the program's
  code, names and cells, and nothing else of the first machine's: its own
  locals, frames, resumptions, label numbers and output buffer (`lib.rs`
  1313-1332, 2779-2803).

## 4. What crosses from one thread to another

| what | across `spawn_os` | across `s.spawn` |
|---|---|---|
| a copy of a `Use<[0, *]>` value | yes, captured | yes |
| an owned value of any other type | only through a cell, or as the result | yes, captured (`F: Use<[1, 1]>`) |
| `&T`, `&mut T` | no (`F: 'static`), save `&'static` | no; yes for `spawn_joined` |
| a raw pointer (`*const T`, `Ptr`) | yes: it is `Use<[0, *]>` and safe to make; going through it is unsafe (`docs/unsafe.md` §1) | yes |
| a handle to a cell: `Mutex`, `Shared`, `AtomicInt`, `Sender`, `Receiver` | yes: each is `Use<[0, *]>`, a cell number (`thread.glorious` 216-302) | yes |
| a resumption | no (T3) | no (`F: 'static` holds no resumption of the spawner's) |
| a label | no: it cannot leave its scope (`docs/soundness.md` F4) | no |
| an effect | no: the thread performs nothing | only `Threads`, served by the scope |
| a fault (overflow, `abort`, index past the end) | stops the whole process, exit code 2 (`rt3.rs` 99-107; §7) | stops the program |

No operation of one thread is served by a handler of another, and labels and
handlers are per thread at run time too: the unwinding state, scope
numbers, running fiber and fiber stacks are thread-local (`rt3.rs` 362-366,
473-476; `@glo3_scopes` is `thread_local` in every native module:
`Glorious/Native.lean` 3304; `docs/decisions.md` "Handlers natively:
fibers, threads and C").

## 5. Shared state: cells, and the order they give

Everything threads share in safe code is a **cell**: a number naming a
value that is moved out whole (`heap_take`) and moved back (`heap_put`)
(`scalars.glorious` 385-392; `rt3.rs` 694-768; `lib.rs` 1375-1443).

- A take leaves the cell empty until a put. A take from an empty cell waits
  while some other counted thread is not itself waiting on a cell; when
  every counted thread waits, the program stops ("goes wrong") (`rt3.rs`
  743-751; `lib.rs` 1416-1424).
- `Mutex<T>`: `lock(&m, f)` takes, calls `f(&mut value)`, puts back
  (`thread.glorious` 226-233). `f` is `Returns` (it comes back and leaves
  for no label: `operators.glorious` "Returns"), performs nothing, and is
  called once, so the value is always put back unless the program stops.
  Locking a `Mutex` inside its own `lock` takes from the empty cell: with
  one thread that is a stop (T7).
- `Shared<T>`: `with_shared` takes and puts back too (`thread.glorious`
  242-248): readers do not read at the same moment, they take turns.
- `AtomicInt` is a cell of an `i64`; `load`, `store`, `fetch_add`,
  `compare_exchange` are a take and a put (`thread.glorious` 251-267). It is
  not a hardware atomic.
- Channels: a `Vec` in a cell; `send` pushes, `try_recv` removes the first
  (`thread.glorious` 269-302). `recv` waits by `block_until`, so it is for
  threads of a scope only; a system thread can only poll with `try_recv`.
  `recv` never gives `None`: it waits for a value.

**Order.** Every take and put of every cell is done under one lock: the
runtime's `CELLS` mutex natively (`rt3.rs` 705-710), the `Heap`'s mutex on
the VM (`lib.rs` 1380-1397). From that:

- all cell operations of a run happen in one total order, consistent with
  each thread's own order;
- a put happens before the take that receives its value, and so does
  everything the putting thread did before the put, including writes to
  memory the value reaches through pointers (the buffer of a `Vec` in a
  `Mutex`). [INFERENCE: from Rust's `Mutex`, whose unlock releases and lock
  acquires; nothing in the repository states it.]
- `spawn_os` happens before everything its thread does, and everything the
  thread does happens before `join_os` returns (`pthread_create`,
  `pthread_join`: POSIX).

There is no other synchronisation in the library: no fence, no atomic load
or store on memory, no condition variable a program can name.

**Lifetime of cells.** A cell is never freed and what it holds is never
destroyed: the table only grows (`rt3.rs` 698-723; `lib.rs` 1398-1402), and
the handles are `Use<[0, *]>` with no `drop` (`thread.glorious` 221, 237,
253, 271-273). A value with a `drop` left in a `Mutex` is never dropped (T10);
one that has to be used cannot be put in a handle that is then copied or
dropped (the checker refuses it: T10).

## 6. Data races

A data race is two accesses to one place from two threads, at least one a
write, neither happening before the other (§5). Natively the program is
LLVM IR, where a race on a non-atomic location is undefined behaviour; on
the Rust VM, a race on memory by address is undefined behaviour of the VM's
own Rust (`lib.rs` 1196-1208 read and write with `copy_nonoverlapping`).

**Safe code has none.** The argument (not a proof; `docs/decisions.md`
"Threads: what one shares, checked"):

1. A system thread is given copies of copyable values and handles to cells,
   and borrows nothing (`F: 'static`, §3).
2. A thread of a scope is given what it owns, or borrows only while its
   spawner waits for it (`spawn_joined`).
3. Places two threads can both reach are therefore either immutable
   (`&'static` data) or inside cells, and a cell's value is with at most one
   thread at a time (§5).
4. What remains is raw memory reached through raw pointers, and reading or
   writing through one is unsafe (`docs/unsafe.md` §1).

This rests on the library being right: `std::thread` is safe functions built
on unsafe intrinsics (`heap_*`, `c_callback`, `ptr_read`), which are trusted,
not checked. `tests/foreign.cases` 113-130 (four threads, one `Mutex`, an
`AtomicInt`) and T6 hold it to its counts. There are no `Send`/`Sync`
traits: the decision is that no type lets two threads reach one value except
through a cell's take, so none is needed (`docs/decisions.md` "Threads: what
one shares, checked").

**Unsafe code can race**, and nothing synchronises it but cells and
`spawn_os`/`join_os`. `ptr_read`/`ptr_write` are plain non-atomic loads and
stores (`Native.lean` 1738-1752); two threads incrementing one word through
them is accepted and runs (T9), and may lose updates. Rules for unsafe code:

- Memory reached by raw pointers from two threads is accessed by one thread
  at a time, with a cell operation (or `spawn_os`/`join_os`) between one
  thread's access and the other's.
- `spawn_unchecked`'s borrows end after the thread has been joined
  (`join_cell`, `take_finished`).
- A cell is taken at the type it was filled with (`docs/unsafe.md` §5).
- C's own synchronisation (a `pthread_mutex_t` through `extern "C"`) orders
  what C says it orders; the compiler knows nothing of it. [INFERENCE]

## 7. What the runtime guarantees

### Native (`vm/src/rt3.rs`)

| state | shared by | how |
|---|---|---|
| cells (`CELLS`, `FILLED`) | the process | one `Mutex` and one `Condvar` (705-710); counts of threads and of threads waiting (698-703) |
| standard output | the process | one `Mutex<Option<Io>>` (29-34) |
| the line being written (`say`, `print`) | each thread | `thread_local` `LINE` (24-27), written whole under the output lock (293-298): two threads' lines do not mix within a line |
| heap blocks (`mem_alloc`, boxes, captures) | the process | C's `malloc`/`free` (109-115, 162-184), thread-safe |
| the registry of capture blocks | the process | a `Mutex` and an atomic count (117-160) |
| callbacks C may call | the process | a `Mutex<Vec>` (788-789); never freed |
| what is unwinding; scope numbers | each thread | `thread_local` (362-375) |
| the running fiber; free fiber stacks | each thread | `thread_local` (473-476) |
| stack bounds, overflow handling | each thread | `THREAD_LOW` (896-899); `sigaltstack` per thread (921-939) |

- **Stacks.** The program's first thread has a 1 GiB stack (`rt3.rs` 86); a
  thread C starts has the system's default (`pthread_create` with no
  attributes: `thread.glorious` 204). [INFERENCE: glibc's default, the
  `RLIMIT_STACK` size.] Running out of either is a stop with a message, not a
  crash (`rt3.rs` 864-976; `docs/decisions.md` "Handlers natively: fibers,
  threads and C").
- **Going wrong** in any thread flushes output and exits the process with
  code 2 (`glo3_wrong`, `rt3.rs` 99-107); the other threads end with it. A
  callable C called that unwinds says "the program went wrong in a thread C
  started" and exits 2 (`rt3.rs` 810-819).
- **The end.** `main` returning ends the program (`glo3_start` joins only
  the thread that runs `main`: `rt3.rs` 86-96); system threads not joined
  are not waited for. [INFERENCE: from the code; not tried.]

### Rust VM (`vm/src/lib.rs`)

- Cells: `Heap`, a `Mutex` and a `Condvar`, counting machines and machines
  waiting (1375-1443); a machine is counted from host operation 10 and
  uncounted when its thread's callable returns (2317-2318, 1323).
- Memory by address (`mem_alloc` and its tables of live and freed blocks)
  is the process's, each table under a `Mutex` (1159-1183).
- Output: each machine has its own buffer, flushed when its thread ends
  (1321-1322), so a thread's lines appear together, when it ends or its
  buffer fills. [INFERENCE: from the code.]
- **A defect:** values are `Rc<Data>`/`Rc<Clo>` (26-29) and the machines
  share the code and cells by `Rc` (1446-1476, 2781-2803). A value moved
  through a cell, or the callable C calls (`cb.callee.clone()`, 1321), has
  its count changed by two threads without atomics: a data race in the VM
  itself. (`docs/decisions.md` "Threads of the system's (std::thread::spawn_os)"
  says values are counted with `Arc`; they no longer are.) Not seen to fail;
  recorded in `local://gaps.md`.

### What is not guaranteed

- **Deadlock is not always a stop.** Only threads waiting on a cell count as
  waiting; one blocked in `join_os` (or in C) counts as running. A thread
  that holds a `Mutex` while it joins a thread that wants the `Mutex` hangs,
  on both engines (T8). `docs/soundness.md` ("What is not claimed") says
  deadlock is a stop; for threads of a scope (§2) and for cells alone it is,
  through `join_os` it is not. Recorded in `local://gaps.md`.
- **Fairness.** Which waiting thread a put wakes is the condition
  variable's (`notify_all`, then whoever takes first). Threads of a scope run
  the first ready in queue order (§2).
- **Determinism.** With system threads, the order of cell operations and of
  output lines varies from run to run; the spec's determinism (§18) is about
  a single thread of control.

## 8. Open questions

- `Send`/`Sync`: none exist; the argument in §6 rests on every shared type
  being a cell handle. A library type that shares memory changed in place
  (a lock-free queue, a reference-counted buffer) would need them
  (`docs/decisions.md` "Threads: what one shares, checked").
- Threads of the system's that borrow what outlives them, as Rust's scoped
  threads (`'env`), are not done (`docs/decisions.md` "A thread borrows
  nothing").
- Cells are never freed and their values never destroyed (§5): a leak by
  design today, or to be fixed?
- `available_parallelism()` says 1 while `spawn_os` runs threads at the same
  moment.
- No atomic operations or fences on memory for unsafe code.
- The VM's `Rc` (§7).
- Deadlock through `join_os` (§7).

## Probes

- T1 `let mut x = 5; let r = &mut x; spawn_os(fn() -> i64 { *r + 1 })` →
  "`F: 'static` says it borrows nothing".
- T2 `handle spawn_os(fn() -> i64 { op() }) { op() => 1 }` → "expected
  `fn() -> i64`, found `fn() -> i64 / {E}`".
- T3 an arm `op(k) => let t = spawn_os(fn() -> i64 { k(1) }); join_os(t)` →
  "`std::thread::spawn_os` may use what it is given more than once, but a
  value that holds a resumption can be used only once".
- T4 `let s = String::from("hi"); spawn_os(fn() -> String { s })` → "may use
  what it is given more than once, but a `Vec` has a `drop`".
- T5 `spawn_os(fn() -> i64 { fetch_add(&b, 5) })` with `b` a captured
  `AtomicInt` → "`F: 'static` says it borrows nothing"; with `let c = b;`
  first → runs: 0, then `load` gives 5 (run, native).
- T6 two system threads each locking one `Mutex` 1000 times to add 1 → 2000
  (run, native).
- T7 `lock(&m, { v => lock(&m, { w => *w }) })` → run: "a shared cell is used
  that is not there, or holds nothing"; native: "the program went wrong".
- T8 `lock(&m, { v => join_os(t) })` where `t` locks `m` → hangs (run and
  native, killed after 15 s and 10 s).
- T9 the spawner and one system thread each do 100 000 unsynchronised
  `ptr_write(a, 64, ptr_read<i64>(a, 64) + 1)` → finishes; the total is at
  most 200 000 (run, native).
- T10 `Mutex::new(D(1))` with `D: Drop` → `D`'s `drop` never runs (run,
  native); `share` of a `Mutex` of a `Use<[1, 1]>` type that is then not
  used → refused ("`n` is not used on every path, but a `T` has to be
  used").
- T11 `scope(fn(s: &Scope) -> i64 / {Threads} { let h = s.spawn(fn() -> i64
  / {Threads} { 4 }); join(h) + 1 })` → 5 (run, native).
