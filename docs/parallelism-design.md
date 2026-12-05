# Parallelism and thread safety: design

**Status: approved design** (the user, after two corrections: task rows are
`{}`; `Arc<T>` requires `T: Use<[0, 1]>` and is itself `Use<[0, 1]>`). This
is the plan; the normative text becomes a spec-freeze §5 decision (Q16)
replacing `docs/concurrency.md` §1-§12 in phase 1. Where this file and the
Q16 text differ, Q16 holds.

Aim: Rust/Rayon-level multithreaded performance and fearless concurrency,
built on Glorious's own model (`UnsafeCell` and `freezeTy`, `Use` classes,
`Returns`, labels, effect rows) rather than Rust's `Send` + `Sync` split.

What exists today and changes: `std::thread` is written over one global
`CELLS` mutex in the runtime (`vm/src/rt3.rs`); `spawn_os` takes `F: 'static`
with an empty row; `lock(m, f)` takes `F: Returns`; `freezeTy`
(`Glorious/Lower/Layout.lean`) decides `noalias readonly`; covey's ECS runs
systems through `unsafe spawn_unchecked`.

## 1. `ThreadSafe`

`unsafe trait ThreadSafe {}` in the prelude, derived structurally by the
compiler as `Use` is (compiler-sealed for derivation; a program can only add
`unsafe impl` lines).

| type | `ThreadSafe` when |
|---|---|
| scalars, `()`, `!`, `str` | always |
| struct, enum, tuple, array | every field of every constructor is |
| `&'a T`, `&'a mut T` | `T: ThreadSafe` |
| `Box<T>`, `Vec<T>`, `String` | `T: ThreadSafe` (library `unsafe impl`: they hold raw pointers) |
| `*const T`, `*mut T`, `UnsafeCell<T>` | never (built-in negative) |
| resumptions, labels | never (built-in negative) |
| a closure | every capture is, with the rule below |
| a function item (no captures) | always |
| a type parameter `T` | only through a written `T: ThreadSafe` bound |

The only built-in negatives are raw pointers, `UnsafeCell`, resumptions and
labels; `Cell`, `RefCell`, `Rc` and the lock guards are not `ThreadSafe`
because they hold one. The library opts back in with `unsafe impl`
(`Mutex<T>`, `RwLock<T>`, `Arc<T>`, `Sender<T>`, `Receiver<T>` where
`T: ThreadSafe`; the atomics).

Closure captures (stage 1's checker and stage 2's `front::types` alike): a
capture by value is `ThreadSafe` if its type is; a borrow capture (`&x`,
`&mut x`) if `x`'s type is; **a `let mut` read by the closure makes it not
`ThreadSafe`** unless moved in (`move (x)`): under Q3 such a callable holds
no loan and reads the live cell, which across threads is an unsynchronised
race. `ThreadSafe` says nothing about rows; rows are restricted where tasks
are spawned or joined (§4).

`noalias` and `readonly` are unchanged: `&T` is `noalias readonly` only when
`freezeTy` says `T` holds no `UnsafeCell`; `Mutex`, `RwLock`, the atomics and
`Arc`'s count all do, so a reference to them never is. Many threads holding
`&T` of a Freeze type only read; disjoint `&mut` (`split_at_mut`, parallel
chunks) is exactly `noalias`. Atomics are LLVM atomic instructions, never
plain loads.

Stage 2: `front::types` derives the same; the types oracle prints
`threadsafe TYPE: yes|no` for each declared type and each spawn/join
argument, compared with stage 1.

## 2. Intrinsics

Synchronisation is library code in Glorious (parking_lot-style) over these;
only the pool is in the Rust runtime.

| intrinsic | native | VM |
|---|---|---|
| `atomic_load<T>(p: *const T, ord) -> T` | `load atomic` | `Atomic*::load` on the VM word |
| `atomic_store<T>(p: *mut T, v: T, ord)` | `store atomic` | `store` |
| `atomic_rmw<T>(op, p, v, ord) -> T` | `atomicrmw` xchg/add/sub/and/or/xor/max/min/umax/umin | `fetch_*` |
| `atomic_cmpxchg<T>(p, old, new, ok, fail) -> (T, Bool)` | `cmpxchg` | `compare_exchange` |
| `atomic_fence(ord)` | `fence` | `fence` |
| `futex_wait(p: *const u32, expected: u32, timeout_ns: i64) -> i64` | `SYS_futex` (Linux) | park/unpark |
| `futex_wake(p: *const u32, n: i64) -> i64` | `SYS_futex` | same |
| `os_thread_spawn(entry, env, stack) -> u64`, `os_thread_join(u64)` | runtime: pthread + the per-thread fiber/handler block | VM threads |
| `available_parallelism() -> i64`, `thread_id() -> u64`, `yield_now()` | runtime | runtime |
| `par_join(fa, ea, fb, eb)`, `par_scope_spawn(scope, f, e)`, `par_scope_wait(scope)` | runtime Chase-Lev pool (crossbeam-deque), `__tsan_acquire`/`__tsan_release` at hand-off | runs `a` then `b`, in order |

`T` is `u8`, `i64`, `u64`, `usize` or `*mut U`; `ord` an integer constant (a
non-constant one lowers to a switch, as Rust's). The global `CELLS` table
and its mutex are removed; each primitive owns its memory.

## 3. Public signatures

```glorious
enum Ordering { Relaxed, Acquire, Release, AcqRel, SeqCst }

struct AtomicI64 { v: UnsafeCell<i64> }          // also AtomicBool, AtomicU64, AtomicUsize, AtomicPtr<T>
unsafe impl ThreadSafe for AtomicI64 {}
impl AtomicI64 {
    pub fn new(v: i64) -> AtomicI64;
    pub fn load(a: &AtomicI64, o: Ordering) -> i64;
    pub fn store(a: &AtomicI64, v: i64, o: Ordering);
    pub fn swap(a: &AtomicI64, v: i64, o: Ordering) -> i64;
    pub fn fetch_add(a: &AtomicI64, v: i64, o: Ordering) -> i64;      // fetch_sub/and/or/xor/max/min
    pub fn compare_exchange(a: &AtomicI64, cur: i64, new: i64, ok: Ordering, fail: Ordering) -> Result<i64, i64>;
}

struct Mutex<T> { state: AtomicU32, value: UnsafeCell<T> }
unsafe impl<T> ThreadSafe for Mutex<T> where T: ThreadSafe {}
impl<T> Mutex<T> {
    pub fn new(v: T) -> Mutex<T>;
    pub fn lock<'a>(m: &'a Mutex<T>) -> MutexGuard<'a, T>;
    pub fn try_lock<'a>(m: &'a Mutex<T>) -> Option<MutexGuard<'a, T>>;
    pub fn get_mut<'a>(m: &'a mut Mutex<T>) -> &'a mut T;
    pub fn into_inner(m: Mutex<T>) -> T;
}
struct MutexGuard<'a, T> { m: &'a Mutex<T>, here: *const () }   // not ThreadSafe (raw pointer)
// Deref, DerefMut; Drop unlocks.
pub fn with_lock<T, R, F, e: EffectRow>(m: &Mutex<T>, f: F) -> R / {| e}
    where F: for<'b> Fn<(&'b mut T,), Output = R, Effects = {| e}>, F: Use<[1, 1]>;

// RwLock<T>: read<'a>(&'a RwLock<T>) -> RwLockReadGuard<'a, T>; write<'a>(..) -> RwLockWriteGuard<'a, T>;
// try_read, try_write, get_mut, into_inner. Guards not ThreadSafe; Drop unlocks.

struct Condvar { seq: AtomicU32 }
impl Condvar {
    pub fn new() -> Condvar;
    pub fn wait<'a, T>(c: &Condvar, g: MutexGuard<'a, T>) -> MutexGuard<'a, T>;
    pub fn wait_while<'a, T, P>(c: &Condvar, g: MutexGuard<'a, T>, p: P) -> MutexGuard<'a, T>
        where P: for<'b> Fn<(&'b mut T,), Output = Bool>;
    pub fn notify_one(c: &Condvar);
    pub fn notify_all(c: &Condvar);
}

// Arc<T> is Use<[0, 1]>: explicit `clone` adds a reference, Drop takes one away and
// frees with the last. T: Use<[0, 1]> (affine or duplicable; never exact-linear), so
// a reference-count cycle can leak only what may be dropped.
struct Arc<T> { inner: *mut ArcInner<T> }
unsafe impl<T> ThreadSafe for Arc<T> where T: ThreadSafe {}
impl<T> Arc<T> where T: Use<[0, 1]> {
    pub fn new(v: T) -> Arc<T>;
    pub fn strong_count(a: &Arc<T>) -> usize;
    pub fn try_unwrap(a: Arc<T>) -> Result<T, Arc<T>>;
    pub fn get_mut<'a>(a: &'a mut Arc<T>) -> Option<&'a mut T>;
}
// Clone, Deref, Drop.

pub fn channel<T>() -> (Sender<T>, Receiver<T>) where T: ThreadSafe;   // Mutex + Condvar queue; Sender: Clone

// OS threads. The outward row of every spawned or joined callable is {}: a body
// that needs host I/O handles it inside (`run_host { .. }`, `std::host::console(..)`).
pub fn spawn_os<T, F>(f: F) -> JoinHandle<T>
    where F: Fn<(), Output = T, Effects = {}>, F: ThreadSafe, F: Use<[1, 1]>, F: Returns, F: 'static, T: ThreadSafe;
struct JoinHandle<T> { .. }                       // Use<[1, 1]>: joined or detached
pub fn join<T>(h: JoinHandle<T>) -> T;
pub fn detach<T>(h: JoinHandle<T>) where T: Use<[0, 1]>;

mod os {
    pub fn scope<'env, R, F>(f: F) -> R
        where F: for<'scope> Fn<(&'scope Scope<'scope, 'env>,), Output = R, Effects = {}>, F: Use<[1, 1]>, F: Returns;
    // Scope::spawn<T, G>(s: &'scope Scope<'scope, 'env>, g: G) -> ScopedJoinHandle<'scope, T>
    //   where G: Fn<(), Output = T, Effects = {}>, G: ThreadSafe, G: Use<[1, 1]>, G: Returns, G: 'scope, T: ThreadSafe;
    // join(h) -> T; handles not joined are joined when `scope` ends.
}

mod par {
    pub fn join<A, B, RA, RB>(a: A, b: B) -> (RA, RB)
        where A: Fn<(), Output = RA, Effects = {}>, A: ThreadSafe, A: Use<[1, 1]>, A: Returns,
              B: Fn<(), Output = RB, Effects = {}>, B: ThreadSafe, B: Use<[1, 1]>, B: Returns,
              RA: ThreadSafe, RB: ThreadSafe;
    pub fn scope<'env, R, F>(f: F) -> R
        where F: for<'s> Fn<(&'s Scope<'s, 'env>,), Output = R, Effects = {}>, F: Use<[1, 1]>, F: Returns;
    // Scope::spawn<G>(s: &'s Scope<'s, 'env>, g: G)
    //   where G: Fn<(), Output = (), Effects = {}>, G: ThreadSafe, G: Use<[1, 1]>, G: Returns, G: 's;
    // par_iter, par_iter_mut, par_chunks_mut over slices: map, for_each, reduce, sum, collect_vec,
    // built on `join` by splitting.
}
```

`par::join` and `par::scope` are library functions over the `par_*`
intrinsics: the VM runs them in order (deterministic, for differential
testing and fuzzing), native code on the pool. A `Par` effect (a user's
handler as scheduler) is left for later: it would let handlers answer across
threads, which §4 rules out.

## 4. Soundness

| case | rule |
|---|---|
| effects in a task | the outward row of every spawned or joined callable is `{}`; a task handles what it performs inside (row subtraction, no special check); host I/O through `run_host { .. }` or `std::host::console(..)` in the body. A perform never reaches a handler on another thread |
| resumptions | not `ThreadSafe`: a suspended fiber never moves threads; fibers keep their per-thread "current fiber" |
| labels | spawned and joined callables are `Returns`: no label exit crosses threads |
| faults | a fault stops the whole process (as today; Rust's `panic=abort`): no lock poisoning, no unwinding across the pool |
| drop order | `os::scope` and `par::scope` join every task before returning, before the `'env` borrows end; `JoinHandle` is `Use<[1, 1]>` (joined or `detach`ed) |
| forget, the scoped-task trilemma | nothing forgets a `[1, 1]` value, and `Arc<T>` requires `T: Use<[0, 1]>`, so a reference-count cycle cannot leak an exact-linear value: linear handles stay unleakable, which is what lets scopes borrow |
| guards across effects | `MutexGuard` is not `ThreadSafe` (cannot move threads); holding it across `yield`/`block_until` can still deadlock a cooperative scope: documented, a lint later |
| `Condvar` | `wait` takes and gives back the guard by value; spurious wakeups allowed; `wait_while` |
| TSan | atomics are LLVM atomics; futex waits annotated; pool hand-off annotated; fiber switches call `__tsan_switch_to_fiber` |
| deadlocks | not detected by default (as Rust); `GLORIOUS_DEADLOCK=1` keeps a wait-for graph in the runtime for debugging; `join_os`'s current detection goes with `CELLS` |
| output from many threads | each line written whole; order between threads unspecified |
| cooperative scopes (`Threads`) | kept, deterministic, one OS thread; `spawn_joined` borrows, sound against forget by the two rules above |

## 5. Phases

Each phase lands as a batch with its own checks.

1. **Spec.** spec-freeze §5 Q16 replacing `docs/concurrency.md` §1-§12 (the
   rules above, the memory model: C++20/LLVM orderings for atomics, mutexes
   acquire/release); conformance chapter 23 rewritten, a case per rule
   (refusals included); cases for APIs not yet built are listed as known
   failures until their phase.
2. **Intrinsics and runtime.** §2, native and VM; `CELLS` removed; atomics
   stress tests (VM and native, TSan clean), futex tests, the pool's join on
   1..N threads.
3. **`ThreadSafe` checker.** Stage 1: derivation, the closure-capture rule,
   negatives, errors with positions. Stage 2: `front::types` the same; the
   oracle's `threadsafe` lines agree with stage 1 on the whole corpus.
4. **Standard library.** §3; `Shared`, `AtomicInt` and `lock(m, f)` replaced
   and callers migrated; covey's ECS from `unsafe spawn_unchecked` to
   `par::scope` with disjoint borrows (fleet identical, no `unsafe` in the
   scheduler).
5. **Benchmarks and conformance.** Parallel workloads with Rayon twins
   (parallel sort, nbody, sum, mandelbrot via par_iter; a contended counter;
   a channel pipeline): speedup over one thread against Rayon's, and
   instructions per element; TSan and the memory step clean.
