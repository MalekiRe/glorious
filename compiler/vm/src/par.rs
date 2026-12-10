//! Threads, futexes and the pool (`docs/parallelism-design.md` §2): what
//! the intrinsics `futex_wait`, `futex_wake`, `os_thread_spawn`,
//! `os_thread_join`, `os_available_parallelism`, `os_thread_id`,
//! `os_yield_now`, `par_join`, `par_scope_spawn` and `par_scope_wait` do.
//! The VM's machines and native code share the futexes of the parking
//! table, the threads' numbers and their table; native code alone has the
//! pool, a Chase-Lev deque of tasks for each of its threads, from which
//! the others steal (the VM calls each task in turn).

use super::*;
use std::cell::Cell;
use std::sync::atomic::{fence, AtomicBool, AtomicPtr, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::{LazyLock, Once};
use std::time::{Duration, Instant};

// ---------------------------------------------------------------- futexes

/// The threads that wait at each address (`park_wait`): how many wait, and
/// how many of them have been woken and not yet gone on.
static PARKED: Mutex<Option<HashMap<usize, (usize, usize)>>> = Mutex::new(None);
static UNPARKED: Condvar = Condvar::new();

/// Wait while the `u32` at `at` is `expected`, until woken (`park_wake`)
/// or for `timeout` nanoseconds (none below zero): 0 woken, 1 it was not
/// `expected`, 2 the time ran out. (The VM's futex, and native code's
/// where the system has none.)
///
/// # Safety
/// `at` is a live `u32`, at a multiple of 4.
pub(crate) unsafe fn park_wait(at: usize, expected: u32, timeout: i128) -> i64 {
    let deadline = (timeout >= 0).then(|| Instant::now() + Duration::from_nanos(timeout.min(i128::from(u64::MAX)) as u64));
    let mut parked = PARKED.lock().unwrap_or_else(|e| e.into_inner());
    // SAFETY: as the caller says. (Read under the table's lock, as a wake
    // takes it: a change and its wake between this and the wait below
    // wakes it.)
    if unsafe { AtomicU32::from_ptr(at as *mut u32) }.load(Ordering::SeqCst) != expected {
        return 1;
    }
    parked.get_or_insert_with(HashMap::new).entry(at).or_insert((0, 0)).0 += 1;
    loop {
        let table = parked.get_or_insert_with(HashMap::new);
        let e = table.get_mut(&at).expect("counted as waiting");
        if e.1 > 0 {
            e.1 -= 1;
            e.0 -= 1;
            if e.0 == 0 {
                table.remove(&at);
            }
            return 0;
        }
        match deadline {
            None => parked = UNPARKED.wait(parked).unwrap_or_else(|e| e.into_inner()),
            Some(d) => {
                let now = Instant::now();
                if now >= d {
                    e.0 -= 1;
                    if e.0 == 0 && e.1 == 0 {
                        table.remove(&at);
                    }
                    return 2;
                }
                parked = UNPARKED.wait_timeout(parked, d - now).unwrap_or_else(|e| e.into_inner()).0;
            }
        }
    }
}

/// Wake at most `n` of the threads that wait at `at` (`park_wait`): how
/// many.
pub(crate) fn park_wake(at: usize, n: i128) -> i64 {
    let mut parked = PARKED.lock().unwrap_or_else(|e| e.into_inner());
    let Some(e) = parked.get_or_insert_with(HashMap::new).get_mut(&at) else { return 0 };
    let k = (e.0 - e.1).min(n.clamp(0, i128::from(u32::MAX)) as usize);
    e.1 += k;
    drop(parked);
    if k > 0 {
        UNPARKED.notify_all();
    }
    k as i64
}

// ---------------------------------------------------------------- threads

/// The calling thread's number: the first of them to ask is 1.
pub(crate) fn thread_number() -> u64 {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    thread_local! {
        static NUMBER: Cell<u64> = const { Cell::new(0) };
    }
    NUMBER.with(|n| {
        if n.get() == 0 {
            n.set(NEXT.fetch_add(1, Ordering::Relaxed));
        }
        n.get()
    })
}

/// How many threads the system runs at once at most.
pub(crate) fn parallelism() -> i64 {
    std::thread::available_parallelism().map_or(1, |n| n.get() as i64)
}

/// The threads `os_thread_spawn` started and nothing joined yet, by
/// number.
static THREADS: Mutex<Option<HashMap<u64, std::thread::JoinHandle<i64>>>> = Mutex::new(None);

/// A thread started, `stack` bytes of stack (0: `default`), running `body`:
/// its number for `join_thread`, or none where the system starts none.
pub(crate) fn start_thread(stack: i128, default: usize, body: impl FnOnce() -> i64 + Send + 'static) -> Option<u64> {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    let size = if stack > 0 { usize::try_from(stack).unwrap_or(default) } else { default };
    let handle = std::thread::Builder::new().stack_size(size).spawn(body).ok()?;
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    THREADS.lock().unwrap_or_else(|e| e.into_inner()).get_or_insert_with(HashMap::new).insert(id, handle);
    Some(id)
}

/// Thread `id` waited for: what it gave; none where there is no such
/// thread (it was joined).
pub(crate) fn join_thread(id: i128) -> Option<i64> {
    let handle = THREADS.lock().unwrap_or_else(|e| e.into_inner()).as_mut()?.remove(&u64::try_from(id).ok()?)?;
    handle.join().ok()
}

// ---------------------------------------------------------------- native code

/// The module's adapter of callables of no arguments (`@glo3_adapt0`): it
/// calls the code with the captures, and gives back what it gives, telling
/// where it unwound.
type Adapt = unsafe extern "C" fn(*const u8, *const u8, u64, u64, u64, u64, u64, *mut bool) -> u64;

/// A callable of the program's called, once: what it gave. One that
/// unwinds (a task's row is empty: it cannot, but by a fault) stops the
/// program, as one that goes wrong.
///
/// # Safety
/// `adapt` is the module's, the callable's code and captures as the
/// program gave them.
unsafe fn call_once(adapt: Adapt, code: *const u8, env: *const u8) -> u64 {
    let mut unwound = false;
    // SAFETY: as the caller says.
    let r = unsafe { adapt(code, env, 0, 0, 0, 0, 0, &mut unwound) };
    if unwound {
        rt3::glo3_wrong();
    }
    r
}

/// The stack of each of the runtime's own threads: room for deep
/// recursion, as the program's first thread has (`glo3_start`), taken
/// only where it is used.
const STACK: usize = 1 << 30;

/// Wait while the `u32` at `p` is `expected` (`futex_wait`): Linux's
/// futex.
///
/// # Safety
/// `p` is a live `u32`, at a multiple of 4.
#[no_mangle]
#[cfg(target_os = "linux")]
pub unsafe extern "C" fn glo3_futex_wait(p: *const u32, expected: u32, timeout: i64) -> i64 {
    extern "C" {
        fn syscall(n: i64, ...) -> i64;
        fn __errno_location() -> *mut i32;
    }
    #[cfg(target_arch = "x86_64")]
    const SYS_FUTEX: i64 = 202;
    #[cfg(target_arch = "aarch64")]
    const SYS_FUTEX: i64 = 98;
    const FUTEX_WAIT_PRIVATE: i64 = 128;
    let ts = [timeout.max(0) / 1_000_000_000, timeout.max(0) % 1_000_000_000];
    let tp = if timeout < 0 { std::ptr::null() } else { ts.as_ptr() };
    // SAFETY: the system's call, given the word as the caller says.
    let r = unsafe { syscall(SYS_FUTEX, p, FUTEX_WAIT_PRIVATE, expected, tp, std::ptr::null::<u32>(), 0u32) };
    if r == 0 {
        return 0;
    }
    // SAFETY: the C library's, for this thread.
    match unsafe { *__errno_location() } {
        11 => 1,
        110 => 2,
        _ => 0,
    }
}

/// The same, where the system has no futex: the parking table.
///
/// # Safety
/// As Linux's.
#[no_mangle]
#[cfg(not(target_os = "linux"))]
pub unsafe extern "C" fn glo3_futex_wait(p: *const u32, expected: u32, timeout: i64) -> i64 {
    // SAFETY: as the caller says.
    unsafe { park_wait(p as usize, expected, i128::from(timeout)) }
}

/// Wake at most `n` threads waiting at `p` (`futex_wake`): how many.
///
/// # Safety
/// `p` is an address.
#[no_mangle]
#[cfg(target_os = "linux")]
pub unsafe extern "C" fn glo3_futex_wake(p: *const u32, n: i64) -> i64 {
    extern "C" {
        fn syscall(n: i64, ...) -> i64;
    }
    #[cfg(target_arch = "x86_64")]
    const SYS_FUTEX: i64 = 202;
    #[cfg(target_arch = "aarch64")]
    const SYS_FUTEX: i64 = 98;
    const FUTEX_WAKE_PRIVATE: i64 = 129;
    let n = n.clamp(0, i64::from(i32::MAX)) as i32;
    // SAFETY: the system's call; a wake reads nothing at `p`.
    let r = unsafe { syscall(SYS_FUTEX, p, FUTEX_WAKE_PRIVATE, n) };
    r.max(0)
}

/// The same, where the system has no futex.
///
/// # Safety
/// `p` is an address.
#[no_mangle]
#[cfg(not(target_os = "linux"))]
pub unsafe extern "C" fn glo3_futex_wake(p: *const u32, n: i64) -> i64 {
    park_wake(p as usize, i128::from(n))
}

/// A callable that is sent to another thread: the program says it may be.
struct Sent<T>(T);
// SAFETY: the program's callables given to the runtime are `ThreadSafe`
// (`docs/parallelism-design.md` §1): the library's intrinsics are unsafe.
unsafe impl<T> Send for Sent<T> {}

/// A thread of the system's that calls the callable once (`os_thread_spawn`),
/// with `stack` bytes of stack (0: as much as the first thread's): its
/// number. Its fibers and handlers are its own: the module's block of what
/// runs is a thread-local (`Native.fiberCode`).
///
/// # Safety
/// `adapt` is the module's, the callable as the program gave it.
#[no_mangle]
pub unsafe extern "C" fn glo3_thread_spawn(adapt: Adapt, code: *const u8, env: *const u8, stack: i64) -> i64 {
    let task = Sent((adapt, code, env));
    let started = start_thread(i128::from(stack), STACK, move || {
        let task = task;
        let (adapt, code, env) = task.0;
        rt3::note_stack();
        // SAFETY: as the caller of `glo3_thread_spawn` says.
        unsafe { call_once(adapt, code, env) as i64 }
    });
    match started {
        Some(id) => id as i64,
        None => rt3::glo3_wrong(),
    }
}

/// Thread `id` waited for (`os_thread_join`): what its callable gave.
#[no_mangle]
pub extern "C" fn glo3_thread_join(id: i64) -> i64 {
    match join_thread(i128::from(id)) {
        Some(r) => r,
        None => rt3::glo3_wrong(),
    }
}

#[no_mangle]
pub extern "C" fn glo3_available_parallelism() -> i64 {
    parallelism()
}

#[no_mangle]
pub extern "C" fn glo3_thread_id() -> i64 {
    thread_number() as i64
}

#[no_mangle]
pub extern "C" fn glo3_yield_now() {
    std::thread::yield_now();
}

// ---------------------------------------------------------------- the pool

/// A task: the address of a block whose first word is the code that runs
/// it, given the block (`JoinTask`, `ColdJoin`, `ScopeTask`).
type Task = *const Runs;

/// The first word of a task's block.
type Runs = unsafe fn(*const u8);

/// Run a task, after what put it in a deque (`handed`).
///
/// # Safety
/// The task is live, taken from a deque once.
unsafe fn run(task: Task) {
    rt3::tsan_sync(false, task.cast());
    // SAFETY: as the caller says: its first word is its code.
    unsafe { (*task)(task.cast()) }
}

/// Before a task is put in a deque: what was done so far comes before what
/// runs it (the sanitizer is told: this runtime is not instrumented).
fn handed(task: Task) -> Task {
    rt3::tsan_sync(true, task.cast());
    task
}

/// How many tasks a deque holds at most: more go where tasks from outside
/// the pool go (`Pool::outside`).
const DEQUE: usize = 1 << 16;

/// A thread's deque of tasks (Chase and Lev's, as Lê, Pop, Cohen and
/// Zappa Nardelli give it for C11's atomics): its thread pushes and pops at
/// the bottom, the others steal at the top. Of a fixed size, so that no
/// block is ever freed while another thread may read it.
struct Deque {
    top: AtomicUsize,
    bottom: AtomicUsize,
    slots: Box<[AtomicPtr<Runs>]>,
}

/// What a steal found: a task, none, or another thread took the one it
/// looked at first.
enum Stolen {
    Task(Task),
    Empty,
    Retry,
}

impl Deque {
    fn new() -> Deque {
        Deque {
            top: AtomicUsize::new(0),
            bottom: AtomicUsize::new(0),
            slots: (0..DEQUE).map(|_| AtomicPtr::new(std::ptr::null_mut())).collect(),
        }
    }

    fn slot(&self, i: usize) -> &AtomicPtr<Runs> {
        &self.slots[i % DEQUE]
    }

    /// A task put at the bottom, by the deque's thread; given back where
    /// the deque is full.
    fn push(&self, task: Task) -> Result<(), Task> {
        let b = self.bottom.load(Ordering::Relaxed);
        let t = self.top.load(Ordering::Acquire);
        if b.wrapping_sub(t) >= DEQUE {
            return Err(task);
        }
        self.slot(b).store(task.cast_mut(), Ordering::Relaxed);
        fence(Ordering::Release);
        self.bottom.store(b.wrapping_add(1), Ordering::Relaxed);
        Ok(())
    }

    /// The task at the bottom taken, by the deque's thread.
    fn pop(&self) -> Option<Task> {
        let b = self.bottom.load(Ordering::Relaxed).wrapping_sub(1);
        self.bottom.store(b, Ordering::Relaxed);
        fence(Ordering::SeqCst);
        let t = self.top.load(Ordering::Relaxed);
        if (b.wrapping_sub(t) as isize) < 0 {
            self.bottom.store(b.wrapping_add(1), Ordering::Relaxed);
            return None;
        }
        let task = self.slot(b).load(Ordering::Relaxed).cast_const();
        if t != b {
            return Some(task);
        }
        // (The last: whoever moves the top first has it.)
        let won = self.top.compare_exchange(t, t.wrapping_add(1), Ordering::SeqCst, Ordering::Relaxed).is_ok();
        self.bottom.store(b.wrapping_add(1), Ordering::Relaxed);
        won.then_some(task)
    }

    /// The task at the top taken, by another thread.
    fn steal(&self) -> Stolen {
        let t = self.top.load(Ordering::Acquire);
        fence(Ordering::SeqCst);
        let b = self.bottom.load(Ordering::Acquire);
        if (b.wrapping_sub(t) as isize) <= 0 {
            return Stolen::Empty;
        }
        let task = self.slot(t).load(Ordering::Relaxed).cast_const();
        match self.top.compare_exchange(t, t.wrapping_add(1), Ordering::SeqCst, Ordering::Relaxed) {
            Ok(_) => Stolen::Task(task),
            Err(_) => Stolen::Retry,
        }
    }
}

/// The pool: a deque for each of its threads, from which the others steal;
/// tasks given from outside it; and how its idle threads sleep.
struct Pool {
    deques: Box<[Deque]>,
    /// Tasks given by threads not the pool's, and those a full deque did
    /// not take.
    outside: Mutex<VecDeque<Sent<Task>>>,
    /// How many tasks `outside` has: looked at before its lock is taken.
    outside_count: AtomicUsize,
    /// Counted up each time a task is given: an idle thread that saw it
    /// change since it last looked does not sleep.
    epoch: AtomicU64,
    sleepers: AtomicUsize,
    lock: Mutex<()>,
    wake: Condvar,
}

thread_local! {
    /// The number of the pool's thread this is, if it is one.
    static LOCAL: Cell<Option<usize>> = const { Cell::new(None) };
}

/// The pool, its threads started the first time it is asked for
/// (`pool`).
static POOL: LazyLock<Pool> = LazyLock::new(|| Pool {
    deques: (0..pool_size()).map(|_| Deque::new()).collect(),
    outside: Mutex::new(VecDeque::new()),
    outside_count: AtomicUsize::new(0),
    epoch: AtomicU64::new(0),
    sleepers: AtomicUsize::new(0),
    lock: Mutex::new(()),
    wake: Condvar::new(),
});

/// Whether the pool's threads were started.
static STARTED: Once = Once::new();

/// How many threads the pool has: `GLORIOUS_THREADS` where it is set,
/// else as many as run at once.
fn pool_size() -> usize {
    std::env::var("GLORIOUS_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n > 0)
        .unwrap_or_else(|| parallelism().max(1) as usize)
}

/// The pool, its threads started the first time it is asked for.
fn pool() -> &'static Pool {
    let pool: &'static Pool = &POOL;
    STARTED.call_once(|| {
        for index in 0..pool.deques.len() {
            let started = std::thread::Builder::new().stack_size(STACK).spawn(move || {
                rt3::note_stack();
                LOCAL.with(|l| l.set(Some(index)));
                pool.serve(index)
            });
            if started.is_err() {
                rt3::glo3_wrong();
            }
        }
    });
    pool
}

/// The number of the pool's thread the caller is, if it is one.
fn local() -> Option<usize> {
    LOCAL.with(Cell::get)
}

impl Pool {
    /// A task given: a thread that sleeps woken to take it.
    fn given(&self) {
        self.epoch.fetch_add(1, Ordering::SeqCst);
        if self.sleepers.load(Ordering::SeqCst) > 0 {
            let _held = self.lock.lock().unwrap_or_else(|e| e.into_inner());
            self.wake.notify_one();
        }
    }

    /// The tasks from outside the pool, held. (The sanitizer is told what
    /// the lock orders: Rust's `Mutex` is a futex it does not see.)
    fn outside(&self) -> OutsideHeld<'_> {
        let held = self.outside.lock().unwrap_or_else(|e| e.into_inner());
        rt3::tsan_sync(false, std::ptr::from_ref(&self.outside).cast());
        OutsideHeld { pool: self, held }
    }

    /// A task put where a thread of the pool takes it: in the caller's
    /// deque where it is one of them and that is not full, else with
    /// those from outside.
    fn push(&self, task: Task) {
        let task = handed(task);
        let left = match local() {
            Some(i) => self.deques[i].push(task).err(),
            None => Some(task),
        };
        if let Some(task) = left {
            let mut o = self.outside();
            o.held.push_back(Sent(task));
            self.outside_count.fetch_add(1, Ordering::SeqCst);
        }
        self.given();
    }

    /// A task taken from those from outside or from another's deque, for
    /// the thread `me` (none: not the pool's).
    fn steal(&self, me: Option<usize>) -> Option<Task> {
        if self.outside_count.load(Ordering::SeqCst) > 0 {
            let mut o = self.outside();
            if let Some(Sent(t)) = o.held.pop_front() {
                self.outside_count.fetch_sub(1, Ordering::SeqCst);
                return Some(t);
            }
        }
        let n = self.deques.len();
        let start = me.map_or(0, |i| i + 1);
        loop {
            let mut retry = false;
            for k in 0..n {
                let j = (start + k) % n;
                if me == Some(j) {
                    continue;
                }
                match self.deques[j].steal() {
                    Stolen::Task(t) => return Some(t),
                    Stolen::Retry => retry = true,
                    Stolen::Empty => {}
                }
            }
            if !retry {
                return None;
            }
        }
    }

    /// A task for the thread `me`: its own last, else another's.
    fn find(&self, me: Option<usize>) -> Option<Task> {
        me.and_then(|i| self.deques[i].pop()).or_else(|| self.steal(me))
    }

    /// A thread of the pool: it runs tasks while there are any, and sleeps
    /// while there are none.
    fn serve(&self, me: usize) -> ! {
        loop {
            let seen = self.epoch.load(Ordering::SeqCst);
            let mut found = self.find(Some(me));
            let mut i = 0;
            while found.is_none() && i < 64 {
                if i < 32 {
                    std::hint::spin_loop();
                } else {
                    std::thread::yield_now();
                }
                found = self.find(Some(me));
                i += 1;
            }
            if let Some(t) = found {
                // SAFETY: taken from a deque, once.
                unsafe { run(t) };
                continue;
            }
            let held = self.lock.lock().unwrap_or_else(|e| e.into_inner());
            self.sleepers.fetch_add(1, Ordering::SeqCst);
            // (A task given since `seen` was read woke none that slept, or
            // finds this one before it sleeps.)
            let held = if self.epoch.load(Ordering::SeqCst) == seen {
                self.wake.wait(held).unwrap_or_else(|e| e.into_inner())
            } else {
                held
            };
            self.sleepers.fetch_sub(1, Ordering::SeqCst);
            drop(held);
        }
    }

    /// Until `done` holds, the thread `me` (none: not the pool's) runs
    /// other tasks, or waits a little.
    fn wait_until(&self, me: Option<usize>, done: impl Fn() -> bool) {
        let mut idle = 0u32;
        while !done() {
            if let Some(t) = self.find(me) {
                // SAFETY: taken from a deque, once.
                unsafe { run(t) };
                idle = 0;
                continue;
            }
            idle += 1;
            if idle < 64 {
                std::hint::spin_loop();
            } else if idle < 256 {
                std::thread::yield_now();
            } else {
                std::thread::sleep(Duration::from_micros(50));
            }
        }
    }
}

/// The tasks from outside the pool, their lock held (`Pool::outside`).
struct OutsideHeld<'a> {
    pool: &'a Pool,
    held: std::sync::MutexGuard<'a, VecDeque<Sent<Task>>>,
}

impl Drop for OutsideHeld<'_> {
    fn drop(&mut self) {
        rt3::tsan_sync(true, std::ptr::from_ref(&self.pool.outside).cast());
    }
}

/// The second callable of a join, in the joining thread's frame until it
/// is run: by the joining thread, or by one that stole it.
#[repr(C)]
struct JoinTask {
    runs: Runs,
    adapt: Adapt,
    code: *const u8,
    env: *const u8,
    done: AtomicBool,
}

/// # Safety
/// `data` is a live `JoinTask`, run once. Its thread waits until `done`.
unsafe fn run_join(data: *const u8) {
    // SAFETY: as the caller says.
    let t = unsafe { &*data.cast::<JoinTask>() };
    // SAFETY: the callable as the program gave it.
    unsafe { call_once(t.adapt, t.code, t.env) };
    rt3::tsan_sync(true, data);
    // (The task may be gone once this is seen.)
    t.done.store(true, Ordering::Release);
}

/// `a`, then `b` where no other thread took it, on the pool's thread `me`.
///
/// # Safety
/// As `glo3_par_join`.
unsafe fn join_on(pool: &Pool, me: usize, adapt: Adapt, a: (*const u8, *const u8), b: (*const u8, *const u8)) {
    let job = JoinTask { runs: run_join, adapt, code: b.0, env: b.1, done: AtomicBool::new(false) };
    let task: Task = std::ptr::from_ref(&job).cast();
    // (Where the deque is full, `b` is run here after `a`.)
    let pushed = pool.deques[me].push(handed(task)).is_ok();
    if pushed {
        pool.given();
    }
    // SAFETY: as the caller says.
    unsafe { call_once(adapt, a.0, a.1) };
    if !pushed {
        // SAFETY: the callable as the program gave it.
        unsafe { call_once(adapt, b.0, b.1) };
        return;
    }
    loop {
        if job.done.load(Ordering::Acquire) {
            rt3::tsan_sync(false, task.cast());
            return;
        }
        match pool.deques[me].pop() {
            // (Not taken: run here, as if `a` had called it.)
            Some(t) if std::ptr::eq(t, task) => {
                // SAFETY: the callable as the program gave it.
                unsafe { call_once(adapt, b.0, b.1) };
                return;
            }
            // (Another's, below it: `b` was taken.)
            Some(t) => {
                // SAFETY: taken from a deque, once.
                unsafe { run(t) }
            }
            None => {
                pool.wait_until(Some(me), || job.done.load(Ordering::Acquire));
                rt3::tsan_sync(false, task.cast());
                return;
            }
        }
    }
}

/// A join asked for by a thread not the pool's: run on one of the pool's,
/// the asking thread waiting until it is done.
#[repr(C)]
struct ColdJoin {
    runs: Runs,
    adapt: Adapt,
    a: (*const u8, *const u8),
    b: (*const u8, *const u8),
    done: Mutex<bool>,
    finished: Condvar,
}

/// # Safety
/// `data` is a live `ColdJoin`, run once by a thread of the pool.
unsafe fn run_cold(data: *const u8) {
    // SAFETY: as the caller says.
    let c = unsafe { &*data.cast::<ColdJoin>() };
    let me = local().expect("a thread of the pool");
    // SAFETY: as `glo3_par_join`'s caller said.
    unsafe { join_on(pool(), me, c.adapt, c.a, c.b) };
    rt3::tsan_sync(true, data);
    let mut done = c.done.lock().unwrap_or_else(|e| e.into_inner());
    *done = true;
    c.finished.notify_all();
}

/// `a` and `b` (code and captures each) each called once, maybe at the
/// same moment (`par_join`): on the pool, the calling thread running `a`
/// where it is one of the pool's.
///
/// # Safety
/// `adapt` is the module's; the callables as the program gave them.
#[no_mangle]
pub unsafe extern "C" fn glo3_par_join(adapt: Adapt, ca: *const u8, ea: *const u8, cb: *const u8, eb: *const u8) {
    let pool = pool();
    if let Some(me) = local() {
        // SAFETY: as the caller says.
        return unsafe { join_on(pool, me, adapt, (ca, ea), (cb, eb)) };
    }
    let cold = ColdJoin { runs: run_cold, adapt, a: (ca, ea), b: (cb, eb), done: Mutex::new(false), finished: Condvar::new() };
    pool.push(std::ptr::from_ref(&cold).cast());
    let mut done = cold.done.lock().unwrap_or_else(|e| e.into_inner());
    while !*done {
        done = cold.finished.wait(done).unwrap_or_else(|e| e.into_inner());
    }
    drop(done);
    rt3::tsan_sync(false, std::ptr::from_ref(&cold).cast());
}

/// A task of a scope: its callable, and the scope's count of those not
/// done.
#[repr(C)]
struct ScopeTask {
    runs: Runs,
    scope: *const AtomicU64,
    adapt: Adapt,
    code: *const u8,
    env: *const u8,
}

/// # Safety
/// `data` is a `ScopeTask` `glo3_par_spawn` made, run once.
unsafe fn run_scoped(data: *const u8) {
    // SAFETY: as the caller says.
    let t = unsafe { Box::from_raw(data.cast_mut().cast::<ScopeTask>()) };
    // SAFETY: the callable as the program gave it.
    unsafe { call_once(t.adapt, t.code, t.env) };
    rt3::tsan_sync(true, t.scope.cast());
    // SAFETY: the scope is waited for until its count is none (the scope
    // may be gone once this is seen).
    unsafe { (*t.scope).fetch_sub(1, Ordering::Release) };
}

/// A callable the scope at `scope` (two words, the first its count of
/// tasks not done) calls once by when it is waited for (`par_scope_spawn`).
///
/// # Safety
/// `scope` is live, at a multiple of 8, until waited for; `adapt` is the
/// module's, the callable as the program gave it.
#[no_mangle]
pub unsafe extern "C" fn glo3_par_spawn(scope: *const u8, adapt: Adapt, code: *const u8, env: *const u8) {
    let count = scope.cast::<AtomicU64>();
    // SAFETY: as the caller says.
    unsafe { (*count).fetch_add(1, Ordering::Relaxed) };
    let t = Box::into_raw(Box::new(ScopeTask { runs: run_scoped, scope: count, adapt, code, env }));
    pool().push(t.cast_const().cast());
}

/// Until every task of the scope at `scope` is done (`par_scope_wait`), the
/// calling thread runs tasks, of the scope's or others.
///
/// # Safety
/// As `glo3_par_spawn`.
#[no_mangle]
pub unsafe extern "C" fn glo3_par_wait(scope: *const u8) {
    let count = scope.cast::<AtomicU64>();
    // SAFETY: as the caller says.
    let done = || unsafe { (*count).load(Ordering::Acquire) } == 0;
    if !done() {
        pool().wait_until(local(), done);
    }
    rt3::tsan_sync(false, scope);
}

// ---------------------------------------------------------------- the VM's atomics

/// Rust's ordering of ordering `o` (`Glorious.MemOp.atomic`) as an access
/// of kind `kind` may have it, the strongest it may of what it is asked: a
/// load (0) and a failed exchange (7) do not release, a store (1) does not
/// acquire (as `Native.ordName`).
fn order(kind: u64, o: i128) -> Ordering {
    match (kind, o) {
        (0 | 7, 2) | (1, 1) | (_, 0) => Ordering::Relaxed,
        (0 | 7, 3) | (_, 1) => Ordering::Acquire,
        (1, 3) | (_, 2) => Ordering::Release,
        (_, 3) => Ordering::AcqRel,
        _ => Ordering::SeqCst,
    }
}

/// The atomic accesses of words of one width: `op`'s operation (`atomic_rmw`'s),
/// `x` and `y` the values given (`atomic_cmpxchg`'s expected and new), `o1`
/// and `o2` the orderings; what was there, its bits; none of an operation
/// there is none of.
macro_rules! word_ops {
    ($name:ident, $u:ty, $i:ty, $au:ty, $ai:ty) => {
        /// # Safety
        /// `at` is a live word of the width, at a multiple of it.
        unsafe fn $name(at: usize, k: u64, op: i128, x: u64, y: u64, o1: i128, o2: i128) -> Option<u64> {
            // SAFETY: as the caller says.
            let (a, s) = unsafe { (<$au>::from_ptr(at as *mut $u), <$ai>::from_ptr(at as *mut $i)) };
            let (x, y) = (x as $u, y as $u);
            Some(match k {
                0 => a.load(order(0, o1)) as u64,
                1 => {
                    a.store(x, order(1, o1));
                    0
                }
                2 => {
                    let o = order(2, o1);
                    (match op {
                        0 => a.swap(x, o),
                        1 => a.fetch_add(x, o),
                        2 => a.fetch_sub(x, o),
                        3 => a.fetch_and(x, o),
                        4 => a.fetch_or(x, o),
                        5 => a.fetch_xor(x, o),
                        6 => s.fetch_max(x as $i, o) as $u,
                        7 => s.fetch_min(x as $i, o) as $u,
                        8 => a.fetch_max(x, o),
                        9 => a.fetch_min(x, o),
                        _ => return None,
                    }) as u64
                }
                3 => match a.compare_exchange(x, y, order(3, o1), order(7, o2)) {
                    Ok(v) | Err(v) => v as u64,
                },
                _ => return None,
            })
        }
    };
}
word_ops!(word8, u8, i8, std::sync::atomic::AtomicU8, std::sync::atomic::AtomicI8);
word_ops!(word16, u16, i16, std::sync::atomic::AtomicU16, std::sync::atomic::AtomicI16);
word_ops!(word32, u32, i32, std::sync::atomic::AtomicU32, std::sync::atomic::AtomicI32);
word_ops!(word64, u64, i64, std::sync::atomic::AtomicU64, std::sync::atomic::AtomicI64);

/// The whole number an atomic's operand is: a raw pointer's, its address.
fn int_of(v: &Value) -> Step<i128> {
    match v {
        Value::Int(n) => Ok(*n),
        Value::Data(d) => match d.fields.as_slice() {
            [Value::Int(n)] => Ok(*n),
            _ => wrong(),
        },
        _ => wrong(),
    }
}

/// Atomic access `k` (`Glorious.MemOp.atomicL`) of a value laid out as `l`
/// in memory by address, as the machines have it: on its word, with Rust's
/// atomics, so that machines on several threads see each other's.
pub(crate) fn atomic(k: u64, l: &Lay, args: &[Value]) -> Step<Value> {
    // (The fence, and the futex's, of no value laid out.)
    match (k, args) {
        (4, [o]) => {
            let o = int_of(o)?;
            if o != 0 {
                std::sync::atomic::fence(order(4, o));
            }
            return Ok(unit());
        }
        (5, [p, expected, timeout]) => {
            let at = usize::try_from(int_of(p)?).map_err(|_| Stop::Wrong)?;
            if !at.is_multiple_of(4) {
                return wrong();
            }
            live(at, 4)?;
            // SAFETY: a live `u32` at a multiple of 4, as the program says.
            return Ok(Value::Int(i128::from(unsafe { park_wait(at, int_of(expected)? as u32, int_of(timeout)?) })));
        }
        (6, [p, n]) => {
            let at = usize::try_from(int_of(p)?).map_err(|_| Stop::Wrong)?;
            return Ok(Value::Int(i128::from(park_wake(at, int_of(n)?))));
        }
        _ => {}
    }
    let (bytes, signed, tag) = match l {
        Lay::Int(n, s) => (*n, *s, None),
        // (A raw pointer: its one field, the address.)
        Lay::Fields(tag, fs) if fs.len() == 1 => (8, false, Some(*tag)),
        _ => return wrong(),
    };
    let (p, op, x, y, o1, o2) = match (k, args) {
        (0, [p, o]) => (p, 0, 0, 0, int_of(o)?, 0),
        (1, [p, v, o]) => (p, 0, int_of(v)?, 0, int_of(o)?, 0),
        (2, [op, p, v, o]) => (p, int_of(op)?, int_of(v)?, 0, int_of(o)?, 0),
        (3, [p, e, n, ok, fail]) => (p, 0, int_of(e)?, int_of(n)?, int_of(ok)?, int_of(fail)?),
        _ => return wrong(),
    };
    let at = usize::try_from(int_of(p)?).map_err(|_| Stop::Wrong)?;
    if !at.is_multiple_of(bytes) {
        return wrong();
    }
    live(at, bytes)?;
    let (x, y) = (x as u64, y as u64);
    // SAFETY: a live word of the width at a multiple of it, as the program
    // says (and as `live` finds where it can).
    let old = unsafe {
        match bytes {
            1 => word8(at, k, op, x, y, o1, o2),
            2 => word16(at, k, op, x, y, o1, o2),
            4 => word32(at, k, op, x, y, o1, o2),
            8 => word64(at, k, op, x, y, o1, o2),
            _ => None,
        }
    }
    .ok_or(Stop::Wrong)?;
    if k == 1 {
        return Ok(unit());
    }
    Ok(match tag {
        Some(tag) => data(tag, vec![Value::Int(i128::from(old))]),
        None => Value::Int(sized(u128::from(old), if signed { 8 * bytes as i128 } else { -(8 * bytes as i128) })),
    })
}

// ---------------------------------------------------------------- the VM's scopes

thread_local! {
    /// The tasks of each scope (`par_scope_spawn`) of the machine on this
    /// thread not yet called, by the scope's address, in the order given.
    static SCOPED: std::cell::RefCell<HashMap<usize, VecDeque<Value>>> = std::cell::RefCell::new(HashMap::new());
}

/// A task given to the scope at `scope`, to call when it is waited for.
pub(crate) fn scope_push(scope: usize, task: Value) {
    SCOPED.with(|s| s.borrow_mut().entry(scope).or_default().push_back(task));
}

/// The scope's first task not yet called, taken; none where there are no
/// more (the scope then forgotten).
pub(crate) fn scope_pop(scope: usize) -> Option<Value> {
    SCOPED.with(|s| {
        let mut s = s.borrow_mut();
        let next = s.get_mut(&scope).and_then(VecDeque::pop_front);
        if next.is_none() {
            s.remove(&scope);
        }
        next
    })
}
