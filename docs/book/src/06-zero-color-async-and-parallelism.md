# Chapter 6: Zero-Color Async and Parallelism

In Rust, adding `.await` to one helper function forces `async fn` onto its caller, its caller's caller, and every trait in between — bringing `Pin<&mut Self>`, `Send + 'static` future bounds, and an entire split ecosystem of sync vs. async crates along for the ride.

In Glorious, **there is no `async` keyword and no `Pin`**. Concurrency and parallelism are ordinary algebraic effects:

- **I/O concurrency (`std::reactor` + `std::net`):** A Linux `epoll` + `timerfd` + `eventfd` event loop runs effectful fibers over non-blocking sockets — using the **exact same `std::net` functions** that run synchronously under `run_net`.
- **CPU parallelism (`std::task`):** Linear `Task<T>` handles (`Use<[1, 1]>`) and the `Spawn<T>` / `TaskControl<T>` effects run either inline (`run_inline`) or across a real OS work-stealing thread pool (`run_pool`).

---

## Zero-Color Networking: Same Code, Sync or `epoll` Async

Look at a standard TCP echo/ping helper written with `std::net`:

```glorious
use std::net::{TcpListener, TcpStream, SocketAddr, run_net};

fn read_greeting(stream: &mut TcpStream) -> Result<String, IoError> / {Net} {
    stream.read_to_string()
}
```

Notice the signature: `/ {Net}`. It does **not** say `async fn`, it does **not** return `impl Future`, and it works identically under two different handlers:

1. **Synchronous blocking mode:** Wrap the call in `std::net::run_net { ... }` (or `std::host::run_host { ... }`). Every `Net` operation executes a direct blocking OS socket syscall.
2. **Non-blocking `epoll` concurrent mode:** Wrap the call in `std::reactor::run_reactor { ... }`. Internally, `run_reactor` installs `run_net_nonblocking` to translate `Net` operations into `NetWait` / `Reactor::wait_fd` suspensions on an `epoll` instance!

When `stream.read(...)` hits `EAGAIN` / `EWOULDBLOCK`, the fiber suspends its continuation with the reactor, `epoll_wait` parks until the kernel signals `EPOLLIN`, and the reactor resumes the fiber right where it paused — with local variables, borrows, and linear resources intact on its stack.

---

## Inside `std::reactor`

`library/std/reactor.glorious` exposes both clean RAII OS primitives (`Epoll`, `EventFd`, `TimerFd`, all implementing `Drop` to close their file descriptors) and three high-level effects:

```glorious
pub effect AsyncSleep {
    [1, 1] sleep_ms(ms: u64) -> ()
}

pub effect AsyncIo {
    [1, 1] async_wait_readable(fd: i32) -> Result<u32, IoError>
    [1, 1] async_wait_writable(fd: i32) -> Result<u32, IoError>
    [1, 1] tcp_listen(addr: SocketAddr, backlog: i32) -> Result<i32, IoError>
    [1, 1] tcp_accept(fd: i32) -> Result<(i32, SocketAddr), IoError>
    [1, 1] tcp_connect(addr: SocketAddr) -> Result<i32, IoError>
    [1, 1] tcp_read(fd: i32, most: usize) -> Result<Vec<u8>, IoError>
    [1, 1] tcp_write(fd: i32, bytes: Vec<u8>) -> Result<usize, IoError>
    [1, 1] tcp_write_all(fd: i32, bytes: Vec<u8>) -> Result<(), IoError>
    [1, 1] tcp_close(fd: i32) -> Result<(), IoError>
    [1, 1] tcp_local_addr(fd: i32) -> Result<SocketAddr, IoError>
}

pub effect Reactor {
    [1, 1] wait_fd(fd: i32, events: u32) -> u32
    [1, 1] sleep_until_ns(deadline_ns: i64) -> ()
    [1, 1] reactor_yield() -> ()
    [1, 1] spawn_fiber(
        work: fn() -> () / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console}
    ) -> ()
}
```

### Structured Single-Threaded Concurrency: `run_reactor`

`run_reactor` drives a single-threaded `epoll` + `timerfd` + `eventfd` event loop and **enforces structured concurrency**: it does not return until both the root fiber *and* every child spawned via `spawn_fiber` have completed.

```glorious
use std::reactor::{run_reactor, spawn_fiber, sleep_ms, reactor_yield};

fn demo_fibers() / {Console} {
    run_reactor(fn() {
        spawn_fiber(fn() {
            sleep_ms(20u64);
            println("worker A done")
        });
        spawn_fiber(fn() {
            sleep_ms(10u64);
            println("worker B done")
        });
        reactor_yield();
        println("root fiber yielded")
    })
}
```

Here, worker B wakes on `timerfd` after 10 ms, worker A wakes after 20 ms, and `run_reactor` exits cleanly only after both children finish — with zero thread-spawning overhead for thousands of concurrent connections.

### Ergonomic Postfix `.await` on Linear `Task<T>` (Zero `async fn` Coloring)

You don't need `async fn` or `Pin` to write ergonomic concurrent code — `std::task` provides `spawn_task { ... }`, `join2`, `select_first`, and **postfix `.await`** on linear `Task<T>` handles:

```glorious
use std::task::{Task, spawn_task, join2, select_first};
use std::reactor::{Reactor, AsyncSleep, AsyncIo, sleep_ms, run_reactor};

fn fetch(n: i64) -> Task<i64> / {Reactor} {
    spawn_task { sleep_ms(10u64); n * 10 }
}

// Run two 80ms tasks concurrently in ~80ms, then await both:
let (va, vb) = run_reactor(fn() -> (i64, i64) / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
    let a = spawn_task { sleep_ms(80u64); 11 };
    let b = spawn_task { sleep_ms(80u64); 22 };
    (a.await, b.await)
});

// Or race two tasks (loser is cancelled cleanly):
let winner = select_first(fetch(1), fetch(2));
```

Because `Task<T>` is `Use<[1, 1]>`, every spawned task must be consumed by `.await`, `join2`, `select_first`, `join`, or `cancel_task` — orphaned background tasks are statically impossible.

### Scaling Across Cores: `run_async_tasks` and `run_reactor_pool`

When you have a batch of independent async tasks:
- `run_async_tasks(tasks)` runs all tasks concurrently on one `epoll` reactor and returns `Vec<T>` in submission order.
- `run_reactor_pool(n_workers, tasks)` shards the tasks across `n_workers` independent thread-per-core OS reactor threads (each with its own `epoll`/`timerfd`) and gathers results in order.

---

## Leak-Proof CPU Parallelism with `std::task`

For CPU-bound parallelism, `library/std/task.glorious` defines a **strictly linear** task handle:

```glorious
pub struct Task<T> { inner: TaskInner<T> }
impl Use<[1, 1]> for Task {}
```

Because `Task<T>` is `Use<[1, 1]>`, **you cannot fire-and-forget a background task**. Every `Task<T>` returned by `spawn(...)` *must* be consumed on every control-flow path by either `join(task)` or `cancel_task(task)`:

```glorious
pub effect Spawn<T> {
    [1, 1] spawn(work: fn() -> T / {}) -> Task<T>
}

pub effect TaskControl<T> {
    [1, 1] join(task: Task<T>) -> Result<T, TaskError>,
    [1, 1] cancel_task(task: Task<T>) -> CancelOutcome<T>
}
```

Look at the two executors for the **exact same** code:

```glorious
use std::task::{Task, Spawn, TaskControl, spawn, join, cancel_task, run_inline, run_pool};

fn fib(n: i64) -> i64 {
    if(n <= 1) { n } else { fib(n - 1) + fib(n - 2) }
}

fn compute_parallel() -> i64 / {Spawn<i64>, TaskControl<i64>} {
    let t1 = spawn(fn() { fib(28) });
    let t2 = spawn(fn() { fib(29) });
    let t3 = spawn(fn() { fib(27) });
    let t4 = spawn(fn() { fib(26) });

    // Every linear Task<i64> MUST be joined or cancelled:
    let r1 = join(t1) else { _ => 0 };
    let r2 = join(t2) else { _ => 0 };
    let r3 = join(t3) else { _ => 0 };
    let r4 = join(t4) else { _ => 0 };
    r1 + r2 + r3 + r4
}

fn main() / {Console} {
    // 1. Run deterministically inline (0 threads — great for tests/debugging):
    let seq = run_inline(fn() { compute_parallel() });

    // 2. Run the EXACT SAME function on a 4-thread work-stealing pool:
    let par = run_pool(4usize, fn() { compute_parallel() });

    println("seq=" + format(&seq) + " par=" + format(&par))
}
```

### How `run_pool` Works Under the Hood

`std::task::run_pool(n_workers, body)` is a real OS-backed work-stealing scheduler written in pure Glorious:
- Each worker thread owns a local deque with **LIFO local pop** (cache locality) and **FIFO stealing** from peer workers when idle.
- `join(task)` and `cancel_task(task)` park on Linux `eventfd` notifications (zero busy-spinning) while helping drain work.
- On 4 cores, CPU-bound workloads achieve **~3.96×** scaling while guaranteeing clean worker shutdown before `run_pool` returns.
- `run_async(body)` is a shorthand for `run_pool(4usize, body)`.

### Cancellation Is Explicit and Linear

If an early check fails while a `Task<T>` is still live, the compiler forces you to resolve it before returning:

```glorious
fn compute_or_abort(abort_early: Bool) -> i64 / {Spawn<i64>, TaskControl<i64>} {
    let t = spawn(fn() { fib(25) });
    if(abort_early) {
        let outcome = cancel_task(t);
        let v = match(outcome) {
            CancelOutcome::Cancelled => -1,
            CancelOutcome::Completed(n) => n,
        };
        return(v, @compute_or_abort)
    };
    join(t) else { _ => -2 }
}
```

Notice `CancelOutcome<T>`: if the worker hadn't started `t` yet, it returns `Cancelled`; if the worker already finished it, you don't lose the result — you receive `Completed(n)`.

---

## Choosing Between `std::reactor`, `std::task`, and `std::thread`

| Workload | Tool | Why |
|---|---|---|
| High-concurrency sockets, timers, HTTP/TCP servers | `std::reactor` (`run_reactor` / `run_reactor_pool`) + `std::net` | Single-threaded or thread-per-core `epoll` + `timerfd`; handles thousands of fibers cleanly |
| Parallel CPU divide-and-conquer, batch compute | `std::task` (`run_pool` + linear `Task<T>`) | Work-stealing OS pool; leak-proof `join`/`cancel_task`; swappable with `run_inline` |
| Cooperative single-threaded coroutines | `std::task::round_robin` + `yield_now` | Deterministic interleaving via `Yield<(), ()>` |
| Dedicated long-lived OS threads | `std::thread` | Direct POSIX thread control when you explicitly need OS thread affinity |

---

## Common Pitfalls

1. **Forgetting to consume `Task<T>` on an error path.** Because `Task<T>` is `Use<[1, 1]>`, calling `return(..., @fn)` while a `Task` is still live is a compile error (`E0301`). Call `cancel_task(t)` or `join(t)` before returning.
2. **Spawning effectful closures into `std::task::spawn`.** Notice `spawn(work: fn() -> T / {})` takes a *pure* work closure so tasks can execute safely across worker threads without unsynchronized ambient effects. For I/O-performing concurrent fibers, use `std::reactor::spawn_fiber` instead.
3. **Blocking syscalls inside `run_reactor`.** Always use `std::net` (which goes through the `Net` effect and becomes non-blocking automatically under `run_reactor`) or `AsyncIo`/`AsyncSleep` rather than raw blocking C `read()`/`sleep()` calls.

> **Coming from Rust?**
> Compare `run_inline(fn() { compute_parallel() })` vs. `run_pool(4, fn() { compute_parallel() })`, and `run_net(fn() { ... })` vs. `run_reactor(fn() { ... })`. You never duplicate a single function into sync and `async` variants, `Tokio::spawn`'s silent orphan-task leaks are statically impossible on `Task<T>`, and `Pin` does not exist.

Run `book/examples/ch06_async_pool.glorious` to see the exact same `Spawn<T>`/`TaskControl<T>` computation execute identically under `run_inline` and multi-threaded `run_pool`, plus linear `cancel_task` handling.

That completes **Part II**. In **Part III**, we move to compile-time metaprogramming, reflection, unsafe intrinsics, and zero-boilerplate C interop.
