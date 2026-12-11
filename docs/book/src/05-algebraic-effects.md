# Chapter 5: Algebraic Effects

In most systems languages, side effects are invisible to the type system — until you hit `async`, `#![no_std]`, or unit testing. Then suddenly every function signature fractures into sync vs. async duplicates, trait-object mocks (`Arc<dyn Clock>`), and conditional compilation flags.

Glorious replaces all of those with **algebraic effects and handlers**: a single, statically typed, zero-overhead mechanism for describing *what operations a computation needs* separately from *how the caller fulfills them*.

---

## Declaring an Effect

An `effect` declaration names a set of operations, their parameter types, their return types, and (optionally) their **resumption multiplicity**:

```glorious
// Tail-resumptive `[1, 1]` effect: handlers MUST resume exactly once.
// Linear values (`Use<[1, 1]>`) may safely be held across these operations!
effect Emit {
    [1, 1] line(text: String) -> ()
}

// General effect (no `[1, 1]`): handlers may resume once OR cancel early!
effect Yield<T> {
    yield(value: T) -> ()
}

// Diverging effect (`-> !`): handlers never resume.
effect Abort {
    fail(msg: String) -> !
}
```

Every effect operation is invoked like an ordinary function inside any function whose effect row includes that effect:

```glorious
fn emit_stub(name: &str) / {Emit} {
    line(str_cat(("define void @", name, "() {")));
    line(String::from("  ret void\n}"))
}
```

---

## Effect Rows: Pure, Concrete, and Polymorphic

Every function signature in Glorious has an effect row written after `/`:

| Syntax | Meaning |
|---|---|
| `fn add(a: i64, b: i64) -> i64` | Pure — shorthand for `/ {}` (no effects allowed) |
| `fn log_hi() / {Console}` | Performs `Console` (also writable as `/ Console` for a single effect) |
| `fn sync_file() / {FileRead, FileWrite, Clock}` | Performs a closed set of multiple effects |
| `fn twice<e: EffectRow>(f: fn() / \ + e) / \ + e` | Effect-polymorphic — works with *any* effect row `e` (including `{}`) |
| `fn collect<T, e: EffectRow>(body: fn() -> T / Emit \ + e) -> (T, Vec<String>) / \ + e` | Handles `Emit` while transparently forwarding any ambient effects `e` |

Look at that last signature. That is the magic of **effect row polymorphism**: `collect` strips `Emit` out of `body`'s row while letting `body` perform `Console`, `Clock`, `Net`, `LoopControl`, or any user effect untouched.

---

## Handling Effects with `handle`

A `handle expr { ... }` expression runs `expr`, intercepts every operation of the handled effect(s), and removes those effects from the resulting row.

### 1. Tail-Resumptive (`[1, 1]`) Handlers — Zero Allocation!

When an operation is marked `[1, 1]`, the handler clause computes the return value directly and **implicitly resumes** the caller — no explicit continuation variable `k` is needed:

```glorious
fn collect_lines<T, e: EffectRow>(body: fn() -> T / Emit + e) -> (T, Vec<String>) / e
where T: Use<[1, 1]> {
    let mut out = Vec::new();
    let result = handle body() {
        line(text) => {
            Vec::push(&mut out, text);
            ()
        }
    };
    (result, out)
}
```

**How does this compile?** Tail-resumptive handlers require **zero heap allocation, zero fiber stack switching, and zero continuation objects**. Stage 2 compiles `line(text)` into a direct function call (and inlines it aggressively when monomorphized). That is why `std::host::Console`, `Clock`, `Net`, `FileRead`, `FileWrite`, and `GpuMemoryBackend` all mark their operations `[1, 1]`.

### 2. General Handlers with Explicit Continuations (`k` and `cancel(k)`)

When an operation omits `[1, 1]` — like a lazy generator `Yield` — the handler receives the one-shot continuation `k` as its final parameter. Because `k` is **strictly linear** (`Use<[1, 1]>`), the handler must either resume it with `k(arg)` or explicitly discard it with `cancel(k)` (which runs all `defer` and `Drop` cleanups inside the suspended computation):

```glorious
effect Yield { yield(i64) }

fn count(i: i64, to: i64) -> () / {Yield} {
    if(i < to) {
        yield(i);
        tail count(i + 1, to)
    };
}

fn find_first<T, F, e: EffectRow>(
    generator: fn() -> T / Yield + e,
    wanted: F
) -> Option<i64> / e
where
    F: Fn<(i64,), Output = Bool, Effects = {}>,
    F: Returns
{
    handle generator() {
        _ => None,
        yield(value, k) =>
            if(wanted(value)) { cancel(k); Some(value) }
            else { k(()) }
    }
}
```

Look closely at the three pieces in `find_first`:
1. **`_ => None` (the return clause):** Transforms the final value returned by `generator()` if it finishes without being cancelled.
2. **`yield(value, k) => ...`:** Receives both the yielded value and the one-shot continuation `k`. Calling `cancel(k)` stops the generator early on the very first match without scanning to `1_000_000`; calling `k(())` resumes right after `yield(value)`.
3. **`F: Returns`:** Because `k` is a linear value held live across the call to `wanted(value)`, `F: Returns` tells the compiler `wanted` returns normally and cannot jump past `k` via a label.

### 3. Diverging (`-> !`) Effects: `LoopControl`

When an operation's return type is `!`, it never resumes, so the handler omits `k` completely. That is literally how `loop`, `break`, and `continue` work in `library/prelude/world.glorious`:

```glorious
effect LoopControl<B> {
    break(B) -> !,
    continue() -> !
}

fn loop<T, U, E: EffectRow>(body: fn() -> T / LoopControl<U> + E) -> U / E
where U: Use<[1, 1]> {
    handle body() {
        _ => tail loop(body),
        break(value) => value,
        continue() => tail loop(body)
    }
}
```

Nothing in the compiler has to special-case `break` or `continue` as separate syntax rules — they are just operations on `LoopControl<B>`!

---

## Testing Without Mocks or Trait Objects

In Rust or Go, making business logic testable means wrapping every clock, filesystem, or HTTP call in a trait, threading `<C: Clock, F: Fs>` or `Box<dyn Clock>` through 15 layers of structs, and maintaining mock implementations.

In Glorious, your production function simply declares the effects it uses:

```glorious
effect AppClock {
    [1, 1] now_ms() -> i64
}

effect AuditLog {
    [1, 1] record(entry: String) -> ()
}

fn place_order(sku: &str, qty: i64) -> i64 / {AppClock, AuditLog} {
    let ts = now_ms();
    record(str_cat(("t=", format(&ts), " sku=", sku, " qty=", format(&qty))));
    ts + qty
}
```

In production, wrap `main` with real OS handlers (such as `std::host::run_host`). In unit tests, wrap the exact same function with a 10-line deterministic in-memory handler — **zero trait objects, zero DI frameworks, zero runtime overhead**:

```glorious
fn test_place_order() -> (i64, Vec<String>) {
    let mut fake_time: i64 = 1000;
    let mut logs: Vec<String> = Vec::new();

    let res = handle (handle place_order("widget", 3) {
        now_ms() => {
            let t = fake_time;
            fake_time = fake_time + 50;
            t
        }
    }) {
        record(entry) => {
            Vec::push(&mut logs, entry);
            ()
        }
    };
    (res, logs)
}
```

This exact handler-swapping pattern scales all the way up the stack:
- `std::net` swaps between blocking OS sockets (`run_net`) and non-blocking `epoll` fibers (`run_reactor`).
- `std::task` swaps between synchronous execution (`run_inline`) and a multi-threaded work-stealing thread pool (`run_pool`).
- `std::alloc` swaps the active thread's allocator scope (`with_arena`, `with_bump`, `with_tracking_alloc`, `assert_no_leaks`) without adding allocator parameters to any function.
- `Yield<T>` + `gen { ... }` turns any effectful traversal directly into a `for(...)` loop source (Chapter 2).
- `std::soa` swaps between CUDA VRAM and a CPU simulator (`with_cpu_sim_vram`).
- `std::gpu_hostcall` forwards live GPU kernel `println`/`Clock`/`FS` straight into Glorious host effect handlers.

---

## Standard Host Effects (`std::host`)

When writing normal CLI or server applications, `library/std/host.glorious` provides fine-grained capability effects and the top-level `run_host` handler:

- `Console` (`write_stdout`, `write_stderr`, `read_stdin`, `write_line`, `write_value`)
- `FileRead`, `FileWrite`, `FileAppend`, `FileMetadata`, `FileList`, `FileChange`, `FileRename`, `FileHandle`
- `Process`, `ProcessArgs`, `ProcessEnvironment`, `ProcessEnvironmentList`, `ProcessEnvironmentChange`, `ChildProcess`
- `Clock`, `Sleep`, `Entropy`, `Net`, `Diagnostic`

Because `FileRead` and `FileWrite` are separate effects, a config loader typed `/ {FileRead}` is *statically proved* incapable of modifying files, spawning subprocesses, or opening network sockets.

---

## Common Pitfalls

1. **Forgetting `[1, 1]` when holding linear values.** If you hold a linear `Use<[1, 1]>` variable across an effect call and the compiler rejects it, check whether the effect operation is marked `[1, 1]`. Without `[1, 1]`, the handler might cancel the continuation and leak your linear value!
2. **One-shot continuations only.** Glorious continuations are linear (`Use<[1, 1]>`) and cannot be resumed twice (proven sound by `contUnique_no_contUsed` in `Glorious/Formal/Ownership.lean`). For backtracking search, emit solutions via a `[1, 1]` effect (like `examples/backtracking.glorious`) rather than cloning stacks.
3. **Forgetting `/ e` in higher-order helpers.** A higher-order function written `fn with_foo(f: fn() -> i64)` only accepts *pure* closures. Add `<e: EffectRow>` and `/ e` so callers can pass effectful closures too.

Run `book/examples/ch05_effects.glorious` to see tail-resumptive handlers, early-cancelling generators, and deterministic in-memory test handlers in action.

Next, Chapter 6 shows how this exact effect system eliminates `async`/`await` function coloring and drives both Linux `epoll` I/O and work-stealing CPU parallelism.
