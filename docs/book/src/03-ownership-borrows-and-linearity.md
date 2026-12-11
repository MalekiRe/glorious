# Chapter 3: Ownership, Borrows, and Linearity

Every systems programmer learns the hard way that **memory safety is only half of resource safety**.

In Rust, ownership is **affine**: a value may be used *at most once*. That prevents double-free and use-after-free, but it never prevents *forgetting* to finish a protocol. If a function opens a database transaction, starts a GPU shared-memory phase, spawns an async `Task<T>`, or holds an uninitialized `MaybeUninit<T>`, Rust lets you silently drop it on an early return. `Drop::drop(&mut self)` cannot return a `Result`, cannot require arguments (like a commit proof or allocator handle), and cannot perform async/effectful I/O. Even `#[must_use]` is just an ignorable warning, and Rust's `std::mem::forget` is a *safe* function that skips destructors altogether.

Glorious finishes ownership with **quantitative multiplicities**.

---

## The Three Multiplicities: `Use<[l, u]>`

Every type in Glorious belongs to a usage multiplicity class `Use<[min, max]>` checked statically by the compiler's use-checker (`compiler/front/uses/`) and proved sound over Glorious Core IR in Lean 4 (`Glorious/Formal/Ownership.lean`):

| Multiplicity | Name | Copies? | Implicit Drop? | Typical Examples |
|---|---|---|---|---|
| `Use<[0, *]>` | Unrestricted (Copy) | Unlimited | Yes | `i64`, `f32`, `Bool`, `Point`, `F32x4`, `Ptr<T>`, `GpuSlice<T>` |
| `Use<[0, 1]>` | Affine (Droppable) | No (move only) | Yes (runs `Drop`) | `String`, `Vec<T>`, `SoaVec<T>`, `TcpStream`, default structs |
| `Use<[1, 1]>` | **Linear** | **No** | **Forbidden!** | `TxToken`, `Task<T>`, `GpuSoa<T>`, `BlockToken<P>`, `SmemView<T, S>`, `GpuArena`, `MaybeUninit<T>`, `LockedBuffer` |

Read the bounds literally:
- Lower bound `0` means the value **may be discarded** without being explicitly consumed.
- Lower bound `1` means the value **must be consumed at least once** on every control-flow path.
- Upper bound `1` means the value **may be used at most once** (no implicit copies).
- Upper bound `*` means the value **may be copied any number of times**.

### Declaring Multiplicity on Your Own Types

By default, a `struct` or `enum` is affine (`Use<[0, 1]>`). You opt into unrestricted copying or strict linearity with a one-line `impl`:

```glorious
// Unrestricted (copyable POD):
struct Vec2 { x: f32, y: f32 }
impl Use<[0, *]> for Vec2 {}

// Strictly linear (must be explicitly consumed on every path):
struct TxToken { id: usize }
impl Use<[1, 1]> for TxToken {}
```

A composite type inherits the strictest bounds of its fields: a struct containing a linear field is automatically linear (and cannot opt into `Use<[0, *]>` or `Use<[0, 1]>`).

---

## Leak-Proof Protocols with `Use<[1, 1]>`

Consider a banking transaction API. Keep the fields of `TxToken` private to its module so callers cannot forge or destructure it — the *only* way to consume a `TxToken` is to pass it to `commit` or `rollback`:

```glorious
mod ledger {
    pub struct TxToken { id: usize }
    impl Use<[1, 1]> for TxToken {}

    pub fn begin(id: usize) -> TxToken {
        TxToken { id: id }
    }

    pub fn commit(tx: TxToken) -> Result<usize, &str> {
        let TxToken { id } = tx;
        Ok(id)
    }

    pub fn rollback(tx: TxToken) -> usize {
        let TxToken { id } = tx;
        id
    }
}
```

Now look at what happens when a caller writes a multi-branch transfer sharing the linear `tx` across mutually exclusive `if` / `or` / `else` branches:

```glorious
fn transfer(id: usize, amount: i64) -> Result<usize, &str> {
    let tx = ledger::begin(id);

    // Every mutually exclusive branch MUST consume `tx` exactly once.
    // Omit `ledger::rollback(tx)` in any branch and compilation FAILS with:
    // error[E0301]: linear value `tx` is not used on every path
    if(amount <= 0) {
        let _ = ledger::rollback(tx);
        Err("non-positive amount")
    } or {
        if(amount > 10_000) {
            let _ = ledger::rollback(tx);
            Err("limit exceeded")
        }
    } else {
        ledger::commit(tx)
    }
}
```

Trace every path through `transfer`:
1. `amount <= 0` → `tx` is consumed by `ledger::rollback(tx)`.
2. `amount > 10_000` → `tx` is consumed by `ledger::rollback(tx)`.
3. Normal path → `tx` is consumed by `ledger::commit(tx)`.

If you delete *either* `rollback(tx)` call, the compiler rejects the function at compile time. If you try to call `commit(tx)` *twice*, the compiler rejects it with `E0300` showing both move sites. And notice why we used `if` / `or` / `else` rather than sequential `when(cond) { rollback(tx); ... }` statements: because `when` takes an ordinary closure whose body might not diverge, the compiler uses `if`/`or`/`else`'s branded environment (`Environment<'e>`) to prove the branches are strictly mutually exclusive!

### Why `std::mem::forget` Is `unsafe` in Glorious

In Rust, `std::mem::forget` is safe because leaking memory does not violate affine safety — which also makes true linear types impossible in safe Rust (any safe function could swallow a linear value into `mem::forget` or an `Rc` cycle).

In Glorious, `std::mem::forget` is **strictly `unsafe`** (`pub unsafe fn forget<T>(val: T) where T: Use<[1, 1]>`), and `std::mem::MaybeUninit<T>` is itself **`Use<[1, 1]>`**. Safe code can never silently drop a linear obligation.

---

## Borrows, Lifetimes, and Mutable References

Glorious provides shared (`&T`) and exclusive mutable (`&mut T`) borrows with the classic aliasing-XOR-mutability rule:

- Any number of shared `&T` borrows may coexist while the owner is frozen.
- At most one `&mut T` borrow may be active, and no other reads or writes to the referent may overlap it.
- Borrows are checked for region liveness so references never outlive their target (`Glorious/Formal/Borrows.lean` proves `cellsLive_no_deadCell` and `exclusive_borrow_safety`).

Crucially, **borrowing a linear value does NOT consume it**:

```glorious
fn inspect_tx(tx: &TxToken) -> usize {
    // Reading through `&TxToken` leaves ownership with the caller
    ledger::tx_id(tx)
}

fn audited_transfer(id: usize) -> Result<usize, &str> / {Console} {
    let tx = ledger::begin(id);
    let tid = inspect_tx(&tx); // borrow, does not consume `tx`
    say(str_cat(("auditing tx #", format(&tid))));
    ledger::commit(tx)         // `tx` is still live and MUST be consumed here
}
```

You can borrow a linear value as many times as you like — mutably or immutably — as long as all borrows end before the single consuming move.

### Explicit Lifetime Annotations

Just like Rust, lifetimes are elided in common signatures and written explicitly (`'a`) when relating borrowed inputs to a borrowed output:

```glorious
fn longer<'a>(a: &'a str, b: &'a str) -> &'a str {
    if(a.len() >= b.len()) { a } else { b }
}
```

---

## Linear-Polymorphic Generics (`where T: Use<[1, 1]>`)

Here is a subtle rule that trips up newcomers if they don't know it upfront:

> **Default generic bound rule:** An unconstrained type parameter `fn foo<T>(x: T)` defaults to **affine (`Use<[0, 1]>`)**, meaning `foo` is allowed to drop `x` — and therefore callers **cannot** pass a linear `Use<[1, 1]>` value into `foo`!

To accept linear values in a generic function, add `where T: Use<[1, 1]>`:

```glorious
// Works for Copy (`Use<[0, *]>`), Affine (`Use<[0, 1]>`), AND Linear (`Use<[1, 1]>`)!
fn swap_pair<A, B>(pair: (A, B)) -> (B, A)
where A: Use<[1, 1]>, B: Use<[1, 1]> {
    let (a, b) = pair;
    (b, a)
}
```

Wait — why does `where T: Use<[1, 1]>` accept *all three* multiplicities?

Think of it as a **subtyping lattice on caller obligations vs. callee permissions**:
- `Use<[0, *]>` is the *most permissive* for the callee (callee can copy or drop `T`), so only `Copy` types satisfy it.
- `Use<[0, 1]>` lets the callee drop `T` (but not copy it), so `Copy` and `Affine` types satisfy it.
- `Use<[1, 1]>` is the *strictest* for the callee (callee promises to use `T` **exactly once**, neither copying nor dropping it), so **every type in the language** — `Copy`, `Affine`, *and* `Linear` — safely satisfies `where T: Use<[1, 1]>`!

That is why prelude primitives like `match`, `if`, `else`, `and`, `or`, `not`, `return`, `break_at`, `print`, and `std::hint::black_box` all carry `where T: Use<[1, 1]>`: they promise never to duplicate or silently discard your value, so they work uniformly on linear tokens too.

---

## `Drop`, `defer`, and Linear Values Across Effects

### `Drop` for Affine Types

Affine (`Use<[0, 1]>`) types like `Vec<T>`, `String`, `SoaVec<T>`, `Epoll`, and `TcpStream` implement `Drop` for automatic deterministic cleanup at scope exit:

```glorious
impl Drop for TempGuard {
    fn drop(self: &mut TempGuard) {
        // deterministic cleanup
    }
}
```

A `Use<[1, 1]>` type does **not** rely on `Drop` — its whole point is that cleanup is an *explicit, typed, possibly effectful or fallible* function call (`commit`, `rollback`, `free`, `join`, `finish_block`).

### Scoped `defer`

Glorious also supports `defer expr;` for running pure (`{}`) cleanup statements when the enclosing block exits (including on early `return` or `break_at`):

```glorious
fn work_with_scratch() {
    let arena = GpuArena::new_cpu_backed(4096u32);
    defer arena.free();
    // ... use arena ...
}
```

### Holding Linear Values Across Algebraic Effects

What happens if you hold a linear `TxToken` across an effect operation like `say("processing")`?

If a handler could **abort** the continuation without resuming it, `tx` would leak! If a handler could resume the continuation **twice**, `tx` would be committed twice!

Glorious solves this cleanly in the type system: effect operations declare their resumption multiplicity, such as `[1, 1]`:

```glorious
pub effect Console {
    [1, 1] write_line(text: String)
}
```

Because `Console::write_line` is marked `[1, 1]`, the compiler statically guarantees that every handler resumes it **exactly once** — so you can freely hold linear values (`TxToken`, `Task<T>`, `GpuSoa<T>`) across `say(...)`, `Clock`, `Net`, `FileRead`, and `AsyncIo` calls! Conversely, an effect without `[1, 1]` (like `LoopControl::break` or an early-stopping generator `Yield`) prevents holding unconsumed linear values across the effect unless they are consumed before aborting.

---

## Effect-Scoped Custom Allocators (`std::alloc`)

In Zig, custom allocators force you to thread an `allocator: std.mem.Allocator` parameter through every function signature. In Rust, `Allocator` is still nightly and splits `Vec<T>` from `Vec<T, A>`.

Glorious solves custom allocation with **scoped allocators (`std::alloc`) + quantitative anti-escape safety**:

- **Zero extra function parameters:** Existing functions that allocate `Vec`, `String`, `Box`, or `HashMap` automatically route through whichever allocator scope is active on the current thread.
- **Compile-time anti-escape safety (`where R: Use<[0, *]>`):** `with_arena(bytes) { ... }` and `with_bump(buf) { ... }` constrain their return type `R` to `Use<[0, *]>` (Copy scalar/POD values). Attempting to return a heap-owning `String`, `Vec<T>`, `Box<T>`, or struct containing one out of an arena or stack bump is rejected at compile time (`Error[E0300]`) — making dangling arena pointers statically impossible!

```glorious
use std::alloc::{with_arena, with_bump, with_tracking_alloc, assert_no_leaks};

// 1. Scoped arena: fast bulk bump allocation, freed in one shot at scope exit
let (total, stats) = with_tracking_alloc {
    with_arena(65536usize) {
        let mut s = String::new();
        for(0..100) { _ => s += "item," };
        s.len() as i64 // Copy `i64` is safe; returning `s: String` is a compile error!
    }
};

// 2. Stack bump allocator: ZERO heap syscalls inside `with_bump`
let mut scratch: [u8; 4096] = [0u8; 4096];
let sum = with_bump(scratch.as_mut_slice()) {
    let mut v: Vec<i64> = Vec::new();
    for(0i64..16i64) { i => Vec::push(&mut v, i * i) };
    v[15]
};

// 3. Leak detection gate for tests & invariants (aborts with exact leak report if live_bytes > 0)
let n = assert_no_leaks {
    let mut s = String::from("zero leaks");
    s.len() as i64
};
```

`with_tracking_alloc` (which *does* permit returning heap-allocated `String`/`Vec` since it wraps the system allocator) returns `(result, AllocStats { alloc_count, free_count, bytes_allocated, bytes_freed, live_bytes, live_allocs, peak_bytes })`.

Check out `docs/book/examples/ch03_linear_tx.glorious` for linear transactions and `docs/book/examples/ch03_scoped_allocators.glorious` for runnable `with_arena`, `with_bump`, `with_tracking_alloc`, and `assert_no_leaks` examples.

---

## Where Linear Types Shine Across Glorious

Throughout this book, you will see `Use<[1, 1]>` eliminate entire classes of bugs that other languages only catch at runtime (or never):

- **Chapter 6:** `std::task::Task<T>` — you can never fire-and-forget a spawned task; every `Task<T>` must be `join`ed or `cancel_task`ed.
- **Chapter 8:** `std::mem::MaybeUninit<T>` — you can never drop uninitialized storage without calling `assume_init`, `assume_init_drop`, or `discard_uninit`.
- **Chapter 10:** `std::soa::GpuSoa<T>` — VRAM allocations cannot leak on error paths.
- **Chapter 11:** `std::gpu::BlockToken<P>` and `SmemView<T, Dirty/Ready>` — GPU barrier deadlocks and unsynchronized shared-memory reads become compile errors.
- **Chapter 12:** `GpuArena`, `GpuSlab`, `HostcallServer` — host-managed GPU memory and pinned hostcall rings cannot leak.
- **Chapter 15:** `std::android::LockedBuffer` and `Asset` — locked framebuffers must be `window_unlock_and_post`ed and Android assets must be `asset_close`d.

Check out `book/examples/ch03_linear_tx.glorious` for a complete runnable transaction and linear-polymorphism example.

> **Coming from Rust?**
> Think of `Use<[0, *]>` as `Copy`, `Use<[0, 1]>` as owned non-`Copy` (default), and `Use<[1, 1]>` as the "must-consume" bound Rust has always wanted. Remember the polarity when writing generics: `where T: Use<[1, 1]>` is the *most general* bound (accepts everything), while `where T: Use<[0, *]>` is the *most restrictive* (only `Copy` types).

Next, Chapter 4 covers traits, associated types, generics, and first-class variadic `Spread` tuples.
