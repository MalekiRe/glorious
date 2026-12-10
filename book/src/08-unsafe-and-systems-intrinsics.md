# Chapter 8: Unsafe and Systems Intrinsics

High-level safety abstractions — allocators, lock-free queues, `SoaVec<T>`, `Epoll`, GPU slabs, and C FFI — all have to be *implemented* in something. Glorious exposes the full metal underneath via explicit `unsafe` blocks and five surgical standard library modules: `std::atomic`, `std::ptr`, `std::mem`, `std::hint`, and `std::bits`.

---

## The `unsafe` Boundary

Like Rust, `unsafe` in Glorious does **not** disable the type checker, borrow checker, effect checker, or linearity checker. Instead, an `unsafe { ... }` block (or `unsafe fn`) grants access to five explicitly dangerous superpowers:

1. Dereferencing or reading/writing raw pointers (`std::ptr::read`, `write`, `volatile_read`, `read_unaligned`, `copy_nonoverlapping`).
2. Calling `extern "C"` foreign functions (Chapter 9).
3. Calling `unsafe fn`s (such as `std::mem::forget`, `assume_init`, `transmute_copy`, unchecked GPU intrinsics, or `reflect::describe_unchecked`).
4. Mutating through interior-mutable raw cells (`UnsafeCell`).
5. Asserting unchecked optimizer invariants (`std::hint::assume`, `unreachable_unchecked`).

Keep `unsafe` blocks tiny, document the safety invariant right above them, and wrap them in safe (often linear `Use<[1, 1]>`) abstractions so callers cannot misuse them.

---

## `std::atomic`: Hardware Atomics and Memory Orderings

`library/std/atomic.glorious` provides hardware lock-free atomic types backed by `UnsafeCell` and standard C++11/LLVM memory orderings:

```glorious
use std::atomic::{
    Ordering, AtomicUsize, AtomicU64, AtomicI64, AtomicU32, AtomicI32, AtomicBool,
    fence, compiler_fence
};
```

The five memory orderings are `Ordering::Relaxed`, `Acquire`, `Release`, `AcqRel`, and `SeqCst`.

Every atomic integer type (`AtomicI32`, `AtomicI64`, `AtomicU32`, `AtomicU64`, `AtomicUsize`) supports:
- `new(v)`, `into_inner(self)`, `as_ptr(&self)`
- `load(&self, ord)`, `store(&self, v, ord)`, `swap(&self, v, ord)`
- `compare_exchange(&self, current, new, success, failure) -> Result<T, T>`
- `compare_exchange_weak(&self, current, new, success, failure) -> Result<T, T>`
- `fetch_add`, `fetch_sub`, `fetch_and`, `fetch_or`, `fetch_xor`, `fetch_max`, `fetch_min`

`AtomicBool` supports `new`, `load`, `store`, `swap`, `compare_exchange`, `compare_exchange_weak`, `fetch_and`, `fetch_or`, and `fetch_xor`.

Here is a clean lock-free ticket counter and CAS update loop using `std::hint::spin_loop`:

```glorious
use std::atomic::{AtomicU64, Ordering};
use std::hint::spin_loop;

fn atomic_bump_capped(counter: &AtomicU64, cap: u64) -> Option<u64> {
    loop {
        let cur = counter.load(Ordering::Acquire);
        when(cur >= cap) { break(None) };
        match(counter.compare_exchange_weak(cur, cur + 1u64, Ordering::AcqRel, Ordering::Acquire)) {
            Ok(_) => break(Some(cur)),
            Err(_) => spin_loop(),
        }
    }
}
```

For raw shared-memory regions (such as ring buffers or `mmap`'d slabs), `std::atomic` also exports `unsafe` address-based helpers (`atomic_load_u64`, `atomic_cas_u64`, `atomic_fetch_add_u32`, etc.) plus `fence(ord)` and `compiler_fence(ord)`.

---

## `std::ptr`: Typed Pointers, Volatile MMIO, and UB-Free Unaligned Access

`library/std/ptr.glorious` defines copyable (`Use<[0, *]>`) typed pointers `Ptr<T>` and `PtrMut<T>`:

- **Safe pointer construction & provenance:** `ptr(&r)`, `ptr_mut(&mut r)`, `null()`, `null_mut()`, `dangling()`, `dangling_mut()`, `is_null`, `addr` / `addr_mut`, `from_addr` / `from_addr_mut`, `cast<T, U>` / `cast_mut<T, U>`, `as_const` / `as_mut_ptr`.
- **Unsafe dereference & arithmetic:** `as_ref`, `as_mut`, `read`, `write`, `drop_in_place`, `add` / `sub`, `byte_add` / `byte_sub`, `offset_from`.
- **Unsafe volatile (MMIO / hardware registers / signal handlers):** `volatile_read<T>`, `volatile_write<T>`, and typed `volatile_read_{u8,u16,u32,u64,i32,i64,usize,f32,f64}` / `volatile_write_*` — guaranteed never to be elided or reordered across volatile ops by the optimizer.
- **Unsafe unaligned (UB-free `memcpy` lowering):** `read_unaligned<T>`, `write_unaligned<T>`, and scalar specializations `read_unaligned_{u16,u32,u64,i32,i64,f32,f64}` / `write_unaligned_*` — essential when parsing packed network packets or binary file formats without alignment UB.
- **Unsafe bulk memory:** `copy_nonoverlapping(src, dst, count)` (`memcpy`), `copy(src, dst, count)` (`memmove`), `write_bytes(dst, val: u8, count)` (`memset`), `memcmp_bytes(a, b, len)`.

```glorious
use std::ptr::{Ptr, read_unaligned_u32, from_addr};

fn read_le_u32_at(buf: &[u8], offset: usize) -> u32 {
    assert(offset + 4usize <= buf.len());
    unsafe {
        let base = ptr_address(Slice::as_ptr(buf));
        read_unaligned_u32(from_addr<u32>(base + offset))
    }
}
```

---

## `std::mem`: Linear-Sound Memory Primitives

`library/std/mem.glorious` looks superficially like Rust's `core::mem`, with **two profound linear-type upgrades**:

### 1. `std::mem::forget` Is Strictly `unsafe`

```glorious
pub unsafe fn forget<T>(val: T) where T: Use<[1, 1]>
```

In Rust, `mem::forget` is safe, which permanently prevents Rust from guaranteeing that destructors or protocol obligations ever run. In Glorious, silently forgetting a `Use<[1, 1]>` resource violates linearity — so `forget` requires `unsafe`.

### 2. `MaybeUninit<T>` Is Linear (`Use<[1, 1]>`)

```glorious
pub struct MaybeUninit<T> { ... }
impl<T> Use<[1, 1]> for MaybeUninit<T> {}
```

You **cannot** silently drop a `MaybeUninit<T>` on an early exit! You must explicitly transition it out using one of three consuming operations:

| Operation | Safety | When to Use |
|---|---|---|
| `assume_init(m)` | `unsafe` | Slot has been initialized; extracts `T` (supports `T: Use<[1, 1]>`) |
| `assume_init_drop(m)` | `unsafe` | Slot holds an initialized affine `T` and should run its destructor |
| `discard_uninit(m)` | `unsafe` | Slot was never initialized (or its value was moved out) and can be discarded |

Even better: `MaybeUninit::write(&mut self, val: T)` is statically constrained to affine `T` (`Use<[0, 1]>`) so safe code cannot accidentally overwrite an already-initialized *linear* value inside a `MaybeUninit<LinearToken>`. Initializing a linear `T` explicitly uses `unsafe { write_linear(&mut m, val) }`.

```glorious
use std::mem::{MaybeUninit, assume_init, discard_uninit, swap, size_of, align_of};

fn build_initialized(ok: Bool) -> Option<i64> {
    let mut slot: MaybeUninit<i64> = MaybeUninit::uninit();
    if(ok) {
        let _ = MaybeUninit::write(&mut slot, 42i64);
        Some(unsafe { assume_init(slot) })
    } else {
        // Must explicitly consume `slot` even on the false branch!
        unsafe { discard_uninit(slot) };
        None
    }
}
```

`std::mem` also provides `swap(&mut a, &mut b)`, `size_of<T>()`, `align_of<T>()`, `size_of_val(&v)`, `align_of_val(&v)`, and UB-free `unsafe transmute_copy<Src, Dst>(&src) -> Dst` (which copies via `memcpy`, safe even when `Src` and `Dst` have different alignments).

---

## `std::hint`: Optimizer & Microarchitecture Hints

`library/std/hint.glorious` gives you precision control over codegen and hardware pipelines:

- `spin_loop()` — emits `pause` on x86-64 / `yield` on ARM64 to reduce power and memory-order pipeline flushes in spin-wait loops.
- `black_box<T>(x: T) -> T where T: Use<[1, 1]>` — compiler optimization barrier for microbenchmarks; works on linear values too!
- `likely(cond: Bool) -> Bool` / `unlikely(cond: Bool) -> Bool` — branch prediction hints.
- `prefetch_read<T>(p)` / `prefetch_write<T>(p)` (and `_addr` variants) — software cache prefetching for pointer-chasing workloads.
- `unsafe assume(cond: Bool)` and `unsafe unreachable_unchecked<T>() -> T where T: Use<[1, 1]>` — unchecked invariants (only use when mathematically guaranteed).

---

## `std::bits`: Zero-Safe Bit Math and 128-Bit Widening Arithmetic

`library/std/bits.glorious` provides branchless hardware bit operations with **well-defined zero behavior** (unlike x86 `bsf`/`bsr` UB on `0`):

- **Bit counts (zero-safe):** `ctz_u32`, `ctz_u64`, `clz_u32`, `clz_u64`, `popcnt_u32`, `popcnt_u64` (e.g., `ctz_u64(0u64) == 64u32`, `clz_u64(0u64) == 64u32`).
- **Endianness & swaps:** `bswap_u16`, `bswap_u32`, `bswap_u64`, `is_big_endian()`, `to_be_*` / `from_be_*`, `to_le_*` / `from_le_*`.
- **Rotations & reversal:** `rotl_u32`, `rotr_u32`, `rotl_u64`, `rotr_u64`, `bit_reverse_u32`, `bit_reverse_u64`.
- **128-bit widening & multi-precision arithmetic:**
  - `widening_mul_u64(a, b) -> (u64, u64)` returning `(lo, hi)` (single `mulq` instruction on x86-64!)
  - `carrying_add_u64(a, b, carry: Bool) -> (u64, Bool)` returning `(sum, carry_out)`
  - `borrowing_sub_u64(a, b, borrow: Bool) -> (u64, Bool)` returning `(diff, borrow_out)`
  - `saturating_add_u64`, `saturating_sub_u64`
  - `next_power_of_two_u64(x)` and `checked_next_power_of_two_u64(x) -> Option<u64>`

```glorious
use std::bits::{widening_mul_u64, carrying_add_u64, popcnt_u64, bswap_u32};

// Full 64x64 -> 128-bit product without overflow:
let (lo, hi) = widening_mul_u64(0xffff_ffff_ffff_ffffu64, 2u64);
// lo == 0xffff_ffff_ffff_fffe, hi == 1
```

---

## Common Pitfalls

1. **Forgetting to consume `MaybeUninit<T>` on every branch.** Unlike Rust, dropping a `MaybeUninit<T>` is a compile error (`E0301`). Call `assume_init`, `assume_init_drop`, or `discard_uninit` explicitly.
2. **Relaxed ordering on publish/subscribe flags.** Use `Release` when storing data-ready flags and `Acquire` when reading them; reserve `Relaxed` for pure telemetry counters.
3. **Unaligned pointer reads via `std::ptr::read`.** If a byte buffer isn't guaranteed aligned to `align_of<T>()`, always use `read_unaligned_*` instead of `read`.

Run `book/examples/ch08_intrinsics.glorious` to exercise `AtomicU64` CAS, linear `MaybeUninit<T>`, `Ptr` unaligned reads, `black_box`, and 128-bit `widening_mul_u64` / `carrying_add_u64`.

Next, Chapter 9 shows how to call C libraries cleanly with `extern "C"` and automate bindings with `glorious-bindgen`.
