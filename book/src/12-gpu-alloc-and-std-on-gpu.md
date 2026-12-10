# Chapter 12: GPU Allocators and Live `std` on the GPU

Traditionally, GPU kernels live in a stripped-down sensory deprivation chamber: no dynamic allocation, no `String` or `Vec`, no `println`, no clock, no file I/O. Every variable-sized output requires a two-pass prefix-sum host round-trip, and debugging means downloading raw float arrays back to the CPU.

Glorious breaks that barrier with two pure-Glorious standard library modules — **the GPU OS layer**:
1. **`std::gpu_alloc`** — GPU-native dynamic memory allocators (warp-aggregated bump `GpuArena`, SM-sharded lock-free 7-class `GpuSlab`) plus register-only `GpuString` and `GpuVec<T>`.
2. **`std::gpu_hostcall`** — a zero-copy, pinned-memory bidirectional RPC ring over PTX `.sys` system-scope coherence (`HostcallServer`) that forwards live GPU `println`, `Clock`, `Random`, and `FS` calls straight into **Glorious host algebraic effect handlers**!

Even better: every layer ships with a **bit-faithful CPU simulation mode** (`new_cpu_backed`), so you can unit-test GPU allocation, formatting, and hostcall routing on any CPU-only CI runner.

---

## Layer 1: Warp-Aggregated Bump Arena (`GpuArena` & `GpuArenaDev`)

If 32 threads in a warp each issue an `atomicAdd` to a shared bump pointer, all 32 serialize at the L2 cache — a 32× contention cliff.

`GpuArenaDev::warp_alloc_bytes(n_bytes, align)` eliminates that bottleneck with a **5-shuffle warp prefix sum** (`gpu_shfl_up_u32`):

1. All 32 lanes align their requested sizes and compute an intra-warp inclusive prefix sum in 5 register shuffles (`delta = 1, 2, 4, 8, 16`) — zero shared memory, zero atomics.
2. **Only lane 31 / lane 0** issues **one single `gpu_atomic_add_u32`** for the warp's combined total bytes (**32× fewer L2 atomics**!).
3. Lane 0 broadcasts the warp's base offset back to every lane via `gpu_shfl_idx_u32`, and each lane adds its local prefix offset.

### Host Owner (`Use<[1, 1]>`) vs. Device Descriptor (`Use<[0, *]>`)

Like `GpuSoa<T>`, `GpuArena` is **strictly linear (`Use<[1, 1]>`)** on the host so VRAM can never leak:

```glorious
use std::gpu_alloc::{GpuArena, GpuArenaDev};

// On host (CUDA VRAM via `GpuArena::new(cap)` or CPU-backed for tests):
let mut arena = GpuArena::new_cpu_backed(65536u32);
let dev: GpuArenaDev = arena.dev_view(); // 20-byte copyable descriptor for #[gpu_kernel]
// ... launch kernel passing `dev` ...
arena.reset(); // O(1) bulk reset between frames/batches!
arena.free();  // Linear consumption — compile error if omitted!
```

Inside a `#[gpu_kernel]`, call `dev.warp_alloc_bytes(n_bytes, align)` (returns `(ok: Bool, offset: u32, ptr: u64)`) or `dev.alloc_bytes_scalar(n_bytes, align)` for divergent single-thread allocations.

---

## Layer 2: SM-Sharded Lock-Free Slab Allocator (`GpuSlab` & `GpuSlabDev`)

When device objects have independent lifetimes and need individual `free(ptr)` (like growable `GpuVec<T>` buffers or dynamic AST/graph nodes), use **`GpuSlab`**:

- **7 power-of-two size classes (`SLAB_NUM_CLASSES = 7`):** `32B`, `64B`, `128B`, `256B`, `512B`, `1024B`, and `4096B` (`SLAB_MAX_ALLOC_BYTES = 4096`).
- **SM-sharded lock-free bitmaps:** Each SM/block hashes into its own shard (`n_shards`), scans free-bitmap words with hardware `gpu_clz_u32`, and claims a slot via `gpu_atomic_cas_u32` — falling back to work-stealing across peer shards if its local bucket is full.
- **O(1) lock-free `free(ptr)`:** Computes the shard, class, and slot index directly from `ptr - data_ptr` and clears the bitmap bit atomically.
- **Linear host owner:** `GpuSlab` is `Use<[1, 1]>` — you must call `slab.free()`.

```glorious
use std::gpu_alloc::{GpuSlab, GpuSlabDev};

let slab = GpuSlab::new_cpu_backed(4u32, 32u32); // 4 shards, 32 blocks per class/shard
let sdev: GpuSlabDev = slab.dev_view();
// Device kernel calls: let p = sdev.alloc(128u32); ... sdev.free(p);
// CPU test calls:      let p = sdev.alloc_cpu(128u32, 0u32); ... sdev.free_cpu(p);
slab.free();
```

---

## Layer 3: Register-Only Device Containers (`GpuString`, `GpuVec<T>`)

On a GPU, stack frames live in slow `.local` DRAM. Both `GpuString` and `GpuVec<T>` are tiny **16-byte copyable POD descriptors** (`{ data_ptr: u64, len: u32, cap: u32 }`) that live entirely in hardware registers (**zero `.local` spills in PTX**!) while storing their backing bytes inside a `GpuArena` or `GpuSlab`.

### `GpuString`: Formatting Directly Inside a Kernel

```glorious
use std::gpu_alloc::{GpuArenaDev, GpuString};

// Inside a #[gpu_kernel]:
let mut s = GpuString::new_in_arena_warp(arena_dev, 64u32);
s.push_ascii_u32(0x3D646974u32, 4u32); // "tid=" (little-endian ASCII bytes)
s.push_u32_dec(tid);
s.push_byte(32u8);                      // ' '
s.push_f32_fixed(val, 2u32);            // e.g. "3.14"
```

`GpuString` supports `push_byte`, `push_ascii_u32`, `push_u32_dec`, `push_i32_dec`, and `push_f32_fixed(val, decimals)` on the GPU — plus matching `_cpu` methods (`push_str_cpu`, `to_string_cpu`) for CPU testing!

### `GpuVec<T>`, `GpuVecU32`, and `GpuVecF32`

`GpuVec<T>` (`where T: GpuElem + Use<[0, *]>`) dynamically grows by doubling capacity inside a `GpuSlabDev`:

```glorious
// Inside a #[gpu_kernel]:
let mut v = GpuVecU32::with_capacity(slab_dev, 8u32);
let _ = v.push(slab_dev, 10u32);
let _ = v.push(slab_dev, 20u32);
let x = v.get(1u32); // 20u32
v.free(slab_dev);    // return backing block to slab
```

---

## Live `std` on the GPU: `std::gpu_hostcall`

How can a running GPU kernel print formatted text, read the host monotonic clock, fetch OS entropy, or write a file — *while the kernel is still running*?

`library/std/gpu_hostcall.glorious` implements a VectorWare-style **pinned zero-copy lock-free RPC ring** (`HostcallServer` on the host, `HostcallRingDev` on the GPU) synchronized with **PTX `.sys` system-scope memory coherence**:

```text
  GPU #[gpu_kernel]                          Host CPU (HostcallServer)
  ─────────────────                          ─────────────────────────
  1. Claim FREE slot (atom.global.sys.cas)
  2. Copy opcode + args + payload (<=512B)
  3. st.release.sys.global.u32 READY   ──►   4. Acquire-poll slot == READY
                                             5. Dispatch into Glorious effects:
                                                • HC_PRINTLN    -> Console
                                                • HC_CLOCK_NS   -> Clock
                                                • HC_RANDOM_U64 -> Entropy/PRNG
                                                • HC_FILE_WRITE -> FileWrite
                                                • HC_FILE_READ  -> FileRead
  7. ld.acquire.sys.global.u32 DONE    ◄──   6. Write ret0/ret1 + payload,
  8. Copy response, release slot FREE           release-store DONE
```

### Supported Hostcall Opcodes & Device Wrappers

All device wrappers compile with **zero `.local` spills** and emit `atom.global.sys.*` / `ld.acquire.sys` / `st.release.sys` / `membar.sys`:

| Device Call (`#[gpu_kernel]`) | Opcode | Host Effect Dispatched |
|---|---|---|
| `gpu_println_str(ring, &s)` / `gpu_println_bytes` / `gpu_println_u32` / `gpu_println_f32` | `HC_PRINTLN` (`1`) | `Console` |
| `gpu_host_monotonic_ns(ring) -> u64` | `HC_CLOCK_NS` (`2`) | `Clock` |
| `gpu_host_random_u64(ring) -> u64` | `HC_RANDOM_U64` (`3`) | Host PRNG/Entropy |
| `gpu_host_write_file(ring, path_ptr, path_len, data_ptr, data_len) -> i64` | `HC_FILE_WRITE` (`4`) | `FileWrite` |
| `gpu_host_read_file(ring, path_ptr, path_len, dst_ptr, max_len) -> i64` | `HC_FILE_READ` (`5`) | `FileRead` |
| `gpu_host_exit(ring, code)` | `HC_EXIT` (`6`) | Requests `HostcallServer` stop |
| `gpu_host_nop(ring, val) -> u64` | `HC_NOP` (`0`) | Echo round-trip health check |

### Algebraic Effects Meet the GPU!

Look at the signature of `HostcallServer::poll_once` and `serve_until_stop`:

```glorious
pub fn poll_once(self: &mut HostcallServer) -> u32 / {Console, FileRead, FileWrite, Clock}
pub fn serve_until_stop(self: &mut HostcallServer) -> u32 / {Console, FileRead, FileWrite, Clock}
```

Because `HostcallServer` dispatches GPU requests through **ordinary Glorious algebraic effects**, you get two superpowers for free:

1. **In production:** Run `server.serve_until_stop()` under `std::host::run_host` on a background host thread while your CUDA kernel runs (`HostcallServer::new_cuda_pinned(num_slots)` allocates mapped zero-copy pinned memory via `cuMemHostAlloc`).
2. **In tests or sandboxes:** Intercept `Console`, `Clock`, `FileRead`, or `FileWrite` with a **custom algebraic effect handler**! You can capture every `gpu_println_str` into a `Vec<String>`, feed deterministic fake timestamps to `gpu_host_monotonic_ns`, or sandbox GPU file writes into an in-memory virtual filesystem — **without changing a single line of kernel code**!

---

## CPU-Only End-to-End Example (Zero GPU Needed)

`book/examples/ch12_gpu_os_sim.glorious` exercises the entire GPU OS stack purely on the CPU:
- Warp-aggregated `GpuArena` (`warp_alloc_bytes_cpu` across 32 lanes)
- SM-sharded `GpuSlab` (`alloc_cpu` / `free_cpu`) + `GpuString` formatting + `GpuVecU32` growth
- `HostcallServer::new_cpu_backed` forwarding simulated GPU `println_str_cpu` and `monotonic_ns_cpu` straight into a custom Glorious algebraic effect handler — with linear `.free()` enforced on `GpuArena`, `GpuSlab`, and `HostcallServer`!

---

## Common Pitfalls

1. **Power-of-two `num_slots` for `HostcallServer`.** The ring masks slot indices with `slot_mask = num_slots - 1`, so pass a power of two (`16`, `32`, `64`, `256`).
2. **Oversized `GpuSlab` allocations.** `GpuSlab` serves up to `SLAB_MAX_ALLOC_BYTES = 4096u32` bytes and returns `0u64` on OOM or oversized requests; always check `ptr != 0u64` or use `GpuArena` for larger contiguous buffers.
3. **Forgetting `.free()` on `GpuArena`, `GpuSlab`, or `HostcallServer`.** All three are `Use<[1, 1]>`; wrap them in `defer` or consume them explicitly at function exit.

> **Coming from CUDA?**
> Instead of printf ring buffers with static format limits, unfreeable `malloc()` heaps, and zero testability without an NVIDIA card, Glorious gives you warp-aggregated arenas, SM-sharded slabs, zero-spill `GpuString`/`GpuVec`, and effect-routed hostcalls that compile to `.sys`-coherent PTX and test deterministically on CPU.

Next, Chapter 13 introduces **`glorious-gpu-inspect`** — Glorious's CPU-only GPU profiler, occupancy analyzer, and CI regression gate.
