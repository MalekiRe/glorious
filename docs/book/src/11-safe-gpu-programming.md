# Chapter 11: Safe GPU Programming

CUDA C++ is famous for three silent, catastrophic footguns:

1. **Divergent `__syncthreads()` deadlocks:** Put `__syncthreads()` inside an `if (tid < n)` branch, and the GPU hangs forever.
2. **Shared-memory data races:** Read from `__shared__` memory without synchronizing after writing — or overwrite it before other threads finish reading — and you get intermittent, non-deterministic corruption.
3. **Out-of-bounds global pointer arithmetic:** One miscalculated `idx` silently scribbles over neighboring VRAM allocations.

Glorious compiles `#[gpu_kernel]` functions directly from Glorious SSA to **NVIDIA PTX (`sm_80..sm_120a`)**, **Vulkan SPIR-V 1.5**, and **WebGPU WGSL** — and uses **linear types (`Use<[1, 1]>`) and typestate** in `library/std/gpu.glorious` to turn those CUDA footguns into **compile-time errors** with **zero runtime register overhead**.

---

## Multi-Target GPU Compilation

Mark GPU entry points with Glorious's kernel/shader attributes:

| Attribute | Target(s) | Meaning |
|---|---|---|
| `#[gpu_kernel]` | PTX, SPIR-V, WGSL | Compute kernel (`.visible .entry` in PTX, `@compute` in WGSL) |
| `#[spirv_compute]` | SPIR-V, WGSL | Compute shader entry point |
| `#[spirv_vertex]` / `#[spirv_fragment]` | SPIR-V | Graphics vertex and fragment shaders |

Tuning attributes let you control hardware occupancy and shared memory declaratively:
- `#[smem(BYTES)]` — static shared-memory allocation (`__glo_smem`)
- `#[launch_bounds(MAX_THREADS)]` or `#[launch_bounds(MAX_THREADS, MIN_BLOCKS)]`
- `#[reqntid(N)]`, `#[maxnreg(N)]`, `#[readonly(PARAM_IDX)]`
- `#[fast_math]`, `#[ftz]`, `#[nounroll]`

Compile to any GPU backend directly from the CPU (no GPU hardware required to compile or verify!):

```bash
# Emit NVIDIA PTX (default --sm sm_86; supports sm_80..sm_120a Blackwell):
glorious2 ptx kernels.glorious --sm sm_86 -o kernels.ptx
glorious2 ptx kernels.glorious --sm sm_90a -o kernels_hopper.ptx
glorious2 ptx kernels.glorious --sm sm_120a -o kernels_blackwell.ptx

# Emit Vulkan SPIR-V 1.5 binary (validated with spirv-val --target-env vulkan1.2):
glorious2 spirv kernels.glorious -o kernels.spv

# Emit WebGPU WGSL text:
glorious2 wgsl kernels.glorious -o kernels.wgsl
```

### Static GPU Subset Diagnostics

Unlike C++ toolchains that explode inside `ptxas` with cryptic linker errors, Glorious validates the GPU subset *before* codegen:
- Exceeding an architecture's hardware shared-memory ceiling (`max_smem`, e.g., 101,376 B on `sm_86`/`sm_89`/`sm_120a`, 166,912 B on `sm_80`, 232,448 B on `sm_90a`/`sm_100a`) is a hard compile error; exceeding the 48 KB standard limit emits a warning.
- Architecture-gated instructions (`gpu_tma_load_1d`, `gpu_setmaxnreg_*` require `sm_90+`; `tcgen05` requires `sm_100a`/`sm_120a`) are statically checked against `--sm`.
- Host-only features inside a kernel (heap `Vec`, algebraic effects/handlers, indirect closures, host `extern "C"` calls) are rejected cleanly with `in kernel '...'`.

---

## Safe vs. `unsafe` in `std::gpu`

`library/std/gpu.glorious` draws a crisp safety line:

- **Safe (`pub fn`):**
  - Thread/block/grid/warp queries: `gpu_tid_{x,y,z}`, `gpu_bid_{x,y,z}`, `gpu_bdim_{x,y,z}`, `gpu_gdim_{x,y,z}`, `global_id_x()`, `gpu_lane_id()`, `gpu_warp_id()`, `gpu_warp_size()`, `gpu_clock_u64()`.
  - Warp shuffles, votes, and bit ops: `gpu_shfl_{down,up,xor,idx}_{f32,u32}`, `gpu_vote_{ballot,any,all}`, `warp_reduce_sum_f32`, `warp_reduce_max_f32`, `warp_scan_inc_u32`, `warp_scan_exc_u32`, `gpu_dp4a_s32`, `gpu_popc_u32`, `gpu_clz_u32`.
  - Hardware math & Tensor Core MMA: `gpu_f32_fma`, `gpu_f32_rsqrt`, `gpu_f16x2_fma`, `gpu_mma_m16n8k16_f16`, `gpu_mma_m16n8k32_s8`.
  - Safe high-level wrappers: `BlockToken<P>`, `WarpToken<P>`, `SmemView<T, S>`, `SmemTile2D<T, S>`, `SmemArena`, `GpuSlice<T>`, `GpuMutSlice<T>`, `SmemChannel`.
- **`unsafe` (`pub unsafe fn`):**
  - Raw unsynchronized barriers & fences (`gpu_syncthreads`, `gpu_syncwarp`, `gpu_membar_cta/gl/sys`).
  - Raw unchecked pointer loads/stores (`gpu_ld_global_*`, `gpu_st_global_*`, `gpu_ld_shared_*`, `gpu_st_shared_*`, `gpu_atomic_*`).
  - Raw async `mbarrier`, `cp.async`, Hopper TMA, and Blackwell `tcgen05` intrinsics.

You can write full, peak-performance tiled GPU kernels with **zero `unsafe` blocks**.

---

## 1. Deadlock-Free Barriers: Linear `BlockToken<P>` and `WarpToken<P>`

How do you prevent a programmer from forgetting or diverging a barrier? Make the barrier **a linear value (`Use<[1, 1]>`)** with a phantom phase parameter `P` (`Phase0`, `Next<P>`, `Phase1`..`Phase4`):

```glorious
use std::gpu::{BlockToken, enter_block, sync_block, finish_block, block_for};
```

- `let blk = enter_block();` creates a linear `BlockToken<Phase0>`. Its private `_phase` field prevents forging; at codegen it occupies **0 registers and 0 bytes of `.local`**.
- `let blk = sync_block(blk);` consumes `BlockToken<P>`, executes `bar.sync`, and returns `BlockToken<Next<P>>`.
- `finish_block(blk);` consumes the token cleanly when the kernel ends.
- Because `BlockToken<P>` is `Use<[1, 1]>`, you **cannot** drop it inside one side of an `if(tid < n)` branch, and `block_for(blk, count) { i, step_blk => ... }` threads the token uniformly across all threads in a loop!

`WarpToken<P>` (`enter_warp`, `sync_warp`, `sync_warp_mask`, `finish_warp`, `warp_for`) provides the exact same linear guarantee at warp scope.

---

## 2. Race-Free Shared Memory: Typestate `SmemView<T, Dirty/Ready>` & `SmemTile2D`

Even with valid barriers, it is easy to read shared memory *before* synchronizing. Glorious pairs `BlockToken<P>` with **linear typestate SMEM views (`Use<[1, 1]>`)**:

- **`SmemView<T, Dirty>` (alias `SmemWrite<T>`):** Only exposes `.store(idx, val)` — calling `.load(...)` is a **type error**!
- **`SmemView<T, Ready>` (alias `SmemRead<T>`):** Only exposes `.load(idx)` — calling `.store(...)` is a **type error**!
- **The ONLY way to transition `Dirty → Ready`** is `publish_block(blk, dirty)` (which atomically emits `bar.sync` and returns `(BlockToken<Next<P>>, SmemView<T, Ready>)`)!
- **The ONLY way to transition `Ready → Dirty`** for the next tile iteration is `reclaim_block(blk, ready)` (which emits `bar.sync` so no thread is still reading while you overwrite!).
- When done, `finish_smem(view)` (or `view.finish()`) consumes the linear view.

### Bank-Conflict-Free 2D Tiles and `SmemArena`

For 2D tiled algorithms like matrix transpose or GEMM, a naive 32×32 `f32` shared-memory tile suffers a **32-way bank conflict** on column reads (32× bandwidth collapse).

- `SmemTile2D<T, Dirty>::new(base_off, rows, cols)` automatically applies **`+1` bank-conflict-free padding** via `smem_padded_stride(cols, elem_bytes)` (e.g., 32 columns → stride 33 `f32`s, giving `smem_bank_conflict_factor == 1`!).
- `SmemArena::new(cap_bytes)` manages static SMEM bump offsets cleanly with `alloc_view<T>(&mut arena, len)` and `alloc_tile_2d<T>(&mut arena, rows, cols)` — no hand-computed byte offsets!

---

## 3. Bounds-Checked Global Memory: `GpuSlice<T>` and `GpuMutSlice<T>`

Raw `u64` device pointers invite silent out-of-bounds memory corruption. `GpuSlice<T>` and `GpuMutSlice<T>` bundle `(ptr: u64, len: u32)` as a 16-byte copyable POD view:

- `slice.get(idx)` returns `0` cleanly when `idx >= len` (or `slice.get_or(idx, default)`).
- `mut_slice.set(idx, val)` is a safe no-op when `idx >= len`.
- `get_2d(row, col, stride)` / `set_2d(row, col, stride, val)` handle 2D indexing safely.
- `gpu_slice_atomic_add_f32(&mut out, idx, val)` (and `u32` add/min/max) perform bounds-checked global atomics.

---

## Complete Zero-`unsafe` Tiled GPU Kernel

Look at a complete, 100% safe block-reversal kernel combining `GpuSlice`, `GpuMutSlice`, `SmemArena`, linear `BlockToken<P>`, and typestate `SmemView<f32, Dirty/Ready>`:

```glorious
use std::gpu::{
    GpuSlice, GpuMutSlice, SmemArena, SmemWrite, BlockToken, Phase0,
    enter_block, finish_block, publish_block, reclaim_block,
    gpu_tid_x, global_id_x
};

#[gpu_kernel]
#[smem(1024)]
#[launch_bounds(256)]
pub fn reverse_block_f32(inp_ptr: u64, out_ptr: u64, n: u32) {
    let blk: BlockToken<Phase0> = enter_block();
    let inp: GpuSlice<f32> = GpuSlice::new(inp_ptr, n);
    let out: GpuMutSlice<f32> = GpuMutSlice::new(out_ptr, n);

    // 1. Allocate a Dirty SMEM view from a 1024-byte SmemArena (256 * 4B):
    let mut arena = SmemArena::new(1024u32);
    let smem_w: SmemWrite<f32> = SmemArena::alloc_view(&mut arena, 256u32);

    // 2. Write phase: ONLY `.store(...)` is permitted on SmemView<f32, Dirty>!
    let tid = gpu_tid_x();
    let gid = global_id_x();
    smem_w.store(tid, inp.get(gid));

    // 3. Linear barrier + typestate transition Dirty -> Ready (emits bar.sync):
    let (blk, smem_r) = publish_block(blk, smem_w);

    // 4. Read phase: ONLY `.load(...)` is permitted on SmemView<f32, Ready>!
    let partner = 255u32 - tid;
    out.set(gid, smem_r.load(partner));

    // 5. Reclaim & linearly consume (0 instructions emitted; compile error if omitted!):
    let (blk, smem_w2) = reclaim_block(blk, smem_r);
    smem_w2.finish();
    finish_block(blk)
}
```

Compile that kernel to PTX right on your CPU with zero GPU needed:

```bash
glorious2 ptx book/examples/ch11_safe_gpu.glorious --sm sm_86 -o /tmp/ch11.ptx
```

Inspect the emitted PTX: `BlockToken`, `SmemView`, and `SmemArena` vanish completely into flat registers, a single `bar.sync 0;`, coalesced `ld.global.f32` / `st.shared.f32` / `ld.shared.f32` / `st.global.f32`, and **zero `.local` spills**!

---

## Warp-Specialized Pipelines: `SmemChannel`

For Hopper/Blackwell producer-consumer kernels (`sm_90+`), `std::gpu` also provides **`SmemChannel`** with strictly linear `ProducerSlot` and `ConsumerSlot` handles (`Use<[1, 1]>`):
- Producers acquire a slot with `ch.acquire_produce(wait_empty)` and *must* commit it via `commit_produce(slot)`, `commit_produce_cp_async(slot)`, or `commit_produce_tma(slot, gmem_ptr, nbytes)`.
- Consumers acquire a slot with `ch.acquire_consume()` and *must* release it via `release_consume(slot)`.
- Forgetting to arrive on an `mbarrier` is a compile error instead of a silent GPU hang.

---

## Launching Kernels From the Host (`std::cuda`, `std::vulkan`, and CPU Sim)

When running on GPU hardware, `std::cuda` (`CudaCtx`, `CudaModule`, `CudaFunc`, `DeviceBuf`, plus `load_embedded()` using `gpu_embedded_ptx()`) and `std::vulkan` (`VkCtx`, `VkBuf`, `VkComputePipeline`, `dispatch`) launch compiled PTX/SPIR-V modules directly from Glorious host code.

When testing kernel logic on CPU-only CI machines, `std::gpu::cpu_sim_launch_1d(grid_x, block_x) { bid, tid, bdim, gdim => ... }` lets you exercise grid indexing and algorithm invariants cleanly without a GPU driver.

---

## Common Pitfalls

1. **Calling `.load()` on `SmemView<T, Dirty>` or `.store()` on `SmemView<T, Ready>`.** Transition through `publish_block(blk, dirty)` or `reclaim_block(blk, ready)` first.
2. **Forgetting `#[smem(BYTES)]` on kernels using `SmemArena` / `SmemView`.** Without `#[smem(N)]`, static shared memory is 0 bytes! Always size `#[smem(...)]` to at least `arena.used_bytes()`.
3. **Writing `@gpu` instead of `#[gpu_kernel]`.** Always use the attribute syntax `#[gpu_kernel]` (or `#[spirv_compute]` / `#[spirv_vertex]` / `#[spirv_fragment]`).

> **Coming from CUDA?**
> Think of `BlockToken<P>` + `SmemView<T, Dirty/Ready>` as compile-time-checked `__syncthreads()` + `__shared__`. You pay **0 extra registers and 0 extra instructions** in PTX, and you never again spend three days hunting a divergent barrier hang or an unpadded 32-way bank conflict.

Verify `book/examples/ch11_safe_gpu.glorious` with `glorious2 ptx` (CPU-only!) in `tests/ci/test-book.sh`.

Next, Chapter 12 shows how Glorious brings dynamic memory allocation (`GpuArena`, `GpuSlab`, `GpuString`, `GpuVec<T>`) and live `std` hostcalls (`println`, `Clock`, `Random`, `FS`) directly onto the GPU!
