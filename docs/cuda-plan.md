# Glorious + CUDA Integration Plan (Informed by VectorWare)

## 1. Synthesis of VectorWare's Blog Posts (*Dispatches*, Oct 2025 – Aug 2026)

| VectorWare Post | Core Idea | Value for Glorious |
|---|---|---|
| **1. Announcing VectorWare** *(Oct 2025)* | Thesis: "GPU-native software" — stop treating GPUs as passive offload slaves driven by tiny Python/C++ kernels; run real concurrent systems directly on the GPU. | **High (North Star)** — guides architecture: single language for host + device, shared types, no FFI glue boundary. |
| **2. Rust's `std` on the GPU** *(Jan 2026)* | Bypass `#![no_std]` via a **hostcall ringbuffer** (`println!`, timers, OS hooks forwarded to CPU) + device allocator for `Vec`/`String`. | **Split:** **Hostcall ringbuffer = Very High** (debugging/logging/I/O from GPU without separate tooling). **Device `malloc` for `Vec` inside hot kernels = Low/Trap** (slow on GPU; better to keep hot kernels allocation-free and opt-in via an effect). |
| **3. Async/await on the GPU** *(Feb 2026)* | Compile `Future` + `async/await` (and Embassy executor) to PTX for **warp specialization** (Warp 0 loads global/TMA memory, Warp 1 computes stage A, Warps 2–3 compute stage B) without hand-written state machines. | **Very High** — warp specialization is the modern Hopper/Blackwell performance pattern, and hand-rolling state machines for it is error-prone. |
| **4. Rust threads on the GPU** *(Mar 2026)* | **1 `std::thread` = 1 GPU Warp** (Warp 0 runs `main`, `spawn` wakes warps, `join` syncs). **Eliminates warp divergence by construction** because all 32 lanes run the same thread closure. | **CRITICAL (The #1 Insight)** — shifts the mental model from error-prone SIMT thread-soup to structured warp-level concurrency. |
| **5. Rust SIMD on the GPU** *(Aug 2026)* | **32 lanes inside a warp = `Simd<T, 32>`**. Elementwise ops = warp instructions, masks = `ballot`/`vote`, shuffles = `shfl.sync`. Exact same code runs on CPU SIMD and GPU warps, differentially tested against a CPU interpreter. | **CRITICAL (The #2 Insight)** — pairs with #4. Together, **"Warp = Thread, Lanes = `Simd<T, 32>`"** gives portable CPU+GPU code, zero accidental divergence, and static convergence for shuffles/reductions. |

---

## 2. Where Glorious Has an Unfair Advantage Over Rust/CUDA

VectorWare had to work around Rust in three areas where Glorious already has the right primitive built in:

1. **Algebraic effects eliminate the `std` vs. `#![no_std]` split:**
   In Glorious, `Console`, `Clock`, `Fs`, and `Alloc` are **effects**, not hardcoded OS syscalls. The exact same generic code works on CPU (POSIX handler) and GPU (hostcall ringbuffer handler) — and effect rows act as a **compile-time GPU capability gate**: a hot kernel typed `/ {Gpu}` statically forbids accidental hostcalls or heap allocations, while `/ {Gpu, Console}` opts into `println` for debugging.
2. **Linear `Use<[1, 1]>` types eliminate GPU deadlocks & transfer bugs at compile time:**
   One of the most common bugs in warp-specialized CUDA (TMA async copies, `mbarrier`, block barriers) is forgetting to arrive/wait on an early return or arriving twice, hanging the GPU. In Glorious, an `MBarrierTicket: Use<[1, 1]>` or `AsyncCopyToken: Use<[1, 1]>` makes missing or duplicate waits a **compile-time type error** (and connects directly to `Glorious/Formal/Ownership.lean`).
3. **Uniform-by-default control flow + zero-cost closures:**
   With **1 thread = 1 warp** and `Simd<T, 32>`, ordinary `Bool` branches are *uniform by construction* (preventing divergent `shfl.sync` UB), while lane-level conditionals use `Mask<32>` + `select`. Combined with our escape analysis and stack-allocated closures, higher-order combinators (`for_n`, `when`, `reduce`) compile to clean, zero-allocation PTX loops.

---

## 3. Concrete Plan of Attack

Because `glorious2` already lowers **Core IR → LLVM IR** in `tools/stage2/native/native.glorious`, and LLVM ships the **`nvptx64-nvidia-cuda`** backend right inside `clang`/`llc`, we can stand this up incrementally:

### Phase 1 — Minimal NVPTX Backend + CUDA Driver Launch (~1–2k LOC)
- **Target split in `native.glorious`:** emit `target triple = "nvptx64-nvidia-cuda"`, compile `.ll → .ptx` via `llc -mcpu=sm_89` (or `clang --cuda-device-only`), and embed/load PTX in the host binary via thin `libcuda.so` FFI (`cuInit`, `cuModuleLoadData`, `cuLaunchKernel`, `cuMemAlloc`, `cuMemcpy`).
- **Device subset check (reusing existing analyses):** reuse `reached_fns`, `effects_of`, and `escaping` to reject heap-escaping closures, unwinding exceptions, and unhandled host effects inside `@gpu` kernels at compile time.
- **Typed device buffers & launch:** `DeviceBuf<T>` (linear/owned RAII with `Drop` → `cuMemFree`) and compiler-checked `launch(grid, block, kernel, args...)` so host/device ABI mismatches are impossible.
- **Milestone:** a single `.glorious` file allocates `DeviceBuf<f32>`, launches a Glorious kernel, and validates results against CPU.

### Phase 2 — Portable `Simd<T, N>` + "Warp = Thread" Model (VectorWare Posts #4 & #5)
- Add first-class `Simd<T, N>` and `Mask<N>` intrinsics in `library/std/simd`, `direct.glorious`, and `native.glorious`:
  - **On CPU (`x86_64`/`aarch64`):** lower directly to LLVM `<N x T>` vector instructions (`fadd`, `select`, `llvm.vector.reduce.*`, `shufflevector`).
  - **On GPU (`nvptx64`):** execute each Glorious task as a **uniform warp** (`lane_id = %tid.x & 31`), lowering `Simd<T, 32>` to per-lane scalar registers plus `llvm.nvvm.shfl.sync.*`, `llvm.nvvm.vote.ballot.sync`, and coalesced warp loads/stores.
- **Differential testing harness:** every GPU kernel written with `Simd<T, 32>` runs identically on the CPU backend so CI can automatically diff GPU vs. CPU output.
- **Address-space references:** add `Shared<T>` / `&Shared<T>` (`ptr addrspace(3)` in LLVM) and `Global<T>` (`ptr addrspace(1)`) so NVPTX emits direct `ld.shared`/`ld.global` without generic-address-space overhead.

### Phase 3 — GPU Effects & Hostcall Ringbuffer (VectorWare Post #2)
- Implement a small lock-free pinned-memory hostcall queue (`cuMemHostAlloc` + atomic ringbuffer) polled by a host thread during kernel execution.
- Provide a GPU handler for `Console` (`println!`), `abort`/panic reporting (returning file/line to host), and `Clock` (`%globaltimer`).
- Keep device dynamic allocation behind an explicit opt-in `DeviceAlloc` effect so hot compute kernels remain statically allocation-free.

### Phase 4 — Structured Warp Specialization & Linear Barriers (VectorWare Posts #3 & #4)
- **Linear barrier & TMA primitives:** `MBarrier`, `MBarrierTicket: Use<[1, 1]>`, and `AsyncCopyToken: Use<[1, 1]>` — eliminating deadlocks from forgotten waits or early returns.
- **Stackless `[1, 1]` state-machine lowering for GPU effects:** lower cooperative `Yield` / `Await` effects inside GPU warps into stackless LLVM state machines (no heap fibers, minimal register pressure), enabling clean warp-specialized producer/consumer pipelines (load warp ↔ tensor-core compute warps) in ordinary straight-line Glorious.
- **Formal verification extension:** extend `Glorious/Formal/Concurrency.lean` with warp-barrier linearity so barrier deadlock freedom is machine-checked.

---

## 4. Scope Priorities

- **Do NOT chase first:** full POSIX `std::fs`/networking on GPU, dynamic heap-allocated closures inside kernels, or general multi-shot continuations on GPU — impressive demos, but poor fit for real GPU throughput.
- **Do chase first:** **Phase 1 (NVPTX emit + typed launch) → Phase 2 (`Simd<T, 32>` + uniform-warp model + CPU differential test)**. That captures ~80% of VectorWare's practical value in a clean, fast GPU programming model while also adding portable SIMD to Glorious's CPU backend for free.

---

## 5. Multi-Backend Portability (AMD ROCm, Apple Metal, & Vulkan)

Extending this architecture beyond NVIDIA CUDA to AMD GPUs and Apple Metal is straightforward if ~10 GPU primitives remain target-neutral in Core IR from Phase 1.

### Backend Comparison

| Target | Codegen Path | Host Runtime | Warp / Subgroup Width | Extra Effort Beyond CUDA |
|---|---|---|---|---|
| **NVIDIA CUDA** | LLVM `nvptx64-nvidia-cuda` → PTX | `libcuda.so` | 32 (warp) | Baseline |
| **AMD ROCm** | LLVM `amdgcn-amd-amdhsa` → HSACO | `libamdhip64.so` / HSA | 32 (RDNA) / 64 (CDNA) | **~400 LOC** (~90% shared LLVM IR emitter) |
| **Apple Metal** | Direct Core IR → MSL (`.metal`) *or* LLVM `spirv64` → `naga`/`SPIRV-Cross` → MSL | `Metal.framework` (`objc_msgSend` FFI) | 32 (`simdgroup`) | **~900–1,200 LOC** (direct MSL unlocks `simdgroup_matrix` + zero-copy unified memory) |
| **Vulkan Compute** | LLVM `spirv64` → SPIR-V | `libvulkan.so` | 32 / 64 (subgroup) | Cross-vendor fallback (NVIDIA, AMD, Intel, Qualcomm) |

### Three Upfront Design Rules That Keep All Backends Clean

1. **Target-neutral GPU primitives in Core IR:** represent `gpu_lane_id`, `gpu_warp_id`, `gpu_block_id`, `gpu_shuffle`, `gpu_ballot`, `gpu_barrier`, `gpu_shared_alloc`, and `gpu_atomic_*` as Core IR intrinsics rather than raw `llvm.nvvm.*` calls in `direct.glorious`. Each backend maps those ~10 ops to `llvm.nvvm.*`, `llvm.amdgcn.*`, MSL builtins, or SPIR-V opcodes.
2. **Parameterize warp width:** expose a target-provided compile-time constant `const WARP_WIDTH: usize` (`32` on NVIDIA / Apple Silicon / AMD RDNA, `64` on AMD CDNA) and write kernels over `Simd<T, WARP_WIDTH>` instead of hardcoding `32`.
3. **Host runtime as a `GpuDevice` effect:** express `alloc`, `copy_h2d`, `copy_d2h`, `launch`, and `sync` through a `GpuDevice` effect with interchangeable handlers — `CudaDevice`, `RocmDevice`, `MetalDevice` (zero-copy on unified memory), and `CpuSimDevice` (runs kernels identically on CPU for zero-GPU CI and differential testing).

