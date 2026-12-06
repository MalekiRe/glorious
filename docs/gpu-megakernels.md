# Glorious GPU Megakernels, Register Pressure, & Async Warp Pipelining

*(Companion design note to [cuda-plan.md](cuda-plan.md).)*

---

## 1. Applications Unlocked by Unified CPU + GPU Glorious

Combining **single-language CPU+GPU**, **Warp = Thread + `Simd<T, W>`**, **algebraic effects**, and **linear `Use<[1, 1]>` barriers/buffers** specifically targets workloads that are too irregular for PyTorch/Triton, too error-prone in raw CUDA C++, and need to run across laptops (CPU / Apple Metal) and datacenter clusters (NVIDIA CUDA / AMD ROCm):

1. **Next-Gen LLM Inference & Custom ML Engines:** persistent, warp-specialized megakernels (FlashAttention-3/4, dynamic MoE token routing, paged KV-cache, speculative decoding, TMA prefetch overlapped with Tensor Core math).
2. **GPU-Native Databases, Search & Vector Engines:** analytical SQL (hash joins, radix sorts, compressed scans) and billion-scale ANN indexes (HNSW / IVF-PQ) running from one codebase on CPU and GPU with differential testing.
3. **Real-Time Physics, Robotics & Differentiable Simulation:** rigid/soft-body contact solvers, fluid/MPM, cloth, and massively parallel RL environments with irregular contact graphs.
4. **GPU-First Rendering, Game Engines & 3D Gaussian Splatting:** Nanite-style GPU-driven geometry pipelines, path tracing, procedural worlds, and unified 3DGS training/rendering megakernels.
5. **High-Frequency Risk & Cryptographic Proving (ZK / FHE):** giant finite-field MSM/NTT/witness pipelines where linear ownership prevents accidental gigabyte buffer copies, plus streaming Monte Carlo / order-book engines.
6. **Scientific Computing, Bioinformatics & Solvers:** genome alignment, molecular dynamics, SAT/SMT/constraint search, and irregular work-stealing graph/tree algorithms.

---

## 2. Case Study: Unified 3D Gaussian Splatting (3DGS) Megakernel

Classic 3DGS (`diff-gaussian-rasterization` / `gsplat`) bounces gigabytes through HBM across 5–7 separate kernel launches (project/SH → count tiles → duplicate keys → radix sort → tile ranges → forward/backward raster) and suffers from severe **tile load imbalance**.

In Glorious's **"Warp = Thread, Lanes = `Simd<T, 32>` + Linear Barriers"** model, a persistent 3DGS megakernel maps 1-to-1 to the hardware:

- **Uniform scalar vs. `Simd<f32, 32>` = Splat vs. 8×4 Pixel Sub-Tile:**
  - **Projection / SH / Culling:** 1 warp processes **32 Gaussians simultaneously** (`Simd<f32, 32>`).
  - **Rasterization:** 1 warp owns an **8×4 = 32-pixel sub-tile** (`Simd<f32, 32>`). Each splat's `(mean2d, conic, opacity, rgb)` is a **uniform scalar** (stored in uniform registers `UR` / `SGPR`, *not* duplicated 32× across lane registers), while the 32 pixels' `(dx, dy, power, alpha, T, color)` live in `Simd<f32, 32>`.
  - **Early-out transmittance (`T < 1e-4`):** one uniform branch `when(transmittance.lt(1e-4).all()) { break }` compiles directly to `vote.all.sync` with zero warp divergence.
- **Dynamic Work-Stealing Across Tiles:** persistent blocks atomically pop tiles from a shared work queue so idle SMs absorb dense foreground tiles instead of stalling on tail latency.
- **Cross-Platform Training + Real-Time Viewing:** the exact same `Simd<f32, WARP_WIDTH>` kernel targets CUDA/ROCm for datacenter training, Apple Metal (`simdgroup` width 32 + unified memory) for real-time interactive viewing, and CPU for bit-exact forward/backward gradient verification.

---

## 3. Avoiding Register Pressure in Megakernels

### The Underlying Hardware Constraint
A GPU SM has a fixed vector register file (e.g., **65,536 × 32-bit registers = 256 KB per SM** on Hopper/Blackwell) shared across all resident threads:
- `32 regs/thread` → 100% occupancy (64 warps/SM)
- `128 regs/thread` → 25% occupancy (16 warps/SM)
- `> 255 regs/thread` → local memory spilling (severe slowdown)

Naive CUDA C++ megakernels (`if (role == 0) { ... } else { ... }`) charge *every* warp the maximum register count of the heaviest branch and often keep state live across phase boundaries.

### Five Mechanisms Glorious Uses to Keep Register Pressure Low

1. **Type-Level Uniform vs. Lane Split (32× Compression on Scalar State):**
   Modern GPUs have separate **uniform/scalar register files** (`UR0–UR63` on NVIDIA Turing+, `SGPR` on AMD) that hold 1 copy per warp instead of 32 per-lane copies. Unlike CUDA C++ (where `ptxas` has to infer uniformity heuristically), Glorious encodes uniformity in the type system:
   - Every non-`Simd` value (loop counters, tile coordinates, queue pointers, shared-memory offsets, and current splat parameters) is **statically uniform → UR / SGPR**.
   - **Only `Simd<T, W>` values** (per-lane pixel/element accumulators) consume vector registers (`R` / `VGPR`).

2. **Per-Warp-Role Register Reallocation (`setmaxnreg` on Hopper/Blackwell):**
   Hopper (`sm_90+`) allows warp groups to trade registers dynamically (`setmaxnreg.dec` / `setmaxnreg.inc`). Because producer warps (TMA loads / queue pops, ~24–40 regs) and consumer warps (raster / Tensor Core math, ~168–232 regs) are **distinct typed warp tasks** in Glorious, the compiler knows each role's live set and can emit per-role `setmaxnreg` budgets automatically.

3. **Exact Last-Use Lifetimes via Linear Ownership (`Use<[1, 1]>`):**
   Glorious's Core ANF + linear move semantics end live ranges at the exact consumption point: when Phase A moves a tile or token into `Shared<T>` or Phase B, Phase A's vector registers are immediately dead and 100% reusable by Phase B — eliminating "zombie" overlapping live ranges.

4. **Tiny Uniform Coroutine State (Bulk State in `Shared<T>`):**
   To avoid `async/await` register bloat across suspension points, stackless `[1, 1]` cooperative warp tasks hold **only compact uniform handles** across a `Yield`/`Await` (e.g., tile ID + linear `SmemSlice` handle ≈ 4 uniform regs), keeping bulk per-tile buffers explicitly in on-chip **`Shared<T>`** SRAM (100–228 KB/SM, 0 vector registers).

5. **Disjoint Phase Fusion + Register Reporting in `--stats`:**
   Fuse stages that share hot intermediate data and suffer from HBM traffic or load imbalance; keep sequential phase live sets disjoint (and leave heavy unrelated passes like global radix sort modular if occupancy beats fusion). Surface `ptxas -v` / AMDGCN register and spill counts directly in `glorious2 --stats` so register regressions are caught immediately.

---

## 4. Independent Async Warp Pipelining (No Global Barriers)

### Per-Stage `mbarrier` Ringbuffers Within an SM
Rather than stop-the-world `__syncthreads()` barriers, independent warps communicate through a **`K`-stage shared-memory ringbuffer** (typically `K = 3` or `4` slots in `Shared<T>`, each paired with two 8-byte `mbarrier`s: `empty[slot]` and `full[slot]`):

- **Warp 0 (Stage 1 — TMA Load / Decode):** claims `slot[(b+2) % K]`, streams splat batch `b+2` from HBM into shared memory, arrives on `full[slot]`, and immediately starts `b+3` — only blocking if all `K` slots are full.
- **Warp 1 (Stage 2 — Precompute / Cull):** waits *only* on `full[b+1]`, transforms/culls splats for the tile, and publishes downstream.
- **Warps 2–5 (Stage 3 — `Simd<f32, 32>` Raster):** already blending batch `b` across 8×4 pixel sub-tiles and writing out finished pixels.

Because each stage waits only on its specific ring slot's `mbarrier`, downstream warps run multiple steps ahead of upstream warps with zero block-wide barriers and full overlap of HBM latency, staging, and FP32 compute.

### Breaking Global Barriers Across the 3DGS Pipeline
Because front-to-back alpha blending is order-dependent, rasterizing Tile `T` requires knowing all splats hitting Tile `T` in depth order. Even with that physical constraint, three layers of barrier-free pipelining apply:

1. **Within-tile batch pipelining:** overlap HBM/TMA loading of batch `b+2`, culling/conic prep of batch `b+1`, and pixel rasterization of batch `b` concurrently via `mbarrier` rings.
2. **Coarse-region / depth-slab pipelining:** bin splats into coarse screen regions or depth slabs so each region's local sort + raster runs independently on its SM without waiting on the rest of the frame.
3. **Multi-view / multi-frame pipelining:** during batched training or stereo/VR rendering, one set of SMs projects & sorts View `N+1` concurrently while another set rasterizes & backpropagates View `N`.

### Deadlock-Free `SmemChannel<T, K>` via Linear Types
Raw CUDA `mbarrier` ringbuffers are notoriously error-prone (manual `phase ^= 1` parity tracking, and forgetting an `mbarrier.arrive` on early-out transmittance `T < 1e-4` hangs the GPU indefinitely).

In Glorious, a typed **`SmemChannel<T, K>`** encapsulates the shared-memory slots, phase bits, and `mbarrier`s behind **linear `Use<[1, 1]>` slot tokens**:
- **Producer warp:** `let slot = tx.claim();` → fill / async TMA into `slot` → `tx.publish(slot);`
- **Consumer warp:** `let batch = rx.recv();` → rasterize `batch` → `rx.release(batch);`

Because `slot` and `batch` are `Use<[1, 1]>`, the type checker statically prevents reading an unready slot, double-arriving, or taking an early-out break (`T < 1e-4`) without cleanly releasing/draining the channel — compiling directly to raw `mbarrier` PTX with zero runtime overhead and compile-time deadlock safety.
