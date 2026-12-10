# Chapter 13: GPU Profiling and Occupancy (`glorious-gpu-inspect`)

In CUDA workflows, you usually discover a catastrophic register spill, a 32-way shared-memory bank conflict, or a 25% occupancy cliff *after* deploying to an expensive GPU box and wrestling Nsight Compute.

Glorious ships **`glorious-gpu-inspect`** (`packages/tools/gpu_inspect/`), a pure-Glorious, **100% CPU-only** static GPU kernel analyzer, multi-architecture occupancy calculator, Ariadne diagnostic engine, and CI regression gate.

---

## Running `glorious-gpu-inspect`

Build or run `glorious-gpu-inspect` directly against any `.glorious` file containing `#[gpu_kernel]` or `#[spirv_compute]` functions:

```bash
# Build once (if not already on PATH):
glorious2 native packages/tools/gpu_inspect/main.glorious -o glorious-gpu-inspect --library library

# Inspect a kernel file for Ampere RTX 3080/3090 (sm_86) at 256 threads/block:
glorious-gpu-inspect kernels.glorious --arch sm_86 --block-size 256

# Target Blackwell RTX 5090 (sm_120a) with CI gates:
glorious-gpu-inspect kernels.glorious --arch sm_120a --check-no-spills --min-occupancy 50

# Emit machine-readable JSON for dashboards or PR bots:
glorious-gpu-inspect kernels.glorious --arch sm_90a --json
```

### Complete CLI Reference & Exit Codes

| Flag | Default | Meaning |
|---|---|---|
| `--arch <sm>` | `sm_86` | Target SM architecture (`sm_80`, `sm_86`, `sm_89`, `sm_90`, `sm_90a`, `sm_100`, `sm_100a`, `sm_120`, `sm_120a`) |
| `--block-size <N>` | `256` | Assumed threads per block (`1..1024`) for occupancy modeling |
| `--target <mode>` | `ptx` | Backends to inspect: `ptx`, `spirv`, `wgsl`, or `all` |
| `--json` | off | Emit structured JSON (single object for 1 file, array for multiple files) |
| `--no-color` | auto | Disable ANSI color codes (also honors `NO_COLOR`) |
| `--ptxas <path>` | auto | Explicit path to `ptxas` for `-v` SASS register/spill overlay (auto-detects `ptxas` in `PATH`, `/opt/cuda/bin/ptxas`, `/usr/local/cuda/bin/ptxas` if present; stays 100% CPU-only!) |
| `--check-no-spills` | off | CI gate: fail with exit code **`2`** if any kernel has `.local` memory or `ptxas` spill stores/loads |
| `--min-occupancy <pct>` | off | CI gate: fail with exit code **`3`** if any kernel's theoretical occupancy is below `<pct>%` (tenths supported, e.g., `62.5`) |
| `--library <path>` | `library` | Standard library directory |

| Exit Code | Meaning |
|---|---|
| `0` | Inspection succeeded and all CI gates passed |
| `1` | Compilation or runtime error |
| `2` | `--check-no-spills` gate failed |
| `3` | `--min-occupancy` gate failed |
| `64` | Invalid CLI arguments |

---

## The Seven Ariadne GPU Diagnostics (`GPU001`..`GPU007`)

`glorious-gpu-inspect` maps PTX/SSA hazards back to exact `.glorious` source spans and renders them with Glorious's Ariadne Unicode diagnostic engine (`╭─[file:line:col]`):

| Code | Severity | Category | Trigger & Recommended Fix |
|---|---|---|---|
| **`GPU001`** | `error` | `spill` | `.local` allocation (`local_bytes > 0`) or `ptxas` register spill stores/loads. Replace dynamic-indexed local arrays with flat register structs (`F32x4`, `GpuString`) or shared memory (`SmemView`). |
| **`GPU002`** | `warning` | `smem_bank_conflict` | 2-way to 32-way shared-memory bank conflict from strided SMEM access or unpadded 2D tile. Use `+1` padded `SmemTile2D::new(...)` / `smem_padded_stride`. |
| **`GPU003`** | `warning` | `coalescing` | Uncoalesced strided global memory access (AoS thread stride `> 1`). Switch to `GpuSoa<T>` (`std::soa`) or 128-bit `F32x4::gpu_load_global`. |
| **`GPU004`** | `error` | `divergent_barrier` | Barrier (`gpu_syncthreads` / `bar.sync`) reachable inside a thread-ID-dependent divergent branch (secondary span highlights the branch condition!). Hoist the barrier or use linear `BlockToken<P>`. |
| **`GPU005`** | `warning` | `warp_divergence` | Heavy warp divergence (`max_div_depth >= 2` or `divergent_branch_count >= 4`). Replace with branchless `Mask4::select` / `selp` or partition work by `gpu_warp_id()`. |
| **`GPU006`** | `warning`/`error` | `smem_budget` | Static SMEM exceeds 48 KB standard limit (`warning`) or hardware SMEM/block ceiling (`error`). Shrink tile size or double-buffer with `SmemChannel`. |
| **`GPU007`** | `warning` | `register_pressure` | High register pressure (`> 64` effective registers/thread). Shorten live ranges, split fused loops, or apply `#[maxnreg(64)]` / `#[launch_bounds(256, 2)]`. |

---

## Multi-Architecture Occupancy Modeling (`sm_80..sm_120a`)

`packages/tools/gpu_inspect/arch.glorious` models the exact SM hardware resource limits across Ampere, Ada, Hopper, and Blackwell (all with 32 threads/warp, 65,536 registers/SM, 255 max regs/thread, 256-reg allocation granularity, 4-warp allocation granularity, 128 B SMEM granularity, and 32 SMEM banks):

| `--arch` | Target GPU Class | Max Warps/SM (Threads) | Max Blocks/SM | Max SMEM/SM | Max SMEM/Block |
|---|---|---|---|---|---|
| `sm_80` | Ampere A100 | 64 (2048) | 32 | 167,936 B | 166,912 B |
| `sm_86` | Ampere RTX 3080/3090 | 48 (1536) | 16 | 102,400 B | 101,376 B |
| `sm_89` | Ada RTX 4090/L40 | 48 (1536) | 24 | 102,400 B | 101,376 B |
| `sm_90`/`sm_90a` | Hopper H100 | 64 (2048) | 32 | 233,472 B | 232,448 B |
| `sm_100`/`sm_100a` | Blackwell B200 | 64 (2048) | 32 | 233,472 B | 232,448 B |
| `sm_120`/`sm_120a` | Blackwell RTX 5090/6000 | 48 (1536) | 24 | 102,400 B | 101,376 B |

For each kernel, `glorious-gpu-inspect` computes active blocks per SM capped by all four limits (`blocks_by_warps`, `blocks_by_max_blocks`, `blocks_by_regs`, `blocks_by_smem`), reports theoretical occupancy percentage, and names the exact **occupancy limiter** (`"none"`, `"registers"`, `"shared_memory"`, `"block_size"`, or `"max_blocks_per_sm"`).

### Static PTX Mode vs. `ptxas -v` Overlay

- **`[static-ptx]` (zero CUDA toolkit required):** Works out of the box on any Linux/macOS/CI machine using Glorious's own PTX liveness & register-pressure estimator, instruction mix counter (`fp32`, `fp16_bf16`, `fma`, `dp4a`, `ldg`, `ldg_v4`, `lds`, `atomics`, `shuffles`, `barriers`), and roofline arithmetic-intensity classifier.
- **`[ptxas]` overlay (still 100% CPU-only!):** If NVIDIA's offline assembler `ptxas` is installed (or passed via `--ptxas`), `glorious-gpu-inspect` runs `ptxas -v --gpu-name=<arch>` on the emitted PTX to overlay exact SASS register counts, constant memory bytes (`cmem`), and hardware spill store/load bytes — without ever opening a CUDA device context!

---

## Automated CI Regression Gates

Drop one line into your CI pipeline to guarantee that no pull request ever silently introduces a `.local` spill or collapses kernel occupancy:

```bash
glorious-gpu-inspect src/kernels/*.glorious \
    --arch sm_86 \
    --block-size 256 \
    --check-no-spills \
    --min-occupancy 50
```

Or parse the `--json` output in a benchmark dashboard: each entry under `kernels[]` exposes `registers`, `smem_bytes`, `local_bytes`, `spill_stores_bytes`, `spill_loads_bytes`, `has_spills`, `occupancy` (`percent`, `active_warps_per_sm`, `limiter`), `instruction_mix`, `roofline` (`flops`, `gmem_bytes`, `arithmetic_intensity`, `classification`), `static_analysis`, and structured `diagnostics[]`.

---

## Tuning Playbook: Fixing Common Warnings

1. **Got `GPU001` (spill) from a small scratch array?** Replace `[f32; 4]` indexed by a runtime loop variable with `F32x4` or unroll the loop with `std::comptime::unroll(4usize)` so SSA scalarizes every lane into registers.
2. **Got `GPU002` (32-way bank conflict)?** Switch from `SmemTile2D::new_packed` (or manual `row * 32 + col`) to padded `SmemTile2D::new` (`+1` stride).
3. **Got `GPU003` (uncoalesced AoS stride)?** Replace raw AoS pointers with `GpuSoaView<T>` / `GpuSoaMutView<T>` (Chapter 10) or vectorize with `F32x4::gpu_load_global`.
4. **Got `GPU004` (divergent barrier)?** Remove raw `unsafe { gpu_syncthreads() }` and replace it with linear `BlockToken<P>` + `publish_block` (Chapter 11).
5. **Got `GPU007` (register pressure limiting occupancy)?** Add `#[launch_bounds(256, 2)]` or `#[maxnreg(64)]`, then re-run `glorious-gpu-inspect --check-no-spills` to confirm you improved occupancy *without* triggering spills!

That completes **Part IV**. In **Part V**, we take Glorious everywhere else: WebAssembly & WASI, cross-compilation & Android APKs, zero-overhead live binary hotpatching, the sandboxed VM, and production DevTools.
