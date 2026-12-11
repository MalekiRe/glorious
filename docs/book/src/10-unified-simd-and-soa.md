# Chapter 10: Unified SIMD and Struct-of-Arrays

Writing high-throughput numeric code usually splits your codebase in two: scalar-friendly Arrays-of-Structs (`Vec<Particle>`) for readability, versus hand-rolled parallel arrays (`xs`, `ys`, `zs`, `vxs`, ...), raw AVX2 intrinsics on the CPU, and separate CUDA/WGSL buffers on the GPU.

Glorious unifies both layers in two standard library modules:
- **`std::simd`** — flat, register-value SIMD types that compile to AVX2/FMA3 vector instructions on x86-64 CPUs *and* 128-bit vector loads/stores, packed FP16/BF16, and `dp4a` on NVIDIA PTX, SPIR-V, and WGSL GPUs.
- **`std::soa`** — automatic compile-time Struct-of-Arrays containers (`SoaVec<T>` for 64-byte AVX2-aligned CPU columns, and strictly linear `GpuSoa<T>` for 256-byte warp-coalesced VRAM columns with per-column zero-transpose DMA).

---

## Unified CPU + GPU SIMD (`std::simd`)

All `std::simd` vector types are copyable (`Use<[0, *]>`) flat POD structs that the Stage-2 SSA optimizer SROA's directly into hardware vector registers — meaning **zero `.local` spills in PTX** and clean `<4 x float>` / `<8 x float>` AVX2 YMM codegen on CPU.

### Vector and Mask Types

| Type | Lanes | CPU Lowering | GPU Lowering |
|---|---|---|---|
| `F32x4` | 4 × `f32` | SSE / AVX / FMA3 | `ld/st.global.v4.f32`, `ld/st.shared.v4.f32` |
| `F32x8` | 8 × `f32` | AVX2 / FMA3 (`ymm`) | 8 scalar/paired registers |
| `F64x4` | 4 × `f64` | AVX2 / FMA3 (`ymm`) | 4 FP64 registers |
| `I32x4` / `U32x4` | 4 × `i32` / `u32` | SSE / AVX2 | `ld/st.{global,shared}.v4.u32` |
| `F16x2` | 2 × `f16` in `u32` | Software/F16C | Hardware `add/mul/fma.rn.f16x2` |
| `Bf16x2` | 2 × `bf16` in `u32` | Software | Hardware `cvt.rn.bf16x2.f32` |
| `I8x4` | 4 × `i8` in `u32` | Packed int dot | Hardware `dp4a.s32.s32` |
| `Mask4` / `Mask8` | 4 / 8 × `Bool` | Predicated `select` | Predicated `selp` |
| `Mask32` / `F32x32` / `U32x32` | 32 lanes | CPU warp emulation | Warp-width algorithms |

### Arithmetic, Masks, Reductions, and Shuffles

Every vector type implements standard operators (`+`, `-`, `*`, `/`, `-x`, `==`) plus explicit methods for FMA, reductions, shuffles, and lane-predicated selection:

```glorious
use std::simd::{F32x4, F32x8, Mask4, I8x4, F16x2};

fn simd_clamp_blend(a: F32x4, b: F32x4, scale: f32) -> f32 {
    // Fused multiply-add: a * splat(scale) + b
    let fma = a.fma(F32x4::splat(scale), b);
    let clamped = fma.clamp(F32x4::zero(), F32x4::splat(100.0f32));

    // Lane-wise comparison -> Mask4 -> branchless select
    let big: Mask4 = clamped.gt(F32x4::splat(10.0f32));
    let picked = F32x4::select(big, clamped, F32x4::splat(1.0f32));

    // Horizontal reduction
    picked.reduce_add()
}
```

For low-precision AI and quantized inference kernels, `F16x2`, `Bf16x2`, and `I8x4` give you identical semantics on CPU (for unit tests and reference validation) and hardware GPU instructions (`gpu_fma`, `gpu_dp4a`):

```glorious
let q1 = I8x4::new(1i32, 2i32, 3i32, 4i32);
let q2 = I8x4::new(5i32, 6i32, 7i32, 8i32);
let acc = q1.dot_acc(q2, 100i32); // 100 + (5 + 12 + 21 + 32) = 170
// Inside a #[gpu_kernel], call q1.gpu_dp4a(q2, 100i32) -> emits `dp4a.s32.s32`!
```

### Memory Loads and Stores

- **CPU slices & vectors:** `F32x4::load_slice(s, off)`, `F32x4::store_slice(s, off, v)`, `F32x8::load_vec(&vec, off)`, `F32x8::store_vec(&mut vec, off, v)` (bounds-checked), plus `unsafe load_ptr` / `store_ptr` for raw addresses.
- **GPU 128-bit coalesced vector ops:** `F32x4::gpu_load_global(ptr, idx4)`, `F32x4::gpu_store_global(ptr, idx4, v)`, `F32x4::gpu_load_shared(byte_off)`, `F32x4::gpu_store_shared(byte_off, v)` — lowering directly to `ld.global.v4.f32` / `st.global.v4.f32`.

To target AVX2/FMA3 on native x86-64 builds, set `GLORIOUS_OPT=3 GLORIOUS_CPU=native` (or `GLORIOUS_CPU=x86-64-v3`).

---

## Automatic Compile-Time Struct-of-Arrays (`std::soa`)

Why does Struct-of-Arrays (SoA) matter so much?

Suppose you have a `Particle { x: f32, y: f32, z: f32, vx: f32, vy: f32, vz: f32, mass: f32 }`:
- In an Array-of-Structs (`Vec<Particle>`), consecutive `x` coordinates are 28 bytes apart. Loading 8 `x` values into an AVX2 `F32x8` register requires slow gather instructions; on a GPU, 32 threads in a warp reading `p[tid].x` touch 7 cache lines instead of 1 (triggering `GPU003` uncoalesced memory warnings!).
- In a Struct-of-Arrays, all `x` values sit contiguously in column 0, all `y` values in column 1, and so on. One aligned `vmovaps` loads 8 `x` values on CPU, and one 128-byte coalesced transaction serves an entire 32-thread GPU warp.

With Glorious's `comptime` + `for_fields`, **`std::soa` derives the entire SoA layout automatically from your normal struct** — zero macros, zero manual parallel `Vec`s, zero runtime reflection in SSA!

### CPU `SoaVec<T>`: 64-Byte AVX2-Aligned Single-Slab Columns

`SoaVec<T>` packs every column into a single 64-byte-aligned (`SOA_CPU_ALIGN = 64`) memory slab, where every column starts on a 64-byte cache-line boundary:

```glorious
use std::soa::SoaVec;
use std::simd::F32x8;

struct Particle {
    x: f32,
    y: f32,
    vx: f32,
    vy: f32,
}
impl Use<[0, *]> for Particle {}

fn step_particles(dt: f32) / {Console} {
    let mut ps: SoaVec<Particle> = SoaVec::with_capacity(64usize);
    for(0usize..16usize) { i =>
        let f = (i as i64) as f32;
        ps.push(Particle { x: f, y: f * 2.0f32, vx: 1.0f32, vy: -0.5f32 })
    };

    // Built-in AVX2 F32x8 column AXPY: x[i] += vx[i] * dt, y[i] += vy[i] * dt
    ps.axpy_col_f32x8(0usize, 2usize, dt);
    ps.axpy_col_f32x8(1usize, 3usize, dt);

    // Or map any SIMD transform directly over a column:
    ps.map_col_f32x8(2usize, fn(v: F32x8) -> F32x8 { v * F32x8::splat(0.99f32) });

    // Typed column views (`SoaCol<f32>` / `SoaColMut<f32>`) and row access work seamlessly:
    let first = ps.index(0usize);
    say(str_cat(("p0.x=", format(&first.x), " p0.y=", format(&first.y))))
}
```

Key `SoaVec<T>` features:
- **Automatic `Drop`** (plus explicit `.free()` if you want deterministic early release).
- **Row operations:** `push`, `pop`, `swap_remove`, `get`, `index`, `set`, `try_set`, `for_each`, `for_each_mut`, `from_aos`, `to_aos`.
- **Typed columns:** `col<F>(col_idx) -> SoaCol<F>`, `col_mut<F>(col_idx) -> SoaColMut<F>`, `col_slice<F>`, `col_mut_slice<F>`, `col_get`, `col_set`.
- **SIMD column accelerators:** `col_load_f32x8` / `col_store_f32x8` (and `f32x4`, `f64x4`, `i32x4`), `map_col_f32x8`, `map_col_f32x4`, `axpy_col_f32x8`.
- **Compile-time schema helpers:** `soa_column_count<T>()`, `soa_column_name<T>(i)`, `soa_column_index<T>("vx")`, `soa_column_offset<T>(i, cap, align)`.

---

## Linear VRAM SoA (`GpuSoa<T>`) and Zero-Transpose Per-Column DMA

When your data moves to a GPU, `std::soa` provides **`GpuSoa<T>`** — a **strictly linear (`Use<[1, 1]>`)** VRAM slab owner where:
- Capacity is automatically padded up to a multiple of `SOA_GPU_WARP` (32 threads).
- Every column base is aligned to `SOA_GPU_ALIGN` (**256 bytes** — matching NVIDIA L2 cache line and warp coalescing boundaries).
- **Zero-transpose per-column DMA:** Because `SoaVec<T>` on the CPU and `GpuSoa<T>` on the GPU store columns in the exact same flat layout, uploading or downloading a single column (`upload_col(0, &cpu)` or `download_col_range(0, &mut cpu, start, count)`) is a **single flat `memcpy`/DMA transfer** — never copying untouched columns across PCIe!

### Effect-Swappable `GpuMemoryBackend` and CPU Simulation

`GpuSoa<T>` performs VRAM allocation and DMA through the `[1, 1]` algebraic effect `GpuMemoryBackend`:

```glorious
pub effect GpuMemoryBackend {
    [1, 1] gpu_mem_alloc(bytes: usize, align: usize) -> u64
    [1, 1] gpu_mem_free(dptr: u64) -> ()
    [1, 1] gpu_mem_htod(dst_dev: u64, src_host: usize, bytes: usize) -> ()
    [1, 1] gpu_mem_dtoh(dst_host: usize, src_dev: u64, bytes: usize) -> ()
}
```

That means you can test your entire `GpuSoa<T>` upload/download pipeline on any CPU-only CI machine using `with_cpu_sim_vram(&mut stats)` — verifying alignment, byte counts, and zero leaked allocations before touching hardware:

```glorious
use std::soa::{SoaVec, GpuSoa, SimVramStats, with_cpu_sim_vram};

fn demo_gpu_soa(cpu: &mut SoaVec<Particle>) -> SimVramStats {
    let mut stats = SimVramStats::new();
    with_cpu_sim_vram(&mut stats) {
        // Linear fluent pipeline: each step consumes and returns `GpuSoa<Particle>`
        let gpu = GpuSoa::from_cpu(cpu);
        // Download ONLY column 0 (`x`) — zero-transpose per-column DMA!
        let gpu = gpu.download_col(0usize, cpu);
        // Strictly linear: omitting `gpu.free()` is a compile-time error!
        gpu.free()
    };
    stats
}
```

### Passing `GpuSoaView<T>` / `GpuSoaMutView<T>` Into `#[gpu_kernel]`

Inside a GPU kernel, you pass a tiny 16-byte copyable `GpuSoaView<T>` or `GpuSoaMutView<T>` descriptor (`base: u64, cap: u32, len: u32`):

```glorious
use std::gpu::global_id_x;
use std::soa::GpuSoaMutView;

#[gpu_kernel]
pub fn integrate_soa(particles: GpuSoaMutView<Particle>, dt: f32) {
    let i = global_id_x();
    when(i < particles.len()) {
        let x: f32 = particles.get_col(0u32, i);
        let vx: f32 = particles.get_col(2u32, i);
        particles.set_col(0u32, i, x + vx * dt)
    }
}
```

Every `get_col` / `set_col` computes the column offset from compile-time `for_fields` metadata, emitting coalesced stride-1 warp loads (`ld.global.f32`) with zero AoS striding and zero `.local` spills!

---

## Common Pitfalls

1. **Passing the wrong column index or field type to `col<F>(col_idx)`.** Column indices follow struct field declaration order (`0`, `1`, `2`, ...). Use `soa_column_index<T>("vx")` when you want symbolic lookup.
2. **Forgetting `gpu.free()` on `GpuSoa<T>`.** `GpuSoa<T>` is `Use<[1, 1]>`: the compiler rejects any path that drops it without freeing it.
3. **Mixing `F32x8` tail elements when `len` isn't a multiple of 8.** `SoaVec::map_col_f32x8` and `axpy_col_f32x8` automatically handle scalar tail elements for you — prefer them over manual loops when transforming whole columns.

> **Coming from CUDA or Rust?**
> - **From CUDA:** No more writing parallel `float* d_x, float* d_y, float* d_vx, float* d_vy` kernel parameter lists or forgetting `cudaFree` on error paths. One `GpuSoa<Particle>` owns the 256B-aligned VRAM slab linearly, and `GpuSoaMutView<Particle>` passes a single 16-byte descriptor to the kernel.
> - **From Rust:** No `soa_derive` proc-macro crate needed — `std::soa` works out of the box on any `Use<[0, *]>` struct via `comptime` + `for_fields`.

Run `book/examples/ch10_simd_soa.glorious` to test `F32x4`/`F32x8`/`Mask4`/`I8x4`, `SoaVec<Particle>` AVX2 AXPY, and linear `GpuSoa<Particle>` zero-transpose per-column DMA under `with_cpu_sim_vram`.

Next, Chapter 11 takes us inside `#[gpu_kernel]` and Glorious's safe-by-default `std::gpu` abstractions.
