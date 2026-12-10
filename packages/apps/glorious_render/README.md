# `glorious_render`

Hybrid CPU SIMD (`F32x4` + 64B-aligned `SoaVec<Sphere>`) & zero-`unsafe` GPU (`GpuSlice` / `BlockToken` / `SmemArena`) path tracer in pure Glorious.

## CPU Renderer (`main.glorious`)

- Stores scene spheres in a 64-byte aligned `std::soa::SoaVec<Sphere>` and checks every column's alignment at runtime.
- Intersects 4 spheres simultaneously per SIMD step using `std::simd::F32x4` (`sub`, `mul`, `fma`, `sqrt`).
- Splits scanlines across OS worker threads (`std::thread::{spawn_os, join_os}`).
- Renders shadows, multi-bounce metallic reflections, checkerboard floor, sky gradient, 2x2 supersampling AA, Reinhard tone mapping, and gamma 2.0 correction into valid PPM (`P6` binary or `P3` ASCII).

```sh
glorious_render -w 320 -h 180 -t 4 --spp 2 -o /tmp/scene.ppm
```

## Zero-`unsafe` GPU Kernel (`gpu_kernel.glorious`)

- Contains **zero `unsafe`** blocks.
- Stages scene spheres from `GpuSlice<f32>` into shared memory (`SmemArena` + `SmemView<f32, Dirty>` -> `publish_block(blk, smem_dirty)` with linear `BlockToken<Phase0>`), then traces rays and writes gamma-corrected RGB to `GpuMutSlice<f32>`.
- Compiles cleanly (CPU-only) to both **NVIDIA PTX (`sm_86`)** (with zero `.local` spills) and **WebGPU WGSL**.
