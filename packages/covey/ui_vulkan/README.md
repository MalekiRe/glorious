# `covey_ui_vulkan` — Tile-Based GPU (TBDR), Zero-Overdraw Vulkan Renderer for Covey UI

Built on `packages/vulkan` (full `vk.xml`-generated Vulkan 1.4 bindings with linear `Use<[1, 1]>` handles and typestated `CmdRecorder`) and `packages/covey/ui` (`VectorScene` + `PolygonMesh`).

## Tile-Based GPU (TBDR) & Zero-Overdraw Optimizations

1. **CPU Opaque-Rect Occlusion Culling (`batch::prepare_frame`)**: walks shapes top-to-bottom (highest `layer` first) and discards shapes completely covered by a higher opaque axis-aligned rectangle before tessellation or GPU upload, reducing TBDR tiler/binner vertex load.
2. **Dual-Pass Early-Z Inside a Single `VkRenderPass`**:
   - **Pass 1 (Opaque `a == 255`, front-to-back)**: sorted in descending `layer` order with `depth_test_enable = true`, `depth_write_enable = true`, `CompareOp::LESS`, `blend_enable = false`, and `OpExecutionMode EarlyFragmentTests` in SPIR-V — hardware Early-Z / HSR rejects occluded opaque pixels before fragment shading.
   - **Pass 2 (Translucent `0 < a < 255`, back-to-front)**: sorted in ascending `layer` order with `depth_test_enable = true`, `depth_write_enable = false`, `CompareOp::LESS`, `blend_enable = true` — translucent pixels behind higher opaque panels are also rejected by Early-Z.
3. **On-Chip Transient Tile Depth (`D16_UNORM`)**:
   - Created with `ImageUsageFlags::DEPTH_STENCIL_ATTACHMENT | ImageUsageFlags::TRANSIENT_ATTACHMENT`.
   - Prefers `MemoryPropertyFlags::DEVICE_LOCAL | MemoryPropertyFlags::LAZILY_ALLOCATED` (zero physical DRAM on Mali/Adreno/Apple/PowerVR; falls back cleanly to `DEVICE_LOCAL` on desktop GPUs).
   - Configured with `load_op = CLEAR`, `store_op = DONT_CARE` so depth never flushes out of on-chip tile SRAM.
4. **Zero-Load Background Clear**: color attachment uses `load_op = CLEAR` / `store_op = STORE` (never `LOAD`), with `emit_clear_quad = false`.
5. **Compact 16-Byte Vertices & Push Constants**: `GpuVertex2D { x, y, z, rgba8 }` (`R32G32B32_SFLOAT` + `R8G8B8A8_UNORM`) + 8-byte `ViewportPush` push constants (zero descriptor sets) + adjacent same-scissor draw-span coalescing.

## Running Tests

```powershell
cd packages/covey/ui_vulkan
glorious-build build --bin covey_ui_vulkan_tests
./target/bin/covey_ui_vulkan_tests
```
