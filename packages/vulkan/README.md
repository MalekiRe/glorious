# `packages/vulkan` — Full Idiomatic Vulkan 1.4 Bindings for Glorious

Generated directly from Khronos [`vk.xml`](spec/vk.xml) by the pure-Glorious **`vkgen`** generator ([`gen/`](gen/)), extracting maximum registry metadata into Glorious's type system.

## Coverage (Vulkan 1.0–1.4 + 484 Extensions)

- **63 handles** with `#[repr(C)]` dispatchable (`usize`) / non-dispatchable (`u64`) layouts and `Handle` trait (`ObjectType` discriminator from `objtypeenum`)
- **363 enums** (`#[repr(C)] i32` newtypes with `VkResult::into_result()`)
- **276 bitmasks** (32-bit `Flags` and 64-bit `Flags2`, all implementing Glorious `Bits` for `|`, `&`, `^`, `~` plus `contains` / `intersects` / `is_empty`)
- **1,791 structs & unions**:
  - Automatic `sType` population in `new()` from `values="VK_STRUCTURE_TYPE_..."`
  - Compile-time verified `pNext` chains via `trait Extends<Target>` + `push_next<T, E: Extends<T>>` from `structextends="..."`
  - `ReturnedOnly` marker trait from `returnedonly="true"`
  - Typed slice/count builders (`with_*(&[T])`) from `len="..."`
  - Aligned opaque storage with zero-cost typed member accessors for C unions and packed `u32` words for bitfield structs
- **838 active commands** across isolated `EntryTable`, `InstanceTable`, and `DeviceTable` dispatch tables backed by a zero-SDK-dependency cross-platform dynamic loader ([`native/vk_dispatch.c`](native/vk_dispatch.c)):
  - Windows: `LoadLibraryA("vulkan-1.dll")`
  - Linux: `dlopen("libvulkan.so.1" / "libvulkan.so")`
  - macOS: `dlopen("libvulkan.1.dylib" / "libMoltenVK.dylib")`

## Idiomatic Glorious Safe Layer (`vulkan::safe`)

- **Linear `Use<[1, 1]>` resource handles** (`VkEntry`, `VkInstance`, `VkDevice`, `VkBuffer`, `VkImage`, `VkImageView`, `VkShaderModule`, `VkPipelineLayout`, `VkPipeline`, `VkRenderPass`, `VkFramebuffer`, `VkCommandPool`, `VkDescriptorSetLayout`, `VkDescriptorPool`, `VkFence`, `VkSemaphore`, `VkSampler`, `VkDeviceMemory`, `VkSurfaceKHR`, `VkSwapchainKHR`) — forgetting to destroy a resource is a compile-time error (`E0302`).
- **Typestated `CmdRecorder<PassState, Level, Queues>`** enforcing `vk.xml`'s `renderpass="inside|outside|both"`, `cmdbufferlevel="primary|secondary"`, and `queues="graphics|compute|transfer"` statically at compile time.
- **`externsync="true"`** modeled via `&mut` borrows.
- **Two-call slice enumerations** returning `Result<Vec<T>, VkResult>`.
- **Scoped effect-polymorphic trailing-block combinators**: `record_commands`, `with_render_pass`, `with_rendering`, `with_mapped_memory`.

## Regenerating from `vk.xml` & Running Tests

```powershell
# 1. Build pure-Glorious vkgen
cd packages/vulkan/gen
glorious-build build --release

# 2. Regenerate raw/ and native/vk_dispatch.c from spec/vk.xml
cd ..
./gen/target/bin/vkgen spec/vk.xml .

# 3. Build and run ABI + live Vulkan loader tests
glorious-build build --bin vulkan_tests
./target/bin/vulkan_tests
```
