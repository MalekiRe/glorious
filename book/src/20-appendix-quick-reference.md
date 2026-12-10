# Chapter 20: Appendix — Quick Reference

Bookmark this chapter as a desk reference while writing Glorious day to day.

---

## 1. Syntax Cheatsheet

```glorious
// Bindings & constants
let x: i64 = 42;
let mut count: usize = 0;
const TABLE: [i64; 4] = comptime { [1, 4, 9, 16] };

// Structs, enums, multiplicities
struct Vec2 { x: f32, y: f32 }
impl Use<[0, *]> for Vec2 {}          // Copyable POD

struct TxToken { id: usize }
impl Use<[1, 1]> for TxToken {}       // Strictly linear (must consume once!)

enum Status { Ready, Busy(u32), Failed(String) }

// Unified Bool / Option / Result control flow (parens required!)
if(a > 0) { "pos" } else { "non-pos" }
if(is_vip) { commit_fast(tx) } or { if(ok) { commit(tx) } } else { rollback(tx) }
when(opt) { v => say(format(&v)) }
let port = env_port() and { s => parse_u16(s) } or { fallback } else { 8080u16 };
if(not(ready)) { wait() } else { () }
match(status) {
    Status::Ready => 0,
    Status::Busy(n) => n as i64,
    Status::Failed(_) => -1,
}

// Loops & first-class labels
while({ i < n }) { work(i); i = i + 1 }
for_n(n) { i => work(i) }
for_range(lo, hi) { i => work(i) }
for_n_break(n) { i => when(done(i)) { break(()) } }
let total = fold_n(n, 0i64) { acc, i => acc + (i as i64) };
@outer { when(stop) { break_at(42, @outer) }; 0 }
return(Err("bad"), @my_fn)
let v = try(res, @my_fn);             // Label-based `?` equivalent

// Explicit tail call & scoped cleanup
tail recurse(next_state)
defer arena.free();

// Algebraic effects & handlers
effect Log { [1, 1] write_log(msg: String) -> () }
effect Yield { yield(i64) }

fn run_logged<T, e: EffectRow>(body: fn() -> T / {Log | e}) -> T / {| e}
where T: Use<[1, 1]> {
    handle body() {
        write_log(msg) => { ...; () }
    }
}

// Variadic Spread tuples
impl<H, ..R> MyTrait for (H, ..R) where H: MyTrait, (..R): MyTrait {
    fn go(t: (H, ..R)) {
        let (head, ..rest) = t;
        <H as MyTrait>::go(head);
        <(..R) as MyTrait>::go((..rest))
    }
}

// Comptime & structural metaprogramming
fn pow(comptime N: usize, x: i64) -> i64 { if(N == 0) { 1 } else { x * pow(N - 1, x) } }
for_fields(&v) { name, field => ... }
for_fields_mut(&mut v) { name, field => ... }
unroll(4usize) { i => ... }
comptime_assert(size_of<Header>() == 16usize, "bad ABI");

// GPU kernels & C/WASM FFI
#[gpu_kernel] #[smem(1024)] #[launch_bounds(256)]
pub fn my_kernel(a: GpuSlice<f32>, out: GpuMutSlice<f32>) { ... }

#[link(name = "m")]
extern "C" { fn hypot(x: f64, y: f64) -> f64; }

#[export_name = "add_i64"]
pub extern "C" fn add_i64(a: i64, b: i64) -> i64 { a + b }
```

---

## 2. Quantitative Ownership Multiplicity Table

| Bound | Meaning | Satisfied By | Typical Callee Permission |
|---|---|---|---|
| `Use<[0, *]>` | Unrestricted (Copy + Drop) | Copy types only | May copy any number of times or drop |
| `Use<[0, 1]>` | Affine (default on generics) | Copy + Affine (`Drop`) | May move once or drop; cannot copy |
| `Use<[1, 1]>` | **Linear (most general generic bound!)** | **Copy + Affine + Linear** | Must consume **exactly once** on every path |

Rule of thumb for generic signatures:
- Need to drop or ignore `T`? Leave `T` unconstrained (`Use<[0, 1]>`).
- Need to copy `T` freely? Add `where T: Use<[0, *]>`.
- Just forwarding/wrapping `T` once so it works on linear types too? Add `where T: Use<[1, 1]>`.

---

## 3. Standard Library Module Map

| Module | Key Exports |
|---|---|
| **Prelude** (auto-imported) | `Result`, `Option`, `Bool`, `if`/`else`/`and`/`or`/`not`/`when`/`match`, `loop`/`while`/`for_n`/`for_range`/`fold_n`/`map_n`, `return`/`break_at`/`try`/`ensure`, `Console`/`say`/`say_debug`/`print`, `String`/`Vec`/`str_cat`, `Spread`/`spread_split`/`spread_call`, `Use` |
| `std::host` | `run_host`, `println`/`eprintln`, `read_text`/`write_text`, `FileRead`/`FileWrite`/`Process`/`Clock`/`Sleep`/`Entropy` |
| `std::reactor` | `run_reactor`, `run_async_tasks`, `run_reactor_pool`, `spawn_fiber`, `sleep_ms`, `Epoll`, `EventFd`, `TimerFd`, `AsyncIo` |
| `std::net` | `TcpListener`, `TcpStream`, `UdpSocket`, `SocketAddr`, `IpAddr`, `Net`, `run_net`, `run_net_nonblocking` |
| `std::task` | Linear `Task<T>`, `Spawn<T>`, `TaskControl<T>`, `spawn`/`join`/`cancel_task`, `run_inline`, `run_pool`, `run_async`, `round_robin` |
| `std::comptime` | `comptime_assert`, `size_of`/`align_of`/`type_name`/`field_count` (+ `_val`/`_of`), `for_fields`, `for_fields_mut`, `unroll` |
| `std::reflect` | `type_info`, `describe`, `set_field` (privacy-respecting), `unsafe *_unchecked` |
| `std::atomic` | `Ordering`, `Atomic{I32,I64,U32,U64,Usize,Bool}`, `fence`, `compiler_fence` |
| `std::ptr` | `Ptr<T>`, `PtrMut<T>`, `volatile_read`/`write`, `read_unaligned`/`write_unaligned`, `copy_nonoverlapping`, `copy`, `write_bytes` |
| `std::mem` | Linear `MaybeUninit<T>`, `unsafe forget`, `assume_init`, `discard_uninit`, `swap`, `unsafe transmute_copy` |
| `std::hint` | `spin_loop`, `black_box`, `likely`/`unlikely`, `prefetch_read`/`write`, `unsafe assume` |
| `std::bits` | `ctz`/`clz`/`popcnt` (zero-safe), `bswap`, `to_be`/`to_le`, `rotl`/`rotr`, `widening_mul_u64`, `carrying_add_u64`, `borrowing_sub_u64` |
| `std::c` | `c_int`/`c_size_t`/`c_bool`, `c_string`, `text_at`, linear `Allocation` |
| `std::simd` | `F32x4`, `F32x8`, `F64x4`, `I32x4`, `U32x4`, `F16x2`, `Bf16x2`, `I8x4`, `Mask4`/`Mask8`/`Mask32`, `F32x32`/`U32x32` |
| `std::soa` | `SoaVec<T>` (64B CPU), linear `GpuSoa<T>` (256B VRAM), `GpuSoaView`/`MutView`, `GpuMemoryBackend`, `with_cpu_sim_vram` |
| `std::gpu` | Linear `BlockToken<P>`/`WarpToken<P>`, typestate `SmemView<T, Dirty/Ready>`/`SmemTile2D`, `SmemArena`, `GpuSlice`/`GpuMutSlice`, `SmemChannel`, `CpuSimGrid` |
| `std::gpu_alloc` | Linear `GpuArena`/`GpuSlab`, `GpuArenaDev`/`GpuSlabDev`, register-only `GpuString`, `GpuVec<T>`/`GpuVecU32`/`GpuVecF32` |
| `std::gpu_hostcall` | Linear `HostcallServer`, `HostcallRingDev`, `gpu_println_*`, `gpu_host_monotonic_ns`, `gpu_host_random_u64`, `gpu_host_{read,write}_file` |
| `std::cuda` / `std::vulkan` | Host GPU launch drivers (`CudaCtx`, `DeviceBuf`, `VkCtx`, `VkBuf`, `VkComputePipeline`) |
| `std::wasm` | `wasm_memory_*`, `wasm_println`, `wasm_monotonic_ns`, `wasm_random_u64`, `wasm_alloc_bytes`/`read_str`/`write_str`, IEEE-754 float ops |
| `std::android` | `AndroidLog`, `NativeActivity`, linear `LockedBuffer` & `Asset`, `NativeWindow`, `Looper`, `decode_input_event` |
| `std::hot` | `allow_live_patch`, `ext_field_key`, `ext_get`/`ext_set`, `ExtTable` |
| `std::collections` / `map` / `set` / `json` / `fs` / `path` / `time` / `random` / `bytes` / `hash` / `graph` / `diagnostic` | General-purpose collections, JSON, filesystem, time, RNG, hashing, graphs, and Ariadne diagnostic rendering |

---

## 4. Toolchain CLI Reference

```bash
# Compiler driver (`glorious2`):
glorious2 check FILE.glorious                         # Type/effect/linearity check only
glorious2 native [-g] FILE.glorious -o OUT [--stats]  # Native LLVM binary (default)
GLORIOUS_BACKEND=x86 glorious2 native FILE -o OUT     # Fast direct x86-64 ELF + hotpatch meta
glorious2 native FILE --target x86_64-linux-musl -o OUT
glorious2 ptx FILE.glorious --sm sm_86 -o OUT.ptx     # NVIDIA PTX (sm_80..sm_120a)
glorious2 spirv FILE.glorious -o OUT.spv              # Vulkan SPIR-V 1.5
glorious2 wgsl FILE.glorious -o OUT.wgsl              # WebGPU WGSL
glorious2 wasm FILE.glorious -o OUT.wasm              # WASI executable
glorious2 wasm --lib FILE.glorious -o OUT.wasm        # Zero-import JS/Browser library

# Build manager (`glorious-build`):
glorious-build new NAME | build [--release] [--target T] | run | check | test [--filter P]
glorious-build targets | tree | fmt [--check] | doc [--markdown] | update | clean
glorious-build android init | check | build [--release] | install | run

# Specialized production tools:
glorious-gpu-inspect FILE.glorious --arch sm_86 --check-no-spills --min-occupancy 50 [--json]
glorious-bindgen /usr/include/zlib.h --link z --verify-layout -o zlib.glorious
glorious-patch [--dry-run|--inspect|--rollback] <pid_or_bin> [v2.glorious]
glorious-vm [--dump|--bundle FILE.gbc OUT] FILE.gbc [INPUT...]
glorious-fmt [--check] FILE...    |    glorious-doc [--markdown] DIR OUT_DIR    |    glorious-lsp
```

---

## 5. Migration Quick Notes: Coming from Rust, Zig, or CUDA

### Coming from Rust
- `#[derive(Copy, Clone)]` → `impl Use<[0, *]> for T {}` (add `Clone` only if needed for non-Copy types).
- `#[must_use]` / RAII guard hoping nobody leaks → `impl Use<[1, 1]> for T {}` (compile-time guarantee).
- `if c { a } else { b }` → `if(c) { a } else { b }`.
- `if let Some(x) = o { ... }` → `when(o) { x => ... }`.
- `o.and_then(...).or_else(...).unwrap_or_else(...)` → `o and { ... } or { ... } else { ... }`.
- `x?` → `try(x, @current_fn)` or `x else { e => return(Err(e), @current_fn) }`.
- `async fn` + `.await` + `Pin` → ordinary functions with `/ {Net}` or `/ {Spawn<T>, TaskControl<T>}` handled by `run_reactor` / `run_pool`.
- `#[derive(Serialize, Debug, Reflect)]` → `std::comptime::for_fields` (compile time) or `std::reflect` (runtime, zero derives).
- `macro_rules!` 1..12-tuple impls → `impl<H, ..R> Trait for (H, ..R) where H: Trait, (..R): Trait`.

### Coming from Zig
- `comptime { ... }` works almost identically — plus Glorious enforces purity (`/ {}`) via its effect system so compile-time evaluation is guaranteed hermetic.
- `fn foo(comptime N: usize, x: i64)` specializes and eliminates dead branches just like Zig, while checking borrows and linear resource ownership across every runtime path.
- `inline for (@typeInfo(T).Struct.fields)` → `std::comptime::for_fields(&v) { name, field => ... }` and `for_fields_mut`.
- `std.MultiArrayList(T)` → `std::soa::SoaVec<T>` (64B AVX2 CPU) and `GpuSoa<T>` (256B linear VRAM).

### Coming from CUDA C++
- `__global__ void k(...)` → `#[gpu_kernel] pub fn k(...)`.
- `__shared__ float tile[32][33]` + `__syncthreads()` → `#[smem(...)]` + `SmemArena` + `SmemTile2D<f32, Dirty/Ready>` + linear `BlockToken<P>` + `publish_block(blk, tile)`.
- Raw `float*` + `n` → `GpuSlice<f32>` / `GpuMutSlice<f32>` or `GpuSoaMutView<T>`.
- `nvcc --ptxas-options=-v` + manual Nsight spreadsheet → `glorious-gpu-inspect kernels.glorious --arch sm_86 --check-no-spills --min-occupancy 50`.
- Device `printf` / lack of device allocators → `std::gpu_alloc` (`GpuArena`, `GpuSlab`, `GpuString`, `GpuVec`) + `std::gpu_hostcall` (`HostcallServer`).
