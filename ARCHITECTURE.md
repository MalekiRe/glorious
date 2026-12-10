# Glorious Repository Architecture

This document maps every top-level directory in the repository and how the compiler pipeline fits together.

## Repository Layout

```text
.
├── compiler/            # Self-hosted Stage 2 Glorious compiler
│   ├── glorious2.glorious   # Full driver (front + stage2 + native build/link)
│   ├── gloriousc.glorious   # Pure standalone compiler (no clang / Process effect)
│   ├── glorious2.sh         # Helper wrapper for building & running glorious2
│   ├── front/               # Frontend: lex -> syntax -> names -> types -> uses -> hir -> render (Ariadne)
│   ├── stage2/              # Middle-end & Backends:
│   │   ├── compile/         #   CLI & pipeline orchestration
│   │   ├── comptime/        #   Pure effect-checked compile-time evaluator
│   │   ├── core/            #   Core IR & binary serialization
│   │   ├── direct/          #   Direct HIR -> Core lowering
│   │   ├── lower/           #   Core IR lowering & layout helpers
│   │   ├── ssa/             #   SSA IR + optimizer (GVN, LICM, SROA, inlining, vectorization)
│   │   ├── native/          #   LLVM 22 bitcode emitter + DWARF debug info
│   │   ├── x86/             #   Direct x86-64 machine code + ELF64 backend
│   │   ├── cgen/            #   Portable C99 backend (for zero-dep bootstrapping)
│   │   ├── cuda/            #   Direct NVIDIA PTX (sm_80..sm_120a) GPU kernel backend
│   │   ├── spirv/           #   Direct Vulkan SPIR-V GPU kernel backend
│   │   ├── wgsl/            #   Direct WebGPU WGSL shader backend
│   │   ├── wasm/            #   Direct WebAssembly 1.0 + WASI + JS/TS bindgen backend
│   │   └── formal/          #   Self-hosted Core IR invariant validator
│   ├── native/              # Incremental object cache, parallel clang/lld & cross-target driver
│   └── checks/              # Standalone front-end check drivers & Lean oracle scripts
├── library/             # Standard library (written in Glorious)
│   ├── prelude/             #   Core types, control flow (if/while/loop/match), Vec, String
│   └── std/                 #   ~70 modules: reactor, task, net, fs, simd, soa, gpu, gpu_alloc,
│                            #   gpu_hostcall, wasm, browser, android, comptime, reflect, hot,
│                            #   atomic, ptr, mem, hint, bits, json, sync, ...
├── runtime/             # Native runtime (`libglorious_rt.a`)
│   ├── rt.glorious          #   Core allocator, fiber/effect runtime, host effects
│   ├── intrinsics.c         #   Hardware atomics, fences, volatile/unaligned ops
│   ├── hotpatch.c           #   Zero-overhead live binary hotpatcher (ptrace/mprotect)
│   └── switch*.S            #   Fast context-switch assembly (x86-64, aarch64)
├── tools/               # Standalone developer tools (written in Glorious)
│   ├── build/               #   glorious-build (packages, workspaces, tests, cross, Android APK)
│   ├── lsp/                 #   glorious-lsp (Language Server Protocol)
│   ├── fmt/                 #   glorious-fmt (formatter)
│   ├── doc/                 #   glorious-doc (documentation generator)
│   ├── patch/               #   glorious-patch (live binary hotpatching CLI)
│   ├── gpu_inspect/         #   glorious-gpu-inspect (PTX profiler & occupancy inspector)
│   ├── bindgen/             #   glorious-bindgen (C header importer via clang AST JSON)
│   └── android/             #   Multi-ABI Android APK build & signing scripts
├── packages/            # Showcase libraries written in Glorious
│   ├── covey/               #   Covey ECS (compile-time queries, relations, time-travel, UI, MCP)
│   └── iroh/                #   Glorious Iroh & QUIC v1 (RFC 9000/9001/9002, TLS 1.3, STUN/DISCO/Relay)
├── Glorious/            # Lean 4 formal semantics & Stage 1 reference compiler
├── vm/                  # Rust bytecode virtual machine (`glorious-vm`)
├── book/                # "The Glorious Programming Language" mdBook (20 chapters + verified examples)
├── docs/                # Design docs, decisions, and full specifications (`docs/specs/`)
├── examples/            # Small standalone Glorious example programs
├── tests/               # Language, stdlib, GPU, WASM, async, and formal test suites
├── ci/                  # End-to-end verification and test-suite runner scripts
├── bootstrap/           # Zero-dependency C99 bootstrap seed (`gloriousc-bootstrap.c`) & scripts
├── bench/               # Compiler & runtime benchmarks
├── conformance/         # Spec conformance matrix
├── fuzz/                # 3-way differential fuzzer (VM / C99 / LLVM / x86-64)
└── release/             # Release packaging scripts
```

## Compilation Pipeline

```text
Source (.glorious)
  └─► compiler/front/lex       (tokens + spans)
  └─► compiler/front/syntax    (CST with recovery)
  └─► compiler/front/names     (module tree & name resolution)
  └─► compiler/front/types     (bidirectional inference, traits, effect rows, unsafe checks)
  └─► compiler/front/uses      (linear Use<[min, max]>, borrow checking, alias exclusivity)
  └─► compiler/front/hir       (desugared HIR)
  └─► compiler/stage2/direct   (monomorphization, comptime evaluation, Core IR + layouts)
  └─► compiler/stage2/ssa      (SSA IR + optimizations + GPU/SIMD lowering)
        ├─► compiler/stage2/native  -> LLVM 22 bitcode -> clang/lld (Linux, macOS, Windows, Android)
        ├─► compiler/stage2/x86     -> ELF64 x86-64 (zero-LLVM native backend)
        ├─► compiler/stage2/cgen    -> portable C99 (bootstrap backend)
        ├─► compiler/stage2/wasm    -> WebAssembly 1.0 + WASI + JS/TS bindgen
        ├─► compiler/stage2/cuda    -> NVIDIA PTX (sm_80..sm_120a)
        ├─► compiler/stage2/spirv   -> Vulkan SPIR-V
        └─► compiler/stage2/wgsl    -> WebGPU WGSL
```
