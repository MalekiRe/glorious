# Glorious Repository Architecture

The repository root is intentionally kept to **5 top-level directories + 2 files** (`README.md`, `Makefile`):

```text
.
├── compiler/            # Compiler, runtime, VM, C99 bootstrap, and Lean 4 formal proofs
│   ├── glorious2.glorious   # Full self-hosted driver (front + stage2 + native cache/linker)
│   ├── gloriousc.glorious   # Pure standalone compiler (zero clang / zero Process effect)
│   ├── front/               # Frontend: lex -> syntax -> names -> types -> uses -> hir -> render
│   ├── stage2/              # Middle-end & 7 Backends:
│   │   ├── compile/         #   CLI & pipeline orchestration
│   │   ├── comptime/        #   Pure effect-checked compile-time evaluator
│   │   ├── core/            #   Core IR & binary serialization
│   │   ├── direct/          #   Direct HIR -> Core lowering
│   │   ├── lower/           #   Core IR lowering & layout helpers
│   │   ├── ssa/             #   SSA IR + optimizer (GVN, LICM, SROA, inlining, vectorization)
│   │   ├── native/          #   LLVM 22 bitcode emitter + DWARF debug info
│   │   ├── x86/             #   Direct x86-64 machine code + ELF64 backend
│   │   ├── cgen/            #   Portable C99 backend (zero-dep bootstrap)
│   │   ├── cuda/            #   Direct NVIDIA PTX (sm_80..sm_120a) GPU kernel backend
│   │   ├── spirv/           #   Direct Vulkan SPIR-V 1.5 GPU kernel backend
│   │   ├── wgsl/            #   Direct WebGPU WGSL shader backend
│   │   ├── wasm/            #   Direct WebAssembly 1.0 + WASI + Browser JS/TS bindgen
│   │   └── formal/          #   Self-hosted Core IR invariant validator
│   ├── native/              # Incremental object cache, parallel clang/lld & cross-target driver
│   ├── checks/              # Standalone front-end check drivers & Lean oracle scripts
│   ├── runtime/             # Native runtime (`libglorious_rt.a`: rt.glorious, intrinsics.c, hotpatch.c, switch.S)
│   ├── vm/                  # Rust bytecode virtual machine (`glorious-vm`)
│   ├── bootstrap/           # Zero-Lean C99 bootstrap scripts & pinned seed metadata (`seed.env`)
│   └── proofs/              # Lean 4 Core soundness proofs (`Glorious/`, `lakefile.lean`, `lean-toolchain`)
├── library/             # Standard library (written in Glorious)
│   ├── prelude/             #   Core types, control flow (if/while/loop/match), Vec, String
│   └── std/                 #   ~70 modules: reactor, task, net, fs, simd, soa, gpu, gpu_alloc,
│                            #   gpu_hostcall, wasm, browser, android, comptime, reflect, hot, ...
├── packages/            # Developer tools, showcase libraries, and standalone examples
│   ├── tools/               #   build, lsp, fmt, doc, patch, gpu_inspect, bindgen, android
│   ├── covey/               #   Covey ECS (compile-time queries, relations, time-travel, UI, MCP)
│   ├── iroh/                #   Glorious Iroh & QUIC v1 (RFC 9000/9001/9002, TLS 1.3, STUN/DISCO/Relay)
│   └── examples/            #   Standalone Glorious example programs
├── tests/               # Verification, CI, benchmarks, fuzzing, conformance & release scripts
│   ├── formal/              #   Core/language/effect/linearity test programs
│   ├── gpu/                 #   PTX/SPIR-V/WGSL GPU test programs
│   ├── ci/                  #   End-to-end verification suite scripts
│   ├── bench/               #   Compiler & runtime benchmarks
│   ├── conformance/         #   Spec conformance matrix
│   ├── fuzz/                #   3-way differential fuzzer (VM / C99 / LLVM / x86-64)
│   └── release/             #   Release tarball & notes scripts
├── docs/                # Documentation, specifications, book, and interactive website
│   ├── book/                #   "The Glorious Programming Language" mdBook (20 chapters + examples)
│   ├── specs/               #   Consolidated language, stdlib, core, and GSC-2 specifications
│   ├── site/                #   Interactive GitHub Pages website & in-browser playground
│   └── ARCHITECTURE.md      #   This file
├── README.md
└── Makefile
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
        ├─► compiler/stage2/spirv   -> Vulkan SPIR-V 1.5
        └─► compiler/stage2/wgsl    -> WebGPU WGSL
```
