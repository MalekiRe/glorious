# Working on Glorious

Guidelines for contributors and coding agents working in this repository.

## Repository Layout

The repository root contains 5 top-level directories plus `README.md` and `Makefile` (see [ARCHITECTURE.md](ARCHITECTURE.md) for the full pipeline):

- `compiler/` — Self-hosted Glorious compiler (`glorious2.glorious`, `gloriousc.glorious`, `front/`, `stage2/`, `native/`), native runtime (`runtime/`), zero-Lean C99 bootstrap (`bootstrap/`), sandboxed Rust bytecode VM (`vm/`), and offline Lean 4 Core IR soundness proofs (`proofs/`).
- `library/` — Prelude (`library/prelude/`) and ~70 standard library modules (`library/std/`), all written in Glorious.
- `packages/` — Pure-Glorious dev tools (`packages/tools/`: `build`, `lsp`, `fmt`, `doc`, `patch`, `gpu_inspect`, `bindgen`, `android`), Covey ECS (`packages/covey/`), Glorious Iroh & QUIC v1 (`packages/iroh/`), and standalone examples (`packages/examples/`).
- `tests/` — Verification scripts (`tests/verify.sh`, `tests/ci/`), formal programs (`tests/formal/`), GPU emission/diagnostic suites (`tests/gpu/`), benchmarks (`tests/bench/`), spec conformance (`tests/conformance/`), fuzzing (`tests/fuzz/`), and release packaging (`tests/release/`).
- `docs/` — Language & stdlib specifications (`docs/specs/`), The Glorious Book (`docs/book/`), interactive website & WASM playground (`docs/site/`), and architecture/design docs.

## Compiler Invocation & Syntax Conventions

Locate the self-hosted Stage 2 compiler via `GLORIOUS` (or `./build/bootstrap/glorious2`, or `glorious2-base` on `PATH`):

```sh
glorious2 check|core|ssa|ir|c|ptx|spirv|wgsl|wasm|x86|native FILE.glorious [-o OUT] --library library
```

- Always use modern slash-separated effect row syntax: `/ E`, `/ A + E`, or `/ {}` (never legacy brace-bar effect rows).
- When writing or running heavy builds/tests locally, keep the machine responsive and CPU-safe:
  - Always set `SKIP_GPU=1` unless explicitly running hardware GPU tests on a dedicated GPU machine.
  - Prefix heavy builds with `ulimit -c 0; nice -n 19 ionice -c 3`.

## Testing Policy (Mandatory Before Merging or Pushing)

**Run the full CPU-safe test suite before merging or pushing. Do NOT commit failing tests or skip verification.**

1. **Fast iteration while editing:** compile and run targeted checks first (`glorious2 check ...`, `sh tests/ci/test-<area>.sh`, or `sh tests/verify.sh` for all 6 CPU-safe Stage 2 gates).
2. **Full verification gate before merging/pushing:**
   ```sh
   SKIP_GPU=1 make test
   ```
   This runs:
   - `make test-core` — Gen1 → Gen2 → Gen3 fixed-point bootstrap (`CORE_IDENTICAL_OK` + `BC_IDENTICAL_OK`), Stage 2 gates (self-hosted `core_check.glorious`, C99 backend, LLVM native suite, direct x86-64 native suite, `glorious-build` tests, `glorious-lsp` tests), `glorious-doc`, and `doccheck.sh`.
   - `make test-tools` — diagnostics, live hotpatching (`test-hotpatch.sh`), `comptime`, `async`, `intrinsics`, `simd`, `soa`, `bindgen`, DWARF `-g` (`test-debug.sh`), prelude polish, stdlib audit, and compiler audit.
   - `make test-wasm` & `make test-browser` — WebAssembly 1.0 + WASI, browser host & WebGPU WGSL glue, cross-compilation (`test-cross.sh`, `test-win-cross.sh`).
   - `make test-iroh` & `make test-book` — Glorious Iroh/QUIC v1 suite and all 20 chapters of The Glorious Book.
   - `make test-gpu-cpu` — CPU-only PTX/SPIR-V/WGSL emission, diagnostics, `gpu_alloc`/`HostcallServer` CPU tests, and `glorious-gpu-inspect` (`SKIP_GPU=1`, zero GPU hardware execution).
3. **If you modify `compiler/proofs/`:** also run `make proofs` (`cd compiler/proofs && lake build -R`) and ensure 0 `sorry` and 0 warnings.
4. **If you modify `compiler/vm/`:** also run `cd compiler/vm && cargo test`.

Never commit code with failing tests, and never rely solely on ad-hoc scratch checks as a substitute for running the test suite.
