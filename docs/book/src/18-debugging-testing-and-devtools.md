# Chapter 18: Debugging, Testing, and DevTools

A systems language lives or dies by its daily developer experience. Glorious ships a complete, pure-Glorious toolchain (`~30.2k LOC` across `packages/tools/build`, `lsp`, `fmt`, `doc`, `lint`, `patch`, `gpu_inspect`, `bindgen`, `android`, and `verify`), exact `file:line:col` runtime panics with symbolized stack backtraces, composite DWARF v4 debug info with `glorious-gdb` / `glorious-lldb` pretty-printers, an official VS Code extension (`editors/vscode/`), and a 3-way differential compiler fuzzer with AddressSanitizer and UndefinedBehaviorSanitizer.

---

## Runtime Panics, Symbolized Backtraces, & `glorious-gdb` / `glorious-lldb`

### Exact `file:line:col` Panics & Native Stack Backtraces

Runtime safety checks (array/slice/Vec out-of-bounds indexing with exact `len` and `idx`, division/remainder by zero, checked integer overflow, invalid UTF-8 slice boundaries, explicit `abort(...)`) report the exact `file:line:col` source site and a symbolized native stack backtrace (set `GLORIOUS_BACKTRACE=0` to suppress backtraces):

```text
panic at src/main.glorious:14:5: index out of bounds: the len is 3 but the index is 5
stack backtrace:
   0: arr_get
   1: main
```

### Composite DWARF v4 & `glorious-gdb` / `glorious-lldb` Pretty-Printers

Pass `-g` or `--debug` (or set `GLORIOUS_DEBUG=1`) to `glorious2 native` or `glorious2 ir` to emit full LLVM DWARF v4 debug metadata (`DW_AT_producer = "glorious2"`, `!llvm.dbg.cu`, `DISubprogram`, composite struct/enum types, and exact line/column `DILocation` records — including propagated source spans for synthetic closures like `%lam_`, `%while_`, and `%match_`).

Launch `glorious-gdb` or `glorious-lldb` (`tools/debug/`) to automatically load Glorious's Python pretty-printers for `String`, `&str`, `Vec<T>`, `&[T]`, `Option<T>`, `Result<T, E>`, `HashMap<K, V>`, and `BTreeMap<K, V>`:

```bash
# Compile with composite DWARF v4 debug info (works at -O0 and with GLORIOUS_OPT=2!):
glorious2 native -g app.glorious -o ./app

# Debug interactively with automatic Glorious pretty-printers:
glorious-gdb ./app
glorious-lldb ./app

# Or run batch commands directly:
glorious-gdb --batch \
    -ex "break app.glorious:14" \
    -ex "run" \
    -ex "info locals" \
    -ex "backtrace" \
    ./app
```

Debug and non-debug builds are automatically isolated inside the compiler build cache (`dbg` vs. `nodbg` in the cache key), so toggling `-g` never serves stale object files.

---

## Project Management & Workspaces: `glorious-build`

`glorious-build` (`packages/tools/build/`) manages single packages, multi-crate workspaces, dependency resolution, testing, formatting, documentation, cross-compilation, and Android APKs.

### Essential Commands

| Command | What It Does |
|---|---|
| `glorious-build new NAME [--lib]` | Scaffolds a new binary or library package with `Glorious.toml` |
| `glorious-build build [-p PKG] [--release] [--bin NAME] [--target TRIPLE]` | Compiles package or workspace member into `target/` |
| `glorious-build run [-p PKG] [--release] [--bin NAME] [--] [ARGS...]` | Builds and executes the binary |
| `glorious-build check [-p PKG] [--target TRIPLE]` | Fast front-end type/effect/linearity check without linking |
| `glorious-build test [-p PKG] [--release] [--list] [--filter PAT]` | Discovers & runs `#[test]` functions (lib, submodules, bin) and `tests/*.glorious` with crash isolation & timing |
| `glorious-build bench [-p PKG] [--list] [--filter PAT]` | Discovers & runs `#[bench]` benchmarks (`src/` + `benches/*.glorious`) with warmup & `ns/iter` throughput |
| `glorious-build tree [-p PKG]` | Prints the resolved dependency graph |
| `glorious-build fmt [-p PKG] [--check]` | Formats sources via `glorious-fmt` (`--check` exits 1 in CI on diffs) |
| `glorious-build doc [-p PKG] [--markdown] [--out DIR]` | Generates searchable `glorious-doc` v2 HTML or Markdown API docs |
| `glorious-build targets` | Lists all 11 cross-compilation targets and detected host toolchains |
| `glorious-build update [-p PKG] [NAME...]` | Refreshes `Glorious.lock` |
| `glorious-build clean` | Removes build artifacts in `target/` |

### Declarative C/C++ Builds (`[native]`), `build.glorious`, & Git Monorepos

Real-world systems projects often bundle C/C++ helpers, pre-build code generators, or monorepo git dependencies. `glorious-build` handles all three natively without shell scripts:

```toml
[package]
name = "media_app"
version = "0.1.0"

[dependencies]
# Git monorepo support: explicit `subdir` OR automatic package-name discovery!
audio_core = { git = "https://github.com/org/monorepo.git", tag = "v1.2", subdir = "crates/audio_core" }

[native]
sources = ["native/codec.c", "native/dsp.cpp"]
include-dirs = ["native/include"]
defines = ["ENABLE_SIMD=1"]
cflags = ["-Wall"]
cxxflags = ["-std=c++20", "-Wall"]
link-args = ["-Wl,--as-needed"]

[target.linux.native]
links = ["asound"]

[target.windows.native]
links = ["winmm"]
```

- **Declarative `[native]` / `[target.<os>.native]`:** Compiles `.c`/`.cpp` sources incrementally with caching and forwards object files, `-L`, `-l`, and `--link-arg` flags straight into `glorious2 native` (automatically invalidating caches when native objects change).
- **Portable `build.glorious` pre-build scripts:** Place a `build.glorious` file next to `Glorious.toml` to run pure-Glorious codegen, probe system libraries, or emit link directives portably on Linux, macOS, and Windows (zero POSIX `env`/shell dependency).
- **Git monorepo `subdir = "..."` + auto-discovery:** Reference any sub-package inside a git monorepo either explicitly via `subdir` or automatically by matching `[package].name`.

### Workspaces and Reproducible Lockfiles

A workspace `Glorious.toml` shares a single `<workspace>/target` directory and lockfile across members:

```toml
[workspace]
members = ["crates/core", "crates/server", "crates/cli"]

[profile.dev]
opt-level = 0

[profile.release]
opt-level = 3
lto = "thin"
```

Dependencies support path (`{ path = "../core" }`), git (`{ git = "...", tag = "v1.0" }` or `branch`/`rev`), and registry (`"0.3"`) entries, pinned in **`Glorious.lock` (version 2)** with **BLAKE3 checksums** for fetched packages.

In CI and air-gapped environments, enforce reproducibility with global flags:
- `--locked` — fails if `Glorious.lock` is missing or out of date without modifying it.
- `--offline` — forbids network `git clone`/`fetch`.
- `--frozen` — combines `--locked --offline`.

---

## IDE Support: `glorious-lsp` + VS Code, Neovim, & Zed

`packages/tools/lsp/` implements a fast, pure-Glorious in-process Language Server Protocol (`glorious-lsp`) server speaking standard stdio JSON-RPC (`Content-Length` framing, UTF-16 positions, full-text sync) — with **zero scratch files** written to your workspace.

Supported editor capabilities out of the box:
- **Instant in-process diagnostics & cross-package resolution:** Runs Stage-2 `front` syntax, name, type, effect, and use checking directly in-process as you type, automatically resolving `Glorious.toml` + `Glorious.lock` path, registry, and cached git dependencies (including monorepo `subdir`).
- **Glorious-native hover cards & inlay hints:** Hover shows full type signatures, effect rows (`/ {Console}`, `/ {}`, `/ E`), ownership/linearity multiplicity (`Use<[1, 1]>` linear, `Use<[0, 1]>` affine, `Use<[0, *]>` copy), and doc comments, paired with inline type/effect inlay hints.
- **Navigation & quick fixes:** Go to definition, go to type definition, cross-package references, workspace symbol search, rename, auto-import completions & code-action quick fixes, lint quick fixes (`GLINT001`/`006`/`008`/`009`), semantic tokens, and `glorious-fmt` formatting.
- **Official Editor Integrations (`editors/`):** Ready-to-package VS Code extension in `editors/vscode/` (TextMate grammar, language config, LSP client, inlay hints) plus drop-in Neovim 0.11+ (`vim.lsp.config`) and Zed configurations documented in [`editors/README.md`](../../editors/README.md).

---

## Code Formatting (`glorious-fmt`), Linting (`glorious-lint`), & Documentation (`glorious-doc` v2)

### `glorious-fmt`

`packages/tools/fmt/` implements a Wadler-Lindig style formatter targeting a **100-column line width**, 4-space indentation, preserved comments, and at most one blank line between items.

```bash
# Format files in place:
glorious-fmt src/main.glorious src/util.glorious

# Check formatting in CI (lists files that would change and exits 1):
glorious-fmt --check src/*.glorious

# Format stdin -> stdout (used by editors):
glorious-fmt - < src/main.glorious
```

**Error-tolerant formatting:** Any top-level item containing an unfinished syntax error is preserved byte-for-byte while the rest of the file formats cleanly — so save-on-format in `glorious-lsp` never clobbers half-typed code.

### `glorious-lint`

`packages/tools/lint/` catches non-idiomatic patterns (`GLINT001`..`GLINT014` — redundant `if ... else { () }`, unused `let mut`, `while({ true })`, legacy effect-row syntax, etc.) with structured `--json`, `--deny-warnings`, `--allow`, inline `#[lint::allow(GLINT001)]` attributes, and automatic **`--fix` / `--diff`** rewrites:

```bash
glorious-lint --deny-warnings src/
glorious-lint --diff src/main.glorious
glorious-lint --fix src/main.glorious
```

### `glorious-doc` v2

`packages/tools/doc/` parses public items, `///` doc comments, and namespaced `#[doc::hidden]` attributes using `front::syntax`, `front::names`, and `front::attrs` to generate `rustdoc`-quality interactive HTML documentation:
- **Glorious-native UI:** Color-coded effect pills (`/ {Console}`, `/ {}`), linearity badges (`Use<[1, 1]>`), clickable `[src]` source-file anchors, and instant client-side fuzzy search supporting `/Effect` and `linear` filters!

```bash
# Generate interactive HTML docs (`index.html`, `all.html`, per-module `.html`, `[src]` views, `search.json`):
glorious-doc src/ target/doc

# Or emit Markdown documentation pages:
glorious-doc --markdown src/ target/doc-md
```

---

## Compiler Hardening: 3-Way Differential Fuzzing + ASan/UBSan

How do we keep seven backends bug-free while iterating fast? `tests/ci/fuzz-diff.sh` runs a deterministic **3-way differential fuzzer** that synthesizes complex random Glorious programs exercising nested structs, enums, checked arithmetic, recursion, closures, `[1, 1]` and `[0, 0]` algebraic effects, linear `Use<[1, 1]>` and affine `Use<[0, 1]>` values, `Vec`/arrays, `f64`, and exit codes — then compiles and executes every program across **three completely independent backends**:

1. **LLVM 22 native backend** (`glorious2 native`)
2. **Direct pure-Glorious x86-64 ELF backend** (`GLORIOUS_BACKEND=x86 glorious2 native`)
3. **Portable C99 backend** (`glorious2 c` + `clang -O1 -std=c99`)

It asserts **identical exit codes and byte-for-byte identical stdout** across all three — and additionally compiles `ASAN_N` cases with Clang **`-fsanitize=address,undefined`** to catch any memory or UB bug in codegen or the runtime!

```bash
# Run 50 differential fuzz programs (10 under ASan+UBSan) with a custom seed:
FUZZ_N=50 ASAN_N=10 FUZZ_SEED=42 sh tests/ci/fuzz-diff.sh
```

---

## Common Pitfalls

1. **Forgetting `--frozen` in CI release builds.** Adding `--frozen` to `glorious-build build --release --frozen` guarantees CI never silently mutates `Glorious.lock` or pulls unpinned network commits.
2. **Debugging an optimized binary when inspecting local variables.** `-g` works at `GLORIOUS_OPT=2` for stack traces and line numbers, but use `GLORIOUS_OPT=0 glorious2 native -g` when stepping line-by-line in `gdb`.

That wraps up **Part V**. In **Part VI**, we open the hood of the self-hosted compiler, walk through the Lean 4 formal soundness proofs, and finish with a compact quick-reference appendix.
