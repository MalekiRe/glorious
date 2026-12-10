# Chapter 18: Debugging, Testing, and DevTools

A systems language lives or dies by its daily developer experience. Glorious ships a complete, pure-Glorious toolchain (`~22k LOC` across `packages/tools/build`, `lsp`, `fmt`, `doc`, `patch`, `gpu_inspect`, and `bindgen`), full DWARF v4 debug info for `gdb`, and a 3-way differential compiler fuzzer with AddressSanitizer and UndefinedBehaviorSanitizer.

---

## DWARF v4 Debugging (`-g` / `--debug`)

Pass `-g` or `--debug` (or set `GLORIOUS_DEBUG=1`) to `glorious2 native` or `glorious2 ir` to emit full LLVM DWARF v4 debug metadata (`DW_AT_producer = "glorious2"`, `!llvm.dbg.cu`, `DISubprogram`, and exact line/column `DILocation` records — including propagated source spans for synthetic closures like `%lam_`, `%while_`, and `%match_`):

```bash
# Compile with DWARF v4 debug info (works at -O0 and with GLORIOUS_OPT=2!):
glorious2 native -g app.glorious -o ./app

# Verify line tables or symbolize addresses:
readelf --debug-dump=decodedline ./app
addr2line -f -e ./app 0x401234

# Debug interactively with gdb (or lldb):
gdb --batch \
    -ex "break app.glorious:14" \
    -ex "run" \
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
| `glorious-build test [-p PKG] [--release] [--filter PAT]` | Builds and runs all `tests/*.glorious` and `[[test]]` targets |
| `glorious-build tree [-p PKG]` | Prints the resolved dependency graph |
| `glorious-build fmt [-p PKG] [--check]` | Formats sources via `glorious-fmt` (`--check` exits 1 in CI on diffs) |
| `glorious-build doc [-p PKG] [--markdown] [--out DIR]` | Generates searchable HTML or Markdown API docs via `glorious-doc` |
| `glorious-build targets` | Lists all 11 cross-compilation targets and detected host toolchains |
| `glorious-build update [-p PKG] [NAME...]` | Refreshes `Glorious.lock` |
| `glorious-build clean` | Removes build artifacts in `target/` |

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

## IDE Support: `glorious-lsp`

`packages/tools/lsp/` implements a pure-Glorious Language Server Protocol (`glorious-lsp`) server speaking standard stdio JSON-RPC (`Content-Length` framing, UTF-16 positions, full-text sync).

Supported editor capabilities out of the box:
- **Instant live diagnostics:** Runs Stage-2 `front` syntax, name, type, effect, and use checking directly in-process as you type (with optional Stage-1 confirmation via `GLORIOUS`).
- **Navigation:** Go to definition (`definitionProvider`), go to type definition (`typeDefinitionProvider`), find all references (`referencesProvider`), fuzzy workspace symbol search (`workspaceSymbolProvider`), document outline (`documentSymbolProvider`), and symbol highlights (`documentHighlightProvider`).
- **Intelligence:** Hover types and doc comments (`hoverProvider`), context-aware completion triggered on `.`, `:`, `[`, `(` (`completionProvider`), parameter signature help on `(`, `,` (`signatureHelpProvider`), and inline type/effect inlay hints (`inlayHintProvider`).
- **Refactoring & formatting:** Safe workspace rename (`renameProvider` with `prepareProvider`), semantic token highlighting (`semanticTokensProvider`), folding/selection ranges, and document/range formatting via `glorious-fmt`.

---

## Code Formatting (`glorious-fmt`) and Documentation (`glorious-doc`)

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

### `glorious-doc`

`packages/tools/doc/` parses public items and `///` / `//` doc comments using `front::syntax` and `front::names` to generate cross-linked API documentation with instant client-side search:

```bash
# Generate static HTML docs (`index.html`, `all.html`, per-module `.html`, `search.json`):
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
