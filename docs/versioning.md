# Versions, and what each promises (a proposal)

What has a version in Glorious today, where it is in the code, and what the
first stable release should promise for each. Today nothing is promised:
the specification's pre-alpha policy (§1.2, D40) lets the language, the
library, the bytecode and the ABI change together, with no old input kept
working, as long as an incompatible input is refused rather than misread.
This proposal keeps that until 1.0 and says what changes at 1.0. Which
features are ready to freeze is `docs/stability.md`; this document uses its
statuses (**stable**, **unstable**, **not implemented**) and its numbered
differences from the specification (**Δn**).

## 1. What has a version today

| what | where | version | checked |
|---|---|---|---|
| The toolchain | `compiler/glorious2.glorious` (self-hosted Stage 2 compiler), `compiler/vm/Cargo.toml` (`0.1.0`), the language server's `serverInfo` (`packages/tools/lsp/lsp.glorious`, `initialize_result`, `"0.1.0"`); a release's `VERSION` and `glorious --version` (`tests/release/package.sh`, from the tag) | 0.1.0 | release tag (`tests/release/package.sh`) |
| The language | `docs/specs/glorious-language-specification.md`, "consolidated draft 1.0" | draft 1.0 | nothing in a program or a manifest names it; `Glorious.toml`'s `[package]` keys are `name`, `version`, `entry`, `description`, `authors`, `license` (`packages/tools/build/manifest/manifest.glorious`) |
| The library | `library/`, loaded via `--library` / `GLORIOUS_LIBRARY` by `compiler/front/` | the compiler's | shipped alongside the compiler in `lib/glorious/` |
| Bytecode | `GLBC` format header + format byte (validated by `compiler/vm/src/lib.rs`) | 12 | `compiler/vm/src/lib.rs` `decode`: not `GLBC`, "not a Glorious bytecode file"; another byte, "unsupported bytecode version N". Historical formats 6, 9, 10 and 12 are recorded in `docs/decisions.md` |
| A program the VM has loaded, written out (`--bundle`) | `compiler/vm/src/image.rs` `MAGIC` | none: the bytes `GLLOAD` | the magic only; it is read by the VM that wrote it, inside the executable it made |
| The native ABI | `docs/abi-3.md`: generation 3; the pure-Glorious runtime's entry points are named for it (`glo3_start`, `glo3_*`, `compiler/runtime/rt.glorious` + `intrinsics.c` + `switch.S`); `glorious2 native` links every program with `compiler/runtime/libglorious_rt.a` | generation 3 | only by the names: a module of another generation does not link. The descriptor of `docs/abi-3.md` §1 (generation, target, layout hash, convention, runtime hash) is decided and not yet built (`docs/stability.md` §12, Δ31) |
| What the compiler keeps between compiles | `compiler/native/` incremental object/bitcode cache (`GLORIOUS_CACHE_DIR` / `XDG_CACHE_HOME`) | the compiler itself | cache keys include compiler binary identity, target triple, and source/module hashes |
| glorious-build's lock file | `packages/tools/build/lock/lock.glorious` `lock_text`: `version = 2` | 2 | read back by `read_lock`; a lock file of another version is not read, and written again |
| A package's version, and what its dependents ask | `[package] version` (a string); a dependency's `version = "1.2"` | the package's | `allows` (`packages/tools/build/manifest/manifest.glorious`): Cargo's requirements (`^`, `~`, `=`, comparisons, `*`; `1.2` allows from `1.2.0` below `2.0.0`), `packages/tools/build/README.md` |

`docs/bytecode.md` describes another container (Generation 1: the magic
`GRBC`, a 64-byte header, a major and a minor version, feature bits). It is
not what is written or read; `docs/stability.md` marks it stale.

## 2. One version for the toolchain

The compiler, the VM, the native runtime, the library and the tools are
released together and only work together: the VM reads one bytecode format,
the runtime is linked into every native program, the library is inside the
compiler. They should have one version, `MAJOR.MINOR.PATCH`:

- It is the tag's: a release is made from a tag `vMAJOR.MINOR.PATCH`
  (`.github/workflows/ci.yml`, job `release`), and `tests/release/package.sh`
  writes it into the package (`VERSION`, `glorious --version`).
- The version strings in the sources (`compiler/vm/Cargo.toml`,
  `packages/tools/lsp/lsp.glorious`, and the compiler binary) are set to it
  when a release is tagged, and the release job should refuse a tag that
  differs from them. Better: `glorious2` is given the version when built and
  says it (`glorious2 --version` from the binary, not the wrapper), and the
  language server queries it.
- Before 1.0 (`0.MINOR.PATCH`) a new minor version may change anything, as
  the pre-alpha policy allows; a patch release only fixes. From 1.0, the
  promises of §3 to §6 hold within a major version.

## 3. The language: editions

A program says which language it is written in, so that the language can
change without breaking programs written before:

- A **language edition** is a frozen specification: edition 1 is the
  specification at its version 1.0 (amended as `docs/stability.md` says,
  each Δ either written into it or removed from the implementation), with
  every row `docs/stability.md` marks **stable** in it and nothing it marks
  **unstable**.
- A package names its edition in its manifest, `[package] edition = "1"`
  (a new key for `packages/tools/build/manifest/manifest.glorious`); glorious-build
  gives it to the compiler, and a file compiled alone is in the newest
  edition the compiler knows.
- A compiler release compiles every edition from 1 to its newest, and
  packages of different editions build into one program: an edition
  changes what source means, never the Core it is lowered to, the layouts
  or the ABI. (Rust's editions are the model; it works for Rust because
  editions are resolved before its middle end, as Glorious's would be
  before Core.)
- Within an edition, a new release may only accept more (a program
  refused before may be accepted), fix a soundness hole (a program
  accepted only because of it may be refused, with the hole named in the
  release notes), and change diagnostics' text. Anything else is a new
  edition.
- **Unstable** features (`docs/stability.md`) are not in any edition. Until
  each is decided, a program uses them only when its package says
  `[package] unstable = true` (or the compiler is given
  `--unstable`), and such a package has no promise at all. The library's
  `#[intrinsic]`/`#[fallback]` (Δ9) stay the library's own.

Before 1.0 there is one edition, unnamed, and it changes with every minor
release.

## 4. The library: semver, with the toolchain

`std` (and `core` and `alloc`, which re-export it) is inside the compiler,
so its version is the toolchain's. From 1.0:

- A module `docs/stability.md` §13 marks **stable** keeps every public item
  of it, with its signature and behavior, for the whole major version.
  Items are added in minor releases. An item to be removed is marked
  deprecated (a warning where it is used) and removed only in a new major
  version, or for a new edition only.
- A module it marks **unstable** (most of them today: `std::vec`, `iter`,
  `collections`, `text`, `fmt`, `host`, `thread`, ...) is usable only as
  unstable features are (§3), until it is promoted.
- What adding an item does in Glorious is not what it does in Rust, and
  counts as follows. Adding a public item can break a program that
  glob-imports the module and declares the same name (two imports of one
  name are an error, L08): allowed in a minor release, as Rust allows it.
  Adding a trait implementation can change which implementation is chosen,
  since overlapping implementations are allowed and the narrower chosen
  (Δ17): a new implementation is a minor change only where no other could
  overlap it; otherwise major, until Δ17 is decided. Adding an operation to
  an effect row a function performs, changing an operation's quantity
  (`[0, 1]`, `[1, 1]`), or adding a variant to a public enum is major
  (`#[non_exhaustive]` is accepted and ignored, Δ8; once it means what the
  specification says, adding a variant to such an enum is minor).

Third-party packages version themselves the same way, and glorious-build
reads requirements as Cargo does: `1.2` (and `^1.2`) allows any version
from 1.2.0 below 2.0.0, `0.2` from 0.2.0 below 0.3.0, `=1.2.3` exactly that
one; of the versions in its registry (a directory, `packages/tools/build/README.md`)
it chooses the newest a requirement allows, or the one its lock file has
(Δ32: packages are not in the compiler; glorious-build fetches them by
path, from git, or from the registry).

## 5. Bytecode: one number, no promise across releases

Glorious is distributed as source and compiled where it runs
(`docs/bytecode.md` §1: "Current distribution ships source for local
compilation"), and the specification lets artifact formats change as long
as an incompatible one fails closed (§17.5). Bytecode is what one compiler
writes for its own VM; so:

- The format stays one number after `GLBC`, made one greater with every
  change of what is written (as from 6 to 12 so far), and the VM reads only
  its own: a release's VM reads its release's bytecode, and refuses any
  other by its number. This holds after 1.0 as well; there is no promise
  that bytecode written by one release runs on another.
- The refusal should say which releases wrote and read it: the release's
  version written after the format number (a string), so that the message
  is "built by glorious 0.3.0 (format 12); this VM, 0.4.0, reads format 13".
- A program the VM loaded and wrote out (`GLLOAD`) is read only by the VM
  inside the executable it made; it should carry the format number too,
  so that an executable made by one VM and run with another's image is
  refused, not misread.
- If bytecode is ever to be shipped (a package registry of compiled
  packages, plug-ins), that is a new container with a major and a minor
  version and the features it uses, as `docs/bytecode.md` sketches, decided
  then; that document is to be rewritten for format 12 or removed.

## 6. The native ABI: generations, checked at link time

A native program is linked whole, with the runtime of the compiler that
built it (`compiler/runtime/libglorious_rt.a`, static): it carries its runtime, and nothing
outside it depends on Glorious's ABI. So the ABI's version matters only
where code built apart is linked together: IR of one build with another's
runtime, separately compiled Glorious libraries, and C.

- The generation (3) stays in the runtime's names (`glo3_*`), so that IR of
  another generation does not link. A generation is a deliberate redesign;
  smaller changes are versions within it.
- The descriptor of `docs/abi-3.md` §1 is built (Δ31): the compiler writes
  it into each module, and the runtime defines a symbol named for it,
  `glo3_abi_<hash of generation, target, convention, runtime entry points>`,
  which each module refers to: a module built for another runtime fails to
  link, naming the symbol, before anything runs. The layout hash is checked
  at `glo3_start` where layouts cross modules.
- Before 1.0, and within 1.x until separately compiled Glorious libraries
  exist, no promise: the runtime and the compiler of one release go
  together, as a release packages them (`lib/glorious/`).
- The C boundary is the stable one: what crosses `extern "C"` follows the
  target's C ABI (x86-64 System V, the one target, Δ11), and the parts of
  it `docs/stability.md` §11 marks **stable** are promised from 1.0 like the
  language.

## 7. In short

| | before 1.0 | from 1.0 |
|---|---|---|
| toolchain version | `0.MINOR.PATCH`; a minor release may change anything | semver over the whole: compiler, VM, runtime, library, tools |
| language | one edition, changing | editions, from 1; every release compiles every edition; within one, only additions and soundness fixes |
| unstable features | usable | only with `unstable = true` / `--unstable`, no promise |
| `std` | changes with each minor release | stable modules keep every item for the major version; unstable modules as unstable features |
| packages' versions | Cargo's requirements (glorious-build) | the same |
| bytecode | one number (12), the VM reads only its own | the same; the writer's release in the file for the message |
| native ABI | generation 3, by the runtime's names | a descriptor symbol checked at link time; C boundary stable |
| kept compiles | keyed by the compiler's file | the same |

## 8. To do, for this to hold

1. One version, from the tag, in `compiler/vm/Cargo.toml`,
   `packages/tools/lsp/lsp.glorious`, and `glorious2` itself (§2).
2. `edition` (and `unstable`) in `Glorious.toml`, given to the compiler;
   the compiler refusing unstable features without it (§3).
3. Each Δ of `docs/stability.md` decided: written into the specification,
   or removed from the implementation, before edition 1 is frozen.
4. (Done: Cargo's requirement rules in glorious-build's `allows`, §4.)
5. The release's version in the bytecode file and in `GLLOAD` images (§5);
   `docs/bytecode.md` rewritten for what is written, or removed.
6. The ABI descriptor symbol (§6, Δ31).
