# glorious-build

Glorious packages built, run, checked, made, published, and the packages
they need found: by path, from git, or from a registry. Written in Glorious
(`build.glorious`), compiled by stage 1:

    glorious native tools/build/build.glorious glorious-build

## Commands

    glorious-build [--manifest-path PATH] [--target-dir DIR] [--locked] [--offline] [--frozen] COMMAND

| command | what it does |
|---|---|
| `new NAME [--lib]` | a package to start from, in the directory `NAME` |
| `build [-p PKG] [--release] [--bin NAME]` | the package's programs (or the one named), `target/bin/NAME` |
| `run [-p PKG] [--release] [--bin NAME] [--] [ARGS...]` | built, and run with these arguments; its exit code is glorious-build's |
| `check [-p PKG] [--release] [--bin NAME]` | compiled, nothing made (incrementally cached via `.stamp`) |
| `test [-p PKG] [--release] [--filter PAT]` | builds and runs `#[test]`, `tests/*.glorious` and `[[test]]` suites |
| `bench [-p PKG] [--release] [--filter PAT]` | builds and runs `#[bench]` and `benches/*.glorious` suites |
| `targets` | lists supported cross-compilation targets and detected toolchains |
| `android <init\|check\|build\|install\|run>` | builds and deploys pure-Glorious Android NativeActivity APKs |
| `verify [-p PKG]` | verifies formal proofs via `GLORIOUS_VERIFY` / `glorious-verify` |
| `clean` | `target` taken away |
| `update [-p PKG] [NAME...]` | the packages fetched (git, registry) chosen again, not as locked; all of them, or those named |
| `publish [-p PKG]` | the package put in the registry |
| `tree [-p PKG]` | prints the resolved dependency graph as an ASCII tree |
| `fmt [-p PKG] [--check]` | formats package sources via `GLORIOUS_FMT` / `glorious-fmt` |
| `doc [-p PKG] [--markdown] [--out DIR]` | generates documentation via `GLORIOUS_DOC` / `glorious-doc` |

Global flags:
- `--locked`: require `Glorious.lock` to exist and match resolved dependencies without modifying it.
- `--offline`: disallow network `git clone`/`git fetch` (use locally cached checkouts only).
- `--frozen`: equivalent to `--locked --offline`.
- `-V` / `--version`: print `glorious-build` version.

Multi-package workspaces are supported via `[workspace]` in a root `Glorious.toml`:

```toml
[workspace]
members = ["mylib", "myapp"]
```

Workspace commands share `<workspace>/target` by default and accept `-p NAME` / `--package NAME` to target an individual member.

The package is the one whose `Glorious.toml` is in the directory the
command runs in or the nearest above it, or the one `--manifest-path`
names. `--target-dir` puts what is made somewhere else than the package's
`target`. A program is built again where its sources, those of a package
it needs, the lock file or the compiler's name changed since it last was.

The environment:

| variable | what it is | by default |
|---|---|---|
| `GLORIOUS` | the compiler (stage 1) | `glorious` on `PATH` |
| `GLORIOUS_HOME` | where git checkouts are kept (`git/`) | `~/.glorious` |
| `GLORIOUS_REGISTRY` | the registry, a directory | `GLORIOUS_HOME/registry` |

## The manifest, `Glorious.toml`

```toml
[package]
name = "app"                  # what its users write: `app::f()`; a lower-case identifier
version = "0.1.0"             # MAJOR.MINOR.PATCH, perhaps `-pre` after
entry = "src/main.glorious"   # by default src/main.glorious, else src/lib.glorious
description = "..."           # and `authors`, `license`: kept, not used

[dependencies]
util = { path = "../util" }                    # a package on this machine
json = { path = "../json", version = "1.2" }   # and the versions it may be
http = { git = "https://host/repo.git", tag = "v1", subdir = "packages/http" } # or `branch`, or `rev`; `subdir` optional (auto-discovered if omitted)
log = "0.3"                                    # from the registry; also `{ version = "0.3" }`

[native]                                       # C/C++ sources compiled & cached into `.o` and linked automatically
sources = ["native/shim.c", "native/codec.cpp"]
include_dirs = ["native/include"]
defines = ["USE_FAST_PATH=1"]
cflags = ["-std=c11"]
cxxflags = ["-std=c++20"]
links = ["m"]
link_dirs = ["native/lib"]
link_args = []

[target.linux.native]                          # per-target native config (matches OS alias `linux`, `windows`, `macos`, `android`, or full triple)
links = ["pq", "ssl", "crypto"]

[target.windows.native]
links = ["d3d11", "mfplat", "secur32"]

[[bin]]                       # another program of the package
name = "check"                # target/bin/check; lower-case letters, digits, `_`, `-`
entry = "check.glorious"
```

A package whose entry has `fn main` is a program, named as the package;
else a library. Its modules are where the compiler finds them from its
entry (`mod m;` in `D/x.glorious` is `D/m/m.glorious`). Each `[[bin]]` is
one more program, built from its own entry with the package's
dependencies; where the package is a library, its programs need it as they
need a dependency (`name::item`).

A package needs a dependency as a module of the program's top, named as
the dependency names itself: `util::f()` from anywhere in the package, and
`crate::util::...` from inside `util` itself (the language server's,
formatter's and glorious-doc's `crate::front::...` is that). Every package
of a build is a module at the top, so a package can name one it does not
list; a program's own top modules may not be named as one of them.

## Versions

A requirement is read as Cargo reads one: clauses with `,` between, each
a version or its start after an operator.

| requirement | allows |
|---|---|
| `1.2`, `^1.2` | from 1.2.0 up to, not with, 2.0.0 |
| `0.2`, `^0.2.3` | from 0.2.0 (0.2.3) up to 0.3.0 |
| `^0.0.3` | 0.0.3 alone |
| `~1.2`, `~1.2.3` | from 1.2.0 (1.2.3) up to 1.3.0 |
| `=1.2.3`, `=1.2` | 1.2.3; the versions starting 1.2 |
| `>=1.2`, `>1.2`, `<1.2`, `<=1.2` | as they say, `>1.2` from 1.3.0, `<=1.2` up to 1.3.0 |
| `>=1.2, <1.5` | both |
| `*` | any |

A pre-release (`1.0.0-beta`) is allowed only by `=` with it whole. A
package by path or from git with a `version` is refused where its version
is not allowed; one from the registry is chosen among those allowed.

## Where packages come from

**By path.** The directory the path names, from the package's own. It is
used as it is: its sources are not locked.

**From git.** The repository is cloned once, bare, to
`GLORIOUS_HOME/git/db/NAME-KEY` (KEY a hash of its URL), and the commit used
checked out to `GLORIOUS_HOME/git/checkouts/NAME-KEY/COMMIT`. For monorepos,
specify `subdir = "path/to/pkg"` (or omit it to auto-discover a nested
`Glorious.toml` matching the dependency name); multiple packages from the same
git URL share a single bare repo and commit checkout. The commit is the lock
file's while the manifest asks for the same URL and `tag`/`branch`/`rev`; else
(and for `update`) the repository is fetched again and the commit found from
what is asked. A build whose locked commit is checked out runs no `git` at all,
so it builds with the network (or the repository) gone. The URL is given to
`git` as it is written: a URL, or an absolute path.

## Native C/C++ builds & pre-build scripts (`build.glorious`)

Any package (root or dependency) can declare `[native]` and/or
`[target.<os-or-triple>.native]` tables in `Glorious.toml`. C (`.c`) and C++
(`.cpp`, `.cc`, `.cxx`) sources are compiled with `clang`/`clang++` (or
`GLORIOUS_CC`/`GLORIOUS_CXX`, Android NDK `clang`, or `zig cc`/`zig c++` when
cross-compiling), cached by source + header + flag fingerprint under
`target/.glorious-cache/native/`, and linked automatically (including `-lstdc++`
or `-lc++` when any C++ source is compiled).

If a package has a `build.glorious` file (or sets `build = "path/to/script.glorious"`
in `[package]`; set `build = false` to disable), `glorious-build` compiles and
runs it before native compilation with `GLORIOUS_OUT_DIR`,
`GLORIOUS_MANIFEST_DIR`, `GLORIOUS_TARGET`, `GLORIOUS_PROFILE`,
`GLORIOUS_PKG_NAME`, and `GLORIOUS_PKG_VERSION` set in its environment.
Stdout lines starting with `glorious:` emit build directives:

- `glorious:native-src=PATH` (relative to package dir or absolute inside `GLORIOUS_OUT_DIR`)
- `glorious:include-dir=DIR`
- `glorious:cflags=FLAG`, `glorious:cxxflags=FLAG`, `glorious:define=DEF`
- `glorious:link-lib=LIB`, `glorious:link-search=DIR`, `glorious:link-arg=ARG`
- `glorious:rerun-if-changed=PATH`, `glorious:rerun-if-env-changed=VAR`

**From the registry.** A registry is a directory with each version of each
package in `NAME/VERSION/` (its `Glorious.toml` and sources), as `publish`
puts them there. Of the versions a requirement allows, the one locked if
it is one of them, else the newest. A build has one version of a package:
the first chosen, which every other requirement on it must allow (else the
build is refused, naming both). `publish` copies the package's manifest
and the files of its entry's and programs' modules to
`REGISTRY/NAME/VERSION/`, and refuses a version already there and a
package needing one by path or from git.

## The lock file, `Glorious.lock`

Written by every command that finds the packages (all but `new` and
`clean`), where what it would say changed, each change said (`Adding`,
`Updating`, `Removing`); read back by the next:

```toml
version = 2

[[package]]
name = "greeting"
version = "0.1.1"
source = "registry"                 # or "path+../util", "git+URL?tag=v1#COMMIT"
checksum = "…"                      # BLAKE3 of its manifest and module files; fetched packages only
dependencies = ["log"]
```

A package fetched is held to the lock file: the commit or version locked is
the one used until `update` (or a manifest asking for something it does not
allow), and its sources must hash to the `checksum` (a checkout or a
registry entry changed in place is refused). Packages by path have no
checksum, so the lock file of packages needing only packages by path
changes only when their names, versions or dependencies do, and can be
committed. A lock file of another `version` is not read; it is written
again.

## How a program is built

Each program is laid out in `target/src/PROGRAM/` (`layout`): its entry as
`main.glorious` with `pub mod DEP;` after it for every package of the build,
its own modules beside it, each package's entry as `DEP/DEP.glorious` with
its modules below it; and the compiler run on `main.glorious`
(`glorious native` for `build`, `glorious build` for `check`). What the
compiler says of the laid out files is said of the packages' own.

## The repository's tools

`compiler/front` (the front end), `tools/fmt/format` (the formatter's
library), `tools/fmt` (the formatter, and its checker `fmtcheck`),
`tools/lsp` (the language server) and `tools/doc` (glorious-doc) are
packages; the programs need `front` (and `format`) by path.
`sh tools/build/tool.sh PACKAGE_DIR PROGRAM OUT` builds one with
glorious-build (`GLORIOUS_BUILD`, else one it builds and keeps) and copies
it to `OUT`; the tools' tests, `tools/fmt/fmtcheck.sh` and the CI's `tools` step
build them so.

## Tests

`sh tools/build/test/run.sh` (`GLORIOUS_BUILD`: a glorious-build already
built) builds the example packages of `test/` in a copy each: a program
alone, a diamond of packages by path, a cycle, a dependency that does not
compile, packages laid out as `tools/` has them, a registry and a git
repository made for the test.
