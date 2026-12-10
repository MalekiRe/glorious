# Chapter 16: Live Binary Hotpatching (`glorious-patch`)

Live hot-reloading in systems languages usually forces an ugly trade-off: either pay a permanent runtime indirection tax by compiling in a special `--hot` dev mode with dynamic function tables, or embed a scripting interpreter like Lua.

Glorious takes a different path: **every normal native x86-64 binary is live-hotpatchable out of the box — with zero `--hot` flag, zero extra runtime RAM, and zero hot-path overhead.**

---

## How Zero-Overhead Hotpatching Works

When you compile a binary with the direct x86-64 backend (`GLORIOUS_BACKEND=x86 glorious2 native ...`), Glorious embeds two zero-cost ingredients into the ordinary ELF executable:

1. **5-byte single-instruction NOP prologue (`0f 1f 44 00 00`):** Every user function (`__glo_x86_*`) opens with a single decoded 5-byte NOP — 0 extra cycles in the CPU pipeline, and the exact width of an x86-64 `E9 rel32` jump!
2. **Zero-RAM `SHT_NOTE` semantic metadata (`.note.glorious.meta`):** Emitted by `compiler/stage2/x86/meta/` with `sh_flags = 0` and virtual address `0` (NOT mapped into any `PT_LOAD` segment, so it occupies **0 bytes of process RAM** at runtime). It stores every function's ELF symbol, Glorious name, ABI & source signature hashes, effect row & hash, SSA/AST body hashes, direct & transitive `inlined_callees`, and complete `struct`/`enum` layout schemas (`is_ffi`, size, align, field offsets/types, variant tags/payloads).

### What Happens When You Run `glorious-patch`

```text
  glorious-patch <pid> v2.glorious
        │
        ├─ 1. Read `.note.glorious.meta` from /proc/<pid>/exe (v1 schema)
        ├─ 2. Compile v2.glorious in memory & compute semantic diff (v1 -> v2)
        ├─ 3. Run STATIC SAFETY GATE (effects, ABI, FFI, layout, inlined callees)
        │     └─ Rejects unsafe changes BEFORE touching the live process!
        ├─ 4. Freeze all threads in /proc/<pid>/task/ via ptrace
        ├─ 5. Safe-point check: single-step any thread whose RIP sits inside
        │     a patched 5-byte prologue
        ├─ 6. Remote mmap near .text + relocate ELF64 .o (PC32/PLT32/64/GOTTPOFF
        │     + 14-byte call veneers if >2 GiB away)
        ├─ 7. Atomically patch 5-byte `E9 rel32` jump at old function entry
        ├─ 8. Save undo snapshot to /tmp/glorious-patch-<pid>.state
        └─ 9. Resume all threads — running live with v2 code, ZERO restart!
```

---

## Using `glorious-patch`

Build `glorious-patch` once with `sh packages/tools/patch/build.sh` (or use your installed toolchain binary):

```bash
# Inspect embedded semantic metadata on any binary or running PID:
glorious-patch --inspect ./server
glorious-patch --inspect 12345

# Dry-run / plan a patch offline (verifies safety gates without touching PID):
glorious-patch --dry-run ./server v2.glorious --library library
glorious-patch --plan 12345 v2.glorious --library library

# Apply live hotpatch to a running process (v1 -> v2, then v2 -> v3, ...):
glorious-patch 12345 v2.glorious --library library

# Multi-level live rollback (e.g. v3 -> v2 -> v1):
glorious-patch --rollback 12345
```

> **Linux Yama `ptrace_scope` note:** On distributions where `/proc/sys/kernel/yama/ptrace_scope` is `1`, a non-child process needs explicit permission to be attached. Call `std::hot::allow_live_patch()` once at startup — it invokes `prctl(PR_SET_PTRACER, PR_SET_PTRACER_ANY)` cleanly from Glorious.

---

## Automatic Inlined-Callee Expansion

In C/C++ live-patching tools, editing a small helper function that was **inlined** into its callers silently fails to take effect!

Because `.note.glorious.meta` records the exact transitive `inlined_callees` graph for every compiled function, `glorious-patch` automatically expands the patch closure:

```text
CLOSURE [inline-expand]: adding caller `compute` (inlined `bonus_calc`)
```

Edit `bonus_calc`, and `glorious-patch` automatically recompiles and atomically redirects `compute` (and any other caller that inlined `bonus_calc`) in the same transaction.

---

## Zero-Move Live Data Evolution

Changing function bodies is table stakes; real long-running servers and game loops also need **live struct and enum changes** without stopping the world or migrating millions of heap objects.

`packages/tools/patch/diff/` classifies every schema evolution statically:

| Schema Change | Plan Classification | How It Works Live |
|---|---|---|
| **Reorder struct fields** | `LAYOUT [zero-move]` | Compiles v2 code using v1's original physical field offsets — existing heap/stack structs stay completely valid! |
| **Remove a struct field** | `LAYOUT [zero-move]` | Inserts inert `__hot_pad_N` padding so remaining fields keep their exact live byte offsets. |
| **Add a struct field (`<= 8B`)** | `LAYOUT [side-table]` | Rewrites accesses to the added field through an object-address-keyed side table (`std::hot`: `__glo_ext_get` / `__glo_ext_set`), persisted seamlessly across `v2 → v3` patches! |
| **Add an enum variant** (fitting within existing byte size & alignment) | `LAYOUT [enum-in-place]` | Allowed in place with zero memory migration. |

### `std::hot` Side-Table Helpers

`library/std/hot.glorious` exposes the runtime support used by side-table evolution (and available directly if you want custom extension fields):
- `allow_live_patch() -> Bool`
- `ext_field_key(type_name: &str, field_name: &str) -> u64` (FNV-1a key)
- `ext_get<T>(obj: &T, field_key: u64) -> i64`, `ext_set<T>(obj: &mut T, field_key: u64, value: i64)`
- `ExtTable` (`new`, `get`, `set`, `has`)

---

## The Static Safety Gate: What Gets Rejected (and Why)

Hotpatching an incompatible ABI or effect change into a running process would corrupt registers or crash. `glorious-patch` statically rejects every unsafe change **before** attaching `ptrace`, leaving the running process 100% untouched:

| Rejection Code | Cause |
|---|---|
| `REJECT [effect-widening]` | A patched function added a new algebraic effect (e.g., `{}` → `{Console}`) that existing live callers do not handle! |
| `REJECT [abi-mismatch]` | A function's parameter or return signature changed across a live caller boundary. |
| `REJECT [enum-layout]` / `enum-variant` / `enum-removed` | Growing an enum past its live byte size (e.g., 1-byte enum → 16-byte enum), changing existing variant layouts, or deleting a live variant. |
| `REJECT [ffi-layout]` / `ffi-enum` | Mutating a `#[repr(C)]` FFI struct or enum shared with external C libraries. |
| `REJECT [struct-field-type]` / `struct-removed` | Changing an existing field's type incompatibly or deleting a live struct. |
| `REJECT [struct-added-field]` | Adding a new field larger than 8 bytes (exceeding the side-table slot width). |
| `REJECT [fn-removed]` | Removing a function that live callers still reference. |

Notice how **algebraic effects make hotpatching dramatically safer**: in C or Rust, adding a hidden side effect to a hotpatched function can violate caller invariants silently. In Glorious, widening `{}` to `{Console}` or `{FileWrite}` is caught statically by `REJECT [effect-widening]`.

---

## Multi-Level Live Rollback

Every applied patch records the exact previous jump bytes and metadata snapshot in `/tmp/glorious-patch-<pid>.state`. If `v3` misbehaves in production, run:

```bash
glorious-patch --rollback <pid>   # instantly restores v2!
glorious-patch --rollback <pid>   # instantly restores v1!
```

Each rollback freezes threads at a safe point, restores the original prologue bytes atomically, and resumes — tested end-to-end across `v1 → v2 → v3 → rollback → v2 → rollback → v1` in `tests/ci/test-hotpatch.sh`.

---

## Common Pitfalls

1. **Trying to hotpatch an LLVM-compiled binary without x86 metadata.** Currently `.note.glorious.meta` and 5-byte NOP prologues are emitted by the direct x86-64 backend (`GLORIOUS_BACKEND=x86 glorious2 native ...`). Run `glorious-patch --inspect <bin>` to verify metadata is present.
2. **Forgetting `std::hot::allow_live_patch()` on Yama-hardened Linux.** Without it (or root/`CAP_SYS_PTRACE`), `ptrace` attachment from a sibling terminal returns `EPERM`.
3. **Expecting `#[repr(C)]` structs to use side-table evolution.** External C code expects exact physical C layouts, so `#[repr(C)]` layout changes are intentionally rejected (`REJECT [ffi-layout]`).

Next, Chapter 17 introduces Glorious's bytecode virtual machine (`glorious-vm`), standalone `.gbc` bundles, and capability-sandboxed modding.
