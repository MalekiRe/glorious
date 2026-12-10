# Chapter 17: Sandboxed Modding and the Bytecode VM (`glorious-vm`)

Games, editors, data pipelines, and extensible servers constantly face the same dilemma: how do you let untrusted third-party code extend your host application without risking arbitrary filesystem/network access — and without forcing modders to learn Lua or pay serialization overhead across a JS/WASM FFI bridge?

Glorious solves this with **one language, one type layout, one effect-based capability boundary**, backed by **`glorious-vm`** (`.gbc` bytecode) and native AOT promotion (`glorious2 native --lib`).

---

## Architecture: Same Types, Same Layouts, Capability-Sandboxed Effects

Why do algebraic effects make modding fundamentally cleaner than bolting on Lua?

In Glorious, a mod function's signature **is its exact security sandbox**:

```glorious
// A mod capability effect provided exclusively by the game host:
pub effect GameWorld {
    [1, 1] get_player_hp(id: u64) -> i64
    [1, 1] apply_damage(id: u64, amount: i64) -> ()
    [1, 1] log_combat(msg: String) -> ()
}

// Mod entry point: ONLY allowed to call `GameWorld` — statically CANNOT
// touch `FileRead`, `FileWrite`, `Net`, `Process`, or `Console`!
pub fn on_spell_cast(caster: u64, target: u64) / {GameWorld} {
    let hp = get_player_hp(target);
    when(hp > 0) {
        apply_damage(target, 25);
        log_combat(str_cat(("Spell hit target #", format(&target))))
    }
}
```

Look at what that signature guarantees:
- **Zero OS authority by default:** Because `on_spell_cast` only declares `/ {GameWorld}`, the compiler statically forbids calling `FileRead`, `FileWrite`, `Net`, `Process`, or `Console`. No OS-level `seccomp` hacks needed to prevent a mod from reading `~/.ssh/id_rsa`.
- **Same exact types and memory layouts:** Both native host code and `.gbc` bytecode share Glorious's Core IR layout representation (`Lay`) — no JSON marshaling, no Lua userdata wrappers, no boxing/unboxing layers.
- **Seamless AOT promotion:** When a community mod becomes trusted or performance-critical, you compile the *exact same `.glorious` file* to native LLVM machine code (`glorious2 native --lib --shared mod.glorious -o libmod.so`) without changing a single line of mod source!

---

## Inside `glorious-vm` and `.gbc` Bytecode

The bytecode virtual machine lives in `compiler/vm/` (`glorious-vm`, built as both a standalone binary and a Rust `rlib`/`staticlib` embeddable crate):

- **`.gbc` binary format:**
  - 4-byte magic `GLBC` + format version byte (`12`).
  - Compact LEB128 unsigned and zigzag-LEB128 128-bit signed integer encoding.
  - Deduplicated `Lay` memory-layout table, constructor/function name tables, recursive `boxes`, function bytecode + clause local layouts, `main` code, closure `drops` map, and static data.
- **Stack-machine interpreter (`vm/src/lib.rs`) & preloaded `GLAHEAD1` images (`vm/src/image.rs`):**
  - Performs last-use `Atom::Take` move optimization so affine/linear values move without copying inside the VM.
  - Supports cooperative and multi-threaded execution (`vm/src/par.rs`, controlled by `GLORIOUS_THREADS`).

### `glorious-vm` CLI Reference

```bash
# Execute a .gbc bytecode file directly (passing optional integer inputs):
glorious-vm program.gbc 10 20 30

# Disassemble decoded bytecode instructions per function:
glorious-vm --dump program.gbc

# Package a .gbc file into a standalone self-contained native executable:
glorious-vm --bundle program.gbc ./my_bundled_app
./my_bundled_app 10 20 30
```

How does `--bundle` work? `glorious-vm --bundle` serializes a preloaded `GLAHEAD1` image, appends it to a copy of the `glorious-vm` binary, and writes a 16-byte `GLBUNDLE` trailer (`b"GLBUNDLE"` + little-endian `u64` length). When the resulting executable starts, it detects its own `GLBUNDLE` trailer and runs immediately with zero external dependencies.

---

## Native ↔ VM Interop and Embedding

Glorious supports three clean integration paths between host applications and bytecode/native modules:

1. **Embedding `glorious_vm` as a library (`rlib` / `staticlib`):** Link `libglorious_vm.a` (built from `vm/Cargo.toml`) directly into a Rust or C/C++ host engine to load `.gbc` bytecode modules, register host handlers, and execute sandboxed mod callbacks in-process.
2. **Dynamic C FFI & callbacks inside the VM (`Instr::Host`):**
   - `Host(2)` (`foreign_call`) resolves C symbols via `dlsym` for permitted host calls.
   - `Host(5)` (`callback`) synthesizes C-callable function-pointer trampolines for `extern "C" fn` callbacks of arity 0..=5 (note: callbacks passing structs or floats by value require native AOT compilation).
3. **Native `--lib` modules (`glo3_enter`):** When promoting a mod or library to native code (`glorious2 native --lib --shared`), `vm/src/rt3.rs` exposes `glo3_enter(...)` to lazily initialize the Glorious runtime when called from a C, Rust, or game-engine host.

---

## Common Pitfalls

1. **Granting overly broad effects to untrusted mods.** Never pass `std::host::run_host` directly into an untrusted mod; define a narrow domain effect (like `GameWorld` above) and handle only the exact capabilities you intend to expose.
2. **Using struct-by-value C callbacks inside interpreted `.gbc` mode.** Keep VM↔C callback boundaries to scalar integer/pointer parameters (`arity <= 5`), or compile the module natively with `glorious2 native --lib`.
3. **Forgetting `unsafe` auditing on mods.** Untrusted mods should be compiled/checked with `unsafe` forbidden in your mod-ingestion pipeline so a mod cannot bypass its effect signature with raw `extern "C"` syscalls.

Next, Chapter 18 covers Glorious's day-to-day engineering experience: DWARF `-g` debugging with `gdb`, `glorious-build` workspaces and testing, `glorious-lsp`, `glorious-fmt`, `glorious-doc`, and the 3-way differential fuzzer.
