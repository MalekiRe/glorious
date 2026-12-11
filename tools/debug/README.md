# Glorious Native Debugger Pretty-Printers (`glorious-gdb` / `glorious-lldb`)

Native GDB and LLDB pretty-printers for Glorious binaries compiled with `-g` / `--debug`.

## Quick Start

Compile your Glorious program with debug info:

```sh
glorious2 native -g app.glorious -o app
```

Debug with GDB or LLDB using the auto-loading wrappers:

```sh
tools/debug/glorious-gdb ./app
tools/debug/glorious-lldb ./app
```

Or load the pretty-printers manually inside an existing session:

```gdb
(gdb) source tools/debug/glorious_gdb.py
```

```lldb
(lldb) command script import tools/debug/glorious_lldb.py
```

## Supported Types

| Glorious Type | Rendered Output | Notes |
| --- | --- | --- |
| `String` | `"hello glorious"` | Handles both SSO inline strings (`<= 23` bytes, bit 63 of `buf[2]` set) and heap strings (`> 23` bytes), safely escaping control characters and capping corrupt lengths. |
| `StrRef` (`&str`) | `"hello slice"` | Reads `at` + `len` with safe memory-error handling. |
| `Vec<T>` | `Vec(len=3) = {10, 20, 30}` | Exposes indexed `[0]`, `[1]`, ... children for GDB CLI, GDB/MI, and VS Code variable trees, including nested types such as `Vec<String>`. |
| `SliceRef<T>` / `SliceMut<T>` | `&[i64](len=3) = {10, 20, 30}` | Exposes indexed `[0]`, `[1]`, ... children for `&[T]` and `&mut [T]`. |
| `Bool` | `true` / `false` | Handles both standalone `DW_ATE_boolean` locals and memory-embedded `Bool` (`0 = true`, `1 = false`) inside collections/enums. |
| `Option<T>` | `Some(42)` / `None` | Supports standard tagged layout as well as `NullPtr` (`Option<&T>`) and `TagByte` (`Option<Bool>`) niche layouts. |
| `Result<T, E>` | `Ok(7)` / `Err("boom")` | Supports `NoNiche`, `NullPtr`, and `TagByte` layouts with recursive pretty-printing of payloads. |
| `HashMap<K, V>` | `HashMap(len=2) = {["a"] = 1, ["b"] = 2}` | Scans control-byte tags (`tag & 0x80 != 0`) and safely skips empty slots. |
| `BTreeMap<K, V>` | `BTreeMap(len=2) = {["k1"] = 100, ["k2"] = 200}` | Safe depth- and cycle-bounded in-order traversal across B-tree key/value slabs. |

## Environment Overrides

- `GLORIOUS_GDB`: override the `gdb` executable invoked by `glorious-gdb`.
- `GLORIOUS_LLDB`: override the `lldb` executable invoked by `glorious-lldb`.

## Safety on Uninitialized Stack Memory

All printers validate lengths, capacities, slot counts, pointers, and recursion depth before dereferencing target memory so inspecting a variable before its `let` initializer runs degrades cleanly to `<uninitialized ...>` rather than crashing or hanging the debugger.
