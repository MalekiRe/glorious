# `glorious_grep`

Multi-threaded `ripgrep`-style fast search CLI written in 100% safe, idiomatic Glorious (zero `unsafe`).

## Usage

```sh
glorious_grep [-i] [-n] [-c] [-v] [-l] [-I] [-r] [-F] [-E] [-j N] [--color=always|never] <pattern> <path...>
```

## Features

- **Literal fast-path byte scanner**: zero-allocation `&[u8]` inner loop with first/last byte filtering and ASCII case-folding (`-i`).
- **Linear-time UTF-8 Thompson NFA / PikeVM regex engine**: O(n * m) worst-case matching (zero catastrophic backtracking), supporting full Unicode scalar-value `.`, `^`, `$`, `*`, `+`, `?`, `(...)` grouping, Unicode character classes `[abc]` / `[a-z]` / `[α-ω]` / `[^...]`, alternation `|`, and `\d`, `\D`, `\w`, `\W`, `\s`, `\S`, `\` escapes.
- **Parallel OS-thread scanning**: partitions discovered files across `std::thread::spawn_os` worker threads and preserves deterministic output order.
- **Recursive walking (`-r`) & GNU-compatible binary handling**: uses `std::fs::read_dir_recursive` skipping `.git`; reports `Binary file <path> matches` (exit 0) for matching binary files (never printing raw binary lines), supports `-c`, `-v`, `-l`, and `-I` to skip binary files cleanly.
- **Colored output**: `--color=always` emits magenta paths, green line numbers, and bold red match highlights.
- **Standard `grep` exit codes**: `0` (matches found), `1` (no matches), `2` (error).
