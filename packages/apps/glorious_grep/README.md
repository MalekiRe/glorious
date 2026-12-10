# `glorious_grep`

Multi-threaded `ripgrep`-style fast search CLI written in 100% safe, idiomatic Glorious (zero `unsafe`).

## Usage

```sh
glorious_grep [-i] [-n] [-c] [-r] [-F] [-j N] [--color=always|never] <pattern> <path...>
```

## Features

- **Literal fast-path byte scanner**: zero-allocation `&[u8]` inner loop with first/last byte filtering and ASCII case-folding (`-i`).
- **Linear-time Thompson NFA regex engine**: O(n * m) worst-case matching (zero catastrophic backtracking), supporting UTF-8 scalar-value `.`, `^`, `$`, `*`, `+`, `?`, `(...)` grouping, character classes `[abc]` / `[a-z]` / `[^...]`, alternation `|`, and `\d`, `\D`, `\w`, `\W`, `\s`, `\S`, `\` escapes.
- **Parallel OS-thread scanning**: partitions discovered files across `std::thread::spawn_os` worker threads and preserves deterministic sorted output order.
- **Recursive walking (`-r`)**: uses `std::fs::read_dir_recursive`, automatically skipping `.git` and binary files cleanly (no false `0` counts under `-c`).
- **Colored output**: `--color=always` emits magenta paths, green line numbers, and bold red match highlights.
- **Standard `grep` exit codes**: `0` (matches found), `1` (no matches), `2` (error).
