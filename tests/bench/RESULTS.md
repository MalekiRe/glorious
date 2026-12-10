# CPU Benchmark Results (`glorious2` vs `rustc -O`)

Reproducible CPU-only comparison across all 31 paired benchmarks in [`tests/bench/`](./), run via [`tests/bench/run.sh`](run.sh).

## Environment

- **Host CPU:** AMD Ryzen 9 5900X 12-Core Processor (24 threads), Linux x86-64 (`7.1.2-arch3-1`)
- **Glorious compiler:** `glorious2` (Stage 2 LLVM 22 backend, `clang 22.1.6 -O3`, `align(N)`/`noundef`/`writable` param attrs, `inbounds` GEPs, `llvm.memcpy`, `tail call`, `llvm.fshl`/`fshr`, real atomic orderings, arithmetic overflow checks always enabled)
- **Rust compiler:** `rustc 1.100.1 (20ddd0171 2026-11-25)` (`--edition 2021 -O`, measured both with default wrapping release arithmetic and `-C overflow-checks=on`)
- **Command:** `sh tests/bench/run.sh tests/bench` (best of 3 wall-clock runs in ms; user-space instruction counts via `perf stat -e instructions:u`)

## Summary (31 benchmarks, 31/31 identical output)

| Metric | Glorious vs `rustc -O` | Glorious vs `rustc -O -C overflow-checks=on` |
| :--- | :---: | :---: |
| **Geometric mean wall-clock ratio (`g / r`)** | **0.961x (+3.91% faster)** | **0.921x (+7.89% faster)** |
| **Geometric mean user-space instructions (`g / r`)** | **0.890x (−11.01% instructions)** | — |
| **Sum of best times (31 programs)** | **2,976 ms vs 3,537 ms (0.841x)** | **2,976 ms vs 3,612 ms (0.824x)** |

## Per-Benchmark Table

| program | glorious (ms) | rust (ms) | rust+ovf (ms) | t g/r | g Minstr | r Minstr | i g/r | same |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `astar` | 73 | 72 | 71 | 1.01 | 459 | 421 | 1.09 | yes |
| `binary_trees` | 434 | 828 | 855 | 0.52 | 3808 | 13155 | 0.29 | yes |
| `bvh` | 136 | 135 | 138 | 1.01 | 1013 | 977 | 1.04 | yes |
| `calc` | 142 | 166 | 167 | 0.86 | 1069 | 1580 | 0.68 | yes |
| `csv_agg` | 56 | 61 | 64 | 0.92 | 797 | 915 | 0.87 | yes |
| `dijkstra` | 246 | 257 | 257 | 0.96 | 998 | 958 | 1.04 | yes |
| `ecs_sim` | 248 | 246 | 258 | 1.01 | 1371 | 1141 | 1.20 | yes |
| `effects` | 60 | 57 | 62 | 1.05 | 281 | 237 | 1.19 | yes |
| `fft` | 74 | 74 | 73 | 1.00 | 1358 | 1305 | 1.04 | yes |
| `fib` | 9 | 5 | 9 | 1.80 | 102 | 69 | 1.48 | yes |
| `hashmap` | 11 | 13 | 13 | 0.85 | 52 | 97 | 0.54 | yes |
| `json` | 232 | 292 | 290 | 0.79 | 2194 | 2800 | 0.78 | yes |
| `ledger` | 65 | 85 | 87 | 0.76 | 726 | 1285 | 0.56 | yes |
| `loop` | 41 | 42 | 44 | 0.98 | 625 | 750 | 0.83 | yes |
| `lru` | 120 | 140 | 136 | 0.86 | 838 | 1261 | 0.66 | yes |
| `lz77` | 37 | 34 | 34 | 1.09 | 413 | 374 | 1.10 | yes |
| `matrix` | 133 | 115 | 113 | 1.16 | 2464 | 2210 | 1.11 | yes |
| `merkle_sha256` | 79 | 77 | 78 | 1.03 | 1656 | 1644 | 1.01 | yes |
| `nbody` | 55 | 51 | 51 | 1.08 | 619 | 682 | 0.91 | yes |
| `primes_sieve` | 50 | 47 | 51 | 1.06 | 474 | 414 | 1.14 | yes |
| `raytrace` | 133 | 136 | 135 | 0.98 | 1747 | 1697 | 1.03 | yes |
| `regex_nfa` | 70 | 74 | 74 | 0.95 | 1213 | 975 | 1.24 | yes |
| `shapes` | 26 | 26 | 29 | 1.00 | 309 | 326 | 0.95 | yes |
| `sort` | 25 | 22 | 22 | 1.14 | 232 | 242 | 0.96 | yes |
| `strings` | 6 | 6 | 5 | 1.00 | 68 | 60 | 1.13 | yes |
| `structs` | 36 | 40 | 37 | 0.90 | 440 | 530 | 0.83 | yes |
| `sudoku` | 58 | 58 | 62 | 1.00 | 849 | 832 | 1.02 | yes |
| `vec_sum` | 26 | 22 | 31 | 1.18 | 250 | 173 | 1.45 | yes |
| `vm_interp` | 76 | 68 | 77 | 1.12 | 1117 | 1215 | 0.92 | yes |
| `wordfreq` | 177 | 215 | 214 | 0.82 | 1535 | 2258 | 0.68 | yes |
| `words` | 42 | 73 | 75 | 0.58 | 266 | 744 | 0.36 | yes |
