# CPU Benchmark Results (`glorious2` vs `rustc -O`)

Reproducible CPU-only comparison across all 31 paired benchmarks in [`tests/bench/`](./), run via [`tests/bench/run.sh`](run.sh).

## Environment

- **Host CPU:** AMD Ryzen 9 5900X 12-Core Processor (24 threads), Linux x86-64 (`7.1.2-arch3-1`)
- **Glorious compiler:** `glorious2` (Stage 2 LLVM 22 backend, `clang 22.1.6`, arithmetic overflow checks always enabled)
- **Rust compiler:** `rustc 1.100.1 (20ddd0171 2026-11-25)` (`--edition 2021 -O`, measured both with default wrapping release arithmetic and `-C overflow-checks=on`)
- **Command:** `sh tests/bench/run.sh tests/bench` (best of 3 wall-clock runs in ms; user-space instruction counts via `perf stat -e instructions:u`)

## Summary (31 benchmarks, 31/31 identical output)

| Metric | Glorious vs `rustc -O` | Glorious vs `rustc -O -C overflow-checks=on` |
| :--- | :---: | :---: |
| **Geometric mean wall-clock ratio (`g / r`)** | **0.963x (+3.73% faster)** | **0.912x (+8.79% faster)** |
| **Geometric mean user-space instructions (`g / r`)** | **0.899x (−10.15% instructions)** | — |
| **Sum of best times (31 programs)** | **3,040 ms vs 3,686 ms (0.825x)** | **3,040 ms vs 3,783 ms (0.804x)** |

## Per-Benchmark Table

| program | glorious (ms) | rust (ms) | rust+ovf (ms) | t g/r | g Minstr | r Minstr | i g/r | same |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `astar` | 76 | 72 | 73 | 1.06 | 476 | 421 | 1.13 | yes |
| `binary_trees` | 446 | 855 | 873 | 0.52 | 3816 | 13155 | 0.29 | yes |
| `bvh` | 139 | 135 | 138 | 1.03 | 970 | 977 | 0.99 | yes |
| `calc` | 152 | 172 | 167 | 0.88 | 1075 | 1580 | 0.68 | yes |
| `csv_agg` | 57 | 61 | 64 | 0.93 | 812 | 915 | 0.89 | yes |
| `dijkstra` | 248 | 269 | 254 | 0.92 | 927 | 958 | 0.97 | yes |
| `ecs_sim` | 252 | 247 | 256 | 1.02 | 1368 | 1141 | 1.20 | yes |
| `effects` | 60 | 54 | 59 | 1.11 | 281 | 237 | 1.19 | yes |
| `fft` | 76 | 74 | 73 | 1.03 | 1410 | 1305 | 1.08 | yes |
| `fib` | 10 | 5 | 9 | 2.00 | 102 | 69 | 1.48 | yes |
| `hashmap` | 12 | 13 | 13 | 0.92 | 58 | 97 | 0.60 | yes |
| `json` | 234 | 287 | 292 | 0.82 | 2270 | 2800 | 0.81 | yes |
| `ledger` | 64 | 84 | 86 | 0.76 | 735 | 1285 | 0.57 | yes |
| `loop` | 41 | 42 | 45 | 0.98 | 625 | 750 | 0.83 | yes |
| `lru` | 117 | 138 | 135 | 0.85 | 871 | 1263 | 0.69 | yes |
| `lz77` | 37 | 35 | 34 | 1.06 | 438 | 374 | 1.17 | yes |
| `matrix` | 117 | 114 | 113 | 1.03 | 2423 | 2210 | 1.10 | yes |
| `merkle_sha256` | 87 | 82 | 82 | 1.06 | 1751 | 1644 | 1.07 | yes |
| `nbody` | 59 | 52 | 60 | 1.13 | 619 | 682 | 0.91 | yes |
| `primes_sieve` | 50 | 47 | 54 | 1.06 | 474 | 414 | 1.14 | yes |
| `raytrace` | 138 | 231 | 263 | 0.60 | 1722 | 1697 | 1.01 | yes |
| `regex_nfa` | 77 | 76 | 79 | 1.01 | 1251 | 975 | 1.28 | yes |
| `shapes` | 32 | 31 | 32 | 1.03 | 309 | 326 | 0.95 | yes |
| `sort` | 25 | 23 | 22 | 1.09 | 224 | 242 | 0.93 | yes |
| `strings` | 6 | 6 | 6 | 1.00 | 68 | 60 | 1.13 | yes |
| `structs` | 42 | 41 | 38 | 1.02 | 440 | 530 | 0.83 | yes |
| `sudoku` | 58 | 57 | 62 | 1.02 | 849 | 832 | 1.02 | yes |
| `vec_sum` | 26 | 23 | 32 | 1.13 | 250 | 173 | 1.45 | yes |
| `vm_interp` | 80 | 67 | 77 | 1.19 | 1144 | 1215 | 0.94 | yes |
| `wordfreq` | 176 | 216 | 215 | 0.81 | 1558 | 2258 | 0.69 | yes |
| `words` | 46 | 77 | 77 | 0.60 | 268 | 744 | 0.36 | yes |
