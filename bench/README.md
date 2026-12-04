# Benchmarks

Each benchmark is a pair: `NAME.glorious` and `NAME.rs`, the same program
written twice. Both print the same text: the Glorious program's `main` gives
the last line, and the Rust program prints it. `run.sh` (run from the
repository's root) builds each Glorious program natively (`glorious native`)
and each Rust program with `rustc -O`, once without overflow checks and once
with them (Glorious arithmetic is always checked). It reports each one's best
time of three, and whether the last lines agree. The Rust programs use std
only, with no `unsafe`.

## Micro benchmarks

Small loops that each measure one thing.

| name | what it measures |
|---|---|
| `fib` | naive recursive Fibonacci of 32: calls |
| `loop` | an arithmetic `while` loop of 50 million steps |
| `nbody` | five bodies under gravity for a million steps: `f64` arithmetic in `Vec`s |
| `binary_trees` | building and walking many complete binary trees: allocation of recursive enums |
| `hashmap` | 200,000 inserts into and 400,000 lookups in a `HashMap<i64, i64>` |
| `words` | counting a million generated words in a `HashMap<&str, i64>` |
| `sort` | sorting a generated `Vec<i64>` |
| `strings` | building a long `String` and scanning it |
| `structs` | a small struct passed and returned by value in a loop |
| `shapes` | matching on an enum across a `Vec` of shapes |
| `vec_sum` | pushing to and summing a `Vec` of five million |

## Application benchmarks

Each one is a program a user might write. The Glorious version is
written idiomatically, not tuned to the compiler. The Rust version is the
plain equivalent. All input is generated in the program from a fixed seed
(the same linear congruential generator in both languages), so the two
programs do the same work and print the same results. In Rust (`rustc -O`),
each takes roughly 50 to 500 ms.

| name | the program | prints |
|---|---|---|
| `json` | Writes a 6 MB JSON document of 40,000 user records as text. Then, three times, it parses the text, summarises the records and writes the document again. Glorious uses `std::json`. Rust has a hand-written parser and writer with the same shape: numbers are kept as their text, and object members are kept in order. Strings contain escapes and non-ASCII text. | a summary checksum from each round, how many rewritten texts match the original, and the text's length |
| `calc` | An interpreter for an arithmetic language. It generates a 7 MB program of 150,000 assignments (`v12 = (v3 + 41) * -v7 % 9;`), tokenizes it and parses it by recursive descent into expression trees. It then evaluates the trees modulo a prime, with the variables in a `HashMap<&str, i64>`. | the text's length, the number of tokens, and a checksum of the assigned values |
| `dijkstra` | Shortest paths on a generated graph of 200,000 nodes with six edges each. It runs Dijkstra's algorithm with a binary heap (`std::collections::BinaryHeap`) from four sources. | the longest distance found and the sum of all distances |
| `lru` | An LRU cache of 40,000 entries in front of a slow store. A `HashMap` maps each key to its node, and the nodes form a doubly linked recency list stored in a `Vec` and linked by index. It serves three million requests, most of them for a small set of keys. | hits, misses, and a checksum of the values read |
| `wordfreq` | A text-processing pipeline over a generated text of three million words, with capitals and punctuation. It splits the text on white space, strips punctuation and lowercases each word, counts the words in a `HashMap<String, i64>`, and sorts them by count and then alphabetically. | the number of words, the top ten with their counts, and the number of distinct words |
| `ledger` | Parses a generated CSV file of 500,000 transactions line by line, including the amounts written as `123.45`. It keeps account balances in a `HashMap<&str, Account>` and reports the five largest balances, formatted as money. | the top five accounts, the total, the number of bad lines, and the number of accounts |
| `matrix` | Dense linear algebra in `f64`. It multiplies two generated 800×800 matrices, factors the product as LU with partial pivoting, and solves a system whose exact solution is all ones. | the product's trace (×10⁶), the number of rows moved by pivoting, whether the error is small, and the error (×10¹⁵) |
| `raytrace` | A ray tracer with a `Vec3` that has `+` and `-`. It renders spheres on a floor under a point light, with shadows and up to three reflections, at 800×600 and four samples a pixel, into an RGB byte buffer. | the mean brightness and a checksum of the buffer |
| `sudoku` | A backtracking sudoku solver. It always fills the cell with the fewest candidates next, and keeps the digits used in each row, column and box as bit sets in `[i64; 9]` arrays. It solves 400 puzzles made by shuffling solved grids and blanking all but 21 cells. | the number solved, the search nodes visited, and a checksum of the solutions |
| `effects` | Effect handlers. A generator (`std::generator`, the `Yield` effect) yields the keys of a 100,000-key binary search tree in order. A handler sums them, ten times over. Two such generators are also consumed as iterators side by side, to compare the fringes of two trees built in different orders. Finally, a `State` effect (`get`/`put`) counts the Collatz steps of every number below 100,000. Rust uses the closest equivalents: a visitor closure, an explicit stack iterator zipped with another, and `get`/`put` closures over a `Cell`. | the sum, the number of equal keys, and the number of steps |

The floating-point benchmarks (`matrix`, `raytrace`) perform the same
operations in the same order in both languages, and they print only whole
numbers derived from the results. Their outputs are therefore exact and
match between the two languages.
