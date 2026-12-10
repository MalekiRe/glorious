# Benchmarks

Each benchmark is a pair: `NAME.glorious` and `NAME.rs`, the same program
written twice. Both print the same text: the Glorious program's `main` gives
the last line, and the Rust program prints it. `run.sh` (run from the
repository's root) takes a directory, `bench` by default or
`bench/workloads`. It builds each Glorious program there natively
(`glorious native`) and each Rust program with `rustc --edition 2021 -O`,
once without overflow checks and once with them (Glorious arithmetic is
always checked). It reports each one's best time of three in ms, the
user-space instructions of one run in millions (`perf stat -e
instructions:u`, or `-` where perf cannot count them), Glorious's time and
instructions over Rust's without overflow checks, and whether the two
outputs are the same, all of their lines. The Rust programs use std only,
with no `unsafe`.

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

## Workloads

`bench/workloads` holds larger programs, 150 to 700 lines each, shaped
like real work: a real text format, an interpreter, a big graph, a log
pipeline, a simulation, tasks on effect handlers, a game's ECS loop, and
a compressor. They follow the application benchmarks' rules: idiomatic
code in both languages, input generated from the same seed, the same
output. The floating-point one (`particles`) performs the same operations
in the same order in both languages, and prints whole numbers. In Rust
each takes 0.2 to 1 s. Run them with `sh bench/run.sh bench/workloads`.

| name | the program | prints |
|---|---|---|
| `toml` | A TOML reader and writer. It generates an 8 MB lock file of 30,000 `[[package]]` tables with a workspace's settings: comments, basic strings with escapes and `\u` codes, literal strings, numbers with `_`, floats, booleans, multi-line arrays, inline tables, dotted keys. It parses that into a document (nodes in a `Vec`, tables and arrays referring to them by number), resolves the dependencies by name in a `HashMap<&str, usize>`, and writes the document back in canonical form, twice over, the second time from what was written. | the text's length, a summary of the packages, the written text's length, and whether the two writings agree |
| `vm` | A bytecode interpreter. It assembles a stack machine's assembly text (labels and calls resolved in two passes, `HashMap`s of names) into a `Vec` of instruction enums, and runs it: naive recursive Fibonacci of 30, a sieve of the primes below two million in an array, a 70×70 matrix product, and the longest Collatz chain below 30,000. | the code's length, the four results, and the number of instructions run (173 million) |
| `scc` | A graph of a million nodes and four million edges in compressed sparse rows. Tarjan's algorithm (with an explicit stack) finds its strongly connected components, the heaviest chain of components is found on their graph, and a breadth-first search runs from node 0. | the edges, the components, the largest, the single nodes, the heaviest chain, and what the search reached |
| `logs` | A 55 MB access log of 300,000 lines in the Combined Log Format, a few of them cut short. Each line is split into its fields, its path normalised to a route (`GET /api/v1/users/:id`), and the requests counted by route (`HashMap<String, _>`), client (`HashMap<&str, _>`), status, hour and browser. | the busiest routes and clients, the routes with the most errors, the status and browser shares, the peak hour, and the response sizes' percentiles |
| `particles` | 20,000 particles as structs in a `Vec` fall under gravity in a box for 200 steps, bouncing off its walls and pushing apart those nearer than a cell. The neighbours are found through a uniform grid (`Vec<Vec<usize>>`) rebuilt every step. | the energy, the mean height and the contacts every 50 steps, and a checksum of the positions |
| `tasks` | Tasks that take turns over bounded channels. Glorious: each task is a generator (`std::generator`), and the scheduler is the handler of its operations (send, receive, open a channel, spawn). Rust: `async fn`s on a small executor with `Waker`s. It runs the concurrent prime sieve to 2,000 primes (a chain of filter tasks that grows with each prime), a token passed two million times round a ring of 503 tasks, and a pool of 8 workers fed 300,000 jobs. | each program's result |
| `ecs` | An entity-component-system game loop like covey's fleet: two fleets of 2,500 ships fight for 1,000 ticks. Entities are generational, every component is in a sparse set, systems walk one component's dense array and look up the others, and spawns and despawns wait in a command buffer. Ships steer, pick the nearest enemy through a grid, fire shots, take damage, die and are replaced. | the state every 250 ticks and a checksum of the positions |
| `deflate` | A compressor in the manner of DEFLATE for 3 MB of generated text: LZ77 with hash chains over a 32 KB window, Huffman codes built with a `BinaryHeap` and made canonical, packed most significant bit first. It then decompresses bit by bit and compares. | the size and Adler-32 of the input, the matches, the compressed size, and whether the round trip is exact |
