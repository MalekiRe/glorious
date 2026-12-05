# Standard library: the specification against what exists

`glorious-standard-library-specification.md` (the library spec), section by
section, against `library/prelude/*.glorious` and `library/std/*.glorious`.
**Before** is the library as StdLib round 1 left it; **after** is with
StdLib2's and StdLib3's changes (`docs/decisions.md`, "The library, round 2"
and "round 3"). A row is a
type or a family of functions; "present" means every function the row
names exists with the spec's meaning (names and argument shapes may follow
Rust where `docs/stability.md` records the difference), "partial" that
some do or that their contract is weaker, "missing" that none do.

Where the implementation follows Rust instead of the spec (a `&str` for
`Str`, `Result<_, ()>` for the spec's richer error, a `Vec` for a borrowing
iterator), the row says so; those are listed in `docs/stability.md`.

## 3-10. Foundations, operators, control, `Result`, `Option`, ordering

| module | item | before | after | notes |
|---|---|---|---|---|
| prelude | `Result`, `Option`, `Bool`, `Ordering`, `Range`, `Either`, `Rejected` | present | present | `Ordering` is the prelude's (StdLib3; `std::cmp` re-exports it, with `Eq`/`Debug`), `std::value::{Either, Rejected}` |
| prelude, `std::value` | `identity`, `replace`, `swap`, `take`, `discard` | present | present | `replace` is built in |
| prelude | `PartialEq`/`Eq`, `PartialOrd`/`Ord`, `Hash`, `Clone`, `Default`, `Display`, `Debug` | partial | partial | one `Eq`/`Ord` pair (no partial orders); `Default` for `i64`, `String`, `Option` only |
| prelude | `As`, `TryAs`, `ExactAs` conversions | missing | missing | `x as T` is built in |
| prelude | operator traits `Add`..`Rem`, `Neg`, bit traits | partial | partial | `Bits` in one trait; no `BitNot`, no `Positive` |
| prelude | `If`/`Else`/`And`/`Or`/`Not`, refined branches | present | present | language level |
| prelude | `match`, labels, `try`, `ensure`, `abort`, `assert*` | partial | partial | no `assert_eq`/`assert_ne` |
| prelude | `loop`, `loop_state`, `repeat_n`, `while_do` | partial | partial | `while`, `loop`, `tail` |
| prelude, `std::result` | `Result` methods (`map`, `and_then`, `unwrap_or`, ..) | partial | partial | the common ones; no `zip_lossless`, `unzip_result` |
| `std::option` | `Option` methods, `zip_option` | partial | partial | |
| `std::cmp` | `min`, `max`, `clamp`, `Ordering` methods | partial | partial | no `min_ref`/`max_ref`; `clamp` returns `T` |
| prelude | `RangeError`, `BoundsError`, `CapacityError`, `NonZero` | partial | partial | `std::error::RangeError` (offset/length); `StringRangeError` **added** (prelude) |

## 11. Numeric scalars

| module | item | before | after | notes |
|---|---|---|---|---|
| prelude | integer `MIN`, `MAX`, `BITS` | present | present | |
| prelude | `checked_*`, `wrapping_*`, `saturating_*`, `overflowing_*`, bit counts, `rotate_*`, byte order | missing | present | StdLib3, every integer type, Rust's names and the spec's: also `pow`, `abs_diff`, `to/from_{le,be,ne}_bytes`, `swap_bytes`, `reverse_bits`, `ilog*`, `isqrt`, `*_euclid`, `cast_(un)signed`, `min`/`max`/`clamp`; `x.count_ones()` dot calls on scalars |
| prelude | integer `parse`, `parse_radix` | missing | present | `"12".parse()` (`FromStr`), `T::from_str_radix(text, radix)` (Rust's name), `IntParseError { offset, kind }` |
| prelude | integer `format_radix` | missing | present | `T::format_radix(value, radix) -> Result<String, RadixError>` |
| prelude | float constants, `classify`, `is_nan`.., `copysign`, `total_cmp`, IEEE comparisons | missing | present | StdLib3: `f64::MAX`.., `std::f64::consts::PI`.., `std::num::FpCategory`, `to_bits`/`from_bits`, `mul_add` (fused, exact), `powi` (LLVM's), `powf`/`exp`/`exp2`/`ln`/`log2`/`log10` (double-double, correctly rounded but in halfway cases), `round` now half away from zero as Rust's, `round_ties_even`, `next_up`/`next_down`, `min`/`max`/`clamp`, `partial_cmp`; no trigonometry |
| prelude | float `parse` | missing | present | `"1.5e3".parse()`, `FloatParseError`; exact to 19 significant digits (below) |
| prelude, `std::fmt` | float `format_shortest`, `format_exact` | partial | partial | `Display` is shortest (Rust's form, not the spec's `1.5e+0`); `std::fmt::fixed(x, places)` **added** (Rust's `{:.N}`) |

## 12. Characters, ASCII, UTF-8

| module | item | before | after | notes |
|---|---|---|---|---|
| `std::char` | classification, digit conversion, case | partial | partial | Rust-like names (`is_digit`, `to_upper`, ..) |
| `std::char` | `from_u32`, `len_utf8`, `encode_utf8`, `decode_utf8`, `escape_*` | missing | missing | |
| `std::text` | `Utf8Error { valid_up_to, error_length, kind }`, `Utf8ErrorKind` | partial | present | was `enum Utf8Error { Invalid }` |
| prelude | validation rejects overlong forms, surrogates, past U+10FFFF | missing | present | `String::from_utf8`, `std::text::from_utf8` were lax |
| `std::text` | `validate_utf8`, `utf8_valid_prefix`, `str_from_utf8` | partial | present | `from_utf8`, `utf8_valid_prefix` |
| `std::text` | `ascii_eq_ignore_case` | missing | present | |
| `std::text` | `ascii_lowercase_in_place`, `ascii_uppercase_in_place` | missing | partial | as `String::make_ascii_lowercase`/`uppercase` |

## 13. Borrowed text and `String`

| module | item | before | after | notes |
|---|---|---|---|---|
| prelude | `len`, `is_empty`, `as_bytes`, `chars`, `starts_with`, `ends_with`, `contains`, `to_string` | present | present | `&str` is the spec's `Str` |
| prelude | `find` | partial | present | was quadratic; now two-way (linear, no memory), as Rust's |
| prelude | `rfind`, `find_char`, `rfind_char` | missing | present | also `contains_char` |
| prelude | `strip_prefix`, `strip_suffix`, `split_once`, `rsplit_once` | missing | present | |
| prelude | `split` | partial | partial | a `Vec`, not an iterator (Δ1); now linear, and an empty separator gives `""`, each character, `""` as Rust's |
| prelude | `splitn`, `rsplit`, `rsplitn`, `split_terminator`, `matches`, `match_indices` | missing | present | `Vec`s |
| prelude | `lines` | partial | present | `\r\n` is now a line end too |
| prelude | `split_ascii_whitespace`, `trim_ascii*` | partial | present | `split_whitespace`, `trim*` were there |
| prelude | `trim_matches`, `trim_start_matches`, `trim_end_matches` | missing | present | of a `&str` |
| prelude | `char_indices`, `bytes`, `Chars::next_back`, `Chars::as_str` | missing | present | `CharIndices`, `Bytes` double-ended |
| prelude | `is_char_boundary`, `get`, `split_at`, `char_at` | missing | present | `split_at`, `char_at` give `StringRangeError` |
| prelude | `slice` | partial | partial | stops the program where the spec gives `Result`; `get` is the checked one |
| prelude | `eq_ignore_ascii_case`, `to_ascii_lowercase`, `to_ascii_uppercase`, `is_ascii` | partial | present | `to_lowercase`/`to_uppercase` were ASCII only |
| prelude | `repeat`, `replace`, `replacen` | partial | present | |
| prelude | `parse` (`FromStr`) | partial | present | `parse_int` was `i64` only, unchecked for overflow |
| prelude | `String::new`, `with_capacity`, `len`, `capacity`, `push`, `push_str`, `pop`, `clear`, `truncate`, `as_str`, `into_bytes`, `from_utf8` | present | present | `push_str` now copies as a block |
| prelude | `String::insert`, `insert_str`, `remove`, `split_off`, `drain`, `replace_range`, `retain` | missing | present | each checks the place (`StringRangeError`) and leaves the text as it was where it fails |
| prelude | `String::make_ascii_lowercase`, `make_ascii_uppercase`, `reserve` | missing | present | |
| prelude | `String::from_utf8_lossy` | missing | present | each greatest bad part one U+FFFD |
| prelude | `String::try_*` (reserve failure) | missing | missing | allocation failure stops the program |
| `std::text` | `join_strings` | present | present | `std::text::join`, `concat` |

## 14-15. Slices and `Vec`

| module | item | before | after | notes |
|---|---|---|---|---|
| prelude | slice `len`, `get`, `first`, `last`, `split_first`, `split_at`, `iter`, `to_vec` | present | present | |
| prelude | slice `chunks`, `windows`, `starts_with`, `contains`, `position`, `rotate`, `fill`, `swap`.. | missing | present | StdLib3: `chunks`, `chunks_exact` (`remainder`), `windows` (double-ended), `contains`, `starts_with`, `ends_with`, `split_last`, `binary_search(_by, _by_key)` (Rust's halving), `partition_point`; of `&mut [T]` `reverse`, `rotate_left/right` (in place), `swap`, `fill`. `Vec`'s own `rotate_*`/`swap` still give `Result` |
| prelude | `SliceIter::next_back` | missing | present | `DoubleEndedIterator` |
| prelude | `Vec` (spec 15) | present | present | `insert`/`swap`/.. give `Result<_, T>`/`Result<(), ()>` for the spec's `Rejected`/`BoundsError` |
| prelude | `VecIntoIter::next_back` | missing | present | |
| prelude | `Vec::drain`, `partition`, `extract_if`, `resize_with` | missing | missing | |

## 16. Queues, stacks, heaps

| module | item | before | after | notes |
|---|---|---|---|---|
| `std::collections` | `VecDeque` | partial | present | was two `Vec`s (popping alternate ends could be quadratic; no `get_mut`, `insert`, `remove`, ..); now a ring buffer with every spec function plus `iter`, `iter_mut`, `retain`, `truncate`, `make_contiguous`, `extend`, `contains`, `index` |
| `std::collections` | `BinaryHeap` | partial | present | elements were copied (`Use<[0, *]>` only), `into_sorted_vec` was greatest first; now compared in place (any `Ord` type, `Drop` ones too), ascending, plus `with_capacity`, `replace_top`, `clear`, `append`, `iter`, `as_slice`, `capacity`, `reserve` |
| `std::collections` | `Stack<T>`, `WorkList<T>` aliases | missing | missing | no `type` aliases in stage 1; use `Vec`, `VecDeque` |

## 17. Hash maps and sets; ordered maps

| module | item | before | after | notes |
|---|---|---|---|---|
| `std::hash` | `HashMap::new`, `len`, `is_empty`, `get`, `get_mut`, `contains_key`, `insert`, `remove`, `entry`, `clear`, `into_entries` | present | present | |
| `std::hash` | `HashMap::iter`, `keys`, `values`, `values_mut`, `drain`, `remove_entry`, `get_key_value`, `with_capacity`, `reserve`, `insert_lossless`.. | missing | present | StdLib3 (no `insert_lossless`): `keys()` is an iterator now (was a `Vec`); `iter_mut`, `retain`, `extend`, `capacity`, `IntoIterator`, `Clone`/`Eq`/`Debug`/`Default`; `Entry` is Rust's (`OccupiedEntry`, `VacantEntry`, `and_modify`, `or_insert_with_key`, `or_default`, `key`, `remove_entry`..). `drain` gives `Vec`'s `IntoIter` |
| `std::hash` | `HashSet` basics | present | present | |
| `std::hash` | `HashSet::iter`, set algebra | missing | present | StdLib3: lazy `union`/`intersection`/`difference`/`symmetric_difference`, `is_subset`/`superset`/`disjoint`, `get`, `take`, `replace`, `retain`, `drain`, `from`, `extend` |
| `std::hash` | `Equivalent` (borrowed lookup) | present | present | as `Query<K>` |
| `std::collections` | ordered map (Rust's `BTreeMap`; not in the spec) | partial | present | `std::map` is persistent, copy-only keys, `len` linear; **added** `BTreeMap`: a balanced tree in place, owned keys and values (`String`, `Drop`), `insert`/`get`/`remove` in O(log n), `first`/`last`/`pop_*`, `entry`, `range`, double-ended `iter`/`keys`/`values`, `values_mut`, `retain`, `append`, `into_entries`, `IntoIterator`, borrowed lookup (`OrdQuery`: `&str` for `String` keys) |
| `std::collections` | ordered set (Rust's `BTreeSet`) | partial | present | `std::set` as `std::map`; **added** `BTreeSet` with `union`, `intersection`, `difference`, `symmetric_difference` (linear merges), `is_subset`.., `range`, `first`/`last`/`pop_*`, `take`, `get`, `retain` |

## 18. Iteration

| module | item | before | after | notes |
|---|---|---|---|---|
| prelude | `Iterator` | partial | partial | no `Effects`, no `size_hint` |
| prelude | `DoubleEndedIterator` | missing | present | slices, `Vec`'s `IntoIter`, `Chars`, `CharIndices`, `Bytes`, `VecDeque`'s, `BTreeMap`'s iterators |
| prelude | `ExactSizeIterator`, `FusedIterator`, `OwnedStepper`, `LendingIterator` | missing | missing | |
| `std::iterator` | `enumerate`, `chain`, `take`, `skip`, `zip`, `map`, `filter` | present | present | |
| `std::iterator` | `rev`, `peekable` (`peek`, `next_if`), `fuse`, `inspect`, `filter_map`, `scan` | missing | present | also `take_while`, `skip_while`, `step_by`, `flat_map` |
| `std::iterator` | `into_parts`/`into_inner` remainders | missing | partial | `Rev`, `Fuse`, `Peekable` |
| `std::iterator` | `fold`, `count`, `collect_vec` | partial | present | `collect_vec` **added**; `std::vec::collect` takes `&mut` |
| `std::iterator` | `try_fold_iter`, `fold_steps`, `FoldFailure`, `FindOutcome` | missing | missing | |

## 19. Traversal and sequence algorithms

| module | item | before | after | notes |
|---|---|---|---|---|
| `std::vec` | `each`, `fold`, `map`, `find_map`, `any`, `all`, `position`, `find`, `count` | partial | partial | copy-only element types |
| `std::vec` | `sort`, `sort_by`, `binary_search`, `dedup` | partial | partial | `Vec::sort`/`sort_by` stable in place |
| `std::vec` | `lower_bound`, `upper_bound`, `equal_range`, `find_subslice`, `common_prefix_len`, `UniqueMatch`, `try_*` | missing | missing | |

## 20-26. Hashing, formatting, memory, codecs, compiler structures

| module | item | before | after | notes |
|---|---|---|---|---|
| `std::hash`, `std::fingerprint` | hashing, canonical fingerprints | present | present | |
| prelude, `std::fmt` | `Formatter`, `format`, `format_debug` | partial | partial | no `FormatOptions`/output bound, no `try_format` |
| `std::diagnostic` | `Diagnostic`, `DiagnosticBag`, rendering | present | present | |
| `std::ptr`, `std::c`, `std::boxed` | layout, pointers, C strings | partial | partial | addresses are `usize` (Δ12) |
| `std::bytes` | `ByteReader`, `ByteBuf`, hex, base64 | present | present | |
| `std::index`, `std::graph`, `std::source`, `std::budget`, `std::parse` | compiler data structures | present | present | |

## 27-29. Host, streams, files, processes, clocks, randomness

| module | item | before | after | notes |
|---|---|---|---|---|
| `std::host` | `Console`, `FileRead`, `FileWrite`, `Diagnostic`, `ProcessEnvironment`, `ProcessArgs` | present | present | `run_host` (Δ: `&str` paths, `IoError` its own) |
| `std::stream` | `Read`, `Write`, `write_all`, `read_to_end`, `copy_stream`, `BufferReader`, `BufferWriter`, `MemoryCursor` | present | present | `read` gives a `Vec` |
| `std::stream` | `Seek`, `SeekFrom` | missing | present | `MemoryCursor` and `File` |
| `std::stream` | `read_exact`, `ReadExactError` | missing | present | |
| `std::stream` | `BufferedRead` | missing | missing | `Stdin::read_line` |
| `std::path` | `PathBuf` (`push`, `pop`, `parent`, `file_name`, `extension`, `components`, `join`) | present | present | StdLib3: Rust's semantics (components skip `.` but a first one, `parent` by components), `from`, `set_file_name`, `set_extension`, `with_*`, `file_stem`, `starts_with`/`ends_with`/`strip_prefix` |
| `std::path` | `OsString`, `OsStr`, borrowed `Path`, `Components` | missing | present | StdLib3: `Path<'a>`/`OsStr<'a>` are values that borrow (Rust's are unsized `&Path`); `Component` replaces the spec's `PathComponent`; also `std::ffi::{OsStr, OsString}`; paths are UTF-8 texts |
| `std::fs` | whole-file `read`, `write`, `append`, `metadata`, `read_dir`, `create_dir*`, `remove_*`, `rename`, `copy` | present | present | |
| `std::fs` | `File` handle: `open`, `create`, `create_new`, `open_with(OpenMode)`, read, write, `seek`, `sync_all`, `close` | missing | present | effect `FileHandle`; a `File` is linear (must be closed), as spec 29.2 |
| `std::process` | run to its end (`run_process`), `exit` | present | present | |
| `std::process` | `Command` (`arg`, `args`, `stdin`/`stdout`/`stderr`, `output`, `status`, `spawn`) | missing | present | built by value; runs to its end or spawns a `Child` |
| `std::process` | `Child`: `spawn`, `wait`, `terminate` | missing | present | effect `ChildProcess` (`[1, 1]`, answered by `run_host`), `Stdio` (`Inherit`/`Piped`/`Null`); linear `Child` (`id`, `take_stdin`/`stdout`/`stderr`, `kill`, `terminate`, `try_wait`, `wait`, `wait_with_output`) and linear `ChildStdin`/`ChildStdout`/`ChildStderr` (`Read`/`Write`, `close`), as spec 29.2 |
| `std::time` | `Duration`, `Instant`, `SystemTime`, `Clock`, `sleep` | present | present | |
| `std::random` | `Entropy`, `RandomSource`, `SeededRng`, `random_u64`, `random_below` | present | present | |

## 30-32. Generators, futures, tasks; errors

| module | item | before | after | notes |
|---|---|---|---|---|
| `std::generator`, `std::future`, `std::task` | generators, futures, structured tasks | present | present | single-threaded |
| `std::error`, prelude | `IntParseError`, `FloatParseError`, `RadixError`, `StringRangeError` | missing | present | |
| `std::error` | `LengthError`, `InsertError`, `StringEditError`, `ScratchError` | missing | missing | |
| `std::error` | `IoError` with `ErrorKind` | present | present | |

## Limits of what was added

- Float parsing keeps the first 19 significant digits; an input with more
  is rounded from those (Rust rounds the exact decimal): within 10⁻¹⁹ of a
  value halfway between two floats it may be one unit off.
- `std::fmt::fixed` is exact to 17 significant digits and writes zeros past
  them (Rust writes the exact digits).
- `split`, `lines` and the other splitting functions give `Vec`s, not
  iterators (existing programs index them).
