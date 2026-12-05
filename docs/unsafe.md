# Unsafe code guidelines

What code under `unsafe` may and may not do: raw pointers, `transmute`,
`read_out`/`overwrite`, the `mem_*` operations, `ptr_read`/`ptr_write`,
`slice_at`/`str_at`, the machine's shared cells, and calls to C. Each rule
says what in the compiler or a back end makes it a rule. Where the engines
disagree the rule is the stricter one, since a program is meant to run the
same on all of them.

The spec's rules (`glorious-language-specification.md` §15, §16) are the
intent; this text says what the implementation actually assumes, which is
what a rule has to protect today. Probes U1-U10 are listed at the end.
Status of the features themselves: `docs/stability.md` §10, §11.

## 1. What `unsafe` is

**What is unsafe to name** (the checker refuses it outside `unsafe { .. }`
or an `unsafe fn`):

- calling a function declared `unsafe fn`, or a function of an `unsafe trait`
  marked so (`Glorious/Check/Borrows.lean` 639-665). In the library that is,
  among others: `ptr_read`, `ptr_write`, `mem_alloc`, `mem_free`, `mem_copy`,
  `mem_realloc`, `heap_new`, `heap_take`, `heap_put`, `heap_machine_coming`
  (`library/prelude/intrinsics.glorious`, `scalars.glorious` 390-392);
  `ptr_ref_at`, `ptr_mut_ref_at`, `ptr_ref`, `ptr_mut_ref`, `fixed_ptr`,
  `slice_at`, `slice_mut_at`, `str_at`, `ptr_load`, `ptr_store`, `alloc_of`,
  `free_of`, `copy_of` (`scalars.glorious` 132-363); `repr_store`,
  `repr_load` (`layouts.glorious` 22-23); `std::ptr::as_ref`, `as_mut`,
  `element`, `write` (`library/std/ptr.glorious`); most of `std::c`;
  `std::thread::spawn_unchecked` and its companions;
- a function declared in `extern "C" { .. }`, and host operations
  (`Check/Expr.lean` 1745-1756);
- `transmute`, `read_out`, `overwrite` (`Check/Expr.lean` 1824-1857).

**What is safe**: making a raw pointer from an address or another pointer
(`ptr_at`, `ptr_mut_at`, `ptr_offset_bytes`, `ptr_elem`, `ptr_offset`,
`ptr_const`, `ptr_mut_beside`), reading its address, `size_of`, `align_of`
(`scalars.glorious` 324-349, `intrinsics.glorious` 69); `std::ptr::ptr`,
`ptr_mut`, `dangling`; `std::c::null`, `ptr_add`. A raw pointer is
`Use<[0, *]>`: any number of copies (`std/ptr.glorious` 12-13; the
prelude's `Ptr<T>(usize)` is a struct of one `usize`).

**Where permission reaches.** The statements of an `unsafe { .. }` block
(`Check/Expr.lean` 2750-2757), and the whole body of an `unsafe fn`
(`Borrows.lean` 639: `unsafeFns.contains s.owner.id`; the spec §15.1 wants
explicit unsafe scopes there too). Not a callable written inside either: its
body is checked with permission off (`Check/Expr.lean` 3066-3069). There is
no `unsafe Fn` bound (`docs/decisions.md` "What is unsafe").

**What is still checked.** Types, borrows, uses and lifetimes, as anywhere
else (`docs/decisions.md` "What is unsafe"). What is not: that the operation
is meaningful. `docs/soundness.md` ("What is claimed") says it outright: code
under `unsafe` is held to nothing but types, and the soundness argument
covers only programs with no `unsafe` block, `extern` function or `unsafe fn`
of their own. **A safe function containing `unsafe { .. }` is trusted**: its
author promises that no safe caller can reach a fault through it
(`docs/decisions.md` "What is unsafe", "Limits").

**Where such a program runs.** Foreign calls and memory by address have no
meaning on the Core machine and the Lean bytecode machine: a program that
reaches one stops there. It runs on the Rust VM (`glorious run`) and natively
(`glorious native`) (`docs/decisions.md` "What is unsafe", "Threads of the
system's").

## 2. Three memories

The engines do not share one model of memory, and unsafe code meets the
difference first.

| engine | a value | a reference | memory by address |
|---|---|---|---|
| Core / Lean bytecode machine | a tree; in memory, bytes by `Lay`, and what is not bytes (a callable, a box) held by an id (`Glorious/Lay.lean` 62-67, 93-129) | an address, or an id with the top bit set (`Lay.lean` 99-100, 120-124) | blocks the machine checks |
| Rust VM | a tree: `Value::Data(Rc<Data>)`, `Value::Clo`, `Value::Int(i128)` (`vm/src/lib.rs` 26-35) | `Value::Ref(cell, path)`: a cell number and the steps to the part, **not an address** (`lib.rs` 32-34) | process memory from `alloc_zeroed`; live blocks and freed blocks tracked; the last 4096 freed kept from reuse (`lib.rs` 1159-1194) |
| native | bytes laid out by the type; locals are `alloca` slots (`Glorious/Native.lean` 15-27) | an address (`Lay.addr`, LLVM `ptr`) | C's `malloc` (`vm/src/rt3.rs` 165-184) |

So: an address computed from a reference is meaningful natively and a stop on
the VM (U1); a value seen as another layout is bytes natively and a stop on
the VM at its first use (U2, U4); a use after `mem_free` is a stop on the VM
and undefined natively (U5). **Rule: code meant to run on every engine does
no arithmetic on what a reference was transmuted to, and reinterprets no
bytes except through `ptr_read`/`ptr_write` on memory from `mem_alloc` or
C.**

## 3. Layouts

What a value is in bytes (`Glorious/Lower/Layout.lean` 73-123,
`Glorious/Lay.lean`), the same on the native back end and in the cells of the
machines (`Lay.write`, `Lay.read`). Little-endian (x86-64, the one target).

| type | size, alignment | bytes |
|---|---|---|
| `iN`, `uN`, `usize`, `isize` | N/8, N/8 (`i128` 16, 16) | two's complement (`Layout.lean` 76-77; widths in `Syntax/Ast.lean` 715-719) |
| `f64` | 8, 8 | its IEEE bits (held as the `i64` of the same bits: `Ast.lean` 721-726) |
| `f32`, `char` | 4, 4 | IEEE bits; the scalar value |
| tuple, struct, one-constructor enum | fields in declaration order, each at the next multiple of its alignment; size rounded up to the largest alignment (`Lay.lean` 83-91; P48 in `docs/stability.md`: `(u8, i32, u8)` is 12) | no reordering, no niches |
| enum of several constructors | **one** tag byte at offset 0: the constructor's index in declaration order; then that constructor's fields placed from offset 1 at their alignment; size the largest, rounded up (`Layout.lean` 118-122; `Lay.write` 112-116) | `Bool` = `Result<(), ()>`: `true` is byte **0**, `false` byte **1** (U8, U9). Not C's `_Bool`. |
| `&T`, `&mut T`, `&[T]`/`&str` field `at` | 8, 8 | an address |
| `&[T]`, `&mut [T]` | 16, 8 | `{ at: *mut T, len: usize }` (`scalars.glorious` 148-149) |
| `&str` | 16, 8 | `{ at: usize, len: usize }`, bytes of UTF-8 (`scalars.glorious` 298) |
| `*const T`, `*mut T` | 8, 8 | an address (`Lay.pointer`: an LLVM `ptr` natively, a `u64` to the machines: `Lay.lean` 32-36) |
| `[T; N]` | N × stride | elements one after another (`Layout.lean` 83-89) |
| a callable (function, closure, resumption, label) | 16, 8 | code pointer, captures pointer (`Layout.lean` 106; `Native.lean` 23-25) |
| a type that holds itself | 8, 8 | an owned pointer to a heap block of its layout (`Layout.lean` 92-99) |
| `!` | 0, 1 | nothing |

Padding is not a value: nothing writes it, and copies may or may not carry it
(`Native.lean` `copyBytes` copies whole layouts; `put` copies a local's
size). **Do not read padding, and do not compare or hash a value's bytes.**

**Open:** an enum of more than 256 constructors would need a tag wider than
the one byte `Lay.write` writes (`Lay.lean` 115); not tried.

## 4. What the native back end assumes

From the IR the native writer emits (`Glorious/Native.lean`), compiled by
`clang -O2` (`Main.lean` 889-894). These are the facts LLVM is given, and so
what unsafe code must keep true or have its program miscompiled.

1. **Loads and stores of a typed value are at its natural alignment.**
   Integers are loaded with `align` their size (`Native.lean` 169-180,
   190-210), pointers with `align 8`, aggregates copied with `memcpy` at the
   layout's alignment (`Native.lean` 212-215). So **a reference made from a
   raw pointer (`ptr_ref`, `ptr_mut_ref`, `ptr_ref_at`, `slice_at`, `str_at`,
   `repr_load`, `ptr_load`, `std::ptr::as_ref`) must point at an address that
   is a multiple of `align_of<T>()`.**
2. **Fields and elements are reached with `getelementptr inbounds`**
   (`Native.lean` 162-166, 1512-1521, 1713-1714). An `inbounds` address
   outside the allocation the base points into is poison. So **the whole
   `T` a reference points at lies inside one live allocation** (a frame
   slot, a heap block, a static, C's memory).
3. **A raw pointer moved on (`ptr_offset_bytes`, `ptr_elem`) is a plain
   `getelementptr i8`, wrapping** (`Native.lean` `memOp` `.offset`;
   `intrinsics.glorious` 66-69): it keeps the provenance of the pointer it
   came from (`docs/decisions.md` "Raw pointers are pointers natively"). An
   address `mem_alloc`, `mem_realloc` or a static gives is written to its
   `usize`
   as the pointer it is and read back as one by `mem_free`, `mem_copy`,
   `ptr_read`, `ptr_write` (`storeAddr`, `addrOf`). A pointer made from a
   number that arithmetic made (`ptr_mut_at(a + n)`, `PtrMut(n)`) is an
   `inttoptr` and has whatever provenance LLVM gives an `inttoptr`.
   **Derive pointers from pointers**, not from addresses: an address made
   by arithmetic on `usize` loses what LLVM knows of the object.
4. **References are Rust's: `noalias`.** A parameter declared `&mut T`, and
   the address of a `&mut [T]` parameter, is `noalias`; one declared `&T`,
   and the address of a `&[T]`, is `noalias readonly`, unless `T` holds an
   `UnsafeCell` in its own bytes (`Lower.paramAttr`; `docs/soundness.md`
   "What native code assumes of references"). Nothing else is said (no
   `nonnull`, `dereferenceable`, TBAA). So, as in Rust, **it is undefined
   behaviour for unsafe code to make two `&mut` that overlap and are live
   together, or a `&mut` and a `&` that do, or to write memory a live `&`
   reaches** (through a raw pointer made from it, or any other way) **unless
   the memory is inside an `UnsafeCell`**: a function given such references
   is compiled as if nothing else touched them while it runs. A raw pointer
   made from a reference reaches only what the reference does. A type whose
   functions taking `&Self` change bytes of the value itself keeps those in
   an `UnsafeCell<T>` (the prelude's: `unsafe_cell_new`, and
   `unsafe_cell_get(&c)`, a `*mut T` to what it holds). None of the
   library's do today: `std::thread`'s cells, `Mutex`, `Shared` and the
   rest hold a cell's number, and what they change is the cell's, reached
   through no reference; `Vec` and `String` change their elements through
   the pointer they hold, which a `&Vec` does not reach.
5. **`mem_alloc` memory is uninitialized natively.** `glo3_alloc` is
   declared `noalias` with `allockind("alloc,uninitialized,aligned")` and
   `"alloc-family"="glo3"` (`Native.lean` 3297) and is C's `malloc`
   (`rt3.rs` 165-184). The intrinsic's comment says the block is zeroed
   (`intrinsics.glorious` 57-60), and on the Rust VM it is
   (`lib.rs` 1944-1948 `alloc_zeroed`), but natively reading it before
   writing it is reading an undefined value (U7). **Write before you read.**
   Recorded in `local://gaps.md`.
6. **Allocation pairs.** `glo3_free` is declared `allockind("free")` of the
   same family (`Native.lean` 3290). **Free a `mem_alloc` block with
   `mem_free` and nothing else; never give `mem_free` memory C made.** On the
   VM `mem_free` of anything that is not a live `mem_alloc` block is a stop
   (`lib.rs` 1965-1966); natively it is C's `free` and undefined.
7. **Arithmetic is checked** (`llvm.*.with.overflow`, `Native.lean` 555,
   3334): an overflow is a stop, not a wrap, unless written with
   `int_wrapping_add`/`int_wrapping_mul` (`intrinsics.glorious` 16-18).
8. **A frame slot does not move while its frame is live**, and is gone when
   the frame returns (`Native.lean` 15-18; `docs/abi-3.md` §3). A
   **fiber's stack** (a handler's computation) is 256 MiB reserved, never
   moved, and given to the next fiber once its own is done (`rt3.rs`
   467-476, 641-650). **A pointer into a frame or a fiber's stack is valid
   only while that frame is live or that fiber is not freed.**
9. **A closure's captures** are in a frame slot where the closure does not
   outlive the frame, otherwise in a block from `glo3_env_alloc` that is
   freed when the callable is given up (`Native.lean` 65-70; `rt3.rs`
   117-160). **Do not keep the address of a callable's captures, and do not
   build a callable out of bytes.** The runtime tells a resumption from a
   closure by the first word of the captures (`FIBER_MAGIC`, `rt3.rs`
   464-466, 659-667); a forged callable could be taken for a fiber. (Open:
   whether safe code can reach it. Two tries, a cancelled closure whose
   first capture is that word, with and without a resumptive operation in
   the program, did not.)

## 5. The operations, one by one

### `transmute(v)`

The checker asks nothing of the two types and does not carry a borrow
through it (`Check/Expr.lean` 1848-1857; `Check/Types.lean` 2169).

- Native: the source local's bytes are copied into the destination slot, as
  many as the **source's** size (`Native.lean` 499-507 `moveInto`, `put`
  2105); whole numbers of different widths are converted (truncated or
  sign/zero-extended), not reinterpreted.
- VM: the value as it is (`Glorious/Host.lean` 137, 181): an integer stays
  that integer at the new type, a reference stays a reference, a tree stays
  that tree.

**May:** reinterpret a whole number as another whole number of any width
(both engines truncate to the destination's bits: U10); see an `f64`'s bits
as `i64` and back (U3); turn a reference into an integer and **that integer
back into a reference of the same type** (`std::ptr` does exactly this:
`std/ptr.glorious` 16-25).

**May not:** transmute between types of different sizes (natively the
source's bytes are written into a smaller slot: a write past it); make a
value a constructor of its type does not make (an enum tag byte past the
last constructor, a `char` that is not a scalar value: spec §15.3; U4: the
VM stops, native code went wrong in the case tried, and in general is not
guaranteed to); make a reference or callable from an integer that did not
come from one; do arithmetic on an integer that came from a reference (U1:
the VM stops); transmute a value with a `drop` so that it is destroyed as
another type.

### `read_out(r)`, `overwrite(r, v)`, `ptr_load`, `ptr_store`, `repr_load`, `repr_store`

`read_out` copies what a reference points to and leaves it there: the value
is then in two places (`Check/Expr.lean` 1836-1847). `overwrite` puts a value
where a reference points and neither returns nor destroys what was there
(`Check/Expr.lean` 1824-1835). `ptr_load`/`repr_load` are `read_out` at an
address; `ptr_store`/`repr_store` are `overwrite` there (`scalars.glorious`
350-353; `layouts.glorious` 15-23).

**May:** move a value out of a place that is then treated as
uninitialized (`Vec::pop`, `vec_take_at`: `vec.glorious` 359); write into a
place that holds nothing (fresh `mem_alloc` memory, a moved-from slot).

**May not:** use or destroy the copy left behind once `read_out` has taken a
non-`Use<[0, *]>` value out (two owners: its `drop` would run twice; spec
§15.2); `overwrite` a place that holds a value with a `drop` or one that has
to be used without taking it out first (it is lost, and a `Use<[1, 1]>`
obligation broken); store a value of `T` where the memory is not
`align_of<T>()`-aligned or not `size_of<T>()` long.

### `ptr_read<T>(at, bits)`, `ptr_write(at, bits, v)`

So many bits at an address, signed if `bits > 0`, unsigned if negative
(`intrinsics.glorious` 50-54). Natively a `load`/`store iN ... align 1`,
not atomic, not volatile (`Native.lean` 1738-1752). On the VM a read or
write any byte of which is in a block the program freed is a stop
(`lib.rs` 1982-1992, 1185-1194); C's memory is not checked.

**May:** read and write unaligned (align 1 natively; U6 on the VM); read and
write memory from `mem_alloc` and from C.

**May not:** touch memory that is not live (freed, a frame that returned, a
fiber freed); race with another thread (no ordering: `docs/concurrency.md`
§5); read bytes nothing wrote (mem_alloc's, natively: §4.5); use widths other
than 8, 16, 32, 64, 128.

### `mem_alloc`, `mem_free`, `mem_copy`, `mem_realloc`

| | native (`rt3.rs`) | VM (`lib.rs`) |
|---|---|---|
| `mem_alloc(size, align)` | `malloc` (align ≤ 16) or `posix_memalign`; size 0 made 1; out of memory aborts (165-184); **uninitialized** | `alloc_zeroed` with `Layout::from_size_align`; a bad alignment is a stop (1944-1963); **zeroed** |
| `mem_free(at)` | C's `free` (346-349) | the block must be a live `mem_alloc` one, else stop; kept from reuse for 4096 frees (1965-1981) |
| `mem_copy(to, from, n)` | `llvm.memmove` (`Native.lean` 1753-1754): overlap allowed | `ptr::copy`, both ranges checked live (2009-2014) |
| `mem_realloc(at, size, align)` | C's `realloc` (align ≤ 16), else allocate, copy `malloc_usable_size` bytes, free (322-341) | a new zeroed block, the old contents copied, the old freed (1999-2008) |

**May:** allocate with a power-of-two alignment; copy overlapping ranges with
`mem_copy`. **May not:** read a fresh or grown block before writing it (the
engines disagree: zeros on the VM, undefined natively); use the old address
after `mem_realloc` (on the VM it is freed at once; natively it may or may
not move); free twice; free what `mem_alloc` did not make; give `mem_alloc`
memory to C's `free` or C's memory to `mem_free`.

### `slice_at`, `slice_mut_at`, `str_at`, `ptr_ref`, `ptr_mut_ref`, `std::ptr::as_ref`/`as_mut`

Each makes a reference whose lifetime **the caller chooses** (`'a` is a
free parameter: `scalars.glorious` 151-154, 299-301, 326-336;
`std/ptr.glorious` 24-25). The checker then holds every use to that
lifetime, and to nothing else.

**May:** view memory the caller owns for as long as it provably stays live
and unchanged-by-others, as `Vec::as_slice` does (`scalars.glorious` 229).

**May not:** choose a lifetime longer than the memory lives (a slice into a
`Vec` past a `push` that may reallocate it, into a frame past its return);
make two `&mut` (or a `&mut` and a `&`) that overlap and are live together
(§4.4); make a `&[T]` over elements not all initialized; make a `&str` over
bytes that are not UTF-8: the library decodes without checking and reads
past the end of a cut sequence (`library/prelude/string.glorious` 218-245,
`Chars`); give a length whose `len * size_of<T>()` overflows or leaves the
allocation (§4.2).

### The shared cells: `heap_new`, `heap_take`, `heap_put`

A cell is a number; its content is moved in and out whole (`rt3.rs`
694-768; `lib.rs` 1375-1443). The type of what a cell holds is said only by
the `[T; 0]` given beside it (`scalars.glorious` 385-392), which nothing
checks against the cell. Natively `heap_take` copies `min(stored, wanted)`
bytes (`rt3.rs` 738-740).

**May not:** take a cell at a type other than the one it was filled with
(`std::thread::held_at`, `spawn_unchecked`'s cell numbers:
`library/std/thread.glorious` 37-38, 151-175); take from a cell and not put
back where another holder will take it (it then waits or stops:
`docs/concurrency.md` §4). Values left in a cell are never destroyed, and a
cell is never freed (`rt3.rs` 698-723: the table only grows).

### Calls to C

What goes across: whole numbers (passed as `i64`), `f32`, `f64`, and
addresses (`*const T`, `*mut T`, `usize`) (`Native.lean` 1771-1820;
`docs/decisions.md` "What C is given"). On the VM at most six integer and
eight float arguments, the function found by `dlsym` in the process, then in
`libm.so.6` (`lib.rs` 1212-1297); natively a direct call, linked with `-lm
-ldl -lpthread` (`Main.lean` 889-894). Output written so far is flushed
before each call (`Native.lean` 1811; `lib.rs` 1289-1291).

**May:** pass scalars and addresses of memory that stays live and is not
used by Glorious code while C uses it; pass a `c_callback` address.

A `#[repr(C)]` struct goes by value where the x86-64 System V convention
puts it, and by pointer as `*const T`/`*mut T` (`docs/decisions.md` "C
interop: `#[repr(C)]` by value"); an `extern "C" fn` written in the
language is what C calls, natively through a bridge with its C signature.

**May not:** pass a struct that is not `#[repr(C)]`, a `Bool` as C's `bool` (§3: `true` is 0), a
`&str` as a C string (no terminating zero: use `std::c::c_string`), a
reference that C keeps past the call; free C's memory with `mem_free`;
`longjmp` or unwind through Glorious frames ("what C does with `longjmp` or
its own unwinding is outside the language": `docs/decisions.md` "Handlers
natively: fibers, threads and C"; spec §16.4).

### Callbacks: `c_callback(f, n)`

An address C can call with up to five whole numbers, which runs `f`
(`rt3.rs` 777-862; `lib.rs` 1299-1373). `f` performs no effect and jumps to
no label (`docs/decisions.md` "What C is given"). The code page and the
callable are never freed (`rt3.rs` 788-789, 840-842). If `f` goes wrong or
unwinds, C cannot be told: the program says so and exits with 2 (`rt3.rs`
810-819). Called from a thread other than the one that made it, it runs on
that thread (natively) or on a machine of its own (VM): see
`docs/concurrency.md`.

**May not:** rely on it being freed; let C call it after what it captured by
address (not by value) has gone.

## 6. A checklist for an `unsafe` block

1. Every pointer made into a reference is aligned for `T`, inside one live
   allocation, and points at an initialized, valid `T` (§4.1, §4.2, §5).
2. No `&mut` overlaps any other live reference to the same bytes (§4.4).
3. The lifetime chosen for `slice_at`/`str_at`/`ptr_ref` ends before the
   memory can be freed, moved or written by someone else.
4. Each value copied out by `read_out`/`ptr_load` has exactly one owner
   afterwards; each `overwrite`/`ptr_store` writes into a place holding
   nothing that needs destroying.
5. Memory from `mem_alloc` is written before it is read and freed once with
   `mem_free`; C's memory is freed by C.
6. `transmute` only between types of one size, and never to make a
   reference, callable or enum value that was not one.
7. Nothing reached by raw pointers is touched by two threads unless one of
   them is synchronised with the other through a cell or `join_os`
   (`docs/concurrency.md` §5).
8. The safe function around the block cannot be called by safe code in a
   way that breaks 1-7.

## 7. Open questions

- The intrinsic says `mem_alloc` zeroes; native code does not. Which is the
  contract? (`local://gaps.md`)
- Whether `transmute` should be refused between types of different sizes,
  as Rust's is; today natively it writes past the destination.
- What provenance an address that went through C or through `usize`
  arithmetic has: LLVM's `inttoptr` rules decide today.
- `Lay.held`, the layout of what no type decided (`Layout.lean` 43-45, 91),
  is an id on the machines: what unsafe code may do with one is unspecified.

## Probes

Each a program of its own; `run` is the Rust VM, `native` the built program.

- U1 `let a: usize = unsafe { transmute(&x) }; say(a > 0usize)` → run: "an
  arithmetic intrinsic is applied to (0, <ref ..>)"; native: `true`.
- U2 `let t: (i32, i32) = unsafe { transmute(4294967297i64) }` → run: "does
  not have the field being read"; native: `1`, `1`.
- U3 `transmute(1.0f64)` as `i64` → `4607182418800017408` on both.
- U4 `transmute(7u8)` as a three-constructor enum, then matched → run: "no
  clause ... matches"; native: "the program went wrong".
- U5 `mem_free(a)` then `ptr_read<i64>(a, 64)` → run: stop; native: an
  undefined value (printed `-0`).
- U6 `ptr_write(a + 1, 64, 77)` then `ptr_read<i64>(a + 1, 64)` → run: 77.
- U7 `mem_alloc(64, 8)`, write, free, `mem_alloc(64, 8)` again and read →
  run: `0`; native: `-0`.
- U8 `transmute(true)`, `transmute(false)` as `u8` → native: 0, 1; run: "not
  laid out as u8".
- U9 `repr_store(a, (7i64, true))`, `ptr_read<u8>(a + 8, -8)` → 0 on both;
  `repr_load` gives back 7.
- U10 `transmute(300i64)` as `u8` → 44; `transmute(-1i64)` as `u64` →
  18446744073709551615; on both.
