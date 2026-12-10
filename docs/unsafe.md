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
  marked so (`compiler/front/types/`, `compiler/front/uses/`). In the library that is,
  among others: `ptr_read`, `ptr_write`, `mem_alloc`, `mem_free`, `mem_copy`,
  `mem_realloc`, `heap_new`, `heap_take`, `heap_put`, `heap_machine_coming`
  (`library/prelude/intrinsics.glorious`, `scalars.glorious`);
  `ptr_ref_at`, `ptr_mut_ref_at`, `ptr_ref`, `ptr_mut_ref`, `fixed_ptr`,
  `slice_at`, `slice_mut_at`, `str_at`, `ptr_load`, `ptr_store`, `alloc_of`,
  `free_of`, `copy_of` (`scalars.glorious`); `repr_store`,
  `repr_load` (`layouts.glorious`); `std::ptr::as_ref`, `as_mut`,
  `element`, `write` (`library/std/ptr.glorious`); `std::mem::forget`,
  `std::mem::assume_init` (`library/std/mem.glorious`); most of `std::c`;
  `std::thread::spawn_unchecked` and its companions;
- a function declared in `extern "C" { .. }`, and host operations
  (`compiler/front/types/`);
- `transmute`, `read_out`, `overwrite` (`compiler/front/types/`).

**What is safe**: making a raw pointer from an address or another pointer
(`ptr_at`, `ptr_mut_at`, `ptr_offset_bytes`, `ptr_elem`, `ptr_offset`,
`ptr_const`, `ptr_mut_beside`), reading its address, `size_of`, `align_of`
(`scalars.glorious` 324-349, `intrinsics.glorious` 69); `std::ptr::ptr`,
`ptr_mut`, `dangling`; `std::c::null`, `ptr_add`. A raw pointer is
`Use<[0, *]>`: any number of copies (`std/ptr.glorious` 12-13; the
prelude's `Ptr<T>(usize)` is a struct of one `usize`).

**Where permission reaches.** The statements of an `unsafe { .. }` block
(`compiler/front/types/`), and the whole body of an `unsafe fn`
(`compiler/front/uses/`; the spec §15.1 wants
explicit unsafe scopes there too). Not a callable written inside either: its
body is checked with permission off. There is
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
meaning in the formal Core semantics (`compiler/proofs/Glorious/Formal/`).
They run on the Rust VM (`compiler/vm/`) and natively (`glorious2 native`,
`GLORIOUS_BACKEND=x86`, or `glorious2 c`).

## 2. Memory models across engines

The engines do not share one model of memory, and unsafe code meets the
difference first.

| engine | a value | a reference | memory by address |
|---|---|---|---|
| Formal Core semantics (`compiler/proofs/Glorious/Formal/`) | structured Core value | abstract region/loan reference | outside safe Core soundness scope |
| Rust VM (`compiler/vm/src/lib.rs`) | a tree: `Value::Data(Rc<Data>)`, `Value::Clo`, `Value::Int(i128)` | `Value::Ref(cell, path)`: a cell number and the steps to the part, **not an address** | process memory from `alloc_zeroed`; live blocks and freed blocks tracked; the last 4096 freed kept from reuse |
| native (`compiler/stage2/native/`, `x86/`, `cgen/`, `compiler/runtime/`) | bytes laid out by the type; locals are stack/`alloca` slots | an address (LLVM `ptr` / native pointer) | C's `malloc` (`compiler/runtime/rt.glorious`, `intrinsics.c`) |

So: an address computed from a reference is meaningful natively and a stop on
the VM (U1); a value seen as another layout is bytes natively and a stop on
the VM at its first use (U2, U4); a use after `mem_free` is a stop on the VM
and undefined natively (U5). **Rule: code meant to run on every engine does
no arithmetic on what a reference was transmuted to, and reinterprets no
bytes except through `ptr_read`/`ptr_write` on memory from `mem_alloc` or
C.**

## 3. Layouts

What a value is in bytes (`compiler/stage2/lower/`, `compiler/stage2/direct/`),
the same across native backends (LLVM, direct x86-64, C99) and layout queries.
Little-endian on x86-64, aarch64, and wasm32 (pointer width is 8 bytes on
64-bit targets, 4 bytes on `wasm32`).

| type | size, alignment | bytes |
|---|---|---|
| `iN`, `uN`, `usize`, `isize` | N/8, N/8 (`i128` 16, 16; `usize`/`isize` target pointer width) | two's complement |
| `f64` | 8, 8 | its IEEE bits |
| `f32`, `char` | 4, 4 | IEEE bits; the scalar value |
| tuple, struct, one-constructor enum | fields in declaration order, each at the next multiple of its alignment; size rounded up to the largest alignment (e.g., `(u8, i32, u8)` is 12) | no reordering, no niches |
| enum of several constructors | **one** tag byte at offset 0: the constructor's index in declaration order; then that constructor's fields placed from offset 1 at their alignment; size the largest, rounded up | `Bool` = `Result<(), ()>`: `true` is byte **0**, `false` byte **1** (U8, U9). Not C's `_Bool`. |
| `&T`, `&mut T`, `&[T]`/`&str` field `at` | pointer width (8 on 64-bit) | an address |
| `&[T]`, `&mut [T]` | 2 × pointer width (16, 8 on 64-bit) | `{ at: *mut T, len: usize }` (`scalars.glorious`) |
| `&str` | 2 × pointer width (16, 8 on 64-bit) | `{ at: usize, len: usize }`, bytes of UTF-8 (`scalars.glorious`) |
| `*const T`, `*mut T` | pointer width (8, 8 on 64-bit) | an address (LLVM `ptr` natively) |
| `[T; N]` | N × stride | elements one after another |
| a callable (function, closure, resumption, label) | 2 × pointer width (16, 8 on 64-bit) | code pointer, captures pointer |
| a type that holds itself | pointer width (8, 8 on 64-bit) | an owned pointer to a heap block of its layout |
| `!` | 0, 1 | nothing |

Padding is not a value: nothing writes it, and copies may or may not carry it
(whole-layout copies copy padding bytes). **Do not read padding, and do not
compare or hash a value's bytes.**

**Open:** an enum of more than 256 constructors needs a tag wider than one byte.

## 4. What the native back end assumes

From the LLVM bitcode emitted by `compiler/stage2/native/` and compiled by
`clang -O2` (`compiler/native/`). These are the facts LLVM is given, and so
what unsafe code must keep true or have its program miscompiled.

1. **Loads and stores of a typed value are at its natural alignment.**
   Integers are loaded with `align` their size, pointers with pointer alignment,
   and aggregates copied with `memcpy` at the layout's alignment. So **a
   reference made from a raw pointer (`ptr_ref`, `ptr_mut_ref`, `ptr_ref_at`,
   `slice_at`, `str_at`, `repr_load`, `ptr_load`, `std::ptr::as_ref`) must
   point at an address that is a multiple of `align_of<T>()`.**
2. **Fields and elements are reached with `getelementptr inbounds`.**
   An `inbounds` address outside the allocation the base points into is poison.
   So **the whole `T` a reference points at lies inside one live allocation** (a
   frame slot, a heap block, a static, C's memory).
3. **A raw pointer moved on (`ptr_offset_bytes`, `ptr_elem`) is a plain
   `getelementptr i8`, wrapping** (`intrinsics.glorious`): it keeps the
   provenance of the pointer it came from (`docs/decisions.md` "Raw pointers are
   pointers natively"). An address `mem_alloc`, `mem_realloc` or a static gives
   is preserved as a pointer for `mem_free`, `mem_copy`, `ptr_read`, and
   `ptr_write`. A pointer made from a number that arithmetic made
   (`ptr_mut_at(a + n)`, `PtrMut(n)`) is an `inttoptr` and has whatever
   provenance LLVM gives an `inttoptr`. **Derive pointers from pointers**, not
   from addresses: an address made by arithmetic on `usize` loses what LLVM
   knows of the object.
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
   `"alloc-family"="glo3"` (`compiler/stage2/native/`) and calls C's `malloc`
   (`compiler/runtime/rt.glorious`). On the Rust VM (`compiler/vm/src/lib.rs`)
   it uses `alloc_zeroed`, but natively reading it before writing it is reading
   an undefined value (U7). **Write before you read.**
6. **Allocation pairs.** `glo3_free` is declared `allockind("free")` of the
   same family. **Free a `mem_alloc` block with `mem_free` and nothing else;
   never give `mem_free` memory C made.** On the VM `mem_free` of anything that
   is not a live `mem_alloc` block is a stop (`compiler/vm/src/lib.rs`);
   natively it is C's `free` and undefined.
7. **Arithmetic is checked** (`llvm.*.with.overflow`, `compiler/stage2/native/`):
   an overflow is a stop, not a wrap, unless written with
   `int_wrapping_add`/`int_wrapping_mul` (`library/prelude/intrinsics.glorious`).
8. **A frame slot does not move while its frame is live**, and is gone when
   the frame returns (`docs/abi-3.md` §3). A **fiber's stack** (a handler's
   computation) is reserved, never moved, and reused once its own fiber is done
   (`compiler/runtime/rt.glorious`). **A pointer into a frame or a fiber's
   stack is valid only while that frame is live or that fiber is not freed.**
9. **A closure's captures** are in a frame slot where the closure does not
   outlive the frame, otherwise in a block from `glo3_env_alloc` that is
   freed when the callable is given up (`compiler/runtime/rt.glorious`). **Do
   not keep the address of a callable's captures, and do not build a callable
   out of bytes.** The runtime tells a resumption from a closure by the first
   word of the captures (`FIBER_MAGIC`); a forged callable could be taken for a
   fiber.

## 5. The operations, one by one

### `transmute(v)`

The checker asks nothing of the two types and does not carry a borrow
through it (`compiler/front/types/`).

- Native: the source local's bytes are copied into the destination slot, as
  many as the **source's** size (`compiler/stage2/native/`); whole numbers of
  different widths are converted (truncated or sign/zero-extended), not
  reinterpreted.
- VM (`compiler/vm/src/lib.rs`): the value as it is: an integer stays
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
is then in two places (`compiler/front/types/`). `overwrite` puts a value
where a reference points and neither returns nor destroys what was there.
`ptr_load`/`repr_load` are `read_out` at an address; `ptr_store`/`repr_store`
are `overwrite` there (`scalars.glorious`; `layouts.glorious`).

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
(`intrinsics.glorious`). Natively a `load`/`store iN ... align 1`,
not atomic, not volatile (`compiler/stage2/native/`). On the VM a read or
write any byte of which is in a block the program freed is a stop
(`compiler/vm/src/lib.rs`); C's memory is not checked.

**May:** read and write unaligned (align 1 natively; U6 on the VM); read and
write memory from `mem_alloc` and from C.

**May not:** touch memory that is not live (freed, a frame that returned, a
fiber freed); race with another thread (no ordering: `docs/concurrency.md`
§5); read bytes nothing wrote (mem_alloc's, natively: §4.5); use widths other
than 8, 16, 32, 64, 128.

### `mem_alloc`, `mem_free`, `mem_copy`, `mem_realloc`

| | native (`compiler/runtime/rt.glorious`) | VM (`compiler/vm/src/lib.rs`) |
|---|---|---|
| `mem_alloc(size, align)` | `malloc` (align ≤ 16) or `posix_memalign`; size 0 made 1; out of memory aborts; **uninitialized** | `alloc_zeroed` with `Layout::from_size_align`; a bad alignment is a stop; **zeroed** |
| `mem_free(at)` | C's `free` | the block must be a live `mem_alloc` one, else stop; kept from reuse for 4096 frees |
| `mem_copy(to, from, n)` | `llvm.memmove` (`compiler/stage2/native/`): overlap allowed | `ptr::copy`, both ranges checked live |
| `mem_realloc(at, size, align)` | C's `realloc` (align ≤ 16), else allocate, copy, free | a new zeroed block, the old contents copied, the old freed |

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

A cell is a number; its content is moved in and out whole
(`compiler/runtime/rt.glorious`; `compiler/vm/src/lib.rs`). The type of what a
cell holds is said only by the `[T; 0]` given beside it (`scalars.glorious`),
which nothing checks against the cell. Natively `heap_take` copies
`min(stored, wanted)` bytes.

**May not:** take a cell at a type other than the one it was filled with
(`std::thread::held_at`, `spawn_unchecked`'s cell numbers:
`library/std/thread.glorious`); take from a cell and not put
back where another holder will take it (it then waits or stops:
`docs/concurrency.md` §4). Values left in a cell are never destroyed, and a
cell is never freed (the table only grows).

### Calls to C

What goes across: whole numbers (passed as `i64`), `f32`, `f64`, and
addresses (`*const T`, `*mut T`, `usize`) (`compiler/stage2/native/`;
`docs/decisions.md` "What C is given"). On the VM at most six integer and
eight float arguments, the function found by `dlsym` in the process, then in
`libm.so.6` (`compiler/vm/src/lib.rs`); natively a direct call, linked with
`-lm -ldl -lpthread` (`compiler/native/`). Output written so far is flushed
before each call.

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
(`compiler/runtime/rt.glorious`; `compiler/vm/src/lib.rs`). `f` performs no
effect and jumps to no label (`docs/decisions.md` "What C is given"). The code
page and the callable are never freed. If `f` goes wrong or unwinds, C cannot be
told: the program says so and exits with 2. Called from a thread other than the
one that made it, it runs on that thread (natively) or on a machine of its own
(VM): see `docs/concurrency.md`.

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
- Opaque/polymorphic layouts with unresolved type parameters: what unsafe code
  may do with them is unspecified.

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
