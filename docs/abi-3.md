# The ABI, generation 3 (decided, being built)

The design decided for the next ABI. Generation 2 (the interpreter's
32-byte values shared with compiled code, and the x86-64 and LLVM back ends
built on them) is retired; native code is built from the typed Core
(`Glorious/Native.lean`), and the interpreter keeps its values to itself.
It is the ABI of specification §17 taken whole: one layout and one calling
convention for every engine (the interpreter, the LLVM backend, the x86-64
backend if it stays) and for the outside (C, other languages, separately
built Glorious code). Generation 2 is the opposite trade: every engine kept
the interpreter's values (32-byte tagged objects) and the runtime's control
stack, so engines could be mixed freely and compiled code could not be fast.
Measured before the change: `fib(30)` 2.35 s through LLVM (Rust `-O` 3 ms), a
20-million-step integer loop 16.5 s (Rust 18 ms).

## 1. The descriptor (§17.1)

Every artifact (bytecode file, LLVM module, executable) says which contract
it was built for, and a loader refuses one built for another before anything
runs:

| field | what |
|---|---|
| generation | 3 |
| target | the target triple and its scalar alignments |
| layouts | a hash of every concrete type's layout the artifact uses (§2) |
| convention | the callable and effect convention's version (§4, §5) |
| runtime | a hash of the runtime entry points' names and signatures (§8) |

## 2. Values are laid out by their types (§17.2)

Every value has its type's layout, worked out once by the typed lowering
(`Lower/Layout`, which already lays out what cells hold). Nothing is a runtime
object unless its type says so.

| type | layout |
|---|---|
| `Int`, `i64` | 8 bytes, signed |
| `i8`..`i128`, `u8`..`u128`, `usize`, `isize` | their bytes, their target alignment |
| `bool`, `char` | 1, 4 bytes |
| a tuple, a struct, a type of one constructor | fields in declaration order, each at its alignment; size rounded up to the largest alignment |
| an enum | an unsigned tag of the fewest bytes the variants need, then the active variant's fields, at the payload offset (the largest alignment of any variant); no niche optimizations in this generation |
| `[T; N]` | `N` elements at the padded element size |
| `&T`, `&mut T`, a raw pointer | an address |
| a type that holds itself (`List<T>` holding a `List<T>`) | an owned pointer to a heap allocation of the type's own layout (`Lay.boxed`, its contents in the program's table of boxes). Such a type is at most affine (spec §7.3), so a box has one owner and no count |
| a closure | two words: the code pointer, and a pointer to its captures (null where it captures nothing); the captures laid out as a tuple in a heap allocation owned by the closure |
| a resumption | a pointer to its suspended fiber (§5) |
| a label | the identity of its scope: its fiber and its depth (§6) |
| a zero-sized type | no bytes; it keeps its place among the fields for ownership and drops |

A type's layout is a function of the type alone, the same for every engine.
Sizes, offsets and tag widths go into the descriptor's layout hash.
`repr(C)` types use the target's C layout.

## 3. Ownership: moves are bytes, drops are calls (§17.3)

- A move copies the bytes. The place moved from is not read as that value
  again; the checker has proved it, so nothing marks it.
- A copy of a `Copy` type copies the bytes. Any other copy calls the type's
  `Clone` implementation, which is a function like any other.
- A drop calls the type's destroying function, made by the compiler for each
  concrete type (`%destroy`), at the places the checker placed drops. A drop
  flag exists only where the checker made one (a path where the value may
  have been moved). There is no runtime counting of holders.
- A local whose address is taken (borrowed, a cell) has a stable home for as
  long as the borrow lives: a slot in its frame that the frame never moves.

## 4. Calls

**Glorious to Glorious, within a program.** Each function has one native
signature, from its types after the typed lowering: each argument and the
result in LLVM's representation of its layout. Scalars and small aggregates
travel in registers; an aggregate over 16 bytes travels as a pointer to a
caller-owned slot, and a large result as a pointer to a caller-owned slot
(`sret`). The convention is LLVM's `fastcc`, which allows guaranteed tail
calls (§17.4: a `tail` call must not grow the stack; `musttail` where it is
not a backedge).

**Every call also returns a status** in a second register: 0 for a value
returned normally, otherwise "unwinding" (§6). A caller checks it after each
call and, if set, unwinds its own frame. That is one predictable branch per
call, the cost Swift pays for its errors, and it is what makes labels,
terminal effects and cancellation work across native frames with no
DWARF unwinder and no `setjmp`.

**A closure call** calls the code pointer with the captures pointer as a
hidden first argument.

**From the outside.** A function exported to C gets a bridge: a C-ABI entry
that calls the Glorious one and turns an unwinding status into the error the
export declares (§17.4: "a C-callable entry address is a bridge"). A call to
C is a direct call with the C ABI; the types it takes are `repr(C)` or
scalars.

## 5. Effects on fibers (§10.6, §17.4)

- **A handler** runs its thunk on a fiber: a stack of its own, allocated by
  the runtime from a pool, growing on demand (guard page, then a larger
  stack copied into place before any address into it is handed out; or
  segmented). The handler's frame records its operations and their
  functions.
- **`perform`** finds the nearest handler of the operation through the
  current fiber's chain of handlers, suspends the current fiber, and runs
  the operation's function on the handler's side with the arguments and a
  resumption: the suspended fiber.
- **Resuming** (`k(v)`, one-shot `[0,1]` and `[1,1]`) switches to the
  suspended fiber with `v` as `perform`'s result. The resumption is used up.
- **Cancelling** an optional resumption (`[0,1]`) resumes the fiber in
  unwinding status, so each frame in it runs its cleanups and drops
  innermost first, and then the fiber is freed.
- **A terminal operation** (`raise`) unwinds the fibers up to its handler,
  running their cleanups, and runs the operation's function there.
- **The switch** saves and restores the callee-saved registers and the stack
  pointer: a few nanoseconds, the same in the interpreter and in compiled
  code, which is what lets a resumption hold frames of both. On Linux and
  macOS a stack not running has where it goes on at its stack pointer, and
  the switch jumps there: compiled code switches in place, saving only the
  registers it holds, and the machine's return predictions stay right on
  both stacks.
- **Exact finite multi-shot `[n,n]`, n > 1** needs a snapshot of the
  continuation for each but the last invocation (§10.6). Core has no such
  resumptions today: a resumption "can be used once" (`Core.Tm.perform`),
  and nothing in the compiler takes snapshots. A copy of a native stack is
  not valid where frames hold addresses into it, so when multi-shot lands,
  code that a multi-shot operation can suspend runs with its frames on the
  heap, copied whole for each snapshot. See open question 1.

A handler the compiler can see at the `perform` (the common case: a handler
installed in the same function, or around a call of a known function) needs
no fiber: phase 5 compiles that operation as a call.

## 6. Labels, cleanups and cells

- **A label scope** records its fiber and depth. Applying the label sets the
  unwinding status with the label as its target. Every frame between unwinds
  (cleanups, drops) and returns with the status. The scope that owns the
  label clears the status and continues with the value.
- **A guard** is an ordinary call of its thunk. On the way out, by return or
  by unwinding, the cleanup runs. The checker knows every guard statically,
  so no runtime list of cleanups is kept.
- **A cell** is a stable slot in the frame of the function that makes it
  (§3), freed with the frame. A reference to it is its address.

## 7. The interpreter on this ABI

- **A frame** is a block of bytes, its size known per function. Each local
  is at a fixed offset with its layout's size and alignment, allocated on
  the current fiber's stack and never moved.
- **Instructions are typed** (bytecode generation 3, `docs/bytecode.md`):
  each says the layout of what it reads and writes. An add of two `Int`s is
  `add.i64 dst, a, b` on frame offsets, with no tags and no checks.
- **A call to a compiled function** goes through an adapter made per
  signature: arguments from frame offsets into registers, the result and
  status back into the frame. **A compiled function calling an interpreted
  one** calls a per-function entry stub that makes the interpreted frame and
  runs it. Both kinds made when the program is loaded, from the signatures
  in the bytecode (§17.4: "a bytecode-only generic specialization can be
  invoked from native code through an entry bridge").
- **Mixing** stays possible: any function may be interpreted or compiled,
  chosen when the program starts, as now.

## 8. The runtime's entry points

Few, and none on the path of an ordinary instruction or call:

| entry | for |
|---|---|
| `glo_alloc(size, align)`, `glo_free(ptr, size, align)` | heap allocations (boxes, closure captures) |
| `glo_handle(...)`, `glo_perform(...)`, `glo_resume(...)`, `glo_cancel(...)`, `glo_raise(...)` | fibers (§5) |
| `glo_host(id, args...)` | host operations |
| `glo_main(descriptor, bytes, bodies, argc, argv)` | running a program built ahead of time |

## 9. What changes in the compiler

1. Every program that checks is typed (Hints gives types to all, or the
   program is refused); the unlowered path goes.
2. Bytecode generation 3: typed instructions, frame layouts, function
   signatures, the descriptor.
3. The VM: frames of bytes, typed instructions, fibers, unwinding by
   status, adapters.
4. The LLVM backend from typed bytecode, with SSA locals and the
   convention above. The x86-64 backend is updated or retired.
5. `docs/bytecode.md` replaced; spec §17.6 conformance
   tests (cross-engine calls through shared memory, mutation seen both
   ways, borrowed and owned returns, callbacks, destructor identity,
   zero-sized residents, an incompatible descriptor refused).

## 10. Decided (user)

1. **Multi-shot resumptions** stay out of this work. The compiler has none;
   the design leaves room (heap frames for code a multi-shot operation can
   suspend) for when the front end has them.
2. **No niche layouts** in this generation.
3. **Scalars are their named widths**: `i8`/`u8` one byte, `i16`/`u16` two,
   `i32`/`u32` four, `i64`/`u64` eight, `i128`/`u128` sixteen; `Int` is
   eight, as `i64`.
4. **The x86-64 template backend is retired**: LLVM builds ahead of time,
   and the interpreter runs what is loaded without being built.
