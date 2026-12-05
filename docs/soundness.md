# Why a checked program does not go wrong

This is the argument that the checker of the source text (`Glorious/Check/`)
is sound: what a program it accepts can and cannot do when it runs, which
rule rules out each thing it cannot do, and which test cases hold each rule
to what it says. It is an argument, not a proof. The proofs about Core that
this branch once had are gone ("No certificate" in `decisions.md`); what is
left to hold the rules together is this text, the cases, and the fuzzer
(`fuzz/fuzz.py`).

## What is claimed

Take a program the checker accepts, and that has no `unsafe` block, no
`extern` function and no `unsafe` function of its own. Run it on the Core
machine (`Core/Semantics.lean`), the bytecode machine, the Rust VM or natively.
Then it does one of these:

1. gives a value;
2. runs forever;
3. stops at a fault the language defines as a stop, each the same on every
   engine: a whole number that does not fit its type, an index past the end,
   a division by zero, `abort`, a take from a shared cell that no thread can
   fill, memory or stack exhausted.

It never does any of these, the faults this argument is about:

| | fault | ruled out by |
|---|---|---|
| F1 | uses a value as another type than it is | types |
| F2 | performs an operation no handler on the stack serves | rows of effects |
| F3 | resumes or cancels a resumption a second time | uses at most once |
| F4 | applies a label whose scope has ended | brands of scopes |
| F5 | reads, writes or frees memory a scope has let go of | scopes of variables, lifetimes |
| F6 | reads a variable while another writes it, or writes it through two names | exclusive borrows |
| F7 | lets go of a value that has to be used | uses at least once |
| F8 | destroys a value with a `drop` twice, or a part of it after the whole | moves and `Drop` |
| F9 | leaves a scope without running its cleanups | exits run cleanups in place |
| F10 | falls through every clause of a callable | coverage |

What is not claimed:

- One resumption let go is a leak, not a fault: one whose computation
  performs an operation that may not come back (not `[1, 1]` and answered by
  what runs `main`), let go only on a path that leaves (a label, an
  operation not resumed) before it is used. It is not cancelled there: the
  flag's cleanup that would cancel it performs nothing, and cancelling can
  run the computation on (F9). Any other resumption let go is cancelled
  where it is let go (spec 10.6), which runs its computation's cleanups and
  `drop`s: at the end of its scope, overwritten, given to what does not use
  it, in a field or an element of a value destroyed, by an arm that does
  not use it, on a path that leaves. An operation declared `[1, 1]` rules
  the leak out for its own resumptions (F7).
- A cycle of shared cells is a leak, and so is a resumption kept, through
  such a cell, by the computation it suspended.
- Code under `unsafe` is held to nothing but types. What raw pointers,
  `transmute` and `mem_*` may do is the programmer's to keep.
- Threads share nothing but cells (`std::thread`), and a cell is taken whole
  and put back: no two threads hold one at once. Deadlock is a stop (3).

## The trusted base

The argument is about the checker's rules. What runs is made from the
program by more than the checker, and each part is trusted, not argued:

- The parser and name resolution give the checker the program that was
  written.
- The elaborator (`Glorious/Elab.lean`) makes Core that does what the checked
  program says: each `let` a local, each callable a closure of the captures
  the checker found, each borrow the reference it is.
- The lowering by types (`Glorious/Hints.lean`, `Glorious/Lower/`) lays out
  each local by the type the checker found for it. A program whose types it
  cannot find is refused as a defect of the compiler, never run with guesses.
- The machines agree: the Core machine is the definition, and the bytecode
  machine, the Rust VM and native code are tested against it on every case
  and on generated programs (`vm/check-native.sh`, `fuzz/fuzz.py gen`).

## The argument, fault by fault

Each section says what the rule is, where it is enforced, why it is enough,
and which refusals in `tests/cases.cases` hold it (written as the message the
case expects, the names in it left out).

### F1: types

**Rule.** Every expression has a type the checker infers by unification
(`Check/Unify.lean`, `Check/Expr.lean`); a function is generalised once its
group is checked, and each use instantiates it. A value is of exactly one
type: whole numbers of each width are different types, and a literal is of
the type its uses decide, else `i32`. Traits are settled before Core: each
bound is met by one implementation, chosen by the checker (`Check/Bounds.lean`).

**Why it is enough.** Core is first-order and its values carry their
constructor; what can go wrong in it for want of types is a clause applied to
a value of another type, an operation on the wrong kind of value, and a field
that is not there. Each of those reads a value at a type other than the one
it was made at, which unification rules out for the program as written; the
elaborator keeps the correspondence. Where a type is left to an
implementation (`<T as Trait>::Out`), the use and the implementation's answer
are the same type: what an implementation's conditions say of another
trait's type is asked at the trait's arguments too (`ImplDecl.equal`).

**Cases.** `argument N of _: expected _, found _`; `the result of a clause:
expected _, found _`; `_ does not implement _`; `_ is implemented for _, not
for _`; `_ of _ for _: expected _, found _` (an associated type at its
trait's arguments); `the value of a _ with a type: expected _, found _`.

### F2: effects

**Rule.** A callable's type has a row: the operations it may perform, each
with its effect's type arguments. A call needs the callee's row of the
caller; a handler takes its operations out of the row of what it handles.
`main` performs only what the host serves. An effect's row variable is
solved, at the end of each function, to the most every place permits
(`Check/Unify.lean`, "The effects of a callee").

**Why it is enough.** The handlers on the stack when an operation is
performed are those of the calls it is inside, innermost first; each call was
checked against the row its caller had, so the row at the operation is served
by those handlers. A resumption put back on another stack is put back only by
its arm, under the handler that captured it. A cleanup performs nothing
("An exit runs each cleanup in place"), so no exit in progress can be
captured.

**Cases.** `_ performs effects that nothing handles: {_}`; `a _ cannot
perform effects: operation _ cannot be performed here: effect _ is not
handled`; `argument N of _: expected _, found _ (effect _ is not handled
here)`; `this is not the function _ declares, in what it takes, gives or
performs`.

### F3: a resumption used at most once

**Rule.** A resumption, and anything that holds one (a tuple, a declared
type, a callable that captured it), is used at most once
(`Check/Uses.lean`, `Check/Scopes.lean`). Uses are counted along the paths
the program can take: the count follows constructors, callables and calls
into top-level functions, choosing clauses by constructor; what it cannot
follow counts every callable handed to it as called. Reading a variable
copies, so a value that holds a resumption is taken out of one with
`replace`. A function's parameters carry whether it uses what it is given
more than once, as part of its type.

**Why it is enough.** The count is an upper bound on the uses along any one
path, so a program it accepts uses each such value at most once on every run.
Resumptions are one-shot ("Resumptions are one-shot"); there is no copy of a
resumption to use instead.

**Cases.** `_ is used more than once, but a value that holds a resumption can
be used only once`; `_ may use what it is given more than once, but a value
that holds a resumption can be used only once`; `reading the variable _
copies its value (_ takes it out instead), but ..`; `operation _: a
resumption is used at most once`.

### F4: labels and their scopes

**Rule.** A label, and every callable that captures one or a value that
holds one, carries its scope's brand. When the scope ends, no type still
visible mentions the brand: not the scope's result, not a variable declared
outside, not a payload sent to a handler outside (`Check/Scopes.lean`,
"Scopes that values cannot outlive").

**Why it is enough.** A label can only be applied by code that holds it;
code that holds it after its scope ends would have a type mentioning the
brand, which is refused where the scope ends.

**Cases.** `a callable that jumps to _ could be called after _ has ended: _,
which outlives the scope, ..`.

### F5: what a scope lets go of

**Rule.** A mutable variable is a cell its block makes and lets go of
("A mutable variable ends with its block"). A callable that mentions it, a
reference to it, and anything holding either, cannot outlive the block: the
same brand rule as labels. References have lifetimes, written or inferred
(`Check/Borrows.lean`, "Lifetimes can be written"); a reference a function
gives back borrows only from what it is given, and a callable wanted for
references of any lifetime keeps none of them (`openRanked`).

**Why it is enough.** Memory is let go of only where a scope ends (a cell,
an owned value's destruction) or by `mem_free` under `unsafe`. A reference
or callable that could reach the scope's memory after it ends would have a
type that mentions the scope, refused where it ends; a reference given back
lasts as long as what it was borrowed from, which is checked at the call.

**Cases.** `_ could be used after its block has ended: something that uses it
is the block's result`; `_ could be used after its block has ended: _, which
outlives the scope, could hold it`; `the result of a clause: lifetime _ is
not known to last as long as _: say _`; `argument N of _: lifetime _ is not
known to last as long as _`; `argument N of _: what this callable gives back
borrows a variable, and the callable is wanted for references of any
lifetime`; `argument N of _: a reference this callable is given is kept in
_, and the callable is wanted for references of any lifetime`.

### F6: exclusive borrows

**Rule.** `&mut x` is exclusive and `&x` shared, as in Rust ("References are
exclusive"). A borrow lasts while anything that holds it may still be used:
the reference, a value it was put in, a callable that captured it, a
variable it was assigned to, a resumption of a computation that made it.
While a `&mut` borrow lasts the variable is used only through it; while a `&`
borrow lasts the variable is not assigned or borrowed with `&mut`. A `&mut`
used as a value is lent, not copied. A callable that mentions a variable does
not borrow it: calling it uses the variable, so what a borrow forbids is
calling it (`Check/Borrows.lean`).

**Why it is enough.** Each use of a variable, each use through a reference
and each call is checked against the borrows live at it, once types say
which values hold which borrows. A write through one name while another
name of the same memory is live would be a use the live borrow excludes. A
handler's arm cannot use what a borrow of the computation it interrupted
excludes, as the resumption holds those borrows.

**Cases.** `_ is assigned while _ holds a reference to it`; `_ is used while
_, which borrows from it, is still in use`; `_ is borrowed with _ while _
holds a _ reference to it`; `_ is read while _ holds a _ reference to it`;
`calling _ may assign or borrow _ while a value this expression is still
using holds a reference`; `_ is given away while _ holds a reference to it`;
`_ is not a mutable variable, so it cannot be borrowed`.

### F7: values that have to be used

**Rule.** A type may say its values have to be used (`impl Use<[1, 1]>`),
an operation that its resumption does (`[1, 1] op()`); anything holding such
a value has to be used too. Wherever a value is let go without being used,
its type is recorded, and once types are known none may be such a type;
uses are counted along paths as in F3 (`Check/Uses.lean`).

**Why it is enough.** A value is let go of only where the checker records it:
a variable no path uses, a statement's value, the rest of a value one field
is taken from, a parameter a function may leave unused. Each is refused for a
type that has to be used.

**Cases.** `_ is not used on every path, but a _ has to be used`; `_ may leave
what it is given unused, but a _ has to be used`; `taking one field of a
value lets go of the rest, but a _ has to be used`; `the value of a statement
is let go, but a _ has to be used`; `_ is not used on every path, but a
resumption of an operation declared _ has to be used`.

### F8: destruction

**Rule.** A value whose type has a `drop` is destroyed once, where its owner
ends. A variable holding one is not read twice (reading copies); a field
moved out of it is not destroyed again with the whole; a value moved away is
not borrowed after (`Check/Uses.lean`, "A variable destroys what it holds").

**Why it is enough.** Destruction happens where an owner's scope ends and is
skipped for what was moved out; the checker refuses each way a value could
reach two owners (a copy by reading, a use after a move, a field taken from
a value that nothing then holds).

**Cases.** `_ is used more than once, but a _ has a _, which would then run
once for each`; `_ is borrowed after its value is given away, but a _ has a
_, which would then run ..`; `a field is read of a _ that is in no variable,
and a _ has a _ to run, which nothing ..`; `the mutable variable _ lets go of
what it holds when its block ends`.

### F9: cleanups on every exit

**Rule.** Leaving for a label, a terminal operation and cancelling a
resumption are one thing, an exit, and it runs each cleanup it passes, in
place, with what is below it still on the stack ("An exit runs each cleanup
in place"). A cleanup performs no operation.

**Why it is enough.** This is the machine's rule, not a check; what the
checker adds is that a cleanup performs nothing (else it could capture the
exit) and that `cancel` is done where what the cancelled computation may
perform is handled. The count of cleanups installed and run is checked of
every case (`selftest`: "install cleanups ... 0 leave one in a resumption
never taken").

Letting go of a value that holds a resumption cancels it, so the same
holds there: a cleanup of the cancelled computation that jumps to a label
inside it runs the computation on where it is let go, so such a value is
let go only where what that computation performs strands nothing (a
callable's row, and that of a callable in a field of a type said to be
used at most once, `Coroutine`; also where a function generic in the type
is given how to destroy it). Elsewhere it is refused, and given up
explicitly where its effects are handled (`close_generator`, `cancel`).

**Cases.** `a _ cannot perform effects`; `_ is let go here, and giving it
up cancels the computation a resumption in it suspended`; the cleanup counts
of `tests/checks.cases` (`#### case N cleanups`).

### F10: coverage

**Rule.** A callable's clauses cover every value of its parameters'
types (`Check/Scopes.lean`, "Coverage of pattern clauses").

**Cases.** `the clauses of this callable do not cover every case: not _`.

## What native code assumes of references

Native code tells LLVM what F6 gives (`Lower.paramAttr`, `FnLays.attrs`),
as rustc does: a parameter declared `&mut T`, and the address of a
`&mut [T]`, is `noalias`; one declared `&T`, and the address of a `&[T]`, is
`noalias readonly` unless `T` holds an `UnsafeCell` in its own bytes
(`freezeTy`). A parameter whose type is a type parameter that happens to be
a reference is not marked. LLVM's `noalias` holds for the call: memory
reached through the parameter and written while the call lasts is reached
through nothing else meanwhile; `readonly`, that the call writes nothing
through it.

**Why a checked program keeps it.** A reference a call is given is a
borrow the caller holds across the whole call, last calls of the callee
(`tail`, a loop's next round, `selfCall`) included, since the caller's
lifetime for it covers the call expression. While a `&mut` borrow lasts,
the variable is used only through it, and what is reached through it is
reached through nothing else; while a `&` borrow lasts nothing assigns the
variable or borrows it with `&mut` (F6). What else could run during the
call and touch that memory:

- **A callable the callee is given or captured** (a closure that mentions
  the variable): calling it uses the variable, and that is what a live
  borrow forbids (F6: "calling `f` may assign or borrow `x` while ..." is
  refused at the call that would hand both over).
- **A handler's arm**, run when the callee performs an operation, on its
  fiber or in place: the resumption holds the borrows of the computation
  it interrupted, so the arm cannot use what they exclude while the
  computation can still go on (F6). Where the arm gives the resumption up,
  the callee never runs again: no later read of it can see a write, and its
  writes before the operation are where they were, as LLVM keeps memory a
  caller can see at any call that may not come back (such a call is not
  `willreturn`, and unwinding is a return of the call).
- **Another thread**: threads share only cells, taken whole (F6's note on
  threads); a reference is not sent to another (`'static`).
- **Native code itself**: it writes through a reference only where the
  program does (`storeL`, `swapL`); a value taken apart through a `&` is
  read, its blocks reused only when owned.

Unsafe code is held to the same rule (`docs/unsafe.md` §4.4): two live
overlapping `&mut`, or a write through memory a live `&` reaches other than
inside an `UnsafeCell`, is undefined behaviour, as in Rust. Functions
written in place by the native writer lose what their parameters say (it
has no scopes to put on what they reach), so one whose parameters say
something is called instead, unless it is no larger than the call
(`smallFn`): LLVM, writing it in place, keeps it as alias scopes.

**Cases.** The refusals of F6; the run-time cases of `UnsafeCell`
(a write through a `&UnsafeCell` read back through another `&` to it).

## Where the argument has been wrong

Each of these was found by a program the checker accepted and an engine ran
wrongly, or by the fuzzer, and each is now a case:

- An implementation's condition on a trait at arguments
  (`Rest: Concat<Other, Joined = J>`) was asked without the arguments, so a
  join of tuples said to be anything was accepted (F1).
- A callable wanted for any lifetime was made the callee's type when handed
  on, so handing it on twice was refused (F5, a refusal of a good program).
- The trait lowering dropped `main` when a place in it had a type no caller
  decides.
- A value nothing decides in a function general in something had no type
  in Core (a defect, not a fault).

## What would make this a proof

The faults are properties of the Core machine's states. A proof would give
Core a type system with rows, regions, brands and use counts, show that a
well-typed state steps to a well-typed state or stops at a defined stop, and
show that the elaborator's Core of a checked program is well typed. Each
part existed on this branch for a smaller language (`owned_safety`,
`borrow_safety`, `label_safety`, `checked_exclusive_safety`) and was removed
with the certificate. The tests stand in for it: the cases above, run on
every engine by `selftest`, and the fuzzer's generated and mutated programs.
