module

public import Glorious.Core.Ast
public import Glorious.Bytecode.Encode

/-!
# Native code from lowered Core

A program lowered by its types (`Lower.lowered`), as a module of LLVM IR,
which clang compiles and links with the runtime (`vm/src/rt3.rs`). This is
the ABI of `docs/abi-3.md`: every value laid out by its type, with no runtime
object unless its type says so.

- A local is a slot in the function's frame, of its layout's size and
  alignment (an `alloca`; LLVM keeps what it can in registers). A whole
  number is read from its slot as an `i64`, or an `i128` where its layout
  holds more than an `i64` does, and written back in its own width.
- A function takes its captures' address, then its arguments: a whole
  number as itself, an address as one, anything else as the address of the
  caller's slot, which the callee copies. It gives a whole number or an
  address as itself, an aggregate into a slot of the caller's (`sret`).
- A callable is two words: its code, and the address of its captures, laid
  out as a tuple of them in a block of its own (none where it captures
  nothing). A value of a type that holds itself is the address of its block.
- What the machine cannot go on from (overflow, a division by zero, no
  clause that matches) calls `glo3_wrong`, which says the program went wrong.

What is not built yet is said, and the program is not built: memory cells,
borrows, memory operations, labels, cleanups and handlers.
-/

@[expose] public section

namespace Glorious.Native

open Core

/-- The function being written, and what the module needs besides. -/
structure St where
  lines : Array String := #[]
  fresh : Nat := 0
  /-- Each layout written out (`Bytecode.Encode.lay`) for the runtime, which
  reads a value by it: the bytes of each, by its number. -/
  descs : Array (List Nat) := #[]
  /-- Slots the function's entry makes besides its locals' (captures of
  closures that do not outlive the frame). -/
  entry : Array String := #[]

abbrev E := StateT St (Except String)

def emit (s : String) : E Unit := modify fun st => { st with lines := st.lines.push s!"  {s}" }

def label (l : String) : E Unit := modify fun st => { st with lines := st.lines.push s!"{l}:" }

def fresh (pre : String := "t") : E String :=
  modifyGet fun st => (s!"%{pre}{st.fresh}", { st with fresh := st.fresh + 1 })

def freshLabel (pre : String) : E String :=
  modifyGet fun st => (s!"{pre}{st.fresh}", { st with fresh := st.fresh + 1 })

def unsupported {α : Type} (what : String) : E α := throw s!"not built natively yet: {what}"

/-! ## Layouts as LLVM sees them -/

/-- Whether a whole number of this layout is held as an `i128` (more than
an `i64` holds), not an `i64`. -/
def wide : Lay → Bool
  | .int n s => 8 < n || (n == 8 && !s)
  | _ => false

def valTy (l : Lay) : String := if wide l then "i128" else "i64"

/-- What a value of the layout is passed and given as: a whole number, an
address, or (none) the address of a slot it is in. -/
def scalarTy : Lay → Option String
  | .int n _ => some s!"i{8 * n}"
  | .addr | .boxed _ | .held => some "ptr"
  | _ => none

def isNothing (l : Laid) : Bool := match l.lay with | .nothing => true | _ => false

/-- What a function gives, as LLVM's return type: `void` where it gives an
aggregate (into a slot it is given), nothing, or no bytes. -/
def retTy (l : Laid) : String :=
  match scalarTy l.lay with
  | some t => t
  | none => "void"

def sret (l : Laid) : Bool := (scalarTy l.lay).isNone && !isNothing l && l.size > 0

/-- The type of each argument after the captures' address. -/
def argTy (l : Laid) : String := (scalarTy l.lay).getD "ptr"

/-- The layout's description for the runtime: its bytes as a global. -/
def descOf (bx : String → Nat) (l : Lay) : E String := do
  let bytes := Bytecode.Encode.lay bx l
  let st ← get
  match st.descs.idxOf? bytes with
  | some i => pure s!"@desc{i}"
  | none =>
    set { st with descs := st.descs.push bytes }
    pure s!"@desc{st.descs.size}"

/-! ## Reading and writing slots -/

/-- The address `off` bytes into `base`. -/
def at_ (base : String) (off : Nat) : E String := do
  if off == 0 then return base
  let p ← fresh
  emit s!"{p} = getelementptr inbounds i8, ptr {base}, i64 {off}"
  pure p

/-- A whole number of layout `l` read from `p`, as `want`. -/
def loadInt (p : String) (l : Lay) (want : String) : E String := do
  let .int n s := l | throw s!"a whole number read as {l.show}"
  let raw ← fresh
  emit s!"{raw} = load i{8 * n}, ptr {p}, align 1"
  conv raw (8 * n) s want
where
  conv (v : String) (bits : Nat) (signed : Bool) (want : String) : E String := do
    let w := if want == "i128" then 128 else 64
    if bits == w then return v
    let r ← fresh
    if bits < w then emit s!"{r} = {if signed then "sext" else "zext"} i{bits} {v} to {want}"
    else emit s!"{r} = trunc i{bits} {v} to {want}"
    pure r

/-- A whole number `v` (held as `ty`) written to `p` in layout `l`'s width. -/
def storeInt (p : String) (l : Lay) (v ty : String) : E Unit := do
  let .int n _ := l | throw s!"a whole number written as {l.show}"
  let w := if ty == "i128" then 128 else 64
  if 8 * n == w then emit s!"store {ty} {v}, ptr {p}, align 1"
  else
    let r ← fresh
    if 8 * n < w then emit s!"{r} = trunc {ty} {v} to i{8 * n}"
    else emit s!"{r} = sext {ty} {v} to i{8 * n}"
    emit s!"store i{8 * n} {r}, ptr {p}, align 1"

def copyBytes (to src : String) (n : Nat) : E Unit := do
  if n > 0 then emit s!"call void @llvm.memcpy.p0.p0.i64(ptr align 1 {to}, ptr align 1 {src}, i64 {n}, i1 false)"

/-- What the program cannot go on from. -/
def wrong : E Unit := do
  emit "call void @glo3_wrong()"
  emit "unreachable"

/-- Go on at `ok` if `cond`, else the program went wrong. -/
def check (cond : String) : E Unit := do
  let ok ← freshLabel "ok"
  let bad ← freshLabel "bad"
  emit s!"br i1 {cond}, label %{ok}, label %{bad}"
  label bad
  wrong
  label ok

/-! ## A function's clauses -/

/-- Where the clause being written has each local, and their layouts; the
locals bound to a known function with what it captured (for direct calls). -/
structure Frame where
  slots : Array String
  lays : Array Laid
  known : Std.HashMap Nat (Nat × String) := {}
  /-- The locals that may outlive the frame (`escaping`). -/
  outlive : Std.HashSet Nat := {}

/-- What the module's functions are: each's signature's layouts. -/
structure Prog where
  sigs : Array (Option FnLays)
  /-- The parameters, and then captures, that may outlive their call
  (`escapingParams`). -/
  esc : Std.HashSet (Nat × Nat) := {}
  arity : Nat → Nat := fun _ => 0
  boxes : Array (String × Laid)
  boxIx : String → Nat

def Frame.lay (F : Frame) (i : Nat) : E Laid :=
  match F.lays[i]? with
  | some l => pure l
  | none => throw s!"local {i} has no layout"

def Frame.slot (F : Frame) (i : Nat) : E String :=
  match F.slots[i]? with
  | some s => pure s
  | none => throw s!"local {i} has no slot"

/-- An operand as a whole number, held as `want`. -/
def intAtom (F : Frame) (a : Atom) (want : String) : E String := do
  match a with
  | .int n => pure s!"{n}"
  | .var i => loadInt (← F.slot i) (← F.lay i).lay want

/-- The address of what a box at `p` holds. -/
def unbox (p : String) : E String := do
  let q ← fresh
  emit s!"{q} = load ptr, ptr {p}, align 1"
  pure q

def boxLaid (P : Prog) (k : String) : E Laid :=
  match P.boxes.find? (·.1 == k) with
  | some (_, l) => pure l
  | none => throw s!"no box {k}"

/-- The address and layout of the field `path` leads to in what is at `p`
laid out as `l` (through boxes; in a value of several constructors, the
field of the one its tag says, the clause having tested which). -/
partial def follow (P : Prog) (p : String) (l : Lay) : List Nat → E (String × Lay)
  | [] => pure (p, l)
  | i :: rest => do
    match l with
    | .boxed k => follow P (← unbox p) (← boxLaid P k).lay (i :: rest)
    | .fields _ fs =>
      let some (off, fl) := fs[i]? | throw s!"no field {i} in {l.show}"
      follow P (← at_ p off) fl rest
    | .tagged cs =>
      -- (The offset of field `i` in each constructor that has one, chosen
      -- by the tag; a constructor without it cannot be what was tested.)
      let has := cs.filterMap fun (_, fs) => fs[i]?
      match has with
      | [] => throw s!"no field {i} in {l.show}"
      | (off, fl) :: others =>
        if others.all (·.1 == off) then follow P (← at_ p off) fl rest
        else
          let tag ← fresh
          emit s!"{tag} = load i8, ptr {p}, align 1"
          let mut offv := s!"{off}"
          for ((_, fs), k) in cs.zipIdx do
            if let some (o, _) := fs[i]? then
              let c ← fresh
              emit s!"{c} = icmp eq i8 {tag}, {k}"
              let s ← fresh
              emit s!"{s} = select i1 {c}, i64 {o}, i64 {offv}"
              offv := s
          let q ← fresh
          emit s!"{q} = getelementptr inbounds i8, ptr {p}, i64 {offv}"
          follow P q fl rest
    | _ => throw s!"a field of what is not data ({l.show})"

/-- Write an operand of layout `l` (an int literal, or a local whose slot is
copied) at `p`. -/
def put (F : Frame) (p : String) (l : Laid) (a : Atom) : E Unit := do
  match a with
  | .int n =>
    match l.lay with
    | .int _ _ => storeInt p l.lay s!"{n}" (valTy l.lay)
    | .addr | .boxed _ | .held => emit s!"store ptr inttoptr (i64 {n} to ptr), ptr {p}, align 1"
    | _ => throw s!"the number {n} written as {l.lay.show}"
  | .var i => copyBytes p (← F.slot i) l.size

/-- A value built by constructor `tag` of `args`, written at `p` laid out as
`l` (into a new block, where `l` is a box). -/
partial def build (P : Prog) (F : Frame) (p : String) (l : Lay) (tag : Nat) (args : List Atom) : E Unit := do
  match l with
  | .boxed k =>
    let inner ← boxLaid P k
    let b ← fresh
    emit s!"{b} = call ptr @glo3_alloc(i64 {max inner.size 1}, i64 {inner.align})"
    build P F b inner.lay tag args
    emit s!"store ptr {b}, ptr {p}, align 1"
  | .fields _ fs =>
    for ((off, fl), a) in fs.zip args do
      putLay (← at_ p off) fl a
  | .tagged cs =>
    let some k := (cs.map (·.1)).idxOf? tag | throw s!"constructor {tag} is not one of {l.show}"
    emit s!"store i8 {k}, ptr {p}, align 1"
    let some (_, fs) := cs[k]? | throw "no constructor"
    for ((off, fl), a) in fs.zip args do
      putLay (← at_ p off) fl a
  | .nothing => pure ()
  | _ => throw s!"a constructor's value laid out as {l.show}"
where
  /-- An operand written at `p` as a field of layout `fl`. -/
  putLay (p : String) (fl : Lay) (a : Atom) : E Unit := do
    match a with
    | .int n =>
      match fl with
      | .int _ _ => storeInt p fl s!"{n}" (valTy fl)
      | _ => emit s!"store ptr inttoptr (i64 {n} to ptr), ptr {p}, align 1"
    | .var i => copyBytes p (← F.slot i) (← F.lay i).size

/-! ## Primitives -/

/-- Whether both operands are held as `i64`s. -/
def narrow (F : Frame) (as : List Atom) : E Bool :=
  as.allM fun a => match a with
    | .int n => pure (-9223372036854775808 ≤ n && n ≤ 9223372036854775807)
    | .var i => do pure !(wide (← F.lay i).lay)

/-- `a op b` with LLVM's overflow check, as `ty`: the program goes wrong on
overflow. -/
def checkedOp (op ty a b : String) : E String := do
  let r ← fresh
  emit s!"{r} = call \{{ty}, i1} @llvm.{op}.with.overflow.{ty}({ty} {a}, {ty} {b})"
  let v ← fresh
  emit s!"{v} = extractvalue \{{ty}, i1} {r}, 0"
  let o ← fresh
  emit s!"{o} = extractvalue \{{ty}, i1} {r}, 1"
  let ok ← fresh
  emit s!"{ok} = xor i1 {o}, true"
  check ok
  pure v

/-- Whether `v` (an `i128`) fits in 64 bits with a sign. -/
def fits64 (v : String) : E String := do
  let t ← fresh
  emit s!"{t} = trunc i128 {v} to i64"
  let s ← fresh
  emit s!"{s} = sext i64 {t} to i128"
  let c ← fresh
  emit s!"{c} = icmp eq i128 {s}, {v}"
  pure c

def bool (c ty : String) : E String := do
  let r ← fresh
  emit s!"{r} = zext i1 {c} to {ty}"
  pure r

def toF64 (v : String) : E String := do
  let r ← fresh
  emit s!"{r} = bitcast i64 {v} to double"
  pure r

def ofF64 (v : String) : E String := do
  let r ← fresh
  emit s!"{r} = bitcast double {v} to i64"
  pure r

/-- A primitive's value, and what it is held as. -/
def prim (F : Frame) (p : Prim) (args : List Atom) : E (String × String) := do
  let two := fun (ty : String) => do
    match args with
    | [a, b] => pure (← intAtom F a ty, ← intAtom F b ty)
    | _ => throw "a primitive of two given another number"
  match p with
  | .intAdd | .intSub | .intMul =>
    let op := match p with | .intAdd => "sadd" | .intSub => "ssub" | _ => "smul"
    if ← narrow F args then
      let (a, b) ← two "i64"
      pure (← checkedOp op "i64" a b, "i64")
    else
      let (a, b) ← two "i128"
      let v ← checkedOp op "i128" a b
      check (← fits64 v)
      let r ← fresh
      emit s!"{r} = trunc i128 {v} to i64"
      pure (r, "i64")
  | .intLt | .intEq =>
    let ty := if ← narrow F args then "i64" else "i128"
    let (a, b) ← two ty
    let c ← fresh
    emit s!"{c} = icmp {if p == .intLt then "slt" else "eq"} {ty} {a}, {b}"
    pure (← bool c "i64", "i64")
  | .intDiv | .intRem =>
    let (a, b) ← two "i128"
    let z ← fresh
    emit s!"{z} = icmp ne i128 {b}, 0"
    check z
    -- (The one quotient that does not fit in 128 bits.)
    let m ← fresh
    emit s!"{m} = icmp eq i128 {a}, -170141183460469231731687303715884105728"
    let n ← fresh
    emit s!"{n} = icmp eq i128 {b}, -1"
    let both ← fresh
    emit s!"{both} = and i1 {m}, {n}"
    let ok ← fresh
    emit s!"{ok} = xor i1 {both}, true"
    check ok
    let r ← fresh
    emit s!"{r} = {if p == .intDiv then "sdiv" else "srem"} i128 {a}, {b}"
    pure (r, "i128")
  | .intFit =>
    match args with
    | [a, .int w] =>
      let v ← intAtom F a "i128"
      let bits := w.natAbs
      if w > 0 then
        if bits ≥ 128 then return (v, "i128")
        let t ← fresh
        emit s!"{t} = trunc i128 {v} to i{bits}"
        let s ← fresh
        emit s!"{s} = sext i{bits} {t} to i128"
        let c ← fresh
        emit s!"{c} = icmp eq i128 {s}, {v}"
        check c
      else if w < 0 then
        let lo ← fresh
        emit s!"{lo} = icmp sge i128 {v}, 0"
        check lo
        if bits < 128 then
          let hi ← fresh
          emit s!"{hi} = icmp ult i128 {v}, {2 ^ bits}"
          check hi
      else wrong
      pure (v, "i128")
    | _ => unsupported "a fit to a width not written"
  | .intBelow =>
    let (a, b) ← two "i128"
    let lo ← fresh
    emit s!"{lo} = icmp sge i128 {a}, 0"
    check lo
    let hi ← fresh
    emit s!"{hi} = icmp slt i128 {a}, {b}"
    check hi
    pure (a, "i128")
  | .cast _ _ =>
    match args with
    | [a] => pure (← intAtom F a "i128", "i128")
    | _ => throw "a cast of other than one"
  | .wideAdd | .wideSub | .wideMul =>
    let op := match p with | .wideAdd => "sadd" | .wideSub => "ssub" | _ => "smul"
    let (a, b) ← two "i128"
    pure (← checkedOp op "i128" a b, "i128")
  | .intAnd | .intOr | .intXor =>
    let (a, b) ← two "i128"
    let r ← fresh
    emit s!"{r} = {match p with | .intAnd => "and" | .intOr => "or" | _ => "xor"} i128 {a}, {b}"
    pure (r, "i128")
  | .intShl =>
    let (a, b) ← two "i128"
    let lo ← fresh
    emit s!"{lo} = icmp ult i128 {b}, 128"
    check lo
    let r ← fresh
    emit s!"{r} = shl i128 {a}, {b}"
    let back ← fresh
    emit s!"{back} = ashr i128 {r}, {b}"
    let c ← fresh
    emit s!"{c} = icmp eq i128 {back}, {a}"
    check c
    pure (r, "i128")
  | .intShr =>
    let (a, b) ← two "i128"
    let lo ← fresh
    emit s!"{lo} = icmp sge i128 {b}, 0"
    check lo
    let big ← fresh
    emit s!"{big} = icmp ugt i128 {b}, 127"
    let s ← fresh
    emit s!"{s} = select i1 {big}, i128 127, i128 {b}"
    let r ← fresh
    emit s!"{r} = ashr i128 {a}, {s}"
    pure (r, "i128")
  | .uwAdd | .uwSub | .uwMul =>
    let op := match p with | .uwAdd => "uadd" | .uwSub => "usub" | _ => "umul"
    let (a, b) ← two "i128"
    pure (← checkedOp op "i128" a b, "i128")
  | .uwDiv | .uwRem =>
    let (a, b) ← two "i128"
    let z ← fresh
    emit s!"{z} = icmp ne i128 {b}, 0"
    check z
    let r ← fresh
    emit s!"{r} = {if p == .uwDiv then "udiv" else "urem"} i128 {a}, {b}"
    pure (r, "i128")
  | .uwLt =>
    let (a, b) ← two "i128"
    let c ← fresh
    emit s!"{c} = icmp ult i128 {a}, {b}"
    pure (← bool c "i64", "i64")
  | .uwShl | .uwShr =>
    let (a, b) ← two "i128"
    let lo ← fresh
    emit s!"{lo} = icmp ult i128 {b}, 128"
    if p == .uwShl then
      check lo
      let r ← fresh
      emit s!"{r} = shl i128 {a}, {b}"
      let back ← fresh
      emit s!"{back} = lshr i128 {r}, {b}"
      let c ← fresh
      emit s!"{c} = icmp eq i128 {back}, {a}"
      check c
      pure (r, "i128")
    else
      let s ← fresh
      emit s!"{s} = select i1 {lo}, i128 {b}, i128 0"
      let r0 ← fresh
      emit s!"{r0} = lshr i128 {a}, {s}"
      let r ← fresh
      emit s!"{r} = select i1 {lo}, i128 {r0}, i128 0"
      pure (r, "i128")
  | .f64Add | .f64Sub | .f64Mul | .f64Div =>
    let (a, b) ← two "i64"
    let fa ← toF64 a
    let fb ← toF64 b
    let r ← fresh
    emit s!"{r} = {match p with | .f64Add => "fadd" | .f64Sub => "fsub" | .f64Mul => "fmul" | _ => "fdiv"} double {fa}, {fb}"
    pure (← ofF64 r, "i64")
  | .f64Lt | .f64Eq =>
    let (a, b) ← two "i64"
    let fa ← toF64 a
    let fb ← toF64 b
    let c ← fresh
    emit s!"{c} = fcmp {if p == .f64Lt then "olt" else "oeq"} double {fa}, {fb}"
    pure (← bool c "i64", "i64")
  | .f64OfInt =>
    let (a, _) ← two "i128"
    let r ← fresh
    emit s!"{r} = sitofp i128 {a} to double"
    pure (← ofF64 r, "i64")
  | .f64Sqrt =>
    let (a, _) ← two "i64"
    let fa ← toF64 a
    let r ← fresh
    emit s!"{r} = call double @llvm.sqrt.f64(double {fa})"
    pure (← ofF64 r, "i64")
  | .f64Widen =>
    let (a, _) ← two "i64"
    let t ← fresh
    emit s!"{t} = trunc i64 {a} to i32"
    let f ← fresh
    emit s!"{f} = bitcast i32 {t} to float"
    let d ← fresh
    emit s!"{d} = fpext float {f} to double"
    pure (← ofF64 d, "i64")
  | .f64Narrow =>
    let (a, _) ← two "i64"
    let fa ← toF64 a
    let f ← fresh
    emit s!"{f} = fptrunc double {fa} to float"
    let i ← fresh
    emit s!"{i} = bitcast float {f} to i32"
    let r ← fresh
    emit s!"{r} = zext i32 {i} to i64"
    pure (r, "i64")
  | .f64ToInt | .f64OfDecimal | .f64Digits | .f64Exp10 | .f64Round =>
    -- (What the runtime works out as the machines do: `vm/src/rt3.rs`.)
    let (a, b) ← two "i128"
    let r ← fresh
    let code := match p with | .f64ToInt => 0 | .f64OfDecimal => 1 | .f64Digits => 2 | .f64Exp10 => 3 | _ => 4
    emit s!"{r} = call i128 @glo3_float(i64 {code}, i128 {a}, i128 {b})"
    pure (r, "i128")
  | .fixed _ => unsupported "an array primitive"

/-! ## Tests and patterns -/

/-- Go on if the value at `pl` was built by constructor `tag` (it has
`arity` fields), else to `fail`. -/
def testCtor (P : Prog) (F : Frame) (pl : Place) (tag : Nat) (fail : String) : E Unit := do
  let (p, l) ← follow P (← F.slot pl.var) (← F.lay pl.var).lay pl.path
  let (p, l) ← match l with
    | .boxed k => do pure (← unbox p, (← boxLaid P k).lay)
    | l => pure (p, l)
  match l with
  | .fields t _ => if t != tag then emit s!"br label %{fail}" ; let ok ← freshLabel "dead"; label ok
  | .tagged cs =>
    match (cs.map (·.1)).idxOf? tag with
    | some k =>
      let b ← fresh
      emit s!"{b} = load i8, ptr {p}, align 1"
      let c ← fresh
      emit s!"{c} = icmp eq i8 {b}, {k}"
      let ok ← freshLabel "is"
      emit s!"br i1 {c}, label %{ok}, label %{fail}"
      label ok
    | none =>
      emit s!"br label %{fail}"
      let ok ← freshLabel "dead"
      label ok
  | _ => throw s!"a constructor asked of {l.show}"

def testInt (P : Prog) (F : Frame) (pl : Place) (n : Int) (fail : String) : E Unit := do
  let (p, l) ← follow P (← F.slot pl.var) (← F.lay pl.var).lay pl.path
  let ty := valTy l
  let v ← loadInt p l ty
  let c ← fresh
  emit s!"{c} = icmp eq {ty} {v}, {n}"
  let ok ← freshLabel "is"
  emit s!"br i1 {c}, label %{ok}, label %{fail}"
  label ok

mutual

partial def patTests (P : Prog) (F : Frame) (fail : String) (pl : Place) : Pat → E Unit
  | .wild | .bind => pure ()
  | .int n => testInt P F pl n fail
  | .ctor tag ps => do
    testCtor P F pl tag fail
    for (q, j) in ps.zipIdx do
      patTests P F fail { pl with path := pl.path ++ [j] } q

end

/-- The places a clause's patterns bind, in order. -/
partial def patBinds (pl : Place) : Pat → List Place
  | .bind => [pl]
  | .ctor _ ps => (ps.zipIdx.map fun (q, j) => patBinds { pl with path := pl.path ++ [j] } q).flatten
  | _ => []

/-! ## Which closures outlive their frame -/

/-- The locals of a clause that may outlive its frame, given which
parameters of which functions may (`esc`): a local given back, kept in a
value or a closure, given to what is not known, or to a parameter that
may. Only a callable's captures care: a closure that does not outlive its
frame has them in a slot of the frame, not a block. -/
partial def escaping (esc : Std.HashSet (Nat × Nat)) (arity : Nat → Nat) (start : Nat) (body : Tm) : Std.HashSet Nat :=
  let (out, held) := go start {} {} [] body
  -- (What a closure captured outlives the frame where the closure does.)
  close held out
where
  vars (as : List Atom) : List Nat := as.filterMap fun a => match a with | .var i => some i | _ => none
  given (known : Std.HashMap Nat Nat) (out : Std.HashSet Nat) (f : Atom) (args : List Atom) : Std.HashSet Nat :=
    let fn? := match f with | .var i => known[i]? | _ => none
    args.zipIdx.foldl (fun out (a, j) => match a with
      | .var i => if fn?.all (fun fn => esc.contains (fn, j)) then out.insert i else out
      | _ => out) out
  close (held : List (Nat × Nat)) (out : Std.HashSet Nat) : Std.HashSet Nat :=
    let more := held.foldl (fun o (c, i) => if o.contains c then o.insert i else o) out
    if more.size == out.size then out else close held more
  /-- The locals that outlive the frame, and which closure holds which local. -/
  go (n : Nat) (known : Std.HashMap Nat Nat) (out : Std.HashSet Nat) (held : List (Nat × Nat)) :
      Tm → Std.HashSet Nat × List (Nat × Nat)
    | .ret (.var i) => (out.insert i, held)
    | .ret _ => (out, held)
    | .let_ rhs body =>
      match rhs with
      | .closure fn caps =>
        -- (A capture the closure's function lets outlive it outlives this.)
        let np := arity fn
        let out := caps.zipIdx.foldl (fun o (a, k) => match a with
          | .var i => if esc.contains (fn, np + k) then o.insert i else o
          | _ => o) out
        go (n + 1) (known.insert n fn) out (held ++ (vars caps).map (n, ·)) body
      | .construct _ args => go (n + 1) known (out.insertMany (vars args)) held body
      | .atom (.var i) => go (n + 1) known out (held ++ [(n, i)]) body
      | _ => go (n + 1) known out held body
    | .call f args body => go (n + 1) known (given known out f args) held body
    | .tail f args => (given known out f args, held)
    | .host _ args body | .mem _ args body | .perform _ args body => go (n + 1) known (out.insertMany (vars args)) held body
    | .raise _ args => (out.insertMany (vars args), held)
    | .handle _ _ caps th body => go (n + 1) known (out.insertMany (vars (th :: caps))) held body
    | .handleTail _ _ caps th => (out.insertMany (vars (th :: caps)), held)
    | .label th body | .cancel th body => go (n + 1) known (out.insertMany (vars [th])) held body
    | .labelTail th => (out.insertMany (vars [th]), held)
    | .guard c th body => go (n + 1) known (out.insertMany (vars [c, th])) held body
    | .guardTail c th => (out.insertMany (vars [c, th]), held)
    | .cell i th body | .cellL _ i th body => go (n + 1) known (out.insertMany (vars [i, th])) held body
    | .cellTail i th | .cellTailL _ i th => (out.insertMany (vars [i, th]), held)
    | .lend _ r th pre post body => go (n + 1) known (out.insertMany (vars (r :: th :: pre ++ post))) held body

/-- The parameters that may outlive the call they are given to, of every
function: worked out until nothing more is found. -/
partial def escapingParams (p : Core.Program) : Std.HashSet (Nat × Nat) := Id.run do
  let arity := fun (fn : Nat) => match (p.sigs[fn]?).join with
    | some s => s.params.size
    | none => 0
  let mut esc : Std.HashSet (Nat × Nat) := {}
  let mut more := true
  while more do
    more := false
    for (F, fi) in p.fns.toList.zipIdx do
      let some s := (p.sigs[fi]?).join | continue
      let np := s.params.size
      for c in F.clauses do
        let binds := (c.pats.zipIdx.map fun (q, j) => patBinds ⟨j, []⟩ q).flatten.length
        let start := np + s.caps.size + binds
        let out := escaping esc arity start c.body
        -- (Its arguments, then its captures.)
        for j in List.range (np + s.caps.size) do
          if out.contains j && !esc.contains (fi, j) then
            esc := esc.insert (fi, j)
            more := true
  pure esc

/-! ## Calls -/

/-- An argument as the callee takes it, of layout `l`. -/
def arg (F : Frame) (l : Laid) (a : Atom) : E String := do
  match scalarTy l.lay, a with
  | some "ptr", .int n => pure s!"ptr inttoptr (i64 {n} to ptr)"
  | some ty, .int n => pure s!"{ty} {n}"
  | some ty, .var i => do
    let r ← fresh
    emit s!"{r} = load {ty}, ptr {← F.slot i}, align 1"
    pure s!"{ty} {r}"
  | none, .var i => do pure s!"ptr {← F.slot i}"
  | none, .int _ => pure "ptr null"

/-- The layouts a call's arguments have where nothing better is known: each
local's own, an integer an `Int`. -/
def argLays (F : Frame) (args : List Atom) : E (List Laid) :=
  args.mapM fun a => match a with
    | .var i => F.lay i
    | .int _ => pure ⟨.int 8 true, 8, 8⟩

/-- The function and captures a callable local is known to be, or how to
reach its code and captures. -/
def callee (F : Frame) (f : Atom) : E (Option Nat × String × String) := do
  match f with
  | .var i =>
    match F.known[i]? with
    | some (fn, env) => pure (some fn, s!"@f{fn}", env)
    | none =>
      let s ← F.slot i
      let code ← fresh
      emit s!"{code} = load ptr, ptr {s}, align 8"
      let ep ← at_ s 8
      let env ← fresh
      emit s!"{env} = load ptr, ptr {ep}, align 8"
      pure (none, code, env)
  | .int _ => throw "a number called"

/-- A call of `f` with `args`, its result of layout `res` given as `ret` or
into `out` (an aggregate's slot). With `tail`, it is the activation's last. -/
def call (P : Prog) (F : Frame) (f : Atom) (args : List Atom) (res : Laid) (out : String) (tail : Bool) : E (Option String) := do
  let (fn?, code, env) ← callee F f
  let (ps, r) ← match fn?.bind fun fn => (P.sigs[fn]?).join with
    | some s => pure (s.params.toList, s.ret)
    | none => pure (← argLays F args, res)
  let as ← (ps.zip args).mapM fun (l, a) => arg F l a
  let rt := retTy r
  let pre := if sret r then [s!"ptr {out}"] else []
  let all := ", ".intercalate (pre ++ [s!"ptr {env}"] ++ as)
  -- (A call given the address of a slot of this frame cannot be in its
  -- place: the callee reads the slot.)
  let fromFrame := (ps.zip args).any fun (l, a) => (scalarTy l.lay).isNone && a matches .var _
  let kw := if tail && !fromFrame then "tail call" else "call"
  if rt == "void" then
    emit s!"{kw} fastcc void {code}({all})"
    if isNothing r then
      emit "unreachable"
    pure none
  else
    let v ← fresh
    emit s!"{v} = {kw} fastcc {rt} {code}({all})"
    pure (some v)

/-- Write a given value `v` (as LLVM gave it, of layout `l`) to slot `p`. -/
def storeGiven (p : String) (l : Laid) (v : String) : E Unit := do
  match scalarTy l.lay with
  | some ty => emit s!"store {ty} {v}, ptr {p}, align 1"
  | none => pure ()

/-! ## A clause's computation -/

/-- The layouts of a tuple of `ls`, each field's offset with it. -/
def tupleOf (ls : Array Laid) : List (Nat × Laid) × Nat × Nat :=
  let (at_, size, align) := placeFields 0 ls.toList
  ((at_.zip ls.toList).map fun ((o, _), l) => (o, l), alignUp size align, align)

/-- A closure of `fn` with `caps`, made as local `n`: its captures' block,
or slot where it does not outlive the frame. -/
def closure (P : Prog) (F : Frame) (n fn : Nat) (caps : List Atom) : E String := do
  if caps.isEmpty then return "null"
  let ls ← match (P.sigs[fn]?).join with
    | some s => pure s.caps
    | none => (argLays F caps).map (·.toArray)
  let (fields, size, align) := tupleOf ls
  let env ← fresh "env"
  if F.outlive.contains n then
    emit s!"{env} = call ptr @glo3_alloc(i64 {max size 1}, i64 {align})"
  else
    modify fun st => { st with entry := st.entry.push s!"  {env} = alloca [{max size 1} x i8], align {max align 1}" }
  for ((off, l), a) in fields.zip caps do
    put F (← at_ env off) l a
  pure env

/-- The computation of a clause, its locals from `n` on. `ret` is what the
function gives, into `out` where it is an aggregate. -/
partial def tm (P : Prog) (F : Frame) (n : Nat) (ret : Laid) (out : String) : Tm → E Unit
  | .ret a => do
    match scalarTy ret.lay with
    | some ty =>
      match a with
      | .int k => emit s!"ret {ty} {if ty == "ptr" then s!"inttoptr (i64 {k} to ptr)" else s!"{k}"}"
      | .var i =>
        let r ← fresh
        emit s!"{r} = load {ty}, ptr {← F.slot i}, align 1"
        emit s!"ret {ty} {r}"
    | none =>
      if sret ret then
        match a with
        | .var i => copyBytes out (← F.slot i) ret.size
        | .int _ => throw "a number given as an aggregate"
      emit "ret void"
  | .let_ rhs body => do
    let p ← F.slot n
    let l ← F.lay n
    let mut F := F
    match rhs with
    | .atom a => put F p l a
    | .prim pr args =>
      let (v, ty) ← prim F pr args
      storeInt p l.lay v ty
    | .construct tag args => build P F p l.lay tag args
    | .place pl =>
      let (q, _) ← follow P (← F.slot pl.var) (← F.lay pl.var).lay pl.path
      copyBytes p q l.size
    | .closure fn caps =>
      let env ← closure P F n fn caps
      emit s!"store ptr @f{fn}, ptr {p}, align 8"
      emit s!"store ptr {env}, ptr {← at_ p 8}, align 8"
      F := { F with known := F.known.insert n (fn, env) }
    tm P F (n + 1) ret out body
  | .call f args body => do
    let p ← F.slot n
    let l ← F.lay n
    match ← call P F f args l p false with
    | some v => storeGiven p l v; tm P F (n + 1) ret out body
    | none => if isNothing l then pure () else tm P F (n + 1) ret out body
  | .tail f args => do
    match ← call P F f args ret out true with
    | some v => emit s!"ret {retTy ret} {v}"
    | none => if isNothing ret then pure () else emit "ret void"
  | .host id args body => do
    let p ← F.slot n
    let l ← F.lay n
    match id, args with
    | 0, [.var i] =>
      let d ← descOf P.boxIx (← F.lay i).lay
      emit s!"call void @glo3_write(ptr {← F.slot i}, ptr {d})"
    | 1, [] => emit s!"call void @glo3_read(ptr {p})"
    | 14, [a] => put F p l a
    | 21, [a] => emit s!"call void @glo3_char(i64 {← intAtom F a "i64"})"
    | 22, [] => emit "call void @glo3_line()"
    | _, _ => unsupported s!"host operation {id}"
    tm P F (n + 1) ret out body
  | .handle .. | .handleTail .. | .raise .. | .perform .. => unsupported "handlers"
  | .label .. | .labelTail .. => unsupported "labels"
  | .guard .. | .guardTail .. => unsupported "cleanups"
  | .cancel .. => unsupported "cancel"
  | .cell .. | .cellTail .. | .cellL .. | .cellTailL .. => unsupported "cells"
  | .lend .. => unsupported "borrows"
  | .mem .. => unsupported "memory operations"

/-! ## Functions and the module -/

def slotsFor (pre : String) (ls : Array Laid) : E (Array String) :=
  ls.zipIdx.mapM fun (l, i) => do
    let s := s!"%{pre}{i}"
    emit s!"{s} = alloca [{max l.size 1} x i8], align {max l.align 1}"
    pure s

/-- One function lowered at its signature. -/
def function (P : Prog) (fi : Nat) (F : Fn) (s : FnLays) : E (Array String) := do
  modify fun st => { st with lines := #[], fresh := 0, entry := #[] }
  let np := s.params.size
  let nc := s.caps.size
  let ps := s.params.toList.zipIdx.map fun (l, j) => s!"{argTy l} %a{j}"
  let pre := if sret s.ret then ["ptr %out"] else []
  let head := s!"define internal fastcc {retTy s.ret} @f{fi}({", ".intercalate (pre ++ ["ptr %env"] ++ ps)}) \{"
  label "entry"
  -- The arguments and captures, in slots every clause reads.
  let shared ← slotsFor "s" (s.params ++ s.caps)
  for (l, j) in s.params.toList.zipIdx do
    let slot := shared[j]!
    match scalarTy l.lay with
    | some ty => emit s!"store {ty} %a{j}, ptr {slot}, align 1"
    | none => copyBytes slot s!"%a{j}" l.size
  let (fields, _, _) := tupleOf s.caps
  for ((off, l), j) in fields.zipIdx do
    copyBytes shared[np + j]! (← at_ "%env" off) l.size
  -- Each clause's own locals.
  let mut frames : Array Frame := #[]
  for (c, k) in F.clauses.zipIdx do
    let own ← slotsFor s!"c{k}l" (c.lays.extract (np + nc) c.lays.size)
    let binds := (c.pats.zipIdx.map fun (q, j) => patBinds ⟨j, []⟩ q).flatten.length
    frames := frames.push { slots := shared ++ own, lays := c.lays, outlive := escaping P.esc P.arity (np + nc + binds) c.body }
  emit "br label %clause0"
  for ((c, k), Fr) in F.clauses.zipIdx.zip frames.toList do
    label s!"clause{k}"
    let fail := s!"clause{k + 1}"
    for (q, j) in c.pats.zipIdx do
      patTests P Fr fail ⟨j, []⟩ q
    let binds := (c.pats.zipIdx.map fun (q, j) => patBinds ⟨j, []⟩ q).flatten
    for (pl, b) in binds.zipIdx do
      let at_ := np + nc + b
      let (q, _) ← follow P (← Fr.slot pl.var) (← Fr.lay pl.var).lay pl.path
      copyBytes (← Fr.slot at_) q (← Fr.lay at_).size
    tm P Fr (np + nc + binds.length) s.ret "%out" c.body
  label s!"clause{F.clauses.length}"
  wrong
  let st ← get
  -- (The captures' slots, made at the entry with the rest.)
  let body := st.lines.take 1 ++ st.entry ++ st.lines.drop 1
  pure (#[head] ++ body ++ #["}"])

/-- LLVM's string of bytes. -/
def bytesLit (bs : List Nat) : String :=
  "c\"" ++ String.join (bs.map fun b =>
    let h := "0123456789ABCDEF".toList
    s!"\\{h[b / 16]!}{h[b % 16]!}") ++ "\""

/-- The module of a lowered program: every function with a signature, and
an entry that runs `main` and shows what it gives. -/
def module (p : Core.Program) (ctorNames : Array String) : Except String String := do
  let bx : Std.HashMap String Nat := p.boxes.zipIdx.foldl (fun m ((k, _), i) => m.insert k i) {}
  let arity := fun (fn : Nat) => match (p.sigs[fn]?).join with
    | some s => s.params.size
    | none => 0
  let P : Prog := { sigs := p.sigs, esc := escapingParams p, arity, boxes := p.boxes, boxIx := fun k => bx.getD k 0 }
  -- (`main` calls its function: what it gives is the program's.)
  let entry ← match p.main with
    | .let_ (.closure f []) (.tail (.var 0) []) => pure f
    | _ => throw "not built natively yet: a `main` that is not a call of its function"
  let go : E (Array String) := do
    let mut out : Array String := #[]
    for (F, fi) in p.fns.toList.zipIdx do
      if let some s := (p.sigs[fi]?).join then
        out := out ++ (← function P fi F s) ++ #[""]
    -- The entry: the program's function called, what it gives shown.
    let some s := (p.sigs[entry]?).join | throw "main has no signature"
    modify fun st => { st with lines := #[], fresh := 0 }
    label "entry"
    emit s!"%v = alloca [{max s.ret.size 1} x i8], align {max s.ret.align 1}"
    match ← call P { slots := #[], lays := #[], known := ({} : Std.HashMap Nat (Nat × String)).insert 0 (entry, "null") } (.var 0) [] s.ret "%v" false with
    | some v => storeGiven "%v" s.ret v
    | none => pure ()
    let d ← descOf P.boxIx s.ret.lay
    emit s!"call void @glo3_result(ptr %v, ptr {d})"
    emit "ret void"
    out := out ++ #["define void @glo3_entry() {"] ++ (← get).lines ++ #["}", ""]
    pure out
  let (fns, st) ← go.run {}
  let names := Bytecode.Encode.list Bytecode.Encode.string ctorNames.toList
  let boxes := Bytecode.Encode.list (fun ((_, l) : String × Laid) =>
    Bytecode.Encode.nat l.size ++ Bytecode.Encode.nat l.align ++ Bytecode.Encode.lay P.boxIx l.lay) p.boxes.toList
  let globals := #[
    s!"@names = private constant [{names.length} x i8] {bytesLit names}",
    s!"@boxes = private constant [{boxes.length} x i8] {bytesLit boxes}"]
    ++ st.descs.zipIdx.map fun (d, i) => s!"@desc{i} = private constant [{d.length} x i8] {bytesLit d}"
  let decls := #[
    "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)",
    "declare double @llvm.sqrt.f64(double)",
    "declare void @glo3_wrong() noreturn cold",
    -- (An allocation LLVM knows as one: one nothing reads is not made.)
    "declare noalias ptr @glo3_alloc(i64, i64 allocalign) allockind(\"alloc,uninitialized,aligned\") allocsize(0) \"alloc-family\"=\"glo3\"",
    "declare i128 @glo3_float(i64, i128, i128)",
    "declare void @glo3_write(ptr, ptr)",
    "declare void @glo3_read(ptr)",
    "declare void @glo3_char(i64)",
    "declare void @glo3_line()",
    "declare void @glo3_result(ptr, ptr)",
    "declare i32 @glo3_start(ptr, i64, ptr, i64, ptr, i32, ptr)"]
    ++ (["sadd", "ssub", "smul", "uadd", "usub", "umul"].flatMap fun op =>
      ["i64", "i128"].map fun ty => s!"declare \{{ty}, i1} @llvm.{op}.with.overflow.{ty}({ty}, {ty})")
  let main := #["define i32 @main(i32 %argc, ptr %argv) {",
    s!"  %r = call i32 @glo3_start(ptr @names, i64 {names.length}, ptr @boxes, i64 {boxes.length}, ptr @glo3_entry, i32 %argc, ptr %argv)",
    "  ret i32 %r", "}"]
  pure ("\n".intercalate (globals ++ #[""] ++ decls ++ #[""] ++ fns ++ main).toList ++ "\n")

end Glorious.Native
