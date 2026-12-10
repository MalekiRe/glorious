module

public import Glorious.Host

/-!
# How a value is laid out in memory

What the machines read and write where a cell is: a value's bytes, laid out
as Rust lays out a type (each field at its alignment, in order; a type of
several constructors a tag byte first, then the one it is's fields), and
read back. The Lean machines hold a value that is not bytes to them (a
callable, a value of a type that holds itself: `Lay.isHeld`), and memory has
an id for it; the generation-3 machine lays those out too (`docs/abi-3.md`).
-/

@[expose] public section

namespace Glorious

/-- How a value of some type is laid out. -/
inductive Lay where
  /-- A whole number in so many bytes, with a sign or without. -/
  | int (bytes : Nat) (signed : Bool)
  /-- The fields of a constructor that is its type's only one, or of a tuple
  (`tag` 0), each at its offset. -/
  | fields (tag : Nat) (at_ : List (Nat × Lay))
  /-- One of several constructors: a tag byte at 0, then the one it is's
  fields, each at its offset. -/
  | tagged (ctors : List (Nat × List (Nat × Lay)))
  /-- An address: a reference. -/
  | addr
  /-- The address a raw pointer (`*const T`, `*mut T`) holds: a whole
  number of 8 bytes without a sign to the machines, which read and write it
  as one (`Encode.lay` writes it so), an LLVM pointer natively, so that
  what is reached from it is known to be. -/
  | pointer
  /-- A value of a type that holds itself: an owned pointer to its bytes on
  the heap, laid out as the program's box `key` says (`Program.boxes`). -/
  | boxed (key : String)
  /-- A callable (a function, a resumption, a label): its code and what it
  captured, two words. -/
  | callable
  /-- A value of a type nothing decided (`anyName`): held by the machine,
  an id for it. -/
  | held
  /-- Nothing: a type with no values. -/
  | nothing
  deriving Inhabited, BEq, Hashable, Repr

/-- A layout written out, for saying what went wrong. -/
partial def Lay.show : Lay → String
  | .int n s => s!"{if s then "i" else "u"}{8 * n}"
  | .fields tag fs => s!"#{tag}(" ++ ", ".intercalate (fs.map fun (o, l) => s!"{o}:{l.show}") ++ ")"
  | .tagged cs => "<" ++ " | ".intercalate (cs.map fun (t, fs) => (Lay.fields t fs).show) ++ ">"
  | .addr => "&"
  | .pointer => "ptr"
  | .boxed k => s!"box {k}"
  | .callable => "fn"
  | .held => "held"
  | .nothing => "!"

/-- Whether the Lean machines hold a value of this layout (an id for it in
memory) rather than its bytes: what they leave to the generation-3 machine
to lay out (a box, a callable), and what is not laid out at all. -/
def Lay.isHeld : Lay → Bool
  | .boxed _ | .callable | .held => true
  | _ => false

/-- The boxes a layout names, outermost first. -/
partial def Lay.boxes : Lay → List String
  | .boxed k => [k]
  | .fields _ fs => fs.flatMap (·.2.boxes)
  | .tagged cs => cs.flatMap (·.2.flatMap (·.2.boxes))
  | _ => []

/-- A layout, with the size and alignment it has. -/
structure Laid where
  lay : Lay
  size : Nat
  align : Nat
  deriving Inhabited, BEq, Hashable, Repr

/-- Where the next field goes after `size` bytes, at alignment `align`. -/
def alignUp (size align : Nat) : Nat := (size + align - 1) / max align 1 * max align 1

/-- Fields one after another, from `start`: each at its offset, and the size
and alignment of all of them. -/
def placeFields (start : Nat) (fs : List Laid) : List (Nat × Lay) × Nat × Nat :=
  fs.foldl (fun (out, size, align) f =>
    let at_ := alignUp size f.align
    (out ++ [(at_, f.lay)], at_ + f.size, max align f.align)) ([], start, 1)

/-- Values held by the machine where memory has an id for them. -/
structure Held where
  values : Std.HashMap Nat Value := {}
  next : Nat := 1
  deriving Inhabited

/-- What marks a reference written in memory as one that is held (`Lay.write`). -/
def heldRefBit : Nat := 9223372036854775808

namespace Lay

private theorem sizeOf_lt_of_lookup {α β : Type} [BEq α] [SizeOf α] [SizeOf β] :
    ∀ {xs : List (α × β)} {k : α} {v : β},
      xs.lookup k = some v → sizeOf v < sizeOf xs
  | [], _, _, h => by simp [List.lookup] at h
  | (k', v') :: rest, k, v, h => by
    simp only [List.lookup] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp_wf; omega
    · have := sizeOf_lt_of_lookup h; simp_wf; omega

private theorem sizeOf_snd_lt_of_getElem? {α β : Type} [SizeOf α] [SizeOf β] :
    ∀ {xs : List (α × β)} {i : Nat} {k : α} {v : β},
      xs[i]? = some (k, v) → sizeOf v < sizeOf xs
  | [], _, _, _, h => by simp at h
  | (_, v') :: _, 0, _, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    simp_wf; omega
  | _ :: rest, i + 1, k, v, h => by
    simp only [List.getElem?_cons_succ] at h
    have := sizeOf_snd_lt_of_getElem? h
    simp_wf; omega

mutual

/-- The value written at `addr` in `mem`, with what is held for it; none if
a byte is in no live block, or the value is not of the layout. -/
def write (mem : Memory) (held : Held) (addr : Nat) (l : Lay) (val : Value) : Option (Memory × Held) :=
  match l, val with
  | .pointer, .int v => do pure (← mem.write addr 8 (bitsOf v 8), held)
  | .pointer, .ref a _ [] => do pure (← mem.write addr 8 a, held)
  | .int n _, .int v => do pure (← mem.write addr n (bitsOf v n), held)
  -- (A reference seen as a whole number, `transmute`: its address.)
  | .int n _, .ref a _ [] => do pure (← mem.write addr n a, held)
  | .fields _ fs, .data _ vs => writeAll mem held addr fs vs
  | .tagged cs, .data tag vs =>
    match _h : cs.lookup tag with
    | none => none
    | some fs => do
      let i := (cs.map (·.1)).idxOf tag
      let mem ← mem.write addr 1 i
      writeAll mem held addr fs vs
  | .addr, .ref a _ [] => do pure (← mem.write addr 8 a, held)
  -- (An address made a reference, `transmute`: the address.)
  | .addr, .int a => do pure (← mem.write addr 8 a.toNat, held)
  -- (A reference into a value the machine holds is not an address alone:
  -- it is held, and its id written with the top bit set.)
  | .addr, v@(.ref _ _ (_ :: _)) => do
    let mem ← mem.write addr 8 (heldRefBit + held.next)
    pure (mem, { values := held.values.insert held.next v, next := held.next + 1 })
  | .boxed _, v | .callable, v | .held, v => do
    let mem ← mem.write addr 8 held.next
    pure (mem, { values := held.values.insert held.next v, next := held.next + 1 })
  | .nothing, _ => some (mem, held)
  | _, _ => none
termination_by sizeOf l
decreasing_by
  · simp_wf; omega
  · have hlt := sizeOf_lt_of_lookup _h; simp_wf; omega

def writeAll (mem : Memory) (held : Held) (addr : Nat) (fs : List (Nat × Lay)) (vs : List Value) :
    Option (Memory × Held) :=
  match fs, vs with
  | [], [] => some (mem, held)
  | (at_, l) :: fs, v :: vs => do
    let (mem, held) ← write mem held (addr + at_) l v
    writeAll mem held addr fs vs
  | _, _ => none
termination_by sizeOf fs
decreasing_by
  · simp_wf; omega
  · simp_wf; omega

end

mutual

/-- The value at `addr`; none if a byte is in no live block or holds what no
value of the layout is. `ctors` is what a constructor is told by: for a
reference, the borrow it is given. -/
def read (mem : Memory) (held : Held) (addr : Nat) (l : Lay) : Option Value :=
  match l with
  | .pointer => do
    let raw ← mem.read addr 8
    pure (.int (ofBits raw (-(8 * 8 : Nat))))
  | .int n signed => do
    let raw ← mem.read addr n
    pure (.int (ofBits raw (if signed then (8 * n : Nat) else -(8 * n : Nat))))
  | .fields tag fs => do pure (.data tag (← readAll mem held addr fs))
  | .tagged cs => do
    let i ← mem.read addr 1
    match _h : cs[i]? with
    | none => none
    | some (tag, fs) => pure (.data tag (← readAll mem held addr fs))
  | .addr => do
    let a ← mem.read addr 8
    if heldRefBit ≤ a then held.values[a - heldRefBit]? else pure (.ref a 0 [])
  | .boxed _ | .callable | .held => do held.values[← mem.read addr 8]?
  | .nothing => none
termination_by sizeOf l
decreasing_by
  · simp_wf; omega
  · have hlt := sizeOf_snd_lt_of_getElem? _h; simp_wf; omega

def readAll (mem : Memory) (held : Held) (addr : Nat) (fs : List (Nat × Lay)) : Option (List Value) :=
  match fs with
  | [] => some []
  | (at_, l) :: fs => do
    let v ← read mem held (addr + at_) l
    let vs ← readAll mem held addr fs
    pure (v :: vs)
termination_by sizeOf fs
decreasing_by
  · simp_wf; omega
  · simp_wf; omega

end

end Lay

end Glorious
