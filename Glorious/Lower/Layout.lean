module

public import Glorious.Lay
public import Glorious.Lower.Types

/-!
# The layout of a Core type

What a value of a type is in memory (`Lay`), from its type as the
types have it: Rust's layout. What a program asks of a type's size and
alignment (`size_of<T>()`, `align_of<T>()`) and what it writes to memory
and reads back (`repr_store`, `repr_load`) are this layout, of the type
at each copy (`FnSig.targs`).

- `i64` is 8 bytes with a sign, a scalar its bits' bytes (`Ty.scalar`).
- A tuple, or a type of one constructor, is its fields one after another,
  each at its alignment; a type of several constructors is a tag byte and
  then the fields of the one it is, from after the tag.
- A reference is an address.
- A callable is two words (`Lay.callable`, 16 bytes). A type that holds
  itself is a box (`Lay.boxed`, 8 bytes): a pointer to its own layout on the
  heap, the box's key its type. What nothing decided (`anyName`) is held by
  the machine (`Lay.held`, 8).
-/

@[expose] public section

namespace Glorious.Lower

/-- The declared types a value of a type holds within its bytes, `seen` those
already found. -/
partial def heldWithin (C : Types) (seen : List (Nat × List Ty)) : Ty → List (Nat × List Ty)
  | .tuple fs => fs.foldl (heldWithin C) seen
  | .data name args =>
    if seen.contains (name, args) then seen
    else match C.findData name args with
      | some ctors => ctors.foldl (fun s (_, fs) => fs.foldl (heldWithin C) s) ((name, args) :: seen)
      | none => seen
  | _ => seen

/-- Whether a value of the declared type would hold one of itself in its bytes:
held by the machine wherever it is, so that a reference to one is to the same
bytes whatever it is reached through. -/
def holdsItself (C : Types) (name : Nat) (args : List Ty) : Bool :=
  match C.findData name args with
  | some ctors => (ctors.foldl (fun s (_, fs) => fs.foldl (heldWithin C) s) []).contains (name, args)
  | none => false

/-- What the lowering has worked out of types, each once: a type's layout,
and whether a declared type at its arguments holds itself. -/
structure LayCache where
  lays : Std.HashMap Ty Laid := {}
  holds : Std.HashMap (Nat × List Ty) Bool := {}
  /-- What each box found so far holds (`Lay.boxed`), by its key. -/
  boxes : Std.HashMap String Laid := {}
  /-- Whether a type reaches a callable (`reachesCallable`). -/
  reach : Std.HashMap Ty Bool := {}

/-- Why a program is not lowered, or what it is lowered to; with what was
worked out of types on the way. -/
abbrev L := StateT LayCache (Except String)

/-- `holdsItself`, worked out once for each declared type at its arguments. -/
def holdsM (C : Types) (name : Nat) (args : List Ty) : L Bool := do
  if let some h := (← get).holds[(name, args)]? then return h
  let h := holdsItself C name args
  modify fun c => { c with holds := c.holds.insert (name, args) h }
  pure h

/-- The layout of a type, each worked out once. (A declared type that holds
itself is held by the machine; one that does not reaches no cycle, so each
is a matter of its name and arguments alone.) -/
partial def layOf (C : Types) (t : Ty) : L Laid := do
  if let some l := (← get).lays[t]? then return l
  let l ← match t with
    | .int => pure ⟨.int 8 true, 8, 8⟩
    | .scalar b => let n := b.natAbs / 8; pure ⟨.int n (0 < b), n, n⟩
    | .tuple fs =>
      let (at_, size, align) := placeFields 0 (← fs.mapM (layOf C))
      pure ⟨.fields 0 at_, alignUp size align, align⟩
    | .data name args =>
      -- (A `[T; N]`: its elements one after another, inline.)
      if name == fixedName then
        match args with
        | [t, .data len []] =>
          let n := len - lenBase
          let e ← layOf C t
          let (at_, size, align) := placeFields 0 (List.replicate n e)
          pure ⟨.fields (fixedBase + n) at_, alignUp size align, align⟩
        | _ => pure ⟨.held, 8, 8⟩
      else if name == anyName then pure ⟨.held, 8, 8⟩
      else if ← holdsM C name args then
        -- (A box, named before what it holds is laid out: that names it.)
        let key := (repr t).pretty 1000000
        let boxed : Laid := ⟨.boxed key, 8, 8⟩
        modify fun c => { c with lays := c.lays.insert t boxed }
        let inner ← declared name args
        modify fun c => { c with boxes := c.boxes.insert key inner }
        pure boxed
      -- (A raw pointer: the address it holds laid out as one, `.pointer`.)
      else if C.pointers.contains name then
        match C.findData name args with
        | some [(tag, [_])] => pure ⟨.fields tag [(0, .pointer)], 8, 8⟩
        | _ => declared name args
      else declared name args
    | .fn .. => pure ⟨.callable, 16, 8⟩
    | .ref _ => pure ⟨.addr, 8, 8⟩
    | .never => pure ⟨.nothing, 0, 1⟩
  modify fun c => { c with lays := c.lays.insert t l }
  pure l
where
  /-- A declared type's own layout, its constructors' fields in place. -/
  declared (name : Nat) (args : List Ty) : L Laid := do
    match C.findData name args with
    | some [(tag, fs)] =>
      let (at_, size, align) := placeFields 0 (← fs.mapM (layOf C))
      pure ⟨.fields tag at_, alignUp size align, align⟩
    | some ctors =>
      let each ← ctors.mapM fun (tag, fs) => do pure (tag, placeFields 1 (← fs.mapM (layOf C)))
      let size := each.foldl (fun s (_, (_, sz, _)) => max s sz) 1
      let align := each.foldl (fun a (_, (_, _, al)) => max a al) 1
      pure ⟨.tagged (each.map fun (tag, (at_, _, _)) => (tag, at_)), alignUp size align, align⟩
    | none => pure ⟨.held, 8, 8⟩

/-- Whether a value of a type may hold a callable, or reach one: in a field
of any of its constructors, through a reference, a raw pointer (to what its
type says) or a box; what nothing decided may. `seen` are the declared
types being looked into: one met again adds nothing. -/
partial def reachesCallable (C : Types) (seen : List (Nat × List Ty)) : Ty → Bool
  | .int | .scalar _ | .never => false
  | .fn .. => true
  | .ref t => reachesCallable C seen t
  | .tuple fs => fs.any (reachesCallable C seen)
  | .data name args =>
    if name == anyName then true
    else if C.pointers.contains name then args.any (reachesCallable C seen)
    else if seen.contains (name, args) then false
    else match C.findData name args with
      | some ctors => ctors.any (·.2.any (reachesCallable C ((name, args) :: seen)))
      | none => true

/-- `reachesCallable`, worked out once for each type. -/
def reachesM (C : Types) (t : Ty) : L Bool := do
  if let some r := (← get).reach[t]? then return r
  let r := reachesCallable C [] t
  modify fun c => { c with reach := c.reach.insert t r }
  pure r

/-- Whether nothing in a value of the type's own bytes may change while a
`&` to it is live (Rust's `Freeze`): it holds no `UnsafeCell` (`interiors`)
but behind an address (a reference, a raw pointer, a box, a callable's
captures). What nothing decided may hold one. `seen` are the declared types
being looked into. -/
partial def freezeTy (C : Types) (seen : List (Nat × List Ty)) : Ty → Bool
  | .int | .scalar _ | .never | .fn .. | .ref _ => true
  | .tuple fs => fs.all (freezeTy C seen)
  | .data name args =>
    if C.interiors.contains name || name == anyName then false
    else if C.pointers.contains name then true
    else if name == fixedName then
      match args with
      | t :: _ => freezeTy C seen t
      | [] => false
    else if seen.contains (name, args) || holdsItself C name args then true
    else match C.findData name args with
      | some ctors => ctors.all (·.2.all (freezeTy C ((name, args) :: seen)))
      | none => false

/-- What native code may assume of a parameter of type `t` (`FnLays.attrs`),
as Rust's references are marked: the address a `&mut` reference holds, or a
`&mut [T]`'s, reaches what nothing else reaches while the call lasts
(`noalias`); a `&` reference's, or a `&[T]`'s, reaches what nothing writes
while it lasts (`noalias readonly`), unless what it reaches holds an
`UnsafeCell`. `written` says how the parameter is written in the function's
declaration where it is a reference (`Types.refParams`): one of a type
parameter that is a reference is not marked. (`docs/soundness.md`, "What
native code assumes of references".) -/
def paramAttr (C : Types) (written : Option Bool) (t : Ty) : String :=
  match t, written with
  | .ref _, some true => "noalias"
  | .ref inner, some false => if freezeTy C [] inner then "noalias readonly" else ""
  | .data name [_, el], _ =>
    match C.slices.lookup name with
    | some true => "noalias"
    | some false => if freezeTy C [] el then "noalias readonly" else ""
    | none => ""
  | _, _ => ""

/-- The boxes the layouts name, and each box those name, with what each
holds: each once, by key, in the order first named. -/
partial def boxesOf (ls : List Lay) : L (List (String × Laid)) := do
  let boxes := (← get).boxes
  let rec go (todo : List String) (seen : List (String × Laid)) : List (String × Laid) :=
    match todo with
    | [] => seen.reverse
    | k :: rest =>
      if seen.any (·.1 == k) then go rest seen
      else match boxes[k]? with
        | some l => go (l.lay.boxes ++ rest) ((k, l) :: seen)
        | none => go rest seen
  pure (go (ls.flatMap Lay.boxes) [])

end Glorious.Lower
