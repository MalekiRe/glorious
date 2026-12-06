module

public import Glorious.Formal.Typing

/-!
# Byte-Layout Memory Soundness (`Glorious.Formal.Layout`)

Self-contained zero-`sorry`, zero-custom-axiom soundness library for byte-addressed `Memory`
and pure-byte `Lay` operations (`Lay.write`, `Lay.read`, `Lay.path`), backing `Tm.cellL`,
`Tm.cellTailL`, and safe laid-out memory operations (`loadL`, `storeL`, `swapL`, `tagL`, `focusL`):

1. `Memory` block & byte invariants (`MemWellFormed`): preserved by `Memory.alloc`,
   `Memory.write`, `Memory.free`, and established by `Memory.withStatics`.
2. `checkLay` structural properties: `layNoHeld`, `Lay.path` preservation, span bounds,
   disjointness, and constructor tag lookup indexing (`tagsNodup`).
3. `MemValOk` operational theorems:
   - `MemValOk.frame`: frame invariance under writes outside `[addr, addr + laySpan lay)`
   - `lay_read_ok`: `Lay.read` succeeds and yields `HasVal ctx S v t`
   - `lay_write_ok`: `Lay.write` succeeds, preserves `held` & block structure, modifies only
     `[addr, addr + laySpan lay)`, and establishes `MemValOk`
   - `followLay_checkLay`, `followLay_memValOk`, `followLay_write_preserves`: field-focus
     soundness and enclosing-struct preservation under sub-field writes.
-/

@[expose] public section

namespace Glorious.Formal

open Glorious Core

/-! ## Low-level `Memory` lemmas -/

theorem bytesLive_sub {mem : Memory} {addr n addr' n' : Nat}
    (h : bytesLive mem addr n) (hlo : addr ≤ addr') (hhi : addr' + n' ≤ addr + n) :
    bytesLive mem addr' n' := by
  intro i hi
  have h1 := h (addr' - addr + i) (by omega)
  have heq : addr + (addr' - addr + i) = addr' + i := by omega
  rwa [heq] at h1

theorem bytesLive_of_contains_eq {m1 m2 : Memory} {addr n : Nat}
    (h : bytesLive m1 addr n)
    (heq : ∀ b, m2.bytes.contains b = m1.bytes.contains b) :
    bytesLive m2 addr n :=
  fun i hi => (heq (addr + i)).trans (h i hi)

private theorem bytes_getElem?_some_of_contains {bytes : Std.HashMap Nat UInt8} {k : Nat}
    (h : bytes.contains k = true) : ∃ v, bytes[k]? = some v := by
  have hm : k ∈ bytes := Std.HashMap.mem_iff_contains.mpr h
  exact ⟨bytes[k], Std.HashMap.getElem?_eq_some_getElem hm⟩

private theorem bytes_contains_of_getElem?_eq {b1 b2 : Std.HashMap Nat UInt8} {k : Nat}
    (h1 : b1.contains k = true) (heq : b2[k]? = b1[k]?) : b2.contains k = true := by
  obtain ⟨v, hv⟩ := bytes_getElem?_some_of_contains h1
  rw [hv] at heq
  cases hc : b2.contains k with
  | true => rfl
  | false =>
    have hnot : k ∉ b2 := fun hm => by
      have := Std.HashMap.mem_iff_contains.mp hm
      rw [hc] at this; cases this
    rw [Std.HashMap.getElem?_eq_none hnot] at heq
    cases heq

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {k : α} {v : β}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by simp [List.lookup] at h
  | (k', v') :: rest, k, v, h => by
    simp only [List.lookup] at h
    split at h
    · next heq =>
      have hk : k = k' := beq_iff_eq.mp heq
      simp only [Option.some.injEq] at h
      subst hk; subst h
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

theorem bytesLive_of_getElem?_eq {m1 m2 : Memory} {addr n : Nat}
    (h : bytesLive m1 addr n)
    (heq : ∀ i < n, m2.bytes[addr + i]? = m1.bytes[addr + i]?) :
    bytesLive m2 addr n :=
  fun i hi => bytes_contains_of_getElem?_eq (h i hi) (heq i hi)

private theorem read_foldr_eq_some {bytes : Std.HashMap Nat UInt8} {addr : Nat} :
    ∀ (xs : List Nat),
      (∀ i ∈ xs, bytes.contains (addr + i) = true) →
      ∃ raw, xs.foldr (fun i acc => do
        let rest ← acc
        let b ← bytes[addr + i]?
        pure (b.toNat + 256 * rest)) (some 0) = some raw
  | [], _ => ⟨0, rfl⟩
  | i :: rest, hall => by
    obtain ⟨r, hr⟩ := read_foldr_eq_some rest (fun j hj => hall j (List.mem_cons_of_mem i hj))
    obtain ⟨b, hb⟩ := bytes_getElem?_some_of_contains (hall i (List.mem_cons_self ..))
    refine ⟨b.toNat + 256 * r, ?_⟩
    simp only [List.foldr_cons]
    rw [hr]
    simp [hb]

theorem Memory.read_eq_some_of_bytesLive {mem : Memory} {addr n : Nat}
    (hlive : bytesLive mem addr n) :
    ∃ raw, mem.read addr n = some raw :=
  read_foldr_eq_some (List.range n) (fun i hi => hlive i (List.mem_range.mp hi))

private theorem read_foldr_congr {b1 b2 : Std.HashMap Nat UInt8} {addr : Nat} :
    ∀ (xs : List Nat),
      (∀ i ∈ xs, b1[addr + i]? = b2[addr + i]?) →
      xs.foldr (fun i acc => do
        let rest ← acc
        let b ← b1[addr + i]?
        pure (b.toNat + 256 * rest)) (some 0) =
      xs.foldr (fun i acc => do
        let rest ← acc
        let b ← b2[addr + i]?
        pure (b.toNat + 256 * rest)) (some 0)
  | [], _ => rfl
  | i :: rest, h => by
    simp only [List.foldr_cons]
    rw [read_foldr_congr rest (fun j hj => h j (List.mem_cons_of_mem i hj))]
    rw [h i (List.mem_cons_self ..)]

theorem Memory.read_congr {m1 m2 : Memory} {addr n : Nat}
    (h : ∀ i < n, m1.bytes[addr + i]? = m2.bytes[addr + i]?) :
    m1.read addr n = m2.read addr n :=
  read_foldr_congr (List.range n) (fun i hi => h i (List.mem_range.mp hi))

private theorem write_foldlM_ok {addr : Nat} :
    ∀ (xs : List Nat) (bytes : Std.HashMap Nat UInt8) (v : Nat),
      (∀ i ∈ xs, bytes.contains (addr + i) = true) →
      ∃ bytes' rest',
        xs.foldlM (fun ((bs, rest) : Std.HashMap Nat UInt8 × Nat) i =>
          if bs.contains (addr + i) then some (bs.insert (addr + i) rest.toUInt8, rest / 256)
          else none) (bytes, v) = some (bytes', rest') ∧
        (∀ b, bytes'.contains b = bytes.contains b) ∧
        (∀ b, (∀ i ∈ xs, b ≠ addr + i) → bytes'[b]? = bytes[b]?)
  | [], bytes, v, _ => ⟨bytes, v, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | i :: rest, bytes, v, hall => by
    have hi : bytes.contains (addr + i) = true := hall i (List.mem_cons_self ..)
    let bytes1 := bytes.insert (addr + i) v.toUInt8
    have hcont1 : ∀ b, bytes1.contains b = bytes.contains b := by
      intro b
      by_cases hba : addr + i = b
      · subst hba; simp [bytes1, hi]
      · simp [bytes1, Std.HashMap.contains_insert, beq_eq_false_iff_ne.mpr hba]
    have hall1 : ∀ j ∈ rest, bytes1.contains (addr + j) = true := fun j hj =>
      (hcont1 _).trans (hall j (List.mem_cons_of_mem i hj))
    obtain ⟨bytes', rest', hfold, hcont2, hpres2⟩ := write_foldlM_ok rest bytes1 (v / 256) hall1
    refine ⟨bytes', rest', ?_, fun b => (hcont2 b).trans (hcont1 b), fun b hne => ?_⟩
    · simp only [List.foldlM_cons, hi, ↓reduceIte, bind, Option.bind]
      exact hfold
    · have hne1 : b ≠ addr + i := hne i (List.mem_cons_self ..)
      have hneRest : ∀ j ∈ rest, b ≠ addr + j := fun j hj => hne j (List.mem_cons_of_mem i hj)
      rw [hpres2 b hneRest]
      simp [bytes1, Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr (Ne.symm hne1)]

theorem Memory.write_ok_of_bytesLive {mem : Memory} {addr n v : Nat}
    (hlive : bytesLive mem addr n) :
    ∃ mem',
      mem.write addr n v = some mem' ∧
      mem'.blocks = mem.blocks ∧
      mem'.next = mem.next ∧
      mem'.statics = mem.statics ∧
      (∀ b, mem'.bytes.contains b = mem.bytes.contains b) ∧
      (∀ b, (b < addr ∨ addr + n ≤ b) → mem'.bytes[b]? = mem.bytes[b]?) := by
  cases mem with | mk bytes blocks next statics =>
  obtain ⟨bytes', rest', hfold, hcont, hpres⟩ :=
    write_foldlM_ok (List.range n) bytes v (fun i hi => hlive i (List.mem_range.mp hi))
  refine ⟨⟨bytes', blocks, next, statics⟩, ?_, rfl, rfl, rfl, hcont, fun b hrange => ?_⟩
  · unfold Memory.write; dsimp only; rw [hfold]; rfl
  · exact hpres b (fun i hi => by have := List.mem_range.mp hi; omega)

theorem Memory.write_byte_read_self {mem mem' : Memory} {addr v : Nat}
    (hv : v < 256)
    (hw : mem.write addr 1 v = some mem') :
    mem'.read addr 1 = some v := by
  cases mem with | mk bytes blocks next statics =>
  simp only [Memory.write, List.range_one, List.foldlM_cons, List.foldlM_nil] at hw
  split at hw
  · simp only [bind, Option.bind, pure, Option.map_some, Option.some.injEq] at hw
    subst hw
    simp only [Memory.read, List.range_one, List.foldr_cons, List.foldr_nil, bind, Option.bind,
      pure, Std.HashMap.getElem?_insert_self, Nat.mul_zero, Nat.add_zero]
    congr 1
    simp [Nat.toUInt8, Nat.mod_eq_of_lt hv]
  · simp at hw

theorem Memory.write_props {mem mem' : Memory} {addr n v : Nat}
    (hw : mem.write addr n v = some mem') :
    mem'.blocks = mem.blocks ∧
    mem'.next = mem.next ∧
    mem'.statics = mem.statics ∧
    (∀ b, mem'.bytes.contains b = mem.bytes.contains b) ∧
    (∀ b, (b < addr ∨ addr + n ≤ b) → mem'.bytes[b]? = mem.bytes[b]?) := by
  have hlive : bytesLive mem addr n := by
    cases mem with | mk bytes blocks next statics =>
    simp only [Memory.write, Option.map_eq_some_iff] at hw
    rcases hw with ⟨⟨_, _⟩, hfold, _⟩
    have haux : ∀ (xs : List Nat) (bs : Std.HashMap Nat UInt8) (w : Nat) (res : Std.HashMap Nat UInt8 × Nat),
        xs.foldlM (fun ((b, r) : Std.HashMap Nat UInt8 × Nat) i =>
          if b.contains (addr + i) then some (b.insert (addr + i) r.toUInt8, r / 256) else none) (bs, w) = some res →
        ∀ i ∈ xs, bs.contains (addr + i) = true := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _ _ hm; cases hm
      | cons j rest ih =>
        intro bs w res hf i hm
        simp only [List.foldlM_cons] at hf
        split at hf
        · next hj =>
          cases hm with
          | head => exact hj
          | tail _ hmr =>
            have h1 := ih _ _ _ hf i hmr
            by_cases hji : j = i
            · subst hji; exact hj
            · have hne : addr + j ≠ addr + i := by omega
              simpa [Std.HashMap.contains_insert, beq_eq_false_iff_ne.mpr hne] using h1
        · cases hf
    intro i hi
    exact haux (List.range n) bytes v _ hfold i (List.mem_range.mpr hi)
  obtain ⟨m1, hw1, h1, h2, h3, h4, h5⟩ := Memory.write_ok_of_bytesLive (v := v) hlive
  rw [hw] at hw1
  cases hw1
  exact ⟨h1, h2, h3, h4, h5⟩

theorem Memory.write_wellFormed {mem mem' : Memory} {addr n v : Nat}
    (hwf : MemWellFormed mem) (hw : mem.write addr n v = some mem') :
    MemWellFormed mem' := by
  obtain ⟨hblocks, hnext, _, hcont, _⟩ := Memory.write_props hw
  refine ⟨by rw [hnext]; exact hwf.nextGeBase,
    fun a sz h => by rw [hblocks] at h; rw [hnext]; exact hwf.blockBounds a sz h,
    fun a1 s1 a2 s2 h1 h2 hne => by
      rw [hblocks] at h1 h2; exact hwf.blocksDisjoint a1 s1 a2 s2 h1 h2 hne,
    fun a sz h => by
      rw [hblocks] at h
      exact bytesLive_of_contains_eq (hwf.blockBytesLive a sz h) hcont,
    fun b hb => by
      rw [hcont] at hb
      obtain ⟨a, sz, hblk, h1, h2⟩ := hwf.bytesInBlocks b hb
      exact ⟨a, sz, by rwa [hblocks], h1, h2⟩⟩

private theorem insert_range_contains {addr : Nat} :
    ∀ (xs : List Nat) (bytes : Std.HashMap Nat UInt8) (b : Nat),
      (xs.foldl (fun m i => m.insert (addr + i) 0) bytes).contains b = true ↔
      (∃ i ∈ xs, b = addr + i) ∨ bytes.contains b = true
  | [], bytes, b => by simp
  | j :: rest, bytes, b => by
    simp only [List.foldl_cons]
    rw [insert_range_contains rest (bytes.insert (addr + j) 0) b]
    by_cases hbj : addr + j = b
    · subst hbj
      simp
    · simp only [Std.HashMap.contains_insert, beq_eq_false_iff_ne.mpr hbj, Bool.false_or]
      constructor
      · rintro (⟨i, hi, rfl⟩ | h)
        · exact Or.inl ⟨i, List.mem_cons_of_mem j hi, rfl⟩
        · exact Or.inr h
      · rintro (⟨i, hi, hEq⟩ | h)
        · cases hi with
          | head => exact absurd hEq.symm hbj
          | tail _ hi' => exact Or.inl ⟨i, hi', hEq⟩
        · exact Or.inr h

private theorem insert_range_getElem?_of_not_mem {addr : Nat} :
    ∀ (xs : List Nat) (bytes : Std.HashMap Nat UInt8) (b : Nat),
      (∀ i ∈ xs, b ≠ addr + i) →
      (xs.foldl (fun m i => m.insert (addr + i) 0) bytes)[b]? = bytes[b]?
  | [], _, _, _ => rfl
  | j :: rest, bytes, b, hne => by
    simp only [List.foldl_cons]
    rw [insert_range_getElem?_of_not_mem rest (bytes.insert (addr + j) 0) b
      (fun i hi => hne i (List.mem_cons_of_mem j hi))]
    have hne' : addr + j ≠ b := Ne.symm (hne j (List.mem_cons_self ..))
    simp [Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr hne']

theorem alignUp_ge (next align : Nat) (hal : 1 ≤ align) :
    next ≤ (next + align - 1) / align * align := by
  have hmod : (next + align - 1) % align < align := Nat.mod_lt _ (by omega)
  have hdiv : (next + align - 1) / align * align + (next + align - 1) % align = next + align - 1 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (next + align - 1) align
  omega

theorem Memory.alloc_wellFormed {m : Memory} {size align : Nat}
    (hwf : MemWellFormed m) :
    let (a, m') := m.alloc size align
    MemWellFormed m' ∧
    m.next ≤ a ∧
    m'.next = a + max size 1 ∧
    m'.blocks[a]? = some size ∧
    (∀ a0, a0 ≠ a → m'.blocks[a0]? = m.blocks[a0]?) ∧
    (∀ b, b < m.next → m'.bytes[b]? = m.bytes[b]?) ∧
    bytesLive m' a size := by
  cases m with | mk bytes blocks next statics =>
  dsimp only [Memory.alloc]
  let addr := (next + max align 1 - 1) / max align 1 * max align 1
  have hgeNext : next ≤ addr := alignUp_ge next (max align 1) (Nat.le_max_right align 1)
  have hgeBase : memBase ≤ addr := Nat.le_trans hwf.nextGeBase hgeNext
  let bytes' := (List.range size).foldl (fun b i => b.insert (addr + i) 0) bytes
  let blocks' := blocks.insert addr size
  let next' := addr + max size 1
  have hblkSelf : blocks'[addr]? = some size := by simp [blocks']
  have hblkNe : ∀ a0, a0 ≠ addr → blocks'[a0]? = blocks[a0]? := fun a0 hne => by
    simp [blocks', Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr (Ne.symm hne)]
  have hbytesPres : ∀ b, b < next → bytes'[b]? = bytes[b]? := fun b hb =>
    insert_range_getElem?_of_not_mem (List.range size) bytes b (fun i _ => by omega)
  have hliveNew : bytesLive ⟨bytes', blocks', next', statics⟩ addr size := fun i hi =>
    (insert_range_contains (List.range size) bytes (addr + i)).mpr (Or.inl ⟨i, List.mem_range.mpr hi, rfl⟩)
  refine ⟨?_, hgeNext, rfl, hblkSelf, hblkNe, hbytesPres, hliveNew⟩
  refine ⟨by dsimp only; omega, ?_, ?_, ?_, ?_⟩
  · intro a0 sz0 h0
    dsimp only at h0 ⊢
    by_cases heq : a0 = addr
    · subst heq
      rw [hblkSelf] at h0; cases h0
      exact ⟨hgeBase, Nat.le_refl _⟩
    · rw [hblkNe a0 heq] at h0
      have ⟨h1, h2⟩ := hwf.blockBounds a0 sz0 h0
      dsimp only at h2
      exact ⟨h1, by omega⟩
  · intro a1 s1 a2 s2 h1 h2 hne
    dsimp only at h1 h2
    by_cases ha1 : a1 = addr
    · subst ha1
      rw [hblkSelf] at h1; cases h1
      rw [hblkNe a2 (Ne.symm hne)] at h2
      have ⟨_, hlt⟩ := hwf.blockBounds a2 s2 h2
      dsimp only at hlt
      exact Or.inr (by omega)
    · rw [hblkNe a1 ha1] at h1
      by_cases ha2 : a2 = addr
      · subst ha2
        rw [hblkSelf] at h2; cases h2
        have ⟨_, hlt⟩ := hwf.blockBounds a1 s1 h1
        dsimp only at hlt
        exact Or.inl (by omega)
      · rw [hblkNe a2 ha2] at h2
        exact hwf.blocksDisjoint a1 s1 a2 s2 h1 h2 hne
  · intro a0 sz0 h0
    dsimp only at h0
    by_cases heq : a0 = addr
    · subst heq
      rw [hblkSelf] at h0; cases h0
      exact hliveNew
    · rw [hblkNe a0 heq] at h0
      intro i hi
      exact (insert_range_contains (List.range size) bytes (a0 + i)).mpr
        (Or.inr (hwf.blockBytesLive a0 sz0 h0 i hi))
  · intro b hb
    dsimp only at hb
    rcases (insert_range_contains (List.range size) bytes b).mp hb with ⟨i, hi, rfl⟩ | hold
    · exact ⟨addr, size, hblkSelf, by omega, by have := List.mem_range.mp hi; omega⟩
    · obtain ⟨a0, sz0, hblk0, hlo, hhi⟩ := hwf.bytesInBlocks b hold
      have ⟨_, hlt0⟩ := hwf.blockBounds a0 sz0 hblk0
      dsimp only at hlt0
      have hne0 : a0 ≠ addr := by omega
      exact ⟨a0, sz0, by dsimp only; rwa [hblkNe a0 hne0], hlo, hhi⟩

private theorem erase_range_contains {addr : Nat} :
    ∀ (xs : List Nat) (bytes : Std.HashMap Nat UInt8) (b : Nat),
      (xs.foldl (fun m i => m.erase (addr + i)) bytes).contains b = true ↔
      (∀ i ∈ xs, b ≠ addr + i) ∧ bytes.contains b = true
  | [], bytes, b => by simp
  | j :: rest, bytes, b => by
    simp only [List.foldl_cons]
    rw [erase_range_contains rest (bytes.erase (addr + j)) b]
    by_cases hbj : addr + j = b
    · subst hbj
      simp
    · simp only [Std.HashMap.contains_erase, beq_eq_false_iff_ne.mpr hbj, Bool.not_false,
        Bool.true_and]
      constructor
      · rintro ⟨hrest, hc⟩
        refine ⟨fun i hi => ?_, hc⟩
        cases hi with
        | head => exact Ne.symm hbj
        | tail _ hi' => exact hrest i hi'
      · rintro ⟨hall, hc⟩
        exact ⟨fun i hi => hall i (List.mem_cons_of_mem j hi), hc⟩

private theorem erase_range_getElem?_of_not_mem {addr : Nat} :
    ∀ (xs : List Nat) (bytes : Std.HashMap Nat UInt8) (b : Nat),
      (∀ i ∈ xs, b ≠ addr + i) →
      (xs.foldl (fun m i => m.erase (addr + i)) bytes)[b]? = bytes[b]?
  | [], _, _, _ => rfl
  | j :: rest, bytes, b, hne => by
    simp only [List.foldl_cons]
    rw [erase_range_getElem?_of_not_mem rest (bytes.erase (addr + j)) b
      (fun i hi => hne i (List.mem_cons_of_mem j hi))]
    have hne' : addr + j ≠ b := Ne.symm (hne j (List.mem_cons_self ..))
    simp [Std.HashMap.getElem?_erase, beq_eq_false_iff_ne.mpr hne']

theorem Memory.free_wellFormed {m : Memory} {a sz : Nat}
    (hwf : MemWellFormed m) (hblk : m.blocks[a]? = some sz) :
    ∃ m',
      m.free a = some m' ∧
      MemWellFormed m' ∧
      m'.next = m.next ∧
      m'.blocks[a]? = none ∧
      (∀ a0, a0 ≠ a → m'.blocks[a0]? = m.blocks[a0]?) ∧
      (∀ b, (b < a ∨ a + sz ≤ b) → m'.bytes[b]? = m.bytes[b]?) ∧
      (∀ i < sz, m'.bytes.contains (a + i) = false) := by
  cases m with | mk bytes blocks next statics =>
  dsimp only at hblk
  let bytes' := (List.range sz).foldl (fun b i => b.erase (a + i)) bytes
  let blocks' := blocks.erase a
  have hfree : Memory.free ⟨bytes, blocks, next, statics⟩ a = some ⟨bytes', blocks', next, statics⟩ := by
    simp [Memory.free, hblk, bytes', blocks']
  have hblkSelf : blocks'[a]? = none := by simp [blocks']
  have hblkNe : ∀ a0, a0 ≠ a → blocks'[a0]? = blocks[a0]? := fun a0 hne => by
    simp [blocks', Std.HashMap.getElem?_erase, beq_eq_false_iff_ne.mpr (Ne.symm hne)]
  have hbytesPres : ∀ b, (b < a ∨ a + sz ≤ b) → bytes'[b]? = bytes[b]? := fun b hr =>
    erase_range_getElem?_of_not_mem (List.range sz) bytes b (fun i hi => by
      have := List.mem_range.mp hi; omega)
  have hbytesGone : ∀ i < sz, bytes'.contains (a + i) = false := fun i hi => by
    cases hc : bytes'.contains (a + i) with
    | false => rfl
    | true =>
      have ⟨hall, _⟩ := (erase_range_contains (List.range sz) bytes (a + i)).mp hc
      exact absurd rfl (hall i (List.mem_range.mpr hi))
  refine ⟨⟨bytes', blocks', next, statics⟩, hfree, ?_, rfl, hblkSelf, hblkNe, hbytesPres, hbytesGone⟩
  refine ⟨hwf.nextGeBase, ?_, ?_, ?_, ?_⟩
  · intro a0 sz0 h0
    dsimp only at h0
    have hne : a0 ≠ a := by intro heq; subst heq; rw [hblkSelf] at h0; cases h0
    rw [hblkNe a0 hne] at h0
    exact hwf.blockBounds a0 sz0 h0
  · intro a1 s1 a2 s2 h1 h2 hne
    dsimp only at h1 h2
    have hne1 : a1 ≠ a := by intro heq; subst heq; rw [hblkSelf] at h1; cases h1
    have hne2 : a2 ≠ a := by intro heq; subst heq; rw [hblkSelf] at h2; cases h2
    rw [hblkNe a1 hne1] at h1
    rw [hblkNe a2 hne2] at h2
    exact hwf.blocksDisjoint a1 s1 a2 s2 h1 h2 hne
  · intro a0 sz0 h0 i hi
    dsimp only at h0 ⊢
    have hne : a0 ≠ a := by intro heq; subst heq; rw [hblkSelf] at h0; cases h0
    rw [hblkNe a0 hne] at h0
    have hdisj := hwf.blocksDisjoint a0 sz0 a sz h0 hblk hne
    apply (erase_range_contains (List.range sz) bytes (a0 + i)).mpr
    refine ⟨fun j hj => ?_, hwf.blockBytesLive a0 sz0 h0 i hi⟩
    have := List.mem_range.mp hj
    omega
  · intro b hb
    dsimp only at hb
    have ⟨hne, hold⟩ := (erase_range_contains (List.range sz) bytes b).mp hb
    obtain ⟨a0, sz0, hblk0, hlo, hhi⟩ := hwf.bytesInBlocks b hold
    have hne0 : a0 ≠ a := by
      intro heq; subst heq
      rw [hblk] at hblk0; cases hblk0
      exact hne (b - a0) (List.mem_range.mpr (by omega)) (by omega)
    exact ⟨a0, sz0, by dsimp only; rwa [hblkNe a0 hne0], hlo, hhi⟩

theorem Memory.empty_wellFormed : MemWellFormed ({} : Memory) :=
  ⟨Nat.le_refl memBase,
   fun _ _ h => by simp at h,
   fun _ _ _ _ h => by simp at h,
   fun _ _ h => by simp at h,
   fun _ h => by simp at h⟩

private theorem withStatics_writeBytes_wf :
    ∀ (xs : List (Nat × Nat)) (addr : Nat) (m : Memory),
      MemWellFormed m →
      MemWellFormed (xs.foldl (fun m (b, i) => (m.write (addr + i) 1 b).getD m) m)
  | [], _, _, hwf => hwf
  | (b, i) :: rest, addr, m, hwf => by
    simp only [List.foldl_cons]
    apply withStatics_writeBytes_wf rest addr
    cases hw : m.write (addr + i) 1 b with
    | none => simpa using hwf
    | some m' => exact Memory.write_wellFormed hwf hw

private theorem withStatics_foldl_wf :
    ∀ (blocks : List (List Nat)) (m : Memory),
      MemWellFormed m →
      MemWellFormed (blocks.foldl (fun m bs =>
        let (addr, m) := m.alloc bs.length 1
        let m := bs.zipIdx.foldl (fun m (b, i) => (m.write (addr + i) 1 b).getD m) m
        { m with statics := m.statics.push addr }) m)
  | [], _, hwf => hwf
  | bs :: rest, m, hwf => by
    simp only [List.foldl_cons]
    apply withStatics_foldl_wf rest
    have hall := Memory.alloc_wellFormed (size := bs.length) (align := 1) hwf
    cases ha : m.alloc bs.length 1 with
    | mk addr m1 =>
      rw [ha] at hall
      dsimp only at hall ⊢
      have hwf2 := withStatics_writeBytes_wf bs.zipIdx addr m1 hall.1
      exact ⟨hwf2.nextGeBase, hwf2.blockBounds, hwf2.blocksDisjoint, hwf2.blockBytesLive, hwf2.bytesInBlocks⟩

theorem Memory.withStatics_wellFormed (blocks : List (List Nat)) :
    MemWellFormed (Memory.withStatics blocks) :=
  withStatics_foldl_wf blocks {} Memory.empty_wellFormed

theorem MemWellFormed.aboveBase {m : Memory} (hwf : MemWellFormed m) :
    ∀ a, a < memBase → m.bytes.contains a = false := by
  intro a ha
  cases hc : m.bytes.contains a with
  | false => rfl
  | true =>
    obtain ⟨base, sz, hblk, hlo, _⟩ := hwf.bytesInBlocks a hc
    have ⟨hge, _⟩ := hwf.blockBounds base sz hblk
    omega

/-! ## `checkLay`, `laySpan`, `layNoHeld`, and `tagsNodup` lemmas -/

theorem laySpanFields_le_of_mem {at_ : Nat} {l : Lay} :
    ∀ {fs : List (Nat × Lay)}, (at_, l) ∈ fs → at_ + laySpan l ≤ laySpanFields fs
  | [], h => nomatch h
  | (o, fl) :: rest, h => by
    simp only [laySpanFields]
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ hm => exact Nat.le_trans (laySpanFields_le_of_mem hm) (Nat.le_max_right _ _)

theorem laySpanTagged_ge_one : ∀ (cs : List (Nat × List (Nat × Lay))), 1 ≤ laySpanTagged cs
  | [] => Nat.le_refl 1
  | (_, fs) :: rest => by
    simp only [laySpanTagged]
    exact Nat.le_trans (Nat.le_max_left 1 _) (Nat.le_max_left _ _)

theorem laySpanTagged_le_of_mem {tag : Nat} {fs : List (Nat × Lay)} :
    ∀ {cs : List (Nat × List (Nat × Lay))},
      (tag, fs) ∈ cs → laySpanFields fs ≤ laySpanTagged cs
  | [], h => nomatch h
  | (_, fs0) :: rest, h => by
    simp only [laySpanTagged]
    cases h with
    | head => exact Nat.le_trans (Nat.le_max_right 1 _) (Nat.le_max_left _ _)
    | tail _ hm => exact Nat.le_trans (laySpanTagged_le_of_mem hm) (Nat.le_max_right _ _)

theorem layNoHeld_not_isHeld {l : Lay} (h : layNoHeld l = true) : l.isHeld = false := by
  cases l <;> simp [layNoHeld, Lay.isHeld] at h ⊢

theorem layNoHeldFields_of_getElem? {fs : List (Nat × Lay)} {i at_ : Nat} {l : Lay}
    (h : layNoHeldFields fs = true) (hget : fs[i]? = some (at_, l)) :
    layNoHeld l = true := by
  induction fs generalizing i with
  | nil => simp at hget
  | cons x rest ih =>
    cases x with | mk o fl =>
    simp only [layNoHeldFields, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
      rcases hget with ⟨_, rfl⟩
      exact h.1
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hget
      exact ih h.2 hget

theorem layNoHeldTagged_of_getElem? {cs : List (Nat × List (Nat × Lay))} {i tag : Nat}
    {fs : List (Nat × Lay)}
    (h : layNoHeldTagged cs = true) (hget : cs[i]? = some (tag, fs)) :
    layNoHeldFields fs = true := by
  induction cs generalizing i with
  | nil => simp at hget
  | cons x rest ih =>
    cases x with | mk t0 fs0 =>
    simp only [layNoHeldTagged, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
      rcases hget with ⟨_, rfl⟩
      exact h.1
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hget
      exact ih h.2 hget

theorem lay_path_noHeld {m : Memory} :
    ∀ {path : List Value} {addr a' : Nat} {l l' : Lay} {rest : List Value},
      layNoHeld l = true →
      Lay.path m addr l path = some (a', l', rest) →
      layNoHeld l' = true
  | [], addr, a', l, l', rest, hnh, hp => by
    cases l with
    | int _ _ | fields _ _ | tagged _ =>
      simp only [Lay.path, Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨_, rfl, _⟩
      exact hnh
    | addr | pointer | boxed _ | callable | held | nothing =>
      simp [layNoHeld] at hnh
  | v :: vs, addr, a', l, l', rest, hnh, hp => by
    cases l with
    | fields tag fs =>
      cases v with
      | int i =>
        simp only [Lay.path, bind, Option.bind] at hp
        cases hget : fs[i.toNat]? with
        | none => rw [hget] at hp; cases hp
        | some p =>
          rcases p with ⟨at_, fl⟩
          simp only [hget] at hp
          split at hp
          · cases hp
          · simp only [layNoHeld] at hnh
            exact lay_path_noHeld (layNoHeldFields_of_getElem? hnh hget) hp
      | data _ _ | clo _ _ | cont _ | label _ | ref _ _ _ =>
        simp [Lay.path] at hp
    | tagged cs =>
      cases v with
      | int i =>
        simp only [Lay.path, bind, Option.bind] at hp
        cases hr : m.read addr 1 with
        | none => rw [hr] at hp; cases hp
        | some idx =>
          simp only [hr] at hp
          cases hc : cs[idx]? with
          | none => rw [hc] at hp; cases hp
          | some p0 =>
            rcases p0 with ⟨tag0, fs⟩
            simp only [hc] at hp
            cases hget : fs[i.toNat]? with
            | none => rw [hget] at hp; cases hp
            | some p1 =>
              rcases p1 with ⟨at_, fl⟩
              simp only [hget] at hp
              split at hp
              · cases hp
              · simp only [layNoHeld] at hnh
                have hfs := layNoHeldTagged_of_getElem? hnh hc
                exact lay_path_noHeld (layNoHeldFields_of_getElem? hfs hget) hp
      | data _ _ | clo _ _ | cont _ | label _ | ref _ _ _ =>
        simp [Lay.path] at hp
    | int _ _ => simp [Lay.path] at hp
    | addr | pointer | boxed _ | callable | held | nothing => simp [layNoHeld] at hnh

mutual
theorem checkLay_noHeld {ctx : Ctx} :
    ∀ {l : Lay} {t : FTy}, checkLay ctx l t = true → layNoHeld l = true
  | .int _ _, .int, _ => rfl
  | .fields _ fs, .unit, h => by
    simp only [checkLay, Bool.and_eq_true, List.isEmpty_iff] at h
    rcases h with ⟨_, rfl⟩; rfl
  | .fields _ fs, .data id, h => by
    simp only [checkLay] at h
    cases hd : ctx.data? id with
    | none => simp [hd] at h
    | some d =>
      simp only [hd] at h
      cases hcs : d.ctors with
      | nil => simp [hcs] at h
      | cons c rest =>
        cases rest with
        | cons _ _ => simp [hcs] at h
        | nil =>
          simp only [hcs, Bool.and_eq_true] at h
          exact checkLayFields_noHeld h.2
  | .tagged cs, .data id, h => by
    simp only [checkLay] at h
    cases hd : ctx.data? id with
    | none => simp [hd] at h
    | some d =>
      simp only [hd, Bool.and_eq_true] at h
      exact checkLayTagged_noHeld h.2
  | .int _ _, .unit, h | .int _ _, .data _, h | .int _ _, .fn .., h
  | .int _ _, .ref .., h | .int _ _, .refL .., h | .int _ _, .label .., h | .int _ _, .never, h
  | .fields _ _, .int, h | .fields _ _, .fn .., h
  | .fields _ _, .ref .., h | .fields _ _, .refL .., h | .fields _ _, .label .., h | .fields _ _, .never, h
  | .tagged _, .int, h | .tagged _, .unit, h | .tagged _, .fn .., h
  | .tagged _, .ref .., h | .tagged _, .refL .., h | .tagged _, .label .., h | .tagged _, .never, h
  | .addr, _, h | .pointer, _, h | .boxed _, _, h | .callable, _, h | .held, _, h | .nothing, _, h => by
    simp [checkLay] at h

theorem checkLayFields_noHeld {ctx : Ctx} :
    ∀ {fs : List (Nat × Lay)} {ts : List FTy},
      checkLayFields ctx fs ts = true → layNoHeldFields fs = true
  | [], [], _ => rfl
  | (_, l) :: fs, t :: ts, h => by
    simp only [checkLayFields, Bool.and_eq_true] at h
    simp [layNoHeldFields, checkLay_noHeld h.1, checkLayFields_noHeld h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [checkLayFields] at h

theorem checkLayTagged_noHeld {ctx : Ctx} {id : Nat} :
    ∀ {cs : List (Nat × List (Nat × Lay))},
      checkLayTagged ctx id cs = true → layNoHeldTagged cs = true
  | [], _ => rfl
  | (tag, fs) :: rest, h => by
    simp only [checkLayTagged, Bool.and_eq_true] at h
    cases hc : ctx.ctorByTag tag with
    | none => simp [hc] at h
    | some res =>
      rcases res with ⟨id', fieldTys⟩
      simp only [hc, Bool.and_eq_true] at h
      simp [layNoHeldTagged, checkLayFields_noHeld h.1.2, checkLayTagged_noHeld h.2]
end

theorem checkLay_not_hasRgn {ctx : Ctx} {l : Lay} {t : FTy} {r : Rgn}
    (h : checkLay ctx l t = true) : t.hasRgn r = false := by
  cases t with
  | int | unit | data _ => rfl
  | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never =>
    cases l <;> simp [checkLay] at h

theorem tagsNodup_lookup_idxOf :
    ∀ {cs : List (Nat × List (Nat × Lay))} {tag : Nat} {fs : List (Nat × Lay)},
      tagsNodup (cs.map (·.1)) = true →
      cs.lookup tag = some fs →
      let idx := (cs.map (·.1)).idxOf tag
      idx < cs.length ∧ cs[idx]? = some (tag, fs)
  | [], _, _, _, h => by simp [List.lookup] at h
  | (t0, fs0) :: rest, tag, fs, hnd, hlook => by
    simp only [List.map_cons, tagsNodup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    simp only [List.lookup] at hlook
    by_cases heq : tag == t0
    · have htEq : tag = t0 := beq_iff_eq.mp heq
      subst htEq
      simp only [beq_self_eq_true, Option.some.injEq] at hlook
      subst hlook
      simp [List.idxOf_cons_self]
    · simp only [heq] at hlook
      have hne : (t0 == tag) = false := by
        cases h : (t0 == tag) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mpr (beq_iff_eq.mp h).symm) heq
      have ⟨hlt, hget⟩ := tagsNodup_lookup_idxOf hnd.2 hlook
      have hidx : ((t0, fs0) :: rest |>.map (·.1)).idxOf tag = (rest.map (·.1)).idxOf tag + 1 := by
        simp [List.idxOf, List.findIdx_cons, hne]
      refine ⟨by rw [hidx]; simp only [List.length_cons]; omega, by rw [hidx]; simpa using hget⟩

theorem checkLayTagged_lookup {ctx : Ctx} {id tag : Nat} {fs : List (Nat × Lay)} :
    ∀ {cs : List (Nat × List (Nat × Lay))},
      checkLayTagged ctx id cs = true →
      cs.lookup tag = some fs →
      ∃ fieldTys,
        ctx.ctorByTag tag = some (id, fieldTys) ∧
        fieldsPastTag fs = true ∧
        fieldsDisjoint fs = true ∧
        checkLayFields ctx fs fieldTys = true
  | [], _, h => by simp [List.lookup] at h
  | (t0, fs0) :: rest, hchk, hlook => by
    simp only [checkLayTagged, Bool.and_eq_true] at hchk
    simp only [List.lookup] at hlook
    by_cases heq : tag == t0
    · have htEq : tag = t0 := beq_iff_eq.mp heq
      subst htEq
      simp only [beq_self_eq_true, Option.some.injEq] at hlook
      subst hlook
      cases hc : ctx.ctorByTag tag with
      | none => simp [hc] at hchk
      | some res =>
        rcases res with ⟨id', fieldTys⟩
        simp only [hc, Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk.1 with ⟨⟨⟨rfl, hpast⟩, hdisj⟩, hfs⟩
        exact ⟨fieldTys, rfl, hpast, hdisj, hfs⟩
    · simp only [heq] at hlook
      exact checkLayTagged_lookup hchk.2 hlook

theorem checkLayTagged_getElem? {ctx : Ctx} {id idx tag : Nat} {fs : List (Nat × Lay)} :
    ∀ {cs : List (Nat × List (Nat × Lay))},
      checkLayTagged ctx id cs = true →
      cs[idx]? = some (tag, fs) →
      ∃ fieldTys,
        ctx.ctorByTag tag = some (id, fieldTys) ∧
        fieldsPastTag fs = true ∧
        fieldsDisjoint fs = true ∧
        checkLayFields ctx fs fieldTys = true
  | [], _, h => by simp at h
  | (t0, fs0) :: rest, hchk, hget => by
    simp only [checkLayTagged, Bool.and_eq_true] at hchk
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
      rcases hget with ⟨rfl, rfl⟩
      cases hc : ctx.ctorByTag t0 with
      | none => simp [hc] at hchk
      | some res =>
        rcases res with ⟨id', fieldTys⟩
        simp only [hc, Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk.1 with ⟨⟨⟨rfl, hpast⟩, hdisj⟩, hfs⟩
        exact ⟨fieldTys, rfl, hpast, hdisj, hfs⟩
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      exact checkLayTagged_getElem? hchk.2 hget

theorem rangesDisjoint_iff {o1 s1 o2 s2 : Nat} :
    rangesDisjoint o1 s1 o2 s2 = true ↔
      s1 = 0 ∨ s2 = 0 ∨ o1 + s1 ≤ o2 ∨ o2 + s2 ≤ o1 := by
  simp [rangesDisjoint, or_assoc]

theorem fieldDisjointFrom_forall {o1 s1 : Nat} :
    ∀ {fs : List (Nat × Lay)},
      fieldDisjointFrom o1 s1 fs = true →
      ∀ o2 l2, (o2, l2) ∈ fs → s1 = 0 ∨ laySpan l2 = 0 ∨ o1 + s1 ≤ o2 ∨ o2 + laySpan l2 ≤ o1
  | [], _, _, _, h => nomatch h
  | (o, l) :: rest, h, o2, l2, hm => by
    simp only [fieldDisjointFrom, Bool.and_eq_true] at h
    cases hm with
    | head => exact rangesDisjoint_iff.mp h.1
    | tail _ hm' => exact fieldDisjointFrom_forall h.2 o2 l2 hm'

/-! ## `MemValOk` frame, read, and write soundness -/

mutual
theorem MemValOk.frame {ctx : Ctx} {m1 m2 : Memory} :
    ∀ {addr : Nat} {l : Lay} {t : FTy},
      MemValOk ctx m1 addr l t →
      (∀ i < laySpan l, m2.bytes[addr + i]? = m1.bytes[addr + i]?) →
      MemValOk ctx m2 addr l t
  | _, _, _, .int hlive, heq =>
    .int (bytesLive_of_getElem?_eq hlive (by simpa [laySpan] using heq))
  | _, _, _, .unit, _ => .unit
  | _, _, _, .fields hd hcs htag hfs, heq =>
    .fields hd hcs htag (MemValOkFields.frame hfs (by simpa [laySpan] using heq))
  | addr, _, _, .tagged (idx := idx) (cs := cs) (tag := tag) (fs := fs) hlive1 hread hget hctor hfs, heq => by
    have hge1 : 1 ≤ laySpan (.tagged cs) := laySpanTagged_ge_one cs
    have h1 : ∀ i < 1, m2.bytes[addr + i]? = m1.bytes[addr + i]? :=
      fun i hi => heq i (Nat.lt_of_lt_of_le hi hge1)
    have hlive2 : bytesLive m2 addr 1 := bytesLive_of_getElem?_eq hlive1 h1
    have hread2 : m2.read addr 1 = some idx := by
      rw [Memory.read_congr h1]; exact hread
    have hmem : (tag, fs) ∈ cs := List.mem_of_getElem? hget
    have hspan : laySpanFields fs ≤ laySpan (.tagged cs) := laySpanTagged_le_of_mem hmem
    have hfs2 := MemValOkFields.frame hfs (fun i hi => heq i (Nat.lt_of_lt_of_le hi hspan))
    exact .tagged hlive2 hread2 hget hctor hfs2

theorem MemValOkFields.frame {ctx : Ctx} {m1 m2 : Memory} :
    ∀ {addr : Nat} {fs : List (Nat × Lay)} {ts : List FTy},
      MemValOkFields ctx m1 addr fs ts →
      (∀ i < laySpanFields fs, m2.bytes[addr + i]? = m1.bytes[addr + i]?) →
      MemValOkFields ctx m2 addr fs ts
  | _, _, _, .nil, _ => .nil
  | addr, (at_, l) :: fs, _ :: _, .cons h1 hrest, heq => by
    have hhead : MemValOk ctx m2 (addr + at_) l _ :=
      h1.frame fun i hi => by
        have hlt : at_ + i < laySpanFields ((at_, l) :: fs) := by
          simp only [laySpanFields]; omega
        simpa [Nat.add_assoc] using heq (at_ + i) hlt
    have htail : MemValOkFields ctx m2 addr fs _ :=
      hrest.frame fun i hi => by
        have hlt : i < laySpanFields ((at_, l) :: fs) := by
          simp only [laySpanFields]; omega
        exact heq i hlt
    exact .cons hhead htail
end

mutual
theorem lay_read_ok {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) {mem : Memory} (held : Held)
    {addr : Nat} {l : Lay} {t : FTy}
    (hchk : checkLay ctx l t = true)
    (hmv : MemValOk ctx mem addr l t) :
    ∃ v, l.read mem held addr = some v ∧ HasVal ctx S v t := by
  match hmv with
  | .int (n := n) (signed := signed) hlive =>
    obtain ⟨raw, hraw⟩ := Memory.read_eq_some_of_bytesLive hlive
    refine ⟨.int (ofBits raw (if signed then (8 * n : Nat) else -(8 * n : Nat))), ?_, .int _⟩
    simp [Lay.read, hraw]
  | .unit =>
    exact ⟨.data 0 [], by simp [Lay.read, Lay.readAll], .unit⟩
  | .fields (tag := tag) (id := id) (c := c) hd hcs htag hfs =>
    simp only [checkLay, hd, hcs, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨vs, hread, hvs⟩ := lay_readAll_ok (S := S) hctx held hchk.2 hfs
    have hctor : ctx.ctorByTag tag = some (id, c.fields) := by
      have hc := hctx.ctorByTag_complete id _ c hd (by simp [hcs])
      rwa [htag] at hc
    exact ⟨.data tag vs, by simp [Lay.read, hread], .data hctor hvs⟩
  | .tagged (id := id) _ hread1 hget hctor hfs =>
    simp only [checkLay] at hchk
    cases hd : ctx.data? id with
    | none => simp [hd] at hchk
    | some d =>
      simp only [hd, Bool.and_eq_true] at hchk
      obtain ⟨fieldTys', hctor', _, _, hfsChk⟩ := checkLayTagged_getElem? hchk.2 hget
      rw [hctor] at hctor'; cases hctor'
      obtain ⟨vs, hread, hvs⟩ := lay_readAll_ok (S := S) hctx held hfsChk hfs
      refine ⟨.data _ vs, ?_, .data hctor hvs⟩
      simp only [Lay.read, hread1, bind, Option.bind]
      split
      · next h => rw [hget] at h; cases h
      · next _ _ h => rw [hget] at h; cases h; simp [hread]

theorem lay_readAll_ok {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) {mem : Memory} (held : Held)
    {addr : Nat} {fs : List (Nat × Lay)} {ts : List FTy}
    (hchk : checkLayFields ctx fs ts = true)
    (hmv : MemValOkFields ctx mem addr fs ts) :
    ∃ vs, Lay.readAll mem held addr fs = some vs ∧ HasVals ctx S vs ts := by
  match hmv with
  | .nil => exact ⟨[], by simp [Lay.readAll], .nil⟩
  | .cons h1 hrest =>
    simp only [checkLayFields, Bool.and_eq_true] at hchk
    obtain ⟨v, hv, hvt⟩ := lay_read_ok hctx held hchk.1 h1
    obtain ⟨vs, hvs, hvst⟩ := lay_readAll_ok hctx held hchk.2 hrest
    exact ⟨v :: vs, by simp [Lay.readAll, hv, hvs], .cons hvt hvst⟩
end

mutual
/-- `Lay.write` on a `layNoHeld` layout only modifies bytes in `[addr, addr + laySpan l)`. -/
theorem lay_write_preserves_outside (l : Lay) {mem mem' : Memory} {held held' : Held}
    {addr : Nat} {v : Value}
    (hnh : layNoHeld l = true)
    (hw : l.write mem held addr v = some (mem', held')) :
    ∀ b, (b < addr ∨ addr + laySpan l ≤ b) → mem'.bytes[b]? = mem.bytes[b]? := by
  match l with
  | .int n _ =>
    cases v with
    | int x =>
      simp only [Lay.write, bind, Option.bind, pure] at hw
      cases hm : mem.write addr n (bitsOf x n) with
      | none => rw [hm] at hw; cases hw
      | some m1 =>
        rw [hm] at hw; cases hw
        exact (Memory.write_props hm).2.2.2.2
    | ref a _ p =>
      cases p with
      | nil =>
        simp only [Lay.write, bind, Option.bind, pure] at hw
        cases hm : mem.write addr n a with
        | none => rw [hm] at hw; cases hw
        | some m1 =>
          rw [hm] at hw; cases hw
          exact (Memory.write_props hm).2.2.2.2
      | cons _ _ => simp [Lay.write] at hw
    | data _ _ | clo _ _ | cont _ | label _ => simp [Lay.write] at hw
  | .fields _ fs =>
    cases v with
    | data _ vs =>
      simp only [Lay.write] at hw
      exact lay_writeAll_preserves_outside fs hnh hw
    | int _ | clo _ _ | cont _ | label _ | ref _ _ _ => simp [Lay.write] at hw
  | .tagged cs =>
    cases v with
    | data vtag vs =>
      simp only [Lay.write] at hw
      split at hw
      · cases hw
      · next fs hlook =>
        simp only [bind, Option.bind] at hw
        cases hm1 : mem.write addr 1 ((cs.map (·.1)).idxOf vtag) with
        | none => rw [hm1] at hw; cases hw
        | some m1 =>
          rw [hm1] at hw
          have hmem : (vtag, fs) ∈ cs := mem_of_lookup_eq_some hlook
          have hspan : laySpanFields fs ≤ laySpan (.tagged cs) := laySpanTagged_le_of_mem hmem
          have hge1 : 1 ≤ laySpan (.tagged cs) := laySpanTagged_ge_one cs
          have hfsNh : layNoHeldFields fs = true := by
            have haux : ∀ {xs : List (Nat × List (Nat × Lay))},
                layNoHeldTagged xs = true → (vtag, fs) ∈ xs → layNoHeldFields fs = true := by
              intro xs
              induction xs with
              | nil => intro _ hm; nomatch hm
              | cons x rest ih =>
                cases x with | mk _ _ =>
                intro hx hm
                simp only [layNoHeldTagged, Bool.and_eq_true] at hx
                cases hm with
                | head => exact hx.1
                | tail _ hm' => exact ih hx.2 hm'
            exact haux hnh hmem
          have _hltFs : sizeOf fs < sizeOf (Lay.tagged cs) := by
            have hlt := List.sizeOf_lt_of_mem hmem
            simp at hlt ⊢; omega
          intro b hb
          have h2 := lay_writeAll_preserves_outside fs hfsNh hw b (by omega)
          have h1 := (Memory.write_props hm1).2.2.2.2 b (by omega)
          exact h2.trans h1
    | int _ | clo _ _ | cont _ | label _ | ref _ _ _ => simp [Lay.write] at hw
  | .addr | .pointer | .boxed _ | .callable | .held | .nothing =>
    simp [layNoHeld] at hnh
termination_by sizeOf l
decreasing_by
  · simp_wf; omega
  · exact _hltFs

theorem lay_writeAll_preserves_outside (fs : List (Nat × Lay)) {mem mem' : Memory}
    {held held' : Held} {addr : Nat} {vs : List Value}
    (hnh : layNoHeldFields fs = true)
    (hw : Lay.writeAll mem held addr fs vs = some (mem', held')) :
    ∀ b, (b < addr ∨ addr + laySpanFields fs ≤ b) → mem'.bytes[b]? = mem.bytes[b]? := by
  match fs with
  | [] =>
    cases vs with
    | nil => simp [Lay.writeAll] at hw; rcases hw with ⟨rfl, rfl⟩; intro _ _; rfl
    | cons _ _ => simp [Lay.writeAll] at hw
  | (at_, l) :: rest =>
    cases vs with
    | nil => simp [Lay.writeAll] at hw
    | cons v vs' =>
      simp only [layNoHeldFields, Bool.and_eq_true] at hnh
      simp only [Lay.writeAll, bind, Option.bind] at hw
      cases h1 : l.write mem held (addr + at_) v with
      | none => rw [h1] at hw; cases hw
      | some r1 =>
        rcases r1 with ⟨m1, hld1⟩
        rw [h1] at hw
        intro b hb
        simp only [laySpanFields] at hb
        have h2 := lay_writeAll_preserves_outside rest hnh.2 hw b (by omega)
        have h1p := lay_write_preserves_outside l hnh.1 h1 b (by omega)
        exact h2.trans h1p
termination_by sizeOf fs
decreasing_by
  · simp_wf; omega
  · simp_wf; omega
end

theorem lay_writeAll_preserves_disjoint {o1 s1 : Nat} :
    ∀ {fs : List (Nat × Lay)} {mem mem' : Memory} {held held' : Held} {addr : Nat} {vs : List Value},
      layNoHeldFields fs = true →
      fieldDisjointFrom o1 s1 fs = true →
      Lay.writeAll mem held addr fs vs = some (mem', held') →
      ∀ i < s1, mem'.bytes[(addr + o1) + i]? = mem.bytes[(addr + o1) + i]?
  | [], mem, mem', _, _, _, [], _, _, hw, _, _ => by
    simp [Lay.writeAll] at hw; rcases hw with ⟨rfl, rfl⟩; rfl
  | (at_, l) :: rest, mem, mem', held, held', addr, v :: vs, hnh, hdisj, hw, i, hi => by
    simp only [layNoHeldFields, Bool.and_eq_true] at hnh
    simp only [fieldDisjointFrom, Bool.and_eq_true] at hdisj
    simp only [Lay.writeAll, bind, Option.bind] at hw
    cases h1 : l.write mem held (addr + at_) v with
    | none => rw [h1] at hw; cases hw
    | some r1 =>
      rcases r1 with ⟨m1, hld1⟩
      rw [h1] at hw
      have h2 := lay_writeAll_preserves_disjoint hnh.2 hdisj.2 hw i hi
      have hrg := rangesDisjoint_iff.mp hdisj.1
      have h1p : m1.bytes[(addr + o1) + i]? = mem.bytes[(addr + o1) + i]? := by
        apply lay_write_preserves_outside l hnh.1 h1
        rcases hrg with hs1 | hs2 | hlt | hgt <;> omega
      exact h2.trans h1p
  | [], _, _, _, _, _, _ :: _, _, _, hw, _, _ | _ :: _, _, _, _, _, _, [], _, _, hw, _, _ => by
    simp [Lay.writeAll] at hw

mutual
theorem lay_write_ok {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) (l : Lay)
    {mem : Memory} (held : Held) {addr : Nat} {t : FTy} {v : Value}
    (hchk : checkLay ctx l t = true)
    (hlive : bytesLive mem addr (laySpan l))
    (hv : HasVal ctx S v t) :
    ∃ mem',
      l.write mem held addr v = some (mem', held) ∧
      mem'.blocks = mem.blocks ∧
      mem'.next = mem.next ∧
      mem'.statics = mem.statics ∧
      (∀ b, mem'.bytes.contains b = mem.bytes.contains b) ∧
      (∀ b, (b < addr ∨ addr + laySpan l ≤ b) → mem'.bytes[b]? = mem.bytes[b]?) ∧
      MemValOk ctx mem' addr l t := by
  match l with
  | .int n signed =>
    cases t with
    | int =>
      cases hv with
      | int x =>
        obtain ⟨mem', hw, hblk, hnext, hst, hcont, hpres⟩ :=
          Memory.write_ok_of_bytesLive (v := bitsOf x n) (by simpa [laySpan] using hlive)
        exact ⟨mem', by simp [Lay.write, hw], hblk, hnext, hst, hcont,
          by simpa [laySpan] using hpres, .int (bytesLive_of_contains_eq hlive hcont)⟩
    | unit | data _ | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never =>
      simp [checkLay] at hchk
  | .fields tag fs =>
    cases t with
    | unit =>
      simp only [checkLay, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      cases hv with
      | unit =>
        exact ⟨mem, by simp [Lay.write, Lay.writeAll], rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, .unit⟩
    | data id =>
      simp only [checkLay] at hchk
      cases hd : ctx.data? id with
      | none => simp [hd] at hchk
      | some d =>
        simp only [hd] at hchk
        cases hcs : d.ctors with
        | nil => simp [hcs] at hchk
        | cons c rest =>
          cases rest with
          | cons _ _ => simp [hcs] at hchk
          | nil =>
            simp only [hcs, Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨hctag, hdisj⟩, hfsChk⟩
            cases hv with
            | data hctor hvs =>
              obtain ⟨d', hd', hcMem⟩ := hctx.ctorByTag_sound _ _ _ hctor
              rw [hd] at hd'; cases hd'
              rw [hcs, List.mem_singleton] at hcMem
              cases hcMem
              obtain ⟨mem', hw, hblk, hnext, hst, hcont, hpres, hmv⟩ :=
                lay_writeAll_ok hctx fs held hdisj hfsChk (by simpa [laySpan] using hlive) hvs
              exact ⟨mem', by simp [Lay.write, hw], hblk, hnext, hst, hcont,
                by simpa [laySpan] using hpres, .fields hd hcs hctag hmv⟩
    | int | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never =>
      simp [checkLay] at hchk
  | .tagged cs =>
    cases t with
    | data id =>
      simp only [checkLay] at hchk
      cases hd : ctx.data? id with
      | none => simp [hd] at hchk
      | some d =>
        simp only [hd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        rcases hchk with ⟨⟨⟨hlen, hnodup⟩, hall⟩, htagChk⟩
        cases hv with
        | data hctor hvs =>
          rename_i vtag vs fieldTys
          obtain ⟨d', hd', hcMem⟩ := hctx.ctorByTag_sound _ _ _ hctor
          rw [hd] at hd'; cases hd'
          have hisSome := hall ⟨vtag, fieldTys⟩ hcMem
          cases hlook : cs.lookup vtag with
          | none => rw [hlook] at hisSome; simp at hisSome
          | some fs =>
            obtain ⟨fieldTys', hctor', hpast, hdisj, hfsChk⟩ := checkLayTagged_lookup htagChk hlook
            rw [hctor] at hctor'; cases hctor'
            have ⟨hidxLt, hcsGet⟩ := tagsNodup_lookup_idxOf hnodup hlook
            let idx := (cs.map (·.1)).idxOf vtag
            have hge1 : 1 ≤ laySpan (.tagged cs) := laySpanTagged_ge_one cs
            have hlive1 : bytesLive mem addr 1 := bytesLive_sub hlive (Nat.le_refl addr) (by omega)
            obtain ⟨mem1, hw1, hblk1, hnext1, hst1, hcont1, hpres1⟩ :=
              Memory.write_ok_of_bytesLive (v := idx) hlive1
            have hread1 : mem1.read addr 1 = some idx :=
              Memory.write_byte_read_self (by omega) hw1
            have hmemCs : (vtag, fs) ∈ cs := List.mem_of_getElem? hcsGet
            have hfsSpan : laySpanFields fs ≤ laySpan (.tagged cs) := laySpanTagged_le_of_mem hmemCs
            have hlive1All : bytesLive mem1 addr (laySpanFields fs) :=
              bytesLive_sub (bytesLive_of_contains_eq hlive hcont1) (Nat.le_refl addr) (by omega)
            have _hltFs : sizeOf fs < sizeOf (Lay.tagged cs) := by
              have hlt := List.sizeOf_lt_of_mem hmemCs
              simp at hlt ⊢; omega
            obtain ⟨mem2, hw2, hblk2, hnext2, hst2, hcont2, hpres2, hmv2⟩ :=
              lay_writeAll_ok_tagged hctx fs held hpast hdisj hfsChk hlive1All hvs
            have hread2 : mem2.read addr 1 = some idx := by
              rw [Memory.read_congr (fun i hi => by
                have : i = 0 := by omega
                subst this; exact hpres2.2 (addr + 0) (by omega))]
              exact hread1
            have hlive2_1 : bytesLive mem2 addr 1 :=
              bytesLive_of_contains_eq (bytesLive_of_contains_eq hlive1 hcont1) hcont2
            refine ⟨mem2, ?_, hblk2.trans hblk1, hnext2.trans hnext1, hst2.trans hst1,
              fun b => (hcont2 b).trans (hcont1 b), fun b hr => ?_,
              .tagged hlive2_1 hread2 hcsGet hctor hmv2⟩
            · simp only [Lay.write]
              split
              · next h => rw [hlook] at h; cases h
              · next fs' h =>
                rw [hlook] at h; cases h
                simp only [bind, Option.bind]
                change (mem.write addr 1 idx).bind (fun m => Lay.writeAll m held addr fs vs) = some (mem2, held)
                rw [hw1]; exact hw2
            · rw [hpres2.1 b (by omega), hpres1 b (by omega)]
    | int | unit | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never =>
      simp [checkLay] at hchk
  | .addr | .pointer | .boxed _ | .callable | .held | .nothing =>
    simp [checkLay] at hchk
termination_by sizeOf l
decreasing_by
  · simp_wf; omega
  · exact _hltFs

theorem lay_writeAll_ok {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) (fs : List (Nat × Lay))
    {mem : Memory} (held : Held) {addr : Nat} {ts : List FTy} {vs : List Value}
    (hdisj : fieldsDisjoint fs = true)
    (hchk : checkLayFields ctx fs ts = true)
    (hlive : bytesLive mem addr (laySpanFields fs))
    (hvs : HasVals ctx S vs ts) :
    ∃ mem',
      Lay.writeAll mem held addr fs vs = some (mem', held) ∧
      mem'.blocks = mem.blocks ∧
      mem'.next = mem.next ∧
      mem'.statics = mem.statics ∧
      (∀ b, mem'.bytes.contains b = mem.bytes.contains b) ∧
      (∀ b, (b < addr ∨ addr + laySpanFields fs ≤ b) → mem'.bytes[b]? = mem.bytes[b]?) ∧
      MemValOkFields ctx mem' addr fs ts := by
  match fs with
  | [] =>
    cases hvs with
    | nil => exact ⟨mem, by simp [Lay.writeAll], rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, .nil⟩
    | cons _ _ => simp [checkLayFields] at hchk
  | (at_, l) :: rest =>
    cases hvs with
    | nil => simp [checkLayFields] at hchk
    | cons hv hvs' =>
      simp only [fieldsDisjoint, Bool.and_eq_true] at hdisj
      simp only [checkLayFields, Bool.and_eq_true] at hchk
      have hlive1 : bytesLive mem (addr + at_) (laySpan l) :=
        bytesLive_sub hlive (by omega) (by simp only [laySpanFields]; omega)
      obtain ⟨mem1, hw1, hblk1, hnext1, hst1, hcont1, hpres1, hmv1⟩ :=
        lay_write_ok hctx l held hchk.1 hlive1 hv
      have hliveRest : bytesLive mem1 addr (laySpanFields rest) :=
        bytesLive_sub (bytesLive_of_contains_eq hlive hcont1) (Nat.le_refl addr) (by simp only [laySpanFields]; omega)
      obtain ⟨mem2, hw2, hblk2, hnext2, hst2, hcont2, hpres2, hmvRest⟩ :=
        lay_writeAll_ok hctx rest held hdisj.2 hchk.2 hliveRest hvs'
      have hdisjMem2 : ∀ i < laySpan l, mem2.bytes[(addr + at_) + i]? = mem1.bytes[(addr + at_) + i]? :=
        fun i hi => lay_writeAll_preserves_disjoint (checkLayFields_noHeld hchk.2) hdisj.1 hw2 i hi
      have hmv1' : MemValOk ctx mem2 (addr + at_) l _ := hmv1.frame hdisjMem2
      refine ⟨mem2, by simp [Lay.writeAll, hw1, hw2], hblk2.trans hblk1, hnext2.trans hnext1,
        hst2.trans hst1, fun b => (hcont2 b).trans (hcont1 b), fun b hr => ?_, .cons hmv1' hmvRest⟩
      simp only [laySpanFields] at hr
      rw [hpres2 b (by omega), hpres1 b (by omega)]
termination_by sizeOf fs
decreasing_by
  · simp_wf; omega
  · simp_wf; omega

theorem lay_writeAll_ok_tagged {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok) (fs : List (Nat × Lay))
    {mem : Memory} (held : Held) {addr : Nat} {ts : List FTy} {vs : List Value}
    (hpast : fieldsPastTag fs = true)
    (hdisj : fieldsDisjoint fs = true)
    (hchk : checkLayFields ctx fs ts = true)
    (hlive : bytesLive mem addr (laySpanFields fs))
    (hvs : HasVals ctx S vs ts) :
    ∃ mem',
      Lay.writeAll mem held addr fs vs = some (mem', held) ∧
      mem'.blocks = mem.blocks ∧
      mem'.next = mem.next ∧
      mem'.statics = mem.statics ∧
      (∀ b, mem'.bytes.contains b = mem.bytes.contains b) ∧
      ((∀ b, (b < addr ∨ addr + laySpanFields fs ≤ b) → mem'.bytes[b]? = mem.bytes[b]?) ∧
       (∀ b, b = addr → mem'.bytes[b]? = mem.bytes[b]?)) ∧
      MemValOkFields ctx mem' addr fs ts := by
  match fs with
  | [] =>
    cases hvs with
    | nil => exact ⟨mem, by simp [Lay.writeAll], rfl, rfl, rfl, fun _ => rfl, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, .nil⟩
    | cons _ _ => simp [checkLayFields] at hchk
  | (at_, l) :: rest =>
    cases hvs with
    | nil => simp [checkLayFields] at hchk
    | cons hv hvs' =>
      simp only [fieldsPastTag, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hpast
      simp only [fieldsDisjoint, Bool.and_eq_true] at hdisj
      simp only [checkLayFields, Bool.and_eq_true] at hchk
      have hlive1 : bytesLive mem (addr + at_) (laySpan l) :=
        bytesLive_sub hlive (by omega) (by simp only [laySpanFields]; omega)
      obtain ⟨mem1, hw1, hblk1, hnext1, hst1, hcont1, hpres1, hmv1⟩ :=
        lay_write_ok hctx l held hchk.1 hlive1 hv
      have hliveRest : bytesLive mem1 addr (laySpanFields rest) :=
        bytesLive_sub (bytesLive_of_contains_eq hlive hcont1) (Nat.le_refl addr) (by simp only [laySpanFields]; omega)
      obtain ⟨mem2, hw2, hblk2, hnext2, hst2, hcont2, hpres2, hmvRest⟩ :=
        lay_writeAll_ok_tagged hctx rest held hpast.2 hdisj.2 hchk.2 hliveRest hvs'
      have hdisjMem2 : ∀ i < laySpan l, mem2.bytes[(addr + at_) + i]? = mem1.bytes[(addr + at_) + i]? :=
        fun i hi => lay_writeAll_preserves_disjoint (checkLayFields_noHeld hchk.2) hdisj.1 hw2 i hi
      have hmv1' : MemValOk ctx mem2 (addr + at_) l _ := hmv1.frame hdisjMem2
      refine ⟨mem2, by simp [Lay.writeAll, hw1, hw2], hblk2.trans hblk1, hnext2.trans hnext1,
        hst2.trans hst1, fun b => (hcont2 b).trans (hcont1 b), ⟨fun b hr => ?_, fun b hb => ?_⟩, .cons hmv1' hmvRest⟩
      · simp only [laySpanFields] at hr
        rw [hpres2.1 b (by omega), hpres1 b (by omega)]
      · rw [hpres2.2 b hb, hpres1 b (by rcases hpast.1 with h0 | h1 <;> omega)]
termination_by sizeOf fs
decreasing_by
  · simp_wf; omega
  · simp_wf; omega
end

/-! ## `followLay` field-focus soundness and enclosing-struct write preservation -/

theorem followLay_append {ctx : Ctx} :
    ∀ {p1 p2 : List Nat} {l0 l1 l2 : Lay} {t0 t1 t2 : FTy} {off1 off2 : Nat},
      followLay ctx l0 t0 p1 = some (off1, l1, t1) →
      followLay ctx l1 t1 p2 = some (off2, l2, t2) →
      followLay ctx l0 t0 (p1 ++ p2) = some (off1 + off2, l2, t2)
  | [], p2, l0, l1, l2, t0, t1, t2, off1, off2, h1, h2 => by
    simp only [followLay, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl, rfl⟩
    simpa using h2
  | i :: rest, p2, l0, l1, l2, t0, t1, t2, off1, off2, h1, h2 => by
    cases l0 with
    | fields tag fs =>
      cases t0 with
      | data id =>
        simp only [List.cons_append, followLay] at h1 ⊢
        cases hd : ctx.data? id with
        | none => simp [hd] at h1
        | some d =>
          simp only [hd] at h1 ⊢
          cases hcs : d.ctors with
          | nil => simp [hcs] at h1
          | cons c csRest =>
            cases csRest with
            | cons _ _ => simp [hcs] at h1
            | nil =>
              simp only [hcs] at h1 ⊢
              split at h1
              · next htag =>
                simp only [htag, ↓reduceIte]
                cases hfs : fs[i]? with
                | none => simp [hfs] at h1
                | some flp =>
                  rcases flp with ⟨at_, fl⟩
                  cases hft : c.fields[i]? with
                  | none => simp [hfs, hft] at h1
                  | some ft =>
                    simp only [hfs, hft, Option.map_eq_some_iff] at h1 ⊢
                    rcases h1 with ⟨⟨off', l1', t1'⟩, hfol, heq⟩
                    simp only [Prod.mk.injEq] at heq
                    rcases heq with ⟨rfl, rfl, rfl⟩
                    have hrec := followLay_append hfol h2
                    exact ⟨(off' + off2, l2, t2), hrec, by simp [Nat.add_assoc]⟩
              · cases h1
      | int | unit | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [followLay] at h1
    | int _ _ | tagged _ | addr | pointer | boxed _ | callable | held | nothing =>
      simp [followLay] at h1

theorem checkLayFields_getElem? {ctx : Ctx} :
    ∀ {fs : List (Nat × Lay)} {ts : List FTy} {i at_ : Nat} {fl : Lay} {ft : FTy},
      checkLayFields ctx fs ts = true →
      fs[i]? = some (at_, fl) →
      ts[i]? = some ft →
      checkLay ctx fl ft = true
  | [], _, _, _, _, _, _, hfs, _ => by simp at hfs
  | (_, _) :: _, [], _, _, _, _, hchk, _, _ => by simp [checkLayFields] at hchk
  | (_, l) :: fs, t :: ts, 0, at_, fl, ft, hchk, hfs, hts => by
    simp only [checkLayFields, Bool.and_eq_true] at hchk
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hfs hts
    rcases hfs with ⟨_, rfl⟩; subst hts
    exact hchk.1
  | (_, _) :: fs, _ :: ts, i + 1, at_, fl, ft, hchk, hfs, hts => by
    simp only [checkLayFields, Bool.and_eq_true] at hchk
    simp only [List.getElem?_cons_succ] at hfs hts
    exact checkLayFields_getElem? hchk.2 hfs hts

theorem followLay_checkLay {ctx : Ctx} :
    ∀ {fpath : List Nat} {l0 lay : Lay} {t0 t : FTy} {off : Nat},
      checkLay ctx l0 t0 = true →
      followLay ctx l0 t0 fpath = some (off, lay, t) →
      checkLay ctx lay t = true ∧ off + laySpan lay ≤ laySpan l0
  | [], l0, lay, t0, t, off, hchk, hfol => by
    simp only [followLay, Option.some.injEq, Prod.mk.injEq] at hfol
    rcases hfol with ⟨rfl, rfl, rfl⟩
    exact ⟨hchk, by omega⟩
  | i :: rest, l0, lay, t0, t, off, hchk, hfol => by
    cases l0 with
    | fields tag fs =>
      cases t0 with
      | data id =>
        simp only [followLay] at hfol
        cases hd : ctx.data? id with
        | none => simp [hd] at hfol
        | some d =>
          simp only [hd] at hfol
          cases hcs : d.ctors with
          | nil => simp [hcs] at hfol
          | cons c csRest =>
            cases csRest with
            | cons _ _ => simp [hcs] at hfol
            | nil =>
              simp only [hcs] at hfol
              split at hfol
              · next htag =>
                cases hfs : fs[i]? with
                | none => simp [hfs] at hfol
                | some flp =>
                  rcases flp with ⟨at_, fl⟩
                  cases hft : c.fields[i]? with
                  | none => simp [hfs, hft] at hfol
                  | some ft =>
                    simp only [hfs, hft, Option.map_eq_some_iff] at hfol
                    rcases hfol with ⟨⟨off', l', t'⟩, hfol', heq⟩
                    simp only [Prod.mk.injEq] at heq
                    rcases heq with ⟨rfl, rfl, rfl⟩
                    simp only [checkLay, hd, hcs, Bool.and_eq_true] at hchk
                    have hflChk := checkLayFields_getElem? hchk.2 hfs hft
                    have ⟨hlChk, hle⟩ := followLay_checkLay hflChk hfol'
                    have hmem : (at_, fl) ∈ fs := List.mem_of_getElem? hfs
                    have hsp := laySpanFields_le_of_mem hmem
                    exact ⟨hlChk, by simp only [laySpan]; omega⟩
              · cases hfol
      | int | unit | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [followLay] at hfol
    | int _ _ | tagged _ | addr | pointer | boxed _ | callable | held | nothing =>
      simp [followLay] at hfol

theorem MemValOkFields.getElem? {ctx : Ctx} {mem : Memory} {addr : Nat} :
    ∀ {fs : List (Nat × Lay)} {ts : List FTy} {i at_ : Nat} {fl : Lay} {ft : FTy},
      MemValOkFields ctx mem addr fs ts →
      fs[i]? = some (at_, fl) →
      ts[i]? = some ft →
      MemValOk ctx mem (addr + at_) fl ft
  | [], _, _, _, _, _, _, hfs, _ => by simp at hfs
  | (_, _) :: _, _ :: _, 0, _, _, _, .cons h1 _, hfs, hts => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hfs hts
    rcases hfs with ⟨rfl, rfl⟩; subst hts; exact h1
  | (_, _) :: _, _ :: _, i + 1, _, _, _, .cons _ hrest, hfs, hts => by
    simp only [List.getElem?_cons_succ] at hfs hts
    exact hrest.getElem? hfs hts

theorem followLay_memValOk {ctx : Ctx} {mem : Memory} :
    ∀ {fpath : List Nat} {base off : Nat} {l0 lay : Lay} {t0 t : FTy},
      MemValOk ctx mem base l0 t0 →
      followLay ctx l0 t0 fpath = some (off, lay, t) →
      MemValOk ctx mem (base + off) lay t
  | [], base, off, l0, lay, t0, t, hmv, hfol => by
    simp only [followLay, Option.some.injEq, Prod.mk.injEq] at hfol
    rcases hfol with ⟨rfl, rfl, rfl⟩
    simpa using hmv
  | i :: rest, base, off, l0, lay, t0, t, hmv, hfol => by
    cases l0 with
    | fields tag fs =>
      cases t0 with
      | data id =>
        simp only [followLay] at hfol
        cases hd : ctx.data? id with
        | none => simp [hd] at hfol
        | some d =>
          simp only [hd] at hfol
          cases hcs : d.ctors with
          | nil => simp [hcs] at hfol
          | cons c csRest =>
            cases csRest with
            | cons _ _ => simp [hcs] at hfol
            | nil =>
              simp only [hcs] at hfol
              split at hfol
              · next htag =>
                cases hfs : fs[i]? with
                | none => simp [hfs] at hfol
                | some flp =>
                  rcases flp with ⟨at_, fl⟩
                  cases hft : c.fields[i]? with
                  | none => simp [hfs, hft] at hfol
                  | some ft =>
                    simp only [hfs, hft, Option.map_eq_some_iff] at hfol
                    rcases hfol with ⟨⟨off', l', t'⟩, hfol', heq⟩
                    simp only [Prod.mk.injEq] at heq
                    rcases heq with ⟨rfl, rfl, rfl⟩
                    cases hmv with
                    | fields hd' hcs' _ hmvFs =>
                      rw [hd] at hd'; cases hd'
                      rw [hcs] at hcs'; cases hcs'
                      have hmvI := hmvFs.getElem? hfs hft
                      have hrec := followLay_memValOk hmvI hfol'
                      simpa [Nat.add_assoc] using hrec
              · cases hfol
      | int | unit | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [followLay] at hfol
    | int _ _ | tagged _ | addr | pointer | boxed _ | callable | held | nothing =>
      simp [followLay] at hfol

private theorem memValOkFields_frame_disjoint {ctx : Ctx} {m1 m2 : Memory} {addr o1 s1 : Nat} :
    ∀ {fs : List (Nat × Lay)} {ts : List FTy},
      fieldDisjointFrom o1 s1 fs = true →
      MemValOkFields ctx m1 addr fs ts →
      (∀ b, (b < addr + o1 ∨ addr + o1 + s1 ≤ b) → m2.bytes[b]? = m1.bytes[b]?) →
      MemValOkFields ctx m2 addr fs ts
  | [], [], _, .nil, _ => .nil
  | (at_, l) :: rest, t :: ts, hdisj, .cons h1 hrest, hpres => by
    simp only [fieldDisjointFrom, Bool.and_eq_true] at hdisj
    have hrg := rangesDisjoint_iff.mp hdisj.1
    have h1' : MemValOk ctx m2 (addr + at_) l t :=
      h1.frame fun i hi => by
        apply hpres
        rcases hrg with hs1 | hs2 | hlt | hgt <;> omega
    exact .cons h1' (memValOkFields_frame_disjoint hdisj.2 hrest hpres)

private theorem memValOkFields_update_at {ctx : Ctx} {m1 m2 : Memory} {addr : Nat} :
    ∀ {fs : List (Nat × Lay)} {ts : List FTy} {i at_ : Nat} {fl : Lay} {ft : FTy}
      {off subSpan : Nat},
      fieldsDisjoint fs = true →
      MemValOkFields ctx m1 addr fs ts →
      fs[i]? = some (at_, fl) →
      ts[i]? = some ft →
      off + subSpan ≤ laySpan fl →
      (∀ b, (b < addr + at_ + off ∨ addr + at_ + off + subSpan ≤ b) → m2.bytes[b]? = m1.bytes[b]?) →
      MemValOk ctx m2 (addr + at_) fl ft →
      MemValOkFields ctx m2 addr fs ts
  | [], _, _, _, _, _, _, _, _, _, hfs, _, _, _, _ => by simp at hfs
  | (o0, l0) :: rest, t0 :: ts, 0, at_, fl, ft, off, subSpan, hdisj, .cons _ hrest, hfs, hts, hsub, hpres, hnew => by
    simp only [fieldsDisjoint, Bool.and_eq_true] at hdisj
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hfs hts
    rcases hfs with ⟨rfl, rfl⟩; subst hts
    have hrest' : MemValOkFields ctx m2 addr rest ts :=
      memValOkFields_frame_disjoint hdisj.1 hrest (fun b hb => hpres b (by omega))
    exact .cons hnew hrest'
  | (o0, l0) :: rest, t0 :: ts, i + 1, at_, fl, ft, off, subSpan, hdisj, .cons h0 hrest, hfs, hts, hsub, hpres, hnew => by
    simp only [fieldsDisjoint, Bool.and_eq_true] at hdisj
    simp only [List.getElem?_cons_succ] at hfs hts
    have hmem : (at_, fl) ∈ rest := List.mem_of_getElem? hfs
    have hrg := fieldDisjointFrom_forall hdisj.1 at_ fl hmem
    have h0' : MemValOk ctx m2 (addr + o0) l0 t0 :=
      h0.frame fun k hk => by
        apply hpres
        rcases hrg with hs1 | hs2 | hlt | hgt <;> omega
    exact .cons h0' (memValOkFields_update_at hdisj.2 hrest hfs hts hsub hpres hnew)

theorem followLay_write_preserves {ctx : Ctx} {m1 m2 : Memory} :
    ∀ {fpath : List Nat} {base off : Nat} {l0 lay : Lay} {t0 t : FTy},
      checkLay ctx l0 t0 = true →
      MemValOk ctx m1 base l0 t0 →
      followLay ctx l0 t0 fpath = some (off, lay, t) →
      (∀ b, (b < base + off ∨ base + off + laySpan lay ≤ b) → m2.bytes[b]? = m1.bytes[b]?) →
      MemValOk ctx m2 (base + off) lay t →
      MemValOk ctx m2 base l0 t0
  | [], base, off, l0, lay, t0, t, _, _, hfol, _, hnew => by
    simp only [followLay, Option.some.injEq, Prod.mk.injEq] at hfol
    rcases hfol with ⟨rfl, rfl, rfl⟩
    simpa using hnew
  | i :: rest, base, off, l0, lay, t0, t, hchk, hmv, hfol, hpres, hnew => by
    cases l0 with
    | fields tag fs =>
      cases t0 with
      | data id =>
        simp only [followLay] at hfol
        cases hd : ctx.data? id with
        | none => simp [hd] at hfol
        | some d =>
          simp only [hd] at hfol
          cases hcs : d.ctors with
          | nil => simp [hcs] at hfol
          | cons c csRest =>
            cases csRest with
            | cons _ _ => simp [hcs] at hfol
            | nil =>
              simp only [hcs] at hfol
              split at hfol
              · next htag =>
                cases hfs : fs[i]? with
                | none => simp [hfs] at hfol
                | some flp =>
                  rcases flp with ⟨at_, fl⟩
                  cases hft : c.fields[i]? with
                  | none => simp [hfs, hft] at hfol
                  | some ft =>
                    simp only [hfs, hft, Option.map_eq_some_iff] at hfol
                    rcases hfol with ⟨⟨off', l', t'⟩, hfol', heq⟩
                    simp only [Prod.mk.injEq] at heq
                    rcases heq with ⟨rfl, rfl, rfl⟩
                    simp only [checkLay, hd, hcs, Bool.and_eq_true, beq_iff_eq] at hchk
                    rcases hchk with ⟨⟨hctag, hdisj⟩, hfsChk⟩
                    have hflChk := checkLayFields_getElem? hfsChk hfs hft
                    have ⟨_, hsubSpan⟩ := followLay_checkLay hflChk hfol'
                    cases hmv with
                    | fields hd' hcs' htag' hmvFs =>
                      rw [hd] at hd'; cases hd'
                      rw [hcs] at hcs'; cases hcs'
                      have hmvI := hmvFs.getElem? hfs hft
                      have hpres' : ∀ b, (b < (base + at_) + off' ∨ (base + at_) + off' + laySpan l' ≤ b) →
                          m2.bytes[b]? = m1.bytes[b]? :=
                        fun b hb => hpres b (by omega)
                      have hnew' : MemValOk ctx m2 ((base + at_) + off') l' t' := by
                        simpa [Nat.add_assoc] using hnew
                      have hmvINew : MemValOk ctx m2 (base + at_) fl ft :=
                        followLay_write_preserves hflChk hmvI hfol' hpres' hnew'
                      exact .fields hd hcs htag'
                        (memValOkFields_update_at hdisj hmvFs hfs hft hsubSpan hpres' hmvINew)
              · cases hfol
      | int | unit | fn _ _ _ _ _ | ref _ _ _ | refL _ _ _ _ | label _ _ | never => simp [followLay] at hfol
    | int _ _ | tagged _ | addr | pointer | boxed _ | callable | held | nothing =>
      simp [followLay] at hfol

/-! ## Byte-touching predicate (`layHasBytes`) & dead-memory lemmas -/

mutual
/-- Does a pure-byte layout read/write at least one byte in memory? -/
def layHasBytes : Lay → Bool
  | .int n _ => decide (0 < n)
  | .fields _ fs => layHasBytesFields fs
  | .tagged _ => true
  | .addr | .pointer | .boxed _ | .callable | .held | .nothing => false
termination_by l => sizeOf l

def layHasBytesFields : List (Nat × Lay) → Bool
  | [] => false
  | (_, l) :: rest => layHasBytes l || layHasBytesFields rest
termination_by fs => sizeOf fs
end

mutual
theorem layHasBytes_span_pos : ∀ (l : Lay), layHasBytes l = true → 0 < laySpan l
  | .int n _, h => by simpa [layHasBytes, laySpan] using h
  | .fields _ fs, h => layHasBytesFields_span_pos fs (by simpa [layHasBytes] using h)
  | .tagged cs, _ => Nat.lt_of_lt_of_le (by omega) (laySpanTagged_ge_one cs)
  | .addr, h | .pointer, h | .boxed _, h | .callable, h | .held, h | .nothing, h => by simp [layHasBytes] at h
termination_by l => sizeOf l

theorem layHasBytesFields_span_pos :
    ∀ (fs : List (Nat × Lay)), layHasBytesFields fs = true → 0 < laySpanFields fs
  | [], h => by simp [layHasBytesFields] at h
  | (at_, l) :: rest, h => by
    simp only [layHasBytesFields, Bool.or_eq_true] at h
    simp only [laySpanFields]
    rcases h with h1 | h2
    · have := layHasBytes_span_pos l h1; omega
    · have := layHasBytesFields_span_pos rest h2; omega
termination_by fs => sizeOf fs
end

mutual
/-- Any `checkLay`-valid layout with `layHasBytes l = false` satisfies `MemValOk` on ANY memory. -/
theorem memValOk_of_layHasBytes_false {ctx : Ctx} {mem : Memory} {addr : Nat} :
    ∀ {l : Lay} {t : FTy},
      checkLay ctx l t = true → layHasBytes l = false → MemValOk ctx mem addr l t
  | .int n s, t, hchk, hhb => by
    cases t with
    | int =>
      simp only [layHasBytes, decide_eq_false_iff_not] at hhb
      have hn : n = 0 := by omega
      subst hn
      exact .int (by intro i hi; omega)
    | _ => simp [checkLay] at hchk
  | .fields tag fs, t, hchk, hhb => by
    cases t with
    | unit =>
      simp only [checkLay, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      exact .unit
    | data id =>
      simp only [checkLay] at hchk
      cases hd : ctx.data? id with
      | none => simp [hd] at hchk
      | some d =>
        simp only [hd] at hchk
        cases hcs : d.ctors with
        | nil => simp [hcs] at hchk
        | cons c rest =>
          cases rest with
          | cons _ _ => simp [hcs] at hchk
          | nil =>
            simp only [hcs, Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨htag, _⟩, hfs⟩
            exact .fields hd hcs htag (memValOkFields_of_layHasBytes_false hfs (by simpa [layHasBytes] using hhb))
    | _ => simp [checkLay] at hchk
  | .tagged _, _, _, hhb => by simp [layHasBytes] at hhb
  | .addr, _, hchk, _ | .pointer, _, hchk, _ | .boxed _, _, hchk, _ | .callable, _, hchk, _ | .held, _, hchk, _ | .nothing, _, hchk, _ => by simp [checkLay] at hchk
termination_by l _ _ _ => sizeOf l

theorem memValOkFields_of_layHasBytes_false {ctx : Ctx} {mem : Memory} {addr : Nat} :
    ∀ {fs : List (Nat × Lay)} {ts : List FTy},
      checkLayFields ctx fs ts = true → layHasBytesFields fs = false →
      MemValOkFields ctx mem addr fs ts
  | [], [], _, _ => .nil
  | (at_, fl) :: rest, ft :: fts, hchk, hhb => by
    simp only [checkLayFields, Bool.and_eq_true] at hchk
    simp only [layHasBytesFields, Bool.or_eq_false_iff] at hhb
    exact .cons (memValOk_of_layHasBytes_false hchk.1 hhb.1)
      (memValOkFields_of_layHasBytes_false hchk.2 hhb.2)
  | [], _ :: _, hchk, _ => by simp [checkLayFields] at hchk
  | _ :: _, [], hchk, _ => by simp [checkLayFields] at hchk
termination_by fs _ _ _ => sizeOf fs
end

mutual
/-- Writing a well-typed value to a layout with `layHasBytes l = false` always succeeds
    without modifying `mem` or `held`. -/
theorem lay_write_of_layHasBytes_false {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok)
    (l : Lay) {mem : Memory} (held : Held) {addr : Nat} {v : Value} {t : FTy}
    (hchk : checkLay ctx l t = true) (hv : HasVal ctx S v t) (hhb : layHasBytes l = false) :
    l.write mem held addr v = some (mem, held) := by
  match l with
  | .int n _ =>
    cases t with
    | int =>
      cases hv with
      | int x =>
        simp only [layHasBytes, decide_eq_false_iff_not] at hhb
        have hn : n = 0 := by omega
        subst hn
        cases mem
        simp [Lay.write, Memory.write]
    | _ => simp [checkLay] at hchk
  | .fields tag fs =>
    cases t with
    | unit =>
      cases hv with
      | unit =>
        simp only [checkLay, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hchk
        rcases hchk with ⟨rfl, rfl⟩
        simp [Lay.write, Lay.writeAll]
    | data id =>
      simp only [checkLay] at hchk
      cases hd : ctx.data? id with
      | none => simp [hd] at hchk
      | some d =>
        simp only [hd] at hchk
        cases hcs : d.ctors with
        | nil => simp [hcs] at hchk
        | cons c rest =>
          cases rest with
          | cons _ _ => simp [hcs] at hchk
          | nil =>
            simp only [hcs, Bool.and_eq_true, beq_iff_eq] at hchk
            cases hv with
            | data hctor hvs =>
              obtain ⟨d', hd', hmem⟩ := hctx.ctorByTag_sound _ _ _ hctor
              rw [hd] at hd'; cases hd'
              rw [hcs, List.mem_singleton] at hmem
              cases hmem
              simp only [Lay.write]
              exact lay_writeAll_of_layHasBytes_false hctx fs held hchk.2 hvs (by simpa [layHasBytes] using hhb)
    | _ => simp [checkLay] at hchk
  | .tagged _ => simp [layHasBytes] at hhb
  | .addr | .pointer | .boxed _ | .callable | .held | .nothing => simp [checkLay] at hchk
termination_by sizeOf l

theorem lay_writeAll_of_layHasBytes_false {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok)
    (fs : List (Nat × Lay)) {mem : Memory} (held : Held)
    {addr : Nat} {vs : List Value} {ts : List FTy}
    (hchk : checkLayFields ctx fs ts = true) (hvs : HasVals ctx S vs ts)
    (hhb : layHasBytesFields fs = false) :
    Lay.writeAll mem held addr fs vs = some (mem, held) := by
  match fs, vs, ts, hvs with
  | [], [], [], .nil => simp [Lay.writeAll]
  | (at_, fl) :: rest, v :: vs', ft :: fts, .cons hv hvs' =>
    simp only [checkLayFields, Bool.and_eq_true] at hchk
    simp only [layHasBytesFields, Bool.or_eq_false_iff] at hhb
    simp only [Lay.writeAll]
    rw [lay_write_of_layHasBytes_false hctx fl held hchk.1 hv hhb.1]
    exact lay_writeAll_of_layHasBytes_false hctx rest held hchk.2 hvs' hhb.2
  | [], _ :: _, _, .cons _ _ => simp [checkLayFields] at hchk
  | _ :: _, [], [], .nil => simp [checkLayFields] at hchk
termination_by sizeOf fs
end

private theorem read_foldr_none_of_dead {bytes : Std.HashMap Nat UInt8} {addr : Nat} :
    ∀ (xs : List Nat) (k : Nat), k ∈ xs → bytes.contains (addr + k) = false →
      xs.foldr (fun i acc => do
        let rest ← acc
        let b ← bytes[addr + i]?
        pure (b.toNat + 256 * rest)) (some 0) = none
  | [], _, h, _ => nomatch h
  | i :: rest, k, hmem, hdead => by
    simp only [List.foldr_cons]
    cases hmem with
    | head =>
      cases hacc : rest.foldr (fun i acc => do
        let r ← acc
        let b ← bytes[addr + i]?
        pure (b.toNat + 256 * r)) (some 0) with
      | none => rfl
      | some r =>
        have hnot : addr + i ∉ bytes := fun hm => by
          have := Std.HashMap.mem_iff_contains.mp hm; rw [hdead] at this; cases this
        simp [Std.HashMap.getElem?_eq_none hnot]
    | tail _ hmem' =>
      rw [read_foldr_none_of_dead rest k hmem' hdead]
      rfl

theorem Memory.read_none_of_dead {mem : Memory} {addr n : Nat}
    (hn : 0 < n) (hdead : mem.bytes.contains addr = false) :
    mem.read addr n = none := by
  simpa [Memory.read, Nat.add_zero] using
    read_foldr_none_of_dead (bytes := mem.bytes) (addr := addr) (List.range n) 0
      (List.mem_range.mpr hn) (by simpa using hdead)

private theorem write_foldlM_none_of_dead {addr : Nat} :
    ∀ (xs : List Nat) (bytes : Std.HashMap Nat UInt8) (v k : Nat),
      k ∈ xs → bytes.contains (addr + k) = false →
      xs.foldlM (fun ((bs, rest) : Std.HashMap Nat UInt8 × Nat) i =>
        if bs.contains (addr + i) then some (bs.insert (addr + i) rest.toUInt8, rest / 256)
        else none) (bytes, v) = none
  | [], _, _, _, h, _ => nomatch h
  | i :: rest, bytes, v, k, hmem, hdead => by
    simp only [List.foldlM_cons]
    cases hc : bytes.contains (addr + i) with
    | false => rfl
    | true =>
      have hne : addr + i ≠ addr + k := by
        intro heq; rw [heq] at hc; rw [hdead] at hc; cases hc
      have hmem' : k ∈ rest := by
        cases hmem with
        | head => exact absurd rfl hne
        | tail _ hm => exact hm
      have hdead' : (bytes.insert (addr + i) v.toUInt8).contains (addr + k) = false := by
        simp [Std.HashMap.contains_insert, beq_eq_false_iff_ne.mpr hne, hdead]
      exact write_foldlM_none_of_dead rest (bytes.insert (addr + i) v.toUInt8) (v / 256) k hmem' hdead'

theorem Memory.write_none_of_dead {mem : Memory} {addr n v : Nat}
    (hn : 0 < n) (hdead : mem.bytes.contains addr = false) :
    mem.write addr n v = none := by
  cases mem with | mk bytes blocks next statics =>
  simp only [Memory.write]
  rw [write_foldlM_none_of_dead (addr := addr) (List.range n) bytes v 0
    (List.mem_range.mpr hn) (by simpa using hdead)]
  rfl

mutual

/-- Reading a pure-byte layout with `layHasBytes l = true` from a dead memory range returns `none`. -/
theorem lay_read_none_of_bytesDead {ctx : Ctx} (l : Lay) {mem : Memory} (held : Held)
    {addr : Nat} {t : FTy}
    (hchk : checkLay ctx l t = true) (hhb : layHasBytes l = true)
    (hdead : ∀ k, addr ≤ k → k < addr + laySpan l → mem.bytes.contains k = false) :
    l.read mem held addr = none := by
  match l with
  | .int n _ =>
    have hpos : 0 < n := by simpa [layHasBytes] using hhb
    have hr := Memory.read_none_of_dead (mem := mem) (addr := addr) hpos
      (hdead addr (Nat.le_refl _) (by simp only [laySpan]; omega))
    simp [Lay.read, hr]
  | .fields _ fs =>
    have hfsChk : ∃ ts, checkLayFields ctx fs ts = true := by
      cases t with
      | unit =>
        simp only [checkLay, Bool.and_eq_true, List.isEmpty_iff] at hchk
        rw [hchk.2] at hhb; simp [layHasBytes, layHasBytesFields] at hhb
      | data id =>
        simp only [checkLay] at hchk
        cases hd : ctx.data? id with
        | none => simp [hd] at hchk
        | some d =>
          simp only [hd] at hchk
          cases hcs : d.ctors with
          | nil => simp [hcs] at hchk
          | cons c rest =>
            cases rest with
            | cons _ _ => simp [hcs] at hchk
            | nil =>
              simp only [hcs, Bool.and_eq_true] at hchk
              exact ⟨c.fields, hchk.2⟩
      | _ => simp [checkLay] at hchk
    obtain ⟨ts, hts⟩ := hfsChk
    have hnone := lay_readAll_none_of_bytesDead fs held hts (by simpa [layHasBytes] using hhb) hdead
    simp [Lay.read, hnone]
  | .tagged cs =>
    have hge1 : 1 ≤ laySpan (.tagged cs) := laySpanTagged_ge_one cs
    have hr := Memory.read_none_of_dead (mem := mem) (addr := addr) (n := 1) (by omega)
      (hdead addr (Nat.le_refl _) (by omega))
    simp [Lay.read, hr]
  | .addr | .pointer | .boxed _ | .callable | .held | .nothing => simp [checkLay] at hchk
termination_by sizeOf l

theorem lay_readAll_none_of_bytesDead {ctx : Ctx} (fs : List (Nat × Lay)) {mem : Memory} (held : Held)
    {addr : Nat} {ts : List FTy}
    (hchk : checkLayFields ctx fs ts = true) (hhb : layHasBytesFields fs = true)
    (hdead : ∀ k, addr ≤ k → k < addr + laySpanFields fs → mem.bytes.contains k = false) :
    Lay.readAll mem held addr fs = none := by
  match fs, ts with
  | [], _ => simp [layHasBytesFields] at hhb
  | _ :: _, [] => simp [checkLayFields] at hchk
  | (at_, fl) :: rest, ft :: fts =>
    simp only [checkLayFields, Bool.and_eq_true] at hchk
    simp only [layHasBytesFields, Bool.or_eq_true] at hhb
    simp only [laySpanFields] at hdead
    simp only [Lay.readAll]
    rcases hhb with h1 | h2
    · have hr := lay_read_none_of_bytesDead fl held (addr := addr + at_) hchk.1 h1
        (fun k hlo hhi => hdead k (by omega) (by omega))
      simp [hr]
    · cases hr : fl.read mem held (addr + at_) with
      | none => rfl
      | some _ =>
        have hrest := lay_readAll_none_of_bytesDead rest held hchk.2 h2
          (fun k hlo hhi => hdead k hlo (by omega))
        simp [hrest]
termination_by sizeOf fs

end

mutual

/-- Writing a well-typed value to a pure-byte layout with `layHasBytes l = true` in a dead memory
    range always returns `none`. -/
theorem lay_write_none_of_bytesDead {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok)
    (l : Lay) {mem : Memory} (held : Held) {addr : Nat} {v : Value} {t : FTy}
    (hchk : checkLay ctx l t = true) (hv : HasVal ctx S v t) (hhb : layHasBytes l = true)
    (hdead : ∀ k, addr ≤ k → k < addr + laySpan l → mem.bytes.contains k = false) :
    l.write mem held addr v = none := by
  match l with
  | .int n _ =>
    cases t with
    | int =>
      cases hv with
      | int x =>
        have hpos : 0 < n := by simpa [layHasBytes] using hhb
        have hw := Memory.write_none_of_dead (mem := mem) (addr := addr) (v := bitsOf x n)
          hpos (hdead addr (Nat.le_refl _) (by simp only [laySpan]; omega))
        simp [Lay.write, hw]
    | _ => simp [checkLay] at hchk
  | .fields tag fs =>
    cases t with
    | unit =>
      simp only [checkLay, Bool.and_eq_true, List.isEmpty_iff] at hchk
      rw [hchk.2] at hhb; simp [layHasBytes, layHasBytesFields] at hhb
    | data id =>
      simp only [checkLay] at hchk
      cases hd : ctx.data? id with
      | none => simp [hd] at hchk
      | some d =>
        simp only [hd] at hchk
        cases hcs : d.ctors with
        | nil => simp [hcs] at hchk
        | cons c rest =>
          cases rest with
          | cons _ _ => simp [hcs] at hchk
          | nil =>
            simp only [hcs, Bool.and_eq_true, beq_iff_eq] at hchk
            cases hv with
            | data hctor hvs =>
              obtain ⟨d', hd', hmem⟩ := hctx.ctorByTag_sound _ _ _ hctor
              rw [hd] at hd'; cases hd'
              rw [hcs, List.mem_singleton] at hmem
              cases hmem
              simp only [Lay.write]
              exact lay_writeAll_none_of_bytesDead hctx fs held hchk.2 hvs (by simpa [layHasBytes] using hhb) hdead
    | _ => simp [checkLay] at hchk
  | .tagged cs =>
    cases t with
    | data id =>
      cases hv with
      | data hctor hvs =>
        rename_i vtag vs fts
        simp only [Lay.write]
        split
        · rfl
        · next fs _ =>
          have hge1 : 1 ≤ laySpan (.tagged cs) := laySpanTagged_ge_one cs
          have hw := Memory.write_none_of_dead (mem := mem) (addr := addr) (n := 1)
            (v := (cs.map (·.1)).idxOf vtag) (by omega) (hdead addr (Nat.le_refl _) (by omega))
          simp [hw]
    | _ => simp [checkLay] at hchk
  | .addr | .pointer | .boxed _ | .callable | .held | .nothing => simp [checkLay] at hchk
termination_by sizeOf l

theorem lay_writeAll_none_of_bytesDead {ctx : Ctx} {S : StoreTy} (hctx : ctx.Ok)
    (fs : List (Nat × Lay)) {mem : Memory} (held : Held)
    {addr : Nat} {vs : List Value} {ts : List FTy}
    (hchk : checkLayFields ctx fs ts = true) (hvs : HasVals ctx S vs ts)
    (hhb : layHasBytesFields fs = true)
    (hdead : ∀ k, addr ≤ k → k < addr + laySpanFields fs → mem.bytes.contains k = false) :
    Lay.writeAll mem held addr fs vs = none := by
  match fs, vs, ts, hvs with
  | [], _, _, _ => simp [layHasBytesFields] at hhb
  | _ :: _, _, [], .nil => simp [checkLayFields] at hchk
  | (at_, fl) :: rest, v :: vs', ft :: fts, .cons hv hvs' =>
    simp only [checkLayFields, Bool.and_eq_true] at hchk
    simp only [layHasBytesFields, Bool.or_eq_true] at hhb
    simp only [laySpanFields] at hdead
    simp only [Lay.writeAll]
    cases hfl : layHasBytes fl with
    | true =>
      have hw := lay_write_none_of_bytesDead hctx fl held (addr := addr + at_) hchk.1 hv hfl
        (fun k hlo hhi => hdead k (by omega) (by omega))
      simp [hw]
    | false =>
      have h2 : layHasBytesFields rest = true := by
        rcases hhb with h1 | h2
        · rw [hfl] at h1; cases h1
        · exact h2
      rw [lay_write_of_layHasBytes_false hctx fl held hchk.1 hv hfl]
      exact lay_writeAll_none_of_bytesDead hctx rest held hchk.2 hvs' h2
        (fun k hlo hhi => hdead k hlo (by omega))
termination_by sizeOf fs

end

end Glorious.Formal