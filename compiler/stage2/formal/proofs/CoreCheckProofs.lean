-- Formal Pure-CIC Soundness Proofs for Live Stage 2 `core_check` Functions
--
-- Imports `Extracted` (auto-extracted directly from `compiler/stage2/formal/core_check.glorious`
-- via `glorious-verify extract`) and proves that whenever the LIVE Glorious compiler
-- `core_check` functions accept an input, the corresponding formal soundness invariants
-- from `Glorious/Formal/Types.lean`, `Check.lean`, `Ownership.lean`, and `Stage2Bridge.lean` hold!
--
-- ZERO `sorry`, ZERO axioms (`propext`-free pure CIC), exportable directly to `.gproof`
-- certificates via `glorious-verify update-certs` and checkable with ZERO Lean!

import Extracted

/-! ## Pure-CIC Arithmetic, Boolean & Discriminator Helpers (Zero Axioms) -/

private theorem bool_false_ne_true : false = true → False :=
  fun h => Eq.rec (motive := fun b _ => Bool.rec True False b) True.intro h

private theorem bool_true_ne_false : true = false → False :=
  fun h => Eq.rec (motive := fun b _ => Bool.rec False True b) True.intro h

private theorem use_dup_ne_linear : UseClass.Dup = UseClass.Linear → False :=
  fun h => Eq.rec (motive := fun u _ => UseClass.rec True False False u) True.intro h

private theorem use_affine_ne_linear : UseClass.Affine = UseClass.Linear → False :=
  fun h => Eq.rec (motive := fun u _ => UseClass.rec False True False u) True.intro h

private theorem use_affine_ne_dup : UseClass.Affine = UseClass.Dup → False :=
  fun h => Eq.rec (motive := fun u _ => UseClass.rec False True False u) True.intro h

private theorem use_linear_ne_dup : UseClass.Linear = UseClass.Dup → False :=
  fun h => Eq.rec (motive := fun u _ => UseClass.rec False False True u) True.intro h

private theorem bool_and_left : ∀ a b : Bool, Bool.and a b = true → a = true := by
  intro a b h
  cases a with
  | false => exact False.elim (bool_false_ne_true h)
  | true => rfl

private theorem bool_and_right : ∀ a b : Bool, Bool.and a b = true → b = true := by
  intro a b h
  cases a with
  | false => exact False.elim (bool_false_ne_true h)
  | true => exact h

private theorem bool_not_eq_true : ∀ a : Bool, Bool.not a = true → a = false := by
  intro a h
  cases a with
  | false => rfl
  | true => exact False.elim (bool_false_ne_true h)

private theorem blt_eq_true_imp_lt : ∀ a b : Nat, Nat.blt a b = true → a < b :=
  fun _ _ h => Nat.le_of_ble_eq_true h

private theorem not_blt_imp_le : ∀ a b : Nat, Bool.not (Nat.blt b a) = true → a ≤ b := by
  intro a b h
  cases hlt : Nat.blt b a with
  | true =>
    rw [hlt] at h
    exact False.elim (bool_false_ne_true h)
  | false =>
    have hble : Nat.ble (Nat.succ b) a = false := hlt
    exact Nat.le_of_not_lt fun hgt => by
      have h1 : Nat.ble (Nat.succ b) a = true := Nat.ble_eq_true_of_le hgt
      rw [h1] at hble
      exact bool_true_ne_false hble

private theorem beq_eq_true_imp_eq : ∀ a b : Nat, Nat.beq a b = true → a = b :=
  fun _ _ h => Nat.eq_of_beq_eq_true h

private theorem nat_beq_refl_pure : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl_pure n

private theorem not_beq_eq_true_imp_ne : ∀ a b : Nat, Bool.not (Nat.beq a b) = true → a ≠ b := by
  intro a b h hab
  have hfalse : Nat.beq a b = false := bool_not_eq_true _ h
  subst hab
  have htrue : Nat.beq a a = true := nat_beq_refl_pure a
  rw [htrue] at hfalse
  exact bool_true_ne_false hfalse

private theorem add_le_of_le_sub_pure : ∀ a b c : Nat, a ≤ c → b ≤ c - a → a + b ≤ c := by
  intro a
  induction a with
  | zero =>
    intro b c _ h2
    rw [Nat.zero_add]
    exact h2
  | succ k ih =>
    intro b c h1 h2
    cases c with
    | zero => cases h1
    | succ m =>
      have hk : k ≤ m := Nat.le_of_succ_le_succ h1
      have hsub : (m + 1) - (k + 1) = m - k := Nat.succ_sub_succ_eq_sub m k
      rw [hsub] at h2
      have hrec : k + b ≤ m := ih b m hk h2
      rw [Nat.succ_add]
      exact Nat.succ_le_succ hrec

private theorem add_lt_of_lt_and_add_le : ∀ s i len limit : Nat,
    i < len → s + len ≤ limit → s + i < limit := by
  intro s i len limit hi hle
  have h1 : s + i < s + len := Nat.add_lt_add_left hi s
  exact Nat.lt_of_lt_of_le h1 hle

/-! ## 1. Quantitative Ownership / Use-Class Lattice Soundness (`Types.lean` §7.1) -/

/-- Soundness of live `use_may_copy`: only `UseClass.Dup` may be copied, and every
    copyable class is also droppable (`mayCopy_implies_mayDrop`). -/
theorem use_may_copy_sound :
    ∀ u : UseClass, use_may_copy u = true → u = UseClass.Dup ∧ use_may_drop u = true := by
  intro u h
  cases u with
  | Dup => exact ⟨rfl, rfl⟩
  | Affine => exact False.elim (bool_false_ne_true h)
  | Linear => exact False.elim (bool_false_ne_true h)

/-- Soundness of live `use_may_drop`: `UseClass.Linear` can never be discarded (`MayDiscard`). -/
theorem use_may_drop_sound :
    ∀ u : UseClass, use_may_drop u = true → u ≠ UseClass.Linear := by
  intro u h hlin
  subst hlin
  exact bool_false_ne_true h

/-- Soundness of live `use_must_use`: exact equivalence with `Linear` and non-droppability. -/
theorem use_must_use_sound :
    ∀ u : UseClass,
      (use_must_use u = true → u = UseClass.Linear ∧ use_may_drop u = false) ∧
      (u = UseClass.Linear → use_must_use u = true) := by
  intro u
  cases u with
  | Dup => exact ⟨(fun h => False.elim (bool_false_ne_true h)), (fun h => False.elim (use_dup_ne_linear h))⟩
  | Affine => exact ⟨(fun h => False.elim (bool_false_ne_true h)), (fun h => False.elim (use_affine_ne_linear h))⟩
  | Linear => exact ⟨(fun _ => ⟨rfl, rfl⟩), (fun _ => rfl)⟩

/-- Soundness of live `use_satisfies`: reflexivity, transitivity, and capability
    monotonicity (`satisfies` preserves copyability and droppability). -/
theorem use_satisfies_sound :
    (∀ u : UseClass, use_satisfies u u = true) ∧
    (∀ a b c : UseClass, use_satisfies a b = true → use_satisfies b c = true → use_satisfies a c = true) ∧
    (∀ p req : UseClass, use_satisfies p req = true →
      (use_may_copy req = true → use_may_copy p = true) ∧
      (use_may_drop req = true → use_may_drop p = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u; cases u <;> rfl
  · intro a b c h1 h2
    cases a with
    | Dup => rfl
    | Affine =>
      cases b with
      | Dup => exact False.elim (bool_false_ne_true h1)
      | Affine => cases c with | Dup => exact h2 | Affine => rfl | Linear => rfl
      | Linear => cases c with | Dup => exact h2 | Affine => rfl | Linear => rfl
    | Linear =>
      cases b with
      | Dup => exact False.elim (bool_false_ne_true h1)
      | Affine => exact False.elim (bool_false_ne_true h1)
      | Linear => exact h2
  · intro p req h
    cases p with
    | Dup => exact ⟨(fun _ => rfl), (fun _ => rfl)⟩
    | Affine =>
      cases req with
      | Dup => exact False.elim (bool_false_ne_true h)
      | Affine => exact ⟨(fun hc => False.elim (bool_false_ne_true hc)), (fun _ => rfl)⟩
      | Linear => exact ⟨(fun hc => False.elim (bool_false_ne_true hc)), (fun _ => rfl)⟩
    | Linear =>
      cases req with
      | Dup => exact False.elim (bool_false_ne_true h)
      | Affine => exact False.elim (bool_false_ne_true h)
      | Linear =>
        exact ⟨(fun hc => False.elim (bool_false_ne_true hc)),
               (fun hd => False.elim (bool_false_ne_true hd))⟩

/-- Soundness of live `use_meet`: commutativity, idempotence, and exact aggregate
    copy/drop derivation (`mayDrop_meet`, `mayCopy_meet` from `Types.lean`). -/
theorem use_meet_sound :
    (∀ a b : UseClass, use_meet a b = use_meet b a) ∧
    (∀ a : UseClass, use_meet a a = a) ∧
    (∀ a b : UseClass,
      use_may_drop (use_meet a b) = Bool.and (use_may_drop a) (use_may_drop b) ∧
      use_may_copy (use_meet a b) = Bool.and (use_may_copy a) (use_may_copy b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b; cases a <;> cases b <;> rfl
  · intro a; cases a <;> rfl
  · intro a b; cases a <;> cases b <;> exact ⟨rfl, rfl⟩

/-- Soundness of live `check_use_count` (`Ownership.lean` F3/F7/F8):
    Whenever accepted:
      1. `min_uses ≤ max_uses`
      2. Non-duplicable (`Affine` / `Linear`) values have `max_uses ≤ 1` (never duplicated)
      3. `Linear` values have `min_uses = 1 ∧ max_uses = 1` (never dropped, used exactly once). -/
theorem check_use_count_sound :
    ∀ (u : UseClass) (min_uses max_uses : Nat),
      check_use_count u min_uses max_uses = true →
      min_uses ≤ max_uses ∧
      (use_may_copy u = false → max_uses ≤ 1) ∧
      (use_must_use u = true → min_uses = 1 ∧ max_uses = 1) := by
  intro u min_uses max_uses h
  cases u with
  | Dup =>
    have hle : min_uses ≤ max_uses := not_blt_imp_le min_uses max_uses h
    exact ⟨hle, (fun hc => False.elim (bool_true_ne_false hc)), (fun hm => False.elim (bool_false_ne_true hm))⟩
  | Affine =>
    have h1 : Bool.not (Nat.blt max_uses min_uses) = true := bool_and_left _ _ h
    have h2 : Bool.not (Nat.blt 1 max_uses) = true := bool_and_right _ _ h
    have hle : min_uses ≤ max_uses := not_blt_imp_le min_uses max_uses h1
    have hmax : max_uses ≤ 1 := not_blt_imp_le max_uses 1 h2
    exact ⟨hle, (fun _ => hmax), (fun hm => False.elim (bool_false_ne_true hm))⟩
  | Linear =>
    have h1 : Nat.beq min_uses 1 = true := bool_and_left _ _ h
    have h2 : Nat.beq max_uses 1 = true := bool_and_right _ _ h
    have hmin : min_uses = 1 := beq_eq_true_imp_eq min_uses 1 h1
    have hmax : max_uses = 1 := beq_eq_true_imp_eq max_uses 1 h2
    subst hmin
    subst hmax
    exact ⟨Nat.le_refl 1, (fun _ => Nat.le_refl 1), (fun _ => ⟨rfl, rfl⟩)⟩

/-! ## 2. Scope / Variable-Depth & Arena Span Bounds Soundness -/

/-- Soundness of live `check_span_bounds`: guarantees overflow-free bounds
    `start ≤ limit`, `start + len ≤ limit`, and `∀ i < len, start + i < limit`. -/
theorem check_span_bounds_sound :
    ∀ start len limit : Nat,
      check_span_bounds start len limit = true →
      start ≤ limit ∧ start + len ≤ limit ∧ (∀ i : Nat, i < len → start + i < limit) := by
  intro start len limit h
  have h1 : Bool.not (Nat.blt limit start) = true := bool_and_left _ _ h
  have h2 : Bool.not (Nat.blt (limit - start) len) = true := bool_and_right _ _ h
  have hle1 : start ≤ limit := not_blt_imp_le start limit h1
  have hle2 : len ≤ limit - start := not_blt_imp_le len (limit - start) h2
  have hsum : start + len ≤ limit := add_le_of_le_sub_pure start len limit hle1 hle2
  exact ⟨hle1, hsum, fun i hi => add_lt_of_lt_and_add_le start i len limit hi hsum⟩

/-- Soundness of live `check_var_in_scope`: guarantees local variable index is strictly
    within the lexical environment depth (`var_idx < depth`). -/
theorem check_var_in_scope_sound :
    ∀ var_idx depth : Nat,
      check_var_in_scope var_idx depth = true → var_idx < depth :=
  fun var_idx depth h => blt_eq_true_imp_lt var_idx depth h

/-! ## 3. Type / Layout & Constructor Tag Soundness -/

/-- Soundness of live `check_ctor_and_data_idx`: guarantees constructor tag 0 is strictly
    reserved for `()` (`tag ≠ 0`) and `data_id < data_len` is in bounds. -/
theorem check_ctor_and_data_idx_sound :
    ∀ tag data_id data_len : Nat,
      check_ctor_and_data_idx tag data_id data_len = true →
      tag ≠ 0 ∧ data_id < data_len := by
  intro tag data_id data_len h
  have h1 : Bool.not (Nat.beq tag 0) = true := bool_and_left _ _ h
  have h2 : Nat.blt data_id data_len = true := bool_and_right _ _ h
  exact ⟨not_beq_eq_true_imp_ne tag 0 h1, blt_eq_true_imp_lt data_id data_len h2⟩

/-! ## 4. Effect-Row, One-Shot Resumption & Borrow Soundness (`Ownership.lean`, `Check.lean`) -/

/-- Soundness of live `check_op_resumption_oneshot` (`OneShotUseOk` in `Ownership.lean`):
    Every resumptive effect operation must have a non-duplicable (`Affine` or `Linear`)
    continuation use class — preventing multi-shot continuation duplication (`Fault.contUsed`). -/
theorem check_op_resumption_oneshot_sound :
    ∀ (has_resume : Bool) (res_use : UseClass),
      check_op_resumption_oneshot has_resume res_use = true →
      has_resume = true →
      use_may_copy res_use = false ∧ res_use ≠ UseClass.Dup := by
  intro has_resume res_use h hres
  subst hres
  cases res_use with
  | Dup => exact False.elim (bool_false_ne_true h)
  | Affine => exact ⟨rfl, use_affine_ne_dup⟩
  | Linear => exact ⟨rfl, use_linear_ne_dup⟩

/-- Soundness of live `check_handler_arm_arity`: guarantees every handler op arm captures
    the exact handler environment (`arm_caps = handler_caps`) and expects exact arity
    (`op_params + 1` with resumption continuation `k`, or `op_params` for aborting ops). -/
theorem check_handler_arm_arity_sound :
    ∀ (arm_params op_params : Nat) (has_resume : Bool) (arm_caps handler_caps : Nat),
      check_handler_arm_arity arm_params op_params has_resume arm_caps handler_caps = true →
      arm_caps = handler_caps ∧
      (has_resume = true → arm_params = op_params + 1) ∧
      (has_resume = false → arm_params = op_params) := by
  intro arm_params op_params has_resume arm_caps handler_caps h
  have hcaps : arm_caps = handler_caps := beq_eq_true_imp_eq arm_caps handler_caps (bool_and_left _ _ h)
  have harm : cond has_resume (Nat.beq arm_params (op_params + 1)) (Nat.beq arm_params op_params) = true :=
    bool_and_right _ _ h
  cases has_resume with
  | true =>
    have hp : arm_params = op_params + 1 := beq_eq_true_imp_eq arm_params (op_params + 1) harm
    exact ⟨hcaps, (fun _ => hp), (fun hf => False.elim (bool_true_ne_false hf))⟩
  | false =>
    have hp : arm_params = op_params := beq_eq_true_imp_eq arm_params op_params harm
    exact ⟨hcaps, (fun ht => False.elim (bool_false_ne_true ht)), (fun _ => hp)⟩

/-- Soundness of live `check_lend_borrow_sig` (`Tm::Lend` in `Check.lean` & `Borrows.lean`):
    Guarantees unique-borrow monotonicity (`want_uniq = true → orig_uniq = true`, cannot
    fabricate `&mut` from a shared `&` reference) and exact thunk parameter arity
    (`fn_params = pre_len + 1 + post_len`). -/
theorem check_lend_borrow_sig_sound :
    ∀ (want_uniq orig_uniq : Bool) (fn_params pre_len post_len : Nat),
      check_lend_borrow_sig want_uniq orig_uniq fn_params pre_len post_len = true →
      (want_uniq = true → orig_uniq = true) ∧ fn_params = pre_len + 1 + post_len := by
  intro want_uniq orig_uniq fn_params pre_len post_len h
  have h1 : Bool.or (Bool.not want_uniq) orig_uniq = true := bool_and_left _ _ h
  have h2 : Nat.beq fn_params ((pre_len + 1) + post_len) = true := bool_and_right _ _ h
  have harity : fn_params = pre_len + 1 + post_len := beq_eq_true_imp_eq _ _ h2
  cases want_uniq with
  | false => exact ⟨(fun ht => False.elim (bool_false_ne_true ht)), harity⟩
  | true =>
    cases orig_uniq with
    | false => exact False.elim (bool_false_ne_true h1)
    | true => exact ⟨(fun _ => rfl), harity⟩

/-! ## 5. Closure-Capture & Drop-Destructor Soundness (`Stage2Bridge.lean`: `checkDrops`) -/

/-- Soundness of live `check_closure_drop_sig`: guarantees every closure drop destructor
    takes exactly the closure's captured environment (`drop_params = fn_caps`), captures
    nothing itself (`drop_caps = 0`), and is pure (`drop_effs = 0`). -/
theorem check_closure_drop_sig_sound :
    ∀ fn_caps drop_params drop_caps drop_effs : Nat,
      check_closure_drop_sig fn_caps drop_params drop_caps drop_effs = true →
      drop_params = fn_caps ∧ drop_caps = 0 ∧ drop_effs = 0 := by
  intro fn_caps drop_params drop_caps drop_effs h
  have h12 : Bool.and (Nat.beq drop_params fn_caps) (Nat.beq drop_caps 0) = true := bool_and_left _ _ h
  have h3 : Nat.beq drop_effs 0 = true := bool_and_right _ _ h
  have h1 : Nat.beq drop_params fn_caps = true := bool_and_left _ _ h12
  have h2 : Nat.beq drop_caps 0 = true := bool_and_right _ _ h12
  exact ⟨beq_eq_true_imp_eq _ _ h1, beq_eq_true_imp_eq _ _ h2, beq_eq_true_imp_eq _ _ h3⟩
