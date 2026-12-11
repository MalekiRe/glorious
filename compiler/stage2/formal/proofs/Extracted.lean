-- Auto-extracted from compiler/stage2/formal/core_check.glorious by glorious-verify
-- Source: Stage 2 Core IR (topologically ordered)

inductive IntOp where
  | Add
  | Sub
  | Mul
  | Div
  | Rem
  | Lt
  | Eq
  | And
  | Or
  | Xor
  | Shl
  | Shr
  | Below
  | Wadd
  | Wmul
  deriving DecidableEq, Repr

inductive Prim where
  | Int : IntOp → Nat → Prim
  | Conv : Nat → Nat → Prim
  | FloatAs : Nat → Nat → Nat → Prim
  | F64Add
  | F64Sub
  | F64Mul
  | F64Div
  | F64Lt
  | F64Eq
  | F64OfInt
  | F64ToInt
  | F64Narrow
  | F64Widen
  | F64OfDecimal
  | F64Digits
  | F64Exp10
  | F64Sqrt
  | F64Round
  | Cast : Nat → Bool → Prim
  | Fixed : Nat → Prim
  deriving DecidableEq, Repr

inductive UseClass where
  | Dup
  | Affine
  | Linear
  deriving DecidableEq, Repr

structure Span where
  start : Nat
  len : Nat
  deriving DecidableEq, Repr

def empty_span : Span :=
  Span.mk 0 0

def use_eq (a : UseClass) (b : UseClass) : Bool :=
  match a with
  | UseClass.Dup => (match b with
  | UseClass.Dup => true
  | UseClass.Affine => false
  | UseClass.Linear => false)
  | UseClass.Affine => (match b with
  | UseClass.Dup => false
  | UseClass.Affine => true
  | UseClass.Linear => false)
  | UseClass.Linear => (match b with
  | UseClass.Dup => false
  | UseClass.Affine => false
  | UseClass.Linear => true)

def use_satisfies (p : UseClass) (req : UseClass) : Bool :=
  match p with
  | UseClass.Dup => true
  | UseClass.Affine => (match req with
  | UseClass.Dup => false
  | UseClass.Affine => true
  | UseClass.Linear => true)
  | UseClass.Linear => (match req with
  | UseClass.Dup => false
  | UseClass.Affine => false
  | UseClass.Linear => true)

def use_meet (a : UseClass) (b : UseClass) : UseClass :=
  match a with
  | UseClass.Dup => b
  | UseClass.Affine => (match b with
  | UseClass.Dup => UseClass.Affine
  | UseClass.Affine => UseClass.Affine
  | UseClass.Linear => UseClass.Linear)
  | UseClass.Linear => UseClass.Linear

def use_may_copy (u : UseClass) : Bool :=
  match u with
  | UseClass.Dup => true
  | UseClass.Affine => false
  | UseClass.Linear => false

def use_may_drop (u : UseClass) : Bool :=
  match u with
  | UseClass.Dup => true
  | UseClass.Affine => true
  | UseClass.Linear => false

def use_must_use (u : UseClass) : Bool :=
  match u with
  | UseClass.Dup => false
  | UseClass.Affine => false
  | UseClass.Linear => true

def check_use_count (u : UseClass) (min_uses : Nat) (max_uses : Nat) : Bool :=
  match u with
  | UseClass.Dup => Bool.not (Nat.blt max_uses min_uses)
  | UseClass.Affine => Bool.and (Bool.not (Nat.blt max_uses min_uses)) (Bool.not (Nat.blt 1 max_uses))
  | UseClass.Linear => Bool.and (Nat.beq min_uses 1) (Nat.beq max_uses 1)

def check_span_bounds (start : Nat) (len : Nat) (limit : Nat) : Bool :=
  Bool.and (Bool.not (Nat.blt limit start)) (Bool.not (Nat.blt (limit - start) len))

def check_var_in_scope (var_idx : Nat) (depth : Nat) : Bool :=
  Nat.blt var_idx depth

-- Auto-generated specification from #[verify::requires] / #[verify::ensures] for `check_var_in_scope`
def check_var_in_scope_spec (var_idx : Nat) (depth : Nat) : Prop :=
  (var_idx < depth) → ((check_var_in_scope var_idx depth) = true)

-- Proof obligation signature:
-- theorem check_var_in_scope_correct (var_idx : Nat) (depth : Nat) : check_var_in_scope_spec var_idx depth := ...

def check_ctor_and_data_idx (tag : Nat) (data_id : Nat) (data_len : Nat) : Bool :=
  Bool.and (Bool.not (Nat.beq tag 0)) (Nat.blt data_id data_len)

def check_op_resumption_oneshot (has_resume : Bool) (res_use : UseClass) : Bool :=
  Bool.or (Bool.not has_resume) (Bool.not (use_may_copy res_use))

def check_handler_arm_arity (arm_params : Nat) (op_params : Nat) (has_resume : Bool) (arm_caps : Nat) (handler_caps : Nat) : Bool :=
  Bool.and (Nat.beq arm_caps handler_caps) (cond has_resume (Nat.beq arm_params (op_params + 1)) (Nat.beq arm_params op_params))

def check_lend_borrow_sig (want_uniq : Bool) (orig_uniq : Bool) (fn_params : Nat) (pre_len : Nat) (post_len : Nat) : Bool :=
  Bool.and (Bool.or (Bool.not want_uniq) orig_uniq) (Nat.beq fn_params ((pre_len + 1) + post_len))

def check_closure_drop_sig (fn_caps : Nat) (drop_params : Nat) (drop_caps : Nat) (drop_effs : Nat) : Bool :=
  Bool.and (Bool.and (Nat.beq drop_params fn_caps) (Nat.beq drop_caps 0)) (Nat.beq drop_effs 0)

-- Auto-generated specification from #[verify::requires] / #[verify::ensures] for `check_closure_drop_sig`
def check_closure_drop_sig_spec (fn_caps : Nat) (drop_params : Nat) (drop_caps : Nat) (drop_effs : Nat) : Prop :=
  (drop_params = fn_caps ∧ drop_caps = 0 ∧ drop_effs = 0) → ((check_closure_drop_sig fn_caps drop_params drop_caps drop_effs) = true)

-- Proof obligation signature:
-- theorem check_closure_drop_sig_correct (fn_caps : Nat) (drop_params : Nat) (drop_caps : Nat) (drop_effs : Nat) : check_closure_drop_sig_spec fn_caps drop_params drop_caps drop_effs := ...

def prim_arity (prim : Prim) : (Option Nat) :=
  match prim with
  | Prim.Cast _ _ => Option.some 1
  | Prim.Conv _ _ => Option.some 1
  | Prim.FloatAs _ _ _ => Option.some 1
  | Prim.Fixed _ => Option.none
  | _ => Option.some 2

