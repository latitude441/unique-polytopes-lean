/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.Checker: a checker for exclusion trees with interval steps and linear (envelope) certificates, and its soundness.
SOURCE: a longer proof in words that is not in this repository, "Exclusion certificate" (the arithmetic list and the interval rules). The linear certificates replace most of the splits
of the printed recurrence.
HAND PROOF. All quantities v_i = S val_i are nonnegative reals with relations z = x + y or S z = x y. A state gives l_i <= v_i <= u_i (u_i = 0 means: no upper bound known).
Each interval step is monotonicity of +, -, *, / with outward rounding. A linear certificate adds nonnegative multiples of the four products of the kind
(x - l_x)(y - l_y) >= 0, (u_x - x)(u_y - y) >= 0, (x - l_x)(u_y - y) >= 0, (u_x - x)(y - l_y) >= 0 and of the sum relations; if the upper bound of the resulting linear form over
the box is negative, the box holds no solution. A split covers both halves.
A leaf `cut i` says that the present box is inside the box number i of a list; each box of the list has its own theorem, so the tree is checked in many small kernel evaluations.
FIDELITY. `check_sound`: if `check` returns true, each valuation in the start box that satisfies all relations lies in the target box on the listed inputs. No statement on geometry.
-/

namespace PT4
namespace R19

/-- places in a binary tree -/
inductive P where
  | h : P
  | l (p : P) : P
  | r (p : P) : P

/-- binary trees of pairs of natural numbers -/
inductive T where
  | nil : T
  | nd (a b : Nat) (L R : T) : T

/-- relations: k = 0: z = x + y; k = 1: S z = x y; else no relation -/
inductive RT where
  | nil : RT
  | nd (k : Nat) (z x y : P) (L R : RT) : RT

/-! The functions are written with the recursors, so that the kernel evaluates them with few steps. -/
section
variable {β : Type}
/-- `cond` -/
noncomputable def bc (b : Bool) (x y : β) : β := @Bool.rec (fun _ => β) y x b
/-- evaluate n first -/
noncomputable def force (n : Nat) (k : Nat → β) : β := @Nat.rec (fun _ => β) (k 0) (fun m _ => k (Nat.succ m)) n
theorem force_eq (n : Nat) (k : Nat → β) : force n k = k n := by cases n <;> rfl
@[simp] theorem bc_t (x y : β) : bc true x y = x := rfl
@[simp] theorem bc_f (x y : β) : bc false x y = y := rfl
end

noncomputable def T.get1 (t : T) : P → Nat :=
  @T.rec (fun _ => P → Nat) (fun _ => 0) (fun a _ _ _ iL iR p => @P.rec (fun _ => Nat) a (fun p _ => iL p) (fun p _ => iR p) p) t
noncomputable def T.get2 (t : T) : P → Nat :=
  @T.rec (fun _ => P → Nat) (fun _ => 0) (fun _ b _ _ iL iR p => @P.rec (fun _ => Nat) b (fun p _ => iL p) (fun p _ => iR p) p) t
/-- put v at the place p, and go on with k -/
noncomputable def T.set1 {β : Type} (t : T) : P → Nat → (T → β) → β :=
  @T.rec (fun _ => P → Nat → (T → β) → β) (fun _ _ k => k .nil)
    (fun a b L R iL iR p v k => @P.rec (fun _ => β) (k (.nd v b L R)) (fun p _ => iL p v fun L => k (.nd a b L R)) (fun p _ => iR p v fun R => k (.nd a b L R)) p) t
noncomputable def T.set2 {β : Type} (t : T) : P → Nat → (T → β) → β :=
  @T.rec (fun _ => P → Nat → (T → β) → β) (fun _ _ k => k .nil)
    (fun a b L R iL iR p v k => @P.rec (fun _ => β) (k (.nd a v L R)) (fun p _ => iL p v fun L => k (.nd a b L R)) (fun p _ => iR p v fun R => k (.nd a b L R)) p) t

/-- the box; g is the place of the subtree -/
def T.Ok (v : P → ℝ) : T → (P → P) → Prop
  | .nil, _ => True
  | .nd a b L R, g => ((a : ℝ) ≤ v (g .h) ∧ (b ≠ 0 → v (g .h) ≤ b)) ∧ L.Ok v (fun p => g (.l p)) ∧ R.Ok v (fun p => g (.r p))

theorem T.Ok.lo {v : P → ℝ} (hv : ∀ i, 0 ≤ v i) : ∀ {t : T} {g : P → P} (_ : t.Ok v g) (p : P), (t.get1 p : ℝ) ≤ v (g p)
  | .nil, g, _, p => by show ((0 : Nat) : ℝ) ≤ _; simpa using hv (g p)
  | .nd _ _ _ _, _, h, .h => h.1.1
  | .nd _ _ _ _, _, h, .l p => T.Ok.lo hv h.2.1 p
  | .nd _ _ _ _, _, h, .r p => T.Ok.lo hv h.2.2 p
theorem T.Ok.up {v : P → ℝ} : ∀ {t : T} {g : P → P} (_ : t.Ok v g) (p : P), t.get2 p ≠ 0 → v (g p) ≤ (t.get2 p : ℝ)
  | .nil, _, _, _, h => absurd rfl h
  | .nd _ _ _ _, _, h, .h, hn => h.1.2 hn
  | .nd _ _ _ _, _, h, .l p, hn => T.Ok.up h.2.1 p hn
  | .nd _ _ _ _, _, h, .r p, hn => T.Ok.up h.2.2 p hn
theorem T.Ok.s1 {v : P → ℝ} {β : Type} {C : β → Prop} : ∀ {t : T} {g : P → P} (_ : t.Ok v g) (p : P) (n : Nat) (k : T → β), (n : ℝ) ≤ v (g p) → (∀ t', T.Ok v t' g → C (k t')) → C (t.set1 p n k)
  | .nil, _, _, _, _, _, _, hk => hk _ trivial
  | .nd _ _ _ _, _, h, .h, _, _, hn, hk => hk _ ⟨⟨hn, h.1.2⟩, h.2⟩
  | .nd _ _ _ _, _, h, .l p, n, _, hn, hk => T.Ok.s1 (C := C) h.2.1 p n _ hn fun _ h' => hk _ ⟨h.1, h', h.2.2⟩
  | .nd _ _ _ _, _, h, .r p, n, _, hn, hk => T.Ok.s1 (C := C) h.2.2 p n _ hn fun _ h' => hk _ ⟨h.1, h.2.1, h'⟩
theorem T.Ok.s2 {v : P → ℝ} {β : Type} {C : β → Prop} : ∀ {t : T} {g : P → P} (_ : t.Ok v g) (p : P) (n : Nat) (k : T → β), (n ≠ 0 → v (g p) ≤ (n : ℝ)) → (∀ t', T.Ok v t' g → C (k t')) → C (t.set2 p n k)
  | .nil, _, _, _, _, _, _, hk => hk _ trivial
  | .nd _ _ _ _, _, h, .h, _, _, hn, hk => hk _ ⟨⟨h.1.1, hn⟩, h.2⟩
  | .nd _ _ _ _, _, h, .l p, n, _, hn, hk => T.Ok.s2 (C := C) h.2.1 p n _ hn fun _ h' => hk _ ⟨h.1, h', h.2.2⟩
  | .nd _ _ _ _, _, h, .r p, n, _, hn, hk => T.Ok.s2 (C := C) h.2.2 p n _ hn fun _ h' => hk _ ⟨h.1, h.2.1, h'⟩

/-- one relation -/
def Hr (v : P → ℝ) (S k : Nat) (z x y : P) : Prop := (k = 0 → v z = v x + v y) ∧ (k = 1 → S * v z = v x * v y)
def RT.Ok (v : P → ℝ) (S : Nat) : RT → Prop
  | .nil => True
  | .nd k z x y L R => Hr v S k z x y ∧ L.Ok v S ∧ R.Ok v S

/-- look up the relation with number i (1: here; even: left; odd: right) and hand it to F -/
noncomputable def RT.ap {β : Type} (F : Nat → P → P → P → β) (d : β) (r : RT) : Nat → β :=
  @RT.rec (fun _ => Nat → β) (fun _ => d) (fun k z x y _ _ iL iR i => bc (Nat.beq i 1) (F k z x y)
    (force (Nat.div i 2) fun j => bc (Nat.beq (Nat.mod i 2) 0) (iL j) (iR j))) r

theorem RT.Ok.ap {β : Type} {v : P → ℝ} {S : Nat} {F : Nat → P → P → P → β} {d : β} {C : β → Prop} (hd : C d) (hF : ∀ k z x y, Hr v S k z x y → C (F k z x y)) :
    ∀ {r : RT} (_ : r.Ok v S) (i : Nat), C (r.ap F d i)
  | .nil, _, _ => hd
  | .nd k z x y L R, h, i => by
    show C (bc (Nat.beq i 1) (F k z x y) (force (Nat.div i 2) fun j => bc (Nat.beq (Nat.mod i 2) 0) (L.ap F d j) (R.ap F d j)))
    rw [force_eq]
    cases Nat.beq i 1 with
    | true => exact hF _ _ _ _ h.1
    | false =>
      cases Nat.beq (Nat.mod i 2) 0 with
      | true => exact RT.Ok.ap hd hF h.2.1 _
      | false => exact RT.Ok.ap hd hF h.2.2 _

/-- ceiling of a / b, and 0 if b = 0 or a = 0 -/
def cdiv (a b : Nat) : Nat := Nat.div (Nat.sub (Nat.add a b) 1) b

section steps
variable (S : Nat)
noncomputable def gd (u w : Nat) : Nat := bc (Nat.beq u 0) 0 w

/-- sum relation z = x + y, step kinds 0 .. 5 -/
noncomputable def stS {β : Type} (t : T) (k : T → β) (q : Nat) (z x y : P) : β :=
  bc (Nat.beq q 0) (force (Nat.add (t.get1 x) (t.get1 y)) fun n => t.set1 z n k)
  (bc (Nat.beq q 1) (force (gd (t.get2 x) (gd (t.get2 y) (Nat.add (t.get2 x) (t.get2 y)))) fun n => t.set2 z n k)
  (bc (Nat.beq q 2) (force (gd (t.get2 y) (Nat.sub (t.get1 z) (t.get2 y))) fun n => t.set1 x n k)
  (bc (Nat.beq q 3) (force (Nat.sub (t.get2 z) (t.get1 y)) fun n => t.set2 x n k)
  (bc (Nat.beq q 4) (force (gd (t.get2 x) (Nat.sub (t.get1 z) (t.get2 x))) fun n => t.set1 y n k)
  (force (Nat.sub (t.get2 z) (t.get1 x)) fun n => t.set2 y n k)))))
/-- product relation S z = x y, step kinds 0 .. 5 -/
noncomputable def stP {β : Type} (t : T) (k : T → β) (q : Nat) (z x y : P) : β :=
  bc (Nat.beq q 0) (force (Nat.div (Nat.mul (t.get1 x) (t.get1 y)) S) fun n => t.set1 z n k)
  (bc (Nat.beq q 1) (force (cdiv (Nat.mul (t.get2 x) (t.get2 y)) S) fun n => t.set2 z n k)
  (bc (Nat.beq q 2) (force (Nat.div (Nat.mul S (t.get1 z)) (t.get2 y)) fun n => t.set1 x n k)
  (bc (Nat.beq q 3) (force (cdiv (Nat.mul S (t.get2 z)) (t.get1 y)) fun n => t.set2 x n k)
  (bc (Nat.beq q 4) (force (Nat.div (Nat.mul S (t.get1 z)) (t.get2 x)) fun n => t.set1 y n k)
  (force (cdiv (Nat.mul S (t.get2 z)) (t.get1 x)) fun n => t.set2 y n k)))))

/-- n steps, 16 binary digits each: q + 8 * (number of the relation); then k -/
noncomputable def run {β : Type} (r : RT) (k : T → β) (n : Nat) : Nat → T → β :=
  @Nat.rec (fun _ => Nat → T → β) (fun _ t => k t) (fun _ ih c t => force (Nat.mod c 65536) fun e => force (Nat.div c 65536) fun c' => force (Nat.mod e 8) fun q =>
      r.ap (fun K z x y => bc (Nat.beq K 0) (stS t (ih c') q z x y) (bc (Nat.beq K 1) (stP S t (ih c') q z x y) (ih c' t))) (ih c' t) (Nat.div e 8)) n
end steps

section
variable {v : P → ℝ} {S : Nat}

theorem cdiv_le {a b : Nat} {w : ℝ} (hb : b ≠ 0) (h : w * b ≤ a) : w ≤ (cdiv a b : ℝ) := by
  have hb' : 0 < b := Nat.pos_of_ne_zero hb
  have k : a ≤ cdiv a b * b := by
    show a ≤ (a + b - 1) / b * b
    have := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb'
    have h3 : (a + b - 1) / b * b = b * ((a + b - 1) / b) := Nat.mul_comm _ _
    omega
  have k' : (a : ℝ) ≤ cdiv a b * b := by exact_mod_cast k
  have hb'' : (0 : ℝ) < b := by exact_mod_cast hb'
  exact le_of_mul_le_mul_right (h.trans k') hb''
theorem le_div {a b : Nat} {w : ℝ} (hw : 0 ≤ w) (h : b ≠ 0 → (a : ℝ) ≤ w * b) : ((Nat.div a b : Nat) : ℝ) ≤ w := by
  show ((a / b : Nat) : ℝ) ≤ w
  rcases Nat.eq_zero_or_pos b with e | e
  · subst e; simpa using hw
  · have k : a / b * b ≤ a := Nat.div_mul_le_self a b
    have k' : ((a / b : Nat) : ℝ) * b ≤ a := by exact_mod_cast k
    have hb : (0 : ℝ) < b := by exact_mod_cast e
    exact le_of_mul_le_mul_right (k'.trans (h e.ne')) hb
theorem cdiv0 (b : Nat) : cdiv 0 b = 0 := by
  show (0 + b - 1) / b = 0
  rcases Nat.eq_zero_or_pos b with e | e
  · subst e; rfl
  · exact Nat.div_eq_of_lt (by omega)
theorem cdivz (a : Nat) : cdiv a 0 = 0 := Nat.div_zero _
theorem sub_le_r {a b : Nat} {w : ℝ} (hw : 0 ≤ w) (h : (a : ℝ) - b ≤ w) : ((Nat.sub a b : Nat) : ℝ) ≤ w := by
  show ((a - b : Nat) : ℝ) ≤ w
  rcases Nat.le_total b a with e | e
  · rwa [Nat.cast_sub e]
  · rw [Nat.sub_eq_zero_of_le e]; simpa using hw
theorem sub_ge_r {a b : Nat} (hn : Nat.sub a b ≠ 0) {w : ℝ} (h : w ≤ (a : ℝ) - b) : w ≤ ((Nat.sub a b : Nat) : ℝ) := by
  have e : b ≤ a := by have : a - b ≠ 0 := hn; omega
  show w ≤ ((a - b : Nat) : ℝ)
  rwa [Nat.cast_sub e]
theorem gd_ne {u w : Nat} (h : gd u w ≠ 0) : u ≠ 0 ∧ w ≠ 0 ∧ gd u w = w := by
  unfold gd at *
  cases e : Nat.beq u 0 with
  | true => rw [e] at h; exact absurd rfl h
  | false => rw [e] at h; exact ⟨Nat.ne_of_beq_eq_false e, h, rfl⟩
theorem gd_lo {u w : Nat} {a : ℝ} (ha : 0 ≤ a) (h : u ≠ 0 → (w : ℝ) ≤ a) : ((gd u w : Nat) : ℝ) ≤ a := by
  unfold gd
  cases e : Nat.beq u 0 with
  | true => simpa using ha
  | false => exact h (Nat.ne_of_beq_eq_false e)

theorem stS_ok {β : Type} {C : β → Prop} (hv : ∀ i, 0 ≤ v i) {t : T} (h : t.Ok v id) {k : T → β} (hk : ∀ t', T.Ok v t' id → C (k t')) (q : Nat) (z x y : P) (e : v z = v x + v y) :
    C (stS t k q z x y) := by
  have L := fun i => h.lo hv i
  have U := fun i => h.up i
  simp only [id] at L U
  unfold stS
  simp only [force_eq]
  cases Nat.beq q 0 with
  | true => refine h.s1 z _ k ?_ hk; show ((t.get1 x + t.get1 y : Nat) : ℝ) ≤ v z; push_cast; linarith [L x, L y]
  | false =>
  cases Nat.beq q 1 with
  | true =>
    refine h.s2 z _ k (fun hn => ?_) hk
    obtain ⟨h1, h2, h3⟩ := gd_ne hn
    obtain ⟨h4, h5, h6⟩ := gd_ne h2
    rw [h3, h6]; show v z ≤ ((t.get2 x + t.get2 y : Nat) : ℝ); push_cast; linarith [U x h1, U y h4]
  | false =>
  cases Nat.beq q 2 with
  | true => exact h.s1 x _ k (gd_lo (hv x) fun hn => sub_le_r (hv x) (by show _ ≤ v x; linarith [L z, U y hn])) hk
  | false =>
  cases Nat.beq q 3 with
  | true => exact h.s2 x _ k (fun hn => sub_ge_r hn (by
      have : t.get2 z ≠ 0 := fun h0 => hn (by rw [h0]; exact Nat.zero_sub _)
      show v x ≤ _; linarith [L y, U z this])) hk
  | false =>
  cases Nat.beq q 4 with
  | true => exact h.s1 y _ k (gd_lo (hv y) fun hn => sub_le_r (hv y) (by show _ ≤ v y; linarith [L z, U x hn])) hk
  | false => exact h.s2 y _ k (fun hn => sub_ge_r hn (by
      have : t.get2 z ≠ 0 := fun h0 => hn (by rw [h0]; exact Nat.zero_sub _)
      show v y ≤ _; linarith [L x, U z this])) hk

theorem stP_ok {β : Type} {C : β → Prop} (hS : S ≠ 0) (hv : ∀ i, 0 ≤ v i) {t : T} (h : t.Ok v id) {k : T → β} (hk : ∀ t', T.Ok v t' id → C (k t')) (q : Nat) (z x y : P)
    (e : S * v z = v x * v y) : C (stP S t k q z x y) := by
  have L := fun i => h.lo hv i
  have U := fun i => h.up i
  simp only [id] at L U
  have N : ∀ n : Nat, (0 : ℝ) ≤ n := fun n => Nat.cast_nonneg n
  have l2 : ∀ a b : P, v z * S = v a * v b → (((Nat.div (Nat.mul S (t.get1 z)) (t.get2 b) : Nat) : ℝ) ≤ v a) := fun a b e => le_div (hv a) fun hn => by
    show ((S * t.get1 z : Nat) : ℝ) ≤ _
    push_cast
    calc (S : ℝ) * t.get1 z ≤ S * v z := mul_le_mul_of_nonneg_left (L z) (N S)
      _ = v a * v b := by rw [← e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (U b hn) (hv a)
  have u2 : ∀ a b : P, v z * S = v a * v b → (cdiv (Nat.mul S (t.get2 z)) (t.get1 b) ≠ 0 → v a ≤ (cdiv (Nat.mul S (t.get2 z)) (t.get1 b) : ℝ)) := fun a b e hn => by
    have h1 : t.get1 b ≠ 0 := fun h0 => hn (by rw [h0]; exact cdivz _)
    have h2 : t.get2 z ≠ 0 := fun h0 => hn (by rw [h0]; exact cdiv0 _)
    refine cdiv_le h1 ?_
    show _ ≤ ((S * t.get2 z : Nat) : ℝ)
    push_cast
    calc v a * (t.get1 b : ℝ) ≤ v a * v b := mul_le_mul_of_nonneg_left (L b) (hv a)
      _ = S * v z := by rw [← e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (U z h2) (N S)
  have e1 : v z * S = v x * v y := by rw [← e]; ring
  have e2 : v z * S = v y * v x := by rw [e1]; ring
  unfold stP
  simp only [force_eq]
  cases Nat.beq q 0 with
  | true =>
    refine h.s1 z _ k (le_div (hv z) fun _ => ?_) hk
    show ((t.get1 x * t.get1 y : Nat) : ℝ) ≤ _
    push_cast; rw [show v (id z) * (S : ℝ) = v x * v y from e1]; exact mul_le_mul (L x) (L y) (N _) (hv x)
  | false =>
  cases Nat.beq q 1 with
  | true =>
    refine h.s2 z _ k (fun hn => cdiv_le hS ?_) hk
    have h1 : t.get2 x ≠ 0 := fun h0 => hn (by rw [h0]; show cdiv (0 * _) _ = 0; rw [Nat.zero_mul]; exact cdiv0 _)
    have h2 : t.get2 y ≠ 0 := fun h0 => hn (by rw [h0]; exact cdiv0 _)
    show _ ≤ ((t.get2 x * t.get2 y : Nat) : ℝ)
    push_cast; rw [show v (id z) * (S : ℝ) = v x * v y from e1]; exact mul_le_mul (U x h1) (U y h2) (hv y) (N _)
  | false =>
  cases Nat.beq q 2 with
  | true => exact h.s1 x _ k (l2 x y e1) hk
  | false =>
  cases Nat.beq q 3 with
  | true => exact h.s2 x _ k (u2 x y e1) hk
  | false =>
  cases Nat.beq q 4 with
  | true => exact h.s1 y _ k (l2 y x e2) hk
  | false => exact h.s2 y _ k (u2 y x e2) hk

theorem run_ok {β : Type} {C : β → Prop} (hS : S ≠ 0) (hv : ∀ i, 0 ≤ v i) {r : RT} (hr : r.Ok v S) {k : T → β} (hk : ∀ t', T.Ok v t' id → C (k t')) :
    ∀ (n c : Nat) {t : T} (_ : t.Ok v id), C (run S r k n c t)
  | 0, _, _, h => hk _ h
  | Nat.succ n, c, t, h => by
    show C (force (Nat.mod c 65536) fun e => force (Nat.div c 65536) fun c' => force (Nat.mod e 8) fun q => r.ap (fun K z x y => bc (Nat.beq K 0) (stS t (run S r k n c') q z x y)
      (bc (Nat.beq K 1) (stP S t (run S r k n c') q z x y) (run S r k n c' t))) (run S r k n c' t) (Nat.div e 8))
    simp only [force_eq]
    have ih := fun t' (h' : T.Ok v t' id) => run_ok hS hv hr hk n (Nat.div c 65536) h'
    refine RT.Ok.ap (C := C) (ih _ h) (fun K z x y e => ?_) hr _
    cases h0 : Nat.beq K 0 with
    | true => exact stS_ok hv h ih _ _ _ _ (e.1 (Nat.eq_of_beq_eq_true h0))
    | false =>
      cases h1 : Nat.beq K 1 with
      | true => exact stP_ok hS hv h ih _ _ _ _ (e.2 (Nat.eq_of_beq_eq_true h1))
      | false => exact ih _ h
end

/-! ## Linear certificates. A tree of coefficients: entry (p, q) stands for p - q. The constant is kept as a pair of numbers. -/

/-- add v to the first (second) number at the place p, and go on with k; d if there is no such place -/
noncomputable def T.ad1 {β : Type} (d : β) (t : T) : P → Nat → (T → β) → β :=
  @T.rec (fun _ => P → Nat → (T → β) → β) (fun _ _ _ => d)
    (fun a b L R iL iR p v k => @P.rec (fun _ => β) (force (Nat.add a v) fun a => k (.nd a b L R)) (fun p _ => iL p v fun L => k (.nd a b L R)) (fun p _ => iR p v fun R => k (.nd a b L R)) p) t
noncomputable def T.ad2 {β : Type} (d : β) (t : T) : P → Nat → (T → β) → β :=
  @T.rec (fun _ => P → Nat → (T → β) → β) (fun _ _ _ => d)
    (fun a b L R iL iR p v k => @P.rec (fun _ => β) (force (Nat.add b v) fun b => k (.nd a b L R)) (fun p _ => iL p v fun L => k (.nd a b L R)) (fun p _ => iR p v fun R => k (.nd a b L R)) p) t

/-- the value of the linear form -/
def T.lin (v : P → ℝ) : T → (P → P) → ℝ
  | .nil, _ => 0
  | .nd a b L R, g => ((a : ℝ) - b) * v (g .h) + L.lin v (fun p => g (.l p)) + R.lin v (fun p => g (.r p))

theorem T.ad1_ok {β : Type} {C : β → Prop} {d : β} (hd : C d) (v : P → ℝ) : ∀ (t : T) (g : P → P) (p : P) (n : Nat) (k : T → β),
    (∀ t' : T, t'.lin v g = t.lin v g + n * v (g p) → C (k t')) → C (t.ad1 d p n k)
  | .nil, _, _, _, _, _ => hd
  | .nd a b L R, g, .h, n, k, hk => by
    show C (force (Nat.add a n) fun a => k (.nd a b L R))
    rw [force_eq]; refine hk _ ?_
    show (((a + n : Nat) : ℝ) - b) * _ + _ + _ = (_ + _ + _ : ℝ) + _
    push_cast; ring
  | .nd a b L R, g, .l p, n, k, hk => T.ad1_ok hd v L _ p n _ fun t' h => hk _ (by simp only [T.lin]; rw [h]; ring)
  | .nd a b L R, g, .r p, n, k, hk => T.ad1_ok hd v R _ p n _ fun t' h => hk _ (by simp only [T.lin]; rw [h]; ring)
theorem T.ad2_ok {β : Type} {C : β → Prop} {d : β} (hd : C d) (v : P → ℝ) : ∀ (t : T) (g : P → P) (p : P) (n : Nat) (k : T → β),
    (∀ t' : T, t'.lin v g = t.lin v g - n * v (g p) → C (k t')) → C (t.ad2 d p n k)
  | .nil, _, _, _, _, _ => hd
  | .nd a b L R, g, .h, n, k, hk => by
    show C (force (Nat.add b n) fun b => k (.nd a b L R))
    rw [force_eq]; refine hk _ ?_
    show ((a : ℝ) - ((b + n : Nat) : ℝ)) * _ + _ + _ = (_ + _ + _ : ℝ) - _
    push_cast; ring
  | .nd a b L R, g, .l p, n, k, hk => T.ad2_ok hd v L _ p n _ fun t' h => hk _ (by simp only [T.lin]; rw [h]; ring)
  | .nd a b L R, g, .r p, n, k, hk => T.ad2_ok hd v R _ p n _ fun t' h => hk _ (by simp only [T.lin]; rw [h]; ring)

section lin
variable (S : Nat) (r : RT) (b : T)
noncomputable def nz (u : Nat) (x : Bool) : Bool := bc (Nat.beq u 0) false x
/-- add m times row q of the sum relation z = x + y (times S): q = 0: x + y - z, q = 1: z - x - y -/
noncomputable def lS (t : T) (k : T → Bool) (q m : Nat) (z x y : P) : Bool :=
  force (Nat.mul m S) fun w => bc (Nat.beq q 0) (t.ad1 false x w fun t => t.ad1 false y w fun t => t.ad2 false z w k)
    (t.ad2 false x w fun t => t.ad2 false y w fun t => t.ad1 false z w k)
/-- add m times row q of the product relation S z = x y -/
noncomputable def lP (t : T) (p n : Nat) (k : T → Nat → Nat → Bool) (q m : Nat) (z x y : P) : Bool :=
  force (Nat.mul m S) fun w =>
  bc (Nat.beq q 0) (force (b.get1 x) fun bx => force (b.get1 y) fun b_y => force (Nat.mul m bx) fun X => force (Nat.mul m b_y) fun Y => force (Nat.add p (Nat.mul X b_y)) fun p =>
      t.ad1 false z w fun t => t.ad2 false x Y fun t => t.ad2 false y X fun t => k t p n)
  (bc (Nat.beq q 1) (force (b.get2 x) fun bx => force (b.get2 y) fun b_y => nz bx (nz b_y (force (Nat.mul m bx) fun X => force (Nat.mul m b_y) fun Y => force (Nat.add p (Nat.mul X b_y)) fun p =>
      t.ad1 false z w fun t => t.ad2 false x Y fun t => t.ad2 false y X fun t => k t p n)))
  (bc (Nat.beq q 2) (force (b.get1 x) fun bx => force (b.get2 y) fun b_y => nz b_y (force (Nat.mul m bx) fun X => force (Nat.mul m b_y) fun Y => force (Nat.add n (Nat.mul X b_y)) fun n =>
      t.ad2 false z w fun t => t.ad1 false x Y fun t => t.ad1 false y X fun t => k t p n))
  (force (b.get2 x) fun bx => force (b.get1 y) fun b_y => nz bx (force (Nat.mul m bx) fun X => force (Nat.mul m b_y) fun Y => force (Nat.add n (Nat.mul X b_y)) fun n =>
      t.ad2 false z w fun t => t.ad1 false x Y fun t => t.ad1 false y X fun t => k t p n))))

/-- an upper bound for the form: sum of the parts (p, n), p - n; false if a needed upper bound is missing -/
noncomputable def T.top (c : T) : T → Nat → Nat → (Nat → Nat → Bool) → Bool :=
  @T.rec (fun _ => T → Nat → Nat → (Nat → Nat → Bool) → Bool) (fun _ p n k => k p n)
    (fun c d _ _ iL iR t p n k => @T.rec (fun _ => Bool) false (fun l u L' R' _ _ =>
      bc (Nat.beq c d) (iL L' p n fun p n => iR R' p n k)
        (bc (Nat.ble c d) (force (Nat.add n (Nat.mul (Nat.sub d c) l)) fun n => iL L' p n fun p n => iR R' p n k)
          (nz u (force (Nat.add p (Nat.mul (Nat.sub c d) u)) fun p => iL L' p n fun p n => iR R' p n k)))) t) c

/-- n rows, 48 binary digits each: q + 4 * (relation) + 4096 * (multiplier) -/
noncomputable def rows (j : Nat) : Nat → T → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → T → Nat → Nat → Bool) (fun _ t p n => t.top b p n fun p n => Nat.ble (Nat.succ p) n)
    (fun _ ih c t p n => force (Nat.mod c 281474976710656) fun e => force (Nat.div c 281474976710656) fun c' => force (Nat.div e 4096) fun m => force (Nat.mod e 4) fun q =>
      r.ap (fun K z x y => bc (Nat.beq K 0) (lS S t (fun t => ih c' t p n) q m z x y) (bc (Nat.beq K 1) (lP S b t p n (ih c') q m z x y) false)) false (Nat.div (Nat.mod e 4096) 4)) j
end lin

section
variable {v : P → ℝ} {S : Nat}

theorem nz_ok {u : Nat} {x : Bool} (h : nz u x = true) : u ≠ 0 ∧ x = true := by
  unfold nz at h
  cases e : Nat.beq u 0 with
  | true => rw [e] at h; exact absurd h (by simp)
  | false => rw [e] at h; exact ⟨Nat.ne_of_beq_eq_false e, h⟩

theorem T.top_ok : ∀ (c b : T) (g : P → P) (_ : b.Ok v g) (p n : Nat) (k : Nat → Nat → Bool), c.top b p n k = true →
    ∃ p' n' : Nat, k p' n' = true ∧ c.lin v g + p - n ≤ p' - n'
  | .nil, _, _, _, p, n, k, h => ⟨p, n, h, by simp [T.lin]⟩
  | .nd c d L R, .nil, _, _, p, n, k, h => absurd (show false = true from h) (by simp)
  | .nd c d L R, .nd l u L' R', g, hb, p, n, k, h => by
    have fin : ∀ p1 n1 : Nat, (L.top L' p1 n1 fun p n => R.top R' p n k) = true → ((c : ℝ) - d) * v (g .h) + p - n ≤ p1 - n1 →
        ∃ p' n' : Nat, k p' n' = true ∧ (T.nd c d L R).lin v g + p - n ≤ p' - n' := by
      intro p1 n1 h1 h2
      obtain ⟨p2, n2, h3, h4⟩ := T.top_ok L L' _ hb.2.1 p1 n1 _ h1
      obtain ⟨p3, n3, h5, h6⟩ := T.top_ok R R' _ hb.2.2 p2 n2 _ h3
      exact ⟨p3, n3, h5, by simp only [T.lin]; linarith⟩
    change bc (Nat.beq c d) (L.top L' p n fun p n => R.top R' p n k)
        (bc (Nat.ble c d) (force (Nat.add n (Nat.mul (Nat.sub d c) l)) fun n => L.top L' p n fun p n => R.top R' p n k)
          (nz u (force (Nat.add p (Nat.mul (Nat.sub c d) u)) fun p => L.top L' p n fun p n => R.top R' p n k))) = true at h
    simp only [force_eq] at h
    cases h0 : Nat.beq c d with
    | true => rw [h0] at h; exact fin p n h (by rw [Nat.eq_of_beq_eq_true h0]; simp)
    | false =>
      rw [h0] at h
      cases h1 : Nat.ble c d with
      | true =>
        rw [h1] at h
        refine fin p _ h ?_
        have e : c ≤ d := Nat.le_of_ble_eq_true h1
        show _ ≤ (p : ℝ) - ((n + (d - c) * l : Nat) : ℝ)
        push_cast [Nat.cast_sub e]
        have := mul_le_mul_of_nonneg_left hb.1.1 (sub_nonneg.mpr (show (c : ℝ) ≤ d by exact_mod_cast e))
        linarith
      | false =>
        rw [h1] at h
        obtain ⟨h2, h⟩ := nz_ok h
        refine fin _ n h ?_
        have e : d ≤ c := by
          have : ¬ c ≤ d := fun h => by rw [Nat.ble_eq_true_of_le h] at h1; exact Bool.false_ne_true h1.symm
          omega
        show _ ≤ ((p + (c - d) * u : Nat) : ℝ) - n
        push_cast [Nat.cast_sub e]
        have := mul_le_mul_of_nonneg_left (hb.1.2 h2) (sub_nonneg.mpr (show (d : ℝ) ≤ c by exact_mod_cast e))
        linarith

/-- "true only in the impossible case" -/
abbrev Imp (b : Bool) : Prop := b = true → False
theorem ff : Imp false := fun h => by simp at h

theorem lS_ok {t : T} {p n q m : Nat} {z x y : P} {k : T → Bool} (h : 0 ≤ t.lin v id + p - n) (e : v z = v x + v y)
    (hk : ∀ t' : T, 0 ≤ t'.lin v id + p - n → Imp (k t')) : Imp (lS S t k q m z x y) := by
  unfold lS
  simp only [force_eq]
  cases Nat.beq q 0 with
  | true =>
    refine T.ad1_ok ff v _ id _ _ _ fun t1 h1 => T.ad1_ok ff v _ id _ _ _ fun t2 h2 => T.ad2_ok ff v _ id _ _ _ fun t3 h3 => hk _ ?_
    rw [h3, h2, h1]; simp only [id]; rw [e]; linarith
  | false =>
    refine T.ad2_ok ff v _ id _ _ _ fun t1 h1 => T.ad2_ok ff v _ id _ _ _ fun t2 h2 => T.ad1_ok ff v _ id _ _ _ fun t3 h3 => hk _ ?_
    rw [h3, h2, h1]; simp only [id]; rw [e]; linarith

theorem lP_ok (hv : ∀ i, 0 ≤ v i) {b t : T} (hb : b.Ok v id) {p n q m : Nat} {z x y : P} {k : T → Nat → Nat → Bool} (h : 0 ≤ t.lin v id + p - n) (e : S * v z = v x * v y)
    (hk : ∀ (t' : T) (p n : Nat), 0 ≤ t'.lin v id + p - n → Imp (k t' p n)) : Imp (lP S b t p n k q m z x y) := by
  have L := fun i => hb.lo hv i
  have U := fun i => hb.up i
  simp only [id] at L U
  have M : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have c1 : ∀ i j : Nat, ((Nat.mul i j : Nat) : ℝ) = i * j := fun i j => Nat.cast_mul i j
  have c2 : ∀ i j : Nat, ((Nat.add i j : Nat) : ℝ) = i + j := fun i j => Nat.cast_add i j
  have k2 : (m : ℝ) * S * v z = m * (v x * v y) := by rw [← e]; ring
  unfold lP
  simp only [force_eq]
  cases Nat.beq q 0 with
  | true =>
    refine T.ad1_ok ff v _ id _ _ _ fun t1 h1 => T.ad2_ok ff v _ id _ _ _ fun t2 h2 => T.ad2_ok ff v _ id _ _ _ fun t3 h3 => hk _ _ _ ?_
    rw [h3, h2, h1]; simp only [id, c1, c2]; rw [k2]
    linarith [mul_nonneg M (mul_nonneg (sub_nonneg.mpr (L x)) (sub_nonneg.mpr (L y)))]
  | false =>
  cases Nat.beq q 1 with
  | true =>
    intro g0; obtain ⟨g1, g0⟩ := nz_ok g0; obtain ⟨g2, g0⟩ := nz_ok g0; revert g0
    refine T.ad1_ok (C := Imp) ff v _ id _ _ _ fun t1 h1 => T.ad2_ok (C := Imp) ff v _ id _ _ _ fun t2 h2 => T.ad2_ok (C := Imp) ff v _ id _ _ _ fun t3 h3 => hk _ _ _ ?_
    rw [h3, h2, h1]; simp only [id, c1, c2]; rw [k2]
    linarith [mul_nonneg M (mul_nonneg (sub_nonneg.mpr (U x g1)) (sub_nonneg.mpr (U y g2)))]
  | false =>
  cases Nat.beq q 2 with
  | true =>
    intro g0; obtain ⟨g2, g0⟩ := nz_ok g0; revert g0
    refine T.ad2_ok (C := Imp) ff v _ id _ _ _ fun t1 h1 => T.ad1_ok (C := Imp) ff v _ id _ _ _ fun t2 h2 => T.ad1_ok (C := Imp) ff v _ id _ _ _ fun t3 h3 => hk _ _ _ ?_
    rw [h3, h2, h1]; simp only [id, c1, c2]; rw [k2]
    linarith [mul_nonneg M (mul_nonneg (sub_nonneg.mpr (L x)) (sub_nonneg.mpr (U y g2)))]
  | false =>
    intro g0; obtain ⟨g1, g0⟩ := nz_ok g0; revert g0
    refine T.ad2_ok (C := Imp) ff v _ id _ _ _ fun t1 h1 => T.ad1_ok (C := Imp) ff v _ id _ _ _ fun t2 h2 => T.ad1_ok (C := Imp) ff v _ id _ _ _ fun t3 h3 => hk _ _ _ ?_
    rw [h3, h2, h1]; simp only [id, c1, c2]; rw [k2]
    linarith [mul_nonneg M (mul_nonneg (sub_nonneg.mpr (U x g1)) (sub_nonneg.mpr (L y)))]

/-- **a linear certificate excludes the box** -/
theorem rows_ok (hv : ∀ i, 0 ≤ v i) {r : RT} (hr : r.Ok v S) {b : T} (hb : b.Ok v id) : ∀ (k c : Nat) (t : T) (p n : Nat), 0 ≤ t.lin v id + p - n →
    Imp (rows S r b k c t p n)
  | 0, c, t, p, n, h => fun e => by
    obtain ⟨p', n', h1, h2⟩ := T.top_ok t b id hb p n _ e
    have h3 : p' + 1 ≤ n' := Nat.le_of_ble_eq_true h1
    have h4 : (p' : ℝ) + 1 ≤ n' := by exact_mod_cast h3
    linarith
  | Nat.succ k, c, t, p, n, h => by
    show Imp (force (Nat.mod c 281474976710656) fun e => force (Nat.div c 281474976710656) fun c' => force (Nat.div e 4096) fun m => force (Nat.mod e 4) fun q =>
      r.ap (fun K z x y => bc (Nat.beq K 0) (lS S t (fun t => rows S r b k c' t p n) q m z x y) (bc (Nat.beq K 1) (lP S b t p n (rows S r b k c') q m z x y) false)) false (Nat.div (Nat.mod e 4096) 4))
    simp only [force_eq]
    refine RT.Ok.ap (C := Imp) ff (fun K z x y e => ?_) hr _
    cases h0 : Nat.beq K 0 with
    | true => exact lS_ok h (e.1 (Nat.eq_of_beq_eq_true h0)) fun t' h' => rows_ok hv hr hb k _ t' p n h'
    | false =>
      cases h1 : Nat.beq K 1 with
      | true => exact lP_ok hv hb h (e.2 (Nat.eq_of_beq_eq_true h1)) fun t' p' n' h' => rows_ok hv hr hb k _ t' p' n' h'
      | false => exact ff
end

/-! ## Trees of splits -/

inductive Cert where
  | split (n c : Nat) (j : P) (m : Nat) (A B : Cert) : Cert
  | dead (n c : Nat) (k : P) : Cert
  | fark (n c n' c' : Nat) : Cert
  | cont (n c : Nat) : Cert
  | cut (n c k : Nat) : Cert

/-- the target box: entries (i, lo, hi) -/
noncomputable def inBox (t : T) : List (P × Nat × Nat) → Bool
  | [] => true
  | (i, lo, hi) :: L => !(Nat.beq (t.get2 i) 0) && (Nat.ble lo (t.get1 i) && (Nat.ble (t.get2 i) hi && inBox t L))
def InBox (v : P → ℝ) (Q : List (P × Nat × Nat)) : Prop := ∀ e ∈ Q, (e.2.1 : ℝ) ≤ v e.1 ∧ v e.1 ≤ e.2.2

/-- the state t lies in the box b -/
def T.sub : T → T → Bool
  | _, .nil => true
  | .nil, .nd _ _ _ _ => false
  | .nd a b L R, .nd a' b' L' R' => Nat.ble a' a && ((Nat.beq b' 0 || (!(Nat.beq b 0) && Nat.ble b b')) && (L.sub L' && R.sub R'))
/-- the state t lies in the box number k of the list -/
def cutOk (t : T) : List T → Nat → Bool
  | [], _ => false
  | b :: _, 0 => t.sub b
  | _ :: L, k + 1 => cutOk t L k
theorem T.sub_ok {v : P → ℝ} : ∀ {t b : T} {g : P → P}, t.sub b = true → t.Ok v g → b.Ok v g
  | _, .nil, _, _, _ => trivial
  | .nil, .nd _ _ _ _, _, e, _ => absurd e (by simp [T.sub])
  | .nd a b L R, .nd a' b' L' R', g, e, h => by
    simp only [T.sub, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at e
    obtain ⟨e1, e2, e3, e4⟩ := e
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    refine ⟨⟨le_trans (by exact_mod_cast Nat.le_of_ble_eq_true e1) h1, fun hb => ?_⟩, T.sub_ok e3 h3, T.sub_ok e4 h4⟩
    rcases e2 with e2 | ⟨e2, e5⟩
    · exact absurd (Nat.eq_of_beq_eq_true e2) hb
    · exact le_trans (h2 (Nat.ne_of_beq_eq_false e2)) (by exact_mod_cast Nat.le_of_ble_eq_true e5)
theorem cutOk_ok {t : T} : ∀ {L : List T} {k : Nat}, cutOk t L k = true → ∃ b ∈ L, t.sub b = true
  | [], _, e => absurd e (by simp [cutOk])
  | b :: _, 0, e => ⟨b, by simp, e⟩
  | _ :: L, k + 1, e => by obtain ⟨b, h1, h2⟩ := cutOk_ok (L := L) (k := k) e; exact ⟨b, List.mem_cons_of_mem _ h1, h2⟩

/-- `Z` is the tree of zero coefficients, `Bs` the list of the boxes of the cut leaves -/
noncomputable def check (S : Nat) (r : RT) (Z : T) (Bs : List T) (Q : List (P × Nat × Nat)) (C : Cert) : T → Bool :=
  @Cert.rec (fun _ => T → Bool)
    (fun n c j m _ _ iA iB => run S r (fun t => nz m (bc (t.set2 j m iA) (t.set1 j m iB) false)) n c)
    (fun n c k => run S r (fun t => nz (t.get2 k) (Nat.ble (Nat.succ (t.get2 k)) (t.get1 k))) n c)
    (fun n c n' c' => run S r (fun t => rows S r t n' c' Z 0 0) n c)
    (fun n c => run S r (fun t => inBox t Q) n c)
    (fun n c k => run S r (fun t => cutOk t Bs k) n c) C

theorem inBox_ok {v : P → ℝ} (hv : ∀ i, 0 ≤ v i) {t : T} (h : t.Ok v id) : ∀ Q, inBox t Q = true → InBox v Q
  | [], _ => fun _ h => absurd h (by simp)
  | (i, lo, hi) :: L, e => by
    simp only [inBox, Bool.and_eq_true, Bool.not_eq_true'] at e
    obtain ⟨h0, h1, h2, e⟩ := e
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨le_trans (by exact_mod_cast Nat.le_of_ble_eq_true h1) (h.lo hv i), le_trans (h.up i (Nat.ne_of_beq_eq_false h0)) (by exact_mod_cast Nat.le_of_ble_eq_true h2)⟩
    · exact inBox_ok hv h L e a ha

/-- **soundness of the checker** -/
theorem check_sound {S : Nat} (hS : S ≠ 0) {v : P → ℝ} (hv : ∀ i, 0 ≤ v i) {r : RT} (hr : r.Ok v S) {Z : T} (hZ0 : Z.lin v id = 0)
    {Bs : List T} {Q : List (P × Nat × Nat)} (hBs : ∀ b ∈ Bs, b.Ok v id → InBox v Q) : ∀ (C : Cert) (t : T), t.Ok v id → check S r Z Bs Q C t = true → InBox v Q
  | .split n c j m A B, t, h => run_ok (C := fun b => b = true → InBox v Q) hS hv hr (fun t' h' e => by
      obtain ⟨h0, e⟩ := nz_ok e
      cases h1 : t'.set2 j m (check S r Z Bs Q A) with
      | false => change bc (t'.set2 j m (check S r Z Bs Q A)) (t'.set1 j m (check S r Z Bs Q B)) false = true at e; rw [h1] at e; exact absurd e (by simp)
      | true =>
        change bc (t'.set2 j m (check S r Z Bs Q A)) (t'.set1 j m (check S r Z Bs Q B)) false = true at e
        rw [h1, bc_t] at e
        rcases le_total (v j) m with g | g
        · exact h'.s2 (C := fun b => b = true → InBox v Q) j m _ (fun _ => g) (fun t2 h2 => check_sound hS hv hr hZ0 hBs A t2 h2) h1
        · exact h'.s1 (C := fun b => b = true → InBox v Q) j m _ g (fun t2 h2 => check_sound hS hv hr hZ0 hBs B t2 h2) e) n c h
  | .dead n c k, t, h => run_ok (C := fun b => b = true → InBox v Q) hS hv hr (fun t' h' e => by
      obtain ⟨h0, e⟩ := nz_ok e
      have h3 : t'.get2 k + 1 ≤ t'.get1 k := Nat.le_of_ble_eq_true e
      have h4 : (t'.get2 k : ℝ) + 1 ≤ t'.get1 k := by exact_mod_cast h3
      exact absurd ((h'.lo hv k).trans (h'.up k h0)) (by linarith)) n c h
  | .fark n c n' c', t, h => run_ok (C := fun b => b = true → InBox v Q) hS hv hr (fun t' h' e => (rows_ok hv hr h' n' c' Z 0 0 (by rw [hZ0]; simp) e).elim) n c h
  | .cont n c, t, h => run_ok (C := fun b => b = true → InBox v Q) hS hv hr (fun t' h' e => inBox_ok hv h' Q e) n c h
  | .cut n c k, t, h => run_ok (C := fun b => b = true → InBox v Q) hS hv hr (fun t' h' e => by
      obtain ⟨b, h1, h2⟩ := cutOk_ok e
      exact hBs b h1 (T.sub_ok h2 h')) n c h

/-- the tree of the same shape with zero entries -/
def T.zero : T → T
  | .nil => .nil
  | .nd _ _ L R => .nd 0 0 L.zero R.zero
theorem T.lin_zero (v : P → ℝ) : ∀ (t : T) (g : P → P), t.zero.lin v g = 0
  | .nil, _ => rfl
  | .nd _ _ L R, g => by simp [T.zero, T.lin, T.lin_zero v L, T.lin_zero v R]

end R19
end PT4
