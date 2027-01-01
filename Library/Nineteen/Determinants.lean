/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Nineteen.Table

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.Determinants: a form that vanishes on four vectors of R^5 and takes values >= 0 on two vectors on strictly different sides of these four is 0; and an interval test for the side.
SOURCE: a longer proof in words that is not in this repository (the convex hull check of the 26 facets); here as a determinant test in integers.
HAND PROOF. Let A have rows a, b, c, d, p and let u vanish on a, b, c, d. Then A u = (0, 0, 0, 0, u.p), so det(A) u = (u.p) adj(A) e_5, and the product with q is
det(a,b,c,d,p) (u.q) = det(a,b,c,d,q) (u.p) (`cram`). If the two determinants have strictly different signs and u.p, u.q >= 0, then u.p = 0, so det(A) u = 0 and u = 0.
The determinant is written as a sum of products of 2 x 2 minors (`D5`), over any type with +, -, *; for pairs (centre, radius) of integers this is interval arithmetic.
FIDELITY. General linear algebra; no table.
-/

namespace PT4
namespace R19
open Matrix

section gen
variable {α : Type} [Add α] [Sub α] [Mul α]
def m2 (a b : ℕ → α) (i j : ℕ) : α := a i * b j - a j * b i
def q4 (a b c d : ℕ → α) (i j k l : ℕ) : α :=
  m2 a b i j * m2 c d k l - m2 a b i k * m2 c d j l + m2 a b i l * m2 c d j k + m2 a b j k * m2 c d i l - m2 a b j l * m2 c d i k + m2 a b k l * m2 c d i j
def D5 (a b c d e : ℕ → α) : α :=
  q4 a b c d 1 2 3 4 * e 0 - q4 a b c d 0 2 3 4 * e 1 + q4 a b c d 0 1 3 4 * e 2 - q4 a b c d 0 1 2 4 * e 3 + q4 a b c d 0 1 2 3 * e 4
end gen

/-- centre and radius -/
structure Iv where
  m : ℤ
  r : ℤ
instance : Add Iv := ⟨fun a b => ⟨a.m + b.m, a.r + b.r⟩⟩
instance : Sub Iv := ⟨fun a b => ⟨a.m - b.m, a.r + b.r⟩⟩
instance : Mul Iv := ⟨fun a b => ⟨a.m * b.m, |a.m| * b.r + |b.m| * a.r + a.r * b.r⟩⟩
def In (x : ℝ) (a : Iv) : Prop := |x - a.m| ≤ a.r
theorem In.add {x y : ℝ} {a b : Iv} (h : In x a) (k : In y b) : In (x + y) (a + b) := by
  show |x + y - ((a.m + b.m : ℤ) : ℝ)| ≤ ((a.r + b.r : ℤ) : ℝ)
  push_cast
  rw [show x + y - (a.m + b.m) = (x - a.m) + (y - b.m) by ring]
  exact (abs_add_le _ _).trans (add_le_add h k)
theorem In.sub {x y : ℝ} {a b : Iv} (h : In x a) (k : In y b) : In (x - y) (a - b) := by
  show |x - y - ((a.m - b.m : ℤ) : ℝ)| ≤ ((a.r + b.r : ℤ) : ℝ)
  push_cast
  rw [show x - y - (a.m - b.m) = (x - a.m) - (y - b.m) by ring]
  exact (abs_sub _ _).trans (add_le_add h k)
theorem In.mul {x y : ℝ} {a b : Iv} (h : In x a) (k : In y b) : In (x * y) (a * b) := by
  show |x * y - ((a.m * b.m : ℤ) : ℝ)| ≤ ((|a.m| * b.r + |b.m| * a.r + a.r * b.r : ℤ) : ℝ)
  push_cast
  rw [show x * y - a.m * b.m = a.m * (y - b.m) + b.m * (x - a.m) + (x - a.m) * (y - b.m) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left k (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

theorem in_m2 {a b : ℕ → ℝ} {A B : ℕ → Iv} (ha : ∀ i, In (a i) (A i)) (hb : ∀ i, In (b i) (B i)) (i j : ℕ) : In (m2 a b i j) (m2 A B i j) :=
  ((ha i).mul (hb j)).sub ((ha j).mul (hb i))
theorem in_q4 {a b c d : ℕ → ℝ} {A B C D : ℕ → Iv} (ha : ∀ i, In (a i) (A i)) (hb : ∀ i, In (b i) (B i)) (hc : ∀ i, In (c i) (C i)) (hd : ∀ i, In (d i) (D i))
    (i j k l : ℕ) : In (q4 a b c d i j k l) (q4 A B C D i j k l) := by
  have m := in_m2 ha hb
  have n := in_m2 hc hd
  exact ((((((m i j).mul (n k l)).sub ((m i k).mul (n j l))).add ((m i l).mul (n j k))).add ((m j k).mul (n i l))).sub ((m j l).mul (n i k))).add ((m k l).mul (n i j))
theorem in_D5 {a b c d e : ℕ → ℝ} {A B C D E : ℕ → Iv} (ha : ∀ i, In (a i) (A i)) (hb : ∀ i, In (b i) (B i)) (hc : ∀ i, In (c i) (C i)) (hd : ∀ i, In (d i) (D i))
    (he : ∀ i, In (e i) (E i)) : In (D5 a b c d e) (D5 A B C D E) := by
  have q := in_q4 ha hb hc hd
  exact ((((q 1 2 3 4).mul (he 0)).sub ((q 0 2 3 4).mul (he 1))).add ((q 0 1 3 4).mul (he 2))).sub ((q 0 1 2 4).mul (he 3)) |>.add ((q 0 1 2 3).mul (he 4))
theorem In.pos {x : ℝ} {a : Iv} (h : In x a) (k : a.r < a.m) : 0 < x := by
  have := (abs_le.mp h).1
  have k' : (a.r : ℝ) < a.m := by exact_mod_cast k
  linarith
theorem In.neg {x : ℝ} {a : Iv} (h : In x a) (k : a.m < -a.r) : x < 0 := by
  have := (abs_le.mp h).2
  have k' : (a.m : ℝ) < -a.r := by exact_mod_cast k
  linarith

/-- the five rows -/
def mat5 (a b c d e : ℕ → ℝ) : Matrix (Fin 5) (Fin 5) ℝ := fun i j => (![a, b, c, d, e] i) j
theorem det_mat5 (a b c d e : ℕ → ℝ) : (mat5 a b c d e).det = D5 a b c d e := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_unique, Finset.univ_eq_empty, Finset.sum_empty, Matrix.submatrix_apply, mat5, D5, q4, m2]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem cram {a b c d p q : ℕ → ℝ} {u : Fin 5 → ℝ} (ha : (fun i : Fin 5 => a i) ⬝ᵥ u = 0) (hb : (fun i : Fin 5 => b i) ⬝ᵥ u = 0)
    (hc : (fun i : Fin 5 => c i) ⬝ᵥ u = 0) (hd : (fun i : Fin 5 => d i) ⬝ᵥ u = 0) :
    (∀ i, D5 a b c d p * u i = ((fun i : Fin 5 => p i) ⬝ᵥ u) * (mat5 a b c d p).adjugate i 4) ∧
    D5 a b c d p * ((fun i : Fin 5 => q i) ⬝ᵥ u) = D5 a b c d q * ((fun i : Fin 5 => p i) ⬝ᵥ u) := by
  set A := mat5 a b c d p with hA
  set t := (fun i : Fin 5 => p i) ⬝ᵥ u with ht
  have h1 : A *ᵥ u = Pi.single 4 t := by
    funext i
    fin_cases i
    · exact ha.trans (by simp)
    · exact hb.trans (by simp)
    · exact hc.trans (by simp)
    · exact hd.trans (by simp)
    · show (fun i : Fin 5 => p i) ⬝ᵥ u = _; simp [ht]
  have h2 : A.det • u = A.adjugate *ᵥ Pi.single 4 t := by
    rw [← h1, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h3 : ∀ i, D5 a b c d p * u i = t * A.adjugate i 4 := fun i => by
    have := congrFun h2 i
    rw [Matrix.mulVec_single] at this
    rw [← det_mat5]
    simpa [mul_comm] using this
  refine ⟨h3, ?_⟩
  have h4 : ∑ i : Fin 5, q i * A.adjugate i 4 = D5 a b c d q := by
    have e1 : (Matrix.cramer Aᵀ (fun i : Fin 5 => q i)) 4 = (A.updateRow 4 (fun i : Fin 5 => q i)).det := Matrix.cramer_transpose_apply A _ 4
    have e2 : A.updateRow 4 (fun i : Fin 5 => q i) = mat5 a b c d q := by
      ext i j
      fin_cases i <;> simp [Matrix.updateRow_apply, hA, mat5]
    rw [e2, det_mat5, Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose] at e1
    rw [← e1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← h4, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h3 i
  linear_combination (q i) * this

/-- **the side test** -/
theorem side {a b c d p q : ℕ → ℝ} {u : Fin 5 → ℝ} (ha : (fun i : Fin 5 => a i) ⬝ᵥ u = 0) (hb : (fun i : Fin 5 => b i) ⬝ᵥ u = 0)
    (hc : (fun i : Fin 5 => c i) ⬝ᵥ u = 0) (hd : (fun i : Fin 5 => d i) ⬝ᵥ u = 0) (hp : 0 ≤ (fun i : Fin 5 => p i) ⬝ᵥ u) (hq : 0 ≤ (fun i : Fin 5 => q i) ⬝ᵥ u)
    (k1 : 0 < D5 a b c d p) (k2 : D5 a b c d q < 0) : u = 0 := by
  obtain ⟨h1, h2⟩ := cram (p := p) (q := q) ha hb hc hd
  have h3 : (fun i : Fin 5 => p i) ⬝ᵥ u = 0 := by
    have := mul_nonneg k1.le hq
    rw [h2] at this
    by_contra h
    exact absurd (mul_neg_of_neg_of_pos k2 (lt_of_le_of_ne hp (Ne.symm h))) (not_lt.mpr this)
  funext i
  have := h1 i
  rw [h3, zero_mul] at this
  exact (mul_eq_zero.mp this).resolve_left k1.ne'

/-- a determinant that is not 0 gives independent rows -/
theorem rows_indep {a b c d p : ℕ → ℝ} (k : D5 a b c d p ≠ 0) : LinearIndependent ℝ (mat5 a b c d p) :=
  Matrix.linearIndependent_rows_of_det_ne_zero (by rw [det_mat5]; exact k)

end R19
end PT4
