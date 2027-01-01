/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.DivisorBound
public import Library.GridLayout.Definitions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Many rigid caps in one square of the integer grid

HAND PROOF. Let `r` be large, `q = floor(r/100)`. Take four integer points `p_1..p_4`, where `p_i` differs from `(r,0)`, `(-r,0)`, `(0,r)`, `(0,-r)` by at most `q` in each coordinate. There are `(2q+1)^8` choices.
Consider the equations `a x^2 + b z^2 + c x + d z = 1` at the four points. In the scaled coordinates `x/r`, `z/r` the four equations differ from those at the points `(±1,0)`, `(0,±1)` by factors of at most `21/1000`. So the homogeneous
system has only the solution 0, and the solution `(a r^2, b r^2, c r, d r)` differs from `(1,1,0,0)` by at most `1/20` in each coordinate. Hence `F = a x^2 + b z^2 + c x + d z - 1` is a cap, `F(0,0) = -1`, and `F <= 0` implies
`|x|, |z| < 2r`. A function of the 5-dimensional space that is 0 at the four points is a multiple of `F`, because the four equations are independent. So `F` is rigid already for the four points.
By Cramer's rule the coefficients are integers divided by a determinant `D` with `|D| <= 6144 r^8`. So all integer points with `F = 0` lie on an ellipse with integer coefficients that are polynomial in `r`, and by `ellipse_card` and the divisor
bound there are at most `C r^eta` of them. One cap comes from at most `(C r^eta)^4` choices of the four points. So for each `ε > 0` there are at least `r^(8-ε)` different caps, for all large `r`.

FIDELITY. These lemmas have the part of Section 11 on the caps with four chosen points on the rim, with other constants. They are steps of the theorem `field_count_four` (module `FieldCountFour`), and `CLAIMS.tsv` has no row for them.
-/

namespace UniquePolytopes.Strength.Pool

open Finset PT4.Arith PT4.PapLay

/-! ### 1. The scaled equations -/

theorem row1 {a b g k x y s t : ℝ} (hs : s = 1 ∨ s = -1) (hx : |x| ≤ 1 / 100) (hy : |y| ≤ 1 / 100) (h : a * (s + x) ^ 2 + b * y ^ 2 + g * (s + x) + k * y = t) :
    |a + s * g| ≤ |t| + (|a| + |b| + |g| + |k|) * (21 / 1000) := by
  have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have sa : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have e : a + s * g = t - (a * (2 * s * x + x ^ 2) + b * y ^ 2 + g * x + k * y) := by rw [← h]; linear_combination (-a) * s2
  have x2 : x ^ 2 ≤ 1 / 10000 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have y2 : y ^ 2 ≤ 1 / 10000 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
  have q1 : |2 * s * x + x ^ 2| ≤ 21 / 1000 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, sa, abs_of_nonneg (sq_nonneg x), abs_two]; linarith
  have q2 : |y ^ 2| ≤ 21 / 1000 := by rw [abs_of_nonneg (sq_nonneg y)]; linarith
  rw [e]
  have b1 : |a * (2 * s * x + x ^ 2)| ≤ |a| * (21 / 1000) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left q1 (abs_nonneg _)
  have b2 : |b * y ^ 2| ≤ |b| * (21 / 1000) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left q2 (abs_nonneg _)
  have b3 : |g * x| ≤ |g| * (21 / 1000) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have b4 : |k * y| ≤ |k| * (21 / 1000) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have c1 := abs_sub t (a * (2 * s * x + x ^ 2) + b * y ^ 2 + g * x + k * y)
  have c2 := abs_add_le (a * (2 * s * x + x ^ 2) + b * y ^ 2 + g * x) (k * y)
  have c3 := abs_add_le (a * (2 * s * x + x ^ 2) + b * y ^ 2) (g * x)
  have c4 := abs_add_le (a * (2 * s * x + x ^ 2)) (b * y ^ 2)
  linarith

theorem two_abs (a g A B : ℝ) (h1 : |a + 1 * g| ≤ A) (h2 : |a + -1 * g| ≤ B) (hA : 0 ≤ A) (hB : 0 ≤ B) : |a| + |g| ≤ A + B := by
  obtain ⟨p1, p2⟩ := abs_le.1 h1
  obtain ⟨q1, q2⟩ := abs_le.1 h2
  rcases abs_cases a with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases g with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith

def sx : Fin 4 → ℤ := ![1, -1, 0, 0]
def sz : Fin 4 → ℤ := ![0, 0, 1, -1]

/-- the four points -/
def px (r : ℕ) (e : Fin 4 → ℤ × ℤ) (i : Fin 4) : ℤ := r * sx i + (e i).1
def pz (r : ℕ) (e : Fin 4 → ℤ × ℤ) (i : Fin 4) : ℤ := r * sz i + (e i).2

/-- the offsets are at most `r / 100` -/
def Small (r : ℕ) (e : Fin 4 → ℤ × ℤ) : Prop := ∀ i, 100 * |(e i).1| ≤ r ∧ 100 * |(e i).2| ≤ r

theorem size {r : ℕ} (hr : 0 < r) {e : Fin 4 → ℤ × ℤ} (he : Small r e) (v g : Fin 4 → ℝ) {τ : ℝ} (hg : ∀ i, |g i| ≤ τ)
    (h : ∀ i, v 0 * (px r e i : ℝ) ^ 2 + v 1 * (pz r e i : ℝ) ^ 2 + v 2 * px r e i + v 3 * pz r e i = g i) :
    |v 0 * r ^ 2| + |v 1 * r ^ 2| + |v 2 * r| + |v 3 * r| ≤ 22 / 5 * τ := by
  have R : (0 : ℝ) < r := by exact_mod_cast hr
  have sm : ∀ i, |((e i).1 : ℝ) / r| ≤ 1 / 100 ∧ |((e i).2 : ℝ) / r| ≤ 1 / 100 := by
    intro i
    obtain ⟨h1, h2⟩ := he i
    have h1' : 100 * |((e i).1 : ℝ)| ≤ r := by exact_mod_cast h1
    have h2' : 100 * |((e i).2 : ℝ)| ≤ r := by exact_mod_cast h2
    constructor <;> rw [abs_div, abs_of_pos R, div_le_iff₀ R] <;> linarith
  have t0 : 0 ≤ τ := (abs_nonneg _).trans (hg 0)
  have k0 := h 0; have k1 := h 1; have k2 := h 2; have k3 := h 3
  simp only [px, pz, sx, sz, Matrix.cons_val] at k0 k1 k2 k3
  push_cast at k0 k1 k2 k3
  have a0 := row1 (a := v 0 * r ^ 2) (b := v 1 * r ^ 2) (g := v 2 * r) (k := v 3 * r) (Or.inl rfl) (sm 0).1 (sm 0).2 (t := g 0) (by rw [← k0]; field_simp; ring)
  have a1 := row1 (a := v 0 * r ^ 2) (b := v 1 * r ^ 2) (g := v 2 * r) (k := v 3 * r) (Or.inr rfl) (sm 1).1 (sm 1).2 (t := g 1) (by rw [← k1]; field_simp; ring)
  have a2 := row1 (a := v 1 * r ^ 2) (b := v 0 * r ^ 2) (g := v 3 * r) (k := v 2 * r) (Or.inl rfl) (sm 2).2 (sm 2).1 (t := g 2) (by rw [← k2]; field_simp; ring)
  have a3 := row1 (a := v 1 * r ^ 2) (b := v 0 * r ^ 2) (g := v 3 * r) (k := v 2 * r) (Or.inr rfl) (sm 3).2 (sm 3).1 (t := g 3) (by rw [← k3]; field_simp; ring)
  have n0 := abs_nonneg (v 0 * r ^ 2); have n1 := abs_nonneg (v 1 * r ^ 2); have n2 := abs_nonneg (v 2 * r); have n3 := abs_nonneg (v 3 * r)
  have b1 := two_abs _ _ _ _ a0 a1 (by positivity) (by positivity)
  have b2 := two_abs _ _ _ _ a2 a3 (by positivity) (by positivity)
  have := hg 0; have := hg 1; have := hg 2; have := hg 3
  linarith

/-! ### 2. The cap of four points -/

/-- the matrix of the four equations -/
def M (r : ℕ) (e : Fin 4 → ℤ × ℤ) : Matrix (Fin 4) (Fin 4) ℤ := fun i => ![px r e i ^ 2, pz r e i ^ 2, px r e i, pz r e i]

/-- the solution by Cramer's rule, times the determinant -/
def cr (r : ℕ) (e : Fin 4 → ℤ × ℤ) : Fin 4 → ℤ := Matrix.cramer (M r e) fun _ => 1

theorem mul_M (r : ℕ) (e : Fin 4 → ℤ × ℤ) (v : Fin 4 → ℤ) (i : Fin 4) :
    (M r e).mulVec v i = v 0 * px r e i ^ 2 + v 1 * pz r e i ^ 2 + v 2 * px r e i + v 3 * pz r e i := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M, Matrix.cons_val]; ring

theorem det_ne {r : ℕ} (hr : 0 < r) {e : Fin 4 → ℤ × ℤ} (he : Small r e) : (M r e).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have R : (0 : ℝ) < r := by exact_mod_cast hr
  have := size hr he (fun i => (v i : ℝ)) (fun _ => 0) (τ := 0) (by simp) fun i => by
    have := congrFun h i
    rw [mul_M] at this
    exact_mod_cast this
  have n0 := abs_nonneg ((v 0 : ℝ) * r ^ 2); have n1 := abs_nonneg ((v 1 : ℝ) * r ^ 2); have n2 := abs_nonneg ((v 2 : ℝ) * r); have n3 := abs_nonneg ((v 3 : ℝ) * r)
  have z : ∀ {x y : ℝ}, 0 < y → |x * y| ≤ 0 → x = 0 := fun hy h => (mul_eq_zero.1 (abs_nonpos_iff.1 h)).resolve_right hy.ne'
  apply hv
  funext i
  have R2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  fin_cases i
  · have q : (v 0 : ℝ) = 0 := z R2 (by linarith)
    show v 0 = 0; exact_mod_cast q
  · have q : (v 1 : ℝ) = 0 := z R2 (by linarith)
    show v 1 = 0; exact_mod_cast q
  · have q : (v 2 : ℝ) = 0 := z R (by linarith)
    show v 2 = 0; exact_mod_cast q
  · have q : (v 3 : ℝ) = 0 := z R (by linarith)
    show v 3 = 0; exact_mod_cast q

/-- the solution of the four equations -/
noncomputable def co (r : ℕ) (e : Fin 4 → ℤ × ℤ) (i : Fin 4) : ℝ := (cr r e i : ℝ) / (M r e).det

theorem co_eq {r : ℕ} (hr : 0 < r) {e : Fin 4 → ℤ × ℤ} (he : Small r e) (i : Fin 4) :
    co r e 0 * (px r e i : ℝ) ^ 2 + co r e 1 * (pz r e i : ℝ) ^ 2 + co r e 2 * px r e i + co r e 3 * pz r e i = 1 := by
  have D : ((M r e).det : ℝ) ≠ 0 := by exact_mod_cast det_ne hr he
  have h := congrFun (Matrix.mulVec_cramer (M r e) fun _ => 1) i
  have h' : (M r e).mulVec (cr r e) i = (M r e).det := by rw [cr, h]; simp
  rw [mul_M] at h'
  have h2 : ((cr r e 0 * px r e i ^ 2 + cr r e 1 * pz r e i ^ 2 + cr r e 2 * px r e i + cr r e 3 * pz r e i : ℤ) : ℝ) = (M r e).det := by rw [h']
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow] at h2
  simp only [co]
  field_simp
  linarith

theorem co_size {r : ℕ} (hr : 0 < r) {e : Fin 4 → ℤ × ℤ} (he : Small r e) :
    |co r e 0 * r ^ 2 - 1| ≤ 1 / 10 ∧ |co r e 1 * r ^ 2 - 1| ≤ 1 / 10 ∧ |co r e 2 * r| ≤ 1 / 10 ∧ |co r e 3 * r| ≤ 1 / 10 := by
  have R : (0 : ℝ) < r := by exact_mod_cast hr
  have h := size hr he ![co r e 0 - 1 / r ^ 2, co r e 1 - 1 / r ^ 2, co r e 2, co r e 3]
    (fun i => 1 - ((px r e i : ℝ) ^ 2 + (pz r e i : ℝ) ^ 2) / r ^ 2) (τ := 203 / 10000) (fun i => by
      obtain ⟨h1, h2⟩ := he i
      have h1' : 100 * |((e i).1 : ℝ)| ≤ r := by exact_mod_cast h1
      have h2' : 100 * |((e i).2 : ℝ)| ≤ r := by exact_mod_cast h2
      obtain ⟨p1, p2⟩ := abs_le.1 (show |((e i).1 : ℝ)| ≤ r / 100 by linarith)
      obtain ⟨p3, p4⟩ := abs_le.1 (show |((e i).2 : ℝ)| ≤ r / 100 by linarith)
      have s1 : ((e i).1 : ℝ) ^ 2 ≤ (r / 100) ^ 2 := by nlinarith
      have s2 : ((e i).2 : ℝ) ^ 2 ≤ (r / 100) ^ 2 := by nlinarith
      rw [one_sub_div (by positivity), abs_div, abs_of_pos (show (0 : ℝ) < r ^ 2 by positivity), div_le_iff₀ (by positivity)]
      have l1 := mul_le_mul_of_nonneg_left p1 R.le; have l2 := mul_le_mul_of_nonneg_left p2 R.le
      have l3 := mul_le_mul_of_nonneg_left p3 R.le; have l4 := mul_le_mul_of_nonneg_left p4 R.le
      have s3 := sq_nonneg ((e i).1 : ℝ); have s4 := sq_nonneg ((e i).2 : ℝ)
      fin_cases i <;> simp [px, pz, sx, sz] at * <;> rw [abs_le] <;> constructor <;> nlinarith)
    (fun i => by
      have := co_eq hr he i
      simp only [Matrix.cons_val]
      field_simp
      linear_combination (r : ℝ) ^ 2 * this)
  simp only [Matrix.cons_val] at h
  rw [show (co r e 0 - 1 / (r : ℝ) ^ 2) * r ^ 2 = co r e 0 * r ^ 2 - 1 by field_simp, show (co r e 1 - 1 / (r : ℝ) ^ 2) * r ^ 2 = co r e 1 * r ^ 2 - 1 by field_simp] at h
  have n0 := abs_nonneg (co r e 0 * (r : ℝ) ^ 2 - 1); have n1 := abs_nonneg (co r e 1 * (r : ℝ) ^ 2 - 1); have n2 := abs_nonneg (co r e 2 * r); have n3 := abs_nonneg (co r e 3 * r)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- the cap with the equation `a x^2 + b z^2 + c x + d z = 1` -/
noncomputable def mk (v : Fin 4 → ℝ) : Ell := ⟨v 0, v 1, 1 + v 2 ^ 2 / (4 * v 0) + v 3 ^ 2 / (4 * v 1), -v 2 / (2 * v 0), -v 3 / (2 * v 1)⟩

theorem mk_F {v : Fin 4 → ℝ} (h0 : 0 < v 0) (h1 : 0 < v 1) (x z : ℝ) : (mk v).F x z = v 0 * x ^ 2 + v 1 * z ^ 2 + v 2 * x + v 3 * z - 1 := by
  simp only [mk, Ell.F]; field_simp; ring

/-- the properties of a cap in the pool: its centre cell has the value -1, its region is small, and its integer rim points determine it -/
structure Nice (r : ℕ) (w : Ell) : Prop where
  la : 0 < w.la
  mu : 0 < w.mu
  rho : 0 < w.rho
  zero : w.F 0 0 = -1
  box : ∀ x z : ℝ, w.F x z ≤ 0 → |x| < 2 * r ∧ |z| < 2 * r
  rigid : ∀ e : Fin 5 → ℝ, (∀ m n : ℤ, w.F m n = 0 → ev e m n = 0) → ∃ k : ℝ, ∀ y s, ev e y s = k * w.F y s

theorem co_pos {r : ℕ} (hr : 0 < r) {e : Fin 4 → ℤ × ℤ} (he : Small r e) : 0 < co r e 0 ∧ 0 < co r e 1 := by
  obtain ⟨h0, h1, -, -⟩ := co_size hr he
  have R : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  constructor
  · exact pos_of_mul_pos_left (show 0 < co r e 0 * (r : ℝ) ^ 2 by linarith [(abs_le.1 h0).1]) R.le
  · exact pos_of_mul_pos_left (show 0 < co r e 1 * (r : ℝ) ^ 2 by linarith [(abs_le.1 h1).1]) R.le

theorem box_aux {a b g k X Z : ℝ} (h0 : |a - 1| ≤ 1 / 10) (h1 : |b - 1| ≤ 1 / 10) (h2 : |g| ≤ 1 / 10) (h3 : |k| ≤ 1 / 10) (h : a * X ^ 2 + b * Z ^ 2 + g * X + k * Z ≤ 1) : |X| < 2 := by
  obtain ⟨a1, -⟩ := abs_le.1 h0; obtain ⟨b1, -⟩ := abs_le.1 h1
  have e1 : -(1 / 10 * |X|) ≤ g * X := by
    have := neg_abs_le (g * X); rw [abs_mul] at this; nlinarith [abs_nonneg X]
  have e2 : -(1 / 10 * |Z|) ≤ k * Z := by
    have := neg_abs_le (k * Z); rw [abs_mul] at this; nlinarith [abs_nonneg Z]
  by_contra hc
  push Not at hc
  have x2 : X ^ 2 = |X| ^ 2 := (sq_abs X).symm
  have z2 : Z ^ 2 = |Z| ^ 2 := (sq_abs Z).symm
  nlinarith [abs_nonneg X, abs_nonneg Z, sq_nonneg (|Z| - 1 / 10), sq_nonneg X, sq_nonneg Z, mul_nonneg (show 0 ≤ a - 9 / 10 by linarith) (sq_nonneg X), mul_nonneg (show 0 ≤ b - 9 / 10 by linarith) (sq_nonneg Z)]

theorem on_rim {r : ℕ} (hr : 0 < r) {e : Fin 4 → ℤ × ℤ} (he : Small r e) (i : Fin 4) : (mk (co r e)).F (px r e i) (pz r e i) = 0 := by
  obtain ⟨h0, h1⟩ := co_pos hr he
  rw [mk_F h0 h1, co_eq hr he i, sub_self]

theorem nice {r : ℕ} (hr : 0 < r) {e : Fin 4 → ℤ × ℤ} (he : Small r e) : Nice r (mk (co r e)) := by
  obtain ⟨h0, h1⟩ := co_pos hr he
  obtain ⟨s0, s1, s2, s3⟩ := co_size hr he
  have R : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨h0, h1, by simp only [mk]; positivity, by rw [mk_F h0 h1]; ring, fun x z h => ?_, fun f hf => ?_⟩
  · rw [mk_F h0 h1] at h
    have k1 := box_aux s0 s1 s2 s3 (X := x / r) (Z := z / r) (by
      have : co r e 0 * (r : ℝ) ^ 2 * (x / r) ^ 2 + co r e 1 * (r : ℝ) ^ 2 * (z / r) ^ 2 + co r e 2 * r * (x / r) + co r e 3 * r * (z / r) = co r e 0 * x ^ 2 + co r e 1 * z ^ 2 + co r e 2 * x + co r e 3 * z := by
        field_simp
      linarith)
    have k2 := box_aux s1 s0 s3 s2 (X := z / r) (Z := x / r) (by
      have : co r e 1 * (r : ℝ) ^ 2 * (z / r) ^ 2 + co r e 0 * (r : ℝ) ^ 2 * (x / r) ^ 2 + co r e 3 * r * (z / r) + co r e 2 * r * (x / r) = co r e 0 * x ^ 2 + co r e 1 * z ^ 2 + co r e 2 * x + co r e 3 * z := by
        field_simp; ring
      linarith)
    rw [abs_div, abs_of_pos R, div_lt_iff₀ R] at k1 k2
    exact ⟨k1, k2⟩
  · refine ⟨-f 0, fun y s => ?_⟩
    have z := size hr he ![f 2 + f 0 * co r e 0, f 4 + f 0 * co r e 1, f 1 + f 0 * co r e 2, f 3 + f 0 * co r e 3] (fun _ => 0) (τ := 0) (by simp) fun i => by
      have a := hf _ _ (on_rim hr he i)
      have b := co_eq hr he i
      simp only [ev] at a
      simp only [Matrix.cons_val]
      linear_combination a + f 0 * b
    simp only [Matrix.cons_val] at z
    have R2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
    have zz : ∀ {x y : ℝ}, 0 < y → |x * y| ≤ 0 → x = 0 := fun hy h => (mul_eq_zero.1 (abs_nonpos_iff.1 h)).resolve_right hy.ne'
    have n0 := abs_nonneg ((f 2 + f 0 * co r e 0) * (r : ℝ) ^ 2); have n1 := abs_nonneg ((f 4 + f 0 * co r e 1) * (r : ℝ) ^ 2)
    have n2 := abs_nonneg ((f 1 + f 0 * co r e 2) * (r : ℝ)); have n3 := abs_nonneg ((f 3 + f 0 * co r e 3) * (r : ℝ))
    have z0 := zz R2 (show |(f 2 + f 0 * co r e 0) * (r : ℝ) ^ 2| ≤ 0 by linarith)
    have z1 := zz R2 (show |(f 4 + f 0 * co r e 1) * (r : ℝ) ^ 2| ≤ 0 by linarith)
    have z2 := zz R (show |(f 1 + f 0 * co r e 2) * (r : ℝ)| ≤ 0 by linarith)
    have z3 := zz R (show |(f 3 + f 0 * co r e 3) * (r : ℝ)| ≤ 0 by linarith)
    rw [mk_F h0 h1, ev]
    linear_combination y ^ 2 * z0 + s ^ 2 * z1 + y * z2 + s * z3

/-! ### 3. The integer points of one cap -/

theorem det_le {r : ℕ} (hr : 0 < r) {e : Fin 4 → ℤ × ℤ} (he : Small r e) : |(M r e).det| ≤ 6144 * (r : ℤ) ^ 8 := by
  have R : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hx : ∀ i, |px r e i| ≤ 2 * r ∧ |pz r e i| ≤ 2 * r := by
    intro i
    obtain ⟨h1, h2⟩ := he i
    have a1 : |sx i| ≤ 1 := by fin_cases i <;> simp [sx]
    have a2 : |sz i| ≤ 1 := by fin_cases i <;> simp [sz]
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (show (0 : ℤ) < r by linarith)]
      nlinarith [abs_nonneg (e i).1]
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (show (0 : ℤ) < r by linarith)]
      nlinarith [abs_nonneg (e i).2]
  have b : ∀ i j, AbsoluteValue.abs (M r e i j) ≤ 4 * (r : ℤ) ^ 2 := by
    intro i j
    obtain ⟨h1, h2⟩ := hx i
    show |M r e i j| ≤ _
    fin_cases j
    · show |px r e i ^ 2| ≤ _
      rw [abs_pow]; nlinarith [abs_nonneg (px r e i)]
    · show |pz r e i ^ 2| ≤ _
      rw [abs_pow]; nlinarith [abs_nonneg (pz r e i)]
    · show |px r e i| ≤ _
      nlinarith
    · show |pz r e i| ≤ _
      nlinarith
  have := Matrix.det_le b
  have h : |(M r e).det| ≤ _ := this
  refine h.trans (le_of_eq ?_)
  simp [Nat.factorial]; ring

/-- the integer points on one cap: at most `C r^η` -/
theorem few (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℕ, 0 < r → ∀ e, Small r e → ∀ S : Finset (ℤ × ℤ), (∀ p ∈ S, (mk (co r e)).F p.1 p.2 = 0) → (S.card : ℝ) ≤ C * (r : ℝ) ^ η := by
  obtain ⟨C, hC, hd⟩ := Conic.card_divisors_le (η / 128) (by positivity)
  let c0 : ℝ := 64 * 6144 ^ 8
  refine ⟨1 + 10 * (C * c0 ^ (η / 128)) ^ 2, by nlinarith [sq_nonneg (C * c0 ^ (η / 128))], fun r hr e he S hS => ?_⟩
  have R : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have D0 := det_ne hr he
  have DR : ((M r e).det : ℝ) ≠ 0 := by exact_mod_cast D0
  obtain ⟨p0, p1⟩ := co_pos hr he
  obtain ⟨s0, s1, s2, s3⟩ := co_size hr he
  have Dle := det_le hr he
  -- the coefficients are at most twice the determinant
  have cb : ∀ i, |cr r e i| ≤ 2 * |(M r e).det| := by
    have key : ∀ i, |co r e i| ≤ 2 → |cr r e i| ≤ 2 * |(M r e).det| := by
      intro i h
      rw [co, abs_div, div_le_iff₀ (abs_pos.2 DR)] at h
      exact_mod_cast h
    have R2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ R
    intro i
    apply key
    fin_cases i
    · show |co r e 0| ≤ 2
      rw [abs_of_pos p0]; have := (abs_le.1 s0).2; nlinarith
    · show |co r e 1| ≤ 2
      rw [abs_of_pos p1]; have := (abs_le.1 s1).2; nlinarith
    · show |co r e 2| ≤ 2
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < r by linarith)] at s2; nlinarith [abs_nonneg (co r e 2)]
    · show |co r e 3| ≤ 2
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < r by linarith)] at s3; nlinarith [abs_nonneg (co r e 3)]
  have pos : ∀ i, 0 < co r e i → 0 < (M r e).det * cr r e i := by
    intro i h
    have : (0 : ℝ) < (M r e).det * cr r e i := by
      have e1 : ((M r e).det : ℝ) * cr r e i = co r e i * ((M r e).det : ℝ) ^ 2 := by rw [co]; field_simp
      rw [e1]; positivity
    exact_mod_cast this
  have cd := Conic.ellipse_card (A := (M r e).det * cr r e 0) (B := (M r e).det * cr r e 1) (C := (M r e).det * cr r e 2) (D := (M r e).det * cr r e 3)
    (E := (M r e).det ^ 2) (pos 0 p0) (pos 1 p1) S fun p hp => by
      have h := hS p hp
      rw [mk_F p0 p1] at h
      simp only [co] at h
      have : (((M r e).det * cr r e 0 * p.1 ^ 2 + (M r e).det * cr r e 1 * p.2 ^ 2 + (M r e).det * cr r e 2 * p.1 + (M r e).det * cr r e 3 * p.2 : ℤ) : ℝ) = (((M r e).det ^ 2 : ℤ) : ℝ) := by
        simp only [Int.cast_add, Int.cast_mul, Int.cast_pow]
        field_simp at h
        linear_combination ((M r e).det : ℝ) * h
      exact_mod_cast this
  have A0 := pos 0 p0; have B0 := pos 1 p1
  have ab : ∀ i, |(M r e).det * cr r e i| ≤ 2 * |(M r e).det| ^ 2 := by
    intro i; rw [abs_mul]; nlinarith [cb i, abs_nonneg (M r e).det]
  have ab0 := ab 0; have ab1 := ab 1; have ab2 := ab 2; have ab3 := ab 3
  rw [abs_of_pos A0] at ab0
  rw [abs_of_pos B0] at ab1
  have E2 : (M r e).det ^ 2 = |(M r e).det| ^ 2 := (sq_abs _).symm
  have Dpos : 0 < |(M r e).det| := abs_pos.2 D0
  rw [E2] at cd
  generalize (M r e).det * cr r e 0 = A at *
  generalize (M r e).det * cr r e 1 = B at *
  generalize (M r e).det * cr r e 2 = C1 at *
  generalize (M r e).det * cr r e 3 = D1 at *
  generalize |(M r e).det| = δ at *
  have q2 : C1 ^ 2 ≤ (2 * δ ^ 2) ^ 2 := sq_le_sq' (abs_le.1 ab2).1 (abs_le.1 ab2).2
  have q3 : D1 ^ 2 ≤ (2 * δ ^ 2) ^ 2 := sq_le_sq' (abs_le.1 ab3).1 (abs_le.1 ab3).2
  have mb : B * (4 * A * B * δ ^ 2 + B * C1 ^ 2 + A * D1 ^ 2) ≤ 64 * δ ^ 8 := by
    have d2 : 0 < δ ^ 2 := by positivity
    have t1 : A * B ≤ (2 * δ ^ 2) * (2 * δ ^ 2) := mul_le_mul ab0 ab1 B0.le (by positivity)
    have t2 : B * C1 ^ 2 ≤ (2 * δ ^ 2) * (2 * δ ^ 2) ^ 2 := mul_le_mul ab1 q2 (sq_nonneg _) (by positivity)
    have t3 : A * D1 ^ 2 ≤ (2 * δ ^ 2) * (2 * δ ^ 2) ^ 2 := mul_le_mul ab0 q3 (sq_nonneg _) (by positivity)
    have t4 : 4 * A * B * δ ^ 2 ≤ 16 * δ ^ 6 := by nlinarith
    calc _ ≤ (2 * δ ^ 2) * (4 * A * B * δ ^ 2 + B * C1 ^ 2 + A * D1 ^ 2) := mul_le_mul_of_nonneg_right ab1 (by positivity)
      _ ≤ (2 * δ ^ 2) * (16 * δ ^ 6 + (2 * δ ^ 2) * (2 * δ ^ 2) ^ 2 + (2 * δ ^ 2) * (2 * δ ^ 2) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have mpos : 0 < B * (4 * A * B * δ ^ 2 + B * C1 ^ 2 + A * D1 ^ 2) := by positivity
  generalize B * (4 * A * B * δ ^ 2 + B * C1 ^ 2 + A * D1 ^ 2) = m at *
  have hm := hd m.toNat (by omega)
  have mR : ((m.toNat : ℕ) : ℝ) ≤ c0 * (r : ℝ) ^ 64 := by
    have e1 : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
      have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg mpos.le
      exact_mod_cast this
    have e2 : (m : ℝ) ≤ 64 * (δ : ℝ) ^ 8 := by exact_mod_cast mb
    have e3 : (δ : ℝ) ≤ 6144 * (r : ℝ) ^ 8 := by exact_mod_cast Dle
    have e4 : (0 : ℝ) ≤ δ := by exact_mod_cast Dpos.le
    rw [e1]
    calc (m : ℝ) ≤ 64 * (6144 * (r : ℝ) ^ 8) ^ 8 := e2.trans (by gcongr)
      _ = _ := by simp only [c0]; ring
  have rp : ((m.toNat : ℕ) : ℝ) ^ (η / 128) ≤ c0 ^ (η / 128) * (r : ℝ) ^ (η / 2) := by
    refine (Real.rpow_le_rpow (by positivity) mR (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2; push_cast; ring
  have τb : ((m.toNat.divisors.card : ℕ) : ℝ) ≤ C * c0 ^ (η / 128) * (r : ℝ) ^ (η / 2) := by
    refine hm.trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left rp (by linarith)
  have one : (1 : ℝ) ≤ (r : ℝ) ^ η := Real.one_le_rpow R hη.le
  have half : ((r : ℝ) ^ (η / 2)) ^ 2 = (r : ℝ) ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  calc (S.card : ℝ) ≤ 1 + 10 * ((m.toNat.divisors.card : ℕ) : ℝ) ^ 2 := by exact_mod_cast cd
    _ ≤ 1 + 10 * (C * c0 ^ (η / 128) * (r : ℝ) ^ (η / 2)) ^ 2 := by gcongr
    _ = 1 + 10 * (C * c0 ^ (η / 128)) ^ 2 * (r : ℝ) ^ η := by rw [mul_pow, half]; ring
    _ ≤ _ := by nlinarith

/-! ### 4. The pool -/

/-- **The pool.** For each `ε > 0` and all large `r` there are at least `r^(8-ε)` caps with the properties `Nice`. -/
theorem pool (ε : ℝ) (hε : 0 < ε) : ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → ∃ P : Finset Ell, (∀ w ∈ P, Nice r w) ∧ (r : ℝ) ^ (8 - ε) ≤ P.card := by
  classical
  obtain ⟨C, hC, hf⟩ := few (ε / 8) (by positivity)
  obtain ⟨r1, hr1⟩ := exists_nat_ge ((100 ^ 8 * C ^ 4) ^ (2 / ε))
  refine ⟨r1 + 1, fun r hr => ?_⟩
  have r0 : 0 < r := by omega
  have R : (1 : ℝ) ≤ r := by exact_mod_cast r0
  let q : ℕ := r / 100
  let I : Finset ℤ := Finset.Icc (-(q : ℤ)) q
  let T : Finset (Fin 4 → ℤ × ℤ) := Fintype.piFinset fun _ => I ×ˢ I
  have sm : ∀ e ∈ T, Small r e := by
    intro e he i
    have h := Fintype.mem_piFinset.1 he i
    obtain ⟨h1, h2⟩ := mem_product.1 h
    have h1 := abs_le.2 (mem_Icc.1 h1)
    have h2 := abs_le.2 (mem_Icc.1 h2)
    have : 100 * (q : ℤ) ≤ r := by simp only [q]; omega
    constructor <;> linarith
  let P := T.image fun e => mk (co r e)
  refine ⟨P, fun w hw => ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hw
    exact nice r0 (sm e he)
  -- the four points of a tuple
  have cT : ((T.card : ℕ) : ℝ) = (2 * q + 1 : ℝ) ^ 8 := by
    have : T.card = (2 * q + 1) ^ 8 := by
      have cI : I.card = 2 * q + 1 := by simp only [I, Int.card_Icc]; omega
      simp only [T, Fintype.card_piFinset, card_product, cI, prod_const, card_univ, Fintype.card_fin]; ring
    rw [this]; push_cast; ring
  have q1 : (r : ℝ) / 100 ≤ 2 * q + 1 := by
    have : r < 100 * (q + 1) := by simp only [q]; omega
    have : (r : ℝ) < 100 * (q + 1) := by exact_mod_cast this
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    rw [div_le_iff₀ (by norm_num)]; linarith
  let B : ℕ := ⌊C * (r : ℝ) ^ (ε / 8)⌋₊
  have fib : T.card ≤ B ^ 4 * P.card := by
    refine card_le_mul_card_image T _ fun w hw => ?_
    obtain ⟨e0, he0, rfl⟩ := mem_image.1 hw
    let L : Finset (ℤ × ℤ) := (Finset.Icc (-(2 * r : ℤ)) (2 * r) ×ˢ Finset.Icc (-(2 * r : ℤ)) (2 * r)).filter fun p => (mk (co r e0)).F p.1 p.2 = 0
    have cL : L.card ≤ B := Nat.le_floor (hf r r0 e0 (sm e0 he0) L fun p hp => (mem_filter.1 hp).2)
    calc _ ≤ (Fintype.piFinset fun _ : Fin 4 => L).card := by
          refine card_le_card_of_injOn (fun e i => (px r e i, pz r e i)) (fun e he => ?_) fun e _ e' _ h => ?_
          · obtain ⟨heT, heq⟩ := mem_filter.1 he
            refine Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨?_, ?_⟩
            · have h := on_rim r0 (sm e heT) i
              obtain ⟨b1, b2⟩ := (nice r0 (sm e heT)).box _ _ h.le
              have b1' : |px r e i| < 2 * r := by exact_mod_cast b1
              have b2' : |pz r e i| < 2 * r := by exact_mod_cast b2
              exact mem_product.2 ⟨mem_Icc.2 (abs_le.1 b1'.le), mem_Icc.2 (abs_le.1 b2'.le)⟩
            · rw [← heq]; exact on_rim r0 (sm e heT) i
          · funext i
            have h := congrFun h i
            simp only [Prod.mk.injEq, px, pz] at h
            exact Prod.ext (by linarith [h.1]) (by linarith [h.2])
      _ = L.card ^ 4 := by simp [Fintype.card_piFinset]
      _ ≤ _ := Nat.pow_le_pow_left cL 4
  have fib' : (2 * q + 1 : ℝ) ^ 8 ≤ (C * (r : ℝ) ^ (ε / 8)) ^ 4 * P.card := by
    rw [← cT]
    have h : ((T.card : ℕ) : ℝ) ≤ (B : ℝ) ^ 4 * P.card := by exact_mod_cast fib
    refine h.trans ?_
    have : (B : ℝ) ≤ C * (r : ℝ) ^ (ε / 8) := Nat.floor_le (by positivity)
    gcongr
  have pw : ((r : ℝ) ^ (ε / 8)) ^ 4 = (r : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have large : 100 ^ 8 * C ^ 4 ≤ (r : ℝ) ^ (ε / 2) := by
    have h1 : (100 ^ 8 * C ^ 4) ^ (2 / ε) ≤ (r : ℝ) := hr1.trans (by exact_mod_cast (by omega : r1 ≤ r))
    calc (100 ^ 8 * C ^ 4 : ℝ) = ((100 ^ 8 * C ^ 4) ^ (2 / ε)) ^ (ε / 2) := by
          rw [← Real.rpow_mul (by positivity)]; field_simp; simp
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have R0 : (0 : ℝ) < r := by linarith
  have e8 : (r : ℝ) ^ (8 - ε) * (r : ℝ) ^ ε = (r : ℝ) ^ 8 := by
    rw [← Real.rpow_add R0, ← Real.rpow_natCast]; congr 1; push_cast; ring
  have ee : (r : ℝ) ^ (ε / 2) * (r : ℝ) ^ (ε / 2) = (r : ℝ) ^ ε := by rw [← Real.rpow_add R0]; congr 1; ring
  have low : (r : ℝ) ^ 8 ≤ (r : ℝ) ^ ε * P.card := by
    have h1 : ((r : ℝ) / 100) ^ 8 ≤ (2 * q + 1 : ℝ) ^ 8 := by gcongr
    have h2 := h1.trans fib'
    rw [mul_pow, pw, div_pow, div_le_iff₀ (by positivity)] at h2
    calc (r : ℝ) ^ 8 ≤ _ := h2
      _ = (100 ^ 8 * C ^ 4) * ((r : ℝ) ^ (ε / 2) * P.card) := by ring
      _ ≤ (r : ℝ) ^ (ε / 2) * ((r : ℝ) ^ (ε / 2) * P.card) := by gcongr
      _ = _ := by rw [← ee]; ring
  rw [← e8, mul_comm] at low
  exact le_of_mul_le_mul_left low (by positivity)

end UniquePolytopes.Strength.Pool

#print axioms UniquePolytopes.Strength.Pool.pool
