/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Grid

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE SYSTEM WITH EXACTLY K+1 SOLUTIONS. For numbers K, N and each s <= K a system `Sys0` with N1 = 36 K + 100 + N, M1 = 100 K + 100, the same places of the further columns and the same signs of all caps for all s.
Alpha = 7/17 and beta = 14/19 are the roots of 323 u^2 - 371 u + 98. For s <= K put t_j = alpha for j < s, t_j = beta for j >= s (j < K). With P = P_j = 27 + 36 j and R = P + t_j the further columns are R, R+4, R+12, R+28 (j < K) and P - 20 + (2 t_j - t_(j+1)) (j+1 < K). The numbers 2t_j - t_(j+1) are 7/17, 28/323 or 14/19, all in (0,1), because the pair (beta, alpha) does not occur. S cap of j: F = 323 u^2 - 371 u + 98 + v (v - 51), u = x - P, v = z - Q_j, Q_j = 100 j + 10. At u = 0, 1, 2 it is (v-2)(v-49), (v-1)(v-50), (v-24)(v-27); at x = R it is v (v-51); at all other columns u <= -1 or u >= 3 and F >= 792 - 650.25 > 0. Chord cap [x1,x2 | x3,x4] with x1 < x3 < x4 < x2, x1 + x2 = x3 + x4, 2(x4 - x3) <= x2 - x1 and the centre row T: F = (x-x1)(x-x2)/((x3-x1)(x2-x3)) + (z-T)^2. In the row T it is 0 at x1, x2; in the rows T+1, T-1 it is a positive multiple of (x-x3)(x-x4); in the other rows it is > 0. Nine chord caps for each j, in the rows Q_j + 52 + 4 i (i = 1..9): the caps [m-4, R+4 | m, R] for m = P-1, P and [P-3, R+4 | R, P+1]; [R, m+12 | m, R+12] for m = P+6, P+7; [R, m+28 | m, R+28] for m = P+14, P+15; and for j+1 < K the caps [W, R' | R+4, R+12] and [W, R'+12 | R, R+28], W = P - 20 + 2t_j - t_(j+1), R' = P + 36 + t_(j+1). Rows of different caps are two apart. A quadratic form e0 + e1 x + e2 x^2 + e3 z + e4 z^2 that is 0 at the rim cells of a cap is e4 F (four cells are enough in both cases).

Notes on the statements. The end facts `sys`, `code`, `far` are the hypotheses for all K, N and all s (also s > K, where all t_j are alpha). The one block of numbers (323, 371, 98, the offsets o1..o4) is the same for all j.

=== STATEMENTS
* tv, frs, SS : The numbers of the system. `tv s j` is 7/17 for j < s and 14/19 for j >= s. `SS K` is the set of the places of the further columns, `frs s` their fractional parts. The lemmas give the signs of the chord caps and of the S caps 323 u^2 - 371 u + 98 + v (v - 51).
* ch_I3 : a quadratic form that is 0 at four rim cells
* sc_I3 : a quadratic form that is 0 at four rim cells of the S cap
-/

/-! # Classes: sys

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith

namespace PT4.Cls

/-! ## 1. The numbers of the further columns -/
/-- the number of the name j in the solution s: alpha before s, beta from s on -/
noncomputable def tv (s : ℕ) (j : ℤ) : ℝ := if j < s then 7 / 17 else 14 / 19

/-- the number of the further column at the place p -/
noncomputable def frs (s : ℕ) (p : ℤ) : ℝ :=
  if p % 36 = 27 then tv s ((p - 27) / 36) else if p % 36 = 31 then tv s ((p - 31) / 36) else if p % 36 = 3 then tv s ((p - 39) / 36)
  else if p % 36 = 19 then tv s ((p - 55) / 36) else if p % 36 = 7 then 2 * tv s ((p - 7) / 36) - tv s ((p - 7) / 36 + 1) else 1 / 2

theorem tv_or (s : ℕ) (j : ℤ) : tv s j = 7 / 17 ∨ tv s j = 14 / 19 := by unfold tv; split_ifs <;> simp

theorem tv_bd (s : ℕ) (j : ℤ) : 2 / 5 < tv s j ∧ tv s j < 3 / 4 := by rcases tv_or s j with h | h <;> rw [h] <;> norm_num

theorem tv_two (s : ℕ) (j : ℤ) : 0 < 2 * tv s j - tv s (j + 1) ∧ 2 * tv s j - tv s (j + 1) < 1 := by
  unfold tv; split_ifs <;> first | (norm_num; done) | (exfalso; omega)

theorem fr_ok (s : ℕ) : Fr (frs s) := by
  intro p
  unfold frs
  split_ifs
  · have := tv_bd s ((p - 27) / 36); constructor <;> linarith
  · have := tv_bd s ((p - 31) / 36); constructor <;> linarith
  · have := tv_bd s ((p - 39) / 36); constructor <;> linarith
  · have := tv_bd s ((p - 55) / 36); constructor <;> linarith
  · exact tv_two s _
  · norm_num

/-- the places -/
def SS (K : ℕ) : Finset ℕ := (Finset.range (36 * K + 36)).filter fun p =>
  (p % 36 = 27 ∧ p / 36 < K) ∨ (p % 36 = 31 ∧ p / 36 < K) ∨ (p % 36 = 3 ∧ 1 ≤ p / 36 ∧ p / 36 ≤ K) ∨ (p % 36 = 19 ∧ 1 ≤ p / 36 ∧ p / 36 ≤ K) ∨ (p % 36 = 7 ∧ p / 36 + 1 < K)

theorem mem_SS {K p : ℕ} : p ∈ SS K ↔ ∃ j, j < K ∧ (p = 27 + 36 * j ∨ p = 31 + 36 * j ∨ p = 39 + 36 * j ∨ p = 55 + 36 * j ∨ (p = 7 + 36 * j ∧ j + 1 < K)) := by
  simp only [SS, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h0, h | h | h | h | h⟩
    · exact ⟨p / 36, by omega, by omega⟩
    · exact ⟨p / 36, by omega, by omega⟩
    · exact ⟨p / 36 - 1, by omega, by omega⟩
    · exact ⟨p / 36 - 1, by omega, by omega⟩
    · exact ⟨p / 36, by omega, by omega⟩
  · rintro ⟨j, hj, h⟩; omega

theorem SS_lt {K N : ℕ} : ∀ p ∈ SS K, p < 36 * K + 100 + N := by intro p hp; obtain ⟨j, h, k⟩ := mem_SS.1 hp; omega

theorem SS_od {K : ℕ} : ∀ p ∈ SS K, p % 12 = 3 ∨ p % 12 = 7 := by intro p hp; obtain ⟨j, h, k⟩ := mem_SS.1 hp; omega

/-- the place of the name j and the first row of its S cap -/
def pj (j : ℕ) : ℤ := 27 + 36 * j

def qj (j : ℕ) : ℤ := 10 + 100 * j

section

variable (s j : ℕ)

theorem V1 : vl (frs s) (2 * pj j + 1) = pj j + tv s j := by
  rw [vl_odd]; unfold frs pj; rw [ite_eq_left (by omega)]; congr 2; omega

theorem V9 : vl (frs s) (2 * pj j + 9) = pj j + 4 + tv s j := by
  rw [show 2 * pj j + 9 = 2 * (pj j + 4) + 1 by ring, vl_odd]; unfold frs pj
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; congr 2; omega

theorem V25 : vl (frs s) (2 * pj j + 25) = pj j + 12 + tv s j := by
  rw [show 2 * pj j + 25 = 2 * (pj j + 12) + 1 by ring, vl_odd]; unfold frs pj
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; congr 2; omega

theorem V57 : vl (frs s) (2 * pj j + 57) = pj j + 28 + tv s j := by
  rw [show 2 * pj j + 57 = 2 * (pj j + 28) + 1 by ring, vl_odd]; unfold frs pj
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; congr 2; omega

theorem Vm : vl (frs s) (2 * pj j + -39) = pj j - 20 + (2 * tv s j - tv s (j + 1)) := by
  rw [show 2 * pj j + -39 = 2 * (pj j - 20) + 1 by ring, vl_odd]; unfold frs pj
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (27 + 36 * (j : ℤ) - 20 - 7) / 36 = j by omega]; push_cast; ring

theorem V73 : vl (frs s) (2 * pj j + 73) = pj j + 36 + tv s (j + 1) := by
  have := V1 s (j + 1)
  rw [show 2 * pj j + 73 = 2 * pj (j + 1) + 1 by unfold pj; push_cast; ring, this]; unfold pj; push_cast; ring_nf

theorem V97 : vl (frs s) (2 * pj j + 97) = pj j + 48 + tv s (j + 1) := by
  have := V25 s (j + 1)
  rw [show 2 * pj j + 97 = 2 * pj (j + 1) + 25 by unfold pj; push_cast; ring, this]; unfold pj; push_cast; ring_nf

theorem Ve (fr : ℤ → ℝ) (p m : ℤ) : vl fr (2 * p + 2 * m) = p + m := by rw [← mul_add, vl_even]; push_cast; ring

end

/-! ## 2. The chord caps -/
/-- the chord cap [x1, x2 | x3, .] with the centre row T -/
noncomputable def chord (x1 x2 x3 T : ℝ) : Ell := ⟨1 / ((x3 - x1) * (x2 - x3)), 1, (x2 - x1) ^ 2 / 4 / ((x3 - x1) * (x2 - x3)), (x1 + x2) / 2, T⟩

/-- the conditions on the four numbers of a chord cap -/
structure Ch (x1 x2 x3 x4 : ℝ) : Prop where
  a : x1 < x3
  b : x3 < x4
  c : x4 < x2
  e : x1 + x2 = x3 + x4
  g : 2 * (x4 - x3) ≤ x2 - x1

theorem chord_F (x1 x2 x3 T X z : ℝ) : (chord x1 x2 x3 T).F X z = (X - x1) * (X - x2) / ((x3 - x1) * (x2 - x3)) + (z - T) ^ 2 := by
  unfold chord Ell.F; ring

section

variable {x1 x2 x3 x4 T X z : ℝ}

theorem Ch.D (h : Ch x1 x2 x3 x4) : 0 < (x3 - x1) * (x2 - x3) := mul_pos (by linarith [h.a]) (by linarith [h.b, h.c])

theorem div_sign {u D : ℝ} (hD : 0 < D) : (u / D < 0 ↔ u < 0) ∧ (u / D = 0 ↔ u = 0) :=
  ⟨by rw [div_lt_iff₀ hD, zero_mul], by rw [div_eq_zero_iff]; exact ⟨fun k => k.resolve_right hD.ne', Or.inl⟩⟩

theorem two_sign {a b : ℝ} (h : a < b) : ((X - a) * (X - b) < 0 ↔ a < X ∧ X < b) ∧ ((X - a) * (X - b) = 0 ↔ X = a ∨ X = b) :=
  ⟨(prod_sign h).1, by rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]⟩

theorem ch0 (h : Ch x1 x2 x3 x4) : ((chord x1 x2 x3 T).F X T < 0 ↔ x1 < X ∧ X < x2) ∧ ((chord x1 x2 x3 T).F X T = 0 ↔ X = x1 ∨ X = x2) := by
  have e : (chord x1 x2 x3 T).F X T = (X - x1) * (X - x2) / ((x3 - x1) * (x2 - x3)) := by rw [chord_F]; ring
  rw [e, (div_sign h.D).1, (div_sign h.D).2]
  exact two_sign (by linarith [h.a, h.b, h.c])

theorem ch1 (h : Ch x1 x2 x3 x4) (hz : (z - T) ^ 2 = 1) : ((chord x1 x2 x3 T).F X z < 0 ↔ x3 < X ∧ X < x4) ∧ ((chord x1 x2 x3 T).F X z = 0 ↔ X = x3 ∨ X = x4) := by
  have e : (chord x1 x2 x3 T).F X z = (X - x3) * (X - x4) / ((x3 - x1) * (x2 - x3)) := by
    rw [chord_F, hz, eq_div_iff h.D.ne', add_mul, div_mul_cancel₀ _ h.D.ne']
    have : x4 = x1 + x2 - x3 := by linarith [h.e]
    rw [this]; ring
  rw [e, (div_sign h.D).1, (div_sign h.D).2]
  exact two_sign h.b

theorem ch_far (h : Ch x1 x2 x3 x4) (hz : 4 ≤ (z - T) ^ 2) : 0 < (chord x1 x2 x3 T).F X z := by
  have D := h.D
  have k : -4 < (X - x1) * (X - x2) / ((x3 - x1) * (x2 - x3)) := by
    rw [lt_div_iff₀ D]
    have e4 : x4 = x1 + x2 - x3 := by linarith [h.e]
    have a := h.a; have b := h.b; have c := h.c; have g := h.g
    rw [e4] at b c g
    nlinarith [sq_nonneg (2 * X - x1 - x2), mul_pos (sub_pos.2 a) (sub_pos.2 c), mul_nonneg (sub_nonneg.2 g) (sub_nonneg.2 g), mul_pos (sub_pos.2 a) (sub_pos.2 b)]
  rw [chord_F]; linarith

theorem ch_right (h : Ch x1 x2 x3 x4) (hX : x2 < X) : 0 < (chord x1 x2 x3 T).F X z := by
  rw [chord_F]
  have : 0 < (X - x1) * (X - x2) / ((x3 - x1) * (x2 - x3)) := div_pos (mul_pos (by linarith [h.a, h.b, h.c]) (by linarith)) h.D
  nlinarith [sq_nonneg (z - T)]

/-- a quadratic form that is 0 at four rim cells -/
theorem ch_I3 (h : Ch x1 x2 x3 x4) (e : Fin 5 → ℝ) (h1 : e 0 + e 1 * x1 + e 2 * x1 ^ 2 + e 3 * T + e 4 * T ^ 2 = 0) (h2 : e 0 + e 1 * x2 + e 2 * x2 ^ 2 + e 3 * T + e 4 * T ^ 2 = 0)
    (h3 : e 0 + e 1 * x3 + e 2 * x3 ^ 2 + e 3 * (T + 1) + e 4 * (T + 1) ^ 2 = 0) (h4 : e 0 + e 1 * x3 + e 2 * x3 ^ 2 + e 3 * (T - 1) + e 4 * (T - 1) ^ 2 = 0) :
    ∃ k : ℝ, ∀ x z : ℝ, e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = k * (chord x1 x2 x3 T).F x z := by
  have e3 : e 3 = -2 * T * e 4 := by linear_combination (h3 - h4) / 2
  have e1 : e 1 = -(e 2) * (x1 + x2) := by
    have k : (x1 - x2) * (e 1 + e 2 * (x1 + x2)) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 k with k | k
    · exact absurd k (by have := h.a; have := h.b; have := h.c; intro q; linarith)
    · linarith
  have e0 : e 0 = e 2 * x1 * x2 + e 4 * T ^ 2 := by rw [e1, e3] at h1; linear_combination h1
  have e2 : e 2 = e 4 / ((x3 - x1) * (x2 - x3)) := by
    rw [eq_div_iff h.D.ne']; rw [e0, e1, e3] at h3; linear_combination -h3
  refine ⟨e 4, fun x z => ?_⟩
  rw [chord_F, e0, e1, e3, e2]; ring

end

/-! ## 3. The S caps -/
/-- the S cap: 323 u^2 - 371 u + 98 + v (v - 51), u = x - P, v = z - Q -/
noncomputable def scap (P Q : ℝ) : Ell := ⟨323, 1, 371 ^ 2 / 1292 - 98 + 2601 / 4, P + 371 / 646, Q + 51 / 2⟩

theorem scap_F (P Q X z : ℝ) : (scap P Q).F X z = 323 * (X - P) ^ 2 - 371 * (X - P) + 98 + (z - Q) * (z - Q - 51) := by
  unfold scap Ell.F; ring

theorem sc_side {P Q X z : ℝ} (h : X ≤ P - 1 ∨ P + 3 ≤ X) : 0 < (scap P Q).F X z := by
  rw [scap_F]
  have a : 792 ≤ 323 * (X - P) ^ 2 - 371 * (X - P) + 98 := by rcases h with h | h <;> nlinarith
  nlinarith [sq_nonneg (2 * (z - Q) - 51)]

theorem sc_far {P Q X z : ℝ} (h : z ≤ Q - 1 ∨ Q + 52 ≤ z) : 0 < (scap P Q).F X z := by
  rw [scap_F]
  have a : -9 < 323 * (X - P) ^ 2 - 371 * (X - P) + 98 := by nlinarith [sq_nonneg (646 * (X - P) - 371)]
  have b : 52 ≤ (z - Q) * (z - Q - 51) := by rcases h with h | h <;> nlinarith
  linarith

theorem tv_root (s : ℕ) (j : ℤ) : 323 * tv s j ^ 2 - 371 * tv s j + 98 = 0 := by rcases tv_or s j with h | h <;> rw [h] <;> norm_num

/-- a quadratic form that is 0 at four rim cells of the S cap -/
theorem sc_I3 {P Q : ℝ} (e : Fin 5 → ℝ) (h1 : e 0 + e 1 * P + e 2 * P ^ 2 + e 3 * (Q + 2) + e 4 * (Q + 2) ^ 2 = 0) (h2 : e 0 + e 1 * P + e 2 * P ^ 2 + e 3 * (Q + 49) + e 4 * (Q + 49) ^ 2 = 0)
    (h3 : e 0 + e 1 * (P + 1) + e 2 * (P + 1) ^ 2 + e 3 * (Q + 1) + e 4 * (Q + 1) ^ 2 = 0) (h4 : e 0 + e 1 * (P + 2) + e 2 * (P + 2) ^ 2 + e 3 * (Q + 24) + e 4 * (Q + 24) ^ 2 = 0) :
    ∀ x z : ℝ, e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = e 4 * (scap P Q).F x z := by
  have e3 : e 3 = -(2 * Q + 51) * e 4 := by linear_combination (h2 - h1) / 47
  have e2 : e 2 = 323 * e 4 := by rw [e3] at h1 h3 h4; linear_combination (h4 - 2 * h3 + h1) / 2
  have e1 : e 1 = -(2 * P * 323 + 371) * e 4 := by rw [e3, e2] at h1 h3; linear_combination h3 - h1
  have e0 : e 0 = (323 * P ^ 2 + 371 * P + 98 + Q ^ 2 + 51 * Q) * e 4 := by rw [e3, e2, e1] at h1; linear_combination h1
  intro x z
  rw [scap_F, e0, e1, e3, e2]; ring

end PT4.Cls
