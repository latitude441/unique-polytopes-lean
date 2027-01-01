/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.HubSix.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

The table. For a parameter n there are points s_0, .., s_14, A_k (2k <= n + 1), Z_k (2k <= n) and linear forms f_0, .., f_20, L_k (k >= 1, 2k + 2 <= n), M_k (k >= 3, 2k + 1 <= n), Om, and W for even n or U for odd n. The incidences of the forms f_i with all points are a fixed finite list. The other incidences are: L_k with s_0, s_1, A_(k+1), A_(k+2), Z_k, Z_(k+1); M_k with s_2, s_3, A_k, A_(k+1), Z_k, Z_(k+1); Om with s_1, s_2, s_4, s_5, s_9, s_10, Z_(floor(n/2)), and also with s_8 if n < 8; W with s_0, s_2, s_3, A_(n/2), Z_(n/2); U with s_0, s_1, s_2, A_((n+1)/2), Z_((n-1)/2). Vectors x_v and h_f in R^5 realize the table for n (Real) if h_f . x_v >= 0 for all present f and v, with the value 0 exactly for the incident pairs.

The model. Let H, D, s be real numbers in three short intervals around 1.942419, 4.204527, 0.049205 (the condition Bx: the half-widths are at most 10^(-17)) that satisfy three polynomial equations E1 = E2 = E3 = 0. Put w = H + D, and define two sequences by c_0 = (1, 0), c_(k+1) = (-D c_k'', c_k' + w c_k'') and S_0 = (0, 0), S_(k+1) = S_k + c_k. Then A_k = (1, S_k, S_k) and Z_k = (1, S_(k+1), S_k). The points s_j and the forms f_i are explicit vectors whose coordinates are polynomials in H, D, s. With the three vectors chi = (0, 1, H - D^2 s, -(1 + s), -(H(1 + s) + D s)), cw = (0, 0, 0, 1, H), cu = (0, 1, H - D^2 s, 0, 0) and m = floor(n/2) the far forms are Om(v) = (chi . Z_m) v_0 - chi . v, W(v) = (cw . A_m) v_0 - cw . v, U(v) = (cu . Z_m) v_0 - cu . v.

real. One goes through the types of pairs.
(1) f_i and s_j: the zeros of the list are polynomial identities modulo E1, E2, E3 (zS); the other values are positive by interval arithmetic with rational end points (pS). f_i and A_k or Z_k: the zeros are identities (zA, zZ and the identities for f_0, f_1 on all A_k and f_2, f_3 on all Z_k). The other values are positive for all k: for small k by interval arithmetic, and for the larger k because the sequence of values satisfies u_(k+2) = w u_(k+1) - D u_k + const and grows (pA, pZ).
(2) L_k and M_k: on the points A_j and Z_j their values are a function B(k, j) of the sequence which is >= 0 with the value 0 exactly for j = k and j = k + 1, with a shift of the indices (Bv_nonneg, for D > 0 and w - D - 1 >= 0). They are 0 at s_0, s_1 and at s_2, s_3 by the formulas, and positive at the other s_j (pL, pM).
(3) Om on s_j: chi . s_j = 0 and (s_j)_0 = 0 for j = 1, 2, 4, 5, 9, 10. For s_8 the identity (chi . Z_3)(s_8)_0 = chi . s_8 holds (chi_y6). For n = 6, 7 the index m is 3, and the value is 0. For n >= 8, m > 3, chi . Z_m > chi . Z_3 by monotonicity (chi_mono), and (s_8)_0 > 0, so the value is positive. For the other j the value with m = 3 is positive by interval arithmetic, and it does not decrease with m, because (s_j)_0 >= 0 (Om_s).
(4) W and U on s_j: the same argument with cw and cu, starting at the index 3 (W_s, U_s).
(5) Om on Z_j is chi . Z_m - chi . Z_j, which is 0 for j = m and positive for j < m. Om on A_j is chi . Z_m - chi . A_j, positive because chi . A_0 < chi . Z_0 and chi . A_(i+1) < chi . Z_i. W on A_j and on Z_j is cw . A_m - cw . A_j, since cw . Z_j = cw . A_j. U on Z_j is cu . Z_m - cu . Z_j, and U on A_(i+1) is cu . Z_m - cu . Z_i. The three sequences are strictly increasing.

model. A solution of E1 = E2 = E3 = 0 in the box exists (theorem sol of an imported file). Apply real.

=== STATEMENTS
* real : Let H, D, s be real numbers with |H - 1.942419299156577680342141159189528980| <= 10^(-21), |D - 4.204526622318936838237428782330401619| <= 10^(-18), |s - 0.049204835667406831726009447094337453| <= 10^(-17), and with E1(H, D, s) = E2(H, D, s) = E3(H, D, s) = 0 for the three defining polynomials. Then for every natural number n >= 6 the explicit vectors of the points and forms for (H, D, s) realize the table with the parameter n: for each form f that is present (f_i for i < 21; L_k for k >= 1, 2k + 2 <= n; M_k for k >= 3, 2k + 1 <= n; Om; W for n even; U for n odd) and each point v that is present (s_i for i < 15; A_k for 2k <= n + 1; Z_k for 2k <= n) one has h_f . x_v >= 0, and h_f . x_v = 0 if and only if v is incident to f in the table. In this table s_8 is incident to Om exactly if n < 8.
  Reader verdict: FAITHFUL
* model : For every natural number n >= 6 there are vectors x_v in R^5 for the points and h_f in R^5 for the forms that realize the table with the parameter n, in the sense of real: h_f . x_v >= 0 for all present f and v, with equality exactly for the incident pairs.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4
namespace HubS
open HubN

/-- the finite table for the far forms at the base index 3 (the length n does not occur) -/
def chkO3 : Bool := (List.range 15).all fun j => (([1, 2, 4, 5, 8, 9, 10] : List ℕ).contains j || lo (isub (imul (dotI Bchi (CZ 3)) (PL j).p0) (dotI Bchi (PL j)))) &&
  (([0, 2, 3] : List ℕ).contains j || lo (isub (imul (dotI Bcw (CA 3)) (PL j).p0) (dotI Bcw (PL j)))) &&
  (decide (j < 3) || lo (isub (imul (dotI Bcu (CZ 3)) (PL j).p0) (dotI Bcu (PL j)))) && (decide (j ≠ 8) || lo (PL j).p0)
theorem okO3 : chkO3 = true := by decide +kernel

section
variable {H D s : ℝ}

set_option maxHeartbeats 1600000 in
/-- y6 lies on the far form with the base index 3 (the second condition of the start) -/
theorem chi_y6 : (chi H D s ⬝ᵥ PZ (H + D) D 3) * Pt H D s (.s 8) 0 - chi H D s ⬝ᵥ Pt H D s (.s 8) = 0 := by
  show (chi H D s ⬝ᵥ PZ (H + D) D 3) * pt8 H D s 0 - chi H D s ⬝ᵥ pt8 H D s = 0
  rw [PZ3, chi, pt8, dotv, dotv]
  show _ * _ - _ = (0 : ℝ)
  simp only [Matrix.cons_val_zero]
  ring

theorem Om_s (B : Bx H D s) (n : ℕ) (hn : 6 ≤ n) (j : ℕ) (hj : j < 15) :
    0 ≤ Omf H D s n ⬝ᵥ Pt H D s (.s j) ∧ (Omf H D s n ⬝ᵥ Pt H D s (.s j) = 0 ↔ (([1, 2, 4, 5, 9, 10] : List ℕ).contains j || (decide (j = 8) && decide (n < 8))) = true) := by
  have m3 : chi H D s ⬝ᵥ PZ (H + D) D 3 ≤ chi H D s ⬝ᵥ PZ (H + D) D (n / 2) := (chi_mono B).monotone (show 3 ≤ n / 2 by omega)
  have g := all_get okO3 j hj
  refine sgn (fun h => ?_) (fun h => ?_)
  · rcases (Bool.or_eq_true _ _).mp h with h1 | h1
    · rw [Omf_dot]
      have h' : j ∈ [1, 2, 4, 5, 9, 10] := by simpa using h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl | rfl | rfl | rfl | rfl
      · show _ * (0 : ℝ) - chi H D s ⬝ᵥ pt1 H D s = 0
        rw [chi1]; ring
      · show _ * (0 : ℝ) - chi H D s ⬝ᵥ pt2 H D s = 0
        rw [chi2]; ring
      · show _ * (0 : ℝ) - chi H D s ⬝ᵥ pt4 H D s = 0
        rw [chi4]; ring
      · show _ * (0 : ℝ) - chi H D s ⬝ᵥ pt5 H D s = 0
        rw [chi5]; ring
      · show _ * (0 : ℝ) - chi H D s ⬝ᵥ pt9 H D s = 0
        rw [chi9]; ring
      · show _ * (0 : ℝ) - chi H D s ⬝ᵥ pt10 H D s = 0
        rw [chi10]; ring
    · obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h1
      obtain rfl : j = 8 := of_decide_eq_true h2
      have h4 : n < 8 := of_decide_eq_true h3
      rw [Omf_dot, show n / 2 = 3 by omega]
      exact chi_y6
  · obtain ⟨h1, h2⟩ := (Bool.or_eq_false_iff).mp h
    by_cases h8 : j = 8
    · subst h8
      have h3 : 8 ≤ n := by
        by_contra hc
        exact absurd h2 (by simp; omega)
      simp only [Bool.and_eq_true] at g
      have g2 : lo (PL 8).p0 = true := by simpa using g.2
      have p0 : 0 < Pt H D s (.s 8) 0 := (mP B 8 hj).1.pos g2
      have q : chi H D s ⬝ᵥ PZ (H + D) D 3 < chi H D s ⬝ᵥ PZ (H + D) D (n / 2) := chi_mono B (show 3 < n / 2 by omega)
      have r := mul_lt_mul_of_pos_right q p0
      have e := chi_y6 (H := H) (D := D) (s := s)
      rw [Omf_dot]; linarith
    · have h1' : (([1, 2, 4, 5, 8, 9, 10] : List ℕ).contains j) = false := by
        have a : ∀ j < 15, j ≠ 8 → ([1, 2, 4, 5, 9, 10] : List ℕ).contains j = false → ([1, 2, 4, 5, 8, 9, 10] : List ℕ).contains j = false := by decide
        exact a j hj h8 h1
      simp only [h1', Bool.false_or, Bool.and_eq_true] at g
      have p := (((mchi B).dot (mCZ B 3 (by norm_num) (by norm_num))).mul (mP B j hj).1).sub ((mchi B).dot (mP B j hj)) |>.pos g.1.1.1
      have r := mul_le_mul_of_nonneg_right m3 (y0 B j hj)
      rw [Omf_dot]; linarith

theorem W_s (B : Bx H D s) (n : ℕ) (hn : 6 ≤ n) (j : ℕ) (hj : j < 15) :
    0 ≤ Wf H D n ⬝ᵥ Pt H D s (.s j) ∧ (Wf H D n ⬝ᵥ Pt H D s (.s j) = 0 ↔ ([0, 2, 3] : List ℕ).contains j = true) := by
  refine sgn (fun h => ?_) (fun h => ?_)
  · rw [Wf_dot]
    have h' : j ∈ [0, 2, 3] := by simpa using h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl
    · show _ * (0 : ℝ) - cw H ⬝ᵥ pt0 H D s = 0
      rw [cw, pt0, dotv]; ring
    · show _ * (0 : ℝ) - cw H ⬝ᵥ pt2 H D s = 0
      rw [cw, pt2, dotv]; ring
    · show _ * (0 : ℝ) - cw H ⬝ᵥ pt3 H D s = 0
      rw [cw, pt3, dotv]; ring
  · have g := all_get okO3 j hj
    simp only [h, Bool.false_or, Bool.and_eq_true] at g
    have p := (((mcw B).dot (mCA B 3 (by norm_num) (by norm_num))).mul (mP B j hj).1).sub ((mcw B).dot (mP B j hj)) |>.pos g.1.1.2
    have q : cw H ⬝ᵥ PA (H + D) D 3 ≤ cw H ⬝ᵥ PA (H + D) D (n / 2) := (cw_mono B).monotone (show 3 ≤ n / 2 by omega)
    have r := mul_le_mul_of_nonneg_right q (y0 B j hj)
    rw [Wf_dot]; linarith

theorem U_s (B : Bx H D s) (n : ℕ) (hn : 6 ≤ n) (j : ℕ) (hj : j < 15) :
    0 ≤ Uf H D s n ⬝ᵥ Pt H D s (.s j) ∧ (Uf H D s n ⬝ᵥ Pt H D s (.s j) = 0 ↔ decide (j < 3) = true) := by
  refine sgn (fun h => ?_) (fun h => ?_)
  · rw [Uf_dot]
    have h' : j < 3 := of_decide_eq_true h
    interval_cases j
    · show _ * (0 : ℝ) - cu H D s ⬝ᵥ pt0 H D s = 0
      rw [cu, pt0, dotv]; ring
    · show _ * (0 : ℝ) - cu H D s ⬝ᵥ pt1 H D s = 0
      rw [cu, pt1, dotv]; ring
    · show _ * (0 : ℝ) - cu H D s ⬝ᵥ pt2 H D s = 0
      rw [cu, pt2, dotv]; ring
  · have g := all_get okO3 j hj
    simp only [h, Bool.false_or, Bool.and_eq_true] at g
    have p := (((mcu B).dot (mCZ B 3 (by norm_num) (by norm_num))).mul (mP B j hj).1).sub ((mcu B).dot (mP B j hj)) |>.pos g.1.2
    have q : cu H D s ⬝ᵥ PZ (H + D) D 3 ≤ cu H D s ⬝ᵥ PZ (H + D) D (n / 2) := (cu_mono B).monotone (show 3 ≤ n / 2 by omega)
    have r := mul_le_mul_of_nonneg_right q (y0 B j hj)
    rw [Uf_dot]; linarith

/-- the explicit model realizes the table for every n >= 6 -/
theorem real (B : Bx H D s) (e1 : E1 H D s = 0) (e2 : E2 H D s = 0) (e3 : E3 H D s = 0) (n : ℕ) (hn : 6 ≤ n) : Real n (Pt H D s) (Fo H D s n) := by
  have hD := B.D0
  have hw := B.w0
  rintro (i | k | k | _ | _ | _) (j | j | j) hf hv
  · exact sgn (fun h => zS e1 e2 e3 i j hf (by simpa [Inc] using h)) (fun h => pS B i j hf hv h)
  · show 0 ≤ fo H D s i ⬝ᵥ PA (H + D) D j ∧ (fo H D s i ⬝ᵥ PA (H + D) D j = 0 ↔ (if i ≤ 1 then true else (tA i).contains j) = true)
    by_cases h1 : i ≤ 1
    · rw [ite_eq_left h1]
      refine sgn (fun _ => ?_) (fun h => absurd h (by decide))
      interval_cases i
      · exact z0_A H D s j
      · exact z1_A H D s j
    · rw [ite_eq_right h1]
      exact sgn (fun h => zA i j hf (by simpa using h)) (fun h => pA B i hf (by omega) j h)
  · show 0 ≤ fo H D s i ⬝ᵥ PZ (H + D) D j ∧ (fo H D s i ⬝ᵥ PZ (H + D) D j = 0 ↔ (if i = 2 ∨ i = 3 then true else (tZ i).contains j) = true)
    by_cases h1 : i = 2 ∨ i = 3
    · rw [ite_eq_left h1]
      refine sgn (fun _ => ?_) (fun h => absurd h (by decide))
      rcases h1 with rfl | rfl
      · exact z2_Z H D s j
      · exact z3_Z H D s j
    · rw [ite_eq_right h1]
      push_neg at h1
      exact sgn (fun h => zZ i j hf (by simpa using h)) (fun h => pZ B i hf h1.1 h1.2 j h)
  · refine sgn (fun h => ?_) (fun h => ?_)
    · have h' : j < 2 := of_decide_eq_true h
      interval_cases j
      · show Lf (H + D) D k ⬝ᵥ pt0 H D s = 0
        rw [Lf, pt0, dotv]; ring
      · show Lf (H + D) D k ⬝ᵥ pt1 H D s = 0
        rw [Lf, pt1, dotv]; ring
    · exact pL B j hv (by have := of_decide_eq_false h; omega) k hf.1
  · show 0 ≤ Lf (H + D) D k ⬝ᵥ PA (H + D) D j ∧ (Lf (H + D) D k ⬝ᵥ PA (H + D) D j = 0 ↔ decide (j = k + 1 ∨ j = k + 2) = true)
    rw [Lf_A, decide_eq_true_iff]
    exact Bv_nonneg hD hw (k + 1) j
  · show 0 ≤ Lf (H + D) D k ⬝ᵥ PZ (H + D) D j ∧ (Lf (H + D) D k ⬝ᵥ PZ (H + D) D j = 0 ↔ decide (j = k ∨ j = k + 1) = true)
    rw [Lf_Z, decide_eq_true_iff]
    obtain ⟨a, b⟩ := Bv_nonneg hD hw (k + 1) (j + 1)
    exact ⟨a, b.trans ⟨fun h => by omega, fun h => by omega⟩⟩
  · refine sgn (fun h => ?_) (fun h => ?_)
    · have h' : j = 2 ∨ j = 3 := of_decide_eq_true h
      rcases h' with rfl | rfl
      · show Mf (H + D) D k ⬝ᵥ pt2 H D s = 0
        rw [Mf, pt2, dotv]; ring
      · show Mf (H + D) D k ⬝ᵥ pt3 H D s = 0
        rw [Mf, pt3, dotv]; ring
    · have h' := of_decide_eq_false h
      push_neg at h'
      exact pM B j hv h'.1 h'.2 k hf.1
  · show 0 ≤ Mf (H + D) D k ⬝ᵥ PA (H + D) D j ∧ (Mf (H + D) D k ⬝ᵥ PA (H + D) D j = 0 ↔ decide (j = k ∨ j = k + 1) = true)
    rw [Mf_A, decide_eq_true_iff]
    exact Bv_nonneg hD hw k j
  · show 0 ≤ Mf (H + D) D k ⬝ᵥ PZ (H + D) D j ∧ (Mf (H + D) D k ⬝ᵥ PZ (H + D) D j = 0 ↔ decide (j = k ∨ j = k + 1) = true)
    rw [Mf_Z, decide_eq_true_iff]
    exact Bv_nonneg hD hw k j
  · exact Om_s B n hn j hv
  · have hj : 2 * j ≤ n + 1 := hv
    refine sgn (fun h => absurd h Bool.false_ne_true) (fun _ => ?_)
    show 0 < Omf H D s n ⬝ᵥ PA (H + D) D j
    rw [Omf_dot, show PA (H + D) D j 0 = 1 from rfl, mul_one, sub_pos]
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact (chi_A B 0).trans_le ((chi_mono B).monotone (Nat.zero_le _))
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact (chi_A' B i).trans_le ((chi_mono B).monotone (show i ≤ n / 2 by omega))
  · have hj : 2 * j ≤ n := hv
    show 0 ≤ Omf H D s n ⬝ᵥ PZ (H + D) D j ∧ (Omf H D s n ⬝ᵥ PZ (H + D) D j = 0 ↔ decide (j = n / 2) = true)
    rw [Omf_dot, show PZ (H + D) D j 0 = 1 from rfl, mul_one]
    refine sgn (fun h => ?_) (fun h => ?_)
    · rw [of_decide_eq_true h, sub_self]
    · have h' := of_decide_eq_false h
      exact sub_pos.mpr (chi_mono B (show j < n / 2 by omega))
  · exact W_s B n hn j hv
  · have hj : 2 * j ≤ n + 1 := hv
    have hf' : n % 2 = 0 := hf
    show 0 ≤ Wf H D n ⬝ᵥ PA (H + D) D j ∧ (Wf H D n ⬝ᵥ PA (H + D) D j = 0 ↔ decide (2 * j = n) = true)
    rw [Wf_dot, show PA (H + D) D j 0 = 1 from rfl, mul_one]
    refine sgn (fun h => ?_) (fun h => ?_)
    · have h' := of_decide_eq_true h
      rw [show n / 2 = j by omega, sub_self]
    · have h' := of_decide_eq_false h
      exact sub_pos.mpr (cw_mono B (show j < n / 2 by omega))
  · have hj : 2 * j ≤ n := hv
    have hf' : n % 2 = 0 := hf
    show 0 ≤ Wf H D n ⬝ᵥ PZ (H + D) D j ∧ (Wf H D n ⬝ᵥ PZ (H + D) D j = 0 ↔ decide (2 * j = n) = true)
    rw [Wf_dot, cw_Z, show PZ (H + D) D j 0 = 1 from rfl, mul_one]
    refine sgn (fun h => ?_) (fun h => ?_)
    · have h' := of_decide_eq_true h
      rw [show n / 2 = j by omega, sub_self]
    · have h' := of_decide_eq_false h
      exact sub_pos.mpr (cw_mono B (show j < n / 2 by omega))
  · exact U_s B n hn j hv
  · have hj : 2 * j ≤ n + 1 := hv
    have hf' : n % 2 = 1 := hf
    show 0 ≤ Uf H D s n ⬝ᵥ PA (H + D) D j ∧ (Uf H D s n ⬝ᵥ PA (H + D) D j = 0 ↔ decide (2 * j = n + 1) = true)
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · refine sgn (fun h => absurd (of_decide_eq_true h) (by omega)) (fun _ => ?_)
      have a0 : cu H D s ⬝ᵥ PA (H + D) D 0 = 0 := by rw [PA0, cu, dotv]; ring
      have a1 : cu H D s ⬝ᵥ PZ (H + D) D 0 = 1 := by rw [PZ0, cu, dotv]; ring
      have m : cu H D s ⬝ᵥ PZ (H + D) D 0 ≤ cu H D s ⬝ᵥ PZ (H + D) D (n / 2) := (cu_mono B).monotone (Nat.zero_le _)
      rw [Uf_dot, a0, show PA (H + D) D 0 0 = 1 from rfl]; linarith
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Uf_dot, cu_A, show PA (H + D) D (i + 1) 0 = 1 from rfl, mul_one]
      refine sgn (fun h => ?_) (fun h => ?_)
      · have h' := of_decide_eq_true h
        rw [show n / 2 = i by omega, sub_self]
      · have h' := of_decide_eq_false h
        exact sub_pos.mpr (cu_mono B (show i < n / 2 by omega))
  · have hj : 2 * j ≤ n := hv
    have hf' : n % 2 = 1 := hf
    show 0 ≤ Uf H D s n ⬝ᵥ PZ (H + D) D j ∧ (Uf H D s n ⬝ᵥ PZ (H + D) D j = 0 ↔ decide (2 * j + 1 = n) = true)
    rw [Uf_dot, show PZ (H + D) D j 0 = 1 from rfl, mul_one]
    refine sgn (fun h => ?_) (fun h => ?_)
    · have h' := of_decide_eq_true h
      rw [show n / 2 = j by omega, sub_self]
    · have h' := of_decide_eq_false h
      exact sub_pos.mpr (cu_mono B (show j < n / 2 by omega))
end

/-- EXISTENCE for every length -/
theorem model (n : ℕ) (hn : 6 ≤ n) : ∃ (x : V → E5) (h : F → E5), Real n x h := by
  obtain ⟨H, D, s, a, b, c, e1, e2, e3⟩ := sol
  exact ⟨_, _, real ⟨a, b, c⟩ e1 e2 e3 n hn⟩

end HubS
end PT4
