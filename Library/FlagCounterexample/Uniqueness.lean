/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagCounterexample.Poly
public import Library.NumberFields.ProjectiveUniqueness
public import Library.NumberFields.Down

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 12.6 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", the part on projective uniqueness, as a general criterion (theorem projUnique). The special polytopes of the paper are obtained elsewhere from this criterion and from Lemma 12.3.

Objects. The grid, the caps C_i and C0, the open cells, the vertices v_i, u_j and the caps, their vectors vec(v) in R^5, the points pol(v) in R^4 and the special points are those of the file on the polytope. The columns are the integers 0, .., n - 1 with n = N1 + 101, the rows are 0, .., m - 1 with m = M1 + 101, and the indices are cyclic. The value of e in R^5 at ((x, x'), (z, z')) is e_0 + e_1 x + e_2 x' + e_3 z + e_4 z'.

face_form. An affine function on R^4 is the restriction of a linear form on R x R^4 to the points (1, p).
dual5. Expand e in the unit vectors.
val_add_one, ne_val. These are statements on the residues modulo n and their representatives 0, .., n - 1.

Edges (edge_form). Let h be a linear form on R^5 with the coefficients h_0, .., h_4. Suppose that h is 0 at the vectors of v_k, u_(r-1), u_r and positive at the vectors of v_(k-1), v_(k+1). These vectors are (i(i + 1), -(2i + 1), 1, 0, 0) and (j(j + 1), 0, 0, -(2j + 1), 1) (vecV, vecU). Subtract the relations: h_1 - k h_0 > 0 and (k + 1)h_0 - h_1 > 0. So h_0 > 0 and y = h_1/h_0 is in (k, k + 1). The relations also give h_2 = h_0((2k + 1)y - k(k + 1)), h_3 = h_0 r and h_4 = h_0 r^2. So h is h_0 times the value at the point with the first coordinate y on the side from (k, k^2) to (k + 1, (k + 1)^2), together with (r, r^2).

Kernels (kerV, kerU). Let y in R^5 be 0 at all open cells in the columns s and s + 1. The column s has three open cells, so the polynomial in z is 0, that is, y_3 = y_4 = 0, and y_0 + y_1 s + y_2 s^2 = 0. The column s + 1 has an open cell, which gives one more relation, and y is a multiple of vec(v_s). The same holds for the rows.

vecV, vecU. By the definition of the sides, as the side with the index m < n - 1 is (x - m)(x - m - 1).

projUnique. Let w be a polytope in R^4 with a combinatorial isomorphism from pol to w.
(1) For each open cell the vertices incident to it are a face of pol, so also a face of w. This gives a linear form on R x R^4 that is >= 0 at the points (1, w) and is 0 exactly for the incident vertices.
(2) The layout gives three domino caps in all rows and columns except three consecutive ones, connected open cells, and the caps that the theorem on the integer points needs. By this theorem there is a linear bijection Psi from R x R^4 to R^5 such that each form of (1) is a positive multiple of the value at its cell, after Psi. Put e_v = Psi(1, w_v). At each open cell the value of e_v is >= 0, and it is 0 exactly if v is incident to the cell.
(3) For each vertex v that is not a cap C_i with i not in K, e_v is a multiple of vec(v): use kerV, kerU and the kernel statement for caps. The factor is positive, because there is an open cell that is not incident to v, where both have positive values.
(4) For each special point s its set of vertices is a face of pol, so of w. Its form, moved by Psi, is a linear form h on R^5. By (3) it is 0 at v_(k_s), u_(r_s - 1), u_(r_s) and positive at the neighbours of v_(k_s). By the edge computation h is a positive multiple of the value at a point with some first coordinate y_s in (k_s, k_s + 1) on the same edge. So the vectors e of the caps c1_s and c2_s are 0 at this point.
(5) Consider the vectors e of the caps C_i. For i in K they are positive multiples of C_i by (3). At the special places y_s they are 0 as in (4). At a cell (t, z) with t <= N1, z <= M1 where all C_j are >= 0 the cell is open; if C_i is not 0 there, then the cell is not incident to C_i, so the value of e is > 0 by (2). These are the assumptions of the rigidity hypothesis, so e is a positive multiple of C_i for i not in K also.
(6) So e_v = l_v vec(v) with l_v > 0 for all vertices. By the chart theta, vec(v) = hgt(vec(v)) theta(1, pol(v)). The linear bijection "theta, then the inverse of Psi" maps (1, pol(v)) to (1, w_v) divided by l_v hgt(vec(v)), which is a positive multiple. So w is projectively isomorphic to pol along the given isomorphism.

=== STATEMENTS
* face_form : Let w be a family of points in R^4 and Z a face of w (the set of the labels where some affine function that is >= 0 at all points is 0). Then there is a linear form H on R x R^4 such that for all labels j: H(1, w_j) >= 0, and H(1, w_j) = 0 if and only if j is in Z.
  Reader verdict: FAITHFUL
* dual5 : For each linear form f on R^5 and each e in R^5: f(e) is the sum of e_i f(b_i) over i = 0, .., 4, where b_i is the unit vector with the number i.
  Reader verdict: FAITHFUL
* val_add_one : Let n > 1 and s a residue modulo n, with the representative s' in 0, .., n - 1. The representative of s + 1 is s' + 1 if s' + 1 < n, and 0 otherwise.
  Reader verdict: FAITHFUL
* ne_val : If a and b are different residues modulo n (n not 0), then their representatives in 0, .., n - 1 are different as real numbers.
  Reader verdict: FAITHFUL
* vecV : For a natural number k with k + 1 < N1 + 101 the vector of the side v_k is (k(k + 1), -(2k + 1), 1, 0, 0).
  Reader verdict: FAITHFUL
* vecU : For a natural number k with k + 1 < M1 + 101 the vector of the side u_k is (k(k + 1), 0, 0, -(2k + 1), 1).
  Reader verdict: FAITHFUL
* projUnique : Let the system conditions hold for the caps C_i with no additional columns and with the set K, and let the conditions on the special points s (x_s, k_s, r_s, c1_s, c2_s) hold. Assume the following rigidity hypothesis: for all real numbers y_s with k_s < y_s < k_s + 1 and all vectors e_i in R^5 such that (i) for each i in K, e_i is a positive multiple of vec(C_i); (ii) for each s, the vectors with the indices c1_s and c2_s have the value 0 at the point ((y_s, (2k_s + 1)y_s - k_s(k_s + 1)), (r_s, r_s^2)); (iii) for each i and all natural numbers t <= N1, z <= M1 with C_j(t, z) >= 0 for all j and C_i(t, z) not 0, the value of e_i at ((t, t^2), (z, z^2)) is > 0; one has for each i not in K that e_i is a positive multiple of vec(C_i). Then the family pol in R^4 is projectively unique: for each finite type of labels, each polytope w in R^4 with these labels and each bijection of the labels that maps the faces of pol exactly to the faces of w, there are a linear bijection g of R x R^4 and positive numbers a_v with g(1, pol(v)) = a_v (1, w_v) for all v. (The labels of w form a finite type; the number of special points and of caps is not restricted in this statement.)
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module PT4.Red PT4.Arith

namespace PT4.Acn

theorem face_form {κ : Type} {w : κ → Fin 4 → ℝ} {Z : Set κ} (h : PU6.IsFace w Z) :
    ∃ H : Dual ℝ (ℝ × (Fin 4 → ℝ)), ∀ j, 0 ≤ H ((1 : ℝ), w j) ∧ (H ((1 : ℝ), w j) = 0 ↔ j ∈ Z) := PT4.Arith.puFaceForm h

theorem dual5 (φ : Dual ℝ (Fin 5 → ℝ)) (e : Fin 5 → ℝ) :
    φ e = e 0 * φ (Pi.single 0 1) + e 1 * φ (Pi.single 1 1) + e 2 * φ (Pi.single 2 1) + e 3 * φ (Pi.single 3 1) + e 4 * φ (Pi.single 4 1) := PT4.Arith.dual5 φ e

/-- a form that kills v_k, u_(r-1), u_r and is positive at v_(k-1), v_(k+1) belongs to a point of the open grid edge -/
theorem edge_form {h0 h1 h2 h3 h4 k r : ℝ} (hk : 1 ≤ k) (hr : 1 ≤ r) (a0 : k * (k + 1) * h0 - (2 * k + 1) * h1 + h2 = 0)
    (a1 : 0 < (k - 1) * k * h0 - (2 * k - 1) * h1 + h2) (a2 : 0 < (k + 1) * (k + 2) * h0 - (2 * k + 3) * h1 + h2)
    (b0 : (r - 1) * r * h0 - (2 * r - 1) * h3 + h4 = 0) (b1 : r * (r + 1) * h0 - (2 * r + 1) * h3 + h4 = 0) :
    0 < h0 ∧ k < h1 / h0 ∧ h1 / h0 < k + 1 ∧ h2 = h0 * ((2 * k + 1) * (h1 / h0) - k * (k + 1)) ∧ h3 = h0 * r ∧ h4 = h0 * r ^ 2 := by
  have p1 : 0 < h1 - k * h0 := by linarith
  have p2 : 0 < (k + 1) * h0 - h1 := by linarith
  have h : 0 < h0 := by linarith
  have e3 : h3 = h0 * r := by linear_combination (b0 - b1) / 2
  refine ⟨h, ?_, ?_, ?_, e3, ?_⟩
  · rw [lt_div_iff₀ h]; linarith
  · rw [div_lt_iff₀ h]; linarith
  · field_simp; linear_combination a0
  · linear_combination b1 + (2 * r + 1) * e3

section

variable {ι : Type} {N1 M1 : ℕ} {C : ι → Ell} {K : ι → Prop}

theorem TT_smul (t : ZMod (nn N1 ∅)) (r : ZMod (mm M1)) (c : ℝ) (e : Fin 5 → ℝ) : TT N1 M1 ∅ t r (c • e) = c * TT N1 M1 ∅ t r e := by
  simp only [TT, T, Pi.smul_apply, smul_eq_mul]; ring

/-! ## 1. Kernels -/
theorem three_zero {a b c x y z : ℝ} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) (e1 : a + x * b + x ^ 2 * c = 0) (e2 : a + y * b + y ^ 2 * c = 0) (e3 : a + z * b + z ^ 2 * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have q1 : b + c * (x + y) = 0 := by
    have k : (x - y) * (b + c * (x + y)) = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.1 k).resolve_left (sub_ne_zero.2 h1)
  have q2 : b + c * (x + z) = 0 := by
    have k : (x - z) * (b + c * (x + z)) = 0 := by linear_combination e1 - e3
    exact (mul_eq_zero.1 k).resolve_left (sub_ne_zero.2 h2)
  have hc : c = 0 := by
    have k : (y - z) * c = 0 := by linear_combination q1 - q2
    exact (mul_eq_zero.1 k).resolve_left (sub_ne_zero.2 h3)
  have hb : b = 0 := by rw [hc] at q1; linarith
  exact ⟨by rw [hb, hc] at e1; linarith, hb, hc⟩

/-- a side is known from two of its values -/
theorem two_zero {n i j : ℕ} (hi : i < n) (hj : j = if i + 1 < n then i + 1 else 0) (h1 : 1 < n) {a b c : ℝ} (e1 : a + (i : ℝ) * b + (i : ℝ) ^ 2 * c = 0) (e2 : a + (j : ℝ) * b + (j : ℝ) ^ 2 * c = 0) :
    ∃ l : ℝ, a = l * side n (fun t => (t : ℝ)) i 0 ∧ b = l * side n (fun t => (t : ℝ)) i 1 ∧ c = l * side n (fun t => (t : ℝ)) i 2 := by
  by_cases h : i + 1 < n
  · rw [if_pos h] at hj
    subst hj
    push_cast at e2
    have hb : b = -(c * (2 * i + 1)) := by linear_combination e2 - e1
    refine ⟨c, ?_, ?_, ?_⟩ <;> simp only [side, h, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> push_cast
    · rw [hb] at e1; linear_combination e1
    · rw [hb]; ring
    · ring
  · rw [if_neg h] at hj
    subst hj
    have ha : a = 0 := by simpa using e2
    have i0 : (i : ℝ) ≠ 0 := by
      have : i ≠ 0 := by omega
      exact_mod_cast this
    have hb : b = -(c * i) := by
      have k : (i : ℝ) * (b + c * i) = 0 := by rw [ha] at e1; linear_combination e1
      have := (mul_eq_zero.1 k).resolve_left i0
      linarith
    refine ⟨-c, ?_, ?_, ?_⟩ <;> simp only [side, h, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> push_cast
    · rw [ha]; ring
    · rw [hb]; ring
    · ring

theorem val_add_one {n : ℕ} [NeZero n] (h1 : 1 < n) (s : ZMod n) : (s + 1).val = if s.val + 1 < n then s.val + 1 else 0 := PT4.Arith.puValSucc h1 s

theorem ne_val {n : ℕ} [NeZero n] {a b : ZMod n} (h : a ≠ b) : ((a.val : ℕ) : ℝ) ≠ ((b.val : ℕ) : ℝ) := by
  exact_mod_cast val_inj h

theorem kerV (hA : Sys N1 M1 ∅ C K) (s : ZMod (nn N1 ∅)) (y : Fin 5 → ℝ) (h : ∀ t r, ok N1 M1 ∅ C t r → (t = s ∨ t = s + 1) → TT N1 M1 ∅ t r y = 0) :
    ∃ l : ℝ, y = l • vec N1 M1 ∅ C (.inl s) := by
  obtain ⟨r1, o1, -, -⟩ := col_free hA s 0 0
  obtain ⟨r2, o2, n21, -⟩ := col_free hA s r1 r1
  obtain ⟨r3, o3, n31, n32⟩ := col_free hA s r1 r2
  obtain ⟨r4, o4, -, -⟩ := col_free hA (s + 1) 0 0
  have e1 := h s r1 o1 (Or.inl rfl)
  have e2 := h s r2 o2 (Or.inl rfl)
  have e3 := h s r3 o3 (Or.inl rfl)
  have e4 := h (s + 1) r4 o4 (Or.inr rfl)
  simp only [TT, T, pt, col0 (ZMod.val_lt s), col0 (ZMod.val_lt (s + 1))] at e1 e2 e3 e4
  obtain ⟨z0, z3, z4⟩ := three_zero (a := y 0 + (s.val : ℝ) * y 1 + (s.val : ℝ) ^ 2 * y 2) (b := y 3) (c := y 4) (ne_val n21.symm) (ne_val n31.symm) (ne_val n32.symm)
    (by linear_combination e1) (by linear_combination e2) (by linear_combination e3)
  obtain ⟨l, h0, h1, h2⟩ := two_zero (ZMod.val_lt s) (val_add_one (n := nn N1 ∅) (by simp only [nn]; omega) s) (by simp only [nn]; omega) z0
    (by rw [z3, z4] at e4; linear_combination e4)
  refine ⟨l, ?_⟩
  ext j
  fin_cases j
  · show y 0 = l * side (nn N1 ∅) (col N1 ∅) s.val 0; rw [side_col]; exact h0
  · show y 1 = l * side (nn N1 ∅) (col N1 ∅) s.val 1; rw [side_col]; exact h1
  · show y 2 = l * side (nn N1 ∅) (col N1 ∅) s.val 2; rw [side_col]; exact h2
  · show y 3 = l * 0; rw [z3, mul_zero]
  · show y 4 = l * 0; rw [z4, mul_zero]

theorem kerU (hA : Sys N1 M1 ∅ C K) (j : ZMod (mm M1)) (y : Fin 5 → ℝ) (h : ∀ t r, ok N1 M1 ∅ C t r → (r = j ∨ r = j + 1) → TT N1 M1 ∅ t r y = 0) :
    ∃ l : ℝ, y = l • vec N1 M1 ∅ C (.inr (.inl j)) := by
  obtain ⟨t1, o1, -, -⟩ := row_free hA j 0 0
  obtain ⟨t2, o2, n21, -⟩ := row_free hA j t1 t1
  obtain ⟨t3, o3, n31, n32⟩ := row_free hA j t1 t2
  obtain ⟨t4, o4, -, -⟩ := row_free hA (j + 1) 0 0
  have e1 := h t1 j o1 (Or.inl rfl)
  have e2 := h t2 j o2 (Or.inl rfl)
  have e3 := h t3 j o3 (Or.inl rfl)
  have e4 := h t4 (j + 1) o4 (Or.inr rfl)
  simp only [TT, T, pt, col0 (ZMod.val_lt t1), col0 (ZMod.val_lt t2), col0 (ZMod.val_lt t3), col0 (ZMod.val_lt t4)] at e1 e2 e3 e4
  obtain ⟨z0, z3, z4⟩ := three_zero (a := y 0 + (j.val : ℝ) * y 3 + (j.val : ℝ) ^ 2 * y 4) (b := y 1) (c := y 2) (ne_val n21.symm) (ne_val n31.symm) (ne_val n32.symm)
    (by linear_combination e1) (by linear_combination e2) (by linear_combination e3)
  obtain ⟨l, h0, h1, h2⟩ := two_zero (ZMod.val_lt j) (val_add_one (n := mm M1) (by simp only [mm]; omega) j) (by simp only [mm]; omega) z0
    (by rw [z3, z4] at e4; linear_combination e4)
  refine ⟨l, ?_⟩
  ext i
  fin_cases i
  · exact h0
  · show y 1 = l * 0; rw [z3, mul_zero]
  · show y 2 = l * 0; rw [z4, mul_zero]
  · exact h1
  · exact h2

/-! ## 2. Integer names of rows and columns -/
def ia (N1 : ℕ) (k : ℤ) : ZMod (nn N1 ∅) := ((k.toNat : ℕ) : ZMod (nn N1 ∅))

def ib (M1 : ℕ) (k : ℤ) : ZMod (mm M1) := ((k.toNat : ℕ) : ZMod (mm M1))

theorem ia_val {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ (N1 : ℤ) + 100) : ((ia N1 k).val : ℤ) = k := by
  have lt : k.toNat < nn N1 ∅ := by simp only [nn, Finset.card_empty]; omega
  unfold ia; rw [ZMod.val_natCast_of_lt lt]; exact Int.toNat_of_nonneg h0

theorem ib_val {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ (M1 : ℤ) + 100) : ((ib M1 k).val : ℤ) = k := by
  have lt : k.toNat < mm M1 := by simp only [mm]; omega
  unfold ib; rw [ZMod.val_natCast_of_lt lt]; exact Int.toNat_of_nonneg h0

theorem lay_of (hA : Sys N1 M1 ∅ C K) {R : List (ℤ × ℤ)} (hR : ∀ a b, (a, b) ∈ R → 0 ≤ a ∧ a ≤ (N1 : ℤ) + 100 ∧ 0 ≤ b ∧ b ≤ (M1 : ℤ) + 100) (h : HasRim N1 M1 ∅ C R) :
    ∃ c, Lay (ok N1 M1 ∅ C) (rim N1 M1 ∅ C) (ia N1) (ib M1) c R := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun p hp => ?_⟩
  obtain ⟨a0, a1, b0, b1⟩ := hR p.1 p.2 hp
  have hr : rim N1 M1 ∅ C c (ia N1 p.1) (ib M1 p.2) := by
    show (cap N1 M1 ∅ C c).F (col N1 ∅ (ia N1 p.1).val) ((ib M1 p.2).val : ℝ) = 0
    have e1 : ((ia N1 p.1).val : ℝ) = p.1 := by exact_mod_cast ia_val a0 a1
    have e2 : ((ib M1 p.2).val : ℝ) = p.2 := by exact_mod_cast ib_val b0 b1
    rw [col0 (ZMod.val_lt _), e1, e2]; exact hc p hp
  exact ⟨rim_ok hA _ _ _ hr, hr⟩

theorem vecV {m : ℕ} (h : m + 1 < nn N1 ∅) : vec N1 M1 ∅ C (.inl ((m : ℕ) : ZMod (nn N1 ∅))) = ![(m : ℝ) * (m + 1), -(2 * m + 1), 1, 0, 0] := by
  have v : ((m : ℕ) : ZMod (nn N1 ∅)).val = m := ZMod.val_natCast_of_lt (by omega)
  ext j
  fin_cases j
  · show side (nn N1 ∅) (col N1 ∅) _ 0 = _; rw [side_col, v]; simp [side, h]
  · show side (nn N1 ∅) (col N1 ∅) _ 1 = _; rw [side_col, v]; simp [side, h]; ring
  · show side (nn N1 ∅) (col N1 ∅) _ 2 = _; rw [side_col, v]; simp [side, h]
  · rfl
  · rfl

theorem vecU {m : ℕ} (h : m + 1 < mm M1) : vec N1 M1 ∅ C (.inr (.inl ((m : ℕ) : ZMod (mm M1)))) = ![(m : ℝ) * (m + 1), 0, 0, -(2 * m + 1), 1] := by
  have v : ((m : ℕ) : ZMod (mm M1)).val = m := ZMod.val_natCast_of_lt (by omega)
  ext j
  fin_cases j
  · show side (mm M1) (fun k => (k : ℝ)) _ 0 = _; rw [v]; simp [side, h]
  · rfl
  · rfl
  · show side (mm M1) (fun k => (k : ℝ)) _ 1 = _; rw [v]; simp [side, h]; ring
  · show side (mm M1) (fun k => (k : ℝ)) _ 2 = _; rw [v]; simp [side, h]

/-! ## 3. The theorem -/
theorem projUnique {σ : Type} {x : σ → ℝ} {k r : σ → ℕ} {c₁ c₂ : σ → ι} (hA : Sys N1 M1 ∅ C K) (hS : Spc N1 M1 C K x k r c₁ c₂)
    (rig : ∀ (y : σ → ℝ) (e : ι → Fin 5 → ℝ), (∀ s, (k s : ℝ) < y s ∧ y s < k s + 1) → (∀ i, K i → ∃ l : ℝ, 0 < l ∧ e i = l • (C i).vec) →
      (∀ s, T (spt (y s) (k s)) (pt (r s : ℝ)) (e (c₁ s)) = 0 ∧ T (spt (y s) (k s)) (pt (r s : ℝ)) (e (c₂ s)) = 0) →
      (∀ i, ∀ t z : ℕ, t ≤ N1 → z ≤ M1 → (∀ j, 0 ≤ (C j).F t z) → (C i).F t z ≠ 0 → 0 < T (pt (t : ℝ)) (pt (z : ℝ)) (e i)) →
      ∀ i, ¬ K i → ∃ l : ℝ, 0 < l ∧ e i = l • (C i).vec) :
    PU6.ProjectivelyUnique (pol N1 M1 ∅ C) := by
  intro κ _ w _ τ hτ
  have L := layout hA
  have hn : 4 ≤ nn N1 ∅ := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  -- the facet forms of the realization w
  have hF : ∀ t q, ok N1 M1 ∅ C t q → ∃ H : Dual ℝ (ℝ × (Fin 4 → ℝ)),
      ∀ v, 0 ≤ H ((1 : ℝ), w (τ v)) ∧ (H ((1 : ℝ), w (τ v)) = 0 ↔ Inc N1 M1 ∅ C t q v) := by
    intro t q o
    obtain ⟨H, hH⟩ := face_form ((hτ _).1 (face_cell hA o))
    exact ⟨H, fun v => ⟨(hH (τ v)).1, (hH (τ v)).2.trans τ.injective.mem_set_image⟩⟩
  choose! F hF' using hF
  have hS1 : Side (fun t => ((1 : ℝ), w (τ (.inl t)))) (fun q => ((1 : ℝ), w (τ (.inr (.inl q))))) (fun c => ((1 : ℝ), w (τ (.inr (.inr c))))) F
      (ok N1 M1 ∅ C) (rim N1 M1 ∅ C) :=
    { fv := fun t q o i => hF' t q o (.inl i)
      fu := fun t q o j => hF' t q o (.inr (.inl j))
      fw := fun t q o c => hF' t q o (.inr (.inr c))
      off := L.off
      row := L.row
      dom := L.dom }
  have hS2 : Side (fun q => ((1 : ℝ), w (τ (.inr (.inl q))))) (fun t => ((1 : ℝ), w (τ (.inl t)))) (fun c => ((1 : ℝ), w (τ (.inr (.inr c))))) (fun q t => F t q)
      (fun q t => ok N1 M1 ∅ C t q) (fun c q t => rim N1 M1 ∅ C c t q) :=
    { fv := fun q t o j => hF' t q o (.inr (.inl j))
      fu := fun q t o i => hF' t q o (.inl i)
      fw := fun q t o c => hF' t q o (.inr (.inr c))
      off := fun c => by obtain ⟨t, q, o, nr⟩ := L.off c; exact ⟨q, t, o, nr⟩
      row := L.colu
      dom := L.dom' }
  have hd : finrank ℝ (ℝ × (Fin 4 → ℝ)) = 5 := by simp
  obtain ⟨Ψ, hΨ⟩ := completion (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100) hn hm hd hS1 hS2 L.conn (by omega) (by omega) (ia N1) (ib M1)
    (fun k l k0 k1 l0 l1 e => by rw [← ia_val k0 k1, ← ia_val l0 l1, e])
    (fun k l k0 k1 l0 l1 e => by rw [← ib_val k0 k1, ← ib_val l0 l1, e])
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capD i h1 h2
      exact ⟨j, j1, j2, lay_of hA (fun a b hab => by simp only [Int.rimD, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capX i h1 h2
      exact ⟨j, j1, j2, lay_of hA (fun a b hab => by simp only [Int.rimX, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capD' j h1 h2
      exact ⟨i, i1, i2, lay_of hA (fun a b hab => by simp only [Int.rimD', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capX' j h1 h2
      exact ⟨i, i1, i2, lay_of hA (fun a b hab => by simp only [Int.rimX', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (c := (N1 : ℤ) + 40) (d := (N1 : ℤ) + 48) (c' := (M1 : ℤ) + 45) (c1 := (N1 : ℤ) + 47) (c1' := (M1 : ℤ) + 56)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (lay_of hA (fun a b hab => by simp only [Int.rimL1, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL1)
    (lay_of hA (fun a b hab => by simp only [Int.rimL2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL2)
    (lay_of hA (fun a b hab => by simp only [Int.rimL3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL3)
    (fun t => pt (col N1 ∅ t.val)) (fun q => pt (q.val : ℝ))
    (fun a b wv pa pb cc ha hb => by
      refine ⟨fun t => ?_, fun q => ?_⟩
      · have t1 : (t.val : ℤ) ≤ (N1 : ℤ) + 100 := by
          have h1 := ZMod.val_lt t
          have h2 : nn N1 ∅ = N1 + 101 := by simp only [nn, Finset.card_empty, Nat.add_zero]
          omega
        have e := ha (t.val : ℤ) (by positivity) t1
        have er : ia N1 (t.val : ℤ) = t := by unfold ia; rw [Int.toNat_natCast, ZMod.natCast_zmod_val]
        rw [er] at e
        rw [e, col0 (ZMod.val_lt t)]; simp [pt]
      · have t1 : (q.val : ℤ) ≤ (M1 : ℤ) + 100 := by
          have h1 := ZMod.val_lt q
          have h2 : mm M1 = M1 + 101 := by simp only [mm]
          omega
        have e := hb (q.val : ℤ) (by positivity) t1
        have er : ib M1 (q.val : ℤ) = q := by unfold ib; rw [Int.toNat_natCast, ZMod.natCast_zmod_val]
        rw [er] at e
        rw [e]; simp [pt])
  -- signs of the cells at the vectors e v
  obtain ⟨e, he⟩ : ∃ e : Vtx ι N1 M1 ∅ → Fin 5 → ℝ, ∀ v, e v = Ψ ((1 : ℝ), w (τ v)) := ⟨_, fun _ => rfl⟩
  have sg : ∀ t q v, ok N1 M1 ∅ C t q → 0 ≤ TT N1 M1 ∅ t q (e v) ∧ (TT N1 M1 ∅ t q (e v) = 0 ↔ Inc N1 M1 ∅ C t q v) := by
    intro t q v o
    obtain ⟨m, mp, hk⟩ := hΨ t q o
    have h := hF' t q o v
    have hk' : F t q ((1 : ℝ), w (τ v)) = m * TT N1 M1 ∅ t q (e v) := by rw [he]; exact hk _
    rw [hk'] at h
    refine ⟨nonneg_of_mul_nonneg_right h.1 mp, ?_⟩
    rw [← h.2, mul_eq_zero]
    exact ⟨Or.inr, fun k => k.resolve_left mp.ne'⟩
  have key : ∀ v, Kv K v → ∃ l : ℝ, 0 < l ∧ e v = l • vec N1 M1 ∅ C v := by
    intro v hv
    obtain ⟨l, hl⟩ : ∃ l : ℝ, e v = l • vec N1 M1 ∅ C v := by
      rcases v with i | j | c
      · exact kerV hA i _ (fun t q o hi => (sg t q (.inl i) o).2.2 hi)
      · exact kerU hA j _ (fun t q o hi => (sg t q (.inr (.inl j)) o).2.2 hi)
      · exact kernel hA c hv _ (fun t q hr => (sg t q (.inr (.inr c)) (rim_ok hA c t q hr)).2.2 hr)
    refine ⟨l, ?_, hl⟩
    obtain ⟨t, q, o, h⟩ := out hA v
    have p1 := sg t q v o
    have pos : 0 < TT N1 M1 ∅ t q (e v) := lt_of_le_of_ne p1.1 (fun z => h (p1.2.1 z.symm))
    have p2 := (form_val hA o v).1
    rw [hl, TT_smul] at pos
    by_contra hh
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hh)) p2]
  -- the special facets
  have edge : ∀ s, ∃ y : ℝ, ((k s : ℝ) < y ∧ y < k s + 1) ∧ ∀ v, SI k r c₁ c₂ s v → T (spt y (k s)) (pt (r s : ℝ)) (e v) = 0 := by
    intro s
    obtain ⟨b1, b2, b3, b4⟩ := hS.box s
    obtain ⟨H, hH⟩ := face_form ((hτ _).1 (face_spec hA hS s))
    have hH' : ∀ v, 0 ≤ H ((1 : ℝ), w (τ v)) ∧ (H ((1 : ℝ), w (τ v)) = 0 ↔ SI k r c₁ c₂ s v) := fun v => ⟨(hH (τ v)).1, (hH (τ v)).2.trans τ.injective.mem_set_image⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : Dual ℝ (Fin 5 → ℝ), ∀ v, φ (e v) = H ((1 : ℝ), w (τ v)) := ⟨H.comp Ψ.symm.toLinearMap, fun v => by rw [he]; simp⟩
    have sd : ∀ v, Kv K v → (SI k r c₁ c₂ s v → φ (vec N1 M1 ∅ C v) = 0) ∧ (¬ SI k r c₁ c₂ s v → 0 < φ (vec N1 M1 ∅ C v)) := by
      intro v hv
      obtain ⟨l, lp, hl⟩ := key v hv
      have h := hH' v
      rw [← hφ, hl, map_smul, smul_eq_mul] at h
      refine ⟨fun q => (mul_eq_zero.1 (h.2.2 q)).resolve_left lp.ne', fun q => ?_⟩
      exact (mul_pos_iff_of_pos_left lp).1 (lt_of_le_of_ne h.1 (fun z => q (h.2.1 z.symm)))
    have n0 : ∀ {m : ℕ}, m < nn N1 ∅ → ((m : ℕ) : ZMod (nn N1 ∅)).val = m := fun h => ZMod.val_natCast_of_lt h
    have m0 : ∀ {m : ℕ}, m < mm M1 → ((m : ℕ) : ZMod (mm M1)).val = m := fun h => ZMod.val_natCast_of_lt h
    have A0 := (sd (.inl ((k s : ℕ) : ZMod (nn N1 ∅))) trivial).1 (n0 (by simp only [nn]; omega))
    have A1 := (sd (.inl ((k s - 1 : ℕ) : ZMod (nn N1 ∅))) trivial).2 (fun q => by
      have q' : ((k s - 1 : ℕ) : ZMod (nn N1 ∅)).val = k s := q
      rw [n0 (by simp only [nn]; omega)] at q'; omega)
    have A2 := (sd (.inl ((k s + 1 : ℕ) : ZMod (nn N1 ∅))) trivial).2 (fun q => by
      have q' : ((k s + 1 : ℕ) : ZMod (nn N1 ∅)).val = k s := q
      rw [n0 (by simp only [nn]; omega)] at q'; omega)
    have B0 := (sd (.inr (.inl ((r s - 1 : ℕ) : ZMod (mm M1)))) trivial).1 (Or.inl (by rw [m0 (by simp only [mm]; omega)]; omega))
    have B1 := (sd (.inr (.inl ((r s : ℕ) : ZMod (mm M1)))) trivial).1 (Or.inr (m0 (by simp only [mm]; omega)))
    rw [vecV (by simp only [nn]; omega), dual5] at A0 A1 A2
    rw [vecU (by simp only [mm]; omega), dual5] at B0 B1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at A0 A1 A2 B0 B1
    have k1 : (1 : ℝ) ≤ k s := by exact_mod_cast b1
    have r1 : (1 : ℝ) ≤ r s := by exact_mod_cast b3
    rw [Nat.cast_sub b1, Nat.cast_one] at A1
    rw [Nat.cast_sub b3, Nat.cast_one] at B0
    push_cast at A2
    obtain ⟨h0, y1, y2, e2, e3, e4⟩ := edge_form (h0 := φ (Pi.single 0 1)) (h1 := φ (Pi.single 1 1)) (h2 := φ (Pi.single 2 1)) (h3 := φ (Pi.single 3 1)) (h4 := φ (Pi.single 4 1))
      k1 r1 (by linear_combination A0) (by linarith) (by linarith) (by linear_combination B0) (by linear_combination B1)
    refine ⟨φ (Pi.single 1 1) / φ (Pi.single 0 1), ⟨y1, y2⟩, fun v hv => ?_⟩
    have z : φ (e v) = 0 := by rw [hφ]; exact (hH' v).2.2 hv
    have e1 : φ (Pi.single 1 1) = φ (Pi.single 0 1) * (φ (Pi.single 1 1) / φ (Pi.single 0 1)) := by field_simp
    have q : φ (Pi.single 0 1) * T (spt (φ (Pi.single 1 1) / φ (Pi.single 0 1)) (k s)) (pt (r s : ℝ)) (e v) = 0 := by
      rw [← z, dual5 φ (e v)]
      simp only [T, spt, pt]
      linear_combination -(e v 1) * e1 - (e v 2) * e2 - (e v 3) * e3 - (e v 4) * e4
    exact (mul_eq_zero.1 q).resolve_left h0.ne'
  choose y hy hy' using edge
  have all : ∀ v, ∃ l : ℝ, 0 < l ∧ e v = l • vec N1 M1 ∅ C v := by
    intro v
    by_cases hv : Kv K v
    · exact key v hv
    · rcases v with i | j | i | d
      · exact absurd trivial hv
      · exact absurd trivial hv
      · refine rig y (fun i => e (.inr (.inr (.inl i)))) hy (fun i hi => key (.inr (.inr (.inl i))) hi)
          (fun s => ⟨hy' s (.inr (.inr (.inl (c₁ s)))) (Or.inl rfl), hy' s (.inr (.inr (.inl (c₂ s)))) (Or.inr rfl)⟩) ?_ i hv
        intro i t z ht hz hall h0
        have tl : t < nn N1 ∅ := by simp only [nn]; omega
        have zl : z < mm M1 := by simp only [mm]; omega
        have vt' : ((t : ℕ) : ZMod (nn N1 ∅)).val = t := ZMod.val_natCast_of_lt tl
        have vz' : ((z : ℕ) : ZMod (mm M1)).val = z := ZMod.val_natCast_of_lt zl
        have o : ok N1 M1 ∅ C ((t : ℕ) : ZMod (nn N1 ∅)) ((z : ℕ) : ZMod (mm M1)) := by
          refine L.ok1 _ _ ?_ (by rw [vz']; exact hz) (fun j => ?_)
          · rw [vt', col0 tl]; exact Or.inr ⟨t, ht, rfl⟩
          · rw [vt', vz', col0 tl]; exact hall j
        have p := sg _ _ (.inr (.inr (.inl i))) o
        have ne : ¬ Inc N1 M1 ∅ C ((t : ℕ) : ZMod (nn N1 ∅)) ((z : ℕ) : ZMod (mm M1)) (.inr (.inr (.inl i))) := by
          intro hr
          have hr' : (C i).F (col N1 ∅ ((t : ℕ) : ZMod (nn N1 ∅)).val) (((z : ℕ) : ZMod (mm M1)).val : ℝ) = 0 := hr
          rw [vt', vz', col0 tl] at hr'
          exact h0 hr'
        have pos : 0 < TT N1 M1 ∅ ((t : ℕ) : ZMod (nn N1 ∅)) ((z : ℕ) : ZMod (mm M1)) (e (.inr (.inr (.inl i)))) := lt_of_le_of_ne p.1 (fun q => ne (p.2.1 q.symm))
        unfold TT at pos
        rw [vt', vz', col0 tl] at pos
        exact pos
      · exact absurd trivial hv
  choose l lp hl using all
  refine ⟨(tht hA).trans Ψ.symm, fun v => (l v * hgt N1 M1 ∅ C (vec N1 M1 ∅ C v))⁻¹, fun v => ⟨inv_pos.2 (mul_pos (lp v) (vec_pos hA v)), ?_⟩⟩
  apply Ψ.injective
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, map_smul, ← he, hl v]
  have h1 := tht_pol hA v
  have ne : l v * hgt N1 M1 ∅ C (vec N1 M1 ∅ C v) ≠ 0 := (mul_pos (lp v) (vec_pos hA v)).ne'
  calc tht hA (1, pol N1 M1 ∅ C v) = (l v * hgt N1 M1 ∅ C (vec N1 M1 ∅ C v))⁻¹ • ((l v * hgt N1 M1 ∅ C (vec N1 M1 ∅ C v)) • tht hA (1, pol N1 M1 ∅ C v)) := by
        rw [smul_smul, inv_mul_cancel₀ ne, one_smul]
    _ = _ := by rw [mul_smul, ← h1]

end

end PT4.Acn
