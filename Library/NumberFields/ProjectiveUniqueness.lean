/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.NumberFields.Defs
public import Library.NumberFields.Unique

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem 10.2, the part that the polytope is projectively unique, Projectively unique polytopes in every dimension at least four: their number and their fields of realization.

Objects. N1, M1 are natural numbers, X is a finite set of real numbers and C a family of ellipses. The columns col(t), 0 <= t < nn = N1+|X|+101, are the integers 0, ..., N1+100 and the members of X in increasing order; the rows are 0, ..., mm-1 with mm = M1+101. The vectors vec(i) of R^5 are the vertices in homogeneous form: the sides of the two polygons and the caps. TT(t,r) is the form of the cell (t,r), hgt is the sum of the forms of the valid cells, and pol(i) = (vec(i)_1, ..., vec(i)_4)/hgt(vec(i)) is a point of R^4. Inc(t,r) is the set of the vertices on the cell (t,r). Layout is the list of the combinatorial properties of the caps, and Exist says that pol is a polytope with a face Inc(t,r) for each valid cell and with hgt > 0 at the vertices. Both are hypotheses here; other files prove them.

Small facts. puFaceForm: a face given by the affine function b + sum a_k y_k gives the linear form b s + sum a_k y_k on R x R^4. puValSucc: the successor of s modulo n is s+1, or 0 if s is the last residue. puColInj: the columns are strictly increasing, so different numbers have different columns. puCidxSpec: puCidx(x) is a number of the column with the value x. puIotaCol and puIota'Val: the column and the row with a given integer value. puLayOf: a cap whose rim contains a list of integer cells gives a cap with valid rim cells at these places, because rim cells are valid (Layout). puHgtAdd, puHgtSmul: hgt is linear, since each TT(t,r) is.

puKerV. Let y be 0 at all valid cells of the columns s and s+1. Column s has three valid cells with different rows r_1, r_2, r_3. The polynomial A + y_3 r + y_4 r^2 with A = y_0 + y_1 col(s) + y_2 col(s)^2 has three zeros, so y_3 = y_4 = 0 and A = 0. A valid cell in the column s+1 gives y_0 + y_1 col(s+1) + y_2 col(s+1)^2 = 0. So the polynomial y_0 + y_1 x + y_2 x^2 has the zeros col(s) and col(s+1), and y is a multiple of the vector of this side (with the factor y_2, or -y_2 for the side from the last to the first column).
puKerU. The same argument with rows and columns exchanged.

projUnique. Let w be a polytope with an isomorphism sigma from the face lattice of pol.
Step 1. For each valid cell (t,r), sigma(Inc(t,r)) is a face of w. By puFaceForm there is a form F(t,r) on R x R^4 that is >= 0 at the vectors (1, w_(sigma(i))) and 0 exactly for i in Inc(t,r). With Layout this gives the hypotheses of the completion theorem (completion, in an imported file), both for the columns and for the rows.
Step 2. The completion theorem reads coordinates from the caps C0: it gives points a_t and b_r of R^2 and functions w_c on the caps that satisfy the same conditions as the caps, with a_k = (k, k^2) at the integer columns and b_k = (k, k^2) at the rows. All rows are integers, so b_r = pt(r). For the columns of X use condition (I4) of the arithmetic system. The points a_x are different, because they are the vertices of a convex polygon. For each cap C_i the coefficients of w_i give affine functions f, g with f(a_x) + g(pt(z)) = 0 at the rim cells and > 0 at the other cells where all C_j are >= 0, since such cells are valid (Layout). So a_x = (x, x^2) for x in X. The completion theorem then gives a linear bijection Psi from R x R^4 to R^5 such that F(t,r) is a positive multiple of TT(t,r) composed with Psi, for each valid cell.
Step 3. The vector Psi(1, w_(sigma(i))) is 0 at all TT(t,r) with i in Inc(t,r). By puKerV, puKerU and the kernel property of the caps in Layout it is l_i vec(i) for a real number l_i. All valid forms are >= 0 on it, and one of them is positive, as some valid cell does not contain i. So hgt is positive on it, and hgt(vec(i)) > 0, hence l_i > 0.
Step 4. The map J(e) = (hgt(e), e_1, ..., e_4) from R^5 to R x R^4 is linear. It is injective: if e_1 = ... = e_4 = 0, then hgt(e) = e_0 hgt(1,0,0,0,0), and the last factor is the number of valid cells, which is positive. So J is a bijection. It carries vec(i)/hgt(vec(i)) to (1, pol(i)). The bijection of J^(-1) followed by Psi^(-1) carries (1, pol(i)) to (1, w_(sigma(i)))/(l_i hgt(vec(i))). So sigma is induced by a projective map.

=== STATEMENTS
* puFaceForm : Let w be a family of points of R^4 with any type of labels, and let the set Z of labels be a face of w (the zero set of an affine function that is >= 0 at all points). Then there is a linear form H on R x R^4 with H(1, w_j) >= 0 for all j and H(1, w_j) = 0 if and only if j is in Z.
  Reader verdict: FAITHFUL
* puValSucc : Let n > 1 and let s be a residue modulo n. The representative of s+1 in {0, ..., n-1} is val(s)+1 if val(s)+1 < n, and 0 if not.
  Reader verdict: FAITHFUL
* puColInj : Let Layout(N1, M1, X, C) hold, and let t, t' < nn. If col(t) = col(t'), then t = t'.
  Reader verdict: FAITHFUL
* puCidxSpec : Let Layout(N1, M1, X, C) hold, and let x be in X or an integer from 0 to N1+100. Then the number puCidx(x) is less than nn and col(puCidx(x)) = x.
  Reader verdict: FAITHFUL
* puIotaCol : Let Layout(N1, M1, X, C) hold, and let k be an integer with 0 <= k <= N1+100. Then the column with the number puIota(k) (a residue modulo nn) has the value k.
  Reader verdict: FAITHFUL
* puIota'Val : Let k be an integer with 0 <= k <= M1+100. Then the representative of the residue puIota'(k) modulo mm = M1+101 is k.
  Reader verdict: FAITHFUL
* puLayOf : Let Layout(N1, M1, X, C) hold, and let R be a list of pairs of integers (a,b), all with 0 <= a <= N1+100 and 0 <= b <= M1+100. If some cap is 0 at all the points of R (HasRim), then there is a cap c such that for each (a,b) in R the cell with the column value a and the row b is valid and in the rim of c.
  Reader verdict: FAITHFUL
* puHgtAdd : For all vectors e, e' of R^5, hgt(e + e') = hgt(e) + hgt(e'), where hgt is the sum of the forms TT(t,r) of all valid cells. No hypothesis is needed.
  Reader verdict: FAITHFUL
* puHgtSmul : For every real number c and every vector e of R^5, hgt(c e) = c hgt(e). No hypothesis is needed.
  Reader verdict: FAITHFUL
* puKerV : Let Layout(N1, M1, X, C) hold, let s be a residue modulo nn and y a vector of R^5 with TT(t,r)(y) = 0 for all valid cells (t,r) with t = s or t = s+1. Then y is a real multiple of the vector vec of the side number s of the column polygon.
  Reader verdict: FAITHFUL
* puKerU : Let Layout(N1, M1, X, C) hold, let j be a residue modulo mm and y a vector of R^5 with TT(t,r)(y) = 0 for all valid cells (t,r) with r = j or r = j+1. Then y is a real multiple of the vector vec of the side number j of the row polygon.
  Reader verdict: FAITHFUL
* projUnique : Let N1, M1 be natural numbers, X a finite set of real numbers and C a family of ellipses with any type of labels. Suppose that Layout(N1, M1, X, C), Exist(N1, M1, X, C) and ArithSys(N1, M1, X, C) hold. Then the family pol of points of R^4 is projectively unique: for each polytope w in R^4 with a finite set of labels and each bijection sigma of the labels that carries faces to faces in both directions, a linear bijection of R x R^4 carries each (1, pol(i)) to a positive multiple of (1, w_(sigma(i))).
  Reader verdict: FAITHFUL
-/

/-! # Number fields: projective uniqueness

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Arith

open PT4.Red Module

/-! ## 1. Small facts -/

/-- the linear form (s, y) ↦ b s + Σ a_k y_k on ℝ × ℝ^4 -/
def puLin4 (b : ℝ) (a : Fin 4 → ℝ) : Dual ℝ (ℝ × (Fin 4 → ℝ)) where
  toFun p := b * p.1 + ∑ k, a k * p.2 k
  map_add' p q := by simp only [Fin.sum_univ_four, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' c p := by
    simp only [Fin.sum_univ_four, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- a face of a polytope in ℝ^4 gives a linear form on ℝ × ℝ^4: ≥ 0 at the homogenized vertices, 0 exactly at those of the face -/
theorem puFaceForm {κ : Type} {w : κ → Fin 4 → ℝ} {Z : Set κ} (h : PU6.IsFace w Z) :
    ∃ H : Dual ℝ (ℝ × (Fin 4 → ℝ)), ∀ j, 0 ≤ H ((1 : ℝ), w j) ∧ (H ((1 : ℝ), w j) = 0 ↔ j ∈ Z) := by
  obtain ⟨b, a, hpos, hZ⟩ := h
  refine ⟨puLin4 b a, fun j => ?_⟩
  have e : puLin4 b a ((1 : ℝ), w j) = b + ∑ k, a k * w j k := by simp [puLin4]
  rw [e, hZ]
  exact ⟨hpos j, Iff.rfl⟩

theorem puValSucc {n : ℕ} [NeZero n] (h1 : 1 < n) (s : ZMod n) : (s + 1).val = if s.val + 1 < n then s.val + 1 else 0 := by
  haveI : Fact (1 < n) := ⟨h1⟩
  rw [ZMod.val_add, ZMod.val_one]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : s.val + 1 = n := by have := ZMod.val_lt s; omega
    rw [this, Nat.mod_self]

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

theorem puColInj (L : Layout N1 M1 X C) {t t' : ℕ} (ht : t < nn N1 X) (ht' : t' < nn N1 X) (e : col N1 X t = col N1 X t') : t = t' := by
  rcases lt_trichotomy t t' with h | h | h
  · exact absurd e (L.mono t t' h ht').ne
  · exact h
  · exact absurd e.symm (L.mono t' t h ht).ne

open Classical in
/-- the number of the column with the value x -/
noncomputable def puCidx (N1 : ℕ) (X : Finset ℝ) (x : ℝ) : ℕ := if h : ∃ t, t < nn N1 X ∧ col N1 X t = x then h.choose else 0

theorem puCidxSpec (L : Layout N1 M1 X C) {x : ℝ} (hx : x ∈ Cols (N1 + 100) X) : puCidx N1 X x < nn N1 X ∧ col N1 X (puCidx N1 X x) = x := by
  have h : ∃ t, t < nn N1 X ∧ col N1 X t = x := L.surj x hx
  rw [puCidx, dif_pos h]
  exact h.choose_spec

/-- the column with the integer value k -/
noncomputable def puIota (N1 : ℕ) (X : Finset ℝ) (k : ℤ) : ZMod (nn N1 X) := ((puCidx N1 X (k : ℝ) : ℕ) : ZMod (nn N1 X))
/-- the row with the integer value k -/
def puIota' (M1 : ℕ) (k : ℤ) : ZMod (mm M1) := ((k.toNat : ℕ) : ZMod (mm M1))

theorem puIotaCol (L : Layout N1 M1 X C) {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ N1 + 100) : col N1 X (puIota N1 X k).val = k := by
  have hx : (k : ℝ) ∈ Cols (N1 + 100) X := by
    refine Or.inr ⟨k.toNat, by omega, ?_⟩
    have := Int.toNat_of_nonneg h0
    exact_mod_cast this.symm
  obtain ⟨lt, e⟩ := puCidxSpec L hx
  have v : (puIota N1 X k).val = puCidx N1 X k := ZMod.val_natCast_of_lt lt
  rw [v, e]

theorem puIota'Val {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ M1 + 100) : ((puIota' M1 k).val : ℝ) = k := by
  have lt : k.toNat < mm M1 := by simp only [mm]; omega
  have v : (puIota' M1 k).val = k.toNat := ZMod.val_natCast_of_lt lt
  rw [v]
  have := Int.toNat_of_nonneg h0
  exact_mod_cast this

theorem puLayOf (L : Layout N1 M1 X C) {R : List (ℤ × ℤ)}
    (hR : ∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ N1 + 100 ∧ 0 ≤ b ∧ b ≤ M1 + 100) (h : HasRim N1 M1 X C R) :
    ∃ c, Lay (ok N1 M1 X C) (rim N1 M1 X C) (puIota N1 X) (puIota' M1) c R := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun p hp => ?_⟩
  obtain ⟨a0, a1, b0, b1⟩ := hR p.1 p.2 hp
  have hr : rim N1 M1 X C c (puIota N1 X p.1) (puIota' M1 p.2) := by
    show (cap N1 M1 X C c).F (col N1 X (puIota N1 X p.1).val) ((puIota' M1 p.2).val : ℝ) = 0
    rw [puIotaCol L a0 a1, puIota'Val b0 b1]
    exact hc p hp
  exact ⟨L.rim_ok _ _ _ hr, hr⟩

theorem puTTAdd (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) (e e' : Fin 5 → ℝ) : TT N1 M1 X t r (e + e') = TT N1 M1 X t r e + TT N1 M1 X t r e' := by
  simp only [TT, T, Pi.add_apply]; ring

theorem puTTSmul (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) (c : ℝ) (e : Fin 5 → ℝ) : TT N1 M1 X t r (c • e) = c * TT N1 M1 X t r e := by
  simp only [TT, T, Pi.smul_apply, smul_eq_mul]; ring

theorem puHgtAdd (e e' : Fin 5 → ℝ) : hgt N1 M1 X C (e + e') = hgt N1 M1 X C e + hgt N1 M1 X C e' := by
  unfold hgt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs
  · exact puTTAdd t r e e'
  · simp

theorem puHgtSmul (c : ℝ) (e : Fin 5 → ℝ) : hgt N1 M1 X C (c • e) = c * hgt N1 M1 X C e := by
  unfold hgt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs
  · exact puTTSmul t r c e
  · simp

/-! ## 2. Kernel lemmas for the model: a vector killed by the valid forms through a vertex is a multiple of it -/

theorem puKerV (L : Layout N1 M1 X C) (s : ZMod (nn N1 X)) (y : Fin 5 → ℝ)
    (h : ∀ t r, ok N1 M1 X C t r → (t = s ∨ t = s + 1) → TT N1 M1 X t r y = 0) :
    ∃ l : ℝ, y = l • vec N1 M1 X C (Sum.inl s) := by
  obtain ⟨r1, o1, -, -⟩ := L.colu s 0 0
  obtain ⟨r2, o2, n21, -⟩ := L.colu s r1 r1
  obtain ⟨r3, o3, n31, n32⟩ := L.colu s r1 r2
  obtain ⟨r4, o4, -, -⟩ := L.colu (s + 1) 0 0
  have e1 := h s r1 o1 (Or.inl rfl)
  have e2 := h s r2 o2 (Or.inl rfl)
  have e3 := h s r3 o3 (Or.inl rfl)
  have e4 := h (s + 1) r4 o4 (Or.inr rfl)
  simp only [TT, T, pt] at e1 e2 e3 e4
  have d21 : (r2.val : ℝ) - r1.val ≠ 0 := sub_ne_zero.2 (fun e => n21 (ZMod.val_injective _ (Nat.cast_injective e)))
  have d31 : (r3.val : ℝ) - r1.val ≠ 0 := sub_ne_zero.2 (fun e => n31 (ZMod.val_injective _ (Nat.cast_injective e)))
  have d32 : (r3.val : ℝ) - r2.val ≠ 0 := sub_ne_zero.2 (fun e => n32 (ZMod.val_injective _ (Nat.cast_injective e)))
  have q1 : y 3 + y 4 * ((r2.val : ℝ) + r1.val) = 0 := by
    have k : ((r2.val : ℝ) - r1.val) * (y 3 + y 4 * ((r2.val : ℝ) + r1.val)) = 0 := by linear_combination e2 - e1
    exact (mul_eq_zero.1 k).resolve_left d21
  have q2 : y 3 + y 4 * ((r3.val : ℝ) + r1.val) = 0 := by
    have k : ((r3.val : ℝ) - r1.val) * (y 3 + y 4 * ((r3.val : ℝ) + r1.val)) = 0 := by linear_combination e3 - e1
    exact (mul_eq_zero.1 k).resolve_left d31
  have y4 : y 4 = 0 := by
    have k : ((r3.val : ℝ) - r2.val) * y 4 = 0 := by linear_combination q2 - q1
    exact (mul_eq_zero.1 k).resolve_left d32
  have y3 : y 3 = 0 := by rw [y4] at q1; linarith
  have E1 : y 0 + col N1 X s.val * y 1 + col N1 X s.val ^ 2 * y 2 = 0 := by rw [y3, y4] at e1; linear_combination e1
  have E4 : y 0 + col N1 X (s + 1).val * y 1 + col N1 X (s + 1).val ^ 2 * y 2 = 0 := by rw [y3, y4] at e4; linear_combination e4
  have hns : s ≠ s + 1 := by
    intro e
    have one : (1 : ZMod (nn N1 X)) = 0 := by linear_combination -e
    exact nz1 (n := nn N1 X) (by simp only [nn]; omega) one
  have dc : col N1 X s.val - col N1 X (s + 1).val ≠ 0 :=
    sub_ne_zero.2 (fun e => hns (ZMod.val_injective _ (puColInj L (ZMod.val_lt s) (ZMod.val_lt (s + 1)) e)))
  have hv := puValSucc (n := nn N1 X) (by simp only [nn]; omega) s
  by_cases hlt : s.val + 1 < nn N1 X
  · rw [if_pos hlt] at hv
    rw [hv] at E4 dc
    have f1 : y 1 = -(y 2 * (col N1 X s.val + col N1 X (s.val + 1))) := by
      have k : (col N1 X s.val - col N1 X (s.val + 1)) * (y 1 + y 2 * (col N1 X s.val + col N1 X (s.val + 1))) = 0 := by
        linear_combination E1 - E4
      have := (mul_eq_zero.1 k).resolve_left dc
      linarith
    have f0 : y 0 = y 2 * (col N1 X s.val * col N1 X (s.val + 1)) := by linear_combination E1 - col N1 X s.val * f1
    refine ⟨y 2, ?_⟩
    funext k
    fin_cases k
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f0
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f1
    · simp [vec, side, hlt, -ZMod.natCast_val]
    · simp [vec, side, hlt, -ZMod.natCast_val, y3]
    · simp [vec, side, hlt, -ZMod.natCast_val, y4]
  · rw [if_neg hlt] at hv
    rw [hv] at E4 dc
    have f1 : y 1 = -(y 2 * (col N1 X s.val + col N1 X 0)) := by
      have k : (col N1 X s.val - col N1 X 0) * (y 1 + y 2 * (col N1 X s.val + col N1 X 0)) = 0 := by
        linear_combination E1 - E4
      have := (mul_eq_zero.1 k).resolve_left dc
      linarith
    have f0 : y 0 = y 2 * (col N1 X s.val * col N1 X 0) := by linear_combination E1 - col N1 X s.val * f1
    refine ⟨-y 2, ?_⟩
    funext k
    fin_cases k
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f0
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f1
    · simp [vec, side, hlt, -ZMod.natCast_val]
    · simp [vec, side, hlt, -ZMod.natCast_val, y3]
    · simp [vec, side, hlt, -ZMod.natCast_val, y4]

theorem puKerU (L : Layout N1 M1 X C) (j : ZMod (mm M1)) (y : Fin 5 → ℝ)
    (h : ∀ t r, ok N1 M1 X C t r → (r = j ∨ r = j + 1) → TT N1 M1 X t r y = 0) :
    ∃ l : ℝ, y = l • vec N1 M1 X C (Sum.inr (Sum.inl j)) := by
  obtain ⟨t1, o1, -, -⟩ := L.row j 0 0
  obtain ⟨t2, o2, n21, -⟩ := L.row j t1 t1
  obtain ⟨t3, o3, n31, n32⟩ := L.row j t1 t2
  obtain ⟨t4, o4, -, -⟩ := L.row (j + 1) 0 0
  have e1 := h t1 j o1 (Or.inl rfl)
  have e2 := h t2 j o2 (Or.inl rfl)
  have e3 := h t3 j o3 (Or.inl rfl)
  have e4 := h t4 (j + 1) o4 (Or.inr rfl)
  simp only [TT, T, pt] at e1 e2 e3 e4
  have cd : ∀ {a b : ZMod (nn N1 X)}, a ≠ b → col N1 X a.val - col N1 X b.val ≠ 0 := fun hab =>
    sub_ne_zero.2 (fun e => hab (ZMod.val_injective _ (puColInj L (ZMod.val_lt _) (ZMod.val_lt _) e)))
  have q1 : y 1 + y 2 * (col N1 X t2.val + col N1 X t1.val) = 0 := by
    have k : (col N1 X t2.val - col N1 X t1.val) * (y 1 + y 2 * (col N1 X t2.val + col N1 X t1.val)) = 0 := by
      linear_combination e2 - e1
    exact (mul_eq_zero.1 k).resolve_left (cd n21)
  have q2 : y 1 + y 2 * (col N1 X t3.val + col N1 X t1.val) = 0 := by
    have k : (col N1 X t3.val - col N1 X t1.val) * (y 1 + y 2 * (col N1 X t3.val + col N1 X t1.val)) = 0 := by
      linear_combination e3 - e1
    exact (mul_eq_zero.1 k).resolve_left (cd n31)
  have y2 : y 2 = 0 := by
    have k : (col N1 X t3.val - col N1 X t2.val) * y 2 = 0 := by linear_combination q2 - q1
    exact (mul_eq_zero.1 k).resolve_left (cd n32)
  have y1 : y 1 = 0 := by rw [y2] at q1; linarith
  have E1 : y 0 + (j.val : ℝ) * y 3 + (j.val : ℝ) ^ 2 * y 4 = 0 := by rw [y1, y2] at e1; linear_combination e1
  have E4 : y 0 + ((j + 1).val : ℝ) * y 3 + ((j + 1).val : ℝ) ^ 2 * y 4 = 0 := by rw [y1, y2] at e4; linear_combination e4
  have hnj : j ≠ j + 1 := by
    intro e
    have one : (1 : ZMod (mm M1)) = 0 := by linear_combination -e
    exact nz1 (n := mm M1) (by simp only [mm]; omega) one
  have dr : (j.val : ℝ) - ((j + 1).val : ℝ) ≠ 0 := sub_ne_zero.2 (fun e => hnj (ZMod.val_injective _ (Nat.cast_injective e)))
  have hv := puValSucc (n := mm M1) (by simp only [mm]; omega) j
  by_cases hlt : j.val + 1 < mm M1
  · rw [if_pos hlt] at hv
    rw [hv] at E4 dr
    push_cast at E4 dr
    have f3 : y 3 = -(y 4 * ((j.val : ℝ) + ((j.val : ℝ) + 1))) := by
      have k : ((j.val : ℝ) - ((j.val : ℝ) + 1)) * (y 3 + y 4 * ((j.val : ℝ) + ((j.val : ℝ) + 1))) = 0 := by
        linear_combination E1 - E4
      have := (mul_eq_zero.1 k).resolve_left dr
      linarith
    have f0 : y 0 = y 4 * ((j.val : ℝ) * ((j.val : ℝ) + 1)) := by linear_combination E1 - (j.val : ℝ) * f3
    refine ⟨y 4, ?_⟩
    funext k
    fin_cases k
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f0
    · simp [vec, side, hlt, -ZMod.natCast_val, y1]
    · simp [vec, side, hlt, -ZMod.natCast_val, y2]
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f3
    · simp [vec, side, hlt, -ZMod.natCast_val]
  · rw [if_neg hlt] at hv
    rw [hv] at E4 dr
    push_cast at E4 dr
    have f3 : y 3 = -(y 4 * (j.val : ℝ)) := by
      have k : (j.val : ℝ) * (y 3 + y 4 * (j.val : ℝ)) = 0 := by linear_combination E1 - E4
      have dr' : (j.val : ℝ) ≠ 0 := by simpa using dr
      have := (mul_eq_zero.1 k).resolve_left dr'
      linarith
    have f0 : y 0 = 0 := by linear_combination E4
    refine ⟨-y 4, ?_⟩
    funext k
    fin_cases k
    · simp [vec, side, hlt, -ZMod.natCast_val, f0]
    · simp [vec, side, hlt, -ZMod.natCast_val, y1]
    · simp [vec, side, hlt, -ZMod.natCast_val, y2]
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f3
    · simp [vec, side, hlt, -ZMod.natCast_val]

/-! ## 3. The uniqueness half -/

theorem projUnique (L : Layout N1 M1 X C) (Ex : Exist N1 M1 X C) (A : ArithSys N1 M1 X C) :
    PU6.ProjectivelyUnique (pol N1 M1 X C) := by
  intro κ _ w _ σ hσ
  have hn3 : 3 ≤ nn N1 X := by simp only [nn]; omega
  have hn : 4 ≤ nn N1 X := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  -- the facet forms of the realization w
  have hF : ∀ t r, ok N1 M1 X C t r → ∃ H : Dual ℝ (ℝ × (Fin 4 → ℝ)),
      ∀ i, 0 ≤ H ((1 : ℝ), w (σ i)) ∧ (H ((1 : ℝ), w (σ i)) = 0 ↔ Inc N1 M1 X C t r i) := by
    intro t r o
    obtain ⟨H, hH⟩ := puFaceForm ((hσ _).1 (Ex.face t r o))
    exact ⟨H, fun i => ⟨(hH (σ i)).1, (hH (σ i)).2.trans σ.injective.mem_set_image⟩⟩
  choose! F hF' using hF
  have hS : Side (fun t => ((1 : ℝ), w (σ (Sum.inl t)))) (fun r => ((1 : ℝ), w (σ (Sum.inr (Sum.inl r)))))
      (fun c => ((1 : ℝ), w (σ (Sum.inr (Sum.inr c))))) F (ok N1 M1 X C) (rim N1 M1 X C) :=
    { fv := fun t r o i => hF' t r o (Sum.inl i)
      fu := fun t r o j => hF' t r o (Sum.inr (Sum.inl j))
      fw := fun t r o c => hF' t r o (Sum.inr (Sum.inr c))
      off := L.off
      row := L.row
      dom := L.dom }
  have hS' : Side (fun r => ((1 : ℝ), w (σ (Sum.inr (Sum.inl r))))) (fun t => ((1 : ℝ), w (σ (Sum.inl t))))
      (fun c => ((1 : ℝ), w (σ (Sum.inr (Sum.inr c))))) (fun r t => F t r) (fun r t => ok N1 M1 X C t r)
      (fun c r t => rim N1 M1 X C c t r) :=
    { fv := fun r t o j => hF' t r o (Sum.inr (Sum.inl j))
      fu := fun r t o i => hF' t r o (Sum.inl i)
      fw := fun r t o c => hF' t r o (Sum.inr (Sum.inr c))
      off := fun c => by obtain ⟨t, r, o, nr⟩ := L.off c; exact ⟨r, t, o, nr⟩
      row := L.colu
      dom := L.dom' }
  have hd : finrank ℝ (ℝ × (Fin 4 → ℝ)) = 5 := by simp
  have sub : ∀ x ∈ Cols N1 X, x ∈ Cols (N1 + 100) X := by
    rintro x (hx | ⟨k, hk, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨k, by omega, rfl⟩
  have tI : ∀ t : ZMod (nn N1 X), ∀ x, col N1 X t.val = x → x ∈ Cols (N1 + 100) X → ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) = t := by
    intro t x e hx
    obtain ⟨lt, e2⟩ := puCidxSpec L hx
    have := puColInj L lt (ZMod.val_lt t) (e2.trans e.symm)
    rw [this, ZMod.natCast_zmod_val]
  -- the completion step
  obtain ⟨Ψ, hΨ⟩ := completion (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100) hn hm hd hS hS' L.conn (by omega) (by omega)
    (puIota N1 X) (puIota' M1)
    (fun k l k0 k1 l0 l1 e => by
      have hk := puIotaCol L k0 k1
      have hl := puIotaCol L l0 l1
      rw [e] at hk
      exact_mod_cast hk.symm.trans hl)
    (fun k l k0 k1 l0 l1 e => by
      have hk := puIota'Val (M1 := M1) k0 k1
      have hl := puIota'Val (M1 := M1) l0 l1
      rw [e] at hk
      exact_mod_cast hk.symm.trans hl)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capD i h1 h2
      exact ⟨j, j1, j2, puLayOf L (fun a b hab => by simp only [Int.rimD, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capX i h1 h2
      exact ⟨j, j1, j2, puLayOf L (fun a b hab => by simp only [Int.rimX, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capD' j h1 h2
      exact ⟨i, i1, i2, puLayOf L (fun a b hab => by simp only [Int.rimD', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capX' j h1 h2
      exact ⟨i, i1, i2, puLayOf L (fun a b hab => by simp only [Int.rimX', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (c := (N1 : ℤ) + 40) (d := (N1 : ℤ) + 48) (c' := (M1 : ℤ) + 45) (c1 := (N1 : ℤ) + 47) (c1' := (M1 : ℤ) + 56)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (puLayOf L (fun a b hab => by simp only [Int.rimL1, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL1)
    (puLayOf L (fun a b hab => by simp only [Int.rimL2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL2)
    (puLayOf L (fun a b hab => by simp only [Int.rimL3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL3)
    (fun t => pt (col N1 X t.val)) (fun r => pt (r.val : ℝ))
    (fun a b wv pa pb cc ha hb => by
      have bE : ∀ r : ZMod (mm M1), b r = pt (r.val : ℝ) := by
        intro r
        have r1 : (r.val : ℤ) ≤ (M1 : ℤ) + 100 := by have := ZMod.val_lt r; simp only [mm] at this; omega
        have e := hb (r.val : ℤ) (by positivity) r1
        have er : puIota' M1 (r.val : ℤ) = r := by
          show (((r.val : ℤ).toNat : ℕ) : ZMod (mm M1)) = r
          rw [Int.toNat_natCast]
          exact ZMod.natCast_zmod_val r
        rw [er] at e
        rw [e]; simp [pt]
      have aI : ∀ k : ℕ, k ≤ N1 + 100 → a ((puCidx N1 X (k : ℝ) : ℕ) : ZMod (nn N1 X)) = pt (k : ℝ) := by
        intro k hk
        have e := ha (k : ℤ) (by positivity) (by omega)
        simp only [puIota, Int.cast_natCast] at e
        rw [e]; simp [pt]
      have aE : ∀ t : ZMod (nn N1 X), a t = pt (col N1 X t.val) := by
        intro t
        rcases L.mem t.val (ZMod.val_lt t) with hX | ⟨k, hk, e⟩
        · -- a column of X: condition (I4)
          have I4 := A.I4 (fun x => a ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)))
            (fun k hk => aI k (by omega))
            (by
              intro x hx y hy e
              obtain ⟨lx, ex⟩ := puCidxSpec L (sub x hx)
              obtain ⟨ly, ey⟩ := puCidxSpec L (sub y hy)
              have e1 : ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) = ((puCidx N1 X y : ℕ) : ZMod (nn N1 X)) := by
                by_contra hne
                exact poly_ne hn3 pa hne e
              have e2 : puCidx N1 X x = puCidx N1 X y := by
                have := congrArg ZMod.val e1
                rwa [ZMod.val_natCast_of_lt lx, ZMod.val_natCast_of_lt ly] at this
              rw [← ex, ← ey, e2])
            (by
              intro i
              refine ⟨![wv (Sum.inl i) 0, wv (Sum.inl i) 1, wv (Sum.inl i) 2], ![0, wv (Sum.inl i) 3, wv (Sum.inl i) 4], ?_, ?_⟩
              · intro x hx z hz hF0
                obtain ⟨lx, ex⟩ := puCidxSpec L (sub x hx)
                have zl : z < mm M1 := by simp only [mm]; omega
                have hr : rim N1 M1 X C (Sum.inl i) ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) ((z : ℕ) : ZMod (mm M1)) := by
                  show (C i).F (col N1 X ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)).val) ((((z : ℕ) : ZMod (mm M1))).val : ℝ) = 0
                  rw [ZMod.val_natCast_of_lt lx, ZMod.val_natCast_of_lt zl, ex]
                  exact hF0
                have T0 := ((cc (Sum.inl i) _ _ (L.rim_ok _ _ _ hr)).2).2 hr
                rw [bE, ZMod.val_natCast_of_lt zl] at T0
                simp only [T, pt, aff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                  Matrix.tail_cons] at T0 ⊢
                linear_combination T0
              · intro x hx z hz hall hpos
                obtain ⟨lx, ex⟩ := puCidxSpec L (sub x hx)
                have zl : z < mm M1 := by simp only [mm]; omega
                have o : ok N1 M1 X C ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) ((z : ℕ) : ZMod (mm M1)) := by
                  apply L.ok1
                  · rw [ZMod.val_natCast_of_lt lx, ex]; exact hx
                  · rw [ZMod.val_natCast_of_lt zl]; exact hz
                  · intro i'; rw [ZMod.val_natCast_of_lt lx, ZMod.val_natCast_of_lt zl, ex]; exact hall i'
                have nr : ¬ rim N1 M1 X C (Sum.inl i) ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) ((z : ℕ) : ZMod (mm M1)) := by
                  intro hr
                  have : (C i).F (col N1 X ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)).val) ((((z : ℕ) : ZMod (mm M1))).val : ℝ) = 0 := hr
                  rw [ZMod.val_natCast_of_lt lx, ZMod.val_natCast_of_lt zl, ex] at this
                  linarith
                have T1 := cc (Sum.inl i) _ _ o
                have Tpos : 0 < T (a ((puCidx N1 X x : ℕ) : ZMod (nn N1 X))) (b ((z : ℕ) : ZMod (mm M1))) (wv (Sum.inl i)) :=
                  lt_of_le_of_ne T1.1 (fun e => nr (T1.2.1 e.symm))
                rw [bE, ZMod.val_natCast_of_lt zl] at Tpos
                simp only [T, pt, aff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                  Matrix.tail_cons] at Tpos ⊢
                linarith)
          have := I4 (col N1 X t.val) hX
          rw [tI t _ rfl (L.mem t.val (ZMod.val_lt t))] at this
          exact this
        · -- an integer column
          have it : ((puCidx N1 X (k : ℝ) : ℕ) : ZMod (nn N1 X)) = t := tI t k e (Or.inr ⟨k, hk, rfl⟩)
          rw [e, ← it, aI k hk]
      exact ⟨aE, bE⟩)
  -- each vertex of w goes to a positive multiple of the vertex of pol
  have hker : ∀ i : Vtx ι N1 M1 X, ∃ l : ℝ, Ψ ((1 : ℝ), w (σ i)) = l • vec N1 M1 X C i := by
    intro i
    have z : ∀ t r, ok N1 M1 X C t r → Inc N1 M1 X C t r i → TT N1 M1 X t r (Ψ ((1 : ℝ), w (σ i))) = 0 := by
      intro t r o hi
      obtain ⟨k, kp, hk⟩ := hΨ t r o
      have e0 := (hF' t r o i).2.2 hi
      rw [hk] at e0
      exact (mul_eq_zero.1 e0).resolve_left kp.ne'
    rcases i with s | j | c
    · exact puKerV L s _ (fun t r o hi => z t r o hi)
    · exact puKerU L j _ (fun t r o hi => z t r o hi)
    · obtain ⟨l, hl⟩ := L.ker c _ (fun t r hr => z t r (L.rim_ok c t r hr) hr)
      exact ⟨l, hl⟩
  choose l hl using hker
  have lpos : ∀ i, 0 < l i := by
    intro i
    have hv := Ex.pos i
    have nn0 : ∀ t r, ok N1 M1 X C t r → 0 ≤ TT N1 M1 X t r (Ψ ((1 : ℝ), w (σ i))) := by
      intro t r o
      obtain ⟨k, kp, hk⟩ := hΨ t r o
      have := (hF' t r o i).1
      rw [hk] at this
      exact nonneg_of_mul_nonneg_right this kp
    obtain ⟨t0, r0, o0, n0⟩ : ∃ t r, ok N1 M1 X C t r ∧ ¬ Inc N1 M1 X C t r i := by
      rcases i with s | j | c
      · obtain ⟨t, o, h1, h2⟩ := L.row 0 s (s + 1)
        exact ⟨t, 0, o, fun h => h.elim h1 h2⟩
      · obtain ⟨r, o, h1, h2⟩ := L.colu 0 j (j + 1)
        exact ⟨0, r, o, fun h => h.elim h1 h2⟩
      · exact L.off c
    have p0 : 0 < TT N1 M1 X t0 r0 (Ψ ((1 : ℝ), w (σ i))) := by
      refine lt_of_le_of_ne (nn0 t0 r0 o0) (fun e => n0 ?_)
      obtain ⟨k, kp, hk⟩ := hΨ t0 r0 o0
      apply ((hF' t0 r0 o0 i).2).1
      rw [hk]
      have e' : T (pt (col N1 X t0.val)) (pt (r0.val : ℝ)) (Ψ ((1 : ℝ), w (σ i))) = 0 := e.symm
      rw [e', mul_zero]
    have hpos : 0 < hgt N1 M1 X C (Ψ ((1 : ℝ), w (σ i))) := by
      unfold hgt
      apply Finset.sum_pos'
      · intro t _
        apply Finset.sum_nonneg
        intro r _
        split_ifs with o
        · exact nn0 t r o
        · exact le_refl 0
      · refine ⟨t0, Finset.mem_univ _, ?_⟩
        apply Finset.sum_pos'
        · intro r _
          split_ifs with o
          · exact nn0 t0 r o
          · exact le_refl 0
        · refine ⟨r0, Finset.mem_univ _, ?_⟩
          rw [if_pos o0]
          exact p0
    rw [hl i, puHgtSmul] at hpos
    nlinarith
  -- the linear map J e = (hgt e, e ∘ succ)
  let J : (Fin 5 → ℝ) →ₗ[ℝ] (ℝ × (Fin 4 → ℝ)) :=
    { toFun := fun e => (hgt N1 M1 X C e, fun j => e j.succ)
      map_add' := fun e e' => Prod.ext (puHgtAdd e e') (funext fun j => rfl)
      map_smul' := fun c e => Prod.ext (puHgtSmul c e) (funext fun j => rfl) }
  have hδ : 0 < hgt N1 M1 X C ![1, 0, 0, 0, 0] := by
    obtain ⟨t0, o0, -, -⟩ := L.row 0 0 0
    unfold hgt
    apply Finset.sum_pos'
    · intro t _
      apply Finset.sum_nonneg
      intro r _
      split_ifs
      · simp [TT, T]
      · exact le_refl 0
    · refine ⟨t0, Finset.mem_univ _, ?_⟩
      apply Finset.sum_pos'
      · intro r _
        split_ifs
        · simp [TT, T]
        · exact le_refl 0
      · refine ⟨0, Finset.mem_univ _, ?_⟩
        rw [if_pos o0]
        simp [TT, T]
  have Jinj : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    have h0 : hgt N1 M1 X C e = 0 := congrArg Prod.fst he
    have h1 : ∀ j : Fin 4, e j.succ = 0 := fun j => congrFun (congrArg Prod.snd he) j
    have e1 : e 1 = 0 := h1 0
    have e2 : e 2 = 0 := h1 1
    have e3 : e 3 = 0 := h1 2
    have e4 : e 4 = 0 := h1 3
    have ee : e = e 0 • ![1, 0, 0, 0, 0] := by
      funext k
      fin_cases k <;> simp [e1, e2, e3, e4]
    rw [ee, puHgtSmul] at h0
    have e0 : e 0 = 0 := (mul_eq_zero.1 h0).resolve_right hδ.ne'
    rw [ee, e0, zero_smul]
  have h55 : finrank ℝ (Fin 5 → ℝ) = finrank ℝ (ℝ × (Fin 4 → ℝ)) := by simp
  let Jeq : (Fin 5 → ℝ) ≃ₗ[ℝ] (ℝ × (Fin 4 → ℝ)) :=
    LinearEquiv.ofBijective J ⟨Jinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h55).1 Jinj⟩
  refine ⟨Jeq.symm.trans Ψ.symm, fun i => 1 / (l i * hgt N1 M1 X C (vec N1 M1 X C i)), fun i => ⟨?_, ?_⟩⟩
  · have := lpos i
    have := Ex.pos i
    positivity
  · have hp := (Ex.pos i).ne'
    have hJ : Jeq ((hgt N1 M1 X C (vec N1 M1 X C i))⁻¹ • vec N1 M1 X C i) = ((1 : ℝ), pol N1 M1 X C i) := by
      rw [map_smul]
      refine Prod.ext ?_ (funext fun j => ?_)
      · show (hgt N1 M1 X C (vec N1 M1 X C i))⁻¹ * hgt N1 M1 X C (vec N1 M1 X C i) = 1
        exact inv_mul_cancel₀ hp
      · show (hgt N1 M1 X C (vec N1 M1 X C i))⁻¹ * vec N1 M1 X C i j.succ = pol N1 M1 X C i j
        simp only [pol, div_eq_inv_mul]
    have hΨ' : Ψ.symm (vec N1 M1 X C i) = (l i)⁻¹ • ((1 : ℝ), w (σ i)) := by
      have : vec N1 M1 X C i = (l i)⁻¹ • Ψ ((1 : ℝ), w (σ i)) := by
        rw [hl i, smul_smul, inv_mul_cancel₀ (lpos i).ne', one_smul]
      rw [this, map_smul, LinearEquiv.symm_apply_apply]
    rw [LinearEquiv.trans_apply, ← hJ, LinearEquiv.symm_apply_apply, map_smul, hΨ', smul_smul]
    congr 1
    simp only [one_div, mul_inv_rev]

end

end PT4.Arith
