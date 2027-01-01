/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Table

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. H, D, s are real numbers and w = H + D. The box condition Bx says that H, D, s are in three short intervals around 1.942419, 4.204527 and 0.049205. All vectors are in R^5, u . v is the standard bilinear pairing, and the coordinates are numbered 0 to 4. Two sequences in R^2 are defined by c_0 = (1, 0), c_(k+1) = (-D c_k'', c_k' + w c_k''), where c_k = (c_k', c_k''), and S_0 = (0, 0), S_(k+1) = S_k + c_k. Put A_k = (1, S_k, S_k) and Z_k = (1, S_(k+1), S_k). The points s_0, .., s_14 and the forms f_0, .., f_20 are explicit vectors with polynomials in H, D, s as coordinates; f_4 is the first coordinate. L_k and M_k are the forms with L_k . A_j = B(k+1, j), L_k . Z_j = B(k+1, j+1), M_k . A_j = M_k . Z_j = B(k, j), where B(k, j) = c_k' (S_j'' - S_k'') - c_k'' (S_j' - S_k'). The vectors chi, cw, cu are chi = (0, 1, H - D^2 s, -(1 + s), -(H(1 + s) + D s)), cw = (0, 0, 0, 1, H), cu = (0, 1, H - D^2 s, 0, 0). With m = floor(n/2) the far forms are Om_n = (chi . Z_m) f_4 - chi, W_n = (cw . A_m) f_4 - cw, U_n = (cu . Z_m) f_4 - cu.
The incidence lists of the f_i are the ones of the fixed table: points s_j on f_0: 0, 4, 5, 6, 7; f_1: 5, 7, 10, 11, 13; f_2: 1, 4; f_3: 4, 5, 6; f_4: 0, 1, 2, 3, 4, 5, 9, 10, 12; f_5: 0, 1, 4, 6; f_6: 0, 1, 13; f_7: 2, 3; f_8: 2, 3, 13, 14; f_9: 2, 3, 8, 13, 14; f_10: 2, 3, 8; f_11: 2, 6, 7, 8, 9, 12, 14; f_12: 2, 3, 6, 7, 12; f_13: 6, 7, 8, 9, 11, 14; f_14: 13, 14; f_15: 5, 6, 7, 10, 11; f_16: 8, 9, 10, 11; f_17: 8, 9, 10; f_18: 3, 10, 13; f_19: 3, 9, 10, 11, 12, 13; f_20: 7, 9, 11, 12. Points A_k: f_5: 0, 1; f_6: 1, 2; f_7: 0, 1; f_8: 1; f_9: 2; f_10: 2, 3; f_12: 0; f_14: 2; f_18: 2, 3; f_19: 0, 1; f_20: 0. Points Z_k: f_5: 0; f_6: 0, 1; f_7: 0, 1; f_8: 1; f_9: 2; f_10: 2, 3; f_11: 0, 1; f_12: 0; f_13: 1, 2; f_14: 1, 2; f_15: 2, 3; f_16: 2, 3; f_17: 3, 4.

Interval arithmetic. All numbers are enclosed in intervals whose end points are integers divided by 10^36, with sums, differences and products rounded outward. A finite table of such enclosures is given for the points s_j, for the forms f_i, for A_k, Z_k with k < 7 and for L_k, M_k with k < 6. A positive lower end point proves that a number is positive. The finitely many comparisons are integer comparisons.

all_get. A finite conjunction is true if and only if each of its members is true. sgn. If b is true, then a = 0, so a >= 0. If b is false, then a > 0, so a >= 0 and a is not 0. Bx.D0 and Bx.w0: the lower ends of the intervals of D and of w - D - 1 = H - 1 are positive.

pS. For each pair (i, j) outside the list the enclosure of f_i . s_j has a positive lower end.

pA, pZ. For k < 7 use the enclosures. For k >= 7 and i = 4 the value is 1. For the other i the sequence u_k = f_i . A_k satisfies u_(k+2) = w u_(k+1) - D u_k + y with a constant y. The table gives u_6 > 0, u_5 <= u_6 and (w - D - 1) u_6 + y >= 0. Then by induction u_(k+1) >= u_k > 0 for k >= 6: u_(k+2) - u_(k+1) = (w - D - 1) u_(k+1) + D (u_(k+1) - u_k) + y >= 0. No list contains an index k >= 6. The same holds for the Z_k.

y0 is read from the table.

pL, pM. For k < 6 use the enclosures. For k >= 6 the sequence u_k = L_k . s_j satisfies u_(k+2) = w u_(k+1) - D u_k + y D^(k+1) with y = D (s_j)_0 >= 0, and M_k . s_j satisfies the same with y = (s_j)_0 >= 0. The table gives u_5 > 0 and D u_4 <= u_5, and a growth lemma (growD) gives u_k > 0 for k >= 5.

Omf_dot, Wf_dot, Uf_dot are the definitions, by linearity.

cu_A, cw_Z. S_(j+1) is the first pair of A_(j+1) and of Z_j, and cu uses only this pair. S_j is the second pair of Z_j and of A_j, and cw uses only this pair.

chi_A, chi_A', cu_mono, chi_mono, cw_mono. In each case the difference of the two sides is a combination a c_j' + b c_j'' (in cu_mono with j + 1 in place of j): chi . Z_j - chi . A_j has a = 1, b = H - D^2 s; chi . Z_j - chi . A_(j+1) has a = 1 + s, b = H(1 + s) + D s; cu . Z_(j+1) - cu . Z_j has a = 1, b = H - D^2 s; chi . Z_(j+1) - chi . Z_j has a = H - D^2 s - 1 - s, b = (H - D^2 s) w - D - (H(1 + s) + D s); cw . A_(j+1) - cw . A_j has a = 1, b = H. In each case 0 < a <= b in the box, and then a c_j' + b c_j'' > 0 for all j (ck_comb): this sequence starts with a, b and satisfies u_(j+2) = w u_(j+1) - D u_j, so it grows, since w >= D + 1.

chi1, chi2, chi4, chi5. The points are s_1 = (0, 0, 0, -H - ws, 1 + s), s_2 = (0, -H + D^2 s, 1, 0, 0), s_4 = (0, -D, 0, -w, 1), s_5 = (0, -w - D^2, 1, -w - D^2, 1). Write chi = (0, 1, g, -(1 + s), -e) with g = H - D^2 s and e = H(1 + s) + D s = H + ws. Then chi . s_1 = (1 + s)(H + ws) - e(1 + s) = 0, chi . s_2 = -g + g = 0, chi . s_4 = -D + (1 + s)w - H - ws = 0, and chi . s_5 = -w - D^2 + g + (1 + s)(w + D^2) - e = g + s(w + D^2) - H - ws = 0.
chi9, chi10. Both points have the form (0, -H b + a' s, b + b' s, c' s, e' s) with c' = -D^2 b' - w e' and a' = D^2 b + c' + H e' - H b'. For such a vector chi . v = -Hb + a' s + (H - D^2 s)(b + b' s) - (1 + s)c' s - (H + ws)e' s. The part without s is 0, the coefficient of s is a' + H b' - D^2 b - c' - H e' = 0, and the coefficient of s^2 is -D^2 b' - c' - w e' = 0. For s_9 one has b = H w^2 - H D, b' = D^2 (w^2 - D), e' = D^4. For s_10 one has b = H^5 + 4H^4 D + 6H^3 D^2 - 3H^3 D + 4H^2 D^3 - 7H^2 D^2 + H D^4 - 5H D^3 + 2H D^2 - D^4 + D^3, b' = H^4 D^2 + 4H^3 D^3 + H^3 D^2 + 6H^2 D^4 + H^2 D^3 + H^2 D^2 + 4H D^5 - H D^4 + H D^3 + D^6 - D^5 + D^4 - D^3, e' = H^3 D^2 + H^2 D^4 + 3H^2 D^3 + H^2 D^2 + 2H D^5 + 4H D^4 + H D^3 + D^6 + D^5 + D^4 - D^3.

=== STATEMENTS
* all_get : Let n be a natural number and p a function from the natural numbers to {true, false} such that p(i) is true for all members i of the list 0, .., n-1 (as a computed conjunction). Then p(i) is true for every i < n.
  Reader verdict: FAITHFUL
* sgn : Let a be a real number and b a truth value such that a = 0 if b is true and a > 0 if b is false. Then a >= 0, and a = 0 if and only if b is true.
  Reader verdict: FAITHFUL
* Bx.D0 : If (H, D, s) is in the box, then D > 0. (The box: |H - 1.942419299156577680342141159189528980| <= 10^(-21), |D - 4.204526622318936838237428782330401619| <= 10^(-18), |s - 0.049204835667406831726009447094337453| <= 10^(-17).)
  Reader verdict: FAITHFUL
* Bx.w0 : If (H, D, s) is in the box, then (H + D) - D - 1 >= 0.
  Reader verdict: FAITHFUL
* pS : If (H, D, s) is in the box, i < 21, j < 15, and s_j is not in the list of points s of the form f_i, then f_i . s_j > 0.
  Reader verdict: FAITHFUL
* pA : If (H, D, s) is in the box, 2 <= i < 21, k is any natural number, and A_k is not in the list of points A of the form f_i, then f_i . A_k > 0.
  Reader verdict: FAITHFUL
* pZ : If (H, D, s) is in the box, i < 21, i is not 2 and not 3, k is any natural number, and Z_k is not in the list of points Z of the form f_i, then f_i . Z_k > 0.
  Reader verdict: FAITHFUL
* y0 : If (H, D, s) is in the box and j < 15, then the coordinate 0 of s_j is >= 0.
  Reader verdict: FAITHFUL
* pL : If (H, D, s) is in the box, 2 <= j < 15 and k >= 1, then L_k . s_j > 0.
  Reader verdict: FAITHFUL
* pM : If (H, D, s) is in the box, j < 15, j is not 2 and not 3, and k >= 3, then M_k . s_j > 0.
  Reader verdict: FAITHFUL
* Omf_dot : For all real H, D, s, every natural number n and every v in R^5: Om_n . v = (chi . Z_m) v_0 - chi . v with m = floor(n/2).
  Reader verdict: FAITHFUL
* Wf_dot : For all real H, D, every natural number n and every v in R^5: W_n . v = (cw . A_m) v_0 - cw . v with m = floor(n/2).
  Reader verdict: FAITHFUL
* Uf_dot : For all real H, D, s, every natural number n and every v in R^5: U_n . v = (cu . Z_m) v_0 - cu . v with m = floor(n/2).
  Reader verdict: FAITHFUL
* cu_A : For all real H, D, s and every natural number j: cu . A_(j+1) = cu . Z_j.
  Reader verdict: FAITHFUL
* cw_Z : For all real H, D and every natural number j: cw . Z_j = cw . A_j.
  Reader verdict: FAITHFUL
* chi_A : If (H, D, s) is in the box, then chi . A_j < chi . Z_j for every natural number j.
  Reader verdict: FAITHFUL
* chi_A' : If (H, D, s) is in the box, then chi . A_(j+1) < chi . Z_j for every natural number j.
  Reader verdict: FAITHFUL
* cu_mono : If (H, D, s) is in the box, then the sequence j -> cu . Z_j, j = 0, 1, 2, .., is strictly increasing.
  Reader verdict: FAITHFUL
* chi_mono : If (H, D, s) is in the box, then the sequence j -> chi . Z_j, j = 0, 1, 2, .., is strictly increasing.
  Reader verdict: FAITHFUL
* cw_mono : If (H, D, s) is in the box, then the sequence j -> cw . A_j, j = 0, 1, 2, .., is strictly increasing.
  Reader verdict: FAITHFUL
* chi1 : For all real H, D, s: chi . s_1 = 0.
  Reader verdict: FAITHFUL
* chi2 : For all real H, D, s: chi . s_2 = 0.
  Reader verdict: FAITHFUL
* chi4 : For all real H, D, s: chi . s_4 = 0.
  Reader verdict: FAITHFUL
* chi5 : For all real H, D, s: chi . s_5 = 0.
  Reader verdict: FAITHFUL
* chi9 : For all real H, D, s: chi . s_9 = 0.
  Reader verdict: FAITHFUL
* chi10 : For all real H, D, s: chi . s_10 = 0.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

namespace PT4

namespace HubN

/-- the far forms -/
def Omf (H D s : ℝ) (n : ℕ) : E5 := fun i => (chi H D s ⬝ᵥ PZ (H + D) D (n / 2)) * fm4 i - 1 * chi H D s i

def Wf (H D : ℝ) (n : ℕ) : E5 := fun i => (cw H ⬝ᵥ PA (H + D) D (n / 2)) * fm4 i - 1 * cw H i

def Uf (H D s : ℝ) (n : ℕ) : E5 := fun i => (cu H D s ⬝ᵥ PZ (H + D) D (n / 2)) * fm4 i - 1 * cu H D s i

/-- all forms -/
def Fo (H D s : ℝ) (n : ℕ) : F → E5
  | .f i => fo H D s i | .L k => Lf (H + D) D k | .M k => Mf (H + D) D k | .Om => Omf H D s n | .W => Wf H D n | .U => Uf H D s n

theorem all_get {n : ℕ} {p : ℕ → Bool} (h : (List.range n).all p = true) (i : ℕ) (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem sgn {a : ℝ} {b : Bool} (h0 : b = true → a = 0) (h1 : b = false → 0 < a) : 0 ≤ a ∧ (a = 0 ↔ b = true) := by
  cases b with
  | true => have := h0 rfl; exact ⟨this.symm.le, ⟨fun _ => rfl, fun _ => this⟩⟩
  | false => have := h1 rfl; exact ⟨this.le, ⟨fun e => absurd e this.ne', fun e => absurd e (by decide)⟩⟩

section

variable {H D s : ℝ}

theorem Bx.D0 (B : Bx H D s) : 0 < D := B.d.pos (by decide +kernel)

theorem Bx.w0 (B : Bx H D s) : 0 ≤ H + D - D - 1 := ((mWT B).pos (by decide +kernel)).le

theorem pS (B : Bx H D s) (i j : ℕ) (hi : i < 21) (hj : j < 15) (h : (tS i).contains j = false) : 0 < fo H D s i ⬝ᵥ Pt H D s (.s j) := by
  have h1 := all_get (all_get okS i hi) j hj
  rw [h, Bool.false_or] at h1
  exact ((mF B i hi).dot (mP B j hj)).pos h1

theorem pA (B : Bx H D s) (i : ℕ) (hi : i < 21) (h2 : 2 ≤ i) (k : ℕ) (h : (tA i).contains k = false) : 0 < fo H D s i ⬝ᵥ PA (H + D) D k := by
  have n1 : decide (i ≤ 1) = false := decide_eq_false (by omega)
  have base : ∀ k < 7, (tA i).contains k = false → 0 < fo H D s i ⬝ᵥ PA (H + D) D k := by
    intro k hk h
    have h0 := all_get okA i hi
    simp only [n1, Bool.false_or] at h0
    have h1 := all_get h0 k hk
    rw [h, Bool.false_or] at h1
    exact ((mF B i hi).dot (mCA B k (Nat.zero_le _) hk)).pos h1
  rcases Nat.lt_or_ge k 7 with hk | hk
  · exact base k hk h
  · by_cases h4 : i = 4
    · subst h4
      show 0 < fm4 ⬝ᵥ PA (H + D) D k
      rw [fm4, PA, dotv]; linarith
    · have n4 : decide (i = 4) = false := decide_eq_false h4
      have g := all_get ogA i hi
      simp only [n1, n4, Bool.false_or, Bool.and_eq_true] at g
      have m5 := (mF B i hi).dot (mCA B 5 (by norm_num) (by norm_num))
      have m6 := (mF B i hi).dot (mCA B 6 (by norm_num) (by norm_num))
      have c6 : (tA i).contains 6 = false := by interval_cases i <;> rfl
      refine grow (f := fun k => fo H D s i ⬝ᵥ PA (H + D) D k) (y := fo H D s i ⬝ᵥ Kv (H + D) D) B.D0 B.w0 (fun j => PA_rec _ _ _ j) 5
        (base 6 (by norm_num) c6) ?_ ?_ k (by omega)
      · exact sub_nonneg.mp ((m6.sub m5).nonneg g.1)
      · exact (((mWT B).mul m6).add ((mF B i hi).dot (mKv B))).nonneg g.2

theorem pZ (B : Bx H D s) (i : ℕ) (hi : i < 21) (h2 : i ≠ 2) (h3 : i ≠ 3) (k : ℕ) (h : (tZ i).contains k = false) : 0 < fo H D s i ⬝ᵥ PZ (H + D) D k := by
  have n1 : decide (i = 2) = false := decide_eq_false h2
  have n2 : decide (i = 3) = false := decide_eq_false h3
  have base : ∀ k < 7, (tZ i).contains k = false → 0 < fo H D s i ⬝ᵥ PZ (H + D) D k := by
    intro k hk h
    have h0 := all_get okZ i hi
    simp only [n1, n2, Bool.false_or] at h0
    have h1 := all_get h0 k hk
    rw [h, Bool.false_or] at h1
    exact ((mF B i hi).dot (mCZ B k (Nat.zero_le _) hk)).pos h1
  rcases Nat.lt_or_ge k 7 with hk | hk
  · exact base k hk h
  · by_cases h4 : i = 4
    · subst h4
      show 0 < fm4 ⬝ᵥ PZ (H + D) D k
      rw [fm4, PZ, dotv]; linarith
    · have n4 : decide (i = 4) = false := decide_eq_false h4
      have g := all_get ogZ i hi
      simp only [n1, n2, n4, Bool.false_or, Bool.and_eq_true] at g
      have m5 := (mF B i hi).dot (mCZ B 5 (by norm_num) (by norm_num))
      have m6 := (mF B i hi).dot (mCZ B 6 (by norm_num) (by norm_num))
      have c6 : (tZ i).contains 6 = false := by interval_cases i <;> rfl
      refine grow (f := fun k => fo H D s i ⬝ᵥ PZ (H + D) D k) (y := fo H D s i ⬝ᵥ Kv (H + D) D) B.D0 B.w0 (fun j => PZ_rec _ _ _ j) 5
        (base 6 (by norm_num) c6) ?_ ?_ k (by omega)
      · exact sub_nonneg.mp ((m6.sub m5).nonneg g.1)
      · exact (((mWT B).mul m6).add ((mF B i hi).dot (mKv B))).nonneg g.2

theorem y0 (B : Bx H D s) (j : ℕ) (hj : j < 15) : 0 ≤ Pt H D s (.s j) 0 := by
  have g := all_get okO j hj
  simp only [Bool.and_eq_true] at g
  exact (mP B j hj).1.nonneg g.1.1.1

theorem pL (B : Bx H D s) (j : ℕ) (hj : j < 15) (h2 : 2 ≤ j) (k : ℕ) (hk : 1 ≤ k) : 0 < Lf (H + D) D k ⬝ᵥ Pt H D s (.s j) := by
  have n1 : decide (j < 2) = false := decide_eq_false (by omega)
  have g := all_get okL j hj
  simp only [n1, Bool.false_or, Bool.and_eq_true] at g
  have base : ∀ k, 1 ≤ k → k < 6 → 0 < Lf (H + D) D k ⬝ᵥ Pt H D s (.s j) := by
    intro k h1 h6
    have h := all_get g.1 k h6
    rw [decide_eq_false (show ¬ k < 1 by omega), Bool.false_or] at h
    exact ((mLT B k h1 h6).dot (mP B j hj)).pos h
  rcases Nat.lt_or_ge k 6 with h6 | h6
  · exact base k hk h6
  · have m4 := (mLT B 4 (by norm_num) (by norm_num)).dot (mP B j hj)
    have m5 := (mLT B 5 (by norm_num) (by norm_num)).dot (mP B j hj)
    refine growD (f := fun k => Lf (H + D) D k ⬝ᵥ Pt H D s (.s j)) (y := D * Pt H D s (.s j) 0) B.D0 B.w0 (fun k => Lf_rec _ _ _ k) 4
      (base 5 (by norm_num) (by norm_num)) (sub_nonneg.mp ((m5.sub (B.d.mul m4)).nonneg g.2)) ?_ k (by omega)
    exact add_nonneg (mul_nonneg B.w0 (base 5 (by norm_num) (by norm_num)).le) (mul_nonneg (mul_nonneg B.D0.le (y0 B j hj)) (pow_nonneg B.D0.le _))

theorem pM (B : Bx H D s) (j : ℕ) (hj : j < 15) (h2 : j ≠ 2) (h3 : j ≠ 3) (k : ℕ) (hk : 3 ≤ k) : 0 < Mf (H + D) D k ⬝ᵥ Pt H D s (.s j) := by
  have g := all_get okM j hj
  simp only [decide_eq_false h2, decide_eq_false h3, Bool.false_or, Bool.and_eq_true] at g
  have base : ∀ k, 3 ≤ k → k < 6 → 0 < Mf (H + D) D k ⬝ᵥ Pt H D s (.s j) := by
    intro k h1 h6
    have h := all_get g.1 k h6
    rw [decide_eq_false (show ¬ k < 3 by omega), Bool.false_or] at h
    exact ((mMT B k h1 h6).dot (mP B j hj)).pos h
  rcases Nat.lt_or_ge k 6 with h6 | h6
  · exact base k hk h6
  · have m4 := (mMT B 4 (by norm_num) (by norm_num)).dot (mP B j hj)
    have m5 := (mMT B 5 (by norm_num) (by norm_num)).dot (mP B j hj)
    refine growD (f := fun k => Mf (H + D) D k ⬝ᵥ Pt H D s (.s j)) (y := Pt H D s (.s j) 0) B.D0 B.w0 (fun k => Mf_rec _ _ _ k) 4
      (base 5 (by norm_num) (by norm_num)) (sub_nonneg.mp ((m5.sub (B.d.mul m4)).nonneg g.2)) ?_ k (by omega)
    exact add_nonneg (mul_nonneg B.w0 (base 5 (by norm_num) (by norm_num)).le) (mul_nonneg (y0 B j hj) (pow_nonneg B.D0.le _))

/-! ## the far forms -/
theorem Omf_dot (n : ℕ) (v : E5) : Omf H D s n ⬝ᵥ v = (chi H D s ⬝ᵥ PZ (H + D) D (n / 2)) * v 0 - chi H D s ⬝ᵥ v := by
  unfold Omf; rw [lc, one_mul, fm4, dot5c]; ring

theorem Wf_dot (n : ℕ) (v : E5) : Wf H D n ⬝ᵥ v = (cw H ⬝ᵥ PA (H + D) D (n / 2)) * v 0 - cw H ⬝ᵥ v := by
  unfold Wf; rw [lc, one_mul, fm4, dot5c]; ring

theorem Uf_dot (n : ℕ) (v : E5) : Uf H D s n ⬝ᵥ v = (cu H D s ⬝ᵥ PZ (H + D) D (n / 2)) * v 0 - cu H D s ⬝ᵥ v := by
  unfold Uf; rw [lc, one_mul, fm4, dot5c]; ring

theorem cu_A (j : ℕ) : cu H D s ⬝ᵥ PA (H + D) D (j + 1) = cu H D s ⬝ᵥ PZ (H + D) D j := by rw [cu, PZ, PA, dotv, dotv]; ring

theorem cw_Z (j : ℕ) : cw H ⬝ᵥ PZ (H + D) D j = cw H ⬝ᵥ PA (H + D) D j := by rw [cw, PZ, PA, dotv, dotv]; ring

theorem chi_A (B : Bx H D s) (j : ℕ) : chi H D s ⬝ᵥ PA (H + D) D j < chi H D s ⬝ᵥ PZ (H + D) D j := by
  have hH := B.h; have hD := B.d; have hs := B.s
  have h : chi H D s ⬝ᵥ PZ (H + D) D j - chi H D s ⬝ᵥ PA (H + D) D j = 1 * (ck (H + D) D j).1 + (H - D ^ 2 * s) * (ck (H + D) D j).2 := by
    obtain ⟨a, b⟩ := sg_ck (H + D) D j
    rw [chi, PZ, PA, dotv, dotv, a, b]; ring
  have k : (1 : ℝ) ≤ H - D ^ 2 * s := by
    rw [← sub_nonneg]
    apply Mem.nonneg
    · ivl
    · decide +kernel
  have := ck_comb B.D0 B.w0 1 (H - D ^ 2 * s) one_pos k j
  linarith

theorem kap1 (B : Bx H D s) : (1 : ℝ) ≤ H - D ^ 2 * s := by
  have hH := B.h; have hD := B.d; have hs := B.s
  rw [← sub_nonneg]
  apply Mem.nonneg
  · ivl
  · decide +kernel

theorem chi_A' (B : Bx H D s) (j : ℕ) : chi H D s ⬝ᵥ PA (H + D) D (j + 1) < chi H D s ⬝ᵥ PZ (H + D) D j := by
  have hH := B.h; have hD := B.d; have hs := B.s
  have h : chi H D s ⬝ᵥ PZ (H + D) D j - chi H D s ⬝ᵥ PA (H + D) D (j + 1) = (1 + s) * (ck (H + D) D j).1 + (H * (1 + s) + D * s) * (ck (H + D) D j).2 := by
    obtain ⟨a, b⟩ := sg_ck (H + D) D j
    rw [chi, PZ, PA, dotv, dotv, a, b]; ring
  have k0 : 0 < 1 + s := by
    apply Mem.pos
    · ivl
    · decide +kernel
  have k1 : 0 ≤ (H * (1 + s) + D * s) - (1 + s) := by
    apply Mem.nonneg
    · ivl
    · decide +kernel
  have := ck_comb B.D0 B.w0 _ _ k0 (sub_nonneg.mp k1) j
  linarith

theorem cu_mono (B : Bx H D s) : StrictMono fun j => cu H D s ⬝ᵥ PZ (H + D) D j := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have h : cu H D s ⬝ᵥ PZ (H + D) D (j + 1) - cu H D s ⬝ᵥ PZ (H + D) D j = 1 * (ck (H + D) D (j + 1)).1 + (H - D ^ 2 * s) * (ck (H + D) D (j + 1)).2 := by
    obtain ⟨a, b⟩ := sg_ck (H + D) D (j + 1)
    rw [cu, PZ, PZ, dotv, dotv, a, b]; ring
  have := ck_comb B.D0 B.w0 1 (H - D ^ 2 * s) one_pos (kap1 B) (j + 1)
  show cu H D s ⬝ᵥ PZ (H + D) D j < cu H D s ⬝ᵥ PZ (H + D) D (j + 1)
  linarith

theorem chi_mono (B : Bx H D s) : StrictMono fun j => chi H D s ⬝ᵥ PZ (H + D) D j := by
  have hH := B.h; have hD := B.d; have hs := B.s
  refine strictMono_nat_of_lt_succ fun j => ?_
  have h : chi H D s ⬝ᵥ PZ (H + D) D (j + 1) - chi H D s ⬝ᵥ PZ (H + D) D j = (H - D ^ 2 * s - 1 - s) * (ck (H + D) D j).1
      + ((H - D ^ 2 * s) * (H + D) - D - (H * (1 + s) + D * s)) * (ck (H + D) D j).2 := by
    obtain ⟨a, b⟩ := sg_ck (H + D) D j
    obtain ⟨a', b'⟩ := sg_ck (H + D) D (j + 1)
    rw [chi, PZ, PZ, dotv, dotv, a', b', a, b]
    simp only [ck]; ring
  have k0 : 0 < H - D ^ 2 * s - 1 - s := by
    apply Mem.pos
    · ivl
    · decide +kernel
  have k1 : 0 ≤ ((H - D ^ 2 * s) * (H + D) - D - (H * (1 + s) + D * s)) - (H - D ^ 2 * s - 1 - s) := by
    apply Mem.nonneg
    · ivl
    · decide +kernel
  have := ck_comb B.D0 B.w0 _ _ k0 (sub_nonneg.mp k1) j
  show chi H D s ⬝ᵥ PZ (H + D) D j < chi H D s ⬝ᵥ PZ (H + D) D (j + 1)
  linarith

theorem cw_mono (B : Bx H D s) : StrictMono fun j => cw H ⬝ᵥ PA (H + D) D j := by
  have hH := B.h
  refine strictMono_nat_of_lt_succ fun j => ?_
  have h : cw H ⬝ᵥ PA (H + D) D (j + 1) - cw H ⬝ᵥ PA (H + D) D j = 1 * (ck (H + D) D j).1 + H * (ck (H + D) D j).2 := by
    obtain ⟨a, b⟩ := sg_ck (H + D) D j
    rw [cw, PA, PA, dotv, dotv, a, b]; ring
  have k : (1 : ℝ) ≤ H := by
    rw [← sub_nonneg]
    apply Mem.nonneg
    · ivl
    · decide +kernel
  have := ck_comb B.D0 B.w0 1 H one_pos k j
  show cw H ⬝ᵥ PA (H + D) D j < cw H ⬝ᵥ PA (H + D) D (j + 1)
  linarith

theorem chi1 : chi H D s ⬝ᵥ pt1 H D s = 0 := zP (by ring)

theorem chi2 : chi H D s ⬝ᵥ pt2 H D s = 0 := zP (by ring)

theorem chi4 : chi H D s ⬝ᵥ pt4 H D s = 0 := zP (by ring)

theorem chi5 : chi H D s ⬝ᵥ pt5 H D s = 0 := zP (by ring)

theorem chi9 : chi H D s ⬝ᵥ pt9 H D s = 0 := zP (by ring)

set_option maxHeartbeats 1600000 in
theorem chi10 : chi H D s ⬝ᵥ pt10 H D s = 0 := zP (by ring)

end

end HubN

end PT4
