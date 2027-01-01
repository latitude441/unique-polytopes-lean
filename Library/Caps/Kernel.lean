/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DimSix.Main
public import Library.Caps.Level
public import Library.Caps.Combinatorics

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. n is a positive natural number, th = 2 pi / n, and the angle ang(t) of a residue t modulo n is th times the representative of t in {0,...,n-1}. A cell is a pair s = (s_1, s_2) of residues. Its form on R^5 is
T_s(x) = x_4 - cos(ang s_1) x_0 - sin(ang s_1) x_1 - cos(ang s_2) x_2 - sin(ang s_2) x_3
(coordinates numbered 0 to 4; x_4 is the height). The polygon vertices are VE_i = (cos(ang i + th/2), sin(ang i + th/2), 0, 0, cos(th/2)) and UE_j, the same in the coordinates 2 and 3. The points VC_i = (cos(ang i), sin(ang i), 0, 0, cos th) and UC_j are analogous, and ctr = (0,0,0,0,1). The three levels are p = 1 - cos th, q = cos th - cos 2th, Q = cos(th/2) - cos(3th/2). The vector of the cap of a kind with the centre c = (c_1, c_2) is p VE + Q UC for D, Q VC + p UE for D', p VC + q UC for X, q VC + p UC for X', and VC + UC + p ctr for O. For n >= 7 the lemma `level_pos` gives 0 < p < q, 0 < Q, cos th > 0 and cos(th/2) > 0.

1. Angles. n_th: n th = 2 pi by definition. ang_add: the representatives of t + e and of t differ by e minus a multiple of n, and n th = 2 pi. cos_add' and sin_add' follow by periodicity. th_pos, th_lt: 0 < 2 pi / n < pi for n >= 3. sin_th, sin_th2: th and th/2 lie strictly between 0 and pi.
sin_half_ne: for r not equal to r' the number |ang r - ang r'| / 2 is k pi / n with 0 < k < n, so its sine is not 0.
circle3: let a cos(theta) + b sin(theta) = m at the three angles theta_i = ang(r_i) + f. Subtract the equations of two residues and use the formulas for the difference of two cosines and of two sines. This gives sin((ang r - ang r')/2) times (b cos(mu) - a sin(mu)) = 0, where mu is the mean of the two angles, and the first factor is not 0 by sin_half_ne. So b cos(mu) = a sin(mu) for the means mu_12 and mu_13. The difference mu_13 - mu_12 is (ang r_3 - ang r_2)/2, so sin(mu_13 - mu_12) is not 0, the two linear equations for (a, b) are independent, and a = b = 0.

2. The kernel at a cap. T_rot: if the cell c + e has the angles b + d and g + k, then with u = cos b x_0 + sin b x_1, v = cos b x_1 - sin b x_0, u' = cos g x_2 + sin g x_3, v' = cos g x_3 - sin g x_2 its form is x_4 - (u cos d + v sin d) - (u' cos k + v' sin k). This is the addition theorem.
fin: if w = (P cos b, P sin b, R cos g, R sin g, w_4) and u = c P, v = 0, u' = c R, v' = 0, x_4 = c w_4, then x = c w. Turn the two planes back.
cap_kernel: let x be a zero of the forms of all boundary cells of the cap. Four cells are enough.
Kind D: take b = ang c_1 + th/2, g = ang c_2. The cells with the offsets (0,1) and (1,1) have d = -th/2 and d = th/2 and the same k = th, so v sin(th/2) = 0 and v = 0. The cells (0,1) and (0,-1) have k = th and k = -th, so v' = 0. Now (0,1) gives x_4 = u cos(th/2) + u' cos th, and (-1,0) gives x_4 = u cos(3th/2) + u'. The difference is u Q = u' p. So (u, u') = (u/p)(p, Q) and x_4 = (u/p)(p cos(th/2) + Q cos th), and by fin x is u/p times the cap vector.
Kind D': the same with the two planes exchanged.
Kind X: take b = ang c_1, g = ang c_2. The cells (1,1), (1,-1), (-1,1) give v = v' = 0. The cells (1,1) and (2,0) give x_4 = u cos th + u' cos th = u cos 2th + u', so u q = u' p and x is u/p times the cap vector. Kind X': the same with the planes exchanged, with the cell (0,2).
Kind O: the cells (1,0) and (-1,0) give v = 0, the cells (0,1) and (0,-1) give v' = 0, and x_4 = u cos th + u' = u + u' cos th gives (u' - u) p = 0, so u = u'. Then x_4 = u (1 + cos th) = u (2 cos th + p), and x is u times the cap vector.

3. small_ne: two natural numbers a < b < 55 <= n are their own remainders modulo n. two_eq: write the two equations with the centre angle beta = ang i + th/2 and the two angles beta - th/2 and beta + th/2. Their difference is 2 sin(th/2) (cos beta y1 - sin beta y0) = 0, so (y0, y1) = c (cos beta, sin beta) with c = cos beta y0 + sin beta y1, and half of the sum gives h = c cos(th/2).

4. Signs. The number A(k) = cos(th/2) - cos(ang k - th/2) satisfies (lemma `level_A`) A(k) = 0 for k = 0, 1, A(k) = Q for k = -1, 2, and A(k) > Q otherwise. This gives A_sign. By `T_points`, T_s(VE_i) = A(s_1 - i) and T_s(UE_i) = A(s_2 - i). By sub_iff the condition s - i in {0, 1} means s in {i, i + 1}. This gives VE_sign and UE_sign.

5. span_top: suppose that the vectors do not span R^5. Then a linear form f that is not 0 vanishes on all of them. On the vertices VE_i this says f_0 cos(ang i + th/2) + f_1 sin(ang i + th/2) = -cos(th/2) f_4 for the residues i = 0, 1, 2, which are different by small_ne. By circle3 f_0 = f_1 = 0. The vertices UE_i give f_2 = f_3 = 0. Then cos(th/2) f_4 = 0, so f_4 = 0 and f = 0, a contradiction.
height: the heights are cos(th/2) for the polygon vertices, p cos(th/2) + Q cos th for D and D', p cos th + q cos th for X and X', and 2 cos th + p for O. All are positive by `level_pos`.
centre_hole: the offset (0,0) is in the hole list of each kind.

=== STATEMENTS
* n_th : For every positive natural number n, n th = 2 pi, where th = 2 pi / n.
  Reader verdict: FAITHFUL
* ang_add : For n positive, a residue t modulo n and an integer e there is an integer m with ang(t + e) = ang(t) + e th + m (2 pi).
  Reader verdict: FAITHFUL
* cos_add' : For n positive, a residue t modulo n and an integer e, cos(ang(t + e)) = cos(ang(t) + e th).
  Reader verdict: FAITHFUL
* sin_add' : For n positive, a residue t modulo n and an integer e, sin(ang(t + e)) = sin(ang(t) + e th).
  Reader verdict: FAITHFUL
* th_pos : For n positive, 0 < th.
  Reader verdict: FAITHFUL
* th_lt : For n >= 3, th < pi.
  Reader verdict: FAITHFUL
* sin_th : For n >= 3, 0 < sin(th).
  Reader verdict: FAITHFUL
* sin_th2 : For n >= 3, 0 < sin(th / 2).
  Reader verdict: FAITHFUL
* circle3 : Let n be positive, let r_1, r_2, r_3 be three pairwise different residues modulo n, and let f, a, b, m be real numbers with a cos(ang(r_i) + f) + b sin(ang(r_i) + f) = m for i = 1, 2, 3. Then a = 0 and b = 0.
  Reader verdict: FAITHFUL
* fin : Let x, w be vectors of R^5 (coordinates 0 to 4) and b, g, c, P, R real numbers with w_0 = P cos b, w_1 = P sin b, w_2 = R cos g, w_3 = R sin g, cos b x_0 + sin b x_1 = c P, cos b x_1 - sin b x_0 = 0, cos g x_2 + sin g x_3 = c R, cos g x_3 - sin g x_2 = 0 and x_4 = c w_4. Then x = c w.
  Reader verdict: FAITHFUL
* cap_kernel : Let n >= 7, let k be one of the five kinds D, D', X, X', O, let c be a cell and x in R^5 a vector with T_s(x) = 0 for every boundary cell s = shift c e, e in the boundary list of k. Then x = r (cap vector of the kind k with the centre c) for some real number r. The number r can be 0 or negative.
  Reader verdict: FAITHFUL
* small_ne : For n >= 55 and natural numbers a < b < 55, the residues of a and b modulo n are different.
  Reader verdict: FAITHFUL
* two_eq : Let n >= 7, i a residue modulo n and y0, y1, h real numbers with h = cos(ang i) y0 + sin(ang i) y1 and h = cos(ang(i + 1)) y0 + sin(ang(i + 1)) y1. Then there is a real number c with y0 = c cos(ang i + th/2), y1 = c sin(ang i + th/2) and h = c cos(th/2).
  Reader verdict: FAITHFUL
* A_sign : For n >= 7 and a residue k modulo n, A(k) >= 0, and A(k) = 0 if and only if k = 0 or k = 1. Here A(k) = cos(th/2) - cos(ang(k) - th/2).
  Reader verdict: FAITHFUL
* sub_iff : For any positive natural number n and residues s, i modulo n: s - i = 0 or s - i = 1 holds if and only if s = i or s = i + 1.
  Reader verdict: FAITHFUL
* VE_sign : For n >= 7, a cell s and a residue i: T_s(VE_i) >= 0, and T_s(VE_i) = 0 if and only if s_1 = i or s_1 = i + 1.
  Reader verdict: FAITHFUL
* UE_sign : For n >= 7, a cell s and a residue i: T_s(UE_i) >= 0, and T_s(UE_i) = 0 if and only if s_2 = i or s_2 = i + 1.
  Reader verdict: FAITHFUL
* span_top : Let n >= 55 and let z be any map from an index set to the cells (the centres of the optional caps). Then the vectors vx z a, for a in the two polygons, the forced caps and the optional caps, span R^5.
  Reader verdict: FAITHFUL
* height : Let n >= 7 and let z be any map from an index set to the cells. For every vertex name a, the last coordinate (the height) of the vector vx z a is positive.
  Reader verdict: FAITHFUL
* centre_hole : For every positive natural number n, every kind k and every cell c, the cell c is in the hole of the cap of the kind k with the centre c.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4.Cap

namespace Ker

section

variable {n : ℕ} [NeZero n]

/-! ### 1. Angles -/
theorem n_th : (n : ℝ) * th n = 2 * Real.pi := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  unfold th
  field_simp

/-- the angle of t + e, up to full turns -/
theorem ang_add (t : ZMod n) (e : ℤ) : ∃ m : ℤ, ang (t + (e : ZMod n)) = ang t + e * th n + m * (2 * Real.pi) := by
  have h : (((t + (e : ZMod n)).val : ℤ) : ZMod n) = ((t.val + e : ℤ) : ZMod n) := by
    push_cast
    simp
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨m, hm⟩ := h
  have h' : ((t.val : ℝ) + e) - ((t + (e : ZMod n)).val : ℝ) = n * m := by exact_mod_cast hm
  have h1 : ((t + (e : ZMod n)).val : ℝ) = t.val + e - n * m := by linarith
  refine ⟨-m, ?_⟩
  unfold ang
  rw [h1]
  have h2 := n_th (n := n)
  push_cast
  linear_combination (-(m : ℝ)) * h2

theorem cos_add' (t : ZMod n) (e : ℤ) : Real.cos (ang (t + (e : ZMod n))) = Real.cos (ang t + e * th n) := by
  obtain ⟨m, hm⟩ := ang_add t e
  rw [hm, Real.cos_add_int_mul_two_pi]

theorem sin_add' (t : ZMod n) (e : ℤ) : Real.sin (ang (t + (e : ZMod n))) = Real.sin (ang t + e * th n) := by
  obtain ⟨m, hm⟩ := ang_add t e
  rw [hm, Real.sin_add_int_mul_two_pi]

theorem th_pos : 0 < th n := by
  have h : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold th
  have := Real.pi_pos
  positivity

omit [NeZero n] in
theorem th_lt (hn : 3 ≤ n) : th n < Real.pi := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold th
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

theorem sin_th (hn : 3 ≤ n) : 0 < Real.sin (th n) := Real.sin_pos_of_pos_of_lt_pi th_pos (th_lt hn)

theorem sin_th2 (hn : 3 ≤ n) : 0 < Real.sin (th n / 2) := by
  have h1 := th_pos (n := n)
  have h2 := th_lt hn
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- half the difference of the angles of two residues is no multiple of pi -/
theorem sin_half_ne (r r' : ZMod n) (h : r ≠ r') : Real.sin ((ang r - ang r') / 2) ≠ 0 := by
  have hv : r.val ≠ r'.val := fun e => h (ZMod.val_injective n e)
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have key : ∀ a b : ℕ, a < b → b < n → 0 < Real.sin (((b : ℝ) * th n - a * th n) / 2) := by
    intro a b hab hb
    have h1 : (a : ℝ) < b := by exact_mod_cast hab
    have h2 : (b : ℝ) < n := by exact_mod_cast hb
    have h3 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h4 := th_pos (n := n)
    have h5 := n_th (n := n)
    apply Real.sin_pos_of_pos_of_lt_pi
    · nlinarith
    · nlinarith
  unfold ang
  rcases lt_or_gt_of_ne hv with hl | hl
  · have := key _ _ hl (ZMod.val_lt r')
    have e : ((r.val : ℝ) * th n - r'.val * th n) / 2 = -(((r'.val : ℝ) * th n - r.val * th n) / 2) := by ring
    rw [e, Real.sin_neg]
    linarith [this]
  · exact (key _ _ hl (ZMod.val_lt r)).ne'

/-- three different points of a circle are affinely independent: a form a cos + b sin with one value at three residues is 0 -/
theorem circle3 (r₁ r₂ r₃ : ZMod n) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) (f a b m : ℝ)
    (e1 : a * Real.cos (ang r₁ + f) + b * Real.sin (ang r₁ + f) = m) (e2 : a * Real.cos (ang r₂ + f) + b * Real.sin (ang r₂ + f) = m)
    (e3 : a * Real.cos (ang r₃ + f) + b * Real.sin (ang r₃ + f) = m) : a = 0 ∧ b = 0 := by
  have step : ∀ r r' : ZMod n, r ≠ r' → a * Real.cos (ang r + f) + b * Real.sin (ang r + f) = m →
      a * Real.cos (ang r' + f) + b * Real.sin (ang r' + f) = m →
      b * Real.cos ((ang r + f + (ang r' + f)) / 2) - a * Real.sin ((ang r + f + (ang r' + f)) / 2) = 0 := by
    intro r r' hr h h'
    have h1 := Real.cos_sub_cos (ang r + f) (ang r' + f)
    have h2 := Real.sin_sub_sin (ang r + f) (ang r' + f)
    have h3 : (ang r + f - (ang r' + f)) / 2 = (ang r - ang r') / 2 := by ring
    rw [h3] at h1 h2
    have h4 := sin_half_ne r r' hr
    have h5 : Real.sin ((ang r - ang r') / 2) *
        (b * Real.cos ((ang r + f + (ang r' + f)) / 2) - a * Real.sin ((ang r + f + (ang r' + f)) / 2)) = 0 := by
      linear_combination (1 / 2) * h - (1 / 2) * h' - (a / 2) * h1 - (b / 2) * h2
    exact (mul_eq_zero.1 h5).resolve_left h4
  have s1 := step r₁ r₂ h12 e1 e2
  have s2 := step r₁ r₃ h13 e1 e3
  have h6 : Real.sin ((ang r₁ + f + (ang r₃ + f)) / 2 - (ang r₁ + f + (ang r₂ + f)) / 2) ≠ 0 := by
    have h7 : (ang r₁ + f + (ang r₃ + f)) / 2 - (ang r₁ + f + (ang r₂ + f)) / 2 = (ang r₃ - ang r₂) / 2 := by ring
    rw [h7]
    exact sin_half_ne r₃ r₂ h23.symm
  rw [Real.sin_sub] at h6
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_right h6
    linear_combination Real.cos ((ang r₁ + f + (ang r₃ + f)) / 2) * s1 - Real.cos ((ang r₁ + f + (ang r₂ + f)) / 2) * s2
  · refine (mul_eq_zero.1 ?_).resolve_right h6
    linear_combination Real.sin ((ang r₁ + f + (ang r₃ + f)) / 2) * s1 - Real.sin ((ang r₁ + f + (ang r₂ + f)) / 2) * s2

/-! ### 2. The kernel at a cap -/
/-- the form of the cell c + e in the frames with the first axes at the angles b, g -/
theorem T_rot (c : Cl n) (e : ℤ × ℤ) (x : E5) (b d g k : ℝ) (h1 : ang c.1 + e.1 * th n = b + d) (h2 : ang c.2 + e.2 * th n = g + k) :
    T (shift c e) x = x 4 - ((Real.cos b * x 0 + Real.sin b * x 1) * Real.cos d + (Real.cos b * x 1 - Real.sin b * x 0) * Real.sin d)
      - ((Real.cos g * x 2 + Real.sin g * x 3) * Real.cos k + (Real.cos g * x 3 - Real.sin g * x 2) * Real.sin k) := by
  rw [T_apply]
  simp only [shift]
  rw [cos_add', sin_add', cos_add', sin_add', h1, h2, Real.cos_add, Real.sin_add, Real.cos_add, Real.sin_add]
  ring

/-- a vector with the frame coordinates (c P, 0), (c R, 0) and the height c w4 is c w -/
theorem fin (x w : E5) (b g c P R : ℝ) (w0 : w 0 = P * Real.cos b) (w1 : w 1 = P * Real.sin b) (w2 : w 2 = R * Real.cos g) (w3 : w 3 = R * Real.sin g)
    (hu : Real.cos b * x 0 + Real.sin b * x 1 = c * P) (hv : Real.cos b * x 1 - Real.sin b * x 0 = 0)
    (hu' : Real.cos g * x 2 + Real.sin g * x 3 = c * R) (hv' : Real.cos g * x 3 - Real.sin g * x 2 = 0) (h4 : x 4 = c * w 4) : x = c • w := by
  have hb := Real.sin_sq_add_cos_sq b
  have hg := Real.sin_sq_add_cos_sq g
  funext i
  fin_cases i
  · show x 0 = c * w 0
    rw [w0]
    linear_combination Real.cos b * hu - Real.sin b * hv - x 0 * hb
  · show x 1 = c * w 1
    rw [w1]
    linear_combination Real.sin b * hu + Real.cos b * hv - x 1 * hb
  · show x 2 = c * w 2
    rw [w2]
    linear_combination Real.cos g * hu' - Real.sin g * hv' - x 2 * hg
  · show x 3 = c * w 3
    rw [w3]
    linear_combination Real.sin g * hu' + Real.cos g * hv' - x 3 * hg
  · exact h4

/-- (2.2) at a cap: the forms of its boundary cells determine it up to a factor -/
theorem cap_kernel (hn : 7 ≤ n) (k : Kind) (c : Cl n) (x : E5) (h : ∀ e ∈ k.bd, T (shift c e) x = 0) : ∃ r : ℝ, x = r • cap k c := by
  obtain ⟨hp, hpq, hQ, hC, hC2⟩ := level_pos hn
  have hs := sin_th (n := n) (by omega)
  have hs2 := sin_th2 (n := n) (by omega)
  have hq : 0 < q n := hp.trans hpq
  have c3 : (3 : ℝ) * th n / 2 = th n + th n / 2 := by ring
  cases k with
  | D =>
    have a1 := h (0, 1) (by simp [Kind.bd])
    have a2 := h (0, -1) (by simp [Kind.bd])
    have a3 := h (1, 1) (by simp [Kind.bd])
    have a4 := h (-1, 0) (by simp [Kind.bd])
    rw [T_rot c _ x (ang c.1 + th n / 2) (-(th n / 2)) (ang c.2) (th n) (by push_cast; ring) (by push_cast; ring), Real.cos_neg, Real.sin_neg] at a1
    rw [T_rot c _ x (ang c.1 + th n / 2) (-(th n / 2)) (ang c.2) (-(th n)) (by push_cast; ring) (by push_cast; ring), Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg] at a2
    rw [T_rot c _ x (ang c.1 + th n / 2) (th n / 2) (ang c.2) (th n) (by push_cast; ring) (by push_cast; ring)] at a3
    rw [T_rot c _ x (ang c.1 + th n / 2) (-(3 * th n / 2)) (ang c.2) 0 (by push_cast; ring) (by push_cast; ring), Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero] at a4
    set u := Real.cos (ang c.1 + th n / 2) * x 0 + Real.sin (ang c.1 + th n / 2) * x 1 with hu
    set v := Real.cos (ang c.1 + th n / 2) * x 1 - Real.sin (ang c.1 + th n / 2) * x 0 with hv
    set u' := Real.cos (ang c.2) * x 2 + Real.sin (ang c.2) * x 3 with hu'
    set v' := Real.cos (ang c.2) * x 3 - Real.sin (ang c.2) * x 2 with hv'
    have hv0 : v = 0 := (mul_eq_zero.1 (show v * Real.sin (th n / 2) = 0 by linear_combination (1 / 2) * a1 - (1 / 2) * a3)).resolve_right hs2.ne'
    have hv0' : v' = 0 := (mul_eq_zero.1 (show v' * Real.sin (th n) = 0 by linear_combination (1 / 2) * a2 - (1 / 2) * a1)).resolve_right hs.ne'
    rw [hv0, hv0'] at a1 a4
    have key : u * Q n = u' * p n := by unfold Q p; linear_combination a4 - a1
    have key' : u' = u / p n * Q n := by field_simp; linarith
    refine ⟨u / p n, fin x _ (ang c.1 + th n / 2) (ang c.2) _ (p n) (Q n) ?_ ?_ ?_ ?_ ?_ hv0 key' hv0' ?_⟩
    · simp [cap, VE, UC]
    · simp [cap, VE, UC]
    · simp [cap, VE, UC]
    · simp [cap, VE, UC]
    · rw [← hu]; field_simp
    · have e4 : cap Kind.D c 4 = p n * Real.cos (th n / 2) + Q n * Real.cos (th n) := by simp [cap, VE, UC]
      have e5 : u / p n * p n = u := by field_simp
      rw [e4]
      linear_combination a1 + Real.cos (th n) * key' - Real.cos (th n / 2) * e5
  | D' =>
    have a1 := h (1, 0) (by simp [Kind.bd])
    have a2 := h (-1, 0) (by simp [Kind.bd])
    have a3 := h (1, 1) (by simp [Kind.bd])
    have a4 := h (0, -1) (by simp [Kind.bd])
    rw [T_rot c _ x (ang c.1) (th n) (ang c.2 + th n / 2) (-(th n / 2)) (by push_cast; ring) (by push_cast; ring), Real.cos_neg, Real.sin_neg] at a1
    rw [T_rot c _ x (ang c.1) (-(th n)) (ang c.2 + th n / 2) (-(th n / 2)) (by push_cast; ring) (by push_cast; ring), Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg] at a2
    rw [T_rot c _ x (ang c.1) (th n) (ang c.2 + th n / 2) (th n / 2) (by push_cast; ring) (by push_cast; ring)] at a3
    rw [T_rot c _ x (ang c.1) 0 (ang c.2 + th n / 2) (-(3 * th n / 2)) (by push_cast; ring) (by push_cast; ring), Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero] at a4
    set u := Real.cos (ang c.1) * x 0 + Real.sin (ang c.1) * x 1 with hu
    set v := Real.cos (ang c.1) * x 1 - Real.sin (ang c.1) * x 0 with hv
    set u' := Real.cos (ang c.2 + th n / 2) * x 2 + Real.sin (ang c.2 + th n / 2) * x 3 with hu'
    set v' := Real.cos (ang c.2 + th n / 2) * x 3 - Real.sin (ang c.2 + th n / 2) * x 2 with hv'
    have hv0' : v' = 0 := (mul_eq_zero.1 (show v' * Real.sin (th n / 2) = 0 by linear_combination (1 / 2) * a1 - (1 / 2) * a3)).resolve_right hs2.ne'
    have hv0 : v = 0 := (mul_eq_zero.1 (show v * Real.sin (th n) = 0 by linear_combination (1 / 2) * a2 - (1 / 2) * a1)).resolve_right hs.ne'
    rw [hv0, hv0'] at a1 a4
    have key : u' * Q n = u * p n := by unfold Q p; linear_combination a4 - a1
    have key' : u = u' / p n * Q n := by field_simp; linarith
    refine ⟨u' / p n, fin x _ (ang c.1) (ang c.2 + th n / 2) _ (Q n) (p n) ?_ ?_ ?_ ?_ key' hv0 ?_ hv0' ?_⟩
    · simp [cap, VC, UE]
    · simp [cap, VC, UE]
    · simp [cap, VC, UE]
    · simp [cap, VC, UE]
    · rw [← hu']; field_simp
    · have e4 : cap Kind.D' c 4 = Q n * Real.cos (th n) + p n * Real.cos (th n / 2) := by simp [cap, VC, UE]
      have e5 : u' / p n * p n = u' := by field_simp
      rw [e4]
      linear_combination a1 + Real.cos (th n) * key' - Real.cos (th n / 2) * e5
  | X =>
    have a1 := h (1, 1) (by simp [Kind.bd])
    have a2 := h (1, -1) (by simp [Kind.bd])
    have a3 := h (-1, 1) (by simp [Kind.bd])
    have a4 := h (2, 0) (by simp [Kind.bd])
    rw [T_rot c _ x (ang c.1) (th n) (ang c.2) (th n) (by push_cast; ring) (by push_cast; ring)] at a1
    rw [T_rot c _ x (ang c.1) (th n) (ang c.2) (-(th n)) (by push_cast; ring) (by push_cast; ring), Real.cos_neg, Real.sin_neg] at a2
    rw [T_rot c _ x (ang c.1) (-(th n)) (ang c.2) (th n) (by push_cast; ring) (by push_cast; ring), Real.cos_neg, Real.sin_neg] at a3
    rw [T_rot c _ x (ang c.1) (2 * th n) (ang c.2) 0 (by push_cast; ring) (by push_cast; ring), Real.cos_zero, Real.sin_zero] at a4
    set u := Real.cos (ang c.1) * x 0 + Real.sin (ang c.1) * x 1 with hu
    set v := Real.cos (ang c.1) * x 1 - Real.sin (ang c.1) * x 0 with hv
    set u' := Real.cos (ang c.2) * x 2 + Real.sin (ang c.2) * x 3 with hu'
    set v' := Real.cos (ang c.2) * x 3 - Real.sin (ang c.2) * x 2 with hv'
    have hv0 : v = 0 := (mul_eq_zero.1 (show v * Real.sin (th n) = 0 by linear_combination (1 / 2) * a3 - (1 / 2) * a1)).resolve_right hs.ne'
    have hv0' : v' = 0 := (mul_eq_zero.1 (show v' * Real.sin (th n) = 0 by linear_combination (1 / 2) * a2 - (1 / 2) * a1)).resolve_right hs.ne'
    rw [hv0, hv0'] at a1 a4
    have key : u * q n = u' * p n := by unfold q p; linear_combination a4 - a1
    have key' : u' = u / p n * q n := by field_simp; linarith
    refine ⟨u / p n, fin x _ (ang c.1) (ang c.2) _ (p n) (q n) ?_ ?_ ?_ ?_ ?_ hv0 key' hv0' ?_⟩
    · simp [cap, VC, UC]
    · simp [cap, VC, UC]
    · simp [cap, VC, UC]
    · simp [cap, VC, UC]
    · rw [← hu]; field_simp
    · have e4 : cap Kind.X c 4 = p n * Real.cos (th n) + q n * Real.cos (th n) := by simp [cap, VC, UC]
      have e5 : u / p n * p n = u := by field_simp
      rw [e4]
      linear_combination a1 + Real.cos (th n) * key' - Real.cos (th n) * e5
  | X' =>
    have a1 := h (1, 1) (by simp [Kind.bd])
    have a2 := h (1, -1) (by simp [Kind.bd])
    have a3 := h (-1, 1) (by simp [Kind.bd])
    have a4 := h (0, 2) (by simp [Kind.bd])
    rw [T_rot c _ x (ang c.1) (th n) (ang c.2) (th n) (by push_cast; ring) (by push_cast; ring)] at a1
    rw [T_rot c _ x (ang c.1) (th n) (ang c.2) (-(th n)) (by push_cast; ring) (by push_cast; ring), Real.cos_neg, Real.sin_neg] at a2
    rw [T_rot c _ x (ang c.1) (-(th n)) (ang c.2) (th n) (by push_cast; ring) (by push_cast; ring), Real.cos_neg, Real.sin_neg] at a3
    rw [T_rot c _ x (ang c.1) 0 (ang c.2) (2 * th n) (by push_cast; ring) (by push_cast; ring), Real.cos_zero, Real.sin_zero] at a4
    set u := Real.cos (ang c.1) * x 0 + Real.sin (ang c.1) * x 1 with hu
    set v := Real.cos (ang c.1) * x 1 - Real.sin (ang c.1) * x 0 with hv
    set u' := Real.cos (ang c.2) * x 2 + Real.sin (ang c.2) * x 3 with hu'
    set v' := Real.cos (ang c.2) * x 3 - Real.sin (ang c.2) * x 2 with hv'
    have hv0 : v = 0 := (mul_eq_zero.1 (show v * Real.sin (th n) = 0 by linear_combination (1 / 2) * a3 - (1 / 2) * a1)).resolve_right hs.ne'
    have hv0' : v' = 0 := (mul_eq_zero.1 (show v' * Real.sin (th n) = 0 by linear_combination (1 / 2) * a2 - (1 / 2) * a1)).resolve_right hs.ne'
    rw [hv0, hv0'] at a1 a4
    have key : u' * q n = u * p n := by unfold q p; linear_combination a4 - a1
    have key' : u = u' / p n * q n := by field_simp; linarith
    refine ⟨u' / p n, fin x _ (ang c.1) (ang c.2) _ (q n) (p n) ?_ ?_ ?_ ?_ key' hv0 ?_ hv0' ?_⟩
    · simp [cap, VC, UC]
    · simp [cap, VC, UC]
    · simp [cap, VC, UC]
    · simp [cap, VC, UC]
    · rw [← hu']; field_simp
    · have e4 : cap Kind.X' c 4 = q n * Real.cos (th n) + p n * Real.cos (th n) := by simp [cap, VC, UC]
      have e5 : u' / p n * p n = u' := by field_simp
      rw [e4]
      linear_combination a1 + Real.cos (th n) * key' - Real.cos (th n) * e5
  | O =>
    have a1 := h (1, 0) (by simp [Kind.bd])
    have a2 := h (-1, 0) (by simp [Kind.bd])
    have a3 := h (0, 1) (by simp [Kind.bd])
    have a4 := h (0, -1) (by simp [Kind.bd])
    rw [T_rot c _ x (ang c.1) (th n) (ang c.2) 0 (by push_cast; ring) (by push_cast; ring), Real.cos_zero, Real.sin_zero] at a1
    rw [T_rot c _ x (ang c.1) (-(th n)) (ang c.2) 0 (by push_cast; ring) (by push_cast; ring), Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero] at a2
    rw [T_rot c _ x (ang c.1) 0 (ang c.2) (th n) (by push_cast; ring) (by push_cast; ring), Real.cos_zero, Real.sin_zero] at a3
    rw [T_rot c _ x (ang c.1) 0 (ang c.2) (-(th n)) (by push_cast; ring) (by push_cast; ring), Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero] at a4
    set u := Real.cos (ang c.1) * x 0 + Real.sin (ang c.1) * x 1 with hu
    set v := Real.cos (ang c.1) * x 1 - Real.sin (ang c.1) * x 0 with hv
    set u' := Real.cos (ang c.2) * x 2 + Real.sin (ang c.2) * x 3 with hu'
    set v' := Real.cos (ang c.2) * x 3 - Real.sin (ang c.2) * x 2 with hv'
    have hv0 : v = 0 := (mul_eq_zero.1 (show v * Real.sin (th n) = 0 by linear_combination (1 / 2) * a2 - (1 / 2) * a1)).resolve_right hs.ne'
    have hv0' : v' = 0 := (mul_eq_zero.1 (show v' * Real.sin (th n) = 0 by linear_combination (1 / 2) * a4 - (1 / 2) * a3)).resolve_right hs.ne'
    rw [hv0] at a1
    rw [hv0'] at a3
    have key : (u' - u) * p n = 0 := by unfold p; linear_combination a3 - a1
    have key' : u' = u := by
      have := (mul_eq_zero.1 key).resolve_right hp.ne'
      linarith
    refine ⟨u, fin x _ (ang c.1) (ang c.2) _ 1 1 ?_ ?_ ?_ ?_ ?_ hv0 ?_ hv0' ?_⟩
    · simp [cap, VC, UC, ctr]
    · simp [cap, VC, UC, ctr]
    · simp [cap, VC, UC, ctr]
    · simp [cap, VC, UC, ctr]
    · rw [← hu, mul_one]
    · rw [← hu', mul_one]; exact key'
    · have e4 : cap Kind.O c 4 = Real.cos (th n) + Real.cos (th n) + p n := by simp [cap, VC, UC, ctr]
      rw [e4]
      unfold p
      linear_combination a1 + key'

end

section

variable {n : ℕ} [NeZero n] {κ : Type}

/-! ### 3. Three valid cells in each row and column, and the kernel at a polygon vertex -/
omit [NeZero n] in
theorem small_ne (hn : 55 ≤ n) (a b : ℕ) (hab : a < b) (hb : b < 55) : ((a : ℕ) : ZMod n) ≠ ((b : ℕ) : ZMod n) := by
  intro h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- two neighbouring equations h = d(t).y leave the ray of the polygon vertex -/
theorem two_eq (hn : 7 ≤ n) (i : ZMod n) (y0 y1 h : ℝ) (e1 : h = Real.cos (ang i) * y0 + Real.sin (ang i) * y1)
    (e2 : h = Real.cos (ang (i + 1)) * y0 + Real.sin (ang (i + 1)) * y1) :
    ∃ c : ℝ, y0 = c * Real.cos (ang i + th n / 2) ∧ y1 = c * Real.sin (ang i + th n / 2) ∧ h = c * Real.cos (th n / 2) := by
  have hs2 := sin_th2 (n := n) (by omega)
  have k1 := cos_add' i 1
  have k2 := sin_add' i 1
  rw [Int.cast_one] at k1 k2
  have b1 : ang i + ((1 : ℤ) : ℝ) * th n = (ang i + th n / 2) + th n / 2 := by push_cast; ring
  have b2 : ang i = (ang i + th n / 2) - th n / 2 := by ring
  have p1 := Real.cos_add (ang i + th n / 2) (th n / 2)
  have p2 := Real.sin_add (ang i + th n / 2) (th n / 2)
  rw [k1, k2, b1, p1, p2] at e2
  have e1' : h = Real.cos ((ang i + th n / 2) - th n / 2) * y0 + Real.sin ((ang i + th n / 2) - th n / 2) * y1 := by rw [← b2]; exact e1
  rw [Real.cos_sub, Real.sin_sub] at e1'
  have hb := Real.sin_sq_add_cos_sq (ang i + th n / 2)
  set C := Real.cos (ang i + th n / 2)
  set S := Real.sin (ang i + th n / 2)
  have hv : C * y1 - S * y0 = 0 :=
    (mul_eq_zero.1 (show (C * y1 - S * y0) * Real.sin (th n / 2) = 0 by linear_combination (1 / 2) * e1' - (1 / 2) * e2)).resolve_right hs2.ne'
  refine ⟨C * y0 + S * y1, ?_, ?_, ?_⟩
  · linear_combination (-S) * hv - y0 * hb
  · linear_combination C * hv - y1 * hb
  · linear_combination (1 / 2) * e1' + (1 / 2) * e2

end

end Ker

namespace Ker

section

variable {n : ℕ} [NeZero n] {κ : Type}

/-! ### 4. The table holds for the model -/
theorem A_sign (hn : 7 ≤ n) (k : ZMod n) : 0 ≤ A k ∧ (A k = 0 ↔ k = 0 ∨ k = 1) := by
  obtain ⟨h1, h2, h3⟩ := level_A hn k
  have hQ := (level_pos hn).2.2.1
  by_cases a : k = 0 ∨ k = 1
  · exact ⟨(h1 a).ge, fun _ => a, h1⟩
  · have hp : 0 < A k := by
      by_cases b : k = -1 ∨ k = 2
      · rw [h2 b]; exact hQ
      · exact hQ.trans (h3 (by tauto))
    exact ⟨hp.le, fun e => absurd e hp.ne', fun e => absurd e a⟩

omit [NeZero n] in
theorem sub_iff (s i : ZMod n) : (s - i = 0 ∨ s - i = 1) ↔ (s = i ∨ s = i + 1) := by
  rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm (1 : ZMod n)]

theorem VE_sign (hn : 7 ≤ n) (s : Cl n) (i : ZMod n) : 0 ≤ T s (VE i) ∧ (T s (VE i) = 0 ↔ s.1 = i ∨ s.1 = i + 1) := by
  rw [(T_points s i).1, ← sub_iff]; exact A_sign hn _

theorem UE_sign (hn : 7 ≤ n) (s : Cl n) (i : ZMod n) : 0 ≤ T s (UE i) ∧ (T s (UE i) = 0 ↔ s.2 = i ∨ s.2 = i + 1) := by
  rw [(T_points s i).2.2.1, ← sub_iff]; exact A_sign hn _

/-! ### 5. Span, height, different labels -/
theorem span_top (hn : 55 ≤ n) (z : κ → Cl n) : Submodule.span ℝ (Set.range (vx z)) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have hf0 : ∀ a, f (vx z a) = 0 := fun a => hle (Submodule.subset_span ⟨a, rfl⟩)
  have hC2 := (level_pos (n := n) (by omega)).2.2.2.2
  have fx : ∀ x : E5, f x = x 0 * f (Pi.single 0 1) + x 1 * f (Pi.single 1 1) + x 2 * f (Pi.single 2 1) + x 3 * f (Pi.single 3 1) + x 4 * f (Pi.single 4 1) := by
    intro x
    have hx : x = x 0 • (Pi.single 0 1 : E5) + x 1 • (Pi.single 1 1 : E5) + x 2 • (Pi.single 2 1 : E5) + x 3 • (Pi.single 3 1 : E5) + x 4 • (Pi.single 4 1 : E5) := by
      funext k
      fin_cases k <;> simp
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul]
  have d01 : ((0 : ℕ) : ZMod n) ≠ ((1 : ℕ) : ZMod n) := small_ne hn 0 1 (by norm_num) (by norm_num)
  have d02 : ((0 : ℕ) : ZMod n) ≠ ((2 : ℕ) : ZMod n) := small_ne hn 0 2 (by norm_num) (by norm_num)
  have d12 : ((1 : ℕ) : ZMod n) ≠ ((2 : ℕ) : ZMod n) := small_ne hn 1 2 (by norm_num) (by norm_num)
  have ev : ∀ i : ZMod n, f (Pi.single 0 1) * Real.cos (ang i + th n / 2) + f (Pi.single 1 1) * Real.sin (ang i + th n / 2) = -(Real.cos (th n / 2) * f (Pi.single 4 1)) := by
    intro i
    have h := hf0 (.inl (.inl i))
    rw [fx] at h
    simp [vx, VE] at h
    linear_combination h
  have eu : ∀ i : ZMod n, f (Pi.single 2 1) * Real.cos (ang i + th n / 2) + f (Pi.single 3 1) * Real.sin (ang i + th n / 2) = -(Real.cos (th n / 2) * f (Pi.single 4 1)) := by
    intro i
    have h := hf0 (.inl (.inr i))
    rw [fx] at h
    simp [vx, UE] at h
    linear_combination h
  obtain ⟨f0, f1⟩ := circle3 _ _ _ d01 d02 d12 _ _ _ _ (ev _) (ev _) (ev _)
  obtain ⟨f2, f3⟩ := circle3 _ _ _ d01 d02 d12 _ _ _ _ (eu _) (eu _) (eu _)
  have f4 : f (Pi.single 4 1) = 0 := by
    have h := ev 0
    rw [f0, f1] at h
    have h' : Real.cos (th n / 2) * f (Pi.single 4 1) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h').resolve_left hC2.ne'
  refine hf (LinearMap.ext fun x => ?_)
  rw [LinearMap.zero_apply]
  exact (fx _).trans (by rw [f0, f1, f2, f3, f4]; ring)

theorem height (hn : 7 ≤ n) (z : κ → Cl n) (a : Vx n κ) : 0 < vx z a 4 := by
  obtain ⟨hp, hpq, hQ, hC, hC2⟩ := level_pos hn
  have hq : 0 < q n := hp.trans hpq
  have hcap : ∀ (k : Kind) (c : Cl n), 0 < cap k c 4 := by
    intro k c
    cases k
    · have e : cap Kind.D c 4 = p n * Real.cos (th n / 2) + Q n * Real.cos (th n) := by simp [cap, VE, UC]
      rw [e]; positivity
    · have e : cap Kind.D' c 4 = Q n * Real.cos (th n) + p n * Real.cos (th n / 2) := by simp [cap, VC, UE]
      rw [e]; positivity
    · have e : cap Kind.X c 4 = p n * Real.cos (th n) + q n * Real.cos (th n) := by simp [cap, VC, UC]
      rw [e]; positivity
    · have e : cap Kind.X' c 4 = q n * Real.cos (th n) + p n * Real.cos (th n) := by simp [cap, VC, UC]
      rw [e]; positivity
    · have e : cap Kind.O c 4 = Real.cos (th n) + Real.cos (th n) + p n := by simp [cap, VC, UC, ctr]
      rw [e]; positivity
  rcases a with (i | j) | c
  · show 0 < VE i 4
    simpa [VE] using hC2
  · show 0 < UE j 4
    simpa [UE] using hC2
  · exact hcap _ _

omit [NeZero n] in
theorem centre_hole (k : Kind) (c : Cl n) : InHole k c c := by
  refine ⟨(0, 0), ?_, by simp [shift]⟩
  cases k <;> simp [Kind.hole]

end

end Ker

end PT4.Cap
