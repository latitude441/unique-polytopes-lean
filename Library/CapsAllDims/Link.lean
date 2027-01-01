/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Defs
public import Library.Caps.Kernel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Let k >= 1, theta = 2 pi/n, and V(j) = 1 - cos(j theta). The space is (R^2)^k x R with the forms T_t(y,h) = h - sum_l u(t_l) . y_l for a cell t = (t_1, ..., t_k) in (Z/n)^k, where u(a) = (cos(a theta), sin(a theta)). The centre is ctr = (0,1). In one more dimension the forms with a sign are T_(t,+)(x,e) = T_t(x) and T_(t,-)(x,e) = T_t(x) + e. The linking cap with centre c is b(c) = (x_c, e_c), with x_c = ((u(c_l)/V(2))_l, (k - V(2))/V(2)) and e_c = (V(2) - V(1))/V(2). Let S(c,t) = sum_l (1 - u(t_l) . u(c_l)).

levels. For n >= 64, 0 < theta <= 2 pi/64. The cosine is strictly decreasing on [0, pi], so V(1) > 0 and V(1) < V(2); and 0 < 2 theta < pi/2 gives cos(2 theta) > 0, so V(2) < 1. Also sin(theta) and sin(2 theta) are > 0.

dt_dv. u(c + a) . u(c) = cos(a theta). near. If 1 - u(t) . u(c) <= V(2), write t = c + a with a the representative of smallest absolute value, so |a| theta <= pi. If |a| > 2, then cos(|a| theta) < cos(2 theta), a contradiction. So |a| <= 2.

sin_ne. Let n be odd and a, b different residues. If sin(ang(a) - ang(b)) = 0, then 2(a - b) = m n for an integer m, so n divides a - b, a contradiction.

val. T_t(x_c) = (S(c,t) - V(2))/V(2), by the formula for T_t. TT_cu, sm_cu. Let c + j e_m be the cell c with the place m changed by j. Then S(c, c + j e_m) = V(j), and T changes by the terms of the place m only.

line. Let V(j) and sin(j theta) be not 0, and let T be 0 at x = (y,h) for all cells c + j e_m and c - j e_m. Put u0 = T_c(x). At the place m let al = u(c_m) . y_m and be = the component of y_m in the direction at a right angle to u(c_m). The two equations are u0 + al - cos(j theta) al -+ sin(j theta) be = 0. Their difference gives be = 0 and their sum gives al V(j) = -u0. So y_m = r u(c_m) with r = -u0/V(j) for all m, and h = u0 + k r = r (k - V(j)).

TT_ctr. T_t(ctr) = 1, by the formula.

ker_plus. The cells c +- 2 e_m have S = V(2), so T_(t,+) is 0 at b(c) there. If T_t(x) = 0 for all t with T_(t,+)(b(c)) = 0, then line with j = 2 gives x = r V(2) x_c. ker_minus. T_(t,-)(b(c)) = (S(c,t) - V(1))/V(2) is 0 at the cells c +- e_m. The result line with j = 1 gives x = r V(2) (x_c + e_c ctr).

inbx. b(c) is a cap in the box with centre c and half side 150 k q: S(c,c) = 0 gives T_c(x_c) = -1; the height 2 h + e equals (2k - V(2) - V(1))/V(2) > 0; e_c > 0. If a signed form is <= 0 at b(c), then T_t(x_c) <= 0, so S(c,t) <= V(2). Each term of S is >= 0, so each is <= V(2), and near gives |t_l - c_l| <= 2 < 150 k q. If all signed forms that are 0 at b(c) are 0 at (x,e), then ker_plus gives x = r x_c, and ker_minus gives x + e ctr = r' (x_c + e_c ctr). Compare the first plane: r = r'. The heights give e = r e_c. So (x,e) = r b(c).

link_caps. Take b(c) as above. Let c and c' be different, so c_l and c'_l are different at some place l, and let r y(c) = s y(c') for the plane parts. At the place l this says (r/V(2)) u(c_l) = (s/V(2)) u(c'_l). The product with the vector at a right angle to u(c'_l) gives (r/V(2)) sin(ang(c_l) - ang(c'_l)) = 0. By sin_ne, r = 0. Then s = 0, because u(c'_l) is not 0.

=== STATEMENTS
* levels : For n >= 64, with theta = 2 pi/n and V(j) = 1 - cos(j theta): 0 < V(1), V(1) < V(2), V(2) < 1, sin(theta) is not 0 and sin(2 theta) is not 0.
  Reader verdict: FAITHFUL
* near : For a nonzero natural number n and c, t in Z/n: if 1 - (cos(t theta) cos(c theta) + sin(t theta) sin(c theta)) <= V(2), then there is an integer a with |a| <= 2 and t = c + a in Z/n.
  Reader verdict: FAITHFUL
* val : For a natural number k, a positive natural number n and cells c, t in (Z/n)^k: T_t at the first part x_c of the linking cap b(c) is V(2)^(-1) (S(c,t) - V(2)), where S(c,t) is the sum over the k places of 1 - cos of the angle between c_l and t_l. No other bound on n is assumed; the inverse of 0 counts as 0.
  Reader verdict: FAITHFUL
* line : Let n be not 0, j an integer with V(j) not 0 and sin(j theta) not 0, c a cell in (Z/n)^k, and x = (y,h) in (R^2)^k x R. If T is 0 at x for the cells that arise from c by adding j at one place m, for every m, and also for those that arise by adding -j at one place, then there is a real r with y_m = r (cos(c_m theta), sin(c_m theta)) for every m and h = r (k - V(j)).
  Reader verdict: FAITHFUL
* TT_ctr : For every natural number k, every positive natural number n and every cell t in (Z/n)^k, T_t at the centre (0,1) is 1.
  Reader verdict: FAITHFUL
* link_caps : Let k >= 1, let n >= 64 be odd and q >= 1. Then there is a function b from the cells (Z/n)^k to ((R^2)^k x R) x R such that for every cell c: b(c) = (x_c, e_c) is a cap in the box (InBxO) with centre c and scale q, that is, T_c(x_c) = -1, 2 (height of x_c) + e_c > 0, e_c > 0, each signed cell (t,+-) with form <= 0 at b(c) has t in the box |t_i - c_i| < 150 k q, and each vector at which all signed forms vanish that vanish at b(c) is a multiple of b(c); each x with T_t(x) = 0 for all t with T_(t,+)(b(c)) = 0 is a multiple of x_c; each x with T_t(x) = 0 for all t with T_(t,-)(b(c)) = 0 is a multiple of x_c + e_c (0,1). Moreover, for different cells c and c' and real r, s, if r times the plane part of x_c equals s times the plane part of x_c', then r = 0 and s = 0.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap

namespace DLk

/-- the unit vector of a residue -/
noncomputable def dv {n : ℕ} (t : ZMod n) : Fin 2 → ℝ := ![Real.cos (ang t), Real.sin (ang t)]
/-- the level 1 - cos (j th) -/
noncomputable def V (n : ℕ) (j : ℤ) : ℝ := 1 - Real.cos (j * th n)
/-- the linking cap with the centre c -/
noncomputable def bc {k n : ℕ} (c : Ce k n) : Sp k × ℝ := ((fun l => (V n 2)⁻¹ • dv (c l), (V n 2)⁻¹ * (k - V n 2)), (V n 2)⁻¹ * (V n 2 - V n 1))
/-- the sum of the levels -/
noncomputable def sm {k n : ℕ} (c t : Ce k n) : ℝ := ∑ l, (1 - dt (t l) (dv (c l)))

section
variable {n : ℕ} [NeZero n]

theorem levels (hn : 64 ≤ n) : 0 < V n 1 ∧ V n 1 < V n 2 ∧ V n 2 < 1 ∧ Real.sin (((1 : ℤ) : ℝ) * th n) ≠ 0 ∧ Real.sin (((2 : ℤ) : ℝ) * th n) ≠ 0 := by
  have h0 : 0 < th n := Ker.th_pos
  have h1 : 64 * th n ≤ 2 * Real.pi := by
    rw [← Ker.n_th (n := n)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h0.le
  have hp := Real.pi_pos
  unfold V
  push_cast
  rw [one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0
    rw [Real.cos_zero] at this; linarith
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith) (by linarith : th n < 2 * th n)
    linarith
  · have := Real.cos_pos_of_mem_Ioo (x := 2 * th n) ⟨by linarith, by linarith⟩
    linarith
  · exact (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)).ne'
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

/-- the form of the cell c + a on the unit vector of c -/
theorem dt_dv (c : ZMod n) (a : ℤ) : dt (c + (a : ZMod n)) (dv c) = Real.cos (a * th n) := by
  rw [dt_apply, Ker.cos_add', Ker.sin_add']
  have h := Real.cos_sub (ang c + a * th n) (ang c)
  rw [add_sub_cancel_left] at h
  simp only [dv, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

theorem dt_dv' (c t : ZMod n) : dt t (dv c) = Real.cos (((t - c).valMinAbs : ℤ) * th n) := by
  rw [← dt_dv c, ZMod.coe_valMinAbs, add_sub_cancel]

/-- (2): a residue with a small level is small -/
theorem near (c t : ZMod n) (h : 1 - dt t (dv c) ≤ V n 2) : ∃ a : ℤ, |a| ≤ 2 ∧ t = c + (a : ZMod n) := by
  refine ⟨(t - c).valMinAbs, ?_, by rw [ZMod.coe_valMinAbs, add_sub_cancel]⟩
  by_contra h3
  rw [dt_dv'] at h
  obtain ⟨a, ha⟩ : ∃ a, a = (t - c).valMinAbs := ⟨_, rfl⟩
  have h4 : a.natAbs ≤ n / 2 := by rw [ha]; exact ZMod.natAbs_valMinAbs_le _
  rw [← ha] at h h3
  have h5 : 2 * |a| ≤ (n : ℤ) := by rw [Int.abs_eq_natAbs]; omega
  have h5r : 2 * |(a : ℝ)| ≤ (n : ℝ) := by exact_mod_cast h5
  have h3r : (2 : ℝ) < |(a : ℝ)| := by exact_mod_cast not_le.1 h3
  have h0 : 0 < th n := Ker.th_pos
  have h6 : |(a : ℝ)| * th n ≤ Real.pi := by
    have := mul_le_mul_of_nonneg_right h5r h0.le
    rw [Ker.n_th] at this; linarith
  have h7 := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) h6 (mul_lt_mul_of_pos_right h3r h0)
  have h8 : Real.cos ((a : ℝ) * th n) = Real.cos (|(a : ℝ)| * th n) := by
    rw [← Real.cos_abs ((a : ℝ) * th n), abs_mul, abs_of_pos h0]
  unfold V at h
  push_cast at h
  linarith

/-- (6): odd n, different residues -/
theorem sin_ne (ho : Odd n) (a b : ZMod n) (h : a ≠ b) : Real.sin (ang a - ang b) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1 : 2 * ((a.val : ℝ) - b.val) = m * n := by
    have h2 : (n : ℝ) * (m * Real.pi) = ((a.val : ℝ) - b.val) * (n * th n) := by rw [hm]; unfold ang; ring
    rw [Ker.n_th] at h2
    refine mul_right_cancel₀ Real.pi_ne_zero ?_
    linarith
  have h3 : 2 * ((a.val : ℤ) - b.val) = m * n := by exact_mod_cast h1
  have h4 : (n : ℤ) ∣ 2 * ((a.val : ℤ) - b.val) := ⟨m, by rw [h3, mul_comm]⟩
  have h5 : IsCoprime (n : ℤ) 2 := by
    have : Nat.Coprime n 2 := Nat.coprime_two_right.2 ho
    exact_mod_cast Nat.isCoprime_iff_coprime.2 this
  have h6 := h5.dvd_of_dvd_mul_left h4
  apply h
  have h7 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 h6
  push_cast at h7
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h7
  exact sub_eq_zero.1 h7

variable {k : ℕ}

theorem level_nonneg (c t : ZMod n) : 0 ≤ 1 - dt t (dv c) := by
  rw [dt_dv']; linarith [Real.cos_le_one (((t - c).valMinAbs : ℤ) * th n)]

omit [NeZero n] in
/-- (1), sign + -/
theorem val (c t : Ce k n) : TT t (bc c).1 = (V n 2)⁻¹ * (sm c t - V n 2) := by
  rw [TT_apply]
  simp only [bc, sm, map_smul, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- the cell c + a e_m -/
def cu (c : Ce k n) (m : Fin k) (a : ℤ) : Ce k n := Function.update c m (c m + (a : ZMod n))

omit [NeZero n] in
/-- one place changed -/
theorem TT_cu (c : Ce k n) (m : Fin k) (a : ℤ) (x : Sp k) : TT (cu c m a) x = TT c x + dt (c m) (x.1 m) - dt (c m + (a : ZMod n)) (x.1 m) := by
  rw [TT_apply, TT_apply]
  have h : ∑ l, (dt (cu c m a l) (x.1 l) - dt (c l) (x.1 l)) = dt (c m + (a : ZMod n)) (x.1 m) - dt (c m) (x.1 m) := by
    rw [Finset.sum_eq_single m (fun l _ hl => by rw [cu, Function.update_of_ne hl, sub_self]) (fun h => absurd (Finset.mem_univ m) h), cu, Function.update_self]
  rw [Finset.sum_sub_distrib] at h
  linarith

theorem sm_cu (c : Ce k n) (m : Fin k) (a : ℤ) : sm c (cu c m a) = V n a := by
  unfold sm
  rw [Finset.sum_eq_single m (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ m) h)]
  · rw [cu, Function.update_self, dt_dv, V]
  · rw [cu, Function.update_of_ne hl]
    have h := dt_dv (c l) 0
    rw [Int.cast_zero, Int.cast_zero, add_zero, zero_mul, Real.cos_zero] at h
    rw [h, sub_self]

/-- (3): the common kernel of the cells c + j e_m, c - j e_m is a line -/
theorem line (j : ℤ) (hj : V n j ≠ 0) (hs : Real.sin (j * th n) ≠ 0) (c : Ce k n) (x : Sp k) (h1 : ∀ m, TT (cu c m j) x = 0) (h2 : ∀ m, TT (cu c m (-j)) x = 0) :
    ∃ r : ℝ, (∀ m, x.1 m = r • dv (c m)) ∧ x.2 = r * (k - V n j) := by
  obtain ⟨u, hu⟩ : ∃ u, u = TT c x := ⟨_, rfl⟩
  have key : ∀ m, dt (c m) (x.1 m) = -u / V n j ∧ x.1 m = (-u / V n j) • dv (c m) := by
    intro m
    have e1 := h1 m
    have e2 := h2 m
    rw [TT_cu, ← hu, dt_apply (c m + _), Ker.cos_add', Ker.sin_add', Real.cos_add, Real.sin_add] at e1 e2
    push_cast at e2
    rw [neg_mul, Real.cos_neg, Real.sin_neg] at e2
    have e3 : dt (c m) (x.1 m) = Real.cos (ang (c m)) * x.1 m 0 + Real.sin (ang (c m)) * x.1 m 1 := dt_apply _ _
    obtain ⟨al, hal⟩ : ∃ al, al = dt (c m) (x.1 m) := ⟨_, rfl⟩
    rw [← hal] at e1 e2 e3 ⊢
    have hb : Real.cos (ang (c m)) * x.1 m 1 - Real.sin (ang (c m)) * x.1 m 0 = 0 := by
      refine (mul_eq_zero.1 (?_ : Real.sin (j * th n) * _ = 0)).resolve_left hs
      linear_combination (e2 - e1) / 2
    have ha : al * V n j = -u := by
      unfold V
      linear_combination (e1 + e2) / 2 - Real.cos (j * th n) * e3
    have ha' : al = -u / V n j := by rw [eq_div_iff hj, ha]
    have hc := Real.cos_sq_add_sin_sq (ang (c m))
    refine ⟨ha', ?_⟩
    rw [← ha']
    funext i
    fin_cases i
    · simp only [dv, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero]
      linear_combination (-(x.1 m 0)) * hc - Real.sin (ang (c m)) * hb - Real.cos (ang (c m)) * e3
    · simp only [dv, Pi.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (-(x.1 m 1)) * hc + Real.cos (ang (c m)) * hb - Real.sin (ang (c m)) * e3
  refine ⟨-u / V n j, fun m => (key m).2, ?_⟩
  have h := TT_apply c x
  rw [← hu, Finset.sum_congr rfl fun m _ => (key m).1] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h3 : -u / V n j * V n j = -u := div_mul_cancel₀ _ hj
  linarith

omit [NeZero n] in
theorem V_neg (j : ℤ) : V n (-j) = V n j := by unfold V; push_cast; rw [neg_mul, Real.cos_neg]

omit [NeZero n] in
theorem TT_ctr (t : Ce k n) : TT t (ctrS k) = 1 := by rw [TT_apply]; simp [ctrS]

/-- (4), sign + -/
theorem ker_plus (hn : 64 ≤ n) (c : Ce k n) (x : Sp k) (h : ∀ t : Ce k n, TO (t, false) (bc c) = 0 → TT t x = 0) : ∃ r : ℝ, x = r • (bc c).1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := levels hn
  have hV : V n 2 ≠ 0 := by linarith
  obtain ⟨r, hr, hr'⟩ := line 2 hV h5 c x (fun m => h _ (by rw [TO_false, val, sm_cu, sub_self, mul_zero])) (fun m => h _ (by rw [TO_false, val, sm_cu, V_neg, sub_self, mul_zero]))
  refine ⟨r * V n 2, Prod.ext (funext fun m => ?_) ?_⟩
  · rw [hr m]
    simp only [bc, Prod.smul_fst, Pi.smul_apply, smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hV, mul_one]
  · rw [hr']
    simp only [bc, Prod.smul_snd, smul_eq_mul]
    field_simp

/-- (4), sign - -/
theorem ker_minus (hn : 64 ≤ n) (c : Ce k n) (x : Sp k) (h : ∀ t : Ce k n, TO (t, true) (bc c) = 0 → TT t x = 0) : ∃ r : ℝ, x = r • ((bc c).1 + (bc c).2 • ctrS k) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := levels hn
  have hV : V n 2 ≠ 0 := by linarith
  have e : ∀ t : Ce k n, sm c t = V n 1 → TO (t, true) (bc c) = 0 := by
    intro t ht; rw [TO_true, val, ht]; simp only [bc]; ring
  obtain ⟨r, hr, hr'⟩ := line 1 h1.ne' h4 c x (fun m => h _ (e _ (sm_cu c m 1))) (fun m => h _ (e _ (by rw [sm_cu, V_neg])))
  refine ⟨r * V n 2, Prod.ext (funext fun m => ?_) ?_⟩
  · rw [hr m]
    simp only [bc, ctrS, Prod.smul_fst, Prod.fst_add, smul_zero, add_zero, Pi.smul_apply, smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hV, mul_one]
  · rw [hr']
    simp only [bc, ctrS, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    field_simp
    ring

omit [NeZero n] in
/-- a multiple of a unit vector determines the factor -/
theorem dv_inj (c : ZMod n) (r s : ℝ) (h : r • dv c = s • dv c) : r = s := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [dv, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hc := Real.cos_sq_add_sin_sq (ang c)
  linear_combination Real.cos (ang c) * h0 + Real.sin (ang c) * h1 - (r - s) * hc

/-- the linking cap is a cap in the box -/
theorem inbx (hk : 1 ≤ k) (hn : 64 ≤ n) (q : ℕ) (hq : 1 ≤ q) (c : Ce k n) : InBxO q c (bc c) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := levels hn
  have hV0 : 0 < V n 2 := by linarith
  have hV : V n 2 ≠ 0 := hV0.ne'
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hup : 0 < (bc c).2 := by simp only [bc]; exact mul_pos (inv_pos.2 hV0) (by linarith)
  refine ⟨?_, ?_, hup, fun s hs => ?_, fun x hx => ?_⟩
  · have h : sm c c = 0 := by
      unfold sm
      refine Finset.sum_eq_zero fun l _ => ?_
      have h := dt_dv (c l) 0
      rw [Int.cast_zero, Int.cast_zero, add_zero, zero_mul, Real.cos_zero] at h
      rw [h, sub_self]
    rw [val, h, zero_sub, mul_neg, inv_mul_cancel₀ hV]
  · have e : 2 * (bc c).1.2 + (bc c).2 = (V n 2)⁻¹ * (2 * k - V n 2 - V n 1) := by simp only [bc]; ring
    rw [e]
    exact mul_pos (inv_pos.2 hV0) (by linarith)
  · obtain ⟨t, b⟩ := s
    have h6 : TT t (bc c).1 ≤ 0 := by
      cases b
      · rwa [TO_false] at hs
      · rw [TO_true] at hs; linarith
    rw [val] at h6
    have h7 : sm c t ≤ V n 2 := by
      by_contra h8
      have := mul_pos (inv_pos.2 hV0) (by linarith : 0 < sm c t - V n 2)
      linarith
    have h9 : ∀ l, ∃ a : ℤ, |a| ≤ 2 ∧ t l = c l + (a : ZMod n) := fun l => near _ _
      ((Finset.single_le_sum (f := fun l => 1 - dt (t l) (dv (c l))) (fun l _ => level_nonneg _ _) (Finset.mem_univ l)).trans h7)
    choose a ha ha' using h9
    refine ⟨a, fun i => lt_of_le_of_lt (ha i) ?_, ha'⟩
    have h10 : 1 ≤ k * q := Nat.succ_le_of_lt (Nat.mul_pos hk hq)
    have h11 : (1 : ℤ) ≤ k * q := by exact_mod_cast h10
    linarith
  · obtain ⟨r, hr⟩ := ker_plus hn c x.1 fun t ht => by have := hx (t, false) ht; rwa [TO_false] at this
    obtain ⟨r', hr'⟩ := ker_minus hn c (x.1 + x.2 • ctrS k) fun t ht => by
      have := hx (t, true) ht
      rw [TO_true] at this
      rw [map_add, map_smul, TT_ctr, smul_eq_mul, mul_one, this]
    have hrr : r = r' := by
      have e1 := congrFun (congrArg Prod.fst hr') ⟨0, hk⟩
      rw [hr] at e1
      simp only [bc, ctrS, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Pi.smul_apply, smul_smul] at e1
      exact mul_right_cancel₀ (inv_ne_zero hV) (dv_inj _ _ _ e1)
    refine ⟨r, Prod.ext hr ?_⟩
    have e2 := congrArg Prod.snd hr'
    rw [hr, ← hrr] at e2
    simp only [ctrS, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one] at e2
    simp only [Prod.smul_snd, smul_eq_mul]
    linarith

end

end DLk
open DLk

section
variable {k n : ℕ}

/-- (C5) module PT4DimLink. Text (4.3): the linking caps, divided by V(2). -/
theorem link_caps [NeZero n] (hk : 1 ≤ k) (hn : 64 ≤ n) (ho : Odd n) (q : ℕ) (hq : 1 ≤ q) :
    ∃ b : Ce k n → Sp k × ℝ, (∀ c, InBxO q c (b c) ∧
      (∀ x : Sp k, (∀ t : Ce k n, TO (t, false) (b c) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • (b c).1) ∧
      ∀ x : Sp k, (∀ t : Ce k n, TO (t, true) (b c) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • ((b c).1 + (b c).2 • ctrS k)) ∧
      ∀ c c' : Ce k n, c ≠ c' → ∀ r s : ℝ, r • (b c).1.1 = s • (b c').1.1 → r = 0 ∧ s = 0 := by
  refine ⟨bc, fun c => ⟨inbx hk hn q hq c, ker_plus hn c, ker_minus hn c⟩, fun c c' hc r s h => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := levels hn
  have hV : (V n 2)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hc
  have h6 := congrFun h l
  simp only [bc, Pi.smul_apply, smul_smul] at h6
  have e0 := congrFun h6 0
  have e1 := congrFun h6 1
  simp only [dv, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  have h7 : (r * (V n 2)⁻¹) * Real.sin (ang (c l) - ang (c' l)) = 0 := by
    rw [Real.sin_sub]; linear_combination Real.cos (ang (c' l)) * e1 - Real.sin (ang (c' l)) * e0
  have h8 : r * (V n 2)⁻¹ = 0 := (mul_eq_zero.1 h7).resolve_right (sin_ne ho _ _ hl)
  have hr : r = 0 := (mul_eq_zero.1 h8).resolve_right hV
  refine ⟨hr, ?_⟩
  have hc := Real.cos_sq_add_sin_sq (ang (c' l))
  have h9 : s * (V n 2)⁻¹ = 0 := by
    rw [h8] at e0 e1
    linear_combination (-(s * (V n 2)⁻¹)) * hc - Real.cos (ang (c' l)) * e0 - Real.sin (ang (c' l)) * e1
  exact (mul_eq_zero.1 h9).resolve_right hV

end

end PT4.Dim

#print axioms PT4.Dim.link_caps
