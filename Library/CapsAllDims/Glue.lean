/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Base

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. th = 2 pi / n. VE_i in R^5 is the vertex (cos(ang i + th/2), sin(ang i + th/2), 0, 0, cos(th/2)) of the first polygon. Sp(m+1) = (R^2)^(m+1) x R has the planes 0, ..., m and a height; emb_l (l = 0, ..., m-1) embeds R^5 with (x0, x1) in plane 0, (x2, x3) in plane l + 1 and x4 as the height. The forced vectors bs of Sp(m+1) are the vertices of the m + 1 polygons and the forced caps of the pairs l; the vectors of the pair l are emb_l(g4(a)), where g4 lists the vertices of the two polygons and the forced caps in R^5, and pr_l(a) is the label of emb_l(g4(a)).

Put u = th/2. The angle of VE_e is (2e + 1) u modulo 2 pi for an integer e (VE_int). So VE_0, VE_1, VE_2, VE_3 have the angles u, 3u, 5u, 7u and the height cos u (four).

rec3. Let k = 1 + 2 cos(2u). Then sin(3u) = k sin u. The sum formulas give cos 7u - cos u = -2 sin 4u sin 3u = k (-2 sin 4u sin u) = k (cos 5u - cos 3u), and in the same way sin 7u - sin u = 2 cos 4u sin 3u = k (sin 5u - sin 3u). The heights satisfy 1 = 1 - k + k. So VE_3 = VE_0 - k VE_1 + k VE_2.

nz. For n >= 7, 0 < th < pi, so sin(2u) = sin th > 0; as sin 2u = 2 sin u cos u, cos u is not 0.

ind3. Let a VE_0 + b VE_1 + c VE_2 = 0. The height gives a + b + c = 0, as cos u is not 0. Write the angles u and 5u as 3u - 2u and 3u + 2u and turn the plane by the angle 3u. The component orthogonal to the direction 3u gives (a - c) sin 2u = 0, so a = c. The component in the direction 3u gives (a + c) cos 2u + b = 0. With a + b + c = 0 this gives a (1 - cos 2u) = 0. As sin 2u is not 0, cos 2u is not 1. So a = 0, c = 0, b = 0.

span3. Let y have y2 = y3 = 0. Let H = y4 / cos u, let P be the component of (y0, y1) in the direction 3u and N the orthogonal component. Put s = (H - P) / (1 - cos 2u) and d = N / sin 2u. Then y = ((s - d)/2) VE_0 + (H - s) VE_1 + ((s + d)/2) VE_2, by the same formulas.

scale. Let g and g' be linear maps on R^5, g' injective, with g(VE_i) = r_i g'(VE_i) and r_i > 0 for all i. Apply g to rec3 in two ways: r_3 (g'VE_0 - k g'VE_1 + k g'VE_2) = r_0 g'VE_0 - k r_1 g'VE_1 + k r_2 g'VE_2. As g' is injective, (r_0 - r_3) VE_0 - k (r_1 - r_3) VE_1 + k (r_2 - r_3) VE_2 = 0. By ind3 and k > 0 (level_pos), r_0 = r_1 = r_2 = r_3 =: rho > 0. By span3 the vectors with y2 = y3 = 0 are the combinations of VE_0, VE_1, VE_2, and g = rho g' there.

glue_pairs. Let x be a family of vectors in E, one for each label of a forced vector, and let g_l : R^5 -> E be injective and c_l(a) > 0 with x(pr_l a) = c_l(a) g_l(g4 a). Fix the pair l0 = 0. The vertices of polygon 0 belong to all pairs. So g_l0(VE_i) = (c_l(VE_i) / c_l0(VE_i)) g_l(VE_i), and scale gives rho_l > 0 with g_l0(y) = rho_l g_l(y) for all y with y2 = y3 = 0.
Let p0(y, h) in R^5 be the plane 0 and the height of a vector of Sp(m+1), with 0 in the places 2 and 3, and let p1_j be the plane j + 1, put into the places 2 and 3, with 0 in the other places. Define G = g_l0 o p0 + sum over j of rho_j (g_j o p1_j). For z in R^5, p0(emb_l z) = (z0, z1, 0, 0, z4), p1_l(emb_l z) = (0, 0, z2, z3, 0), and p1_j(emb_l z) = 0 for j not l (p0_emb, p1_emb, p1_ne). So G(emb_l z) = g_l0(z0, z1, 0, 0, z4) + rho_l g_l(0, 0, z2, z3, 0) = rho_l g_l(z).
Every label is pr_l(b) for some pair l and some b (pr_surj, which uses m >= 1). So x(pr_l b) = c_l(b) g_l(g4 b) = (c_l(b) / rho_l) G(emb_l(g4 b)), and emb_l(g4 b) is the forced vector with this label (bs_pr). The factor is positive.

=== STATEMENTS
* nz : Let n >= 7 and u = th/2 with th = 2 pi / n. Then sin(2u) is not 0 and cos u is not 0.
  Reader verdict: FAITHFUL
* ind3 : Let n >= 7 and let a, b, c be real numbers with a VE_0 + b VE_1 + c VE_2 = 0 in R^5. Then a = 0, b = 0 and c = 0. Here VE_i = (cos(ang i + th/2), sin(ang i + th/2), 0, 0, cos(th/2)) and th = 2 pi / n.
  Reader verdict: FAITHFUL
* scale : Let n >= 7, let g and g' be linear maps from R^5 to a real vector space E, g' injective, and let r be a function from the residues modulo n to the positive real numbers with g(VE_i) = r(i) g'(VE_i) for all residues i. Then there is a real rho > 0 with g(y) = rho g'(y) for all y in R^5 whose coordinates 2 and 3 are 0 (coordinates are counted from 0).
  Reader verdict: FAITHFUL
* glue_pairs : Let n >= 7 and m >= 1, let E be a real vector space, let x assign a vector of E to each label of a forced vector of Sp(m+1), let g_l : R^5 -> E (l = 0, ..., m-1) be injective linear maps and c_l(a) real numbers, for l and for a in V4, with c_l(a) > 0 and x(pr_l(a)) = c_l(a) g_l(g4(a)) for all l and a. Then there are a linear map G : Sp(m+1) -> E and a function C on the labels with C(a) > 0 and x(a) = C(a) G(bs(a)) for every label a, where bs(a) is the forced vector with the label a. (The statement does not say that G is injective.)
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap PT4.Cap.Ker

namespace Glue

section
variable {n : ℕ} [NeZero n]

/-- the polygon vertex with the number e by its angle (2 e + 1) th/2 -/
theorem VE_int (e : ℤ) (i : ZMod n) (hi : i = (e : ZMod n)) (u : ℝ) (hu : u = th n / 2) :
    (VE i : E5) = ![Real.cos ((2 * e + 1) * u), Real.sin ((2 * e + 1) * u), 0, 0, Real.cos u] := by
  have h0 : ang (0 : ZMod n) = 0 := by simp [ang]
  have hc := cos_add' (0 : ZMod n) e
  have hs := sin_add' (0 : ZMod n) e
  rw [zero_add, h0, zero_add, ← hi] at hc hs
  have e1 : (2 * (e : ℝ) + 1) * u = e * th n + th n / 2 := by rw [hu]; ring
  have c1 : Real.cos (ang i + th n / 2) = Real.cos ((2 * e + 1) * u) := by rw [e1, Real.cos_add, Real.cos_add, hc, hs]
  have s1 : Real.sin (ang i + th n / 2) = Real.sin ((2 * e + 1) * u) := by rw [e1, Real.sin_add, Real.sin_add, hc, hs]
  rw [VE, c1, s1, hu]

/-- the first four vertices -/
theorem four (u : ℝ) (hu : u = th n / 2) :
    (VE (0 : ZMod n) : E5) = ![Real.cos u, Real.sin u, 0, 0, Real.cos u] ∧
    (VE (1 : ZMod n) : E5) = ![Real.cos (3 * u), Real.sin (3 * u), 0, 0, Real.cos u] ∧
    (VE (2 : ZMod n) : E5) = ![Real.cos (5 * u), Real.sin (5 * u), 0, 0, Real.cos u] ∧
    (VE (3 : ZMod n) : E5) = ![Real.cos (7 * u), Real.sin (7 * u), 0, 0, Real.cos u] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [VE_int 0 0 (by simp) u hu]; norm_num
  · rw [VE_int 1 1 (by simp) u hu]; norm_num
  · rw [VE_int 2 2 (by simp) u hu]; norm_num
  · rw [VE_int 3 3 (by simp) u hu]; norm_num

/-- the relation of four consecutive vertices -/
theorem rec3 : (VE (3 : ZMod n) : E5) = VE (0 : ZMod n) - (1 + 2 * Real.cos (th n)) • VE (1 : ZMod n) + (1 + 2 * Real.cos (th n)) • VE (2 : ZMod n) := by
  obtain ⟨u, hu⟩ : ∃ u, u = th n / 2 := ⟨_, rfl⟩
  obtain ⟨v0, v1, v2, v3⟩ := four (n := n) u hu
  have ht : th n = 2 * u := by rw [hu]; ring
  have a1 : Real.cos u = Real.cos (4 * u - 3 * u) := by congr 1; ring
  have b1 : Real.sin u = Real.sin (4 * u - 3 * u) := by congr 1; ring
  have a3 : Real.cos (3 * u) = Real.cos (4 * u - u) := by congr 1; ring
  have b3 : Real.sin (3 * u) = Real.sin (4 * u - u) := by congr 1; ring
  have a5 : Real.cos (5 * u) = Real.cos (4 * u + u) := by congr 1; ring
  have b5 : Real.sin (5 * u) = Real.sin (4 * u + u) := by congr 1; ring
  have a7 : Real.cos (7 * u) = Real.cos (4 * u + 3 * u) := by congr 1; ring
  have b7 : Real.sin (7 * u) = Real.sin (4 * u + 3 * u) := by congr 1; ring
  have s3 : Real.sin (3 * u) = Real.sin u * (1 + 2 * Real.cos (2 * u)) := by
    rw [Real.sin_three_mul, Real.cos_two_mul, Real.cos_sq']; ring
  have kc : Real.cos (7 * u) = Real.cos u - (1 + 2 * Real.cos (2 * u)) * Real.cos (3 * u) + (1 + 2 * Real.cos (2 * u)) * Real.cos (5 * u) := by
    have h1 : Real.cos (7 * u) - Real.cos (4 * u - 3 * u) = -2 * Real.sin (4 * u) * Real.sin (3 * u) := by rw [a7, Real.cos_add, Real.cos_sub]; ring
    have h2 : Real.cos (5 * u) - Real.cos (3 * u) = -2 * Real.sin (4 * u) * Real.sin u := by rw [a5, a3, Real.cos_add, Real.cos_sub]; ring
    rw [← a1] at h1
    rw [s3] at h1
    linear_combination h1 - (1 + 2 * Real.cos (2 * u)) * h2
  have ks : Real.sin (7 * u) = Real.sin u - (1 + 2 * Real.cos (2 * u)) * Real.sin (3 * u) + (1 + 2 * Real.cos (2 * u)) * Real.sin (5 * u) := by
    have h1 : Real.sin (7 * u) - Real.sin (4 * u - 3 * u) = 2 * Real.cos (4 * u) * Real.sin (3 * u) := by rw [b7, Real.sin_add, Real.sin_sub]; ring
    have h2 : Real.sin (5 * u) - Real.sin (3 * u) = 2 * Real.cos (4 * u) * Real.sin u := by rw [b5, b3, Real.sin_add, Real.sin_sub]; ring
    rw [← b1] at h1
    rw [s3] at h1
    linear_combination h1 - (1 + 2 * Real.cos (2 * u)) * h2
  rw [v0, v1, v2, v3, ht]
  funext e
  fin_cases e
  · simpa using kc
  · simpa using ks
  · simp
  · simp
  · simp

/-- sin th and cos(th/2) are not 0 -/
theorem nz (hn : 7 ≤ n) (u : ℝ) (hu : u = th n / 2) : Real.sin (2 * u) ≠ 0 ∧ Real.cos u ≠ 0 := by
  have ht : 2 * u = th n := by rw [hu]; ring
  refine ⟨by rw [ht]; exact (sin_th (by omega)).ne', ?_⟩
  intro h
  have := sin_th (n := n) (by omega)
  rw [← ht, Real.sin_two_mul, h, mul_zero] at this
  exact lt_irrefl _ this

theorem ind3 (hn : 7 ≤ n) (a b c : ℝ) (h : a • VE (0 : ZMod n) + b • VE (1 : ZMod n) + c • VE (2 : ZMod n) = (0 : E5)) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, u = th n / 2 := ⟨_, rfl⟩
  obtain ⟨v0, v1, v2, _⟩ := four (n := n) u hu
  obtain ⟨s2, cu⟩ := nz hn u hu
  rw [v0, v1, v2] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h4 := congrFun h 4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Pi.zero_apply] at h0 h1 h4
  have a1 : Real.cos u = Real.cos (3 * u - 2 * u) := by congr 1; ring
  have b1 : Real.sin u = Real.sin (3 * u - 2 * u) := by congr 1; ring
  have a5 : Real.cos (5 * u) = Real.cos (3 * u + 2 * u) := by congr 1; ring
  have b5 : Real.sin (5 * u) = Real.sin (3 * u + 2 * u) := by congr 1; ring
  have h4' : a + b + c = 0 := by
    have : (a + b + c) * Real.cos u = 0 := by linear_combination h4
    exact (mul_eq_zero.1 this).resolve_right cu
  rw [a1, a5, Real.cos_sub, Real.cos_add] at h0
  rw [b1, b5, Real.sin_sub, Real.sin_add] at h1
  have q := Real.sin_sq_add_cos_sq (3 * u)
  have q2 := Real.sin_sq_add_cos_sq (2 * u)
  have e1 : (a - c) * Real.sin (2 * u) = 0 := by
    linear_combination Real.sin (3 * u) * h0 - Real.cos (3 * u) * h1 - (a - c) * Real.sin (2 * u) * q
  have e2 : (a + c) * Real.cos (2 * u) + b = 0 := by
    linear_combination Real.cos (3 * u) * h0 + Real.sin (3 * u) * h1 - ((a + c) * Real.cos (2 * u) + b) * q
  have ac : a = c := sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right s2)
  have e3 : a * (1 - Real.cos (2 * u)) = 0 := by rw [ac] at h4' e2 ⊢; linear_combination (1 / 2) * h4' - (1 / 2) * e2
  have ne1 : 1 - Real.cos (2 * u) ≠ 0 := by
    intro h5
    have h6 : Real.cos (2 * u) = 1 := by linarith
    rw [h6] at q2
    exact s2 (pow_eq_zero_iff (two_ne_zero)|>.1 (by linarith))
  have a0 := (mul_eq_zero.1 e3).resolve_right ne1
  refine ⟨a0, ?_, by rw [← ac, a0]⟩
  rw [← ac, a0] at h4'
  linarith

theorem span3 (hn : 7 ≤ n) (y : E5) (h2 : y 2 = 0) (h3 : y 3 = 0) : ∃ a b c : ℝ, y = a • VE (0 : ZMod n) + b • VE (1 : ZMod n) + c • VE (2 : ZMod n) := by
  obtain ⟨u, hu⟩ : ∃ u, u = th n / 2 := ⟨_, rfl⟩
  obtain ⟨v0, v1, v2, _⟩ := four (n := n) u hu
  obtain ⟨s2, cu⟩ := nz hn u hu
  have a1 : Real.cos u = Real.cos (3 * u - 2 * u) := by congr 1; ring
  have b1 : Real.sin u = Real.sin (3 * u - 2 * u) := by congr 1; ring
  have a5 : Real.cos (5 * u) = Real.cos (3 * u + 2 * u) := by congr 1; ring
  have b5 : Real.sin (5 * u) = Real.sin (3 * u + 2 * u) := by congr 1; ring
  have q := Real.sin_sq_add_cos_sq (3 * u)
  have q2 := Real.sin_sq_add_cos_sq (2 * u)
  have ne1 : 1 - Real.cos (2 * u) ≠ 0 := by
    intro h5
    have h6 : Real.cos (2 * u) = 1 := by linarith
    rw [h6] at q2
    exact s2 (pow_eq_zero_iff (two_ne_zero)|>.1 (by linarith))
  obtain ⟨H, hH⟩ : ∃ H, H * Real.cos u = y 4 := ⟨y 4 / Real.cos u, div_mul_cancel₀ _ cu⟩
  obtain ⟨s, hs⟩ : ∃ s, s * (1 - Real.cos (2 * u)) = H - (Real.cos (3 * u) * y 0 + Real.sin (3 * u) * y 1) := ⟨_ / (1 - Real.cos (2 * u)), div_mul_cancel₀ _ ne1⟩
  obtain ⟨d, hd⟩ : ∃ d, d * Real.sin (2 * u) = Real.cos (3 * u) * y 1 - Real.sin (3 * u) * y 0 := ⟨_ / Real.sin (2 * u), div_mul_cancel₀ _ s2⟩
  refine ⟨(s - d) / 2, H - s, (s + d) / 2, ?_⟩
  rw [v0, v1, v2]
  funext e
  fin_cases e
  · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
    rw [a1, a5, Real.cos_sub, Real.cos_add]
    linear_combination -(y 0) * q + Real.cos (3 * u) * hs + Real.sin (3 * u) * hd
  · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
    rw [b1, b5, Real.sin_sub, Real.sin_add]
    linear_combination -(y 1) * q + Real.sin (3 * u) * hs - Real.cos (3 * u) * hd
  · simpa using h2
  · simpa using h3
  · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
    linear_combination -hH

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- two maps that agree on the rays of the polygon 0 are proportional on its space -/
theorem scale (hn : 7 ≤ n) (g g' : E5 →ₗ[ℝ] E) (hg : Function.Injective g') (r : ZMod n → ℝ) (hr : ∀ i, 0 < r i) (h : ∀ i, g (VE i) = r i • g' (VE i)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : E5, y 2 = 0 → y 3 = 0 → g y = ρ • g' y := by
  obtain ⟨k, hk⟩ : ∃ k, k = 1 + 2 * Real.cos (th n) := ⟨_, rfl⟩
  have kp : k ≠ 0 := by
    have := (level_pos hn).2.2.2.1
    rw [hk]; linarith
  have r3 := rec3 (n := n)
  rw [← hk] at r3
  have e1 : g (VE (3 : ZMod n)) = r 0 • g' (VE (0 : ZMod n)) - k • r 1 • g' (VE (1 : ZMod n)) + k • r 2 • g' (VE (2 : ZMod n)) := by
    rw [r3, map_add, map_sub, map_smul, map_smul, h 0, h 1, h 2]
  have e2 : g (VE (3 : ZMod n)) = r 3 • (g' (VE (0 : ZMod n)) - k • g' (VE (1 : ZMod n)) + k • g' (VE (2 : ZMod n))) := by
    rw [h 3, r3, map_add, map_sub, map_smul, map_smul]
  have e3 : g' ((r 0 - r 3) • VE (0 : ZMod n) + (-(k * (r 1 - r 3))) • VE (1 : ZMod n) + (k * (r 2 - r 3)) • VE (2 : ZMod n)) = 0 := by
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    have := sub_eq_zero.2 (e1.symm.trans e2)
    rw [← this]
    module
  obtain ⟨c0, c1, c2⟩ := ind3 hn _ _ _ (hg (e3.trans (map_zero g').symm))
  have d0 : r 0 = r 3 := sub_eq_zero.1 c0
  have d1 : r 1 = r 3 := sub_eq_zero.1 ((mul_eq_zero.1 (neg_eq_zero.1 c1)).resolve_left kp)
  have d2 : r 2 = r 3 := sub_eq_zero.1 ((mul_eq_zero.1 c2).resolve_left kp)
  refine ⟨r 3, hr 3, fun y y2 y3 => ?_⟩
  obtain ⟨a, b, c, rfl⟩ := span3 (n := n) hn y y2 y3
  simp only [map_add, map_smul, h, d0, d1, d2]
  module

end

section
variable {m : ℕ}

/-- the part of the polygon 0 and the height, as a vector of a pair -/
def p0 : Sp (m + 1) →ₗ[ℝ] E5 where
  toFun y := ![y.1 0 0, y.1 0 1, 0, 0, y.2]
  map_add' x y := by funext e; fin_cases e <;> simp
  map_smul' c x := by funext e; fin_cases e <;> simp
/-- the part of the polygon l.succ, as a vector of a pair -/
def p1 (l : Fin m) : Sp (m + 1) →ₗ[ℝ] E5 where
  toFun y := ![0, 0, y.1 l.succ 0, y.1 l.succ 1, 0]
  map_add' x y := by funext e; fin_cases e <;> simp
  map_smul' c x := by funext e; fin_cases e <;> simp

theorem p0_emb (l : Fin m) (z : E5) : p0 (emb l z) = ![z 0, z 1, 0, 0, z 4] := by
  show ![(emb l z).1 0 0, (emb l z).1 0 1, 0, 0, (emb l z).2] = _
  rw [emb_zero, emb_snd]; rfl
theorem p1_emb (l : Fin m) (z : E5) : p1 l (emb l z) = ![0, 0, z 2, z 3, 0] := by
  show ![0, 0, (emb l z).1 l.succ 0, (emb l z).1 l.succ 1, 0] = _
  rw [emb_succ]; rfl
theorem p1_ne (l j : Fin m) (h : j ≠ l) (z : E5) : p1 j (emb l z) = 0 := by
  show ![0, 0, (emb l z).1 j.succ 0, (emb l z).1 j.succ 1, 0] = _
  rw [emb_ne l z (Fin.succ_ne_zero j) fun e => h (Fin.succ_injective _ e)]
  funext e; fin_cases e <;> simp

end

end Glue

/-- **The maps of the pairs are one map.** -/
theorem glue_pairs {n : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] {m : ℕ} (hn : 7 ≤ n) (hm : 1 ≤ m) (x : Bs m n → E) (g : Fin m → E5 →ₗ[ℝ] E) (c : Fin m → V4 n → ℝ) (hg : ∀ l, Function.Injective (g l))
    (h : ∀ l a, 0 < c l a ∧ x (pr l a) = c l a • g l (g4 n a)) :
    ∃ (G : Sp (m + 1) →ₗ[ℝ] E) (C : Bs m n → ℝ), ∀ a, 0 < C a ∧ x a = C a • G (bs a) := by
  obtain ⟨l0, _⟩ : ∃ l0 : Fin m, l0 = ⟨0, hm⟩ := ⟨_, rfl⟩
  have key : ∀ l, ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : E5, y 2 = 0 → y 3 = 0 → g l0 y = ρ • g l y := by
    intro l
    refine Glue.scale hn (g l0) (g l) (hg l) (fun i => (c l0 (.inl (.inl i)))⁻¹ * c l (.inl (.inl i))) (fun i => mul_pos (inv_pos.2 (h l0 _).1) (h l _).1) fun i => ?_
    have e1 : x (.inl (0, i)) = c l0 (.inl (.inl i)) • g l0 (VE i) := (h l0 (.inl (.inl i))).2
    have e2 : x (.inl (0, i)) = c l (.inl (.inl i)) • g l (VE i) := (h l (.inl (.inl i))).2
    rw [mul_smul, ← e2, e1, inv_smul_smul₀ (h l0 _).1.ne']
  choose ρ hρ hs using key
  obtain ⟨G, eG⟩ : ∃ G : Sp (m + 1) →ₗ[ℝ] E, G = (g l0).comp Glue.p0 + ∑ j, ρ j • (g j).comp (Glue.p1 j) := ⟨_, rfl⟩
  have hG : ∀ l z, G (emb l z) = ρ l • g l z := by
    intro l z
    rw [eG, LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_eq_single l]
    · rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, Glue.p0_emb, Glue.p1_emb, hs l _ (by simp) (by simp), ← smul_add, ← map_add]
      congr 2
      funext e; fin_cases e <;> simp
    · intro j _ hj
      rw [LinearMap.smul_apply, LinearMap.comp_apply, Glue.p1_ne l j hj, map_zero, smul_zero]
    · intro hl; exact absurd (Finset.mem_univ _) hl
  have main : ∀ a : Bs m n, ∃ C : ℝ, 0 < C ∧ x a = C • G (bs a) := by
    intro a
    obtain ⟨l, b, rfl⟩ := pr_surj hm a
    refine ⟨c l b * (ρ l)⁻¹, mul_pos (h l b).1 (inv_pos.2 (hρ l)), ?_⟩
    rw [bs_pr, hG, mul_smul, inv_smul_smul₀ (hρ l).ne']
    exact (h l b).2
  choose C hC using main
  exact ⟨G, C, hC⟩

end PT4.Dim

#print axioms PT4.Dim.glue_pairs
