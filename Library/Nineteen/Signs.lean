/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Nineteen.Equations

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.Signs: the signs of the new quantities: Theta > 1, x > I > J > 0, x < 2.
SOURCE: a longer proof in words that is not in this repository, "Two evaluations at vertex 4 and the sign of x - I".
HAND PROOF. Put S1 = d Lam mu (mu yo (1 + a E + A e B) + a mu E). Formula (16) says Theta w S1 = (1 + eta mu lm) T0 mu yo. The bounds Lam (R + mu) < 1, y mu Lam <= x (1 - mu), x E < 1, e B < P and
d < R give S1 < T0 mu yo. If Theta <= 1, then with w < 1 the left side is at most S1, a contradiction; so Theta > 1. Then (x - I) P is a product of Theta - 1 and positive quantities, so x > I.
Formula (18) with J < I < 1 gives x (x - 1) < (1 + x) y P, and x y P < 1, so x^2 (x - 1) < 1 + x, which is false for x >= 2.
FIDELITY. Conditional on `Geo`; no numeric box is used.
-/

namespace PT4
namespace R19

section
variable {a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co : ℝ}
variable {x I v A J f B s d y M H K mu R os tH eta E P Um Lam lm JH D0 Z Th F h t N U h0 : ℝ}
variable (G : Geo a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co)
variable (Q : New a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co x I v A J f B s d y M H K mu R os tH eta E P Um Lam lm JH D0 Z Th F h t N U h0)
include G Q

theorem pos2 : 0 < J ∧ J < I ∧ I < 1 ∧ 0 < P ∧ P < E ∧ 0 < f ∧ f < 1 ∧ 0 < eta ∧ 0 < lm ∧ 0 < Lam ∧ 0 < Z ∧ 0 < JH ∧ y < M ∧ v < 1 ∧ 0 < t ∧ 0 < N ∧ 0 < Th ∧ 0 < yo ∧ a < h0 ∧ h0 < 1 := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, hD, hD1, hd, hy, hM, hH, hK, hK1, hmu, hR, hv, hB, hos, htH⟩ := pos1 G Q
  obtain ⟨_, hD0, hIJ, hF, hh0, hj⟩ := r_10 G Q
  have hJ : 0 < J := by rw [Q.eJ]; exact mul_pos hx G.hn
  have hI : 0 < I := by linarith
  have hP : 0 < P := (mul_pos_iff_of_pos_right hD).mp (by rw [Q.eP]; exact G.hp)
  have hPE : P < E := by have := Q.eF; linarith
  have hE : 0 < E := by linarith
  have hf : 0 < f := (mul_pos_iff_of_pos_right hE).mp (by rw [Q.ef]; exact hF)
  have hf1 : f < 1 := by have := Q.ef; have := Q.eF; by_contra h0; nlinarith
  have heta : 0 < eta := (mul_pos_iff_of_pos_right (by linarith : 0 < tH)).mp (by rw [Q.eeta]; exact mul_pos hs (by linarith [mul_pos hos hI]))
  have hlm : 0 < lm := (mul_pos_iff_of_pos_right (mul_pos hK hD)).mp (by rw [Q.elm]; exact one_pos)
  have hLam : 0 < Lam := (mul_pos_iff_of_pos_left hB).mp (by rw [← Q.eLam]; exact hlm)
  have hZ : 0 < Z := by rw [Q.eZ]; exact mul_pos (mul_pos hK G.hz) hB
  have hJH : 0 < JH := (mul_pos_iff_of_pos_right hH).mp (by rw [Q.eJH]; exact hJ)
  have hyM : y < M := by
    have h1 := r_hK G Q
    have h2 : y - M = -(x * (h * K)) := by rw [h1, Q.ey, Q.eMM]; ring
    linarith [mul_pos hx (mul_pos hh hK)]
  have hv1 : v < 1 := by have h1 := r_y G Q; by_contra h0; nlinarith
  have ht : 0 < t := (mul_pos_iff_of_pos_right hH).mp (by rw [← r_tHt G Q]; linarith)
  have hN : 0 < N := by rw [r_Nt G Q]; exact mul_pos ht hJ
  have hth : 0 < th := (mul_pos_iff_of_pos_right (mul_pos (G.ha.trans G.hab) (add_pos G.hz G.hl))).mp (by rw [G.eth]; exact mul_pos G.hl (by linarith [G.haz]))
  have hTh : 0 < Th := (mul_pos_iff_of_pos_right hw).mp (by rw [Q.eTh]; exact hth)
  have hyo : 0 < yo := (mul_pos_iff_of_pos_right G.hp).mp (by rw [G.ey]; linarith [G.hH])
  have hI1 : I < 1 := by
    have h1 := r_11 G Q
    have h2 := mul_pos (mul_pos hx hd) hB
    have h3 := mul_pos hlm (add_pos (mul_pos hy (add_pos hZ hK)) (mul_pos (mul_pos (by linarith : 0 < 1 + x) hw) hK))
    by_contra h0; nlinarith
  refine ⟨hJ, by linarith, hI1, hP, hPE, hf, hf1, heta, hlm, hLam, hZ, hJH, hyM, hv1, ht, hN, hTh, hyo, ?_, ?_⟩
  · rw [Q.eh0]; linarith [mul_pos hA hK]
  · rw [Q.eh0]; nlinarith [Q.ea]

/-- **Theta > 1** -/
theorem Th_gt : 1 < Th := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, hD, hD1, hd, hy, hM, hH, hK, hK1, hmu, hR, hv, hB, hos, htH⟩ := pos1 G Q
  obtain ⟨hJ, hJI, hI1, hP, hPE, hf, hf1, heta, hlm, hLam, hZ, hJH, hyM, hv1, ht, hN, hTh, hyo, hah, hh1⟩ := pos2 G Q
  have hE : 0 < E := by linarith
  have ha := G.ha
  have hh0 : 0 < h0 := by linarith
  have he := G.he
  have KR := i_KR G Q
  have hY : 0 < mu * yo := mul_pos hmu hyo
  have hYK : K + R < mu * yo := by rw [i_Y G Q]; linarith [mul_pos (mul_pos (mul_pos hmu heta) hlm) hK]
  -- N > E
  have hNE : E < N := by
    have h1 : N = tH * E + t * (x * eta * P) := by rw [r_Nt G Q, r_J G Q, r_tHt G Q]; ring
    have h2 := mul_pos ht (mul_pos (mul_pos hx heta) hP)
    have h3 := mul_lt_mul_of_pos_right htH hE
    linarith
  -- Lam (R + mu) < 1
  have hL1 : Lam * (R + mu) < 1 := by
    have h1 := r_3N G Q
    have e1 : N * (1 - Lam * (R + mu)) = P + lm * (N - E) := by
      have e2 : R + mu = 1 - K := by linarith
      rw [e2]; linear_combination h1
    have h2 : 0 < N * (1 - Lam * (R + mu)) := by rw [e1]; exact add_pos hP (mul_pos hlm (by linarith))
    linarith [(mul_pos_iff_of_pos_left hN).mp h2]
  have hmH := r_muH G Q
  have hRH : R * H = y := by rw [Q.eH, Q.ey]; linear_combination x * Q.eR
  have hMH : (1 - mu) * H = M := by linear_combination r_H G Q - hmH
  have hmu1 : 0 < 1 - mu := by linarith
  -- y mu Lam <= x (1 - mu)
  have c1 : y * mu ≤ x * (1 - mu) * (R + mu) := by
    have e1 : H * H * (x * (1 - mu) * (R + mu) - y * mu) = x * x * (M - y) := by
      linear_combination x * (R + mu) * H * hMH + x * M * (hRH + hmH) - y * H * hmH - y * x * r_H G Q
    have h2 : 0 ≤ H * H * (x * (1 - mu) * (R + mu) - y * mu) := by rw [e1]; exact mul_nonneg (mul_pos hx hx).le (by linarith)
    linarith [nonneg_of_mul_nonneg_right h2 (mul_pos hH hH)]
  have c2 : y * mu * Lam ≤ x * (1 - mu) := by
    have h1 := mul_le_mul_of_nonneg_right c1 hLam.le
    have h2 := mul_lt_mul_of_pos_left hL1 (mul_pos hx hmu1)
    linarith
  -- x (1 + a E + A e B) < 1 + x
  have hxE : x * E < 1 := by
    have h1 : J = x * E + M * E + x * eta * P := by rw [r_J G Q, r_H G Q]; ring
    have h2 := mul_pos (mul_pos hx heta) hP
    linarith [mul_pos hM hE]
  have hX : e * B < P := by
    have h1 := i_u G Q
    have h2 : 0 < (1 + e * B) * (a * u - 1) := mul_pos (by linarith [mul_pos he hB]) (by linarith [G.hau])
    have h3 : 0 < a * D * (P - e * B) := by linarith [mul_pos ha hE, mul_pos (mul_pos hA he) hB]
    linarith [(mul_pos_iff_of_pos_left (mul_pos ha hD)).mp h3]
  have hL0 : 1 + a * E + A * e * B < 1 + E := by
    have h1 : E = a * E + A * E := by rw [Q.ea]; ring
    have : A * (e * B) < A * E := mul_lt_mul_of_pos_left (by linarith) hA
    linarith
  have hL0p : 0 < 1 + a * E + A * e * B := by linarith [mul_pos ha hE, mul_pos (mul_pos hA he) hB]
  have c3 : d * Lam * mu * (1 + a * E + A * e * B) < 1 - mu := by
    have h1 := r_d G Q
    have e1 : (1 + x) * (d * Lam * mu * (1 + a * E + A * e * B)) = y * mu * Lam * (1 + a * E + A * e * B) := by linear_combination Lam * mu * (1 + a * E + A * e * B) * h1
    have h2 : (1 + x) * (d * Lam * mu * (1 + a * E + A * e * B)) < (1 + x) * (1 - mu) := by
      rw [e1]
      calc y * mu * Lam * (1 + a * E + A * e * B) ≤ x * (1 - mu) * (1 + a * E + A * e * B) := mul_le_mul_of_nonneg_right c2 hL0p.le
        _ < x * (1 - mu) * (1 + E) := mul_lt_mul_of_pos_left hL0 (mul_pos hx hmu1)
        _ ≤ (1 + x) * (1 - mu) := by linarith [mul_le_mul_of_nonneg_left hxE.le hmu1.le]
    exact lt_of_mul_lt_mul_left h2 (by linarith)
  have hdR : d < R := by
    have h1 := r_dg G Q
    have h2 : h < g := by
      have := Q.eI; have : 0 < x * (g - h) := by rw [← this]; exact mul_pos (by linarith) hs
      linarith [(mul_pos_iff_of_pos_left hx).mp this]
    have h3 := Q.eR
    exact lt_of_mul_lt_mul_right (a := h) (by linarith [mul_lt_mul_of_pos_left h2 hd]) hh.le
  have c4 : d * Lam * mu * (a * mu * E) ≤ a * E * (mu * yo) := by
    have h1 : Lam * mu < 1 := by linarith [mul_pos hLam hR]
    have h2 : d * mu < mu * yo := by linarith [mul_lt_mul_of_pos_left (by linarith : mu < 1) hd]
    have h3 : (Lam * mu) * (d * mu) ≤ 1 * (mu * yo) := mul_le_mul h1.le h2.le (mul_pos hd hmu).le one_pos.le
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos ha hE).le
    linarith
  obtain ⟨T0, hT0⟩ : ∃ T0, T0 * (mu * yo * h0) = mu * yo * (h0 + a * E) - a * K * mu := ⟨_, div_mul_cancel₀ _ (mul_pos hY hh0).ne'⟩
  have key := r_16 G Q hT0
  set S1 := d * Lam * mu * (mu * yo * (1 + a * E + A * e * B) + a * mu * E) with hS1
  have hS1p : 0 < S1 := mul_pos (mul_pos (mul_pos hd hLam) hmu) (add_pos (mul_pos hY hL0p) (mul_pos (mul_pos ha hmu) hE))
  have c5 : h0 * S1 < T0 * (mu * yo * h0) := by
    rw [hT0]
    have h1 : mu * yo * h0 * (d * Lam * mu * (1 + a * E + A * e * B)) < mu * yo * h0 * (1 - mu) := mul_lt_mul_of_pos_left c3 (mul_pos hY hh0)
    have h2 : h0 * (d * Lam * mu * (a * mu * E)) ≤ 1 * (a * E * (mu * yo)) := mul_le_mul hh1.le c4 (mul_pos (mul_pos (mul_pos hd hLam) hmu) (mul_pos (mul_pos ha hmu) hE)).le one_pos.le
    have h3 : a * K ≤ h0 * (mu * yo) := mul_le_mul hah.le (by linarith) hK.le hh0.le
    have h4 := mul_le_mul_of_nonneg_right h3 hmu.le
    rw [hS1]; linarith
  have c6 : S1 < T0 * (mu * yo) := by
    have : h0 * S1 < h0 * (T0 * (mu * yo)) := by linarith
    exact lt_of_mul_lt_mul_left this hh0.le
  have hTY : 0 < T0 * (mu * yo) := hS1p.trans c6
  by_contra hcon
  have h1 : Th * w ≤ 1 := by have := mul_le_mul (not_lt.mp hcon) hw1.le hw.le one_pos.le; linarith
  have h2 : Th * w * S1 ≤ S1 := by have := mul_le_mul_of_nonneg_right h1 hS1p.le; linarith
  have h3 : T0 * (mu * yo) ≤ (1 + eta * mu * lm) * T0 * (mu * yo) := by linarith [mul_pos (mul_pos (mul_pos heta hmu) hlm) hTY]
  have h4 : Th * w * S1 = (1 + eta * mu * lm) * T0 * (mu * yo) := by rw [← key, hS1]; ring
  linarith

theorem pos3 : I < x ∧ x < 2 ∧ B < 1 ∧ e * B < P := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, hD, hD1, hd, hy, hM, hH, hK, hK1, hmu, hR, hv, hB, hos, htH⟩ := pos1 G Q
  obtain ⟨hJ, hJI, hI1, hP, hPE, hf, hf1, heta, hlm, hLam, hZ, hJH, hyM, hv1, ht, hN, hTh, hyo, hah, hh1⟩ := pos2 G Q
  have hE : 0 < E := by linarith
  have hTh1 := Th_gt G Q
  have hF : 0 < F := by rw [← Q.ef]; exact mul_pos hf hE
  have hxI : I < x := by
    have h1 : 0 < (x - I) * P := by rw [← r_13 G Q]; exact mul_pos (mul_pos (by linarith) hF) hH
    linarith [(mul_pos_iff_of_pos_right hP).mp h1]
  have hX : e * B < P := by
    have h1 := i_u G Q
    have h2 : 0 < (1 + e * B) * (a * u - 1) := mul_pos (by linarith [mul_pos G.he hB]) (by linarith [G.hau])
    have h3 : 0 < a * D * (P - e * B) := by linarith [mul_pos G.ha hE, mul_pos (mul_pos hA G.he) hB]
    linarith [(mul_pos_iff_of_pos_left (mul_pos G.ha hD)).mp h3]
  have hM1 : M < 1 := by have := r_M G Q; linarith [mul_pos hs (by linarith : 0 < I)]
  have hxE : x * E < 1 := by
    have h1 : J = x * E + M * E + x * eta * P := by rw [r_J G Q, r_H G Q]; ring
    have h2 := mul_pos (mul_pos hx heta) hP
    linarith [mul_pos hM hE]
  refine ⟨hxI, ?_, ?_, hX⟩
  · obtain ⟨PH, hPH⟩ : ∃ PH, PH * H = P := ⟨_, div_mul_cancel₀ _ hH.ne'⟩
    have hPHp : 0 < PH := (mul_pos_iff_of_pos_right hH).mp (by rw [hPH]; exact hP)
    have h1 := r_18 G Q hPH
    have h2 : 0 < (x - I) * (s * JH) := mul_pos (by linarith) (mul_pos hs hJH)
    have h3 : 0 < (1 + w) * (I - J) := mul_pos (by linarith) (by linarith)
    have h4 : 0 < K * lm * y * (1 + s * (F + (x - I) * PH)) :=
      mul_pos (mul_pos (mul_pos hK hlm) hy) (by linarith [mul_pos hs (add_pos hF (mul_pos (by linarith : 0 < x - I) hPHp))])
    have h5 : x * (x - 1) < (1 + x) * (y * P) := by
      have : x * (x - I) < (1 + x) * y * P := by rw [← h1]; exact mul_lt_mul_of_pos_left (by linarith) hx
      linarith [mul_lt_mul_of_pos_left hI1 hx]
    have h6 : x * P < 1 := by linarith [mul_lt_mul_of_pos_left hPE hx]
    have h7 : x * (y * P) < 1 := by linarith [mul_lt_mul_of_pos_left (hyM.trans hM1) (mul_pos hx hP)]
    have h8 : x * (x * (x - 1)) < 1 + x := by
      have := mul_lt_mul_of_pos_left h5 hx
      linarith [mul_lt_mul_of_pos_left h7 (by linarith : 0 < 1 + x)]
    by_contra h0
    have h9 : 2 ≤ x := not_lt.mp h0
    linarith [mul_nonneg (mul_nonneg hx.le hx.le) (sub_nonneg.mpr h9), mul_nonneg hx.le (sub_nonneg.mpr h9)]
  · have h1 := Q.eE
    exact lt_of_mul_lt_mul_left (a := e) (by linarith) G.he.le
end

end R19
end PT4
