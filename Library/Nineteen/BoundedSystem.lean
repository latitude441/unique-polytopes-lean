/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Nineteen.Signs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.BoundedSystem: every solution of (1)-(9) gives a solution of the bounded system `Sy` in positive quantities.
SOURCE: a longer proof in words that is not in this repository, formulas (17) to (21) and "Recovery".
HAND PROOF. The 56 quantities are the quantities of the source divided by suitable positive ones; each equation of `Sy` is a sum relation or a product relation, and each one is an identity in the field
of the quantities of `Geo` (`to_Sy`).
FIDELITY. `Sy` is a consequence of (1)-(9), not a restatement; only this direction is used (uniqueness).
-/

namespace PT4
namespace R19

/-- the bounded system in 56 positive quantities; written by a script -/
structure Sy (x I v A J f B a w s d y M H K KM mu R os tH eta fc E e P Um Lam lm JH Jx Pmu Px D0 Z Q1 a1 h01 b1 Y1 vc y0 pi K0 T0 G C Cc D1 D2 V Bv W : ℝ) : Prop where
  px : 0 < x
  pI : 0 < I
  pv : 0 < v
  pA : 0 < A
  pJ : 0 < J
  pf : 0 < f
  pB : 0 < B
  pa : 0 < a
  pw : 0 < w
  ps : 0 < s
  pd : 0 < d
  py : 0 < y
  pM : 0 < M
  pH : 0 < H
  pK : 0 < K
  pKM : 0 < KM
  pmu : 0 < mu
  pR : 0 < R
  pos : 0 < os
  ptH : 0 < tH
  peta : 0 < eta
  pfc : 0 < fc
  pE : 0 < E
  pe : 0 < e
  pP : 0 < P
  pUm : 0 < Um
  pLam : 0 < Lam
  plm : 0 < lm
  pJH : 0 < JH
  pJx : 0 < Jx
  pPmu : 0 < Pmu
  pPx : 0 < Px
  pD0 : 0 < D0
  pZ : 0 < Z
  pQ1 : 0 < Q1
  pa1 : 0 < a1
  ph01 : 0 < h01
  pb1 : 0 < b1
  pY1 : 0 < Y1
  pvc : 0 < vc
  py0 : 0 < y0
  ppi : 0 < pi
  pK0 : 0 < K0
  pT0 : 0 < T0
  pG : 0 < G
  pC : 0 < C
  pCc : 0 < Cc
  pD1 : 0 < D1
  pD2 : 0 < D2
  pV : 0 < V
  pBv : 0 < Bv
  pW : 0 < W
  qa : a + A = 1
  qw : w + d * B = 1
  qs : s = A * w
  qM : M + s * I = 1
  qy : y = v * M
  qd : d * (1 + x) = y
  qH : H = x + M
  qK : K * H + y = M
  qKM : K = M * KM
  qvc : vc + v = 1
  qvc2 : vc = KM * H
  qmu : mu * H = x
  qR : R * H = y
  qKR : K + R + mu = 1
  qos : os + s = 1
  qtH : tH = 1 + x * os
  qeta : eta * tH = s * (1 + os * I)
  qfc : fc + f = 1
  qE : E * (H + x * eta * fc) = J
  qe : e = 1 + E
  qP : P = E * fc
  qJH : JH * H = J
  qJx : Jx * x = J
  qPx : Px * x = P
  qUm : Um + B * (d * (1 + s * JH) + eta * (K + mu) * P) = 1 + B
  qPmu : Pmu * mu = P
  qPmu2 : Pmu * (1 + mu * eta * fc) = Jx * fc
  qLam : Lam * Um = Pmu
  qlm : lm = B * Lam
  qD0 : D0 = K + d + (1 + d * s) * JH
  qZ : Z + e * B = mu * Um + K * B
  qQ1 : Q1 = v * (Z + K) + (1 + x) * w * KM
  qa1 : a1 + A * B * (v + Lam * Q1) = 1
  qaM : a = a1 * M
  qh01 : h01 = a1 + A * KM
  qb1 : b1 = a1 + A * lm * KM
  qY1 : Y1 = 1 + mu * eta * lm * vc
  qy0 : y0 * Y1 = vc
  qpi : pi * h01 = a1
  qK0 : K0 * h01 = KM
  qT0 : T0 + pi * mu * y0 = 1 + pi * E
  qG : G * ((1 + x) * (1 + eta * mu * lm) * T0) = w * Lam * mu * (1 + a * E + A * e * B + x * E * a1 / Y1)
  qC : C = y * G
  qCc : C + Cc = 1
  qc1 : I + y * D1 = x
  qc3 : J + y * D2 = I
  qV : V * Cc = D1 * C
  qc4 : H * f = y * V * fc
  qO : D2 * (w * h01 * e * Cc * H) = D1 * ((1 + x) * D0 * P * v * G)
  qc18 : D1 * (1 + s * JH) + (1 + w) * D2 + K * lm * (1 + s * (f * E + y * D1 * P / H)) = (1 + x) * Px
  qBv : Bv * (b1 * (v * Z / (1 + x) + w * KM)) + G * KM * B = G * a1 * Z
  qB : B = v * Bv
  qc20 : pi * P / Y1 + Bv * y0 * mu * Lam * (K0 * (1 + A * B) + pi * (E + P * eta * (R + mu))) = Bv * (T0 + K0 * P * A)
  qW : W = x + y * V
  qc21 : (1 + B) * (D1 + D2 + V) + B * W * eta * P / H = Jx + B * W * (1 + s * JH) / (1 + x)
  qc11 : w * I + x * d * B + lm * (M * Q1) = w


theorem ca {q u v : ℝ} (hq : 0 < q) (h : q * u = q * v) : u = v := mul_left_cancel₀ hq.ne' h
theorem pc {p q : ℝ} (hq : 0 < q) (h : 0 < p * q) : 0 < p := (mul_pos_iff_of_pos_right hq).mp h
theorem ed (p : ℝ) {q : ℝ} (hq : 0 < q) : ∃ u : ℝ, u * q = p := ⟨p / q, div_mul_cancel₀ _ hq.ne'⟩

section
variable {a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co : ℝ}
variable {x I v A J f B s d y M H K mu R os tH eta E P Um Lam lm JH D0 Z Th F h t N U h0 : ℝ}
variable (G : Geo a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co)
variable (Q : New a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co x I v A J f B s d y M H K mu R os tH eta E P Um Lam lm JH D0 Z Th F h t N U h0)
include G Q

set_option maxHeartbeats 1600000 in
/-- **the bounded system holds** -/
theorem to_Sy : ∃ KM Jx Px Q1 a1 h01 b1 Y1 y0 pi K0 T0 Gg C D1 D2 V Bv W : ℝ,
    Sy x I v A J f B a w s d y M H K KM mu R os tH eta (1 - f) E e P Um Lam lm JH Jx (P * h) Px D0 Z Q1 a1 h01 b1 Y1 (1 - v) y0 pi K0 T0 Gg C (1 - C) D1 D2 V Bv W := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, hD, hD1', hd, hy, hM, hH, hK, hK1, hmu, hR, hv, hB, hos, htH⟩ := pos1 G Q
  obtain ⟨hJ, hJI, hI1, hP, hPE, hf, hf1, heta, hlm, hLam, hZ, hJH, hyM, hv1, ht, hN, hTh, hyo, hah, hh1⟩ := pos2 G Q
  obtain ⟨hxI, hx2, hB1, heB⟩ := pos3 G Q
  have hTh1 := Th_gt G Q
  obtain ⟨r10, hD0, _, hF, hh0, _⟩ := r_10 G Q
  have ha := G.ha
  have hE : 0 < E := by linarith
  have hI : 0 < I := by linarith
  have hfc : 0 < 1 - f := by linarith
  have h1x : 0 < 1 + x := by linarith
  have hY : 0 < mu * yo := mul_pos hmu hyo
  have hU : 0 < U := by rw [Q.eU]; exact mul_pos (mul_pos hK G.hp) hB
  obtain ⟨KM, hKM⟩ := ed K hM
  obtain ⟨Jx, hJx⟩ := ed J hx
  obtain ⟨Px, hPx⟩ := ed P hx
  obtain ⟨PH, hPH⟩ := ed P hH
  obtain ⟨a1, ha1⟩ := ed a hM
  obtain ⟨h01, hh01⟩ := ed h0 hM
  obtain ⟨b1, hb1⟩ := ed b hM
  obtain ⟨y0, hy0⟩ := ed K hY
  obtain ⟨pi, hpi⟩ := ed a hh0
  obtain ⟨K0, hK0⟩ := ed K hh0
  obtain ⟨Gg, hG⟩ := ed 1 (mul_pos hy hTh)
  obtain ⟨C, hC⟩ := ed 1 hTh
  obtain ⟨D1, hD1⟩ := ed (x - I) hy
  obtain ⟨D2, hD2⟩ := ed (I - J) hy
  obtain ⟨V, hV⟩ := ed (H * f) (mul_pos hy hfc)
  obtain ⟨Bv, hBv⟩ := ed B hv
  have hY1 : 0 < 1 + mu * eta * lm * (1 - v) := by linarith [mul_pos (mul_pos (mul_pos hmu heta) hlm) (by linarith : 0 < 1 - v)]
  have hRH : R * H = y := by rw [Q.eH, Q.ey]; linear_combination x * Q.eR
  have qK : K * H + y = M := by linear_combination K * Q.eH + x * r_hK G Q + Q.ey - Q.eMM
  have hYH : mu * yo * H = M * (1 + mu * eta * lm * (1 - v)) := by linear_combination H * i_Y G Q + hRH + (1 + mu * eta * lm) * qK - mu * eta * lm * r_y G Q
  obtain ⟨T0, hT0d⟩ : ∃ T0, T0 = 1 + pi * E - pi * mu * y0 := ⟨_, rfl⟩
  have hT0 : T0 * (mu * yo * h0) = mu * yo * (h0 + a * E) - a * K * mu := by
    rw [hT0d]; linear_combination (mu * yo * E - mu * K) * hpi - pi * mu * h0 * hy0
  obtain ⟨qd, hqd⟩ : ∃ qd, qd = x * E * a1 / (1 + mu * eta * lm * (1 - v)) := ⟨_, rfl⟩
  have hqd' : qd * (1 + mu * eta * lm * (1 - v)) = x * E * a1 := by rw [hqd, div_mul_cancel₀ _ hY1.ne']
  obtain ⟨q3, hq3⟩ : ∃ q3, q3 = v * Z / (1 + x) := ⟨_, rfl⟩
  have hq3' : q3 * (1 + x) = v * Z := by rw [hq3, div_mul_cancel₀ _ h1x.ne']
  obtain ⟨q4, hq4⟩ : ∃ q4, q4 = pi * P / (1 + mu * eta * lm * (1 - v)) := ⟨_, rfl⟩
  have hq4' : q4 * (1 + mu * eta * lm * (1 - v)) = pi * P := by rw [hq4, div_mul_cancel₀ _ hY1.ne']
  have hqY : qd * (mu * yo) = a * mu * E := by
    refine ca hH ?_
    linear_combination qd * hYH + M * hqd' + x * E * ha1 - a * E * r_muH G Q
  have h16 : Th * w * d * Lam * mu * (1 + a * E + A * e * B + qd) = (1 + eta * mu * lm) * T0 := by
    refine ca hY ?_
    linear_combination r_16 G Q hT0 + Th * w * d * Lam * mu * hqY
  have hqdp : 0 < qd := pc hY (by rw [hqY]; exact mul_pos (mul_pos ha hmu) hE)
  have hT0p : 0 < T0 := by
    refine pc (q := 1 + eta * mu * lm) (by linarith [mul_pos (mul_pos heta hmu) hlm]) ?_
    rw [mul_comm, ← h16]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hTh hw) hd) hLam) hmu) (by linarith [mul_pos ha hE, mul_pos (mul_pos hA G.he) hB])
  have h13 : (Th - 1) * f * H = (x - I) * (1 - f) := by
    refine ca hE ?_
    linear_combination r_13 G Q + (Th - 1) * H * Q.ef + (x - I) * r_P G Q
  have hCp : 0 < C := pc hTh (by rw [hC]; exact one_pos)
  have hC1 : C < 1 := by
    have : C * 1 < C * Th := mul_lt_mul_of_pos_left hTh1 hCp
    linarith
  have hVp : 0 < V := pc (mul_pos hy hfc) (by rw [hV]; exact mul_pos hH hf)
  exact ⟨KM, Jx, Px, v * (Z + K) + (1 + x) * w * KM, a1, h01, b1, 1 + mu * eta * lm * (1 - v), y0, pi, K0, T0, Gg, C, D1, D2, V, Bv, x + y * V, {
  px := hx
  pI := hI
  pv := hv
  pA := hA
  pJ := hJ
  pf := hf
  pB := hB
  pa := ha
  pw := hw
  ps := hs
  pd := hd
  py := hy
  pM := hM
  pH := hH
  pK := hK
  pKM := pc hM (by rw [hKM]; exact hK)
  pmu := hmu
  pR := hR
  pos := hos
  ptH := by linarith
  peta := heta
  pfc := hfc
  pE := hE
  pe := G.he
  pP := hP
  pUm := pc hmu (by rw [Q.eUm]; exact hU)
  pLam := hLam
  plm := hlm
  pJH := hJH
  pJx := pc hx (by rw [hJx]; exact hJ)
  pPmu := mul_pos hP hh
  pPx := pc hx (by rw [hPx]; exact hP)
  pD0 := hD0
  pZ := hZ
  pQ1 := add_pos (mul_pos hv (add_pos hZ hK)) (mul_pos (mul_pos h1x hw) (pc hM (by rw [hKM]; exact hK)))
  pa1 := pc hM (by rw [ha1]; exact ha)
  ph01 := pc hM (by rw [hh01]; exact hh0)
  pb1 := pc hM (by rw [hb1]; exact ha.trans G.hab)
  pY1 := hY1
  pvc := by linarith
  py0 := pc hY (by rw [hy0]; exact hK)
  ppi := pc hh0 (by rw [hpi]; exact ha)
  pK0 := pc hh0 (by rw [hK0]; exact hK)
  pT0 := hT0p
  pG := pc (mul_pos hy hTh) (by rw [hG]; exact one_pos)
  pC := hCp
  pCc := by linarith
  pD1 := pc hy (by rw [hD1]; linarith)
  pD2 := pc hy (by rw [hD2]; linarith)
  pV := hVp
  pBv := pc hv (by rw [hBv]; exact hB)
  pW := add_pos hx (mul_pos hy hVp)
  qa := by linear_combination Q.ea
  qw := r_w G Q
  qs := Q.es
  qM := r_M G Q
  qy := r_y G Q
  qd := r_d G Q
  qH := r_H G Q
  qK := qK
  qKM := by linear_combination -hKM
  qvc := by ring
  qvc2 := by
    refine ca hM ?_
    linear_combination -qK + r_y G Q - H * hKM
  qmu := r_muH G Q
  qR := hRH
  qKR := i_KR G Q
  qos := by linear_combination Q.eos
  qtH := Q.etH
  qeta := Q.eeta
  qfc := by ring
  qE := by linear_combination -r_J G Q - x * eta * r_P G Q
  qe := by linear_combination -Q.eE
  qP := r_P G Q
  qJH := Q.eJH
  qJx := hJx
  qPx := hPx
  qUm := r_Um G Q
  qPmu := by linear_combination P * Q.emu
  qPmu2 := by
    refine ca hx ?_
    linear_combination r_Pmu2 G Q - (1 - f) * hJx
  qLam := by linear_combination Lam * r_Umh G Q + h * r_LamU G Q
  qlm := Q.eLam
  qD0 := r_D0 G Q
  qZ := r_Z G Q
  qQ1 := rfl
  qa1 := by
    refine ca hM ?_
    linear_combination ha1 - r_a1 G Q - A * B * r_y G Q - A * M * (v * (Z + K) + (1 + x) * w * KM) * Q.eLam + lm * A * (-(Z + K) * r_y G Q + (1 + x) * w * hKM)
  qaM := ha1.symm
  qh01 := by
    refine ca hM ?_
    linear_combination hh01 - ha1 - A * hKM + Q.eh0
  qb1 := by
    refine ca hM ?_
    linear_combination hb1 - ha1 - A * lm * hKM + r_ba G Q
  qY1 := rfl
  qy0 := by
    refine ca hM ?_
    linear_combination -y0 * hYH + H * hy0 + qK - r_y G Q
  qpi := by
    refine ca hM ?_
    linear_combination pi * hh01 + hpi - ha1
  qK0 := by
    refine ca hM ?_
    linear_combination K0 * hh01 + hK0 - hKM
  qT0 := by rw [hT0d]; ring
  qG := by
    rw [← hqd]
    linear_combination -(Gg * (1 + x)) * h16 + Gg * Th * w * Lam * mu * (1 + a * E + A * e * B + qd) * r_d G Q + w * Lam * mu * (1 + a * E + A * e * B + qd) * hG
  qC := by
    refine ca hTh ?_
    linear_combination hC - hG
  qCc := by ring
  qc1 := by linear_combination hD1
  qc3 := by linear_combination hD2
  qV := by
    refine ca (mul_pos (mul_pos hy hfc) hTh) ?_
    linear_combination (Th - C * Th) * hV - (1 - f) * C * Th * hD1 - (H * f + (1 - f) * (x - I)) * hC + h13
  qc4 := by linear_combination -hV
  qO := by
    refine ca (mul_pos (mul_pos hy hM) hTh) ?_
    linear_combination w * e * H * (1 - C) * Th * (h01 * M * hD2 + (I - J) * hh01) - (I - J) * h0 * w * e * H * hC + (Th - 1) * H * r10 + (1 + x) * D0 * r_13 G Q
      - (1 + x) * D0 * P * (v * M * Th * Gg * hD1 - (x - I) * Th * Gg * r_y G Q + (x - I) * hG)
  qc18 := by
    have e1 : y * D1 * P / H = (x - I) * PH := by rw [div_eq_iff hH.ne']; linear_combination P * hD1 - (x - I) * hPH
    rw [e1]
    refine ca (mul_pos hx hy) ?_
    linear_combination x * (1 + s * JH) * hD1 + x * (1 + w) * hD2 + r_18 G Q hPH - (1 + x) * y * hPx + x * y * K * lm * s * Q.ef
  qBv := by
    rw [← hq3]
    refine ca (mul_pos (mul_pos hM hy) hTh) ?_
    have e1 : M * q3 = d * Z := by
      refine ca h1x ?_
      linear_combination M * hq3' - Z * r_d G Q - Z * r_y G Q
    linear_combination Bv * b1 * (q3 + w * KM) * M * Th * r_y G Q + b1 * (q3 + w * KM) * M * M * Th * hBv + B * M * (q3 + w * KM) * Th * hb1 + B * b * Th * (e1 + w * hKM) + r_Th G Q
      + (KM * B * M - a1 * Z * M) * hG + B * hKM - Z * ha1
  qB := by linear_combination -hBv
  qc20 := by
    rw [← hq4]
    have e1 : q4 * (mu * yo) * v = pi * P * R := by
      refine ca hH ?_
      linear_combination q4 * v * hYH + M * v * hq4' - pi * P * r_y G Q - pi * P * hRH
    have e2 : Lam * Z = P + K * lm - e * lm := by linear_combination Lam * r_Z G Q + r_LamU G Q + Lam * Q.eUm - (K - e) * Q.eLam
    have e3 := r_15 G Q hT0
    have e4 : a * P * R + lm * mu * K * (K * (1 + A * B) + a * (E + P * eta * (R + mu))) = B * (T0 * (mu * yo * h0) + K * (mu * yo) * P * A) := by
      refine ca G.he ?_
      have t1 : mu = 1 - K - R := by linarith [i_KR G Q]
      have t2 := i_Y G Q
      have t3 : e = 1 + E := by linarith [Q.eE]
      have t4 : a = 1 - A := by linarith [Q.ea]
      have e5 : P * (T0 * (mu * yo * h0)) - e * B * (T0 * (mu * yo * h0)) = K * ((mu * yo * P - mu * lm * K) * (1 + a * E + A * e * B) + mu * (a * (P + K * lm - e * lm) - K * lm) * E) := by
        linear_combination e3 + K * mu * a * E * e2 + K * mu * K * E * Q.eLam
      rw [hT0] at e5 ⊢
      rw [Q.eh0, t2] at e5 ⊢
      rw [t4, t3] at e5 ⊢
      rw [t1] at e5 ⊢
      linear_combination e5
    refine ca (mul_pos (mul_pos hv hY) hh0) ?_
    linear_combination h0 * e1 + P * R * hpi + (mu * yo * h0) * (y0 * mu * Lam * (K0 * (1 + A * B) + pi * (E + P * eta * (R + mu))) - (T0 + K0 * P * A)) * hBv
      + B * mu * Lam * h0 * (K0 * (1 + A * B) + pi * (E + P * eta * (R + mu))) * hy0 + B * mu * Lam * K * ((1 + A * B) * hK0 + (E + P * eta * (R + mu)) * hpi)
      - B * (mu * yo) * P * A * hK0 - mu * K * (K * (1 + A * B) + a * (E + P * eta * (R + mu))) * Q.eLam + e4
  qW := rfl
  qc21 := by
    have w1 : t * ((x + y * V) * P) = N - P := by
      linear_combination t * (x + y * V) * r_P G Q + t * E * hV - t * r_J G Q + t * (H - x) * r_P G Q - P * r_xte G Q - r_Nt G Q - P * t * r_H G Q
    have w2 : N * (m + eta) = n := by
      refine ca (by linarith : 0 < tH) ?_
      linear_combination N * r_eta G Q + h * Q.eN + x * r_E4 G Q - n * r_tHx G Q
    have w3 : N - P = Lam * ((1 - K) * N + B * (N - E)) := by linear_combination r_3N G Q + (N - E) * Q.eLam
    have w4 : (x + y * V) * (Um + B * eta * P) = J * (r + 1 + B) := by
      refine ca (mul_pos (mul_pos ht hP) hLam) ?_
      linear_combination Lam * (Um + B * eta * P) * w1 + (N - P) * (Lam * r_Umh G Q + h * r_LamU G Q) + P * Lam * (r + 1 + B) * r_Nt G Q + P * h * w3
        + P * Lam * B * w2 - P * Lam * N * r_hK G Q + P * Lam * B * r_n G Q + P * Lam * N * Q.eh + P * Lam * B * N * Q.eh
    have e1 : B * (x + y * V) * eta * P / H = B * (x + y * V) * eta * PH := by rw [div_eq_iff hH.ne']; linear_combination -(B * (x + y * V) * eta) * hPH
    have e2 : B * (x + y * V) * (1 + s * JH) / (1 + x) * y = B * (x + y * V) * (1 + s * JH) * d := by
      rw [div_mul_eq_mul_div, div_eq_iff h1x.ne']; linear_combination -(B * (x + y * V) * (1 + s * JH)) * r_d G Q
    have e3 : y * PH = R * P := by linear_combination -PH * hRH + R * hPH
    have e4 : y * Jx = J * r := by linear_combination Jx * Q.ey + r * hJx
    rw [e1]
    refine ca hy ?_
    linear_combination w4 + (1 + B) * (hD1 + hD2) + B * (x + y * V) * eta * e3 - e4 - e2 - (x + y * V) * r_Um G Q + B * (x + y * V) * eta * P * i_KR G Q
  qc11 := by linear_combination r_11 G Q + lm * (-(Z + K) * r_y G Q + (1 + x) * w * hKM)
  }⟩
end

end R19
end PT4
