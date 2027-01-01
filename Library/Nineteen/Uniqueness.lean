/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Nineteen.Coordinates
public import Library.Nineteen.OneSolution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.Uniqueness: two configurations with the table R19 differ by a linear isomorphism and positive factors.
SOURCE: a longer proof in words that is not in this repository, "Why the parameters are forced", "Global uniqueness", "Recovery". Written by a script.
HAND PROOF. `frame19`: the quadrangles 3 8 7 0 and 2 8 16 10 give a basis 0, 10, 8, 7, 16 and factors, so that the points 7, 8, 10, 16, 0, 2, 3 are in the standard position; the other
points are scaled to t = 1, and 1, 6 to Z - N = 1, Z = 1. `geo` gives nine parameters with (1)-(9). `geo_sy` gives a solution of the bounded system; it has one solution only (`Sy.uniq`),
and the nine parameters are functions of it (`rec9`). The rows are functions of the nine parameters (`Geo.det`, `rows_eq`).
FIDELITY. `unique19` is the statement `Unique20` of Library.Twenty.Polytopes for the table R19.
-/

namespace PT4
namespace R19
open T21

theorem cq {q u v : ℝ} (hq : 0 < q) (h : u * q = v * q) : u = v := mul_right_cancel₀ hq.ne' h

section
variable {a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co : ℝ}

/-- the nine parameters give a solution of the bounded system -/
theorem geo_sy (G : Geo a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co) : ∃ (x I v A J f B s d y M H K mu R os tH eta E P Um Lam lm JH D0 Z Th F h t N U h0 : ℝ) (_ : New a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co x I v A J f B s d y M H K mu R os tH eta E P Um Lam lm JH D0 Z Th F h t N U h0) (KM Jx Px Q1 a1 h01 b1 Y1 y0 pi K0 T0 Gg C D1 D2 V Bv W : ℝ),
    Sy x I v A J f B a w s d y M H K KM mu R os tH eta (1 - f) E e P Um Lam lm JH Jx (P * h) Px D0 Z Q1 a1 h01 b1 Y1 (1 - v) y0 pi K0 T0 Gg C (1 - C) D1 D2 V Bv W ∧ x ≤ 2 ∧ 3 * B ≤ 1 := by
  have hm : 0 < m := pc G.hk (by rw [G.em]; linarith [mul_pos G.hr G.hk, G.hr])
  have hD : 0 < D := pc (sub_pos.mpr G.hab) (by rw [G.eD]; linarith [G.hab, G.hb])
  have hA : 0 < 1 - a := by linarith [G.hab, G.hb]
  have hw : 0 < w := pc (mul_pos G.hL G.hB) (by rw [G.ew]; exact G.hl)
  have hg1 : 0 < g - 1 := by linarith [G.hg]
  obtain ⟨x, ex⟩ := ed 1 (q := g - 1) hg1
  have hx : 0 < x := pc hg1 (by rw [ex]; exact one_pos)
  obtain ⟨h, eh⟩ : ∃ h, h = 1 + m := ⟨_, rfl⟩
  have hh : 0 < h := by linarith
  obtain ⟨A, ea⟩ : ∃ A, A = 1 - a := ⟨_, rfl⟩
  obtain ⟨s, es⟩ : ∃ s, s = A * w := ⟨_, rfl⟩
  have hs : 0 < s := by rw [es, ea]; exact mul_pos hA hw
  obtain ⟨I, eI⟩ := ed (x * (g - h)) (q := s) hs
  obtain ⟨J, eJ⟩ : ∃ J, J = x * n := ⟨_, rfl⟩
  obtain ⟨H, eH⟩ : ∃ H, H = x * h := ⟨_, rfl⟩
  have hH : 0 < H := by rw [eH]; exact mul_pos hx hh
  obtain ⟨M, eMM⟩ : ∃ M, M = x * m := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ y, y = r * x := ⟨_, rfl⟩
  obtain ⟨d, ed1⟩ := ed 1 (q := L) G.hL
  obtain ⟨v, ev⟩ := ed r (q := m) hm
  obtain ⟨K, eK⟩ := ed 1 (q := k + 1) (by linarith [G.hk])
  have hK : 0 < K := pc (q := k + 1) (by linarith [G.hk]) (by rw [eK]; exact one_pos)
  obtain ⟨mu, emu⟩ := ed 1 (q := h) hh
  obtain ⟨R, eR⟩ := ed r (q := h) hh
  obtain ⟨B, eB⟩ := ed 1 (q := Bo) G.hB
  have hB : 0 < B := pc G.hB (by rw [eB]; exact one_pos)
  obtain ⟨os, eos⟩ : ∃ os, os = 1 - s := ⟨_, rfl⟩
  obtain ⟨tH, etH⟩ : ∃ tH, tH = 1 + x * os := ⟨_, rfl⟩
  have hw1 : w < 1 := by
    have e : w * (L * Bo) = L * Bo - 1 := by rw [G.ew, G.el]
    by_contra h0; linarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp h0)) (mul_pos G.hL G.hB).le]
  have hs1 : s < 1 := by rw [es, ea]; linarith [mul_pos G.ha hw]
  have htH : 0 < tH := by rw [etH, eos]; linarith [mul_pos hx (sub_pos.mpr hs1)]
  obtain ⟨eta, eeta⟩ := ed (s * (1 + os * I)) (q := tH) htH
  obtain ⟨E, eE⟩ : ∃ E, E = e - 1 := ⟨_, rfl⟩
  obtain ⟨P, eP⟩ := ed p (q := D) hD
  obtain ⟨F, eF⟩ : ∃ F, F = E - P := ⟨_, rfl⟩
  obtain ⟨f, ef⟩ : ∃ f, f * E = F := by
    by_cases hE : E = 0
    · -- E = 0 cannot occur; T > 0 gives (1 - b) E > 0
      have h1 := G.hT
      rw [G.eT, ← eE, hE] at h1
      have h2 : 0 < xo := by rw [G.ex]; linarith [G.hz, mul_pos G.hk G.he]
      nlinarith [mul_pos (sub_pos.mpr G.hab) h2]
    · exact ⟨F / E, div_mul_cancel₀ _ hE⟩
  obtain ⟨lm, elm⟩ := ed 1 (q := K * D) (mul_pos hK hD)
  obtain ⟨Lam, eLam1⟩ := ed lm (q := B) hB
  have eLam : lm = B * Lam := by rw [← eLam1]; ring
  obtain ⟨JH, eJH⟩ := ed J (q := H) hH
  obtain ⟨U, eU⟩ : ∃ U, U = K * p * B := ⟨_, rfl⟩
  have hmu : 0 < mu := pc hh (by rw [emu]; exact one_pos)
  obtain ⟨Um, eUm⟩ := ed U (q := mu) hmu
  obtain ⟨Z, eZ⟩ : ∃ Z, Z = K * z * B := ⟨_, rfl⟩
  obtain ⟨D0, eD0⟩ : ∃ D0, D0 = Bo + e - K * (p + Ho) := ⟨_, rfl⟩
  obtain ⟨Th, eTh⟩ := ed th (q := w) hw
  obtain ⟨t, et⟩ := ed (g - s) (q := h) hh
  obtain ⟨N, eN⟩ : ∃ N, N = x * c := ⟨_, rfl⟩
  obtain ⟨h0, eh0⟩ : ∃ h0, h0 = a + A * K := ⟨_, rfl⟩
  have Q : New a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co x I v A J f B s d y M H K mu R os tH eta E P Um Lam lm JH D0 Z Th F h t N U h0 := ⟨ea, ex, eh, es, eI, eJ, eH, eMM, ey, ed1, ev, eK, emu, eR, eB, eos, etH, eeta, eE, eP, eF, ef, elm, eLam, eJH, eU, eUm, eZ, eD0, eTh, et, eN, eh0⟩
  obtain ⟨KM, Jx, Px, Q1, a1, h01, b1, Y1, y0, pi, K0, T0, Gg, C, D1, D2, V, Bv, W, S⟩ := to_Sy G Q
  obtain ⟨hxI, hx2, _, heB⟩ := pos3 G Q
  refine ⟨x, I, v, A, J, f, B, s, d, y, M, H, K, mu, R, os, tH, eta, E, P, Um, Lam, lm, JH, D0, Z, Th, F, h, t, N, U, h0, Q, KM, Jx, Px, Q1, a1, h01, b1, Y1, y0, pi, K0, T0, Gg, C, D1, D2, V, Bv, W, S, hx2.le, ?_⟩
  obtain ⟨u2, _, _, u5, _, _⟩ := S.one_lt
  have hP := S.pP
  have hE := S.pE
  -- (1 + x) P < J
  have h1 : P < E := by rw [S.qP]; linarith [mul_pos hE S.pf, S.qfc, mul_lt_mul_of_pos_left (show (1 - f) < 1 by linarith [S.pf]) hE]
  have h2 : 1 + x < H + x * eta := by
    have k : tH * (H + x * eta - (1 + x)) = s * (x - I) := by linear_combination tH * S.qH + tH * S.qM + x * S.qeta - s * I * S.qtH
    have k2 : 0 < tH * (H + x * eta - (1 + x)) := by rw [k]; exact mul_pos hs (by linarith)
    linarith [cpos htH k2]
  have h3 : P * (H + x * eta) < J := by
    have k : P * (H + x * eta) = J - H * (E - P) := by linear_combination S.qE + x * eta * S.qP
    rw [k]; linarith [mul_pos hH (sub_pos.mpr h1)]
  have h4 : P * (1 + x) < J := (mul_lt_mul_of_pos_left h2 hP).trans h3
  have hJx : J < x := by linarith [S.qc1, S.qc3, mul_pos S.py S.pD1, mul_pos S.py S.pD2]
  have h5 : 2 * P < 1 := by
    have k : P * J < P * x := mul_lt_mul_of_pos_left hJx hP
    by_contra h0
    linarith [mul_nonneg (show 0 ≤ 1 + J by linarith [S.pJ]) (sub_nonneg.mpr (not_lt.mp h0))]
  have h6 : (1 + P) * B < P := by
    have k : (1 + P) * B < e * B := mul_lt_mul_of_pos_right (by linarith [S.qe]) S.pB
    linarith
  by_contra h0
  linarith [mul_pos (show 0 < 1 + P by linarith) (sub_pos.mpr (not_le.mp h0))]

variable {ka q Rr qq rr ZZ a' b' k' r' Bo' e' z' L' Ho' l' g' w' D' xo' p' c' j' du' u' Mo' m' n' yo' De' Jo' Eo' To' th' Co' ka' q' Rr' qq' rr' ZZ' : ℝ}
/-- the derived quantities are functions of the nine parameters -/
theorem Geo.det (G : Geo a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co) (G' : Geo a b k r Bo e z L Ho l' g' w' D' xo' p' c' j' du' u' Mo' m' n' yo' De' Jo' Eo' To' th' Co') : l = l' ∧ g = g' ∧ w = w' ∧ D = D' ∧ xo = xo' ∧ p = p' ∧ c = c' ∧ j = j' ∧ du = du' ∧ u = u' ∧ Mo = Mo' ∧ m = m' ∧ n = n' ∧ yo = yo' ∧ De = De' ∧ Jo = Jo' ∧ Eo = Eo' ∧ To = To' ∧ th = th' ∧ Co = Co' := by
  have h_l : l = l' := by rw [G.el, G'.el]
  subst h_l
  have h_g : g = g' := by rw [G.eg, G'.eg]
  subst h_g
  have h_w : w = w' := by exact cq (mul_pos G.hL G.hB) (by rw [G.ew, G'.ew])
  have h_D : D = D' := by exact cq (sub_pos.mpr G.hab) (by rw [G.eD, G'.eD])
  have h_xo : xo = xo' := by rw [G.ex, G'.ex]
  subst h_xo
  have h_p : p = p' := by rw [G.ep, G'.ep]
  subst h_p
  have h_c : c = c' := by rw [G.ec, G'.ec]
  have h_j : j = j' := by exact cq (add_pos G.hB G.he) (by rw [G.ej, G'.ej])
  subst h_j
  subst h_D
  have h_du : du = du' := by rw [G.ed, G'.ed]
  have h_u : u = u' := by rw [G.eu, G'.eu]
  have h_Mo : Mo = Mo' := by exact cq (mul_pos G.hr G.hk) (by rw [G.eM, G'.eM])
  have h_m : m = m' := by exact cq G.hk (by rw [G.em, G'.em])
  subst h_m
  have h_n : n = n' := by rw [G.en, G'.en]
  have h_yo : yo = yo' := by exact cq G.hp (by rw [G.ey, G'.ey])
  have h_De : De = De' := by exact cq (q := 1 + r) (by linarith [G.hr]) (by rw [G.eDe, G'.eDe])
  have h_Jo : Jo = Jo' := by rw [G.eJ, G'.eJ]
  have h_Eo : Eo = Eo' := by rw [G.eE, G'.eE]
  have h_To : To = To' := by rw [G.eT, G'.eT]
  have h_th : th = th' := by exact cq (mul_pos (G.ha.trans G.hab) (add_pos G.hz G.hl)) (by rw [G.eth, G'.eth])
  have h_Co : Co = Co' := by rw [G.eC, G'.eC]
  exact ⟨rfl, rfl, h_w, rfl, rfl, rfl, h_c, rfl, h_du, h_u, h_Mo, rfl, h_n, h_yo, h_De, h_Jo, h_Eo, h_To, h_th, h_Co⟩

/-- the rows are functions of the nine parameters -/
theorem rows_eq {y1 y2 h1 h2 : ℕ → E5} (S : St y1 h1) (S' : St y2 h2) (G : Geo a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co) (r1 : Rw y1 a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co ka q Rr qq rr ZZ) (r2 : Rw y2 a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co ka' q' Rr' qq' rr' ZZ') :
    ∀ v < 19, y1 v = y2 v := by
  have hm : 0 < m := pc G.hk (by rw [G.em]; linarith [mul_pos G.hr G.hk, G.hr])
  have hu : 0 < u := pc G.ha (by rw [mul_comm]; linarith [G.hau])
  have hkau := add_pos G.hk hu
  have e1 : ka = ka' := cq hkau (by rw [r1.hka, r2.hka])
  subst e1
  have e2 : q = q' := by rw [r1.hq, r2.hq]
  subst e2
  have hMR : 0 < Mo * Rr := by rw [r1.hRr]; exact mul_pos (G.ha.trans G.hab) (add_pos G.hz G.hl)
  have e3 : Rr = Rr' := mul_left_cancel₀ (left_ne_zero_of_mul hMR.ne') (by rw [r1.hRr, r2.hRr])
  subst e3
  have hxz : 0 < (m + 1) * (xo - z) := mul_pos (by linarith) (by rw [G.ex]; linarith [mul_pos G.hk G.he])
  have e4 : qq = qq' := cq hxz (by rw [← r1.hqq, ← r2.hqq])
  subst e4
  have e5 : rr = rr' := mul_left_cancel₀ (show m + 1 ≠ 0 by linarith) (by rw [r1.hrr, r2.hrr])
  subst e5
  have hrr : 0 < rr := cpos (q := m + 1) (by linarith) (by rw [r1.hrr]; exact mul_pos (by linarith [G.hab, G.hb]) G.hn)
  have e6 : ZZ = ZZ' := cq hrr (by rw [r1.hZZ, r2.hZZ])
  subst e6
  have pt : ∀ {v : ℕ}, y1 v 0 = y2 v 0 → y1 v 1 = y2 v 1 → y1 v 2 = y2 v 2 → y1 v 3 = y2 v 3 → y1 v 4 = y2 v 4 → y1 v = y2 v := by
    intro v h0 h1 h2 h3 h4
    funext i
    fin_cases i
    exacts [h0, h1, h2, h3, h4]
  have pr : ∀ {v : ℕ} {a0 a1 a2 a3 : ℝ}, (y1 v 0 = a0 ∧ y1 v 1 = a1 ∧ y1 v 2 = a2 ∧ y1 v 3 = a3) → (y2 v 0 = a0 ∧ y2 v 1 = a1 ∧ y2 v 2 = a2 ∧ y2 v 3 = a3) → y1 v 4 = y2 v 4 → y1 v = y2 v :=
    fun h h' h4 => pt (by rw [h.1, h'.1]) (by rw [h.2.1, h'.2.1]) (by rw [h.2.2.1, h'.2.2.1]) (by rw [h.2.2.2, h'.2.2.2]) h4
  have hka : 0 < 1 + ka := by linarith [r1.hka0]
  have T : ∀ v, tt v = true → y1 v 4 = y2 v 4 := fun v hv => by rw [S.t1 v hv, S'.t1 v hv]
  intro v hv
  interval_cases v
  · rw [S.y0, S'.y0]
  · exact pr r1.r1 r2.r1 (by rw [S.s1, S'.s1])
  · rw [S.y2, S'.y2]
  · rw [S.y3, S'.y3]
  · exact pt (mul_left_cancel₀ hka.ne' (by rw [r1.r4.1, r2.r4.1])) (mul_left_cancel₀ hka.ne' (by rw [r1.r4.2.1, r2.r4.2.1])) (by rw [r1.r4.2.2.1, r2.r4.2.2.1]) (by rw [r1.r4.2.2.2, r2.r4.2.2.2]) (T 4 rfl)
  · exact pr r1.r5 r2.r5 (T 5 rfl)
  · exact pr r1.r6 r2.r6 (by rw [S.s6, S'.s6])
  · rw [S.y7, S'.y7]
  · rw [S.y8, S'.y8]
  · exact pr r1.r9 r2.r9 (T 9 rfl)
  · rw [S.y10, S'.y10]
  · exact pr r1.r11 r2.r11 (T 11 rfl)
  · exact pr r1.r12 r2.r12 (T 12 rfl)
  · exact pr r1.r13 r2.r13 (T 13 rfl)
  · exact pr r1.r14 r2.r14 (T 14 rfl)
  · exact pr r1.r15 r2.r15 (T 15 rfl)
  · rw [S.y16, S'.y16]
  · exact pr r1.r17 r2.r17 (T 17 rfl)
  · exact pr r1.r18 r2.r18 (T 18 rfl)

/-- **two solutions of (1)-(9) with the signs have the same nine parameters** -/
theorem rec9 (G : Geo a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co) (G' : Geo a' b' k' r' Bo' e' z' L' Ho' l' g' w' D' xo' p' c' j' du' u' Mo' m' n' yo' De' Jo' Eo' To' th' Co') : a = a' ∧ b = b' ∧ k = k' ∧ r = r' ∧ Bo = Bo' ∧ e = e' ∧ z = z' ∧ L = L' ∧ Ho = Ho' := by
  obtain ⟨x, I, v, A, J, f, B, s, d, y, M, H, K, mu, R, os, tH, eta, E, P, Um, Lam, lm, JH, D0, Z, Th, F, h, t, N, U, h0, Q, KM, Jx, Px, Q1, a1, h01, b1, Y1, y0, pi, K0, T0, Gg, C, D1, D2, V, Bv, W, S, h2, h3⟩ := geo_sy G
  obtain ⟨x', I', v', A', J', f', B', s', d', y', M', H', K', mu', R', os', tH', eta', E', P', Um', Lam', lm', JH', D0', Z', Th', F', h', t', N', U', h0', Q', KM', Jx', Px', Q1', a1', h01', b1', Y1', y0', pi', K0', T0', Gg', C', D1', D2', V', Bv', W', S', h2', h3'⟩ := geo_sy G'
  obtain ⟨e_x, _, _, _, e_J, _, e_B, e_a, _, _, e_d, e_y, e_M, _, e_K, _, _, _, _, _, _, _, _, e_e, _, _, _, e_lm, _, _, _, _, _, e_Z, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := S.uniq h2 h3 S' h2' h3'
  subst e_x e_J e_B e_a e_d e_y e_M e_K e_e e_lm e_Z
  have hx := S.px
  have hK := S.pK
  have hB := S.pB
  have k1 : k = k' := by
    have : K * (k + 1) = K * (k' + 1) := by rw [Q.eK, Q'.eK]
    linarith [mul_left_cancel₀ hK.ne' this]
  subst k1
  have k2 : r = r' := cq hx (by rw [← Q.ey, ← Q'.ey])
  subst k2
  have k3 : Bo = Bo' := mul_left_cancel₀ hB.ne' (by rw [Q.eB, Q'.eB])
  subst k3
  have k4 : L = L' := mul_left_cancel₀ S.pd.ne' (by rw [Q.ed, Q'.ed])
  subst k4
  have k5 : z = z' := by
    have : K * B * z = K * B * z' := by linear_combination Q'.eZ - Q.eZ
    exact mul_left_cancel₀ (mul_pos hK hB).ne' this
  subst k5
  have k6 : m = m' := mul_left_cancel₀ hx.ne' (by rw [← Q.eMM, ← Q'.eMM])
  subst k6
  have k7 : n = n' := mul_left_cancel₀ hx.ne' (by rw [← Q.eJ, ← Q'.eJ])
  subst k7
  have k8 : Ho = Ho' := by
    have e1 := G.en
    have e2 := G'.en
    rw [G.ex] at e1
    rw [G'.ex] at e2
    linarith
  subst k8
  have k9 : D = D' := by
    have : lm * K * D = lm * K * D' := by linear_combination Q.elm - Q'.elm
    exact mul_left_cancel₀ (mul_pos S.plm hK).ne' this
  subst k9
  have k10 : b = b' := by
    have hD : 0 < D := pc (sub_pos.mpr G.hab) (by rw [G.eD]; linarith [G.hab, G.hb])
    have : D * (b - a) = D * (b' - a) := by rw [G.eD, G'.eD]
    linarith [mul_left_cancel₀ hD.ne' this]
  exact ⟨rfl, k10, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end

/-! ## The frame -/
theorem stdli : LinearIndependent ℝ ![(![1, 0, 1, 1, 1] : E5), ![0, 0, 1, 0, 0], ![0, -1, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, -1, 0]] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_five] at hg
  have h0 : g 0 * 1 + g 1 * 0 + g 2 * 0 + g 3 * 1 + g 4 * 0 = 0 := congrFun hg 0
  have h1 : g 0 * 0 + g 1 * 0 + g 2 * (-1) + g 3 * 0 + g 4 * 0 = 0 := congrFun hg 1
  have h2 : g 0 * 1 + g 1 * 1 + g 2 * 0 + g 3 * 0 + g 4 * 0 = 0 := congrFun hg 2
  have h3 : g 0 * 1 + g 1 * 0 + g 2 * 0 + g 3 * 0 + g 4 * (-1) = 0 := congrFun hg 3
  have h4 : g 0 * 1 + g 1 * 0 + g 2 * 0 + g 3 * 0 + g 4 * 0 = 0 := congrFun hg 4
  intro i
  fin_cases i
  · show g 0 = 0; linarith
  · show g 1 = 0; linarith
  · show g 2 = 0; linarith
  · show g 3 = 0; linarith
  · show g 4 = 0; linarith

theorem ttO {v : ℕ} (h : tt v = true) : ofc 12 v = true := by
  have : v ∈ [4, 5, 9, 11, 12, 13, 14, 15, 17, 18] := by simpa [tt] using h
  fin_cases this <;> rfl

/-- **the frame**: linear change and positive factors to the standard form -/
theorem frame19 {x h : ℕ → E5} (R : Re Tab19 19 F19 x h) : ∃ (c : ℕ → ℝ) (e : E5 ≃ₗ[ℝ] E5) (h' : ℕ → E5), (∀ v, 0 < c v) ∧ St (fun v => c v • e (x v)) h' := by
  obtain ⟨p, q, r, hp, hq, hr, k1⟩ := quad R 3 8 7 0 1 13 2 12 15 11 1 rfl
  obtain ⟨p', q', r', hp', hq', hr', k2⟩ := quad R 2 8 16 10 12 14 2 13 16 11 0 rfl
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun v => [1 / q, 1, p' / q', p / q, 1, 1, 1, r / q, 1, 1, 1 / q', 1, 1, 1, 1, 1, r' / q'].getD v 1 := ⟨_, rfl⟩
  have c0 : ∀ v, 0 < c v := by
    rw [hc]
    refine fun v => getD_pos _ ?_ v
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> first | exact one_pos | positivity
  have R1 := rescale R c0
  obtain ⟨e, e0, e10, e8, e7, e16⟩ := frame (indep5 R1) stdli
  obtain ⟨h1, R2⟩ := change R1 e
  obtain ⟨y, hy⟩ : ∃ y : ℕ → E5, y = fun v => e (c v • x v) := ⟨_, rfl⟩
  rw [← hy] at R2
  have y0 : y 0 = ![1, 0, 1, 1, 1] := by rw [hy]; exact e0
  have y10 : y 10 = ![0, 0, 1, 0, 0] := by rw [hy]; exact e10
  have y8 : y 8 = ![0, -1, 0, 0, 0] := by rw [hy]; exact e8
  have y7 : y 7 = ![1, 0, 0, 0, 0] := by rw [hy]; exact e7
  have y16 : y 16 = ![0, 0, 0, -1, 0] := by rw [hy]; exact e16
  have y3 : y 3 = ![0, -1, 1, 1, 1] := by
    have k : y 3 = y 0 + y 8 - y 7 := by
      rw [hy]
      show e (c 3 • x 3) = e (c 0 • x 0) + e (c 8 • x 8) - e (c 7 • x 7)
      rw [← map_add, ← map_sub]
      congr 1
      rw [hc]
      show (p / q) • x 3 = (1 / q) • x 0 + (1 : ℝ) • x 8 - (r / q) • x 7
      rw [k1]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp; ring
    rw [k, y0, y8, y7]
    funext i; fin_cases i <;> simp
  have y2 : y 2 = ![0, -1, 1, 1, 0] := by
    have k : y 2 = y 10 + y 8 - y 16 := by
      rw [hy]
      show e (c 2 • x 2) = e (c 10 • x 10) + e (c 8 • x 8) - e (c 16 • x 16)
      rw [← map_add, ← map_sub]
      congr 1
      rw [hc]
      show (p' / q') • x 2 = (1 / q') • x 10 + (1 : ℝ) • x 8 - (r' / q') • x 16
      rw [k2]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp; ring
    rw [k, y10, y8, y16]
    funext i; fin_cases i <;> simp
  -- facet 12 is a multiple of t
  have a0 : h1 12 0 = 0 := by have k := zq R2 12 7 rfl; rw [y7, dot5] at k; simpa using k
  have a1 : h1 12 1 = 0 := by have k := zq R2 12 8 rfl; rw [y8, dot5] at k; simpa using k
  have a2 : h1 12 2 = 0 := by have k := zq R2 12 10 rfl; rw [y10, dot5] at k; simpa using k
  have a3 : h1 12 3 = 0 := by have k := zq R2 12 16 rfl; rw [y16, dot5] at k; simpa using k
  have a4 : 0 < h1 12 4 := by have k := pq R2 12 0 rfl; rw [y0, dot5, a0, a1, a2, a3] at k; simpa using k
  have tp : ∀ v, tt v = true → 0 < y v 4 := fun v hv => by
    have k := pq R2 12 v (ttO hv)
    rw [dot5, a0, a1, a2, a3] at k
    exact cpos a4 (by linarith)
  have t0 : ∀ v, inc 12 v = true → y v 4 = 0 := fun v hv => by
    have k := zq R2 12 v hv
    rw [dot5, a0, a1, a2, a3] at k
    exact R19.c0 a4 (by linarith)
  have w1 : 0 < y 1 3 - y 1 2 := by
    obtain ⟨p, q, r, hp, hq, hr, k⟩ := quad R2 1 2 10 7 8 12 2 3 16 8 0 rfl
    have g2 := congrFun k 2
    have g3 := congrFun k 3
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at g2 g3
    rw [y7, y2, y10] at g2 g3
    have g2' : (0 : ℝ) = p * y 1 2 - q * 1 + r * 1 := g2
    have g3' : (0 : ℝ) = p * y 1 3 - q * 1 + r * 0 := g3
    exact cpos hp (by linarith)
  have w6 : 0 < y 6 3 := by
    obtain ⟨p, q, r, hp, hq, hr, k⟩ := quad R2 2 10 7 6 8 12 3 16 19 8 0 rfl
    have g3 := congrFun k 3
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at g3
    rw [y7, y2, y10] at g3
    have g3' : y 6 3 = p * 1 - q * 0 + r * 0 := g3
    linarith
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ → ℝ, c' = fun v => if tt v = true then (y v 4)⁻¹ else if v = 1 then (y 1 3 - y 1 2)⁻¹ else if v = 6 then (y 6 3)⁻¹ else 1 := ⟨_, rfl⟩
  have c0' : ∀ v, 0 < c' v := by
    intro v
    rw [hc']
    show 0 < if tt v = true then (y v 4)⁻¹ else if v = 1 then (y 1 3 - y 1 2)⁻¹ else if v = 6 then (y 6 3)⁻¹ else 1
    split_ifs with g1 g2 g3
    exacts [inv_pos.mpr (tp v g1), inv_pos.mpr w1, inv_pos.mpr w6, one_pos]
  have c1 : ∀ v, tt v = false → v ≠ 1 → v ≠ 6 → c' v = 1 := by
    intro v g1 g2 g3
    rw [hc']
    simp [g1, g2, g3]
  have c11 : c' 1 = (y 1 3 - y 1 2)⁻¹ := by rw [hc']; rfl
  have c16 : c' 6 = (y 6 3)⁻¹ := by rw [hc']; rfl
  have R3 := rescale R2 c0'
  have e1 : (fun v => (c' v * c v) • e (x v)) = fun v => c' v • y v := by
    funext v; rw [hy, mul_smul]; simp only [map_smul]
  refine ⟨fun v => c' v * c v, e, h1, fun v => mul_pos (c0' v) (c0 v), ?_⟩
  rw [e1]
  have fx : ∀ v, tt v = false → v ≠ 1 → v ≠ 6 → (fun v => c' v • y v) v = y v := fun v g1 g2 g3 => by show c' v • y v = y v; rw [c1 v g1 g2 g3, one_smul]
  exact ⟨R3, (fx 7 rfl (by decide) (by decide)).trans y7, (fx 8 rfl (by decide) (by decide)).trans y8, (fx 10 rfl (by decide) (by decide)).trans y10,
    (fx 16 rfl (by decide) (by decide)).trans y16, (fx 0 rfl (by decide) (by decide)).trans y0, (fx 2 rfl (by decide) (by decide)).trans y2, (fx 3 rfl (by decide) (by decide)).trans y3,
    fun v hv => by
      show c' v * y v 4 = 1
      rw [hc']
      simp only [hv, if_true]
      exact inv_mul_cancel₀ (tp v hv).ne',
    by show c' 1 * y 1 4 = 0; rw [t0 1 rfl, mul_zero],
    by show c' 6 * y 6 4 = 0; rw [t0 6 rfl, mul_zero],
    by
      show c' 1 * y 1 3 = c' 1 * y 1 2 + 1
      rw [c11]
      have := inv_mul_cancel₀ w1.ne'
      linear_combination this,
    by show c' 6 * y 6 3 = 1; rw [c16]; exact inv_mul_cancel₀ w6.ne'⟩

/-- the uniqueness statement for vector configurations with the table R19 -/
def Unique19 : Prop := ∀ x h x' h' : ℕ → E5, Re Tab19 19 F19 x h → Re Tab19 19 F19 x' h' →
  ∃ (e : E5 ≃ₗ[ℝ] E5) (c : ℕ → ℝ), ∀ v < 19, 0 < c v ∧ x' v = c v • e (x v)

/-- **the uniqueness of the vector configuration** -/
theorem unique19 : Unique19 := by
  intro x h x' h' R R'
  obtain ⟨cf, e, kf, hc, S⟩ := frame19 R
  obtain ⟨cf', e', kf', hc', S'⟩ := frame19 R'
  obtain ⟨a, b, kk, r, Bo, ee, z, L, Ho, l, g, w, D, xo, p, c, j, du, u, Mo, m, n, yo, De, Jo, Eo, To, th, Co, ka, q, Rr, qq, rr, ZZ, G, W⟩ := geo S
  obtain ⟨a', b', kk', r', Bo', ee', z', L', Ho', l', g', w', D', xo', p', c', j', du', u', Mo', m', n', yo', De', Jo', Eo', To', th', Co', ka', q', Rr', qq', rr', ZZ', G', W'⟩ := geo S'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := rec9 G G'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := G.det G'
  have E := rows_eq S S' G W W'
  refine ⟨e.trans e'.symm, fun v => (cf' v)⁻¹ * cf v, fun v hv => ⟨mul_pos (inv_pos.mpr (hc' v)) (hc v), ?_⟩⟩
  have k1 : cf v • e (x v) = cf' v • e' (x' v) := E v hv
  have k2 : e' (x' v) = ((cf' v)⁻¹ * cf v) • e (x v) := by rw [mul_smul, k1, smul_smul, inv_mul_cancel₀ (hc' v).ne', one_smul]
  rw [LinearEquiv.trans_apply, ← map_smul, ← k2, LinearEquiv.symm_apply_apply]

end R19
end PT4
