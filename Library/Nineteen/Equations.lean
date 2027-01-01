/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false

/-!
Library.Nineteen.Equations: from the nine equations of the nineteen-vertex type to the bounded system of the longer proof in words, first part.
SOURCE: a longer proof in words that is not in this repository, "Global uniqueness", formulas (10) to (21).
HAND PROOF. `Geo` lists the parameters, the abbreviations of the source with their defining equations, the nine equations and the signs. `New` lists the quantities of (17)-(21). Each identity is a
polynomial identity modulo the defining equations: multiply by the (positive) denominators and take the stated linear combination of the equations.
FIDELITY. Conditional on `Geo`; that a configuration with the table R19 gives `Geo` is `geo` in Library.Nineteen.Coordinates.
-/

namespace PT4
namespace R19

/-- the geometric quantities, their defining relations, the nine equations and the signs -/
structure Geo (a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co : ℝ) : Prop where
  ha : 0 < a
  hab : a < b
  hb : b < 1
  hk : 0 < k
  hr : 0 < r
  hB : 0 < Bo
  he : 0 < e
  hz : 0 < z
  hL : 0 < L
  hH : 0 < Ho
  hl : 0 < l
  hg : 1 < g
  hp : 0 < p
  hn : 0 < n
  hT : 0 < To
  hJ0 : 0 < Jo
  hJ : Jo < De
  hEJ : De * j * (Ho + p) < Jo * Eo
  haz : 1 < a * z
  hau : 1 < a * u
  el : l = L * Bo - 1
  eg : g = r * L
  ew : w * (L * Bo) = l
  eD : D * (b - a) = 1 - a
  ex : xo = z + k * e
  ep : p = xo + e - 1
  ec : c = L * Ho - g * xo - l
  ej : j * (Bo + e) = e
  ed : du = j * D
  eu : u = xo - j * (xo - 1 + D)
  eM : Mo * (r * k) = (a * k + 1) * (1 + r) - b * (r * k)
  em : m * k = r * k + 1 + r
  en : n = Ho + e - m * xo
  ey : yo * p = Ho + 1
  eDe : De * (1 + r) = r * k * e
  eJ : Jo = j * (Ho - Bo)
  eE : Eo = (k + 1) * e
  eT : To = (1 - b) * (e - 1) - (b - a) * xo
  eth : th * (b * (z + l)) = l * (a * z - 1)
  eC : Co = (a * k + 1) * e
  h1 : Mo * (Ho - Bo) = a * xo + Bo + e - 1
  h2 : (1 + Mo) * Bo = 1 + b * l + (b - a) * z
  h3 : c * (D - 1 - k * (1 + Bo)) = (g - 1) * (z + k)
  h4 : (g - (1 - a) * w) * n = c * (1 + m)
  h5 : c * (D * yo - (D - 1) * m) = (g - 1) * n
  h6 : Bo * (a * k * Ho - a * z + 1) - (1 - a) * Ho + D * (yo * (a * z - 1) - a * Ho) = 0
  h7 : du * (L * yo - g) * (b * (z + l)) = l * (a * u - 1) * Co
  h8 : (g * (e - 1) - c) * (b * (z + l)) = l * (a * z - 1) * To
  h9 : (Jo * Eo - De * j * (Ho + p)) * (Co - To) = (De - Jo) * Eo * To

/-- the new quantities -/
structure New (a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co : ℝ)
    (x I v A J f B s d y M H K mu R os tH eta E P Um Lam lm JH D0 Z Th F h t N U h0 : ℝ) : Prop where
  ea : A = 1 - a
  ex : x * (g - 1) = 1
  eh : h = 1 + m
  es : s = A * w
  eI : I * s = x * (g - h)
  eJ : J = x * n
  eH : H = x * h
  eMM : M = x * m
  ey : y = r * x
  ed : d * L = 1
  ev : v * m = r
  eK : K * (k + 1) = 1
  emu : mu * h = 1
  eR : R * h = r
  eB : B * Bo = 1
  eos : os = 1 - s
  etH : tH = 1 + x * os
  eeta : eta * tH = s * (1 + os * I)
  eE : E = e - 1
  eP : P * D = p
  eF : F = E - P
  ef : f * E = F
  elm : lm * (K * D) = 1
  eLam : lm = B * Lam
  eJH : JH * H = J
  eU : U = K * p * B
  eUm : Um * mu = U
  eZ : Z = K * z * B
  eD0 : D0 = Bo + e - K * (p + Ho)
  eTh : Th * w = th
  et : t * h = g - s
  eN : N = x * c
  eh0 : h0 = a + A * K

section
variable {a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co : ℝ}
variable {x I v A J f B s d y M H K mu R os tH eta E P Um Lam lm JH D0 Z Th F h t N U h0 : ℝ}
variable (G : Geo a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co)
variable (Q : New a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co x I v A J f B s d y M H K mu R os tH eta E P Um Lam lm JH D0 Z Th F h t N U h0)
include G Q

/-- signs that follow from the definitions -/
theorem pos1 : 0 < A ∧ A < 1 ∧ 0 < x ∧ 0 < w ∧ w < 1 ∧ 0 < s ∧ s < 1 ∧ 0 < m ∧ 0 < h ∧ 0 < D ∧ 1 < D ∧ 0 < d ∧ 0 < y ∧ 0 < M ∧ 0 < H ∧ 0 < K ∧ K < 1 ∧ 0 < mu ∧ 0 < R ∧ 0 < v ∧ 0 < B ∧ 0 < os ∧ 1 < tH := by
  have hA : 0 < A := by rw [Q.ea]; linarith [G.hab, G.hb]
  have hA1 : A < 1 := by rw [Q.ea]; linarith [G.ha]
  have hx : 0 < x := by
    have := G.hg; by_contra h0; nlinarith [Q.ex]
  have hLB := mul_pos G.hL G.hB
  have hw : 0 < w := by have := G.ew; have := G.hl; by_contra h0; nlinarith
  have hw1 : w < 1 := by have := G.ew; have := G.el; by_contra h0; nlinarith
  have hs : 0 < s := by rw [Q.es]; exact mul_pos hA hw
  have hs1 : s < 1 := by rw [Q.es]; nlinarith
  have hm : 0 < m := by have := G.em; have := mul_pos G.hr G.hk; have := G.hk; have := G.hr; by_contra h0; nlinarith
  have hh : 0 < h := by rw [Q.eh]; linarith
  have hba : 0 < b - a := by linarith [G.hab]
  have hD1 : 1 < D := by have := G.eD; have := G.hb; by_contra h0; nlinarith
  have hD : 0 < D := by linarith
  have hd : 0 < d := by have := Q.ed; have := G.hL; by_contra h0; nlinarith
  have hy : 0 < y := by rw [Q.ey]; exact mul_pos G.hr hx
  have hM : 0 < M := by rw [Q.eMM]; exact mul_pos hx hm
  have hH : 0 < H := by rw [Q.eH]; exact mul_pos hx hh
  have hK : 0 < K := by have := Q.eK; have := G.hk; by_contra h0; nlinarith
  have hK1 : K < 1 := by have := Q.eK; have := G.hk; nlinarith
  have hmu : 0 < mu := by have := Q.emu; by_contra h0; nlinarith
  have hR : 0 < R := by have := Q.eR; have := G.hr; by_contra h0; nlinarith
  have hv : 0 < v := by have := Q.ev; have := G.hr; by_contra h0; nlinarith
  have hB : 0 < B := by have := Q.eB; have := G.hB; by_contra h0; nlinarith
  have hos : 0 < os := by rw [Q.eos]; linarith
  have htH : 1 < tH := by rw [Q.etH]; linarith [mul_pos hx hos]
  exact ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, hD, hD1, hd, hy, hM, hH, hK, hK1, hmu, hR, hv, hB, hos, htH⟩

theorem r_gx : g * x = 1 + x := by linarith [Q.ex]
theorem r_dg : d * g = r := by rw [G.eg]; linear_combination r * Q.ed
theorem r_d : d * (1 + x) = y := by rw [← r_gx G Q, Q.ey]; linear_combination x * r_dg G Q
theorem r_M : M + s * I = 1 := by rw [Q.eMM]; linear_combination Q.eI + Q.ex - x * Q.eh
theorem r_y : y = v * M := by rw [Q.ey, Q.eMM]; linear_combination -x * Q.ev
theorem r_H : H = x + M := by rw [Q.eH, Q.eMM, Q.eh]; ring
theorem r_hK : h * K = m - r := by
  have : k * (h * K - (m - r)) = 0 := by rw [Q.eh]; linear_combination K * G.em + (1 + r) * Q.eK - G.em
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left G.hk.ne')
theorem r_eta : eta * tH = h - m * tH := by linear_combination Q.eeta - Q.eh + m * Q.etH - os * Q.eMM + os * r_M G Q + Q.eos
theorem r_tHx : tH = x * (g - s) := by linear_combination Q.etH + x * Q.eos - Q.ex
theorem r_tHt : tH = t * H := by linear_combination r_tHx G Q - x * Q.et - t * Q.eH
theorem r_E4 : c * h = (g - s) * n := by linear_combination -G.h4 + c * Q.eh + n * Q.es + n * w * Q.ea
theorem r_w : w + d * B = 1 := by linear_combination d * B * G.ew + d * B * G.el - (w - 1) * (B * Bo * Q.ed + Q.eB)
theorem r_ba : b - a = A * lm * K := by linear_combination -(b - a) * Q.elm + lm * K * G.eD - lm * K * Q.ea

theorem r_E5 : D * (yo - m) = eta := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, hD, hD1, hd, hy, hM, hH, hK, hK1, hmu, hR, hv, hB, hos, htH⟩ := pos1 G Q
  have e : (n * tH) * (D * (yo - m) - eta) = 0 := by
    linear_combination x * h * G.h5 + (D * yo - (D - 1) * m) * (n * r_tHx G Q - x * r_E4 G Q) + n * h * Q.ex - n * r_eta G Q
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_pos G.hn (by linarith)).ne')
theorem r_n : n = h * E + eta * P := by
  linear_combination G.en + P * r_E5 G Q - (yo - m) * Q.eP - G.ey + m * G.ep - E * Q.eh - (1 + m) * Q.eE
theorem r_J : J = H * E + x * eta * P := by linear_combination Q.eJ + x * r_n G Q - E * Q.eH
theorem r_P : P = E * (1 - f) := by linear_combination Q.ef + Q.eF

theorem r_1 : Ho - Bo = r * xo + d * (c - 1) := by linear_combination -d * G.ec - Ho * Q.ed + xo * r_dg G Q + d * G.el + Bo * Q.ed
theorem r_2 : Ho + p = h * xo + n - 1 := by linear_combination G.ep - G.en - xo * Q.eh
theorem r_3 : Eo * r = h * De := by
  have e : (k * (1 + r)) * (Eo * r - h * De) = 0 := by
    linear_combination k * (1 + r) * r * G.eE - h * k * G.eDe - r * k * e * (k * Q.eh + G.em)
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_pos G.hk (by linarith [G.hr])).ne')
theorem r_T : To = A * F := by
  linear_combination G.eT - (1 - b) * Q.eE + (b - a) * G.ep - (b - a) * Q.eE + (b - a) * Q.eP - P * G.eD - A * Q.eF - (E - P) * Q.ea
theorem r_Co : Co * K = e * h0 := by linear_combination K * G.eC + a * e * Q.eK - e * Q.eh0 - e * K * Q.ea
theorem r_9 : j * Co * (g - h - s * n) = g * To * (Eo - j * (Ho + p)) := by
  have i1 : g * ((Ho - Bo) * h - r * (Ho + p)) = r * (g - h - s * n) := by
    linear_combination g * h * r_1 G Q - g * r * r_2 G Q + h * (c - 1) * r_dg G Q + r * r_E4 G Q
  have k1 : r * (g * ((Ho - Bo) * Eo - De * (Ho + p)) - De * (g - h - s * n)) = 0 := by
    linear_combination g * (Ho - Bo) * r_3 G Q + De * i1
  have k1 := (mul_eq_zero.mp k1).resolve_left G.hr.ne'
  have k2 : j * Co * ((Ho - Bo) * Eo - De * (Ho + p)) = De * To * (Eo - j * (Ho + p)) := by linear_combination G.h9 - Eo * Co * G.eJ
  have k3 : De * (j * Co * (g - h - s * n) - g * To * (Eo - j * (Ho + p))) = 0 := by linear_combination -j * Co * k1 + g * k2
  exact sub_eq_zero.mp ((mul_eq_zero.mp k3).resolve_left (G.hJ0.trans G.hJ).ne')
theorem r_jD0 : j * D0 = K * (Eo - j * (Ho + p)) := by linear_combination j * Q.eD0 + G.ej - K * G.eE - e * Q.eK

/-- (10) and I > J -/
theorem r_10 : (I - J) * (w * e * h0) = (1 + x) * D0 * F ∧ 0 < D0 ∧ 0 < I - J ∧ 0 < F ∧ 0 < h0 ∧ 0 < j := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, hD, hD1, hd, hy, hM, hH, hK, hK1, hmu, hR, hv, hB, hos, htH⟩ := pos1 G Q
  have hj : 0 < j := by have := G.ej; have := G.he; have := add_pos G.hB G.he; by_contra h0; nlinarith
  have hHp := add_pos G.hH G.hp
  have q1 : 0 < Eo - j * (Ho + p) := by
    have a1 := G.hEJ
    have a2 := mul_lt_mul_of_pos_right G.hJ (mul_pos hj hHp)
    have a3 : 0 < Jo * (Eo - j * (Ho + p)) := by nlinarith
    exact (mul_pos_iff_of_pos_left G.hJ0).mp a3
  have hD0 : 0 < D0 := (mul_pos_iff_of_pos_left hj).mp (by rw [r_jD0 G Q]; exact mul_pos hK q1)
  have hF : 0 < F := (mul_pos_iff_of_pos_left hA).mp (by rw [← r_T G Q]; exact G.hT)
  have hh0 : 0 < h0 := by rw [Q.eh0]; exact add_pos G.ha (mul_pos hA hK)
  have q2 : (j * A) * ((I - J) * (w * e * h0) - (1 + x) * D0 * F) = 0 := by
    have q3 : (I - J) * s = x * (g - h - s * n) := by linear_combination Q.eI - s * Q.eJ
    linear_combination -j * e * h0 * (I - J) * Q.es + j * e * h0 * q3 - j * x * (g - h - s * n) * r_Co G Q + x * K * r_9 G Q
      - x * g * To * r_jD0 G Q + j * D0 * x * g * r_T G Q + j * D0 * A * F * r_gx G Q
  have q2 := sub_eq_zero.mp ((mul_eq_zero.mp q2).resolve_left (mul_pos hj hA).ne')
  refine ⟨q2, hD0, ?_, hF, hh0, hj⟩
  exact (mul_pos_iff_of_pos_right (mul_pos (mul_pos hw G.he) hh0)).mp (by rw [q2]; exact mul_pos (mul_pos (by linarith) hD0) hF)

theorem r_JHh : JH * h = n := by
  obtain ⟨hA, hA1, hx, _⟩ := pos1 G Q
  have : x * (JH * h - n) = 0 := by linear_combination Q.eJH + Q.eJ - JH * Q.eH
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx.ne')
theorem r_D0 : D0 = K + d + (1 + d * s) * JH := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, _⟩ := pos1 G Q
  have a1 : D0 = n * (1 - K) + K - d * (c - 1) := by linear_combination Q.eD0 - G.en - r_1 G Q - K * r_2 G Q - xo * r_hK G Q
  have : h * (D0 - (K + d + (1 + d * s) * JH)) = 0 := by
    linear_combination h * a1 - (1 + d * s) * r_JHh G Q - n * r_hK G Q - d * r_E4 G Q + n * Q.eh - n * r_dg G Q
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hh.ne')
theorem r_muH : mu * H = x := by linear_combination mu * Q.eH + x * Q.emu
theorem r_JH2 : JH = E + mu * eta * P := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, hD, hD1, hd, hy, hM, hH, _⟩ := pos1 G Q
  have : H * (JH - (E + mu * eta * P)) = 0 := by linear_combination Q.eJH + r_J G Q - eta * P * r_muH G Q
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hH.ne')
theorem r_Umh : Um = U * h := by linear_combination h * Q.eUm - Um * Q.emu
theorem r_Um : Um + B * (d * (1 + s * JH) + eta * (K + mu) * P) = 1 + B := by
  have q : K * p * h = Bo + e + K - D0 - eta * K * P := by
    linear_combination Q.eD0 + K * G.ey + K * p * Q.eh - K * P * r_E5 G Q + K * (yo - m) * Q.eP
  linear_combination r_Umh G Q + h * Q.eU + B * q + Q.eB - B * r_D0 G Q - B * r_JH2 G Q - B * Q.eE
theorem r_LamU : Lam * U = P := by linear_combination Lam * Q.eU - Lam * K * B * Q.eP - K * P * D * Q.eLam + P * Q.elm
theorem r_Pmu2 : x * (P * h) * (1 + mu * eta * (1 - f)) = J * (1 - f) := by
  linear_combination -(P * (1 + mu * eta * (1 - f))) * Q.eH + P * eta * (1 - f) * r_muH G Q - (1 - f) * r_J G Q + H * r_P G Q
theorem r_Z : Z + e * B = mu * Um + K * B := by linear_combination Q.eZ - Q.eUm - Q.eU - K * B * G.ep - K * B * G.ex - B * e * Q.eK

theorem r_Mo : (1 + Mo) * r = a + m - (b - a) * r := by
  have : k * ((1 + Mo) * r - (a + m - (b - a) * r)) = 0 := by linear_combination G.eM - G.em
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left G.hk.ne')
/-- (11) -/
theorem r_11 : w * I + x * d * B + lm * (y * (Z + K) + (1 + x) * w * K) = w := by
  obtain ⟨hA, _⟩ := pos1 G Q
  have s1 : x * (a + m) - (b - a) * y = B * y * (1 + b * l + (b - a) * z) := by
    linear_combination -x * r_Mo G Q + B * r * x * G.h2 - (1 + Mo) * r * x * Q.eB - ((b - a) + B * (1 + b * l + (b - a) * z)) * Q.ey
  have s2 : d * B * l = w := by linear_combination -(d * B) * G.ew + w * (B * Bo * Q.ed + Q.eB)
  have t1 : x * m = 1 - s * I := by linear_combination r_M G Q - Q.eMM
  have t2 : y * B * l = (1 + x) * w := by linear_combination (1 + x) * s2 - B * l * r_d G Q
  have t3 : B * y = (1 + x) * (1 - w) := by linear_combination -B * r_d G Q + (1 + x) * r_w G Q
  have : A * (w * I + x * d * B + lm * (y * (Z + K) + (1 + x) * w * K) - w) = 0 := by
    linear_combination -s1 + t1 - t3 - b * t2 - I * Q.es + x * Q.ea - y * r_ba G Q - B * y * z * r_ba G Q + A * lm * y * Q.eZ - (1 + x) * w * (r_ba G Q + Q.ea) + A * x * r_w G Q
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hA.ne')
theorem r_a1 : M - a = A * (y * B + lm * (y * (Z + K) + (1 + x) * w * K)) := by
  linear_combination r_M G Q - I * Q.es - Q.ea - A * r_11 G Q - A * r_w G Q + A * B * r_d G Q
/-- (3) in the new variables -/
theorem r_3N : N * (1 - lm - (1 - K) * Lam) = P - lm * E := by
  have s0 : N * (D - 1 - k * (1 + Bo)) = p - (k + 1) * E := by
    linear_combination x * G.h3 + (D - 1 - k * (1 + Bo)) * Q.eN + (z + k) * Q.ex - G.ep - G.ex + (k + 1) * Q.eE
  linear_combination lm * K * s0 + N * (-Q.elm + lm * Q.eK + lm * Bo * Q.eK + (1 - K) * (Bo * Q.eLam + Lam * Q.eB)) - lm * E * Q.eK - lm * K * Q.eP + P * Q.elm

theorem r_gE : g * E - c = Th * s * F := by
  have hbz : 0 < b * (z + l) := mul_pos (G.ha.trans G.hab) (add_pos G.hz G.hl)
  have : (b * (z + l)) * (g * E - c - Th * s * F) = 0 := by
    linear_combination G.h8 + b * (z + l) * g * Q.eE - To * G.eth + b * (z + l) * th * r_T G Q - b * (z + l) * A * F * Q.eTh - b * (z + l) * Th * F * Q.es
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hbz.ne')
theorem r_Nt : N = t * J := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, _⟩ := pos1 G Q
  have : h * (N - t * J) = 0 := by linear_combination h * Q.eN + x * r_E4 G Q - h * t * Q.eJ - x * n * Q.et
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hh.ne')
theorem r_xte : x * t * eta = 1 - t * M := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, _⟩ := pos1 G Q
  have : h * (x * t * eta - (1 - t * M)) = 0 := by
    linear_combination r_eta G Q - (eta + m) * r_tHt G Q - (eta + m) * t * Q.eH + h * t * Q.eMM
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hh.ne')
theorem r_1t : (1 - t) * H = s * (x - I) := by linear_combination r_tHt G Q - Q.etH - x * Q.eos + r_H G Q + r_M G Q
/-- (13) -/
theorem r_13 : (Th - 1) * F * H = (x - I) * P := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, _⟩ := pos1 G Q
  have q : x * ((Th - 1) * s * F - (1 - t) * P) = 0 := by
    linear_combination -x * r_gE G Q + E * r_gx G Q + Q.eN - r_Nt G Q - t * r_J G Q + E * r_tHt G Q - P * r_xte G Q - x * s * Q.eF - E * Q.etH - E * x * Q.eos
      + P * (-t * r_H G Q - r_tHt G Q + Q.etH + x * Q.eos)
  have q := (mul_eq_zero.mp q).resolve_left hx.ne'
  have : s * ((Th - 1) * F * H - (x - I) * P) = 0 := by linear_combination H * q + P * r_1t G Q
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hs.ne')
theorem r_NJ : N = J - s * (x - I) * JH := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, hD, hD1, hd, hy, hM, hH, _⟩ := pos1 G Q
  have : H * (N - (J - s * (x - I) * JH)) = 0 := by linear_combination H * r_Nt G Q - J * r_1t G Q + s * (x - I) * Q.eJH
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hH.ne')
/-- (14) -/
theorem r_18 {PH : ℝ} (hPH : PH * H = P) :
    x * ((x - I) * (1 + s * JH) + (1 + w) * (I - J) + K * lm * y * (1 + s * (F + (x - I) * PH))) = (1 + x) * y * P := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, hD, hD1, hd, hy, hM, hH, _⟩ := pos1 G Q
  have q3 : Th * F = F + (x - I) * PH := by
    have : H * (Th * F - (F + (x - I) * PH)) = 0 := by linear_combination r_13 G Q - (x - I) * hPH
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hH.ne')
  have q1 := r_NJ G Q
  have q2 : (1 + x) * E - N = x * s * (F + (x - I) * PH) := by linear_combination x * r_gE G Q - E * r_gx G Q - Q.eN + x * s * q3
  have q4 : (1 + Mo) * y = (1 + x) - A * (w * I + x + lm * K * y) := by
    linear_combination (1 + Mo) * Q.ey + x * r_Mo G Q + (b - a) * Q.ey - Q.eMM + r_M G Q + x * Q.ea - y * r_ba G Q - I * Q.es
  have q50 : (1 + Mo) * d * (c - 1) = n - 1 + (b - a) * r * xo := by linear_combination G.h1 - (1 + Mo) * r_1 G Q - xo * r_Mo G Q - G.en
  have q5 : (1 + Mo) * d * (N - x) = J - x + (b - a) * y * xo := by linear_combination x * q50 + (1 + Mo) * d * Q.eN - Q.eJ - (b - a) * xo * Q.ey
  have q6 : (b - a) * xo = A * (P - lm * K * E) := by
    linear_combination (b - a) * (Q.eE - G.ep) - (b - a) * Q.eP + P * G.eD - P * Q.ea - E * r_ba G Q
  have q7 : (1 + x) * w * (x - I) * JH + (w * I + x + lm * K * y) * (N - x) + (1 + x) * y * (P - lm * K * E) = 0 := by
    have : A * ((1 + x) * w * (x - I) * JH + (w * I + x + lm * K * y) * (N - x) + (1 + x) * y * (P - lm * K * E)) = 0 := by
      linear_combination (N - x) * q4 + (1 + Mo) * (N - x) * r_d G Q - (1 + x) * q5 + (1 + x) * q1 - (1 + x) * y * q6 - (1 + x) * (x - I) * JH * Q.es
    exact (mul_eq_zero.mp this).resolve_left hA.ne'
  linear_combination -q7 - lm * K * y * q2 + (w * I + x) * q1 + (x - I) * w * Q.eJH - (x - I) * w * JH * (r_M G Q + r_H G Q)

/-! ### The two evaluations at vertex 4 -/
theorem i_j : j * (1 + e * B) = e * B := by linear_combination B * G.ej - j * Q.eB
theorem i_xo : xo = D * P - E := by linear_combination -G.ep - Q.eP + Q.eE
theorem i_u : (1 + e * B) * (a * u - 1) = a * D * (P - e * B) - (1 + a * E + A * e * B) := by
  linear_combination a * (1 + e * B) * G.eu - a * (xo - 1 + D) * i_j G Q + a * i_xo G Q + e * B * Q.ea
theorem i_h : (1 + e * B) * (Ho - Jo - du * yo) = D * yo * (P - e * B) + E := by
  linear_combination -(1 + e * B) * G.eJ - (1 + e * B) * yo * G.ed - (Ho - Bo + D * yo) * i_j G Q + e * Q.eB - G.ey - yo * Q.eP - Q.eE
theorem i_z : a * z - 1 = a * D * P - (a * e * (k + 1) + A) := by linear_combination -a * G.ex + a * i_xo G Q - a * Q.eE + Q.ea
theorem i_Ho : Ho = D * yo * P - 1 := by linear_combination -G.ey - yo * Q.eP
theorem i_6 : (a * z - 1) * (Ho - Jo - du * yo) = (a * u - 1) * Ho := by
  linear_combination -(a * z - 1) * G.eJ - (a * z - 1) * yo * G.ed - a * Ho * G.eu + (-a * Ho + a * j * Ho) * G.ex + a * k * Ho * G.ej - j * G.h6
theorem i_XD : D * (P - e * B) * ((a * e * (k + 1) + A) * yo - a) = Ho * (1 + a * E + A * e * B) + (a * z - 1) * E := by
  linear_combination -(1 + e * B) * i_6 G Q + (a * z - 1) * i_h G Q - Ho * i_u G Q + D * yo * (P - e * B) * i_z G Q - a * D * (P - e * B) * i_Ho G Q
theorem i_X16 : ((a * e * (k + 1) + A) * yo - a) * (D * yo * (P - e * B) + E) = Ho * (yo * (1 + a * E + A * e * B) + a * E) := by
  linear_combination yo * i_XD G Q + yo * E * i_z G Q - a * E * i_Ho G Q
theorem i_7 : du * (L * yo - g) * Ho = th * Co * (Ho - Jo - du * yo) := by
  have hbz : 0 < b * (z + l) := mul_pos (G.ha.trans G.hab) (add_pos G.hz G.hl)
  have : (b * (z + l)) * (du * (L * yo - g) * Ho - th * Co * (Ho - Jo - du * yo)) = 0 := by
    linear_combination Ho * G.h7 - l * Co * i_6 G Q - Co * (Ho - Jo - du * yo) * G.eth
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hbz.ne')
theorem i_7b : B * D * K * (L * yo - g) * Ho = th * h0 * (D * yo * (P - e * B) + E) := by
  have : e * (B * D * K * (L * yo - g) * Ho - th * h0 * (D * yo * (P - e * B) + E)) = 0 := by
    linear_combination K * (1 + e * B) * i_7 G Q - K * (L * yo - g) * Ho * ((1 + e * B) * G.ed + D * i_j G Q) + th * (1 + e * B) * (Ho - Jo - du * yo) * r_Co G Q + th * e * h0 * i_h G Q
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left G.he.ne')
theorem i_ym : yo - m = eta * lm * K := by linear_combination -(yo - m) * Q.elm + lm * K * r_E5 G Q
theorem i_yr : mu * (yo - r) = K * (1 + eta * mu * lm) := by linear_combination mu * i_ym G Q - mu * r_hK G Q + K * Q.emu
theorem i_16 : B * D * K * L * (yo - r) * ((a * e * (k + 1) + A) * yo - a) = th * h0 * (yo * (1 + a * E + A * e * B) + a * E) := by
  have : Ho * (B * D * K * L * (yo - r) * ((a * e * (k + 1) + A) * yo - a) - th * h0 * (yo * (1 + a * E + A * e * B) + a * E)) = 0 := by
    linear_combination ((a * e * (k + 1) + A) * yo - a) * i_7b G Q + th * h0 * i_X16 G Q + B * D * K * Ho * ((a * e * (k + 1) + A) * yo - a) * G.eg
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left G.hH.ne')
theorem i_KR : K + R + mu = 1 := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, _⟩ := pos1 G Q
  have : h * (K + R + mu - 1) = 0 := by linear_combination r_hK G Q + Q.eR + Q.emu - Q.eh
  linarith [(mul_eq_zero.mp this).resolve_left hh.ne']
theorem i_Y : mu * yo = K + R + mu * eta * lm * K := by
  linear_combination mu * i_ym G Q - mu * Q.eh + Q.emu - i_KR G Q

/-- (16), with Y = mu yo and T0 Y h0 = Y (h0 + a E) - a K mu -/
theorem r_16 {T0 : ℝ} (hT0 : T0 * (mu * yo * h0) = mu * yo * (h0 + a * E) - a * K * mu) :
    Th * w * d * Lam * mu * (mu * yo * (1 + a * E + A * e * B) + a * mu * E) = (1 + eta * mu * lm) * T0 * (mu * yo) := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, hD, hD1, hd, hy, hM, hH, hK, _⟩ := pos1 G Q
  obtain ⟨_, _, _, _, hh0, _⟩ := r_10 G Q
  have q1 : K * mu * ((a * e * (k + 1) + A) * yo - a) = T0 * (mu * yo * h0) := by
    linear_combination -hT0 + mu * yo * a * e * Q.eK - mu * yo * Q.eh0 - mu * yo * a * Q.eE
  have q2 : Lam * d * (B * D * K * L) = 1 := by linear_combination -K * D * (L * d) * Q.eLam + Q.elm + lm * K * D * Q.ed
  have : (K * h0) * (Th * w * d * Lam * mu * (mu * yo * (1 + a * E + A * e * B) + a * mu * E) - (1 + eta * mu * lm) * T0 * (mu * yo)) = 0 := by
    linear_combination K * h0 * d * Lam * mu * (mu * yo * (1 + a * E + A * e * B) + a * mu * E) * Q.eTh - Lam * d * K * mu ^ 2 * i_16 G Q
      + K * mu ^ 2 * (yo - r) * ((a * e * (k + 1) + A) * yo - a) * q2 + K * mu * ((a * e * (k + 1) + A) * yo - a) * i_yr G Q + K * (1 + eta * mu * lm) * q1
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_pos hK hh0).ne')
/-- (15) -/
theorem r_15 {T0 : ℝ} (hT0 : T0 * (mu * yo * h0) = mu * yo * (h0 + a * E) - a * K * mu) :
    (P - e * B) * (T0 * (mu * yo * h0)) = K * ((mu * yo * P - mu * lm * K) * (1 + a * E + A * e * B) + mu * Lam * (a * Z - K * B) * E) := by
  obtain ⟨hA, hA1, hx, hw, hw1, hs, hs1, hm, hh, hD, _⟩ := pos1 G Q
  have q1 : K * mu * ((a * e * (k + 1) + A) * yo - a) = T0 * (mu * yo * h0) := by
    linear_combination -hT0 + mu * yo * a * e * Q.eK - mu * yo * Q.eh0 - mu * yo * a * Q.eE
  have : D * ((P - e * B) * (T0 * (mu * yo * h0)) - K * ((mu * yo * P - mu * lm * K) * (1 + a * E + A * e * B) + mu * Lam * (a * Z - K * B) * E)) = 0 := by
    linear_combination -D * (P - e * B) * q1 + K * mu * i_XD G Q + K * mu * (1 + a * E + A * e * B) * i_Ho G Q + K * mu * (1 + a * E + A * e * B) * Q.elm
      - K * mu * (a * z - 1) * E * Q.elm - K * mu * D * Lam * a * E * Q.eZ + K * mu * D * K * (a * z - 1) * E * Q.eLam
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hD.ne')
/-- Theta = (a Z - K B) / (b B (d Z + w K)) -/
theorem r_Th : Th * b * B * (d * Z + w * K) = a * Z - K * B := by
  obtain ⟨hA, hA1, hx, hw, _⟩ := pos1 G Q
  have s2 : d * B * l = w := by linear_combination -(d * B) * G.ew + w * (B * Bo * Q.ed + Q.eB)
  have : w * (Th * b * B * (d * Z + w * K) - (a * Z - K * B)) = 0 := by
    linear_combination d * B * K * B * (G.eth + b * (z + l) * Q.eTh) + w * (Th * b * B * d - a) * Q.eZ - (w * Th * b * B * K - K * B * (a * z - 1)) * s2
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw.ne')
end

end R19
end PT4
