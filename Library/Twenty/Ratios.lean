/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Twenty.Ratios: the scalar part of the uniqueness of the type R20.
SOURCE: a longer proof in words that is not in this repository, sections "Coefficient equations" (8) to (10) and "Four ratios and exclusion".
HAND PROOF. (a) `key`: the coefficient equations of the vertex V give m = - n r2 r1, n r2 (x2 - 1 + r0 r1) = 1, r2 + t3 = (t0 - 1)(x2 - 1) r2 and
z0 y1 = n (z3 x2 + t3 (x2 - 1)). (b) `twelve`: put a = r3 t3 / t0, b = r0 t0 / t1, c = r1 t1 / t2, f = r2 t2 / t3. Then x0 = t0 (1 + a), and so on.
(a) gives t0 f F = t2 b E with F = 1 + c + b c (1 + a), E = 1 + a + a f (1 + c), and then 1 + f + f c = b c (1 + a + a f).
(c) `ones`: with w0 = 1 + a + a f the last equation is w3 = b c w0. The product over the four indices gives (a b c f)^2 = 1, so a b c f = 1.
Then f^2 - 1 = f c (b - f). If f > 1 then b > f > 1, and the opposite equation b^2 - 1 = b a (f - b) gives f > b: a contradiction.
So no ratio is greater than 1, and the product is 1: all are 1. (d) `scal`: then t = 2, x = 4, r = 1, z = 1/2, d = 7/2, n = 1/4, m = -1/4 at each index.
FIDELITY. Statements on real numbers only.
-/

namespace PT4
namespace R20

theorem key {t0 t1 t2 t3 x0 x1 x2 x3 z0 z1 z3 r0 r1 r2 d1 d3 y1 m n : ℝ} (hx0 : 0 < x0) (hz1 : 0 < z1) (hn : 0 < n)
    (e1 : x1 = r0 * t0 + t1) (e2 : x2 = r1 * t1 + t2) (e3 : x3 = r2 * t2 + t3) (d1' : d1 = z1 + r0 + t1) (d3' : d3 = z3 + r2 + t3)
    (h6 : r1 * z1 * x0 = t2 * x0 - x0 - t2)
    (v15 : n * x3 = 1 + m * (d1 - z1) + n * (d3 - z3)) (v8 : n * x3 = m * x1 + t0) (v17 : n * x3 = m * t1 + n * (d3 * x2) - z0 * y1)
    (v9 : n * x3 = m * (d1 * x0) + n * t3 + x0) :
    m = -(n * r2 * r1) ∧ n * (r2 * (x2 - 1 + r0 * r1)) = 1 ∧ r2 + t3 = (t0 - 1) * (x2 - 1) * r2 ∧ z0 * y1 = n * (z3 * x2 + t3 * (x2 - 1)) := by
  subst e1 d1' d3'
  have s1 : 1 + m * (r0 + t1) = n * r2 * (t2 - 1) := by linear_combination -v15 + n * e3
  have s2 : n * r2 * t2 = x0 * (1 + m * (z1 + r0 + t1)) := by linear_combination v9 - n * e3
  have hm : m = -(n * r2 * r1) := by
    have h : (m + n * r2 * r1) * (z1 * x0) = 0 := by linear_combination -x0 * s1 - s2 + n * r2 * h6
    have := (mul_eq_zero.mp h).resolve_right (mul_pos hz1 hx0).ne'
    linarith
  have s4 : n * (r2 * (x2 - 1 + r0 * r1)) = 1 := by rw [hm] at s1; linear_combination n * r2 * e2 - s1
  refine ⟨hm, s4, ?_, ?_⟩
  · refine mul_left_cancel₀ hn.ne' ?_
    have h : n * (r2 + t3) = (t0 - 1) * (1 + m * r0) := by linear_combination v8 - v15
    rw [h, hm]
    linear_combination (-(t0 - 1)) * s4
  · rw [hm] at v17
    linear_combination v17 - n * e3 + n * r2 * e2

theorem twelve {a b c f t0 t1 t2 t3 z0 z1 z3 r0 r1 r2 r3 y1 n : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (h0 : 0 < t0) (h1 : 0 < t1) (h2 : 0 < t2) (h3 : 0 < t3)
    (ea : r3 * t3 = a * t0) (eb : r0 * t0 = b * t1) (ec : r1 * t1 = c * t2) (ef : r2 * t2 = f * t3)
    (k0 : r2 + t3 = (t0 - 1) * (t2 * (1 + c) - 1) * r2) (k2 : r0 + t1 = (t2 - 1) * (t0 * (1 + a) - 1) * r0)
    (g0 : r0 * r3 * (t3 * (1 + f)) * z0 = t0) (g1 : r1 * r0 * (t0 * (1 + a)) * z1 = t1) (g3 : r3 * r2 * (t2 * (1 + c)) * z3 = t3)
    (hn : n * (r2 * (t2 * (1 + c) - 1 + r0 * r1)) = 1) (hy : y1 = t1 + z1 * (t2 * (1 + c)))
    (h10 : z0 * y1 = n * (z3 * (t2 * (1 + c)) + t3 * (t2 * (1 + c) - 1))) :
    1 + f + f * c = b * c * (1 + a + a * f) ∧ t0 * f * (1 + c + b * c * (1 + a)) = t2 * b * (1 + a + a * f * (1 + c)) := by
  have P0 : f * t0 * (t2 * (1 + c) - 1) = t2 * (f * (1 + c) + 1) := by
    refine mul_left_cancel₀ h3.ne' ?_
    linear_combination (-t2) * k0 + (1 - (t0 - 1) * (t2 * (1 + c) - 1)) * ef
  have P2 : b * t2 * (t0 * (1 + a) - 1) = t0 * (b * (1 + a) + 1) := by
    refine mul_left_cancel₀ h1.ne' ?_
    linear_combination (-t0) * k2 + (1 - (t2 - 1) * (t0 * (1 + a) - 1)) * eb
  have h11 : t0 * f * (1 + c + b * c * (1 + a)) = t2 * b * (1 + a + a * f * (1 + c)) := by
    linear_combination (b * (1 + a)) * P0 - (f * (1 + c)) * P2
  refine ⟨?_, h11⟩
  have q0 : a * b * t1 * (1 + f) * z0 = t0 := by
    refine mul_left_cancel₀ h0.ne' ?_
    linear_combination t0 * g0 - (r0 * t0 * (1 + f) * z0) * ea - (a * t0 * (1 + f) * z0) * eb
  have q1 : b * c * t2 * (1 + a) * z1 = t1 := by
    refine mul_left_cancel₀ h1.ne' ?_
    linear_combination t1 * g1 - (r0 * t0 * (1 + a) * z1) * ec - (c * t2 * (1 + a) * z1) * eb
  have q3 : a * f * t0 * ((1 + c) * z3) = t3 := by
    refine mul_left_cancel₀ h3.ne' ?_
    linear_combination t3 * g3 - (r2 * t2 * (1 + c) * z3) * ea - (a * t0 * (1 + c) * z3) * ef
  have rr : r0 * r1 * t0 = b * c * t2 := by
    refine mul_left_cancel₀ h1.ne' ?_
    linear_combination (r1 * t1) * eb + (b * t1) * ec
  have qn : n * t3 * (f * (1 + c) + 1 + b * c * f) = t0 := by
    refine mul_left_cancel₀ h2.ne' ?_
    linear_combination (t0 * t2) * hn - (n * t0 * (t2 * (1 + c) - 1 + r0 * r1)) * ef - (n * t3) * P0 - (n * t3 * f) * rr
  have qy : b * c * (1 + a) * y1 = t1 * (1 + c + b * c * (1 + a)) := by
    rw [hy]; linear_combination (1 + c) * q1
  have l1 : a * b * (1 + f) * (b * c * (1 + a)) * (z0 * y1) = t0 * (1 + c + b * c * (1 + a)) := by
    refine mul_left_cancel₀ h1.ne' ?_
    linear_combination (b * c * (1 + a) * y1) * q0 + t0 * qy
  have l2 : a * f * (f * (1 + c) + 1 + b * c * f) * (n * (z3 * (t2 * (1 + c)) + t3 * (t2 * (1 + c) - 1))) = t2 * (1 + a + a * f * (1 + c)) := by
    refine mul_left_cancel₀ h0.ne' ?_
    linear_combination ((f * (1 + c) + 1 + b * c * f) * n * t2) * q3 + (a * (f * (1 + c) + 1 + b * c * f) * n * t3) * P0 + (t2 * (1 + a + a * f * (1 + c))) * qn
  have hE : 0 < t2 * (1 + a + a * f * (1 + c)) := by positivity
  have fin : (f * (1 + c) + 1 + b * c * f) = b * c * (1 + a) * (1 + f) := by
    refine mul_left_cancel₀ (mul_pos (mul_pos ha hb) hE).ne' ?_
    linear_combination (-(a * (f * (1 + c) + 1 + b * c * f))) * h11 - (a * f * (f * (1 + c) + 1 + b * c * f)) * l1 +
      (a * f * (f * (1 + c) + 1 + b * c * f) * (a * b * (1 + f) * (b * c * (1 + a)))) * h10 + (a * b * (1 + f) * (b * c * (1 + a))) * l2
  linear_combination fin

theorem ones {a b c f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (G0 : 1 + f + f * c = b * c * (1 + a + a * f)) (G1 : 1 + a + a * f = c * f * (1 + b + b * a))
    (G2 : 1 + b + b * a = f * a * (1 + c + c * b)) (G3 : 1 + c + c * b = a * b * (1 + f + f * c)) : a = 1 ∧ b = 1 ∧ c = 1 ∧ f = 1 := by
  have hp : a * b * c * f = 1 := by
    have w : 0 < 1 + f + f * c := by positivity
    have h : ((a * b * c * f) ^ 2 - 1) * (1 + f + f * c) = 0 := by
      linear_combination -G0 - (b * c) * G1 - (b * c * (c * f)) * G2 - (b * c * (c * f) * (f * a)) * G3
    have h2 := (mul_eq_zero.mp h).resolve_right w.ne'
    have h3 : (a * b * c * f - 1) * (a * b * c * f + 1) = 0 := by linear_combination h2
    have h4 : 0 < a * b * c * f + 1 := by positivity
    linarith [(mul_eq_zero.mp h3).resolve_right h4.ne']
  have comp : ∀ {a b c f : ℝ}, 0 < a → a * b * c * f = 1 → 1 + f + f * c = b * c * (1 + a + a * f) → f ^ 2 - 1 = f * c * (b - f) := by
    intro a b c f ha hp G
    refine mul_left_cancel₀ ha.ne' ?_
    linear_combination (a * f) * G + (a + a * f) * hp
  have e0 := comp ha hp G0
  have e1 := comp hb (by linarith) G1
  have e2 := comp hc (by linarith) G2
  have e3 := comp hf (by linarith) G3
  have le1 : ∀ {f b c a : ℝ}, 0 < f → 0 < b → 0 < c → 0 < a → f ^ 2 - 1 = f * c * (b - f) → b ^ 2 - 1 = b * a * (f - b) → f ≤ 1 := by
    intro f b c a hf hb hc ha h1 h2
    by_contra h
    have h := not_le.mp h
    have k1 : 0 < f * c * (b - f) := by rw [← h1]; nlinarith
    have k2 : 0 < b - f := (mul_pos_iff_of_pos_left (mul_pos hf hc)).mp k1
    have k3 : 0 < b * a * (f - b) := by rw [← h2]; nlinarith
    have k4 : 0 < f - b := (mul_pos_iff_of_pos_left (mul_pos hb ha)).mp k3
    linarith
  have lf := le1 hf hb hc ha e0 e2
  have lb := le1 hb hf ha hc e2 e0
  have la := le1 ha hc hf hb e1 e3
  have lc := le1 hc ha hb hf e3 e1
  have up : ∀ {u v w z : ℝ}, 0 < u → 0 < v → 0 < w → 0 < z → u ≤ 1 → v ≤ 1 → w ≤ 1 → z ≤ 1 → u * v * w * z = 1 → u = 1 := by
    intro u v w z hu hv hw hz h1 h2 h3 h4 h
    have k1 : v * w ≤ 1 := by nlinarith
    have k2 : v * w * z ≤ 1 := by nlinarith [mul_pos hv hw]
    have k3 : u * (v * w * z) ≤ u * 1 := mul_le_mul_of_nonneg_left k2 hu.le
    have k4 : u * (v * w * z) = 1 := by linarith
    linarith
  exact ⟨up ha hb hc hf la lb lc lf hp, up hb ha hc hf lb la lc lf (by linarith), up hc ha hb hf lc la lb lf (by linarith), up hf ha hb hc lf la lb lc (by linarith)⟩

/-- the scalar equations at one index; the arguments are at the indices i, i+1, i+2, i+3 -/
structure Eqs (t0 t1 t2 t3 x0 x1 x2 x3 z0 z1 z3 r0 r2 d1 d3 y1 m n : ℝ) : Prop where
  pos : 0 < t0 ∧ 0 < x0 ∧ 0 < z0 ∧ 0 < r0 ∧ 0 < n
  y : y1 = t1 + z1 * x2
  x : x1 = r0 * t0 + t1
  d : d1 = z1 + r0 + t1
  h6 : r0 * z0 * x3 = t1 * x3 - x3 - t1
  J : n * x3 = 1 + m * (d1 - z1) + n * (d3 - z3)
  C0 : n * x3 = m * x1 + t0
  C1 : n * x3 = m * t1 + n * (d3 * x2) - z0 * y1
  C3 : n * x3 = m * (d1 * x0) + n * t3 + x0

/-- **The scalar statement.** `key` at each index; r0 r3 x3 z0 = t0 from h6 and the third part of `key` at the next index; `twelve` at each index with
a = r3 t3 / t0, b = r0 t0 / t1, c = r1 t1 / t2, f = r2 t2 / t3; `ones`; then t0 = t2 from the second part of `twelve` and 1 + t0 = (t0 - 1)(2 t0 - 1). -/
theorem scal {t0 t1 t2 t3 x0 x1 x2 x3 z0 z1 z2 z3 r0 r1 r2 r3 d0 d1 d2 d3 y0 y1 y2 y3 m0 m1 m2 m3 n0 n1 n2 n3 : ℝ}
    (H0 : Eqs t0 t1 t2 t3 x0 x1 x2 x3 z0 z1 z3 r0 r2 d1 d3 y1 m0 n0) (H1 : Eqs t1 t2 t3 t0 x1 x2 x3 x0 z1 z2 z0 r1 r3 d2 d0 y2 m1 n1)
    (H2 : Eqs t2 t3 t0 t1 x2 x3 x0 x1 z2 z3 z1 r2 r0 d3 d1 y3 m2 n2) (H3 : Eqs t3 t0 t1 t2 x3 x0 x1 x2 z3 z0 z2 r3 r1 d0 d2 y0 m3 n3) :
    (t0 = 2 ∧ x0 = 4 ∧ z0 = 1 / 2 ∧ d0 = 7 / 2 ∧ m0 = -(1 / 4) ∧ n0 = 1 / 4) := by
  obtain ⟨hm0, hn0, k0, h0⟩ := key H0.pos.2.1 H1.pos.2.2.1 H0.pos.2.2.2.2 H0.x H1.x H2.x H0.d H2.d H1.h6 H0.J H0.C0 H0.C1 H0.C3
  obtain ⟨_, hn1, k1, h1⟩ := key H1.pos.2.1 H2.pos.2.2.1 H1.pos.2.2.2.2 H1.x H2.x H3.x H1.d H3.d H2.h6 H1.J H1.C0 H1.C1 H1.C3
  obtain ⟨_, hn2, k2, h2⟩ := key H2.pos.2.1 H3.pos.2.2.1 H2.pos.2.2.2.2 H2.x H3.x H0.x H2.d H0.d H3.h6 H2.J H2.C0 H2.C1 H2.C3
  obtain ⟨_, hn3, k3, h3⟩ := key H3.pos.2.1 H0.pos.2.2.1 H3.pos.2.2.2.2 H3.x H0.x H1.x H3.d H1.d H0.h6 H3.J H3.C0 H3.C1 H3.C3
  have g0 : r0 * r3 * x3 * z0 = t0 := by linear_combination r3 * H0.h6 - k1
  have g1 : r1 * r0 * x0 * z1 = t1 := by linear_combination r0 * H1.h6 - k2
  have g2 : r2 * r1 * x1 * z2 = t2 := by linear_combination r1 * H2.h6 - k3
  have g3 : r3 * r2 * x2 * z3 = t3 := by linear_combination r2 * H3.h6 - k0
  obtain ⟨p0, _, _, q0, _⟩ := H0.pos
  obtain ⟨p1, _, _, q1, _⟩ := H1.pos
  obtain ⟨p2, _, _, q2, _⟩ := H2.pos
  obtain ⟨p3, _, _, q3, _⟩ := H3.pos
  obtain ⟨a, ha, ea⟩ : ∃ a, 0 < a ∧ r3 * t3 = a * t0 := ⟨r3 * t3 / t0, by positivity, (div_mul_cancel₀ _ p0.ne').symm⟩
  obtain ⟨b, hb, eb⟩ : ∃ b, 0 < b ∧ r0 * t0 = b * t1 := ⟨r0 * t0 / t1, by positivity, (div_mul_cancel₀ _ p1.ne').symm⟩
  obtain ⟨c, hc, ec⟩ : ∃ c, 0 < c ∧ r1 * t1 = c * t2 := ⟨r1 * t1 / t2, by positivity, (div_mul_cancel₀ _ p2.ne').symm⟩
  obtain ⟨f, hf, ef⟩ : ∃ f, 0 < f ∧ r2 * t2 = f * t3 := ⟨r2 * t2 / t3, by positivity, (div_mul_cancel₀ _ p3.ne').symm⟩
  have X0 : x0 = t0 * (1 + a) := by linear_combination H3.x + ea
  have X1 : x1 = t1 * (1 + b) := by linear_combination H0.x + eb
  have X2 : x2 = t2 * (1 + c) := by linear_combination H1.x + ec
  have X3 : x3 = t3 * (1 + f) := by linear_combination H2.x + ef
  have y1e := H0.y
  have y2e := H1.y
  have y3e := H2.y
  have y0e := H3.y
  have d0e := H3.d
  clear H0 H1 H2 H3
  subst X0 X1 X2 X3
  obtain ⟨G0, L0⟩ := twelve ha hb hc hf p0 p1 p2 p3 ea eb ec ef k0 k2 g0 g1 g3 hn0 y1e h0
  obtain ⟨G1, L1⟩ := twelve hb hc hf ha p1 p2 p3 p0 eb ec ef ea k1 k3 g1 g2 g0 hn1 y2e h1
  obtain ⟨G2, _⟩ := twelve hc hf ha hb p2 p3 p0 p1 ec ef ea eb k2 k0 g2 g3 g1 hn2 y3e h2
  obtain ⟨G3, _⟩ := twelve hf ha hb hc p3 p0 p1 p2 ef ea eb ec k3 k1 g3 g0 g2 hn3 y0e h3
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ones ha hb hc hf G0 (by linarith) (by linarith) (by linarith)
  have t02 : t2 = t0 := by linarith
  have t13 : t3 = t1 := by linarith
  subst t02 t13
  -- with t = t0 or t = t1 the third part of `key` is (1 + t) = (t - 1)(2 t - 1)
  have T0 : t2 = 2 := by
    have h : (t2 * t3) * (t2 - 2) = 0 := by
      linear_combination (-(t2 / 2)) * k0 + (1 / 2 - (t2 - 1) * (2 * t2 - 1) / 2) * ef
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_pos p2 p3).ne')
  have T1 : t3 = 2 := by
    have h : (t3 * t2) * (t3 - 2) = 0 := by
      linear_combination (-(t3 / 2)) * k1 + (1 / 2 - (t3 - 1) * (2 * t3 - 1) / 2) * ea
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_pos p3 p2).ne')
  subst T0 T1
  have R0 : r0 = 1 := by linarith
  have R1 : r1 = 1 := by linarith
  have R2 : r2 = 1 := by linarith
  have R3 : r3 = 1 := by linarith
  subst R0 R1 R2 R3
  have Z0 : z0 = 1 / 2 := by linarith
  have N0 : n0 = 1 / 4 := by linarith
  refine ⟨rfl, by norm_num, Z0, ?_, ?_, N0⟩
  · rw [d0e, Z0]; norm_num
  · rw [hm0, N0]; norm_num

end R20
end PT4
