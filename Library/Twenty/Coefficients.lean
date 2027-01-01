/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Twenty.Frame

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Twenty.Coefficients: the coefficient equations of a configuration in normal form.
SOURCE: a longer proof in words that is not in this repository, equation (4) and section "Coefficient equations", equations (6), (7).
HAND PROOF. In the doc comment of each lemma. With `F5` the vector y 12 is eliminated and the coefficients in the basis 15, 8, 1, 17, 9 (`li9`) are compared.
FIDELITY. `Sc1`, `Sc2` are equations of real numbers at index 0; the other indices follow by the shift.
NOTE. `sc1`, `sc2` use `relv`, `li9` of Library.Twenty.Frame; `sc1_of`, `sc2_of` have these as hypotheses.
-/

namespace PT4
namespace R20
open T21

/-- the equations from the two expressions of D_+ : x_+ = r t + t_+, d_+ = z_+ + r + t_+, r z x_- = t_+ x_- - x_- - t_+ -/
structure Sc1 (p : Par) (r : ℝ) : Prop where
  rpos : 0 < r
  x : p.X 1 = r * p.T 0 + p.T 1
  d : p.D 1 = p.Z 1 + r + p.T 1
  h6 : r * p.Z 0 * p.X 3 = p.T 1 * p.X 3 - p.X 3 - p.T 1

/-- `sc1` from the relation `relv` and the independence `li9` as hypotheses. Put y 12 = y 1 + y 15 - y 8 - y 17 - y 9 and compare the coefficients of 15, 8, 1, 17. -/
theorem sc1_of {y : ℕ → E5} {p : Par} (F : F5 y) (li : LinearIndependent ℝ ![y 15, y 8, y 1, y 17, y 9])
    (V : ∃ r β g : ℝ, 0 < r ∧ 0 < β ∧ (1 + r * p.Z 0 + β) • y 1 + (p.D 1 - p.Z 1 - r) • y 15 =
      (p.X 1 - r * p.T 0) • y 8 + p.T 1 • y 17 + (β * p.X 3) • y 12 + (p.X 0 * p.D 1 - r * p.X 0 - g) • y 9) : ∃ r : ℝ, Sc1 p r := by
  obtain ⟨r, β, g, hr, _, e⟩ := V
  have e12 : y 12 = y 1 + y 15 - y 8 - y 17 - y 9 := by rw [show y 1 + y 15 = _ from F]; abel
  rw [e12] at e
  obtain ⟨k1, k2, k3, k4, _⟩ := cmp5 li (p := p.D 1 - p.Z 1 - r - β * p.X 3) (q := -(p.X 1 - r * p.T 0) + β * p.X 3)
    (r := 1 + r * p.Z 0 + β - β * p.X 3) (s := -p.T 1 + β * p.X 3) (t := -(p.X 0 * p.D 1 - r * p.X 0 - g) + β * p.X 3)
    (by linear_combination (norm := module) e)
  exact ⟨r, hr, by linarith, by linarith, by linear_combination p.X 3 * k3 + p.X 3 * k4 - k4⟩

/-- `relv` minus a multiple of `F5`: b x_- = t_+, 1 + r z + b = t_+, x_+ - r t = t_+, d_+ - z_+ - r = t_+. -/
theorem sc1 {y : ℕ → E5} {p : Par} (R : RR y) (H : All Fm y p) (F : F5 y) : ∃ r : ℝ, Sc1 p r :=
  sc1_of F (li9 R H) (relv R H)

/-- the equations (7) at index 0, L = n x_- -/
structure Sc2 (p : Par) (m n : ℝ) : Prop where
  npos : 0 < n
  J : n * p.X 3 = 1 + m * (p.D 1 - p.Z 1) + n * (p.D 3 - p.Z 3)
  C0 : n * p.X 3 = m * p.X 1 + p.T 0
  C1 : n * p.X 3 = m * p.T 1 + n * (p.D 3 * p.X 2) - p.Z 0 * p.Y 1
  C3 : n * p.X 3 = m * (p.D 1 * p.X 0) + n * p.T 3 + p.X 0

/-- `sc2` with the independence `li9` as a hypothesis. The form of facet 17 gives l = z y_+ without the second polygon. -/
theorem sc2_of {y : ℕ → E5} {p : Par} (R : RR y) (H : All Fm y p) (F : F5 y) (li : LinearIndependent ℝ ![y 15, y 8, y 1, y 17, y 9]) :
    ∃ ν m1 m n lam : ℝ, 0 < ν ∧ ν • y 11 = m1 • y 0 + n • y 5 - lam • y 1 ∧ lam = p.Z 0 + n * p.X 3 - m - n ∧ Sc2 p m n := by
  obtain ⟨h, R⟩ := R
  obtain ⟨a, b, c, ha, hb, hc, e1⟩ := quad R 2 17 11 0 9 12 11 19 2 7 1 rfl
  obtain ⟨a', b', c', ha', hb', hc', e3⟩ := quad R 1 0 11 5 2 9 8 12 3 2 3 rfl
  have e12 : y 12 = y 1 + y 15 - y 8 - y 17 - y 9 := by rw [show y 1 + y 15 = _ from F]; abel
  -- A, A - B, D_+ and D_- in the vectors U, C
  have hB : y 7 = p.X 0 • y 9 + p.Y 0 • y 8 - y 15 := H.1.B
  have hA : y 2 = p.X 0 • y 9 + p.T 0 • y 8 + p.Z 0 • y 1 - y 15 := H.1.A
  have hB1 : y 16 = p.X 1 • y 8 + p.Y 1 • y 17 - y 1 := H.2.1.B
  have hA1 : y 18 = p.X 1 • y 8 + p.T 1 • y 17 + p.Z 1 • y 15 - y 1 := H.2.1.A
  have hD1 : y 0 = y 18 + p.D 1 • (p.X 0 • y 9 - y 15) := H.2.1.D
  have hA3 : y 19 = p.X 3 • y 12 + p.T 3 • y 9 + p.Z 3 • y 15 - y 1 := H.2.2.2.A
  have hD3 : y 5 = y 19 + p.D 3 • (p.X 2 • y 17 - y 15) := H.2.2.2.D
  have hYT : p.Y 0 = p.T 0 + p.Z 0 * p.X 1 := H.1.YT
  -- the form of facet 17 is 0 on 0, 7, 16, 11 and positive on 17
  have hAB : y 2 = y 7 - p.Z 0 • y 16 + (p.Z 0 * p.Y 1) • y 17 := by rw [hA, hB, hB1, hYT]; module
  have z0 := zq R 17 0 rfl
  have z7 := zq R 17 7 rfl
  have z16 := zq R 17 16 rfl
  have z11 := zq R 17 11 rfl
  have p17 := pq R 17 17 rfl
  have f1 := congrArg (h 17 ⬝ᵥ ·) e1
  have f2 := congrArg (h 17 ⬝ᵥ ·) hAB
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, z0, z7, z16, z11, mul_zero, add_zero, sub_zero, zero_add] at f1 f2
  have hl : b = a * (p.Z 0 * p.Y 1) := by
    refine mul_right_cancel₀ p17.ne' ?_
    rw [f2] at f1; linear_combination f1
  -- V = y 11 up to a factor, in two ways
  have v1 : c • y 11 = y 0 - a • y 2 + b • y 17 := by rw [e1]; module
  have v3 : c' • y 11 = y 5 - a' • y 1 + b' • y 0 := by rw [e3]; module
  have hac : 0 < c / a := div_pos hc ha
  have w1 : (c / a) • y 11 = a⁻¹ • y 0 - y 2 + (p.Z 0 * p.Y 1) • y 17 := by
    have k := congrArg (a⁻¹ • ·) v1
    simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at k
    rw [hl, inv_mul_cancel_left₀ ha.ne'] at k
    rw [div_eq_inv_mul]; exact k
  have w3 : (c / a) • y 11 = (c / a / c') • y 5 - (c / a / c' * a') • y 1 + (c / a / c' * b') • y 0 := by
    have k := congrArg ((c / a / c') • ·) v3
    simp only [smul_add, smul_sub, smul_smul, div_mul_cancel₀ _ hc'.ne'] at k
    exact k
  have hn : 0 < c / a / c' := div_pos hac hc'
  generalize c / a / c' * a' = lam at w3
  generalize c / a / c' * b' = m1 at w3
  generalize c / a / c' = n at w3 hn
  generalize c / a = ν at w1 w3 hac
  obtain ⟨m, hm⟩ : ∃ m, m = m1 - a⁻¹ := ⟨_, rfl⟩
  have e : m • y 0 + n • y 5 - lam • y 1 + y 2 - (p.Z 0 * p.Y 1) • y 17 = 0 := by
    rw [hm, sub_smul]; linear_combination (norm := module) w1 - w3
  rw [hD1, hA1, hD3, hA3, hA, e12] at e
  obtain ⟨k1, k2, k3, k4, k5⟩ := cmp5 li (p := m * (p.Z 1 - p.D 1) + n * (p.X 3 + p.Z 3 - p.D 3) - 1) (q := m * p.X 1 - n * p.X 3 + p.T 0)
    (r := -m + n * (p.X 3 - 1) - lam + p.Z 0) (s := m * p.T 1 + n * (p.D 3 * p.X 2 - p.X 3) - p.Z 0 * p.Y 1)
    (t := m * (p.D 1 * p.X 0) + n * (p.T 3 - p.X 3) + p.X 0) (by rw [← e]; module)
  exact ⟨ν, m1, m, n, lam, hac, by rw [w3]; module, by linarith, hn, by linarith, by linarith, by linarith, by linarith⟩

/-- The vertex V = y 11. Polygons (A, C_+, V, D_+), (D_+, B, B_+, V), (U, D_+, V, D_-): `quad R 2 17 11 0 9 12 11 19 2 7 1 rfl`,
`quad R 0 7 16 11 12 17 6 11 19 6 1 rfl`, `quad R 1 0 11 5 2 9 8 12 3 2 3 rfl`. With a scale nu > 0: nu V = k D_+ - A + l C_+ ; the form of facet 17 is 0 on 0, 7, 16, 11 and
positive on 17, so l = z y_+ (because A = B - z B_+ + z y_+ C_+); and nu V = m1 D_+ + n D_- - lam U. With m = m1 - k compare coefficients. The coefficient of U = y 1 gives lam. -/
theorem sc2 {y : ℕ → E5} {p : Par} (R : RR y) (H : All Fm y p) (F : F5 y) : ∃ ν m1 m n lam : ℝ, 0 < ν ∧ ν • y 11 = m1 • y 0 + n • y 5 - lam • y 1 ∧
    lam = p.Z 0 + n * p.X 3 - m - n ∧ Sc2 p m n :=
  sc2_of R H F (li9 R H)

end R20
end PT4
