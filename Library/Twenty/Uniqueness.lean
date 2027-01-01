/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Twenty.Coefficients
public import Library.Twenty.Ratios

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Twenty.Uniqueness: the standard form of a configuration with the table R20, and the linear map between two standard forms.
SOURCE: a longer proof in words that is not in this repository, construction (1) and the last section.
HAND PROOF. By `nf`, `sc1`, `sc2` and `scal` every configuration with the table R20 has, up to positive factors, the vectors
B = -J + 4 C_- + 4 C, A = B + (U - 4 C)/2, D = A + (7/2)(4 C_* - U), V = D_+ + D_- - 6 U, with U + J = C + C_+ + C_* + C_- and J, C, U, C_+, C_- independent (`Std`).
The linear map between two such frames maps all 20 vectors up to positive factors (`fin20`).
FIDELITY. Statements on configurations of vectors in R^5; no word on polytopes.
-/

namespace PT4
namespace R20
open T21

/-- the formulas (1) at index 0; the factor nu of V can depend on the index -/
structure Std0 (y : ℕ → E5) : Prop where
  B : y 7 = (4 : ℝ) • y 9 + (4 : ℝ) • y 8 - y 15
  A : y 2 = (4 : ℝ) • y 9 + (2 : ℝ) • y 8 + (1 / 2 : ℝ) • y 1 - y 15
  D : y 14 = y 2 + (7 / 2 : ℝ) • ((4 : ℝ) • y 12 - y 1)
  V : ∃ ν m1 : ℝ, 0 < ν ∧ ν • y 11 = m1 • y 0 + (1 / 4 : ℝ) • y 5 - (3 / 2 : ℝ) • y 1

/-- the standard form -/
structure Std (y : ℕ → E5) : Prop where
  li : LinearIndependent ℝ ![y 15, y 8, y 1, y 17, y 9]
  f5 : F5 y
  s0 : Std0 y
  s1 : Std0 (ys y)
  s2 : Std0 (ys (ys y))
  s3 : Std0 (ys (ys (ys y)))

theorem eqs0 {y : ℕ → E5} {p : Par} {r r2 m n : ℝ} (H : All Fm y p) (S : Sc1 p r) (V : Sc2 p m n) :
    Eqs (p.T 0) (p.T 1) (p.T 2) (p.T 3) (p.X 0) (p.X 1) (p.X 2) (p.X 3) (p.Z 0) (p.Z 1) (p.Z 3) r r2 (p.D 1) (p.D 3) (p.Y 1) m n :=
  ⟨⟨H.1.pos.2.2.2, H.1.pos.1, H.1.pos.2.1, S.rpos, V.npos⟩, H.2.1.YT, S.x, S.d, S.h6, V.J, V.C0, V.C1, V.C3⟩

theorem mkS {y : ℕ → E5} {p : Par} {ν m1 m n lam : ℝ} (H : Fm y p) (hν : 0 < ν) (eV : ν • y 11 = m1 • y 0 + n • y 5 - lam • y 1)
    (el : lam = p.Z 0 + n * p.X 3 - m - n) (hm : m = -(1 / 4)) (hn : n = 1 / 4) (T0 : p.T 0 = 2) (X0 : p.X 0 = 4) (Z0 : p.Z 0 = 1 / 2) (D0 : p.D 0 = 7 / 2)
    (X1 : p.X 1 = 4) (X3 : p.X 3 = 4) : Std0 y := by
  have Y0 : p.Y 0 = 4 := by rw [H.YT, T0, Z0, X1]; norm_num
  have hl : lam = 3 / 2 := by rw [el, Z0, X3, hm, hn]; norm_num
  refine ⟨?_, ?_, ?_, ν, m1, hν, ?_⟩
  · rw [H.B, X0, Y0]
  · rw [H.A, X0, T0, Z0]
  · rw [H.D, D0, X3]
  · rw [eV, hn, hl]

/-- The normal form has the standard scalars: `sc1`, `sc2` at the four indices and `scal`; the coefficient of U is z + n x_- - m - n = 1/2 + 1 + 1/4 - 1/4 = 3/2. -/
theorem std {x : ℕ → E5} (R : RR x) : ∃ c : ℕ → ℝ, (∀ v, 0 < c v) ∧ Std (fun v => c v • x v) := by
  obtain ⟨c, p, hc, H, F⟩ := nf R
  have R0 := rescale R hc
  refine ⟨c, hc, ?_⟩
  generalize (fun v => c v • x v) = y at *
  obtain ⟨r0, S0⟩ := sc1 R0 H F
  obtain ⟨r1, S1⟩ := sc1 R0.sh H.sh F.sh
  obtain ⟨r2, S2⟩ := sc1 R0.sh.sh H.sh.sh F.sh.sh
  obtain ⟨r3, S3⟩ := sc1 R0.sh.sh.sh H.sh.sh.sh F.sh.sh.sh
  obtain ⟨ν0, k0, m0, n0, l0, hν0, eV0, el0, V0⟩ := sc2 R0 H F
  obtain ⟨ν1, k1, m1, n1, l1, hν1, eV1, el1, V1⟩ := sc2 R0.sh H.sh F.sh
  obtain ⟨ν2, k2, m2, n2, l2, hν2, eV2, el2, V2⟩ := sc2 R0.sh.sh H.sh.sh F.sh.sh
  obtain ⟨ν3, k3, m3, n3, l3, hν3, eV3, el3, V3⟩ := sc2 R0.sh.sh.sh H.sh.sh.sh F.sh.sh.sh
  have E0 : Eqs (p.T 0) (p.T 1) (p.T 2) (p.T 3) (p.X 0) (p.X 1) (p.X 2) (p.X 3) (p.Z 0) (p.Z 1) (p.Z 3) r0 r2 (p.D 1) (p.D 3) (p.Y 1) m0 n0 := eqs0 H S0 V0
  have E1 : Eqs (p.T 1) (p.T 2) (p.T 3) (p.T 0) (p.X 1) (p.X 2) (p.X 3) (p.X 0) (p.Z 1) (p.Z 2) (p.Z 0) r1 r3 (p.D 2) (p.D 0) (p.Y 2) m1 n1 := eqs0 H.sh S1 V1
  have E2 : Eqs (p.T 2) (p.T 3) (p.T 0) (p.T 1) (p.X 2) (p.X 3) (p.X 0) (p.X 1) (p.Z 2) (p.Z 3) (p.Z 1) r2 r0 (p.D 3) (p.D 1) (p.Y 3) m2 n2 := eqs0 H.sh.sh S2 V2
  have E3 : Eqs (p.T 3) (p.T 0) (p.T 1) (p.T 2) (p.X 3) (p.X 0) (p.X 1) (p.X 2) (p.Z 3) (p.Z 0) (p.Z 2) r3 r1 (p.D 0) (p.D 2) (p.Y 0) m3 n3 := eqs0 H.sh.sh.sh S3 V3
  obtain ⟨t0, x0, z0, d0, a0, b0⟩ := scal E0 E1 E2 E3
  obtain ⟨t1, x1, z1, d1, a1, b1⟩ := scal E1 E2 E3 E0
  obtain ⟨t2, x2, z2, d2, a2, b2⟩ := scal E2 E3 E0 E1
  obtain ⟨t3, x3, z3, d3, a3, b3⟩ := scal E3 E0 E1 E2
  exact ⟨li9 R0 H, F,
    mkS H.1 hν0 eV0 el0 a0 b0 t0 x0 z0 d0 x1 x3,
    mkS H.2.1 hν1 eV1 el1 a1 b1 t1 x1 z1 d1 x2 x0,
    mkS H.2.2.1 hν2 eV2 el2 a2 b2 t2 x2 z2 d2 x3 x1,
    mkS H.2.2.2 hν3 eV3 el3 a3 b3 t3 x3 z3 d3 x0 x2⟩

/-- the shifted standard form -/
theorem Std.sh {y : ℕ → E5} (S : Std y) : Std (ys y) := by
  refine ⟨?_, S.f5.sh, S.s1, S.s2, S.s3, by rw [ys4]; exact S.s0⟩
  show LinearIndependent ℝ ![y 1, y 17, y 15, y 12, y 8]
  have F : y 1 + y 15 = y 8 + y 17 + y 12 + y 9 := S.f5
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_five] at hg
  have hg' : g 0 • y 1 + g 1 • y 17 + g 2 • y 15 + g 3 • y 12 + g 4 • y 8 = 0 := hg
  have e : (g 2 + g 3) • y 15 + (g 4 - g 3) • y 8 + (g 0 + g 3) • y 1 + (g 1 - g 3) • y 17 + (-g 3) • y 9 = 0 := by
    linear_combination (norm := module) hg' + g 3 • F
  obtain ⟨h1, h2, h3, h4, h5⟩ := cmp5 S.li e
  have h6 : g 3 = 0 := by linarith
  intro i
  fin_cases i
  · show g 0 = 0; linarith
  · show g 1 = 0; linarith
  · show g 2 = 0; linarith
  · exact h6
  · show g 4 = 0; linarith

/-- V from the opposite indices: nu V = m1 D_+ + (1/4) D_- - (3/2) U and nu2 V = m2 D_- + (1/4) D_+ - (3/2) U; the vectors U, D_+, D_- are independent, so nu = nu2, m1 = 1/4. -/
theorem vEq {y : ℕ → E5} (S : Std y) : ∃ ν : ℝ, 0 < ν ∧ ν • y 11 = y 0 + y 5 - (6 : ℝ) • y 1 := by
  obtain ⟨ν, m, hν, e⟩ := S.s0.V
  obtain ⟨ν', m', hν', e'⟩ := S.s2.V
  have e2 : ν' • y 11 = m' • y 5 + (1 / 4 : ℝ) • y 0 - (3 / 2 : ℝ) • y 1 := e'
  have F : y 1 + y 15 = y 8 + y 17 + y 12 + y 9 := S.f5
  have A1 : y 18 = (4 : ℝ) • y 8 + (2 : ℝ) • y 17 + (1 / 2 : ℝ) • y 15 - y 1 := S.s1.A
  have D1 : y 0 = y 18 + (7 / 2 : ℝ) • ((4 : ℝ) • y 9 - y 15) := S.s1.D
  have A3 : y 19 = (4 : ℝ) • y 12 + (2 : ℝ) • y 9 + (1 / 2 : ℝ) • y 15 - y 1 := S.s3.A
  have D3 : y 5 = y 19 + (7 / 2 : ℝ) • ((4 : ℝ) • y 17 - y 15) := S.s3.D
  obtain ⟨a, ha⟩ : ∃ a, a = ν' * m - ν / 4 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ν' / 4 - ν * m' := ⟨_, rfl⟩
  have k : a • y 0 + b • y 5 - (3 / 2 * (ν' - ν)) • y 1 = 0 := by
    rw [ha, hb]; linear_combination (norm := module) ν • e2 - ν' • e
  have k2 : (-3 * a + b) • y 15 + (4 * a - 4 * b) • y 8 + (-a + 3 * b - 3 / 2 * (ν' - ν)) • y 1 + (2 * a + 10 * b) • y 17 + (14 * a - 2 * b) • y 9 = 0 := by
    linear_combination (norm := module) k - a • D1 - a • A1 - b • D3 - b • A3 + (4 * b) • F
  obtain ⟨h1, h2, h3, _, _⟩ := cmp5 S.li k2
  have a0 : a = 0 := by linarith
  have b0 : b = 0 := by linarith
  have hh : ν' = ν := by rw [a0, b0] at h3; linarith
  have hm : m = 1 / 4 := by
    have : ν * (m - 1 / 4) = 0 := by rw [a0, hh] at ha; linear_combination -ha
    have := (mul_eq_zero.mp this).resolve_left hν.ne'
    linarith
  refine ⟨4 * ν, by linarith, ?_⟩
  rw [hm] at e
  linear_combination (norm := module) (4 : ℝ) • e

/-- one vector up to a positive factor -/
theorem vfac {e : E5 ≃ₗ[ℝ] E5} {ν ν' : ℝ} {a b c v a' b' c' v' : E5} (h : 0 < ν) (h' : 0 < ν') (E : ν • v = a + b - (6 : ℝ) • c) (E' : ν' • v' = a' + b' - (6 : ℝ) • c')
    (ea : e a = a') (eb : e b = b') (ec : e c = c') : ∃ d : ℝ, 0 < d ∧ v' = d • e v := by
  refine ⟨ν'⁻¹ * ν, mul_pos (inv_pos.mpr h') h, ?_⟩
  have k : ν' • v' = ν • e v := by rw [E', ← map_smul, E, map_sub, map_add, map_smul, ea, eb, ec]
  rw [mul_smul, ← k, smul_smul, inv_mul_cancel₀ h'.ne', one_smul]

theorem fin20 {y y' : ℕ → E5} (S : Std y) (S' : Std y') : ∃ e : E5 ≃ₗ[ℝ] E5, ∀ v < 20, ∃ d : ℝ, 0 < d ∧ y' v = d • e (y v) := by
  obtain ⟨e, e15, e8, e1, e17, e9⟩ := frame S.li S'.li
  have F : ∀ {z : ℕ → E5}, F5 z → z 12 = z 1 + z 15 - z 8 - z 17 - z 9 := by
    intro z h
    have h' : z 1 + z 15 = z 8 + z 17 + z 12 + z 9 := h
    rw [h']; abel
  have e12 : e (y 12) = y' 12 := by rw [F S.f5, F S'.f5]; simp only [map_add, map_sub, e1, e15, e8, e17, e9]
  have e7 : e (y 7) = y' 7 := by
    have k : y 7 = (4 : ℝ) • y 9 + (4 : ℝ) • y 8 - y 15 := S.s0.B
    have k' : y' 7 = (4 : ℝ) • y' 9 + (4 : ℝ) • y' 8 - y' 15 := S'.s0.B
    rw [k, k']; simp only [map_add, map_sub, map_smul, e9, e8, e15]
  have e2 : e (y 2) = y' 2 := by
    have k : y 2 = (4 : ℝ) • y 9 + (2 : ℝ) • y 8 + (1 / 2 : ℝ) • y 1 - y 15 := S.s0.A
    have k' : y' 2 = (4 : ℝ) • y' 9 + (2 : ℝ) • y' 8 + (1 / 2 : ℝ) • y' 1 - y' 15 := S'.s0.A
    rw [k, k']; simp only [map_add, map_sub, map_smul, e9, e8, e1, e15]
  have e14 : e (y 14) = y' 14 := by
    have k : y 14 = y 2 + (7 / 2 : ℝ) • ((4 : ℝ) • y 12 - y 1) := S.s0.D
    have k' : y' 14 = y' 2 + (7 / 2 : ℝ) • ((4 : ℝ) • y' 12 - y' 1) := S'.s0.D
    rw [k, k']; simp only [map_add, map_sub, map_smul, e2, e12, e1]
  have e16 : e (y 16) = y' 16 := by
    have k : y 16 = (4 : ℝ) • y 8 + (4 : ℝ) • y 17 - y 1 := S.s1.B
    have k' : y' 16 = (4 : ℝ) • y' 8 + (4 : ℝ) • y' 17 - y' 1 := S'.s1.B
    rw [k, k']; simp only [map_add, map_sub, map_smul, e8, e17, e1]
  have e18 : e (y 18) = y' 18 := by
    have k : y 18 = (4 : ℝ) • y 8 + (2 : ℝ) • y 17 + (1 / 2 : ℝ) • y 15 - y 1 := S.s1.A
    have k' : y' 18 = (4 : ℝ) • y' 8 + (2 : ℝ) • y' 17 + (1 / 2 : ℝ) • y' 15 - y' 1 := S'.s1.A
    rw [k, k']; simp only [map_add, map_sub, map_smul, e8, e17, e15, e1]
  have e0 : e (y 0) = y' 0 := by
    have k : y 0 = y 18 + (7 / 2 : ℝ) • ((4 : ℝ) • y 9 - y 15) := S.s1.D
    have k' : y' 0 = y' 18 + (7 / 2 : ℝ) • ((4 : ℝ) • y' 9 - y' 15) := S'.s1.D
    rw [k, k']; simp only [map_add, map_sub, map_smul, e18, e9, e15]
  have e13 : e (y 13) = y' 13 := by
    have k : y 13 = (4 : ℝ) • y 17 + (4 : ℝ) • y 12 - y 15 := S.s2.B
    have k' : y' 13 = (4 : ℝ) • y' 17 + (4 : ℝ) • y' 12 - y' 15 := S'.s2.B
    rw [k, k']; simp only [map_add, map_sub, map_smul, e17, e12, e15]
  have e3 : e (y 3) = y' 3 := by
    have k : y 3 = (4 : ℝ) • y 17 + (2 : ℝ) • y 12 + (1 / 2 : ℝ) • y 1 - y 15 := S.s2.A
    have k' : y' 3 = (4 : ℝ) • y' 17 + (2 : ℝ) • y' 12 + (1 / 2 : ℝ) • y' 1 - y' 15 := S'.s2.A
    rw [k, k']; simp only [map_add, map_sub, map_smul, e17, e12, e1, e15]
  have e6 : e (y 6) = y' 6 := by
    have k : y 6 = y 3 + (7 / 2 : ℝ) • ((4 : ℝ) • y 8 - y 1) := S.s2.D
    have k' : y' 6 = y' 3 + (7 / 2 : ℝ) • ((4 : ℝ) • y' 8 - y' 1) := S'.s2.D
    rw [k, k']; simp only [map_add, map_sub, map_smul, e3, e8, e1]
  have e10 : e (y 10) = y' 10 := by
    have k : y 10 = (4 : ℝ) • y 12 + (4 : ℝ) • y 9 - y 1 := S.s3.B
    have k' : y' 10 = (4 : ℝ) • y' 12 + (4 : ℝ) • y' 9 - y' 1 := S'.s3.B
    rw [k, k']; simp only [map_add, map_sub, map_smul, e12, e9, e1]
  have e19 : e (y 19) = y' 19 := by
    have k : y 19 = (4 : ℝ) • y 12 + (2 : ℝ) • y 9 + (1 / 2 : ℝ) • y 15 - y 1 := S.s3.A
    have k' : y' 19 = (4 : ℝ) • y' 12 + (2 : ℝ) • y' 9 + (1 / 2 : ℝ) • y' 15 - y' 1 := S'.s3.A
    rw [k, k']; simp only [map_add, map_sub, map_smul, e12, e9, e15, e1]
  have e5 : e (y 5) = y' 5 := by
    have k : y 5 = y 19 + (7 / 2 : ℝ) • ((4 : ℝ) • y 17 - y 15) := S.s3.D
    have k' : y' 5 = y' 19 + (7 / 2 : ℝ) • ((4 : ℝ) • y' 17 - y' 15) := S'.s3.D
    rw [k, k']; simp only [map_add, map_sub, map_smul, e19, e17, e15]
  have e11 : ∃ d : ℝ, 0 < d ∧ y' 11 = d • e (y 11) := by
    obtain ⟨ν, h, E⟩ := vEq S
    obtain ⟨ν', h', E'⟩ := vEq S'
    exact vfac h h' E E' e0 e5 e1
  have e4 : ∃ d : ℝ, 0 < d ∧ y' 4 = d • e (y 4) := by
    obtain ⟨ν, h, E⟩ := vEq S.sh
    obtain ⟨ν', h', E'⟩ := vEq S'.sh
    have E2 : ν • y 4 = y 6 + y 14 - (6 : ℝ) • y 15 := E
    have E2' : ν' • y' 4 = y' 6 + y' 14 - (6 : ℝ) • y' 15 := E'
    exact vfac h h' E2 E2' e6 e14 e15
  have one : ∀ v, e (y v) = y' v → ∃ d : ℝ, 0 < d ∧ y' v = d • e (y v) := fun v h => ⟨1, one_pos, by rw [one_smul, h]⟩
  refine ⟨e, fun v hv => ?_⟩
  interval_cases v
  · exact one 0 e0
  · exact one 1 e1
  · exact one 2 e2
  · exact one 3 e3
  · exact e4
  · exact one 5 e5
  · exact one 6 e6
  · exact one 7 e7
  · exact one 8 e8
  · exact one 9 e9
  · exact one 10 e10
  · exact e11
  · exact one 12 e12
  · exact one 13 e13
  · exact one 14 e14
  · exact one 15 e15
  · exact one 16 e16
  · exact one 17 e17
  · exact one 18 e18
  · exact one 19 e19

end R20
end PT4
