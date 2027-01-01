/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.TestRings

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A POLYNOMIAL THAT IS 0 ON THE REAL SOLUTIONS OF A LINEAR SYSTEM NEAR v0 IS 0 AT EACH A-POINT OF THE SYSTEM NEAR v0.
HAND PROOF. Let M be the real matrix of the linear system, S0 = ker M. Choose B : ℝ^k → S0 ⊆ ℝ^I an isomorphism onto S0, R a projection onto S0 in these coordinates and N with x = B R x + N M x for all real x (a complement W of S0 and a left
inverse of M on W). This identity of real matrices holds over A, so δ = z - v0 with M δ = 0 over A is δ = B s, s = R δ. Put Q(s) = P(v0 + B s). For real s in a small box v0 + B s is a real solution near v0, so Q = 0 on the box, and Q is the
zero polynomial (a polynomial that vanishes on a box with infinite sides). So P(z) = Q(s) = 0 over A.
FIDELITY. `van` is for every finite set of names I, every real matrix Mm (rows K), every set Y that contains all real solutions of Mm (v - v0) = 0 in a box around v0, every commutative ℝ-algebra A and every z : I → A with Mm (z - v0) = 0 over A.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Let P be a real polynomial that is 0 at all real solutions of a linear system in a box around the solution v0. Then P is 0 at each solution z over a commutative R-algebra A for which z - v0 solves the homogeneous system over A (`van`).
-/

/-! # Local structure: vanishing

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module Matrix MvPolynomial
namespace PT4.LocSch

section

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
/-- a splitting of a real linear map: x = B (R x) + N (M x) with M B = 0 -/
theorem split (M : (I → ℝ) →ₗ[ℝ] (K → ℝ)) : ∃ (k : ℕ) (B : (Fin k → ℝ) →ₗ[ℝ] (I → ℝ)) (R : (I → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (N : (K → ℝ) →ₗ[ℝ] (I → ℝ)),
    M ∘ₗ B = 0 ∧ ∀ x, x = B (R x) + N (M x) := by
  obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective M.rangeRestrict (LinearMap.range_rangeRestrict M)
  obtain ⟨T, hT⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range M).subtype (Submodule.ker_subtype _)
  have hMS : ∀ y, M (S y) = (y : K → ℝ) := fun y => by
    have := congrArg Subtype.val (LinearMap.congr_fun hS y)
    simpa using this
  have hTM : ∀ x, T (M x) = M.rangeRestrict x := fun x => by
    have := LinearMap.congr_fun hT (M.rangeRestrict x)
    simpa using this
  let F : (I → ℝ) →ₗ[ℝ] (I → ℝ) := LinearMap.id - S ∘ₗ T ∘ₗ M
  have hF : ∀ x, F x ∈ LinearMap.ker M := fun x => by
    rw [LinearMap.mem_ker]
    simp only [F, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, hMS, hTM]
    simp
  let e := (Module.finBasis ℝ (LinearMap.ker M)).equivFun
  refine ⟨_, (LinearMap.ker M).subtype ∘ₗ e.symm.toLinearMap, e.toLinearMap ∘ₗ LinearMap.codRestrict _ F hF, S ∘ₗ T, ?_, fun x => ?_⟩
  · refine LinearMap.ext fun y => ?_
    exact LinearMap.mem_ker.1 (e.symm y).2
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.coe_subtype, LinearMap.codRestrict_apply]
    simp [F]

variable {A : Type} [CommRing A] [Algebra ℝ A]
/-- A POLYNOMIAL THAT VANISHES ON THE REAL SOLUTIONS NEAR v0 VANISHES AT EACH A-SOLUTION -/
theorem van (Mm : Matrix K I ℝ) (Y : Set (I → ℝ)) (v0 : I → ℝ) (hY : ∃ ε > 0, ∀ U : I → ℝ, Mm *ᵥ U = 0 → (∀ i, |U i| < ε) → v0 + U ∈ Y)
    (z : I → A) (hz : Mm.map (algebraMap ℝ A) *ᵥ (z - fun i => algebraMap ℝ A (v0 i)) = 0) (P : MvPolynomial I ℝ) (hP : ∀ y ∈ Y, eval y P = 0) : aeval z P = 0 := by
  obtain ⟨k, B, R, N, hMB, hx⟩ := split (Matrix.toLin' Mm)
  obtain ⟨ε, ε0, hε⟩ := hY
  set Bm := LinearMap.toMatrix' B
  -- the identity of matrices over A
  have id1 : (1 : Matrix I I ℝ) = Bm * LinearMap.toMatrix' R + LinearMap.toMatrix' N * Mm := by
    have : (LinearMap.id : (I → ℝ) →ₗ[ℝ] (I → ℝ)) = B ∘ₗ R + N ∘ₗ Matrix.toLin' Mm := LinearMap.ext fun x => (hx x).trans (by simp)
    rw [← LinearMap.toMatrix'_id, this, map_add, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']
  set δ := z - fun i => algebraMap ℝ A (v0 i)
  set s := (LinearMap.toMatrix' R).map (algebraMap ℝ A) *ᵥ δ
  have hδ : δ = Bm.map (algebraMap ℝ A) *ᵥ s := by
    have := congrArg (fun T : Matrix I I ℝ => T.map (algebraMap ℝ A) *ᵥ δ) id1
    simp only [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at this
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero, add_zero] at this
    exact this
  -- the polynomial in the coordinates s
  let gg : I → MvPolynomial (Fin k) ℝ := fun i => C (v0 i) + ∑ j, C (Bm i j) * X j
  let Q : MvPolynomial (Fin k) ℝ := aeval gg P
  have cmp : ∀ (B' : Type) [CommRing B'] [Algebra ℝ B'] (t : Fin k → B'), aeval t Q = aeval (fun i => aeval t (gg i)) P := fun B' _ _ t => by
    show aeval t (aeval gg P) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hQ : Q = 0 := by
    -- a box on which v0 + B s is a real solution near v0
    set Cb : ℝ := 1 + ∑ i, ∑ j, |Bm i j|
    have Cb0 : 0 < Cb := by positivity
    refine MvPolynomial.funext_set (fun _ => Set.Ioo (-(ε / Cb)) (ε / Cb)) (fun _ => Set.Ioo_infinite (by linarith [div_pos ε0 Cb0])) fun s hs => ?_
    rw [map_zero, ← MvPolynomial.coe_aeval_eq_eval]
    show aeval s Q = 0
    rw [cmp]
    have hs' : ∀ j, |s j| < ε / Cb := fun j => abs_lt.2 (hs j (Set.mem_univ _))
    have mem : v0 + Bm *ᵥ s ∈ Y := by
      refine hε _ ?_ fun i => ?_
      · rw [Matrix.mulVec_mulVec]
        have : Mm * Bm = 0 := by rw [← LinearMap.toMatrix'_toLin' Mm, ← LinearMap.toMatrix'_comp, hMB, map_zero]
        rw [this, Matrix.zero_mulVec]
      · calc |(Bm *ᵥ s) i| = |∑ j, Bm i j * s j| := rfl
          _ ≤ ∑ j, |Bm i j * s j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, |Bm i j| * (ε / Cb) := Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hs' j).le (abs_nonneg _)
          _ = (∑ j, |Bm i j|) * (ε / Cb) := by rw [Finset.sum_mul]
          _ < Cb * (ε / Cb) := by
            refine mul_lt_mul_of_pos_right ?_ (div_pos ε0 Cb0)
            have : ∑ j, |Bm i j| ≤ ∑ i, ∑ j, |Bm i j| := Finset.single_le_sum (f := fun i => ∑ j, |Bm i j|) (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
            linarith
          _ = ε := by field_simp
    have := hP _ mem
    rw [← MvPolynomial.coe_aeval_eq_eval] at this
    change aeval _ P = 0 at this
    convert this using 3
    funext i
    simp [gg, Matrix.mulVec, dotProduct]
  have e : aeval z P = aeval s Q := by
    rw [cmp]
    suffices hz' : z = fun i => aeval s (gg i) by rw [← hz']
    funext i
    have := congrFun hδ i
    simp only [δ, Pi.sub_apply] at this
    simp only [gg, map_add, aeval_C, map_sum, map_mul, aeval_X]
    rw [sub_eq_iff_eq_add'] at this
    rw [this]
    simp [Matrix.mulVec, dotProduct]
  rw [e, hQ, map_zero]

end

end PT4.LocSch
