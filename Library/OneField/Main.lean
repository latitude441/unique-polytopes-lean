/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DimSix.Main
public import Library.DimFour.Defs
public import Mathlib
public import Library.DimFour.Zero
public import Library.DimFour.ModelAbstract

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. E is a real vector space and x : I -> E a finite family with HPoly x: the vectors x_i span E, some linear form is positive on all of them, and for each i some linear form is 0 at x_i and positive at all other x_j. A chart is a linear isomorphism Theta : R x R^d -> E together with numbers a_i > 0 and points v_i of R^d such that x_i = a_i Theta(1, v_i) for all i. IsPolytope v says that the points v_i are in convex position and that their affine span is R^d.

poly_of_chart. Affine span: let p be a point of R^d. Since the x_i span E, Theta(1, p) = sum m_i x_i = Theta(sum m_i a_i (1, v_i)). Since Theta is injective, (1, p) = sum m_i a_i (1, v_i). The first coordinate says sum m_i a_i = 1, and the second says p = sum m_i a_i v_i. So p is an affine combination of the v_i.

Convex position: suppose that v_i is in the convex hull of the points v_j with j in a set s of indices that does not contain i. Take a linear form H with H(x_i) = 0 and H(x_j) > 0 for all j not equal to i. The set K of the points p with H(Theta(1, p)) > 0 is convex, since p -> H(Theta(1, p)) is an affine function. For j in s, H(x_j) = a_j H(Theta(1, v_j)) is positive and a_j > 0, so v_j is in K. Hence v_i is in K, and H(x_i) = a_i H(Theta(1, v_i)) > 0, a contradiction.

=== STATEMENTS
* poly_of_chart : Let I be a finite index set, E a real vector space, Theta : R x R^d -> E a linear isomorphism, x : I -> E a family with HPoly x (the vectors span E, some linear form is positive on all of them, and for each i some linear form is 0 at x_i and positive at all other x_j), v : I -> R^d a family of points and a : I -> R a family of numbers with a_i > 0 and x_i = a_i Theta(1, v_i) for all i. Then v is a polytope: its points are in convex position and their affine span is R^d.
  Reader verdict: FAITHFUL
-/

/-! # One field

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4

namespace Irr

/-! ### 2. The parts of PU6.affine_of_homog for a given chart -/
theorem poly_of_chart {ι : Type} [Fintype ι] {E : Type} [AddCommGroup E] [Module ℝ E] {d : ℕ} (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E) (x : ι → E)
    (hx : PU6.HPoly x) (v : ι → Fin d → ℝ) (a : ι → ℝ) (ha : ∀ i, 0 < a i) (hxv : ∀ i, x i = a i • Θ (1, v i)) : PU6.IsPolytope v := by
  obtain ⟨hspan, -, hvert⟩ := hx
  refine ⟨?_, ?_⟩
  · -- affine span
    rw [eq_top_iff]
    intro p _
    have hp : Θ (1, p) ∈ Submodule.span ℝ (Set.range x) := by rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hp
    obtain ⟨m, hm⟩ := hp
    have h1 : ((1, p) : ℝ × (Fin d → ℝ)) = ∑ i, (m i * a i) • ((1, v i) : ℝ × (Fin d → ℝ)) := by
      apply Θ.injective
      rw [← hm, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      nth_rewrite 1 [hxv i]
      rw [map_smul, smul_smul]
    have h2 : ∑ i, m i * a i = 1 := by
      have := congrArg Prod.fst h1
      rw [Prod.fst_sum] at this
      simpa using this.symm
    have h3 : p = ∑ i, (m i * a i) • v i := by
      have := congrArg Prod.snd h1
      rw [Prod.snd_sum] at this
      simpa using this
    rw [h3, ← Finset.affineCombination_eq_linear_combination _ _ _ h2]
    exact affineCombination_mem_affineSpan h2 v
  · -- convex position
    intro s i hi
    by_contra his
    obtain ⟨H, h1, h2⟩ := hvert i
    have hconv : Convex ℝ {p : Fin d → ℝ | 0 < H (Θ (1, p))} := by
      intro p hp q hq a b ha hb hab
      show 0 < H (Θ (1, a • p + b • q))
      have e : ((1, a • p + b • q) : ℝ × (Fin d → ℝ)) = a • (1, p) + b • (1, q) := by
        apply Prod.ext
        · simp [hab]
        · rfl
      rw [e, map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hp' : 0 < H (Θ (1, p)) := hp
      have hq' : 0 < H (Θ (1, q)) := hq
      rcases ha.lt_or_eq with h | h
      · have := mul_pos h hp'; have := mul_nonneg hb hq'.le; linarith
      · have hb1 : b = 1 := by linarith
        rw [← h, hb1]; linarith
    have hval : ∀ j, H (x j) = a j * H (Θ (1, v j)) := fun j => by
      nth_rewrite 1 [hxv j]; rw [map_smul, smul_eq_mul]
    have hsub : v '' s ⊆ {p : Fin d → ℝ | 0 < H (Θ (1, p))} := by
      rintro _ ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun h => his (h ▸ hj)
      have := h2 j hji
      rw [hval j] at this
      exact (pos_iff_pos_of_mul_pos this).1 (ha j)
    have h3 : 0 < H (Θ (1, v i)) := convexHull_min hsub hconv hi
    have h4 := mul_pos (ha i) h3
    rw [← hval i, h1] at h4
    exact lt_irrefl _ h4

end Irr

end PT4
