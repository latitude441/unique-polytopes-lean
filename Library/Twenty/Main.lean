/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Twenty.Uniqueness
public import Library.Twenty.Polytopes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Twenty.Main: a projectively unique 4-polytope with 20 vertices.
SOURCE: a longer proof in words that is not in this repository (construction (1), last section); the words IsPolytope and ProjectivelyUnique are those of Library.DimSix.Main, as for 21 vertices (Library.TwentyOne.Main).
HAND PROOF. `std` and `fin20` (Library.Twenty.Uniqueness) give the uniqueness of the vector configuration up to a linear isomorphism and positive factors (`unique20`);
`model20` gives the existence; Library.Twenty.Polytopes passes to the words of Library.DimSix.Main.
FIDELITY. `projectively_unique_20` has no hypothesis: 20 points of R^4 that are the vertices of a 4-polytope, and each 4-polytope with the same face lattice is a projective
image, in the definitions of Library.DimSix.Main. Not stated: the number of facets (28), completeness of the facet list, the f-vector.
-/

namespace PT4
namespace R20
open T21

/-- **The uniqueness of the vector configuration** -/
theorem unique20 : Unique20 := by
  intro x h x' h' R R'
  obtain ⟨c, hc, S⟩ := std ⟨h, R⟩
  obtain ⟨c', hc', S'⟩ := std ⟨h', R'⟩
  obtain ⟨e, he⟩ := fin20 S S'
  have k : ∀ v, ∃ d : ℝ, v < 20 → 0 < d ∧ x' v = d • e (x v) := by
    intro v
    by_cases hv : v < 20
    · obtain ⟨d, hd, k⟩ := he v hv
      refine ⟨(c' v)⁻¹ * (d * c v), fun _ => ⟨mul_pos (inv_pos.mpr (hc' v)) (mul_pos hd (hc v)), ?_⟩⟩
      have k' : c' v • x' v = d • e (c v • x v) := k
      rw [map_smul, smul_smul] at k'
      rw [mul_smul, ← k', smul_smul, inv_mul_cancel₀ (hc' v).ne', one_smul]
    · exact ⟨0, fun h0 => absurd h0 hv⟩
  choose d hd using k
  exact ⟨e, d, hd⟩

/-- **A projectively unique 4-polytope with 20 vertices** -/
theorem projectively_unique_20 : ∃ p : Fin 20 → Fin 4 → ℝ, PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p :=
  exists_unique20 unique20

/-- d + 16 vertices in each dimension d >= 4 -/
theorem projectively_unique_all_dim (d : ℕ) (hd : 4 ≤ d) : ∃ p : Fin (d + 16) → Fin d → ℝ, PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p :=
  exists_all_dim unique20 d hd

end R20
end PT4
