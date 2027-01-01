/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Challenge
public import Library.Nineteen.Facets
public import Library.Twenty.EveryNumber

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Projectively unique polytopes with 19 vertices, with 20 vertices, and with each larger number

The paper mentions these results and does not prove them. The proofs are in `Library/Nineteen/` and `Library/Twenty/`; the first comment of each file has its hand proof.

HAND PROOF. (`nineteen`, `twenty`) `PT4.R19.projectively_unique_19` and `PT4.R20.projectively_unique_20`. The definitions of `Challenge.lean` and those of the library have the same text, and Lean compares them by unfolding.
(`nineteen_facets`) `PT4.R19.r19`.
(`every_number`) Let d ≥ 4 and N ≥ d + 15. If N = d + 15, take d - 4 pyramids over the polytope with 19 vertices (`PT4.R19.projectively_unique_all_dim`). If N ≥ d + 16, use `PT4.R20.every_vertex_number_all_dim`, which has the case N = d + 16 from the polytope with 20 vertices, and the cases N ≥ d + 17 from Remark 1.3 (a).

STATEMENTS.
* `nineteen` : there is a projectively unique 4-polytope with exactly 19 vertices.
* `nineteen_facets` : there is one whose facets are exactly the 26 sets of the table `PT4.R19.Tab19`. A facet is a face whose affine hull has dimension 3.
* `twenty` : there is a projectively unique 4-polytope with exactly 20 vertices.
* `every_number` : for each d ≥ 4 and each N ≥ d + 15 there is a projectively unique d-polytope with exactly N vertices. For d = 4 this is each N ≥ 19.

FIDELITY. "Polytope" and "projectively unique" are `IsPolytope` and `ProjectivelyUnique` of `Challenge.lean`, as in Theorem 1.1. There is no hypothesis, and no published theorem is used.
Not stated: that no polytope has a smaller number of vertices, the face numbers of the polytopes, and a list of the facets of the polytope with 20 vertices.
-/

namespace UniquePolytopes.VertexNumbers

open UniquePolytopes.Challenge

/-- There is a projectively unique 4-polytope with exactly 19 vertices. -/
theorem nineteen : ∃ v : Fin 19 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v := PT4.R19.projectively_unique_19

/-- There is a projectively unique 4-polytope with 19 vertices whose facets are exactly the 26 sets of the table. A facet is a face whose affine hull has dimension 3. -/
theorem nineteen_facets : ∃ v : Fin 19 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧
    ∀ Z : Set (Fin 19), (IsFace v Z ∧ Module.finrank ℝ (vectorSpan ℝ (v '' Z)) = 3) ↔ ∃ f < 26, ∀ i : Fin 19, i ∈ Z ↔ (i : ℕ) ∈ PT4.R19.Tab19.getD f [] := PT4.R19.r19

/-- There is a projectively unique 4-polytope with exactly 20 vertices. -/
theorem twenty : ∃ v : Fin 20 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v := PT4.R20.projectively_unique_20

/-- For each d ≥ 4 and each N ≥ d + 15 there is a projectively unique d-polytope with exactly N vertices. -/
theorem every_number (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : d + 15 ≤ N) : ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v := by
  rcases Nat.eq_or_lt_of_le hN with h | h
  · subst h; exact PT4.R19.projectively_unique_all_dim d hd
  · exact PT4.R20.every_vertex_number_all_dim d hd N h

end UniquePolytopes.VertexNumbers
