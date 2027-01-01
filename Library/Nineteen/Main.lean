/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Nineteen.Polytopes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.Main: a projectively unique 4-polytope with 19 vertices.
SOURCE: a longer proof in words that is not in this repository; the words IsPolytope and ProjectivelyUnique are those of Library.DimSix.Main, as for 20 vertices (Library.Twenty.Main) and
21 vertices (Library.TwentyOne.Main).
HAND PROOF. `unique19` (Library.Nineteen.Uniqueness) gives the uniqueness of the vector configuration up to a linear isomorphism and positive factors; `model19` (Library.Nineteen.Existence) gives the existence;
Library.Nineteen.Polytopes passes to the words of Library.DimSix.Main.
FIDELITY. `projectively_unique_19` has no hypothesis: 19 points of R^4 that are the vertices of a 4-polytope, and each 4-polytope with the same face lattice is a projective image, in the
definitions of Library.DimSix.Main. Not stated here: the facets (they are in Library.Nineteen.Facets), the f-vector, a trivial symmetry group.
-/

namespace PT4
namespace R19

/-- **A projectively unique 4-polytope with 19 vertices** -/
theorem projectively_unique_19 : ∃ p : Fin 19 → Fin 4 → ℝ, PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p :=
  exists_unique19 unique19

/-- d + 15 vertices in each dimension d >= 4 -/
theorem projectively_unique_all_dim (d : ℕ) (hd : 4 ≤ d) : ∃ p : Fin (d + 15) → Fin d → ℝ, PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p :=
  exists_all_dim unique19 d hd

end R19
end PT4
