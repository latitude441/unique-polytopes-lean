/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Twenty.Main
public import Library.TwentyOne.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Twenty.EveryNumber: every vertex number from 20 on.
SOURCE: Library.Twenty.Main (v = 20, and v = d + 16) and Library.TwentyOne.Main (v >= 21, and v >= d + 17).
HAND PROOF. Two cases. FIDELITY. The same definitions IsPolytope and ProjectivelyUnique (Library.DimSix.Main) in both.
-/

namespace PT4
namespace R20

/-- in dimension d >= 4: every vertex number v >= d + 16 -/
theorem every_vertex_number_all_dim (d : ℕ) (hd : 4 ≤ d) (v : ℕ) (hv : d + 16 ≤ v) : ∃ p : Fin v → Fin d → ℝ, PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p := by
  rcases Nat.eq_or_lt_of_le hv with h | h
  · subst h; exact projectively_unique_all_dim d hd
  · exact T21.every_vertex_number_all_dim d hd v h

/-- **Every vertex number from 20 on**: for each v >= 20 there is a projectively unique 4-polytope with exactly v vertices -/
theorem every_vertex_number (v : ℕ) (hv : 20 ≤ v) : ∃ p : Fin v → Fin 4 → ℝ, PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p :=
  every_vertex_number_all_dim 4 le_rfl v hv

end R20
end PT4
