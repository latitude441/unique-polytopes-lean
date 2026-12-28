/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UniquePolytopes.Remarks.S1_3

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Remark 1.3 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

labellings_le. A labelled type is the family of the vertex sets of the faces of a polytope whose vertices have the names 0, .., N - 1. Let t be a type, and let q be a polytope of the type t. If p is a polytope of the type t, then there is a permutation s of the names such that Z is a face of p if and only if s(Z) is a face of q. So the labelled type of p is determined by s. There are N! permutations. So t has at most N! labellings. Each labelled type is a labelling of the type of its polytope. So the number of the labelled types is at most N! times the number of the types (labelled_le of the module on Remark 1.3).

=== STATEMENTS
* labellings : (definition) The set of the labelled types of all polytopes of the type t.
* labellings_le : Let N and d be natural numbers. Each type t of d-polytopes with N vertices has at most N! labellings. Each labelled type is a labelling of some type. The number of the labelled types is at most N! times the number of the types.
  Reader verdict: STRONGER than the sentence "Each type has at most N! labellings": all N and d, and the bound for the total number too.

No published theorem enters as a hypothesis.

=== PRINTED TEXT
There are at least (N!)^(2-o(1)) labelled types of 4-polytopes with N vertices. Each type has at most N! labellings, so this gives at least N^((1-eps)N) types without labels for all sufficiently large N.

=== FIDELITY
What Lean states: the sentence "Each type has at most N! labellings", for all N and d, and the bound for the total number. Not stated: parts (a) and (b) of the remark, for which the printed text names another paper. The module ComparisonDimFour has the numbers that follow from the cited lower bound, for d = 4, and part (b) for d = 4.
Fidelity: the reader verdict above.
-/

set_option autoImplicit false

namespace UniquePolytopes.Remark13

open PU6 (IsPolytope IsFace IsCombIso CombEquiv)

/-- The labellings of the type `t`: the labelled types of the polytopes of the type `t`. -/
def labellings {N d : ℕ} (t : Types N d) : Set (Set (Set (Fin N))) := {L | ∃ p : Pol N d, (⟦p⟧ : Types N d) = t ∧ L = {Z | IsFace p.1 Z}}

/-- **Remark 1.3, the step "each type has at most `N!` labellings"**, for one type `t`. Each labelled type is a labelling of a type, and so there are at most `N!` times as many labelled types as types. -/
theorem labellings_le (N d : ℕ) :
    (∀ t : Types N d, (labellings t).Finite ∧ (labellings t).ncard ≤ N.factorial) ∧ (⋃ t : Types N d, labellings t) = Labelled N d ∧ labelledNumber N d ≤ N.factorial * typeNumber N d := by
  refine ⟨fun t => ?_, ?_, labelled_le N d⟩
  · obtain ⟨q, rfl⟩ := Quotient.exists_rep t
    have h1 : labellings (⟦q⟧ : Types N d) ⊆ Set.range fun σ : Equiv.Perm (Fin N) => {Z : Set (Fin N) | IsFace q.1 (σ '' Z)} := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨σ, hσ⟩ : CombEquiv p.1 q.1 := Quotient.exact hp
      exact ⟨σ, Set.ext fun Z => (hσ Z).symm⟩
    have h2 := Set.finite_range fun σ : Equiv.Perm (Fin N) => {Z : Set (Fin N) | IsFace q.1 (σ '' Z)}
    refine ⟨h2.subset h1, (Set.ncard_le_ncard h1 h2).trans ?_⟩
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans (le_of_eq ?_)
    rw [Set.ncard_univ, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  · ext L
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨_, p, -, rfl⟩; exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨⟦p⟧, p, rfl, rfl⟩

end UniquePolytopes.Remark13
