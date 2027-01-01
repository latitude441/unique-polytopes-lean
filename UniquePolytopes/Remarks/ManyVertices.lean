/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.ShortProofs.Slack

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Projectively unique 4-polytopes with more than 32 vertices

## Hand proof

`slack_not_toric_of_many`. Let P be a 4-polytope with N vertices whose slack ideal is toric. The ideal is the kernel of a map that carries each unknown to a monomial. Put 1 for each variable of the monomials: the ideal
is zero at the matrix with the entry 1 at each non-incidence and 0 at each incidence. So this matrix has rank at most 5, and at most five of its rows determine all rows, hence all columns. The columns have the entries
0 and 1, and they are different, because a vertex is determined by the facets that contain it. So N is at most 2^5 = 32. (This is the bound `toric_vertices_le`.)

`infinitely_many_not_toric`. By Theorem 1.1 for each N ≥ 384 there is a projectively unique 4-polytope with N vertices. Take N = 384 + t for t = 0, 1, 2, ... The numbers of vertices are different, so no two of these
polytopes have the same type. Each has more than 32 vertices, so its slack ideal is not toric.

## Fidelity statement

Fidelity (verdicts of a reader who did not write the file): `infinitely_many_not_toric` STRONGER: one polytope for each number of vertices from 384 on, pairwise of different type. `slack_not_toric_of_many` STRONGER: it holds for every
4-polytope with more than 32 vertices; it is the part of the printed text on the slack ideals only.

Printed (Section 12, after Proposition 12.9): "By Theorem 1.1 there are infinitely many types of projectively unique 4-polytopes with more than 32 vertices. The proof of Proposition 12.9 (b) excludes such a number of vertices for a toric slack ideal. So their slack ideals are not toric."

Lean states two things. (1) For each 4-polytope with more than 32 vertices the slack ideal is not toric. (2) There is a sequence v_0, v_1, ... of projectively unique 4-polytopes, v_t with 384 + t > 32 vertices, no two
combinatorially equivalent, and no slack ideal of them is toric. Differences: (1) does not ask for projective uniqueness, so it is more general; "infinitely many types" is a sequence of polytopes with pairwise different
types. The definitions of polytope, type, projective uniqueness, slack ideal and toric ideal are those of the numbered statements of the paper.
-/

namespace UniquePolytopes.Remarks

open PU6 (IsPolytope ProjectivelyUnique CombEquiv)
open PL.F2 (slackIdeal IsToric)

/-- The slack ideal of a 4-polytope with more than 32 vertices is not toric. -/
theorem slack_not_toric_of_many {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : IsPolytope v) (hN : 32 < Fintype.card ι) :
    ¬ IsToric (slackIdeal v) :=
  fun hT => absurd (ShortProofs.Slack.toric_vertices_le hv hT) (by omega)

/-- **Section 12, after Proposition 12.9.** Infinitely many types of projectively unique 4-polytopes with more than 32 vertices, all with slack ideals that are not toric. -/
theorem infinitely_many_not_toric :
    (∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ), IsPolytope v → 32 < Fintype.card ι → ¬ IsToric (slackIdeal v)) ∧
    ∃ v : ∀ t : ℕ, Fin (384 + t) → Fin 4 → ℝ,
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t) ∧ 32 < Nat.card (Fin (384 + t)) ∧ ¬ IsToric (slackIdeal (v t))) ∧
      ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) := by
  refine ⟨fun ι _ v hv hN => slack_not_toric_of_many hv hN, ?_⟩
  choose v h1 h2 using fun t : ℕ => (UniquePolytopes.thm_main 4 le_rfl).1 (384 + t) (by omega)
  refine ⟨v, fun t => ⟨h1 t, h2 t, by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega,
    slack_not_toric_of_many (h1 t) (by rw [Fintype.card_fin]; omega)⟩, ?_⟩
  rintro s t hst ⟨σ, -⟩
  have h := Fintype.card_congr σ
  rw [Fintype.card_fin, Fintype.card_fin] at h
  omega

end UniquePolytopes.Remarks

#print axioms UniquePolytopes.Remarks.slack_not_toric_of_many
#print axioms UniquePolytopes.Remarks.infinitely_many_not_toric
