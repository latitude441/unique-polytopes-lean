/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Challenge
public import Library.PaperForms.MainTheorems
public import Library.Rational.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem 1.1: rational projectively unique polytopes with each number of vertices from 105 + (d - 4) on

The printed theorem of a longer version of the paper, which is not published. Its proof is in Section 14 of that version and in `Library/Rational/`; the first comment of each file there, or the comment before a theorem, has the hand proof.

CREDIT. The integer grid, the quadratic functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler, *Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3. There the points of the grid are the vertices. Here, as in Section 14 of the paper, the functions are the vertices and the points of the grid are linear forms.

HAND PROOF. (`rational_every_number`) This is `RatPU.rational_every_vertex_number_all_dim`. The definitions of `Challenge.lean` and those of the library have the same text, and Lean compares them by unfolding.
(`rational_every_number_four`) The case d = 4.
(`theorem_1_1`) The first part is `rational_every_number`. For the second part let b be a natural number and take the polytope with 105 + (d - 4) + b vertices. So there are such polytopes with arbitrarily many vertices, and polytopes with different numbers of vertices have different combinatorial types (`PL.U1.types_of_sizes`).

STATEMENTS.
* `rational_every_number` : for each d ≥ 4 and each N ≥ 105 + (d - 4) there are N points of ℝ^d with rational coordinates that are the vertices of a projectively unique d-polytope.
* `rational_every_number_four` : the same for d = 4 and each N ≥ 105.
* `theorem_1_1` : Theorem 1.1 as printed. The infinitely many types of the second part have rational vertices too.

FIDELITY. "Polytope", "projectively unique" and "infinitely many types" are `IsPolytope`, `ProjectivelyUnique` and `InfinitelyManyTypes` of `Challenge.lean`. "Rational coordinates": each coordinate of each vertex is the image of a rational number. Projective uniqueness is among all real polytopes, not only among the rational ones. There is no hypothesis, and no published theorem is used.
`Theorem_1_1` of `Challenge.lean` is the printed theorem; `theorem_1_1` of this file implies it (`Solution.lean`). `Theorem_1_1_version_1` there is the theorem of version 1 of the paper: each N ≥ 384 + (d - 4), without a statement on the coordinates. `first_version` shows that `theorem_1_1` implies it too.
Not stated: that 105 is the smallest possible number.
-/

namespace UniquePolytopes.RationalVertexNumbers

open UniquePolytopes.Challenge

/-- For each d ≥ 4 and each N ≥ 105 + (d - 4) there is a projectively unique d-polytope with exactly N vertices, and all its vertices have rational coordinates. -/
theorem rational_every_number (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : 105 + (d - 4) ≤ N) :
    ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧ ∀ i k, ∃ q : ℚ, v i k = q := by
  obtain ⟨v, hq, hv, hu⟩ := RatPU.rational_every_vertex_number_all_dim d hd N hN
  exact ⟨v, hv, hu, hq⟩

/-- For each N ≥ 105 there is a projectively unique 4-polytope with exactly N vertices, and all its vertices have rational coordinates. -/
theorem rational_every_number_four (N : ℕ) (hN : 105 ≤ N) :
    ∃ v : Fin N → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧ ∀ i k, ∃ q : ℚ, v i k = q := by
  obtain ⟨v, hq, hv, hu⟩ := RatPU.rational_every_vertex_number N hN
  exact ⟨v, hv, hu, hq⟩

/-- **Theorem 1.1.** Let `d ≥ 4`. For each `N ≥ 105 + (d - 4)` there is a projectively unique `d`-polytope with exactly `N` vertices, and all its vertices have rational coordinates. Hence there are infinitely many combinatorial types of projectively unique `d`-polytopes; the ones that this theorem gives have rational vertices. -/
theorem theorem_1_1 (d : ℕ) (hd : 4 ≤ d) :
    (∀ N : ℕ, 105 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧ ∀ i k, ∃ q : ℚ, v i k = q) ∧
      InfinitelyManyTypes (d := d) fun v => ProjectivelyUnique v ∧ ∀ i k, ∃ q : ℚ, v i k = q := by
  refine ⟨rational_every_number d hd, ?_⟩
  refine PL.U1.types_of_sizes (fun _ _ v => IsPolytope v ∧ ProjectivelyUnique v ∧ ∀ i k, ∃ q : ℚ, v i k = q) fun b => ?_
  obtain ⟨v, hv⟩ := rational_every_number d hd (105 + (d - 4) + b) (by omega)
  exact ⟨_, inferInstance, v, by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega, hv⟩

/-- Theorem 1.1 implies the theorem of version 1 of the paper, `Theorem_1_1_version_1` of `Challenge.lean`. -/
theorem first_version : Theorem_1_1_version_1 := fun d hd =>
  ⟨fun N hN => let ⟨v, hv, hu, _⟩ := rational_every_number d hd N (by omega); ⟨v, hv, hu⟩,
   let ⟨V, f, v, h, ht⟩ := (theorem_1_1 d hd).2; ⟨V, f, v, fun t => ⟨(h t).1, (h t).2.1⟩, ht⟩⟩

end UniquePolytopes.RationalVertexNumbers
