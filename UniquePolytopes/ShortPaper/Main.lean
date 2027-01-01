/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Challenge
public import UniquePolytopes.Statements
public import UniquePolytopes.Remarks.LeastField

@[expose] public section

/-!
# The main theorems of the short paper

Paper: W. J. Cahill, *Projectively unique polytopes in every dimension at least four*, version 2, December 2026. The names carry the printed numbers.
The definitions are those of `UniquePolytopes.Challenge`; only that namespace, without its older propositions, is used here.

HAND PROOF. Each theorem is a theorem of the library with the definitions of `UniquePolytopes.Challenge`, which unfold to those of `Library/`.
(1.1) `thm_main`: for `N ≥ 384` write `N = 8n + r` with `n ≥ 48` prime to `5`; the polytope `P_{n,T}` with `|T| = r` is projectively unique with `N` vertices; `d - 4` pyramids give dimension `d`; polytopes with different numbers of vertices have different types.
(1.2) `thm_field`: for each `b` there is such a polytope with at least `b` vertices; take more and more vertices.
(1.3) `thm_flag_false`, with `isPyramid_iff`: for the polytopes `P(a,b)` the number `4(f_0 + f_3) - f_03` is at least `ab - 102a - 84b - 1190`, which is not bounded.
(3.4) `thm_PnT`: chords that are parallel make the two polar polygons affine images of the regular `n`-gon, and the caps fix all other data.
(4.1) `thm_count`: count the sets `T` of a fixed size; at most `N^8` of them give one type.
(8.3) `Strength.least_field` and `Strength.least_fields_of_dim_four`: the normal form of the matrix of coordinates in a basis of vertices does not change under factors of rows and columns; its entries generate the least field; the second part uses (1.2).

FIDELITY. A polytope is the family of its vertices. "Infinitely many types" is a sequence of polytopes of pairwise different types; "at least x" is a list of `K ≥ x` polytopes. A real number field is a subfield of `ℝ` of finite degree over `ℚ`. A facet is a face of dimension `d - 1`.
-/

namespace UniquePolytopes.ShortPaper

open UniquePolytopes.Challenge Matrix

/-- For a polytope the two definitions of a pyramid agree. -/
theorem isPyramid_iff {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) : IsPyramid v ↔ PT4FlagP.IsPyramid v := by
  constructor
  · rintro ⟨F, i, h⟩
    exact ⟨i, (PT4Fin.isFacet_iff v hv _).2 (h ▸ F.2)⟩
  · rintro ⟨i, h⟩
    exact ⟨⟨_, (PT4Fin.isFacet_iff v hv _).1 h⟩, i, rfl⟩

/-- The two equations that define `v_t` in the paper. -/
theorem vertex_spec {n : ℕ} (hn : 7 ≤ n) (t : ZMod n) : a t ⬝ᵥ vertex t = 1 ∧ a (t + 1) ⬝ᵥ vertex t = 1 :=
  haveI : NeZero n := ⟨by omega⟩
  PT4.Lnk.v_spec hn t

/-- **Theorem 1.1.** Let `d ≥ 4`. For each `N ≥ 384 + (d - 4)` there is a projectively unique `d`-polytope with exactly `N` vertices.
Hence there are infinitely many combinatorial types of projectively unique `d`-polytopes. -/
theorem theorem_1_1 (d : ℕ) (hd : 4 ≤ d) :
    (∀ N : ℕ, 384 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v) ∧
      InfinitelyManyTypes (d := d) fun v => ProjectivelyUnique v := UniquePolytopes.thm_main d hd

/-- **Theorem 1.2.** Let `K` be a real number field, that is, a subfield of `ℝ` of finite degree over `ℚ`. There are infinitely many combinatorial
types of projectively unique `4`-polytopes `P` with the following property: for each subfield `L` of `ℝ`, the polytope `P` has a realization over
`L` if and only if `K ⊆ L`. -/
theorem theorem_1_2 (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) :
    InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L := UniquePolytopes.thm_field K hK

/-- **Theorem 1.3.** Let `f_0` and `f_3` be the numbers of vertices and of facets of a `4`-polytope, and let `f_03` be the number of pairs of a facet
and a vertex on it. A count of variables and equations suggests `f_03 ≥ 4 (f_0 + f_3) - 24` for projectively unique `4`-polytopes that are not
pyramids; this is the inequality (1.1) of the paper. It is false, with any constant: for each integer `k ≥ 0` there is a projectively unique
`4`-polytope that is not a pyramid and has `f_03 + k < 4 (f_0 + f_3)`, and for each real constant `C` the inequality
`f_03 ≥ 4 (f_0 + f_3) - C` fails for infinitely many types of projectively unique `4`-polytopes that are not pyramids. -/
theorem theorem_1_3 :
    (∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
        f03 v + k < 4 * (f0 v + f3 v)) ∧
      ∀ C : ℝ, InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
        ¬ ((f03 v : ℝ) ≥ 4 * (f0 v + f3 v) - C) := by
  refine ⟨fun k => ?_, fun C => ?_⟩
  · obtain ⟨ι, fι, v, h1, h2, h3, h4⟩ := UniquePolytopes.thm_flag_false.1 k
    exact ⟨ι, fι, v, h1, h2, fun h => h3 ((isPyramid_iff v h1).1 h), h4⟩
  · obtain ⟨V, fV, v, h, hne⟩ := UniquePolytopes.thm_flag_false.2 C
    refine ⟨V, fV, v, fun t => ?_, hne⟩
    obtain ⟨h1, h2, h3, h4⟩ := h t
    exact ⟨h1, h2, fun h => h3 ((isPyramid_iff (v t) h1).1 h), h4⟩

/-- **Theorem 3.4.** Let `n ≥ 42` be prime to `5`, and let `T` be an allowed set of cells. Then `P_{n,T}` has exactly `8n + |T|` vertices and is
projectively unique: the points are the vertices of their convex hull, there are `8n + |T|` of them, and the polytope that they form is
projectively unique. The `8n` vertices are the `2n` of the two polygons and `6n` caps. Theorem 1.1 in dimension four comes from these polytopes
with `n ≥ 48`, so `8n ≥ 384`; each higher dimension adds a pyramid, and so one vertex. -/
theorem theorem_3_4 (n : ℕ) (hn : 42 ≤ n) (h5 : n.Coprime 5) (T : Finset (ZMod n × ZMod n)) (hT : Allowed T) :
    (convexHull ℝ (points T)).extremePoints ℝ = points T ∧ (points T).ncard = 8 * n + T.card ∧
      ∃ (ι : Type) (_ : Fintype ι) (p : ι → Fin 4 → ℝ), Set.range p = points T ∧ IsPolytope p ∧ ProjectivelyUnique p := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨h1, h2, p, h3, h4, h5'⟩ := thm_PnT hn h5 T hT
  exact ⟨h1, h2, _, inferInstance, p, h3, h4, h5'⟩

/-- **Proposition 4.1.** Let `d ≥ 4` and `ε > 0`. For all sufficiently large `N` there are at least `N ^ ((1 - ε) N)` projectively unique
`d`-polytopes with exactly `N` vertices, no two of them combinatorially equivalent. -/
theorem proposition_4_1 (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((1 - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) := UniquePolytopes.thm_count d hd ε hε

/-- **Proposition 8.3.** Each projectively unique polytope has a least field of realization, and it is a real number field: a subfield `K` of `ℝ` of
finite degree over `ℚ` such that, for each subfield `L` of `ℝ`, the polytope has a realization over `L` if and only if `K ⊆ L`. In dimension `4` the
least fields of realization of the projectively unique polytopes are exactly the real number fields, and each of them belongs to infinitely many
combinatorial types. -/
theorem proposition_8_3 :
    (∀ (d : ℕ) (ι : Type) [Fintype ι] (v : ι → Fin d → ℝ), IsPolytope v → ProjectivelyUnique v →
      ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) ∧
    ∀ K : Subfield ℝ,
      ((∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧
          ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) ↔ FiniteDimensional ℚ K) ∧
        (FiniteDimensional ℚ K →
          InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) := ⟨fun _ _ _ v hv hu => UniquePolytopes.Strength.least_field v hv hu, UniquePolytopes.Strength.least_fields_of_dim_four⟩

end UniquePolytopes.ShortPaper
