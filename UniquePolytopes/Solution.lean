/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UniquePolytopes.Challenge
import UniquePolytopes.RationalVertexNumbers
import UniquePolytopes.Statements

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorems 1.1 and 1.2 (and Theorem 1.1 of version 1), Remark 1.3 (a) and (b), and Theorems 1.4, 1.5 and 3.4 of the paper Projectively unique polytopes in every dimension at least four: their number and their fields of realization.

The file connects two lists of definitions. UniquePolytopes.Challenge states the theorems with its own definitions, made only from the basic library. The files of the library use the same definitions under other names. They unfold to the same terms, so a theorem for one list is a theorem for the other. The only exception is the notion of a pyramid: one list asks for a facet as a face of dimension d-1 that has all vertices but one, the other for a maximal proper face of this kind. For a polytope both notions of a facet agree (isFacet_iff), so both notions of a pyramid agree (isPyramid_iff).

theorem_1_1. The first part is rational_every_number of RationalVertexNumbers.lean, whose proof is in Library/Rational/ and in Section 14 of the paper. The second part is a weaker form of the second part of theorem_1_1 of that file: there the infinitely many types have rational vertices too.

theorem_1_1_version_1. It is thm_main. For N >= 384 write N = 8n + r with n >= 48 prime to 5 and 0 <= r <= 15. The polytope P_(n,T) with |T| = r optional caps is a projectively unique 4-polytope with exactly N vertices. A pyramid over a projectively unique polytope is projectively unique and has one vertex more; d-4 pyramids give dimension d. So every N >= 384 + (d-4) occurs. Polytopes with different numbers of vertices have different combinatorial types, so there are infinitely many types.

theorem_1_2. It follows from thm_strong_dim. For each e > 0 and all large N there are at least N^((D-e)N) pairwise inequivalent projectively unique d-polytopes with N vertices, where D = d*([d/2] - 1). For d >= 4 we have [d/2] >= 2, so D >= d >= 4, and N^x grows with x for N >= 1. So there are at least N^((4-e)N) of them. This is not the printed argument, which takes pyramids over the 4-polytopes of Proposition 11.6. The theorem `count_four` in `Separate.lean` has the same statement, and its proof is the printed one; it cannot be imported here, for the reason in the first comment of that file.

theorem_1_4. It is thm_field. For a real number field K and each b there is a projectively unique 4-polytope with at least b vertices that has a realization over a subfield L of R if and only if K is contained in L (real_fields_many). Choose such polytopes with more and more vertices. They have different types.

remark_1_3_a. It is thm_strong_hub. There are projectively unique 4-polytopes with 21 vertices, with 22 vertices and, from one more family, with each larger number of vertices. A pyramid over a projectively unique polytope is projectively unique and has one vertex more and one dimension more. So each number N >= d + 17 occurs in dimension d. The paper prints this statement without a proof.

remark_1_3_b. It is thm_strong_dim. In dimension d the caps can be put into disjoint boxes, with an independent choice of a position in each box. This gives at least N^((E - e/2)N) polytopes with N named vertices, where E = d*([d/2] - 1). They are projectively unique, so a type fixes the polytope up to a projective map, and a projective map is fixed by the images of a bounded number of vertices. So at most N^c of the choices have one type, where c depends only on d. The division by N^c leaves at least N^((E-e)N) types for all large N. The paper prints this statement without a proof.

theorem_1_5_a. It is thm_flag_false, together with isPyramid_iff. The polytopes P(a,b) of Section 12 are projectively unique and are not pyramids, and 4(f_0 + f_3) - f_03 >= ab - 102a - 84b - 1190. For a = b = k + 400 the right side is k^2 + 614k + 84410 > k. For a given real C, all large k give 4(f_0 + f_3) - f_03 > C, and the numbers of the vertices are different, so the types are different.

theorem_1_5_b. It is thm_flag_iso, together with isPyramid_iff. Consider the equations a_F . x_i = 0 for all incident pairs, in the 5(f_0 + f_3) complex coordinates of vectors x_i and forms a_F. Fix five independent vertices (25 equations). Join a vertex and a facet if they are not incident; this graph is connected, because the polytope is not a pyramid. Fix the values a_F . x_i on the edges of a spanning tree (f_0 + f_3 - 1 equations). By Krull's height theorem the dimension of the solution set at the given point is at least 5(f_0 + f_3) - f_03 - 25 - (f_0 + f_3 - 1) = 4(f_0 + f_3) - f_03 - 24. If the polytope is isolated over C, this dimension is 0. So 4(f_0 + f_3) - 24 <= f_03.

theorem_3_4. It is thm_PnT. The holes of the caps are disjoint, and no rim cell is in a hole. So for each named point there are open cells whose forms are 0 at this point, are >= 0 at all named points and have only the line of this point as common kernel. So the 8n + |T| named points are different and are the vertices of their convex hull. For a second polytope Q with the same face lattice the caps force the two spaces V and U of dimension 3 that meet in a line, and parallel chords show that the two polar polygons are affine images of the regular n-gon. So one linear bijection carries the facet forms of Q at all open cells to those of P_(n,T). It carries each vertex of Q to a positive multiple of the vertex with the same name, because the forms that are 0 at a vertex determine it.

=== STATEMENTS
* theorem_1_1 : For every natural number d >= 4: for every natural number N >= 105 + (d-4) there is a list of N points in R^d, each coordinate of each point a rational number, which are the vertices of a d-polytope that is projectively unique; and there is a sequence of projectively unique d-polytopes, indexed by the natural numbers, no two of them combinatorially equivalent.
  Reader verdict: none for this statement. An AI system wrote the printed theorem again in Lean with sets in place of lists, and Lean proved that text from this theorem's sources (`AsPrinted.lean`). No separate reader has compared the two with the print.
* theorem_1_1_version_1 : For every natural number d >= 4: for every natural number N >= 384 + (d-4) there is a list of N points in R^d which are the vertices of a d-polytope (the points are in convex position and span R^d affinely) that is projectively unique; and there is a sequence of projectively unique d-polytopes, indexed by the natural numbers, no two of them combinatorially equivalent. A polytope is projectively unique if every isomorphism from its face lattice to the face lattice of a d-polytope (a bijection of the vertices that carries faces to faces in both directions) is induced by a projective map: a linear bijection of R x R^d carries each vector (1,v_i) to a positive multiple of (1, image of v_i).
  Reader verdict: FAITHFUL
* theorem_1_2 : For every natural number d >= 4 and every real e > 0 there is N_0 such that for every natural number N >= N_0 there are a natural number K >= N^((4-e)*N) (real power) and a list of K projectively unique d-polytopes with exactly N vertices each, no two of them combinatorially equivalent. The number N_0 depends on d and e.
  Reader verdict: FAITHFUL
* theorem_1_4 : For every subfield K of R of finite degree over Q there is a sequence of projectively unique 4-polytopes, indexed by the natural numbers, no two of them combinatorially equivalent, such that for each polytope P of the sequence and each subfield L of R: P has a realization over L (a 4-polytope with an isomorphic face lattice and with all vertex coordinates in L) if and only if K is contained in L.
  Reader verdict: FAITHFUL
* remark_1_3_a : For every natural number d >= 4 and every natural number N >= d + 17 there is a projectively unique d-polytope with exactly N vertices. For d = 4 this is each N >= 21. The sentence for d = 4 is a separate clause of `Remark13.remark_1_3_a` in `Remarks/S1_3b.lean`.
  Reader verdict: SAME. Compared with part (a); the case d = 4 is contained in it.
* remark_1_3_b : For every natural number d >= 4 and every real e > 0 there is N_0 such that for every natural number N >= N_0 there are a natural number K >= N^((d*([d/2] - 1) - e)*N) and a list of K projectively unique d-polytopes with exactly N vertices each, no two of them combinatorially equivalent.
  Reader verdict: SAME. Compared with part (b).
* theorem_1_5_a : (1) For every natural number k there is a projectively unique 4-polytope that is not a pyramid, with f_03 + k < 4(f_0 + f_3). (2) For every real C there is a sequence of projectively unique 4-polytopes that are not pyramids, no two of them combinatorially equivalent, for none of which 4(f_0 + f_3) - C <= f_03.
  Reader verdict: SAME.
* theorem_1_5_b : For every 4-polytope that is not a pyramid and is isolated over C (Definition 12.1), 4(f_0 + f_3) - 24 <= f_03.
  Reader verdict: SAME.
* theorem_3_4 : Let n >= 42 be prime to 5 and let T be a set of cells as in Section 3. The points v_t, u_r and the caps are exactly the extreme points of their convex hull, there are 8n + |T| of them, and the polytope with these vertices is projectively unique.
  Reader verdict: SAME.

Differences from the printed text. (1) A polytope is the family of its vertices; "exactly N vertices" is the number of the names, and different names have different points. (2) "Infinitely many types" is a sequence of polytopes of pairwise different types, and "at least x types" is a list of K >= x polytopes of pairwise different types. (3) A real number field is a subfield of R of finite degree over Q. (4) A facet is a face of dimension d-1, and a pyramid is a polytope with a facet that contains all vertices but one. (5) In theorem_1_5_b "isolated over C" is asked for one choice of the facet forms; by `definition_12_1` in `Remarks/Definitions.lean` the choice has no effect. (6) Remark 1.3 is proved here, although the paper does not prove it.
-/

/-!
# Proofs of the theorems of `Challenge.lean`

Each theorem has as its type the statement of `Challenge.lean`. The definitions there and those of `Library/` unfold to the same terms, except for
the pyramids: `Challenge.lean` asks for a face of dimension `d - 1`, and `Library/` for a maximal proper face (`isPyramid_iff`).
-/

namespace UniquePolytopes.Solution

open UniquePolytopes.Challenge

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

theorem theorem_1_1 : Theorem_1_1 := fun d hd =>
  ⟨RationalVertexNumbers.rational_every_number d hd,
   let ⟨V, f, v, h, ht⟩ := (RationalVertexNumbers.theorem_1_1 d hd).2; ⟨V, f, v, fun t => ⟨(h t).1, (h t).2.1⟩, ht⟩⟩

theorem theorem_1_1_version_1 : Theorem_1_1_version_1 := fun d hd => thm_main d hd

theorem theorem_1_2 : Theorem_1_2 := by
  intro d hd ε hε
  obtain ⟨N₀, h⟩ := thm_strong_dim d hd ε hε
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  obtain ⟨K, v, hK, hv⟩ := h N ((le_max_left _ _).trans hN)
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have h2 : (2 : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d / 2 by omega)
  have h3 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨K, v, (Real.rpow_le_rpow_of_exponent_le h1 (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg N))).trans hK, hv⟩

theorem remark_1_3_a : Remark_1_3_a := fun d hd N hN => thm_strong_hub d hd N hN

theorem remark_1_3_b : Remark_1_3_b := fun d hd ε hε => thm_strong_dim d hd ε hε

theorem theorem_1_4 : Theorem_1_4 := fun K hK => thm_field K hK

theorem theorem_1_5_a : Theorem_1_5_a := by
  refine ⟨fun k => ?_, fun C => ?_⟩
  · obtain ⟨ι, fι, v, h1, h2, h3, h4⟩ := thm_flag_false.1 k
    exact ⟨ι, fι, v, h1, h2, fun h => h3 ((isPyramid_iff v h1).1 h), h4⟩
  · obtain ⟨V, fV, v, h, hne⟩ := thm_flag_false.2 C
    refine ⟨V, fV, v, fun t => ?_, hne⟩
    obtain ⟨h1, h2, h3, h4⟩ := h t
    exact ⟨h1, h2, fun h => h3 ((isPyramid_iff (v t) h1).1 h), h4⟩

theorem theorem_1_5_b : Theorem_1_5_b := fun _ _ v hv hp hiso =>
  thm_flag_iso v hv (fun h => hp ((isPyramid_iff v hv).2 h)) hiso

theorem theorem_3_4 : Theorem_3_4 := by
  intro n hn h5 T hT
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨h1, h2, p, h3, h4, h5'⟩ := thm_PnT hn h5 T hT
  exact ⟨h1, h2, _, inferInstance, p, h3, h4, h5'⟩

end UniquePolytopes.Solution
