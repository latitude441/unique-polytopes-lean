/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Challenge
public import UniquePolytopes.RationalVertexNumbers
public import UniquePolytopes.Statements
public import UniquePolytopes.VertexNumbers
public import UniquePolytopes.Remarks.LocalStructure
public import UniquePolytopes.Remarks.SlackNotRadical

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorems 1.1 and 1.2 (and Theorem 1.1 of version 1), Remark 1.3 (a) and (b), Theorems 1.4, 1.5, 3.4 and 12.13, and Proposition 12.25 of the paper Projectively unique polytopes in every dimension at least four: their number and their fields of realization.

The file connects two lists of definitions. UniquePolytopes.Challenge states the theorems with its own definitions, made only from the basic library. The files of the library use the same definitions under other names. They unfold to the same terms, so a theorem for one list is a theorem for the other. The only exception is the notion of a facet, and with it pyramids, normalized systems and slack ideals: one list asks for a face of dimension d-1, the other for a maximal proper face. For a polytope both notions of a facet agree (isFacet_iff, facet_eq), so both notions of a pyramid agree (isPyramid_iff), and the normalized systems and the slack ideals are the same after this change of the facets (local_form, slack_power).

theorem_1_1. The first part is rational_every_number of RationalVertexNumbers.lean, whose proof is in Library/Rational/ and in Section 14 of the paper. The second part is a weaker form of the second part of theorem_1_1 of that file: there the infinitely many types have rational vertices too.

theorem_1_1_version_1. It is thm_main. For N >= 384 write N = 8n + r with n >= 48 prime to 5 and 0 <= r <= 15. The polytope P_(n,T) with |T| = r optional caps is a projectively unique 4-polytope with exactly N vertices. A pyramid over a projectively unique polytope is projectively unique and has one vertex more; d-4 pyramids give dimension d. So every N >= 384 + (d-4) occurs. Polytopes with different numbers of vertices have different combinatorial types, so there are infinitely many types.

theorem_1_2. It follows from thm_strong_dim. For each e > 0 and all large N there are at least N^((D-e)N) pairwise inequivalent projectively unique d-polytopes with N vertices, where D = d*([d/2] - 1). For d >= 4 we have [d/2] >= 2, so D >= d >= 4, and N^x grows with x for N >= 1. So there are at least N^((4-e)N) of them. This is not the printed argument, which takes pyramids over the 4-polytopes of Proposition 11.6. The theorem `count_four` in `Separate.lean` has the same statement, and its proof is the printed one; it cannot be imported here, for the reason in the first comment of that file.

theorem_1_4. It is thm_field. For a real number field K and each b there is a projectively unique 4-polytope with at least b vertices that has a realization over a subfield L of R if and only if K is contained in L (real_fields_many). Choose such polytopes with more and more vertices. They have different types.

remark_1_3_a. It is every_number of VertexNumbers.lean. There are projectively unique 4-polytopes with 19, with 20, with 21 and with 22 vertices and, from one more family, with each larger number of vertices. A pyramid over a projectively unique polytope is projectively unique and has one vertex more and one dimension more. So each number N >= d + 15 occurs in dimension d. The paper prints this statement without a proof.

remark_1_3_b. It is thm_strong_dim. In dimension d the caps can be put into disjoint boxes, with an independent choice of a position in each box. This gives at least N^((E - e/2)N) polytopes with N named vertices, where E = d*([d/2] - 1). They are projectively unique, so a type fixes the polytope up to a projective map, and a projective map is fixed by the images of a bounded number of vertices. So at most N^c of the choices have one type, where c depends only on d. The division by N^c leaves at least N^((E-e)N) types for all large N. The paper prints this statement without a proof.

theorem_1_5_a. It is thm_flag_false, together with isPyramid_iff. The polytopes P(a,b) of Section 12 are projectively unique and are not pyramids, and 4(f_0 + f_3) - f_03 >= ab - 102a - 84b - 1190. For a = b = k + 400 the right side is k^2 + 614k + 84410 > k. For a given real C, all large k give 4(f_0 + f_3) - f_03 > C, and the numbers of the vertices are different, so the types are different.

theorem_1_5_b. It is thm_flag_iso, together with isPyramid_iff. Consider the equations a_F . x_i = 0 for all incident pairs, in the 5(f_0 + f_3) complex coordinates of vectors x_i and forms a_F. Fix five independent vertices (25 equations). Join a vertex and a facet if they are not incident; this graph is connected, because the polytope is not a pyramid. Fix the values a_F . x_i on the edges of a spanning tree (f_0 + f_3 - 1 equations). By Krull's height theorem the dimension of the solution set at the given point is at least 5(f_0 + f_3) - f_03 - 25 - (f_0 + f_3 - 1) = 4(f_0 + f_3) - f_03 - 24. If the polytope is isolated over C, this dimension is 0. So 4(f_0 + f_3) - 24 <= f_03.

theorem_3_4. It is thm_PnT. The holes of the caps are disjoint, and no rim cell is in a hole. So for each named point there are open cells whose forms are 0 at this point, are >= 0 at all named points and have only the line of this point as common kernel. So the 8n + |T| named points are different and are the vertices of their convex hull. For a second polytope Q with the same face lattice the caps force the two spaces V and U of dimension 3 that meet in a line, and parallel chords show that the two polar polygons are affine images of the regular n-gon. So one linear bijection carries the facet forms of Q at all open cells to those of P_(n,T). It carries each vertex of Q to a positive multiple of the vertex with the same name, because the forms that are 0 at a vertex determine it.

theorem_12_13_a. It is germ_zero of Remarks/LocalStructure.lean, which has the hand proof. The facets, the independence of the five vectors (a determinant there) and the value of a polynomial are written in another way; local_form, independent_iff and isolated_iff show that this makes no difference for a polytope.

theorem_12_13_b. It is germ_conv of the same file, with exists_norm for the existence of a normalized system. germ_conv says more: one system of rational polynomials serves for all choices of the forms, of the five vertices and of the tree.

proposition_12_25. The first part is slack_nilpotent of Remarks/SlackNotRadical.lean, which has the hand proof, for the field of the complex numbers. For the second part take m = 2: h^2 is in the slack ideal and h is not. Choose such polytopes one after the other, each with more vertices than the one before. Polytopes of one type have the same number of vertices, so the types are different.

=== STATEMENTS
* theorem_1_1 : For every natural number d >= 4: for every natural number N >= 105 + (d-4) there is a list of N points in R^d, each coordinate of each point a rational number, which are the vertices of a d-polytope that is projectively unique; and there is a sequence of projectively unique d-polytopes, indexed by the natural numbers, no two of them combinatorially equivalent.
  Reader verdict: none for this statement. An AI system wrote the printed theorem again in Lean with sets in place of lists, and Lean proved that text from this theorem's sources (`AsPrinted.lean`). No separate reader has compared the two with the print.
* theorem_1_1_version_1 : For every natural number d >= 4: for every natural number N >= 384 + (d-4) there is a list of N points in R^d which are the vertices of a d-polytope (the points are in convex position and span R^d affinely) that is projectively unique; and there is a sequence of projectively unique d-polytopes, indexed by the natural numbers, no two of them combinatorially equivalent. A polytope is projectively unique if every isomorphism from its face lattice to the face lattice of a d-polytope (a bijection of the vertices that carries faces to faces in both directions) is induced by a projective map: a linear bijection of R x R^d carries each vector (1,v_i) to a positive multiple of (1, image of v_i).
  Reader verdict: FAITHFUL
* theorem_1_2 : For every natural number d >= 4 and every real e > 0 there is N_0 such that for every natural number N >= N_0 there are a natural number K >= N^((4-e)*N) (real power) and a list of K projectively unique d-polytopes with exactly N vertices each, no two of them combinatorially equivalent. The number N_0 depends on d and e.
  Reader verdict: FAITHFUL
* theorem_1_4 : For every subfield K of R of finite degree over Q there is a sequence of projectively unique 4-polytopes, indexed by the natural numbers, no two of them combinatorially equivalent, such that for each polytope P of the sequence and each subfield L of R: P has a realization over L (a 4-polytope with an isomorphic face lattice and with all vertex coordinates in L) if and only if K is contained in L.
  Reader verdict: FAITHFUL
* remark_1_3_a : For every natural number d >= 4 and every natural number N >= d + 15 there is a projectively unique d-polytope with exactly N vertices. For d = 4 this is each N >= 19.
  Reader verdict: FAITHFUL for `VertexNumbers.every_number`, which has the same statement. The releases up to v2.4 had the bound d + 17 of an earlier text here.
* remark_1_3_b : For every natural number d >= 4 and every real e > 0 there is N_0 such that for every natural number N >= N_0 there are a natural number K >= N^((d*([d/2] - 1) - e)*N) and a list of K projectively unique d-polytopes with exactly N vertices each, no two of them combinatorially equivalent.
  Reader verdict: SAME. Compared with part (b).
* theorem_1_5_a : (1) For every natural number k there is a projectively unique 4-polytope that is not a pyramid, with f_03 + k < 4(f_0 + f_3). (2) For every real C there is a sequence of projectively unique 4-polytopes that are not pyramids, no two of them combinatorially equivalent, for none of which 4(f_0 + f_3) - C <= f_03.
  Reader verdict: SAME.
* theorem_1_5_b : For every 4-polytope that is not a pyramid and is isolated over C (Definition 12.1), 4(f_0 + f_3) - 24 <= f_03.
  Reader verdict: SAME.
* theorem_3_4 : Let n >= 42 be prime to 5 and let T be a set of cells as in Section 3. The points v_t, u_r and the caps are exactly the extreme points of their convex hull, there are 8n + |T| of them, and the polytope with these vertices is projectively unique.
  Reader verdict: SAME.
* theorem_12_13_a : Let g_1, ..., g_r be polynomials in n unknowns with rational coefficients and let c be an isolated point of the set of their real common zeros. For every natural number N there is a projectively unique 4-polytope with more than N vertices, not a pyramid, such that for each choice of the forms, of the five vertices and of the tree the normalized system at its point p is locally isomorphic to g_1 = ... = g_r = 0 at c; and for each choice of the forms there is a choice of the five vertices and of the tree.
  Reader verdict: none for this form. A statement reader compared `germ_zero`, from which it is proved: SAME.
* theorem_12_13_b : For every projectively unique 4-polytope that is not a pyramid: for each choice of the forms there is a choice of the five vertices and of the tree; and for each choice of the three the normalized system at p is locally isomorphic to a system of polynomials with rational coefficients at an isolated point of its set of real zeros.
  Reader verdict: none for this form. A statement reader compared `germ_conv`, from which it is proved: STRONGER than the print.
* proposition_12_25 : For all natural numbers m >= 2 and N >= 1 there are a projectively unique 4-polytope with more than N vertices, all of them rational, and a complex polynomial h in the unknowns of its slack matrix such that h^m is in the slack ideal and h^(m-1) is not; and there is a sequence of projectively unique 4-polytopes, no two of them combinatorially equivalent, such that for each of them some power of some h is in the slack ideal and h is not.
  Reader verdict: none for this form. A statement reader compared `slack_nilpotent`, from which it is proved: STRONGER than the print.

Differences from the printed text. (1) A polytope is the family of its vertices; "exactly N vertices" is the number of the names, and different names have different points. (2) "Infinitely many types" is a sequence of polytopes of pairwise different types, and "at least x types" is a list of K >= x polytopes of pairwise different types. (3) A real number field is a subfield of R of finite degree over Q. (4) A facet is a face of dimension d-1, and a pyramid is a polytope with a facet that contains all vertices but one. (5) In theorem_1_5_b "isolated over C" is asked for one choice of the facet forms; by `definition_12_1` in `Remarks/Definitions.lean` the choice has no effect. (6) Remark 1.3 is proved here, although the paper does not prove it. (7) In theorem_12_13_a and theorem_12_13_b the choice of the facet forms is named too, and the existence of a normalized system is a part of the statement. (8) The slack ideal is a set here; slackIdeal_isIdeal shows that it is an ideal.
-/

/-!
# Proofs of the theorems of `Challenge.lean`

Each theorem has as its type the statement of `Challenge.lean`. The definitions there and those of `Library/` unfold to the same terms, except for
the facets in pyramids, normalized systems and slack ideals: `Challenge.lean` asks for a face of dimension `d - 1`, and `Library/` for a maximal
proper face (`isPyramid_iff`, `facet_eq`).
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

theorem remark_1_3_a : Remark_1_3_a := fun d hd N hN => VertexNumbers.every_number d hd N hN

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

/-! ## The facets, in the two definitions -/

/-- For a polytope the two definitions of a facet agree: a face of dimension `d - 1`, and a maximal proper face. -/
theorem facet_eq {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) :
    (fun Z : Set ι => IsFace v Z ∧ Module.finrank ℝ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' Z)) = d) = PT4Fin.IsFacet v :=
  funext fun Z => propext (PT4Fin.isFacet_iff v hv Z).symm

/-! ## Theorem 12.13

The definitions of `Challenge.lean` for the facets `{Z // Q Z}`, with any property `Q` of sets of vertices. For the property "face of dimension
`d - 1`" they are those of `Challenge.lean`, for "maximal proper face" those of `Library/`. The two properties are equal by `facet_eq`. -/

/-- `AreFormVectors` for the facets `{Z // Q Z}`. -/
def FormsFor {ι : Type} {d : ℕ} (Q : Set ι → Prop) (v : ι → Fin d → ℝ) (a : {Z // Q Z} → Fin (d + 1) → ℝ) : Prop :=
  (∀ F i, 0 ≤ a F ⬝ᵥ homVector (v i)) ∧ ∀ F i, a F ⬝ᵥ homVector (v i) = 0 ↔ i ∈ F.1

/-- `IsNormalization` for the facets `{Z // Q Z}`. -/
def NormalizationFor {ι : Type} {d : ℕ} (Q : Set ι → Prop) (v : ι → Fin d → ℝ) (a : {Z // Q Z} → Fin (d + 1) → ℝ) (b : Fin (d + 1) → ι)
    (T : SimpleGraph (ι ⊕ {Z // Q Z})) : Prop :=
  FormsFor Q v a ∧ (LinearIndependent ℝ fun s => homVector (v (b s))) ∧
    (T ≤ SimpleGraph.fromRel fun s t => ∃ (i : ι) (F : {Z // Q Z}), s = .inl i ∧ t = .inr F ∧ i ∉ F.1) ∧ T.IsTree

/-- `normalizedSystem` for the facets `{Z // Q Z}`. -/
noncomputable def systemFor {ι : Type} {d : ℕ} (Q : Set ι → Prop) (v : ι → Fin d → ℝ) (a : {Z // Q Z} → Fin (d + 1) → ℝ) (b : Fin (d + 1) → ι)
    (T : SimpleGraph (ι ⊕ {Z // Q Z})) :
    {p : ι × {Z // Q Z} // p.1 ∈ p.2.1} ⊕ (Fin (d + 1) × Fin (d + 1)) ⊕ {p : ι × {Z // Q Z} // T.Adj (.inl p.1) (.inr p.2)} →
      MvPolynomial ((ι ⊕ {Z // Q Z}) × Fin (d + 1)) ℝ
  | .inl p => ∑ k, MvPolynomial.X (.inr p.1.2, k) * MvPolynomial.X (.inl p.1.1, k)
  | .inr (.inl q) => MvPolynomial.X (.inl (b q.1), q.2) - MvPolynomial.C (homVector (v (b q.1)) q.2)
  | .inr (.inr p) => (∑ k, MvPolynomial.X (.inr p.1.2, k) * MvPolynomial.X (.inl p.1.1, k)) - MvPolynomial.C (a p.1.2 ⬝ᵥ homVector (v p.1.1))

/-- `basePoint` for the facets `{Z // Q Z}`. -/
def pointFor {ι : Type} {d : ℕ} (Q : Set ι → Prop) (v : ι → Fin d → ℝ) (a : {Z // Q Z} → Fin (d + 1) → ℝ) : (ι ⊕ {Z // Q Z}) × Fin (d + 1) → ℝ
  | (.inl i, k) => homVector (v i) k
  | (.inr F, k) => a F k

/-- There are normalizations, and each normalized system is locally isomorphic to `H` at `c`; for the facets `{Z // Q Z}`. -/
def LocalFormFor {ι : Type} {d : ℕ} (Q : Set ι → Prop) (v : ι → Fin d → ℝ) {l τ : Type} (H : l → MvPolynomial τ ℝ) (c : τ → ℝ) : Prop :=
  (∀ a, FormsFor Q v a → ∃ b T, NormalizationFor Q v a b T) ∧
    ∀ a b T, NormalizationFor Q v a b T → LocallyIsomorphic (systemFor Q v a b T) (pointFor Q v a) H c

/-- The independence of the chosen vectors, as a determinant. -/
theorem independent_iff {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : Fin (d + 1) → ι) :
    (LinearIndependent ℝ fun s => homVector (v (b s))) ↔ (Matrix.of fun s => PT4.LocSch.hz (v (b s))).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  rfl

/-- From the definitions of `Library/` to those of `Challenge.lean`. -/
theorem local_form {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) {l τ : Type} (H : l → MvPolynomial τ ℝ) (c : τ → ℝ)
    (h1 : ∀ a, PT4.Ger.Supp v a → ∃ b T, PT4.Ger.Norm v a b T)
    (h2 : ∀ a b T, PT4.Ger.Norm v a b T → PT4.Ger.LocIso (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a) H c) :
    (∀ a, AreFormVectors v a → ∃ b T, IsNormalization v a b T) ∧
      ∀ a b T, IsNormalization v a b T → LocallyIsomorphic (normalizedSystem v a b T) (basePoint v a) H c := by
  have key : LocalFormFor (PT4Fin.IsFacet v) v H c := by
    refine ⟨fun a ha => ?_, fun a b T hn => ?_⟩
    · obtain ⟨b, T, n⟩ := h1 a ha
      exact ⟨b, T, ⟨n.nn, n.inc⟩, (independent_iff v b).2 n.ind, n.sub, n.tree⟩
    · have h := h2 a b T ⟨hn.1.1, hn.1.2, (independent_iff v b).1 hn.2.1, hn.2.2.1, hn.2.2.2⟩
      have e : systemFor (PT4Fin.IsFacet v) v a b T = PT4.Ger.nsys v a b T := by funext x; rcases x with x | x | x <;> rfl
      have e' : pointFor (PT4Fin.IsFacet v) v a = PT4.Ger.npt v a := by funext x; rcases x with ⟨x | x, k⟩ <;> rfl
      rw [e, e']; exact h
  rw [← facet_eq v hv] at key
  refine ⟨key.1, fun a b T hn => ?_⟩
  have h := key.2 a b T hn
  have e : systemFor (fun Z : Set ι => IsFace v Z ∧ Module.finrank ℝ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' Z)) = d) v a b T =
      normalizedSystem v a b T := by funext x; rcases x with x | x | x <;> rfl
  have e' : pointFor (fun Z : Set ι => IsFace v Z ∧ Module.finrank ℝ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' Z)) = d) v a =
      basePoint v a := by funext x; rcases x with ⟨x | x, k⟩ <;> rfl
  rw [e, e'] at h; exact h

/-- The two definitions of an isolated real zero agree. -/
theorem isolated_iff {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) : IsIsolatedZero g c ↔ PT4.LocSco.IsoZ g c := by
  simp only [IsIsolatedZero, PT4.LocSco.IsoZ, PT4.LocShp.pev, MvPolynomial.aeval_map_algebraMap]

theorem theorem_12_13_a : Theorem_12_13_a := by
  intro n r g c hc N
  obtain ⟨V, fV, v, h1, hv, hu, hp, h2, h3⟩ := PT4.Ger.germ_zero g c ((isolated_iff g c).1 hc) N
  exact ⟨V, fV, v, h1, hv, hu, fun h => hp ((isPyramid_iff v hv).1 h), local_form v hv _ c h2 h3⟩

theorem theorem_12_13_b : Theorem_12_13_b := by
  intro ι _ v hv hu hp
  obtain ⟨n, r, g, c, hc, h⟩ := PT4.Ger.germ_conv hv hu
  have := local_form v hv _ c (fun _ ha => PT4.Ger.exists_norm hv (fun h => hp ((isPyramid_iff v hv).2 h)) ha) h
  exact ⟨this.1, fun a b T hn => ⟨n, r, g, c, (isolated_iff g c).2 hc, this.2 a b T hn⟩⟩

/-! ## Proposition 12.25 -/

open Classical in
/-- `slackIdeal` for the facets `{Z // Q Z}`. -/
def slackFor {ι : Type} (Q : Set ι → Prop) : Set (MvPolynomial {p : {Z // Q Z} × ι // p.2 ∉ p.1.1} ℂ) :=
  {h | ∃ s : {p : {Z // Q Z} × ι // p.2 ∉ p.1.1} →₀ ℕ, MvPolynomial.monomial s (1 : ℂ) * h ∈
    Ideal.span {g | ∃ (r : Fin 6 → {Z // Q Z}) (c : Fin 6 → ι),
      g = (Matrix.submatrix (fun (F : {Z // Q Z}) i => if h : i ∈ F.1 then (0 : MvPolynomial {p : {Z // Q Z} × ι // p.2 ∉ p.1.1} ℂ)
        else MvPolynomial.X ⟨(F, i), h⟩) r c).det}}

/-- `slackIdeal v` is an ideal of the polynomial ring. -/
theorem slackIdeal_isIdeal {ι : Type} (v : ι → Fin 4 → ℝ) : ∃ I : Ideal (MvPolynomial (Nonincident v) ℂ), (I : Set _) = slackIdeal v := by
  refine ⟨{ carrier := slackIdeal v, zero_mem' := ⟨0, by rw [mul_zero]; exact zero_mem _⟩, add_mem' := ?_, smul_mem' := ?_ }, rfl⟩
  · rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s + t, ?_⟩
    have e : MvPolynomial.monomial (s + t) (1 : ℂ) = MvPolynomial.monomial s 1 * MvPolynomial.monomial t 1 := by
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
    rw [e, mul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm (MvPolynomial.monomial s 1), mul_assoc]; exact Ideal.mul_mem_left _ _ hs
    · rw [mul_assoc]; exact Ideal.mul_mem_left _ _ ht
  · rintro c a ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hs

/-- The first part of Proposition 12.25, for each `N`. -/
theorem slack_power (m : ℕ) (hm : 2 ≤ m) (N : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), N < Fintype.card ι ∧ IsPolytope v ∧
    ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧ ∃ h : MvPolynomial (Nonincident v) ℂ, h ^ m ∈ slackIdeal v ∧ h ^ (m - 1) ∉ slackIdeal v := by
  obtain ⟨V, fV, v, h1, hv, hu, hq, h, hh⟩ := PT4.Slk.slack_nilpotent.{0} m hm N
  have key : ∃ h : MvPolynomial {p : {Z // PT4Fin.IsFacet v Z} × V // p.2 ∉ p.1.1} ℂ,
      h ^ m ∈ slackFor (PT4Fin.IsFacet v) ∧ h ^ (m - 1) ∉ slackFor (PT4Fin.IsFacet v) := ⟨_, hh ℂ⟩
  rw [← facet_eq v hv] at key
  exact ⟨V, fV, v, h1, hv, hu, hq, key⟩

theorem proposition_12_25 : Proposition_12_25 := by
  refine ⟨fun m hm N _ => slack_power m hm N, ?_⟩
  choose V fV v h1 h2 h3 _ h4 using slack_power 2 le_rfl
  let s : ℕ → ℕ := fun t => Nat.rec 0 (fun _ n => Fintype.card (V n)) t
  have mono : StrictMono s := strictMono_nat_of_lt_succ fun t => h1 (s t)
  have hs : ∀ t, Nat.card (V (s t)) = s (t + 1) := fun t => Nat.card_eq_fintype_card
  refine ⟨fun t => V (s t), fun t => fV _, fun t => v (s t), fun t => ⟨h2 _, h3 _, ?_⟩, fun i j hij hc => hij ?_⟩
  · obtain ⟨h, h5, h6⟩ := h4 (s t)
    exact ⟨h, 2, h5, by simpa using h6⟩
  · obtain ⟨σ, -⟩ := hc
    have := Nat.card_congr σ
    rw [hs, hs] at this
    exact Nat.succ_injective (mono.injective this)

end UniquePolytopes.Solution
