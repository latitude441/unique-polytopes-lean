/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements
public import UniquePolytopes.Remarks.LinearFlagBound
public import Library.LocalStructure.Helpers
public import Library.Restrict.Slack

@[expose] public section

/-!
# Section 1: four is the smallest dimension with infinitely many types

## Hand proof

`three_vertices`. The vectors (1, v_a), (1, v_b), (1, v_c) of three different vertices of a polytope are linearly independent. Let c_a, c_b, c_c be the coefficients of a relation. Each vertex is a face, so there is a linear form that is 0 at the vertex a
and positive at b and c. It gives c_b p + c_c q = 0 with p, q > 0. So c_b and c_c are both 0 or have opposite signs. The same is true for the other two pairs. Three real numbers cannot have pairwise opposite signs, so all three are 0.

`few_on_line`. So a set of vertices whose vectors span a space of dimension at most 2 has at most two elements. In particular a d-polytope with d ≤ 1 has at most two vertices, and an edge has at most two vertices.

`finite_types`. Let the polytopes v_0, v_1, v_2, … in ℝ^d have at most M vertices each. Give the vertices of v_t the names 0, …, N_t - 1. There are only finitely many pairs of a number N ≤ M and a family of subsets of {0, …, N-1}. So for two different
indices s, t the numbers of vertices are the same and the families of the faces are the same. Then v_s and v_t have the same type.

`polygon_facet`. Let v be a 2-polytope and F a facet, that is, a face whose vectors (1, v_i) span a space of dimension 2. Two vectors at least are necessary to span this space, so F has at least two vertices.
The vectors of three different vertices are linearly independent (`three_vertices`), so F has at most two vertices (`few_on_line`). So F has exactly two vertices.

`polygon_bound`. A projectively unique d-polytope (d ≥ 2) in which each facet has exactly d vertices has at most d + 2 vertices (`PT4.LinB.simplicial`, by a count of the linear relations between the vertices and the facet forms).
By `polygon_facet` this applies for d = 2. So a projectively unique 2-polytope has at most 4 vertices.

`space_bound`. For a projectively unique 3-polytope with f0 vertices and f2 facets, f0 + f2 ≤ 11 (`PT4.Pu3.bound`, by a count of dimensions: the incidence equations are independent and the group and the factors
have 15 + f0 + f2 parameters). So f0 ≤ 11.

`few_vertices`. A d-polytope with d ≤ 1 has at most two vertices by `few_on_line`, because the space of the vectors (1, v_i) has dimension d + 1 ≤ 2. With the two bounds above, a projectively unique polytope of dimension at most 3
has at most 11 vertices.

`low_dimension`. There are only finitely many families of subsets of a set with at most 11 elements. So among infinitely many projectively unique d-polytopes with d ≤ 3 two have the same type (`finite_types`).

`four_smallest`. By Theorem 1.1 there are infinitely many types for d = 4. By `low_dimension` there are not for d ≤ 3.

## Fidelity statement

Printed (Section 1): "In dimension at most 3 there are only finitely many combinatorial types of projectively unique polytopes [AZ, Section 1]." and "The main point of the theorem is the dimension: four is the smallest dimension with infinitely many types."

The printed text takes the first sentence from a published characterization: K. A. Adiprasito, G. M. Ziegler, Many projectively unique polytopes, Invent. Math. 199 (2015), 581-652, Section 1 (read in arXiv 1212.5812): "A 2-polytope is projectively
unique if and only it has 3 or 4 vertices; a 3-polytope is projectively unique if and only if it has at most 9 edges [Grü03, Sec. 4.8, Pr. 30]." No theorem of this file has it as a hypothesis, and it is not proved here: the proof uses only the two
bounds on the number of the vertices above, 4 for polygons and 11 for 3-polytopes.

Lean: `InfinitelyManyUnique d` is the second part of Theorem 1.1, word for word: there is a sequence of projectively unique
d-polytopes, no two of them combinatorially equivalent. `low_dimension` says that it is false for d ≤ 3, and this is "only finitely many types". `four_smallest` says that 4 is the least element of the set of the dimensions with infinitely many
types. The case d = 4 is the theorem of the paper, not a hypothesis.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `low_dimension` : SAME.
* `four_smallest` : SAME.
-/

namespace UniquePolytopes.Text

open Module
open PU6 (IsPolytope IsFace CombEquiv ProjectivelyUnique)
open PT4Fin (Fct)
open PT4.GConv (isFace_vf)

/-- There are infinitely many types of projectively unique `d`-polytopes, as in Theorem 1.1. -/
def InfinitelyManyUnique (d : ℕ) : Prop :=
  ∃ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin d → ℝ), (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)

/-- Other names of the vertices. -/
theorem rename_vertices {ι ι' : Type} {d : ℕ} {v : ι → Fin d → ℝ} (s : ι' ≃ ι) (h : IsPolytope v ∧ ProjectivelyUnique v) :
    IsPolytope (v ∘ s) ∧ ProjectivelyUnique (v ∘ s) := by
  refine ⟨⟨by rw [s.surjective.range_comp]; exact h.1.1, h.1.2.comp_embedding s.toEmbedding⟩, ?_⟩
  intro κ _ w hw σ hσ
  have face : ∀ Z : Set ι, IsFace (v ∘ s) (s ⁻¹' Z) ↔ IsFace v Z := by
    intro Z
    constructor
    · rintro ⟨b, a, h1, h2⟩
      refine ⟨b, a, fun i => by simpa using h1 (s.symm i), Set.ext fun i => ?_⟩
      have := Set.ext_iff.1 h2 (s.symm i)
      simpa using this
    · rintro ⟨b, a, h1, h2⟩
      exact ⟨b, a, fun i => h1 (s i), Set.ext fun i => Set.ext_iff.1 h2 (s i)⟩
  obtain ⟨g, k, hg⟩ := h.2 κ w hw (s.symm.trans σ) fun Z => by
    rw [← face, hσ, Equiv.coe_trans, Set.image_comp, Equiv.image_eq_preimage_symm s.symm, Equiv.symm_symm]
  exact ⟨g, k ∘ s, fun i => by simpa using hg (s i)⟩

/-- Three numbers with three relations of this kind are 0. -/
theorem three_signs {a b c p1 q1 p2 q2 p3 q3 : ℝ} (h1 : 0 < p1 ∧ 0 < q1) (h2 : 0 < p2 ∧ 0 < q2) (h3 : 0 < p3 ∧ 0 < q3)
    (e1 : b * p1 + c * q1 = 0) (e2 : a * p2 + c * q2 = 0) (e3 : a * p3 + b * q3 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases lt_trichotomy a 0 with h | h | h
  · have hc : 0 < c := by by_contra q; nlinarith [mul_neg_of_neg_of_pos h h2.1, mul_nonneg (neg_nonneg.2 (not_lt.1 q)) h2.2.le]
    have hb : 0 < b := by by_contra q; nlinarith [mul_neg_of_neg_of_pos h h3.1, mul_nonneg (neg_nonneg.2 (not_lt.1 q)) h3.2.le]
    linarith [mul_pos hb h1.1, mul_pos hc h1.2]
  · subst h
    rw [zero_mul, zero_add] at e2 e3
    exact ⟨rfl, (mul_eq_zero.1 e3).resolve_right h3.2.ne', (mul_eq_zero.1 e2).resolve_right h2.2.ne'⟩
  · have hc : c < 0 := by by_contra q; nlinarith [mul_pos h h2.1, mul_nonneg (not_lt.1 q) h2.2.le]
    have hb : b < 0 := by by_contra q; nlinarith [mul_pos h h3.1, mul_nonneg (not_lt.1 q) h3.2.le]
    linarith [mul_neg_of_neg_of_pos hb h1.1, mul_neg_of_neg_of_pos hc h1.2]

/-- The vectors of three different vertices are linearly independent. -/
theorem three_vertices {ι : Type} [Finite ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : IsPolytope v) {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    LinearIndependent ℝ ![((1, v i) : ℝ × (Fin d → ℝ)), (1, v j), (1, v k)] := by
  have form : ∀ a : ι, ∃ f : Dual ℝ (ℝ × (Fin d → ℝ)), f (1, v a) = 0 ∧ ∀ b, b ≠ a → 0 < f (1, v b) := fun a => by
    obtain ⟨f, f0, f1⟩ := (isFace_vf v {a}).1 (PT4Fin.face_vertex v hv.2 a)
    exact ⟨f, f0 a rfl, fun b hb => f1 b hb⟩
  obtain ⟨f, f0, f1⟩ := form i
  obtain ⟨g, g0, g1⟩ := form j
  obtain ⟨h, h0, h1⟩ := form k
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have a1 := congrArg f hc
  have a2 := congrArg g hc
  have a3 := congrArg h hc
  simp only [map_add, map_smul, smul_eq_mul, map_zero, f0, g0, h0, mul_zero, zero_add, add_zero] at a1 a2 a3
  obtain ⟨r0, r1, r2⟩ := three_signs ⟨f1 j ij.symm, f1 k ik.symm⟩ ⟨g1 i ij, g1 k jk.symm⟩ ⟨h1 i ik, h1 j jk⟩ a1 a2 a3
  intro l
  fin_cases l
  exacts [r0, r1, r2]

/-- A set of vertices whose vectors span a space of dimension at most 2 has at most two elements. -/
theorem few_on_line {ι : Type} [Finite ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : IsPolytope v) (Z : Set ι)
    (h : finrank ℝ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' Z)) ≤ 2) : Z.ncard ≤ 2 := by
  by_contra q
  obtain ⟨i, j, k, hi, hj, hk, ij, ik, jk⟩ := (Set.two_lt_ncard_iff (Set.toFinite Z)).1 (not_le.1 q)
  have li := three_vertices hv ij ik jk
  have sub : Submodule.span ℝ (Set.range ![((1, v i) : ℝ × (Fin d → ℝ)), (1, v j), (1, v k)]) ≤ Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' Z) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨l, rfl⟩
    fin_cases l
    exacts [⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, ⟨k, hk, rfl⟩]
  have := Submodule.finrank_mono sub
  rw [finrank_span_eq_card li, Fintype.card_fin] at this
  omega

/-- Polytopes with equal numbers of vertices and equal families of faces have the same type. -/
theorem type_of_code {V W : Type} {d M : ℕ} (v : V → Fin d → ℝ) (w : W → Fin d → ℝ) (k k' : Fin M) (e : V ≃ Fin k) (e' : W ≃ Fin k') :
    (⟨k, {Z | IsFace v (e.symm '' Z)}⟩ : Σ k : Fin M, Set (Set (Fin k))) = ⟨k', {Z | IsFace w (e'.symm '' Z)}⟩ → CombEquiv v w := by
  intro h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  have h := eq_of_heq h
  refine ⟨e.trans e'.symm, fun Z => ?_⟩
  have := Set.ext_iff.1 h (e '' Z)
  simp only [Set.mem_ofPred_eq] at this
  rw [Equiv.symm_image_image] at this
  rw [this, Equiv.coe_trans, Set.image_comp]

/-- Among infinitely many polytopes with at most M vertices two have the same type. -/
theorem finite_types {d M : ℕ} (V : ℕ → Type) [∀ t, Fintype (V t)] (v : ∀ t, V t → Fin d → ℝ) (h : ∀ t, Fintype.card (V t) ≤ M) :
    ∃ s t, s ≠ t ∧ CombEquiv (v s) (v t) := by
  let code : ℕ → Σ k : Fin (M + 1), Set (Set (Fin k)) := fun t =>
    ⟨⟨Fintype.card (V t), Nat.lt_succ_of_le (h t)⟩, {Z | IsFace (v t) ((Fintype.equivFin (V t)).symm '' Z)}⟩
  obtain ⟨s, t, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite code
  exact ⟨s, t, ne, type_of_code (v s) (v t) ⟨Fintype.card (V s), Nat.lt_succ_of_le (h s)⟩ ⟨Fintype.card (V t), Nat.lt_succ_of_le (h t)⟩ (Fintype.equivFin (V s)) (Fintype.equivFin (V t)) e⟩

/-- An edge of a polygon has exactly two vertices. -/
theorem polygon_facet {ι : Type} [Fintype ι] {v : ι → Fin 2 → ℝ} (hv : IsPolytope v) (F : Fct v) : F.1.ncard = 2 := by
  classical
  refine le_antisymm (few_on_line hv F.1 F.2.2.le) ?_
  have h := finrank_span_finset_le_card (R := ℝ) (F.1.toFinset.image (PT4Fin.hom v))
  rw [Finset.coe_image, Set.coe_toFinset, Set.finrank, F.2.2] at h
  rw [Set.ncard_eq_toFinset_card']
  exact h.trans Finset.card_image_le

/-- A projectively unique polygon has at most 4 vertices. -/
theorem polygon_bound {ι : Type} [Fintype ι] {v : ι → Fin 2 → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v) : Fintype.card ι ≤ 4 :=
  PT4.LinB.simplicial v hv hu le_rfl (polygon_facet hv)

/-- A projectively unique 3-polytope has at most 11 vertices. -/
theorem space_bound {ι : Type} [Fintype ι] {v : ι → Fin 3 → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v) : Fintype.card ι ≤ 11 :=
  (Nat.le_add_right _ _).trans (PT4.Pu3.bound hv hu)

/-- A projectively unique polytope of dimension at most 3 has at most 11 vertices. -/
theorem few_vertices {d N : ℕ} (hd : d ≤ 3) {v : Fin N → Fin d → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v) : N ≤ 11 := by
  have low : d ≤ 1 → N ≤ 2 := fun h => by
    have := few_on_line hv Set.univ ((Submodule.finrank_le _).trans (by simp; omega))
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  interval_cases d
  · have := low (by norm_num); omega
  · have := low le_rfl; omega
  · have := polygon_bound hv hu
    rw [Fintype.card_fin] at this; omega
  · have := space_bound hv hu
    rwa [Fintype.card_fin] at this

/-- **Section 1.** In dimension at most 3 there are only finitely many types of projectively unique polytopes. -/
theorem low_dimension {d : ℕ} (hd : d ≤ 3) : ¬ InfinitelyManyUnique d := by
  rintro ⟨V, _, v, h, ne⟩
  obtain ⟨s, t, st, e⟩ := finite_types (M := 11) V v fun t => by
    have r := rename_vertices (Fintype.equivFin (V t)).symm (h t)
    exact few_vertices hd r.1 r.2
  exact ne s t st e

/-- **Section 1.** Four is the smallest dimension with infinitely many types of projectively unique polytopes. -/
theorem four_smallest : IsLeast {d | InfinitelyManyUnique d} 4 := by
  refine ⟨(UniquePolytopes.thm_main 4 le_rfl).2, fun d hd => ?_⟩
  by_contra h
  exact low_dimension (by omega) hd

end UniquePolytopes.Text
