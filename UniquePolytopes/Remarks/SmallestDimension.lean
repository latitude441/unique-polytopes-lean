/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements
public import Library.Restrict.Slack

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 1: four is the smallest dimension with infinitely many types

## Hand proof

`three_vertices`. The vectors (1, v_a), (1, v_b), (1, v_c) of three different vertices of a polytope are linearly independent. Let c_a, c_b, c_c be the coefficients of a relation. Each vertex is a face, so there is a linear form that is 0 at the vertex a
and positive at b and c. It gives c_b p + c_c q = 0 with p, q > 0. So c_b and c_c are both 0 or have opposite signs. The same is true for the other two pairs. Three real numbers cannot have pairwise opposite signs, so all three are 0.

`few_on_line`. So a set of vertices whose vectors span a space of dimension at most 2 has at most two elements. In particular a d-polytope with d ≤ 1 has at most two vertices, and an edge has at most two vertices.

`vertices_le_edges`. Each vertex of a 3-polytope is a face whose vector spans a space of dimension 1. Between this face and the whole polytope there is a face whose vectors span a space of dimension 2, so the vertex is on an edge. Each edge has at most two vertices. So there are at most 2E vertices if E is the number of the edges.

`finite_types`. Let the polytopes v_0, v_1, v_2, … in ℝ^d have at most M vertices each. Give the vertices of v_t the names 0, …, N_t - 1. There are only finitely many pairs of a number N ≤ M and a family of subsets of {0, …, N-1}. So for two different
indices s, t the numbers of vertices are the same and the families of the faces are the same. Then v_s and v_t have the same type.

`low_dimension`. Let d ≤ 3. By the cited characterization and the steps above, a projectively unique d-polytope has at most 2 vertices for d ≤ 1, at most 4 for d = 2, and at most 2 · 9 = 18 for d = 3. So there are only finitely many types.

`four_smallest`. By Theorem 1.1 there are infinitely many types for d = 4.

## Fidelity statement

Printed (Section 1): "In dimension at most 3 there are only finitely many combinatorial types of projectively unique polytopes [AZ, Section 1]." and "The main point of the theorem is the dimension: four is the smallest dimension with infinitely many types."

The published result is one named hypothesis, `AdiprasitoZiegler_Section_1`; it is a definition of a proposition and not an axiom. Source: K. A. Adiprasito, G. M. Ziegler, Many projectively unique polytopes, Invent. Math. 199 (2015), 581-652, Section 1
(read in arXiv 1212.5812): "A 2-polytope is projectively unique if and only it has 3 or 4 vertices; a 3-polytope is projectively unique if and only if it has at most 9 edges [Grü03, Sec. 4.8, Pr. 30]."

Lean: a 2-polytope or 3-polytope is the list of its N vertices. An edge is a face whose vectors (1, v_i) span a space of dimension 2. `InfinitelyManyUnique d` is the second part of Theorem 1.1, word for word: there is a sequence of projectively unique
d-polytopes, no two of them combinatorially equivalent. `low_dimension` says that it is false for d ≤ 3, and this is "only finitely many types". `four_smallest` says that 4 is the least element of the set of the dimensions with infinitely many
types. The dimensions 0 and 1 need no citation. The case d = 4 is the theorem of the paper, not a hypothesis.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `low_dimension` : SAME, from the published classification that is its hypothesis.
* `four_smallest` : SAME, from the same hypothesis.
-/

namespace UniquePolytopes.Text

open Module
open PU6 (IsPolytope IsFace IsCombIso CombEquiv ProjectivelyUnique)
open PT4Fin (hom)
open PT4.GConv (Vf rk isFace_vf vf_empty rk_univ)

/-- The number of the edges: the faces of dimension 1. -/
noncomputable def edgeNumber {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : ℕ :=
  Nat.card {Z : Set ι // IsFace v Z ∧ finrank ℝ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' Z)) = 2}

/-- Adiprasito and Ziegler, Invent. Math. 199 (2015), Section 1: a 2-polytope is projectively unique if and only if it has 3 or 4 vertices, and a 3-polytope is projectively unique if and only if it has at most 9 edges. -/
def AdiprasitoZiegler_Section_1 : Prop :=
  (∀ (N : ℕ) (v : Fin N → Fin 2 → ℝ), IsPolytope v → (ProjectivelyUnique v ↔ N = 3 ∨ N = 4)) ∧
  ∀ (N : ℕ) (v : Fin N → Fin 3 → ℝ), IsPolytope v → (ProjectivelyUnique v ↔ edgeNumber v ≤ 9)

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

/-- Each vertex of a 3-polytope is on an edge. -/
theorem vertex_on_edge {N : ℕ} {v : Fin N → Fin 3 → ℝ} (hv : IsPolytope v) (i : Fin N) :
    ∃ Z : Set (Fin N), i ∈ Z ∧ IsFace v Z ∧ finrank ℝ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin 3 → ℝ))) '' Z)) = 2 := by
  have h1 : Vf (hom v) {i} := (isFace_vf _ _).1 (PT4Fin.face_vertex _ hv.2 i)
  have r1 : rk (hom v) {i} = 1 := by
    unfold rk; rw [Set.image_singleton]
    exact finrank_span_singleton fun e => one_ne_zero (congrArg Prod.fst e : (1 : ℝ) = 0)
  have ne : ({i} : Set (Fin N)) ≠ Set.univ := fun e => by
    have r2 := rk_univ hv
    rw [← e, r1] at r2
    omega
  obtain ⟨H, h2, h3, -, h4⟩ := PT4.GConv.cover h1 _ Set.univ rfl (PT4.GConv.vf_univ _) (Set.ssubset_univ_iff.2 ne)
  exact ⟨H, h3.1 rfl, (isFace_vf _ _).2 h2, by rw [r1] at h4; exact h4⟩

/-- A 3-polytope with E edges has at most 2E vertices. -/
theorem vertices_le_edges {N : ℕ} {v : Fin N → Fin 3 → ℝ} (hv : IsPolytope v) : N ≤ 2 * edgeNumber v := by
  classical
  let T := {Z : Set (Fin N) // IsFace v Z ∧ finrank ℝ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin 3 → ℝ))) '' Z)) = 2}
  let : Fintype T := Fintype.ofFinite T
  choose Z h1 h2 h3 using vertex_on_edge hv
  let f : Fin N → T := fun i => ⟨Z i, h2 i, h3 i⟩
  have c := Finset.card_le_mul_card_image (f := f) Finset.univ 2 fun e _ => by
    have sub : ((Finset.univ.filter fun i => f i = e : Finset (Fin N)) : Set (Fin N)) ⊆ e.1 := fun i hi => by
      have : f i = e := by simpa using hi
      rw [← this]; exact h1 i
    have := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at this
    exact this.trans (few_on_line hv e.1 e.2.2.le)
  have c' : (Finset.univ.image f).card ≤ edgeNumber v := by
    refine (Finset.card_le_univ _).trans (le_of_eq ?_)
    unfold edgeNumber
    rw [Nat.card_eq_fintype_card]
  rw [Finset.card_univ, Fintype.card_fin] at c
  exact c.trans (Nat.mul_le_mul_left 2 c')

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

/-- A projectively unique polytope of dimension at most 3 has at most 18 vertices. -/
theorem few_vertices (AZ : AdiprasitoZiegler_Section_1) {d N : ℕ} (hd : d ≤ 3) {v : Fin N → Fin d → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v) : N ≤ 18 := by
  have low : d ≤ 1 → N ≤ 2 := fun h => by
    have := few_on_line hv Set.univ ((Submodule.finrank_le _).trans (by simp; omega))
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  interval_cases d
  · have := low (by norm_num); omega
  · have := low le_rfl; omega
  · have := (AZ.1 N v hv).1 hu; omega
  · have := (AZ.2 N v hv).1 hu
    have := vertices_le_edges hv
    omega

/-- **Section 1.** In dimension at most 3 there are only finitely many types of projectively unique polytopes. -/
theorem low_dimension (AZ : AdiprasitoZiegler_Section_1) {d : ℕ} (hd : d ≤ 3) : ¬ InfinitelyManyUnique d := by
  rintro ⟨V, _, v, h, ne⟩
  obtain ⟨s, t, st, e⟩ := finite_types (M := 18) V v fun t => by
    have r := rename_vertices (Fintype.equivFin (V t)).symm (h t)
    exact few_vertices AZ hd r.1 r.2
  exact ne s t st e

/-- **Section 1.** Four is the smallest dimension with infinitely many types of projectively unique polytopes. -/
theorem four_smallest (AZ : AdiprasitoZiegler_Section_1) : IsLeast {d | InfinitelyManyUnique d} 4 := by
  refine ⟨(UniquePolytopes.thm_main 4 le_rfl).2, fun d hd => ?_⟩
  by_contra h
  exact low_dimension AZ (by omega) hd

end UniquePolytopes.Text

#print axioms UniquePolytopes.Text.low_dimension
#print axioms UniquePolytopes.Text.four_smallest
