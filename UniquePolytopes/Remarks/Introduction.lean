/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PaperForms.MainTheorems
public import Library.FlagInequality.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Section 1: the list of eleven types is not complete, and a join of two faces is a pyramid.

HAND PROOF. `no_finite_list`. Let `w_1, ..., w_k` be polytopes and let `s` be the sum of the numbers of their vertices. By Theorem 1.1 there is a projectively unique
4-polytope with `384 + s` vertices. A combinatorial equivalence is a bijection of the vertices, so this polytope is equivalent to no `w_j`.
`join_is_pyramid`. Let `F`, `G` be the two vertex sets, `E_F`, `E_G` the spans of the vectors `(1,v_i)`. They meet in 0, so the dimensions have a sum of at most 5, and one of
them, say `dim E_F`, is at most 2. No line contains three vertices, so `F` has at most two elements. Take `i` in `F`. The vector `x_i` is not in the span of the other
vectors: a combination has a part in `E_G`, which is 0, and a part in the span of `F \ {i}`, which is 0 or a multiple of one other vertex vector. So there is a linear
form that is 0 at all other vertices and 1 at `i`. So the other vertices form a facet, and the polytope is a pyramid with the apex `v_i`.

FIDELITY. Printed: "In particular, the list of Shephard is not complete, since each of its eleven types has at most nine vertices [Adiprasito and Ziegler, Table A.1]." Lean (`no_finite_list`): for each finite list of
families of points in four dimensions there is a projectively unique 4-polytope that is combinatorially equivalent to no member. This is stronger than the first half of the
sentence and does not use the cited table. The second half (at most nine vertices) is a fact on the cited table and is not stated.
Printed: "A $4$-polytope that is such a join is a pyramid." (join of two faces). Lean (`join_is_pyramid`): the vertex set of a 4-polytope is the union of two sets `F`, `G`, not
empty, and the linear spans of the vectors `(1,v)` over `F` and over `G` meet in 0 (the affine spans are skew); then `IsPyramid`. Lean does not ask that `F` and `G` are faces,
so it is stronger.

Fidelity (verdict of a reader who did not write the file): `no_finite_list` STRONGER: no finite list of any length is complete; the printed reason (the eleven types have at most nine vertices) is a fact of
the cited table and is not stated. `join_is_pyramid` STRONGER: `F` and `G` are any two non-empty vertex sets that cover, with independent spans; they need not be faces.
-/

namespace UniquePolytopes.Text
open Module PT4Fin

/-- No finite list of combinatorial types contains all projectively unique `4`-polytopes; so a list of eleven types is not complete. -/
theorem no_finite_list {k : ℕ} (V : Fin k → Type) (w : ∀ j, V j → Fin 4 → ℝ) :
    ∃ (N : ℕ) (v : Fin N → Fin 4 → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ ∀ j, ¬ PU6.CombEquiv v (w j) := by
  classical
  obtain ⟨v, hv⟩ := (PL.U1.thm_main 4 le_rfl).1 (384 + (4 - 4) + ∑ j, Nat.card (V j)) (by omega)
  refine ⟨_, v, hv.1, hv.2, fun j => ?_⟩
  rintro ⟨σ, -⟩
  have h1 := Nat.card_congr σ
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  have h2 := Finset.single_le_sum (f := fun j => Nat.card (V j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- A `4`-polytope whose vertices are the vertices of two disjoint non-empty sets with skew affine spans (a join of two faces) is a pyramid. -/
theorem join_is_pyramid {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : PU6.IsPolytope v) {F G : Set ι} (hF : F.Nonempty) (hG : G.Nonempty)
    (hFG : F ∪ G = Set.univ) (hd : Disjoint (Submodule.span ℝ (hom v '' F)) (Submodule.span ℝ (hom v '' G))) : PT4FlagP.IsPyramid v := by
  classical
  have hs := span_of_affine v hv.1
  have nz : ∀ i, hom v i ≠ 0 := fun i h => one_ne_zero (congrArg Prod.fst h)
  have key : ∀ F G : Set ι, F.Nonempty → F ∪ G = Set.univ → Disjoint (Submodule.span ℝ (hom v '' F)) (Submodule.span ℝ (hom v '' G)) →
      finrank ℝ (Submodule.span ℝ (hom v '' F)) ≤ 2 → PT4FlagP.IsPyramid v := by
    intro F G hF hFG hd hr
    obtain ⟨i, hi⟩ := hF
    refine ⟨i, ?_⟩
    -- the apex is not in the span of the other vertices
    have hi' : hom v i ∉ Submodule.span ℝ (hom v '' {j | j ≠ i}) := by
      intro hm
      have hsub : hom v '' {j | j ≠ i} ⊆ (Submodule.span ℝ (hom v '' (F \ {i})) ⊔ Submodule.span ℝ (hom v '' G) : Submodule ℝ (Eh 4)) := by
        rintro _ ⟨j, hj, rfl⟩
        rcases (hFG ▸ Set.mem_univ j : j ∈ F ∪ G) with h | h
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, ⟨h, hj⟩, rfl⟩)
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, h, rfl⟩)
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (Submodule.span_le.2 hsub hm)
      have ha' := Submodule.span_mono (Set.image_mono Set.sdiff_subset) ha
      have hiF : hom v i ∈ Submodule.span ℝ (hom v '' F) := Submodule.subset_span ⟨i, hi, rfl⟩
      have hb0 : b = 0 := by
        have : b ∈ Submodule.span ℝ (hom v '' F) := by rw [show b = hom v i - a by rw [← hab]; abel]; exact Submodule.sub_mem _ hiF ha'
        exact (Submodule.disjoint_def.1 hd) b this hb
      rw [hb0, add_zero] at hab
      rw [hab] at ha
      -- `F \ {i}` has at most one element
      have one : ∀ j ∈ F \ {i}, ∀ k ∈ F \ {i}, j = k := by
        intro j hj k hk
        by_contra hjk
        have li : LinearIndependent ℝ ![hom v j, hom v k] := by
          rw [LinearIndependent.pair_iff' (nz j)]
          intro c hc
          exact no_three v hv.2 j i k (fun h => hj.2 h) (fun h => hjk h.symm) (fun h => hk.2 h) c 0 (by rw [zero_smul, add_zero]; exact hc.symm)
        have hle : Submodule.span ℝ {hom v j, hom v k} ≤ Submodule.span ℝ (hom v '' F) := by
          rw [Submodule.span_le]; rintro _ (rfl | rfl)
          exacts [Submodule.subset_span ⟨j, hj.1, rfl⟩, Submodule.subset_span ⟨k, hk.1, rfl⟩]
        have h2 : finrank ℝ (Submodule.span ℝ {hom v j, hom v k}) = 2 := by
          have := finrank_span_eq_card li
          rwa [Fintype.card_fin, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at this
        have h3 := Submodule.eq_of_le_of_finrank_le hle (by rw [h2]; exact hr)
        rw [← h3] at hiF
        obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hiF
        exact no_three v hv.2 j k i hjk (fun h => hj.2 h.symm) (fun h => hk.2 h.symm) s t hst.symm
      rcases (F \ {i}).eq_empty_or_nonempty with h0 | ⟨j, hj⟩
      · rw [h0, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at ha
        exact nz i ha
      · have : F \ {i} = {j} := Set.eq_singleton_iff_unique_mem.2 ⟨hj, fun k hk => one k hk j hj⟩
        rw [this, Set.image_singleton, Submodule.mem_span_singleton] at ha
        obtain ⟨c, hc⟩ := ha
        have hij : i ≠ j := fun h => hj.2 h.symm
        have h1 : c = 1 := by have := congrArg Prod.fst hc; simpa using this
        rw [h1, one_smul] at hc
        exact hij (hv.2.injective (congrArg Prod.snd hc).symm)
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hi' inferInstance
    have hz : ∀ j, j ≠ i → f (hom v j) = 0 := fun j hj => by
      have : f (hom v j) ∈ Submodule.map f (Submodule.span ℝ (hom v '' {j | j ≠ i})) := ⟨_, Submodule.subset_span ⟨j, hj, rfl⟩, rfl⟩
      rw [hf2] at this; exact this
    refine ⟨(face_iff v _).2 ⟨(f (hom v i))⁻¹ • f, fun j => ?_, ?_⟩, fun h => (h ▸ Set.mem_univ i : i ∈ {j | j ≠ i}) rfl, fun Z hZ hsub => ?_⟩
    · by_cases hj : j = i
      · subst hj; simp only [LinearMap.smul_apply, smul_eq_mul]; rw [inv_mul_cancel₀ hf1]; norm_num
      · have := hz j hj; simp only [LinearMap.smul_apply, smul_eq_mul]; rw [this, mul_zero]
    · ext j
      constructor
      · intro hj; have := hz j hj; show (f (hom v i))⁻¹ * f (hom v j) = 0; rw [this, mul_zero]
      · rintro hj rfl
        have hj' : (f (hom v j))⁻¹ * f (hom v j) = 0 := hj
        rw [inv_mul_cancel₀ hf1] at hj'; exact one_ne_zero hj'
    · by_cases hiZ : i ∈ Z
      · right; ext j; simp only [Set.mem_univ, iff_true]; by_cases hj : j = i
        · exact hj ▸ hiZ
        · exact hsub hj
      · left; exact Set.Subset.antisymm (fun j hj h => hiZ (h ▸ hj)) hsub
  have hr : finrank ℝ (Submodule.span ℝ (hom v '' F)) + finrank ℝ (Submodule.span ℝ (hom v '' G)) ≤ 5 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (hom v '' F)) (Submodule.span ℝ (hom v '' G))
    rw [hd.eq_bot, finrank_bot] at h1
    have h2 := Submodule.finrank_le (Submodule.span ℝ (hom v '' F) ⊔ Submodule.span ℝ (hom v '' G))
    rw [finrank_Eh] at h2
    omega
  rcases (by omega : finrank ℝ (Submodule.span ℝ (hom v '' F)) ≤ 2 ∨ finrank ℝ (Submodule.span ℝ (hom v '' G)) ≤ 2) with h | h
  · exact key F G hF hFG hd h
  · exact key G F hG (by rw [Set.union_comm]; exact hFG) hd.symm h

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.no_finite_list
#print axioms UniquePolytopes.Text.join_is_pyramid
