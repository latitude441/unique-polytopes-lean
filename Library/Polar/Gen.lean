/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FinitelyManyFacets.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The facet forms of a polytope generate the valid forms, and faces are spanned by them.
(facet_gen) If all facet forms are >= 0 at y, each valid form is >= 0 at y: this is `gen`, for each facet one form, unique up to a factor. (cone_at) Let y be >= 0 on the forms of the facets that contain K, and let k be the sum of the points of K. For small e > 0 all facet forms are >= 0 at k + e y, so each valid form g that is 0 on K has g(y) >= 0. (face_span) Let K be a face and let y be a zero of each facet form that vanishes on K. Then y is in the span of K: by (cone_at) for y and -y each valid form that is 0 on K is 0 at y. K is the zero set of a valid form g, and for each form f that is 0 on K, g + e f is valid for a small e > 0. So f(y) = 0 for all forms that vanish on K. (rank_vs) The span of the points (1, v_i), i in Z, has dimension 1 + dim aff Z. (facet_vs) So a facet is a face of affine dimension d - 1.

=== STATEMENTS
* facet_gen, face_span : Let v_i be the vertices of a d-polytope, x_i = (1, v_i), and let h_F be a linear form for each facet F, >= 0 at all x_i and 0 at x_i exactly for i in F.
* forms : a chosen form for each facet
* small : a small multiple of any function can be added to one that is >= 0, if it is >= 0 at the zeros
* cone_at : If y is >= 0 on the forms of the facets that contain K, then each valid form that vanishes on K is >= 0 at y
* span_of_valid : a point where the valid forms that vanish on the face K are 0 is in the span of K
* rank_vs : The span of the points (1, v_i) has one dimension more than the affine hull
-/

/-! # Polar: gen

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4Fin

export PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)

end PT4Fin

open Module

namespace PT4.Sm2

open PT4Fin

section gen

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- a chosen form for each facet -/
theorem forms (v : ι → Fin d → ℝ) : ∃ h : Fct v → Dual ℝ (Eh d), (∀ F i, 0 ≤ h F (hom v i)) ∧ ∀ F i, h F (hom v i) = 0 ↔ i ∈ F.1 := by
  choose h h1 h2 using fun F : Fct v => (face_iff v _).1 F.2.1
  refine ⟨h, h1, fun F i => ?_⟩
  have : i ∈ F.1 ↔ i ∈ {i | h F (1, v i) = 0} := by rw [← h2 F]
  exact this.symm

/-- the facet forms generate the valid forms -/
theorem facet_gen (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) (h : Fct v → Dual ℝ (Eh d)) (h1 : ∀ F i, 0 ≤ h F (hom v i))
    (h2 : ∀ F i, h F (hom v i) = 0 ↔ i ∈ F.1) (y : Eh d) (hy : ∀ F, 0 ≤ h F y) : ∀ g : Dual ℝ (Eh d), (∀ i, 0 ≤ g (hom v i)) → 0 ≤ g y := by
  refine gen (hom v) hs y fun f hf hr => ?_
  have hr' : finrank ℝ (Submodule.span ℝ (hom v '' {i | f (hom v i) = 0})) = d := by
    rw [finrank_Eh] at hr; omega
  let F : Fct v := ⟨{i | f (hom v i) = 0}, (face_iff v _).2 ⟨f, hf, rfl⟩, hr'⟩
  have hmem : ∀ i, f (hom v i) = 0 ↔ h F (hom v i) = 0 := fun i => (h2 F i).symm
  obtain ⟨j, hj⟩ : ∃ j, j ∉ F.1 := by
    by_contra hc
    push Not at hc
    exact F.ne_univ v hs (Set.eq_univ_of_forall hc)
  have hfj : 0 < f (hom v j) := lt_of_le_of_ne (hf j) fun h => hj h.symm
  have hhj : 0 < h F (hom v j) := lt_of_le_of_ne (h1 F j) fun h => hj ((hmem j).2 h.symm)
  obtain ⟨c, hc⟩ := form_unique _ F.2.2 (h F) f (by intro h0; rw [h0] at hhj; exact lt_irrefl _ hhj)
    (zero_on_span v F.1 (h F) fun i hi => (hmem i).1 hi) (zero_on_span v F.1 f fun i hi => hi)
  have hcp : 0 < c := by
    rw [hc, LinearMap.smul_apply, smul_eq_mul] at hfj
    exact pos_of_mul_pos_left hfj hhj.le
  rw [hc, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg hcp.le (hy F)

/-- a small multiple of any function can be added to one that is >= 0, if it is >= 0 at the zeros -/
theorem small {κ : Type} [Finite κ] (a b : κ → ℝ) (h : ∀ k, 0 ≤ a k ∧ (a k = 0 → 0 ≤ b k)) : ∃ e : ℝ, 0 < e ∧ ∀ k, 0 ≤ a k + e * b k := by
  have h1 : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ k, 0 ≤ a k + e * b k := by
    rw [Filter.eventually_all]
    intro k
    rcases (h k).1.lt_or_eq with h0 | h0
    · have ct : Continuous fun e : ℝ => a k + e * b k := by fun_prop
      have : ∀ᶠ e in nhds (0 : ℝ), 0 < a k + e * b k := ct.continuousAt.eventually_const_lt (by simpa using h0)
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun e he => he.le
    · filter_upwards [self_mem_nhdsWithin] with e he
      rw [← h0, zero_add]
      exact mul_nonneg (le_of_lt he) ((h k).2 h0.symm)
  obtain ⟨e, he, h2⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨e, h2, he⟩

/-- if y is >= 0 on the forms of the facets that contain K, then each valid form that vanishes on K is >= 0 at y -/
theorem cone_at (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) (h : Fct v → Dual ℝ (Eh d)) (h1 : ∀ F i, 0 ≤ h F (hom v i))
    (h2 : ∀ F i, h F (hom v i) = 0 ↔ i ∈ F.1) (K : Set ι) (y : Eh d) (hy : ∀ F : Fct v, K ⊆ F.1 → 0 ≤ h F y)
    (g : Dual ℝ (Eh d)) (hg : ∀ i, 0 ≤ g (hom v i)) (gK : ∀ i ∈ K, g (hom v i) = 0) : 0 ≤ g y := by
  classical
  haveI : Finite (Fct v) := inferInstance
  let k : Eh d := ∑ i ∈ Finset.univ.filter (fun i => i ∈ K), hom v i
  obtain ⟨e, he, h3⟩ := small (fun F : Fct v => h F k) (fun F => h F y) (fun F => by
    have e1 : h F k = ∑ i ∈ Finset.univ.filter (fun i => i ∈ K), h F (hom v i) := map_sum _ _ _
    refine ⟨by simp only [e1]; exact Finset.sum_nonneg fun i _ => h1 F i, fun h0 => hy F fun i hi => ?_⟩
    simp only [e1] at h0
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => h1 F i] at h0
    exact (h2 F i).1 (h0 i (by simp [hi])))
  have := facet_gen v hs h h1 h2 (k + e • y) (fun F => by rw [map_add, map_smul, smul_eq_mul]; exact h3 F) g hg
  have gk : g k = 0 := by
    show g (∑ i ∈ _, hom v i) = 0
    rw [map_sum]; exact Finset.sum_eq_zero fun i hi => gK i (Finset.mem_filter.1 hi).2
  rw [map_add, map_smul, smul_eq_mul, gk, zero_add] at this
  exact nonneg_of_mul_nonneg_right this he

/-- a point where the valid forms that vanish on the face K are 0 is in the span of K -/
theorem span_of_valid (v : ι → Fin d → ℝ) (K : Set ι) (hK : IsFace v K) (y : Eh d)
    (hy : ∀ g : Dual ℝ (Eh d), (∀ i, 0 ≤ g (hom v i)) → (∀ i ∈ K, g (hom v i) = 0) → g y = 0) : y ∈ Submodule.span ℝ (hom v '' K) := by
  by_contra hn
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have fK : ∀ i ∈ K, f (hom v i) = 0 := fun i hi => by
    have : f (hom v i) ∈ (Submodule.span ℝ (hom v '' K)).map f := Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, hi, rfl⟩)
    rw [f2] at this; exact (Submodule.mem_bot ℝ).1 this
  obtain ⟨g, g1, g2⟩ := (face_iff v _).1 hK
  have gK : ∀ i, g (hom v i) = 0 ↔ i ∈ K := fun i => by rw [g2]; exact Iff.rfl
  obtain ⟨e, he, h3⟩ := small (fun i => g (hom v i)) (fun i => f (hom v i)) fun i => ⟨g1 i, fun h0 => (fK i ((gK i).1 h0)).ge⟩
  have a1 := hy g g1 fun i hi => (gK i).2 hi
  have a2 := hy (g + e • f) (fun i => h3 i) fun i hi => by
    rw [LinearMap.add_apply, LinearMap.smul_apply, (gK i).2 hi, fK i hi, smul_zero, add_zero]
  rw [LinearMap.add_apply, LinearMap.smul_apply, a1, zero_add, smul_eq_mul] at a2
  exact f1 ((mul_eq_zero.1 a2).resolve_left he.ne')

theorem face_span (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) (h : Fct v → Dual ℝ (Eh d)) (h1 : ∀ F i, 0 ≤ h F (hom v i))
    (h2 : ∀ F i, h F (hom v i) = 0 ↔ i ∈ F.1) (K : Set ι) (hK : IsFace v K) (y : Eh d) (hy : ∀ F : Fct v, K ⊆ F.1 → h F y = 0) :
    y ∈ Submodule.span ℝ (hom v '' K) := by
  refine span_of_valid v K hK y fun g g1 g2 => le_antisymm ?_ (cone_at v hs h h1 h2 K y (fun F hF => (hy F hF).ge) g g1 g2)
  have := cone_at v hs h h1 h2 K (-y) (fun F hF => by rw [map_neg, hy F hF, neg_zero]) g g1 g2
  rw [map_neg] at this; linarith

/-- the span of the points (1, v_i) has one dimension more than the affine hull -/
theorem rank_vs (v : ι → Fin d → ℝ) (Z : Set ι) (hZ : Z.Nonempty) :
    finrank ℝ (Submodule.span ℝ (hom v '' Z)) = finrank ℝ (vectorSpan ℝ (v '' Z)) + 1 := by
  obtain ⟨z, hz⟩ := hZ
  let J : (Fin d → ℝ) →ₗ[ℝ] Eh d := LinearMap.inr ℝ ℝ (Fin d → ℝ)
  have hJ : Function.Injective J := LinearMap.inr_injective
  have e : Submodule.span ℝ (hom v '' Z) = Submodule.span ℝ {hom v z} ⊔ (vectorSpan ℝ (v '' Z)).map J := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have : hom v i = hom v z + J (v i - v z) := by
        apply Prod.ext
        · show (1 : ℝ) = 1 + 0; rw [add_zero]
        · show v i = v z + (v i - v z); abel
      rw [this]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) (Submodule.mem_map_of_mem (vsub_mem_vectorSpan ℝ ⟨i, hi, rfl⟩ ⟨z, hz, rfl⟩))
    · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem]
      refine ⟨Submodule.subset_span ⟨z, hz, rfl⟩, ?_⟩
      rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_image_of_mem v hz), Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
      have : J (v i -ᵥ v z) = hom v i - hom v z := by
        apply Prod.ext
        · show (0 : ℝ) = 1 - 1; rw [sub_self]
        · rfl
      show J (v i -ᵥ v z) ∈ _
      rw [this]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩) (Submodule.subset_span ⟨z, hz, rfl⟩)
  have hd : Submodule.span ℝ {hom v z} ⊓ (vectorSpan ℝ (v '' Z)).map J = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨q, _, hq⟩ := h2
    have : (0 : ℝ) = t * 1 := congrArg Prod.fst hq
    rw [mul_one] at this
    rw [← this, zero_smul]; exact Submodule.zero_mem _
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {hom v z}) ((vectorSpan ℝ (v '' Z)).map J)
  rw [← e, hd, finrank_bot, ← (Submodule.equivMapOfInjective J hJ (vectorSpan ℝ (v '' Z))).finrank_eq, finrank_span_singleton] at h
  · omega
  · intro h0; exact one_ne_zero (congrArg Prod.fst h0)

end gen

end PT4.Sm2
