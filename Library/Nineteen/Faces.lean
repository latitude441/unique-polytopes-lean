/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Nineteen.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.Faces: the faces of the affine polytope are the zero sets of the nonnegative linear forms on the vectors.
SOURCE: the proof of `PU6.affine_of_homog` (Library.DimSix.Main), copied, with two more conclusions.
HAND PROOF. As there; a valid affine inequality b + a.v >= 0 is the linear form (t, u) -> b t + a.u on R x R^d, and x_i is a positive multiple of the image of (1, v_i).
FIDELITY. The first two conclusions are those of `PU6.affine_of_homog`; the third one describes all faces in the sense of `PU6.IsFace`,
and the fourth one gives the rank of the vectors (1, v_i), i in Z.
-/

open Module

namespace PU6

theorem affine_faces {ι : Type} [Fintype ι] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    (hd : finrank ℝ E = d + 1) (x : ι → E) (hx : HPoly x) (hu : HPU x) :
    ∃ v : ι → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧
      (∀ Z : Set ι, IsFace v Z ↔ ∃ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) ∧ Z = {i | H (x i) = 0}) ∧
      ∀ Z : Set ι, finrank ℝ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' Z)) = finrank ℝ (Submodule.span ℝ (x '' Z)) := by
  obtain ⟨hspan, ⟨l, hl⟩, hvert⟩ := hx
  -- some vector with l e0 = 1
  have hne : ∃ e0 : E, l e0 = 1 := by
    by_cases h : ∃ i : ι, True
    · obtain ⟨i, _⟩ := h
      exact ⟨(1 / l (x i)) • x i, by rw [map_smul, smul_eq_mul]; have := (hl i).ne'; field_simp⟩
    · exfalso
      have hr : Set.range x = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; rintro _ ⟨i, _⟩; exact h ⟨i, trivial⟩
      rw [hr, Submodule.span_empty] at hspan
      have h0 : finrank ℝ (⊤ : Submodule ℝ E) = 0 := by rw [← hspan]; exact finrank_bot ℝ E
      rw [finrank_top, hd] at h0; omega
  obtain ⟨e0, he0⟩ := hne
  have hs : Function.Surjective l := fun t => ⟨t • e0, by rw [map_smul, he0, smul_eq_mul, mul_one]⟩
  have hk := LinearMap.finrank_range_add_finrank_ker l
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, hd] at hk
  let φ : LinearMap.ker l ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  let Ψ : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] E := (LinearMap.toSpanSingleton ℝ E e0).coprod ((LinearMap.ker l).subtype.comp φ.symm.toLinearMap)
  have hΨ : ∀ t u, Ψ (t, u) = t • e0 + (φ.symm u : E) := fun t u => by simp [Ψ]
  have hlΨ : ∀ t u, l (Ψ (t, u)) = t := fun t u => by
    rw [hΨ, map_add, map_smul, he0, LinearMap.mem_ker.1 (φ.symm u).2]; simp
  have injΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨t, u⟩ h
    have ht : t = 0 := by rw [← hlΨ t u, h, map_zero]
    rw [hΨ, ht, zero_smul, zero_add] at h
    have h2 : φ.symm u = 0 := Subtype.ext h
    rw [LinearEquiv.map_eq_zero_iff] at h2
    rw [ht, h2]; rfl
  have hfr : finrank ℝ (ℝ × (Fin d → ℝ)) = finrank ℝ E := by
    rw [hd, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; omega
  have surΨ : Function.Surjective Ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 injΨ
  let Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E := LinearEquiv.ofBijective Ψ ⟨injΨ, surΨ⟩
  have hΘ : ∀ p, l (Θ p) = p.1 := fun p => hlΨ p.1 p.2
  let v : ι → Fin d → ℝ := fun i => (1 / l (x i)) • (Θ.symm (x i)).2
  have hv : ∀ i, ((1, v i) : ℝ × (Fin d → ℝ)) = (1 / l (x i)) • Θ.symm (x i) := by
    intro i
    apply Prod.ext
    · show (1 : ℝ) = 1 / l (x i) * (Θ.symm (x i)).1
      rw [← hΘ, LinearEquiv.apply_symm_apply]; have := (hl i).ne'; field_simp
    · rfl
  have hxv : ∀ i, x i = l (x i) • Θ (1, v i) := by
    intro i
    rw [hv, map_smul, LinearEquiv.apply_symm_apply, smul_smul]
    have := (hl i).ne'
    rw [show l (x i) * (1 / l (x i)) = 1 by field_simp, one_smul]
  refine ⟨v, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- affine span
    rw [eq_top_iff]
    intro p _
    have hp : Θ (1, p) ∈ Submodule.span ℝ (Set.range x) := by rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hp
    obtain ⟨m, hm⟩ := hp
    have h1 : ((1, p) : ℝ × (Fin d → ℝ)) = ∑ i, (m i * l (x i)) • ((1, v i) : ℝ × (Fin d → ℝ)) := by
      apply Θ.injective
      rw [← hm, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      nth_rewrite 1 [hxv i]
      rw [map_smul, smul_smul]
    have h2 : ∑ i, m i * l (x i) = 1 := by
      have := congrArg Prod.fst h1
      rw [Prod.fst_sum] at this
      simpa using this.symm
    have h3 : p = ∑ i, (m i * l (x i)) • v i := by
      have := congrArg Prod.snd h1
      rw [Prod.snd_sum] at this
      simpa using this
    rw [h3, ← Finset.affineCombination_eq_linear_combination _ _ _ h2]
    exact affineCombination_mem_affineSpan h2 v
  · -- convex position
    intro s i hi
    by_contra his
    obtain ⟨H, h1, h2⟩ := hvert i
    have hconv : Convex ℝ {p : Fin d → ℝ | 0 < H (Θ (1, p))} := by
      intro p hp q hq a b ha hb hab
      show 0 < H (Θ (1, a • p + b • q))
      have e : ((1, a • p + b • q) : ℝ × (Fin d → ℝ)) = a • (1, p) + b • (1, q) := by
        apply Prod.ext
        · simp [hab]
        · rfl
      rw [e, map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hp' : 0 < H (Θ (1, p)) := hp
      have hq' : 0 < H (Θ (1, q)) := hq
      rcases ha.lt_or_eq with h | h
      · have := mul_pos h hp'; have := mul_nonneg hb hq'.le; linarith
      · have hb1 : b = 1 := by linarith
        rw [← h, hb1]; linarith
    have hval : ∀ j, H (x j) = l (x j) * H (Θ (1, v j)) := fun j => by
      nth_rewrite 1 [hxv j]; rw [map_smul, smul_eq_mul]
    have hsub : v '' s ⊆ {p : Fin d → ℝ | 0 < H (Θ (1, p))} := by
      rintro _ ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun h => his (h ▸ hj)
      have := h2 j hji
      rw [hval j] at this
      exact (pos_iff_pos_of_mul_pos this).1 (hl j)
    have h3 : 0 < H (Θ (1, v i)) := convexHull_min hsub hconv hi
    have h4 := mul_pos (hl i) h3
    rw [← hval i, h1] at h4
    exact lt_irrefl _ h4
  · -- projective uniqueness
    intro κ _ w hw σ hσ
    have hfr' : finrank ℝ (ℝ × (Fin d → ℝ)) = finrank ℝ E := hfr
    obtain ⟨g, k, hg⟩ := hu (ℝ × (Fin d → ℝ)) hfr' (fun i => (1, w (σ i))) (by
      intro H hH
      have hval : ∀ i, H (x i) = l (x i) * (H (Θ (1, 0)) + ∑ k, H (Θ (0, Pi.single k 1)) * v i k) := by
        intro i
        nth_rewrite 1 [hxv i]
        rw [map_smul, smul_eq_mul]
        have := dual_coord (H.comp Θ.toLinearMap) 1 (v i)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, one_mul] at this
        rw [this]
      have hz : ∀ i, H (x i) = 0 ↔ H (Θ (1, 0)) + ∑ k, H (Θ (0, Pi.single k 1)) * v i k = 0 := fun i => by
        rw [hval i]; simp [(hl i).ne']
      have hface : IsFace v {i | H (x i) = 0} := by
        refine ⟨H (Θ (1, 0)), fun k => H (Θ (0, Pi.single k 1)), fun i => ?_, ?_⟩
        · have h1 := hH i
          rw [hval i] at h1
          exact nonneg_of_mul_nonneg_right h1 (hl i)
        · ext i; exact hz i
      obtain ⟨b, a, h1, h2⟩ := (hσ _).1 hface
      let H' : Dual ℝ (ℝ × (Fin d → ℝ)) :=
        { toFun := fun p => b * p.1 + ∑ k, a k * p.2 k
          map_add' := by intro p q; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
          map_smul' := by
            intro t p
            simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
            congr 1
            · ring
            · apply Finset.sum_congr rfl; intro k _; ring }
      have hH' : ∀ i, H' (1, w (σ i)) = b + ∑ k, a k * w (σ i) k := fun i => by
        show b * 1 + _ = _; rw [mul_one]
      refine ⟨H', fun i => ⟨by rw [hH']; exact h1 _, ?_⟩⟩
      rw [hH']
      constructor
      · intro h
        have : σ i ∈ σ '' {i | H (x i) = 0} := by rw [h2]; exact h
        obtain ⟨j, hj, hji⟩ := this
        rw [← σ.injective hji]; exact hj
      · intro h
        have : σ i ∈ σ '' {i | H (x i) = 0} := ⟨i, h, rfl⟩
        rw [h2] at this; exact this)
    refine ⟨Θ.trans g, fun i => 1 / (k i * l (x i)), fun i => ⟨by have := (hg i).1; have := hl i; positivity, ?_⟩⟩
    have h0 : ((1, w (σ i)) : ℝ × (Fin d → ℝ)) = (k i * l (x i)) • g (Θ (1, v i)) := by
      rw [mul_smul, ← map_smul g, ← hxv i]; exact (hg i).2
    show g (Θ (1, v i)) = (1 / (k i * l (x i))) • ((1, w (σ i)) : ℝ × (Fin d → ℝ))
    rw [h0, smul_smul]
    have h1 := (hg i).1.ne'
    have h2 := (hl i).ne'
    rw [show 1 / (k i * l (x i)) * (k i * l (x i)) = 1 by field_simp, one_smul]
  · -- the faces are the zero sets of the nonnegative forms
    intro Z
    constructor
    · rintro ⟨b, a, h1, h2⟩
      let H' : Dual ℝ (ℝ × (Fin d → ℝ)) :=
        { toFun := fun p => b * p.1 + ∑ k, a k * p.2 k
          map_add' := by intro p q; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
          map_smul' := by
            intro t p
            simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
            congr 1
            · ring
            · apply Finset.sum_congr rfl; intro k _; ring }
      have hval : ∀ i, H' (Θ.symm (x i)) = l (x i) * (b + ∑ k, a k * v i k) := fun i => by
        have e : Θ.symm (x i) = l (x i) • ((1, v i) : ℝ × (Fin d → ℝ)) := by
          apply Θ.injective; rw [LinearEquiv.apply_symm_apply, map_smul]; exact hxv i
        rw [e, map_smul, smul_eq_mul]
        show _ * (b * 1 + _) = _; rw [mul_one]
      refine ⟨H'.comp Θ.symm.toLinearMap, fun i => ?_, ?_⟩
      · show 0 ≤ H' (Θ.symm (x i)); rw [hval]; exact mul_nonneg (hl i).le (h1 i)
      · rw [h2]; ext i
        show _ ↔ H' (Θ.symm (x i)) = 0
        rw [hval, mul_eq_zero, or_iff_right (hl i).ne']; rfl
    · rintro ⟨H, hH, rfl⟩
      have hval : ∀ i, H (x i) = l (x i) * (H (Θ (1, 0)) + ∑ k, H (Θ (0, Pi.single k 1)) * v i k) := by
        intro i
        nth_rewrite 1 [hxv i]
        rw [map_smul, smul_eq_mul]
        have := dual_coord (H.comp Θ.toLinearMap) 1 (v i)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, one_mul] at this
        rw [this]
      refine ⟨H (Θ (1, 0)), fun k => H (Θ (0, Pi.single k 1)), fun i => ?_, ?_⟩
      · have h1 := hH i
        rw [hval i] at h1
        exact nonneg_of_mul_nonneg_right h1 (hl i)
      · ext i
        show H (x i) = 0 ↔ _
        rw [hval i, mul_eq_zero, or_iff_right (hl i).ne']; rfl
  · -- ranks
    intro Z
    have e : Submodule.span ℝ (x '' Z) = (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' Z)).map Θ.toLinearMap := by
      rw [Submodule.map_span]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨i, hi, rfl⟩
        rw [SetLike.mem_coe, hxv i]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
      · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        have h1 : Θ (1, v i) = (1 / l (x i)) • x i := by rw [hv, map_smul, LinearEquiv.apply_symm_apply]
        show Θ (1, v i) ∈ _
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    rw [e]
    exact (LinearEquiv.finrank_map_eq Θ _).symm

end PU6
