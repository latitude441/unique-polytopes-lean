/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.Dimension: the dimension of the affine hull of points p_i, i in Z, and the rank of the vectors (1, p_i).
SOURCE: standard linear algebra; written here because no statement in this form was found in Mathlib.
HAND PROOF. Let W be the span of the (1, p_i) and V the direction space of the affine hull. The first coordinate maps W onto R. Each generator lies in the subspace
{(t, u) : u - t p_0 in V}, so an element (0, u) of W has u in V; conversely V is spanned by differences p_i - p_0, and (0, p_i - p_0) is in W. So the kernel is V, and rank and nullity give dim W = dim V + 1.
FIDELITY. General statement; Z is not empty.
-/

open Module
namespace PT4
namespace R19

theorem rank_dim {ι : Type} {d : ℕ} (p : ι → Fin d → ℝ) (Z : Set ι) (hZ : Z.Nonempty) :
    finrank ℝ (Submodule.span ℝ ((fun i => ((1, p i) : ℝ × (Fin d → ℝ))) '' Z)) = finrank ℝ (vectorSpan ℝ (p '' Z)) + 1 := by
  obtain ⟨i0, h0⟩ := hZ
  set W := Submodule.span ℝ ((fun i => ((1, p i) : ℝ × (Fin d → ℝ))) '' Z) with hW
  set V := vectorSpan ℝ (p '' Z) with hV
  let L : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (Fin d → ℝ) := LinearMap.snd ℝ ℝ (Fin d → ℝ) - (LinearMap.fst ℝ ℝ (Fin d → ℝ)).smulRight (p i0)
  have hL : ∀ t u, L (t, u) = u - t • p i0 := fun t u => rfl
  have a1 : W ≤ V.comap L := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    show L (1, p i) ∈ V
    rw [hL, one_smul]
    exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem p hi) (Set.mem_image_of_mem p h0)
  have a2 : V ≤ W.comap (LinearMap.inr ℝ ℝ (Fin d → ℝ)) := by
    rw [hV, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    show ((0 : ℝ), p i - p j) ∈ W
    have := W.sub_mem (Submodule.subset_span (Set.mem_image_of_mem (fun i => ((1, p i) : ℝ × (Fin d → ℝ))) hi)) (Submodule.subset_span (Set.mem_image_of_mem (fun i => ((1, p i) : ℝ × (Fin d → ℝ))) hj))
    simpa using this
  let f : W →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ (Fin d → ℝ)).comp W.subtype
  have hf : Function.Surjective f := fun t => ⟨t • ⟨(1, p i0), Submodule.subset_span (Set.mem_image_of_mem _ h0)⟩, by simp [f]⟩
  have hr := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hf, finrank_top, Module.finrank_self] at hr
  let g : V →ₗ[ℝ] LinearMap.ker f := LinearMap.codRestrict _ (((LinearMap.inr ℝ ℝ (Fin d → ℝ)).comp V.subtype).codRestrict W fun u => a2 u.2) (fun u => by
    show f _ = 0; rfl)
  have hg : Function.Bijective g := by
    constructor
    · intro u v h
      have h1 : ((0 : ℝ), (u : Fin d → ℝ)) = (0, (v : Fin d → ℝ)) := congrArg (fun w : LinearMap.ker f => ((w : W) : ℝ × (Fin d → ℝ))) h
      exact Subtype.ext (Prod.ext_iff.mp h1).2
    · rintro ⟨⟨⟨t, u⟩, hw⟩, hk⟩
      have ht : t = 0 := hk
      subst ht
      have h1 : L (0, u) ∈ V := a1 hw
      rw [hL, zero_smul, sub_zero] at h1
      exact ⟨⟨u, h1⟩, rfl⟩
  have := (LinearEquiv.ofBijective g hg).finrank_eq
  omega

end R19
end PT4
