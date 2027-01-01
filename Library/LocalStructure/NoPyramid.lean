/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Helpers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let the facet G of v contain all vertices but i. The pyramid over G has the faces of v, so it is projectively unique as v is. The classes of the pyramid
over G correspond to the classes of G, so G is a projectively unique 3-polytope. Such a polytope has at most 11 vertices and facets in all, so v has at most 12 vertices.

=== STATEMENTS
`not_pyramid`: A projectively unique 4-polytope with more than 12 vertices is not a pyramid.


FIDELITY. `PT4FlagP.IsPyramid v` says that all vertices but one are the vertices of one facet.
-/

/-! # Local structure: not a pyramid

An extract: this file holds only the declarations that the theorems of this repository use. -/

set_option linter.unusedSectionVars false
namespace PT4.Ger

open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)
open PT4.G (FaceAs Cls cl pyr)
open PT4Fin (IsFacet hom)

/-- **A projectively unique 4-polytope with more than 12 vertices is not a pyramid.**
HAND PROOF. See the heading.
FIDELITY. `PT4FlagP.IsPyramid v` says that all vertices but one are the vertices of one facet. The printed text uses this fact in the choice of a polytope with many vertices. -/
theorem not_pyramid {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v) (hc : 12 < Fintype.card V) : ¬ PT4FlagP.IsPyramid v := by
  classical
  rintro ⟨i, hi⟩
  let e : {j // j ≠ i} → V := Subtype.val
  have hr : Set.range e = {j | j ≠ i} := by ext j; simp [e]
  have hf := (PT4Fin.isFacet_iff v hv _).1 hi
  obtain ⟨G, hG, hGv, -⟩ := PT4.Bip.facet_shape hv (e := e) Subtype.val_injective (by rw [hr]; exact hf.1) (by rw [hr]; exact hf.2)
  let σ : Option {j // j ≠ i} ≃ V :=
    { toFun := fun o => o.elim i e
      invFun := fun j => if h : j = i then none else some ⟨j, h⟩
      left_inv := by
        rintro (_ | ⟨j, hj⟩)
        · simp
        · simp [e, hj]
      right_inv := fun j => by by_cases h : j = i <;> simp [e, h] }
  have hG' : FaceAs G (fun o => v (σ o)) (some : {j // j ≠ i} → Option {j // j ≠ i}) := by
    obtain ⟨h1, h2, φ, c, h3, h4⟩ := hGv
    refine ⟨Option.some_injective _, (PT4.G.face_rename v σ _).2 ?_, φ, c, h3, h4⟩
    have : σ '' Set.range (some : {j // j ≠ i} → Option {j // j ≠ i}) = Set.range e := by
      rw [← Set.range_comp]; rfl
    rw [this]; exact h2
  have hcomb : IsCombIso v (pyr G) σ.symm := by
    have h1 : IsCombIso (fun o => v (σ o)) (pyr G) (Equiv.refl _) := PT4.G.comb_pyr hG' (PT4.G.faceAs_pyr G) (PT4.G.comb_refl G)
    intro Z
    have h2 := PT4.G.face_rename v σ (σ.symm '' Z)
    rw [← Set.image_comp, show (σ ∘ σ.symm) = id from funext fun x => σ.apply_symm_apply x, Set.image_id] at h2
    rw [← h2, h1]; simp
  have hs : Subsingleton (Cls (pyr G)) := ⟨fun c c' => by
    obtain ⟨w, rfl⟩ := PT4.G.cl_surj c
    obtain ⟨w', rfl⟩ := PT4.G.cl_surj c'
    have a := hu _ w.1 w.2.1 _ (PT4.G.comb_trans hcomb w.2.2)
    have a' := hu _ w'.1 w'.2.1 _ (PT4.G.comb_trans hcomb w'.2.2)
    have := PT4.G.proj_trans (PT4.G.proj_symm a) a'
    rw [Equiv.symm_trans_self] at this
    exact PT4.G.cl_eq.2 this⟩
  have hn : Nonempty (Cls (pyr G)) := PT4.G.cls_nonempty (PT4.G.poly_pyr hG)
  have h1 : Nat.card (Cls G) = 1 := by rw [← (PT4.G.card_pyr hG).1]; exact Nat.card_eq_one_iff_unique.2 ⟨hs, hn⟩
  have h2 := PT4.Pu3.bound hG (PT4.Du.unique_of_card hG h1)
  have h3 : Fintype.card (Option {j // j ≠ i}) = Fintype.card V := Fintype.card_congr σ
  rw [Fintype.card_option] at h3
  omega

end PT4.Ger
