/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DimSix.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Section 2: the labelled form of the definition implies the form without labels.

HAND PROOF. Let `σ` and `τ` be isomorphisms from the face lattice of `P` to those of `Q` and `R`. By the labelled form there are projective maps `P → Q` and `P → R` that
induce them. The inverse of the first map and then the second map is a projective map `Q → R`.

FIDELITY. Printed: "This is the labelled form of the definition, as in [Adiprasito and Ziegler, Definition 2.0.1 and Section 5.1]. It implies the form without labels: any two polytopes of the
type of $P$ are projectively equivalent." Lean (`labelled_implies_unlabelled`): if `v` is projectively unique (labelled form) and the polytopes `w`, `u` are combinatorially
equivalent to `v`, then `w` and `u` are projectively equivalent. As printed.

Fidelity (verdict of a reader who did not write the file): `labelled_implies_unlabelled` SAME.
-/

namespace UniquePolytopes.Text
open PU6

theorem comb_symm {ι κ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} {σ : ι ≃ κ} (h : IsCombIso v w σ) : IsCombIso w v σ.symm := by
  intro Z
  have := h (σ.symm '' Z)
  rw [← Set.image_comp] at this
  simpa using this.symm

theorem comb_trans {ι κ μ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} {u : μ → Fin d → ℝ} {σ : ι ≃ κ} {τ : κ ≃ μ}
    (h : IsCombIso v w σ) (h' : IsCombIso w u τ) : IsCombIso v u (σ.trans τ) := by
  intro Z
  rw [h Z, h' (σ '' Z), ← Set.image_comp]; rfl

theorem proj_symm {ι κ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} {σ : ι ≃ κ} (h : IsProjIso v w σ) : IsProjIso w v σ.symm := by
  obtain ⟨g, k, h⟩ := h
  refine ⟨g.symm, fun j => (k (σ.symm j))⁻¹, fun j => ⟨inv_pos.2 (h _).1, ?_⟩⟩
  have h1 := (h (σ.symm j)).2
  rw [Equiv.apply_symm_apply] at h1
  rw [LinearEquiv.symm_apply_eq, map_smul, h1, smul_smul, inv_mul_cancel₀ (h _).1.ne', one_smul]

theorem proj_trans {ι κ μ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} {u : μ → Fin d → ℝ} {σ : ι ≃ κ} {τ : κ ≃ μ}
    (h : IsProjIso v w σ) (h' : IsProjIso w u τ) : IsProjIso v u (σ.trans τ) := by
  obtain ⟨g, k, h⟩ := h
  obtain ⟨g', k', h'⟩ := h'
  refine ⟨g.trans g', fun i => k i * k' (σ i), fun i => ⟨mul_pos (h i).1 (h' _).1, ?_⟩⟩
  rw [LinearEquiv.trans_apply, (h i).2, map_smul, (h' _).2, smul_smul]; rfl

/-- The labelled form implies the form without labels. -/
theorem labelled_implies_unlabelled {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} (hu : ProjectivelyUnique v) {κ μ : Type} [Fintype κ] [Fintype μ]
    {w : κ → Fin d → ℝ} {u : μ → Fin d → ℝ} (hw : IsPolytope w) (hu' : IsPolytope u) (h : CombEquiv v w) (h' : CombEquiv v u) : ProjEquiv w u := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨τ, h'⟩ := h'
  exact ⟨_, proj_trans (proj_symm (hu κ w hw σ h)) (hu μ u hu' τ h')⟩

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.labelled_implies_unlabelled
