/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Challenge
public import Library.PaperForms.Pyramids

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Pyramids and fields of realization: part (c) of the lemma on pyramids (Lemma 2.1)

HAND PROOF. Let `P` be a `d`-polytope with the vertices `v_i`, let `R` be a pyramid over `P`, and let `L` be a subfield of `ℝ`.
(1) Let `P'` be a polytope with the face lattice of `P` and with all coordinates in `L`. Put `P'` in the hyperplane `x_{d+1} = 0` of `ℝ^(d+1)` and take the apex `(0, …, 0, 1)`.
All coordinates of this pyramid are in `L`. A set of vertices of a pyramid is a face if and only if its part in the base is a face of the base. So the pyramids over `P'` and over `P`
have the same face lattice.
(2) Conversely let `Q` be a polytope with the face lattice of `R` and with all coordinates in `L`. The base of `R` is a facet, so the vertices of `Q` that correspond to it are the
vertices of a facet `F` of `Q`. Let `b + a_1 x_1 + … + a_(d+1) x_(d+1) = 0` be the hyperplane of `F`. Some `a_k` is not `0`. So the projection that omits the coordinate `x_k` is
injective on this hyperplane, and it maps `F` to an affinely isomorphic `d`-polytope in `ℝ^d`. Its coordinates are coordinates of vertices of `Q`, so they are in `L`. The faces of `F`
are the faces of `Q` in `F`. They correspond to the faces of `R` in its base, and these are the faces of `P`. This step is `PT4.G.pyr_base` of the library.
The polytope `P` need not be projectively unique.

STATEMENTS.
* `pyramid_realization` : let `v` be the finite family of the vertices of a `d`-polytope, `w` any pyramid over `v`, and `L` a subfield of `ℝ`. Some polytope with the face lattice of `w`
  has all vertex coordinates in `L` if and only if some polytope with the face lattice of `v` has all vertex coordinates in `L`.
* `pyramid_leastField` : with the same `v` and `w`, a subfield `K` of `ℝ` is the least field of realization of `w` if and only if it is the least field of realization of `v`.
A realization over `L` is `HasRealizationOver` of `UniquePolytopes.Challenge`, the definition of Section 1: a polytope with the same face lattice whose vertices have all coordinates in `L`.
It is a combinatorial notion: a projective map between `v` and the realization is not asked for. A pyramid is `PL.U1.IsPyramidOver`: an injective affine map carries `v` to
the base, and the apex is not in its image.

FIDELITY. Printed, part (c): "Let L be a subfield of ℝ. The pyramid over a d-polytope P has a realization over L if and only if P has one."
Lean has each dimension `d`; the lemma has `d ≥ 2`. Lean has every pyramid over `v`, not only the one with the apex `(0, …, 0, 1)`.
`pyramid_leastField` is the printed sentence of Section 1 "a polytope and the pyramid over it have the same least field". It does not state that a least field exists;
for a projectively unique polytope this is `UniquePolytopes.Strength.least_field`.
-/

namespace UniquePolytopes.PyramidField

open UniquePolytopes.Challenge PT4.G

/-- **Lemma 2.1 (c).** A pyramid `w` over a polytope `v` has a realization over the subfield `L` of `ℝ` if and only if `v` has one.

HAND PROOF. If `y` is a realization of `v` over `L`, then the pyramid over `y` with the apex `(0, …, 0, 1)` has its coordinates in `L`, and it has the face lattice of `w`, because the faces of
a pyramid are determined by those of its base. Conversely let `q` be a realization of `w` over `L`. Its vertices that correspond to the base are the vertices of a facet. A coordinate with a
coefficient that is not `0` in the equation of this facet can be omitted: the projection is injective on the hyperplane of the facet. The image is a polytope in `ℝ^d` with the face lattice
of `v`, and its coordinates are among those of `q`.

FIDELITY. `v` is any polytope with finitely many vertices, projectively unique or not, in each dimension `d`; `w` is any pyramid over `v`. -/
theorem pyramid_realization {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {w : Option V → Fin (d + 1) → ℝ}
    (hw : PL.U1.IsPyramidOver v w) (L : Subfield ℝ) : HasRealizationOver w L ↔ HasRealizationOver v L := by
  have c1 : PU6.IsCombIso (pyr v) w (Equiv.refl _) := comb_pyr (faceAs_pyr v) (PL.U1.faceAs hw) (fun Z => by simp)
  constructor
  · rintro ⟨κ, _, q, hq, ⟨σ, hσ⟩, hL⟩
    have c2 : PU6.IsCombIso (pyr v) q σ := fun Z => by
      have := c1 Z
      rw [Equiv.coe_refl, Set.image_id] at this
      rw [this]; exact hσ Z
    obtain ⟨w', hw', -⟩ := all_names hq c2
    obtain ⟨G, k, -, -, -, hG, -⟩ := pyr_base hv w'
    exact ⟨V, Fintype.ofFinite V, G.1, G.2.1, ⟨Equiv.refl V, G.2.2⟩, fun i j => by rw [hG, hw']; exact hL _ _⟩
  · rintro ⟨κ, _, y, hy, ⟨σ, hσ⟩, hL⟩
    refine ⟨Option κ, inferInstance, pyr y, poly_pyr hy, ⟨Equiv.optionCongr σ, fun Z => ?_⟩, ?_⟩
    · have e : (some ⁻¹' (Equiv.optionCongr σ '' Z) : Set κ) = σ '' (some ⁻¹' Z) := by
        ext j
        constructor
        · rintro ⟨_ | i, hi, hj⟩
          · simp at hj
          · exact ⟨i, hi, Option.some_injective _ (by simpa using hj)⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨some i, hi, by simp⟩
      exact (faces_pyr (PL.U1.faceAs hw) Z).trans ((hσ _).trans (by rw [← e]; exact (faces_pyr (faceAs_pyr y) _).symm))
    · rintro (_ | i) j
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [pyr]
        · simp [pyr]
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [pyr]
        · simpa [pyr] using hL i j

/-- **A polytope and a pyramid over it have the same least field.** Let `w` be a pyramid over the polytope `v`, and let `K` be a subfield of `ℝ`. For each subfield `L` of `ℝ` the pyramid `w` has a
realization over `L` exactly if `K ⊆ L`, if and only if the same is true for `v`.

HAND PROOF. By `pyramid_realization`, `w` and `v` have realizations over the same subfields of `ℝ`.

FIDELITY. The sentence of Section 1 that a polytope has the same least field as the pyramid over it. That a least field exists is not stated here; for projectively unique polytopes it is
`UniquePolytopes.Strength.least_field`. -/
theorem pyramid_leastField {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {w : Option V → Fin (d + 1) → ℝ}
    (hw : PL.U1.IsPyramidOver v w) (K : Subfield ℝ) :
    (∀ L : Subfield ℝ, HasRealizationOver w L ↔ K ≤ L) ↔ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L :=
  forall_congr' fun L => by rw [pyramid_realization hv hw L]

end UniquePolytopes.PyramidField
