/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.LocalStructure.NoPyramid
import Library.LinearSize.Main

/-! # The number of vertices is linear in the size of a system with one solution

The hand proof and the fidelity statement are in the comment of the theorem. -/

namespace PT4.Ger

open PU6 (IsPolytope IsCombIso IsProjIso ProjectivelyUnique)
open PT4.Sz

/-- **A LINEAR BOUND FOR THE NUMBER OF VERTICES.**
Printed words: "There is a constant C with the following property. Let a system consist of B unknowns and conditions in all, where each condition has one of the forms x_a + x_b = x_c, x_a x_b = x_c, x_a = 1, x_a > 0, and let it have exactly one real solution x. Then there is
a projectively unique 4-polytope, not a pyramid, with at most C(B + 1) vertices and with the least field of realization ℚ(x)."
HAND PROOF. By `prog_polytope` there is a 4-polytope Q_x with at most 53785 B + 111373 vertices such that each polytope with the faces of Q_x is projectively equivalent, by the given matching, to Q_y for exactly one solution y. There is only
one solution, so Q_x is projectively unique. It has a realization over L exactly if all x_i are in L. It has more than 12 vertices, so it is not a pyramid (`not_pyramid`).
FIDELITY. `P.size` = B counts the unknowns and the conditions, `P.Sol` is the set of the real solutions. The constants are explicit here, C = 111373 is enough. A realization over L of the polytope: a polytope with vertices in L^4 that is
projectively equivalent to it; for a projectively unique polytope these are all polytopes with the same faces. `Subfield.closure (Set.range x)` is ℚ(x). If the system describes a root of a polynomial, the conditions that isolate this
root count too. -/
theorem one_solution (P : Prog) (x : Fin P.n → ℝ) (hx : x ∈ P.Sol) (h1 : ∀ y ∈ P.Sol, y = x) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), Fintype.card V ≤ 53785 * P.size + 111373 ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧
      ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ) (σ : V ≃ κ), IsPolytope w ∧ IsCombIso v w σ ∧ ∀ i l, w i l ∈ L) ↔ Subfield.closure (Set.range x) ≤ L := by
  obtain ⟨V, fV, Q, c1, c2, h2, -, -, h5, h6⟩ := prog_polytope P
  have hu : ProjectivelyUnique (Q ⟨x, hx⟩) := fun κ _ w _ σ hσ => by
    obtain ⟨y', hy', -⟩ := h5 ⟨x, hx⟩ κ w σ hσ
    rwa [show y' = ⟨x, hx⟩ from Subtype.ext (h1 _ y'.2)] at hy'
  refine ⟨V, fV, Q ⟨x, hx⟩, c2, h2 _, hu, not_pyramid (h2 _) hu (by omega), fun L => ?_⟩
  have e : (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ) (σ : V ≃ κ), IsPolytope w ∧ IsCombIso (Q ⟨x, hx⟩) w σ ∧ ∀ i l, w i l ∈ L) ↔
      ∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ) (σ : V ≃ κ), IsPolytope w ∧ IsProjIso (Q ⟨x, hx⟩) w σ ∧ ∀ i l, w i l ∈ L := by
    refine exists_congr fun κ => exists_congr fun _ => exists_congr fun w => exists_congr fun σ => and_congr_right fun hw => and_congr_left fun _ => ⟨fun h => hu κ w hw σ h, fun h => ?_⟩
    have h' : IsProjIso (Q ⟨x, hx⟩) (fun i => w (σ i)) (Equiv.refl V) := h
    exact fun Z => (PT4.G.proj_comb h' Z).trans ((PT4.G.face_rename w σ _).trans (by simp))
  rw [e, h6, Subfield.closure_le]
  exact ⟨fun h => by rintro _ ⟨i, rfl⟩; exact h i, fun h i => h ⟨i, rfl⟩⟩

end PT4.Ger
