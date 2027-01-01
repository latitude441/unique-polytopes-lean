/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridForms.Model

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Section 8, after Lemma 8.1: two caps with disjoint holes that are not empty are not proportional.

HAND PROOF. Let `w' = k w` as functions. The coefficient of `x²` is positive in both caps, so `k > 0`. Then `w' < 0` at a cell if and only if `w < 0` there, so the two holes are the same set.
The hole of `w` is not empty, so the holes are not disjoint.

FIDELITY. Printed: "Two caps with disjoint holes that are not empty are not proportional." Lean (`disjoint_holes_not_proportional`): `w`, `w'` are caps, the holes (the sets of the cells
`(t,r)`, `t < n`, `r < m`, with a negative value) are not empty and disjoint. Then there is no real `k` with `w' = k w` as functions on the plane and no real `k` with `w = k w'`. Nothing is
assumed on the rims, on other caps, or on the columns and the rows, so (G1) is not used. As printed.

Fidelity (verdict of a reader who did not write the file): `disjoint_holes_not_proportional` SAME.
-/

namespace UniquePolytopes.Text
open PT4.Arith PT4.PapForm

/-- the hole of a cap: the cells with a negative value -/
def holeOf (n m : ℕ) (x z : ℕ → ℝ) (w : Ell) : Set (ℕ × ℕ) := {c | c.1 < n ∧ c.2 < m ∧ w.F (x c.1) (z c.2) < 0}

theorem cap_factor_pos {w w' : Ell} (hw : IsCap w) (hw' : IsCap w') {k : ℝ} (h : ∀ a b : ℝ, w'.F a b = k * w.F a b) : 0 < k := by
  have e : w'.la = k * w.la := by
    have h0 := h 0 0
    have h1 := h 1 0
    have h2 := h (-1) 0
    simp only [Ell.F] at h0 h1 h2
    linear_combination (h1 + h2 - 2 * h0) / 2
  have := hw'.1
  rw [e] at this
  exact pos_of_mul_pos_left this hw.1.le

/-- Two caps with disjoint holes that are not empty are not proportional. -/
theorem disjoint_holes_not_proportional {n m : ℕ} {x z : ℕ → ℝ} {w w' : Ell} (hw : IsCap w) (hw' : IsCap w') (h : (holeOf n m x z w).Nonempty)
    (h' : (holeOf n m x z w').Nonempty) (hd : Disjoint (holeOf n m x z w) (holeOf n m x z w')) :
    (¬ ∃ k : ℝ, ∀ a b : ℝ, w'.F a b = k * w.F a b) ∧ ¬ ∃ k : ℝ, ∀ a b : ℝ, w.F a b = k * w'.F a b := by
  constructor
  · rintro ⟨k, e⟩
    obtain ⟨c, h1, h2, h3⟩ := h
    exact Set.disjoint_left.1 hd ⟨h1, h2, h3⟩ ⟨h1, h2, by rw [e]; exact mul_neg_of_pos_of_neg (cap_factor_pos hw hw' e) h3⟩
  · rintro ⟨k, e⟩
    obtain ⟨c, h1, h2, h3⟩ := h'
    exact Set.disjoint_left.1 hd ⟨h1, h2, by rw [e]; exact mul_neg_of_pos_of_neg (cap_factor_pos hw' hw e) h3⟩ ⟨h1, h2, h3⟩

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.disjoint_holes_not_proportional
