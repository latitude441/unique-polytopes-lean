/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridLayout.CapLemma
public import Library.GridForms.Grid

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Section 11: the chord caps and the square caps are rigid.

HAND PROOF. This is the criterion (8.2): a cap is rigid if its rim contains the four cells `{x,x'} × {z,z'}` and one more cell that is not in the columns `x,x'` or not in the rows
`z,z'`. Chord cap: the cells `(x_3, d±1)`, `(x_4, d±1)` and `(x_1, d)`. Square cap: the cells `(-1, d±5)`, `(r+1, d±5)` and `(p+1, d+7)`, `r = p²/2`. These are rim cells by (11.1) and (11.2)
(`chord_rim`, `square_rim`).

FIDELITY. Printed: "By (8.2) the chord caps and the square caps are rigid." Lean (`chord_cap_rigid`): `x_1 < x_3 < x_4 < x_2`, `x_1 + x_2 = x_3 + x_4`, the three columns `x_1, x_3, x_4` and
the rows `d-1, d, d+1` are in the grid; then the chord cap is a cap (three positive factors) and is rigid. Lean (`square_cap_rigid`): `p > 2`, the columns `-1, r+1, p+1` and the rows
`d-5, d+5, d+7` are in the grid; then the square cap is a cap and is rigid. The paper assumes more columns and rows, so Lean is stronger. The rims and holes in (11.1), (11.2) are the
theorems `PT4.PapLay.chord_rim`, `PT4.PapLay.square_rim` (`Library/GridLayout/CapLemma.lean`).

Fidelity (verdict of a reader who did not write the file): `chord_cap_rigid` STRONGER: `x_2` need not be a column. `square_cap_rigid` STRONGER: three of the four columns and three of the rows are enough. Both
also give the positive factors. `PT4.PapLay.chord_rim` SAME and `PT4.PapLay.square_rim` SAME (the printed rim cells and the hole cell of each cap).
-/

namespace UniquePolytopes.Text
open PT4.PapLay

/-- The chord caps are rigid: `x₁, x₃, x₄` are columns and `d - 1, d, d + 1` are rows. -/
theorem chord_cap_rigid {n m : ℕ} {x z : ℕ → ℝ} {x₁ x₂ x₃ x₄ d : ℝ} (h1 : x₁ < x₃) (h2 : x₃ < x₄) (h3 : x₄ < x₂) (e : x₁ + x₂ = x₃ + x₄)
    (c1 : IsCol n x x₁) (c3 : IsCol n x x₃) (c4 : IsCol n x x₄) (r1 : IsCol m z (d - 1)) (r2 : IsCol m z d) (r3 : IsCol m z (d + 1)) :
    PT4.PapForm.IsCap (chordCap x₁ x₂ x₄ d) ∧ PT4.PapForm.Rigid n m x z (chordCap x₁ x₂ x₄ d) := by
  obtain ⟨k1, -, k3, -⟩ := chord_rim h1 h2 h3 e d
  obtain ⟨t1, ht1, rfl⟩ := c1
  obtain ⟨t3, ht3, rfl⟩ := c3
  obtain ⟨t4, ht4, rfl⟩ := c4
  obtain ⟨s1, hs1, q1⟩ := r1
  obtain ⟨s2, hs2, q2⟩ := r2
  obtain ⟨s3, hs3, q3⟩ := r3
  have hc : PT4.PapForm.IsCap (chordCap (x t1) x₂ (x t4) d) := by
    refine ⟨by norm_num [chordCap], ?_, ?_⟩ <;> simp only [chordCap] <;> nlinarith
  refine ⟨hc, PT4.PapForm.rigid_crit hc ht3 ht4 hs1 hs3 ht1 hs2 h2.ne (by rw [q1, q3]; linarith) ?_ ?_ ?_ ?_ ?_ (.inl ⟨h1.ne, (h1.trans h2).ne⟩)⟩
  · rw [q1]; exact (k3 _ (.inl rfl)).1
  · rw [q3]; exact (k3 _ (.inr rfl)).1
  · rw [q1]; exact (k3 _ (.inl rfl)).2
  · rw [q3]; exact (k3 _ (.inr rfl)).2
  · rw [q2]; exact k1

/-- The square caps are rigid: `-1, p + 1, p²/2 + 1` are columns and `d - 5, d + 5, d + 7` are rows. -/
theorem square_cap_rigid {n m : ℕ} {x z : ℕ → ℝ} {p d : ℝ} (hp : 2 < p)
    (c1 : IsCol n x (-1)) (c2 : IsCol n x (p ^ 2 / 2 + 1)) (c3 : IsCol n x (p + 1)) (r1 : IsCol m z (d - 5)) (r2 : IsCol m z (d + 5)) (r3 : IsCol m z (d + 7)) :
    PT4.PapForm.IsCap (squareCap p d) ∧ PT4.PapForm.Rigid n m x z (squareCap p d) := by
  obtain ⟨k1, k2, -, -⟩ := square_rim hp d
  obtain ⟨t1, ht1, p1⟩ := c1
  obtain ⟨t2, ht2, p2⟩ := c2
  obtain ⟨t3, ht3, p3⟩ := c3
  obtain ⟨s1, hs1, q1⟩ := r1
  obtain ⟨s2, hs2, q2⟩ := r2
  obtain ⟨s3, hs3, q3⟩ := r3
  have hq : 0 < 48 / (p * (p ^ 2 - 4)) := div_pos (by norm_num) (mul_pos (by linarith) (by nlinarith))
  have hc : PT4.PapForm.IsCap (squareCap p d) := ⟨hq, by norm_num [squareCap], by simp only [squareCap]; positivity⟩
  refine ⟨hc, PT4.PapForm.rigid_crit hc ht1 ht2 hs1 hs2 ht3 hs3 (by rw [p1, p2]; nlinarith) (by rw [q1, q2]; linarith) ?_ ?_ ?_ ?_ ?_
    (.inr ⟨by rw [q3, q1]; linarith, by rw [q3, q2]; linarith⟩)⟩
  · rw [p1, q1]; exact (k1 _ (.inl rfl)).1
  · rw [p1, q2]; exact (k1 _ (.inr rfl)).1
  · rw [p2, q1]; exact (k1 _ (.inl rfl)).2
  · rw [p2, q2]; exact (k1 _ (.inr rfl)).2
  · rw [p3, q3]; exact k2 _ (.inr rfl)

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.chord_cap_rigid
#print axioms UniquePolytopes.Text.square_cap_rigid
