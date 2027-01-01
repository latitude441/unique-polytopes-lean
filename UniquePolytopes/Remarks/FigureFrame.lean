/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PaperForms.SixCaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Figure 12.3: the clauses of the caption that hold in the whole frame.

HAND PROOF. The first coordinates of `s_1*` and `s_3*` are `1/10 + ξ` in the edge from 0 to 1 and `7/5 + ζ` in the edge from 1 to 2, so "inside the edge" is `-1/10 < ξ < 9/10` and `-2/5 < ζ < 3/5`:
the frame. Equation (12.3) is `10(9-4ξ)η = 10ξζ - 3ξ - 9ζ`, and `9 - 4ξ > 0` in the frame, so it has exactly one solution `η`. Let `w_1 = A x² + B x + S + P z² + Q z` be 0 at `s_1*, s_4, s_5`. Then
`(ξ - 9/5) B + (ξ - 18/5) A = 0`, and `5(9/5-ξ)` times the values at `(-3,1)` and `(4,1)` are `A(72-34ξ)` and `A(9-34ξ)`. If both values are positive, the first gives `A > 0` and the
second gives `ξ < 9/34`. If `ξ < 9/34` and `ζ < 3/5`, then `28-20ζ > 16` and `135-150ξ > 95`, and `4·16·95 > 36²`, so the cubic is 0 only at `ξ = ζ = 0`; then `η = 0` by (12.3).

FIDELITY. Printed (caption of Figure 12.3): "The real points of the cubic (12.5) in the frame $-1/10<\xi<9/10$, $-2/5<\zeta<3/5$. Here $\xi,\eta,\zeta$ are the shifts of $s_1^*,s_2^*,s_3^*$ from
$s_1,s_2,s_3$, and $\eta$ follows from (12.3); in the frame $s_1^*$ and $s_3^*$ are inside their grid edges. In Lemma 12.3, $w_1$ is positive at the cells $(-3,1)$ and
$(4,1)$, and these two conditions together give $\xi<9/34$ (grey). There the cubic has only the point $0$, an isolated point of the curve. So $\xi=\eta=\zeta=0$, that is, $s_\nu^*=s_\nu$, as
the lemma asserts."
Lean (`figure_12_1_frame`): (1) `(ξ,ζ)` is in the frame if and only if `s_1*` and `s_3*` are inside their edges (the parameter of a point in its edge is `1/10 + ξ` and `2/5 + ζ`, strictly between
0 and 1); (2) for each point of the frame, on the cubic or not, there is exactly one `η` with (12.3); (3) for each point of the frame, on the cubic or not, a function `w_1` of the space `F` that is
0 at `s_1*, s_4, s_5` and positive at both cells gives `ξ < 9/34` (the zeros at `s_2*`, `s_3*` are not needed, so Lean asks for less); (4) a point of the frame with `ξ < 9/34` on the cubic, with
`η` from (12.3), has `ξ = η = ζ = 0`. The last clauses of the caption, on the arc, are the theorem `figure_12_1` of the module `AcnodeArc`.

Fidelity (verdict of a reader who did not write the file): `figure_12_1_frame` WEAKER than the whole caption. The clauses on the whole frame agree. Missing here: the other real points in the frame form one arc,
and on this arc `s_2*` is inside its grid edge. The theorem `figure_12_1_caption` of the module `FigureCaption` has the whole caption.
-/

namespace UniquePolytopes.Text
open PL.U3

/-- Figure 12.3, the clauses on the whole frame. -/
theorem figure_12_1_frame :
    (∀ ξ ζ : ℝ, (-1 / 10 < ξ ∧ ξ < 9 / 10 ∧ -2 / 5 < ζ ∧ ζ < 3 / 5) ↔ (0 < 1 / 10 + ξ ∧ 1 / 10 + ξ < 1) ∧ (0 < 2 / 5 + ζ ∧ 2 / 5 + ζ < 1)) ∧
    (∀ ξ ζ : ℝ, -1 / 10 < ξ → ξ < 9 / 10 → -2 / 5 < ζ → ζ < 3 / 5 → ∃! η : ℝ, 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ)) ∧
    (∀ ξ ζ : ℝ, -1 / 10 < ξ → ξ < 9 / 10 → -2 / 5 < ζ → ζ < 3 / 5 → ∀ w : ℝ → ℝ → ℝ, FF w → edgeH w (sK 0) (sL 0) (1 / 10 + ξ) = 0 →
      edgeH w (sK 3) (sL 3) (sT 3) = 0 → edgeH w (sK 4) (sL 4) (sT 4) = 0 → 0 < w (-3) 1 → 0 < w 4 1 → ξ < 9 / 34) ∧
    ∀ ξ η ζ : ℝ, -1 / 10 < ξ → ξ < 9 / 34 → -2 / 5 < ζ → ζ < 3 / 5 → (28 - 20 * ζ) * ξ ^ 2 - 36 * ξ * ζ + (135 - 150 * ξ) * ζ ^ 2 = 0 →
      3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ) → ξ = 0 ∧ η = 0 ∧ ζ = 0 := by
  refine ⟨fun ξ ζ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro ξ ζ _ h2 _ _
    have q : (10 * (9 - 4 * ξ) : ℝ) ≠ 0 := by
      have : 0 < 9 - 4 * ξ := by linarith
      positivity
    refine ⟨(10 * ξ * ζ - 3 * ξ - 9 * ζ) / (10 * (9 - 4 * ξ)), ?_, fun η h => ?_⟩
    · have e : (10 * (9 - 4 * ξ)) * ((10 * ξ * ζ - 3 * ξ - 9 * ζ) / (10 * (9 - 4 * ξ))) = 10 * ξ * ζ - 3 * ξ - 9 * ζ := mul_div_cancel₀ _ q
      linear_combination e
    · rw [eq_div_iff q]; linear_combination h
  · intro ξ ζ h1 h2 _ _ w hw a1 a4 a5 p1 p2
    obtain ⟨A, B, S, P, Q, hF⟩ := FF_coef hw
    simp only [edgeH, hF, sK, sL, sT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a1 a4 a5 p1 p2
    push_cast at a1 a4 a5 p1 p2
    have v1 : (ξ - 9 / 5) * B + (ξ - 18 / 5) * A = 0 := by linear_combination a1 - a4
    have r : 0 < 9 / 5 - ξ := by linarith
    have g1 : 0 < A * (72 - 34 * ξ) := by
      have := mul_pos r (by linarith : 0 < 5 * (A * (-3) ^ 2 + B * (-3) + S + (P * 1 ^ 2 + Q * 1)))
      nlinarith [mul_eq_zero_of_left v1 (1 : ℝ), mul_eq_zero_of_right (9 / 5 - ξ) a5]
    have g2 : 0 < A * (9 - 34 * ξ) := by
      have := mul_pos r (by linarith : 0 < 5 * (A * 4 ^ 2 + B * 4 + S + (P * 1 ^ 2 + Q * 1)))
      nlinarith [mul_eq_zero_of_left v1 (1 : ℝ), mul_eq_zero_of_right (9 / 5 - ξ) a5]
    have hA : 0 < A := pos_of_mul_pos_left g1 (by linarith)
    have := pos_of_mul_pos_right g2 hA.le
    linarith
  · intro ξ η ζ _ h2 _ h4 hc h
    have k1 : 0 < 12 - 20 * ζ := by linarith
    have k2 : 0 < 675 / 17 + 150 * (9 / 34 - ξ) := by linarith
    have hz : 4 * ξ ^ 2 + 40 * ζ ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg k1.le (sq_nonneg ξ), mul_nonneg (by linarith : 0 ≤ 9 / 34 - ξ) (sq_nonneg ζ), sq_nonneg (2 * ξ - 3 * ζ), sq_nonneg (ξ - 3 / 2 * ζ)]
    have z1 : ξ = 0 := by
      have : ξ ^ 2 = 0 := by nlinarith [sq_nonneg ξ, sq_nonneg ζ]
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    have z2 : ζ = 0 := by
      have : ζ ^ 2 = 0 := by nlinarith [sq_nonneg ξ, sq_nonneg ζ]
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    subst z1; subst z2
    exact ⟨rfl, by linarith, rfl⟩

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.figure_12_1_frame
