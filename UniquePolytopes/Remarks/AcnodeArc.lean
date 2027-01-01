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
Figure 12.3: the real points of the cubic (12.5) in the frame.

HAND PROOF. The line `ζ = mξ` meets the cubic at 0 (twice) and at one more point, with `ξ = q(m)/(10m(2+15m))`, `ζ = q(m)/(10(2+15m))`, `q(m) = 28 - 36m + 135m² > 0`. For `ξ = 0` the cubic
gives `ζ = 0`. In the frame, `m < 0` is not possible: `ξ > -1/10` or `ζ > -2/5` fails. For `m > 0`, `ξ < 9/10` is `m > 14/27`, and `ζ < 3/5` is `135m² - 126m + 16 < 0`, that is
`m < m_1 = (126 + √7236)/270`. So the other points are the image of the interval `(14/27, m_1)` under a continuous map that is injective, because `m = ζ/ξ`. On it `ξ > 7/10 > 9/34`.
From (12.3), `10(9-4ξ)η = 10ξζ - 3ξ - 9ζ`, and this gives `-1/4 < η < 3/4`. Let `w_1 = A x² + B x + S + P z² + Q z` be 0 at the five points. Then the values at `(-3,1)` and `(4,1)` are
positive multiples of `A(72-34ξ)` and `A(9-34ξ)`. If both are positive, then `ξ < 9/34`.

FIDELITY. Printed (caption of Figure 12.3): "The real points of the cubic (12.5) in the frame $-1/10<\xi<9/10$, $-2/5<\zeta<3/5$. ... in the frame $s_1^*$ and $s_3^*$ are inside
their grid edges. In Lemma 12.3, $w_1$ is positive at the cells $(-3,1)$ and $(4,1)$, and these two conditions together give $\xi<9/34$ (grey). There the cubic has only the
point $0$ ... The other real points in the frame form one arc (thick). On it $s_2^*$ is inside its grid edge too, but $w_1$ is not positive at both cells."
Lean (`figure_12_1`): the set of the points of the cubic in the frame is `{0}` together with the image of an open interval, which is not empty, under a map that is continuous and
injective (the arc); all points of the arc have `ξ > 9/34`; for a point of the arc and `η` with (12.3), the three points `s_1*`, `s_2*`, `s_3*` are inside their edges, and no function `w_1` in the
space of the caps that is 0 at `s_1*, s_2*, s_3*, s_4, s_5` is positive at both cells. That `ξ < 9/34` is forced, on the cubic or not, is a clause of `figure_12_1_frame` (module `FigureFrame`).

Fidelity (verdict of a reader who did not write the file): `figure_12_1` WEAKER than the whole caption. The arc, the isolated point, `s_2*` inside its edge and `w_1` not positive at both cells on the
arc: these agree. Missing here: positivity of `w_1` at both cells gives `ξ < 9/34`, also off the cubic; `s_1*` and `s_3*` are inside their edges for the whole frame, not only on the arc; `η` is determined
by (12.3). The theorem `figure_12_1_caption` of the module `FigureCaption` has the whole caption.
-/

namespace UniquePolytopes.Text
open PL.U3

/-- the left side of (12.5) -/
def cubic (ξ ζ : ℝ) : ℝ := (28 - 20 * ζ) * ξ ^ 2 - 36 * ξ * ζ + (135 - 150 * ξ) * ζ ^ 2

/-- the frame of Figure 12.3 -/
def InFrame (p : ℝ × ℝ) : Prop := -1 / 10 < p.1 ∧ p.1 < 9 / 10 ∧ -2 / 5 < p.2 ∧ p.2 < 3 / 5

/-- the point of the cubic on the line `ζ = mξ` through `0` -/
noncomputable def arc (m : ℝ) : ℝ × ℝ := ((28 - 36 * m + 135 * m ^ 2) / (10 * m * (2 + 15 * m)), (28 - 36 * m + 135 * m ^ 2) / (10 * (2 + 15 * m)))

/-- the upper end of the parameter interval -/
noncomputable def mEnd : ℝ := (126 + Real.sqrt 7236) / 270

theorem mEnd_sq : 135 * mEnd ^ 2 - 126 * mEnd + 16 = 0 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 7236 by norm_num)
  unfold mEnd; linear_combination (1 / 540) * h

theorem mEnd_gt : (14 / 27 : ℝ) < mEnd := by
  have h : (85 : ℝ) < Real.sqrt 7236 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold mEnd; linarith

theorem mEnd_iff {m : ℝ} (h : 14 / 27 < m) : 135 * m ^ 2 - 126 * m + 16 < 0 ↔ m < mEnd := by
  have e := mEnd_sq
  have g := mEnd_gt
  have f : 135 * m ^ 2 - 126 * m + 16 = (m - mEnd) * (135 * (m + mEnd) - 126) := by linear_combination e
  rw [f]
  have p : 0 < 135 * (m + mEnd) - 126 := by linarith
  constructor
  · intro h1; by_contra h2; exact absurd h1 (not_lt.2 (mul_nonneg (by linarith) p.le))
  · intro h1; exact mul_neg_of_neg_of_pos (by linarith) p

/-- Figure 12.3: in the frame the real points of the cubic are `0`, which is the only one with `ξ < 9/34`, and the points of one arc with `ξ > 9/34`. On the arc
`s₁*, s₂*, s₃*` are inside their grid edges, and `w₁` is not positive at both cells `(-3,1)`, `(4,1)`. -/
theorem figure_12_1 :
    {p : ℝ × ℝ | InFrame p ∧ cubic p.1 p.2 = 0} = insert (0, 0) (arc '' Set.Ioo (14 / 27) mEnd) ∧
    (14 / 27 : ℝ) < mEnd ∧ Set.InjOn arc (Set.Ioo (14 / 27) mEnd) ∧ ContinuousOn arc (Set.Ioo (14 / 27) mEnd) ∧
    (∀ p ∈ arc '' Set.Ioo (14 / 27) mEnd, 9 / 34 < p.1) ∧
    (∀ ξ η ζ : ℝ, (ξ, ζ) ∈ arc '' Set.Ioo (14 / 27) mEnd → 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ) →
      (0 < 1 / 10 + ξ ∧ 1 / 10 + ξ < 1) ∧ (0 < 1 / 4 + η ∧ 1 / 4 + η < 1) ∧ (0 < 2 / 5 + ζ ∧ 2 / 5 + ζ < 1) ∧
      ∀ w : ℝ → ℝ → ℝ, FF w → edgeH w (sK 0) (sL 0) (1 / 10 + ξ) = 0 → edgeH w (sK 1) (sL 1) (1 / 4 + η) = 0 → edgeH w (sK 2) (sL 2) (2 / 5 + ζ) = 0 →
        edgeH w (sK 3) (sL 3) (sT 3) = 0 → edgeH w (sK 4) (sL 4) (sT 4) = 0 → ¬ (0 < w (-3) 1 ∧ 0 < w 4 1)) := by
  have num : ∀ m : ℝ, 0 < 28 - 36 * m + 135 * m ^ 2 := fun m => by nlinarith [sq_nonneg (m - 2 / 15)]
  have slope : ∀ m ∈ Set.Ioo (14 / 27 : ℝ) mEnd, (arc m).2 = m * (arc m).1 ∧ 0 < (arc m).1 := by
    rintro m ⟨h1, -⟩
    have h0 : 0 < m := by linarith
    have h2 : 0 < 2 + 15 * m := by linarith
    refine ⟨by simp only [arc]; field_simp, div_pos (num m) (by positivity)⟩
  have frame : ∀ m ∈ Set.Ioo (14 / 27 : ℝ) mEnd, InFrame (arc m) ∧ cubic (arc m).1 (arc m).2 = 0 ∧ 7 / 10 < (arc m).1 := by
    rintro m ⟨h1, h2⟩
    have h0 : 0 < m := by linarith
    have h3 : 0 < 2 + 15 * m := by linarith
    have h4 := (mEnd_iff h1).2 h2
    have h5 : 0 < 10 * m * (2 + 15 * m) := by positivity
    have h6 : 0 < (arc m).1 := (slope m ⟨h1, h2⟩).2
    have h7 : 0 < (arc m).2 := by rw [(slope m ⟨h1, h2⟩).1]; positivity
    refine ⟨⟨by linarith, ?_, by linarith, ?_⟩, ?_, ?_⟩
    · simp only [arc]; rw [div_lt_iff₀ h5]; nlinarith
    · simp only [arc]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    · simp only [arc, cubic]; field_simp; ring
    · simp only [arc]; rw [lt_div_iff₀ h5]; nlinarith [sq_nonneg (m - 5 / 6), sq_nonneg (m - 1)]
  refine ⟨?_, mEnd_gt, ?_, ?_, ?_, ?_⟩
  · ext ⟨ξ, ζ⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      simp only [cubic] at h1 h2 h3 h4 h5
      by_cases h0 : ξ = 0
      · left
        rw [h0] at h5
        have : ζ ^ 2 = 0 := by linarith
        rw [h0, pow_eq_zero_iff (by norm_num)] at *
        rw [this]
      · right
        obtain ⟨m, rfl⟩ : ∃ m, ζ = m * ξ := ⟨ζ / ξ, by field_simp⟩
        have e : ξ * (10 * m * (2 + 15 * m)) = 28 - 36 * m + 135 * m ^ 2 := by
          have : ξ ^ 2 * (28 - 36 * m + 135 * m ^ 2 - ξ * (10 * m * (2 + 15 * m))) = 0 := by linear_combination h5
          have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 h0)
          linarith
        have n := num m
        have hm : m ≠ 0 := by rintro rfl; norm_num at e
        have hm' : 2 + 15 * m ≠ 0 := by intro h; rw [h] at e; linarith
        have h0' : 0 < m := by
          by_contra hc
          have hneg : m < 0 := lt_of_le_of_ne (not_lt.1 hc) hm
          rcases lt_or_gt_of_ne hm' with k | k
          · have a1 : 0 < 10 * (-(2 + 15 * m)) := by linarith
            have a2 : m * ξ * (10 * (2 + 15 * m)) = 28 - 36 * m + 135 * m ^ 2 := by linear_combination e
            nlinarith [mul_pos a1 (by linarith : 0 < m * ξ + 2 / 5), sq_nonneg (m + 4 / 45)]
          · have a1 : 0 < 10 * (-m) * (2 + 15 * m) := mul_pos (mul_pos (by norm_num) (by linarith)) k
            nlinarith [mul_pos a1 (by linarith : 0 < ξ + 1 / 10), sq_nonneg (m - 17 / 150)]
        have k : 0 < 2 + 15 * m := by linarith
        have a1 : 0 < 10 * m * (2 + 15 * m) := by positivity
        have b1 : 14 / 27 < m := by nlinarith [mul_pos a1 (by linarith : 0 < 9 / 10 - ξ)]
        have a2 : m * ξ * (10 * (2 + 15 * m)) = 28 - 36 * m + 135 * m ^ 2 := by linear_combination e
        have b2 : m < mEnd := (mEnd_iff b1).1 (by nlinarith [mul_pos (by linarith : 0 < 10 * (2 + 15 * m)) (by linarith : 0 < 3 / 5 - m * ξ)])
        refine ⟨m, ⟨b1, b2⟩, Prod.ext ?_ ?_⟩
        · simp only [arc]; rw [div_eq_iff a1.ne']; exact e.symm
        · simp only [arc]; rw [div_eq_iff (by positivity)]; linear_combination -a2
    · rintro (h | ⟨m, hm, h⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
        norm_num [InFrame, cubic]
      · obtain ⟨rfl, rfl⟩ : (arc m).1 = ξ ∧ (arc m).2 = ζ := ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        exact ⟨(frame m hm).1, (frame m hm).2.1⟩
  · intro m hm m' hm' h
    have h1 := (slope m hm).1
    have h2 := (slope m' hm').1
    rw [← h] at h2
    exact mul_right_cancel₀ (slope m hm).2.ne' (h1.symm.trans h2)
  · refine ContinuousOn.prodMk (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) <;> rintro m ⟨h1, -⟩ <;>
      (have h0 : 0 < m := by linarith
       positivity)
  · rintro _ ⟨m, hm, rfl⟩; have := (frame m hm).2.2; linarith
  · rintro ξ η ζ ⟨m, hm, e⟩ hη
    obtain ⟨⟨f1, f2, f3, f4⟩, -, f5⟩ := frame m hm
    rw [e] at f1 f2 f3 f4 f5
    simp only at f1 f2 f3 f4 f5
    have f6 : 0 < ζ := by have := (slope m hm).1; rw [e] at this; simp only at this; rw [this]; exact mul_pos (by linarith [hm.1]) (by linarith)
    have q : 0 < 9 - 4 * ξ := by linarith
    have hη' : 10 * (9 - 4 * ξ) * η = 10 * ξ * ζ - 3 * ξ - 9 * ζ := by linear_combination hη
    refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ⟨by linarith, by linarith⟩, ?_⟩
    · by_contra hc
      nlinarith [mul_nonneg q.le (by linarith : 0 ≤ -1 / 4 - η), mul_pos (by linarith : 0 < 9 - 10 * ξ + 1) (by linarith : 0 < 3 / 5 - ζ)]
    · by_contra hc
      nlinarith [mul_nonneg q.le (by linarith : 0 ≤ η - 3 / 4), mul_pos (by linarith : 0 < 9 - 10 * ξ) f6]
    · rintro w hw a1 a2 a3 a4 a5 ⟨p1, p2⟩
      obtain ⟨A, B, S, P, Q, hF⟩ := FF_coef hw
      simp only [edgeH, hF, sK, sL, sT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a1 a2 a3 a4 a5 p1 p2
      push_cast at a1 a2 a3 a4 a5 p1 p2
      have v1 : (ξ - 9 / 5) * B + (ξ - 18 / 5) * A = 0 := by linear_combination a1 - a4
      have r : 0 < 9 / 5 - ξ := by linarith
      have g1 : 0 < A * (72 - 34 * ξ) := by
        have := mul_pos r (by linarith : 0 < 5 * (A * (-3) ^ 2 + B * (-3) + S + (P * 1 ^ 2 + Q * 1)))
        nlinarith [mul_eq_zero_of_left v1 (1 : ℝ), mul_eq_zero_of_right (9 / 5 - ξ) a5]
      have g2 : 0 < A * (9 - 34 * ξ) := by
        have := mul_pos r (by linarith : 0 < 5 * (A * 4 ^ 2 + B * 4 + S + (P * 1 ^ 2 + Q * 1)))
        nlinarith [mul_eq_zero_of_left v1 (1 : ℝ), mul_eq_zero_of_right (9 / 5 - ξ) a5]
      have hA : 0 < A := by
        by_contra hc; nlinarith
      nlinarith

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.figure_12_1
