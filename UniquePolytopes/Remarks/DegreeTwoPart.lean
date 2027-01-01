/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.S12_4

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Remark 12.4: the part of degree 2 of the cubic (12.5)

HAND PROOF. The left side of (12.5) is `(28 - 20 ζ) ξ² - 36 ξ ζ + (135 - 150 ξ) ζ²`. We multiply out. It is the sum of `28 ξ² - 36 ξ ζ + 135 ζ²`, which is homogeneous of degree 2, and `-20 ξ² ζ - 150 ξ ζ²`, which is homogeneous of
degree 3. So the first sum is the part of degree 2, and the parts of degree 0 and 1 are 0. The form is positive definite by `form_pos` of the module on Remark 12.4: it is `28 (ξ - 9ζ/14)² + (864/7) ζ²`.

FIDELITY. Printed: "The point 0 is an isolated point of the set of its real points, because the part of degree 2 of (12.5), the quadratic form 28ξ² - 36ξζ + 135ζ², is positive definite." Lean (`degree_two_part`): the homogeneous component of
degree 2 of the polynomial `cubicPoly` of (12.5) is the printed form; the components of degree 0 and 1 are 0; and at each real point other than 0 the value of the component of degree 2 is a positive real number.
That 0 is an isolated real point is a part of `remark_12_4`. The polynomial has complex coefficients, as in that module. No hypothesis.

Reader verdict (the Lean statements were read without the printed text, and then compared with it): `degree_two_part` STRONGER: the polynomial is (12.5) and the part of degree 2 is the printed form and is positive definite; it also says that the parts of degree 0 and 1 are 0. The other sentences of Remark 12.4 are not in it.
-/

namespace UniquePolytopes.Remark124

open MvPolynomial

/-- the cubic is the sum of its parts of degree 2 and 3 -/
theorem cubicPoly_parts : cubicPoly = (C 28 * X 0 ^ 2 + C (-36) * (X 0 * X 1) + C 135 * X 1 ^ 2) + (C (-20) * (X 0 ^ 2 * X 1) + C (-150) * (X 0 * X 1 ^ 2)) := by
  simp only [cubicPoly, map_neg, map_ofNat]; ring

theorem part_two : (C 28 * X 0 ^ 2 + C (-36) * (X 0 * X 1) + C 135 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 :=
  (((isHomogeneous_X_pow 0 2).C_mul 28).add (((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).C_mul (-36))).add ((isHomogeneous_X_pow 1 2).C_mul 135)

theorem part_three : (C (-20) * (X 0 ^ 2 * X 1) + C (-150) * (X 0 * X 1 ^ 2) : MvPolynomial (Fin 2) ℂ).IsHomogeneous 3 :=
  (((isHomogeneous_X_pow 0 2).mul (isHomogeneous_X ℂ 1)).C_mul (-20)).add (((isHomogeneous_X ℂ 0).mul (isHomogeneous_X_pow 1 2)).C_mul (-150))

/-- **Remark 12.4, the part of degree 2.** The part of degree 2 of the polynomial of (12.5) is `28 ξ² - 36 ξ ζ + 135 ζ²`, the parts of degree 0 and 1 are 0, and the part of degree 2 is positive at each real point other than 0. -/
theorem degree_two_part :
    homogeneousComponent 2 cubicPoly = 28 * X 0 ^ 2 - 36 * X 0 * X 1 + 135 * X 1 ^ 2 ∧
    homogeneousComponent 0 cubicPoly = 0 ∧ homogeneousComponent 1 cubicPoly = 0 ∧
    ∀ ξ ζ : ℝ, (ξ, ζ) ≠ (0, 0) → ∃ r : ℝ, 0 < r ∧ eval ![(ξ : ℂ), (ζ : ℂ)] (homogeneousComponent 2 cubicPoly) = r := by
  have e : homogeneousComponent 2 cubicPoly = 28 * X 0 ^ 2 - 36 * X 0 * X 1 + 135 * X 1 ^ 2 := by
    rw [cubicPoly_parts, map_add, homogeneousComponent_of_mem part_two, homogeneousComponent_of_mem part_three]
    simp only [map_neg, map_ofNat]
    norm_num
    ring
  refine ⟨e, ?_, ?_, fun ξ ζ h => ⟨28 * ξ ^ 2 - 36 * ξ * ζ + 135 * ζ ^ 2, form_pos h, ?_⟩⟩
  · rw [cubicPoly_parts, map_add, homogeneousComponent_of_mem part_two, homogeneousComponent_of_mem part_three]; norm_num
  · rw [cubicPoly_parts, map_add, homogeneousComponent_of_mem part_two, homogeneousComponent_of_mem part_three]; norm_num
  · rw [e]; simp

end UniquePolytopes.Remark124
