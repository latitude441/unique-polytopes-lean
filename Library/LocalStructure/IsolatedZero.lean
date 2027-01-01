/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Expressions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A homomorphism of ℝ-algebras respects sums, products and the rational constants. So it takes the value of a polynomial with rational coefficients at a point to the value at the image of the point.

=== STATEMENTS
`pev_map`. `pev g x` is the value of g at x; the coefficients in ℚ are taken in the algebra.
-/

/-! # Local structure: values of polynomials

An extract: this file holds only the declarations that the theorems of this repository use. -/

open MvPolynomial PT4.LocSch PT4.LocSb
set_option linter.unusedSectionVars false
namespace PT4.LocShp

variable {n r : ℕ}
section

variable {A : Type} [CommRing A] [Algebra ℝ A]
theorem pev_map {B : Type} [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (g : MvPolynomial (Fin n) ℚ) (x : Fin n → A) : pev g (fun i => φ (x i)) = φ (pev g x) := by
  obtain ⟨e, he⟩ := toEx g
  rw [he B, he A, ev_map, map_add, AlgHom.commutes]

end

end PT4.LocShp
