/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Eng

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE COLUMNS ARE QUOTIENTS OF POLYNOMIALS IN THE COORDINATES OF EVERY REALIZATION, and the polytopes of the engine have coordinates that are quotients in the columns and the caps.
(1) `Alg P`: P is a class of real functions on a set Y that has the rational constants and is closed under +, * and 1/f for f without zeros. Continuous functions, and the functions that are regular over ℚ in given coordinates, are such classes.
(2) `q_eq`. Let g_v be the vectors of the sides and caps in ℝ^5 and let Ψ be a linear isomorphism with g_v = ρ_v Ψ(1, w_v), ρ_v > 0. Then det(g_v1, .., g_v5) = δ ρ_v1 .. ρ_v5 det((1,w_v1), .., (1,w_v5)), δ /= 0. For the sides t and a of the columns and the sides 0, 1, 2 of the rows the determinant on the left is 4 (q_a - q_t), with q_t = f_t + f_(t+1). With the integer columns 0, .., 4: q_0, q_1, q_2 = 1, 3, 5. Put D(t,a) for the determinant on the right and A = D(t,0) D(2,1), B = D(t,1) D(2,0). Each of the vertices t, 0, 1, 2 occurs once in A and once in B, and each row side twice; so A : B = (1 - q_t)(3 - 5) : (3 - q_t)(1 - 5), thus 2A - B /= 0 and q_t = (6A - B)/(2A - B). The columns follow from f_0 = 0 and f_(t+1) = q_t - f_t (`cf`).
(3) `Qc_form`: the coordinates of the polytope Q y are quotients: entry of the vector by the sum of the forms of all valid cells. By `Same` the set of valid cells does not depend on y. So the coordinates are in each class P that has the columns and the cap coefficients.

Notes on the statements. `cf w t` is one formula, the same for every w; `cf_eq` holds for EVERY realization w that is projectively equivalent to a model.

=== STATEMENTS
* Alg : Words. The capped free sum of two polygons: the columns are the sides of a convex polygon whose vertices are the points (x, x^2) for the numbers x of a finite list; the rows are the sides of a second polygon, over integers; a cap is one more point, given by an elliptic function F(x,z) = la x^2 + mu z^2 + (linear terms); a cell (x, z) is a hole of the cap if F(x,z) < 0 and a rim cell if F(x,z) = 0; a valid cell is no hole of any cap. A weak system is such data with the conditions that make the sum a polytope; nothing is asked on rigidity. `Alg P`: a property P of real functions on a set Y that holds for the rational constants and is kept by sums, products and by 1/f for f without a zero. `cf w t`: one formula, a quotient of polynomials with rational coefficients (determinants of size 5) in the coordinates of a list w of points of R^4, one formula for each column number t.
-/

/-! # Universal: col

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Topo

/-! ## 1. Classes of functions -/
/-- a class of real functions that has the rational constants and is closed under +, * and 1/f (f without zeros) -/
structure Alg {Y : Type} (P : (Y → ℝ) → Prop) : Prop where
  rat : ∀ q : ℚ, P fun _ => (q : ℝ)
  add : ∀ {f g}, P f → P g → P fun y => f y + g y
  mul : ∀ {f g}, P f → P g → P fun y => f y * g y
  inv : ∀ {f}, (∀ y, f y ≠ 0) → P f → P fun y => (f y)⁻¹

section

variable {Y : Type} {P : (Y → ℝ) → Prop} (hP : Alg P)

include hP

theorem Alg.const {r : ℝ} (h : r ∈ (algebraMap ℚ ℝ).fieldRange) : P fun _ => r := by
  obtain ⟨q, rfl⟩ := h; exact hP.rat q

theorem Alg.neg {f : Y → ℝ} (h : P f) : P fun y => - f y := by
  have := hP.mul (hP.rat (-1)) h
  simpa using this

theorem Alg.sub {f g : Y → ℝ} (h : P f) (h' : P g) : P fun y => f y - g y := by
  simp only [sub_eq_add_neg]; exact hP.add h (hP.neg h')

theorem Alg.div {f g : Y → ℝ} (h : P f) (h' : P g) (h0 : ∀ y, g y ≠ 0) : P fun y => f y / g y := by
  simp only [div_eq_mul_inv]; exact hP.mul h (hP.inv h0 h')

theorem Alg.zero : P fun _ => (0 : ℝ) := by simpa using hP.rat 0

theorem Alg.one : P fun _ => (1 : ℝ) := by simpa using hP.rat 1

theorem Alg.nat (n : ℕ) : P fun _ => (n : ℝ) := by simpa using hP.rat n

theorem Alg.pow {f : Y → ℝ} (h : P f) (n : ℕ) : P fun y => f y ^ n := by
  induction n with
  | zero => simpa using hP.one
  | succ n ih => simp only [pow_succ]; exact hP.mul ih h

theorem Alg.sum {ι : Type} (s : Finset ι) {f : ι → Y → ℝ} (h : ∀ i ∈ s, P (f i)) : P fun y => ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hP.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hP.add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem Alg.prod {ι : Type} (s : Finset ι) {f : ι → Y → ℝ} (h : ∀ i ∈ s, P (f i)) : P fun y => ∏ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hP.one
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact hP.mul (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem Alg.det {n : ℕ} {M : Y → Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, P fun y => M y i j) : P fun y => (M y).det := by
  simp only [Matrix.det_apply']
  refine hP.sum _ fun σ _ => hP.mul ?_ (hP.prod _ fun i _ => h _ _)
  have := hP.rat ((Equiv.Perm.sign σ : ℤ) : ℚ)
  simpa using this

end

end PT4.Topo
