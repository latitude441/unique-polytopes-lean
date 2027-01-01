/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Col
public import Library.Universal.Normal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE BIJECTION OF THE ENGINE IS A HOMEOMORPHISM, regular over ℚ in both directions.
Fix a point y0 and v = Q y0. The polytopes Q y are realizations of v (`comb`), so y ↦ class of Q y is a map from Y to M(v); it is injective and onto (`realize`). Let Θ be its inverse.
(1) The coordinates of Q y are in each class of functions (closed under +, *, 1/f, with the rational constants) that has the columns and the cap coefficients as functions of y: `Qc_P`.
(2) For EVERY realization w of v, with y = Θ(class of w), the polytope Q y is projectively equivalent to w, so the columns of y are the numbers cf w t, one formula in the coordinates of w: `cf_eq`. Now take for the class of functions the continuous functions, or the functions that are regular over ℚ. If the topology of Y is that of the columns and the caps are continuous in y, then y ↦ class of Q y is continuous by (1); w ↦ Θ(class of w) is continuous by (2), so Θ is continuous on the quotient.

Notes on the statements. `Cls v` has the quotient topology of the space of ALL realizations with names.

=== STATEMENTS
* alg_cont : The class of the continuous functions
* alg_reg : The class of the functions that are regular over ℚ in the coordinates co
-/

/-! # Universal: top

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Topo

export PT4.Red (T)

end PT4.Topo

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Topo

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G

/-! ## 1. The coordinates of the model -/
/-- all coefficients of a cap are in the class -/
structure EP {Y : Type} (P : (Y → ℝ) → Prop) (E : Y → Ell) : Prop where
  la : P fun y => (E y).la
  mu : P fun y => (E y).mu
  rho : P fun y => (E y).rho
  c : P fun y => (E y).c
  d : P fun y => (E y).d

theorem EP.vec {Y : Type} {P : (Y → ℝ) → Prop} (hP : Alg P) {E : Y → Ell} (h : EP P E) (j : Fin 5) : P fun y => (E y).vec j := by
  have two : P fun _ => (-2 : ℝ) := by simpa using hP.rat (-2)
  fin_cases j
  · exact hP.sub (hP.add (hP.mul h.la (hP.pow h.c 2)) (hP.mul h.mu (hP.pow h.d 2))) h.rho
  · exact hP.mul (hP.mul two h.la) h.c
  · exact h.la
  · exact hP.mul (hP.mul two h.mu) h.d
  · exact h.mu

section

variable {Y ι : Type} [Finite ι] {N1 M1 c : ℕ} {X : Y → Finset ℝ} {C : Y → ι → Ell}

/-- the class of the continuous functions -/
theorem alg_cont (Y : Type) [TopologicalSpace Y] : Alg fun f : Y → ℝ => Continuous f :=
  ⟨fun _ => continuous_const, fun h h' => h.add h', fun h h' => h.mul h', fun h0 h => h.inv₀ h0⟩

/-- the class of the functions that are regular over ℚ in the coordinates co -/
theorem alg_reg {Y ν : Type} (co : Y → ν → ℝ) : Alg fun f : Y → ℝ => Reg co f := by
  refine ⟨fun q => ⟨MvPolynomial.C q, 1, fun x => by simp⟩, ?_, ?_, ?_⟩
  · rintro f g ⟨p, q, h⟩ ⟨p', q', h'⟩
    refine ⟨p * q' + q * p', q * q', fun x => ?_⟩
    have a := (h x).1; have b := (h' x).1
    simp only [map_add, map_mul]
    exact ⟨mul_ne_zero a b, by rw [(h x).2, (h' x).2, div_add_div _ _ a b]⟩
  · rintro f g ⟨p, q, h⟩ ⟨p', q', h'⟩
    refine ⟨p * p', q * q', fun x => ?_⟩
    simp only [map_mul]
    exact ⟨mul_ne_zero (h x).1 (h' x).1, by rw [(h x).2, (h' x).2, div_mul_div_comm]⟩
  · rintro f h0 ⟨p, q, h⟩
    refine ⟨q, p, fun x => ⟨fun k => h0 x (by rw [(h x).2, k, zero_div]), by show (f x)⁻¹ = _; rw [(h x).2, inv_div]⟩⟩

end

end PT4.Topo
