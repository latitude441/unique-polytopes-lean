/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE NORMAL FORM OF A BASIC SET (interface between the arithmetic and the polytope engine). Definitions only.

Notes on the statements. A basic set over Q in R^s is the set of all real points where finitely many polynomials with rational coefficients are 0 and finitely many are > 0. `Sys` is a finite list of steps on n names; `Sys.Sol` is the set of all values of the names in (0,1) that satisfy each step.

=== STATEMENTS
* Basic, Sys, Lin, Sol, Ok : A basic set over Q in R^s (s a finite index set) is the set of all real points where finitely many polynomials with rational coefficients are 0 and finitely many are > 0. An elementary system on n names is a finite list of steps of two kinds: v_a + v_b = v_c + g with g an integer, and square steps (p, j, q): 2 (v_q + 3) = (v_p + 2)^2. A solution gives each name a real value strictly between 0 and 1 so that each step holds. "Good" means: each g is 0 or 1; each square step (p, j, q) also lists a name j, and v_j = 1 - v_p follows from the sums and the bounds 0 < v < 1; and at each solution v_p is within 1/1000 of 2/3. This file has the definitions only: `Basic E H`, `Sys` (n names, the list `lin` of the sums (a, b, c, g), the list `sq` of the square steps (p, j, q)), `Sys.Lin` (bounds and sums), `Sys.Sol` (the solutions), `Sys.Ok` (good).
-/

/-! # Basic sys: defs

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Ari

/-- the value of a polynomial with rational coefficients at a real point -/
noncomputable def ev {s : Type*} (y : s → ℝ) (f : MvPolynomial s ℚ) : ℝ := MvPolynomial.aeval y f

/-- the basic set of the equations f = 0, f in E, and the strict inequalities f > 0, f in H -/
def Basic {s : Type*} (E H : Finset (MvPolynomial s ℚ)) : Set (s → ℝ) := {y | (∀ f ∈ E, ev y f = 0) ∧ ∀ f ∈ H, 0 < ev y f}

/-- a system of elementary steps on n names with values in (0,1) -/
structure Sys where
  n : ℕ
  /-- (a, b, c, g) is the step v a + v b = v c + g -/
  lin : List (Fin n × Fin n × Fin n × ℤ)
  /-- (p, m, q) is the step 2 (v q + 3) = (v p + 2)^2; m is the name of 1 - v p -/
  sq : List (Fin n × Fin n × Fin n)

/-- the values are in (0,1) and all sums hold -/
def Sys.Lin (A : Sys) (v : Fin A.n → ℝ) : Prop := (∀ i, 0 < v i ∧ v i < 1) ∧ ∀ r ∈ A.lin, v r.1 + v r.2.1 = v r.2.2.1 + (r.2.2.2 : ℝ)

/-- the solutions -/
def Sys.Sol (A : Sys) : Set (Fin A.n → ℝ) := {v | A.Lin v ∧ ∀ r ∈ A.sq, 2 * (v r.2.2 + 3) = (v r.1 + 2) ^ 2}

/-- the facts on the lists that the polytope engine uses -/
structure Sys.Ok (A : Sys) : Prop where
  /-- in each sum the integer is 0 or 1 -/
  g01 : ∀ r ∈ A.lin, r.2.2.2 = 0 ∨ r.2.2.2 = 1
  /-- the name m of a square step is 1 - p, by the sums alone -/
  neg : ∀ v, A.Lin v → ∀ r ∈ A.sq, v r.1 + v r.2.1 = 1
  /-- at each solution the base p of a square step is near 2/3 -/
  near : ∀ v ∈ A.Sol, ∀ r ∈ A.sq, |v r.1 - 2 / 3| < 1 / 1000

end PT4.Ari
