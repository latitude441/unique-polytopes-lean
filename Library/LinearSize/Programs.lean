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
A PROGRAM AND ITS SIZE. A program on n real variables x_0, .., x_(n-1) is four finite lists: steps x_a + x_b = x_c, steps x_a * x_b = x_c, steps x_a = 1, and sign conditions x_a > 0. Its set is the set of all real points that satisfy every step and every condition. Its size is n plus the number of steps plus the number of conditions.
HAND PROOF. Definitions only.
FIDELITY. `Prog.Sol P` is exactly the set { x in R^n : x_a + x_b = x_c for (a,b,c) in add, x_a x_b = x_c for (a,b,c) in mul, x_a = 1 for a in one, x_a > 0 for a in pos }. Each basic set over Q is the image of such a set under a projection that is injective on it (new variables for the intermediate values and for the inverses of the positive values); that remark is not used here. `Prog.size` counts each list entry once.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
(`Prog`, `Prog.Sol`, `Prog.size`) A program P has n real variables and four finite lists of conditions: x_a + x_b = x_c, x_a x_b = x_c, x_a = 1, x_a > 0. Its size B is n plus the number of the list entries, repeated entries counted. Its solutions are the points x of R^n that meet every condition.
-/

/-! # Linear size: programs

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Sz

/-- A PROGRAM on n real variables -/
structure Prog where
  n : ℕ
  /-- (a, b, c): x_a + x_b = x_c -/
  add : List (Fin n × Fin n × Fin n)
  /-- (a, b, c): x_a * x_b = x_c -/
  mul : List (Fin n × Fin n × Fin n)
  /-- a: x_a = 1 -/
  one : List (Fin n)
  /-- a: x_a > 0 -/
  pos : List (Fin n)

/-- the set of the program -/
def Prog.Sol (P : Prog) : Set (Fin P.n → ℝ) :=
  {x | (∀ e ∈ P.add, x e.1 + x e.2.1 = x e.2.2) ∧ (∀ e ∈ P.mul, x e.1 * x e.2.1 = x e.2.2) ∧ (∀ a ∈ P.one, x a = 1) ∧ ∀ a ∈ P.pos, 0 < x a}

/-- the size of the program -/
def Prog.size (P : Prog) : ℕ := P.n + P.add.length + P.mul.length + P.one.length + P.pos.length

end PT4.Sz
