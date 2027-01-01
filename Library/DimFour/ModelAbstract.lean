/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.DimFour.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Module A, part 2 (abstract half). From tables of signs over one period block to a realization of the face table of P_J, J = 10k + 29, for every k.

Let U be an invertible 5x5 matrix. Neck points: x_(10q+r) = U^q X_r; neck forms: F_(10q+r) = G_r U^(-q). The start points Y_i and the start forms S_a are fixed. In length J = 10k+29 the far points are U^k W_i and the far forms are g_c U^(-k), where W_i, g_c are those of length 29. Then each value of a form at a point is h U^m p with h in {G_r, S_a, g_c}, p in {X_s, Y_i, W_i}, and m an integer: F_j(x_t): m = t/10 - j/10; F_j(Y_i): m = -(j/10); F_j(far point): m = k - j/10 >= -2; S_a(x_t): m = t/10; S_a(Y_i): m = 0; S_a(far point): m = k; g_c(x_t): m = -(k - t/10) <= 2;  g_c(Y_i): m = -k;  g_c(far point): m = 0.
So `Tab`, a statement in which k does not occur, gives `Real (10k+29)` for each k (theorem `real_of_tab`).
Tail (theorem `Cone.pos`): let V_1..V_5 be a basis with dual forms L_i / d, d > 0, and L_i U V_j > 0 for all i, j. If L_i p > 0 for all i then U p = sum over j of (L_j p / d) U V_j has again L_i (U p) > 0, and a form h with h V_i > 0 for all i has h p = sum of (L_i p / d) h V_i > 0. So h U^n p > 0 for all n >= 0.

Fidelity. No assumption on the data is hidden: `Tab` lists all that is used.

=== STATEMENTS
The facts of this file are auxiliary; the Lean statements say what they are.
-/

/-! # Dim four: model abstract

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Matrix

namespace PT4

abbrev M5 := Matrix (Fin 5) (Fin 5) ℝ

end PT4
