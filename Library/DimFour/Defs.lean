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
Written from the Lean proof.

This file proves no statement. It fixes one abbreviation: E5 is the real vector space R^5, written as the space of all functions from {0, 1, 2, 3, 4} to R. Its elements serve as homogeneous coordinates of points of R^4 and also, through the standard bilinear pairing h . x = sum_i h_i x_i, as linear forms on R^5.

=== STATEMENTS
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

abbrev E5 := Fin 5 → ℝ

end PT4
