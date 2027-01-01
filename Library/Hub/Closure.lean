/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Start6

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

This file holds one definition and no theorem. Pt(H, D, s) is the family of explicit vectors of R^5 that is the normal form of the vertices of the hub polytopes; the three real parameters are H, D, s. The labels of the vertices are s_i, A_k and Z_k with natural numbers i and k.

The value at s_i is the vector pt_i(H,D,s) of the file with the explicit points, for 0 <= i <= 14, and the zero vector for i >= 15. The value at A_k is PA(H+D, D, k), and the value at Z_k is PZ(H+D, D, k). Here the numbers (a_k, b_k) are given by a_0 = b_0 = 0, a_(k+1) = 1 - D*b_k, b_(k+1) = a_k + T*b_k; then PA(T,D,k) = (1, a_k, b_k, a_k, b_k) and PZ(T,D,k) = (1, a_(k+1), b_(k+1), a_k, b_k). In the definition T = H + D.

The definition has no condition on H, D, s. The other files show for which values the vectors are the vertices of a polytope.

=== STATEMENTS
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

namespace HubN

section

variable {n : ℕ} {x : V → E5} {h : F → E5} {H D s : ℝ}

/-- the explicit points -/
def Pt (H D s : ℝ) : V → E5
  | .s 0 => pt0 H D s | .s 1 => pt1 H D s | .s 2 => pt2 H D s | .s 3 => pt3 H D s | .s 4 => pt4 H D s | .s 5 => pt5 H D s | .s 6 => pt6 H D s
  | .s 7 => pt7 H D s | .s 8 => pt8 H D s | .s 9 => pt9 H D s | .s 10 => pt10 H D s | .s 11 => pt11 H D s | .s 12 => pt12 H D s
  | .s 13 => pt13 H D s | .s 14 => pt14 H D s | .s _ => 0
  | .A k => PA (H + D) D k | .Z k => PZ (H + D) D k

end

end HubN

end PT4
