/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Start4

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

OBJECTS. H, D, s are real numbers. All vectors are in R^5, with coordinates numbered 0,...,4, and a.b is the standard scalar product. The file uses explicit vectors whose coordinates are polynomials in H, D, s:
z2 = (1, 1-D, 1+(H+D), 1, 1),
z3 = (1, 1-D(1+(H+D)), 1-D+(H+D)(1+(H+D)), 1-D, 1+(H+D)),
p2 = (0, -D, H+D, 0, 0),
vv = (H+D, H+2D, 0, H+2D, 0),
a vector pt10 with first coordinate 0, and three vectors fm1, fm11, fm13 that are used as linear forms. From them three further points are formed:
pt11 = (fm13.pt10)(fm1.z3) z2 - (fm13.pt10)(fm1.z2) z3 + (fm1.z2)(fm13.z3) pt10,
pt13 = -(pt10)_1 vv + D pt10,
pt14 = (fm13.pt13) p2 - (fm13.p2) pt13.
Here (pt10)_1 is the coordinate of pt10 with the number 1.

1. at11, at13, at14. The three points are linear combinations of known vectors with scalar coefficients. The scalar product with a fixed vector u is linear, so u.pt11, u.pt13 and u.pt14 are the same combinations of the scalar products of u. In Lean each scalar product is written as a sum of five products, and the identity is then a polynomial identity.

2. raw2. Put A = H-1-s(D^2+1) and B = (H+D)^2-D. The following identities hold by expansion of the five coordinates:
(a) fm13.z3 = A B D^3,
(b) fm11.pt10 = s A (H+D+1) D^2 B^2,
(c) fm13.pt10 = s A B^2 D^5 (this is the theorem v13_10 of an earlier file).
With (c) the first two terms of the left side are s A B^2 D^5 times the bracket
Q = (fm1.z3)(fm11.z2 - 1) - (fm1.z2)(fm11.z3 - 1).
With (a) and (b) the third term is
(fm1.z2) A B D^3 s A (H+D+1) D^2 B^2 = s A B^2 D^5 (fm1.z2) A B (H+D+1).
So the left side is s A B^2 D^5 (Q + (fm1.z2) A B (H+D+1)). The last identity, again by expansion, is
Q + (fm1.z2) A B (H+D+1) = -B (A E1 + E2),
with the two polynomials E1 and E2 of the statement. The product of the two is the claim. All steps are identities of polynomials, so there is no condition on H, D, s.

=== STATEMENTS
* at11 : For all real H, D, s and each vector u in R^5: u.pt11 = (fm13.pt10)(fm1.z3)(u.z2) - (fm13.pt10)(fm1.z2)(u.z3) + (fm1.z2)(fm13.z3)(u.pt10). The vectors are the explicit vectors that depend on H, D, s.
  Reader verdict: FAITHFUL
* at13 : For all real H, D, s and each vector u in R^5: u.pt13 = -(pt10)_1 (u.vv) + D (u.pt10), where (pt10)_1 is the coordinate with the number 1 in the numbering 0,...,4.
  Reader verdict: FAITHFUL
* at14 : For all real H, D, s and each vector u in R^5: u.pt14 = (fm13.pt13)(u.p2) - (fm13.p2)(u.pt13).
  Reader verdict: FAITHFUL
* raw2 : For all real H, D, s: (fm13.pt10)(fm1.z3)(fm11.z2 - 1) - (fm13.pt10)(fm1.z2)(fm11.z3 - 1) + (fm1.z2)(fm13.z3)(fm11.pt10) = -(s (H-1-s(D^2+1)) ((H+D)^2-D)^3 D^5) ((H-1-s(D^2+1)) E1 + E2). Here E1 = -H^5 - 4H^4 D - 5H^3 D^2 + 3H^3 D + H^2 D^4 s - 2H^2 D^3 + 7H^2 D^2 + 2H D^5 s + H D^4 s + 3H D^3 - 2H D^2 + D^6 s + D^4 s - D^3, and E2 = -H^4 D^2 + H^3 D^4 s - 2H^3 D^3 + H^3 D^2 s + H^3 D^2 + H^3 + 2H^2 D^5 s - H^2 D^4 + 2H^2 D^3 s + 4H^2 D^3 + 2H^2 D - H^2 + H D^6 s - 2H D^5 s + H D^4 s + 2H D^4 - 2H D^3 s - 2H D^3 + H D^2 - 3H D - D^6 s - 2D^4 s - D^4 - D^2 + D.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

namespace HubN

section

variable {n : ℕ} {x : V → E5} {h : F → E5} {H D s : ℝ}

/-- values at y9 -/
theorem at11 (u : E5) : u ⬝ᵥ pt11 H D s = (fm13 H D s ⬝ᵥ pt10 H D s) * (fm1 H D s ⬝ᵥ z3 H D) * (u ⬝ᵥ z2 H D)
    - (fm13 H D s ⬝ᵥ pt10 H D s) * (fm1 H D s ⬝ᵥ z2 H D) * (u ⬝ᵥ z3 H D) + (fm1 H D s ⬝ᵥ z2 H D) * (fm13 H D s ⬝ᵥ z3 H D) * (u ⬝ᵥ pt10 H D s) := by
  rw [Z.dot5 u, Z.dot5 u (z2 H D), Z.dot5 u (z3 H D), Z.dot5 u (pt10 H D s)]
  simp only [pt11]; ring

theorem at13 (u : E5) : u ⬝ᵥ pt13 H D s = -(pt10 H D s 1) * (u ⬝ᵥ vv H D) + D * (u ⬝ᵥ pt10 H D s) := by
  rw [Z.dot5 u, Z.dot5 u (vv H D), Z.dot5 u (pt10 H D s)]
  simp only [pt13]; ring

theorem at14 (u : E5) : u ⬝ᵥ pt14 H D s = (fm13 H D s ⬝ᵥ pt13 H D s) * (u ⬝ᵥ p2 H D) - (fm13 H D s ⬝ᵥ p2 H D) * (u ⬝ᵥ pt13 H D s) := by
  rw [Z.dot5 u, Z.dot5 u (p2 H D), Z.dot5 u (pt13 H D s)]
  simp only [pt14]; ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem raw2 (H D s : ℝ) : (fm13 H D s ⬝ᵥ pt10 H D s) * (fm1 H D s ⬝ᵥ z3 H D) * (fm11 H D s ⬝ᵥ z2 H D - 1)
    - (fm13 H D s ⬝ᵥ pt10 H D s) * (fm1 H D s ⬝ᵥ z2 H D) * (fm11 H D s ⬝ᵥ z3 H D - 1)
    + (fm1 H D s ⬝ᵥ z2 H D) * (fm13 H D s ⬝ᵥ z3 H D) * (fm11 H D s ⬝ᵥ pt10 H D s)
    = -(s * (H - 1 - s * (D ^ 2 + 1)) * ((H + D) ^ 2 - D) ^ 3 * D ^ 5) * ((H - 1 - s * (D ^ 2 + 1)) * E1 H D s + E2 H D s) := by
  have a : fm13 H D s ⬝ᵥ z3 H D = (H - 1 - s * (D ^ 2 + 1)) * ((H + D) ^ 2 - D) * D ^ 3 := by simp only [fm13, z3, dotv]; ring
  have b : fm11 H D s ⬝ᵥ pt10 H D s = s * (H - 1 - s * (D ^ 2 + 1)) * (H + D + 1) * D ^ 2 * ((H + D) ^ 2 - D) ^ 2 := by simp only [fm11, pt10, dotv]; ring
  have c : (fm1 H D s ⬝ᵥ z3 H D) * (fm11 H D s ⬝ᵥ z2 H D - 1) - (fm1 H D s ⬝ᵥ z2 H D) * (fm11 H D s ⬝ᵥ z3 H D - 1)
      + (fm1 H D s ⬝ᵥ z2 H D) * (H - 1 - s * (D ^ 2 + 1)) * (H + D + 1) * ((H + D) ^ 2 - D)
      = -((H + D) ^ 2 - D) * ((H - 1 - s * (D ^ 2 + 1)) * E1 H D s + E2 H D s) := by
    simp only [fm1, fm11, z2, z3, dotv, E1, E2]; ring
  rw [v13_10, a, b]
  linear_combination (s * (H - 1 - s * (D ^ 2 + 1)) * ((H + D) ^ 2 - D) ^ 2 * D ^ 5) * c

end

end HubN

end PT4
