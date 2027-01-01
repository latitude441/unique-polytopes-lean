/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Start3
public import Library.Hub.State

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. H, D, s are real numbers. The vectors are in R^5 and x . y is the standard scalar product. The sequence sg(k) of pairs is given by sg(0) = (0, 0) and sg(k + 1) = (1 - D b, a + T b) for sg(k) = (a, b). So sg(1) = (1, 0), sg(2) = (1, 1), sg(3) = (1 - D, 1 + T), sg(4) = (1 - D (1 + T), 1 - D + T (1 + T)). The point PZ T D k is the vector (1, sg(k+1), sg(k)). The points z2 and z3 are the vectors (1, 1 - D, 1 + (H + D), 1, 1) and (1, 1 - D (1 + (H + D)), 1 - D + (H + D)(1 + (H + D)), 1 - D, 1 + (H + D)). The vector fm13 H D s is the coefficient vector of one of the forms of the construction, and pt10 H D s is one of its points; the coordinates of both are polynomials in H, D, s, written out in the module Library.Hub.Points.

zP and pP. The scalar product of two vectors of R^5 that are given by their coordinates is the sum of the five products (`dotv`). So it is 0, or positive, if this sum is.

PZ2' and PZ3'. Put T = H + D in the values of sg(2), sg(3), sg(4) above.

v13_10. Expand the scalar product with `dotv` and compare the polynomials in H, D, s on both sides. This is an identity of polynomials with integer coefficients, checked by expansion. It shows the sign of the form at the point: it is the product of s, of H - 1 - s (D^2 + 1), of a square and of D^5.

=== STATEMENTS
* zP : For real numbers a, b, c, d, e, a', b', c', d', e' with a a' + b b' + c c' + d d' + e e' = 0, the scalar product of the vectors (a, b, c, d, e) and (a', b', c', d', e') of R^5 is 0.
  Reader verdict: FAITHFUL
* pP : For real numbers a, b, c, d, e, a', b', c', d', e' with 0 < a a' + b b' + c c' + d d' + e e', the scalar product of the vectors (a, b, c, d, e) and (a', b', c', d', e') of R^5 is positive.
  Reader verdict: FAITHFUL
* PZ2' : For all real numbers H, D: PZ (H + D) D 2 = z2 H D, that is, the vector (1, 1 - D, 1 + (H + D), 1, 1).
  Reader verdict: FAITHFUL
* PZ3' : For all real numbers H, D: PZ (H + D) D 3 = z3 H D, that is, the vector (1, 1 - D (1 + (H + D)), 1 - D + (H + D)(1 + (H + D)), 1 - D, 1 + (H + D)).
  Reader verdict: FAITHFUL
* v13_10 : For all real numbers H, D, s the scalar product of the vectors fm13 H D s and pt10 H D s of R^5 is s (H - 1 - s (D^2 + 1)) ((H + D)^2 - D)^2 D^5.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

namespace HubN

section

variable {n : ℕ} {x : V → E5} {h : F → E5} {H D s : ℝ}

theorem zP {a b c d e a' b' c' d' e' : ℝ} (h : a * a' + b * b' + c * c' + d * d' + e * e' = 0) : (![a, b, c, d, e] : E5) ⬝ᵥ ![a', b', c', d', e'] = 0 := by
  rw [dotv]; exact h

theorem pP {a b c d e a' b' c' d' e' : ℝ} (h : 0 < a * a' + b * b' + c * c' + d * d' + e * e') : 0 < (![a, b, c, d, e] : E5) ⬝ᵥ ![a', b', c', d', e'] := by
  rw [dotv]; exact h

theorem PZ2' (H D : ℝ) : PZ (H + D) D 2 = z2 H D := by rw [PZ2, z2]

theorem PZ3' (H D : ℝ) : PZ (H + D) D 3 = z3 H D := by rw [PZ3, z3]

set_option maxHeartbeats 3200000 in
theorem v13_10 (H D s : ℝ) : fm13 H D s ⬝ᵥ pt10 H D s = s * (H - 1 - s * (D ^ 2 + 1)) * ((H + D) ^ 2 - D) ^ 2 * D ^ 5 := by
  rw [fm13, pt10, dotv]; ring

end

end HubN

end PT4
