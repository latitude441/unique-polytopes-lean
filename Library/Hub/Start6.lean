/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Start5

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. H, D, s are real numbers. Put X = H - 1 - s (D^2 + 1) and R = (H + D)^2 - D. The vectors of R^5 that occur are given by explicit polynomials in H, D, s: the form fm11 = (1, -1, -H + D^2 s, H - D^2 s, *), the form fm13, the points p2 = (0, -D, H + D, 0, 0), vv = (H + D, H + 2D, 0, H + 2D, 0) and pt10, and the points
pt13 = -q vv + D pt10, where q is the coordinate 1 of pt10 (the coordinates are numbered 0 to 4),
pt14 = (fm13 . pt13) p2 - (fm13 . p2) pt13.
So fm13 . pt14 = 0 by construction. The polynomial E3 = c2 s^2 - c1 s - c0 has coefficients c0, c1, c2 that are explicit integer polynomials in H and D.

raw3. By the definition of pt14 (at14), fm11 . pt14 = (fm13 . pt13)(fm11 . p2) - (fm13 . p2)(fm11 . pt13). By the definition of pt13 (at13), fm13 . pt13 = -q (fm13 . vv) + D (fm13 . pt10) and fm11 . pt13 = -q (fm11 . vv) + D (fm11 . pt10). Two of the products have a short form: fm13 . pt10 = s X R^2 D^5 (v13_10), and fm11 . pt10 = s X (H + D + 1) D^2 R^2, by expansion. After these replacements both sides are explicit polynomials in H, D, s, and the expansion of both sides gives the same polynomial, -X R D^3 E3.
The use of the identity: if X, R and D are not 0, then the point pt14 lies on the form fm11 exactly if E3 = 0.

=== STATEMENTS
* raw3 : For all real H, D, s: fm11(H,D,s) . pt14(H,D,s) = -((H - 1 - s (D^2 + 1)) ((H + D)^2 - D) D^3) E3(H,D,s), where fm11 and pt14 are the vectors of R^5 with explicit polynomial coordinates, and E3 = c2(H,D) s^2 - c1(H,D) s - c0(H,D) with the explicit polynomials c0, c1, c2 of the definitions. It is a polynomial identity without hypotheses.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

namespace HubN

section

variable {n : ℕ} {x : V → E5} {h : F → E5} {H D s : ℝ}

set_option maxRecDepth 100000

set_option maxHeartbeats 16000000

theorem raw3 (H D s : ℝ) : fm11 H D s ⬝ᵥ pt14 H D s = -((H - 1 - s * (D ^ 2 + 1)) * ((H + D) ^ 2 - D) * D ^ 3) * E3 H D s := by
  have a1 : fm13 H D s ⬝ᵥ pt10 H D s = s * (H - 1 - s * (D ^ 2 + 1)) * ((H + D) ^ 2 - D) ^ 2 * D ^ 5 := v13_10 H D s
  have a2 : fm11 H D s ⬝ᵥ pt10 H D s = s * (H - 1 - s * (D ^ 2 + 1)) * (H + D + 1) * D ^ 2 * ((H + D) ^ 2 - D) ^ 2 := by simp only [fm11, pt10, dotv]; ring
  rw [at14, at13, at13, a1, a2]
  simp only [fm11, fm13, vv, p2, dotv, E3, c0, c1, c2]
  have e : pt10 H D s 1 = pt10 H D s 1 := rfl
  simp only [pt10, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
  ring

end

end HubN

end PT4
