/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

The file gives explicit vectors of R^5, whose coordinates are polynomials in three real parameters H, D, s with integer coefficients, and one formula.

Definitions. The vectors pt_0, ..., pt_14 are the normal forms of the fifteen fixed vertices of the hub polytopes. The vectors fm_0, fm_1, fm_11, fm_12, fm_13, fm_15, fm_16, fm_19 are the coefficient vectors of eight linear forms. Four auxiliary vectors do not depend on s: p2 = (0, -D, H+D, 0, 0), vv = (H+D, H+2D, 0, H+2D, 0), z2 = (1, 1-D, 1+H+D, 1, 1) and z3 = (1, 1-D(1+H+D), 1-D+(H+D)(1+H+D), 1-D, 1+H+D). All these vectors are given by formulas for the coordinates, except three that are combinations of others. Write <a, b> for the sum of the products of the coordinates. Then
pt_11 = <fm_13, pt_10> <fm_1, z3> z2 - <fm_13, pt_10> <fm_1, z2> z3 + <fm_1, z2> <fm_13, z3> pt_10,
pt_13 = D pt_10 - (pt_10)_1 vv, where (.)_1 is the second coordinate,
pt_14 = <fm_13, pt_13> p2 - <fm_13, p2> pt_13.
So <fm_1, pt_11> = <fm_1, z2> <fm_13, z3> <fm_1, pt_10> and <fm_13, pt_11> = <fm_13, pt_10> <fm_1, z3> <fm_13, z2>, the second coordinate of pt_13 is D (pt_10)_1 - (H+2D) (pt_10)_1, and <fm_13, pt_14> = 0. The file does not state these consequences.

dotv. The product of two explicit vectors of R^5 is the sum of the five products of coordinates. This is the definition of the scalar product, written out (Z.dot5).

=== STATEMENTS
* dotv : For all real numbers a, b, c, d, e, a', b', c', d', e' the scalar product of the vectors (a, b, c, d, e) and (a', b', c', d', e') of R^5 is a a' + b b' + c c' + d d' + e e'.
  Reader verdict: FAITHFUL
-/

namespace PT4
namespace HubN
set_option maxHeartbeats 4000000

theorem dotv (a b c d e a' b' c' d' e' : ℝ) : (![a, b, c, d, e] : E5) ⬝ᵥ ![a', b', c', d', e'] = a * a' + b * b' + c * c' + d * d' + e * e' := by
  rw [Z.dot5]; rfl

/-- p_2 = Z_2 - A_2 -/
def p2 (H D : ℝ) : E5 := ![0, -D, H + D, 0, 0]
/-- the common point of the lines A_0 A_1 and A_2 A_3 -/
def vv (H D : ℝ) : E5 := ![H + D, H + D + D, 0, H + D + D, 0]
/-- Z_2 and Z_3 -/
def z2 (H D : ℝ) : E5 := ![1, 1 - D, 1 + (H + D), 1, 1]
def z3 (H D : ℝ) : E5 := ![1, 1 - D * (1 + (H + D)), 1 - D + (H + D) * (1 + (H + D)), 1 - D, 1 + (H + D)]
def pt0 (H D s : ℝ) : E5 := ![0, 0, 0, -H, 1]
def pt1 (H D s : ℝ) : E5 := ![0, 0, 0, (-H) + (-H - D)*s, (1) + (1)*s]
def pt2 (H D s : ℝ) : E5 := ![0, (-H) + (D^2)*s, 1, 0, 0]
def pt3 (H D s : ℝ) : E5 := ![0,
  (-H^5 - 3*H^4*D - H^4 - 4*H^3*D^2 - H^3*D - 3*H^2*D^3 - H^2*D^2 + H^2*D - H*D^4) + (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6)*s,
  (H^4 + 3*H^3*D + H^3 + 4*H^2*D^2 + H^2*D + 3*H*D^3 + H*D^2 - H*D + D^4) + (H^3*D^2 + 3*H^2*D^3 + H^2*D^2 + 3*H*D^4 + H*D^3 + D^5 - D^3)*s,
  0,
  0]
def pt4 (H D s : ℝ) : E5 := ![0, -D, 0, -H - D, 1]
def pt5 (H D s : ℝ) : E5 := ![0, -H - D^2 - D, 1, -H - D^2 - D, 1]
def pt6 (H D s : ℝ) : E5 := ![(H^3 + 2*H^2*D - H^2 + H*D^2 - 3*H*D - D^2 + D), (-H^2*D^2 - H^2 - 2*H*D^3 - 2*H*D - D^4 - D^2 + D), 0, (-H^2*D^2 - H^2 - 2*H*D^3 - H*D^2 - 2*H*D - D^4 - D^2 + D), D^2]
def pt7 (H D s : ℝ) : E5 := ![(H^3 + 2*H^2*D - H^2 + H*D^2 - 3*H*D - D^2 + D) + (-D^4)*s, (-H^2*D^2 - H^2 - 2*H*D^3 - H*D^2 - 2*H*D - D^4 - D^2 + D), D^2, (-H^2*D^2 - H^2 - 2*H*D^3 - H*D^2 - 2*H*D - D^4 - D^2 + D), D^2]
def pt8 (H D s : ℝ) : E5 := ![D^4*s,
  (-H^4 - H^3*D^2 - 2*H^3*D - 2*H^2*D^3 - 2*H^2*D^2 + H^2*D - H*D^4) + (H*D^4 + D^4)*s,
  (H^3 + H^2*D^2 + 2*H^2*D + 2*H*D^3 + 2*H*D^2 - H*D + D^4) + (H^2*D^4 + H^2*D^2 + 2*H*D^5 + H*D^4 + 2*H*D^3 + D^6 + 2*D^4 - D^3)*s,
  D^4*s,
  D^4*s]
def pt9 (H D s : ℝ) : E5 := ![0, (-H^4 - 2*H^3*D - H^2*D^2 + H^2*D) + (-H^2*D^4 - 2*H*D^5 - D^6)*s, (H^3 + 2*H^2*D + H*D^2 - H*D) + (H^2*D^2 + 2*H*D^3 + D^4 - D^3)*s, (-H^2*D^4 - 2*H*D^5 - H*D^4 - D^6)*s, D^4*s]
def pt10 (H D s : ℝ) : E5 := ![0,
  (-H^6 - 4*H^5*D - 6*H^4*D^2 + 3*H^4*D - 4*H^3*D^3 + 7*H^3*D^2 - H^2*D^4 + 5*H^2*D^3 - 2*H^2*D^2 + H*D^4 - H*D^3) + (-H^4*D^4 - H^4*D^2 - 4*H^3*D^5 - H^3*D^4 - 5*H^3*D^3 - H^3*D^2 - 6*H^2*D^6 - 2*H^2*D^5 - 10*H^2*D^4 - 2*H^2*D^3 - 4*H*D^7 - H*D^6 - 9*H*D^5 + H*D^3 - D^8 - 3*D^6 + D^5 + D^4)*s,
  (H^5 + 4*H^4*D + 6*H^3*D^2 - 3*H^3*D + 4*H^2*D^3 - 7*H^2*D^2 + H*D^4 - 5*H*D^3 + 2*H*D^2 - D^4 + D^3) + (H^4*D^2 + 4*H^3*D^3 + H^3*D^2 + 6*H^2*D^4 + H^2*D^3 + H^2*D^2 + 4*H*D^5 - H*D^4 + H*D^3 + D^6 - D^5 + D^4 - D^3)*s,
  (-H^4*D^4 - H^4*D^2 - 4*H^3*D^5 - 2*H^3*D^4 - 4*H^3*D^3 - H^3*D^2 - 6*H^2*D^6 - 4*H^2*D^5 - 8*H^2*D^4 - 2*H^2*D^3 - 4*H*D^7 - 2*H*D^6 - 6*H*D^5 - 2*H*D^4 + H*D^3 - D^8 - 2*D^6 + D^4)*s,
  (H^3*D^2 + H^2*D^4 + 3*H^2*D^3 + H^2*D^2 + 2*H*D^5 + 4*H*D^4 + H*D^3 + D^6 + D^5 + D^4 - D^3)*s]
def pt12 (H D s : ℝ) : E5 := ![0,
  (-H^6 - 3*H^5*D - 4*H^4*D^2 + 2*H^4*D + H^4 - 3*H^3*D^3 + 3*H^3*D^2 + 2*H^3*D - H^2*D^4 + 3*H^2*D^3 + H^2*D^2 - H^2*D + H*D^4) + (2*H^3*D^4 + 4*H^2*D^5 + H^2*D^4 + 2*H*D^6 - 2*H*D^5 - H*D^4 - D^6)*s + (-H^3*D^6 - H^3*D^4 - 3*H^2*D^7 - 2*H^2*D^6 - 3*H^2*D^5 - H^2*D^4 - 3*H*D^8 - 4*H*D^7 - 4*H*D^6 - H*D^5 - D^9 - 2*D^8 - D^7 + D^5)*s^2,
  (H^5 + 3*H^4*D + 4*H^3*D^2 - 2*H^3*D - H^3 + 3*H^2*D^3 - 3*H^2*D^2 - 2*H^2*D + H*D^4 - 3*H*D^3 - H*D^2 + H*D - D^4) + (H^4*D^2 + 3*H^3*D^3 + 2*H^2*D^4 - 2*H^2*D^3 - H^2*D^2 - H*D^5 - 4*H*D^4 - 2*H*D^3 - D^6 - D^5 + D^3)*s,
  (-H^3*D^6 - H^3*D^4 - 3*H^2*D^7 - 2*H^2*D^6 - 3*H^2*D^5 - H^2*D^4 - 3*H*D^8 - 3*H*D^7 - 4*H*D^6 - H*D^5 - D^9 - D^8 - D^7 + D^5)*s^2,
  H*D^6*s^2 + D^7*s^2 + D^6*s^2]
/-- FA1 -/
def fm0 (H D s : ℝ) : E5 := ![0, 1, H, -1, -H]
/-- FA2 -/
def fm1 (H D s : ℝ) : E5 := ![0, (H^2 + 2*H*D + D^2 - D) + (H*D^2 + 2*D^3)*s, (H^3 + 2*H^2*D + H*D^2 - H*D) + (-D^4 + D^3)*s, (-H^2 - 2*H*D - D^2 + D) + (-H*D^2 - 2*D^3)*s, (-H^3 - 2*H^2*D - H*D^2 + H*D) + (D^4 - D^3)*s]
/-- G1 -/
def fm11 (H D s : ℝ) : E5 := ![1, -1, (-H) + (D^2)*s, (H) + (-D^2)*s, (H^3 + 2*H^2*D + H*D^2 - 2*H*D - D^2) + (-H^2*D^2 - H^2 - 2*H*D^3 - H*D^2 - 2*H*D - D^4 - D^2 + D)*s]
/-- G2 -/
def fm12 (H D s : ℝ) : E5 := ![0, 0, 0, D^2, (H^2*D^2 + H^2 + 2*H*D^3 + H*D^2 + 2*H*D + D^4 + D^2 - D)]
/-- G3 -/
def fm13 (H D s : ℝ) : E5 := ![(H^3*D^2 + H^3 + 2*H^2*D^3 + 2*H^2*D + H*D^4 - H*D^3 + 2*H*D^2 - H*D + D^3),
  (-H^3 - H^2*D^2 - 2*H^2*D - 2*H*D^3 - 2*H*D^2 + H*D - D^4) + (-H^2*D^4 - H^2*D^2 - 2*H*D^5 - 2*H*D^3 - D^6 + D^5 - D^4 + D^3)*s,
  (-H^4 - H^3*D^2 - 2*H^3*D - 2*H^2*D^3 - 2*H^2*D^2 + H^2*D - H*D^4) + (H*D^4 + D^5)*s,
  (H^4 + 2*H^3*D + 3*H^2*D^2 - H^2*D + 3*H*D^3 + D^4 - D^3) + (H^2*D^4 + H^2*D^2 + 2*H*D^5 - H*D^4 + 2*H*D^3 + D^6 - 2*D^5 + D^4 - D^3)*s,
  (H^5 + H^4*D^2 + 3*H^4*D + 3*H^3*D^3 + 4*H^3*D^2 - 2*H^3*D + 3*H^2*D^4 + H^2*D^3 - 3*H^2*D^2 + H*D^5 - 2*H*D^4 - 2*H*D^3 + H*D^2 - D^5) + (-H^2*D^5 - H^2*D^4 - H^2*D^3 - 2*H*D^6 - 2*H*D^5 - 2*H*D^4 - D^7 - D^5 + D^4)*s]
/-- E42 -/
def fm15 (H D s : ℝ) : E5 := ![(H^2*D^2 + H^2 + 2*H*D^3 + 2*H*D - D^3 + D^2 - D),
  (-H^2 - H*D^2 - 2*H*D - D^3 - D^2 + D) + (-H*D^4 - H*D^2 - 2*D^5 - 2*D^3)*s,
  (-H^3 - H^2*D^2 - 2*H^2*D - H*D^3 - H*D^2 + H*D) + (-D^5 + D^4 - D^3)*s,
  (H^3 + 2*H^2*D + 2*H*D^2 - H*D + D^3) + (H*D^4 + H*D^2 + 2*D^5 - D^4 + 2*D^3)*s,
  (H^4 + H^3*D^2 + 3*H^3*D + 2*H^2*D^3 + 3*H^2*D^2 - 2*H^2*D + H*D^4 - H*D^3 - 3*H*D^2 - D^4 + D^2) + (-H*D^4 - D^6 - D^4 + D^3)*s]
/-- E22 -/
def fm16 (H D s : ℝ) : E5 := ![(H^4*D^2 + H^4 + 4*H^3*D^3 + H^3*D^2 + 3*H^3*D + H^3 + 5*H^2*D^4 + H^2*D^3 + 4*H^2*D^2 + H^2*D + 2*H*D^5 - 2*H*D^4 + 2*H*D^3 + H*D^2 - H*D - D^5 + D^4) + (-H^2*D^5 - H^2*D^3 - 2*H*D^6 - H*D^5 - 2*H*D^4 - H*D^3 - D^7 - 2*D^5 - D^3)*s,
  (-H^4 - H^3*D^2 - 3*H^3*D - H^3 - 3*H^2*D^3 - 5*H^2*D^2 - H^2*D - 3*H*D^4 - 4*H*D^3 - H*D^2 + H*D - D^5 - D^4) + (-H^3*D^4 - H^3*D^2 - 3*H^2*D^5 - H^2*D^4 - 3*H^2*D^3 - H^2*D^2 - 3*H*D^6 - H*D^5 - 3*H*D^4 - H*D^3 - D^7 + D^3)*s,
  (-H^5 - H^4*D^2 - 3*H^4*D - H^4 - 3*H^3*D^3 - 5*H^3*D^2 - H^3*D - 3*H^2*D^4 - 4*H^2*D^3 - H^2*D^2 + H^2*D - H*D^5 - H*D^4) + (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^5)*s,
  (H^5 + 3*H^4*D + H^4 + 5*H^3*D^2 + H^3*D + 6*H^2*D^3 + 2*H^2*D^2 - H^2*D + 4*H*D^4 + H*D^3 + D^5) + (H^3*D^4 + H^3*D^2 + 3*H^2*D^5 + 3*H^2*D^3 + H^2*D^2 + 3*H*D^6 - H*D^5 + 2*H*D^4 + H*D^3 + D^7 - D^6)*s,
  (H^6 + H^5*D^2 + 4*H^5*D + H^5 + 4*H^4*D^3 + 8*H^4*D^2 + H^4*D + 6*H^3*D^4 + 7*H^3*D^3 - H^3*D^2 - 2*H^3*D + 4*H^2*D^5 - 4*H^2*D^3 - 2*H^2*D^2 + H*D^6 - 3*H*D^5 - 2*H*D^4 + H*D^2 - D^6) + (-H^3*D^5 - H^3*D^4 - H^3*D^3 - 3*H^2*D^6 - 3*H^2*D^5 - 4*H^2*D^4 - 3*H*D^7 - 2*H*D^6 - 4*H*D^5 + H*D^4 + H*D^3 - D^8 - D^6 + D^5 + D^4)*s]
/-- Psi -/
def fm19 (H D s : ℝ) : E5 := ![0,
  (H^4 + 3*H^3*D + H^3 + 4*H^2*D^2 + H^2*D + 3*H*D^3 + H*D^2 - H*D + D^4) + (H^3*D^2 + 3*H^2*D^3 + H^2*D^2 + 3*H*D^4 + H*D^3 + D^5 - D^3)*s,
  (H^5 + 3*H^4*D + H^4 + 4*H^3*D^2 + H^3*D + 3*H^2*D^3 + H^2*D^2 - H^2*D + H*D^4) + (-H^2*D^4 - 2*H*D^5 - H*D^4 - D^6)*s,
  (-H^4 - 3*H^3*D - H^3 - 4*H^2*D^2 - H^2*D - 3*H*D^3 - H*D^2 + H*D - D^4) + (-H^3*D^2 - 3*H^2*D^3 - H^2*D^2 - 3*H*D^4 - H*D^3 - D^5 + D^3)*s,
  (-H^5 - 3*H^4*D - H^4 - 4*H^3*D^2 - H^3*D - 3*H^2*D^3 - H^2*D^2 + H^2*D - H*D^4) + (H^3*D^3 + 3*H^2*D^4 + 3*H*D^5 - H*D^4 + D^6 - D^5)*s]
/-- y9 in the plane of Z_2, Z_3, y8 -/
def pt11 (H D s : ℝ) : E5 := fun i => (fm13 H D s ⬝ᵥ pt10 H D s) * (fm1 H D s ⬝ᵥ z3 H D) * z2 H D i
  - (fm13 H D s ⬝ᵥ pt10 H D s) * (fm1 H D s ⬝ᵥ z2 H D) * z3 H D i + (fm1 H D s ⬝ᵥ z2 H D) * (fm13 H D s ⬝ᵥ z3 H D) * pt10 H D s i
/-- y11 on the line of y8 and vv -/
def pt13 (H D s : ℝ) : E5 := fun i => -(pt10 H D s 1) * vv H D i + D * pt10 H D s i
/-- y12 = a p_2 - b y11 with a, b the values of G3 at y11 and p_2 -/
def pt14 (H D s : ℝ) : E5 := fun i => (fm13 H D s ⬝ᵥ pt13 H D s) * p2 H D i - (fm13 H D s ⬝ᵥ p2 H D) * pt13 H D s i

end HubN
end PT4
