/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file proves the zeros of the incidence table for an explicit list of vectors that depend on three real numbers H, D, s.

Objects. All vectors are in R^5 with the usual dot product. Put T = H + D. Let c_0 = (1, 0), c_1 = (0, 1), c_{k+1} = T c_k - D c_{k-1}, and sg(k) = c_0 + ... + c_{k-1}, sg(0) = 0. The chain points are A_k = (1, sg(k), sg(k)) and Z_k = (1, sg(k+1), sg(k)). The fifteen fixed points pt_0, ..., pt_14 have coordinates that are polynomials in H, D, s; pt_11, pt_13 and pt_14 are defined as linear combinations:
pt_11 = (f_13 . pt_10)(f_1 . Z_3) Z_2 - (f_13 . pt_10)(f_1 . Z_2) Z_3 + (f_1 . Z_2)(f_13 . Z_3) pt_10,
pt_13 = -(pt_10)_1 vv + D pt_10 with vv = (T, T + D, 0, T + D, 0),
pt_14 = (f_13 . pt_13) p_2 - (f_13 . p_2) pt_13 with p_2 = (0, -D, T, 0, 0).
The fixed forms f_0, ..., f_20 are also explicit vectors. f_17 is the combination of f_16 and a form nn that is 0 at Z_4; f_20 is the combination of cc = f_11 - (first coordinate) and f_19 that is 0 at pt_7. The lists tS(i), tA(i), tZ(i) say which s_j, A_k, Z_k are on f_i. E1, E2, E3 are three polynomials in H, D, s.

lc. The dot product is linear in the first vector.

zS. There is one identity for each pair (i, j) with j in tS(i). There are three types.
1. Most of the identities f_i . pt_j = 0 are polynomial identities in H, D, s; the proof expands them.
2. For the points that are combinations, the value of a form at pt_11 is the same combination of its values at Z_2, Z_3, pt_10, and similar rules hold for pt_13 and pt_14. So f_1, f_13, f_15, f_16 are 0 at pt_11; f_1, f_6, f_18 and f_19 are 0 at pt_13; f_8, f_9 and f_14 are 0 at pt_13 and pt_14; f_13 is 0 at pt_14. The forms f_17 and f_20 are combinations of two forms, and the values follow from lc.
3. Three entries of the lists use the equations: (19, 11), (20, 11) and (11, 14). f_19 . pt_11 is a multiple of E1, so it is 0 if E1 = 0. cc . pt_11 is a combination of E1 and E2, so it is 0 if E1 = E2 = 0, and then f_20 . pt_11 = 0. f_11 . pt_14 is a multiple of E3, so it is 0 if E3 = 0.

zA, zZ. For each pair in the lists the chain point has a small index k <= 4. Its coordinates are explicit polynomials in H and D, and the identity is expanded. For f_17 the value at Z_3 is 0 because f_16 and nn are 0 there, and the value at Z_4 is 0 by the choice of the combination.

z0_A, z1_A. The points A_k have the form (1, a, b, a, b). f_0 = (0, 1, H, -1, -H) and f_1 = (0, u, v, -u, -v), so the dot product is 0 for each k.
z2_Z, z3_Z. If sg(k) = (a, b), then sg(k+1) = (1 - D b, a + T b) by the recursion. f_2 = (1, -1, -(1+s), 1+s, H(1+s) + D s), and the dot product with Z_k = (1, 1 - Db, a + Tb, a, b) is 1 - (1 - Db) - (1+s)(a + Tb) + (1+s) a + (H(1+s) + Ds) b = b(D - (1+s)T + H(1+s) + Ds) = 0. The computation for f_3 is similar.

=== STATEMENTS
* lc : For all real numbers a, b and all u, v, w in R^5: (a u - b v) . w = a (u . w) - b (v . w).
  Reader verdict: FAITHFUL
* z0_A : For all real numbers H, D, s and all natural numbers k: f_0(H, D, s) . A_k = 0, where A_k is the chain point with T = H + D.
  Reader verdict: FAITHFUL
* z1_A : For all real numbers H, D, s and all natural numbers k: f_1(H, D, s) . A_k = 0, where A_k is the chain point with T = H + D.
  Reader verdict: FAITHFUL
* z2_Z : For all real numbers H, D, s and all natural numbers k: f_2(H, D, s) . Z_k = 0, where Z_k is the chain point with T = H + D.
  Reader verdict: FAITHFUL
* z3_Z : For all real numbers H, D, s and all natural numbers k: f_3(H, D, s) . Z_k = 0, where Z_k is the chain point with T = H + D.
  Reader verdict: FAITHFUL
* zS : Let H, D, s be real numbers with E1(H, D, s) = 0, E2(H, D, s) = 0 and E3(H, D, s) = 0. For all natural numbers i < 21 and all j in the list tS(i): f_i . pt_j = 0.
  Reader verdict: FAITHFUL
* zA : Let H, D, s be real numbers (no equation is assumed). For all natural numbers i < 21 and all k in the list tA(i): f_i . A_k = 0. The forms f_0 and f_1 have the empty list here; they are the subject of z0_A and z1_A.
  Reader verdict: FAITHFUL
* zZ : Let H, D, s be real numbers (no equation is assumed). For all natural numbers i < 21 and all k in the list tZ(i): f_i . Z_k = 0. The forms f_2 and f_3 have the empty list here; they are the subject of z2_Z and z3_Z.
  Reader verdict: FAITHFUL
-/

namespace PT4
namespace HubN

/-- FZ1 -/
def fm2 (H D s : ℝ) : E5 := ![1, -1, -(1 + s), 1 + s, H * (1 + s) + D * s]
/-- FZ2 -/
def fm3 (H D _s : ℝ) : E5 := ![D ^ 2 + 1, -(D ^ 2 + 1), -(D ^ 2 + H), D ^ 2 + H, H * D ^ 2 + H * (H + D) - D]
/-- H, L_(-1), L_0, L'_0 -/
def fm4 : E5 := ![1, 0, 0, 0, 0]
def fm5 : E5 := ![0, 0, 1, 0, 0]
def fm6 : E5 := ![1, -1, 0, 0, 0]
def fm7 : E5 := ![0, 0, 0, 0, 1]
/-- k1 k2 y11 y12 A1 Z1 -/
def fm8 (H D s : ℝ) : E5 := ![pt13 H D s 4, 0, 0, -(pt13 H D s 4), pt13 H D s 3 - pt13 H D s 0]
/-- k1 k2 y6 y11 y12 A2 Z2 -/
def fm9 (H D s : ℝ) : E5 := ![pt13 H D s 3 - pt13 H D s 4, 0, 0, pt13 H D s 4 - pt13 H D s 0, pt13 H D s 0 - pt13 H D s 3]
/-- k1 k2 y6 A2 Z2 A3 Z3 -/
def fm10 (H D : ℝ) : E5 := ![H + D + D, 0, 0, -(H + D), -D]
def t14 (H D s : ℝ) : ℝ := pt13 H D s 3 - pt13 H D s 0
def d14 (H D s : ℝ) : ℝ := (H + D + D) * pt13 H D s 0 - (H + D) * pt13 H D s 1 - D * pt13 H D s 2
/-- Xi: y11 y12 Z1 A2 Z2 -/
def fm14 (H D s : ℝ) : E5 := ![(H + D + D) * t14 H D s + d14 H D s, -((H + D) * t14 H D s), -(D * t14 H D s), -(d14 H D s), 0]
/-- the form of h2, k1, y2 at height 0 -/
def chi (H D s : ℝ) : E5 := ![0, 1, H - D ^ 2 * s, -(1 + s), -(H * (1 + s) + D * s)]
/-- the form of h1, k1, k2 at height 0 -/
def cw (H : ℝ) : E5 := ![0, 0, 0, 1, H]
/-- the form of h1, h2, k1 at height 0 -/
def cu (H D s : ℝ) : E5 := ![0, 1, H - D ^ 2 * s, 0, 0]
def z4 (H D : ℝ) : E5 := PZ (H + D) D 4
def nn (H D s : ℝ) : E5 := fun i => (chi H D s ⬝ᵥ z3 H D) * fm4 i - 1 * chi H D s i
/-- E23: y6 y7 y8 Z3 Z4 -/
def fm17 (H D s : ℝ) : E5 := fun i => (chi H D s ⬝ᵥ z4 H D - chi H D s ⬝ᵥ z3 H D) * fm16 H D s i - (-(fm16 H D s ⬝ᵥ z4 H D)) * nn H D s i
def m18 (H D s : ℝ) : ℝ := (H + D) * pt10 H D s 3 + D * pt10 H D s 4
def t18 (H D s : ℝ) : ℝ := (fm19 H D s 2 + fm19 H D s 4) * pt10 H D s 4
/-- O12: k2 y8 y11 A2 A3 -/
def fm18 (H D s : ℝ) : E5 := ![(H + D + D) * t18 H D s, -(fm19 H D s 1 * m18 H D s), -(fm19 H D s 2 * m18 H D s),
  fm19 H D s 1 * m18 H D s - (H + D) * t18 H D s, fm19 H D s 2 * m18 H D s - D * t18 H D s]
/-- G1 - alpha -/
def cc (H D s : ℝ) : E5 := fun i => 1 * fm11 H D s i - 1 * fm4 i
/-- Theta: y5 y7 y9 y10 A0 -/
def fm20 (H D s : ℝ) : E5 := fun i => (fm19 H D s ⬝ᵥ pt7 H D s) * cc H D s i - (cc H D s ⬝ᵥ pt7 H D s) * fm19 H D s i

theorem lc (a b : ℝ) (u v w : E5) : (fun i => a * u i - b * v i : E5) ⬝ᵥ w = a * (u ⬝ᵥ w) - b * (v ⬝ᵥ w) := by
  rw [Z.dot5, Z.dot5 u, Z.dot5 v]; ring
theorem cc_dot (H D s : ℝ) (w : E5) : cc H D s ⬝ᵥ w = fm11 H D s ⬝ᵥ w - w 0 := by
  unfold cc; rw [lc, one_mul, one_mul, fm4, dot5c]; ring
theorem nn_dot (H D s : ℝ) (w : E5) : nn H D s ⬝ᵥ w = (chi H D s ⬝ᵥ z3 H D) * w 0 - chi H D s ⬝ᵥ w := by
  unfold nn; rw [lc, one_mul, fm4, dot5c]; ring

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
section
variable (H D s : ℝ)
theorem z0_s0 : fm0 H D s ⬝ᵥ pt0 H D s = 0 := zP (by ring)
theorem z0_s4 : fm0 H D s ⬝ᵥ pt4 H D s = 0 := zP (by ring)
theorem z0_s5 : fm0 H D s ⬝ᵥ pt5 H D s = 0 := zP (by ring)
theorem z0_s6 : fm0 H D s ⬝ᵥ pt6 H D s = 0 := zP (by ring)
theorem z0_s7 : fm0 H D s ⬝ᵥ pt7 H D s = 0 := zP (by ring)
theorem z1_s5 : fm1 H D s ⬝ᵥ pt5 H D s = 0 := zP (by ring)
theorem z1_s7 : fm1 H D s ⬝ᵥ pt7 H D s = 0 := zP (by ring)
theorem z1_s10 : fm1 H D s ⬝ᵥ pt10 H D s = 0 := zP (by ring)
theorem z2_s1 : fm2 H D s ⬝ᵥ pt1 H D s = 0 := zP (by ring)
theorem z2_s4 : fm2 H D s ⬝ᵥ pt4 H D s = 0 := zP (by ring)
theorem z3_s4 : fm3 H D s ⬝ᵥ pt4 H D s = 0 := zP (by ring)
theorem z3_s5 : fm3 H D s ⬝ᵥ pt5 H D s = 0 := zP (by ring)
theorem z3_s6 : fm3 H D s ⬝ᵥ pt6 H D s = 0 := zP (by ring)
theorem z4_s0 : fm4 ⬝ᵥ pt0 H D s = 0 := zP (by ring)
theorem z4_s1 : fm4 ⬝ᵥ pt1 H D s = 0 := zP (by ring)
theorem z4_s2 : fm4 ⬝ᵥ pt2 H D s = 0 := zP (by ring)
theorem z4_s3 : fm4 ⬝ᵥ pt3 H D s = 0 := zP (by ring)
theorem z4_s4 : fm4 ⬝ᵥ pt4 H D s = 0 := zP (by ring)
theorem z4_s5 : fm4 ⬝ᵥ pt5 H D s = 0 := zP (by ring)
theorem z4_s9 : fm4 ⬝ᵥ pt9 H D s = 0 := zP (by ring)
theorem z4_s10 : fm4 ⬝ᵥ pt10 H D s = 0 := zP (by ring)
theorem z4_s12 : fm4 ⬝ᵥ pt12 H D s = 0 := zP (by ring)
theorem z5_s0 : fm5 ⬝ᵥ pt0 H D s = 0 := zP (by ring)
theorem z5_s1 : fm5 ⬝ᵥ pt1 H D s = 0 := zP (by ring)
theorem z5_s4 : fm5 ⬝ᵥ pt4 H D s = 0 := zP (by ring)
theorem z5_s6 : fm5 ⬝ᵥ pt6 H D s = 0 := zP (by ring)
theorem z6_s0 : fm6 ⬝ᵥ pt0 H D s = 0 := zP (by ring)
theorem z6_s1 : fm6 ⬝ᵥ pt1 H D s = 0 := zP (by ring)
theorem z7_s2 : fm7 ⬝ᵥ pt2 H D s = 0 := zP (by ring)
theorem z7_s3 : fm7 ⬝ᵥ pt3 H D s = 0 := zP (by ring)
theorem z8_s2 : fm8 H D s ⬝ᵥ pt2 H D s = 0 := zP (by ring)
theorem z8_s3 : fm8 H D s ⬝ᵥ pt3 H D s = 0 := zP (by ring)
theorem z9_s2 : fm9 H D s ⬝ᵥ pt2 H D s = 0 := zP (by ring)
theorem z9_s3 : fm9 H D s ⬝ᵥ pt3 H D s = 0 := zP (by ring)
theorem z9_s8 : fm9 H D s ⬝ᵥ pt8 H D s = 0 := zP (by ring)
theorem z10_s2 : fm10 H D ⬝ᵥ pt2 H D s = 0 := zP (by ring)
theorem z10_s3 : fm10 H D ⬝ᵥ pt3 H D s = 0 := zP (by ring)
theorem z10_s8 : fm10 H D ⬝ᵥ pt8 H D s = 0 := zP (by ring)
theorem z11_s2 : fm11 H D s ⬝ᵥ pt2 H D s = 0 := zP (by ring)
theorem z11_s6 : fm11 H D s ⬝ᵥ pt6 H D s = 0 := zP (by ring)
theorem z11_s7 : fm11 H D s ⬝ᵥ pt7 H D s = 0 := zP (by ring)
theorem z11_s8 : fm11 H D s ⬝ᵥ pt8 H D s = 0 := zP (by ring)
theorem z11_s9 : fm11 H D s ⬝ᵥ pt9 H D s = 0 := zP (by ring)
theorem z11_s12 : fm11 H D s ⬝ᵥ pt12 H D s = 0 := zP (by ring)
theorem z12_s2 : fm12 H D s ⬝ᵥ pt2 H D s = 0 := zP (by ring)
theorem z12_s3 : fm12 H D s ⬝ᵥ pt3 H D s = 0 := zP (by ring)
theorem z12_s6 : fm12 H D s ⬝ᵥ pt6 H D s = 0 := zP (by ring)
theorem z12_s7 : fm12 H D s ⬝ᵥ pt7 H D s = 0 := zP (by ring)
theorem z12_s12 : fm12 H D s ⬝ᵥ pt12 H D s = 0 := zP (by ring)
theorem z13_s6 : fm13 H D s ⬝ᵥ pt6 H D s = 0 := zP (by ring)
theorem z13_s7 : fm13 H D s ⬝ᵥ pt7 H D s = 0 := zP (by ring)
theorem z13_s8 : fm13 H D s ⬝ᵥ pt8 H D s = 0 := zP (by ring)
theorem z13_s9 : fm13 H D s ⬝ᵥ pt9 H D s = 0 := zP (by ring)
theorem z15_s5 : fm15 H D s ⬝ᵥ pt5 H D s = 0 := zP (by ring)
theorem z15_s6 : fm15 H D s ⬝ᵥ pt6 H D s = 0 := zP (by ring)
theorem z15_s7 : fm15 H D s ⬝ᵥ pt7 H D s = 0 := zP (by ring)
theorem z15_s10 : fm15 H D s ⬝ᵥ pt10 H D s = 0 := zP (by ring)
theorem z16_s8 : fm16 H D s ⬝ᵥ pt8 H D s = 0 := zP (by ring)
theorem z16_s9 : fm16 H D s ⬝ᵥ pt9 H D s = 0 := zP (by ring)
theorem z16_s10 : fm16 H D s ⬝ᵥ pt10 H D s = 0 := zP (by ring)
theorem z19_s3 : fm19 H D s ⬝ᵥ pt3 H D s = 0 := zP (by ring)
theorem z19_s9 : fm19 H D s ⬝ᵥ pt9 H D s = 0 := zP (by ring)
theorem z19_s10 : fm19 H D s ⬝ᵥ pt10 H D s = 0 := zP (by ring)
theorem z19_s12 : fm19 H D s ⬝ᵥ pt12 H D s = 0 := zP (by ring)
theorem z5_A0 : fm5 ⬝ᵥ PA (H + D) D 0 = 0 := by rw [PA0]; exact zP (by ring)
theorem z5_A1 : fm5 ⬝ᵥ PA (H + D) D 1 = 0 := by rw [PA1]; exact zP (by ring)
theorem z5_Z0 : fm5 ⬝ᵥ PZ (H + D) D 0 = 0 := by rw [PZ0]; exact zP (by ring)
theorem z6_A1 : fm6 ⬝ᵥ PA (H + D) D 1 = 0 := by rw [PA1]; exact zP (by ring)
theorem z6_A2 : fm6 ⬝ᵥ PA (H + D) D 2 = 0 := by rw [PA2]; exact zP (by ring)
theorem z6_Z0 : fm6 ⬝ᵥ PZ (H + D) D 0 = 0 := by rw [PZ0]; exact zP (by ring)
theorem z6_Z1 : fm6 ⬝ᵥ PZ (H + D) D 1 = 0 := by rw [PZ1]; exact zP (by ring)
theorem z7_A0 : fm7 ⬝ᵥ PA (H + D) D 0 = 0 := by rw [PA0]; exact zP (by ring)
theorem z7_A1 : fm7 ⬝ᵥ PA (H + D) D 1 = 0 := by rw [PA1]; exact zP (by ring)
theorem z7_Z0 : fm7 ⬝ᵥ PZ (H + D) D 0 = 0 := by rw [PZ0]; exact zP (by ring)
theorem z7_Z1 : fm7 ⬝ᵥ PZ (H + D) D 1 = 0 := by rw [PZ1]; exact zP (by ring)
theorem z8_A1 : fm8 H D s ⬝ᵥ PA (H + D) D 1 = 0 := by rw [PA1]; exact zP (by ring)
theorem z8_Z1 : fm8 H D s ⬝ᵥ PZ (H + D) D 1 = 0 := by rw [PZ1]; exact zP (by ring)
theorem z9_A2 : fm9 H D s ⬝ᵥ PA (H + D) D 2 = 0 := by rw [PA2]; exact zP (by ring)
theorem z9_Z2 : fm9 H D s ⬝ᵥ PZ (H + D) D 2 = 0 := by rw [PZ2]; exact zP (by ring)
theorem z10_A2 : fm10 H D ⬝ᵥ PA (H + D) D 2 = 0 := by rw [PA2]; exact zP (by ring)
theorem z10_A3 : fm10 H D ⬝ᵥ PA (H + D) D 3 = 0 := by rw [PA3]; exact zP (by ring)
theorem z10_Z2 : fm10 H D ⬝ᵥ PZ (H + D) D 2 = 0 := by rw [PZ2]; exact zP (by ring)
theorem z10_Z3 : fm10 H D ⬝ᵥ PZ (H + D) D 3 = 0 := by rw [PZ3]; exact zP (by ring)
theorem z11_Z0 : fm11 H D s ⬝ᵥ PZ (H + D) D 0 = 0 := by rw [PZ0]; exact zP (by ring)
theorem z11_Z1 : fm11 H D s ⬝ᵥ PZ (H + D) D 1 = 0 := by rw [PZ1]; exact zP (by ring)
theorem z12_A0 : fm12 H D s ⬝ᵥ PA (H + D) D 0 = 0 := by rw [PA0]; exact zP (by ring)
theorem z12_Z0 : fm12 H D s ⬝ᵥ PZ (H + D) D 0 = 0 := by rw [PZ0]; exact zP (by ring)
theorem z13_Z1 : fm13 H D s ⬝ᵥ PZ (H + D) D 1 = 0 := by rw [PZ1]; exact zP (by ring)
theorem z13_Z2 : fm13 H D s ⬝ᵥ PZ (H + D) D 2 = 0 := by rw [PZ2]; exact zP (by ring)
theorem z15_Z2 : fm15 H D s ⬝ᵥ PZ (H + D) D 2 = 0 := by rw [PZ2]; exact zP (by ring)
theorem z15_Z3 : fm15 H D s ⬝ᵥ PZ (H + D) D 3 = 0 := by rw [PZ3]; exact zP (by ring)
theorem z16_Z2 : fm16 H D s ⬝ᵥ PZ (H + D) D 2 = 0 := by rw [PZ2]; exact zP (by ring)
theorem z16_Z3 : fm16 H D s ⬝ᵥ PZ (H + D) D 3 = 0 := by rw [PZ3]; exact zP (by ring)
theorem z19_A0 : fm19 H D s ⬝ᵥ PA (H + D) D 0 = 0 := by rw [PA0]; exact zP (by ring)
theorem z19_A1 : fm19 H D s ⬝ᵥ PA (H + D) D 1 = 0 := by rw [PA1]; exact zP (by ring)

/-! y9 -/
theorem z1_s11 : fm1 H D s ⬝ᵥ pt11 H D s = 0 := by rw [at11, z1_s10]; ring
theorem z13_z2 : fm13 H D s ⬝ᵥ z2 H D = 0 := by have := z13_Z2 H D s; rwa [PZ2'] at this
theorem z13_s11 : fm13 H D s ⬝ᵥ pt11 H D s = 0 := by rw [at11, z13_z2]; ring
theorem z15_s11 : fm15 H D s ⬝ᵥ pt11 H D s = 0 := by
  have h2 := z15_Z2 H D s; have h3 := z15_Z3 H D s
  rw [PZ2'] at h2; rw [PZ3'] at h3
  rw [at11, h2, h3, z15_s10]; ring
theorem z16_s11 : fm16 H D s ⬝ᵥ pt11 H D s = 0 := by
  have h2 := z16_Z2 H D s; have h3 := z16_Z3 H D s
  rw [PZ2'] at h2; rw [PZ3'] at h3
  rw [at11, h2, h3, z16_s10]; ring
theorem z19_s11 (e1 : E1 H D s = 0) : fm19 H D s ⬝ᵥ pt11 H D s = 0 := by
  have h : (fm1 H D s ⬝ᵥ z2 H D) * (fm19 H D s ⬝ᵥ z3 H D) - (fm1 H D s ⬝ᵥ z3 H D) * (fm19 H D s ⬝ᵥ z2 H D) = -(s * ((H + D) ^ 2 - D) * D ^ 3 * E1 H D s) := by
    simp only [fm1, fm19, z2, z3, dotv, E1]; ring
  rw [e1, mul_zero, neg_zero] at h
  rw [at11, z19_s10]; linear_combination -(fm13 H D s ⬝ᵥ pt10 H D s) * h
theorem cc_s11 (e1 : E1 H D s = 0) (e2 : E2 H D s = 0) : cc H D s ⬝ᵥ pt11 H D s = 0 := by
  have h := raw2 H D s
  rw [e1, e2] at h
  rw [at11, cc_dot, cc_dot, cc_dot]
  have h2 : z2 H D 0 = 1 := rfl
  have h3 : z3 H D 0 = 1 := rfl
  have h10 : pt10 H D s 0 = 0 := rfl
  rw [h2, h3, h10, sub_zero, h]; ring
/-! y11 -/
theorem z1_vv : fm1 H D s ⬝ᵥ vv H D = 0 := zP (by ring)
theorem z19_vv : fm19 H D s ⬝ᵥ vv H D = 0 := zP (by ring)
theorem z1_s13 : fm1 H D s ⬝ᵥ pt13 H D s = 0 := by rw [at13, z1_s10, z1_vv]; ring
theorem z19_s13 : fm19 H D s ⬝ᵥ pt13 H D s = 0 := by rw [at13, z19_s10, z19_vv]; ring
theorem z6_s13 : fm6 ⬝ᵥ pt13 H D s = 0 := by
  have h10 : pt10 H D s 0 = 0 := rfl
  rw [at13, fm6, dot5c, dot5c, h10]; simp [vv]; ring
theorem z8_s13 : fm8 H D s ⬝ᵥ pt13 H D s = 0 := by rw [fm8, dot5c]; ring
theorem z9_s13 : fm9 H D s ⬝ᵥ pt13 H D s = 0 := by rw [fm9, dot5c]; ring
theorem z14_s13 : fm14 H D s ⬝ᵥ pt13 H D s = 0 := by rw [fm14, dot5c, d14, t14]; ring
/-! y12 -/
theorem z8_s14 : fm8 H D s ⬝ᵥ pt14 H D s = 0 := by
  have : fm8 H D s ⬝ᵥ p2 H D = 0 := zP (by ring)
  rw [at14, z8_s13, this]; ring
theorem z9_s14 : fm9 H D s ⬝ᵥ pt14 H D s = 0 := by
  have : fm9 H D s ⬝ᵥ p2 H D = 0 := zP (by ring)
  rw [at14, z9_s13, this]; ring
theorem z14_s14 : fm14 H D s ⬝ᵥ pt14 H D s = 0 := by
  have : fm14 H D s ⬝ᵥ p2 H D = 0 := zP (by ring)
  rw [at14, z14_s13, this]; ring
theorem z13_s14 : fm13 H D s ⬝ᵥ pt14 H D s = 0 := by rw [at14]; ring
theorem z11_s14 (e3 : E3 H D s = 0) : fm11 H D s ⬝ᵥ pt14 H D s = 0 := by rw [raw3, e3, mul_zero]
/-! Xi, E23, O12, Theta -/
theorem z14_A2 : fm14 H D s ⬝ᵥ PA (H + D) D 2 = 0 := by rw [PA2]; exact zP (by ring)
theorem z14_Z1 : fm14 H D s ⬝ᵥ PZ (H + D) D 1 = 0 := by rw [PZ1]; exact zP (by ring)
theorem z14_Z2 : fm14 H D s ⬝ᵥ PZ (H + D) D 2 = 0 := by rw [PZ2]; exact zP (by ring)
theorem nn_s8 : nn H D s ⬝ᵥ pt8 H D s = 0 := by rw [nn_dot, chi, z3, pt8, dotv, dotv]; simp only [Matrix.cons_val_zero]; ring
theorem nn_s9 : nn H D s ⬝ᵥ pt9 H D s = 0 := by rw [nn_dot, chi, z3, pt9, dotv, dotv]; simp only [Matrix.cons_val_zero]; ring
theorem nn_s10 : nn H D s ⬝ᵥ pt10 H D s = 0 := by rw [nn_dot, chi, z3, pt10, dotv, dotv]; simp only [Matrix.cons_val_zero]; ring
theorem nn_Z3 : nn H D s ⬝ᵥ z3 H D = 0 := by
  have h3 : z3 H D 0 = 1 := rfl
  rw [nn_dot, h3]; ring
theorem nn_Z4 : nn H D s ⬝ᵥ z4 H D = chi H D s ⬝ᵥ z3 H D - chi H D s ⬝ᵥ z4 H D := by
  have h3 : z4 H D 0 = 1 := rfl
  rw [nn_dot, h3]; ring
theorem z17_s8 : fm17 H D s ⬝ᵥ pt8 H D s = 0 := by unfold fm17; rw [lc, z16_s8, nn_s8]; ring
theorem z17_s9 : fm17 H D s ⬝ᵥ pt9 H D s = 0 := by unfold fm17; rw [lc, z16_s9, nn_s9]; ring
theorem z17_s10 : fm17 H D s ⬝ᵥ pt10 H D s = 0 := by unfold fm17; rw [lc, z16_s10, nn_s10]; ring
theorem z17_Z3 : fm17 H D s ⬝ᵥ PZ (H + D) D 3 = 0 := by
  have h3 := z16_Z3 H D s
  rw [PZ3'] at h3 ⊢
  unfold fm17; rw [lc, h3, nn_Z3]; ring
theorem z17_Z4 : fm17 H D s ⬝ᵥ PZ (H + D) D 4 = 0 := by
  show fm17 H D s ⬝ᵥ z4 H D = 0
  unfold fm17; rw [lc, nn_Z4]; ring
theorem p3_1 : pt3 H D s 1 = -(fm19 H D s 2) := by simp only [pt3, fm19, Matrix.cons_val]; ring
theorem p3_2 : pt3 H D s 2 = fm19 H D s 1 := by simp only [pt3, fm19, Matrix.cons_val]
theorem z18_s3 : fm18 H D s ⬝ᵥ pt3 H D s = 0 := by
  rw [fm18, dot5c, p3_1, p3_2, show pt3 H D s 0 = 0 from rfl, show pt3 H D s 3 = 0 from rfl, show pt3 H D s 4 = 0 from rfl]; ring
theorem z18_s10 : fm18 H D s ⬝ᵥ pt10 H D s = 0 := by
  have h := z19_s10 H D s
  have e3 : fm19 H D s 3 = -(fm19 H D s 1) := by simp only [fm19, Matrix.cons_val]; ring
  rw [Z.dot5, show fm19 H D s 0 = 0 from rfl, e3] at h
  rw [fm18, dot5c, show pt10 H D s 0 = 0 from rfl, m18, t18]
  linear_combination (-((H + D) * pt10 H D s 3 + D * pt10 H D s 4)) * h
theorem z18_vv : fm18 H D s ⬝ᵥ vv H D = 0 := zP (by ring)
theorem z18_s13 : fm18 H D s ⬝ᵥ pt13 H D s = 0 := by rw [at13, z18_s10, z18_vv]; ring
theorem z18_A2 : fm18 H D s ⬝ᵥ PA (H + D) D 2 = 0 := by rw [PA2]; exact zP (by ring)
theorem z18_A3 : fm18 H D s ⬝ᵥ PA (H + D) D 3 = 0 := by rw [PA3]; exact zP (by ring)
theorem z20_s7 : fm20 H D s ⬝ᵥ pt7 H D s = 0 := by unfold fm20; rw [lc]; ring
theorem z20_s9 : fm20 H D s ⬝ᵥ pt9 H D s = 0 := by unfold fm20; rw [lc, cc_dot, z11_s9, z19_s9, show pt9 H D s 0 = 0 from rfl]; ring
theorem z20_s12 : fm20 H D s ⬝ᵥ pt12 H D s = 0 := by unfold fm20; rw [lc, cc_dot, z11_s12, z19_s12, show pt12 H D s 0 = 0 from rfl]; ring
theorem z20_s11 (e1 : E1 H D s = 0) (e2 : E2 H D s = 0) : fm20 H D s ⬝ᵥ pt11 H D s = 0 := by
  unfold fm20; rw [lc, cc_s11 H D s e1 e2, z19_s11 H D s e1]; ring
theorem z20_A0 : fm20 H D s ⬝ᵥ PA (H + D) D 0 = 0 := by
  have h : cc H D s ⬝ᵥ PA (H + D) D 0 = 0 := by rw [cc_dot, PA0, fm11, dotv]; simp
  unfold fm20; rw [lc, h, z19_A0]; ring
/-! the forms that hold a whole chain -/
theorem z0_A (k : ℕ) : fm0 H D s ⬝ᵥ PA (H + D) D k = 0 := by rw [fm0, PA, dotv]; ring
theorem z1_A (k : ℕ) : fm1 H D s ⬝ᵥ PA (H + D) D k = 0 := by rw [fm1, PA, dotv]; ring
theorem z2_Z (k : ℕ) : fm2 H D s ⬝ᵥ PZ (H + D) D k = 0 := by rw [fm2, PZ, dotv, sg]; ring
theorem z3_Z (k : ℕ) : fm3 H D s ⬝ᵥ PZ (H + D) D k = 0 := by rw [fm3, PZ, dotv, sg]; ring
end

/-- the fixed forms of the model -/
def fo (H D s : ℝ) : ℕ → E5
  | 0 => fm0 H D s
  | 1 => fm1 H D s
  | 2 => fm2 H D s
  | 3 => fm3 H D s
  | 4 => fm4
  | 5 => fm5
  | 6 => fm6
  | 7 => fm7
  | 8 => fm8 H D s
  | 9 => fm9 H D s
  | 10 => fm10 H D
  | 11 => fm11 H D s
  | 12 => fm12 H D s
  | 13 => fm13 H D s
  | 14 => fm14 H D s
  | 15 => fm15 H D s
  | 16 => fm16 H D s
  | 17 => fm17 H D s
  | 18 => fm18 H D s
  | 19 => fm19 H D s
  | 20 => fm20 H D s
  | _ => 0

/-- all zeros of the table: fixed forms at the fixed points -/
theorem zS {H D s : ℝ} (e1 : E1 H D s = 0) (e2 : E2 H D s = 0) (e3 : E3 H D s = 0) (i j : ℕ) (hi : i < 21) (h : j ∈ tS i) : fo H D s i ⬝ᵥ Pt H D s (.s j) = 0 := by
  interval_cases i <;> simp only [tS, List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl | rfl | rfl | rfl
    · exact z0_s0 H D s
    · exact z0_s4 H D s
    · exact z0_s5 H D s
    · exact z0_s6 H D s
    · exact z0_s7 H D s
  · rcases h with rfl | rfl | rfl | rfl | rfl
    · exact z1_s5 H D s
    · exact z1_s7 H D s
    · exact z1_s10 H D s
    · exact z1_s11 H D s
    · exact z1_s13 H D s
  · rcases h with rfl | rfl
    · exact z2_s1 H D s
    · exact z2_s4 H D s
  · rcases h with rfl | rfl | rfl
    · exact z3_s4 H D s
    · exact z3_s5 H D s
    · exact z3_s6 H D s
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact z4_s0 H D s
    · exact z4_s1 H D s
    · exact z4_s2 H D s
    · exact z4_s3 H D s
    · exact z4_s4 H D s
    · exact z4_s5 H D s
    · exact z4_s9 H D s
    · exact z4_s10 H D s
    · exact z4_s12 H D s
  · rcases h with rfl | rfl | rfl | rfl
    · exact z5_s0 H D s
    · exact z5_s1 H D s
    · exact z5_s4 H D s
    · exact z5_s6 H D s
  · rcases h with rfl | rfl | rfl
    · exact z6_s0 H D s
    · exact z6_s1 H D s
    · exact z6_s13 H D s
  · rcases h with rfl | rfl
    · exact z7_s2 H D s
    · exact z7_s3 H D s
  · rcases h with rfl | rfl | rfl | rfl
    · exact z8_s2 H D s
    · exact z8_s3 H D s
    · exact z8_s13 H D s
    · exact z8_s14 H D s
  · rcases h with rfl | rfl | rfl | rfl | rfl
    · exact z9_s2 H D s
    · exact z9_s3 H D s
    · exact z9_s8 H D s
    · exact z9_s13 H D s
    · exact z9_s14 H D s
  · rcases h with rfl | rfl | rfl
    · exact z10_s2 H D s
    · exact z10_s3 H D s
    · exact z10_s8 H D s
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact z11_s2 H D s
    · exact z11_s6 H D s
    · exact z11_s7 H D s
    · exact z11_s8 H D s
    · exact z11_s9 H D s
    · exact z11_s12 H D s
    · exact z11_s14 H D s e3
  · rcases h with rfl | rfl | rfl | rfl | rfl
    · exact z12_s2 H D s
    · exact z12_s3 H D s
    · exact z12_s6 H D s
    · exact z12_s7 H D s
    · exact z12_s12 H D s
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact z13_s6 H D s
    · exact z13_s7 H D s
    · exact z13_s8 H D s
    · exact z13_s9 H D s
    · exact z13_s11 H D s
    · exact z13_s14 H D s
  · rcases h with rfl | rfl
    · exact z14_s13 H D s
    · exact z14_s14 H D s
  · rcases h with rfl | rfl | rfl | rfl | rfl
    · exact z15_s5 H D s
    · exact z15_s6 H D s
    · exact z15_s7 H D s
    · exact z15_s10 H D s
    · exact z15_s11 H D s
  · rcases h with rfl | rfl | rfl | rfl
    · exact z16_s8 H D s
    · exact z16_s9 H D s
    · exact z16_s10 H D s
    · exact z16_s11 H D s
  · rcases h with rfl | rfl | rfl
    · exact z17_s8 H D s
    · exact z17_s9 H D s
    · exact z17_s10 H D s
  · rcases h with rfl | rfl | rfl
    · exact z18_s3 H D s
    · exact z18_s10 H D s
    · exact z18_s13 H D s
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact z19_s3 H D s
    · exact z19_s9 H D s
    · exact z19_s10 H D s
    · exact z19_s11 H D s e1
    · exact z19_s12 H D s
    · exact z19_s13 H D s
  · rcases h with rfl | rfl | rfl | rfl
    · exact z20_s7 H D s
    · exact z20_s9 H D s
    · exact z20_s11 H D s e1 e2
    · exact z20_s12 H D s
theorem zA {H D s : ℝ} (i k : ℕ) (hi : i < 21) (h : k ∈ tA i) : fo H D s i ⬝ᵥ PA (H + D) D k = 0 := by
  interval_cases i <;> simp only [tA, List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl
    · exact z5_A0 H D
    · exact z5_A1 H D
  · rcases h with rfl | rfl
    · exact z6_A1 H D
    · exact z6_A2 H D
  · rcases h with rfl | rfl
    · exact z7_A0 H D
    · exact z7_A1 H D
  · rcases h with rfl
    · exact z8_A1 H D s
  · rcases h with rfl
    · exact z9_A2 H D s
  · rcases h with rfl | rfl
    · exact z10_A2 H D
    · exact z10_A3 H D
  · rcases h with rfl
    · exact z12_A0 H D s
  · rcases h with rfl
    · exact z14_A2 H D s
  · rcases h with rfl | rfl
    · exact z18_A2 H D s
    · exact z18_A3 H D s
  · rcases h with rfl | rfl
    · exact z19_A0 H D s
    · exact z19_A1 H D s
  · rcases h with rfl
    · exact z20_A0 H D s
theorem zZ {H D s : ℝ} (i k : ℕ) (hi : i < 21) (h : k ∈ tZ i) : fo H D s i ⬝ᵥ PZ (H + D) D k = 0 := by
  interval_cases i <;> simp only [tZ, List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl
    · exact z5_Z0 H D
  · rcases h with rfl | rfl
    · exact z6_Z0 H D
    · exact z6_Z1 H D
  · rcases h with rfl | rfl
    · exact z7_Z0 H D
    · exact z7_Z1 H D
  · rcases h with rfl
    · exact z8_Z1 H D s
  · rcases h with rfl
    · exact z9_Z2 H D s
  · rcases h with rfl | rfl
    · exact z10_Z2 H D
    · exact z10_Z3 H D
  · rcases h with rfl | rfl
    · exact z11_Z0 H D s
    · exact z11_Z1 H D s
  · rcases h with rfl
    · exact z12_Z0 H D s
  · rcases h with rfl | rfl
    · exact z13_Z1 H D s
    · exact z13_Z2 H D s
  · rcases h with rfl | rfl
    · exact z14_Z1 H D s
    · exact z14_Z2 H D s
  · rcases h with rfl | rfl
    · exact z15_Z2 H D s
    · exact z15_Z3 H D s
  · rcases h with rfl | rfl
    · exact z16_Z2 H D s
    · exact z16_Z3 H D s
  · rcases h with rfl | rfl
    · exact z17_Z3 H D s
    · exact z17_Z4 H D s

#print axioms zS
end HubN
end PT4
