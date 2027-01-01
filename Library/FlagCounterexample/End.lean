/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagCounterexample.Uniqueness
public import Library.FlagCounterexample.Gadget

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 12.2 (the parts that the uniqueness proof uses), the end of the proof of Lemma 12.3, and Proposition 12.6 (projective uniqueness) of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

The six caps. For kappa = 0..5 (in the paper R1, R2, R3, R4, W1, W2) let P_kappa(x, z) = al x^2 + be z^2 + p x + q z + s with the integer coefficients (al, be, p, q, s) = (17, 78, 201, -612, 1444), (19, 81, 39, -1047, 3212), (7, 8, -41, 30, 52), (18, 5, 84, 19, 66), (120, 289, -240, -1141, 12), (40, 21, 0, -105, -4). Pz is this function on integers with integer values and Pr the same on real numbers; they agree on integers (Pr_int). al and be are positive in all six rows (co_pos). mk(kappa, x0, z0) is the cap P_kappa(x - x0, z - z0), written as al (x - c)^2 + be (z - d)^2 - rho by completing the squares; mk_vec lists its coefficients in the basis 1, x, x^2, z, z^2, which one gets by expanding P_kappa(x - x0, z - z0).

The box. posx: 4 mu (la x^2 + mu z^2 + p x + q z + s) = (2 mu z + q)^2 + (4 mu (la x0^2 + p x0 + s) - q^2) + 4 mu (x - x0)(la (x + x0) + p). The first term is >= 0, the second is > 0 and the third is >= 0 under the hypotheses, so the value is positive. out_box: apply posx with x0 = -11 and x0 = 6, and with the two variables exchanged for z0 = -6 and z0 = 9; the hypotheses are inequalities between integers that are checked for the six rows. So each cap is positive outside the open box -11 < x < 6, -6 < z < 9. (This box is a little larger than the printed one, which has -11/2 < z < 17/2; the difference contains no integer z.)

Finite tables. These are checked by evaluation on integers. tab: at each of the 16 * 14 cells -10 <= x <= 5, -5 <= z <= 8 a cap has the value 0 only if no cap is negative there. For the seven points write the point as (k + tau, r) with k = sk - 2 and tau = sn / 20: in the order of this file they are (1/10, 0), (-7/4, 3), (7/5, 4), (-7/5, 4), (-1/10, 5), (19/10, 0), (-9/5, 1), that is, the printed s_1, s_2, s_3, s_6, s_7, s_4, s_5. tabS: 20 times the value (1 - tau) P(k, r) + tau P(k+1, r) is >= 0 for each cap and is 0 exactly for the two caps s1, s2 of the point: W1, W2 for the first three points, then R1, W2; R2, W2; R3, W1; R4, W1. tabB: 0 < sn < 20, sk <= 3, sr <= 5. tabC: at the cells (-3, 1) and (4, 1) no cap is negative, W1 is not 0 at both, and W2 is not 0 at (4, 1).

The copies. For i < a, j < b the cap gad(i, j, kappa) is P_kappa(x - 12 - 17i, z - 6 - 14j). gad_F and gad_int are the substitution. The integer cells of the box of the copy (i, j) are 2 + 17i <= t <= 17 + 17i, 1 + 14j <= z <= 14 + 14j. If a cell is in this range and (i', j') is another copy, then t - 12 - 17i' is <= -11 or >= 6, or z - 6 - 14j' is <= -6 or >= 9; so the caps of the copy (i', j') are positive there (far). If a cap of a copy is <= 0 at a cell, then the cell is in the range of this copy (zero_box).

rimK. For each of R1, ..., R4 there are four rim cells in the box: for R1 (-10, 3), (-5, 6), (-4, 2), (-2, 5); for R2 (-4, 7), (-2, 5), (-1, 8), (2, 6); for R3 (1, -3), (3, -4), (4, 0), (5, -1); for R4 (-4, -2), (-3, 1), (-2, -5), (-1, 0). The four linear equations for the five coefficients (E0, ..., E4) have rank 4, and the coefficients of the cap are a solution. So each solution is a multiple of the cap.

gad_sys. The conditions of the system: there are no extra columns; the caps are ellipses (co_pos); each cap is positive for x >= 17a + 1 or z >= 14b + 1 (out_box, because i <= a - 1, j <= b - 1); no cap is negative at a rim cell of a cap (zero_box and tab for the same copy, far for the other copies); and a function 1, x, x^2, z, z^2 that is 0 at the rim cells of a cap R1, ..., R4 of a copy is a multiple of it (rimK).

pk_px and ends. The point of the copy has the first coordinate px = pk + sn / 20 with the integer pk = 10 + 17i + sk; the values of a cap of the same copy at the ends of its grid edge are the integers in tabS.

gad_spc. The conditions for the special points: 1 <= k, k + 1 < 17a + 1, 1 <= r < 14b + 1; pk < px < pk + 1; the value of each cap at the point is >= 0 and is 0 exactly for the two named caps (tabS for the same copy, far for the others); two caps with proportional coefficient vectors are equal (the ratios al/be of the six rows are different, and al and p, be and q determine the translation); and for W1 or W2 of a copy, the only vertex that lies on all facets of the special points with this cap is the cap itself: v_t is on such a facet only if t = pk, and the first two points have different pk; u_r is excluded by the rows of these two points; the other cap is excluded by a point with R3 or R1.

acnode_family. The host with these caps and special points gives a polytope P(a, b) with vertices in R^4 (the general theorem `poly`, from gad_sys and gad_spc). For the uniqueness, a polytope with an isomorphic face lattice has, in the coordinates of the model, the correct v_t, u_r, host caps and caps R1, ..., R4 of each copy, since these are determined by their rims. The special points are on the correct grid edges, at unknown places y. If a cap R_i with the value 0 at a point is known, then y is known, because the values of R_i at the two ends of the grid edge are different; this fixes the four points s_4, ..., s_7. For each copy there remain the places of s_1, s_2, s_3 and the two caps w_1, w_2, with ten linear equations and the signs at (-3, 1) and (4, 1). This is the system of Lemma 12.3: elimination of the caps gives a cubic equation in the shifts whose only solution in the range that the signs allow is 0. So w_1 and w_2 are positive multiples of W1 and W2 (the lemma `gadget`, used in gad_rig). So all vertices are known up to positive factors in the coordinates of one linear bijection, which is projective uniqueness (the general theorem `projUnique`).

=== STATEMENTS
* Pr_int : For kappa in {0..5} and integers x, z: the real function P_kappa at (x, z) is the integer value Pz_kappa(x, z), where P_kappa(x, z) = al x^2 + be z^2 + p x + q z + s with the coefficients in row kappa of the table.
  Reader verdict: FAITHFUL
* co_pos : For each kappa in {0..5} the coefficients al and be (of x^2 and of z^2) in row kappa of the table are positive real numbers.
  Reader verdict: FAITHFUL
* mk_vec : For kappa in {0..5} and real x0, z0: the coefficient vector of the cap mk(kappa, x0, z0) in the basis 1, x, x^2, z, z^2 is (s - p x0 + al x0^2 - q z0 + be z0^2, p - 2 al x0, al, q - 2 be z0, be), with (al, be, p, q, s) the row kappa.
  Reader verdict: FAITHFUL
* posx : Let la, mu, p, q, s, x0, x, z be real numbers with mu > 0, (x - x0)(la (x + x0) + p) >= 0 and q^2 < 4 mu (la x0^2 + p x0 + s). Then la x^2 + mu z^2 + p x + q z + s > 0.
  Reader verdict: FAITHFUL
* out_box : Let kappa be in {0..5} and x, z real with x <= -11 or x >= 6 or z <= -6 or z >= 9. Then P_kappa(x, z) > 0.
  Reader verdict: FAITHFUL
* tab : For kappa, kappa' in {0..5} and integers x, z with -10 <= x <= 5 and -5 <= z <= 8: if P_kappa(x, z) = 0, then P_kappa'(x, z) >= 0.
  Reader verdict: FAITHFUL
* tabS : For each of the seven points m (with k = sk_m - 2, r = sr_m, and the numerator sn_m of tau = sn_m / 20) and each kappa in {0..5}: the integer (20 - sn_m) P_kappa(k, r) + sn_m P_kappa(k + 1, r) is >= 0, and it is 0 if and only if kappa is one of the two caps s1_m, s2_m of the point. The tables are sn = (2, 5, 8, 12, 18, 18, 4), sk = (2, 0, 3, 0, 1, 3, 0), sr = (0, 3, 4, 4, 5, 0, 1), s1 = (4, 4, 4, 0, 1, 2, 3), s2 = (5, 5, 5, 5, 5, 4, 4).
  Reader verdict: FAITHFUL
* tabB : For each of the seven points m: 0 < sn_m < 20, sk_m <= 3 and sr_m <= 5.
  Reader verdict: FAITHFUL
* tabC : For each kappa in {0..5}: P_kappa(-3, 1) >= 0 and P_kappa(4, 1) >= 0. Moreover P_4(-3, 1), P_4(4, 1) and P_5(4, 1) are not 0 (index 4 is W1, index 5 is W2).
  Reader verdict: FAITHFUL
* gad_F : For natural a, b, a cap g = (i, j, kappa) with i < a, j < b, and real x, z: the value of the cap g of the copies at (x, z) is P_kappa(x - (12 + 17i), z - (6 + 14j)).
  Reader verdict: FAITHFUL
* far : Let g = (i', j', kappa) be a cap of the copies, i < a, j < b, and not both i' = i and j' = j. Let t, z be natural numbers with 2 + 17i <= t <= 17 + 17i and 1 + 14j <= z <= 14 + 14j. Then the cap g is positive at (t, z).
  Reader verdict: FAITHFUL
* zero_box : Let g = (i, j, kappa) be a cap of the copies and t, z natural numbers such that the value of g at (t, z) is <= 0. Then 2 + 17i <= t <= 17 + 17i and 1 + 14j <= z <= 14 + 14j.
  Reader verdict: FAITHFUL
* gad_int : Let g = (i, j, kappa) be a cap of the copies, u, v integers and t, z natural numbers with t = 12 + 17i + u and z = 6 + 14j + v. Then the value of g at (t, z) is the integer P_kappa(u, v).
  Reader verdict: FAITHFUL
* rimK : Let kappa be one of 0, 1, 2, 3 (the caps R1..R4) and E0..E4 real numbers such that E0 + E1 u + E2 u^2 + E3 v + E4 v^2 = 0 for all integers u, v with -10 <= u <= 5, -5 <= v <= 8 and P_kappa(u, v) = 0. Then there is a real k with E2 = k al, E4 = k be, E1 = k p, E3 = k q and E0 = k s, for the row (al, be, p, q, s) of kappa.
  Reader verdict: FAITHFUL
* gad_sys : For all natural numbers a, b the 6ab caps of the copies satisfy the system conditions for N_1 = 17a + 1, M_1 = 14b + 1, no extra columns, and the caps R1..R4 as the caps of the first kind: both square coefficients of each cap are positive; each cap is positive at all real (x, z) with x >= N_1 or z >= M_1; if a cap is 0 at a cell (column x = 0..N_1, row z = 0..M_1), then each cap is >= 0 there; and for a cap of the first kind each function e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 that is 0 at the cells where the cap is 0 is a real multiple of the cap.
  Reader verdict: FAITHFUL
* pk_px : For a special point s = (i, j, m) of the copies: px(s) = pk(s) + sn_m / 20, where px(s) = 10 + 17i + sk_m + sn_m / 20 and pk(s) = 10 + 17i + sk_m.
  Reader verdict: FAITHFUL
* ends : For i < a, j < b, a point m of the seven and kappa in {0..5}: the cap (i, j, kappa) has at the cell (pk, pr) of the point (i, j, m) the integer value P_kappa(sk_m - 2, sr_m), and at the cell (pk + 1, pr) the integer value P_kappa(sk_m - 1, sr_m), where pk = 10 + 17i + sk_m and pr = 6 + 14j + sr_m.
  Reader verdict: FAITHFUL
* gad_spc : For all natural numbers a, b the 7ab special points and the 6ab caps satisfy the conditions on special points for N_1 = 17a + 1, M_1 = 14b + 1: 1 <= pk, pk + 1 < N_1, 1 <= pr < M_1; pk < px < pk + 1; the linear form (value at (pk, pr) and (pk+1, pr) with the weights pk + 1 - px and px - pk) is >= 0 at each cap and 0 exactly at the two named caps of the point; if the coefficient vector of a cap is a real multiple of that of a cap R1..R4, the two caps are the same; and for a cap of the kind W1 or W2, each vertex that is on the facet of every special point that has this cap is this cap.
  Reader verdict: FAITHFUL
* acnode_family : For all natural numbers a, b (0 is allowed) the family acn(a, b) of points of R^4 is a polytope (it spans R^4 affinely and is convexly independent), and it is projectively unique: for each polytope w in R^4 with a finite index set and each bijection of the vertices that preserves faces in both directions there is a linear bijection of R x R^4 that maps (1, v) to a positive multiple of (1, w) for each pair of corresponding vertices. Here acn(a, b) is the polytope of the host layout with columns 0..17a+101, rows 0..14b+101, the host caps, and the caps of the ab copies.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module PT4.Red PT4.Arith

namespace PT4.Acn

/-! ## 1. The six caps -/
/-- coefficients (al, be, p, q, s) of the caps Y1, Y2, Y3, Y4, p, W -/
def co : Fin 6 → Fin 5 → ℤ :=
  ![![17, 78, 201, -612, 1444], ![19, 81, 39, -1047, 3212], ![7, 8, -41, 30, 52], ![18, 5, 84, 19, 66], ![120, 289, -240, -1141, 12], ![40, 21, 0, -105, -4]]

def Pz (κ : Fin 6) (x z : ℤ) : ℤ := co κ 0 * x ^ 2 + co κ 1 * z ^ 2 + co κ 2 * x + co κ 3 * z + co κ 4

noncomputable def Pr (κ : Fin 6) (x z : ℝ) : ℝ := co κ 0 * x ^ 2 + co κ 1 * z ^ 2 + co κ 2 * x + co κ 3 * z + co κ 4

theorem Pr_int (κ : Fin 6) (x z : ℤ) : Pr κ x z = (Pz κ x z : ℤ) := by unfold Pr Pz; push_cast; ring

/-- the cap with the coefficients `co κ`, moved by (x0, z0) -/
noncomputable def mk (κ : Fin 6) (x0 z0 : ℝ) : Ell :=
  ⟨co κ 0, co κ 1, (co κ 2 : ℝ) ^ 2 / (4 * co κ 0) + (co κ 3 : ℝ) ^ 2 / (4 * co κ 1) - co κ 4, x0 - co κ 2 / (2 * co κ 0), z0 - co κ 3 / (2 * co κ 1)⟩

theorem tabA : ∀ κ : Fin 6, 0 < co κ 0 ∧ 0 < co κ 1 ∧ 0 ≤ 12 * co κ 0 + co κ 2 ∧ -22 * co κ 0 + co κ 2 ≤ 0 ∧ 0 ≤ 18 * co κ 1 + co κ 3 ∧ -12 * co κ 1 + co κ 3 ≤ 0 ∧
    co κ 3 ^ 2 < 4 * co κ 1 * (co κ 0 * 6 ^ 2 + co κ 2 * 6 + co κ 4) ∧ co κ 3 ^ 2 < 4 * co κ 1 * (co κ 0 * (-11) ^ 2 + co κ 2 * (-11) + co κ 4) ∧
    co κ 2 ^ 2 < 4 * co κ 0 * (co κ 1 * 9 ^ 2 + co κ 3 * 9 + co κ 4) ∧ co κ 2 ^ 2 < 4 * co κ 0 * (co κ 1 * (-6) ^ 2 + co κ 3 * (-6) + co κ 4) := by
  decide +kernel

theorem co_pos (κ : Fin 6) : (0 : ℝ) < co κ 0 ∧ (0 : ℝ) < co κ 1 := ⟨by exact_mod_cast (tabA κ).1, by exact_mod_cast (tabA κ).2.1⟩

theorem mk_F (κ : Fin 6) (x0 z0 x z : ℝ) : (mk κ x0 z0).F x z = Pr κ (x - x0) (z - z0) := by
  obtain ⟨h0, h1⟩ := co_pos κ
  simp only [mk, Ell.F, Pr]; field_simp; ring

theorem mk_vec (κ : Fin 6) (x0 z0 : ℝ) : (mk κ x0 z0).vec =
    ![(co κ 4 : ℝ) - co κ 2 * x0 + co κ 0 * x0 ^ 2 - co κ 3 * z0 + co κ 1 * z0 ^ 2, co κ 2 - 2 * co κ 0 * x0, co κ 0, co κ 3 - 2 * co κ 1 * z0, co κ 1] := by
  obtain ⟨h0, h1⟩ := co_pos κ
  ext j
  fin_cases j
  · show (co κ 0 : ℝ) * (x0 - co κ 2 / (2 * co κ 0)) ^ 2 + co κ 1 * (z0 - co κ 3 / (2 * co κ 1)) ^ 2 - ((co κ 2 : ℝ) ^ 2 / (4 * co κ 0) + (co κ 3 : ℝ) ^ 2 / (4 * co κ 1) - co κ 4) = (co κ 4 : ℝ) - co κ 2 * x0 + co κ 0 * x0 ^ 2 - co κ 3 * z0 + co κ 1 * z0 ^ 2
    field_simp; ring
  · show -2 * (co κ 0 : ℝ) * (x0 - co κ 2 / (2 * co κ 0)) = co κ 2 - 2 * co κ 0 * x0
    field_simp; ring
  · rfl
  · show -2 * (co κ 1 : ℝ) * (z0 - co κ 3 / (2 * co κ 1)) = co κ 3 - 2 * co κ 1 * z0
    field_simp; ring
  · rfl

/-! ## 2. Signs far from the gadget -/
theorem posx {la mu p q s x0 x z : ℝ} (hmu : 0 < mu) (h1 : 0 ≤ (x - x0) * (la * (x + x0) + p)) (h2 : q ^ 2 < 4 * mu * (la * x0 ^ 2 + p * x0 + s)) :
    0 < la * x ^ 2 + mu * z ^ 2 + p * x + q * z + s := by
  have e : 4 * mu * (la * x ^ 2 + mu * z ^ 2 + p * x + q * z + s) =
      (2 * mu * z + q) ^ 2 + (4 * mu * (la * x0 ^ 2 + p * x0 + s) - q ^ 2) + 4 * mu * ((x - x0) * (la * (x + x0) + p)) := by ring
  have h3 : 0 < 4 * mu * (la * x ^ 2 + mu * z ^ 2 + p * x + q * z + s) := by
    rw [e]
    have a := sq_nonneg (2 * mu * z + q)
    have b := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * mu) h1
    linarith
  exact (mul_pos_iff_of_pos_left (by linarith)).1 h3

theorem out_box (κ : Fin 6) (x z : ℝ) (h : x ≤ -11 ∨ 6 ≤ x ∨ z ≤ -6 ∨ 9 ≤ z) : 0 < Pr κ x z := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := tabA κ
  have t0' : (0 : ℝ) < co κ 0 := by exact_mod_cast t0
  have t1' : (0 : ℝ) < co κ 1 := by exact_mod_cast t1
  have t2' : (0 : ℝ) ≤ 12 * co κ 0 + co κ 2 := by exact_mod_cast t2
  have t3' : -22 * (co κ 0 : ℝ) + co κ 2 ≤ 0 := by exact_mod_cast t3
  have t4' : (0 : ℝ) ≤ 18 * co κ 1 + co κ 3 := by exact_mod_cast t4
  have t5' : -12 * (co κ 1 : ℝ) + co κ 3 ≤ 0 := by exact_mod_cast t5
  have t6' : (co κ 3 : ℝ) ^ 2 < 4 * co κ 1 * (co κ 0 * 6 ^ 2 + co κ 2 * 6 + co κ 4) := by exact_mod_cast t6
  have t7' : (co κ 3 : ℝ) ^ 2 < 4 * co κ 1 * (co κ 0 * (-11) ^ 2 + co κ 2 * (-11) + co κ 4) := by exact_mod_cast t7
  have t8' : (co κ 2 : ℝ) ^ 2 < 4 * co κ 0 * (co κ 1 * 9 ^ 2 + co κ 3 * 9 + co κ 4) := by exact_mod_cast t8
  have t9' : (co κ 2 : ℝ) ^ 2 < 4 * co κ 0 * (co κ 1 * (-6) ^ 2 + co κ 3 * (-6) + co κ 4) := by exact_mod_cast t9
  unfold Pr
  rcases h with h | h | h | h
  · refine posx t1' (mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_) t7'
    have := mul_le_mul_of_nonneg_left (by linarith : x + -11 ≤ -22) t0'.le
    linarith
  · refine posx t1' (mul_nonneg (by linarith) ?_) t6'
    have := mul_le_mul_of_nonneg_left (by linarith : 12 ≤ x + 6) t0'.le
    linarith
  · have := posx (z := x) t0' (mul_nonneg_of_nonpos_of_nonpos (a := z - -6) (b := co κ 1 * (z + -6) + co κ 3) (by linarith) (by
      have := mul_le_mul_of_nonneg_left (by linarith : z + -6 ≤ -12) t1'.le
      linarith)) t9'
    linarith
  · have := posx (z := x) t0' (mul_nonneg (a := z - 9) (b := co κ 1 * (z + 9) + co κ 3) (by linarith) (by
      have := mul_le_mul_of_nonneg_left (by linarith : 18 ≤ z + 9) t1'.le
      linarith)) t8'
    linarith

/-! ## 3. Finite tables for one gadget -/
/-- a rim cell is in no hole -/
theorem tab : ∀ κ κ' : Fin 6, ∀ x : Fin 16, ∀ z : Fin 14, Pz κ ((x : ℕ) - 10) ((z : ℕ) - 5) = 0 → 0 ≤ Pz κ' ((x : ℕ) - 10) ((z : ℕ) - 5) := by decide +kernel

/-- the seven points: 20 (first coordinate - k), k + 2, r, and the two caps -/
def sn : Fin 7 → ℤ := ![2, 5, 8, 12, 18, 18, 4]

def sk : Fin 7 → ℕ := ![2, 0, 3, 0, 1, 3, 0]

def sr : Fin 7 → ℕ := ![0, 3, 4, 4, 5, 0, 1]

def s1 : Fin 7 → Fin 6 := ![4, 4, 4, 0, 1, 2, 3]

def s2 : Fin 7 → Fin 6 := ![5, 5, 5, 5, 5, 4, 4]

theorem tabS : ∀ m : Fin 7, ∀ κ : Fin 6, 0 ≤ (20 - sn m) * Pz κ ((sk m : ℕ) - 2) (sr m) + sn m * Pz κ ((sk m : ℕ) - 1) (sr m) ∧
    ((20 - sn m) * Pz κ ((sk m : ℕ) - 2) (sr m) + sn m * Pz κ ((sk m : ℕ) - 1) (sr m) = 0 ↔ κ = s1 m ∨ κ = s2 m) := by decide +kernel

theorem tabB : ∀ m : Fin 7, 0 < sn m ∧ sn m < 20 ∧ sk m ≤ 3 ∧ sr m ≤ 5 := by decide +kernel

/-- the cells (-3,1) and (4,1) are in no hole; signs of p and W there -/
theorem tabC : (∀ κ : Fin 6, 0 ≤ Pz κ (-3) 1 ∧ 0 ≤ Pz κ 4 1) ∧ Pz 4 (-3) 1 ≠ 0 ∧ Pz 4 4 1 ≠ 0 ∧ Pz 5 4 1 ≠ 0 := by decide +kernel

theorem tabR : ∀ κ κ' : Fin 6, co κ' 0 * co κ 1 = co κ 0 * co κ' 1 → κ = κ' := by decide +kernel

section

variable {a b : ℕ}

abbrev Gi (a b : ℕ) := Fin a × Fin b × Fin 6

abbrev Gs (a b : ℕ) := Fin a × Fin b × Fin 7

/-- the caps of the a*b copies -/
noncomputable def gad (a b : ℕ) (g : Gi a b) : Ell := mk g.2.2 (12 + 17 * (g.1 : ℕ)) (6 + 14 * (g.2.1 : ℕ))

theorem gad_F (g : Gi a b) (x z : ℝ) : (gad a b g).F x z = Pr g.2.2 (x - (12 + 17 * (g.1 : ℕ))) (z - (6 + 14 * (g.2.1 : ℕ))) := mk_F _ _ _ _ _

/-- the caps of the first kind: Y1, .., Y4 -/
def KY (g : Gi a b) : Prop := (g.2.2 : ℕ) < 4

/-- a gadget cap at a cell that is near another copy -/
theorem far (g : Gi a b) (i : Fin a) (j : Fin b) (h : ¬ (g.1 = i ∧ g.2.1 = j)) {t z : ℕ} (h1 : 2 + 17 * (i : ℕ) ≤ t) (h2 : t ≤ 17 + 17 * (i : ℕ)) (h3 : 1 + 14 * (j : ℕ) ≤ z) (h4 : z ≤ 14 + 14 * (j : ℕ)) :
    0 < (gad a b g).F t z := by
  rw [gad_F]
  apply out_box
  have q : (g.1 : ℕ) ≠ i ∨ (g.2.1 : ℕ) ≠ j := by
    by_contra k
    push Not at k
    exact h ⟨Fin.ext k.1, Fin.ext k.2⟩
  have h1' : (2 : ℝ) + 17 * (i : ℕ) ≤ t := by exact_mod_cast h1
  have h2' : (t : ℝ) ≤ 17 + 17 * (i : ℕ) := by exact_mod_cast h2
  have h3' : (1 : ℝ) + 14 * (j : ℕ) ≤ z := by exact_mod_cast h3
  have h4' : (z : ℝ) ≤ 14 + 14 * (j : ℕ) := by exact_mod_cast h4
  rcases q with q | q <;> rcases Nat.lt_or_gt_of_ne q with q | q
  · right; left
    have : ((g.1 : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast q
    linarith
  · left
    have : ((i : ℕ) : ℝ) + 1 ≤ (g.1 : ℕ) := by exact_mod_cast q
    linarith
  · right; right; right
    have : ((g.2.1 : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast q
    linarith
  · right; right; left
    have : ((j : ℕ) : ℝ) + 1 ≤ (g.2.1 : ℕ) := by exact_mod_cast q
    linarith

/-- a zero cell of a gadget cap is in the box of its copy -/
theorem zero_box (g : Gi a b) {t z : ℕ} (h : (gad a b g).F t z ≤ 0) : 2 + 17 * (g.1 : ℕ) ≤ t ∧ t ≤ 17 + 17 * (g.1 : ℕ) ∧ 1 + 14 * (g.2.1 : ℕ) ≤ z ∧ z ≤ 14 + 14 * (g.2.1 : ℕ) := by
  rw [gad_F] at h
  by_contra k
  refine absurd (out_box g.2.2 _ _ ?_) (not_lt.2 h)
  by_cases k1 : 2 + 17 * (g.1 : ℕ) ≤ t
  · by_cases k2 : t ≤ 17 + 17 * (g.1 : ℕ)
    · by_cases k3 : 1 + 14 * (g.2.1 : ℕ) ≤ z
      · have k4 : 15 + 14 * (g.2.1 : ℕ) ≤ z := by omega
        have : (15 : ℝ) + 14 * (g.2.1 : ℕ) ≤ z := by exact_mod_cast k4
        right; right; right; linarith
      · have k4 : z ≤ 14 * (g.2.1 : ℕ) := by omega
        have : (z : ℝ) ≤ 14 * (g.2.1 : ℕ) := by exact_mod_cast k4
        right; right; left; linarith
    · have k4 : 18 + 17 * (g.1 : ℕ) ≤ t := by omega
      have : (18 : ℝ) + 17 * (g.1 : ℕ) ≤ t := by exact_mod_cast k4
      right; left; linarith
  · have k4 : t ≤ 1 + 17 * (g.1 : ℕ) := by omega
    have : (t : ℝ) ≤ 1 + 17 * (g.1 : ℕ) := by exact_mod_cast k4
    left; linarith

/-- value at an integer cell of the own box -/
theorem gad_int (g : Gi a b) (u v : ℤ) {t z : ℕ} (ht : (t : ℤ) = 12 + 17 * (g.1 : ℕ) + u) (hz : (z : ℤ) = 6 + 14 * (g.2.1 : ℕ) + v) : (gad a b g).F t z = (Pz g.2.2 u v : ℤ) := by
  rw [gad_F, ← Pr_int]
  have e1 : (t : ℝ) = 12 + 17 * (g.1 : ℕ) + u := by exact_mod_cast ht
  have e2 : (z : ℝ) = 6 + 14 * (g.2.1 : ℕ) + v := by exact_mod_cast hz
  rw [e1, e2]; congr 1 <;> ring

/-- Y1, .., Y4: a function that is 0 at the four rim cells is a multiple of the cap -/
theorem rimK (κ : Fin 6) (hκ : (κ : ℕ) < 4) (E0 E1 E2 E3 E4 : ℝ)
    (h : ∀ u v : ℤ, -10 ≤ u → u ≤ 5 → -5 ≤ v → v ≤ 8 → Pz κ u v = 0 → E0 + E1 * u + E2 * u ^ 2 + E3 * v + E4 * v ^ 2 = 0) :
    ∃ k : ℝ, E2 = k * co κ 0 ∧ E4 = k * co κ 1 ∧ E1 = k * co κ 2 ∧ E3 = k * co κ 3 ∧ E0 = k * co κ 4 := by
  fin_cases κ
  · have a1 := h (-10) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have a2 := h (-5) 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have a3 := h (-4) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have a4 := h (-2) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at a1 a2 a3 a4
    refine ⟨E2 / 17, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [co] <;> linarith
  · have a1 := h (-4) 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have a2 := h (-2) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have a3 := h (-1) 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have a4 := h 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at a1 a2 a3 a4
    refine ⟨E2 / 19, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [co] <;> linarith
  · have a1 := h 1 (-3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have a2 := h 3 (-4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have a3 := h 4 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have a4 := h 5 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at a1 a2 a3 a4
    refine ⟨E2 / 7, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [co] <;> linarith
  · have a1 := h (-4) (-2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have a2 := h (-3) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have a3 := h (-2) (-5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have a4 := h (-1) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at a1 a2 a3 a4
    refine ⟨E2 / 18, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [co] <;> linarith
  · exact absurd hκ (by decide)
  · exact absurd hκ (by decide)

theorem gad_sys (a b : ℕ) : Sys (17 * a + 1) (14 * b + 1) ∅ (gad a b) KY where
  hX := by simp
  ell := fun g => co_pos g.2.2
  I1 := by
    intro g x z h
    rw [gad_F]
    apply out_box
    have h1 : ((g.1 : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast g.1.isLt
    have h2 : ((g.2.1 : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast g.2.1.isLt
    push_cast at h
    rcases h with h | h
    · right; left; linarith
    · right; right; right; linarith
  R := by
    rintro g g' x (hx | ⟨t, ht, rfl⟩) z hz h
    · simp at hx
    · obtain ⟨b1, b2, b3, b4⟩ := zero_box g h.le
      by_cases e : g'.1 = g.1 ∧ g'.2.1 = g.2.1
      · obtain ⟨u, hu⟩ : ∃ u : Fin 16, (t : ℤ) = 12 + 17 * (g.1 : ℕ) + ((u : ℕ) - 10) := ⟨⟨t - (2 + 17 * (g.1 : ℕ)), by omega⟩, by push_cast; omega⟩
        obtain ⟨v, hv⟩ : ∃ v : Fin 14, (z : ℤ) = 6 + 14 * (g.2.1 : ℕ) + ((v : ℕ) - 5) := ⟨⟨z - (1 + 14 * (g.2.1 : ℕ)), by omega⟩, by push_cast; omega⟩
        rw [gad_int g _ _ hu hv] at h
        rw [gad_int g' _ _ (by rw [e.1]; exact hu) (by rw [e.2]; exact hv)]
        exact_mod_cast tab g.2.2 g'.2.2 u v (by exact_mod_cast h)
      · exact (far g' g.1 g.2.1 e b1 b2 b3 b4).le
  I3 := by
    intro g hg e h
    have l1 := g.1.isLt
    have l2 := g.2.1.isLt
    set x0 : ℝ := 12 + 17 * (g.1 : ℕ) with hx0
    set z0 : ℝ := 6 + 14 * (g.2.1 : ℕ) with hz0
    obtain ⟨k, k2, k4, k1, k3, k0⟩ := rimK g.2.2 hg (e 0 + e 1 * x0 + e 2 * x0 ^ 2 + e 3 * z0 + e 4 * z0 ^ 2) (e 1 + 2 * e 2 * x0) (e 2) (e 3 + 2 * e 4 * z0) (e 4) (by
      intro u v u0 u1 v0 v1 huv
      have ht : ((12 + 17 * (g.1 : ℕ) + u).toNat : ℤ) = 12 + 17 * (g.1 : ℕ) + u := Int.toNat_of_nonneg (by omega)
      have hz : ((6 + 14 * (g.2.1 : ℕ) + v).toNat : ℤ) = 6 + 14 * (g.2.1 : ℕ) + v := Int.toNat_of_nonneg (by omega)
      have := h ((12 + 17 * (g.1 : ℕ) + u).toNat : ℕ) (Or.inr ⟨_, by omega, rfl⟩) (6 + 14 * (g.2.1 : ℕ) + v).toNat (by omega) (by rw [gad_int g u v ht hz, huv, Int.cast_zero])
      have e1 : (((12 + 17 * (g.1 : ℕ) + u).toNat : ℕ) : ℝ) = x0 + u := by rw [hx0]; exact_mod_cast ht
      have e2 : (((6 + 14 * (g.2.1 : ℕ) + v).toNat : ℕ) : ℝ) = z0 + v := by rw [hz0]; exact_mod_cast hz
      rw [e1, e2] at this
      linear_combination this)
    refine ⟨k, fun x z => ?_⟩
    rw [gad_F, ← hx0, ← hz0]
    unfold Pr
    linear_combination k0 + (x - x0) * k1 + (z - z0) * k3 + (x - x0) ^ 2 * k2 + (z - z0) ^ 2 * k4

/-! ## 5. The seven points of each copy -/
noncomputable def px (s : Gs a b) : ℝ := 10 + 17 * (s.1 : ℕ) + (sk s.2.2 : ℕ) + (sn s.2.2 : ℝ) / 20

def pk (s : Gs a b) : ℕ := 10 + 17 * (s.1 : ℕ) + sk s.2.2

def pr (s : Gs a b) : ℕ := 6 + 14 * (s.2.1 : ℕ) + sr s.2.2

def p1 (s : Gs a b) : Gi a b := (s.1, s.2.1, s1 s.2.2)

def p2 (s : Gs a b) : Gi a b := (s.1, s.2.1, s2 s.2.2)

theorem pk_px (s : Gs a b) : px s = pk s + (sn s.2.2 : ℝ) / 20 := by unfold px pk; push_cast; ring

/-- values of a cap of the same copy at the ends of the grid edge of a special point -/
theorem ends (i : Fin a) (j : Fin b) (m : Fin 7) (κ : Fin 6) :
    (gad a b (i, j, κ)).F (pk (i, j, m)) (pr (i, j, m)) = (Pz κ ((sk m : ℕ) - 2) (sr m) : ℤ) ∧
    (gad a b (i, j, κ)).F ((pk (i, j, m) + 1 : ℕ) : ℝ) (pr (i, j, m)) = (Pz κ ((sk m : ℕ) - 1) (sr m) : ℤ) :=
  ⟨gad_int (i, j, κ) _ _ (by simp only [pk]; push_cast; ring) (by simp only [pr]; push_cast; ring),
    gad_int (i, j, κ) _ _ (by simp only [pk]; push_cast; ring) (by simp only [pr]; push_cast; ring)⟩

theorem spc_val (s : Gs a b) (g : Gi a b) : 0 ≤ T (spt (px s) (pk s)) (pt (pr s : ℝ)) (gad a b g).vec ∧
    (T (spt (px s) (pk s)) (pt (pr s : ℝ)) (gad a b g).vec = 0 ↔ g = p1 s ∨ g = p2 s) := by
  obtain ⟨i, j, m⟩ := s
  obtain ⟨i', j', κ⟩ := g
  obtain ⟨n0, n1, b1, b2⟩ := tabB m
  have n0' : (0 : ℝ) < sn m := by exact_mod_cast n0
  have n1' : (sn m : ℝ) < 20 := by exact_mod_cast n1
  have e1 : (pk (i, j, m) : ℝ) + 1 - px (i, j, m) = (20 - sn m) / 20 := by rw [pk_px]; ring
  have e2 : px (i, j, m) - (pk (i, j, m) : ℝ) = sn m / 20 := by rw [pk_px]; ring
  rw [T_spt, e1, e2]
  by_cases e : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := e
    obtain ⟨F0, F1⟩ := ends i' j' m κ
    rw [F0, F1]
    obtain ⟨t1, t2⟩ := tabS m κ
    have v : (20 - (sn m : ℝ)) / 20 * ((Pz κ ((sk m : ℕ) - 2) (sr m) : ℤ) : ℝ) + (sn m : ℝ) / 20 * ((Pz κ ((sk m : ℕ) - 1) (sr m) : ℤ) : ℝ) =
        (((20 - sn m) * Pz κ ((sk m : ℕ) - 2) (sr m) + sn m * Pz κ ((sk m : ℕ) - 1) (sr m) : ℤ) : ℝ) / 20 := by push_cast; ring
    rw [v]
    refine ⟨div_nonneg (by exact_mod_cast t1) (by norm_num), ?_⟩
    have q : (((20 - sn m) * Pz κ ((sk m : ℕ) - 2) (sr m) + sn m * Pz κ ((sk m : ℕ) - 1) (sr m) : ℤ) : ℝ) / 20 = 0 ↔
        (20 - sn m) * Pz κ ((sk m : ℕ) - 2) (sr m) + sn m * Pz κ ((sk m : ℕ) - 1) (sr m) = 0 := by
      rw [div_eq_zero_iff]
      constructor
      · intro h; rcases h with h | h
        · exact_mod_cast h
        · norm_num at h
      · intro h; left; exact_mod_cast h
    rw [q, t2]
    simp [p1, p2]
  · have bb : 2 + 17 * (i : ℕ) ≤ pk (i, j, m) ∧ pk (i, j, m) + 1 ≤ 17 + 17 * (i : ℕ) ∧ 1 + 14 * (j : ℕ) ≤ pr (i, j, m) ∧ pr (i, j, m) ≤ 14 + 14 * (j : ℕ) := by
      simp only [pk, pr]; omega
    have f0 := far (i', j', κ) i j e bb.1 (by omega) bb.2.2.1 bb.2.2.2
    have f1 := far (i', j', κ) i j e (t := pk (i, j, m) + 1) (by omega) bb.2.1 bb.2.2.1 bb.2.2.2
    have p : 0 < (20 - (sn m : ℝ)) / 20 * (gad a b (i', j', κ)).F (pk (i, j, m)) (pr (i, j, m)) + (sn m : ℝ) / 20 * (gad a b (i', j', κ)).F ((pk (i, j, m) + 1 : ℕ) : ℝ) (pr (i, j, m)) :=
      add_pos (mul_pos (by linarith) f0) (mul_pos (by linarith) f1)
    refine ⟨p.le, ⟨fun q => absurd q p.ne', fun q => ?_⟩⟩
    exfalso
    apply e
    rcases q with q | q
    · simp only [p1, Prod.mk.injEq] at q; exact ⟨q.1, q.2.1⟩
    · simp only [p2, Prod.mk.injEq] at q; exact ⟨q.1, q.2.1⟩

theorem gad_ne (g g' : Gi a b) (k : ℝ) (h : (gad a b g').vec = k • (gad a b g).vec) : g = g' := by
  obtain ⟨i, j, κ⟩ := g
  obtain ⟨i', j', κ'⟩ := g'
  unfold gad at h
  rw [mk_vec, mk_vec] at h
  have h1 : (co κ' 2 : ℝ) - 2 * co κ' 0 * (12 + 17 * (i' : ℕ)) = k * (co κ 2 - 2 * co κ 0 * (12 + 17 * (i : ℕ))) := congrFun h 1
  have h2 : (co κ' 0 : ℝ) = k * co κ 0 := congrFun h 2
  have h3 : (co κ' 3 : ℝ) - 2 * co κ' 1 * (6 + 14 * (j' : ℕ)) = k * (co κ 3 - 2 * co κ 1 * (6 + 14 * (j : ℕ))) := congrFun h 3
  have h4 : (co κ' 1 : ℝ) = k * co κ 1 := congrFun h 4
  have q : co κ' 0 * co κ 1 = co κ 0 * co κ' 1 := by
    have : (co κ' 0 : ℝ) * co κ 1 = co κ 0 * co κ' 1 := by rw [h2, h4]; ring
    exact_mod_cast this
  have e := tabR κ κ' q
  subst e
  obtain ⟨c0, c1⟩ := co_pos κ
  have k1 : k = 1 := by
    have : (co κ 0 : ℝ) * (k - 1) = 0 := by linear_combination -h2
    linarith [(mul_eq_zero.1 this).resolve_left c0.ne']
  rw [k1] at h1 h3
  have a1 : ((i : ℕ) : ℝ) = (i' : ℕ) := by
    have : (co κ 0 : ℝ) * (((i : ℕ) : ℝ) - (i' : ℕ)) = 0 := by linear_combination h1 / 34
    linarith [(mul_eq_zero.1 this).resolve_left c0.ne']
  have a2 : ((j : ℕ) : ℝ) = (j' : ℕ) := by
    have : (co κ 1 : ℝ) * (((j : ℕ) : ℝ) - (j' : ℕ)) = 0 := by linear_combination h3 / 28
    linarith [(mul_eq_zero.1 this).resolve_left c1.ne']
  have b1 : i = i' := Fin.ext (by exact_mod_cast a1)
  have b2 : j = j' := Fin.ext (by exact_mod_cast a2)
  rw [b1, b2]

theorem kind45 {κ : Fin 6} (h : ¬ (κ : ℕ) < 4) : κ = 4 ∨ κ = 5 := by
  have := κ.isLt
  rcases (by omega : (κ : ℕ) = 4 ∨ (κ : ℕ) = 5) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem gad_spc (a b : ℕ) : Spc (17 * a + 1) (14 * b + 1) (gad a b) KY (px (a := a) (b := b)) pk pr p1 p2 where
  box := by
    rintro ⟨i, j, m⟩
    obtain ⟨-, -, b1, b2⟩ := tabB m
    have h1 := i.isLt
    have h2 := j.isLt
    simp only [pk, pr]
    omega
  xk := by
    rintro ⟨i, j, m⟩
    obtain ⟨n0, n1, -, -⟩ := tabB m
    have n0' : (0 : ℝ) < sn m := by exact_mod_cast n0
    have n1' : (sn m : ℝ) < 20 := by exact_mod_cast n1
    rw [pk_px]
    constructor
    · have : (0 : ℝ) < sn m / 20 := by positivity
      simp only; linarith
    · have : (sn m : ℝ) / 20 < 1 := by rw [div_lt_one (by norm_num)]; exact n1'
      simp only; linarith
  caps := spc_val
  ne := fun g g' _ k h => gad_ne g g' k h
  known := by
    rintro ⟨i, j, κ⟩ hκ v hv
    have hκ' : κ = 4 ∨ κ = 5 := kind45 hκ
    have v0 := hv (i, j, 0) (by rcases hκ' with rfl | rfl <;> simp [p1, p2, s1, s2])
    have v1 := hv (i, j, 1) (by rcases hκ' with rfl | rfl <;> simp [p1, p2, s1, s2])
    rcases v with t | r | c | d
    · exfalso
      have q0 : t.val = pk (i, j, (0 : Fin 7)) := v0
      have q1 : t.val = pk (i, j, (1 : Fin 7)) := v1
      simp [pk, sk] at q0 q1
      omega
    · exfalso
      have q0 : r.val + 1 = pr (i, j, (0 : Fin 7)) ∨ r.val = pr (i, j, (0 : Fin 7)) := v0
      have q1 : r.val + 1 = pr (i, j, (1 : Fin 7)) ∨ r.val = pr (i, j, (1 : Fin 7)) := v1
      simp [pr, sr] at q0 q1
      omega
    · have q0 : c = p1 (i, j, (0 : Fin 7)) ∨ c = p2 (i, j, (0 : Fin 7)) := v0
      have q0' : c = (i, j, 4) ∨ c = (i, j, 5) := q0
      rcases hκ' with rfl | rfl
      · have q5 : c = p1 (i, j, (5 : Fin 7)) ∨ c = p2 (i, j, (5 : Fin 7)) := hv (i, j, 5) (by simp [p1, p2, s1, s2])
        have q5' : c = (i, j, 2) ∨ c = (i, j, 4) := q5
        rcases q0' with h | h
        · rw [h]
        · exfalso; rw [h] at q5'; simp at q5'
      · have q5 : c = p1 (i, j, (3 : Fin 7)) ∨ c = p2 (i, j, (3 : Fin 7)) := hv (i, j, 3) (by simp [p1, p2, s1, s2])
        have q5' : c = (i, j, 0) ∨ c = (i, j, 5) := q5
        rcases q0' with h | h
        · exfalso; rw [h] at q5'; simp at q5'
        · rw [h]
    · exact v0.elim

/-! ## 6. The gadget has one real solution -/
theorem tabD : ∀ m : Fin 7, ∀ κ : Fin 6, (κ : ℕ) < 4 → (κ = s1 m ∨ κ = s2 m) → Pz κ ((sk m : ℕ) - 2) (sr m) ≠ Pz κ ((sk m : ℕ) - 1) (sr m) := by decide +kernel

/-- the form of a point (x0 + u, row r) in the local coordinates of the copy -/
theorem T_loc (q : Fin 5 → ℝ) (i : Fin a) (j : Fin b) (m : Fin 7) (y : ℝ) :
    T (spt y (pk (i, j, m))) (pt (pr (i, j, m) : ℝ)) q =
      q 2 * ((2 * ((sk m : ℕ) - 2) + 1) * (y - (12 + 17 * (i : ℕ))) - ((sk m : ℕ) - 2) * ((sk m : ℕ) - 1)) + (q 1 + 2 * q 2 * (12 + 17 * (i : ℕ))) * (y - (12 + 17 * (i : ℕ))) +
        (sr m : ℝ) ^ 2 * q 4 + sr m * (q 3 + 2 * q 4 * (6 + 14 * (j : ℕ))) +
        (q 0 + q 1 * (12 + 17 * (i : ℕ)) + q 2 * (12 + 17 * (i : ℕ)) ^ 2 + q 3 * (6 + 14 * (j : ℕ)) + q 4 * (6 + 14 * (j : ℕ)) ^ 2) := by
  simp only [T, spt, pt, pk, pr]; push_cast; ring

theorem gad_rig (y : Gs a b → ℝ) (e : Gi a b → Fin 5 → ℝ) (hy : ∀ s, (pk s : ℝ) < y s ∧ y s < pk s + 1) (hK : ∀ g, KY g → ∃ l : ℝ, 0 < l ∧ e g = l • (gad a b g).vec)
    (h0 : ∀ s, T (spt (y s) (pk s)) (pt (pr s : ℝ)) (e (p1 s)) = 0 ∧ T (spt (y s) (pk s)) (pt (pr s : ℝ)) (e (p2 s)) = 0)
    (hpos : ∀ g, ∀ t z : ℕ, t ≤ 17 * a + 1 → z ≤ 14 * b + 1 → (∀ g', 0 ≤ (gad a b g').F t z) → (gad a b g).F t z ≠ 0 → 0 < T (pt (t : ℝ)) (pt (z : ℝ)) (e g)) :
    ∀ g, ¬ KY g → ∃ l : ℝ, 0 < l ∧ e g = l • (gad a b g).vec := by
  rintro ⟨i, j, κ⟩ hκ
  have hi := i.isLt
  have hj := j.isLt
  -- the constant points
  have fix : ∀ (m : Fin 7) (κ' : Fin 6), (κ' : ℕ) < 4 → (κ' = s1 m ∨ κ' = s2 m) → y (i, j, m) = pk (i, j, m) + (sn m : ℝ) / 20 := by
    intro m κ' h4 hs
    obtain ⟨l, lp, hl⟩ := hK (i, j, κ') h4
    have z : T (spt (y (i, j, m)) (pk (i, j, m))) (pt (pr (i, j, m) : ℝ)) (e (i, j, κ')) = 0 := by
      rcases hs with rfl | rfl
      · exact (h0 (i, j, m)).1
      · exact (h0 (i, j, m)).2
    have z' : T (spt (y (i, j, m)) (pk (i, j, m))) (pt (pr (i, j, m) : ℝ)) (gad a b (i, j, κ')).vec = 0 := by
      have : l * T (spt (y (i, j, m)) (pk (i, j, m))) (pt (pr (i, j, m) : ℝ)) (gad a b (i, j, κ')).vec = 0 := by
        rw [← z, hl]; simp only [T, Pi.smul_apply, smul_eq_mul]; ring
      exact (mul_eq_zero.1 this).resolve_left lp.ne'
    obtain ⟨F0, F1⟩ := ends i j m κ'
    rw [T_spt, F0, F1] at z'
    have t := (tabS m κ').2.2 hs
    have t' : (20 - (sn m : ℝ)) * ((Pz κ' ((sk m : ℕ) - 2) (sr m) : ℤ) : ℝ) + sn m * ((Pz κ' ((sk m : ℕ) - 1) (sr m) : ℤ) : ℝ) = 0 := by exact_mod_cast t
    have d : ((Pz κ' ((sk m : ℕ) - 1) (sr m) : ℤ) : ℝ) - ((Pz κ' ((sk m : ℕ) - 2) (sr m) : ℤ) : ℝ) ≠ 0 := by
      intro h
      apply tabD m κ' h4 hs
      have h' : ((Pz κ' ((sk m : ℕ) - 2) (sr m) : ℤ) : ℝ) = ((Pz κ' ((sk m : ℕ) - 1) (sr m) : ℤ) : ℝ) := by linarith
      exact_mod_cast h'
    have k : (((Pz κ' ((sk m : ℕ) - 1) (sr m) : ℤ) : ℝ) - ((Pz κ' ((sk m : ℕ) - 2) (sr m) : ℤ) : ℝ)) * (y (i, j, m) - (pk (i, j, m) + (sn m : ℝ) / 20)) = 0 := by
      linear_combination z' - t' / 20
    linarith [(mul_eq_zero.1 k).resolve_left d]
  have f3 := fix 3 0 (by decide) (Or.inl rfl)
  have f4 := fix 4 1 (by decide) (Or.inl rfl)
  have f5 := fix 5 2 (by decide) (Or.inl rfl)
  have f6 := fix 6 3 (by decide) (Or.inl rfl)
  -- the ten equations
  obtain ⟨E0, E0'⟩ := h0 (i, j, 0)
  obtain ⟨E1, E1'⟩ := h0 (i, j, 1)
  obtain ⟨E2, E2'⟩ := h0 (i, j, 2)
  have E3' := (h0 (i, j, 3)).2
  have E4' := (h0 (i, j, 4)).2
  have E5 := (h0 (i, j, 5)).2
  have E6 := (h0 (i, j, 6)).2
  have n0 := hy (i, j, 0)
  have n2 := (hy (i, j, 2)).2
  rw [T_loc] at E0 E0' E1 E1' E2 E2' E3' E4' E5 E6
  rw [f3] at E3'
  rw [f4] at E4'
  rw [f5] at E5
  rw [f6] at E6
  -- the signs at the cells (-3,1), (4,1)
  have cell : ∀ u : ℤ, (u = -3 ∨ u = 4) → ∀ κ' : Fin 6, Pz κ' u 1 ≠ 0 → 0 < T (pt ((12 + 17 * (i : ℕ) : ℝ) + u)) (pt ((6 + 14 * (j : ℕ) : ℝ) + 1)) (e (i, j, κ')) := by
    intro u hu κ' hne
    have ht : ((12 + 17 * (i : ℕ) + u).toNat : ℤ) = 12 + 17 * (i : ℕ) + u := Int.toNat_of_nonneg (by omega)
    have hz : ((7 + 14 * (j : ℕ) : ℕ) : ℤ) = 6 + 14 * (j : ℕ) + 1 := by push_cast; ring
    have := hpos (i, j, κ') (12 + 17 * (i : ℕ) + u).toNat (7 + 14 * (j : ℕ)) (by omega) (by omega) (by
      rintro ⟨i', j', κ''⟩
      by_cases q : i' = i ∧ j' = j
      · obtain ⟨rfl, rfl⟩ := q
        rw [gad_int (i', j', κ'') u 1 ht hz]
        rcases hu with rfl | rfl
        · exact_mod_cast (tabC.1 κ'').1
        · exact_mod_cast (tabC.1 κ'').2
      · exact (far (i', j', κ'') i j q (by omega) (by omega) (by omega) (by omega)).le) (by
      rw [gad_int (i, j, κ') u 1 ht hz]; exact_mod_cast hne)
    have e1 : (((12 + 17 * (i : ℕ) + u).toNat : ℕ) : ℝ) = (12 + 17 * (i : ℕ) : ℝ) + u := by exact_mod_cast ht
    have e2 : ((7 + 14 * (j : ℕ) : ℕ) : ℝ) = (6 + 14 * (j : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e1, e2] at this
    exact this
  have S1 := cell (-3) (Or.inl rfl) 4 tabC.2.1
  have S2 := cell 4 (Or.inr rfl) 4 tabC.2.2.1
  have S3 := cell 4 (Or.inr rfl) 5 tabC.2.2.2
  obtain ⟨x0, hx0⟩ : ∃ x0 : ℝ, x0 = 12 + 17 * (i : ℕ) := ⟨_, rfl⟩
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℝ, z0 = 6 + 14 * (j : ℕ) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = e (i, j, 4) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = e (i, j, 5) := ⟨_, rfl⟩
  have pk0 : (pk (i, j, (0 : Fin 7)) : ℝ) = x0 := by rw [hx0]; simp [pk, sk]; ring
  have pk2 : (pk (i, j, (2 : Fin 7)) : ℝ) = x0 + 1 := by rw [hx0]; simp [pk, sk]; ring
  have pk3 : (pk (i, j, (3 : Fin 7)) : ℝ) = x0 - 2 := by rw [hx0]; simp [pk, sk]; ring
  have pk4 : (pk (i, j, (4 : Fin 7)) : ℝ) = x0 - 1 := by rw [hx0]; simp [pk, sk]; ring
  have pk5 : (pk (i, j, (5 : Fin 7)) : ℝ) = x0 + 1 := by rw [hx0]; simp [pk, sk]; ring
  have pk6 : (pk (i, j, (6 : Fin 7)) : ℝ) = x0 - 2 := by rw [hx0]; simp [pk, sk]; ring
  rw [pk0] at n0
  rw [pk2] at n2
  rw [pk3] at E3'
  rw [pk4] at E4'
  rw [pk5] at E5
  rw [pk6] at E6
  simp only [p1, p2, s1, s2, sk, sr, sn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hx0, ← hz0, ← hp, ← hw] at E0 E0' E1 E1' E2 E2' E3' E4' E5 E6 S1 S2 S3
  push_cast at E0 E0' E1 E1' E2 E2' E3' E4' E5 E6 S1 S2 S3
  simp only [T, pt] at S1 S2 S3
  obtain ⟨-, ⟨l, lp, a1, a2, a3, a4, a5⟩, ⟨l', lp', b1, b2, b3, b4, b5⟩⟩ := gadget (x := y (i, j, 0) - x0) (y := y (i, j, 1) - x0) (z := y (i, j, 2) - x0)
    (A := p 2) (P := p 1 + 2 * p 2 * x0) (B := p 4) (Q := p 3 + 2 * p 4 * z0) (S := p 0 + p 1 * x0 + p 2 * x0 ^ 2 + p 3 * z0 + p 4 * z0 ^ 2)
    (A' := w 2) (P' := w 1 + 2 * w 2 * x0) (B' := w 4) (Q' := w 3 + 2 * w 4 * z0) (S' := w 0 + w 1 * x0 + w 2 * x0 ^ 2 + w 3 * z0 + w 4 * z0 ^ 2)
    (by linarith [n0.1]) (by linarith [n0.2]) (by linarith)
    (by linear_combination E0) (by linear_combination E1) (by linear_combination E2) (by linear_combination E5) (by linear_combination E6)
    (by linarith) (by linarith) (by linear_combination E0') (by linear_combination E1') (by linear_combination E2') (by linear_combination E3') (by linear_combination E4') (by linarith)
  rcases kind45 hκ with rfl | rfl
  · refine ⟨l, lp, ?_⟩
    rw [← hp]
    unfold gad
    rw [mk_vec]
    simp only [← hx0, ← hz0]
    ext c
    fin_cases c
    · show p 0 = l * (((12 : ℤ) : ℝ) - ((-240 : ℤ) : ℝ) * x0 + ((120 : ℤ) : ℝ) * x0 ^ 2 - ((-1141 : ℤ) : ℝ) * z0 + ((289 : ℤ) : ℝ) * z0 ^ 2)
      push_cast; linear_combination a5 - x0 * a2 + x0 ^ 2 * a1 - z0 * a4 + z0 ^ 2 * a3
    · show p 1 = l * (((-240 : ℤ) : ℝ) - 2 * ((120 : ℤ) : ℝ) * x0)
      push_cast; linear_combination a2 - 2 * x0 * a1
    · show p 2 = l * ((120 : ℤ) : ℝ)
      push_cast; linear_combination a1
    · show p 3 = l * (((-1141 : ℤ) : ℝ) - 2 * ((289 : ℤ) : ℝ) * z0)
      push_cast; linear_combination a4 - 2 * z0 * a3
    · show p 4 = l * ((289 : ℤ) : ℝ)
      push_cast; linear_combination a3
  · refine ⟨l', lp', ?_⟩
    rw [← hw]
    unfold gad
    rw [mk_vec]
    simp only [← hx0, ← hz0]
    ext c
    fin_cases c
    · show w 0 = l' * (((-4 : ℤ) : ℝ) - ((0 : ℤ) : ℝ) * x0 + ((40 : ℤ) : ℝ) * x0 ^ 2 - ((-105 : ℤ) : ℝ) * z0 + ((21 : ℤ) : ℝ) * z0 ^ 2)
      push_cast; linear_combination b5 - x0 * b2 + x0 ^ 2 * b1 - z0 * b4 + z0 ^ 2 * b3
    · show w 1 = l' * (((0 : ℤ) : ℝ) - 2 * ((40 : ℤ) : ℝ) * x0)
      push_cast; linear_combination b2 - 2 * x0 * b1
    · show w 2 = l' * ((40 : ℤ) : ℝ)
      push_cast; linear_combination b1
    · show w 3 = l' * (((-105 : ℤ) : ℝ) - 2 * ((21 : ℤ) : ℝ) * z0)
      push_cast; linear_combination b4 - 2 * z0 * b3
    · show w 4 = l' * ((21 : ℤ) : ℝ)
      push_cast; linear_combination b3

end

/-! ## 7. The end theorem -/
/-- THE POLYTOPE P(a,b): the host on the grid 0..17a+101, 0..14b+101 with a*b acnode gadgets. Its vertices are points of R^4, named by `Vtx`. -/
noncomputable def acn (a b : ℕ) : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅ → Fin 4 → ℝ := pol (17 * a + 1) (14 * b + 1) ∅ (gad a b)

/-- P(a,b) is a 4-polytope and is projectively unique: for EVERY polytope w and every isomorphism of the face lattices a projective map induces it. -/
theorem acnode_family (a b : ℕ) : PU6.IsPolytope (acn a b) ∧ PU6.ProjectivelyUnique (acn a b) :=
  ⟨poly (gad_sys a b) (gad_spc a b), projUnique (gad_sys a b) (gad_spc a b) gad_rig⟩

end PT4.Acn
