/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwentyOne.Normal
public import Library.TwentyOne.Elim1
public import Library.TwentyOne.Elim2
public import Library.TwentyOne.Elim3
public import Library.TwentyOne.Elim4

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file shows that four polynomial equations have at most one solution in a cell. This is the last step of the proof that a certain polytope with 21 vertices is projectively unique.

Objects. x, P, Y, u are real numbers. The cell is the open set Cell: 1 < x < u, P > 0, Y > u - 1, x u + P < x + u. Z_0, Z_1, Z_2, Z_3 are four polynomials in x, P, Y, u with integer coefficients; they come from the incidences of the polytope. F is a list of 16 polynomials and Q is a list of 165 polynomials. The first four elements of Q are Z_0, ..., Z_3 (same0 to same3).

facs. In the cell 0 < P < x, because x u + P < x + u gives P < x - u(x - 1) < x. Hence the first 15 factors
x u - x - u, u, x - u, u - 1, P, x, x - Y - 1, x u - x + P - u, x - P + u, Y - u + 1, P - u, x - 1, x - P, x + u, Y
are not 0. For example, x u - x + P - u < 0 is the last inequality of the cell, x - Y - 1 < 0 follows from Y > u - 1 > x - 1, and P < x < u gives P - u < 0. The last factor (Fq) is a long polynomial of degree at most 4. It is equal to a sum of products with positive coefficients of the quantities x, u, P, Y, x-1, u-x, x-P, Y-u+1, u-P, u^2 - xP, u-1, which are all positive in the cell (q4pos). So it is positive (ev_Fq).

elim. For each j from 4 to 164 there is a certificate: an integer k_j != 0, a list of factors from F, and polynomials c_i with
k_j (product of the factors) Q_j = sum over i < j of c_i Q_i.
The identities are checked by exact integer arithmetic in 43 blocks. If Q_i = 0 at the point for all i < j, then the right side is 0. The factors are not 0 at the point by facs. So Q_j = 0 at the point. By induction all 165 polynomials are 0.

one_state. Four of the polynomials Q_j (the numbers 145, 146, 162, 164) are simple. They give (rels)
P = x u^2 - u^3 - x u + x + u,
x u Y = x P u - x^2 + x P - P u + u^2 - P,
q(u) x = -u^6 + 2 u^5 + u^4 - 2 u^3 - 2 u^2 + u with q(u) = 2 u^5 - 4 u^3 - 2 u^2 + 4 u - 1,
w(u) = 3 u^10 - 9 u^8 - 12 u^7 + 16 u^6 + 23 u^5 - 5 u^4 - 21 u^3 - u^2 + 6 u - 1 = 0.
1. u < 61/50 (root_small). On [61/50, 5/4] the polynomial w is positive: its expansion in the products (u - 61/50)^i (5/4 - u)^(10-i) has positive coefficients (w_mid). If u > 5/4, then the third equation gives q(u)(u - x) > 0, thus q(u) > 0, and q(u)(x - 1) < 0. This contradicts x > 1. Both signs are visible in the expansion in t = u - 5/4.
2. On [1, 61/50] the polynomial w is strictly increasing, because the expansion of its derivative in the products (u - 1)^i (61/50 - u)^(9-i) has positive coefficients (w_mono). So w has at most one zero there, and u is determined.
3. q(u) < 0 for 1 < u < 61/50, by the same kind of expansion (q1_neg). So the third equation determines x. The first equation determines P. Since x u > 0, the second equation determines Y.

=== STATEMENTS
* facs : Let x, P, Y, u be real numbers in the cell (1 < x, x < u, 0 < P, u - 1 < Y, x u + P < x + u). Then each of the 16 polynomials in the list F has a value different from 0 at (x, P, Y, u). (The polynomials are evaluated with two more variables that are set to 0.)
  Reader verdict: FAITHFUL
* elim : Let x, P, Y, u be real numbers in the cell. If the four polynomials Z_0, Z_1, Z_2, Z_3 are 0 at (x, P, Y, u), then each of the first 165 polynomials of the list Q is 0 at (x, P, Y, u).
  Reader verdict: FAITHFUL
* one_state : Let (x, P, Y, u) and (x', P', Y', u') be two points of the cell at which the four polynomials Z_0, Z_1, Z_2, Z_3 are 0. Then x = x', P = P', Y = Y' and u = u'. The statement gives uniqueness only; it does not say that such a point exists.
  Reader verdict: FAITHFUL
-/

namespace PT4
namespace T21
open H
namespace El
set_option maxRecDepth 1000000
theorem same0 : eqb (Q.getD 0 (c 0)) Cc.Z0 = true := by decide +kernel
theorem same1 : eqb (Q.getD 1 (c 0)) Cc.Z1 = true := by decide +kernel
theorem same2 : eqb (Q.getD 2 (c 0)) Cc.Z2 = true := by decide +kernel
theorem same3 : eqb (Q.getD 3 (c 0)) Cc.Z3 = true := by decide +kernel
def RP : H := H% ". . . . 0 . 1 . 0 -1 0 -1 . . . . 1 . -1 1 0 0 0"
theorem isRP : eqb (Q.getD 145 (c 0)) RP = true := by decide +kernel
def RY : H := H% ". . . . 0 . 0 -1 0 . . . 1 1 0 0 . . . 0 . . 0 1 0 . . . -1 -1 0 0 1"
theorem isRY : eqb (Q.getD 146 (c 0)) RY = true := by decide +kernel
def RX : H := H% ". . . . 0 . -1 . 2 . 2 . -1 . -2 1 0 0 . . . . -1 . 4 . -2 . -4 . 0 2 0 0 0"
theorem isRX : eqb (Q.getD 162 (c 0)) RX = true := by decide +kernel
def RU : H := H% ". . . . -1 . 6 . -1 . -21 . -5 . 23 . 16 . -12 . -9 . 0 3 0 0 0"
theorem isRU : eqb (Q.getD 164 (c 0)) RU = true := by decide +kernel
def Fq : H := H% ". . . . 31552537981461728818455 . 0 . 774121063856150596309505 . 0 25569182487699444378522 . . -76756137998342584360413 . 350759016698029814479423 . -230268413995027753081239 349194269324060944118324 . . 70087259163088434988757 . \
468864135687564681270092 -197405315036600090136147 . . 300347675417659891057412 632232956739861318129446 86409553003022798300607 . . . 0 . 0 . 0 -12948632635680935090130 . . 0 . 0 -817314393977155079273733 . . \
377268761483640053001469 -990277706587937580880778 -6943249103520603761162 . . . 0 . 0 -37861649556055527865176 . . 0 817314393977155079273733 363605308706040865881570 . . . -86863766003958516434455 -7716741473173152039985 \
-272438131325718359757911 554511411466691786944 . . . . -63105075962923457636910 . 250558984532840376243662 . -1483573952246107527908126 -25569182487699444378522 . . 0 -240981205406004122796368 . 271462865290244501756607 \
523243164774613288206702 . . 0 . 0 -727210617412081731763140 . . . 291488197300549830648219 162304355575385484094005 0 195243533569906812989994 . . . . 63886625714558561173897 . -630454319998068081909092 741786976123053763954063 . \
. 0 120490602703002061398184 363605308706040865881570 . . . -291488197300549830648219 -111165990599986595336961 0 -220812716057606257368516 . . . . 97162732433516610216073 360805551028262720859707 0 65081177856635604329998 0"
theorem isFq : eqb (F.getD 15 (c 0)) Fq = true := by decide +kernel
theorem lenF : F.length = 16 := by decide +kernel

theorem q4pos {x u P Y a b c d e m w : ℝ} (hx : 0 < x) (hu : 0 < u) (hP : 0 < P) (hY : 0 < Y) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hm : 0 < m) (hw : 0 < w) : 0 < 315227159999034040954546 * x * u * a * a + 741786976123053763954063 * u * u * a * a + 120490602703002061398184 * u * a * a * Y + 45578391029228679905161 * u * c * c * c + 197405315036600090136147 * u * d * Y * Y + 31552537981461728818455 * a * a + 76756137998342584360413 * w * w * w * Y + 32334087733096832355442 * b * b + 25569182487699444378522 * b * e * m + 341546079814053026122702 * b * Y * Y + 473977790916844896435238 * b * Y * Y * Y + 12620549852018509288392 * e * e * e * P + 272438131325718359757911 * e * e * e * Y + 97162732433516610216073 * c * c * c + 65081177856635604329998 * c * c * c * P + 363605308706040865881570 * c * c * Y * Y + 613008945104297527879309 * c * Y * Y + 997220955691458184641940 * c * Y * Y * Y + 990277706587937580880778 * d * P * Y * Y + 70087259163088434988757 * d * Y * Y + 39150149213583668441939 * d * Y * Y * Y + 10298966429558093781618 * P * P * P + 78256239120120805405334 * P * P * P * P + 191110267040987787626716 * Y * Y * Y + 47259403789439129858668 * Y * Y * Y * Y := by
  positivity

section
variable {x P Y u : ℝ}
theorem ev_Fq (Z : Cell x P Y u) : ev (rr x P Y u 0 0) Fq ≠ 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Z
  have h6 : 0 < u * (x - 1) := mul_pos (by linarith) (by linarith)
  have h7 : P < x := by linarith
  have h := q4pos (x := x) (u := u) (P := P) (Y := Y) (a := x - 1) (b := -x + u) (c := x - P) (d := Y - u + 1) (e := -P + u) (m := -x * P + u ^ 2) (w := u - 1)
    (by linarith) (by linarith) h3 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by nlinarith) (by linarith)
  refine ne_of_gt (lt_of_lt_of_eq h ?_)
  simp only [Fq, ev, rr]; push_cast; ring

theorem facs (Z : Cell x P Y u) : ∀ i < F.length, ev (rr x P Y u 0 0) (F.getD i (c 0)) ≠ 0 := by
  have hq := ev_Fq Z
  obtain ⟨h1, h2, h3, h4, h5⟩ := Z
  have h6 : 0 < u * (x - 1) := mul_pos (by linarith) (by linarith)
  have h7 : P < x := by linarith
  intro i hi
  rw [lenF] at hi
  interval_cases i
  · have h : x*u - x - u ≠ 0 := by intro h; nlinarith
    convert h using 1; simp [F, ev, rr]; try ring
  · have h : u ≠ 0 := by intro h; linarith
    convert h using 1; simp [F, ev, rr]; try ring
  · have h : x - u ≠ 0 := by intro h; linarith
    convert h using 1; simp [F, ev, rr]; try ring
  · have h : u - 1 ≠ 0 := by intro h; linarith
    convert h using 1; simp [F, ev, rr]; try ring
  · have h : P ≠ 0 := by intro h; linarith
    convert h using 1; simp [F, ev, rr]; try ring
  · have h : x ≠ 0 := by intro h; linarith
    convert h using 1; simp [F, ev, rr]; try ring
  · have h : x - Y - 1 ≠ 0 := by intro h; linarith
    convert h using 1; simp [F, ev, rr]; try ring
  · have h : x*u - x + P - u ≠ 0 := by intro h; nlinarith
    convert h using 1; simp [F, ev, rr]; try ring
  · have h : x - P + u ≠ 0 := by intro h; linarith
    convert h using 1; simp [F, ev, rr]; try ring
  · have h : Y - u + 1 ≠ 0 := by intro h; linarith
    convert h using 1; simp [F, ev, rr]; try ring
  · have h : P - u ≠ 0 := by intro h; linarith
    convert h using 1; simp [F, ev, rr]; try ring
  · have h : x - 1 ≠ 0 := by intro h; linarith
    convert h using 1; simp [F, ev, rr]; try ring
  · have h : x - P ≠ 0 := by intro h; linarith
    convert h using 1; simp [F, ev, rr]; try ring
  · have h : x + u ≠ 0 := by intro h; linarith
    convert h using 1; simp [F, ev, rr]; try ring
  · have h : Y ≠ 0 := by intro h; linarith
    convert h using 1; simp [F, ev, rr]; try ring
  · rw [ev_eqb isFq]; exact hq

/-- the elimination -/
theorem elim (Z : Cell x P Y u) (e0 : ev (rr x P Y u 0 0) Cc.Z0 = 0) (e1 : ev (rr x P Y u 0 0) Cc.Z1 = 0) (e2 : ev (rr x P Y u 0 0) Cc.Z2 = 0) (e3 : ev (rr x P Y u 0 0) Cc.Z3 = 0) :
    ∀ j < 165, ev (rr x P Y u 0 0) (Q.getD j (c 0)) = 0 := by
  have hF := facs Z
  have s0 : ∀ j < 4, ev (rr x P Y u 0 0) (Q.getD j (c 0)) = 0 := by
    intro j hj
    interval_cases j
    · rw [ev_eqb same0]; exact e0
    · rw [ev_eqb same1]; exact e1
    · rw [ev_eqb same2]; exact e2
    · rw [ev_eqb same3]; exact e3
  have s1 := chkR_sound hF C0 _ s0 c0
  have s2 := chkR_sound hF C1 _ s1 c1
  have s3 := chkR_sound hF C2 _ s2 c2
  have s4 := chkR_sound hF C3 _ s3 c3
  have s5 := chkR_sound hF C4 _ s4 c4
  have s6 := chkR_sound hF C5 _ s5 c5
  have s7 := chkR_sound hF C6 _ s6 c6
  have s8 := chkR_sound hF C7 _ s7 c7
  have s9 := chkR_sound hF C8 _ s8 c8
  have s10 := chkR_sound hF C9 _ s9 c9
  have s11 := chkR_sound hF C10 _ s10 c10
  have s12 := chkR_sound hF C11 _ s11 c11
  have s13 := chkR_sound hF C12 _ s12 c12
  have s14 := chkR_sound hF C13 _ s13 c13
  have s15 := chkR_sound hF C14 _ s14 c14
  have s16 := chkR_sound hF C15 _ s15 c15
  have s17 := chkR_sound hF C16 _ s16 c16
  have s18 := chkR_sound hF C17 _ s17 c17
  have s19 := chkR_sound hF C18 _ s18 c18
  have s20 := chkR_sound hF C19 _ s19 c19
  have s21 := chkR_sound hF C20 _ s20 c20
  have s22 := chkR_sound hF C21 _ s21 c21
  have s23 := chkR_sound hF C22 _ s22 c22
  have s24 := chkR_sound hF C23 _ s23 c23
  have s25 := chkR_sound hF C24 _ s24 c24
  have s26 := chkR_sound hF C25 _ s25 c25
  have s27 := chkR_sound hF C26 _ s26 c26
  have s28 := chkR_sound hF C27 _ s27 c27
  have s29 := chkR_sound hF C28 _ s28 c28
  have s30 := chkR_sound hF C29 _ s29 c29
  have s31 := chkR_sound hF C30 _ s30 c30
  have s32 := chkR_sound hF C31 _ s31 c31
  have s33 := chkR_sound hF C32 _ s32 c32
  have s34 := chkR_sound hF C33 _ s33 c33
  have s35 := chkR_sound hF C34 _ s34 c34
  have s36 := chkR_sound hF C35 _ s35 c35
  have s37 := chkR_sound hF C36 _ s36 c36
  have s38 := chkR_sound hF C37 _ s37 c37
  have s39 := chkR_sound hF C38 _ s38 c38
  have s40 := chkR_sound hF C39 _ s39 c39
  have s41 := chkR_sound hF C40 _ s40 c40
  have s42 := chkR_sound hF C41 _ s41 c41
  have s43 := chkR_sound hF C42 _ s42 c42
  exact s43

/-- the state as equations of real numbers -/
theorem rels (Z : Cell x P Y u) (e0 : ev (rr x P Y u 0 0) Cc.Z0 = 0) (e1 : ev (rr x P Y u 0 0) Cc.Z1 = 0) (e2 : ev (rr x P Y u 0 0) Cc.Z2 = 0) (e3 : ev (rr x P Y u 0 0) Cc.Z3 = 0) :
    P = x * u ^ 2 - u ^ 3 - x * u + x + u ∧ x * u * Y = x * P * u - x ^ 2 + x * P - P * u + u ^ 2 - P ∧
    (2 * u^5 - 4 * u^3 - 2 * u^2 + 4 * u - 1) * x = -u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u ∧ 3 * u^10 - 9 * u^8 - 12 * u^7 + 16 * u^6 + 23 * u^5 - 5 * u^4 - 21 * u^3 - 1 * u^2 + 6 * u - 1 = 0 := by
  have h := elim Z e0 e1 e2 e3
  have a1 := h 145 (by norm_num)
  have a2 := h 146 (by norm_num)
  have a3 := h 162 (by norm_num)
  have a4 := h 164 (by norm_num)
  rw [ev_eqb isRP] at a1
  rw [ev_eqb isRY] at a2
  rw [ev_eqb isRX] at a3
  rw [ev_eqb isRU] at a4
  simp only [RP, RY, RX, RU, ev, rr] at a1 a2 a3 a4
  push_cast at a1 a2 a3 a4
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -a1
  · linear_combination a2
  · linear_combination a3
  · linear_combination a4
end

/-- the polynomial of degree 10 -/
noncomputable def w (u : ℝ) : ℝ := 3 * u^10 - 9 * u^8 - 12 * u^7 + 16 * u^6 + 23 * u^5 - 5 * u^4 - 21 * u^3 - 1 * u^2 + 6 * u - 1

theorem w_mid {u : ℝ} (h1 : 61/50 ≤ u) (h2 : u ≤ 5/4) : 0 < w u := by
  have a : 0 ≤ u - 61/50 := by linarith
  have b : 0 ≤ 5/4 - u := by linarith
  have e : w u = (1326966969165110272/59049) * (u - 61/50)^0 * (5/4 - u)^10 + (15401678853754240000/59049) * (u - 61/50)^1 * (5/4 - u)^9 + (8540351540908640000/6561) * (u - 61/50)^2 * (5/4 - u)^8 + (73257185949808000000/19683) * (u - 61/50)^3 * (5/4 - u)^7 + (133781202791050000000/19683) * (u - 61/50)^4 * (5/4 - u)^6 + (54553602546250000000/6561) * (u - 61/50)^5 * (5/4 - u)^5 + (136096527695312500000/19683) * (u - 61/50)^6 * (5/4 - u)^4 + (76011312109375000000/19683) * (u - 61/50)^7 * (5/4 - u)^3 + (9090607299804687500/6561) * (u - 61/50)^8 * (5/4 - u)^2 + (16995956420898437500/59049) * (u - 61/50)^9 * (5/4 - u)^1 + (1546764373779296875/59049) * (u - 61/50)^10 * (5/4 - u)^0 := by unfold w; ring
  rcases eq_or_lt_of_le a with h | h
  · rw [e, ← h, show (5/4 - u : ℝ) = 3/100 by linarith]; norm_num
  · rw [e]; positivity

theorem w_mono {u v : ℝ} (h1 : 1 ≤ u) (h2 : u < v) (h3 : v ≤ 61/50) : w u < w v := by
  have hd : ∀ t : ℝ, HasDerivAt w (30 * t^9 - 72 * t^7 - 84 * t^6 + 96 * t^5 + 115 * t^4 - 20 * t^3 - 63 * t^2 - 2 * t + 6) t := by
    intro t
    have h := fun n : ℕ => hasDerivAt_pow n t
    have := (((((((((h 10).const_mul 3).sub ((h 8).const_mul 9)).sub ((h 7).const_mul 12)).add ((h 6).const_mul 16)).add ((h 5).const_mul 23)).sub ((h 4).const_mul 5)).sub
      ((h 3).const_mul 21)).sub (h 2)).add ((h 1).const_mul 6) |>.sub_const 1
    convert this using 1
    · funext s; simp only [w, Pi.add_apply, Pi.sub_apply]; ring
    · norm_num; ring
  have m : StrictMonoOn w (Set.Icc 1 (61/50)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hd u).deriv]
    have a : 0 < u - 1 := by linarith [hu.1]
    have b : 0 < 61/50 - u := by linarith [hu.2]
    have e : 30 * u^9 - 72 * u^7 - 84 * u^6 + 96 * u^5 + 115 * u^4 - 20 * u^3 - 63 * u^2 - 2 * u + 6 = (11718750000000000/2357947691) * (u - 1)^0 * (61/50 - u)^9 + (111484375000000000/2357947691) * (u - 1)^1 * (61/50 - u)^8 + (454402343750000000/2357947691) * (u - 1)^2 * (61/50 - u)^7 + (1037805781250000000/2357947691) * (u - 1)^3 * (61/50 - u)^6 + (1453670279687500000/2357947691) * (u - 1)^4 * (61/50 - u)^5 + (1279875178812500000/2357947691) * (u - 1)^5 * (61/50 - u)^4 + (694009344106500000/2357947691) * (u - 1)^6 * (61/50 - u)^3 + (215203863990420000/2357947691) * (u - 1)^7 * (61/50 - u)^2 + (31956437568733500/2357947691) * (u - 1)^8 * (61/50 - u)^1 + (1388026798244230/2357947691) * (u - 1)^9 * (61/50 - u)^0 := by ring
    rw [e]; positivity
  exact m ⟨h1, by linarith⟩ ⟨by linarith, h3⟩ h2

theorem q1_neg {u : ℝ} (h1 : 1 < u) (h2 : u < 61/50) : 2 * u^5 - 4 * u^3 - 2 * u^2 + 4 * u - 1 < 0 := by
  have a : 0 < u - 1 := by linarith
  have b : 0 < 61/50 - u := by linarith
  have e : -(2 * u^5 - 4 * u^3 - 2 * u^2 + 4 * u - 1) = (312500000/161051) * (u - 1)^0 * (61/50 - u)^5 + (1700000000/161051) * (u - 1)^1 * (61/50 - u)^4 + (3584250000/161051) * (u - 1)^2 * (61/50 - u)^3 + (3624510000/161051) * (u - 1)^3 * (61/50 - u)^2 + (1726449500/161051) * (u - 1)^4 * (61/50 - u)^1 + (298367398/161051) * (u - 1)^5 * (61/50 - u)^0 := by ring
  have : 0 < -(2 * u^5 - 4 * u^3 - 2 * u^2 + 4 * u - 1) := by rw [e]; positivity
  linarith

/-- the root is below 1.22 -/
theorem root_small {x u : ℝ} (h1 : 1 < x) (h2 : x < u) (e : (2 * u^5 - 4 * u^3 - 2 * u^2 + 4 * u - 1) * x = -u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u) (hw : w u = 0) : u < 61/50 := by
  by_contra hn
  push Not at hn
  rcases le_or_gt u (5/4) with h | h
  · exact absurd hw (w_mid hn h).ne'
  · obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ u = t + 5/4 := ⟨u - 5/4, by linarith, by ring⟩
    have g1 : 0 < (t + 5/4) * (3 * (t + 5/4) ^ 5 - 2 * (t + 5/4) ^ 4 - 5 * (t + 5/4) ^ 3 + 6 * (t + 5/4) - 2) := by
      refine mul_pos (by linarith) ?_
      have : 3 * (t + 5/4) ^ 5 - 2 * (t + 5/4) ^ 4 - 5 * (t + 5/4) ^ 3 + 6 * (t + 5/4) - 2 = 3 * t ^ 5 + 67/4 * t ^ 4 + 255/8 * t ^ 3 + 675/32 * t ^ 2 + 911/256 * t + 7/1024 := by ring
      rw [this]; positivity
    have g2 : (2 * (t + 5/4)^5 - 4 * (t + 5/4)^3 - 2 * (t + 5/4)^2 + 4 * (t + 5/4) - 1) * ((t + 5/4) - x) = (t + 5/4) * (3 * (t + 5/4) ^ 5 - 2 * (t + 5/4) ^ 4 - 5 * (t + 5/4) ^ 3 + 6 * (t + 5/4) - 2) := by linear_combination -e
    rw [← g2] at g1
    have g3 := Z.pl g1 (by linarith)
    have g4 := mul_pos g3 (by linarith : 0 < x - 1)
    have g5 : (2 * (t + 5/4)^5 - 4 * (t + 5/4)^3 - 2 * (t + 5/4)^2 + 4 * (t + 5/4) - 1) * (x - 1) = -(t ^ 6 + 15/2 * t ^ 5 + 359/16 * t ^ 4 + 513/16 * t ^ 3 + 5055/256 * t ^ 2 + 2111/512 * t + 889/4096) := by linear_combination e
    rw [g5] at g4
    have : 0 < t ^ 6 + 15/2 * t ^ 5 + 359/16 * t ^ 4 + 513/16 * t ^ 3 + 5055/256 * t ^ 2 + 2111/512 * t + 889/4096 := by positivity
    linarith

/-- **One state**: two points of the cell with the four equations are equal. -/
theorem one_state {x P Y u x' P' Y' u' : ℝ} (Z : Cell x P Y u) (Z' : Cell x' P' Y' u')
    (e0 : ev (rr x P Y u 0 0) Cc.Z0 = 0) (e1 : ev (rr x P Y u 0 0) Cc.Z1 = 0) (e2 : ev (rr x P Y u 0 0) Cc.Z2 = 0) (e3 : ev (rr x P Y u 0 0) Cc.Z3 = 0)
    (e0' : ev (rr x' P' Y' u' 0 0) Cc.Z0 = 0) (e1' : ev (rr x' P' Y' u' 0 0) Cc.Z1 = 0) (e2' : ev (rr x' P' Y' u' 0 0) Cc.Z2 = 0) (e3' : ev (rr x' P' Y' u' 0 0) Cc.Z3 = 0) :
    x = x' ∧ P = P' ∧ Y = Y' ∧ u = u' := by
  obtain ⟨a1, a2, a3, a4⟩ := rels Z e0 e1 e2 e3
  obtain ⟨b1, b2, b3, b4⟩ := rels Z' e0' e1' e2' e3'
  have c1 := root_small Z.x1 Z.xu a3 a4
  have c2 := root_small Z'.x1 Z'.xu b3 b4
  have d1 : 1 < u := lt_trans Z.x1 Z.xu
  have d2 : 1 < u' := lt_trans Z'.x1 Z'.xu
  have hu : u = u' := by
    rcases lt_trichotomy u u' with h | h | h
    · have := w_mono d1.le h c2.le
      rw [show w u = 0 from a4, show w u' = 0 from b4] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := w_mono d2.le h c1.le
      rw [show w u = 0 from a4, show w u' = 0 from b4] at this; exact absurd this (lt_irrefl _)
  subst hu
  have hx : x = x' := mul_left_cancel₀ (q1_neg d1 c1).ne (a3.trans b3.symm)
  subst hx
  have hP : P = P' := a1.trans b1.symm
  subst hP
  have hxu : x * u ≠ 0 := mul_ne_zero (by linarith [Z.x1]) (by linarith)
  exact ⟨rfl, rfl, mul_left_cancel₀ hxu (a2.trans b2.symm), rfl⟩
end El
end T21
end PT4
#print axioms PT4.T21.El.one_state
