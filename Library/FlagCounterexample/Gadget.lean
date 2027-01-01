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
Printed: Lemma 12.3 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", in coordinates.

Objects. A function F(x, z) = A x^2 + P x + B z^2 + Q z + S has at a point (x, l) inside the grid edge from (k, l) to (k+1, l) the edge value A ((2k+1) x - k(k+1)) + P x + B l^2 + Q l + S, the mean of its values at the two cells. The three unknown points are x in the edge from 0 to 1 in the row 0, y in the edge from -2 to -1 in the row 3, z in the edge from 1 to 2 in the row 4. The first function (A, P, B, Q, S) has the edge value 0 at these points, at 19/10 in the row 0 (edge from 1 to 2) and at -9/5 in the row 1 (edge from -2 to -1). The second function (A', P', B', Q', S') has the edge value 0 at the three points, at -7/5 in the row 4 (edge from -2 to -1) and at -1/10 in the row 5 (edge from -1 to 0). Write a = x - 1/10, b = y + 7/4, c = z - 7/5.

condp. From the equations at x and at 19/10 in the row 0: P (x - 19/10) + A (x - 37/10) = 0. The combination 1/2 (row 0) + (row 3) - 1/2 (row 4) - (row 1) removes B, Q and S and gives a second linear equation in P and A. Eliminating P gives A (3a + 90b + 9c - 40ab - 10ac) = 0.

condW. In the same way, from the two equations in the row 4, and from the combination 1/6 (row 0) - 5/3 (row 3) + 5/2 (row 4) - (row 5), one gets two linear equations in P' and A'. Their determinant is D = 7a + 210b + 21c - 5ac + 150bc, up to a constant factor. So A' D = 0 and P' D = 0. If D is not 0, then A' = P' = 0, and the remaining three equations in the rows 0, 3, 4 give B' = Q' = S' = 0. So D = 0 if the second function is not 0.

acnode. Let both equations 3a + 90b + 9c - 40ab - 10ac = 0 and D = 0 hold, with a < 9/34 and c < 3/5. Multiply the first by 21 + 15c and the second by 9 - 4a and subtract. The unknown b cancels, and the result is
(28 - 20c) a^2 - 36ac + (135 - 150a) c^2 = 0.
As c < 3/5, 28 - 20c > 16. As a < 9/34, 135 - 150a > 135 - 1350/34 > 95. So 16a^2 - 36ac + (135 - 1350/34) c^2 <= 0. Here (4a - (9/2)c)^2 = 16a^2 - 36ac + (81/4)c^2, and the rest is a positive multiple of c^2. So c = 0, then a = 0, and the first equation gives b = 0.

gadget. Let 0 < x < 1 and z < 2. The equation P (19/10 - x) = -A (37/10 - x) holds. The two signs at (-3, 1) and (4, 1), minus the equation at -9/5 in the row 1, are (28/5) A - (6/5) P > 0 and (63/5) A + (29/5) P > 0. Multiply by 19/10 - x > 0 and insert P. The first gives A times a positive number > 0, so A > 0. The second gives (63/5)(19/10 - x) - (29/5)(37/10 - x) > 0, that is, a < 9/34. The bound z < 2 gives c < 3/5. By condp and A > 0 the first equation holds. The second function is not 0, because it is positive at (4, 1), so D = 0 by condW. By acnode x = 1/10, y = -7/4, z = 7/5. Now all coefficients follow from the linear equations: (A, P, B, Q, S) = l (120, -240, 289, -1141, 12) with l = A/120 > 0, and (A', P', B', Q', S') = l' (40, 0, 21, -105, -4) with l' = A'/40, and l' > 0 because of the sign at (4, 1).

The other results of the file.
The acnode gadget. Two caps p, W over a rigid integer grid; p has two free parameters, W has one condition too many, and the condition has exactly ONE real solution.
HYPOTHESES. x, y, z are the positions of the three common edge points of p and W: on [0,1] in row 0, on [-2,-1] in row 3, on [1,2] in row 4 (e1, e2, e3 for p; e1', e2', e3' for W). p is 0 at the constant points (19/10, 37/10) in row 0 and (-9/5, 17/5) in row 1 (c3, c4), and positive at the cells (-3,1), (4,1) (s1, s2). W is 0 at the constant points (-7/5, 11/5) in row 4 and (-1/10, 1/10) in row 5 (p1, p2), and positive at the cell (4,1) (s3). CONCLUSION. x = 1/10, y = -7/4, z = 7/5, and p and W are positive multiples of 120 x^2 + 289 z^2 - 240 x - 1141 z + 12 and 40 x^2 + 21 z^2 - 105 z - 4.
Put x = 1/10 + a, y = -7/4 + b, z = 7/5 + c. The linear part (P,A) of p is orthogonal to e1 - C3 and to e1/2 + e2 - e3/2 - C4 (the rows 0, 3, 4, 1 with the weights 1/2, 1, -1/2, -1 kill 1, z, z^2). So these two vectors are parallel: 3a + 90b + 9c = 40ab + 10ac. In the same way W gives, with e3 - P1 and e1/6 - 5 e2/3 + 5 e3/2 - P2:  7a + 210b + 21c = 5ac - 150bc. Elimination of b:  (28 - 20c) a^2 - 36ac + (135 - 150a) c^2 = 0. The signs of p at (-3,1), (4,1) and 0 < x < 1 give A > 0 and a < 9/34; z < 2 gives c < 3/5. Then the quadratic form in (a,c) is positive definite, so a = c = 0, and b = 0. Then the ten linear equations determine p and W up to a factor; the signs s2, s3 make the factors positive.

Notes on the statements. Nothing is assumed "near" the solution: the theorem holds for all real x in (0,1), all real z < 2, all real y and all real coefficients. (That -2 < y < -1 and 1 < z also hold in a realization is not needed.) The two conditions have parallel gradients (1,30,3) at the solution and the second-order form 28a^2 - 36ac + 135c^2 is definite: over C the solution is on a curve, over R it is an isolated point (an acnode of a plane cubic).

=== STATEMENTS
* gadget : Let x, y, z and A, P, B, Q, S, A', P', B', Q', S' be real numbers with 0 < x < 1 and z < 2 (no condition on y, and no lower bound for z), and with the equations Ax + Px + S = 0; A(-3y - 2) + Py + 9B + 3Q + S = 0; A(3z - 2) + Pz + 16B + 4Q + S = 0; (37/10)A + (19/10)P + S = 0; (17/5)A - (9/5)P + B + Q + S = 0; the inequalities 9A - 3P + B + Q + S > 0 and 16A + 4P + B + Q + S > 0; the equations A'x + P'x + S' = 0; A'(-3y - 2) + P'y + 9B' + 3Q' + S' = 0; A'(3z - 2) + P'z + 16B' + 4Q' + S' = 0; (11/5)A' - (7/5)P' + 16B' + 4Q' + S' = 0; (1/10)A' - (1/10)P' + 25B' + 5Q' + S' = 0; and the inequality 16A' + 4P' + B' + Q' + S' > 0. Then x = 1/10, y = -7/4, z = 7/5; there is l > 0 with A = 120l, P = -240l, B = 289l, Q = -1141l, S = 12l; and there is l > 0 with A' = 40l, P' = 0, B' = 21l, Q' = -105l, S' = -4l.
  Reader verdict: FAITHFUL
* acnode : Let x, y, z be real numbers with 0 < x < 1 and z < 2, and let p = (A,P,B,Q,S) and W = (A',P',B',Q',S') be real coefficient vectors of functions A X + P x + B z^2 + Q z + S. Suppose p is 0 at the three points (x, x) in row 0, (y, -3y-2) in row 3, (z, 3z-2) in row 4 and at the points (19/10, 37/10) in row 0 and (-9/5, 17/5) in row 1, and > 0 at the cells (-3,1) and (4,1); and W is 0 at the same three points and at (-7/5, 11/5) in row 4 and (-1/10, 1/10) in row 5, and > 0 at the cell (4,1). Then x = 1/10, y = -7/4, z = 7/5, and p and W are positive multiples of 120 X + 289 z^2 - 240 x - 1141 z + 12 and 40 X + 21 z^2 - 105 z - 4 (gadget). The core (acnode): if 3a + 90b + 9c = 40ab + 10ac and 7a + 210b + 21c = 5ac - 150bc and a < 9/34 and c < 3/5, then a = b = c = 0.
* condp : The condition on the three common edge points that comes from p
* condW : The condition that comes from W
-/

/-! # Flag counterexample: gadget

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Acn

/-- the condition on the three common edge points that comes from p -/
theorem condp {x y z A P B Q S : ℝ} (e1 : A * x + P * x + S = 0) (e2 : A * (-3 * y - 2) + P * y + 9 * B + 3 * Q + S = 0)
    (e3 : A * (3 * z - 2) + P * z + 16 * B + 4 * Q + S = 0) (c3 : A * (37 / 10) + P * (19 / 10) + S = 0)
    (c4 : A * (17 / 5) - P * (9 / 5) + B + Q + S = 0) :
    A * (3 * (x - 1 / 10) + 90 * (y + 7 / 4) + 9 * (z - 7 / 5) - 40 * (x - 1 / 10) * (y + 7 / 4) - 10 * (x - 1 / 10) * (z - 7 / 5)) = 0 := by
  have h3 : P * (x - 19 / 10) + A * (x - 37 / 10) = 0 := by linear_combination e1 - c3
  have h4 : P * (x / 2 + y - z / 2 + 9 / 5) + A * (x / 2 - 3 * y - 2 - (3 * z - 2) / 2 - 17 / 5) = 0 := by
    linear_combination (1 / 2) * e1 + e2 - (1 / 2) * e3 - c4
  linear_combination 10 * ((x - 19 / 10) * h4 - (x / 2 + y - z / 2 + 9 / 5) * h3)

/-- the condition that comes from W -/
theorem condW {x y z A P B Q S : ℝ} (e1 : A * x + P * x + S = 0) (e2 : A * (-3 * y - 2) + P * y + 9 * B + 3 * Q + S = 0)
    (e3 : A * (3 * z - 2) + P * z + 16 * B + 4 * Q + S = 0) (p1 : A * (11 / 5) - P * (7 / 5) + 16 * B + 4 * Q + S = 0)
    (p2 : A * (1 / 10) - P * (1 / 10) + 25 * B + 5 * Q + S = 0) (h0 : ¬(A = 0 ∧ P = 0 ∧ B = 0 ∧ Q = 0 ∧ S = 0)) :
    7 * (x - 1 / 10) + 210 * (y + 7 / 4) + 21 * (z - 7 / 5) - 5 * (x - 1 / 10) * (z - 7 / 5) + 150 * (y + 7 / 4) * (z - 7 / 5) = 0 := by
  have h1 : P * (z + 7 / 5) + A * (3 * z - 21 / 5) = 0 := by linear_combination e3 - p1
  have h2 : P * (x / 6 - 5 / 3 * y + 5 / 2 * z + 1 / 10) + A * (x / 6 - 5 / 3 * (-3 * y - 2) + 5 / 2 * (3 * z - 2) - 1 / 10) = 0 := by
    linear_combination (1 / 6) * e1 - (5 / 3) * e2 + (5 / 2) * e3 - p2
  set D := 7 * (x - 1 / 10) + 210 * (y + 7 / 4) + 21 * (z - 7 / 5) - 5 * (x - 1 / 10) * (z - 7 / 5) + 150 * (y + 7 / 4) * (z - 7 / 5) with hD
  have hA : A * D = 0 := by
    rw [hD]
    linear_combination 15 * ((z + 7 / 5) * h2 - (x / 6 - 5 / 3 * y + 5 / 2 * z + 1 / 10) * h1)
  have hP : P * D = 0 := by
    rw [hD]
    linear_combination 15 * ((x / 6 - 5 / 3 * (-3 * y - 2) + 5 / 2 * (3 * z - 2) - 1 / 10) * h1 - (3 * z - 21 / 5) * h2)
  by_contra hne
  have a0 : A = 0 := (mul_eq_zero.1 hA).resolve_right hne
  have p0 : P = 0 := (mul_eq_zero.1 hP).resolve_right hne
  subst a0 p0
  apply h0
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> linarith

/-- the acnode: the two conditions and the visible signs have only the solution 0 -/
theorem acnode {a b c : ℝ} (hp : 3 * a + 90 * b + 9 * c - 40 * a * b - 10 * a * c = 0)
    (hW : 7 * a + 210 * b + 21 * c - 5 * a * c + 150 * b * c = 0) (ha : a < 9 / 34) (hc : c < 3 / 5) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have F : (28 - 20 * c) * a ^ 2 - 36 * a * c + (135 - 150 * a) * c ^ 2 = 0 := by
    linear_combination ((21 + 15 * c) * hp - (9 - 4 * a) * hW)
  have h1 : 0 ≤ (12 - 20 * c) * a ^ 2 := mul_nonneg (by linarith) (sq_nonneg a)
  have h2 : 0 ≤ (1350 / 34 - 150 * a) * c ^ 2 := mul_nonneg (by linarith) (sq_nonneg c)
  have h3 : 16 * a ^ 2 - 36 * a * c + (135 - 1350 / 34) * c ^ 2 ≤ 0 := by nlinarith
  have h4 : (4 * a - 9 / 2 * c) ^ 2 + (135 - 1350 / 34 - 81 / 4) * c ^ 2 ≤ 0 := by nlinarith
  have c2 : c ^ 2 ≤ 0 := by nlinarith [sq_nonneg (4 * a - 9 / 2 * c)]
  have c0 : c = 0 := by nlinarith [sq_nonneg c, pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm c2 (sq_nonneg c))]
  subst c0
  have a2 : a ^ 2 ≤ 0 := by nlinarith
  have a0 : a = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm a2 (sq_nonneg a))
  subst a0
  exact ⟨rfl, by linarith, rfl⟩

/-- THE GADGET. x, y, z: positions of the three common edge points of p and W on the grid edges [0,1] x {0}, [-2,-1] x {3}, [1,2] x {4}. -/
theorem gadget {x y z A P B Q S A' P' B' Q' S' : ℝ} (x0 : 0 < x) (x1 : x < 1) (z2 : z < 2)
    (e1 : A * x + P * x + S = 0) (e2 : A * (-3 * y - 2) + P * y + 9 * B + 3 * Q + S = 0)
    (e3 : A * (3 * z - 2) + P * z + 16 * B + 4 * Q + S = 0) (c3 : A * (37 / 10) + P * (19 / 10) + S = 0)
    (c4 : A * (17 / 5) - P * (9 / 5) + B + Q + S = 0)
    (s1 : 0 < A * 9 - P * 3 + B + Q + S) (s2 : 0 < A * 16 + P * 4 + B + Q + S)
    (e1' : A' * x + P' * x + S' = 0) (e2' : A' * (-3 * y - 2) + P' * y + 9 * B' + 3 * Q' + S' = 0)
    (e3' : A' * (3 * z - 2) + P' * z + 16 * B' + 4 * Q' + S' = 0) (p1 : A' * (11 / 5) - P' * (7 / 5) + 16 * B' + 4 * Q' + S' = 0)
    (p2 : A' * (1 / 10) - P' * (1 / 10) + 25 * B' + 5 * Q' + S' = 0) (s3 : 0 < A' * 16 + P' * 4 + B' + Q' + S') :
    (x = 1 / 10 ∧ y = -7 / 4 ∧ z = 7 / 5) ∧
    (∃ l : ℝ, 0 < l ∧ A = 120 * l ∧ P = -240 * l ∧ B = 289 * l ∧ Q = -1141 * l ∧ S = 12 * l) ∧
    ∃ l : ℝ, 0 < l ∧ A' = 40 * l ∧ P' = 0 ∧ B' = 21 * l ∧ Q' = -105 * l ∧ S' = -4 * l := by
  have h3 : P * (19 / 10 - x) = -(A * (37 / 10 - x)) := by linear_combination c3 - e1
  have q1 : 0 < A * (28 / 5) - P * (6 / 5) := by linarith
  have q2 : 0 < A * (63 / 5) + P * (29 / 5) := by linarith
  have d : 0 < 19 / 10 - x := by linarith
  have r1 : 0 < A * ((28 / 5) * (19 / 10 - x) + (6 / 5) * (37 / 10 - x)) := by
    have := mul_pos q1 d
    have e : (A * (28 / 5) - P * (6 / 5)) * (19 / 10 - x) = A * ((28 / 5) * (19 / 10 - x) + (6 / 5) * (37 / 10 - x)) := by linear_combination -(6 / 5) * h3
    rwa [e] at this
  have A0 : 0 < A := (mul_pos_iff_of_pos_right (by linarith)).1 r1
  have r2 : 0 < A * ((63 / 5) * (19 / 10 - x) - (29 / 5) * (37 / 10 - x)) := by
    have := mul_pos q2 d
    have e : (A * (63 / 5) + P * (29 / 5)) * (19 / 10 - x) = A * ((63 / 5) * (19 / 10 - x) - (29 / 5) * (37 / 10 - x)) := by linear_combination (29 / 5) * h3
    rwa [e] at this
  have xa : x - 1 / 10 < 9 / 34 := by
    have := (mul_pos_iff_of_pos_left A0).1 r2
    linarith
  have hp := (mul_eq_zero.1 (condp e1 e2 e3 c3 c4)).resolve_left A0.ne'
  have hW := condW e1' e2' e3' p1 p2 (by rintro ⟨h1, h2, h3, h4, h5⟩; rw [h1, h2, h3, h4, h5] at s3; norm_num at s3)
  obtain ⟨ha, hb, hc⟩ := acnode hp hW xa (by linarith)
  have hx : x = 1 / 10 := by linarith
  have hy : y = -7 / 4 := by linarith
  have hz : z = 7 / 5 := by linarith
  subst hx hy hz
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨A / 120, by positivity, by ring, by linarith, by linarith, by linarith, by linarith⟩,
    ⟨A' / 40, ?_, by ring, by linarith, by linarith, by linarith, by linarith⟩⟩
  linarith

end PT4.Acn
