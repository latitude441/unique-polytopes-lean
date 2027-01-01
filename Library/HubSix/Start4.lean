/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.HubSix.Start3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. A combinatorial table says which of the vertices s_0, ..., s_14, A_k, Z_k lie on which of the forms f_0, ..., f_20, L_k, M_k, Om, W, U; it depends on a natural number n >= 6. A realization (Real n x h) is a family of vectors x(v) and h(f) in R^5 with h(f) . x(v) >= 0 for all vertices and forms that are present at the length n, and with equality exactly at the incidences of the table. For vectors u and P, u ~ P means u = c P with a real number c > 0. The hypothesis St1 says that the first stage is done: for real numbers H, D, s one has A_0 ~ (1,0,0,0,0), Z_0 ~ (1,1,0,0,0), A_1 ~ (1,1,0,1,0), Z_1 ~ (1,1,1,1,0), A_2 ~ (1,1,1,1,1), the chain points A_k and Z_k are ~ explicit points PA(k), PZ(k) with T = H + D, the points s_0, s_1, s_2, s_4, ..., s_8 are ~ explicit points pt0, pt1, pt2, pt4, ..., pt8 with polynomial coordinates in H, D, s, and the numbers D, s, H, X = H - 1 - s (D^2 + 1), R = (H + D)^2 - D and two further polynomials are positive. (s_3 is known only up to one more parameter.)

Two steps are used again and again.
Form step (fstep). Let four independent points v1, ..., v4 lie on the form f in the table, let each x(v_i) ~ P_i, and let U be a vector with U . P_i = 0. The vectors that are orthogonal to four independent points form a line, so h(f) is a multiple of U. If a fifth point v0 is not on f, x(v0) ~ P0 and U . P0 > 0, then the factor is positive, because h(f) . x(v0) > 0. So h(f) ~ U.
Point step (vstep). The same with the roles exchanged: if v lies on four independent forms that are all 0 at P, and h(f0) . P > 0 for a form f0 that does not contain v, then x(v) ~ P.
The independence of four points (or forms) is read from the table: there are four forms (or points) for which the 4 x 4 pattern of zeros is triangular with entries that are not 0 on the diagonal (iv4, if4).

Z2s, Z3s. St1 gives Z_2 ~ PZ(2) and Z_3 ~ PZ(3), because 4 <= n and 6 <= n, and these are the points z2 and z3.

Real.g11. The form f_11 contains s_2, Z_0, Z_1, s_6. The forms f_3, f_13, f_0, f_1 give the triangular pattern. The vector fm11 is 0 at pt2, (1,1,0,0,0), (1,1,1,1,0) and pt6 (polynomial identities), and it has the value 1 at A_0. So h(f_11) ~ fm11 by the form step.

Real.g13. The form f_13 contains Z_1, Z_2, s_6, s_7 (independent by f_15, f_0, f_1, f_2). fm13 is 0 at (1,1,1,1,0), z2, pt6, pt7, and at pt2 it has the value s X R D^4 > 0. So h(f_13) ~ fm13.

plane7. Let C be a vector that is 0 at s_1, s_2, s_4. From pt1, pt2, pt4 one reads: C_1 D^2 s + C_2 - C_1 H = 0; C_4 = C_1 D + C_3 (H + D); and, by subtraction of (1 + s) times the second relation from the relation for pt1, C_1 D (1 + s) + C_3 D = 0.

Real.step8. The point s_9 lies on f_13, Om, f_4, f_11, and these forms are independent by s_2, s_12, s_6, s_0. They are 0 at pt9: f_13 ~ fm13 and f_11 ~ fm11 by polynomial identities; f_4 ~ (1,0,0,0,0), and the coordinate 0 of pt9 is 0. The form Om is not known completely, but it contains s_1, s_2, s_4. By plane7 and D > 0 its coordinates satisfy C_3 = -(1 + s) C_1, C_2 = (H - D^2 s) C_1, C_4 = D C_1 + (H + D) C_3, and with these relations C . pt9 = 0 is an identity. The form f_7 ~ (0,0,0,0,1) has the value D^4 s > 0 at pt9. So s_9 ~ pt9 by the point step.

g15, g16. The form f_15 contains s_7, s_5, Z_2, Z_3; fm15 is 0 at them and has the value X D^3 > 0 at Z_1, so h(f_15) ~ fm15. The form f_16 contains Z_2, Z_3, s_8, s_9 (the last point is known by step8); fm16 is 0 at them and has the value X ((H + D)^2 + H) D^3 > 0 at Z_1, so h(f_16) ~ fm16.

Real.step9. The point s_10 lies on f_15, f_16, Om, f_4, and these forms are independent by s_9, s_1, s_0, s_6. They are 0 at pt10: the first two by polynomial identities, Om by the relations of plane7 as in step8, f_4 because the coordinate 0 of pt10 is 0. The form f_13 ~ fm13 has the value s X R^2 D^5 > 0 at pt10 (v13_10). So s_10 ~ pt10 by the point step.

=== STATEMENTS
* Z2s : Let St1 hold for n, x, H, D, s (the points of the first stage are known up to positive factors; see the hand proof) and let n >= 6. Then the vector of the vertex Z_2 is a positive multiple of z2 = (1, 1 - D, 1 + (H + D), 1, 1).
  Reader verdict: FAITHFUL
* Z3s : Let St1 hold for n, x, H, D, s and let n >= 6. Then the vector of the vertex Z_3 is a positive multiple of z3 = (1, 1 - D (1 + (H + D)), 1 - D + (H + D)(1 + (H + D)), 1 - D, 1 + (H + D)).
  Reader verdict: FAITHFUL
* Real.g11 : Let x, h be a realization of the table for n (all values h(f) . x(v) >= 0, with equality exactly at the incidences, for all forms and vertices present at n), let n >= 6 and let St1 hold for n, x, H, D, s. Then the form h(f_11) is a positive multiple of the vector fm11(H,D,s) with explicit polynomial coordinates.
  Reader verdict: FAITHFUL
* Real.g13 : Under the same hypotheses (realization of the table for n, n >= 6, St1 for n, x, H, D, s), the form h(f_13) is a positive multiple of the explicit vector fm13(H,D,s).
  Reader verdict: FAITHFUL
* Real.step8 : Under the same hypotheses, the vector of the vertex s_9 is a positive multiple of the explicit vector pt9(H,D,s), whose coordinate 0 is 0 and whose coordinate 4 is D^4 s.
  Reader verdict: FAITHFUL
* Real.step9 : Under the same hypotheses, the vector of the vertex s_10 is a positive multiple of the explicit vector pt10(H,D,s) with polynomial coordinates in H, D, s.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4
namespace HubS
open HubN

section
variable {n : ℕ} {x : V → E5} {h : F → E5} {H D s : ℝ}

theorem Z2s (S : St1 n x H D s) (hn : 6 ≤ n) : Pm (x (.Z 2)) (z2 H D) := by have := S.chZ 2 (by omega); rwa [PZ2'] at this

theorem Z3s (S : St1 n x H D s) (hn : 6 ≤ n) : Pm (x (.Z 3)) (z3 H D) := by have := S.chZ 3 (by omega); rwa [PZ3'] at this

theorem Real.g11 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : Pm (h (.f 11)) (fm11 H D s) :=
  R.fstep (R.iv4 (.s 2) (.Z 0) (.Z 1) (.s 6) (.f 3) (.f 13) (.f 0) (.f 1) (by ok) (by ok) rfl) (by ok) (by ok) (v0 := .A 0) (by ok) rfl
    S.p2 S.fr.Z0 S.fr.Z1 S.p6 S.fr.A0 (zP (by ring)) (zP (by ring)) (zP (by ring)) (zP (by ring)) (pP (by linarith))

set_option maxHeartbeats 1600000 in
theorem Real.g13 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : Pm (h (.f 13)) (fm13 H D s) := by
  have G := S.sg
  refine R.fstep (R.iv4 (.Z 1) (.Z 2) (.s 6) (.s 7) (.f 15) (.f 0) (.f 1) (.f 2) (by ok) (by ok) rfl) (by ok) (by ok) (v0 := .s 2) (by ok) rfl
    S.fr.Z1 (Z2s S hn) S.p6 S.p7 S.p2 (zP (by ring)) (zP (by ring)) (zP (by ring)) (zP (by ring)) (pP ?_)
  have : 0 < s * (H - 1 - s * (D ^ 2 + 1)) * ((H + D) ^ 2 - D) * D ^ 4 :=
    mul_pos (mul_pos (mul_pos G.s0 G.X0) G.R0) (pow_pos G.D0 4)
  exact lt_of_lt_of_eq this (by ring)

theorem Real.plane7 (R : Real n x h) (S : St1 n x H D s) (C : E5) (c1 : C ⬝ᵥ x (.s 1) = 0) (c2 : C ⬝ᵥ x (.s 2) = 0) (c4 : C ⬝ᵥ x (.s 4) = 0) :
    C 1 * D ^ 2 * s + C 2 - C 1 * H = 0 ∧ C 4 = C 1 * D + C 3 * (H + D) ∧ C 1 * D * (1 + s) + C 3 * D = 0 := by
  have a := S.p1.zero c1
  have b := S.p2.zero c2
  have c := S.p4.zero c4
  simp only [pt1, pt2, pt4, dot5c'] at a b c
  refine ⟨by linear_combination b, by linear_combination c, ?_⟩
  linear_combination a - (1 + s) * c

set_option maxHeartbeats 1600000 in
/-- STEP 8: y7 -/
theorem Real.step8 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : Pm (x (.s 9)) (pt9 H D s) := by
  have G := S.sg
  refine R.vstep (f1 := .f 13) (f2 := .Om) (f3 := .f 4) (f4 := .f 11) (f0 := .f 7)
    (R.if4 (.f 13) (.Om) (.f 4) (.f 11) (.s 2) (.s 12) (.s 6) (.s 0) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl ?_ ?_ ?_ ?_ ?_
  · exact kill (R.g13 hn S) (zP (by ring))
  · obtain ⟨a, b, c⟩ := R.plane7 S _ (R.z .Om (.s 1) (by ok) (by ok) rfl) (R.z .Om (.s 2) (by ok) (by ok) rfl) (R.z .Om (.s 4) (by ok) (by ok) rfl)
    have o := G.D0
    have c' : h .Om 3 = -(h .Om 1 * (1 + s)) := by
      have : D * (h .Om 1 * (1 + s) + h .Om 3) = 0 := by linear_combination c
      have := (mul_eq_zero.mp this).resolve_left o.ne'
      linarith
    have a' : h .Om 2 = h .Om 1 * H - h .Om 1 * D ^ 2 * s := by linarith
    rw [pt9, dot5c', b, c', a']; ring
  · exact kill (R.f4 hn S.fr) (by simp [pt9])
  · exact kill (R.g11 hn S) (zP (by ring))
  · refine killp (R.f7 hn S.fr) ?_
    have := G.D0; have := G.s0
    simp [pt9]; positivity

set_option maxHeartbeats 1600000 in
theorem Real.g15 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : Pm (h (.f 15)) (fm15 H D s) := by
  have G := S.sg
  refine R.fstep (R.iv4 (.s 7) (.s 5) (.Z 2) (.Z 3) (.f 3) (.f 2) (.f 17) (.f 0) (by ok) (by ok) rfl) (by ok) (by ok) (v0 := .Z 1) (by ok) rfl
    S.p7 S.p5 (Z2s S hn) (Z3s S hn) S.fr.Z1 (zP (by ring)) (zP (by ring)) (zP (by ring)) (zP (by ring)) (pP ?_)
  have : 0 < (H - 1 - s * (D ^ 2 + 1)) * D ^ 3 := mul_pos G.X0 (pow_pos G.D0 3)
  exact lt_of_lt_of_eq this (by ring)

set_option maxHeartbeats 1600000 in
theorem Real.g16 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : Pm (h (.f 16)) (fm16 H D s) := by
  have G := S.sg
  refine R.fstep (R.iv4 (.Z 2) (.Z 3) (.s 8) (.s 9) (.f 17) (.f 11) (.f 4) (.f 0) (by ok) (by ok) rfl) (by ok) (by ok) (v0 := .Z 1) (by ok) rfl
    (Z2s S hn) (Z3s S hn) S.p8 (R.step8 hn S) S.fr.Z1 (zP (by ring)) (zP (by ring)) (zP (by ring)) (zP (by ring)) (pP ?_)
  have : 0 < (H - 1 - s * (D ^ 2 + 1)) * ((H + D) ^ 2 + H) * D ^ 3 := by
    have := G.H0
    exact mul_pos (mul_pos G.X0 (by positivity)) (pow_pos G.D0 3)
  exact lt_of_lt_of_eq this (by ring)

set_option maxHeartbeats 3200000 in
/-- STEP 9: y8 -/
theorem Real.step9 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : Pm (x (.s 10)) (pt10 H D s) := by
  have G := S.sg
  refine R.vstep (f1 := .f 15) (f2 := .f 16) (f3 := .Om) (f4 := .f 4) (f0 := .f 13)
    (R.if4 (.f 15) (.f 16) (.Om) (.f 4) (.s 9) (.s 1) (.s 0) (.s 6) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl ?_ ?_ ?_ ?_ ?_
  · exact kill (R.g15 hn S) (zP (by ring))
  · exact kill (R.g16 hn S) (zP (by ring))
  · obtain ⟨a, b, c⟩ := R.plane7 S _ (R.z .Om (.s 1) (by ok) (by ok) rfl) (R.z .Om (.s 2) (by ok) (by ok) rfl) (R.z .Om (.s 4) (by ok) (by ok) rfl)
    have o := G.D0
    have c' : h .Om 3 = -(h .Om 1 * (1 + s)) := by
      have : D * (h .Om 1 * (1 + s) + h .Om 3) = 0 := by linear_combination c
      have := (mul_eq_zero.mp this).resolve_left o.ne'
      linarith
    have a' : h .Om 2 = h .Om 1 * H - h .Om 1 * D ^ 2 * s := by linarith
    rw [pt10, dot5c', b, c', a']; ring
  · exact kill (R.f4 hn S.fr) (by simp [pt10])
  · refine killp (R.g13 hn S) ?_
    rw [v13_10]
    exact mul_pos (mul_pos (mul_pos G.s0 G.X0) (pow_pos G.R0 2)) (pow_pos G.D0 5)
end

end HubS
end PT4
