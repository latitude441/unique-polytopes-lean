/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.HubSix.Start1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. A natural number n >= 6 is fixed. The vertex labels are s_0, ..., s_14, A_k with 2k <= n+1 and Z_k with 2k <= n. The form labels are f_0, ..., f_20 and three further kinds. A table Inc(n) says which vertex lies on which form. "x and h realize the table" (Real n x h) means: x gives a vector of R^5 for each vertex, h gives a vector of R^5 for each form, and <h_f, x_v> >= 0 for all pairs of present labels, with equality exactly for the pairs of the table. We write u ~ P if u = c*P with c > 0 (Pm).
The frame condition (Fr) says: x(A_0) ~ (1,0,0,0,0), x(Z_0) ~ (1,1,0,0,0), x(A_1) ~ (1,1,0,1,0), x(Z_1) ~ (1,1,1,1,0), x(A_2) ~ (1,1,1,1,1); a vector B with <B, x(s_2)> = <B, x(s_3)> = 0 has the second and third coordinates 0; and the corresponding condition for the points s_0, s_1 and the coordinates four and five.
Put T = H + D and W = T^2 (t - T) + T^2 - D(t - T) - D + D^3. The vectors of the steps are
q4 = ((H-1)(T^2 - D), -W, 0, -(W + H D^2), D^2),
q5 = ((H-1)(T^2 - D) - D^2 (H-K), -(W + H D^2), D^2, -(W + H D^2), D^2),
q6 = (D^2 (H-K), q6_1, q6_2, D^2 (H-K), D^2 (H-K)) with
q6_1 = H^3 D + 2H^2 D^2 - H^3 t - 2H^2 D t - H D^2 t - H D^2 K + H D t - D^2 K and
q6_2 = -H^4 - 3H^3 D - 2H^2 D^2 + H^3 t + 2H^2 D t + H D^2 t + H^3 K + 3H^2 D K + 2H D^2 K - H^2 t K - 2H D t K - D^2 t K + H^3 + 2H^2 D + 2H D^2 + H^2 t + H D t + D^2 t - H^2 K - 3H D K - 3D^2 K + D t K - H D + D^2 - D t + D K.

The three tools. Point step (vstep): if a vertex v lies on four forms with linearly independent vectors that all vanish at P, and a fifth form is positive at v and at P, then x(v) ~ P. Indeed the common kernel of four independent forms on R^5 is a line, and the fifth form fixes the sign. Form step (fstep): the same with the parts of vertices and forms exchanged. Independence comes from a triangular pattern of zeros and positive values in the table (iv3, iv4, if4). Plane step (plane): a form that vanishes at three independent vertices of a 2-face vanishes at each other vertex of this 2-face.

Real.step4. The vertex s_6 lies on the forms f_5, f_0, f_3, f_15, and they are independent. The forms f_5 and f_0 are known up to a positive factor (Real.f5, Real.f0), and they vanish at q4. The forms f_3 and f_15 contain Z_2, Z_3 and s_5. The vector q4 is a linear combination of the three vectors (1, 1-D, 1+T, 1, 1), (1, 1-D(1+T), 1-D+T(1+T), 1-D, 1+T) and (0,-t,1,-t,1) with the coefficients H T^2 - 2HD - D^2, -(H^2 + HD - D) and T^2 - D. So f_3 and f_15 vanish at q4 too. The form f_7 ~ (0,0,0,0,1) has the value D^2 > 0 at q4. The point step gives x(s_6) ~ q4.
Two forms (stepG1, stepG2). f_11 contains the independent vertices s_2, Z_0, Z_1, s_6, and f_12 contains s_6, s_2, s_3, A_0. The form step gives h(f_11) ~ u11 and h(f_12) ~ (0,0,0,D^2,W + H D^2), with signs from A_0 and A_1. Here u11 = (D^2, -D^2, -D^2 K, D^2 K, K(W + H D^2) - (T^2 (t-T) + H T^2 - D(t-T) - HD + D^3)).
Real.step5. The vertex s_7 lies on f_1, f_0, f_11, f_12. The form f_1 contains A_0, A_1, A_2, and q5 is a combination of (1,0,0,0,0), (1,1,0,1,0), (1,1,1,1,1). The other three forms are known and vanish at q5 by direct computation. The form f_5 ~ (0,0,1,0,0) has the value D^2 > 0. So x(s_7) ~ q5.
Real.step6. The vertex s_8 lies on f_10, f_9, f_11, f_13. A form that vanishes at s_2, s_3 has the coordinates two and three 0 (Fr). If it vanishes at A_2 too, it vanishes at q6, whose other coordinates are all D^2 (H-K). This applies to f_10 and f_9. A form that vanishes at Z_1, s_6 and s_7 vanishes at q6, since D^2 q6 is an explicit combination of (1,1,1,1,0), q4 and q5. This applies to f_11 and f_13. The form f_7 has the value D^2 (H-K) > 0 at q6. So x(s_8) ~ q6.
Real.cond2. Put tau = H + D - E > 0. The hypothesis r1 is tau (t-K-D) = D (t-T). Let C be the form with the last four coordinates tau, K tau, -D, -D(T - tau) and the first coordinate chosen so that C vanishes at Z_3. Then C vanishes at s_1, s_2, s_4 and Z_3. The vertices s_9 and s_10 lie in the plane of s_1, s_2, s_4 (hexa), so C vanishes there. The vertices Z_3, s_9, s_10 are independent and span the plane of a 2-face that contains s_8, so C vanishes at s_8 ~ q6. With r1 this equation becomes
D (D^2 + H + D - t)(H - K)(HK + DK - tK - D + t - K)(T^2 - D) = 0.
The factors D, H - K and T^2 - D are positive. If t = K + D, then r1 gives t = T, so K = H, against H - K > 0. The fourth factor X is not 0: multiplication of r1 by K gives (K tau - D)(t - K - D) = -D X, and K tau - D > 0 by hypothesis. Hence t = D^2 + H + D.

=== STATEMENTS
* Real.step4 : Let n >= 6, let x and h realize the table Inc(n) (all scalar products <h_f, x_v> of present labels are >= 0, and 0 exactly for the pairs of the table), and let x satisfy the frame condition Fr. Let H, D, t be real numbers with D > 0. Suppose that x(Z_2) is a positive multiple of (1, 1-D, 1+T, 1, 1), x(Z_3) of (1, 1-D(1+T), 1-D+T(1+T), 1-D, 1+T) with T = H + D, x(s_0) of (0,0,0,-H,1) and x(s_5) of (0,-t,1,-t,1). Then x(s_6) is a positive multiple of q4(H,D,t) = ((H-1)(T^2-D), -W, 0, -(W + H D^2), D^2), where W = T^2 (t-T) + T^2 - D(t-T) - D + D^3.
  Reader verdict: FAITHFUL
* Real.step5 : Let n >= 6, let x and h realize the table Inc(n), and let x satisfy Fr. Let H, D, t, K, K' be real numbers with D > 0. Suppose that x(s_0) is a positive multiple of (0,0,0,-H,1), x(s_2) of (0,-K,1,0,0), x(s_3) of (0,-K',1,0,0) and x(s_6) of q4(H,D,t). Then x(s_7) is a positive multiple of q5(H,D,t,K) = ((H-1)((H+D)^2-D) - D^2 (H-K), -(W + H D^2), D^2, -(W + H D^2), D^2), with W as in step 4.
  Reader verdict: FAITHFUL
* Real.step6 : Let n >= 6, let x and h realize the table Inc(n), and let x satisfy Fr. Let H, D, t, K be real numbers with D > 0 and H - K > 0. Suppose that x(s_6) is a positive multiple of q4(H,D,t) and x(s_7) of q5(H,D,t,K). Then x(s_8) is a positive multiple of q6(H,D,t,K), the vector whose first, fourth and fifth coordinates are D^2 (H-K) and whose second and third coordinates are the polynomials q6_1 and q6_2 in H, D, t, K that are printed in the hand proof.
  Reader verdict: FAITHFUL
* Real.cond2 : Let n >= 6, let x and h realize the table Inc(n), and let x satisfy Fr. Let H, D, E, K, t be real numbers with D > 0, H > 0, (H+D)^2 - D > 0, H - K > 0, H + D - E > 0, K(H+D-E) - D > 0 and (H+D-E)(K-t) + D(t-E) = 0. Suppose that x(Z_3) is a positive multiple of (1, 1-D(1+H+D), 1-D+(H+D)(1+H+D), 1-D, 1+H+D), x(s_1) of (0,0,0,-E,1), x(s_2) of (0,-K,1,0,0), x(s_4) of (0,-D,0,-(H+D),1) and x(s_8) of q6(H,D,t,K). Then t = D^2 + H + D. (The hypothesis H > 0 is not needed in the proof.)
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4
namespace HubS
open HubN

section
variable {n : ℕ} {x : V → E5} {h : F → E5}

/-- STEP 4: y4 -/
theorem Real.step4 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) {H D t : ℝ} (hD : 0 < D) (c2 : Pm (x (.Z 2)) (PZ (H + D) D 2))
    (c3 : Pm (x (.Z 3)) (PZ (H + D) D 3)) (k0 : Pm (x (.s 0)) ![0, 0, 0, -H, 1]) (k5 : Pm (x (.s 5)) ![0, -t, 1, -t, 1]) : Pm (x (.s 6)) (q4 H D t) := by
  rw [PZ2] at c2
  rw [PZ3] at c3
  have e : ∀ C : E5, C ⬝ᵥ x (.Z 2) = 0 → C ⬝ᵥ x (.Z 3) = 0 → C ⬝ᵥ x (.s 5) = 0 → C ⬝ᵥ q4 H D t = 0 := by
    intro C a b c
    have a' := c2.zero a
    have b' := c3.zero b
    have c' := k5.zero c
    rw [dot5c'] at a' b' c'
    simp only [q4, dot5c', Wt]
    linear_combination (H * (H + D) ^ 2 - 2 * H * D - D ^ 2) * a' - (H ^ 2 + H * D - D) * b' + ((H + D) ^ 2 - D) * c'
  refine R.vstep (f1 := .f 5) (f2 := .f 0) (f3 := .f 3) (f4 := .f 15) (f0 := .f 7)
    (R.if4 (.f 5) (.f 0) (.f 3) (.f 15) (.s 5) (.Z 2) (.s 7) (.s 0) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl ?_ ?_ ?_ ?_ ?_
  · exact kill (R.f5 hn B) (by simp [q4])
  · exact kill (R.f0 hn B k0) (by simp [q4, Wt]; ring)
  · exact e _ (R.z (.f 3) (.Z 2) (by ok) (by ok) rfl) (R.z (.f 3) (.Z 3) (by ok) (by ok) rfl) (R.z (.f 3) (.s 5) (by ok) (by ok) rfl)
  · exact e _ (R.z (.f 15) (.Z 2) (by ok) (by ok) rfl) (R.z (.f 15) (.Z 3) (by ok) (by ok) rfl) (R.z (.f 15) (.s 5) (by ok) (by ok) rfl)
  · exact killp (R.f7 hn B) (by simp [q4]; positivity)

theorem Real.stepG1 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) {H D t K : ℝ} (hD : 0 < D) (k2 : Pm (x (.s 2)) ![0, -K, 1, 0, 0])
    (k6 : Pm (x (.s 6)) (q4 H D t)) : Pm (h (.f 11)) (u11 H D t K) := by
  refine R.fstep (R.iv4 (.s 2) (.Z 0) (.Z 1) (.s 6) (.f 3) (.f 13) (.f 0) (.f 1) (by ok) (by ok) rfl) (by ok) (by ok) (v0 := .A 0) (by ok) rfl
    k2 B.Z0 B.Z1 k6 B.A0 ?_ ?_ ?_ ?_ ?_
  · simp [u11]
  · simp [u11]
  · simp [u11]
  · simp [u11, q4, Wt]; ring
  · simp [u11]; positivity

theorem Real.stepG2 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) {H D t K K' : ℝ} (hD : 0 < D) (k2 : Pm (x (.s 2)) ![0, -K, 1, 0, 0])
    (k3 : Pm (x (.s 3)) ![0, -K', 1, 0, 0]) (k6 : Pm (x (.s 6)) (q4 H D t)) : Pm (h (.f 12)) (u12 H D t) := by
  refine R.fstep (R.iv4 (.s 6) (.s 2) (.s 3) (.A 0) (.f 7) (.f 19) (.f 0) (.f 2) (by ok) (by ok) rfl) (by ok) (by ok) (v0 := .A 1) (by ok) rfl
    k6 k2 k3 B.A0 B.A1 ?_ ?_ ?_ ?_ ?_
  · simp [u12, q4]; ring
  · simp [u12]
  · simp [u12]
  · simp [u12]
  · simp [u12]; positivity

/-- STEP 5: y5 -/
theorem Real.step5 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) {H D t K K' : ℝ} (hD : 0 < D) (k0 : Pm (x (.s 0)) ![0, 0, 0, -H, 1])
    (k2 : Pm (x (.s 2)) ![0, -K, 1, 0, 0]) (k3 : Pm (x (.s 3)) ![0, -K', 1, 0, 0]) (k6 : Pm (x (.s 6)) (q4 H D t)) : Pm (x (.s 7)) (q5 H D t K) := by
  refine R.vstep (f1 := .f 1) (f2 := .f 0) (f3 := .f 11) (f4 := .f 12) (f0 := .f 5)
    (R.if4 (.f 1) (.f 0) (.f 11) (.f 12) (.s 6) (.s 2) (.s 3) (.s 0) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl ?_ ?_ ?_ ?_ ?_
  · have a := B.A0.zero (R.z (.f 1) (.A 0) (by ok) (by ok) rfl)
    have b := B.A1.zero (R.z (.f 1) (.A 1) (by ok) (by ok) rfl)
    have c := B.A2.zero (R.z (.f 1) (.A 2) (by ok) (by ok) rfl)
    rw [dot5c'] at a b c
    simp only [q5, dot5c']
    linear_combination ((H - 1) * ((H + D) ^ 2 - D) - D ^ 2 * (H - K) + (Wt H D t + H * D ^ 2)) * a - (Wt H D t + H * D ^ 2 + D ^ 2) * b + D ^ 2 * c
  · exact kill (R.f0 hn B k0) (by simp [q5]; ring)
  · exact kill (R.stepG1 hn B hD k2 k6) (by simp [u11, q5, Wt]; ring)
  · exact kill (R.stepG2 hn B hD k2 k3 k6) (by simp [u12, q5]; ring)
  · exact killp (R.f5 hn B) (by simp [q5]; positivity)

/-- STEP 6: y6 -/
theorem Real.step6 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) {H D t K : ℝ} (hD : 0 < D) (hK : 0 < H - K)
    (k6 : Pm (x (.s 6)) (q4 H D t)) (k7 : Pm (x (.s 7)) (q5 H D t K)) : Pm (x (.s 8)) (q6 H D t K) := by
  have e : ∀ C : E5, C ⬝ᵥ x (.Z 1) = 0 → C ⬝ᵥ x (.s 6) = 0 → C ⬝ᵥ x (.s 7) = 0 → C ⬝ᵥ q6 H D t K = 0 := by
    intro C a b c
    have a' := B.Z1.zero a
    have b' := k6.zero b
    have c' := k7.zero c
    have : D ^ 2 * (C ⬝ᵥ q6 H D t K) = 0 := by
      simp only [q4, q5, q6, dot5c', Wt] at a' b' c' ⊢
      linear_combination ((H - K) * D ^ 2 * (D ^ 2 + (((H + D) ^ 2 * (t - H - D) + (H + D) ^ 2 - D * (t - H - D) - D + D ^ 3) + H * D ^ 2))) * a'
        + (-(((H + D) ^ 2 * (t - H - D) + (H + D) ^ 2 - D * (t - H - D) - D + D ^ 3) + H * D ^ 2)
          - ((H - 1) * ((H + D) ^ 2 - D) - D ^ 2 * (H - K))) * b'
        - (-(((H + D) ^ 2 * (t - H - D) + (H + D) ^ 2 - D * (t - H - D) - D + D ^ 3) + H * D ^ 2)
          - ((H - 1) * ((H + D) ^ 2 - D) - D ^ 2 * (H - K)) - D ^ 2 * (H - K)) * c'
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have e' : ∀ C : E5, C ⬝ᵥ x (.s 2) = 0 → C ⬝ᵥ x (.s 3) = 0 → C ⬝ᵥ x (.A 2) = 0 → C ⬝ᵥ q6 H D t K = 0 := by
    intro C a b c
    obtain ⟨a1, a2⟩ := B.lk C a b
    have c' := B.A2.zero c
    simp only [q6, dot5c', a1, a2] at c' ⊢
    linear_combination (D ^ 2 * (H - K)) * c'
  refine R.vstep (f1 := .f 10) (f2 := .f 9) (f3 := .f 11) (f4 := .f 13) (f0 := .f 7)
    (R.if4 (.f 10) (.f 9) (.f 11) (.f 13) (.s 14) (.s 6) (.s 11) (.s 0) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl ?_ ?_ ?_ ?_ ?_
  · exact e' _ (R.z (.f 10) (.s 2) (by ok) (by ok) rfl) (R.z (.f 10) (.s 3) (by ok) (by ok) rfl) (R.z (.f 10) (.A 2) (by ok) (by ok) rfl)
  · exact e' _ (R.z (.f 9) (.s 2) (by ok) (by ok) rfl) (R.z (.f 9) (.s 3) (by ok) (by ok) rfl) (R.z (.f 9) (.A 2) (by ok) (by ok) rfl)
  · exact e _ (R.z (.f 11) (.Z 1) (by ok) (by ok) rfl) (R.z (.f 11) (.s 6) (by ok) (by ok) rfl) (R.z (.f 11) (.s 7) (by ok) (by ok) rfl)
  · exact e _ (R.z (.f 13) (.Z 1) (by ok) (by ok) rfl) (R.z (.f 13) (.s 6) (by ok) (by ok) rfl) (R.z (.f 13) (.s 7) (by ok) (by ok) rfl)
  · exact killp (R.f7 hn B) (by simp [q6]; positivity)

/-- STEP 7: the second condition t = D^2 + T -/
theorem Real.cond2 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) {H D E K t : ℝ} (hD : 0 < D) (hH : 0 < H) (hR : 0 < (H + D) ^ 2 - D)
    (hK : 0 < H - K) (hE : 0 < H + D - E) (hX : 0 < K * (H + D - E) - D) (r1 : (H + D - E) * (K - t) + D * (t - E) = 0)
    (c3 : Pm (x (.Z 3)) (PZ (H + D) D 3)) (k1 : Pm (x (.s 1)) ![0, 0, 0, -E, 1]) (k2 : Pm (x (.s 2)) ![0, -K, 1, 0, 0])
    (k4 : Pm (x (.s 4)) ![0, -D, 0, -(H + D), 1]) (k8 : Pm (x (.s 8)) (q6 H D t K)) : t = D ^ 2 + H + D := by
  rw [PZ3] at c3
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = H + D - E := ⟨_, rfl⟩
  have hE' : E = H + D - τ := by linarith
  subst hE'
  have r1' : τ * (t - K - D) = D * (t - H - D) := by linarith
  have t0 : 0 < τ := by linarith
  have hX' : 0 < K * τ - D := by have : H + D - (H + D - τ) = τ := by ring
                                 rw [this] at hX; exact hX
  -- the form through h2, k1, y2, Z3
  let C : E5 := ![-(τ * (1 - D * (1 + (H + D))) + K * τ * (1 - D + (H + D) * (1 + (H + D))) - D * (1 - D) - D * (H + D - τ) * (1 + (H + D))),
    τ, K * τ, -D, -(D * (H + D - τ))]
  have a1 : C ⬝ᵥ x (.s 1) = 0 := k1.zero' (by simp [C]; try ring)
  have a2 : C ⬝ᵥ x (.s 2) = 0 := k2.zero' (by simp [C]; try ring)
  have a4 : C ⬝ᵥ x (.s 4) = 0 := k4.zero' (by simp [C]; try ring)
  have a3 : C ⬝ᵥ x (.Z 3) = 0 := c3.zero' (by simp [C]; try ring)
  obtain ⟨_, a9, a10⟩ := R.hexa C a1 a2 a4
  have li := R.iv3 (.Z 3) (.s 9) (.s 10) (.f 4) (.f 1) (.f 0) (by ok) (by ok) rfl
  have a8 : C ⬝ᵥ x (.s 8) = 0 := R.plane (v := .s 8) (w := .s 11) (w' := .s 0) (f := .f 16) (g := .f 17) li (by ok) (by ok) (by ok) rfl rfl a3 a9 a10
  have a8' := k8.zero a8
  simp only [C, q6, dotv] at a8'
  have key : D * (D ^ 2 + H + D - t) * (H - K) * (H*K + D*K - t*K - D + t - K) * ((H + D) ^ 2 - D) = 0 := by
    linear_combination (t - K - D) * a8' + (-1) * (-H^3*D^2*K - 2*H^2*D^3*K - H*D^4*K + H^2*D^2*K^2 + 2*H*D^3*K^2 + D^4*K^2 - H^4*K - 3*H^3*D*K - 3*H^2*D^2*K + H^3*t*K + 2*H^2*D*t*K + H*D^2*t*K + H^3*K^2 + 3*H^2*D*K^2 + 3*H*D^2*K^2 - H^2*t*K^2 - 2*H*D*t*K^2 - D^2*t*K^2 + H^3*D + 2*H^2*D^2 + H*D^3 - H^3*t - 2*H^2*D*t - H*D^2*t + H^3*K + 2*H^2*D*K - D^3*K + H^2*t*K + H*D*t*K + D^2*t*K - H^2*K^2 - 3*H*D*K^2 - 2*D^2*K^2 + D*t*K^2 - H*D^2 + H*D*t - H*D*K + D^2*K - D*t*K + D*K^2) * r1'
  have hq : t - K - D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at r1'
    have : t - H - D = 0 := by
      rcases mul_eq_zero.mp r1'.symm with h1 | h1
      · exact absurd h1 hD.ne'
      · exact h1
    linarith
  have hXt : H*K + D*K - t*K - D + t - K ≠ 0 := by
    intro h0
    have e : (K * τ - D) * (t - K - D) = -D * (H*K + D*K - t*K - D + t - K) := by linear_combination K * r1'
    rw [h0, mul_zero] at e
    rcases mul_eq_zero.mp e with h1 | h1
    · exact absurd h1 hX'.ne'
    · exact hq h1
  have h3 := (mul_eq_zero.mp key).resolve_right hR.ne'
  have h4 := (mul_eq_zero.mp h3).resolve_right hXt
  have h5 := (mul_eq_zero.mp h4).resolve_right hK.ne'
  have h6 := (mul_eq_zero.mp h5).resolve_left hD.ne'
  linarith
end

end HubS
end PT4
