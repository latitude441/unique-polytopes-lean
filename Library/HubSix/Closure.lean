/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.HubSix.Start5

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

The table. The names of the points are s_0, ..., s_14, A_k with 2k <= n + 1 and Z_k with 2k <= n (k >= 0); these are n + 17 names. The names of the forms are f_0, ..., f_20, L_k with k >= 1 and 2k + 2 <= n, M_k with k >= 3 and 2k + 1 <= n, Om, W (only for even n) and U (only for odd n). The table Inc says which points lie on which forms:
  the points s_j on f_0, ..., f_20:
  0: 0 4 5 6 7;  1: 5 7 10 11 13;  2: 1 4;  3: 4 5 6;  4: 0 1 2 3 4 5 9 10 12;  5: 0 1 4 6;  6: 0 1 13;  7: 2 3;  8: 2 3 13 14;  9: 2 3 8 13 14;  10: 2 3 8;  11: 2 6 7 8 9 12 14;  12: 2 3 6 7 12;  13: 6 7 8 9 11 14;  14: 13 14;  15: 5 6 7 10 11;  16: 8 9 10 11;  17: 8 9 10;  18: 3 10 13;  19: 3 9 10 11 12 13;  20: 7 9 11 12;
  the points A_k: all of them on f_0 and f_1; for the other forms, 5: 0 1;  6: 1 2;  7: 0 1;  8: 1;  9: 2;  10: 2 3;  12: 0;  14: 2;  18: 2 3;  19: 0 1;  20: 0;
  the points Z_k: all of them on f_2 and f_3; for the other forms, 5: 0;  6: 0 1;  7: 0 1;  8: 1;  9: 2;  10: 2 3;  11: 0 1;  12: 0;  13: 1 2;  14: 1 2;  15: 2 3;  16: 2 3;  17: 3 4;
  L_k: s_0, s_1, A_(k+1), A_(k+2), Z_k, Z_(k+1);  M_k: s_2, s_3, A_k, A_(k+1), Z_k, Z_(k+1);
  Om: s_1, s_2, s_4, s_5, s_9, s_10, also s_8 if n < 8, and Z_k for k = floor(n/2);
  W: s_0, s_2, s_3, A_(n/2), Z_(n/2);  U: s_0, s_1, s_2, A_((n+1)/2), Z_((n-1)/2).
A realization of the table for n (Real n x h) consists of vectors x_v of R^5 for the points and h_f of R^5 for the forms with h_f . x_v >= 0 for all names that are present, and h_f . x_v = 0 exactly if the table has the point v on the form f.

Pm(u, P) says u = c P with c > 0. The explicit points Pt(H, D, s) are: for A_k and Z_k the vectors PA(H + D, D, k) = (1, a_k, b_k, a_k, b_k) and PZ(H + D, D, k) = (1, a_(k+1), b_(k+1), a_k, b_k), where (a_0, b_0) = (0, 0) and (a_(k+1), b_(k+1)) = (1 - D b_k, a_k + (H + D) b_k); for s_0, ..., s_14 vectors pt0, ..., pt14 whose coordinates are explicit polynomials in H, D, s. E1, E2, E3 are three explicit polynomials in H, D, s; E3 has degree 2 in s, and E1, E2 have degree 1 in s. Sg(H, D, s) is the list of the conditions D > 0, s > 0, H > 0, H - 1 - s(D^2 + 1) > 0, (H + D)^2 - D > 0, H(H + D) - D > 0, H(H + D)^2 - 2HD - D^2 > 0. St1 collects the result of the first stage: the frame, Sg, and the positions of all chain points and of s_0, s_1, s_2, s_4, ..., s_8, with s_3 a positive multiple of (0, -K, 1, 0, 0) for some K.

Two rules are used again and again. Form step (fstep): a form that contains four linearly independent points with known positions is known up to a factor, and one more point that is not on it gives the sign of the factor. Point step (vstep): a point that lies on four linearly independent forms is known up to a factor, and one more form gives the sign. The independence follows from a triangular pattern in the table (iv4, if4).

Real.eq3. The point s_14 lies on the form f_11. Both are known up to positive factors after the first stage and a later step (g11, step12). The product of the explicit vectors is -(H - 1 - s(D^2 + 1)) ((H + D)^2 - D) D^3 E3 (raw3). It is 0, and the first factors are not 0 by Sg. So E3 = 0.

Real.step13. s_3 lies on f_19, and f_19 is known (g19). So the number K is determined: for the vector fm19 = (0, p, q, ...) of the form, q = K p. The point Z_0 is not on f_19, which gives p > 0. So (0, -K, 1, 0, 0) is a positive multiple of pt3 = (0, -q, p, 0, 0).

Real.g12. The form f_12 contains s_6, s_2, s_3, A_0, which are independent, and does not contain A_1. The explicit vector fm12 has these zeros, and its value at A_1 is D^2 > 0. So f_12 is known by the form step.

Real.step14. The point s_12 lies on f_11, f_4, f_12, f_19, which are independent, and not on f_7. The vector pt12 has these zeros, and the value of f_7 at it is s^2 D^6 (H + D + 1) > 0, up to a positive factor. So s_12 is known by the point step.

normal. Let x, h be a realization with n >= 6. By the lemma 'basis' there is a linear bijection g such that g^(-1) carries A_0, Z_0, A_1, Z_1, A_2 to positive multiples of the frame vectors (1,0,0,0,0), (1,1,0,0,0), (1,1,0,1,0), (1,1,1,1,0), (1,1,1,1,1), and such that a vector B that is orthogonal to the images of s_2 and s_3 has the coordinates B_1 = B_2 = 0, and one that is orthogonal to the images of s_0 and s_1 has B_3 = B_4 = 0. The pulled-back family is again a realization (pull). stage1 gives H, D, s with St1. eq1, eq2, eq3 give E1 = E2 = E3 = 0. All chain points and s_0, s_1, s_2, s_4, ..., s_8 are known by St1, and s_3 and s_9, ..., s_14 by the steps 13, 8, 9, 10, 14, 11, 12. So every point is a positive multiple of Pt(H, D, s).

unique. Let two realizations of the table be given, with n >= 6. By 'normal' they are, up to linear bijections g, g' and positive factors, the points Pt(H, D, s) and Pt(H', D', s'), where both triples satisfy E1 = E2 = E3 = 0, H > 1 (Sg.w0), D > 0 and H(H + D)^2 - 2HD - D^2 > 0. The lemma one_state says that these conditions have at most one solution. So the triples are equal. Then x'_v = c'_v g'(Pt_v) and x_v = c_v g(Pt_v), and so x'_v = (c'_v / c_v) g'(g^(-1)(x_v)).

=== STATEMENTS
* normal : Let n >= 6 and let x, h be a realization of the table for n: h_f . x_v >= 0, and h_f . x_v = 0 if and only if Inc(n) has v on f, for all form names f and point names v that are present for n. Then there are a linear bijection g of R^5 and real numbers H, D, s such that Sg(H, D, s) holds (D > 0, s > 0, H > 0, H - 1 - s(D^2 + 1) > 0, (H + D)^2 - D > 0, H(H + D) - D > 0, H(H + D)^2 - 2HD - D^2 > 0), E1(H, D, s) = 0, E2(H, D, s) = 0, E3(H, D, s) = 0 for the three explicit polynomials of the construction, and for every point name v that is present for n the vector g^(-1)(x_v) is a positive multiple of the explicit vector Pt(H, D, s)_v.
  Reader verdict: FAITHFUL
* unique : Let n >= 6 and let (x, h) and (x', h') be two realizations of the table for n in R^5. Then there are a linear bijection g of R^5 and a real function c on the point names such that for every point name v that is present for n, c(v) > 0 and x'_v = c(v) g(x_v).
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4
namespace HubS
open HubN

section
variable {n : ℕ} {x : V → E5} {h : F → E5} {H D s : ℝ}

set_option maxRecDepth 100000

set_option maxHeartbeats 16000000

/-- the third equation -/
theorem Real.eq3 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : E3 H D s = 0 := by
  have G := S.sg
  have e := R.vz (f := .f 11) (v := .s 14) (by ok) (by ok) rfl (R.g11 hn S) (R.step12 hn S)
  rw [raw3] at e
  exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr (mul_pos (mul_pos G.X0 G.R0) (pow_pos G.D0 3)).ne')

/-- STEP 13: k2 -/
theorem Real.step13 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : Pm (x (.s 3)) (pt3 H D s) := by
  obtain ⟨K, k3⟩ := S.p3
  have g19 := R.g19 hn S
  have e := R.vz (f := .f 19) (v := .s 3) (by ok) (by ok) rfl g19 k3
  have p := R.vp (f := .f 19) (v := .Z 0) (by ok) (by ok) rfl g19 S.fr.Z0
  rw [dot5c'] at e p
  have p1 : 0 < fm19 H D s 1 := by linarith [show fm19 H D s 0 = 0 from rfl]
  have h2 : fm19 H D s 2 = K * fm19 H D s 1 := by linarith
  have e2 : pt3 H D s = fm19 H D s 1 • ![0, -K, 1, 0, 0] := by
    refine ext5 (by simp [pt3]) ?_ ?_ (by simp [pt3]) (by simp [pt3])
    · have : pt3 H D s 1 = -(fm19 H D s 2) := by simp only [pt3, fm19, Matrix.cons_val]; ring
      rw [this, h2]; simp; ring
    · have : pt3 H D s 2 = fm19 H D s 1 := by simp only [pt3, fm19, Matrix.cons_val]
      rw [this]; simp
  obtain ⟨c, hc, hx⟩ := k3
  refine ⟨c / fm19 H D s 1, div_pos hc p1, ?_⟩
  rw [e2, smul_smul, div_mul_cancel₀ _ p1.ne', hx]

set_option maxHeartbeats 1600000 in
theorem Real.g12 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : Pm (h (.f 12)) (fm12 H D s) := by
  have G := S.sg
  refine R.fstep (R.iv4 (.s 6) (.s 2) (.s 3) (.A 0) (.f 7) (.f 19) (.f 0) (.f 2) (by ok) (by ok) rfl) (by ok) (by ok) (v0 := .A 1) (by ok) rfl
    S.p6 S.p2 (R.step13 hn S) S.fr.A0 S.fr.A1 (zP (by ring)) (zP (by ring)) (zP (by ring)) (zP (by ring)) (pP ?_)
  have : 0 < D ^ 2 := pow_pos G.D0 2
  linarith

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- STEP 14: y10 -/
theorem Real.step14 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : Pm (x (.s 12)) (pt12 H D s) := by
  have G := S.sg
  refine R.vstep (f1 := .f 11) (f2 := .f 4) (f3 := .f 12) (f4 := .f 19) (f0 := .f 7)
    (R.if4 (.f 11) (.f 4) (.f 12) (.f 19) (.s 3) (.A 0) (.s 9) (.s 0) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl ?_ ?_ ?_ ?_ ?_
  · exact kill (R.g11 hn S) (zP (by ring))
  · exact kill (R.f4 hn S.fr) (by simp [pt12])
  · exact kill (R.g12 hn S) (zP (by ring))
  · exact kill (R.g19 hn S) (zP (by ring))
  · refine killp (R.f7 hn S.fr) (pP ?_)
    have a := G.D0; have b := G.s0; have c := G.H0
    have : 0 < H * D ^ 6 * s ^ 2 + D ^ 7 * s ^ 2 + D ^ 6 * s ^ 2 := by positivity
    exact lt_of_lt_of_eq this (by ring)

/-- NORMAL FORM of every realization -/
theorem normal (R : Real n x h) (hn : 6 ≤ n) : ∃ (g : E5 ≃ₗ[ℝ] E5) (H D s : ℝ), Sg H D s ∧ E1 H D s = 0 ∧ E2 H D s = 0 ∧ E3 H D s = 0 ∧
    ∀ v, Ok n v → Pm (g.symm (x v)) (Pt H D s v) := by
  obtain ⟨g, a0, z0, a1, z1, a2, lk, lh⟩ := R.basis hn
  have R' := R.pull g
  obtain ⟨H, D, s, S⟩ := R'.stage1 hn ⟨a0, z0, a1, z1, a2, lk, lh⟩
  refine ⟨g, H, D, s, S.sg, R'.eq1 hn S, R'.eq2 hn S, R'.eq3 hn S, ?_⟩
  rintro (i | k | k) hv
  · have hi : i < 15 := hv
    interval_cases i
    · exact S.p0
    · exact S.p1
    · exact S.p2
    · exact R'.step13 hn S
    · exact S.p4
    · exact S.p5
    · exact S.p6
    · exact S.p7
    · exact S.p8
    · exact R'.step8 hn S
    · exact R'.step9 hn S
    · exact R'.step10 hn S
    · exact R'.step14 hn S
    · exact R'.step11 hn S
    · exact R'.step12 hn S
  · exact S.chA k hv
  · exact S.chZ k hv

/-- CLOSURE: any two realizations are equal up to a linear map and positive factors. -/
theorem unique {x' : V → E5} {h' : F → E5} (R : Real n x h) (R' : Real n x' h') (hn : 6 ≤ n) :
    ∃ (g : E5 ≃ₗ[ℝ] E5) (c : V → ℝ), ∀ v, Ok n v → 0 < c v ∧ x' v = c v • g (x v) := by
  classical
  obtain ⟨g, H, D, s, G, e1, e2, e3, k⟩ := normal R hn
  obtain ⟨g', H', D', s', G', e1', e2', e3', k'⟩ := normal R' hn
  obtain ⟨rfl, rfl, rfl⟩ := one_state (H := H) (D := D) (s := s) (H' := H') (D' := D') (s' := s') (by linarith [G.w0]) G.D0 G.J0
    (by linarith [G'.w0]) G'.D0 G'.J0 e1 e2 e3 e1' e2' e3'
  choose c hc using fun v : {v // Ok n v} => k v.1 v.2
  choose c' hc' using fun v : {v // Ok n v} => k' v.1 v.2
  refine ⟨g.symm.trans g', fun v => if hv : Ok n v then c' ⟨v, hv⟩ * (c ⟨v, hv⟩)⁻¹ else 1, fun v hv => ?_⟩
  obtain ⟨p, e⟩ := hc ⟨v, hv⟩
  obtain ⟨p', e'⟩ := hc' ⟨v, hv⟩
  simp only [hv, dite_eq_left]
  refine ⟨mul_pos p' (inv_pos.mpr p), ?_⟩
  have a : Pt H D s v = (c ⟨v, hv⟩)⁻¹ • g.symm (x v) := by
    rw [e, smul_smul, inv_mul_cancel₀ p.ne', one_smul]
  have b : x' v = g' (c' ⟨v, hv⟩ • Pt H D s v) := by rw [← e', LinearEquiv.apply_symm_apply]
  rw [b, a, smul_smul, map_smul]; rfl
end

end HubS
end PT4
