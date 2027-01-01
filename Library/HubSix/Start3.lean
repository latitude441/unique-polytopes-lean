/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.HubSix.Start2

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

Pm(u, P) says u = c P with c > 0. The frame condition Fr(x) says that x at A_0, Z_0, A_1, Z_1, A_2 is a positive multiple of (1,0,0,0,0), (1,1,0,0,0), (1,1,0,1,0), (1,1,1,1,0), (1,1,1,1,1), in this order, that each vector orthogonal to x(s_2) and x(s_3) has the coordinates 1 and 2 equal to 0, and that each vector orthogonal to x(s_0) and x(s_1) has the coordinates 3 and 4 equal to 0 (the coordinates are numbered 0, ..., 4). PA(T, D, k) and PZ(T, D, k) are the chain vectors (1, a_k, b_k, a_k, b_k) and (1, a_(k+1), b_(k+1), a_k, b_k) with (a_0, b_0) = (0, 0), (a_(k+1), b_(k+1)) = (1 - D b_k, a_k + T b_k).

Real.stage1 determines the first points in the coordinates of the frame. The single steps are lemmas; this proof puts them together.
1. The lemma 'chain': there are T and D such that all A_k and Z_k are positive multiples of PA(T, D, k) and PZ(T, D, k).
2. The lemmas hubh and hubk: s_0 and s_1 are positive multiples of (0,0,0,-H,1) and (0,0,0,-E,1), and s_2 and s_3 of (0,-K,1,0,0) and (0,-K',1,0,0), for some real H, E, K, K'.
3. step1: T = H + D, D > 0, and s_4 is a positive multiple of (0,-D,0,-(H + D),1).
4. step2: s_5 is a positive multiple of (0,-t,1,-t,1) for some t.
5. step3: E - H > 0, H - K > 0, H + D - E > 0, K(H + D - E) - D > 0, and the relation (r1) (H + D - E)(K - t) + D(t - E) = 0.
6. Signs. The form f_0 is a positive multiple of (0, 1, H, -1, -H) (lemma f0). It does not contain Z_1, Z_2, Z_3, so it is positive there. This gives H > 0, H(H + D) - D > 0 and H(H + D)^2 - 2HD - D^2 > 0. Also (H + D)^2 - D = (H(H + D) - D) + D(H + D) > 0.
7. step4, step5, step6 give the positions of s_6, s_7 and s_8 in terms of H, D, t, K.
8. cond2: t = D^2 + H + D.
9. Put s = (E - H)/(H + D - E). Both numbers are positive by step 5, so s > 0. Then s(H + D - E) = E - H, that is (1 + s)E = (1 + s)H + sD, and (H + D - E)(1 + s) = D. With these and the value of t the relation (r1) becomes D (K - (H - D^2 s)) = 0. As D is not 0, K = H - D^2 s.
10. By (H + D - E)(1 + s) = D, the number K(H + D - E) - D is equal to (H + D - E)(H - 1 - s(D^2 + 1)). It is positive by step 5, and H + D - E > 0. So H - 1 - s(D^2 + 1) > 0. This completes the sign conditions.
11. Put K = H - D^2 s, t = D^2 + H + D and (1 + s)E = (1 + s)H + sD into the positions of s_1, s_2, s_4, ..., s_8. This gives the explicit vectors pt1, pt2, pt4, ..., pt8 in H, D, s; for s_1 the vector is multiplied by 1 + s > 0. The position of s_0 is pt0 itself, and for s_3 the number K' stays free.

=== STATEMENTS
* Real.stage1 : Let n >= 6, let x, h be a realization of the table for n (h_f . x_v >= 0, and h_f . x_v = 0 if and only if Inc(n) has v on f, for all form names f and point names v that are present for n), and let x satisfy the frame condition Fr. Then there are real numbers H, D, s with St1(n, x, H, D, s), that is: Fr(x); D > 0, s > 0, H > 0, H - 1 - s(D^2 + 1) > 0, (H + D)^2 - D > 0, H(H + D) - D > 0 and H(H + D)^2 - 2HD - D^2 > 0; for all k with 2k <= n + 1 the vector x(A_k) is a positive multiple of PA(H + D, D, k); for all k with 2k <= n the vector x(Z_k) is a positive multiple of PZ(H + D, D, k); x(s_i) is a positive multiple of the explicit vector pt_i(H, D, s) for i = 0, 1, 2, 4, 5, 6, 7, 8 (for example pt0 = (0,0,0,-H,1), pt1 = (0,0,0,-H-(H+D)s,1+s), pt2 = (0,-H+D^2 s,1,0,0), pt4 = (0,-D,0,-H-D,1), pt5 = (0,-H-D^2-D,1,-H-D^2-D,1)); and x(s_3) is a positive multiple of (0,-K,1,0,0) for some real K.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4
namespace HubS
open HubN

section
variable {n : ℕ} {x : V → E5} {h : F → E5}

theorem Real.stage1 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) : ∃ H D s : ℝ, St1 n x H D s := by
  obtain ⟨T, D, C⟩ := R.chain hn B
  obtain ⟨H, k0⟩ := R.hubh hn B 0 (Or.inl rfl)
  obtain ⟨E, k1⟩ := R.hubh hn B 1 (Or.inr rfl)
  obtain ⟨K, k2⟩ := R.hubk hn B 2 (Or.inl rfl)
  obtain ⟨K', k3⟩ := R.hubk hn B 3 (Or.inr rfl)
  obtain ⟨k4, hT, hD⟩ := R.step1 hn B (C.2 2 (by omega)) k0
  obtain ⟨t, k5⟩ := R.step2 hn B
  subst hT
  obtain ⟨q1, q2, q3, q4', r1⟩ := R.step3 hn B rfl hD (C.2 2 (by omega)) k0 k1 k2 k4 k5
  have c2 := (C.2 2 (by omega))
  have c3 := (C.2 3 (by omega))
  have p0 := R.f0 hn B k0
  have val0 : ∀ v P, Ok n v → Inc n (.f 0) v = false → Pm (x v) P → 0 < (![0, 1, H, -1, -H] : E5) ⬝ᵥ P := by
    intro v P hv i k
    have p := k.pos (R.p (.f 0) v (by ok) hv i)
    rw [dotProduct_comm] at p; have := p0.pos p; rwa [dotProduct_comm] at this
  have hH : 0 < H := by
    have := val0 (.Z 1) _ (by ok) rfl B.Z1; simp at this; linarith
  have hG : 0 < H * (H + D) - D := by
    have := val0 (.Z 2) _ (by ok) rfl c2; rw [PZ2] at this; simp at this; linarith
  have hJ : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2 := by
    have := val0 (.Z 3) _ (by ok) rfl c3; rw [PZ3] at this; simp at this; linarith
  have hR : 0 < (H + D) ^ 2 - D := by
    have : 0 < D * (H + D) := by positivity
    linarith [show (H + D) ^ 2 - D = (H * (H + D) - D) + D * (H + D) by ring]
  have k6 := R.step4 hn B hD c2 c3 k0 k5
  have k7 := R.step5 hn B hD k0 k2 k3 k6
  have k8 := R.step6 hn B hD q2 k6 k7
  have ht := R.cond2 hn B hD hH hR q2 q3 q4' r1 c3 k1 k2 k4 k8
  subst ht
  -- the ratio s
  obtain ⟨s, hs⟩ : ∃ s, s = (E - H) / (H + D - E) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact div_pos q1 q3
  have e1 : s * (H + D - E) = E - H := by rw [hs]; field_simp
  have s1 : 0 < 1 + s := by linarith
  have e2 : (1 + s) * E = (1 + s) * H + s * D := by linear_combination -e1
  have e3 : K = H - D ^ 2 * s := by
    have h1 : (H + D - E) * (1 + s) = D := by linear_combination e1
    have h2 : D * (K - (H - D ^ 2 * s)) = 0 := by
      linear_combination (1 + s) * r1 - (K - (D ^ 2 + H + D)) * h1 + D * e2 - D * (1 + s) * (0 : ℝ) + 0 * e1
    have := (mul_eq_zero.mp h2).resolve_left hD.ne'
    linarith
  subst e3
  have hX : 0 < H - 1 - s * (D ^ 2 + 1) := by
    have h1 : (H + D - E) * (1 + s) = D := by linear_combination e1
    have h2 : (H - D ^ 2 * s) * (H + D - E) - D = (H + D - E) * (H - 1 - s * (D ^ 2 + 1)) := by linear_combination h1
    rw [h2] at q4'
    exact Z.pr q4' q3
  refine ⟨H, D, s, B, ⟨hD, s0, hH, hX, hR, hG, hJ⟩, C.1, C.2, k0, ?_, ?_, ⟨K', k3⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine k1.scale s1 ?_
    rw [pt1]
    exact ext5 (by simp) (by simp) (by simp) (by simp; linarith) (by simp)
  · exact k2.of_eq (by rw [pt2]; exact ext5 (by simp) (by simp; ring) (by simp) (by simp) (by simp))
  · exact k4.of_eq (by rw [pt4]; exact ext5 (by simp) (by simp) (by simp) (by simp; ring) (by simp))
  · exact k5.of_eq (by rw [pt5]; exact ext5 (by simp) (by simp; ring) (by simp) (by simp; ring) (by simp))
  · exact k6.of_eq (by rw [pt6, q4]; exact ext5 (by simp; ring) (by simp [Wt]; ring) (by simp) (by simp [Wt]; ring) (by simp))
  · exact k7.of_eq (by rw [pt7, q5]; exact ext5 (by simp; ring) (by simp [Wt]; ring) (by simp) (by simp [Wt]; ring) (by simp))
  · refine k8.of_eq (by rw [pt8, q6]; exact ext5 (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring))
end

end HubS
end PT4
