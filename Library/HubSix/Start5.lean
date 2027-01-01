/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.HubSix.Start4

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file is a step of the proof that the hub polytopes in Remark 1.3 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" are projectively unique.

Objects. n is a natural number. The vertices are s_0, ..., s_14, A_k (2k <= n + 1) and Z_k (2k <= n). The facets are f_0, ..., f_20, L_k (k >= 1, 2k + 2 <= n), M_k (k >= 3, 2k + 1 <= n), Om, W (n even) and U (n odd). Inc(f, v) is the finite table that says which vertex is on which facet. A realization (Real) is a family of vectors x_v and forms h_f in R^5 with h_f . x_v >= 0 for all vertices and facets of the list, and h_f . x_v = 0 exactly if Inc(f, v). For vectors write u ~ P if u = c P with c > 0. St1 is the state after the first steps: numbers H, D, s with D > 0, s > 0, H > 0, H - 1 - s(D^2 + 1) > 0, (H + D)^2 - D > 0, H(H + D) - D > 0 and H(H + D)^2 - 2HD - D^2 > 0, such that x(A_k) ~ PA(H + D, D, k), x(Z_k) ~ PZ(H + D, D, k), x(s_i) ~ pt_i(H, D, s) for i = 0, 1, 2, 4, ..., 8, and x(s_3) ~ (0, -K, 1, 0, 0) for some K. The vectors pt_i and fm_f are explicit polynomials in H, D, s.

vp and vz. If h_f = c U and x_v = c' P with c, c' > 0, then U . P = (h_f . x_v) / (c c'). So U . P is 0 if the vertex is on the facet and positive if it is not.

Two construction steps are used. (a) If a form is 0 at four linearly independent known vectors P_1, ..., P_4, and U is 0 at them too, then the form is a multiple of U; if both are positive at a fifth vector, the factor is positive (fstep). (b) The same with vectors and forms exchanged (vstep). The linear independence of the four vectors is read from a triangular pattern of zeros and nonzero values, given by the incidence table.

g1. The form h(f_1) is 0 at A_2, s_10, A_0, A_1 (x(s_10) ~ pt_10 is a step before). The vector fm_1 is 0 at them by expansion. At s_2 the form is positive, and fm_1 . pt_2 = (H + 2D) s^2 D^4 > 0. So h(f_1) ~ fm_1.
g19. The same with s_9, s_10, A_0, A_1 and the value (H + D + 1)((H + D)^2 - D) s^2 D^4 > 0 at s_2.

step10. The vertex s_11 is on f_1, f_15, f_13 and f_16. Put pt_11 = (fm_13 . pt_10)(fm_1 . z_3) z_2 - (fm_13 . pt_10)(fm_1 . z_2) z_3 + (fm_1 . z_2)(fm_13 . z_3) pt_10, where z_2, z_3 are the vectors of Z_2, Z_3. The three vectors are on f_15 and f_16; the coefficients are chosen such that fm_1 and fm_13 are 0 at pt_11 (fm_1 is 0 at pt_10, and fm_13 at z_2). The values in the coefficients have known signs by vp, and so pt_11 is positive on f_17. By (b), x(s_11) ~ pt_11.

eq1. The vertex s_11 is on f_19, so fm_19 . pt_11 = 0 by g19, step10 and vz. As a polynomial, fm_19 . pt_11 is the product of the nonzero number fm_13 . pt_10 and s((H + D)^2 - D) D^3 E1(H, D, s)
. The other factors are not 0, so E1 = 0.

eq2. The form C = fm_11 - (1, 0, 0, 0, 0) is 0 at A_0, s_9 and s_12. The facets f_19 and f_20 meet in the plane of these three points, and s_11 is on both. So C . pt_11 = 0. As a polynomial, C . pt_11 = -s(H - 1 - s(D^2 + 1))((H + D)^2 - D)^3 D^5 ((H - 1 - s(D^2 + 1)) E1 + E2). With E1 = 0 and the other factors not 0, E2 = 0.
Here E1 = -H^5 - 4H^4 D - 5H^3 D^2 + 3H^3 D + H^2 D^4 s - 2H^2 D^3 + 7H^2 D^2 + 2H D^5 s + H D^4 s + 3H D^3 - 2H D^2 + D^6 s + D^4 s - D^3, and
E2 = -H^4 D^2 + H^3 D^4 s - 2H^3 D^3 + H^3 D^2 s + H^3 D^2 + H^3 + 2H^2 D^5 s - H^2 D^4 + 2H^2 D^3 s + 4H^2 D^3 + 2H^2 D - H^2 + H D^6 s - 2H D^5 s + H D^4 s + 2H D^4 - 2H D^3 s - 2H D^3 + H D^2 - 3H D - D^6 s - 2D^4 s - D^4 - D^2 + D.

step11. The lines A_0 A_1 and A_2 A_3 have a common point vv. The vertex s_13 is on f_19, f_6, f_1 and f_18, and pt_13 = -(pt_10)_1 vv + D pt_10 is 0 on these forms ((pt_10)_1 is the second coordinate). It is positive on f_7. By (b), x(s_13) ~ pt_13.
step12. The vertex s_14 is on f_8, f_9, f_14 and f_13. With p_2 = (0, -D, H + D, 0, 0) and pt_14 = (fm_13 . pt_13) p_2 - (fm_13 . p_2) pt_13 the four forms are 0, and the value on f_6 is D (fm_13 . pt_13) > 0. By (b), x(s_14) ~ pt_14.

=== STATEMENTS
* Real.g1 : Let (x, h) be a realization for n, n >= 6, with St1 for the real numbers H, D, s. Then the form h(f_1) is a positive multiple of fm_1(H, D, s).
  Reader verdict: FAITHFUL
* Real.g19 : Let (x, h) be a realization for n, n >= 6, with St1 for H, D, s. Then the form h(f_19) is a positive multiple of fm_19(H, D, s).
  Reader verdict: FAITHFUL
* Real.vp : Let (x, h) be a realization for n (any natural n), f a facet and v a vertex of the lists for n such that v is not on f. If h_f is a positive multiple of U in R^5 and x_v is a positive multiple of P in R^5, then U . P > 0.
  Reader verdict: FAITHFUL
* Real.vz : Let (x, h) be a realization for n (any natural n), f a facet and v a vertex of the lists for n such that v is on f. If h_f is a positive multiple of U in R^5 and x_v is a positive multiple of P in R^5, then U . P = 0.
  Reader verdict: FAITHFUL
* Real.step10 : Let (x, h) be a realization for n, n >= 6, with St1 for H, D, s. Then x(s_11) is a positive multiple of pt_11(H, D, s).
  Reader verdict: FAITHFUL
* Real.eq1 : Let (x, h) be a realization for n, n >= 6, with St1 for H, D, s. Then E1(H, D, s) = 0.
  Reader verdict: FAITHFUL
* Real.eq2 : Let (x, h) be a realization for n, n >= 6, with St1 for H, D, s. Then E2(H, D, s) = 0.
  Reader verdict: FAITHFUL
* Real.step11 : Let (x, h) be a realization for n, n >= 6, with St1 for H, D, s. Then x(s_13) is a positive multiple of pt_13(H, D, s).
  Reader verdict: FAITHFUL
* Real.step12 : Let (x, h) be a realization for n, n >= 6, with St1 for H, D, s. Then x(s_14) is a positive multiple of pt_14(H, D, s).
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4
namespace HubS
open HubN

section
variable {n : ℕ} {x : V → E5} {h : F → E5} {H D s : ℝ}

set_option maxHeartbeats 1600000 in
theorem Real.g1 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : Pm (h (.f 1)) (fm1 H D s) := by
  have G := S.sg
  refine R.fstep (R.iv4 (.A 2) (.s 10) (.A 0) (.A 1) (.f 19) (.f 0) (.f 6) (.f 2) (by ok) (by ok) rfl) (by ok) (by ok) (v0 := .s 2) (by ok) rfl
    S.fr.A2 (R.step9 hn S) S.fr.A0 S.fr.A1 S.p2 (zP (by ring)) (zP (by ring)) (zP (by ring)) (zP (by ring)) (pP ?_)
  have : 0 < (H + 2 * D) * s ^ 2 * D ^ 4 := by have := G.D0; have := G.s0; have := G.H0; positivity
  exact lt_of_lt_of_eq this (by ring)

set_option maxHeartbeats 1600000 in
theorem Real.g19 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : Pm (h (.f 19)) (fm19 H D s) := by
  have G := S.sg
  refine R.fstep (R.iv4 (.s 9) (.s 10) (.A 0) (.A 1) (.f 1) (.f 0) (.f 6) (.f 2) (by ok) (by ok) rfl) (by ok) (by ok) (v0 := .s 2) (by ok) rfl
    (R.step8 hn S) (R.step9 hn S) S.fr.A0 S.fr.A1 S.p2 (zP (by ring)) (zP (by ring)) (zP (by ring)) (zP (by ring)) (pP ?_)
  have : 0 < (H + D + 1) * ((H + D) ^ 2 - D) * s ^ 2 * D ^ 4 := by
    have := G.D0; have := G.s0; have := G.H0; have := G.R0; positivity
  exact lt_of_lt_of_eq this (by ring)

/-- the value of a known form at a known point is > 0 if the pair is not in the table -/
theorem Real.vp (R : Real n x h) {f : F} {v : V} {U P : E5} (hf : OkF n f) (hv : Ok n v) (i : Inc n f v = false) (k : Pm (h f) U) (l : Pm (x v) P) :
    0 < U ⬝ᵥ P := by
  have p := l.pos (R.p f v hf hv i)
  rw [dotProduct_comm] at p
  have := k.pos p
  rwa [dotProduct_comm] at this

theorem Real.vz (R : Real n x h) {f : F} {v : V} {U P : E5} (hf : OkF n f) (hv : Ok n v) (i : Inc n f v = true) (k : Pm (h f) U) (l : Pm (x v) P) :
    U ⬝ᵥ P = 0 := by
  have p := l.zero (R.z f v hf hv i)
  rw [dotProduct_comm] at p
  have := k.zero p
  rwa [dotProduct_comm] at this

set_option maxHeartbeats 1600000 in
/-- STEP 10: y9 -/
theorem Real.step10 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : Pm (x (.s 11)) (pt11 H D s) := by
  have G := S.sg
  have k10 := R.step9 hn S
  have z2 := Z2s S hn
  have z3 := Z3s S hn
  refine R.vstep (f1 := .f 1) (f2 := .f 15) (f3 := .f 13) (f4 := .f 16) (f0 := .f 17)
    (R.if4 (.f 1) (.f 15) (.f 13) (.f 16) (.Z 2) (.s 8) (.s 10) (.s 0) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl ?_ ?_ ?_ ?_ ?_
  · refine kill (R.g1 hn S) ?_
    rw [at11, R.vz (f := .f 1) (v := .s 10) (by ok) (by ok) rfl (R.g1 hn S) k10]; ring
  · rw [at11, z2.zero (R.z (.f 15) (.Z 2) (by ok) (by ok) rfl), z3.zero (R.z (.f 15) (.Z 3) (by ok) (by ok) rfl),
      k10.zero (R.z (.f 15) (.s 10) (by ok) (by ok) rfl)]; ring
  · refine kill (R.g13 hn S) ?_
    rw [at11, R.vz (f := .f 13) (v := .Z 2) (by ok) (by ok) rfl (R.g13 hn S) z2]; ring
  · rw [at11, z2.zero (R.z (.f 16) (.Z 2) (by ok) (by ok) rfl), z3.zero (R.z (.f 16) (.Z 3) (by ok) (by ok) rfl),
      k10.zero (R.z (.f 16) (.s 10) (by ok) (by ok) rfl)]; ring
  · rw [at11, z3.zero (R.z (.f 17) (.Z 3) (by ok) (by ok) rfl), k10.zero (R.z (.f 17) (.s 10) (by ok) (by ok) rfl), mul_zero, mul_zero, sub_zero, add_zero]
    exact mul_pos (mul_pos (R.vp (f := .f 13) (v := .s 10) (by ok) (by ok) rfl (R.g13 hn S) k10)
      (R.vp (f := .f 1) (v := .Z 3) (by ok) (by ok) rfl (R.g1 hn S) z3)) (z2.pos (R.p (.f 17) (.Z 2) (by ok) (by ok) rfl))

set_option maxHeartbeats 4000000 in
/-- the first equation -/
theorem Real.eq1 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : E1 H D s = 0 := by
  have G := S.sg
  have k10 := R.step9 hn S
  have k11 := R.step10 hn S
  have e := R.vz (f := .f 19) (v := .s 11) (by ok) (by ok) rfl (R.g19 hn S) k11
  rw [at11, R.vz (f := .f 19) (v := .s 10) (by ok) (by ok) rfl (R.g19 hn S) k10] at e
  have g := R.vp (f := .f 13) (v := .s 10) (by ok) (by ok) rfl (R.g13 hn S) k10
  have e1 : (fm13 H D s ⬝ᵥ pt10 H D s) * ((fm1 H D s ⬝ᵥ z2 H D) * (fm19 H D s ⬝ᵥ z3 H D) - (fm1 H D s ⬝ᵥ z3 H D) * (fm19 H D s ⬝ᵥ z2 H D)) = 0 := by
    linear_combination -e
  have e2 := (mul_eq_zero.mp e1).resolve_left g.ne'
  have e3 : s * ((H + D) ^ 2 - D) * D ^ 3 * E1 H D s = 0 := by
    rw [← neg_eq_zero, ← e2]
    simp only [fm1, fm19, z2, z3, dotv, E1]; ring
  exact (mul_eq_zero.mp e3).resolve_left (mul_pos (mul_pos G.s0 G.R0) (pow_pos G.D0 3)).ne'

/-- the second equation -/
theorem Real.eq2 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : E2 H D s = 0 := by
  have G := S.sg
  have k11 := R.step10 hn S
  have g11 := R.g11 hn S
  let C : E5 := fm11 H D s - ![1, 0, 0, 0, 0]
  have hC : ∀ P : E5, C ⬝ᵥ P = fm11 H D s ⬝ᵥ P - P 0 := by
    intro P; show (fm11 H D s - ![1, 0, 0, 0, 0]) ⬝ᵥ P = _
    rw [sub_dotProduct]; congr 1; rw [dot5c]; ring
  have a0 : C ⬝ᵥ x (.A 0) = 0 := S.fr.A0.zero' (by rw [hC]; simp [fm11, dotv])
  have on11 : ∀ v, Ok n v → Inc n (.f 11) v = true → Inc n (.f 4) v = true → C ⬝ᵥ x v = 0 := by
    intro v hv i j
    have p1 : fm11 H D s ⬝ᵥ x v = 0 := by
      have := R.z (.f 11) v (by ok) hv i
      rw [dotProduct_comm] at this ⊢; exact g11.zero this
    have p2 : (![1, 0, 0, 0, 0] : E5) ⬝ᵥ x v = 0 := by
      have := R.z (.f 4) v (by ok) hv j
      rw [dotProduct_comm] at this ⊢; exact (R.f4 hn S.fr).zero this
    rw [dot5c] at p2
    rw [hC, p1]; linarith
  have li := R.iv3 (.A 0) (.s 9) (.s 12) (.f 4) (.f 12) (.f 0) (by ok) (by ok) rfl
  have e := R.plane (v := .s 11) (w := .s 7) (w' := .s 0) (f := .f 20) (g := .f 19) li (by ok) (by ok) (by ok) rfl rfl a0
    (on11 (.s 9) (by ok) rfl rfl) (on11 (.s 12) (by ok) rfl rfl)
  have e' := k11.zero e
  rw [at11, hC, hC, hC] at e'
  have h2 : z2 H D 0 = 1 := rfl
  have h3 : z3 H D 0 = 1 := rfl
  have h10 : pt10 H D s 0 = 0 := rfl
  rw [h2, h3, h10, sub_zero, raw2, R.eq1 hn S, mul_zero, zero_add] at e'
  have hne : -(s * (H - 1 - s * (D ^ 2 + 1)) * ((H + D) ^ 2 - D) ^ 3 * D ^ 5) ≠ 0 :=
    neg_ne_zero.mpr (mul_pos (mul_pos (mul_pos G.s0 G.X0) (pow_pos G.R0 3)) (pow_pos G.D0 5)).ne'
  exact (mul_eq_zero.mp e').resolve_left hne

set_option maxHeartbeats 1600000 in
/-- STEP 11: y11 -/
theorem Real.step11 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : Pm (x (.s 13)) (pt13 H D s) := by
  have G := S.sg
  have k10 := R.step9 hn S
  have c3 := S.chA 3 (by omega)
  rw [PA3] at c3
  have on01 : ∀ C : E5, C ⬝ᵥ x (.A 0) = 0 → C ⬝ᵥ x (.A 1) = 0 → C ⬝ᵥ x (.s 10) = 0 → C ⬝ᵥ pt13 H D s = 0 := by
    intro C a b c
    have a' := S.fr.A0.zero a
    have b' := S.fr.A1.zero b
    rw [at13, k10.zero c]
    rw [dot5c'] at a' b'
    have : C ⬝ᵥ vv H D = 0 := by rw [vv, dot5c']; linear_combination (-D) * a' + (H + D + D) * b'
    rw [this]; ring
  have on23 : ∀ C : E5, C ⬝ᵥ x (.A 2) = 0 → C ⬝ᵥ x (.A 3) = 0 → C ⬝ᵥ x (.s 10) = 0 → C ⬝ᵥ pt13 H D s = 0 := by
    intro C a b c
    have a' := S.fr.A2.zero a
    have b' := c3.zero b
    rw [at13, k10.zero c]
    rw [dot5c'] at a' b'
    have : C ⬝ᵥ vv H D = 0 := by rw [vv, dot5c']; linear_combination (H + D + 1) * a' - b'
    rw [this]; ring
  have k7 := R.f7 hn S.fr
  refine R.vstep (f1 := .f 19) (f2 := .f 6) (f3 := .f 1) (f4 := .f 18) (f0 := .f 7)
    (R.if4 (.f 19) (.f 6) (.f 1) (.f 18) (.A 2) (.s 10) (.s 3) (.s 0) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl ?_ ?_ ?_ ?_ ?_
  · exact on01 _ (R.z (.f 19) (.A 0) (by ok) (by ok) rfl) (R.z (.f 19) (.A 1) (by ok) (by ok) rfl) (R.z (.f 19) (.s 10) (by ok) (by ok) rfl)
  · refine kill (R.f6 hn S.fr) ?_
    rw [at13, dot5c, dot5c]
    have h10 : pt10 H D s 0 = 0 := rfl
    rw [h10]; simp [vv]; ring
  · exact on01 _ (R.z (.f 1) (.A 0) (by ok) (by ok) rfl) (R.z (.f 1) (.A 1) (by ok) (by ok) rfl) (R.z (.f 1) (.s 10) (by ok) (by ok) rfl)
  · exact on23 _ (R.z (.f 18) (.A 2) (by ok) (by ok) rfl) (R.z (.f 18) (.A 3) (by ok) (by ok) rfl) (R.z (.f 18) (.s 10) (by ok) (by ok) rfl)
  · refine killp k7 ?_
    have p := R.vp (f := .f 7) (v := .s 10) (by ok) (by ok) rfl k7 k10
    rw [at13]
    have : (![0, 0, 0, 0, 1] : E5) ⬝ᵥ vv H D = 0 := by rw [vv, dotv]; ring
    rw [this, mul_zero, zero_add]; exact mul_pos G.D0 p

set_option maxHeartbeats 1600000 in
/-- STEP 12: y12 -/
theorem Real.step12 (R : Real n x h) (hn : 6 ≤ n) (S : St1 n x H D s) : Pm (x (.s 14)) (pt14 H D s) := by
  have G := S.sg
  have k13 := R.step11 hn S
  have g13 := R.g13 hn S
  have onl : ∀ C : E5, C ⬝ᵥ x (.s 2) = 0 → C ⬝ᵥ x (.s 3) = 0 → C ⬝ᵥ x (.s 13) = 0 → C ⬝ᵥ pt14 H D s = 0 := by
    intro C a b c
    obtain ⟨a1, a2⟩ := S.fr.lk C a b
    rw [at14, k13.zero c, p2, dot5c', a1, a2]; ring
  refine R.vstep (f1 := .f 8) (f2 := .f 9) (f3 := .f 14) (f4 := .f 13) (f0 := .f 6)
    (R.if4 (.f 8) (.f 9) (.f 14) (.f 13) (.Z 2) (.Z 1) (.s 6) (.s 0) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl ?_ ?_ ?_ ?_ ?_
  · exact onl _ (R.z (.f 8) (.s 2) (by ok) (by ok) rfl) (R.z (.f 8) (.s 3) (by ok) (by ok) rfl) (R.z (.f 8) (.s 13) (by ok) (by ok) rfl)
  · exact onl _ (R.z (.f 9) (.s 2) (by ok) (by ok) rfl) (R.z (.f 9) (.s 3) (by ok) (by ok) rfl) (R.z (.f 9) (.s 13) (by ok) (by ok) rfl)
  · have a := S.fr.A2.zero (R.z (.f 14) (.A 2) (by ok) (by ok) rfl)
    have b := (Z2s S hn).zero (R.z (.f 14) (.Z 2) (by ok) (by ok) rfl)
    rw [at14, k13.zero (R.z (.f 14) (.s 13) (by ok) (by ok) rfl)]
    rw [dot5c'] at a
    rw [z2, dot5c'] at b
    have : h (.f 14) ⬝ᵥ p2 H D = 0 := by rw [p2, dot5c']; linear_combination b - a
    rw [this]; ring
  · refine kill g13 ?_
    rw [at14]; ring
  · refine killp (R.f6 hn S.fr) ?_
    rw [at14, R.vz (f := .f 6) (v := .s 13) (by ok) (by ok) rfl (R.f6 hn S.fr) k13, mul_zero, sub_zero]
    have p := R.vp (f := .f 13) (v := .s 13) (by ok) (by ok) rfl g13 k13
    have : (![1, -1, 0, 0, 0] : E5) ⬝ᵥ p2 H D = D := by rw [p2, dotv]; ring
    rw [this]; exact mul_pos p G.D0
end

end HubS
end PT4
