/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Caps.Defs
public import Library.Caps.Level
public import Library.Caps.Combinatorics
public import Library.Caps.Kernel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Let n >= 7 and theta = 2 pi/n. For t in Z/n let ang(t) = t theta, with t in 0, ..., n-1. The level is A(k) = cos(theta/2) - cos(ang(k) - theta/2). E is a real vector space with vectors V_i (i in Z/n) and o, and G_(t,r) are linear forms, some of them valid (ok). It is assumed that for each i there is a c > 0 with G_(t,r)(V_i) = G_(t,r)(o) c A(t-i) at all valid cells.

A_shift. A(t) = cos(theta/2) - cos(ang(t) - theta/2) by definition. For A(t-1) use the value of the form of the cell (t,t) at the first polygon vertex number 1 (T_points): it is cos(theta/2) - cos(ang(t)) cos(3 theta/2) - sin(ang(t)) sin(3 theta/2) = cos(theta/2) - cos(ang(t) - 3 theta/2).

two_vec. Put x = theta/2. Let c0 and c1 be the constants for i = 0 and i = 1. Put W0 = V_0/c0 - cos(x) o and W1 = V_1/c1 - cos(x) o. By A_shift, at each valid cell
G(W0) = -G(o) cos(ang(t) - x) and G(W1) = -G(o) cos(ang(t) - 3x).
Since n >= 7, 0 < 2x < pi, so sin(2x) is not 0. Put
Y1 = (sin(3x) W0 - sin(x) W1)/sin(2x) and Y2 = (cos(x) W1 - cos(3x) W0)/sin(2x).
Expand cos(ang - x) and cos(ang - 3x) by the addition formula and use sin(3x) cos(x) - cos(3x) sin(x) = sin(2x). In sin(3x) cos(ang - x) - sin(x) cos(ang - 3x) the coefficient of cos(ang) is sin(2x) and the coefficient of sin(ang) is 0. In cos(x) cos(ang - 3x) - cos(3x) cos(ang - x) the coefficient of cos(ang) is 0 and the coefficient of sin(ang) is sin(2x). So G(Y1) = -G(o) cos(ang(t)) and G(Y2) = -G(o) sin(ang(t)).

=== STATEMENTS
* two_vec : Let n >= 7, let E be a real vector space, let G_(t,r) (t, r in Z/n) be linear forms on E, let ok be any predicate on the cells, let V_i (i in Z/n) and o be vectors of E. Assume that for each i there is a real c > 0 such that G_(t,r)(V_i) = G_(t,r)(o) (c A(t-i)) for all cells (t,r) with ok(t,r), where A(k) = cos(theta/2) - cos(ang(k) - theta/2), theta = 2 pi/n and ang(k) = k theta for the representative k in 0, ..., n-1. Then there are vectors Y1 and Y2 in E such that G_(t,r)(Y1) = -(G_(t,r)(o) cos(ang(t))) and G_(t,r)(Y2) = -(G_(t,r)(o) sin(ang(t))) for all cells with ok(t,r).
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4.Cap

section

variable {n : ℕ} [NeZero n] {κ : Type}

/-- the level of residue t - 0 and t - 1 by the angle of t -/
theorem A_shift (hn : 1 < n) (t : ZMod n) : A (t - 0) = Real.cos (th n / 2) - Real.cos (ang t - th n / 2) ∧
    A (t - 1) = Real.cos (th n / 2) - Real.cos (ang t - 3 * (th n / 2)) := by
  refine ⟨by rw [sub_zero, A], ?_⟩
  have h := (T_points (n := n) (t, t) 1).1
  rw [← h, T_apply]
  have h1 : ang (1 : ZMod n) = th n := by
    have : Fact (1 < n) := ⟨hn⟩
    rw [ang, ZMod.val_one]; simp
  simp only [VE, h1, Matrix.cons_val]
  rw [show ang t - 3 * (th n / 2) = ang t - (th n + th n / 2) by ring, Real.cos_sub]
  ring

/-- vectors with the values -cos and -sin of the angle -/
theorem two_vec (hn : 7 ≤ n) {E : Type} [AddCommGroup E] [Module ℝ E] {G : ZMod n → ZMod n → Dual ℝ E} {ok : ZMod n → ZMod n → Prop} (V : ZMod n → E) (o : E)
    (hV : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ t r, ok t r → G t r (V i) = G t r o * (c * A (t - i))) :
    ∃ Y1 Y2 : E, ∀ t r, ok t r → G t r Y1 = - (G t r o * Real.cos (ang t)) ∧ G t r Y2 = - (G t r o * Real.sin (ang t)) := by
  obtain ⟨c0, p0, h0⟩ := hV 0
  obtain ⟨c1, p1, h1⟩ := hV 1
  obtain ⟨x, hx⟩ : ∃ x, x = th n / 2 := ⟨_, rfl⟩
  have hs : Real.sin (2 * x) ≠ 0 := by
    have hnr : (7 : ℝ) ≤ n := by exact_mod_cast hn
    have e : 2 * x = 2 * Real.pi / n := by rw [hx, th]; ring
    rw [e]
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  -- values of W0 = V0/c0 - cos x o and W1 = V1/c1 - cos x o
  have w0 : ∀ t r, ok t r → G t r (c0⁻¹ • V 0 - Real.cos x • o) = - (G t r o * Real.cos (ang t - x)) := by
    intro t r h
    rw [map_sub, map_smul, map_smul, h0 t r h, (A_shift (by omega) t).1, ← hx, smul_eq_mul, smul_eq_mul]
    field_simp; ring
  have w1 : ∀ t r, ok t r → G t r (c1⁻¹ • V 1 - Real.cos x • o) = - (G t r o * Real.cos (ang t - 3 * x)) := by
    intro t r h
    rw [map_sub, map_smul, map_smul, h1 t r h, (A_shift (by omega) t).2, ← hx, smul_eq_mul, smul_eq_mul]
    field_simp; ring
  have e3 : 3 * x = 2 * x + x := by ring
  have hs2 : Real.sin (3 * x) * Real.cos x - Real.cos (3 * x) * Real.sin x = Real.sin (2 * x) := by
    rw [← Real.sin_sub]; congr 1; ring
  refine ⟨(Real.sin (2 * x))⁻¹ • (Real.sin (3 * x) • (c0⁻¹ • V 0 - Real.cos x • o) - Real.sin x • (c1⁻¹ • V 1 - Real.cos x • o)),
    (Real.sin (2 * x))⁻¹ • (Real.cos x • (c1⁻¹ • V 1 - Real.cos x • o) - Real.cos (3 * x) • (c0⁻¹ • V 0 - Real.cos x • o)), fun t r h => ⟨?_, ?_⟩⟩
  · rw [map_smul, map_sub, map_smul, map_smul, w0 t r h, w1 t r h, Real.cos_sub, Real.cos_sub]
    simp only [smul_eq_mul]
    rw [inv_mul_eq_iff_eq_mul₀ hs, ← hs2]; ring
  · rw [map_smul, map_sub, map_smul, map_smul, w0 t r h, w1 t r h, Real.cos_sub, Real.cos_sub]
    simp only [smul_eq_mul]
    rw [inv_mul_eq_iff_eq_mul₀ hs, ← hs2]; ring

end

end PT4.Cap
