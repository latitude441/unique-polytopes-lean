/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Caps.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 3.1 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" (theorem cap_sign). The Lean statement has the bound n >= 7 and uses positive multiples of the homogeneous vectors (point, 1) of the five caps.

Objects. n >= 1 is an integer, th = 2 pi / n, and for a residue t modulo n, ang(t) = (the representative of t in 0, ..., n-1) times th. A cell is a pair s = (t, r) of residues. Its form on R^5 is
  T_s(x) = x4 - cos(ang t) x0 - sin(ang t) x1 - cos(ang r) x2 - sin(ang r) x3.
The vectors are VE_i = (cos(ang i + th/2), sin(ang i + th/2), 0, 0, cos(th/2)), VC_i = (cos ang i, sin ang i, 0, 0, cos th), and UE_j, UC_j, which are the same with the nonzero coordinates in the second plane; ctr = (0,0,0,0,1). The levels are A(k) = cos(th/2) - cos(ang k - th/2) and M(k) = cos th - cos(ang k). The numbers are p = 1 - cos th, q = cos th - cos 2th and Q = cos(th/2) - cos(3th/2). The caps with centre (i, j) are
  D = p VE_i + Q UC_j,  D' = Q VC_i + p UE_j,  X = p VC_i + q UC_j,  X' = q VC_i + p UC_j,  O = VC_i + UC_j + p ctr.
Since Q = 2p cos(th/2) and q = p(1 + 2 cos th), these are positive multiples of the printed points with last coordinate 1. InHole and InBd are given by the lists of offsets of the printed table:
  D: hole (0,0),(1,0); rim (-1,0),(2,0),(0,1),(0,-1),(1,1),(1,-1).
  X: hole (0,0),(1,0),(-1,0),(0,1),(0,-1); rim (2,0),(-2,0),(1,1),(1,-1),(-1,1),(-1,-1).
  O: hole (0,0); rim (1,0),(-1,0),(0,1),(0,-1).
D' and X' have the lists of D and X with the two coordinates exchanged.

Angles. n th = 2 pi (n_th) and th > 0 (th_pos). If the integer z has the residue k, then ang k - z th is an integer multiple of n th = 2 pi (ang_int). So A(k) = cos(th/2) - cos(z th - th/2) and M(k) = cos th - cos(z th) for each such z (A_int, M_int), and ang(a - b) = ang a - ang b modulo 2 pi (ang_sub).

level_pos. For n >= 7 we have 7 th <= 2 pi, so th < pi/2 and 3th/2 < pi. So cos th > 0 and cos(th/2) > 0. The cosine is strictly decreasing on [0, pi] (cos_lt). So p = 1 - cos th > 0 and Q > 0. With c = cos th, q = c - 2c^2 + 1 = p + 2cp > p.

level_A. For k = 0 and k = 1 take z = 0 and 1: cos(z th - th/2) = cos(th/2), so A = 0. For k = -1 and k = 2 take z = -1 and 2: the cosine is cos(3th/2), so A = Q. For the other k let z be the representative of k of least absolute value, so -n < 2z <= n. Then z >= 3 or z <= -2. So the absolute value of z th - th/2 is larger than 3th/2 and at most pi: for z >= 3 it is z th - th/2 >= 5th/2 and < n th/2 = pi, and for z <= -2 it is -z th + th/2 >= 5th/2 and, since -2z <= n - 1, at most n th / 2 = pi. The cosine is smaller than cos(3th/2), and A(k) > Q.

level_M. In the same way M(0) = -p, M(1) = M(-1) = 0, M(2) = M(-2) = q, and M(k) > q for all other k, as the representative z has |z| >= 3 and |z| th <= pi. A_cases and M_cases put these values into one list of cases.

T_points. By the addition theorem cos(ang t - ang i - th/2) = cos(ang t) cos(ang i + th/2) + sin(ang t) sin(ang i + th/2), and ang t - ang i can be replaced by ang(t - i). So T_s(VE_i) = A(t - i). The formula for VC_i is the same without th/2, and the second plane is similar. T_s(ctr) = 1 by the definition.

cap_sign. Let the centre be (i, j), a = t - i and b = r - j. By T_points,
  T_s(D) = p A(a) + Q M(b),   T_s(D') = Q M(a) + p A(b),
  T_s(X) = p M(a) + q M(b),   T_s(X') = q M(a) + p M(b),
  T_s(O) = M(a) + M(b) + p.
D: in the hole a is 0 or 1 and b = 0, so the value is -Qp < 0. On the rim, either a is -1 or 2 and b = 0, with the value pQ - Qp = 0, or a is 0 or 1 and b = 1 or -1, with the value 0. For all other cells: A >= 0 always. If b is not 0, 1, -1, then M(b) >= q > 0 and the value is positive. If b = 1 or -1, then a is not 0 or 1, so A(a) > 0 and M(b) = 0. If b = 0, then a is none of 0, 1, -1, 2, so A(a) > Q and the value is p(A(a) - Q) > 0. This case split is the lemma pos_D. D' is the same with the coordinates exchanged.
X: in the hole (a, b) is (0,0), with the value -p(p + q); (1,0) or (-1,0), with the value -pq; or (0,1), (0,-1), with the value -p^2. All are negative. On the rim (2,0), (-2,0) give pq - qp = 0, and a, b in {1, -1} give 0. For the other cells the lemma pos_X applies with p < q: either M(a) >= 0 and M(b) > 0; or M(a) > 0 and M(b) >= 0; or a = 0 and M(b) >= q, with the value at least -p^2 + q^2 > 0; or b = 0 and M(a) > q, with the value more than pq - qp = 0. X' is the same with the coordinates exchanged.
O: at (0,0) the value is -p < 0. At (1,0), (-1,0), (0,1), (0,-1) it is 0 - p + p = 0. For all other cells, if one of a, b is 0, then the other has M >= q > 0 and the value is at least q; if neither is 0, then both M are >= 0 and the value is at least p > 0.

The other results of the file.
The module Level of the capped free sums of two regular n-gons: the levels A, M of a residue, the values of a cell form at the basic points, the signs of a cell form at a cap.
(0) ang(k) and z th differ by a multiple of 2 pi for each integer z with residue k, because n th = 2 pi. So A(k) = cos(th/2) - cos(z th - th/2), M(k) = cos th - cos(z th).
(1) Let z be the representative of k with -n < 2z <= n. Then |z| th and |2z - 1| th/2 are in [0, pi], where cos is strictly decreasing. |2z - 1| is 1 for z = 0, 1, it is 3 for z = -1, 2, and it is at least 5 for all other z; |z| is 0, 1, 2 for z = 0, +-1, +-2 and at least 3 for all other z. This gives level_A and level_M. Also q - p = 2 cos th (1 - cos th) > 0, because 0 < th < pi/2 for n >= 7.
(2) T(t,r)(VE i) = cos(th/2) - cos(ang t - ang i - th/2) = A(t - i) by cos(a - b) = cos a cos b + sin a sin b and (0). The other points are the same.
(3) With a = t - i, b = r - j the value of the form at a cap is p A(a) + Q M(b) for D, Q M(a) + p A(b) for D', p M(a) + q M(b) for X, q M(a) + p M(b) for X', M(a) + M(b) + p for O. By (1) A has the three cases 0, Q, > Q and M has the four cases -p, 0, q, > q. Each pair of cases is a hole cell, a boundary cell, or gives a positive value, because 0 < p < q and 0 < Q.

Notes on the statements. The definitions are those (imported, not changed). The theorems hold for each n >= 7 and for real cosines; no numerical table and no computation enters. T_points needs only n /= 0.

=== STATEMENTS
* n_th : For every integer n >= 1, n times th(n) = 2 pi, where th(n) = 2 pi / n.
  Reader verdict: FAITHFUL
* ang_sub : For n >= 1 and residues a, b modulo n there is an integer m with ang(a - b) = ang(a) - ang(b) + m (2 pi). Here ang(t) = (the representative of t in 0, ..., n-1) times 2 pi / n.
  Reader verdict: FAITHFUL
* th_pos : For every integer n >= 1, 0 < th(n) = 2 pi / n.
  Reader verdict: FAITHFUL
* level_pos : For every integer n >= 7, with th = 2 pi / n: 0 < p, p < q, 0 < Q, 0 < cos th and 0 < cos(th/2), where p = 1 - cos th, q = cos th - cos(2 th), Q = cos(th/2) - cos(3 th/2).
  Reader verdict: FAITHFUL
* level_A : Let n >= 7 and k a residue modulo n, th = 2 pi / n, A(k) = cos(th/2) - cos(ang(k) - th/2), Q = cos(th/2) - cos(3 th/2). If k = 0 or k = 1, then A(k) = 0. If k = -1 or k = 2, then A(k) = Q. If k is none of 0, 1, -1, 2, then Q < A(k).
  Reader verdict: FAITHFUL
* T_points : For n >= 1, a cell s = (s1, s2) of residues modulo n and a residue i: T_s(VE_i) = A(s1 - i), T_s(VC_i) = M(s1 - i), T_s(UE_i) = A(s2 - i), T_s(UC_i) = M(s2 - i) and T_s(ctr) = 1. Here T_s(x) = x4 - cos(ang s1) x0 - sin(ang s1) x1 - cos(ang s2) x2 - sin(ang s2) x3 on R^5, A(k) = cos(th/2) - cos(ang k - th/2), M(k) = cos th - cos(ang k), VE_i = (cos(ang i + th/2), sin(ang i + th/2), 0, 0, cos(th/2)), VC_i = (cos ang i, sin ang i, 0, 0, cos th), UE_i and UC_i are the same vectors with the first two coordinates moved to the places 2 and 3, and ctr = (0,0,0,0,1).
  Reader verdict: FAITHFUL
* cap_sign : Let n >= 7, let k be one of the five kinds D, D', X, X', O, let c = (i, j) be a centre and s a cell (pairs of residues modulo n), and let cap(k, c) be the vector of R^5: p VE_i + Q UC_j for D, Q VC_i + p UE_j for D', p VC_i + q UC_j for X, q VC_i + p UC_j for X', VC_i + UC_j + p ctr for O. If s is in the hole of the cap, then T_s(cap) < 0. If s is in the rim, then T_s(cap) = 0. If s is neither in the hole nor in the rim, then T_s(cap) > 0. The hole and the rim are the sets of the cells (i + e1, j + e2), with (e1, e2) in the lists: D: hole (0,0), (1,0), rim (-1,0), (2,0), (0,1), (0,-1), (1,1), (1,-1); D': hole (0,0), (0,1), rim (0,-1), (0,2), (1,0), (-1,0), (1,1), (-1,1); X: hole (0,0), (1,0), (-1,0), (0,1), (0,-1), rim (2,0), (-2,0), (1,1), (1,-1), (-1,1), (-1,-1); X': the same hole as X, rim (0,2), (0,-2), (1,1), (1,-1), (-1,1), (-1,-1); O: hole (0,0), rim (1,0), (-1,0), (0,1), (0,-1).
  Reader verdict: FAITHFUL
* level_M : For n >= 7: the values of the levels A and M at each residue (0, Q or more than Q; -p, 0, q or more than q), the values of the form of a cell at the polygon vertices, and the sign of the form of a cell at a cap: negative in the hole, zero on the boundary, positive at every other cell.
* ang_int : The angle of the residue of an integer, up to full turns
* cos_lt : Cos is strictly decreasing on [0, pi]
* pos_D : The sign of p A + Q M
* pos_X : The sign of p M + q M'
-/

/-! # Caps: level

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4.Cap

namespace Level

variable {n : ℕ} [NeZero n]

theorem n_th : (n : ℝ) * th n = 2 * Real.pi := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  unfold th
  field_simp

/-- the angle of the residue of an integer, up to full turns -/
theorem ang_int (z : ℤ) (k : ZMod n) (h : (z : ZMod n) = k) : ∃ m : ℤ, ang k = z * th n + m * (2 * Real.pi) := by
  have h1 : (((k.val : ℤ) - z : ℤ) : ZMod n) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, h, sub_self]
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 h1
  refine ⟨m, ?_⟩
  have h2 : (k.val : ℝ) - z = n * m := by exact_mod_cast hm
  unfold ang
  rw [← n_th (n := n)]
  linear_combination (th n) * h2

theorem A_int (z : ℤ) (k : ZMod n) (h : (z : ZMod n) = k) : A k = Real.cos (th n / 2) - Real.cos (z * th n - th n / 2) := by
  obtain ⟨m, hm⟩ := ang_int z k h
  unfold A
  rw [hm, show (z : ℝ) * th n + m * (2 * Real.pi) - th n / 2 = (z * th n - th n / 2) + m * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]

theorem M_int (z : ℤ) (k : ZMod n) (h : (z : ZMod n) = k) : M k = Real.cos (th n) - Real.cos (z * th n) := by
  obtain ⟨m, hm⟩ := ang_int z k h
  unfold M
  rw [hm, Real.cos_add_int_mul_two_pi]

/-- the angle of a difference, up to full turns -/
theorem ang_sub (a b : ZMod n) : ∃ m : ℤ, ang (a - b) = ang a - ang b + m * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := ang_int ((a.val : ℤ) - (b.val : ℤ)) (a - b) (by push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])
  refine ⟨m, ?_⟩
  rw [hm]
  unfold ang
  push_cast
  ring

theorem th_pos : 0 < th n := by
  have h : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold th
  have := Real.pi_pos
  positivity

/-- cos is strictly decreasing on [0, pi] -/
theorem cos_lt {x y : ℝ} (h0 : 0 ≤ x) (h : x < y) (h1 : y ≤ Real.pi) : Real.cos y < Real.cos x :=
  Real.strictAntiOn_cos ⟨h0, h.le.trans h1⟩ ⟨h0.trans h.le, h1⟩ h

end Level

open Level

section

variable {n : ℕ} [NeZero n]

theorem level_pos (hn : 7 ≤ n) : 0 < p n ∧ p n < q n ∧ 0 < Q n ∧ 0 < Real.cos (th n) ∧ 0 < Real.cos (th n / 2) := by
  have ht := th_pos (n := n)
  have hnt := n_th (n := n)
  have h7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have h7t : 7 * th n ≤ 2 * Real.pi := by nlinarith
  have c1 : 0 < Real.cos (th n) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c2 : 0 < Real.cos (th n / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hp : 0 < p n := by
    have := cos_lt (le_refl 0) ht (by linarith)
    rw [Real.cos_zero] at this
    unfold p
    linarith
  refine ⟨hp, ?_, ?_, c1, c2⟩
  · have h2 := Real.cos_two_mul (th n)
    have h3 := mul_pos c1 hp
    unfold p at h3 ⊢
    unfold q
    rw [h2]
    nlinarith
  · have := cos_lt (x := th n / 2) (y := 3 * th n / 2) (by linarith) (by linarith) (by linarith)
    unfold Q
    linarith

theorem level_A (hn : 7 ≤ n) (k : ZMod n) : ((k = 0 ∨ k = 1) → A k = 0) ∧ ((k = -1 ∨ k = 2) → A k = Q n) ∧
    (¬ (k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2) → Q n < A k) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h)
    · rw [A_int 0 k (by rw [h]; simp), show ((0 : ℤ) : ℝ) * th n - th n / 2 = -(th n / 2) by push_cast; ring, Real.cos_neg, sub_self]
    · rw [A_int 1 k (by rw [h]; simp), show ((1 : ℤ) : ℝ) * th n - th n / 2 = th n / 2 by push_cast; ring, sub_self]
  · rintro (h | h)
    · rw [A_int (-1) k (by rw [h]; simp), show ((-1 : ℤ) : ℝ) * th n - th n / 2 = -(3 * th n / 2) by push_cast; ring, Real.cos_neg, Q]
    · rw [A_int 2 k (by rw [h]; simp), show ((2 : ℤ) : ℝ) * th n - th n / 2 = 3 * th n / 2 by push_cast; ring, Q]
  · intro h
    push Not at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    have hz : ((k.valMinAbs : ℤ) : ZMod n) = k := ZMod.coe_valMinAbs k
    have hb := ZMod.valMinAbs_mem_Ioc k
    obtain ⟨b1, b2⟩ := hb
    generalize k.valMinAbs = z at hz b1 b2
    have e0 : z ≠ 0 := by rintro rfl; exact h0 (by rw [← hz]; simp)
    have e1 : z ≠ 1 := by rintro rfl; exact h1 (by rw [← hz]; simp)
    have e2 : z ≠ -1 := by rintro rfl; exact h2 (by rw [← hz]; simp)
    have e3 : z ≠ 2 := by rintro rfl; exact h3 (by rw [← hz]; simp)
    have ht := th_pos (n := n)
    have hnt := n_th (n := n)
    rw [A_int z k hz, Q]
    have key : Real.cos (z * th n - th n / 2) < Real.cos (3 * th n / 2) := by
      rcases (by omega : 3 ≤ z ∨ z ≤ -2) with hc | hc
      · have r1 : (3 : ℝ) ≤ z := by exact_mod_cast hc
        have r2 : (z : ℝ) * 2 ≤ n := by exact_mod_cast b2
        exact cos_lt (by linarith) (by nlinarith) (by nlinarith)
      · have r1 : (z : ℝ) ≤ -2 := by exact_mod_cast hc
        have r2 : -(n : ℝ) + 1 ≤ z * 2 := by
          have : -(n : ℤ) + 1 ≤ z * 2 := by omega
          exact_mod_cast this
        rw [← Real.cos_neg (z * th n - th n / 2)]
        exact cos_lt (by linarith) (by nlinarith) (by nlinarith)
    linarith

theorem level_M (hn : 7 ≤ n) (k : ZMod n) : (k = 0 → M k = - p n) ∧ ((k = 1 ∨ k = -1) → M k = 0) ∧ ((k = 2 ∨ k = -2) → M k = q n) ∧
    (¬ (k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2) → q n < M k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rw [M_int 0 k (by rw [h]; simp), p]
    simp
  · rintro (h | h)
    · rw [M_int 1 k (by rw [h]; simp)]
      simp
    · rw [M_int (-1) k (by rw [h]; simp)]
      simp
  · rintro (h | h)
    · rw [M_int 2 k (by rw [h]; simp), q]
      push_cast
      ring
    · rw [M_int (-2) k (by rw [h]; simp), q, show ((-2 : ℤ) : ℝ) * th n = -(2 * th n) by push_cast; ring, Real.cos_neg]
  · intro h
    push Not at h
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    have hz : ((k.valMinAbs : ℤ) : ZMod n) = k := ZMod.coe_valMinAbs k
    have hb := ZMod.valMinAbs_mem_Ioc k
    obtain ⟨b1, b2⟩ := hb
    generalize k.valMinAbs = z at hz b1 b2
    have e0 : z ≠ 0 := by rintro rfl; exact h0 (by rw [← hz]; simp)
    have e1 : z ≠ 1 := by rintro rfl; exact h1 (by rw [← hz]; simp)
    have e2 : z ≠ -1 := by rintro rfl; exact h2 (by rw [← hz]; simp)
    have e3 : z ≠ 2 := by rintro rfl; exact h3 (by rw [← hz]; simp)
    have e4 : z ≠ -2 := by rintro rfl; exact h4 (by rw [← hz]; simp)
    have ht := th_pos (n := n)
    have hnt := n_th (n := n)
    rw [M_int z k hz, q]
    have key : Real.cos (z * th n) < Real.cos (2 * th n) := by
      rcases (by omega : 3 ≤ z ∨ z ≤ -3) with hc | hc
      · have r1 : (3 : ℝ) ≤ z := by exact_mod_cast hc
        have r2 : (z : ℝ) * 2 ≤ n := by exact_mod_cast b2
        exact cos_lt (by linarith) (by nlinarith) (by nlinarith)
      · have r1 : (z : ℝ) ≤ -3 := by exact_mod_cast hc
        have r2 : -(n : ℝ) ≤ z * 2 := by
          have : -(n : ℤ) ≤ z * 2 := by omega
          exact_mod_cast this
        rw [← Real.cos_neg (z * th n)]
        exact cos_lt (by linarith) (by nlinarith) (by nlinarith)
    linarith

theorem T_points (s : Cl n) (i : ZMod n) : T s (VE i) = A (s.1 - i) ∧ T s (VC i) = M (s.1 - i) ∧ T s (UE i) = A (s.2 - i) ∧
    T s (UC i) = M (s.2 - i) ∧ T s ctr = 1 := by
  have hA : ∀ a : ZMod n, A (a - i) = Real.cos (th n / 2) - Real.cos (ang a) * Real.cos (ang i + th n / 2) - Real.sin (ang a) * Real.sin (ang i + th n / 2) := by
    intro a
    obtain ⟨m, hm⟩ := ang_sub a i
    unfold A
    rw [hm, show ang a - ang i + m * (2 * Real.pi) - th n / 2 = (ang a - (ang i + th n / 2)) + m * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi, Real.cos_sub]
    ring
  have hM : ∀ a : ZMod n, M (a - i) = Real.cos (th n) - Real.cos (ang a) * Real.cos (ang i) - Real.sin (ang a) * Real.sin (ang i) := by
    intro a
    obtain ⟨m, hm⟩ := ang_sub a i
    unfold M
    rw [hm, Real.cos_add_int_mul_two_pi, Real.cos_sub]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hA, T_apply]; simp [VE]
  · rw [hM, T_apply]; simp [VC]
  · rw [hA, T_apply]; simp [UE]
  · rw [hM, T_apply]; simp [UC]
  · rw [T_apply]; simp [ctr]

namespace Level

theorem eq_shift (c s : Cl n) (e : ℤ × ℤ) : s = shift c e ↔ s.1 - c.1 = (e.1 : ZMod n) ∧ s.2 - c.2 = (e.2 : ZMod n) := by
  unfold shift
  rw [Prod.ext_iff, sub_eq_iff_eq_add', sub_eq_iff_eq_add']

theorem A_cases (hn : 7 ≤ n) (k : ZMod n) : ((k = 0 ∨ k = 1) ∧ A k = 0) ∨ ((k = -1 ∨ k = 2) ∧ A k = Q n) ∨ Q n < A k := by
  have h := level_A hn k
  tauto

theorem M_cases (hn : 7 ≤ n) (k : ZMod n) : (k = 0 ∧ M k = - p n) ∨ ((k = 1 ∨ k = -1) ∧ M k = 0) ∨ ((k = 2 ∨ k = -2) ∧ M k = q n) ∨ q n < M k := by
  have h := level_M hn k
  tauto

/-- the sign of p A + Q M -/
theorem pos_D {P q' Q' a m : ℝ} (hP : 0 < P) (hq : P < q') (hQ : 0 < Q') (ha : 0 ≤ a) (hm : 0 < m ∨ (m = 0 ∧ 0 < a) ∨ (m = -P ∧ Q' < a)) : 0 < P * a + Q' * m := by
  rcases hm with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have := mul_pos hQ h
    have := mul_nonneg hP.le ha
    linarith
  · have := mul_pos hP h
    linarith
  · have := mul_pos hP (sub_pos.2 h)
    nlinarith

/-- the sign of p M + q M' -/
theorem pos_X {P q' a b : ℝ} (hP : 0 < P) (hq : P < q') (h : (0 ≤ a ∧ 0 < b) ∨ (0 < a ∧ 0 ≤ b) ∨ (a = -P ∧ q' ≤ b) ∨ (q' < a ∧ b = -P)) : 0 < P * a + q' * b := by
  have hq0 := hP.trans hq
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩
  · have := mul_pos hq0 h2
    have := mul_nonneg hP.le h1
    linarith
  · have := mul_pos hP h1
    have := mul_nonneg hq0.le h2
    linarith
  · have := mul_le_mul_of_nonneg_left h hq0.le
    nlinarith
  · have := mul_pos hP (sub_pos.2 h)
    nlinarith

end Level

set_option maxHeartbeats 1000000 in
theorem cap_sign (hn : 7 ≤ n) (k : Kind) (c s : Cl n) : (InHole k c s → T s (cap k c) < 0) ∧ (InBd k c s → T s (cap k c) = 0) ∧
    (¬ InHole k c s → ¬ InBd k c s → 0 < T s (cap k c)) := by
  obtain ⟨hp, hpq, hQ, -, -⟩ := level_pos (n := n) hn
  have hq := hp.trans hpq
  have hpp := mul_pos hp hp
  have hpq' := mul_pos hp hq
  have hpQ := mul_pos hp hQ
  obtain ⟨a1, a2, -⟩ := level_A hn (s.1 - c.1)
  obtain ⟨b1, b2, -⟩ := level_A hn (s.2 - c.2)
  obtain ⟨m0, m1, m2, -⟩ := level_M hn (s.1 - c.1)
  obtain ⟨l0, l1, l2, -⟩ := level_M hn (s.2 - c.2)
  have ca := A_cases hn (s.1 - c.1)
  have cb := A_cases hn (s.2 - c.2)
  have cm := M_cases hn (s.1 - c.1)
  have cl := M_cases hn (s.2 - c.2)
  obtain ⟨t1, t2, -, -, t5⟩ := T_points s c.1
  obtain ⟨-, -, t3, t4, -⟩ := T_points s c.2
  cases k <;>
    simp only [InHole, InBd, Kind.hole, Kind.bd, cap, map_add, map_smul, smul_eq_mul, t1, t2, t3, t4, t5, eq_shift, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  · -- D
    refine ⟨?_, ?_, ?_⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [a1 (.inl h), l0 h']; nlinarith
      · rw [a1 (.inr h), l0 h']; nlinarith
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [a2 (.inl h), l0 h']; ring
      · rw [a2 (.inr h), l0 h']; ring
      · rw [a1 (.inl h), l1 (.inl h')]; ring
      · rw [a1 (.inl h), l1 (.inr h')]; ring
      · rw [a1 (.inr h), l1 (.inl h')]; ring
      · rw [a1 (.inr h), l1 (.inr h')]; ring
    · intro h1 h2
      clear a1 a2 b1 b2 m0 m1 m2 l0 l1 l2 cb cm
      apply pos_D hp hpq hQ
      · rcases ca with ⟨-, h⟩ | ⟨-, h⟩ | h <;> linarith
      · rcases cl with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | e
        · right; right
          refine ⟨e, ?_⟩
          tauto
        · right; left
          refine ⟨e, ?_⟩
          rcases ca with ⟨h', -⟩ | ⟨-, h'⟩ | h'
          · tauto
          · linarith
          · linarith
        · left; linarith
        · left; linarith
  · -- D'
    refine ⟨?_, ?_, ?_⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [m0 h, b1 (.inl h')]; nlinarith
      · rw [m0 h, b1 (.inr h')]; nlinarith
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [m0 h, b2 (.inl h')]; ring
      · rw [m0 h, b2 (.inr h')]; ring
      · rw [m1 (.inl h), b1 (.inl h')]; ring
      · rw [m1 (.inr h), b1 (.inl h')]; ring
      · rw [m1 (.inl h), b1 (.inr h')]; ring
      · rw [m1 (.inr h), b1 (.inr h')]; ring
    · intro h1 h2
      clear a1 a2 b1 b2 m0 m1 m2 l0 l1 l2 ca cl
      rw [add_comm]
      apply pos_D hp hpq hQ
      · rcases cb with ⟨-, h⟩ | ⟨-, h⟩ | h <;> linarith
      · rcases cm with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | e
        · right; right
          refine ⟨e, ?_⟩
          tauto
        · right; left
          refine ⟨e, ?_⟩
          rcases cb with ⟨h', -⟩ | ⟨-, h'⟩ | h'
          · tauto
          · linarith
          · linarith
        · left; linarith
        · left; linarith
  · -- X
    refine ⟨?_, ?_, ?_⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [m0 h, l0 h']; nlinarith
      · rw [m1 (.inl h), l0 h']; nlinarith
      · rw [m1 (.inr h), l0 h']; nlinarith
      · rw [m0 h, l1 (.inl h')]; nlinarith
      · rw [m0 h, l1 (.inr h')]; nlinarith
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [m2 (.inl h), l0 h']; ring
      · rw [m2 (.inr h), l0 h']; ring
      · rw [m1 (.inl h), l1 (.inl h')]; ring
      · rw [m1 (.inl h), l1 (.inr h')]; ring
      · rw [m1 (.inr h), l1 (.inl h')]; ring
      · rw [m1 (.inr h), l1 (.inr h')]; ring
    · intro h1 h2
      clear a1 a2 b1 b2 m0 m1 m2 l0 l1 l2 ca cb
      apply pos_X hp hpq
      rcases cm with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | e <;> rcases cl with ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | e' <;>
        first
          | (left; constructor <;> linarith)
          | (right; left; constructor <;> linarith)
          | (right; right; left; constructor <;> linarith)
          | (right; right; right; constructor <;> linarith)
          | (exfalso; (first | (apply h1; simp only [h, h', and_self, true_or, or_true]; done) | (apply h2; simp only [h, h', and_self, true_or, or_true]; done)))
          | (exfalso; rcases h with h | h <;> (first | (apply h1; simp only [h, h', and_self, true_or, or_true]; done) | (apply h2; simp only [h, h', and_self, true_or, or_true]; done)))
          | (exfalso; rcases h' with h' | h' <;> (first | (apply h1; simp only [h, h', and_self, true_or, or_true]; done) | (apply h2; simp only [h, h', and_self, true_or, or_true]; done)))
          | (exfalso; rcases h with h | h <;> rcases h' with h' | h' <;> (first | (apply h1; simp only [h, h', and_self, true_or, or_true]; done) | (apply h2; simp only [h, h', and_self, true_or, or_true]; done)))
  · -- X'
    refine ⟨?_, ?_, ?_⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [m0 h, l0 h']; nlinarith
      · rw [m1 (.inl h), l0 h']; nlinarith
      · rw [m1 (.inr h), l0 h']; nlinarith
      · rw [m0 h, l1 (.inl h')]; nlinarith
      · rw [m0 h, l1 (.inr h')]; nlinarith
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [m0 h, l2 (.inl h')]; ring
      · rw [m0 h, l2 (.inr h')]; ring
      · rw [m1 (.inl h), l1 (.inl h')]; ring
      · rw [m1 (.inl h), l1 (.inr h')]; ring
      · rw [m1 (.inr h), l1 (.inl h')]; ring
      · rw [m1 (.inr h), l1 (.inr h')]; ring
    · intro h1 h2
      clear a1 a2 b1 b2 m0 m1 m2 l0 l1 l2 ca cb
      rw [add_comm]
      apply pos_X hp hpq
      rcases cm with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | e <;> rcases cl with ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | e' <;>
        first
          | (left; constructor <;> linarith)
          | (right; left; constructor <;> linarith)
          | (right; right; left; constructor <;> linarith)
          | (right; right; right; constructor <;> linarith)
          | (exfalso; (first | (apply h1; simp only [h, h', and_self, true_or, or_true]; done) | (apply h2; simp only [h, h', and_self, true_or, or_true]; done)))
          | (exfalso; rcases h with h | h <;> (first | (apply h1; simp only [h, h', and_self, true_or, or_true]; done) | (apply h2; simp only [h, h', and_self, true_or, or_true]; done)))
          | (exfalso; rcases h' with h' | h' <;> (first | (apply h1; simp only [h, h', and_self, true_or, or_true]; done) | (apply h2; simp only [h, h', and_self, true_or, or_true]; done)))
          | (exfalso; rcases h with h | h <;> rcases h' with h' | h' <;> (first | (apply h1; simp only [h, h', and_self, true_or, or_true]; done) | (apply h2; simp only [h, h', and_self, true_or, or_true]; done)))
  · -- O
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h, h'⟩
      rw [m0 h, l0 h']; linarith
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [m1 (.inl h), l0 h']; ring
      · rw [m1 (.inr h), l0 h']; ring
      · rw [m0 h, l1 (.inl h')]; ring
      · rw [m0 h, l1 (.inr h')]; ring
    · intro h1 h2
      clear a1 a2 b1 b2 m0 m1 m2 l0 l1 l2 ca cb
      rcases cm with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | e <;> rcases cl with ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | e' <;>
        first
          | linarith
          | (exfalso; (first | (apply h1; simp only [h, h', and_self, true_or, or_true]; done) | (apply h2; simp only [h, h', and_self, true_or, or_true]; done)))
          | (exfalso; rcases h with h | h <;> (first | (apply h1; simp only [h, h', and_self, true_or, or_true]; done) | (apply h2; simp only [h, h', and_self, true_or, or_true]; done)))
          | (exfalso; rcases h' with h' | h' <;> (first | (apply h1; simp only [h, h', and_self, true_or, or_true]; done) | (apply h2; simp only [h, h', and_self, true_or, or_true]; done)))
          | (exfalso; rcases h with h | h <;> rcases h' with h' | h' <;> (first | (apply h1; simp only [h, h', and_self, true_or, or_true]; done) | (apply h2; simp only [h, h', and_self, true_or, or_true]; done)))

end

end PT4.Cap
