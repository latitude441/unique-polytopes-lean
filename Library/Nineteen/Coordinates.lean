/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Nineteen.Table
public import Library.Nineteen.Equations

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.Coordinates: the incidences of a configuration with the table R19 in the standard frame give the nine parameters, the equations (1)-(9), the signs, and the rows of all points.
SOURCE: a longer proof in words that is not in this repository, "Coordinates" and "Why the parameters are forced".
Coordinates 0, .., 4 are (G, h, N, Z, t) of the source. y v is the point v, h f the form of facet f.
HAND PROOF. In the standard frame the points 0, 7, 8, 10, 16 are given. Each incidence h_f(y_v) = 0 is one bilinear equation; taken in the order of the source each one gives a coordinate of a form or a point,
and the last nine are the equations (1)-(9). A strict sign h_f(y_v) > 0 gives the sign of each quantity by which one divides.
FIDELITY. `geo` starts from `St` (standard frame) and `Re` (the full table with all 494 signs); it proves the rows and `Geo`, and assumes nothing more.
-/

namespace PT4
namespace R19
open T21

theorem dot5 (k w : E5) : k ⬝ᵥ w = k 0 * w 0 + k 1 * w 1 + k 2 * w 2 + k 3 * w 3 + k 4 * w 4 := by
  simp only [dotProduct, Fin.sum_univ_five]

/-- the points off facet 12 that are scaled to t = 1 -/
def tt (v : ℕ) : Bool := [4, 5, 9, 11, 12, 13, 14, 15, 17, 18].contains v

/-- the standard frame and scaling -/
structure St (y h : ℕ → E5) : Prop where
  R : Re Tab19 19 F19 y h
  y7 : y 7 = ![1, 0, 0, 0, 0]
  y8 : y 8 = ![0, -1, 0, 0, 0]
  y10 : y 10 = ![0, 0, 1, 0, 0]
  y16 : y 16 = ![0, 0, 0, -1, 0]
  y0 : y 0 = ![1, 0, 1, 1, 1]
  y2 : y 2 = ![0, -1, 1, 1, 0]
  y3 : y 3 = ![0, -1, 1, 1, 1]
  t1 : ∀ v, tt v = true → y v 4 = 1
  s1 : y 1 4 = 0
  s6 : y 6 4 = 0
  w1 : y 1 3 = y 1 2 + 1
  w6 : y 6 3 = 1

section
variable {y h : ℕ → E5} (S : St y h)
include S
theorem St.v7_0 : y 7 0 = 1 := by rw [S.y7]; rfl
theorem St.v7_1 : y 7 1 = 0 := by rw [S.y7]; rfl
theorem St.v7_2 : y 7 2 = 0 := by rw [S.y7]; rfl
theorem St.v7_3 : y 7 3 = 0 := by rw [S.y7]; rfl
theorem St.v7_4 : y 7 4 = 0 := by rw [S.y7]; rfl
theorem St.z7 (f : ℕ) (i : inc f 7 = true) : h f 0 = 0 := by
  have k := zq S.R f 7 i
  rw [dot5, S.v7_0, S.v7_1, S.v7_2, S.v7_3, S.v7_4] at k
  linarith
theorem St.p7 (f : ℕ) (i : ofc f 7 = true) : 0 < h f 0 := by
  have k := pq S.R f 7 i
  rw [dot5, S.v7_0, S.v7_1, S.v7_2, S.v7_3, S.v7_4] at k
  linarith
theorem St.v8_0 : y 8 0 = 0 := by rw [S.y8]; rfl
theorem St.v8_1 : y 8 1 = -1 := by rw [S.y8]; rfl
theorem St.v8_2 : y 8 2 = 0 := by rw [S.y8]; rfl
theorem St.v8_3 : y 8 3 = 0 := by rw [S.y8]; rfl
theorem St.v8_4 : y 8 4 = 0 := by rw [S.y8]; rfl
theorem St.z8 (f : ℕ) (i : inc f 8 = true) : -h f 1 = 0 := by
  have k := zq S.R f 8 i
  rw [dot5, S.v8_0, S.v8_1, S.v8_2, S.v8_3, S.v8_4] at k
  linarith
theorem St.p8 (f : ℕ) (i : ofc f 8 = true) : 0 < -h f 1 := by
  have k := pq S.R f 8 i
  rw [dot5, S.v8_0, S.v8_1, S.v8_2, S.v8_3, S.v8_4] at k
  linarith
theorem St.v10_0 : y 10 0 = 0 := by rw [S.y10]; rfl
theorem St.v10_1 : y 10 1 = 0 := by rw [S.y10]; rfl
theorem St.v10_2 : y 10 2 = 1 := by rw [S.y10]; rfl
theorem St.v10_3 : y 10 3 = 0 := by rw [S.y10]; rfl
theorem St.v10_4 : y 10 4 = 0 := by rw [S.y10]; rfl
theorem St.z10 (f : ℕ) (i : inc f 10 = true) : h f 2 = 0 := by
  have k := zq S.R f 10 i
  rw [dot5, S.v10_0, S.v10_1, S.v10_2, S.v10_3, S.v10_4] at k
  linarith
theorem St.p10 (f : ℕ) (i : ofc f 10 = true) : 0 < h f 2 := by
  have k := pq S.R f 10 i
  rw [dot5, S.v10_0, S.v10_1, S.v10_2, S.v10_3, S.v10_4] at k
  linarith
theorem St.v16_0 : y 16 0 = 0 := by rw [S.y16]; rfl
theorem St.v16_1 : y 16 1 = 0 := by rw [S.y16]; rfl
theorem St.v16_2 : y 16 2 = 0 := by rw [S.y16]; rfl
theorem St.v16_3 : y 16 3 = -1 := by rw [S.y16]; rfl
theorem St.v16_4 : y 16 4 = 0 := by rw [S.y16]; rfl
theorem St.z16 (f : ℕ) (i : inc f 16 = true) : -h f 3 = 0 := by
  have k := zq S.R f 16 i
  rw [dot5, S.v16_0, S.v16_1, S.v16_2, S.v16_3, S.v16_4] at k
  linarith
theorem St.p16 (f : ℕ) (i : ofc f 16 = true) : 0 < -h f 3 := by
  have k := pq S.R f 16 i
  rw [dot5, S.v16_0, S.v16_1, S.v16_2, S.v16_3, S.v16_4] at k
  linarith
theorem St.v0_0 : y 0 0 = 1 := by rw [S.y0]; rfl
theorem St.v0_1 : y 0 1 = 0 := by rw [S.y0]; rfl
theorem St.v0_2 : y 0 2 = 1 := by rw [S.y0]; rfl
theorem St.v0_3 : y 0 3 = 1 := by rw [S.y0]; rfl
theorem St.v0_4 : y 0 4 = 1 := by rw [S.y0]; rfl
theorem St.z0 (f : ℕ) (i : inc f 0 = true) : h f 0 + h f 2 + h f 3 + h f 4 = 0 := by
  have k := zq S.R f 0 i
  rw [dot5, S.v0_0, S.v0_1, S.v0_2, S.v0_3, S.v0_4] at k
  linarith
theorem St.p0 (f : ℕ) (i : ofc f 0 = true) : 0 < h f 0 + h f 2 + h f 3 + h f 4 := by
  have k := pq S.R f 0 i
  rw [dot5, S.v0_0, S.v0_1, S.v0_2, S.v0_3, S.v0_4] at k
  linarith
theorem St.v2_0 : y 2 0 = 0 := by rw [S.y2]; rfl
theorem St.v2_1 : y 2 1 = -1 := by rw [S.y2]; rfl
theorem St.v2_2 : y 2 2 = 1 := by rw [S.y2]; rfl
theorem St.v2_3 : y 2 3 = 1 := by rw [S.y2]; rfl
theorem St.v2_4 : y 2 4 = 0 := by rw [S.y2]; rfl
theorem St.z2 (f : ℕ) (i : inc f 2 = true) : -h f 1 + h f 2 + h f 3 = 0 := by
  have k := zq S.R f 2 i
  rw [dot5, S.v2_0, S.v2_1, S.v2_2, S.v2_3, S.v2_4] at k
  linarith
theorem St.p2 (f : ℕ) (i : ofc f 2 = true) : 0 < -h f 1 + h f 2 + h f 3 := by
  have k := pq S.R f 2 i
  rw [dot5, S.v2_0, S.v2_1, S.v2_2, S.v2_3, S.v2_4] at k
  linarith
theorem St.v3_0 : y 3 0 = 0 := by rw [S.y3]; rfl
theorem St.v3_1 : y 3 1 = -1 := by rw [S.y3]; rfl
theorem St.v3_2 : y 3 2 = 1 := by rw [S.y3]; rfl
theorem St.v3_3 : y 3 3 = 1 := by rw [S.y3]; rfl
theorem St.v3_4 : y 3 4 = 1 := by rw [S.y3]; rfl
theorem St.z3 (f : ℕ) (i : inc f 3 = true) : -h f 1 + h f 2 + h f 3 + h f 4 = 0 := by
  have k := zq S.R f 3 i
  rw [dot5, S.v3_0, S.v3_1, S.v3_2, S.v3_3, S.v3_4] at k
  linarith
theorem St.p3 (f : ℕ) (i : ofc f 3 = true) : 0 < -h f 1 + h f 2 + h f 3 + h f 4 := by
  have k := pq S.R f 3 i
  rw [dot5, S.v3_0, S.v3_1, S.v3_2, S.v3_3, S.v3_4] at k
  linarith
theorem St.zt (f v : ℕ) (i : inc f v = true) (ht : tt v = true) : h f 0 * y v 0 + h f 1 * y v 1 + h f 2 * y v 2 + h f 3 * y v 3 + h f 4 = 0 := by
  have k := zq S.R f v i
  rw [dot5, S.t1 v ht] at k; linarith
theorem St.pt (f v : ℕ) (i : ofc f v = true) (ht : tt v = true) : 0 < h f 0 * y v 0 + h f 1 * y v 1 + h f 2 * y v 2 + h f 3 * y v 3 + h f 4 := by
  have k := pq S.R f v i
  rw [dot5, S.t1 v ht] at k; linarith
theorem St.zv (f v : ℕ) (i : inc f v = true) : h f 0 * y v 0 + h f 1 * y v 1 + h f 2 * y v 2 + h f 3 * y v 3 + h f 4 * y v 4 = 0 := by
  have k := zq S.R f v i
  rwa [dot5] at k
theorem St.pv (f v : ℕ) (i : ofc f v = true) : 0 < h f 0 * y v 0 + h f 1 * y v 1 + h f 2 * y v 2 + h f 3 * y v 3 + h f 4 * y v 4 := by
  have k := pq S.R f v i
  rwa [dot5] at k
theorem St.qd (a b c d f g e1 e2 e3 u u2 : ℕ) (e : qchk a b c d f g e1 e2 e3 u u2 = true) :
    ∃ p q r : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ ∀ i, y d i = p * y a i - q * y b i + r * y c i := by
  obtain ⟨p, q, r, hp, hq, hr, k⟩ := quad S.R a b c d f g e1 e2 e3 u u2 e
  exact ⟨p, q, r, hp, hq, hr, fun i => by have := congrFun k i; simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using this⟩
end

theorem m1 {a b : ℝ} (h : a = b) (t : ℝ) : a * t = b * t := by rw [h]
theorem cpos {q u : ℝ} (hq : 0 < q) (h : 0 < q * u) : 0 < u := (mul_pos_iff_of_pos_left hq).mp h
theorem c0 {q u : ℝ} (hq : 0 < q) (h : q * u = 0) : u = 0 := (mul_eq_zero.mp h).resolve_left hq.ne'

/-- the rows of the source as equations; ka is f / (1 - f), q = u / (1 - f), Rr is R -/
structure Rw (y : ℕ → E5) (a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co ka q Rr qq rr ZZ : ℝ) : Prop where
  hka : ka * (k + u) = z - u
  hq : q = (1 + ka) * u
  hka0 : 0 < ka
  hRr : Mo * Rr = b * (z + l)
  hqq : n + (m + 1) * z = qq * ((m + 1) * (xo - z))
  hrr : (m + 1) * rr = (1 - a) * n
  hZZ : ZZ * rr = 1 + (1 + qq) * (m * z + n) - qq * Ho
  r1 : y 1 0 = w ∧ y 1 1 = -ZZ ∧ y 1 2 = ZZ - 1 ∧ y 1 3 = ZZ
  r4 : (1 + ka) * y 4 0 = g * q + c ∧ (1 + ka) * y 4 1 = m * q + n ∧ y 4 2 = a * u ∧ y 4 3 = u
  r5 : y 5 0 = g * q + c ∧ y 5 1 = m * q + n ∧ y 5 2 = a * q ∧ y 5 3 = q
  r6 : y 6 0 = g ∧ y 6 1 = -1 ∧ y 6 2 = b ∧ y 6 3 = 1
  r9 : y 9 0 = g * z + c ∧ y 9 1 = m * z + n ∧ y 9 2 = a * z ∧ y 9 3 = z
  r11 : y 11 0 = -l ∧ y 11 1 = 0 ∧ y 11 2 = 1 ∧ y 11 3 = -l
  r12 : y 12 0 = g * p ∧ y 12 1 = Ho ∧ y 12 2 = 1 + b * p ∧ y 12 3 = p + 1
  r13 : y 13 0 = L * Ho - l + th * Co ∧ y 13 1 = Ho ∧ y 13 2 = a * z ∧ y 13 3 = z
  r14 : y 14 0 = L * (Ho - Jo) - l ∧ y 14 1 = Ho - Jo ∧ y 14 2 = a * u + b * du ∧ y 14 3 = u + du
  r15 : y 15 0 = L * Ho - l ∧ y 15 1 = Ho ∧ y 15 2 = a * xo + e ∧ y 15 3 = p + 1
  r17 : y 17 0 = L * (Ho - De) - l ∧ y 17 1 = Ho - De ∧ y 17 2 = a * z + b * De ∧ y 17 3 = z + De
  r18 : y 18 0 = L * Rr - l ∧ y 18 1 = Rr ∧ y 18 2 = a * z ∧ y 18 3 = z

set_option maxHeartbeats 4000000 in
/-- **the parameters are forced** -/
theorem geo {y h : ℕ → E5} (S : St y h) : ∃ a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co ka q Rr qq rr ZZ : ℝ, Geo a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co ∧ Rw y a b k r Bo e z L Ho l g w D xo p c j du u Mo m n yo De Jo Eo To th Co ka q Rr qq rr ZZ := by
  have t4 := S.t1 4 rfl
  have t5 := S.t1 5 rfl
  have t9 := S.t1 9 rfl
  have t11 := S.t1 11 rfl
  have t12 := S.t1 12 rfl
  have t13 := S.t1 13 rfl
  have t14 := S.t1 14 rfl
  have t15 := S.t1 15 rfl
  have t17 := S.t1 17 rfl
  have t18 := S.t1 18 rfl
  have f3_10 := S.z10 3 rfl
  have f3_0 := S.z0 3 rfl
  have f3_2 := S.z2 3 rfl
  have f3_3 := S.z3 3 rfl
  have f3_11 : h 3 0 * (y 11 0) + h 3 1 * (y 11 1) + h 3 2 * (y 11 2) + h 3 3 * (y 11 3) + h 3 4 = 0 := by have k := S.zv 3 11 rfl; rw [t11] at k; linarith only [k]
  have g3_7 := S.p7 3 rfl
  have g3_12 : 0 < h 3 0 * (y 12 0) + h 3 1 * (y 12 1) + h 3 2 * (y 12 2) + h 3 3 * (y 12 3) + h 3 4 := by have k := S.pv 3 12 rfl; rw [t12] at k; linarith only [k]
  have k33 : h 3 3 = -h 3 0 := by linarith only [f3_0, f3_10, f3_2, f3_3]
  have k31 : h 3 1 = -h 3 0 := by linarith only [f3_0, f3_10, f3_2, f3_3]
  have k34 : h 3 4 = 0 := by linarith only [f3_2, f3_3]
  obtain ⟨pA, qA, rA, hpA, hqA, hrA, EA⟩ := S.qd 0 7 16 11 13 15 1 12 14 4 1 rfl
  have A_0 : y 11 0 = pA + (-qA) := by have k := EA 0; first | (rw [S.v0_0, S.v7_0, S.v16_0] at k; linarith only [k]) | norm_num
  have A_1 : y 11 1 = 0 := by have k := EA 1; first | (rw [S.v0_1, S.v7_1, S.v16_1] at k; linarith only [k]) | norm_num
  have A_2 : y 11 2 = pA := by have k := EA 2; first | (rw [S.v0_2, S.v7_2, S.v16_2] at k; linarith only [k]) | norm_num
  have A_3 : y 11 3 = pA + rA * (-1) := by have k := EA 3; first | (rw [S.v0_3, S.v7_3, S.v16_3] at k; linarith only [k]) | norm_num
  have A_4 : 1 = pA := by have k := EA 4; first | (rw [S.v0_4, S.v7_4, S.v16_4, t11] at k; linarith only [k]) | norm_num
  have qr : rA = qA := by
    have k : (h 3 0) * ((rA) - (qA)) = 0 := by linarith only [f3_11, m1 A_0 (h 3 0), m1 A_1 (h 3 1), m1 A_2 (h 3 2), m1 A_3 (h 3 3), m1 k33 (rA), m1 k33 (pA), k34, m1 f3_10 (pA), m1 A_4 (h 3 0), m1 k33 (1)]
    linarith only [c0 g3_7 k]
  obtain ⟨l, hl⟩ : ∃ l, l = qA - 1 := ⟨_, rfl⟩
  have x110 : y 11 0 = -l := by linarith only [A_0, A_4, hl, qr]
  have x111 : y 11 1 = 0 := by linarith only [A_1]
  have x112 : y 11 2 = 1 := by linarith only [A_2, A_4]
  have x113 : y 11 3 = -l := by linarith only [A_3, A_4, hl, qr]
  obtain ⟨pB, qB, rB, hpB, hqB, hrB, EB⟩ := S.qd 1 2 10 7 8 12 2 3 16 8 0 rfl
  have B_0 : 1 = pB * (y 1 0) := by have k := EB 0; first | (rw [S.v2_0, S.v10_0, S.v7_0] at k; linarith only [k]) | norm_num
  have B_1 : 0 = pB * (y 1 1) + (-qB) * (-1) := by have k := EB 1; first | (rw [S.v2_1, S.v10_1, S.v7_1] at k; linarith only [k]) | norm_num
  have B_2 : 0 = pB * (y 1 2) + (-qB) + rB := by have k := EB 2; first | (rw [S.v2_2, S.v10_2, S.v7_2] at k; linarith only [k]) | norm_num
  have B_3 : 0 = pB * (y 1 3) + (-qB) := by have k := EB 3; first | (rw [S.v2_3, S.v10_3, S.v7_3] at k; linarith only [k]) | norm_num
  have B_4 : 0 = 0 := by have k := EB 4; first | (rw [S.s1, S.v2_4, S.v10_4, S.v7_4] at k; linarith only [k]) | norm_num
  obtain ⟨w, hw⟩ : ∃ w, w = y 1 0 := ⟨_, rfl⟩
  obtain ⟨ZZ, hZZ⟩ : ∃ ZZ, ZZ = y 1 3 := ⟨_, rfl⟩
  have w0 : 0 < w := by
    have k : 0 < (pB) * (w) := by linarith only [B_0, m1 hw (pB), one_pos (α := ℝ)]
    exact cpos hpB k
  have x11 : y 1 1 = -ZZ := by
    have k : (pB) * ((y 1 1) - (-ZZ)) = 0 := by linarith only [B_1, B_3, m1 hZZ (pB)]
    linarith only [c0 hpB k]
  have x12 : y 1 2 = ZZ - 1 := by linarith only [S.w1, hZZ]
  have f2_8 := S.z8 2 rfl
  have f2_2 := S.z2 2 rfl
  have f2_3 := S.z3 2 rfl
  have f2_1 : h 2 0 * (y 1 0) + h 2 1 * (y 1 1) + h 2 2 * (y 1 2) + h 2 3 * (y 1 3) = 0 := by have k := S.zv 2 1 rfl; rw [S.s1] at k; linarith only [k]
  have f2_11 : h 2 0 * (y 11 0) + h 2 1 * (y 11 1) + h 2 2 * (y 11 2) + h 2 3 * (y 11 3) + h 2 4 = 0 := by have k := S.zv 2 11 rfl; rw [t11] at k; linarith only [k]
  have g2_7 := S.p7 2 rfl
  have hwl : w * (1 + l) = l := by
    have k : (h 2 0) * ((w * (1 + l)) - (l)) = 0 := by linarith only [m1 f2_1 (1), m1 f2_1 (l), m1 hw (h 2 0), m1 hw (h 2 0 * l), m1 x11 (h 2 1), m1 x11 (h 2 1 * l), m1 x12 (h 2 2), m1 x12 (h 2 2 * l), m1 hZZ (h 2 3), m1 hZZ (h 2 3 * l), m1 f2_8 (ZZ), m1 f2_8 (ZZ * l), m1 f2_8 (1), m1 f2_8 (l), m1 f2_2 (ZZ), m1 f2_2 (ZZ * l), m1 f2_2 (1), m1 f2_2 (l), m1 f2_3 (1), m1 f2_3 (l), f2_11, m1 x110 (h 2 0), m1 x111 (h 2 1), m1 x112 (h 2 2), m1 x113 (h 2 3)]
    linarith only [c0 g2_7 k]
  have l1 : 0 < 1 + l := by linarith only [hqA, hl]
  have l0 : 0 < l := by rw [← hwl]; exact mul_pos w0 l1
  obtain ⟨pC, qC, rC, hpC, hqC, hrC, EC⟩ := S.qd 2 10 7 6 8 12 3 16 19 8 0 rfl
  have C_0 : y 6 0 = rC := by have k := EC 0; first | (rw [S.v2_0, S.v10_0, S.v7_0] at k; linarith only [k]) | norm_num
  have C_1 : y 6 1 = pC * (-1) := by have k := EC 1; first | (rw [S.v2_1, S.v10_1, S.v7_1] at k; linarith only [k]) | norm_num
  have C_2 : y 6 2 = pC + (-qC) := by have k := EC 2; first | (rw [S.v2_2, S.v10_2, S.v7_2] at k; linarith only [k]) | norm_num
  have C_3 : 1 = pC := by have k := EC 3; first | (rw [S.v2_3, S.v10_3, S.v7_3, S.w6] at k; linarith only [k]) | norm_num
  have C_4 : 0 = 0 := by have k := EC 4; first | (rw [S.v2_4, S.v10_4, S.v7_4, S.s6] at k; linarith only [k]) | norm_num
  obtain ⟨g, hg⟩ : ∃ g, g = y 6 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = y 6 2 := ⟨_, rfl⟩
  have g0 : 0 < g := by linarith only [hg, C_0, hrC]
  have x61 : y 6 1 = -1 := by linarith only [C_1, C_3]
  have b1 : b < 1 := by linarith only [hb, C_2, C_3, hqC]
  have f13_7 := S.z7 13 rfl
  have f13_8 := S.z8 13 rfl
  have f13_16 := S.z16 13 rfl
  have f13_0 := S.z0 13 rfl
  have g13_10 := S.p10 13 rfl
  have g13_6 : 0 < h 13 0 * (y 6 0) + h 13 1 * (y 6 1) + h 13 2 * (y 6 2) + h 13 3 := by have k := S.pv 13 6 rfl; rw [S.s6, S.w6] at k; linarith only [k]
  have g13_4 : 0 < h 13 0 * (y 4 0) + h 13 1 * (y 4 1) + h 13 2 * (y 4 2) + h 13 3 * (y 4 3) + h 13 4 := by have k := S.pv 13 4 rfl; rw [t4] at k; linarith only [k]
  have g13_9 : 0 < h 13 0 * (y 9 0) + h 13 1 * (y 9 1) + h 13 2 * (y 9 2) + h 13 3 * (y 9 3) + h 13 4 := by have k := S.pv 13 9 rfl; rw [t9] at k; linarith only [k]
  have b0 : 0 < b := by
    have k : 0 < (h 13 2) * (b) := by linarith only [g13_6, m1 f13_7 (y 6 0), m1 f13_8 (y 6 1), f13_16, m1 hb (h 13 2)]
    exact cpos g13_10 k
  have u4 : 0 < y 4 2 - 1 := by
    have k : 0 < (h 13 2) * (y 4 2 - 1) := by linarith only [g13_4, m1 f13_7 (y 4 0), m1 f13_8 (y 4 1), m1 f13_16 (y 4 3), f13_16, f13_0, f13_7]
    exact cpos g13_10 k
  have u9 : 0 < y 9 2 - 1 := by
    have k : 0 < (h 13 2) * (y 9 2 - 1) := by linarith only [g13_9, m1 f13_7 (y 9 0), m1 f13_8 (y 9 1), m1 f13_16 (y 9 3), f13_16, f13_0, f13_7]
    exact cpos g13_10 k
  have f4_10 := S.z10 4 rfl
  have f4_0 := S.z0 4 rfl
  have f4_11 : h 4 0 * (y 11 0) + h 4 1 * (y 11 1) + h 4 2 * (y 11 2) + h 4 3 * (y 11 3) + h 4 4 = 0 := by have k := S.zv 4 11 rfl; rw [t11] at k; linarith only [k]
  have f4_4 : h 4 0 * (y 4 0) + h 4 1 * (y 4 1) + h 4 2 * (y 4 2) + h 4 3 * (y 4 3) + h 4 4 = 0 := by have k := S.zv 4 4 rfl; rw [t4] at k; linarith only [k]
  have f4_5 : h 4 0 * (y 5 0) + h 4 1 * (y 5 1) + h 4 2 * (y 5 2) + h 4 3 * (y 5 3) + h 4 4 = 0 := by have k := S.zv 4 5 rfl; rw [t5] at k; linarith only [k]
  have g4_2 := S.p2 4 rfl
  have k44 : h 4 4 = 0 := by
    have k : (1 + l) * ((h 4 4) - (0)) = 0 := by linarith only [f4_11, m1 x110 (h 4 0), m1 x111 (h 4 1), m1 x112 (h 4 2), m1 x113 (h 4 3), f4_0, m1 f4_0 (l), f4_10, m1 f4_10 (l)]
    linarith only [c0 l1 k]
  obtain ⟨pD, qD, rD, hpD, hqD, hrD, ED⟩ := S.qd 2 3 4 5 0 7 2 1 4 1 0 rfl
  have D_0 : y 5 0 = rD * (y 4 0) := by have k := ED 0; first | (rw [S.v2_0, S.v3_0] at k; linarith only [k]) | norm_num
  have D_1 : y 5 1 = pD * (-1) + (-qD) * (-1) + rD * (y 4 1) := by have k := ED 1; first | (rw [S.v2_1, S.v3_1] at k; linarith only [k]) | norm_num
  have D_2 : y 5 2 = pD + (-qD) + rD * (y 4 2) := by have k := ED 2; first | (rw [S.v2_2, S.v3_2] at k; linarith only [k]) | norm_num
  have D_3 : y 5 3 = pD + (-qD) + rD * (y 4 3) := by have k := ED 3; first | (rw [S.v2_3, S.v3_3] at k; linarith only [k]) | norm_num
  have D_4 : 1 = (-qD) + rD := by have k := ED 4; first | (rw [S.v2_4, S.v3_4, t4, t5] at k; linarith only [k]) | norm_num
  have pqD : pD = qD := by
    have k : (-h 4 1 + h 4 2 + h 4 3) * ((pD) - (qD)) = 0 := by linarith only [f4_5, m1 f4_4 (rD), m1 D_0 (h 4 0), m1 D_1 (h 4 1), m1 D_2 (h 4 2), m1 D_3 (h 4 3), k44, m1 k44 (rD)]
    linarith only [c0 g4_2 k]
  obtain ⟨ka, hka⟩ : ∃ ka, ka = qD := ⟨_, rfl⟩
  have ka0 : 0 < ka := by rw [hka]; exact hqD
  have x50 : y 5 0 = (1 + ka) * y 4 0 := by linarith only [D_0, pqD, m1 D_4 (y 4 0), m1 hka (y 4 0)]
  have x51 : y 5 1 = (1 + ka) * y 4 1 := by linarith only [D_1, pqD, m1 D_4 (y 4 1), m1 hka (y 4 1)]
  have x52 : y 5 2 = (1 + ka) * y 4 2 := by linarith only [D_2, pqD, m1 D_4 (y 4 2), m1 hka (y 4 2)]
  have x53 : y 5 3 = (1 + ka) * y 4 3 := by linarith only [D_3, pqD, m1 D_4 (y 4 3), m1 hka (y 4 3)]
  have f20_7 := S.z7 20 rfl
  have f20_8 := S.z8 20 rfl
  have f20_4 : h 20 0 * (y 4 0) + h 20 1 * (y 4 1) + h 20 2 * (y 4 2) + h 20 3 * (y 4 3) + h 20 4 = 0 := by have k := S.zv 20 4 rfl; rw [t4] at k; linarith only [k]
  have f20_5 : h 20 0 * (y 5 0) + h 20 1 * (y 5 1) + h 20 2 * (y 5 2) + h 20 3 * (y 5 3) + h 20 4 = 0 := by have k := S.zv 20 5 rfl; rw [t5] at k; linarith only [k]
  have f20_9 : h 20 0 * (y 9 0) + h 20 1 * (y 9 1) + h 20 2 * (y 9 2) + h 20 3 * (y 9 3) + h 20 4 = 0 := by have k := S.zv 20 9 rfl; rw [t9] at k; linarith only [k]
  have f20_13 : h 20 0 * (y 13 0) + h 20 1 * (y 13 1) + h 20 2 * (y 13 2) + h 20 3 * (y 13 3) + h 20 4 = 0 := by have k := S.zv 20 13 rfl; rw [t13] at k; linarith only [k]
  have f20_18 : h 20 0 * (y 18 0) + h 20 1 * (y 18 1) + h 20 2 * (y 18 2) + h 20 3 * (y 18 3) + h 20 4 = 0 := by have k := S.zv 20 18 rfl; rw [t18] at k; linarith only [k]
  have g20_10 := S.p10 20 rfl
  have g20_16 := S.p16 20 rfl
  have g20_6 : 0 < h 20 0 * (y 6 0) + h 20 1 * (y 6 1) + h 20 2 * (y 6 2) + h 20 3 := by have k := S.pv 20 6 rfl; rw [S.s6, S.w6] at k; linarith only [k]
  have k204 : h 20 4 = 0 := by
    have k : (ka) * ((h 20 4) - (0)) = 0 := by linarith only [f20_4, m1 f20_4 (ka), f20_5, m1 x50 (h 20 0), m1 x51 (h 20 1), m1 x52 (h 20 2), m1 x53 (h 20 3)]
    linarith only [c0 ka0 k]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a * (h 20 2) = -h 20 3 := ⟨_, div_mul_cancel₀ (-h 20 3) (ne_of_gt g20_10)⟩
  have a0 : 0 < a := by
    have k : 0 < (h 20 2) * (a) := by linarith only [ha, g20_16]
    exact cpos g20_10 k
  obtain ⟨u, hu⟩ : ∃ u, u = y 4 3 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = y 9 3 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + ka) * u := ⟨_, rfl⟩
  have x42 : y 4 2 = a * u := by
    have k : (h 20 2) * ((y 4 2) - (a * u)) = 0 := by linarith only [f20_4, m1 f20_7 (y 4 0), m1 f20_8 (y 4 1), m1 ha (u), k204, m1 hu (h 20 3)]
    linarith only [c0 g20_10 k]
  have x92 : y 9 2 = a * z := by
    have k : (h 20 2) * ((y 9 2) - (a * z)) = 0 := by linarith only [f20_9, m1 f20_7 (y 9 0), m1 f20_8 (y 9 1), m1 ha (z), k204, m1 hz (h 20 3)]
    linarith only [c0 g20_10 k]
  have x53q : y 5 3 = q := by linarith only [x53, m1 hu (1 + ka), hq]
  have x52q : y 5 2 = a * q := by linarith only [x52, m1 x42 (1 + ka), m1 hq (a)]
  have ab : 0 < b - a := by
    have k : 0 < (h 20 2) * (b - a) := by linarith only [g20_6, m1 f20_7 (y 6 0), m1 f20_8 (y 6 1), ha, m1 hb (h 20 2)]
    exact cpos g20_10 k
  have au : 1 < a * u := by linarith only [u4, x42]
  have az : 1 < a * z := by linarith only [u9, x92]
  have u0 : 0 < u := cpos a0 (by linarith only [au])
  have z0 : 0 < z := cpos a0 (by linarith only [az])
  have q0 : 0 < q := by rw [hq]; exact mul_pos (by linarith only [ka0]) u0
  have a1 : 0 < 1 - a := by linarith only [ab, b1]
  have f23_7 := S.z7 23 rfl
  have f23_8 := S.z8 23 rfl
  have f23_6 : h 23 0 * (y 6 0) + h 23 1 * (y 6 1) + h 23 2 * (y 6 2) + h 23 3 = 0 := by have k := S.zv 23 6 rfl; rw [S.s6, S.w6] at k; linarith only [k]
  have f23_9 : h 23 0 * (y 9 0) + h 23 1 * (y 9 1) + h 23 2 * (y 9 2) + h 23 3 * (y 9 3) + h 23 4 = 0 := by have k := S.zv 23 9 rfl; rw [t9] at k; linarith only [k]
  have f23_13 : h 23 0 * (y 13 0) + h 23 1 * (y 13 1) + h 23 2 * (y 13 2) + h 23 3 * (y 13 3) + h 23 4 = 0 := by have k := S.zv 23 13 rfl; rw [t13] at k; linarith only [k]
  have f23_17 : h 23 0 * (y 17 0) + h 23 1 * (y 17 1) + h 23 2 * (y 17 2) + h 23 3 * (y 17 3) + h 23 4 = 0 := by have k := S.zv 23 17 rfl; rw [t17] at k; linarith only [k]
  have f23_18 : h 23 0 * (y 18 0) + h 23 1 * (y 18 1) + h 23 2 * (y 18 2) + h 23 3 * (y 18 3) + h 23 4 = 0 := by have k := S.zv 23 18 rfl; rw [t18] at k; linarith only [k]
  have g23_10 := S.p10 23 rfl
  have g23_5 : 0 < h 23 0 * (y 5 0) + h 23 1 * (y 5 1) + h 23 2 * (y 5 2) + h 23 3 * (y 5 3) + h 23 4 := by have k := S.pv 23 5 rfl; rw [t5] at k; linarith only [k]
  have k233 : h 23 3 = -(b * h 23 2) := by linarith only [f23_6, m1 f23_7 (y 6 0), m1 f23_8 (y 6 1), m1 hb (h 23 2)]
  have k234 : h 23 4 = h 23 2 * (b - a) * z := by linarith only [f23_9, m1 f23_7 (y 9 0), m1 f23_8 (y 9 1), m1 x92 (h 23 2), m1 k233 (z), m1 hz (h 23 3)]
  have ab2 : 0 < h 23 2 * (b - a) := mul_pos g23_10 ab
  have zq : 0 < z - q := by
    have k : 0 < (h 23 2 * (b - a)) * (z - q) := by linarith only [g23_5, m1 f23_7 (y 5 0), m1 f23_8 (y 5 1), m1 x52q (h 23 2), m1 x53q (h 23 3), m1 k233 (q), k234]
    exact cpos ab2 k
  obtain ⟨zz13, hzz13⟩ : ∃ zz13, zz13 = y 13 3 := ⟨_, rfl⟩
  have n13 : y 13 2 = a * zz13 := by
    have k : (h 20 2) * ((y 13 2) - (a * zz13)) = 0 := by linarith only [f20_13, m1 f20_7 (y 13 0), m1 f20_8 (y 13 1), m1 ha (zz13), k204, m1 hzz13 (h 20 3)]
    linarith only [c0 g20_10 k]
  have zz13_ : zz13 = z := by
    have k : (h 23 2 * (b - a)) * ((zz13) - (z)) = 0 := by linarith only [f23_13, m1 f23_7 (y 13 0), m1 f23_8 (y 13 1), m1 n13 (h 23 2), m1 hzz13 (h 23 3), m1 k233 (zz13), k234]
    linarith only [c0 ab2 k]
  have x133 : y 13 3 = z := by linarith only [hzz13, zz13_]
  have x132 : y 13 2 = a * z := by linarith only [n13, m1 zz13_ (a)]
  obtain ⟨zz18, hzz18⟩ : ∃ zz18, zz18 = y 18 3 := ⟨_, rfl⟩
  have n18 : y 18 2 = a * zz18 := by
    have k : (h 20 2) * ((y 18 2) - (a * zz18)) = 0 := by linarith only [f20_18, m1 f20_7 (y 18 0), m1 f20_8 (y 18 1), m1 ha (zz18), k204, m1 hzz18 (h 20 3)]
    linarith only [c0 g20_10 k]
  have zz18_ : zz18 = z := by
    have k : (h 23 2 * (b - a)) * ((zz18) - (z)) = 0 := by linarith only [f23_18, m1 f23_7 (y 18 0), m1 f23_8 (y 18 1), m1 n18 (h 23 2), m1 hzz18 (h 23 3), m1 k233 (zz18), k234]
    linarith only [c0 ab2 k]
  have x183 : y 18 3 = z := by linarith only [hzz18, zz18_]
  have x182 : y 18 2 = a * z := by linarith only [n18, m1 zz18_ (a)]
  have f16_7 := S.z7 16 rfl
  have f16_10 := S.z10 16 rfl
  have f16_16 := S.z16 16 rfl
  have f16_12 : h 16 0 * (y 12 0) + h 16 1 * (y 12 1) + h 16 2 * (y 12 2) + h 16 3 * (y 12 3) + h 16 4 = 0 := by have k := S.zv 16 12 rfl; rw [t12] at k; linarith only [k]
  have f16_13 : h 16 0 * (y 13 0) + h 16 1 * (y 13 1) + h 16 2 * (y 13 2) + h 16 3 * (y 13 3) + h 16 4 = 0 := by have k := S.zv 16 13 rfl; rw [t13] at k; linarith only [k]
  have f16_15 : h 16 0 * (y 15 0) + h 16 1 * (y 15 1) + h 16 2 * (y 15 2) + h 16 3 * (y 15 3) + h 16 4 = 0 := by have k := S.zv 16 15 rfl; rw [t15] at k; linarith only [k]
  have g16_8 := S.p8 16 rfl
  have g16_0 := S.p0 16 rfl
  obtain ⟨Ho, hHo⟩ : ∃ Ho, Ho = y 12 1 := ⟨_, rfl⟩
  have b16_12 : h 16 1 * y 12 1 + h 16 4 = 0 := by linarith only [f16_12, m1 f16_7 (y 12 0), m1 f16_10 (y 12 2), m1 f16_16 (y 12 3)]
  have b16_13 : h 16 1 * y 13 1 + h 16 4 = 0 := by linarith only [f16_13, m1 f16_7 (y 13 0), m1 f16_10 (y 13 2), m1 f16_16 (y 13 3)]
  have b16_15 : h 16 1 * y 15 1 + h 16 4 = 0 := by linarith only [f16_15, m1 f16_7 (y 15 0), m1 f16_10 (y 15 2), m1 f16_16 (y 15 3)]
  have x131 : y 13 1 = Ho := by
    have k : (-h 16 1) * ((y 13 1) - (Ho)) = 0 := by linarith only [b16_13, b16_12, m1 hHo (h 16 1)]
    linarith only [c0 g16_8 k]
  have x151 : y 15 1 = Ho := by
    have k : (-h 16 1) * ((y 15 1) - (Ho)) = 0 := by linarith only [b16_15, b16_12, m1 hHo (h 16 1)]
    linarith only [c0 g16_8 k]
  have H0 : 0 < Ho := by
    have k : 0 < (-h 16 1) * (Ho) := by linarith only [b16_12, m1 hHo (h 16 1), g16_0, f16_7, f16_10, f16_16]
    exact cpos g16_8 k
  have f15_7 := S.z7 15 rfl
  have f15_16 := S.z16 15 rfl
  have f15_0 := S.z0 15 rfl
  have f15_4 : h 15 0 * (y 4 0) + h 15 1 * (y 4 1) + h 15 2 * (y 4 2) + h 15 3 * (y 4 3) + h 15 4 = 0 := by have k := S.zv 15 4 rfl; rw [t4] at k; linarith only [k]
  have f15_13 : h 15 0 * (y 13 0) + h 15 1 * (y 13 1) + h 15 2 * (y 13 2) + h 15 3 * (y 13 3) + h 15 4 = 0 := by have k := S.zv 15 13 rfl; rw [t13] at k; linarith only [k]
  have g15_10 := S.p10 15 rfl
  have g15_8 := S.p8 15 rfl
  have b15_4 : h 15 1 * y 4 1 + h 15 2 * (a * u - 1) = 0 := by linarith only [f15_4, m1 f15_7 (y 4 0), f15_7, m1 f15_16 (y 4 3), f15_16, f15_0, m1 x42 (h 15 2)]
  have b15_13 : h 15 1 * Ho + h 15 2 * (a * z - 1) = 0 := by linarith only [f15_13, m1 f15_7 (y 13 0), f15_7, m1 f15_16 (y 13 3), f15_16, f15_0, m1 x132 (h 15 2), m1 x131 (h 15 1)]
  have U1 : (a * z - 1) * y 4 1 = (a * u - 1) * Ho := by
    have k : (h 15 2) * (((a * z - 1) * y 4 1) - ((a * u - 1) * Ho)) = 0 := by linarith only [m1 b15_4 (Ho), m1 b15_13 (y 4 1)]
    linarith only [c0 g15_10 k]
  have f24_10 := S.z10 24 rfl
  have f24_16 := S.z16 24 rfl
  have f24_11 : h 24 0 * (y 11 0) + h 24 1 * (y 11 1) + h 24 2 * (y 11 2) + h 24 3 * (y 11 3) + h 24 4 = 0 := by have k := S.zv 24 11 rfl; rw [t11] at k; linarith only [k]
  have f24_14 : h 24 0 * (y 14 0) + h 24 1 * (y 14 1) + h 24 2 * (y 14 2) + h 24 3 * (y 14 3) + h 24 4 = 0 := by have k := S.zv 24 14 rfl; rw [t14] at k; linarith only [k]
  have f24_15 : h 24 0 * (y 15 0) + h 24 1 * (y 15 1) + h 24 2 * (y 15 2) + h 24 3 * (y 15 3) + h 24 4 = 0 := by have k := S.zv 24 15 rfl; rw [t15] at k; linarith only [k]
  have f24_17 : h 24 0 * (y 17 0) + h 24 1 * (y 17 1) + h 24 2 * (y 17 2) + h 24 3 * (y 17 3) + h 24 4 = 0 := by have k := S.zv 24 17 rfl; rw [t17] at k; linarith only [k]
  have f24_18 : h 24 0 * (y 18 0) + h 24 1 * (y 18 1) + h 24 2 * (y 18 2) + h 24 3 * (y 18 3) + h 24 4 = 0 := by have k := S.zv 24 18 rfl; rw [t18] at k; linarith only [k]
  have g24_7 := S.p7 24 rfl
  have g24_8 := S.p8 24 rfl
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L * (h 24 0) = -h 24 1 := ⟨_, div_mul_cancel₀ (-h 24 1) (ne_of_gt g24_7)⟩
  have L0 : 0 < L := by
    have k : 0 < (h 24 0) * (L) := by linarith only [hL, g24_8]
    exact cpos g24_7 k
  have k244 : h 24 4 = l * h 24 0 := by linarith only [f24_11, m1 x110 (h 24 0), m1 x111 (h 24 1), m1 x112 (h 24 2), m1 x113 (h 24 3), f24_10, m1 f24_16 (l)]
  have x140 : y 14 0 = L * y 14 1 - l := by
    have k : (h 24 0) * ((y 14 0) - (L * y 14 1 - l)) = 0 := by linarith only [f24_14, m1 f24_10 (y 14 2), m1 f24_16 (y 14 3), k244, m1 hL (y 14 1)]
    linarith only [c0 g24_7 k]
  have x150 : y 15 0 = L * y 15 1 - l := by
    have k : (h 24 0) * ((y 15 0) - (L * y 15 1 - l)) = 0 := by linarith only [f24_15, m1 f24_10 (y 15 2), m1 f24_16 (y 15 3), k244, m1 hL (y 15 1)]
    linarith only [c0 g24_7 k]
  have x170 : y 17 0 = L * y 17 1 - l := by
    have k : (h 24 0) * ((y 17 0) - (L * y 17 1 - l)) = 0 := by linarith only [f24_17, m1 f24_10 (y 17 2), m1 f24_16 (y 17 3), k244, m1 hL (y 17 1)]
    linarith only [c0 g24_7 k]
  have x180 : y 18 0 = L * y 18 1 - l := by
    have k : (h 24 0) * ((y 18 0) - (L * y 18 1 - l)) = 0 := by linarith only [f24_18, m1 f24_10 (y 18 2), m1 f24_16 (y 18 3), k244, m1 hL (y 18 1)]
    linarith only [c0 g24_7 k]
  obtain ⟨pI, qI, rI, hpI, hqI, hrI, EI⟩ := S.qd 3 8 6 12 5 6 1 12 8 4 0 rfl
  have I_0 : y 12 0 = rI * (y 6 0) := by have k := EI 0; first | (rw [S.v3_0, S.v8_0] at k; linarith only [k]) | norm_num
  have I_1 : y 12 1 = pI * (-1) + (-qI) * (-1) + rI * (y 6 1) := by have k := EI 1; first | (rw [S.v3_1, S.v8_1] at k; linarith only [k]) | norm_num
  have I_2 : y 12 2 = pI + rI * (y 6 2) := by have k := EI 2; first | (rw [S.v3_2, S.v8_2] at k; linarith only [k]) | norm_num
  have I_3 : y 12 3 = pI + rI := by have k := EI 3; first | (rw [S.v3_3, S.v8_3, S.w6] at k; linarith only [k]) | norm_num
  have I_4 : 1 = pI := by have k := EI 4; first | (rw [S.v3_4, S.v8_4, S.s6, t12] at k; linarith only [k]) | norm_num
  obtain ⟨p, hp⟩ : ∃ p, p = rI := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; exact hrI
  have pI1 : pI = 1 := by linarith only [I_4]
  have x120 : y 12 0 = g * p := by linarith only [I_0, m1 hg (p), m1 hp (y 6 0)]
  have x121 : y 12 1 = Ho := by linarith only [hHo]
  have x122 : y 12 2 = 1 + b * p := by linarith only [I_2, pI1, m1 hb (p), m1 hp (y 6 2)]
  have x123 : y 12 3 = p + 1 := by linarith only [I_3, pI1, hp]
  have gp : 0 < g * p - Ho - (p + 1) := by
    have k : 0 < (h 3 0) * (g * p - Ho - (p + 1)) := by linarith only [g3_12, m1 x120 (h 3 0), m1 x121 (h 3 1), m1 k31 (Ho), m1 f3_10 (y 12 2), m1 x123 (h 3 3), m1 k33 (p), k33, k34]
    exact cpos g3_7 k
  have g1 : 1 < g := by
    have k : 0 < p * (g - 1) := by linarith only [gp, H0, p0]
    linarith only [cpos p0 k]
  obtain ⟨pJ, qJ, rJ, hpJ, hqJ, hrJ, EJ⟩ := S.qd 4 8 6 14 6 17 1 5 19 9 0 rfl
  have J_0 : y 14 0 = pJ * (y 4 0) + rJ * (y 6 0) := by have k := EJ 0; first | (rw [S.v8_0] at k; linarith only [k]) | norm_num
  have J_1 : y 14 1 = pJ * (y 4 1) + (-qJ) * (-1) + rJ * (y 6 1) := by have k := EJ 1; first | (rw [S.v8_1] at k; linarith only [k]) | norm_num
  have J_2 : y 14 2 = pJ * (y 4 2) + rJ * (y 6 2) := by have k := EJ 2; first | (rw [S.v8_2] at k; linarith only [k]) | norm_num
  have J_3 : y 14 3 = pJ * (y 4 3) + rJ := by have k := EJ 3; first | (rw [S.v8_3, S.w6] at k; linarith only [k]) | norm_num
  have J_4 : 1 = pJ := by have k := EJ 4; first | (rw [t4, S.v8_4, S.s6, t14] at k; linarith only [k]) | norm_num
  obtain ⟨du, hdu⟩ : ∃ du, du = rJ := ⟨_, rfl⟩
  have du0 : 0 < du := by rw [hdu]; exact hrJ
  have pJ1 : pJ = 1 := by linarith only [J_4]
  have j0 : y 14 0 = y 4 0 + du * g := by linarith only [J_0, m1 pJ1 (y 4 0), m1 hdu (g), m1 hg (rJ)]
  have j1 : y 14 1 = y 4 1 + qJ - du := by linarith only [J_1, m1 pJ1 (y 4 1), m1 x61 (rJ), hdu]
  have j2 : y 14 2 = a * u + b * du := by linarith only [J_2, m1 pJ1 (y 4 2), x42, m1 hdu (b), m1 hb (rJ)]
  have j3 : y 14 3 = u + du := by linarith only [J_3, m1 pJ1 (y 4 3), hu, hdu]
  obtain ⟨pK, qK, rK, hpK, hqK, hrK, EK⟩ := S.qd 7 10 15 12 8 16 12 10 11 13 0 rfl
  have K_0 : y 12 0 = pK + rK * (y 15 0) := by have k := EK 0; first | (rw [S.v7_0, S.v10_0] at k; linarith only [k]) | norm_num
  have K_1 : y 12 1 = rK * (y 15 1) := by have k := EK 1; first | (rw [S.v7_1, S.v10_1] at k; linarith only [k]) | norm_num
  have K_2 : y 12 2 = (-qK) + rK * (y 15 2) := by have k := EK 2; first | (rw [S.v7_2, S.v10_2] at k; linarith only [k]) | norm_num
  have K_3 : y 12 3 = rK * (y 15 3) := by have k := EK 3; first | (rw [S.v7_3, S.v10_3] at k; linarith only [k]) | norm_num
  have K_4 : 1 = rK := by have k := EK 4; first | (rw [S.v7_4, S.v10_4, t15, t12] at k; linarith only [k]) | norm_num
  have x153 : y 15 3 = p + 1 := by linarith only [K_3, m1 K_4 (y 15 3), x123]
  obtain ⟨pN, qN, rN, hpN, hqN, hrN, EN⟩ := S.qd 3 4 14 12 6 11 0 17 19 1 0 rfl
  have N_0 : y 12 0 = (-qN) * (y 4 0) + rN * (y 14 0) := by have k := EN 0; first | (rw [S.v3_0] at k; linarith only [k]) | norm_num
  have N_1 : y 12 1 = pN * (-1) + (-qN) * (y 4 1) + rN * (y 14 1) := by have k := EN 1; first | (rw [S.v3_1] at k; linarith only [k]) | norm_num
  have N_2 : y 12 2 = pN + (-qN) * (y 4 2) + rN * (y 14 2) := by have k := EN 2; first | (rw [S.v3_2] at k; linarith only [k]) | norm_num
  have N_3 : y 12 3 = pN + (-qN) * (y 4 3) + rN * (y 14 3) := by have k := EN 3; first | (rw [S.v3_3] at k; linarith only [k]) | norm_num
  have N_4 : 1 = pN + (-qN) + rN := by have k := EN 4; first | (rw [S.v3_4, t4, t14, t12] at k; linarith only [k]) | norm_num
  have f5_3 := S.z3 5 rfl
  have f5_8 := S.z8 5 rfl
  have f5_6 : h 5 0 * (y 6 0) + h 5 1 * (y 6 1) + h 5 2 * (y 6 2) + h 5 3 = 0 := by have k := S.zv 5 6 rfl; rw [S.s6, S.w6] at k; linarith only [k]
  have f5_12 : h 5 0 * (y 12 0) + h 5 1 * (y 12 1) + h 5 2 * (y 12 2) + h 5 3 * (y 12 3) + h 5 4 = 0 := by have k := S.zv 5 12 rfl; rw [t12] at k; linarith only [k]
  have g5_4 : 0 < h 5 0 * (y 4 0) + h 5 1 * (y 4 1) + h 5 2 * (y 4 2) + h 5 3 * (y 4 3) + h 5 4 := by have k := S.pv 5 4 rfl; rw [t4] at k; linarith only [k]
  have qrN : rN = qN := by
    have k : (h 5 0 * (y 4 0) + h 5 1 * (y 4 1) + h 5 2 * (y 4 2) + h 5 3 * (y 4 3) + h 5 4) * ((rN) - (qN)) = 0 := by linarith only [f5_12, m1 N_0 (h 5 0), m1 N_1 (h 5 1), m1 N_2 (h 5 2), m1 N_3 (h 5 3), m1 N_4 (h 5 4), m1 f5_3 (pN), m1 j0 (rN * h 5 0), m1 j1 (rN * h 5 1), m1 j2 (rN * h 5 2), m1 j3 (rN * h 5 3), m1 f5_6 (rN * du), m1 f5_8 (rN * qJ), m1 hg (rN * du * h 5 0), m1 hb (rN * du * h 5 2), m1 x61 (rN * du * h 5 1), m1 x42 (rN * h 5 2), m1 hu (rN * h 5 3), m1 f5_8 (rN * du)]
    linarith only [c0 g5_4 k]
  have pN1 : pN = 1 := by linarith only [N_4, qrN]
  have pq : p = qN * du := by linarith only [N_3, x123, pN1, m1 qrN (y 14 3), m1 j3 (qN), m1 hu (qN)]
  obtain ⟨yo, hyo⟩ : ∃ yo : ℝ, yo * (p) = Ho + 1 := ⟨_, div_mul_cancel₀ (Ho + 1) (ne_of_gt p0)⟩
  have j1y : y 14 1 = y 4 1 + du * yo := by
    have k : (qN) * ((y 14 1) - (y 4 1 + du * yo)) = 0 := by linarith only [N_1, x121, pN1, m1 qrN (y 14 1), hyo, m1 pq (yo)]
    linarith only [c0 hqN k]
  obtain ⟨pV, qV, rV, hpV, hqV, hrV, EV⟩ := S.qd 2 5 9 15 7 9 0 18 11 0 1 rfl
  have V_0 : y 15 0 = (-qV) * (y 5 0) + rV * (y 9 0) := by have k := EV 0; first | (rw [S.v2_0] at k; linarith only [k]) | norm_num
  have V_1 : y 15 1 = pV * (-1) + (-qV) * (y 5 1) + rV * (y 9 1) := by have k := EV 1; first | (rw [S.v2_1] at k; linarith only [k]) | norm_num
  have V_2 : y 15 2 = pV + (-qV) * (y 5 2) + rV * (y 9 2) := by have k := EV 2; first | (rw [S.v2_2] at k; linarith only [k]) | norm_num
  have V_3 : y 15 3 = pV + (-qV) * (y 5 3) + rV * (y 9 3) := by have k := EV 3; first | (rw [S.v2_3] at k; linarith only [k]) | norm_num
  have V_4 : 1 = (-qV) + rV := by have k := EV 4; first | (rw [S.v2_4, t5, t9, t15] at k; linarith only [k]) | norm_num
  obtain ⟨e, he⟩ : ∃ e, e = pV := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; exact hpV
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = qV := ⟨_, rfl⟩
  have rV1 : rV = 1 + lam := by linarith only [V_4, hlam]
  have f11_15 : h 11 0 * (y 15 0) + h 11 1 * (y 15 1) + h 11 2 * (y 15 2) + h 11 3 * (y 15 3) + h 11 4 = 0 := by have k := S.zv 11 15 rfl; rw [t15] at k; linarith only [k]
  have f11_9 : h 11 0 * (y 9 0) + h 11 1 * (y 9 1) + h 11 2 * (y 9 2) + h 11 3 * (y 9 3) + h 11 4 = 0 := by have k := S.zv 11 9 rfl; rw [t9] at k; linarith only [k]
  have f11_4 : h 11 0 * (y 4 0) + h 11 1 * (y 4 1) + h 11 2 * (y 4 2) + h 11 3 * (y 4 3) + h 11 4 = 0 := by have k := S.zv 11 4 rfl; rw [t4] at k; linarith only [k]
  have f11_3 := S.z3 11 rfl
  have g11_2 := S.p2 11 rfl
  have ela : e = lam * ka := by
    have k : (-h 11 1 + h 11 2 + h 11 3) * ((e) - (lam * ka)) = 0 := by linarith only [f11_15, m1 V_0 (h 11 0), m1 V_1 (h 11 1), m1 V_2 (h 11 2), m1 V_3 (h 11 3), m1 V_4 (h 11 4), m1 f11_9 (rV), m1 f11_3 (qV * qD), m1 f11_4 (qV * rD), m1 D_0 (h 11 0 * (qV)), m1 D_1 (h 11 1 * (qV)), m1 D_2 (h 11 2 * (qV)), m1 D_3 (h 11 3 * (qV)), m1 D_4 (h 11 4 * (qV)), m1 he (h 11 1), m1 he (h 11 2), m1 he (h 11 3), m1 hlam (ka * h 11 1), m1 hlam (ka * h 11 2), m1 hlam (ka * h 11 3), m1 hka (qV * h 11 1), m1 hka (qV * h 11 2), m1 hka (qV * h 11 3), m1 pqD (qV * h 11 1), m1 pqD (qV * h 11 2), m1 pqD (qV * h 11 3)]
    linarith only [c0 g11_2 k]
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k * (ka) = z - q := ⟨_, div_mul_cancel₀ (z - q) (ne_of_gt ka0)⟩
  have k0 : 0 < k := (mul_pos_iff_of_pos_right ka0).mp (by rw [hk]; exact zq)
  obtain ⟨xo, hxo⟩ : ∃ xo, xo = z + k * e := ⟨_, rfl⟩
  have xl : xo = z + lam * (z - q) := by linarith only [hxo, m1 ela (k), m1 hk (lam)]
  have pxe : p = xo + e - 1 := by linarith only [V_3, x153, he, m1 hlam (y 5 3), m1 x53q (lam), m1 rV1 (y 9 3), m1 hz (1 + lam), xl]
  have x152 : y 15 2 = a * xo + e := by linarith only [V_2, he, m1 hlam (y 5 2), m1 x52q (lam), m1 rV1 (y 9 2), m1 x92 (1 + lam), m1 xl (a)]
  have H1 : Ho = -e - lam * y 5 1 + (1 + lam) * y 9 1 := by linarith only [V_1, x151, he, m1 hlam (y 5 1), m1 rV1 (y 9 1)]
  have G1 : y 15 0 = -lam * y 5 0 + (1 + lam) * y 9 0 := by linarith only [V_0, m1 hlam (y 5 0), m1 rV1 (y 9 0)]
  obtain ⟨pW, qW, rW, hpW, hqW, hrW, EW⟩ := S.qd 0 2 15 14 9 10 0 7 11 10 1 rfl
  have W_0 : y 14 0 = pW + rW * (y 15 0) := by have k := EW 0; first | (rw [S.v0_0, S.v2_0] at k; linarith only [k]) | norm_num
  have W_1 : y 14 1 = (-qW) * (-1) + rW * (y 15 1) := by have k := EW 1; first | (rw [S.v0_1, S.v2_1] at k; linarith only [k]) | norm_num
  have W_2 : y 14 2 = pW + (-qW) + rW * (y 15 2) := by have k := EW 2; first | (rw [S.v0_2, S.v2_2] at k; linarith only [k]) | norm_num
  have W_3 : y 14 3 = pW + (-qW) + rW * (y 15 3) := by have k := EW 3; first | (rw [S.v0_3, S.v2_3] at k; linarith only [k]) | norm_num
  have W_4 : 1 = pW + rW := by have k := EW 4; first | (rw [S.v0_4, S.v2_4, t15, t14] at k; linarith only [k]) | norm_num
  obtain ⟨j, hj⟩ : ∃ j, j = pW := ⟨_, rfl⟩
  have jp : 0 < j := by rw [hj]; exact hpW
  have rW1 : rW = 1 - j := by linarith only [W_4, hj]
  have f18_14 : h 18 0 * (y 14 0) + h 18 1 * (y 14 1) + h 18 2 * (y 14 2) + h 18 3 * (y 14 3) + h 18 4 = 0 := by have k := S.zv 18 14 rfl; rw [t14] at k; linarith only [k]
  have f18_0 := S.z0 18 rfl
  have f18_5 : h 18 0 * (y 5 0) + h 18 1 * (y 5 1) + h 18 2 * (y 5 2) + h 18 3 * (y 5 3) + h 18 4 = 0 := by have k := S.zv 18 5 rfl; rw [t5] at k; linarith only [k]
  have f18_9 : h 18 0 * (y 9 0) + h 18 1 * (y 9 1) + h 18 2 * (y 9 2) + h 18 3 * (y 9 3) + h 18 4 = 0 := by have k := S.zv 18 9 rfl; rw [t9] at k; linarith only [k]
  have g18_2 := S.p2 18 rfl
  have eps : qW = (1 - j) * e := by
    have k : (-h 18 1 + h 18 2 + h 18 3) * ((qW) - ((1 - j) * e)) = 0 := by linarith only [f18_14, m1 W_0 (h 18 0), m1 W_1 (h 18 1), m1 W_2 (h 18 2), m1 W_3 (h 18 3), m1 W_4 (h 18 4), m1 f18_0 (pW), m1 V_0 (rW * h 18 0), m1 V_1 (rW * h 18 1), m1 V_2 (rW * h 18 2), m1 V_3 (rW * h 18 3), m1 V_4 (rW * h 18 4), m1 f18_5 (rW * qV), m1 f18_9 (rW * rV), m1 rW1 (e * h 18 1), m1 rW1 (e * h 18 2), m1 rW1 (e * h 18 3), m1 he (rW * h 18 1), m1 he (rW * h 18 2), m1 he (rW * h 18 3)]
    linarith only [c0 g18_2 k]
  have w0a : y 14 0 = j + (1 - j) * (L * Ho - l) := by linarith only [W_0, hj, m1 rW1 (y 15 0), m1 x150 (1 - j), m1 x151 ((1 - j) * L)]
  have w1a : y 14 1 = (1 - j) * (e + Ho) := by linarith only [W_1, eps, m1 rW1 (y 15 1), m1 x151 (1 - j)]
  have w2a : y 14 2 = j + (1 - j) * (a * xo) := by linarith only [W_2, hj, eps, m1 rW1 (y 15 2), m1 x152 (1 - j)]
  have w3a : y 14 3 = j + (1 - j) * xo := by linarith only [W_3, hj, eps, m1 rW1 (y 15 3), m1 x153 (1 - j), m1 pxe (1 - j)]
  obtain ⟨Bo, hBo⟩ : ∃ Bo : ℝ, Bo * (L) = 1 + l := ⟨_, div_mul_cancel₀ (1 + l) (ne_of_gt L0)⟩
  have B0 : 0 < Bo := (mul_pos_iff_of_pos_right L0).mp (by rw [hBo]; exact l1)
  have ej : j * (Bo + e) = e := by
    have k : (L) * ((j * (Bo + e)) - (e)) = 0 := by linarith only [w0a, x140, m1 w1a (L), m1 hBo (j)]
    linarith only [c0 L0 k]
  obtain ⟨Jo, hJo⟩ : ∃ Jo, Jo = j * (Ho - Bo) := ⟨_, rfl⟩
  have x141 : y 14 1 = Ho - Jo := by linarith only [w1a, hJo, ej]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D * (b - a) = 1 - a := ⟨_, div_mul_cancel₀ (1 - a) (ne_of_gt ab)⟩
  have edu : du = j * D := by
    have k : (b - a) * ((du) - (j * D)) = 0 := by linarith only [j2, j3, w2a, w3a, m1 j3 (a), m1 w3a (a), m1 hD (j)]
    linarith only [c0 ab k]
  have eu : u = xo - j * (xo - 1 + D) := by linarith only [j3, w3a, edu]
  obtain ⟨pX, qX, rX, hpX, hqX, hrX, EX⟩ := S.qd 6 8 9 17 17 23 5 20 18 7 0 rfl
  have X_0 : y 17 0 = pX * (y 6 0) + rX * (y 9 0) := by have k := EX 0; first | (rw [S.v8_0] at k; linarith only [k]) | norm_num
  have X_1 : y 17 1 = pX * (y 6 1) + (-qX) * (-1) + rX * (y 9 1) := by have k := EX 1; first | (rw [S.v8_1] at k; linarith only [k]) | norm_num
  have X_2 : y 17 2 = pX * (y 6 2) + rX * (y 9 2) := by have k := EX 2; first | (rw [S.v8_2] at k; linarith only [k]) | norm_num
  have X_3 : y 17 3 = pX + rX * (y 9 3) := by have k := EX 3; first | (rw [S.v8_3, S.w6] at k; linarith only [k]) | norm_num
  have X_4 : 1 = rX := by have k := EX 4; first | (rw [S.s6, S.v8_4, t9, t17] at k; linarith only [k]) | norm_num
  obtain ⟨De, hDe⟩ : ∃ De, De = pX := ⟨_, rfl⟩
  have De0 : 0 < De := by rw [hDe]; exact hpX
  have rX1 : rX = 1 := by linarith only [X_4]
  have s0 : y 17 0 = De * g + y 9 0 := by linarith only [X_0, m1 hDe (g), m1 hg (pX), m1 rX1 (y 9 0)]
  have s2 : y 17 2 = a * z + b * De := by linarith only [X_2, m1 hDe (b), m1 hb (pX), m1 rX1 (y 9 2), x92]
  have s3 : y 17 3 = z + De := by linarith only [X_3, hDe, m1 rX1 (y 9 3), hz]
  obtain ⟨pY, qY, rY, hpY, hqY, hrY, EY⟩ := S.qd 6 7 13 17 19 23 8 15 25 8 0 rfl
  have Y_0 : y 17 0 = pY * (y 6 0) + (-qY) + rY * (y 13 0) := by have k := EY 0; first | (rw [S.v7_0] at k; linarith only [k]) | norm_num
  have Y_1 : y 17 1 = pY * (y 6 1) + rY * (y 13 1) := by have k := EY 1; first | (rw [S.v7_1] at k; linarith only [k]) | norm_num
  have Y_2 : y 17 2 = pY * (y 6 2) + rY * (y 13 2) := by have k := EY 2; first | (rw [S.v7_2] at k; linarith only [k]) | norm_num
  have Y_3 : y 17 3 = pY + rY * (y 13 3) := by have k := EY 3; first | (rw [S.v7_3, S.w6] at k; linarith only [k]) | norm_num
  have Y_4 : 1 = rY := by have k := EY 4; first | (rw [S.s6, S.v7_4, t13, t17] at k; linarith only [k]) | norm_num
  have rY1 : rY = 1 := by linarith only [Y_4]
  have s1 : y 17 1 = Ho - De := by linarith only [Y_1, Y_3, m1 x61 (pY), m1 rY1 (y 13 1), m1 rY1 (y 13 3), x131, x133, s3]
  obtain ⟨pZ, qZ, rZ, hpZ, hqZ, hrZ, EZ⟩ := S.qd 5 9 17 10 18 22 7 17 24 11 0 rfl
  have Z_0 : 0 = pZ * (y 5 0) + (-qZ) * (y 9 0) + rZ * (y 17 0) := by have k := EZ 0; first | (rw [S.v10_0] at k; linarith only [k]) | norm_num
  have Z_1 : 0 = pZ * (y 5 1) + (-qZ) * (y 9 1) + rZ * (y 17 1) := by have k := EZ 1; first | (rw [S.v10_1] at k; linarith only [k]) | norm_num
  have Z_2 : 1 = pZ * (y 5 2) + (-qZ) * (y 9 2) + rZ * (y 17 2) := by have k := EZ 2; first | (rw [S.v10_2] at k; linarith only [k]) | norm_num
  have Z_3 : 0 = pZ * (y 5 3) + (-qZ) * (y 9 3) + rZ * (y 17 3) := by have k := EZ 3; first | (rw [S.v10_3] at k; linarith only [k]) | norm_num
  have Z_4 : 0 = pZ + (-qZ) + rZ := by have k := EZ 4; first | (rw [t5, t9, t17, S.v10_4] at k; linarith only [k]) | norm_num
  obtain ⟨c, hc⟩ : ∃ c, c = y 9 0 - g * z := ⟨_, rfl⟩
  have x50c : y 5 0 = g * q + c := by
    have k : (pZ) * ((y 5 0) - (g * q + c)) = 0 := by linarith only [Z_0, m1 Z_3 (g), m1 Z_4 (y 9 0), m1 Z_4 (g * z), m1 s0 (rZ), m1 s3 (rZ * g), m1 x53q (pZ * g), m1 hz (qZ * g), m1 hc (pZ)]
    linarith only [c0 hpZ k]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m * (De) = y 17 1 - y 9 1 := ⟨_, div_mul_cancel₀ (y 17 1 - y 9 1) (ne_of_gt De0)⟩
  obtain ⟨n, hn⟩ : ∃ n, n = y 9 1 - m * z := ⟨_, rfl⟩
  have x51c : y 5 1 = m * q + n := by
    have k : (pZ) * ((y 5 1) - (m * q + n)) = 0 := by linarith only [Z_1, m1 Z_3 (m), m1 Z_4 (y 9 1), m1 Z_4 (m * z), m1 hm (rZ), m1 s3 (rZ * m), m1 x53q (pZ * m), m1 hz (qZ * m), m1 hn (pZ)]
    linarith only [c0 hpZ k]
  have en : n = Ho + e - m * xo := by linarith only [H1, m1 x51c (lam), m1 hn (1 + lam), m1 xl (m)]
  have ec : c = L * Ho - g * xo - l := by linarith only [G1, x150, m1 x151 (L), m1 x50c (lam), m1 hc (1 + lam), m1 xl (g)]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * (L) = g := ⟨_, div_mul_cancel₀ (g) (ne_of_gt L0)⟩
  have r0 : 0 < r := (mul_pos_iff_of_pos_right L0).mp (by rw [hr]; exact g0)
  have eDe : De * (1 + r) = r * k * e := by
    have k : (L) * ((De * (1 + r)) - (r * k * e)) = 0 := by linarith only [s0, x170, m1 s1 (L), hc, ec, m1 hr (De), m1 hr (k * e), m1 hxo (g)]
    linarith only [c0 L0 k]
  have m2 : m * (k * e - De) = e + De := by linarith only [hm, s1, hn, en, m1 hxo (m)]
  have m3 : m * De = r * (e + De) := by linarith only [m1 eDe (m), m1 m2 (r)]
  have em : m * k = r * k + 1 + r := by
    have k : (De) * ((m * k) - (r * k + 1 + r)) = 0 := by linarith only [m1 m3 (k), eDe]
    linarith only [c0 De0 k]
  have m0 : 0 < m := (mul_pos_iff_of_pos_right k0).mp (by rw [em]; linarith only [mul_pos r0 k0, r0])
  have rk0 : 0 < r * k := mul_pos r0 k0
  obtain ⟨Co, hCo⟩ : ∃ Co, Co = (a * k + 1) * e := ⟨_, rfl⟩
  have C0 : 0 < Co := by rw [hCo]; exact mul_pos (by linarith only [mul_pos a0 k0]) e0
  obtain ⟨Mo1, hMo1⟩ : ∃ Mo1 : ℝ, Mo1 * (r * k) = (a * k + 1) * (1 + r) := ⟨_, div_mul_cancel₀ ((a * k + 1) * (1 + r)) (ne_of_gt rk0)⟩
  obtain ⟨Mo, hMo⟩ : ∃ Mo, Mo = Mo1 - b := ⟨_, rfl⟩
  have eM : Mo * (r * k) = (a * k + 1) * (1 + r) - b * (r * k) := by linarith only [m1 hMo (r * k), hMo1]
  have MD : Mo * De = Co - b * De := by
    have k : (r * k) * ((Mo * De) - (Co - b * De)) = 0 := by linarith only [m1 eM (De), m1 eDe (a * k + 1), m1 hCo (r * k)]
    linarith only [c0 rk0 k]
  have f25_16 := S.z16 25 rfl
  have f25_14 : h 25 0 * (y 14 0) + h 25 1 * (y 14 1) + h 25 2 * (y 14 2) + h 25 3 * (y 14 3) + h 25 4 = 0 := by have k := S.zv 25 14 rfl; rw [t14] at k; linarith only [k]
  have f25_15 : h 25 0 * (y 15 0) + h 25 1 * (y 15 1) + h 25 2 * (y 15 2) + h 25 3 * (y 15 3) + h 25 4 = 0 := by have k := S.zv 25 15 rfl; rw [t15] at k; linarith only [k]
  have f25_17 : h 25 0 * (y 17 0) + h 25 1 * (y 17 1) + h 25 2 * (y 17 2) + h 25 3 * (y 17 3) + h 25 4 = 0 := by have k := S.zv 25 17 rfl; rw [t17] at k; linarith only [k]
  have f25_18 : h 25 0 * (y 18 0) + h 25 1 * (y 18 1) + h 25 2 * (y 18 2) + h 25 3 * (y 18 3) + h 25 4 = 0 := by have k := S.zv 25 18 rfl; rw [t18] at k; linarith only [k]
  have g25_10 := S.p10 25 rfl
  obtain ⟨sg, hsg⟩ : ∃ sg, sg = -(h 25 0 * L + h 25 1) := ⟨_, rfl⟩
  obtain ⟨Rr, hRr⟩ : ∃ Rr, Rr = y 18 1 := ⟨_, rfl⟩
  have b25_14 : sg * (Ho - (Ho - Jo)) = h 25 2 * (a * xo + e - y 14 2) := by linarith only [f25_14, f25_15, m1 f25_16 (y 14 3), m1 f25_16 (y 15 3), m1 x140 (h 25 0), m1 x150 (h 25 0), m1 x151 (h 25 0 * L), m1 x151 (h 25 1), m1 x152 (h 25 2), m1 hsg (Ho), m1 hsg (Ho - Jo), m1 x141 (h 25 0 * L), m1 x141 (h 25 1)]
  have b25_17 : sg * (Ho - (Ho - De)) = h 25 2 * (a * xo + e - (a * z + b * De)) := by linarith only [f25_17, f25_15, m1 f25_16 (y 17 3), m1 f25_16 (y 15 3), m1 x170 (h 25 0), m1 x150 (h 25 0), m1 x151 (h 25 0 * L), m1 x151 (h 25 1), m1 x152 (h 25 2), m1 hsg (Ho), m1 hsg (Ho - De), m1 s1 (h 25 0 * L), m1 s1 (h 25 1), m1 s2 (h 25 2)]
  have b25_18 : sg * (Ho - (Rr)) = h 25 2 * (a * xo + e - (a * z)) := by linarith only [f25_18, f25_15, m1 f25_16 (y 18 3), m1 f25_16 (y 15 3), m1 x180 (h 25 0), m1 x150 (h 25 0), m1 x151 (h 25 0 * L), m1 x151 (h 25 1), m1 x152 (h 25 2), m1 hsg (Ho), m1 hsg (Rr), m1 x182 (h 25 2), m1 hRr (h 25 0 * L), m1 hRr (h 25 1)]
  have sM : sg = h 25 2 * Mo := by
    have k : (De) * ((sg) - (h 25 2 * Mo)) = 0 := by linarith only [b25_17, m1 hxo (h 25 2 * a), m1 MD (h 25 2), m1 hCo (h 25 2)]
    linarith only [c0 De0 k]
  have MJ : Mo * Jo = a * xo + e - y 14 2 := by
    have k : (h 25 2) * ((Mo * Jo) - (a * xo + e - y 14 2)) = 0 := by linarith only [b25_14, m1 sM (Jo)]
    linarith only [c0 g25_10 k]
  have MR : Mo * (Ho - Rr) = Co := by
    have k : (h 25 2) * ((Mo * (Ho - Rr)) - (Co)) = 0 := by linarith only [b25_18, m1 sM (Ho - Rr), m1 hxo (h 25 2 * a), m1 hCo (h 25 2)]
    linarith only [c0 g25_10 k]
  have h1 : Mo * (Ho - Bo) = a * xo + Bo + e - 1 := by
    have k : (j) * ((Mo * (Ho - Bo)) - (a * xo + Bo + e - 1)) = 0 := by linarith only [MJ, m1 hJo (Mo), w2a, ej]
    linarith only [c0 jp k]
  have f22_10 := S.z10 22 rfl
  have f22_11 : h 22 0 * (y 11 0) + h 22 1 * (y 11 1) + h 22 2 * (y 11 2) + h 22 3 * (y 11 3) + h 22 4 = 0 := by have k := S.zv 22 11 rfl; rw [t11] at k; linarith only [k]
  have f22_17 : h 22 0 * (y 17 0) + h 22 1 * (y 17 1) + h 22 2 * (y 17 2) + h 22 3 * (y 17 3) + h 22 4 = 0 := by have k := S.zv 22 17 rfl; rw [t17] at k; linarith only [k]
  have f22_18 : h 22 0 * (y 18 0) + h 22 1 * (y 18 1) + h 22 2 * (y 18 2) + h 22 3 * (y 18 3) + h 22 4 = 0 := by have k := S.zv 22 18 rfl; rw [t18] at k; linarith only [k]
  have g22_16 := S.p16 22 rfl
  have k224 : h 22 4 = l * (h 22 0 + h 22 3) := by linarith only [f22_11, m1 x110 (h 22 0), m1 x111 (h 22 1), m1 x112 (h 22 2), m1 x113 (h 22 3), f22_10]
  have b22_17 : (h 22 0 * L + h 22 1) * (Ho - De) = -h 22 3 * (z + De + l) := by linarith only [f22_17, m1 f22_10 (y 17 2), m1 x170 (h 22 0), m1 s1 (h 22 0 * L), m1 s1 (h 22 1), m1 s3 (h 22 3), k224]
  have b22_18 : (h 22 0 * L + h 22 1) * Rr = -h 22 3 * (z + l) := by linarith only [f22_18, m1 f22_10 (y 18 2), m1 x180 (h 22 0), m1 hRr (h 22 0 * L), m1 hRr (h 22 1), m1 x183 (h 22 3), k224]
  have RS : Rr * (z + De + l) = (Ho - De) * (z + l) := by
    have k : (-h 22 3) * ((Rr * (z + De + l)) - ((Ho - De) * (z + l))) = 0 := by linarith only [m1 b22_17 (Rr), m1 b22_18 (Ho - De)]
    linarith only [c0 g22_16 k]
  have eRr : Mo * Rr = b * (z + l) := by
    have k : (De) * ((Mo * Rr) - (b * (z + l))) = 0 := by linarith only [m1 RS (Mo), m1 MR (z + l), m1 MD (z + l)]
    linarith only [c0 De0 k]
  have h2 : (1 + Mo) * Bo = 1 + b * l + (b - a) * z := by linarith only [h1, MR, eRr, hCo, m1 hxo (a)]
  have ka1 : ka * (k + u) = z - u := by linarith only [hk, hq]
  have zk : 0 < z + k := by linarith only [z0, k0]
  have y40 : (1 + ka) * (y 4 0 - g * u) = c := by linarith only [x50, x50c, m1 hq (g)]
  have y41 : (1 + ka) * (y 4 1 - m * u) = n := by linarith only [x51, x51c, m1 hq (m)]
  have d0 : y 4 0 - g * u = j * (1 - g) + (1 - j) * c := by linarith only [j0, w0a, m1 ec (1 - j), m1 j3 (g), m1 w3a (g)]
  have d1 : y 4 1 - m * u = (1 - j) * n - m * j + (m - yo) * du := by linarith only [j1y, w1a, m1 en (1 - j), m1 j3 (m), m1 w3a (m)]
  have jT : z - u - j * (z + k) = j * (D - 1 - k * (1 + Bo)) := by linarith only [eu, m1 ej (k), hxo, m1 hxo (j)]
  have h3 : c * (D - 1 - k * (1 + Bo)) = (g - 1) * (z + k) := by
    have k : (j) * ((c * (D - 1 - k * (1 + Bo))) - ((g - 1) * (z + k))) = 0 := by linarith only [m1 y40 (k + u), m1 d0 ((1 + ka) * (k + u)), m1 ka1 (j * (1 - g) + (1 - j) * c), m1 jT (c)]
    linarith only [c0 jp k]
  have h5a : n * (D - 1 - k * (1 + Bo)) = (z + k) * ((yo - m) * D + m) := by
    have k : (j) * ((n * (D - 1 - k * (1 + Bo))) - ((z + k) * ((yo - m) * D + m))) = 0 := by linarith only [m1 y41 (k + u), m1 d1 ((1 + ka) * (k + u)), m1 ka1 ((1 - j) * n - m * j + (m - yo) * du), m1 jT (n), m1 edu ((m - yo) * (z + k))]
    linarith only [c0 jp k]
  have h5 : c * (D * yo - (D - 1) * m) = (g - 1) * n := by
    have k : (z + k) * ((c * (D * yo - (D - 1) * m)) - ((g - 1) * n)) = 0 := by linarith only [m1 h5a (c), m1 h3 (n)]
    linarith only [c0 zk k]
  have y41b : y 4 1 = Ho - Jo - du * yo := by linarith only [j1y, x141]
  have h6 : Bo * (a * k * Ho - a * z + 1) - (1 - a) * Ho + D * (yo * (a * z - 1) - a * Ho) = 0 := by
    have k : (j) * ((Bo * (a * k * Ho - a * z + 1) - (1 - a) * Ho + D * (yo * (a * z - 1) - a * Ho)) - (0)) = 0 := by linarith only [U1, m1 y41b (a * z - 1), m1 hJo (a * z - 1), m1 edu ((a * z - 1) * yo), m1 eu (a * Ho), m1 hxo (a * Ho), m1 hxo (a * j * Ho), m1 ej (a * k * Ho)]
    linarith only [c0 jp k]
  obtain ⟨pQ, qQ, rQ, hpQ, hqQ, hrQ, EQ⟩ := S.qd 9 15 1 3 7 11 9 8 2 12 0 rfl
  have Q_0 : 0 = pQ * (y 9 0) + (-qQ) * (y 15 0) + rQ * (y 1 0) := by have k := EQ 0; first | (rw [S.v3_0] at k; linarith only [k]) | norm_num
  have Q_1 : -1 = pQ * (y 9 1) + (-qQ) * (y 15 1) + rQ * (y 1 1) := by have k := EQ 1; first | (rw [S.v3_1] at k; linarith only [k]) | norm_num
  have Q_2 : 1 = pQ * (y 9 2) + (-qQ) * (y 15 2) + rQ * (y 1 2) := by have k := EQ 2; first | (rw [S.v3_2] at k; linarith only [k]) | norm_num
  have Q_3 : 1 = pQ * (y 9 3) + (-qQ) * (y 15 3) + rQ * (y 1 3) := by have k := EQ 3; first | (rw [S.v3_3] at k; linarith only [k]) | norm_num
  have Q_4 : 1 = pQ + (-qQ) := by have k := EQ 4; first | (rw [t9, t15, S.s1, S.v3_4] at k; linarith only [k]) | norm_num
  obtain ⟨qq, hqq⟩ : ∃ qq, qq = qQ := ⟨_, rfl⟩
  have qq0 : 0 < qq := by rw [hqq]; exact hqQ
  have pQ1 : pQ = 1 + qq := by linarith only [Q_4, hqq]
  have Q0 : (1 + qq) * (g * z + c) - qq * (g * xo + c) + rQ * w = 0 := by linarith only [Q_0, m1 pQ1 (y 9 0), m1 hqq (y 15 0), m1 hc (1 + qq), m1 x150 (qq), m1 x151 (qq * L), m1 ec (qq), m1 hw (rQ)]
  have Q1 : (1 + qq) * (m * z + n) - qq * Ho - rQ * ZZ = -1 := by linarith only [Q_1, m1 pQ1 (y 9 1), m1 hqq (y 15 1), m1 hn (1 + qq), m1 x151 (qq), m1 x11 (rQ)]
  have Q2 : (1 + qq) * (a * z) - qq * (a * xo + e) + rQ * (ZZ - 1) = 1 := by linarith only [Q_2, m1 pQ1 (y 9 2), m1 hqq (y 15 2), m1 x92 (1 + qq), m1 x152 (qq), m1 x12 (rQ)]
  have Q3 : (1 + qq) * z - qq * (xo + e) + rQ * ZZ = 1 := by linarith only [Q_3, m1 pQ1 (y 9 3), m1 hqq (y 15 3), m1 hz (1 + qq), m1 x153 (qq), m1 pxe (qq), m1 hZZ (rQ)]
  have hqn : n + (m + 1) * z = qq * ((m + 1) * (xo - z)) := by linarith only [Q1, Q3, m1 en (qq)]
  have rQe : rQ = (1 - a) * (qq * (xo - z) - z) := by linarith only [Q2, Q3]
  have hrr : (m + 1) * rQ = (1 - a) * n := by linarith only [m1 rQe (m + 1), m1 hqn (1 - a)]
  have m10 : 0 < m + 1 := by linarith only [m0]
  have n0 : 0 < n := cpos a1 (by rw [← hrr]; exact mul_pos m10 hrQ)
  have ZZe : ZZ * rQ = 1 + (1 + qq) * (m * z + n) - qq * Ho := by linarith only [Q1]
  have h4a : (1 - a) * c = rQ * (g - (1 - a) * w) := by linarith only [m1 Q0 (1 - a), m1 rQe (g)]
  have h4 : (g - (1 - a) * w) * n = c * (1 + m) := by
    have k : (1 - a) * (((g - (1 - a) * w) * n) - (c * (1 + m))) = 0 := by linarith only [m1 h4a (m + 1), m1 hrr (g - (1 - a) * w)]
    linarith only [c0 a1 k]
  have f21_16 := S.z16 21 rfl
  have f21_4 : h 21 0 * (y 4 0) + h 21 1 * (y 4 1) + h 21 2 * (y 4 2) + h 21 3 * (y 4 3) + h 21 4 = 0 := by have k := S.zv 21 4 rfl; rw [t4] at k; linarith only [k]
  have f21_5 : h 21 0 * (y 5 0) + h 21 1 * (y 5 1) + h 21 2 * (y 5 2) + h 21 3 * (y 5 3) + h 21 4 = 0 := by have k := S.zv 21 5 rfl; rw [t5] at k; linarith only [k]
  have f21_11 : h 21 0 * (y 11 0) + h 21 1 * (y 11 1) + h 21 2 * (y 11 2) + h 21 3 * (y 11 3) + h 21 4 = 0 := by have k := S.zv 21 11 rfl; rw [t11] at k; linarith only [k]
  have f21_13 : h 21 0 * (y 13 0) + h 21 1 * (y 13 1) + h 21 2 * (y 13 2) + h 21 3 * (y 13 3) + h 21 4 = 0 := by have k := S.zv 21 13 rfl; rw [t13] at k; linarith only [k]
  have f21_18 : h 21 0 * (y 18 0) + h 21 1 * (y 18 1) + h 21 2 * (y 18 2) + h 21 3 * (y 18 3) + h 21 4 = 0 := by have k := S.zv 21 18 rfl; rw [t18] at k; linarith only [k]
  have g21_10 := S.p10 21 rfl
  have g21_7 := S.p7 21 rfl
  have k214 : h 21 4 = 0 := by
    have k : (ka) * ((h 21 4) - (0)) = 0 := by linarith only [f21_4, m1 f21_4 (ka), f21_5, m1 x50 (h 21 0), m1 x51 (h 21 1), m1 x52 (h 21 2), m1 x53 (h 21 3)]
    linarith only [c0 ka0 k]
  have k212 : h 21 2 = l * h 21 0 := by linarith only [f21_11, m1 x110 (h 21 0), m1 x111 (h 21 1), m1 x112 (h 21 2), m1 x113 (h 21 3), m1 f21_16 (l), k214]
  obtain ⟨nu, hnu⟩ : ∃ nu : ℝ, nu * (h 21 0) = -h 21 1 := ⟨_, div_mul_cancel₀ (-h 21 1) (ne_of_gt g21_7)⟩
  have v18 : L * Rr - l + l * (a * z) = nu * Rr := by
    have k : (h 21 0) * ((L * Rr - l + l * (a * z)) - (nu * Rr)) = 0 := by linarith only [f21_18, m1 x180 (h 21 0), m1 hRr (L * h 21 0), m1 hRr (h 21 1), m1 x182 (h 21 2), m1 k212 (a * z), m1 f21_16 (y 18 3), k214, m1 hnu (Rr)]
    linarith only [c0 g21_7 k]
  have v13 : y 13 0 + l * (a * z) = nu * Ho := by
    have k : (h 21 0) * ((y 13 0 + l * (a * z)) - (nu * Ho)) = 0 := by linarith only [f21_13, m1 x131 (h 21 1), m1 x132 (h 21 2), m1 k212 (a * z), m1 f21_16 (y 13 3), k214, m1 hnu (Ho)]
    linarith only [c0 g21_7 k]
  have v4 : y 4 0 + l * (a * u) = nu * y 4 1 := by
    have k : (h 21 0) * ((y 4 0 + l * (a * u)) - (nu * y 4 1)) = 0 := by linarith only [f21_4, m1 x42 (h 21 2), m1 k212 (a * u), m1 f21_16 (y 4 3), k214, m1 hnu (y 4 1)]
    linarith only [c0 g21_7 k]
  have bzl : 0 < b * (z + l) := mul_pos b0 (by linarith only [z0, l0])
  obtain ⟨th, hth⟩ : ∃ th : ℝ, th * (b * (z + l)) = l * (a * z - 1) := ⟨_, div_mul_cancel₀ (l * (a * z - 1)) (ne_of_gt bzl)⟩
  have th0 : 0 < th := (mul_pos_iff_of_pos_right bzl).mp (by rw [hth]; exact mul_pos l0 (by linarith only [az]))
  have x130 : y 13 0 = L * Ho - l + th * Co := by
    have k : (b * (z + l)) * ((y 13 0) - (L * Ho - l + th * Co)) = 0 := by linarith only [m1 hth (Co), m1 v13 (b * (z + l)), m1 eRr (nu * Ho), m1 eRr (L * Ho), m1 eRr (l * (a * z)), m1 eRr (l), m1 v18 (Mo * Ho), m1 MR (l * (a * z - 1))]
    linarith only [c0 bzl k]
  have y40b : y 4 0 - L * y 4 1 + l = du * (L * yo - g) := by linarith only [j0, x140, m1 j1y (L)]
  have h7 : du * (L * yo - g) * (b * (z + l)) = l * (a * u - 1) * Co := by linarith only [m1 y40b (b * (z + l)), m1 v4 (b * (z + l)), m1 eRr (nu * y 4 1), m1 eRr (L * y 4 1), m1 eRr (l * (a * u)), m1 eRr (l), m1 v18 (Mo * y 4 1), m1 U1 (Mo * l), m1 MR (l * (a * u - 1))]
  obtain ⟨pT, qT, rT, hpT, hqT, hrT, ET⟩ := S.qd 12 13 16 15 16 25 19 15 24 14 0 rfl
  have T_0 : y 15 0 = pT * (y 12 0) + (-qT) * (y 13 0) := by have k := ET 0; first | (rw [S.v16_0] at k; linarith only [k]) | norm_num
  have T_1 : y 15 1 = pT * (y 12 1) + (-qT) * (y 13 1) := by have k := ET 1; first | (rw [S.v16_1] at k; linarith only [k]) | norm_num
  have T_2 : y 15 2 = pT * (y 12 2) + (-qT) * (y 13 2) := by have k := ET 2; first | (rw [S.v16_2] at k; linarith only [k]) | norm_num
  have T_3 : y 15 3 = pT * (y 12 3) + (-qT) * (y 13 3) + rT * (-1) := by have k := ET 3; first | (rw [S.v16_3] at k; linarith only [k]) | norm_num
  have T_4 : 1 = pT + (-qT) := by have k := ET 4; first | (rw [t12, t13, S.v16_4, t15] at k; linarith only [k]) | norm_num
  have pT1 : pT = 1 + qT := by linarith only [T_4]
  obtain ⟨Eo, hEo⟩ : ∃ Eo, Eo = (k + 1) * e := ⟨_, rfl⟩
  have E0 : 0 < Eo := by rw [hEo]; exact mul_pos (by linarith only [k0]) e0
  have T3 : rT = qT * Eo := by linarith only [T_3, x153, m1 pT1 (y 12 3), m1 x123 (1 + qT), m1 x133 (qT), m1 pxe (qT), m1 hxo (qT), m1 hEo (qT)]
  obtain ⟨To, hTo⟩ : ∃ To, To = (1 - b) * (e - 1) - (b - a) * xo := ⟨_, rfl⟩
  have T2 : (1 + qT) * To = qT * Co := by linarith only [T_2, x152, m1 pT1 (y 12 2), m1 x122 (1 + qT), m1 x132 (qT), m1 pxe (b * (1 + qT)), m1 hTo (1 + qT), m1 hCo (qT), m1 hxo (qT * a)]
  have qT1 : 0 < 1 + qT := by linarith only [hqT]
  have T0 : 0 < To := cpos qT1 (by rw [T2]; exact mul_pos hqT C0)
  have T0a : th * To = g * p - L * Ho + l := by
    have k : (1 + qT) * ((th * To) - (g * p - L * Ho + l)) = 0 := by linarith only [T_0, x150, m1 x151 (L), m1 pT1 (y 12 0), m1 x120 (1 + qT), m1 x130 (qT), m1 T2 (th)]
    linarith only [c0 qT1 k]
  have h8 : (g * (e - 1) - c) * (b * (z + l)) = l * (a * z - 1) * To := by linarith only [m1 T0a (b * (z + l)), m1 hth (To), m1 ec (b * (z + l)), m1 pxe (g * (b * (z + l)))]
  obtain ⟨pU, qU, rU, hpU, hqU, hrU, EU⟩ := S.qd 16 15 14 17 24 25 16 9 17 12 0 rfl
  have U_0 : y 17 0 = (-qU) * (y 15 0) + rU * (y 14 0) := by have k := EU 0; first | (rw [S.v16_0] at k; linarith only [k]) | norm_num
  have U_1 : y 17 1 = (-qU) * (y 15 1) + rU * (y 14 1) := by have k := EU 1; first | (rw [S.v16_1] at k; linarith only [k]) | norm_num
  have U_2 : y 17 2 = (-qU) * (y 15 2) + rU * (y 14 2) := by have k := EU 2; first | (rw [S.v16_2] at k; linarith only [k]) | norm_num
  have U_3 : y 17 3 = pU * (-1) + (-qU) * (y 15 3) + rU * (y 14 3) := by have k := EU 3; first | (rw [S.v16_3] at k; linarith only [k]) | norm_num
  have U_4 : 1 = (-qU) + rU := by have k := EU 4; first | (rw [S.v16_4, t15, t14, t17] at k; linarith only [k]) | norm_num
  have rU1 : rU = 1 + qU := by linarith only [U_4]
  have U1a : De = (1 + qU) * Jo := by linarith only [U_1, s1, m1 x151 (qU), m1 rU1 (y 14 1), m1 x141 (1 + qU)]
  have qU1 : 0 < 1 + qU := by linarith only [hqU]
  have J0 : 0 < Jo := cpos qU1 (by rw [← U1a]; exact De0)
  have JD : Jo < De := by linarith only [U1a, mul_pos hqU J0]
  have U3 : pU = (1 + qU) * (j + (1 - j) * xo) - qU * (p + 1) - z - De := by linarith only [U_3, s3, m1 x153 (qU), m1 rU1 (y 14 3), m1 w3a (1 + qU)]
  have mu : Jo * pU = Jo * Eo - De * j * (Ho + p) := by linarith only [m1 U3 (Jo), m1 U1a (j + (1 - j) * xo), m1 U1a (p + 1), m1 pxe (Jo), m1 pxe (De), m1 hxo (Jo), m1 hEo (Jo), m1 hJo (De), m1 ej (De), m1 pxe (De * j), m1 pxe (Jo * qU)]
  have EJ : De * j * (Ho + p) < Jo * Eo := by linarith only [mu, mul_pos J0 hpU]
  obtain ⟨pR, qR, rR, hpR, hqR, hrR, ER⟩ := S.qd 12 13 17 14 19 25 16 23 17 15 0 rfl
  have R_0 : y 14 0 = pR * (y 12 0) + (-qR) * (y 13 0) + rR * (y 17 0) := by have k := ER 0; first | (linarith only [k]) | norm_num
  have R_1 : y 14 1 = pR * (y 12 1) + (-qR) * (y 13 1) + rR * (y 17 1) := by have k := ER 1; first | (linarith only [k]) | norm_num
  have R_2 : y 14 2 = pR * (y 12 2) + (-qR) * (y 13 2) + rR * (y 17 2) := by have k := ER 2; first | (linarith only [k]) | norm_num
  have R_3 : y 14 3 = pR * (y 12 3) + (-qR) * (y 13 3) + rR * (y 17 3) := by have k := ER 3; first | (linarith only [k]) | norm_num
  have R_4 : 1 = pR + (-qR) + rR := by have k := ER 4; first | (rw [t12, t13, t17, t14] at k; linarith only [k]) | norm_num
  have R1 : rR * De = Jo := by linarith only [R_1, x141, m1 x121 (pR), m1 x131 (qR), m1 s1 (rR), m1 R_4 (Ho)]
  have R1b : rR * (1 + qU) = 1 := by
    have k : (Jo) * ((rR * (1 + qU)) - (1)) = 0 := by linarith only [R1, m1 U1a (rR)]
    linarith only [c0 J0 k]
  have R0 : pR * To = qR * Co := by
    have k : (th) * ((pR * To) - (qR * Co)) = 0 := by linarith only [R_0, m1 R_1 (L), m1 R_4 (l), x140, m1 x170 (rR), m1 x120 (pR), m1 x130 (qR), m1 x121 (pR * L), m1 x131 (qR * L), m1 T0a (pR)]
    linarith only [c0 th0 k]
  have R0b : qT * pR = qR * (1 + qT) := by
    have k : (To) * ((qT * pR) - (qR * (1 + qT))) = 0 := by linarith only [m1 R0 (qT), m1 T2 (qR)]
    linarith only [c0 T0 k]
  have N15 : 0 < a * xo + e := by rw [hxo]; linarith only [mul_pos a0 z0, mul_pos a0 (mul_pos k0 e0), e0]
  have T2n : qT * (a * z) = (1 + qT) * (1 + b * p) - (a * xo + e) := by linarith only [T_2, x152, m1 pT1 (y 12 2), m1 x122 (1 + qT), m1 x132 (qT)]
  have U2n : a * z + b * De = -qU * (a * xo + e) + (1 + qU) * y 14 2 := by linarith only [U_2, s2, m1 x152 (qU), m1 rU1 (y 14 2)]
  have R2 : qR = qT * rR * qU := by
    have k : (a * xo + e) * ((qR) - (qT * rR * qU)) = 0 := by linarith only [m1 R_2 (qT), m1 x122 (qT * pR), m1 x132 (qT * qR), m1 s2 (qT * rR), m1 T2n (qR), m1 U2n (qT * rR), m1 R0b (1 + b * p), m1 R1b (qT * y 14 2)]
    linarith only [c0 N15 k]
  have R3 : qR * rT = qT * rR * pU := by linarith only [m1 R_3 (qT), m1 x123 (qT * pR), m1 x133 (qT * qR), m1 T_3 (qR), m1 x153 (qR), m1 pT1 (qR * y 12 3), m1 x123 (qR * (1 + qT)), m1 x133 (qR * qT), m1 U_3 (qT * rR), m1 x153 (qT * rR * qU), m1 rU1 (qT * rR * y 14 3), m1 R0b (p + 1), m1 R1b (qT * y 14 3), m1 R2 (p + 1)]
  have R4 : qU * (qT * Eo) = pU := by
    have k : (qT * rR) * ((qU * (qT * Eo)) - (pU)) = 0 := by linarith only [R3, m1 R2 (rT), m1 T3 (qT * rR * qU)]
    linarith only [c0 (mul_pos hqT hrR) k]
  have h9 : (Jo * Eo - De * j * (Ho + p)) * (Co - To) = (De - Jo) * Eo * To := by
    have k : (qT) * (((Jo * Eo - De * j * (Ho + p)) * (Co - To)) - ((De - Jo) * Eo * To)) = 0 := by linarith only [m1 mu (qT * (Co - To)), m1 T2 (Jo * pU), m1 R4 (Jo * To), m1 U1a (qT * Eo * To)]
    linarith only [c0 hqT k]
  refine ⟨a, b, k, r, Bo, e, z, L, Ho, l, g, w, D, xo, p, c, j, du, u, Mo, m, n, yo, De, Jo, Eo, To, th, Co, ka, q, Rr, qq, rQ, ZZ, ?_, ?_⟩
  · exact ⟨a0, by linarith only [ab], b1, k0, r0, B0, e0, z0, L0, H0, l0, g1, p0, n0, T0, J0, JD, EJ, az, au, by linarith only [hBo], hr.symm, by linarith only [hwl, m1 hBo w], hD, hxo, pxe, ec, ej, edu, eu, eM, em, en, hyo, eDe, hJo, hEo, hTo, hth, hCo, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · exact ⟨ka1, hq, ka0, eRr, hqn, hrr, ZZe, ⟨hw.symm, x11, x12, hZZ.symm⟩, ⟨by linarith only [x50, x50c], by linarith only [x51, x51c], x42, hu.symm⟩, ⟨x50c, x51c, x52q, x53q⟩, ⟨hg.symm, x61, hb.symm, S.w6⟩,
      ⟨by linarith only [hc], by linarith only [hn], x92, hz.symm⟩, ⟨x110, x111, x112, x113⟩, ⟨x120, x121, x122, x123⟩, ⟨x130, x131, x132, x133⟩, ⟨by rw [x140, x141], x141, j2, j3⟩,
      ⟨by rw [x150, x151], x151, x152, x153⟩, ⟨by rw [x170, s1], s1, s2, s3⟩, ⟨by rw [x180, ← hRr], hRr.symm, x182, x183⟩⟩

end R19
end PT4
