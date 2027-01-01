/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Model

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file gives the incidence table of the polytopes with n + 17 vertices and the elementary steps that recover vectors from the table.

Objects. V and F are the names of vertices and forms (s_i, A_k, Z_k and f_i, L_k, M_k, Om, W, U); Ok n and OkF n say which names are present at the length n. Inc n f v is a table with the values true and false. In words:
- f_i has s_j for j in the list tS(i); it has A_k for all k if i is 0 or 1, else for k in the list tA(i); it has Z_k for all k if i is 2 or 3, else for k in the list tZ(i).
- L_k has s_0, s_1, A_{k+1}, A_{k+2}, Z_k, Z_{k+1}. M_k has s_2, s_3, A_k, A_{k+1}, Z_k, Z_{k+1}.
- Om has s_1, s_2, s_4, s_5, s_9, s_10, and Z_j with j = floor(n/2); it also has s_8 if n < 8.
- W has s_0, s_2, s_3, A_j and Z_j with 2j = n. U has s_0, s_1, s_2, A_j with 2j = n + 1 and Z_j with 2j + 1 = n.
Real n x h means: x gives a vector of R^5 to each vertex name and h gives a vector of R^5 to each form name, such that for all present f and v the dot product h_f . x_v is >= 0, and it is 0 if and only if Inc n f v is true. "u is a positive multiple of P" is the relation Pm u P.

Real.z, Real.p. These are the two directions of the definition: a true entry gives the value 0, and a false entry gives a value that is >= 0 and not 0.

Real.iv3, Real.iv4. Suppose that the forms g1, g2, ... and the vertices v1, v2, ... have a triangular pattern: g_i is not 0 at v_i and is 0 at all v_j with j > i. In a linear relation between the x(v_j) apply g1: the coefficient of x(v1) is 0. Then apply g2, and so on. So the vectors are linearly independent.
Real.if4. This is the same argument with the roles of vertices and forms exchanged: v1 is on g2, g3, g4 and not on g1, and so on.

Real.fstep. The form f is 0 at four vertices with linearly independent vectors. The vectors that are orthogonal to four independent vectors of R^5 form a line. h_f is on this line and is not 0. U is also on this line, because the x(v_i) are multiples of the P_i and U . P_i = 0; and U is not 0. So h_f = t U. At the fifth vertex v0, h_f . x(v0) > 0, x(v0) is a positive multiple of P0 and U . P0 > 0. So t > 0.

Real.vstep. The vertex v is on four forms with linearly independent vectors, and P is orthogonal to these four vectors. So x_v and P are on one line, both are not 0 (the fifth form is positive at both), and the factor is positive.

Real.plane. The forms f and g are 0 at v, a, b, c. The vectors h_g and h_f are linearly independent: w is on f and not on g, and w' is not on f. So the common zeros of f and g form a space of dimension 3. The vectors x_a, x_b, x_c are linearly independent and are in this space, so x_v is a linear combination of them. If B is orthogonal to x_a, x_b, x_c, then B is orthogonal to x_v.

=== STATEMENTS
* Real.z : Let Real n x h hold. If f and v are present at the length n (OkF n f and Ok n v) and Inc n f v is true, then h_f . x_v = 0.
  Reader verdict: FAITHFUL
* Real.p : Let Real n x h hold. If f and v are present at the length n and Inc n f v is false, then h_f . x_v > 0.
  Reader verdict: FAITHFUL
* Real.iv3 : Let Real n x h hold. Let v1, v2, v3 be present vertices and g1, g2, g3 present forms such that Inc is false at (g1,v1), true at (g1,v2), (g1,v3), false at (g2,v2), true at (g2,v3), false at (g3,v3). Then x(v1), x(v2), x(v3) are linearly independent over R.
  Reader verdict: FAITHFUL
* Real.iv4 : Let Real n x h hold. Let v1, ..., v4 be present vertices and g1, ..., g4 present forms such that Inc is false at (g_i, v_i) for each i and true at (g_i, v_j) for all i < j. Then x(v1), x(v2), x(v3), x(v4) are linearly independent over R.
  Reader verdict: FAITHFUL
* Real.if4 : Let Real n x h hold. Let g1, ..., g4 be present forms and v1, ..., v4 present vertices such that Inc is false at (g_i, v_i) for each i and true at (g_j, v_i) for all i < j. Then h(g1), h(g2), h(g3), h(g4) are linearly independent over R.
  Reader verdict: FAITHFUL
* Real.fstep : Let Real n x h hold. Let f be a present form, and v1, ..., v4, v0 present vertices, with x(v1), ..., x(v4) linearly independent, Inc n f v_i true for i = 1, ..., 4 and Inc n f v0 false. Let P1, ..., P4, P0, U be vectors of R^5 such that x(v_i) is a positive multiple of P_i for i = 0, ..., 4, U . P_i = 0 for i = 1, ..., 4 and U . P0 > 0. Then h_f is a positive multiple of U.
  Reader verdict: FAITHFUL
* Real.vstep : Let Real n x h hold. Let v be a present vertex and f1, ..., f4, f0 present forms, with h(f1), ..., h(f4) linearly independent, Inc n f_i v true for i = 1, ..., 4 and Inc n f0 v false. Let P be a vector of R^5 with h(f_i) . P = 0 for i = 1, ..., 4 and h(f0) . P > 0. Then x_v is a positive multiple of P.
  Reader verdict: FAITHFUL
* Real.plane : Let Real n x h hold. Let v, a, b, c, w, w' be present vertices and f, g present forms. Assume that x_a, x_b, x_c are linearly independent; that Inc n f is true at v, a, b, c, w and false at w'; and that Inc n g is true at v, a, b, c and false at w. Let B be a vector of R^5 with B . x_a = B . x_b = B . x_c = 0. Then B . x_v = 0.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

namespace HubS

open HubN

/-- the table; the one difference to `HubN.Inc` is the point s 8 = y6 on Om for n < 8 -/
def Inc (n : ℕ) : F → V → Bool
  | .f i, .s j => (tS i).contains j
  | .f i, .A k => if i ≤ 1 then true else (tA i).contains k
  | .f i, .Z k => if i = 2 ∨ i = 3 then true else (tZ i).contains k
  | .L _, .s j => decide (j < 2)
  | .L k, .A j => decide (j = k + 1 ∨ j = k + 2)
  | .L k, .Z j => decide (j = k ∨ j = k + 1)
  | .M _, .s j => decide (j = 2 ∨ j = 3)
  | .M k, .A j => decide (j = k ∨ j = k + 1)
  | .M k, .Z j => decide (j = k ∨ j = k + 1)
  | .Om, .s j => [1, 2, 4, 5, 9, 10].contains j || (decide (j = 8) && decide (n < 8))
  | .Om, .A _ => false
  | .Om, .Z j => decide (j = n / 2)
  | .W, .s j => [0, 2, 3].contains j
  | .W, .A j => decide (2 * j = n)
  | .W, .Z j => decide (2 * j = n)
  | .U, .s j => decide (j < 3)
  | .U, .A j => decide (2 * j = n + 1)
  | .U, .Z j => decide (2 * j + 1 = n)

/-- `x` and `h` realize the table. -/
def Real (n : ℕ) (x : V → E5) (h : F → E5) : Prop :=
  ∀ f v, OkF n f → Ok n v → 0 ≤ h f ⬝ᵥ x v ∧ (h f ⬝ᵥ x v = 0 ↔ Inc n f v = true)

macro "pat6" : tactic => `(tactic| first | rfl | (simp [Inc, tS, tA, tZ]; done) | (simp [Inc, tS, tA, tZ]; omega))

section

variable {n : ℕ} {x : V → E5} {h : F → E5}

theorem Real.z (R : Real n x h) (f : F) (v : V) (hf : OkF n f) (hv : Ok n v) (i : Inc n f v = true) : h f ⬝ᵥ x v = 0 :=
  (R f v hf hv).2.mpr i

theorem Real.p (R : Real n x h) (f : F) (v : V) (hf : OkF n f) (hv : Ok n v) (i : Inc n f v = false) : 0 < h f ⬝ᵥ x v :=
  lt_of_le_of_ne (R f v hf hv).1 fun h0 => by
    have := (R f v hf hv).2.mp h0.symm
    rw [i] at this; exact absurd this (by decide)

/-- three points with a triangular pattern -/
theorem Real.iv3 (R : Real n x h) (v1 v2 v3 : V) (g1 g2 g3 : F) (hv : Ok n v1 ∧ Ok n v2 ∧ Ok n v3) (hg : OkF n g1 ∧ OkF n g2 ∧ OkF n g3)
    (i : (Inc n g1 v1, Inc n g1 v2, Inc n g1 v3, Inc n g2 v2, Inc n g2 v3, Inc n g3 v3) = (false, true, true, false, true, false)) :
    LinearIndependent ℝ ![x v1, x v2, x v3] := by
  simp only [Prod.mk.injEq] at i
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := i
  obtain ⟨a1, a2, a3⟩ := hv
  obtain ⟨b1, b2, b3⟩ := hg
  exact Z.li3 (R.p g1 v1 b1 a1 i1).ne' (R.z g1 v2 b1 a2 i2) (R.z g1 v3 b1 a3 i3) (R.p g2 v2 b2 a2 i4).ne' (R.z g2 v3 b2 a3 i5)
    (Z.ne_of_dot (R.p g3 v3 b3 a3 i6))

/-- four points with a triangular pattern -/
theorem Real.iv4 (R : Real n x h) (v1 v2 v3 v4 : V) (g1 g2 g3 g4 : F) (hv : Ok n v1 ∧ Ok n v2 ∧ Ok n v3 ∧ Ok n v4)
    (hg : OkF n g1 ∧ OkF n g2 ∧ OkF n g3 ∧ OkF n g4)
    (i : (Inc n g1 v1, Inc n g1 v2, Inc n g1 v3, Inc n g1 v4, Inc n g2 v2, Inc n g2 v3, Inc n g2 v4, Inc n g3 v3, Inc n g3 v4, Inc n g4 v4)
      = (false, true, true, true, false, true, true, false, true, false)) :
    LinearIndependent ℝ ![x v1, x v2, x v3, x v4] := by
  simp only [Prod.mk.injEq] at i
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := i
  obtain ⟨a1, a2, a3, a4⟩ := hv
  obtain ⟨b1, b2, b3, b4⟩ := hg
  exact Z.li4 (R.p g1 v1 b1 a1 i1).ne' (R.z g1 v2 b1 a2 i2) (R.z g1 v3 b1 a3 i3) (R.z g1 v4 b1 a4 i4) (R.p g2 v2 b2 a2 i5).ne'
    (R.z g2 v3 b2 a3 i6) (R.z g2 v4 b2 a4 i7) (R.p g3 v3 b3 a3 i8).ne' (R.z g3 v4 b3 a4 i9) (Z.ne_of_dot (R.p g4 v4 b4 a4 i10))

/-- four forms with a triangular pattern -/
theorem Real.if4 (R : Real n x h) (g1 g2 g3 g4 : F) (v1 v2 v3 v4 : V) (hg : OkF n g1 ∧ OkF n g2 ∧ OkF n g3 ∧ OkF n g4)
    (hv : Ok n v1 ∧ Ok n v2 ∧ Ok n v3 ∧ Ok n v4)
    (i : (Inc n g1 v1, Inc n g2 v1, Inc n g3 v1, Inc n g4 v1, Inc n g2 v2, Inc n g3 v2, Inc n g4 v2, Inc n g3 v3, Inc n g4 v3, Inc n g4 v4)
      = (false, true, true, true, false, true, true, false, true, false)) :
    LinearIndependent ℝ ![h g1, h g2, h g3, h g4] := by
  simp only [Prod.mk.injEq] at i
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := i
  obtain ⟨a1, a2, a3, a4⟩ := hv
  obtain ⟨b1, b2, b3, b4⟩ := hg
  have c : ∀ g v, h g ⬝ᵥ x v = x v ⬝ᵥ h g := fun g v => dotProduct_comm _ _
  exact Z.li4 (p := x v1) (q := x v2) (r := x v3) (by rw [← c]; exact (R.p g1 v1 b1 a1 i1).ne') (by rw [← c]; exact R.z g2 v1 b2 a1 i2)
    (by rw [← c]; exact R.z g3 v1 b3 a1 i3) (by rw [← c]; exact R.z g4 v1 b4 a1 i4) (by rw [← c]; exact (R.p g2 v2 b2 a2 i5).ne')
    (by rw [← c]; exact R.z g3 v2 b3 a2 i6) (by rw [← c]; exact R.z g4 v2 b4 a2 i7) (by rw [← c]; exact (R.p g3 v3 b3 a3 i8).ne')
    (by rw [← c]; exact R.z g4 v3 b4 a3 i9) (Z.ne_of_dot' (R.p g4 v4 b4 a4 i10))

/-- FORM STEP: the form f holds four known independent points; U is a vector with these zeros and the right sign at one more point. -/
theorem Real.fstep (R : Real n x h) {f : F} {v1 v2 v3 v4 v0 : V} {P1 P2 P3 P4 P0 U : E5} (hi : LinearIndependent ℝ ![x v1, x v2, x v3, x v4])
    (hf : OkF n f) (hv : Ok n v1 ∧ Ok n v2 ∧ Ok n v3 ∧ Ok n v4) (hv0 : Ok n v0)
    (i : (Inc n f v1, Inc n f v2, Inc n f v3, Inc n f v4, Inc n f v0) = (true, true, true, true, false))
    (k1 : Pm (x v1) P1) (k2 : Pm (x v2) P2) (k3 : Pm (x v3) P3) (k4 : Pm (x v4) P4) (k0 : Pm (x v0) P0)
    (e1 : U ⬝ᵥ P1 = 0) (e2 : U ⬝ᵥ P2 = 0) (e3 : U ⬝ᵥ P3 = 0) (e4 : U ⬝ᵥ P4 = 0) (e0 : 0 < U ⬝ᵥ P0) : Pm (h f) U := by
  simp only [Prod.mk.injEq] at i
  obtain ⟨i1, i2, i3, i4, i0⟩ := i
  obtain ⟨a1, a2, a3, a4⟩ := hv
  have hp := R.p f v0 hf hv0 i0
  have u0 : U ≠ 0 := fun h0 => by rw [h0, zero_dotProduct] at e0; exact lt_irrefl _ e0
  have key : ∀ {v P}, Pm (x v) P → U ⬝ᵥ P = 0 → x v ⬝ᵥ U = 0 := by
    rintro v P ⟨c, _, hc⟩ he
    rw [hc, smul_dotProduct, dotProduct_comm, he, smul_zero]
  obtain ⟨t, _, ht⟩ := Z.meet_planes hi (key k1 e1) (key k2 e2) (key k3 e3) (key k4 e4) (by rw [dotProduct_comm]; exact R.z f v1 hf a1 i1)
    (by rw [dotProduct_comm]; exact R.z f v2 hf a2 i2) (by rw [dotProduct_comm]; exact R.z f v3 hf a3 i3)
    (by rw [dotProduct_comm]; exact R.z f v4 hf a4 i4) u0 (Z.ne_of_dot' hp)
  refine ⟨t, ?_, ht⟩
  obtain ⟨c, hc, hx⟩ := k0
  rw [ht, hx, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hp
  have := Z.pr hp hc
  exact Z.pl this e0

/-- POINT STEP: the point v lies on four independent forms that vanish at P; the sign comes from a fifth form. -/
theorem Real.vstep (R : Real n x h) {v : V} {f1 f2 f3 f4 f0 : F} {P : E5} (hi : LinearIndependent ℝ ![h f1, h f2, h f3, h f4]) (hv : Ok n v)
    (hf : OkF n f1 ∧ OkF n f2 ∧ OkF n f3 ∧ OkF n f4) (hf0 : OkF n f0)
    (i : (Inc n f1 v, Inc n f2 v, Inc n f3 v, Inc n f4 v, Inc n f0 v) = (true, true, true, true, false))
    (e1 : h f1 ⬝ᵥ P = 0) (e2 : h f2 ⬝ᵥ P = 0) (e3 : h f3 ⬝ᵥ P = 0) (e4 : h f4 ⬝ᵥ P = 0) (e0 : 0 < h f0 ⬝ᵥ P) : Pm (x v) P := by
  simp only [Prod.mk.injEq] at i
  obtain ⟨i1, i2, i3, i4, i0⟩ := i
  obtain ⟨a1, a2, a3, a4⟩ := hf
  have hp := R.p f0 v hf0 hv i0
  obtain ⟨t, _, ht⟩ := Z.meet_planes hi e1 e2 e3 e4 (R.z f1 v a1 hv i1) (R.z f2 v a2 hv i2) (R.z f3 v a3 hv i3) (R.z f4 v a4 hv i4)
    (Z.ne_of_dot e0) (Z.ne_of_dot hp)
  refine ⟨t, ?_, ht⟩
  rw [ht, dotProduct_smul, smul_eq_mul] at hp
  exact Z.pl hp e0

/-- PLANE STEP: a vector B that is 0 at three independent points of a 2-face (forms f and g) is 0 at each further point v of it.
`w` lies on f and not on g, `w'` is off f. -/
theorem Real.plane (R : Real n x h) {v a b c w w' : V} {f g : F} {B : E5} (hi : LinearIndependent ℝ ![x a, x b, x c])
    (hv : Ok n v ∧ Ok n a ∧ Ok n b ∧ Ok n c) (hw : Ok n w ∧ Ok n w') (hf : OkF n f ∧ OkF n g)
    (i : (Inc n f v, Inc n f a, Inc n f b, Inc n f c, Inc n f w, Inc n f w') = (true, true, true, true, true, false))
    (j : (Inc n g v, Inc n g a, Inc n g b, Inc n g c, Inc n g w) = (true, true, true, true, false))
    (ha : B ⬝ᵥ x a = 0) (hb : B ⬝ᵥ x b = 0) (hc : B ⬝ᵥ x c = 0) : B ⬝ᵥ x v = 0 := by
  simp only [Prod.mk.injEq] at i j
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := i
  obtain ⟨j1, j2, j3, j4, j5⟩ := j
  obtain ⟨a1, a2, a3, a4⟩ := hv
  obtain ⟨b1, b2⟩ := hf
  have hgf : LinearIndependent ℝ ![h g, h f] := by
    refine Z.li2 (p := x w) ?_ ?_ (Z.ne_of_dot' (R.p f w' b1 hw.2 i6))
    · rw [dotProduct_comm]; exact (R.p g w b2 hw.1 j5).ne'
    · rw [dotProduct_comm]; exact R.z f w b1 hw.1 i5
  obtain ⟨p, q, r, e⟩ := Z.in_plane hi hgf (R.z g a b2 a2 j2) (R.z g b b2 a3 j3) (R.z g c b2 a4 j4) (R.z g v b2 a1 j1) (R.z f a b1 a2 i2)
    (R.z f b b1 a3 i3) (R.z f c b1 a4 i4) (R.z f v b1 a1 i1)
  rw [e]; exact Z.dot3 p q r ha hb hc

end

end HubS

end PT4
