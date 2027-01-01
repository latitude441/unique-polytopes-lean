/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagCounterexample.Closure

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 12.2 and Lemma 12.3, Projectively unique polytopes in every dimension at least four: their number and their fields of realization.

Objects. FF is the space of functions F(x,z) = f(x) + g(z) with real polynomials f, g of degree at most 2. So F(x,z) = A x^2 + B x + S + P z^2 + Q z (FF_coef). The six caps are
R1 = 17x^2 + 78z^2 + 201x - 612z + 1444, R2 = 19x^2 + 81z^2 + 39x - 1047z + 3212, R3 = 7x^2 + 8z^2 - 41x + 30z + 52, R4 = 18x^2 + 5z^2 + 84x + 19z + 66, W1 = 120x^2 + 289z^2 - 240x - 1141z + 12, W2 = 40x^2 + 21z^2 - 105z - 4.
The value at a point (k+t, l) inside the grid edge from (k,l) to (k+1,l) is (1-t) F(k,l) + t F(k+1,l), and similarly for the edges (k,l),(k,l+1). The seven points are s1 = (1/10, 0), s2 = (-7/4, 3), s3 = (7/5, 4), s4 = (19/10, 0), s5 = (-9/5, 1), s6 = (-7/5, 4), s7 = (-1/10, 5).

lem_gadget.
(a) Completion of the squares shows that the ellipse of each cap lies in the open box -11 < x < 6, -11/2 < z < 17/2.
(b) By (a) an integer cell where a cap is <= 0 has -10 <= u <= 5 and -5 <= v <= 8. The values of the six caps at these 16 * 14 cells are integers; the table gives the zeros, that is, the rims: R1: (-10,3), (-5,6), (-4,2), (-2,5); R2: (-4,7), (-2,5), (-1,8), (2,6); R3: (1,-3), (3,-4), (4,0), (5,-1); R4: (-4,-2), (-3,1), (-2,-5), (-1,0); W1 and W2 have no zeros at integer cells. The same table shows that no cap is negative at these cells and at (-3,1), (4,1). For R1, ..., R4 the four linear equations F = 0 at the rim cells for (S, B, A, Q, P) have the rank 4, so each solution is a multiple of the cap.
(c) The table of the values at the seven points is a direct computation. In each column there are two zeros, and the other four numbers are positive. The zeros are W1, W2 at s1, s2, s3; R3, W1 at s4; R4, W1 at s5; R1, W2 at s6; R2, W2 at s7. The five linear equations F[s1] = F[s2] = F[s3] = F[s4] = F[s5] = 0 give B = -2A, P = 289A/120, Q = -1141A/120, S = A/10, so F = (A/120) W1. The equations at s1, s2, s3, s6, s7 give B = 0, P = 21A/40, Q = -105A/40, S = -A/10, so F = (A/40) W2.
(d) If a cap is 0 at a point inside a grid edge, then its values at the two ends have opposite signs or are both 0. Two neighbouring cells are never both in one rim, so the signs are opposite. Hence one end is a cell with a negative value and the edge is one of finitely many. If two caps are 0 at the same point of the edge, the 2 by 2 determinant of their values at the ends is 0. The table of all edges shows that this occurs, with changes of sign, only for the seven horizontal edges of the points s1, ..., s7, and never for a vertical edge. The place t on the edge is the solution of one linear equation, and it is that of the point.
(e) Each of the ten sums is A(x-x_0)^2 + A'(z-z_0)^2 + c with A, A', c > 0.
The tables in (b) and (d) are evaluated by the kernel of Lean on integers.

lem_acnode. Write the places of the three points as x = 1/10 + a, y = -7/4 + b, z = 7/5 + c for the first coordinates. So a > -1/10, a < 9/10 and c < 3/5. For f = Ax^2 + Bx the value at the point (k+t, l) is B e + A e' with e = k+t and e' = (2k+1)e - k(k+1). The vectors (e, e') of the three points are (x, x), (y, -3y-2), (z, 3z-2), and those of s4, s5, s6, s7 are (19/10, 37/10), (-9/5, 17/5), (-7/5, 11/5), (-1/10, 1/10).
First equation. For w1, the points s1* and s4 are in the row 0. The points s1*, s2*, s3*, s5 are in the rows 0, 3, 4, 1, and the weights 1/2, 1, -1/2, -1 kill each polynomial in z of degree at most 2. So (B, A) is orthogonal to (a - 9/5, a - 18/5) and to (a/2 + b - c/2 - 3/5, a/2 - 3b - 3c/2 - 6/5). It is not 0, as shown below. The determinant is 0, that is, 3(a + 30b + 3c) = 10a(4b + c).
Second equation. For w2, the points s3* and s6 are in the row 4, and the points s1*, s2*, s6, s7 are in the rows 0, 3, 4, 5 with the weights 1, -10, 15, -6. This gives in the same way 7(a + 30b + 3c) = 5c(a - 30b).
Elimination of b gives (28 - 20c) a^2 - 36 ac + (135 - 150a) c^2 = 0.
Signs. As w1 is 0 at s5 in the row 1, its positive values at (-3,1) and (4,1) give 28A - 6B > 0 and 63A + 29B > 0. So A > 0. The first orthogonality is B(a - 9/5) + A(a - 18/5) = 0, and with a < 9/5 the second sign gives 34a < 9. With a < 9/34 and c < 3/5 we have (28 - 20c)(135 - 150a) > 16 * 95 > 18^2. So the quadratic form is positive for (a,c) not (0,0), and a = c = 0. Then b = 0. By part (c) of the first lemma w1 is a multiple of W1 and w2 a multiple of W2. The values of W1 and W2 at (4,1) are positive, so the sign conditions at (4,1) make both factors positive. For w2 the vector of its coefficients of x and x^2 is not 0 either, since otherwise w2 would be 0.
The theorem gadget of the imported file does this elimination.

=== STATEMENTS
* lem_gadget : The five parts hold together. (a) If one of the six caps is <= 0 at a real point (x,z), then -11 < x < 6 and -11/2 < z < 17/2. (b) For each cap and all integers u, v, the cap is 0 at (u,v) if and only if (u,v) is in the list of its rim (four cells each for R1, ..., R4, no cell for W1 and W2); for R1, ..., R4, each F in FF that is 0 at all integer cells where the cap is 0 is a real multiple of the cap; and at each rim cell of any of the six caps and at the cells (-3,1) and (4,1) all six caps are >= 0. (c) The values of the six caps at the seven points, in the sense (1-t) F(k,l) + t F(k+1,l), are those of the printed table; at each point two different caps have the value 0 and the other four are positive; each F in FF with the value 0 at s1, s2, s3, s4, s5 is a real multiple of W1; and each F in FF with the value 0 at s1, s2, s3, s6, s7 is a real multiple of W2. (d) For two different caps, integers k, l and 0 < t < 1: if both have the value 0 at the point (k+t, l) of the edge (k,l),(k+1,l), then this point is one of s1, ..., s7 (same k, l and t); and they do not both have the value 0 at a point (k, l+t) of an edge (k,l),(k,l+1). (e) At all real (x,z) the ten functions R1+R3, R1+3R4, 4R1+W1, R2+R3, R2+R4, 2R2+W1, R3+R4, 2R3+W2, 3R4+W2, R1+R2+W2 are positive.
  Reader verdict: FAITHFUL
* lem_acnode : Let 0 < t_i < 1 for i = 1, 2, 3 (the bounds for t_2 are not used in the proof), and let s1*, s2*, s3* be the points (t_1, 0), (-2+t_2, 3), (1+t_3, 4) inside the grid edges of s1, s2, s3. Let w1 and w2 be in FF. Suppose that w1 has the value 0 (in the sense of the edge values) at s1*, s2*, s3*, s4, s5 and is positive at the cells (-3,1) and (4,1), and that w2 has the value 0 at s1*, s2*, s3*, s6, s7 and is positive at the cell (4,1). Then t_1 = 1/10, t_2 = 1/4, t_3 = 2/5, so the three points are s1, s2, s3, and there are real numbers k, k' > 0 with w1 = k W1 and w2 = k' W2 as functions on R^2.
  Reader verdict: FAITHFUL
-/

/-! # The paper, Lemma 12.2 (lem:gadget) and Lemma 12.3 (lem:acnode)

SOURCE. (lem:gadget) (lem:acnode), Table tab:gadget,
display (eq:edge).

Words of the paper. `FF` is the space of functions F(x,z) = f(x) + g(z) with polynomials f, g of degree at most 2. A grid edge is a pair of cells (k,l),(k+1,l) or (k,l),(k,l+1) with
integers k, l. A point (k+t,l), 0 < t < 1, is inside the first edge and F[e] = (1-t) F(k,l) + t F(k+1,l); for (k,l+t) in the same way.
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open PT4.Acn

namespace PL.U3

noncomputable section

/-- the space of functions F(x,z) = f(x) + g(z), f and g polynomials of degree at most 2 -/
def FF (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ f g : Polynomial ℝ, f.natDegree ≤ 2 ∧ g.natDegree ≤ 2 ∧ ∀ x z, F x z = f.eval x + g.eval z

/-- the six caps R1, R2, R3, R4, W1, W2 of Table tab:gadget -/
def Cap : Fin 6 → ℝ → ℝ → ℝ :=
  ![fun x z => 17 * x ^ 2 + 78 * z ^ 2 + 201 * x - 612 * z + 1444,
    fun x z => 19 * x ^ 2 + 81 * z ^ 2 + 39 * x - 1047 * z + 3212,
    fun x z => 7 * x ^ 2 + 8 * z ^ 2 - 41 * x + 30 * z + 52,
    fun x z => 18 * x ^ 2 + 5 * z ^ 2 + 84 * x + 19 * z + 66,
    fun x z => 120 * x ^ 2 + 289 * z ^ 2 - 240 * x - 1141 * z + 12,
    fun x z => 40 * x ^ 2 + 21 * z ^ 2 - 105 * z - 4]

/-- the rims of the table (columns "cells in the rim") -/
def Rim : Fin 6 → List (ℤ × ℤ) :=
  ![[(-10, 3), (-5, 6), (-4, 2), (-2, 5)], [(-4, 7), (-2, 5), (-1, 8), (2, 6)], [(1, -3), (3, -4), (4, 0), (5, -1)], [(-4, -2), (-3, 1), (-2, -5), (-1, 0)], [], []]

/-- value at the point (k+t, l) inside the grid edge (k,l),(k+1,l) -/
def edgeH (F : ℝ → ℝ → ℝ) (k l : ℤ) (t : ℝ) : ℝ := (1 - t) * F k l + t * F (k + 1) l

/-- value at the point (k, l+t) inside the grid edge (k,l),(k,l+1) -/
def edgeV (F : ℝ → ℝ → ℝ) (k l : ℤ) (t : ℝ) : ℝ := (1 - t) * F k l + t * F k (l + 1)

/-- the seven points s1, .., s7: the point s is (sK s + sT s, sL s) -/
def sK : Fin 7 → ℤ := ![0, -2, 1, 1, -2, -2, -1]

def sL : Fin 7 → ℤ := ![0, 3, 4, 0, 1, 4, 5]

def sT : Fin 7 → ℝ := ![1 / 10, 1 / 4, 2 / 5, 9 / 10, 1 / 5, 3 / 5, 9 / 10]

/-- the values of the table: row = cap, column = point -/
def Val : Fin 6 → Fin 7 → ℝ :=
  ![![7329 / 5, 27 / 2, 2814 / 5, 9444 / 5, 606, 0, 1578 / 5],
    ![16089 / 5, 1587 / 2, 2082 / 5, 16782 / 5, 11202 / 5, 1536 / 5, 0],
    ![243 / 5, 617 / 2, 258, 0, 938 / 5, 1864 / 5, 2034 / 5],
    ![381 / 5, 159 / 2, 1896 / 5, 1461 / 5, 0, 144, 1397 / 5],
    ![0, 0, 0, 0, 0, 672, 1568],
    ![0, 0, 0, 144, 48, 0, 0]]

theorem Cap_Pr (κ : Fin 6) (x z : ℝ) : Cap κ x z = Pr κ x z := by
  fin_cases κ <;> simp [Cap, Pr, co] <;> ring

theorem Cap_Pz (κ : Fin 6) (x z : ℤ) : Cap κ x z = (Pz κ x z : ℤ) := by rw [Cap_Pr, Pr_int]

theorem FF_coef {F : ℝ → ℝ → ℝ} (h : FF F) : ∃ A B S P Q : ℝ, ∀ x z, F x z = A * x ^ 2 + B * x + S + (P * z ^ 2 + Q * z) := by
  obtain ⟨f, g, hf, hg, h⟩ := h
  refine ⟨f.coeff 2, f.coeff 1, f.coeff 0 + g.coeff 0, g.coeff 2, g.coeff 1, fun x z => ?_⟩
  rw [h, Polynomial.eval_eq_sum_range' (n := 3) (by omega), Polynomial.eval_eq_sum_range' (n := 3) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

/-- (a) -/
theorem gad_box (κ : Fin 6) (x z : ℝ) (h : Cap κ x z ≤ 0) : -11 < x ∧ x < 6 ∧ -(11 / 2) < z ∧ z < 17 / 2 :=
  ell_box κ (by rw [← Cap_Pr]; exact h)

theorem int_box {κ : Fin 6} {u v : ℤ} (h : Pz κ u v ≤ 0) : -10 ≤ u ∧ u ≤ 5 ∧ -5 ≤ v ∧ v ≤ 8 := by
  have h' : Cap κ u v ≤ 0 := by rw [Cap_Pz]; exact_mod_cast h
  obtain ⟨a, b, c, d⟩ := gad_box κ _ _ h'
  have a' : (-11 : ℤ) < u := by exact_mod_cast a
  have b' : u < (6 : ℤ) := by exact_mod_cast b
  have c' : (-6 : ℤ) < v := by have : ((-6 : ℤ) : ℝ) < v := by push_cast; linarith
                               exact_mod_cast this
  have d' : v < (9 : ℤ) := by have : (v : ℝ) < ((9 : ℤ) : ℝ) := by push_cast; linarith
                              exact_mod_cast this
  omega

theorem int_cell {κ : Fin 6} {u v : ℤ} (h : Pz κ u v ≤ 0) : ∃ (i : Fin 16) (j : Fin 14), u = (i : ℕ) - 10 ∧ v = (j : ℕ) - 5 := by
  obtain ⟨a, b, c, d⟩ := int_box h
  exact ⟨⟨(u + 10).toNat, by omega⟩, ⟨(v + 5).toNat, by omega⟩, by simp only; omega, by simp only; omega⟩

theorem tabRim : (∀ κ : Fin 6, ∀ u : Fin 16, ∀ v : Fin 14, Pz κ ((u : ℕ) - 10) ((v : ℕ) - 5) = 0 → ((((u : ℕ) : ℤ) - 10, ((v : ℕ) : ℤ) - 5) : ℤ × ℤ) ∈ Rim κ) ∧
    ∀ κ : Fin 6, ∀ p ∈ Rim κ, Pz κ p.1 p.2 = 0 := by decide +kernel

/-- (b), first part: the rims are as in the table -/
theorem gad_rim (κ : Fin 6) (u v : ℤ) : Cap κ u v = 0 ↔ (u, v) ∈ Rim κ := by
  rw [Cap_Pz]
  constructor
  · intro h
    have h : Pz κ u v = 0 := by exact_mod_cast h
    obtain ⟨i, j, rfl, rfl⟩ := int_cell h.le
    exact tabRim.1 κ i j h
  · intro h
    exact_mod_cast tabRim.2 κ _ h

/-- (b), second part: R1, .., R4 are rigid -/
theorem gad_rigid (κ : Fin 6) (hκ : (κ : ℕ) < 4) (F : ℝ → ℝ → ℝ) (hF : FF F) (h : ∀ u v : ℤ, Cap κ u v = 0 → F u v = 0) : ∃ k : ℝ, ∀ x z, F x z = k * Cap κ x z := by
  obtain ⟨A, B, S, P, Q, e⟩ := FF_coef hF
  obtain ⟨k, k2, k4, k1, k3, k0⟩ := rimK κ hκ S B A Q P (fun u v _ _ _ _ huv => by
    have := h u v (by rw [Cap_Pz, huv, Int.cast_zero])
    rw [e] at this; linear_combination this)
  refine ⟨k, fun x z => ?_⟩
  rw [e, Cap_Pr]; unfold Pr
  linear_combination k0 + x * k1 + z * k3 + x ^ 2 * k2 + z ^ 2 * k4

/-- (b), third part: the rim cells and the cells (-3,1), (4,1) are in no hole -/
theorem gad_nohole (κ κ' : Fin 6) (u v : ℤ) (h : (u, v) ∈ Rim κ ∨ (u, v) = (-3, 1) ∨ (u, v) = (4, 1)) : 0 ≤ Cap κ' u v := by
  rw [Cap_Pz]
  rcases h with h | h | h
  · have h := tabRim.2 κ _ h
    obtain ⟨i, j, rfl, rfl⟩ := int_cell h.le
    exact_mod_cast tab κ κ' i j h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact_mod_cast (tabC.1 κ').1
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact_mod_cast (tabC.1 κ').2

/-- (c), first part: the table of values -/
theorem gad_val (κ : Fin 6) (s : Fin 7) : edgeH (Cap κ) (sK s) (sL s) (sT s) = Val κ s := by
  fin_cases κ <;> fin_cases s <;> simp [edgeH, Cap, sK, sL, sT, Val] <;> norm_num

/-- (c), second part: at each point exactly two caps have the value 0 and the other four are positive -/
theorem gad_two_zero (s : Fin 7) : ∃ κ₁ κ₂ : Fin 6, κ₁ ≠ κ₂ ∧ ∀ κ, (κ = κ₁ ∨ κ = κ₂ → edgeH (Cap κ) (sK s) (sL s) (sT s) = 0) ∧
    (κ ≠ κ₁ → κ ≠ κ₂ → 0 < edgeH (Cap κ) (sK s) (sL s) (sT s)) := by
  simp only [gad_val]
  fin_cases s
  · exact ⟨4, 5, by decide, fun κ => by fin_cases κ <;> simp [Val]⟩
  · exact ⟨4, 5, by decide, fun κ => by fin_cases κ <;> simp [Val]⟩
  · exact ⟨4, 5, by decide, fun κ => by fin_cases κ <;> simp [Val]⟩
  · exact ⟨2, 4, by decide, fun κ => by fin_cases κ <;> simp [Val]⟩
  · exact ⟨3, 4, by decide, fun κ => by fin_cases κ <;> simp [Val]⟩
  · exact ⟨0, 5, by decide, fun κ => by fin_cases κ <;> simp [Val]⟩
  · exact ⟨1, 5, by decide, fun κ => by fin_cases κ <;> simp [Val]⟩

/-- (c), third part -/
theorem gad_W1 (F : ℝ → ℝ → ℝ) (hF : FF F) (h : ∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 → edgeH F (sK s) (sL s) (sT s) = 0) :
    ∃ k : ℝ, ∀ x z, F x z = k * Cap 4 x z := by
  obtain ⟨A, B, S, P, Q, e⟩ := FF_coef hF
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  have h3 := h 3 (by simp)
  have h4 := h 4 (by simp)
  simp [edgeH, sK, sL, sT, e] at h0 h1 h2 h3 h4
  have b1 : B = A / 120 * (-240) := by linarith
  have b2 : P = A / 120 * 289 := by linarith
  have b3 : Q = A / 120 * (-1141) := by linarith
  have b4 : S = A / 120 * 12 := by linarith
  refine ⟨A / 120, fun x z => ?_⟩
  rw [e]; simp only [Cap]; simp
  linear_combination x * b1 + z ^ 2 * b2 + z * b3 + b4

/-- (c), fourth part -/
theorem gad_W2 (F : ℝ → ℝ → ℝ) (hF : FF F) (h : ∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 6 → edgeH F (sK s) (sL s) (sT s) = 0) :
    ∃ k : ℝ, ∀ x z, F x z = k * Cap 5 x z := by
  obtain ⟨A, B, S, P, Q, e⟩ := FF_coef hF
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  have h3 := h 5 (by simp)
  have h4 := h 6 (by simp)
  simp [edgeH, sK, sL, sT, e] at h0 h1 h2 h3 h4
  have b1 : B = 0 := by linarith
  have b2 : P = A / 40 * 21 := by linarith
  have b3 : Q = A / 40 * (-105) := by linarith
  have b4 : S = A / 40 * (-4) := by linarith
  refine ⟨A / 40, fun x z => ?_⟩
  rw [e]; simp only [Cap]; simp
  linear_combination x * b1 + z ^ 2 * b2 + z * b3 + b4

/-- a zero inside a grid edge comes from a change of sign -/
theorem zero_sign {p q t : ℝ} (t0 : 0 < t) (t1 : t < 1) (h : (1 - t) * p + t * q = 0) (hn : ¬(p = 0 ∧ q = 0)) : p * q < 0 := by
  rcases mean_zero t0 t1 h with h' | h'
  · exact absurd h' hn
  · exact h'

/-- (d), edges (k,l),(k+1,l) -/
theorem gad_edgeH {κ κ' : Fin 6} (hκ : κ ≠ κ') (k l : ℤ) (t : ℝ) (t0 : 0 < t) (t1 : t < 1) (h : edgeH (Cap κ) k l t = 0) (h' : edgeH (Cap κ') k l t = 0) :
    ∃ s : Fin 7, k = sK s ∧ l = sL s ∧ t = sT s := by
  unfold edgeH at h h'
  have c1 : ∀ κ₀, Cap κ₀ ((k : ℝ) + 1) l = (Pz κ₀ (k + 1) l : ℤ) := fun κ₀ => by rw [← Cap_Pz]; push_cast; rfl
  rw [Cap_Pz, c1] at h h'
  have S : ((Pz κ k l : ℤ) : ℝ) * ((Pz κ (k + 1) l : ℤ) : ℝ) < 0 := zero_sign t0 t1 h (by
    rintro ⟨a, b⟩
    have a : Pz κ k l = 0 := by exact_mod_cast a
    have b : Pz κ (k + 1) l = 0 := by exact_mod_cast b
    obtain ⟨i, j, rfl, rfl⟩ := int_cell a.le
    exact (tabZ κ i j a).1 b)
  have S' : Pz κ k l * Pz κ (k + 1) l < 0 := by exact_mod_cast S
  obtain ⟨i, j, rfl, rfl⟩ : ∃ (i : Fin 17) (j : Fin 14), k = (i : ℕ) - 11 ∧ l = (j : ℕ) - 5 := by
    have : -11 ≤ k ∧ k ≤ 5 ∧ -5 ≤ l ∧ l ≤ 8 := by
      rcases mul_neg_iff.1 S' with ⟨-, q⟩ | ⟨q, -⟩ <;> have := int_box q.le <;> omega
    exact ⟨⟨(k + 11).toNat, by omega⟩, ⟨(l + 5).toNat, by omega⟩, by simp only; omega, by simp only; omega⟩
  have D := det_zero t1 h h'
  obtain ⟨m, m1, m2, m3⟩ := tabE κ κ' hκ i j S' (by exact_mod_cast D)
  have v := (tabS m κ).2.2 m3
  rw [m2, m1, show ((sk m : ℕ) : ℤ) - 1 = (i : ℕ) - 11 + 1 by omega] at v
  have v' : (20 - (sn m : ℝ)) * ((Pz κ ((i : ℕ) - 11) ((j : ℕ) - 5) : ℤ) : ℝ) + sn m * ((Pz κ ((i : ℕ) - 11 + 1) ((j : ℕ) - 5) : ℤ) : ℝ) = 0 := by exact_mod_cast v
  have ne : ((Pz κ ((i : ℕ) - 11) ((j : ℕ) - 5) : ℤ) : ℝ) - ((Pz κ ((i : ℕ) - 11 + 1) ((j : ℕ) - 5) : ℤ) : ℝ) ≠ 0 := by
    intro e
    have e : ((Pz κ ((i : ℕ) - 11) ((j : ℕ) - 5) : ℤ) : ℝ) = ((Pz κ ((i : ℕ) - 11 + 1) ((j : ℕ) - 5) : ℤ) : ℝ) := by linarith
    rw [e] at S; nlinarith
  have ht : t = (sn m : ℝ) / 20 := by
    have : (((Pz κ ((i : ℕ) - 11) ((j : ℕ) - 5) : ℤ) : ℝ) - ((Pz κ ((i : ℕ) - 11 + 1) ((j : ℕ) - 5) : ℤ) : ℝ)) * (t - (sn m : ℝ) / 20) = 0 := by
      linear_combination v' / 20 - h
    linarith [(mul_eq_zero.1 this).resolve_left ne]
  rw [← m1, ← m2, ht]
  fin_cases m
  · exact ⟨0, by decide, by decide, by simp [sn, sT]; norm_num⟩
  · exact ⟨1, by decide, by decide, by simp [sn, sT]; norm_num⟩
  · exact ⟨2, by decide, by decide, by simp [sn, sT]; norm_num⟩
  · exact ⟨5, by decide, by decide, by simp [sn, sT]; norm_num⟩
  · exact ⟨6, by decide, by decide, by simp [sn, sT]; norm_num⟩
  · exact ⟨3, by decide, by decide, by simp [sn, sT]; norm_num⟩
  · exact ⟨4, by decide, by decide, by simp [sn, sT]; norm_num⟩

/-- (d), edges (k,l),(k,l+1): no common zero -/
theorem gad_edgeV {κ κ' : Fin 6} (hκ : κ ≠ κ') (k l : ℤ) (t : ℝ) (t0 : 0 < t) (t1 : t < 1) (h : edgeV (Cap κ) k l t = 0) (h' : edgeV (Cap κ') k l t = 0) : False := by
  unfold edgeV at h h'
  have c1 : ∀ κ₀, Cap κ₀ (k : ℝ) ((l : ℝ) + 1) = (Pz κ₀ k (l + 1) : ℤ) := fun κ₀ => by rw [← Cap_Pz]; push_cast; rfl
  rw [Cap_Pz, c1] at h h'
  have key : ∀ κ₀, (1 - t) * ((Pz κ₀ k l : ℤ) : ℝ) + t * ((Pz κ₀ k (l + 1) : ℤ) : ℝ) = 0 → Pz κ₀ k l * Pz κ₀ k (l + 1) < 0 := by
    intro κ₀ h₀
    have S := zero_sign t0 t1 h₀ (by
      rintro ⟨a, b⟩
      have a : Pz κ₀ k l = 0 := by exact_mod_cast a
      have b : Pz κ₀ k (l + 1) = 0 := by exact_mod_cast b
      obtain ⟨i, j, rfl, rfl⟩ := int_cell a.le
      exact (tabZ κ₀ i j a).2 b)
    exact_mod_cast S
  have S := key κ h
  have S' := key κ' h'
  obtain ⟨i, j, rfl, rfl⟩ : ∃ (i : Fin 16) (j : Fin 15), k = (i : ℕ) - 10 ∧ l = (j : ℕ) - 6 := by
    have : -10 ≤ k ∧ k ≤ 5 ∧ -6 ≤ l ∧ l ≤ 8 := by
      rcases mul_neg_iff.1 S with ⟨-, q⟩ | ⟨q, -⟩ <;> have := int_box q.le <;> omega
    exact ⟨⟨(k + 10).toNat, by omega⟩, ⟨(l + 6).toNat, by omega⟩, by simp only; omega, by simp only; omega⟩
  have D := det_zero t1 h h'
  exact tabF κ κ' hκ i j S S' (by exact_mod_cast D)

/-- (e) -/
theorem gad_pos (x z : ℝ) :
    0 < Cap 0 x z + Cap 2 x z ∧ 0 < Cap 0 x z + 3 * Cap 3 x z ∧ 0 < 4 * Cap 0 x z + Cap 4 x z ∧ 0 < Cap 1 x z + Cap 2 x z ∧ 0 < Cap 1 x z + Cap 3 x z ∧
    0 < 2 * Cap 1 x z + Cap 4 x z ∧ 0 < Cap 2 x z + Cap 3 x z ∧ 0 < 2 * Cap 2 x z + Cap 5 x z ∧ 0 < 3 * Cap 3 x z + Cap 5 x z ∧ 0 < Cap 0 x z + Cap 1 x z + Cap 5 x z := by
  have h := fun m => posW m x z
  simp only [Fin.sum_univ_six, ← Cap_Pr] at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  simp [wv] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Lemma 12.2 (lem:gadget)** of the paper, all parts. The caps are numbered 0, .., 5 = R1, R2, R3, R4, W1, W2 and the points 0, .., 6 = s1, .., s7.
HAND PROOF. (a) complete the squares: a cap that is <= 0 at (x,z) has x and z in the projections of its ellipse. By (a) only the 224 cells with -10 <= x <= 5, -5 <= z <= 8 and the grid
edges at them matter; the finite tables on these integers are checked in the kernel. (b) the values at the four rim cells of R_i are linear forms of rank 4 on FF, so the common kernel is the line of the cap.
(c) a direct evaluation; the five equations at s1..s5 (at s1, s2, s3, s6, s7) have rank 4. (d) a cap is 0 inside an edge only if its values at the ends have opposite signs, because no rim has two neighbouring
cells; two caps with a common zero have proportional pairs of values, and the table lists these edges; the place is the solution of one linear equation. (e) complete the squares.
FIDELITY. Part (a): -11/2 < z < 17/2 and -11 < x < 6. Part (b): "cells" are all integer pairs (the columns and rows are consecutive integers in Section 12 of the paper). "in no hole": the value is >= 0.
Part (d): two different caps, both types of grid edges. No difference to the paper. This is one finite explicit block of data; kernel computation on integers (decide +kernel) is used for the tables. -/
theorem lem_gadget :
    (∀ κ x z, Cap κ x z ≤ 0 → -11 < x ∧ x < 6 ∧ -(11 / 2) < z ∧ z < 17 / 2) ∧
    ((∀ κ, ∀ u v : ℤ, Cap κ u v = 0 ↔ (u, v) ∈ Rim κ) ∧
      (∀ κ : Fin 6, (κ : ℕ) < 4 → ∀ F, FF F → (∀ u v : ℤ, Cap κ u v = 0 → F u v = 0) → ∃ k : ℝ, ∀ x z, F x z = k * Cap κ x z) ∧
      ∀ κ κ' : Fin 6, ∀ u v : ℤ, (u, v) ∈ Rim κ ∨ (u, v) = (-3, 1) ∨ (u, v) = (4, 1) → 0 ≤ Cap κ' u v) ∧
    ((∀ κ s, edgeH (Cap κ) (sK s) (sL s) (sT s) = Val κ s) ∧
      (∀ s, ∃ κ₁ κ₂ : Fin 6, κ₁ ≠ κ₂ ∧ ∀ κ, (κ = κ₁ ∨ κ = κ₂ → edgeH (Cap κ) (sK s) (sL s) (sT s) = 0) ∧ (κ ≠ κ₁ → κ ≠ κ₂ → 0 < edgeH (Cap κ) (sK s) (sL s) (sT s))) ∧
      (∀ F, FF F → (∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 → edgeH F (sK s) (sL s) (sT s) = 0) → ∃ k : ℝ, ∀ x z, F x z = k * Cap 4 x z) ∧
      ∀ F, FF F → (∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 6 → edgeH F (sK s) (sL s) (sT s) = 0) → ∃ k : ℝ, ∀ x z, F x z = k * Cap 5 x z) ∧
    (∀ κ κ' : Fin 6, κ ≠ κ' → ∀ (k l : ℤ) (t : ℝ), 0 < t → t < 1 →
      (edgeH (Cap κ) k l t = 0 → edgeH (Cap κ') k l t = 0 → ∃ s, k = sK s ∧ l = sL s ∧ t = sT s) ∧ ¬(edgeV (Cap κ) k l t = 0 ∧ edgeV (Cap κ') k l t = 0)) ∧
    ∀ x z, 0 < Cap 0 x z + Cap 2 x z ∧ 0 < Cap 0 x z + 3 * Cap 3 x z ∧ 0 < 4 * Cap 0 x z + Cap 4 x z ∧ 0 < Cap 1 x z + Cap 2 x z ∧ 0 < Cap 1 x z + Cap 3 x z ∧
      0 < 2 * Cap 1 x z + Cap 4 x z ∧ 0 < Cap 2 x z + Cap 3 x z ∧ 0 < 2 * Cap 2 x z + Cap 5 x z ∧ 0 < 3 * Cap 3 x z + Cap 5 x z ∧ 0 < Cap 0 x z + Cap 1 x z + Cap 5 x z :=
  ⟨gad_box, ⟨gad_rim, gad_rigid, gad_nohole⟩, ⟨gad_val, gad_two_zero, gad_W1, gad_W2⟩,
    fun _ _ hκ k l t t0 t1 => ⟨gad_edgeH hκ k l t t0 t1, fun h => gad_edgeV hκ k l t t0 t1 h.1 h.2⟩, gad_pos⟩

/-- **Lemma 12.3 (lem:acnode)** of the paper. t1, t2, t3 are the places of the points s*_1, s*_2, s*_3 inside the grid edges of s1, s2, s3.
HAND PROOF. Write the points as (x,x), (y,-3y-2), (z,3z-2) on the edges, x = 1/10 + a, y = -7/4 + b, z = 7/5 + c. The linear part (B,A) of w1 is orthogonal to the vectors of s*_1 - s4 and of
s*_1/2 + s*_2 - s*_3/2 - s5 (the weights 1/2, 1, -1/2, -1 at the rows 0, 3, 4, 1 kill the polynomials of degree 2), so 3(a+30b+3c) = 10a(4b+c). In the same way w2 gives 7(a+30b+3c) = 5c(a-30b).
Elimination of b gives (28-20c)a^2 - 36ac + (135-150a)c^2 = 0. The signs of w1 at (-3,1), (4,1) and a < 9/10 give A > 0 and a < 9/34; c < 3/5. Then the form is positive unless a = c = 0; then b = 0.
Part (c) of Lemma 12.2 then gives w1, w2 up to a factor, and the sign at (4,1) makes the factors positive. (The theorem PT4.Acn.gadget does the elimination.)
FIDELITY. As printed; the conclusion is the equality of the places and w1 = k W1, w2 = k' W2 with k, k' > 0 as functions. No difference to the paper. -/
theorem lem_acnode (t₁ t₂ t₃ : ℝ) (h1 : 0 < t₁ ∧ t₁ < 1) (_h2 : 0 < t₂ ∧ t₂ < 1) (h3 : 0 < t₃ ∧ t₃ < 1) (w₁ w₂ : ℝ → ℝ → ℝ) (F1 : FF w₁) (F2 : FF w₂)
    (a1 : edgeH w₁ (sK 0) (sL 0) t₁ = 0) (a2 : edgeH w₁ (sK 1) (sL 1) t₂ = 0) (a3 : edgeH w₁ (sK 2) (sL 2) t₃ = 0)
    (a4 : edgeH w₁ (sK 3) (sL 3) (sT 3) = 0) (a5 : edgeH w₁ (sK 4) (sL 4) (sT 4) = 0) (p1 : 0 < w₁ (-3) 1) (p2 : 0 < w₁ 4 1)
    (b1 : edgeH w₂ (sK 0) (sL 0) t₁ = 0) (b2 : edgeH w₂ (sK 1) (sL 1) t₂ = 0) (b3 : edgeH w₂ (sK 2) (sL 2) t₃ = 0)
    (b4 : edgeH w₂ (sK 5) (sL 5) (sT 5) = 0) (b5 : edgeH w₂ (sK 6) (sL 6) (sT 6) = 0) (p3 : 0 < w₂ 4 1) :
    (t₁ = sT 0 ∧ t₂ = sT 1 ∧ t₃ = sT 2) ∧ (∃ k : ℝ, 0 < k ∧ ∀ x z, w₁ x z = k * Cap 4 x z) ∧ ∃ k : ℝ, 0 < k ∧ ∀ x z, w₂ x z = k * Cap 5 x z := by
  obtain ⟨A, P, S, B, Q, e⟩ := FF_coef F1
  obtain ⟨A', P', S', B', Q', e'⟩ := FF_coef F2
  simp [edgeH, sK, sL, sT, e] at a1 a2 a3 a4 a5
  simp [edgeH, sK, sL, sT, e'] at b1 b2 b3 b4 b5
  rw [e] at p1 p2
  rw [e'] at p3
  obtain ⟨⟨x1, x2, x3⟩, ⟨l, l0, l1, l2, l3, l4, l5⟩, m, m0, m1, m2, m3, m4, m5⟩ :=
    gadget (x := t₁) (y := -2 + t₂) (z := 1 + t₃) (A := A) (P := P) (B := B) (Q := Q) (S := S) (A' := A') (P' := P') (B' := B') (Q' := Q') (S' := S')
      h1.1 h1.2 (by linarith [h3.2]) (by linear_combination a1) (by linear_combination a2) (by linear_combination a3) (by linear_combination a4) (by linear_combination a5)
      (by linarith) (by linarith) (by linear_combination b1) (by linear_combination b2) (by linear_combination b3) (by linear_combination b4) (by linear_combination b5) (by linarith)
  refine ⟨⟨by simp [sT]; linarith, by simp [sT]; linarith, by simp [sT]; linarith⟩, ⟨l, l0, fun x z => ?_⟩, ⟨m, m0, fun x z => ?_⟩⟩
  · rw [e, l1, l2, l3, l4, l5]; simp [Cap]; ring
  · rw [e', m1, m2, m3, m4, m5]; simp [Cap]; ring

end

end PL.U3
