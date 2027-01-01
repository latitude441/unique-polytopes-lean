/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Defs
public import Library.GridLayout.Definitions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the criterion (8.2) for rigid caps in Section 8 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization". The file also states the conditions (G1) to (G4) of that section as definitions.

Objects. A vector e = (e_0, .., e_4) stands for the function fn_e(x, z) = e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2. An ellipse w = (la, mu, rho, c, d) stands for the function w(x, z) = la (x - c)^2 + mu (z - d)^2 - rho; it is a cap if la, mu, rho > 0. Its coefficient vector vec(w) is (la c^2 + mu d^2 - rho, -2 la c, la, -2 mu d, mu). The columns are x_0, .., x_(n-1), the rows z_0, .., z_(m-1), and a cell is a pair (t, r) with t < n, r < m. The rim of w is the set of the cells with w(x_t, z_r) = 0.

fn_T. T(p, q)(e) is the form e_0 + p_1 e_1 + p_2 e_2 + q_1 e_3 + q_2 e_4. For p = (x, x^2) and q = (z, z^2) it is fn_e(x, z).

fn_vec. By fn_T and the lemma T_vec, the function of vec(w) is w: expand the squares.

rigid_crit. Let the four cells (t, r), (t, r'), (t', r), (t', r') and one more cell (a, b) be in the rim of w, with x_t not equal to x_t', z_r not equal to z_r', and with x_a different from x_t and x_t', or z_b different from z_r and z_r'. Let e be a function that is 0 on the rim. For any g that is 0 at the first three cells, the difference of the values in the columns t, t' gives g_1 = -g_2 (x_t + x_t'), the difference in the rows r, r' gives g_3 = -g_4 (z_r + z_r'), and then g_0 = g_2 x_t x_t' + g_4 z_r z_r'. So g(x, z) = g_2 (x - x_t)(x - x_t') + g_4 (z - z_r)(z - z_r'). This holds for g = e and for g = vec(w). Put p = (x_a - x_t)(x_a - x_t') and q = (z_b - z_r)(z_b - z_r'). The cell (a, b) gives e_2 p + e_4 q = 0 and la p + mu q = 0. If p = 0, then q = 0 since mu > 0, and this contradicts the hypothesis on (a, b). So p is not 0, and the two equations give e_2 mu = e_4 la. With k = e_2/la we get e_2 = k la, e_4 = k mu, and the formulas for g_0, g_1, g_3 give e = k vec(w).

=== STATEMENTS
* fn_T : For every e in R^5 and all real x, z: e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 = T((x, x^2), (z, z^2))(e), where T(p, q)(e) = e_0 + p_1 e_1 + p_2 e_2 + q_1 e_3 + q_2 e_4.
  Reader verdict: FAITHFUL
* fn_vec : For all real la, mu, rho, c, d (no sign condition) and all real x, z the function with the coefficients vec(w) = (la c^2 + mu d^2 - rho, -2 la c, la, -2 mu d, mu) of 1, x, x^2, z, z^2 has the value la (x - c)^2 + mu (z - d)^2 - rho at (x, z).
  Reader verdict: FAITHFUL
* rigid_crit : Let n, m be natural numbers, let x_0, x_1, .. and z_0, z_1, .. be sequences of real numbers (no order is assumed), and let w(x, z) = la (x - c)^2 + mu (z - d)^2 - rho with la, mu, rho > 0. Let t, t', a < n and r, r', b < m with x_t not equal to x_t' and z_r not equal to z_r', let w be 0 at (x_t, z_r), (x_t, z_r'), (x_t', z_r), (x_t', z_r') and (x_a, z_b), and let either x_a differ from both x_t and x_t', or z_b differ from both z_r and z_r'. Then w is rigid: for every e in R^5 such that e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 is 0 at all (x_i, z_j) with i < n, j < m, w(x_i, z_j) = 0, there is a real k with e = k vec(w).
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open PT4.Arith

namespace PT4.PapForm

/-- the function f(x) + g(z) with the coefficients e of 1, x, x^2, z, z^2 -/
def fn (e : Fin 5 → ℝ) (x z : ℝ) : ℝ := e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2

theorem fn_T (e : Fin 5 → ℝ) (x z : ℝ) : fn e x z = PT4.Red.T (pt x) (pt z) e := by simp only [fn, PT4.Red.T, pt]; ring

theorem fn_vec (w : Ell) (x z : ℝ) : fn w.vec x z = w.F x z := by rw [fn_T, T_vec]

/-- a cap: the three factors are positive -/
def IsCap (w : Ell) : Prop := 0 < w.la ∧ 0 < w.mu ∧ 0 < w.rho

section

variable (n m : ℕ) (x z : ℕ → ℝ) (CC : Set Ell)

/-- a cell is open if it lies in no hole of a cap of CC -/
def OpenC (t r : ℕ) : Prop := ∀ w ∈ CC, ¬ w.F (x t) (z r) < 0

/-- (G1) -/
def G1 : Prop := (∀ w ∈ CC, ∃ t r, t < n ∧ r < m ∧ w.F (x t) (z r) < 0) ∧
  (∀ w ∈ CC, ∀ w' ∈ CC, w ≠ w' → ∀ t r, t < n → r < m → ¬ (w.F (x t) (z r) < 0 ∧ w'.F (x t) (z r) < 0)) ∧
  ∀ w ∈ CC, ∀ t r, t < n → r < m → w.F (x t) (z r) = 0 → OpenC x z CC t r

/-- (G2) -/
def G2 : Prop := (∀ r, r < m → 3 ≤ {t | t < n ∧ OpenC x z CC t r}.ncard) ∧ ∀ t, t < n → 3 ≤ {r | r < m ∧ OpenC x z CC t r}.ncard

/-- i and i' are neighbours modulo n -/
def Nb (n i i' : ℕ) : Prop := i + 1 ≡ i' [MOD n] ∨ i' + 1 ≡ i [MOD n]

/-- (G3) for the rows -/
def G3r : Prop := ∀ r, 1 ≤ r → r + 2 ≤ m → ∃ i : Fin 3 → ℕ, (∀ k, i k + 2 ≤ n) ∧ (∀ k l, k ≠ l → i k ≠ i l ∧ ¬ Nb n (i k) (i l)) ∧
  ∀ k, ∃ w ∈ CC, ∀ a, (a = i k ∨ a = i k + 1) → ∀ b, (b = r - 1 ∨ b = r + 1) → OpenC x z CC a b ∧ w.F (x a) (z b) = 0

/-- (G3) with rows and columns exchanged -/
def G3c : Prop := ∀ t, 1 ≤ t → t + 2 ≤ n → ∃ j : Fin 3 → ℕ, (∀ k, j k + 2 ≤ m) ∧ (∀ k l, k ≠ l → j k ≠ j l ∧ ¬ Nb m (j k) (j l)) ∧
  ∀ k, ∃ w ∈ CC, ∀ a, (a = t - 1 ∨ a = t + 1) → ∀ b, (b = j k ∨ b = j k + 1) → OpenC x z CC a b ∧ w.F (x a) (z b) = 0

/-- (G3) -/
def G3 : Prop := G3r n m x z CC ∧ G3c n m x z CC

/-- two open cells are joined: one row or one column -/
def Join (p q : ℕ × ℕ) : Prop := (p.1 < n ∧ p.2 < m ∧ OpenC x z CC p.1 p.2) ∧ (q.1 < n ∧ q.2 < m ∧ OpenC x z CC q.1 q.2) ∧ (p.1 = q.1 ∨ p.2 = q.2)

/-- (G4): the graph of the open cells is connected -/
def G4 : Prop := ∀ p q : ℕ × ℕ, (p.1 < n ∧ p.2 < m ∧ OpenC x z CC p.1 p.2) → (q.1 < n ∧ q.2 < m ∧ OpenC x z CC q.1 q.2) → Relation.ReflTransGen (Join n m x z CC) p q

/-- w is rigid: each function of F that is 0 on the rim of w is a multiple of w -/
def Rigid (w : Ell) : Prop := ∀ e : Fin 5 → ℝ, (∀ t r, t < n → r < m → w.F (x t) (z r) = 0 → fn e (x t) (z r) = 0) → ∃ k : ℝ, e = k • w.vec

end

/-- the criterion (8.2) -/
theorem rigid_crit {n m : ℕ} {x z : ℕ → ℝ} {w : Ell} (hw : IsCap w) {t t' r r' a b : ℕ} (ht : t < n) (ht' : t' < n) (hr : r < m) (hr' : r' < m) (ha : a < n) (hb : b < m)
    (nx : x t ≠ x t') (nz : z r ≠ z r') (h1 : w.F (x t) (z r) = 0) (h2 : w.F (x t) (z r') = 0) (h3 : w.F (x t') (z r) = 0) (h4 : w.F (x t') (z r') = 0) (h5 : w.F (x a) (z b) = 0)
    (off : (x a ≠ x t ∧ x a ≠ x t') ∨ (z b ≠ z r ∧ z b ≠ z r')) : Rigid n m x z w := by
  intro e he
  have key : ∀ g : Fin 5 → ℝ, fn g (x t) (z r) = 0 → fn g (x t) (z r') = 0 → fn g (x t') (z r) = 0 → g 1 = - g 2 * (x t + x t') ∧ g 3 = - g 4 * (z r + z r') ∧ g 0 = g 2 * (x t * x t') + g 4 * (z r * z r') := by
    intro g a1 a2 a3
    unfold fn at a1 a2 a3
    have b1 : (x t - x t') * (g 1 + g 2 * (x t + x t')) = 0 := by linear_combination a1 - a3
    have b2 : (z r - z r') * (g 3 + g 4 * (z r + z r')) = 0 := by linear_combination a1 - a2
    have c1 := (mul_eq_zero.1 b1).resolve_left (sub_ne_zero.2 nx)
    have c2 := (mul_eq_zero.1 b2).resolve_left (sub_ne_zero.2 nz)
    refine ⟨by linear_combination c1, by linear_combination c2, by linear_combination a1 - x t * c1 - z r * c2⟩
  have E := key e (he _ _ ht hr h1) (he _ _ ht hr' h2) (he _ _ ht' hr h3)
  have W := key w.vec (by rw [fn_vec, h1]) (by rw [fn_vec, h2]) (by rw [fn_vec, h3])
  have e5 := he _ _ ha hb h5
  have w5 : fn w.vec (x a) (z b) = 0 := by rw [fn_vec, h5]
  obtain ⟨p, hp⟩ : ∃ p, p = (x a - x t) * (x a - x t') := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (z b - z r) * (z b - z r') := ⟨_, rfl⟩
  have e6 : e 2 * p + e 4 * q = 0 := by unfold fn at e5; rw [E.1, E.2.1, E.2.2] at e5; rw [hp, hq]; linear_combination e5
  have w2 : w.vec 2 = w.la := rfl
  have w4 : w.vec 4 = w.mu := rfl
  have w6 : w.la * p + w.mu * q = 0 := by unfold fn at w5; rw [W.1, W.2.1, W.2.2, w2, w4] at w5; rw [hp, hq]; linear_combination w5
  obtain ⟨l0, m0, -⟩ := hw
  have p0 : p ≠ 0 := by
    intro p0
    rw [p0, mul_zero, zero_add] at w6
    have q0 := (mul_eq_zero.1 w6).resolve_left m0.ne'
    rcases off with o | o
    · rw [hp] at p0
      rcases mul_eq_zero.1 p0 with h | h
      exacts [o.1 (sub_eq_zero.1 h), o.2 (sub_eq_zero.1 h)]
    · rw [hq] at q0
      rcases mul_eq_zero.1 q0 with h | h
      exacts [o.1 (sub_eq_zero.1 h), o.2 (sub_eq_zero.1 h)]
  have pr : e 2 * w.mu = e 4 * w.la := by
    have : p * (e 2 * w.mu - e 4 * w.la) = 0 := by linear_combination w.mu * e6 - e 4 * w6
    linarith [(mul_eq_zero.1 this).resolve_left p0]
  have k2 : e 2 = e 2 / w.la * w.la := by field_simp
  have k4 : e 4 = e 2 / w.la * w.mu := by field_simp; linear_combination -pr
  refine ⟨e 2 / w.la, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · show e 0 = _ * w.vec 0
    rw [E.2.2, W.2.2, w2, w4]; linear_combination (x t * x t') * k2 + (z r * z r') * k4
  · show e 1 = _ * w.vec 1
    rw [E.1, W.1, w2]; linear_combination -(x t + x t') * k2
  · show e 2 = _ * w.vec 2
    rw [w2]; exact k2
  · show e 3 = _ * w.vec 3
    rw [E.2.1, W.2.1, w4]; linear_combination -(z r + z r') * k4
  · show e 4 = _ * w.vec 4
    rw [w4]; exact k4

end PT4.PapForm
