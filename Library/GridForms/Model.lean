/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridForms.Grid
public import Library.GridForms.Facets
public import Library.NumberFields.Exist

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 8.1 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" (theorem lemma_8_1).

Objects. The functions F(x, z) = e0 + e1 x + e2 x^2 + e3 z + e4 z^2 are given by their coefficient vectors e in R^5; fn(e)(x, z) is the value. The columns are x_0 < ... < x_(n-1) and the rows z_0 < ... < z_(m-1), with n, m >= 5; the indices are residues modulo n and m. The side function v_t is (x - x_t)(x - x_(t+1)) for t <= n - 2, and v_(n-1) = (x - x_0)(x_(n-1) - x); u_r is the same for the rows. A cap w is la (x - c)^2 + mu (z - d)^2 - rho; IsCap says la, mu, rho > 0. CC is a set of caps. The cell (t, r) is open (OpenC) if no cap of CC is negative at (x_t, z_r). G2 says that each row and each column has at least three open cells. Nm is the set of the names v_t, u_r, w in CC, and vec8(y) is the coefficient vector of the function with the name y. Inc8(t, r) is the set of the names v_(t-1), v_t, u_(r-1), u_r and the caps that are 0 at (x_t, z_r).

val8. Let (t, r) be open. The function v_i is >= 0 at all columns and 0 exactly at the columns i and i + 1 (side_val), so it is 0 in the column t exactly for i = t and i = t - 1. The rows are the same. A cap is >= 0 at an open cell by the definition. So all functions are >= 0 at (x_t, z_r), and they are 0 there exactly for the names in Inc8(t, r).

three_of: a set of natural numbers with at least three elements has three different elements.
const3: if d + g3 a + g4 a^2 has the value 0 at three different a, then g3 = g4 = d = 0. The differences of the equations give g3 + g4 (a + b) = 0 and g3 + g4 (a + c) = 0, so g4 (b - c) = 0.
quad: if e0 + e1 x + e2 x^2 is 0 at a and b, a not b, then it is e2 (x - a)(x - b), that is, e1 = -e2 (a + b) and e0 = e2 a b. So a polynomial of degree at most 2 that is 0 in the columns t and t + 1 is a multiple of v_t; for t = n - 1 the columns are x_(n-1) and x_0 (side_mul).

ker_v. Let the function e be 0 at all open cells of the columns t and t + 1. By G2 the column t has three open cells. There e0 + e1 x_t + e2 x_t^2 + e3 z + e4 z^2 = 0 for three different z, so e3 = e4 = 0 and e0 + e1 x_t + e2 x_t^2 = 0 (const3). The same holds in the column t + 1. So e is a multiple of v_t. ker_u is the same for the rows.

nonprop. No two of the functions are proportional. A function v_t does not depend on z, u_r does not depend on x, and both are not constant (the coefficient of the square is 1 or -1); a cap has positive coefficients at x^2 and z^2. So two proportional functions are of the same kind. If v_i and v_i' are proportional, then they have the same zeros in the columns, {i, i+1} = {i', i'+1}, and i = i' because n >= 5 (pair_eq). For two caps it is a hypothesis.

span8. The functions v_0, v_1, v_2 and u_0, u_1, u_2 have differences that are linear: v_1 - v_0 = (x_0 - x_2)(x - x_1) and v_2 - v_1 = (x_1 - x_3)(x - x_2). So x - x_1, x - x_2, their difference, a nonzero constant, and then all polynomials in x of degree at most 2 are in the span. With the rows this gives all of R^5.

lemma_8_1. Let S be a finite set of linear forms on R^5 that contains the value at each open cell, let each form of S be >= 0 at all functions of the names, and for each cap w in CC let the common kernel of the forms of S that are 0 at w be the line of w.
Step 1. For each name y the common kernel of the forms of S that are 0 at y is the line of y. For a cap it is the hypothesis. For v_t: the values at the open cells of the columns t and t + 1 are in S and are 0 at v_t (val8), so ker_v applies; u_r is the same with ker_u.
Step 2. Let H be the sum of the forms of S. H >= 0 at all names. If H were 0 at a name y, then all forms of S would be 0 at y, and by Step 1 y would be a multiple of v_0 and of v_2. By nonprop y = v_0 = v_2, which is false. So H > 0 at all names.
Step 3. For a name y let G_y be the sum of the forms of S that are 0 at y. It is 0 at y and >= 0 at all names. If it were 0 at y', then y' would be a multiple of y by Step 1, and y' = y by nonprop. So G_y > 0 at all other names.
Step 4. There is a linear bijection Theta from R x R^4 to R^5 for which H becomes the first coordinate (chartH: map (1, 0) to a vector b with H(b) = 1 and 0 x R^4 onto the kernel of H). Put l(y) = H(y) and let p_y be the point with vec8(y) = l(y) Theta(1, p_y). By Steps 2, 3 and span8 the points p_y are the different vertices of a polytope of dimension 4 (poly_chart).
Step 5 (facet8). Let (t, r) be open. The value at (x_t, z_r) is a linear form that is >= 0 at all names and 0 exactly at Inc8(t, r) (val8), so Inc8(t, r) is the vertex set of a face (face_form). It is a proper face, as v_(t+1) is not in it. The four functions v_(t-1), v_t, u_(r-1), u_r are linearly independent: let c0 v_(t-1) + c1 v_t + c2 u_(r-1) + c3 u_r = 0. At (x_(t+1), z_r) only v_(t-1) is not 0, so c0 = 0. The cells (x_(t-1), z_r), (x_t, z_(r+1)), (x_t, z_(r-1)) give c1 = 0, c2 = 0 and c3 = 0. So the face has dimension 3 and is a facet (facet_of).
Step 6. The number of the names is n + m + |CC|.

=== STATEMENTS
* val8 : Let n, m >= 5, let x_0 < ... < x_(n-1) and z_0 < ... < z_(m-1) be real numbers, CC a set of functions la (x - c)^2 + mu (z - d)^2 - rho (no sign condition), and (t, r) a cell (t modulo n, r modulo m) at which no element of CC is negative. Then for every name y (v_i, u_j or an element of CC) the function of y is >= 0 at (x_t, z_r), and it is 0 there if and only if y is v_(t-1), v_t, u_(r-1), u_r or an element of CC that is 0 at (x_t, z_r).
  Reader verdict: FAITHFUL
* three_of : If S is a set of natural numbers with cardinality (as a natural number, 0 for an infinite set) at least 3, then there are a, b, c in S that are pairwise different.
  Reader verdict: FAITHFUL
* quad : Let a, b, e0, e1, e2 be real numbers with a not b, e0 + e1 a + e2 a^2 = 0 and e0 + e1 b + e2 b^2 = 0. Then e1 = -e2 (a + b) and e0 = e2 a b.
  Reader verdict: FAITHFUL
* ker_v : Let n >= 5, let m >= 1, x_0 < ... < x_(n-1), z_0 < ... < z_(m-1), and let each row and each column have at least three open cells (G2). Let t be a residue modulo n and e in R^5 such that the function e0 + e1 x + e2 x^2 + e3 z + e4 z^2 is 0 at each open cell (x_s, z_r) with s = t or s = t + 1. Then e is a real multiple of the coefficient vector of v_t.
  Reader verdict: FAITHFUL
* ker_u : Let m >= 5, let n >= 1, x_0 < ... < x_(n-1), z_0 < ... < z_(m-1), and let each row and each column have at least three open cells (G2). Let r be a residue modulo m and e in R^5 such that the function e0 + e1 x + e2 x^2 + e3 z + e4 z^2 is 0 at each open cell (x_t, z_s) with s = r or s = r + 1. Then e is a real multiple of the coefficient vector of u_r.
  Reader verdict: FAITHFUL
* pair_eq : Let n >= 5 and i, i' residues modulo n such that for every residue t: (t = i or t = i + 1) if and only if (t = i' or t = i' + 1). Then i = i'.
  Reader verdict: FAITHFUL
* nonprop : Let n, m >= 5, x_0 < ... < x_(n-1), z_0 < ... < z_(m-1), let all elements of CC have la, mu, rho > 0, and let no two different elements w, w' of CC satisfy w' = k w for a real k. If y, y' are names and k is a real number with vec8(y') = k vec8(y), then y' = y.
  Reader verdict: FAITHFUL
* face_form : Let Theta be a linear bijection from R x R^4 to R^5, let u_i in R^5, v_i in R^4 and l_i > 0 (i in any index set) with u_i = l_i Theta(1, v_i), let phi be a linear form on R^5 and Z a set of indices such that for all i, phi(u_i) >= 0, and phi(u_i) = 0 if and only if i is in Z. Then Z is the index set of a face of v: there is an affine function that is >= 0 at all v_i and 0 exactly at the v_i with i in Z.
  Reader verdict: FAITHFUL
* facet8 : Let n, m >= 5, x_0 < ... < x_(n-1), z_0 < ... < z_(m-1). Let Theta be a linear bijection from R x R^4 to R^5, p a family of points of R^4 and l a family of positive numbers over the names, with vec8(y) = l(y) Theta(1, p_y) for all names y. Let (t, r) be an open cell. Then for every name y the function of y is >= 0 at (x_t, z_r), and 0 there if and only if y is in Inc8(t, r); and Inc8(t, r) is a facet of the family p: it is the index set of a face, and the direction space of the points p_y, y in Inc8(t, r), has dimension 3.
  Reader verdict: FAITHFUL
* lemma_8_1 : Let n, m >= 5, x_0 < ... < x_(n-1), z_0 < ... < z_(m-1), and let CC be a finite set of caps (la, mu, rho > 0) such that each row and each column has at least three open cells (G2) and no two different caps w, w' in CC satisfy w' = k w for a real k. Let S be a finite set of linear forms on R^5 such that for each open cell (t, r) some form in S is e -> (the value of the function e at (x_t, z_r)); each form in S is >= 0 at the coefficient vectors of all names v_t, u_r, w; and for each w in CC, each e in R^5 at which all forms of S that are 0 at w are 0 is a real multiple of w. Then there is a family p of points of R^4 over the names such that: p is the list of the vertices of a 4-dimensional polytope; there are a linear bijection Theta from R^5 to R x R^4 and numbers l(y) > 0 with Theta(vec8(y)) = l(y) (1, p_y) for all names y; for each open cell (t, r) and each name y the function of y is >= 0 at (x_t, z_r), and 0 there if and only if y is in Inc8(t, r) = {v_(t-1), v_t, u_(r-1), u_r, the caps that are 0 at the cell}, and Inc8(t, r) is a facet of p; p is injective; and the number of the names is n + m + |CC|.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module PT4.Arith

namespace PT4.PapForm

/-- names of the vertices: v_t, u_r, caps -/
abbrev Nm (n m : ℕ) (CC : Set Ell) : Type := ZMod n ⊕ ZMod m ⊕ CC

/-- the elements of L as vectors of coefficients -/
noncomputable def vec8 (n m : ℕ) (x z : ℕ → ℝ) (CC : Set Ell) : Nm n m CC → Fin 5 → ℝ
  | .inl t => ![side n x t.val 0, side n x t.val 1, side n x t.val 2, 0, 0]
  | .inr (.inl r) => ![side m z r.val 0, 0, 0, side m z r.val 1, side m z r.val 2]
  | .inr (.inr w) => w.1.vec

/-- the vertices named in Lemma 8.1(b) for the cell (t,r): v_(t-1), v_t, u_(r-1), u_r, the caps with the cell in the rim -/
def Inc8 {n m : ℕ} (x z : ℕ → ℝ) (CC : Set Ell) (t : ZMod n) (r : ZMod m) : Nm n m CC → Prop
  | .inl i => i = t - 1 ∨ i = t
  | .inr (.inl j) => j = r - 1 ∨ j = r
  | .inr (.inr w) => w.1.F (x t.val) (z r.val) = 0

/-- p is the family of the vertices of a polytope P as in Lemma 8.1 -/
def IsModel (n m : ℕ) (x z : ℕ → ℝ) (CC : Set Ell) (p : Nm n m CC → Fin 4 → ℝ) : Prop :=
  PU6.IsPolytope p ∧
  (∃ (Θ : (Fin 5 → ℝ) ≃ₗ[ℝ] (ℝ × (Fin 4 → ℝ))) (l : Nm n m CC → ℝ), ∀ y, 0 < l y ∧ Θ (vec8 n m x z CC y) = l y • ((1, p y) : ℝ × (Fin 4 → ℝ))) ∧
  ∀ (t : ZMod n) (r : ZMod m), OpenC x z CC t.val r.val →
    (∀ y, 0 ≤ fn (vec8 n m x z CC y) (x t.val) (z r.val) ∧ (fn (vec8 n m x z CC y) (x t.val) (z r.val) = 0 ↔ Inc8 x z CC t r y)) ∧ IsFacet p {y | Inc8 x z CC t r y}

section

variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}

theorem fnv (t : ZMod n) (a b : ℝ) : fn (vec8 n m x z CC (.inl t)) a b = side n x t.val 0 + a * side n x t.val 1 + a ^ 2 * side n x t.val 2 := by
  simp only [fn, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem fnu (r : ZMod m) (a b : ℝ) : fn (vec8 n m x z CC (.inr (.inl r))) a b = side m z r.val 0 + b * side m z r.val 1 + b ^ 2 * side m z r.val 2 := by
  simp only [fn, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- the zeros of the elements of L at the open cells -/
theorem val8 (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (t : ZMod n) (r : ZMod m) (o : OpenC x z CC t.val r.val) (y : Nm n m CC) :
    0 ≤ fn (vec8 n m x z CC y) (x t.val) (z r.val) ∧ (fn (vec8 n m x z CC y) (x t.val) (z r.val) = 0 ↔ Inc8 x z CC t r y) := by
  rcases y with i | j | w
  · have := side_val (n := n) (by omega) hx i t
    rw [fnv]
    refine ⟨this.1, this.2.trans ?_⟩
    show _ ↔ i = t - 1 ∨ i = t
    constructor
    · rintro (h | h)
      exacts [.inr h.symm, .inl (by rw [h]; ring)]
    · rintro (h | h)
      exacts [.inr (by rw [h]; ring), .inl h.symm]
  · have := side_val (n := m) (by omega) hz j r
    rw [fnu]
    refine ⟨this.1, this.2.trans ?_⟩
    show _ ↔ j = r - 1 ∨ j = r
    constructor
    · rintro (h | h)
      exacts [.inr h.symm, .inl (by rw [h]; ring)]
    · rintro (h | h)
      exacts [.inr (by rw [h]; ring), .inl h.symm]
  · have e : fn (vec8 n m x z CC (.inr (.inr w))) (x t.val) (z r.val) = w.1.F (x t.val) (z r.val) := fn_vec _ _ _
    rw [e]
    exact ⟨not_lt.1 (o w.1 w.2), Iff.rfl⟩

theorem three_of {S : Set ℕ} (h : 3 ≤ S.ncard) : ∃ a b c, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hf : S.Finite := Set.finite_of_ncard_pos (by omega)
  obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6⟩ := (Set.two_lt_ncard_iff hf).1 h
  exact ⟨a, b, c, h1, h2, h3, h4, h5, h6⟩

/-- g(z) = g3 z + g4 z^2 with one value at three places is 0 -/
theorem const3 {g3 g4 a b c d : ℝ} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (e1 : d + g3 * a + g4 * a ^ 2 = 0) (e2 : d + g3 * b + g4 * b ^ 2 = 0) (e3 : d + g3 * c + g4 * c ^ 2 = 0) :
    g3 = 0 ∧ g4 = 0 ∧ d = 0 := by
  have q1 : (a - b) * (g3 + g4 * (a + b)) = 0 := by linear_combination e1 - e2
  have q2 : (a - c) * (g3 + g4 * (a + c)) = 0 := by linear_combination e1 - e3
  have r1 := (mul_eq_zero.1 q1).resolve_left (sub_ne_zero.2 h1)
  have r2 := (mul_eq_zero.1 q2).resolve_left (sub_ne_zero.2 h2)
  have q3 : g4 * (b - c) = 0 := by linear_combination r1 - r2
  have g : g4 = 0 := (mul_eq_zero.1 q3).resolve_right (sub_ne_zero.2 h3)
  have g' : g3 = 0 := by rw [g] at r1; linarith
  exact ⟨g', g, by rw [g, g'] at e1; linarith⟩

theorem quad {a b e0 e1 e2 : ℝ} (h : a ≠ b) (h1 : e0 + e1 * a + e2 * a ^ 2 = 0) (h2 : e0 + e1 * b + e2 * b ^ 2 = 0) : e1 = - e2 * (a + b) ∧ e0 = e2 * (a * b) := by
  have q1 : (a - b) * (e1 + e2 * (a + b)) = 0 := by linear_combination h1 - h2
  have r1 := (mul_eq_zero.1 q1).resolve_left (sub_ne_zero.2 h)
  exact ⟨by linarith, by linear_combination h1 - a * r1⟩

omit [NeZero n] in
theorem inj_of {f : ℕ → ℝ} (hf : ∀ a b, a < b → b < n → f a < f b) {a b : ℕ} (ha : a < n) (hb : b < n) (h : a ≠ b) : f a ≠ f b := by
  rcases Nat.lt_or_gt_of_ne h with k | k
  exacts [(hf a b k hb).ne, (hf b a k ha).ne']

theorem side_mul (hn : 2 ≤ n) (hx : ∀ a b, a < b → b < n → x a < x b) (t : ZMod n) {e0 e1 e2 : ℝ} (h1 : e0 + e1 * x t.val + e2 * x t.val ^ 2 = 0)
    (h2 : e0 + e1 * x (t + 1).val + e2 * x (t + 1).val ^ 2 = 0) : ∃ k : ℝ, e0 = k * side n x t.val 0 ∧ e1 = k * side n x t.val 1 ∧ e2 = k * side n x t.val 2 := by
  have ht := ZMod.val_lt t
  by_cases h : t.val + 1 < n
  · have v : (t + 1).val = t.val + 1 := by
      have : t + 1 = ((t.val + 1 : ℕ) : ZMod n) := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast_of_lt h]
    rw [v] at h2
    obtain ⟨a, b⟩ := quad (inj_of hx ht h (by omega)) h1 h2
    refine ⟨e2, ?_, ?_, ?_⟩ <;> simp only [side, h, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> linarith
  · have v : (t + 1).val = 0 := by
      have : t + 1 = ((t.val + 1 : ℕ) : ZMod n) := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [this, show t.val + 1 = n by omega, ZMod.natCast_self, ZMod.val_zero]
    rw [v] at h2
    obtain ⟨a, b⟩ := quad (inj_of hx ht (by omega) (by omega)) h1 h2
    refine ⟨-e2, ?_, ?_, ?_⟩ <;> simp only [side, h, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> linarith

/-- a function that is 0 at the open cells of the columns t and t+1 is a multiple of v_t -/
theorem ker_v (hn : 5 ≤ n) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (g : G2 n m x z CC) (t : ZMod n) (e : Fin 5 → ℝ)
    (h : ∀ (s : ZMod n) (r : ZMod m), OpenC x z CC s.val r.val → (s = t ∨ s = t + 1) → fn e (x s.val) (z r.val) = 0) : ∃ k : ℝ, e = k • vec8 n m x z CC (.inl t) := by
  have col : ∀ s, (s = t ∨ s = t + 1) → e 3 = 0 ∧ e 4 = 0 ∧ e 0 + e 1 * x s.val + e 2 * x s.val ^ 2 = 0 := by
    intro s hs
    obtain ⟨a, b, c, ha, hb, hc, h1, h2, h3⟩ := three_of (g.2 s.val (ZMod.val_lt s))
    have f : ∀ a, a ∈ {r | r < m ∧ OpenC x z CC s.val r} → (e 0 + e 1 * x s.val + e 2 * x s.val ^ 2) + e 3 * z a + e 4 * z a ^ 2 = 0 := by
      rintro a ⟨a1, a2⟩
      have := h s (a : ZMod m) (by rw [ZMod.val_natCast_of_lt a1]; exact a2) hs
      rw [ZMod.val_natCast_of_lt a1] at this
      exact this
    exact const3 (inj_of hz ha.1 hb.1 h1) (inj_of hz ha.1 hc.1 h2) (inj_of hz hb.1 hc.1 h3) (f a ha) (f b hb) (f c hc)
  obtain ⟨e3, e4, c1⟩ := col t (.inl rfl)
  obtain ⟨-, -, c2⟩ := col (t + 1) (.inr rfl)
  obtain ⟨k, k0, k1, k2⟩ := side_mul (by omega) hx t c1 c2
  refine ⟨k, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]
  fin_cases i
  exacts [k0, k1, k2, by show e 3 = k * 0; rw [e3, mul_zero], by show e 4 = k * 0; rw [e4, mul_zero]]

/-- the same for the rows -/
theorem ker_u (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (g : G2 n m x z CC) (r : ZMod m) (e : Fin 5 → ℝ)
    (h : ∀ (t : ZMod n) (s : ZMod m), OpenC x z CC t.val s.val → (s = r ∨ s = r + 1) → fn e (x t.val) (z s.val) = 0) : ∃ k : ℝ, e = k • vec8 n m x z CC (.inr (.inl r)) := by
  have col : ∀ s, (s = r ∨ s = r + 1) → e 1 = 0 ∧ e 2 = 0 ∧ e 0 + e 3 * z s.val + e 4 * z s.val ^ 2 = 0 := by
    intro s hs
    obtain ⟨a, b, c, ha, hb, hc, h1, h2, h3⟩ := three_of (g.1 s.val (ZMod.val_lt s))
    have f : ∀ a, a ∈ {t | t < n ∧ OpenC x z CC t s.val} → (e 0 + e 3 * z s.val + e 4 * z s.val ^ 2) + e 1 * x a + e 2 * x a ^ 2 = 0 := by
      rintro a ⟨a1, a2⟩
      have := h (a : ZMod n) s (by rw [ZMod.val_natCast_of_lt a1]; exact a2) hs
      rw [ZMod.val_natCast_of_lt a1] at this
      unfold fn at this; linarith
    exact const3 (inj_of hx ha.1 hb.1 h1) (inj_of hx ha.1 hc.1 h2) (inj_of hx hb.1 hc.1 h3) (f a ha) (f b hb) (f c hc)
  obtain ⟨e3, e4, c1⟩ := col r (.inl rfl)
  obtain ⟨-, -, c2⟩ := col (r + 1) (.inr rfl)
  obtain ⟨k, k0, k1, k2⟩ := side_mul (by omega) hz r c1 c2
  refine ⟨k, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]
  fin_cases i
  exacts [k0, by show e 1 = k * 0; rw [e3, mul_zero], by show e 2 = k * 0; rw [e4, mul_zero], k1, k2]

theorem side2 (f : ℕ → ℝ) (t : ℕ) : side n f t 2 ≠ 0 := by
  unfold side
  split_ifs <;> simp

theorem vec_ne0 (hc : ∀ w ∈ CC, IsCap w) (y : Nm n m CC) : vec8 n m x z CC y ≠ 0 := by
  intro h
  rcases y with t | r | w
  · exact side2 (n := n) x t.val (congrFun h 2)
  · exact side2 (n := m) z r.val (congrFun h 4)
  · exact (hc w.1 w.2).1.ne' (congrFun h 2)

theorem pair_eq {n : ℕ} (hn : 5 ≤ n) {i i' : ZMod n} (h : ∀ t : ZMod n, (t = i ∨ t = i + 1) ↔ (t = i' ∨ t = i' + 1)) : i = i' := by
  rcases (h i).1 (.inl rfl) with a | a
  · exact a
  · rcases (h (i + 1)).1 (.inr rfl) with b | b
    · exfalso
      have : (2 : ZMod n) = 0 := by linear_combination b - a
      exact PT4.Red.nz2 (n := n) (by omega) this
    · linear_combination b

/-- no two elements of L are proportional -/
theorem nonprop (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (np : ∀ w ∈ CC, ∀ w' ∈ CC, w ≠ w' → ∀ k : ℝ, w'.vec ≠ k • w.vec) {y y' : Nm n m CC} {k : ℝ} (h : vec8 n m x z CC y' = k • vec8 n m x z CC y) : y' = y := by
  have k0 : k ≠ 0 := by rintro rfl; rw [zero_smul] at h; exact vec_ne0 hc _ h
  have f : ∀ a b, fn (vec8 n m x z CC y') a b = k * fn (vec8 n m x z CC y) a b := by
    intro a b; rw [h]; simp only [fn, Pi.smul_apply, smul_eq_mul]; ring
  rcases y with t | r | w <;> rcases y' with t' | r' | w'
  · rw [pair_eq hn (i := t') (i' := t) fun s => ?_]
    rw [← (side_val (by omega) hx t' s).2, ← (side_val (by omega) hx t s).2, ← fnv (m := m) (z := z) (CC := CC) t' _ 0, ← fnv (m := m) (z := z) (CC := CC) t _ 0, f, mul_eq_zero, or_iff_right k0]
  · exfalso
    have : side m z r'.val 2 = k * 0 := congrFun h 4
    rw [mul_zero] at this; exact side2 _ _ this
  · exfalso
    have : w'.1.mu = k * 0 := congrFun h 4
    rw [mul_zero] at this; exact (hc _ w'.2).2.1.ne' this
  · exfalso
    have : side n x t'.val 2 = k * 0 := congrFun h 2
    rw [mul_zero] at this; exact side2 _ _ this
  · rw [pair_eq hm (i := r') (i' := r) fun s => ?_]
    rw [← (side_val (by omega) hz r' s).2, ← (side_val (by omega) hz r s).2, ← fnu (n := n) (x := x) (CC := CC) r' 0 _, ← fnu (n := n) (x := x) (CC := CC) r 0 _, f, mul_eq_zero, or_iff_right k0]
  · exfalso
    have : w'.1.la = k * 0 := congrFun h 2
    rw [mul_zero] at this; exact (hc _ w'.2).1.ne' this
  · exfalso
    have : (0 : ℝ) = k * w.1.mu := congrFun h 4
    exact mul_ne_zero k0 (hc _ w.2).2.1.ne' this.symm
  · exfalso
    have : (0 : ℝ) = k * w.1.la := congrFun h 2
    exact mul_ne_zero k0 (hc _ w.2).1.ne' this.symm
  · by_contra ne
    exact np w.1 w.2 w'.1 w'.2 (fun e => ne (by rw [Subtype.ext e])) k h

/-- the elements of L span F -/
theorem span8 (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) : Submodule.span ℝ (Set.range (vec8 n m x z CC)) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (vec8 n m x z CC))
  have mem : ∀ y, vec8 n m x z CC y ∈ S := fun y => Submodule.subset_span ⟨y, rfl⟩
  have key : ∀ {q : ℕ} (hq : 5 ≤ q) {f : ℕ → ℝ} (hf : ∀ a b, a < b → b < q → f a < f b) (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)), (∀ t, t < q → A (side q f t) ∈ S) → ∀ c, A c ∈ S := by
    intro q hq f hf A hA c
    have s : ∀ t, t + 1 < q → A ![f t * f (t + 1), -(f t + f (t + 1)), 1] ∈ S := fun t ht => by
      have := hA t (by omega); unfold side at this; rw [ite_eq_left ht] at this; exact this
    have d1 : f 0 - f 2 ≠ 0 := sub_ne_zero.2 (inj_of hf (by omega) (by omega) (by omega))
    have d2 : f 1 - f 3 ≠ 0 := sub_ne_zero.2 (inj_of hf (by omega) (by omega) (by omega))
    have d3 : f 2 - f 1 ≠ 0 := sub_ne_zero.2 (inj_of hf (by omega) (by omega) (by omega))
    have l1 : A ![-f 1, 1, 0] ∈ S := by
      have := S.smul_mem (f 0 - f 2)⁻¹ (S.sub_mem (s 1 (by omega)) (s 0 (by omega)))
      rw [← map_sub, ← map_smul] at this
      convert this using 2
      ext i; fin_cases i <;> simp <;> field_simp <;> ring
    have l2 : A ![-f 2, 1, 0] ∈ S := by
      have := S.smul_mem (f 1 - f 3)⁻¹ (S.sub_mem (s 2 (by omega)) (s 1 (by omega)))
      rw [← map_sub, ← map_smul] at this
      convert this using 2
      ext i; fin_cases i <;> simp <;> field_simp <;> ring
    have l3 : A ![1, 0, 0] ∈ S := by
      have := S.smul_mem (f 2 - f 1)⁻¹ (S.sub_mem l1 l2)
      rw [← map_sub, ← map_smul] at this
      convert this using 2
      ext i; fin_cases i <;> simp <;> field_simp <;> ring
    have := S.add_mem (S.add_mem (S.smul_mem (c 2) (s 0 (by omega))) (S.smul_mem (c 1 + c 2 * (f 0 + f 1)) l1)) (S.smul_mem (c 0 - c 2 * (f 0 * f 1) + (c 1 + c 2 * (f 0 + f 1)) * f 1) l3)
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add] at this
    convert this using 2
    ext i; fin_cases i <;> simp <;> ring
  let A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun c => ![c 0, c 1, c 2, 0, 0], map_add' := by intro a b; ext i; fin_cases i <;> simp, map_smul' := by intro k b; ext i; fin_cases i <;> simp }
  let B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun c => ![c 0, 0, 0, c 1, c 2], map_add' := by intro a b; ext i; fin_cases i <;> simp, map_smul' := by intro k b; ext i; fin_cases i <;> simp }
  have hA := key hn hx A fun t ht => by
    have := mem (.inl (t : ZMod n)); simp only [vec8, ZMod.val_natCast_of_lt ht] at this; exact this
  have hB := key hm hz B fun t ht => by
    have := mem (.inr (.inl (t : ZMod m))); simp only [vec8, ZMod.val_natCast_of_lt ht] at this; exact this
  rw [eq_top_iff]
  intro e _
  have := S.add_mem (hA ![e 0, e 1, e 2]) (hB ![0, e 3, e 4])
  have q : A ![e 0, e 1, e 2] + B ![0, e 3, e 4] = e := by ext i; fin_cases i <;> simp [A, B]
  rw [q] at this
  exact this

/-- a linear bijection with a given first coordinate -/
theorem chartH (H : Dual ℝ (Fin 5 → ℝ)) (hH : H ≠ 0) : ∃ Θ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ), ∀ p, H (Θ p) = p.1 := by
  obtain ⟨b, hb⟩ : ∃ b, H b ≠ 0 := by by_contra k; push Not at k; exact hH (LinearMap.ext k)
  have r := LinearMap.finrank_range_add_finrank_ker H
  rw [LinearMap.range_eq_top.2 (LinearMap.surjective hH), finrank_top, finrank_self, finrank_fin_fun] at r
  have rk : finrank ℝ (Fin 4 → ℝ) = finrank ℝ (LinearMap.ker H) := by rw [finrank_fin_fun]; omega
  let κ := LinearEquiv.ofFinrankEq (Fin 4 → ℝ) (LinearMap.ker H) rk
  let ψ : (ℝ × (Fin 4 → ℝ)) →ₗ[ℝ] (Fin 5 → ℝ) := LinearMap.coprod (LinearMap.toSpanSingleton ℝ _ ((H b)⁻¹ • b)) ((LinearMap.ker H).subtype ∘ₗ κ.toLinearMap)
  have hψ : ∀ p, ψ p = p.1 • ((H b)⁻¹ • b) + (κ p.2 : Fin 5 → ℝ) := fun p => by simp [ψ]
  have h1 : ∀ p, H (ψ p) = p.1 := by
    intro p
    have : H (κ p.2 : Fin 5 → ℝ) = 0 := (κ p.2).2
    rw [hψ, map_add, this, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hb, mul_one, add_zero]
  have inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have a : p.1 = 0 := by rw [← h1 p, hp, map_zero]
    rw [hψ, a, zero_smul, zero_add] at hp
    have : κ p.2 = 0 := Subtype.ext hp
    exact Prod.ext a (by simpa using this)
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq ψ inj (by simp [finrank_prod]), h1⟩

theorem face_form {ι : Type} (Θ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (u : ι → Fin 5 → ℝ) (v : ι → Fin 4 → ℝ) (l : ι → ℝ) (hl : ∀ i, 0 < l i) (hu : ∀ i, u i = l i • Θ (1, v i))
    (φ : Dual ℝ (Fin 5 → ℝ)) (Z : Set ι) (h : ∀ i, 0 ≤ φ (u i) ∧ (φ (u i) = 0 ↔ i ∈ Z)) : PU6.IsFace v Z := by
  have e : ∀ i, φ (u i) = l i * (φ (Θ (1, 0)) + ∑ k, φ (Θ (0, Pi.single k 1)) * v i k) := by
    intro i
    have q : ((1, v i) : ℝ × (Fin 4 → ℝ)) = (1, 0) + ∑ k, v i k • ((0, Pi.single k 1) : ℝ × (Fin 4 → ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · ext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hu, map_smul, smul_eq_mul, q]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    congr 2
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨φ (Θ (1, 0)), fun k => φ (Θ (0, Pi.single k 1)), fun i => ?_, ?_⟩
  · have := (h i).1; rw [e] at this; exact nonneg_of_mul_nonneg_right this (hl i)
  · ext i
    rw [← (h i).2, e, mul_eq_zero, or_iff_right (hl i).ne']; rfl

/-- the facet of an open cell -/
theorem facet8 (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (Θ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (p : Nm n m CC → Fin 4 → ℝ) (l : Nm n m CC → ℝ)
    (pos : ∀ y, 0 < l y) (chart : ∀ y, vec8 n m x z CC y = l y • Θ (1, p y)) (t : ZMod n) (r : ZMod m) (o : OpenC x z CC t.val r.val) :
    (∀ y, 0 ≤ fn (vec8 n m x z CC y) (x t.val) (z r.val) ∧ (fn (vec8 n m x z CC y) (x t.val) (z r.val) = 0 ↔ Inc8 x z CC t r y)) ∧ IsFacet p {y | Inc8 x z CC t r y} := by
  have V := val8 hn hm hx hz t r o
  refine ⟨V, ?_⟩
  have F := face_form Θ _ p l pos chart (TL (pt (x t.val)) (pt (z r.val))) {y | Inc8 x z CC t r y} fun y => by
    show 0 ≤ PT4.Red.T _ _ _ ∧ (PT4.Red.T _ _ _ = 0 ↔ _)
    rw [← fn_T]; exact V y
  have n1 := PT4.Red.nz1 (n := n) (by omega)
  have n2 := PT4.Red.nz2 (n := n) (by omega)
  have m1 := PT4.Red.nz1 (n := m) (by omega)
  have m2 := PT4.Red.nz2 (n := m) (by omega)
  refine facet_of Θ _ p l pos chart F ⟨.inl (t + 1), ?_⟩ ![.inl (t - 1), .inl t, .inr (.inl (r - 1)), .inr (.inl r)] ?_ ?_
  · rintro (h | h)
    exacts [n2 (by linear_combination h), n1 (by linear_combination h)]
  · intro q
    fin_cases q
    exacts [.inl rfl, .inr rfl, .inl rfl, .inr rfl]
  · intro c h
    rw [Fin.sum_univ_four] at h
    change c 0 • vec8 n m x z CC (.inl (t - 1)) + c 1 • vec8 n m x z CC (.inl t) + c 2 • vec8 n m x z CC (.inr (.inl (r - 1))) + c 3 • vec8 n m x z CC (.inr (.inl r)) = 0 at h
    have ev : ∀ a b, c 0 * fn (vec8 n m x z CC (.inl (t - 1))) a b + c 1 * fn (vec8 n m x z CC (.inl t)) a b + c 2 * fn (vec8 n m x z CC (.inr (.inl (r - 1)))) a b + c 3 * fn (vec8 n m x z CC (.inr (.inl r))) a b = 0 := by
      intro a b
      have : fn (c 0 • vec8 n m x z CC (.inl (t - 1)) + c 1 • vec8 n m x z CC (.inl t) + c 2 • vec8 n m x z CC (.inr (.inl (r - 1))) + c 3 • vec8 n m x z CC (.inr (.inl r))) a b = 0 := by rw [h]; simp [fn]
      rw [← this]; simp only [fn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have sv := fun (i s : ZMod n) => (side_val (n := n) (by omega) hx i s).2
    have su := fun (i s : ZMod m) => (side_val (n := m) (by omega) hz i s).2
    have a1 := ev (x (t + 1).val) (z r.val)
    have a0 := ev (x (t - 1).val) (z r.val)
    have b1 := ev (x t.val) (z (r + 1).val)
    have b0 := ev (x t.val) (z (r - 1).val)
    simp only [fnv, fnu] at a1 a0 b1 b0
    rw [(sv t (t + 1)).2 (.inr rfl), (su (r - 1) r).2 (.inr (by ring)), (su r r).2 (.inl rfl)] at a1
    rw [(sv (t - 1) (t - 1)).2 (.inl rfl), (su (r - 1) r).2 (.inr (by ring)), (su r r).2 (.inl rfl)] at a0
    rw [(sv (t - 1) t).2 (.inr (by ring)), (sv t t).2 (.inl rfl), (su r (r + 1)).2 (.inr rfl)] at b1
    rw [(sv (t - 1) t).2 (.inr (by ring)), (sv t t).2 (.inl rfl), (su (r - 1) (r - 1)).2 (.inl rfl)] at b0
    simp only [mul_zero, add_zero, zero_add] at a1 a0 b1 b0
    have c0 := (mul_eq_zero.1 a1).resolve_right fun k => by
      rcases (sv (t - 1) (t + 1)).1 k with e | e
      exacts [n2 (by linear_combination e), n1 (by linear_combination e)]
    have c1 := (mul_eq_zero.1 a0).resolve_right fun k => by
      rcases (sv t (t - 1)).1 k with e | e
      exacts [n1 (by linear_combination -e), n2 (by linear_combination -e)]
    have c2 := (mul_eq_zero.1 b1).resolve_right fun k => by
      rcases (su (r - 1) (r + 1)).1 k with e | e
      exacts [m2 (by linear_combination e), m1 (by linear_combination e)]
    have c3 := (mul_eq_zero.1 b0).resolve_right fun k => by
      rcases (su r (r - 1)).1 k with e | e
      exacts [m1 (by linear_combination -e), m2 (by linear_combination -e)]
    intro q
    fin_cases q
    exacts [c0, c1, c2, c3]

/-- LEMMA 8.1, printed form -/
theorem lemma_8_1 (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (fin : CC.Finite) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (np : ∀ w ∈ CC, ∀ w' ∈ CC, w ≠ w' → ∀ k : ℝ, w'.vec ≠ k • w.vec)
    (S : Set (Dual ℝ (Fin 5 → ℝ))) (hS : S.Finite) (val : ∀ t r, t < n → r < m → OpenC x z CC t r → ∃ ψ ∈ S, ∀ e, ψ e = fn e (x t) (z r))
    (nonneg : ∀ ψ ∈ S, ∀ y, 0 ≤ ψ (vec8 n m x z CC y)) (ker : ∀ w ∈ CC, ∀ e, (∀ ψ ∈ S, ψ w.vec = 0 → ψ e = 0) → ∃ k : ℝ, e = k • w.vec) :
    ∃ p, IsModel n m x z CC p ∧ Function.Injective p ∧ Nat.card (Nm n m CC) = n + m + CC.ncard := by
  classical
  have := fin.to_subtype
  letI : Fintype (Nm n m CC) := Fintype.ofFinite _
  lift S to Finset (Dual ℝ (Fin 5 → ℝ)) using hS
  -- common kernels
  have K : ∀ y : Nm n m CC, ∀ e, (∀ ψ ∈ S, ψ (vec8 n m x z CC y) = 0 → ψ e = 0) → ∃ k : ℝ, e = k • vec8 n m x z CC y := by
    rintro (t | r | w) e h
    · refine ker_v hn hx hz g2 t e fun s r o hs => ?_
      obtain ⟨ψ, h1, h2⟩ := val _ _ (ZMod.val_lt s) (ZMod.val_lt r) o
      rw [← h2]
      exact h ψ h1 (by rw [h2]; exact (val8 hn hm hx hz s r o (.inl t)).2.2 (by rcases hs with rfl | rfl; exacts [.inr rfl, .inl (by ring)]))
    · refine ker_u hm hx hz g2 r e fun t s o hs => ?_
      obtain ⟨ψ, h1, h2⟩ := val _ _ (ZMod.val_lt t) (ZMod.val_lt s) o
      rw [← h2]
      exact h ψ h1 (by rw [h2]; exact (val8 hn hm hx hz t s o (.inr (.inl r))).2.2 (by rcases hs with rfl | rfl; exacts [.inr rfl, .inl (by ring)]))
    · exact ker w.1 w.2 e h
  let H : Dual ℝ (Fin 5 → ℝ) := ∑ ψ ∈ S, ψ
  have hH : ∀ e, H e = ∑ ψ ∈ S, ψ e := fun e => by simp [H, LinearMap.sum_apply]
  have pos : ∀ y, 0 < H (vec8 n m x z CC y) := by
    intro y
    rw [hH]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun ψ h => nonneg ψ h y) fun q => ?_
    have z0 := (Finset.sum_eq_zero_iff_of_nonneg fun ψ h => nonneg ψ h y).1 q.symm
    obtain ⟨k, hk⟩ := K (.inl 0) _ fun ψ h _ => z0 ψ h
    obtain ⟨k', hk'⟩ := K (.inl 2) _ fun ψ h _ => z0 ψ h
    have a := nonprop hn hm hx hz hc np hk
    have b := nonprop hn hm hx hz hc np hk'
    rw [a] at b
    exact PT4.Red.nz2 (n := n) (by omega) (Sum.inl.inj b).symm
  have hp : PU6.HPoly (vec8 n m x z CC) := by
    refine ⟨span8 hn hm hx hz, ⟨H, pos⟩, fun y => ⟨∑ ψ ∈ S.filter fun ψ => ψ (vec8 n m x z CC y) = 0, ψ, ?_, fun y' ne => ?_⟩⟩
    · rw [LinearMap.sum_apply]; exact Finset.sum_eq_zero fun ψ h => (Finset.mem_filter.1 h).2
    · rw [LinearMap.sum_apply]
      have nn : ∀ ψ ∈ S.filter (fun ψ => ψ (vec8 n m x z CC y) = 0), 0 ≤ ψ (vec8 n m x z CC y') := fun ψ h => nonneg ψ (Finset.mem_filter.1 h).1 y'
      refine lt_of_le_of_ne (Finset.sum_nonneg nn) fun q => ne ?_
      have z0 := (Finset.sum_eq_zero_iff_of_nonneg nn).1 q.symm
      obtain ⟨k, hk⟩ := K y _ fun ψ h h' => z0 ψ (Finset.mem_filter.2 ⟨h, h'⟩)
      exact nonprop hn hm hx hz hc np hk
  obtain ⟨Θ, hΘ⟩ := chartH H (fun h => by have := pos (.inl 0); rw [h] at this; exact lt_irrefl _ this)
  let l : Nm n m CC → ℝ := fun y => H (vec8 n m x z CC y)
  let p : Nm n m CC → Fin 4 → ℝ := fun y => (l y)⁻¹ • (Θ.symm (vec8 n m x z CC y)).2
  have chart : ∀ y, vec8 n m x z CC y = l y • Θ (1, p y) := by
    intro y
    rw [← map_smul, ← LinearEquiv.symm_apply_eq]
    refine Prod.ext ?_ ?_
    · show (Θ.symm (vec8 n m x z CC y)).1 = l y * 1
      rw [← hΘ, LinearEquiv.apply_symm_apply, mul_one]
    · show _ = l y • ((l y)⁻¹ • _)
      rw [smul_smul, mul_inv_cancel₀ (pos y).ne', one_smul]
  have P : PU6.IsPolytope p := poly_chart Θ _ hp p l pos chart
  refine ⟨p, ⟨P, ⟨Θ.symm, l, fun y => ⟨pos y, by rw [LinearEquiv.symm_apply_eq, map_smul]; exact chart y⟩⟩, fun t r o => ?_⟩, P.2.injective, ?_⟩
  · exact facet8 hn hm hx hz Θ p l pos chart t r o
  · rw [Nat.card_sum, Nat.card_sum, Nat.card_zmod, Nat.card_zmod, Nat.card_coe_set_eq, add_assoc]

end

end PT4.PapForm
