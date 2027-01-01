/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridLayout.Polygon
public import Library.NumberFields.System

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 11.1 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" (the lemmas a to d are its four parts).

Objects. x_0 < ... < x_{n-1} are the columns (n >= 3) and z_0, ..., z_{m-1} are the rows. The points al(x_0), ..., al(x_{n-1}) of R^2 are the vertices of a convex polygon in this cyclic order, and al(k) = (k, k^2) at each integer column k. C1 is a set of caps w(x, z) = la(x-c)^2 + mu(z-d)^2 - rho. For each w in C1 there are an affine function f on R^2 and a polynomial g of degree at most 2 with f(al(x_t)) + g(z_r) = 0 at all cells (t, r) where w is 0, and f + g is not 0 at all cells. These hypotheses are the structure Setting. "Good s v" means that s is a column and al(s) = (v, v^2). "Par a b c d" means that a != b, c != d and that the vectors b - a and d - c are parallel.

The chord cap for x1 < x3 < x4 < x2 with x1 + x2 = x3 + x4 and the row d is 0 at the six cells (x1, d), (x2, d), (x3, d+1), (x3, d-1), (x4, d+1), (x4, d-1) (chord_rim). The square cap for p > 2, r = p^2/2 is 0 at (-1, d+5), (-1, d-5), (r+1, d+5), (r+1, d-5), (p+1, d+7), (p+1, d-7), (1-p, d+1), (1-p, d-1) (square_rim). Both are direct computations.

Setting.ne. Two different columns are x_t and x_s with t != s, and the vertices of a convex polygon with at least three vertices are different.
Setting.int. This is the hypothesis on the integer columns.
Setting.val_ne. If two Good columns have the same value v, then al is (v, v^2) at both. By Setting.ne the columns are equal.

chord_par. Take f = f0 + f1 X + f2 Y and g(z) = g0 + g1 z + g2 z^2 from the hypothesis on the cap. The rim gives f(al(x1)) = f(al(x2)) = -g(d) and f(al(x3)) = f(al(x4)) = -g(d+1) = -g(d-1). If f1 = f2 = 0, then g(d) = g(d+1) = g(d-1), so g2 = g1 = 0, and f + g is a constant that is 0 at a rim cell. This contradicts that f + g is not 0 at all cells. So (f1, f2) != 0 and it is orthogonal to al(x2) - al(x1) and to al(x4) - al(x3). Two vectors of R^2 that are orthogonal to the same nonzero vector are parallel (par_of_form). The points are different by Setting.ne.

pair_eq. Two sets {a, b} and {c, d} are equal only if (a, b) is (c, d) or (d, c).
Par.symm, Par.swap. The defining equation of Par is unchanged when the two pairs change places, and only its sign changes when a and b change places.

lemma_a. ChordFor says that the pairs {p, q} and {r, s} are the outer pair and the inner pair of the chord cap in one of the two orders, and each pair is given without an order. There are 8 cases. Each case follows from chord_par with Par.symm and Par.swap.

lemma_b. Put al(s) = (a, b) and al(s+1) = (a1, b1). For each of the three numbers j, lemma_a says that the line through al(j-1) = (j-1, (j-1)^2) and al(s+1) is parallel to the line through al(j) = (j, j^2) and al(s). This is the equation (a1 - a - 1) j^2 + (2a + b + 1 - b1) j + (a(b1 - 1) - b(a1 + 1)) = 0. It is a polynomial of degree at most 2 in j with three different zeros, so all its coefficients are 0 (three_zeros). Thus a1 = a + 1, b1 = b + 2a + 1, and then a(b + 2a) - b(a + 2) = 0, that is b = a^2. So al(s) = (a, a^2) and al(s+1) = (a+1, (a+1)^2).

lemma_c. Put t = v1 + v2 - v. By lemma_a the line through al(c) and al(y) = (v, v^2) is parallel to the chord from (v1, v1^2) to (v2, v2^2), whose direction is (1, v1 + v2) = (1, t + v). In the same way the line through al(c) and (u, u^2) has the direction (1, t + u). The point (t, t^2) is on both lines. Since v != u (Setting.val_ne), the two directions are different, and the two lines meet in one point only. So al(c) = (t, t^2) (this step is the lemma lemS).

lemma_d. Take f and g for the square cap. The columns -1, r+1, p+1, 1-p have the al-values (-1, 1), (r'+1, (r'+1)^2), (p'+1, (p'+1)^2), (1-p', (1-p')^2). The two rows d+5 and d-5 give the same value of g, so g1 = -2d g2. The columns -1 and r+1 give the same value of f, and r' + 1 != -1 by Setting.val_ne, so f1 = -f2 r'. The remaining rows d+7 and d+1 give two more equations. Elimination gives f2 (r' - p'^2/2) = 0. If f2 = 0, then f1 = 0, and g takes the same value at the rows d+5 and d+7, so g2 = g1 = 0 and f + g is the constant 0. This is a contradiction. So r' = p'^2/2.

=== STATEMENTS
* Setting.ne : Assume Setting n m x z C1 al (3 <= n; x is strictly increasing on the indices 0, ..., n-1; the points al(x_t), t < n, are the vertices of a convex polygon in this cyclic order; al(k) = (k, k^2) for each integer k that is a column; for each cap w in C1 there are an affine function f on R^2 and a polynomial g of degree at most 2 with f(al(x_t)) + g(z_r) = 0 at each cell where w is 0, and not 0 at some cell). If y and y' are columns and y != y', then al(y) != al(y').
  Reader verdict: FAITHFUL
* Setting.int : Under Setting, if an integer k is a column (as a real number), then Good holds for the column k and the value k, that is, k is a column and al(k) = (k, k^2).
  Reader verdict: FAITHFUL
* Setting.val_ne : Under Setting, if y and y' are columns with al(y) = (v, v^2) and al(y') = (v', v'^2), and y != y', then v != v'.
  Reader verdict: FAITHFUL
* chord_par : Assume Setting. Let x1 < x3 < x4 < x2 be real numbers with x1 + x2 = x3 + x4 and let d be a real number such that the chord cap of (x1, x2, x4, d) is in C1. If x1, x2, x3, x4 are columns and d, d-1, d+1 are rows, then al(x1) != al(x2), al(x3) != al(x4), and al(x2) - al(x1) is parallel to al(x4) - al(x3).
  Reader verdict: FAITHFUL
* pair_eq : For real numbers a, b, c, d with {a, b} = {c, d} as sets: (a = c and b = d) or (a = d and b = c).
  Reader verdict: FAITHFUL
* Par.symm : For points a, b, c, d of R^2: if Par a b c d (a != b, c != d and (b1 - a1)(d2 - c2) = (b2 - a2)(d1 - c1)), then Par c d a b.
  Reader verdict: FAITHFUL
* Par.swap : For points a, b, c, d of R^2: if Par a b c d, then Par b a c d.
  Reader verdict: FAITHFUL
* lemma_a : Assume Setting. Let w in C1 be a chord cap for the pairs {p, q} and {r, s} in the row d: there are x1 < x3 < x4 < x2 with x1 + x2 = x3 + x4 such that w is the chord cap of (x1, x2, x4, d), and the two pairs {x1, x2} and {x3, x4} are {p, q} and {r, s}, in one of the two orders. If p, q, r, s are columns and d, d-1, d+1 are rows, then al(p) != al(q), al(r) != al(s), and the line through al(p), al(q) is parallel to the line through al(r), al(s).
  Reader verdict: FAITHFUL
* lemma_b : Assume Setting. Let s be a real number that is not an integer, with s and s+1 columns. Let j_0, j_1, j_2 be three different integers, all smaller than s, and d_i real numbers and w_i caps in C1 such that w_i is a chord cap for the pairs {j_i - 1, s + 1} and {j_i, s} in the row d_i. Assume that j_i and j_i - 1 are columns and that d_i, d_i - 1, d_i + 1 are rows for each i. Then there is a real number s' with al(s) = (s', s'^2) and al(s+1) = (s'+1, (s'+1)^2). (The proof does not use that s is not an integer or that j_i < s.)
  Reader verdict: FAITHFUL
* lemma_c : Assume Setting. Let c be a column and let y, y1, y2, e, e1, e2 be columns with al-values (v, v^2), (v1, v1^2), (v2, v2^2), (u, u^2), (u1, u1^2), (u2, u2^2) in this order. Assume y != e, c + y = y1 + y2 and c + e = e1 + e2. Assume that C1 has a chord cap for the pairs {c, y} and {y1, y2} in the row d and a chord cap for the pairs {c, e} and {e1, e2} in the row d', and that d, d-1, d+1, d', d'-1, d'+1 are rows. Assume v1 + v2 - v = u1 + u2 - u. Then al(c) = (t, t^2) with t = v1 + v2 - v.
  Reader verdict: FAITHFUL
* lemma_d : Assume Setting. Let p > 2 be a real number, and assume: -1 is a column; p^2/2 + 1 is a column with al-value (r'+1, (r'+1)^2); p + 1 is a column with al-value (p'+1, (p'+1)^2); 1 - p is a column with al-value (1-p', (1-p')^2); the square cap of (p, d) is in C1; and d + i is a row for each integer i with -7 <= i <= 7. Then r' = p'^2/2.
  Reader verdict: FAITHFUL
-/

namespace PT4.PapLay

open PT4.Arith (Ell pt aff nn mm col)

/-- the points alpha_x and the caps of (A4), for the columns x 0 < .. < x (n-1) and the rows z 0, .., z (m-1) -/
structure Setting (n m : ℕ) (x z : ℕ → ℝ) (C₁ : Finset Ell) (α : ℝ → ℝ × ℝ) : Prop where
  three : 3 ≤ n
  mono : ∀ a b, a < b → b < n → x a < x b
  polygon : ConvexPolygon n (fun t => α (x t))
  integer : ∀ t < n, ∀ k : ℤ, x t = k → α k = ((k : ℝ), (k : ℝ) ^ 2)
  fits : ∀ w ∈ C₁, Fits n m x z α w

/-- y is a column (a row) -/
def IsCol (n : ℕ) (x : ℕ → ℝ) (y : ℝ) : Prop := ∃ t < n, x t = y

/-- the column y is good with the value v -/
def Good (n : ℕ) (x : ℕ → ℝ) (α : ℝ → ℝ × ℝ) (y v : ℝ) : Prop := IsCol n x y ∧ α y = (v, v ^ 2)

variable {n m : ℕ} {x z : ℕ → ℝ} {C₁ : Finset Ell} {α : ℝ → ℝ × ℝ}

/-- different columns have different points -/
theorem Setting.ne (S : Setting n m x z C₁ α) {y y' : ℝ} (h : IsCol n x y) (h' : IsCol n x y') (d : y ≠ y') : α y ≠ α y' := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨t', ht', rfl⟩ := h'
  intro e
  exact d (by rw [S.polygon.inj S.three ht ht' e])

/-- an integer column k is good with the value k -/
theorem Setting.int (S : Setting n m x z C₁ α) {k : ℤ} (h : IsCol n x k) : Good n x α k k := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨⟨t, ht, e⟩, S.integer t ht k e⟩

/-- different good columns have different values -/
theorem Setting.val_ne (S : Setting n m x z C₁ α) {y y' v v' : ℝ} (h : Good n x α y v) (h' : Good n x α y' v') (d : y ≠ y') : v ≠ v' := by
  rintro rfl
  exact S.ne h.1 h'.1 d (h.2.trans h'.2.symm)

/-- the rim of the chord cap contains (x1,d), (x2,d), (x3,d+-1), (x4,d+-1), and its hole contains (x3,d) -/
theorem chord_rim {x₁ x₂ x₃ x₄ : ℝ} (h1 : x₁ < x₃) (h2 : x₃ < x₄) (h3 : x₄ < x₂) (e : x₁ + x₂ = x₃ + x₄) (d : ℝ) :
    (chordCap x₁ x₂ x₄ d).F x₁ d = 0 ∧ (chordCap x₁ x₂ x₄ d).F x₂ d = 0 ∧
    (∀ s, s = d - 1 ∨ s = d + 1 → (chordCap x₁ x₂ x₄ d).F x₃ s = 0 ∧ (chordCap x₁ x₂ x₄ d).F x₄ s = 0) ∧ (chordCap x₁ x₂ x₄ d).F x₃ d < 0 := by
  have e3 : x₃ = x₁ + x₂ - x₄ := by linarith
  subst e3
  refine ⟨by rw [chordCap_F]; ring, by rw [chordCap_F]; ring, ?_, ?_⟩
  · rintro s (rfl | rfl) <;> constructor <;> rw [chordCap_F] <;> ring
  · rw [chordCap_F]; nlinarith

/-- the parallel lines, for the nested pairs {x1, x2}, {x3, x4} -/
theorem chord_par (S : Setting n m x z C₁ α) {x₁ x₂ x₃ x₄ d : ℝ} (h1 : x₁ < x₃) (h2 : x₃ < x₄) (h3 : x₄ < x₂) (e : x₁ + x₂ = x₃ + x₄)
    (hw : chordCap x₁ x₂ x₄ d ∈ C₁) (c1 : IsCol n x x₁) (c2 : IsCol n x x₂) (c3 : IsCol n x x₃) (c4 : IsCol n x x₄)
    (r0 : IsCol m z d) (r1 : IsCol m z (d - 1)) (r2 : IsCol m z (d + 1)) : Par (α x₁) (α x₂) (α x₃) (α x₄) := by
  refine ⟨S.ne c1 c2 (by linarith), S.ne c3 c4 (by linarith), ?_⟩
  obtain ⟨f, g, H, t, ht, r, hr, H0⟩ := S.fits _ hw
  obtain ⟨R1, R2, R3, -⟩ := chord_rim h1 h2 h3 e d
  have K : ∀ y s, IsCol n x y → IsCol m z s → (chordCap x₁ x₂ x₄ d).F y s = 0 → aff f (α y) + (g 0 + g 1 * s + g 2 * s ^ 2) = 0 := by
    rintro y s ⟨t, ht, rfl⟩ ⟨r, hr, rfl⟩ h
    exact H t ht r hr h
  have k1 := K _ _ c1 r0 R1
  have k2 := K _ _ c2 r0 R2
  have k3 := K _ _ c3 r1 (R3 _ (Or.inl rfl)).1
  have k3' := K _ _ c3 r2 (R3 _ (Or.inr rfl)).1
  have k4 := K _ _ c4 r1 (R3 _ (Or.inl rfl)).2
  simp only [aff] at k1 k2 k3 k3' k4 H0
  refine PT4.Fld.par_of_form (f1 := f 1) (f2 := f 2) (by linarith) (by linarith) ?_
  by_contra hc
  obtain ⟨z1, z2⟩ : f 1 = 0 ∧ f 2 = 0 := by
    constructor <;> by_contra h' <;> exact hc (by tauto)
  rw [z1, z2] at k1 k3 k3' H0
  have g2 : g 2 = 0 := by linear_combination (1 / 2) * k3 + (1 / 2) * k3' - k1
  have g1 : g 1 = 0 := by rw [g2] at k3 k3'; linear_combination (1 / 2) * k3' - (1 / 2) * k3
  rw [g1, g2] at k1 H0
  apply H0; linear_combination k1

theorem pair_eq {a b c d : ℝ} (h : ({a, b} : Set ℝ) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have := Set.pair_eq_pair_iff.1 h
  exact this

theorem Par.symm {a b c d : ℝ × ℝ} (h : Par a b c d) : Par c d a b := ⟨h.2.1, h.1, by linear_combination -h.2.2⟩
theorem Par.swap {a b c d : ℝ × ℝ} (h : Par a b c d) : Par b a c d := ⟨h.1.symm, h.2.1, by linear_combination -h.2.2⟩

/-- LEMMA 11.1 (a): the chord cap for {p, q}, {r, s} forces that the lines through alpha_p, alpha_q and through alpha_r, alpha_s are parallel -/
theorem lemma_a (S : Setting n m x z C₁ α) {p q r s d : ℝ} {w : Ell} (hc : ChordFor p q r s d w) (hw : w ∈ C₁)
    (c1 : IsCol n x p) (c2 : IsCol n x q) (c3 : IsCol n x r) (c4 : IsCol n x s)
    (r0 : IsCol m z d) (r1 : IsCol m z (d - 1)) (r2 : IsCol m z (d + 1)) : Par (α p) (α q) (α r) (α s) := by
  obtain ⟨x₁, x₂, x₃, x₄, h1, h2, h3, e, rfl, h⟩ := hc
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases pair_eq a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases pair_eq b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact chord_par S h1 h2 h3 e hw c1 c2 c3 c4 r0 r1 r2
  · exact (chord_par S h1 h2 h3 e hw c1 c2 c4 c3 r0 r1 r2).symm.swap.symm
  · exact (chord_par S h1 h2 h3 e hw c2 c1 c3 c4 r0 r1 r2).swap
  · exact (chord_par S h1 h2 h3 e hw c2 c1 c4 c3 r0 r1 r2).swap.symm.swap.symm
  · exact (chord_par S h1 h2 h3 e hw c3 c4 c1 c2 r0 r1 r2).symm
  · exact (chord_par S h1 h2 h3 e hw c3 c4 c2 c1 r0 r1 r2).symm.swap
  · exact (chord_par S h1 h2 h3 e hw c4 c3 c1 c2 r0 r1 r2).swap.symm
  · exact (chord_par S h1 h2 h3 e hw c4 c3 c2 c1 r0 r1 r2).swap.symm.swap

/-- a polynomial of degree at most 2 with three different zeros is 0 -/
theorem three_zeros {A B C i j k : ℝ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h1 : A * i ^ 2 + B * i + C = 0) (h2 : A * j ^ 2 + B * j + C = 0)
    (h3 : A * k ^ 2 + B * k + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have a1 : A * (i + j) + B = 0 := mul_left_cancel₀ (sub_ne_zero.2 hij) (by linear_combination h1 - h2)
  have a2 : A * (i + k) + B = 0 := mul_left_cancel₀ (sub_ne_zero.2 hik) (by linear_combination h1 - h3)
  have a3 : A = 0 := mul_left_cancel₀ (sub_ne_zero.2 hjk) (by linear_combination a1 - a2)
  have a4 : B = 0 := by rw [a3] at a1; linarith
  exact ⟨a3, a4, by rw [a3, a4] at h1; linarith⟩

/-- LEMMA 11.1 (b): new columns s, s+1 with three chord caps for {j-1, s+1}, {j, s} -/
theorem lemma_b (S : Setting n m x z C₁ α) {s : ℝ} (_hs : ∀ k : ℤ, s ≠ k) (c0 : IsCol n x s) (c1 : IsCol n x (s + 1))
    (j : Fin 3 → ℤ) (hj : Function.Injective j) (_js : ∀ i, (j i : ℝ) < s) (w : Fin 3 → Ell) (d : Fin 3 → ℝ)
    (hc : ∀ i, ChordFor (j i - 1) (s + 1) (j i) s (d i) (w i)) (hw : ∀ i, w i ∈ C₁)
    (cj : ∀ i, IsCol n x (j i)) (cj' : ∀ i, IsCol n x (j i - 1))
    (r0 : ∀ i, IsCol m z (d i)) (r1 : ∀ i, IsCol m z (d i - 1)) (r2 : ∀ i, IsCol m z (d i + 1)) :
    ∃ s' : ℝ, Good n x α s s' ∧ Good n x α (s + 1) (s' + 1) := by
  obtain ⟨a, b, hab⟩ : ∃ a b, α s = (a, b) := ⟨_, _, rfl⟩
  obtain ⟨a₁, b₁, hab₁⟩ : ∃ a b, α (s + 1) = (a, b) := ⟨_, _, rfl⟩
  have K : ∀ i, (a₁ - a - 1) * (j i : ℝ) ^ 2 + (2 * a + b + 1 - b₁) * j i + (a * (b₁ - 1) - b * (a₁ + 1)) = 0 := by
    intro i
    have P := (lemma_a S (hc i) (hw i) (cj' i) c1 (cj i) c0 (r0 i) (r1 i) (r2 i)).2.2
    have g1 := (S.int (cj i)).2
    have g2 := (S.int (k := j i - 1) (by push_cast; exact cj' i)).2
    push_cast at g2
    rw [g1, g2, hab, hab₁] at P
    simp only at P
    linear_combination -P
  have ne : ∀ i k : Fin 3, i ≠ k → (j i : ℝ) ≠ j k := fun i k h e => h (hj (by exact_mod_cast e))
  obtain ⟨z1, z2, z3⟩ := three_zeros (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide)) (K 0) (K 1) (K 2)
  have e1 : a₁ = a + 1 := by linarith
  have e2 : b₁ = b + 2 * a + 1 := by linarith
  have e3 : b = a ^ 2 := by rw [e1, e2] at z3; linear_combination (1 / 2 : ℝ) * (-z3)
  refine ⟨a, ⟨c0, by rw [hab, e3]⟩, c1, ?_⟩
  rw [hab₁, e1, e2, e3]; ext <;> simp; ring

/-- LEMMA 11.1 (c): a new column x from two chord caps, with x + y = y1 + y2 and x + y' = y1' + y2' for good columns; t is the common number -/
theorem lemma_c (S : Setting n m x z C₁ α) {c y y₁ y₂ e e₁ e₂ : ℝ} {v v₁ v₂ u u₁ u₂ : ℝ} (cx : IsCol n x c)
    (gy : Good n x α y v) (gy₁ : Good n x α y₁ v₁) (gy₂ : Good n x α y₂ v₂)
    (ge : Good n x α e u) (ge₁ : Good n x α e₁ u₁) (ge₂ : Good n x α e₂ u₂) (hne : y ≠ e)
    (_s1 : c + y = y₁ + y₂) (_s2 : c + e = e₁ + e₂) {w w' : Ell} {d d' : ℝ}
    (hc : ChordFor c y y₁ y₂ d w) (hw : w ∈ C₁) (hc' : ChordFor c e e₁ e₂ d' w') (hw' : w' ∈ C₁)
    (r0 : IsCol m z d) (r1 : IsCol m z (d - 1)) (r2 : IsCol m z (d + 1))
    (r0' : IsCol m z d') (r1' : IsCol m z (d' - 1)) (r2' : IsCol m z (d' + 1))
    (ht : v₁ + v₂ - v = u₁ + u₂ - u) : Good n x α c (v₁ + v₂ - v) := by
  refine ⟨cx, ?_⟩
  have P := lemma_a S hc hw cx gy.1 gy₁.1 gy₂.1 r0 r1 r2
  have Q := lemma_a S hc' hw' cx ge.1 ge₁.1 ge₂.1 r0' r1' r2'
  have n1 : v₁ ≠ v₂ := fun h => P.2.1 (by rw [gy₁.2, gy₂.2, h])
  have n2 : u₁ ≠ u₂ := fun h => Q.2.1 (by rw [ge₁.2, ge₂.2, h])
  have p := P.2.2
  have q := Q.2.2
  rw [gy.2, gy₁.2, gy₂.2] at p
  rw [ge.2, ge₁.2, ge₂.2] at q
  exact PT4.Fld.lemS (X := α c) p q n1 n2 (S.val_ne gy ge hne) rfl ht

/-- the rim of the square cap contains (-1,d+-5), (r+1,d+-5), (p+1,d+-7), (1-p,d+-1), and its hole contains (p+1,d); r = p^2/2 -/
theorem square_rim {p : ℝ} (hp : 2 < p) (d : ℝ) :
    (∀ s, s = d - 5 ∨ s = d + 5 → (squareCap p d).F (-1) s = 0 ∧ (squareCap p d).F (p ^ 2 / 2 + 1) s = 0) ∧
    (∀ s, s = d - 7 ∨ s = d + 7 → (squareCap p d).F (p + 1) s = 0) ∧ (∀ s, s = d - 1 ∨ s = d + 1 → (squareCap p d).F (1 - p) s = 0) ∧
    (squareCap p d).F (p + 1) d < 0 := by
  have h1 : p ≠ 0 := by linarith
  have h2 : p ^ 2 - 4 ≠ 0 := by nlinarith
  have h7 : ∀ s, s = d - 7 ∨ s = d + 7 → (squareCap p d).F (p + 1) s = 0 := by
    rintro s (rfl | rfl) <;> rw [squareCap_F] <;> field_simp <;> ring
  refine ⟨?_, h7, ?_, ?_⟩
  · rintro s (rfl | rfl) <;> constructor <;> rw [squareCap_F] <;> ring
  · rintro s (rfl | rfl) <;> rw [squareCap_F] <;> field_simp <;> ring
  · have := h7 (d + 7) (Or.inr rfl)
    rw [squareCap_F] at this ⊢; linarith

/-- LEMMA 11.1 (d): the square cap for p forces r' = p'^2/2 -/
theorem lemma_d (S : Setting n m x z C₁ α) {p p' r' d : ℝ} (hp : 2 < p) (cm : IsCol n x (-1)) (gr : Good n x α (p ^ 2 / 2 + 1) (r' + 1))
    (gp : Good n x α (p + 1) (p' + 1)) (gm : Good n x α (1 - p) (1 - p')) (hw : squareCap p d ∈ C₁)
    (hr : ∀ i : ℤ, -7 ≤ i → i ≤ 7 → IsCol m z (d + i)) : r' = p' ^ 2 / 2 := by
  have g1 : Good n x α (-1) (-1) := by simpa using S.int (k := -1) (by simpa using cm)
  have hne : r' + 1 ≠ -1 := S.val_ne gr g1 (by nlinarith [sq_nonneg p])
  obtain ⟨f, g, H, t, ht, r, hr', H0⟩ := S.fits _ hw
  obtain ⟨R1, R2, R3, -⟩ := square_rim hp d
  have K : ∀ y s, IsCol n x y → IsCol m z s → (squareCap p d).F y s = 0 → aff f (α y) + (g 0 + g 1 * s + g 2 * s ^ 2) = 0 := by
    rintro y s ⟨t, ht, rfl⟩ ⟨r, hr, rfl⟩ h
    exact H t ht r hr h
  have q5 : IsCol m z (d - 5) := by simpa [sub_eq_add_neg] using hr (-5) (by norm_num) (by norm_num)
  have q5' : IsCol m z (d + 5) := by simpa using hr 5 (by norm_num) (by norm_num)
  have q7 : IsCol m z (d + 7) := by simpa using hr 7 (by norm_num) (by norm_num)
  have q1 : IsCol m z (d + 1) := by simpa using hr 1 (by norm_num) (by norm_num)
  have e1 := K _ _ cm q5 (R1 _ (Or.inl rfl)).1
  have e2 := K _ _ cm q5' (R1 _ (Or.inr rfl)).1
  have e3 := K _ _ gr.1 q5' (R1 _ (Or.inr rfl)).2
  have e4 := K _ _ gp.1 q7 (R2 _ (Or.inr rfl))
  have e5 := K _ _ gm.1 q1 (R3 _ (Or.inr rfl))
  rw [g1.2] at e1 e2; rw [gr.2] at e3; rw [gp.2] at e4; rw [gm.2] at e5
  simp only [aff] at e1 e2 e3 e4 e5 H0
  have hg : g 1 = -2 * d * g 2 := by linear_combination (1 / 10) * (e2 - e1)
  have hf : f 1 = -(f 2) * r' := by
    have : r' + 2 ≠ 0 := fun h => hne (by linarith)
    apply mul_left_cancel₀ this; linear_combination e3 - e2
  have key : f 2 * (r' - p' ^ 2 / 2) = 0 := by
    rw [hg, hf] at e2 e4 e5; linear_combination (-1 / 4) * (e4 + e5 - 2 * e2)
  rcases mul_eq_zero.mp key with h | h
  · exfalso
    have hf1 : f 1 = 0 := by rw [hf, h]; ring
    rw [h, hf1, hg] at e2 e4
    have hg2 : g 2 = 0 := by linear_combination (1 / 24) * (e4 - e2)
    rw [hg2] at e2 hg
    rw [h, hf1, hg, hg2] at H0
    apply H0; linear_combination e2
  · linarith

end PT4.PapLay

#print axioms PT4.PapLay.lemma_a
#print axioms PT4.PapLay.lemma_b
#print axioms PT4.PapLay.lemma_c
#print axioms PT4.PapLay.lemma_d
