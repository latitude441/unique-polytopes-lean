/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the core of Proposition 9.1 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", in the affine normal form.

Objects. There are two families of points of the plane, a_k = (X_k, Y_k) for the columns 0 <= k <= N and b_k = (X'_k, Y'_k) for the rows 0 <= k <= M, k an integer. NC says that a linear form with one value at three different points of a family is 0. A cap with the rim R is a pair of affine functions f, g on the plane with f(a_t) + g(b_r) = 0 for all cells (t, r) in R, such that the linear part of f, the linear part of g and the sum of the two constants are not all 0. The rims are: D(i, j) = {i, i+1} x {j-1, j+1} together with (i-1, j), (i+2, j); X(i, j) = {i-1, i+1} x {j-1, j+1} together with (i-2, j), (i+2, j); D'(i, j) and X'(i, j) are the same with columns and rows exchanged; L1(c, c') = (c, c'+-8), (c+-1, c'+-7), (c+-2, c'+-2); L2(d, c') = (d, c'+-8), (d+-2, c'+-7), (d+-4, c'+-2); L3(c, c') = (c+-8, c'), (c+-7, c'+-1), (c+-2, c'+-2). A rim is a list of cells that must be zeros; nothing is assumed on other cells.

par. Two linear equations with a non-zero solution (v, w) have the determinant 0.

nsame, ncross. By NC two different points of a family are different points of the plane, and three consecutive points are not on a line.

capD, capX, capD', capX'. Take a cap with the rim D(i, j). The cells (i, j+1), (i+1, j+1) show that the linear part of f has the same value at a_i and a_(i+1); the cells (i-1, j), (i+2, j) show the same for a_(i-1) and a_(i+2). If this linear part were 0, then g would have one value at b_(j-1), b_j, b_(j+1); by NC the linear part of g would be 0, and then the sum of the constants too, which is excluded. The other three rims are the same.

one_number. Let d_k = a_k - a_(k-1). By capD some non-zero linear form is 0 at d_(k+1) and at a_(k+2) - a_(k-1), so also at d_k + d_(k+2). So d_k + d_(k+2) = K_k d_(k+1), since d_(k+1) is not 0. By capX some non-zero linear form is 0 at a_(k+1) - a_(k-1) and a_(k+2) - a_(k-2). With the formulas for k and k-1 the determinant of these two vectors is (K_k - K_(k-1)) times the determinant of d_k, d_(k+1), up to the sign, and the latter is not 0. So K_k = K is one number. If K = 0, then a_4 = a_0; if K = -1, then a_3 = a_0; both are excluded.

levels. Let a non-zero linear form y have the same value at a_(c-2) and a_(c+2), and write y_k for its values. The recursion for k = c-1 and k = c gives K (y_(c+1) - y_(c-1)) = 0, so y_(c+1) = y_(c-1). Let Y = y_(c+1) - y_c. If Y = 0, the form has one value at three points, which NC excludes. The recursion for k = c, c+1, c+2 gives y_(c+2) - y_c = (K+2) Y and y_(c+4) - y_c = K^2 (K+2) Y.

quad, parabola. If K = 2, then the third differences of a_k are 0, so a_k = p + k u + k^2 w for all k by induction from k = 0, 1, 2. The vectors u, w are independent since a_0, a_1, a_2 are not on a line.

integer_points. By the lemmas on the caps, one_number holds for the columns with a number K and for the rows with a number K'. The rims L1 and L2 have the same rows. The linear parts of their functions g and g' both have equal values at the rows c'+2 and c'-2, so they are proportional. So the ratio of the differences "row c'+2 minus row c'+8" and "row c'+7 minus row c'+8" is the same for both. By levels these two differences are -(K+2)Y and -Y for L1, and -K^2(K+2)Z and -(K+2)Z for L2, with Y, Z not 0. This gives (K+2)(K-2)(K+1) = 0. K is not -1. If K = -2, then for L2 the rows c'-7, c'+7, c'+8 get one value of g', which NC excludes. So K = 2, and the columns are on a parabola. For L3 the linear part f of the columns has on the parabola the values f(a_(c+k)) - f(a_c) = k^2 s, since the values at c+2 and c-2 are equal. So the rows satisfy g_(c'+1) - g_(c') = (64 - 49) s = 15 s and g_(c'+2) - g_(c') = (64 - 4) s = 60 s. By levels 60 s = (K'+2) 15 s and 15 s is not 0. So K' = 2, and parabola applies to the rows.

The other results of the file.
Caps of the types D, X, D', X' and the three level caps L1, L2, L3 force the integer points of BOTH polygons onto parabolas: a'_k = p + k u + k^2 w (k = 0..N) with u, w independent, and the same for b'_k (k = 0..M). So an affine bijection of each plane maps (k, k^2) to a'_k, resp. b'_k.
A cap is a pair of affine functions f, g, not a pair of constants with sum 0, with f(a'_x) + g(b'_z) = 0 at its rim cells.
(i) In a cap of the table, f and g are not constant: each table row has three different rows and three different columns in the rim; by (0.1) (no three points on a line) a constant f forces a constant g, and then f + g = 0. (ii) D(i,j) makes the chords a'_i a'_(i+1) and a'_(i-1) a'_(i+2) level lines of f, so they are parallel; X(i,j) does the same for a'_(i-1) a'_(i+1) and a'_(i-2) a'_(i+2). Put e_i = a'_(i+1) - a'_i. Then e_(i-1) + e_(i+1) = K_i e_i, and the X caps give K_(i-1) = K_i: one number K. K is not 0 and not -1 (else a'_(i+2) = a'_(i-2), or a'_(i+2) = a'_(i-1)). The same for B' with a number L.
(iii) Levels: if f(a'_(c-2)) = f(a'_(c+2)) and y = f(a'_(c+1)) - f(a'_c), then y /= 0, f(a'_(c+2)) - f(a'_c) = (K+2) y, f(a'_(c+4)) - f(a'_c) = K^2 (K+2) y. L1 and L2 have the rows c'+-2 in common, so their g parts have one level line b'_(c'-2) b'_(c'+2); the quotients (g_2 - g_8)/(g_7 - g_8) of the two caps are K + 2 and K^2, so K + 2 = K^2, (K - 2)(K + 1) = 0, K = 2. (iv) K = 2 gives a'_k = p + k u + k^2 w with u, w independent by (0.1). (v) L3 has the columns c1+-2, c1+-7, c1+-8; on the parabola f(a'_(c1+e)) is x e^2 + y0 (y = 0 from e = +-2), so the quotient of the g values is (64 - 4)/(64 - 49) = 4 = L + 2, L = 2, and (iv) for B'.

Notes on the statements. X, Y : Z -> R are the two coordinates of the points a'_k, and X', Y' those of b'_k. `NC X Y 0 N` is (0.1) for the points 0..N: an affine function that is not constant does not have one value at three of them; `Cap X Y X' Y' R` says: affine f, g (triples (constant, x-coefficient, y-coefficient)), not both constant with f + g = 0, with f(a'_x) + g(b'_z) = 0 at each cell (x, z) of the list R. rimD .. rimL3 are the rim columns of table 4.3, cell for cell. The positivity conditions of the caps are not used. No cited theorem, no table of numbers.

=== STATEMENTS
* par : For real numbers v, w, u1, u2, s1, s2 with v u1 + w u2 = 0 and v s1 + w s2 = 0, and v, w not both 0: u1 s2 - u2 s1 = 0.
  Reader verdict: FAITHFUL
* levels : Let (X_k, Y_k), 0 <= k <= N, be points of the plane such that a linear form with one value at three points with different indices is 0. Let K be a real number different from 0 with a_k - a_(k-1) + a_(k+2) - a_(k+1) = K (a_(k+1) - a_k) for 1 <= k <= N-2, where a_k = (X_k, Y_k). Let c be an integer with 2 <= c <= N-4 and y a non-zero linear form with y(a_(c-2)) = y(a_(c+2)). Put D = y(a_(c+1)) - y(a_c). Then D is not 0, y(a_(c+2)) - y(a_c) = (K+2) D, and y(a_(c+4)) - y(a_c) = K^2 (K+2) D.
  Reader verdict: FAITHFUL
* quad : Let N >= 2 be an integer and a_k = (X_k, Y_k) points of the plane, k an integer, with a_k - a_(k-1) + a_(k+2) - a_(k+1) = 2 (a_(k+1) - a_k) for 1 <= k <= N-2. If a_k = p + k u + k^2 w holds for k = 0, 1, 2 with fixed vectors p, u, w, then it holds for all integers k with 0 <= k <= N.
  Reader verdict: FAITHFUL
* capD : Let the rows b_k, 0 <= k <= M, have the property that a linear form with one value at three points with different indices is 0. Let i, j be integers with 1 <= j <= M-1, and let there be a cap whose rim contains (i, j+1), (i+1, j+1), (i, j-1), (i+1, j-1), (i-1, j), (i+2, j). Then there is a non-zero linear form y with y(a_i) = y(a_(i+1)) and y(a_(i-1)) = y(a_(i+2)). (A cap with the rim R: affine functions f, g with f(a_t) + g(b_r) = 0 for (t, r) in R, and not both linear parts and the sum of the constants are 0. No condition on i or on the columns.)
  Reader verdict: FAITHFUL
* capX : Let the rows b_k, 0 <= k <= M, have the property that a linear form with one value at three points with different indices is 0. Let i, j be integers with 1 <= j <= M-1, and let there be a cap whose rim contains (i-1, j+1), (i+1, j+1), (i-1, j-1), (i+1, j-1), (i-2, j), (i+2, j). Then there is a non-zero linear form y with y(a_(i-1)) = y(a_(i+1)) and y(a_(i-2)) = y(a_(i+2)).
  Reader verdict: FAITHFUL
* capD' : Let the columns a_k, 0 <= k <= N, have the property that a linear form with one value at three points with different indices is 0. Let i, j be integers with 1 <= i <= N-1, and let there be a cap whose rim contains (i+1, j), (i+1, j+1), (i-1, j), (i-1, j+1), (i, j-1), (i, j+2). Then there is a non-zero linear form y with y(b_j) = y(b_(j+1)) and y(b_(j-1)) = y(b_(j+2)).
  Reader verdict: FAITHFUL
* capX' : Let the columns a_k, 0 <= k <= N, have the property that a linear form with one value at three points with different indices is 0. Let i, j be integers with 1 <= i <= N-1, and let there be a cap whose rim contains (i+1, j-1), (i+1, j+1), (i-1, j-1), (i-1, j+1), (i, j-2), (i, j+2). Then there is a non-zero linear form y with y(b_(j-1)) = y(b_(j+1)) and y(b_(j-2)) = y(b_(j+2)).
  Reader verdict: FAITHFUL
* integer_points : Let N, M >= 16 be integers, let a_k (0 <= k <= N) and b_k (0 <= k <= M) be points of the plane, each family with the property that a linear form with one value at three points with different indices is 0. Suppose there is a cap with the rim D(i, j) for each 1 <= i <= N-2 and some 1 <= j <= M-1; with the rim X(i, j) for each 2 <= i <= N-2 and some 1 <= j <= M-1; with the rim D'(i, j) for each 1 <= j <= M-2 and some 1 <= i <= N-1; with the rim X'(i, j) for each 2 <= j <= M-2 and some 1 <= i <= N-1; and one with each of the rims L1(c, c'), L2(d, c'), L3(c1, c1'), where 2 <= c <= N-4, 4 <= d <= N-4, 8 <= c' <= M-8 (the same c' in L1 and L2), 8 <= c1 <= N-8, 2 <= c1' <= M-4. Then there are p, u, w in the plane with det(u, w) not 0 and a_k = p + k u + k^2 w for all 0 <= k <= N, and there are p', u', w' with det(u', w') not 0 and b_k = p' + k u' + k^2 w' for all 0 <= k <= M.
  Reader verdict: FAITHFUL
* NC, Cap, rimD, rimX, rimD', rimX', rimL1, rimL2, rimL3 : Let N, M >= 16, and let a_0, .., a_N and b_0, .., b_M be points of the plane such that no non-constant affine function has one value at three different a (three different b). A cap with the rim R is a pair of affine functions f, g, not constant with sum 0, with f(a_x) + g(b_z) = 0 at each cell (x,z) of the list R. If the caps D(i,.), X(i,.), D'(.,j), X'(.,j) of the table (4.3) are there for all i, j in the ranges, and the three level caps L1, L2, L3, then a_k = p + k u + k^2 w for k = 0, .., N with independent u, w, and b_k has the same form for k = 0, .., M.
* nsame : Two different points of the family are different points of the plane
* ncross : Three consecutive points are not on a line
-/

/-! # Number fields: integer points

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Red.Int

/-! ## 0. Words -/

/-- value of the affine function (u, v, w) at the point (x, y) -/
def af (f : ℝ × ℝ × ℝ) (x y : ℝ) : ℝ := f.1 + f.2.1 * x + f.2.2 * y

/-- (0.1) for the points (X k, Y k), lo ≤ k ≤ hi: a linear function with one value at three different points is 0 -/
def NC (X Y : ℤ → ℝ) (lo hi : ℤ) : Prop :=
  ∀ i j k : ℤ, lo ≤ i → i ≤ hi → lo ≤ j → j ≤ hi → lo ≤ k → k ≤ hi → i ≠ j → j ≠ k → i ≠ k →
    ∀ v w : ℝ, v * X i + w * Y i = v * X j + w * Y j → v * X j + w * Y j = v * X k + w * Y k → v = 0 ∧ w = 0

/-- a cap [f,g] ≠ 0 whose rim contains the cells of R: f(a x) + g(b z) = 0 there -/
def Cap (X Y X' Y' : ℤ → ℝ) (R : List (ℤ × ℤ)) : Prop :=
  ∃ f g : ℝ × ℝ × ℝ, (∀ p ∈ R, af f (X p.1) (Y p.1) + af g (X' p.2) (Y' p.2) = 0) ∧
    ¬ (f.2.1 = 0 ∧ f.2.2 = 0 ∧ g.2.1 = 0 ∧ g.2.2 = 0 ∧ f.1 + g.1 = 0)

def rimD (i j : ℤ) : List (ℤ × ℤ) := [(i, j + 1), (i + 1, j + 1), (i, j - 1), (i + 1, j - 1), (i - 1, j), (i + 2, j)]

def rimX (i j : ℤ) : List (ℤ × ℤ) := [(i - 1, j + 1), (i + 1, j + 1), (i - 1, j - 1), (i + 1, j - 1), (i - 2, j), (i + 2, j)]

def rimD' (i j : ℤ) : List (ℤ × ℤ) := [(i + 1, j), (i + 1, j + 1), (i - 1, j), (i - 1, j + 1), (i, j - 1), (i, j + 2)]

def rimX' (i j : ℤ) : List (ℤ × ℤ) := [(i + 1, j - 1), (i + 1, j + 1), (i - 1, j - 1), (i - 1, j + 1), (i, j - 2), (i, j + 2)]

def rimL1 (c c' : ℤ) : List (ℤ × ℤ) := [(c, c' + 8), (c, c' - 8), (c + 1, c' + 7), (c - 1, c' + 7), (c + 1, c' - 7), (c - 1, c' - 7),
  (c + 2, c' + 2), (c - 2, c' + 2), (c + 2, c' - 2), (c - 2, c' - 2)]

def rimL2 (d c' : ℤ) : List (ℤ × ℤ) := [(d, c' + 8), (d, c' - 8), (d + 2, c' + 7), (d - 2, c' + 7), (d + 2, c' - 7), (d - 2, c' - 7),
  (d + 4, c' + 2), (d - 4, c' + 2), (d + 4, c' - 2), (d - 4, c' - 2)]

def rimL3 (c c' : ℤ) : List (ℤ × ℤ) := [(c + 8, c'), (c - 8, c'), (c + 7, c' + 1), (c + 7, c' - 1), (c - 7, c' + 1), (c - 7, c' - 1),
  (c + 2, c' + 2), (c + 2, c' - 2), (c - 2, c' + 2), (c - 2, c' - 2)]

/-- the points (X k, Y k) are p + k u + k^2 w -/
def Par (X Y : ℤ → ℝ) (px py ux uy wx wy : ℝ) (k : ℤ) : Prop :=
  X k = px + (k : ℝ) * ux + (k : ℝ) ^ 2 * wx ∧ Y k = py + (k : ℝ) * uy + (k : ℝ) ^ 2 * wy

/-- the number of Lemma 4.1 at the place k -/
noncomputable def Kn (X Y : ℤ → ℝ) (k : ℤ) : ℝ :=
  ((X k - X (k - 1)) * (Y (k + 2) - Y (k + 1)) - (Y k - Y (k - 1)) * (X (k + 2) - X (k + 1))) /
    ((X k - X (k - 1)) * (Y (k + 1) - Y k) - (Y k - Y (k - 1)) * (X (k + 1) - X k))

/-! ## 1. Three points -/

theorem par {v w u1 u2 s1 s2 : ℝ} (h1 : v * u1 + w * u2 = 0) (h2 : v * s1 + w * s2 = 0) (h : ¬ (v = 0 ∧ w = 0)) : u1 * s2 - u2 * s1 = 0 := by
  by_contra hc
  apply h
  constructor
  · have : v * (u1 * s2 - u2 * s1) = 0 := by linear_combination s2 * h1 - u2 * h2
    exact (mul_eq_zero.1 this).resolve_right hc
  · have : w * (u1 * s2 - u2 * s1) = 0 := by linear_combination -s1 * h1 + u1 * h2
    exact (mul_eq_zero.1 this).resolve_right hc

section

variable {X Y : ℤ → ℝ} {lo hi : ℤ}

/-- two different points of the family are different points of the plane -/
theorem nsame (h : NC X Y lo hi) {i j k : ℤ} (hi1 : lo ≤ i) (hi2 : i ≤ hi) (hj1 : lo ≤ j) (hj2 : j ≤ hi) (hk1 : lo ≤ k) (hk2 : k ≤ hi)
    (dij : i ≠ j) (djk : j ≠ k) (dik : i ≠ k) : ¬ (X i = X j ∧ Y i = Y j) := by
  rintro ⟨ex, ey⟩
  have s := h i j k hi1 hi2 hj1 hj2 hk1 hk2 dij djk dik (-(Y k - Y i)) (X k - X i) (by rw [ex, ey]) (by rw [← ex, ← ey]; ring)
  have t := h i j k hi1 hi2 hj1 hj2 hk1 hk2 dij djk dik 1 0 (by rw [ex, ey]) (by linarith [s.1, s.2])
  exact one_ne_zero t.1

/-- three consecutive points are not on a line -/
theorem ncross (h : NC X Y lo hi) {k : ℤ} (h1 : lo ≤ k - 1) (h2 : k + 1 ≤ hi) :
    (X k - X (k - 1)) * (Y (k + 1) - Y k) - (Y k - Y (k - 1)) * (X (k + 1) - X k) ≠ 0 := by
  intro e
  have a1 : lo ≤ k := by omega
  have a2 : k ≤ hi := by omega
  have b1 : lo ≤ k + 1 := by omega
  have b2 : k - 1 ≤ hi := by omega
  have d1 : k - 1 ≠ k := by omega
  have d2 : k ≠ k + 1 := by omega
  have d3 : k - 1 ≠ k + 1 := by omega
  have s2 := h (k - 1) k (k + 1) h1 b2 a1 a2 b1 h2 d1 d2 d3 (-(Y (k + 1) - Y k)) (X (k + 1) - X k) (by linear_combination e) (by ring)
  have s1 := h (k - 1) k (k + 1) h1 b2 a1 a2 b1 h2 d1 d2 d3 (-(Y k - Y (k - 1))) (X k - X (k - 1)) (by ring)
    (by linear_combination (Y k - Y (k - 1)) * s2.2 + (X k - X (k - 1)) * s2.1)
  have t := h (k - 1) k (k + 1) h1 b2 a1 a2 b1 h2 d1 d2 d3 1 0 (by linear_combination -s1.2) (by linear_combination -s2.2)
  exact one_ne_zero t.1

/-! ## 2. Lemma 4.1: one number -/

theorem one_number {N : ℤ} (h : NC X Y 0 N) (hN : 4 ≤ N)
    (hD : ∀ i, 1 ≤ i → i ≤ N - 2 → ∃ v w : ℝ, ¬ (v = 0 ∧ w = 0) ∧ v * X i + w * Y i = v * X (i + 1) + w * Y (i + 1) ∧
      v * X (i - 1) + w * Y (i - 1) = v * X (i + 2) + w * Y (i + 2))
    (hX : ∀ i, 2 ≤ i → i ≤ N - 2 → ∃ v w : ℝ, ¬ (v = 0 ∧ w = 0) ∧ v * X (i - 1) + w * Y (i - 1) = v * X (i + 1) + w * Y (i + 1) ∧
      v * X (i - 2) + w * Y (i - 2) = v * X (i + 2) + w * Y (i + 2)) :
    ∃ κ : ℝ, κ ≠ 0 ∧ κ ≠ -1 ∧ ∀ k, 1 ≤ k → k ≤ N - 2 →
      X k - X (k - 1) + (X (k + 2) - X (k + 1)) = κ * (X (k + 1) - X k) ∧ Y k - Y (k - 1) + (Y (k + 2) - Y (k + 1)) = κ * (Y (k + 1) - Y k) := by
  have hK : ∀ k, 1 ≤ k → k ≤ N - 2 → X k - X (k - 1) + (X (k + 2) - X (k + 1)) = Kn X Y k * (X (k + 1) - X k) ∧
      Y k - Y (k - 1) + (Y (k + 2) - Y (k + 1)) = Kn X Y k * (Y (k + 1) - Y k) := by
    intro k h1 h2
    have hC := ncross h (k := k) (by omega) (by omega)
    obtain ⟨v, w, hvw, e1, e2⟩ := hD k h1 h2
    have key := par (u1 := X (k + 1) - X k) (u2 := Y (k + 1) - Y k) (s1 := X (k + 2) - X (k - 1)) (s2 := Y (k + 2) - Y (k - 1))
      (by linear_combination -e1) (by linear_combination -e2) hvw
    constructor
    · rw [Kn, div_mul_eq_mul_div, eq_div_iff hC]
      linear_combination (-(X k - X (k - 1))) * key
    · rw [Kn, div_mul_eq_mul_div, eq_div_iff hC]
      linear_combination (-(Y k - Y (k - 1))) * key
  have step : ∀ k, 2 ≤ k → k ≤ N - 2 → Kn X Y k = Kn X Y (k - 1) := by
    intro k h1 h2
    have hC := ncross h (k := k) (by omega) (by omega)
    obtain ⟨v, w, hvw, e1, e2⟩ := hX k h1 h2
    have key := par (u1 := X (k + 1) - X (k - 1)) (u2 := Y (k + 1) - Y (k - 1)) (s1 := X (k + 2) - X (k - 2)) (s2 := Y (k + 2) - Y (k - 2))
      (by linear_combination -e1) (by linear_combination -e2) hvw
    obtain ⟨rx, ry⟩ := hK k (by omega) h2
    obtain ⟨sx, sy⟩ := hK (k - 1) (by omega) (by omega)
    rw [show k - 1 - 1 = k - 2 by ring, show k - 1 + 2 = k + 1 by ring, show k - 1 + 1 = k by ring] at sx sy
    have : (Kn X Y k - Kn X Y (k - 1)) * ((X k - X (k - 1)) * (Y (k + 1) - Y k) - (Y k - Y (k - 1)) * (X (k + 1) - X k)) = 0 := by
      linear_combination key - (X (k + 1) - X (k - 1)) * (ry + sy) + (Y (k + 1) - Y (k - 1)) * (rx + sx)
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hC)
  have all : ∀ m : ℕ, (m : ℤ) + 1 ≤ N - 2 → Kn X Y ((m : ℤ) + 1) = Kn X Y 1 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      push_cast at hm ⊢
      have e := step ((m : ℤ) + 2) (by omega) (by omega)
      rw [show (m : ℤ) + 2 - 1 = (m : ℤ) + 1 by ring] at e
      rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring, e]
      exact ih (by omega)
  have hrec : ∀ k, 1 ≤ k → k ≤ N - 2 → X k - X (k - 1) + (X (k + 2) - X (k + 1)) = Kn X Y 1 * (X (k + 1) - X k) ∧
      Y k - Y (k - 1) + (Y (k + 2) - Y (k + 1)) = Kn X Y 1 * (Y (k + 1) - Y k) := by
    intro k h1 h2
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    rw [← all m h2]
    exact hK _ h1 h2
  refine ⟨Kn X Y 1, ?_, ?_, hrec⟩
  · intro h0
    obtain ⟨r1x, r1y⟩ := hrec 1 le_rfl (by omega)
    obtain ⟨r2x, r2y⟩ := hrec 2 (by norm_num) (by omega)
    rw [h0] at r1x r1y r2x r2y
    rw [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num] at r1x r1y
    rw [show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num] at r2x r2y
    exact nsame h (i := 0) (j := 4) (k := 1) le_rfl (by omega) (by norm_num) (by omega) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (by norm_num) ⟨by linarith, by linarith⟩
  · intro h0
    obtain ⟨r1x, r1y⟩ := hrec 1 le_rfl (by omega)
    rw [h0] at r1x r1y
    rw [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num] at r1x r1y
    exact nsame h (i := 0) (j := 3) (k := 1) le_rfl (by omega) (by norm_num) (by omega) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (by norm_num) ⟨by linarith, by linarith⟩

/-! ## 3. Lemma 4.2: levels -/

theorem levels {N : ℤ} (h : NC X Y 0 N) {κ : ℝ} (hκ : κ ≠ 0)
    (rec : ∀ k, 1 ≤ k → k ≤ N - 2 → X k - X (k - 1) + (X (k + 2) - X (k + 1)) = κ * (X (k + 1) - X k) ∧
      Y k - Y (k - 1) + (Y (k + 2) - Y (k + 1)) = κ * (Y (k + 1) - Y k))
    {c : ℤ} (hc1 : 2 ≤ c) (hc2 : c ≤ N - 4) {v w : ℝ} (hvw : ¬ (v = 0 ∧ w = 0))
    (hl : v * X (c - 2) + w * Y (c - 2) = v * X (c + 2) + w * Y (c + 2)) :
    (v * X (c + 1) + w * Y (c + 1)) - (v * X c + w * Y c) ≠ 0 ∧
    (v * X (c + 2) + w * Y (c + 2)) - (v * X c + w * Y c) = (κ + 2) * ((v * X (c + 1) + w * Y (c + 1)) - (v * X c + w * Y c)) ∧
    (v * X (c + 4) + w * Y (c + 4)) - (v * X c + w * Y c) = κ ^ 2 * (κ + 2) * ((v * X (c + 1) + w * Y (c + 1)) - (v * X c + w * Y c)) := by
  have S : ∀ k, 1 ≤ k → k ≤ N - 2 → (v * X k + w * Y k) - (v * X (k - 1) + w * Y (k - 1)) +
      ((v * X (k + 2) + w * Y (k + 2)) - (v * X (k + 1) + w * Y (k + 1))) = κ * ((v * X (k + 1) + w * Y (k + 1)) - (v * X k + w * Y k)) := by
    intro k h1 h2
    obtain ⟨r1, r2⟩ := rec k h1 h2
    linear_combination v * r1 + w * r2
  have sm := S (c - 1) (by omega) (by omega)
  have s0 := S c (by omega) (by omega)
  have s1 := S (c + 1) (by omega) (by omega)
  have s2 := S (c + 2) (by omega) (by omega)
  rw [show c - 1 - 1 = c - 2 by ring, show c - 1 + 2 = c + 1 by ring, show c - 1 + 1 = c by ring] at sm
  rw [show c + 1 - 1 = c by ring, show c + 1 + 2 = c + 3 by ring, show c + 1 + 1 = c + 2 by ring] at s1
  rw [show c + 2 - 1 = c + 1 by ring, show c + 2 + 2 = c + 4 by ring, show c + 2 + 1 = c + 3 by ring] at s2
  have e0 : κ * ((v * X (c + 1) + w * Y (c + 1)) - (v * X (c - 1) + w * Y (c - 1))) = 0 := by
    linear_combination -sm - s0 - hl
  have e1 : v * X (c + 1) + w * Y (c + 1) = v * X (c - 1) + w * Y (c - 1) := by
    have := (mul_eq_zero.1 e0).resolve_left hκ
    linarith
  refine ⟨fun y0 => hvw (h (c - 1) c (c + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) v w
    (by linarith) (by linarith)), by linear_combination s0 - e1, by linear_combination s2 + (1 + κ) * s1 + κ * (1 + κ) * (s0 - e1)⟩

/-! ## 4. The parabola -/

theorem quad {N : ℤ} (hN : 2 ≤ N)
    (rec : ∀ k, 1 ≤ k → k ≤ N - 2 → X k - X (k - 1) + (X (k + 2) - X (k + 1)) = 2 * (X (k + 1) - X k) ∧
      Y k - Y (k - 1) + (Y (k + 2) - Y (k + 1)) = 2 * (Y (k + 1) - Y k))
    (px py ux uy wx wy : ℝ) (h0 : Par X Y px py ux uy wx wy 0) (h1 : Par X Y px py ux uy wx wy 1) (h2 : Par X Y px py ux uy wx wy 2) :
    ∀ k : ℤ, 0 ≤ k → k ≤ N → Par X Y px py ux uy wx wy k := by
  have base : ∀ m : ℕ, (m : ℤ) + 2 ≤ N → Par X Y px py ux uy wx wy m ∧ Par X Y px py ux uy wx wy ((m : ℤ) + 1) ∧
      Par X Y px py ux uy wx wy ((m : ℤ) + 2) := by
    intro m
    induction m with
    | zero => intro _; norm_num; exact ⟨h0, h1, h2⟩
    | succ m ih =>
      intro hm
      have hm' : (m : ℤ) + 3 ≤ N := by omega
      obtain ⟨p0, p1, p2⟩ := ih (by omega)
      obtain ⟨r1, r2⟩ := rec ((m : ℤ) + 1) (by omega) (by omega)
      rw [show (m : ℤ) + 1 - 1 = m by ring, show (m : ℤ) + 1 + 2 = m + 3 by ring, show (m : ℤ) + 1 + 1 = m + 2 by ring] at r1 r2
      have p3 : Par X Y px py ux uy wx wy ((m : ℤ) + 3) := by
        simp only [Par] at p0 p1 p2 ⊢
        push_cast at p0 p1 p2 ⊢
        constructor
        · linear_combination r1 + 3 * p2.1 - 3 * p1.1 + p0.1
        · linear_combination r2 + 3 * p2.2 - 3 * p1.2 + p0.2
      have q1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      have q2 : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; ring
      have q3 : ((m + 1 : ℕ) : ℤ) + 2 = (m : ℤ) + 3 := by push_cast; ring
      rw [q2, q3, q1]
      exact ⟨p1, p2, p3⟩
  intro k hk0 hkN
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
  by_cases hm : (m : ℤ) + 2 ≤ N
  · exact (base m hm).1
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = N - 2 := ⟨(N - 2).toNat, by omega⟩
    have b := base q (by omega)
    rcases (show (m : ℤ) = q + 1 ∨ (m : ℤ) = q + 2 by omega) with e | e
    · rw [e]; exact b.2.1
    · rw [e]; exact b.2.2

theorem parabola {N : ℤ} (h : NC X Y 0 N) (hN : 4 ≤ N)
    (rec : ∀ k, 1 ≤ k → k ≤ N - 2 → X k - X (k - 1) + (X (k + 2) - X (k + 1)) = 2 * (X (k + 1) - X k) ∧
      Y k - Y (k - 1) + (Y (k + 2) - Y (k + 1)) = 2 * (Y (k + 1) - Y k)) :
    ∃ px py ux uy wx wy : ℝ, ux * wy - uy * wx ≠ 0 ∧ ∀ k : ℤ, 0 ≤ k → k ≤ N →
      X k = px + (k : ℝ) * ux + (k : ℝ) ^ 2 * wx ∧ Y k = py + (k : ℝ) * uy + (k : ℝ) ^ 2 * wy := by
  refine ⟨X 0, Y 0, X 1 - X 0 - (X 2 - 2 * X 1 + X 0) / 2, Y 1 - Y 0 - (Y 2 - 2 * Y 1 + Y 0) / 2, (X 2 - 2 * X 1 + X 0) / 2,
    (Y 2 - 2 * Y 1 + Y 0) / 2, ?_, ?_⟩
  · have hc := ncross h (k := 1) (by norm_num) (by omega)
    rw [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num] at hc
    intro e
    apply hc
    linear_combination 2 * e
  · intro k hk0 hkN
    exact quad (by omega) rec _ _ _ _ _ _ (by simp [Par]) (by simp only [Par]; push_cast; constructor <;> ring)
      (by simp only [Par]; push_cast; constructor <;> ring) k hk0 hkN

end

section caps

variable {X Y X' Y' : ℤ → ℝ}

theorem capD {M : ℤ} (hb : NC X' Y' 0 M) {i j : ℤ} (hj1 : 1 ≤ j) (hj2 : j ≤ M - 1) (hc : Cap X Y X' Y' (rimD i j)) :
    ∃ v w : ℝ, ¬ (v = 0 ∧ w = 0) ∧ v * X i + w * Y i = v * X (i + 1) + w * Y (i + 1) ∧
      v * X (i - 1) + w * Y (i - 1) = v * X (i + 2) + w * Y (i + 2) := by
  obtain ⟨f, g, hr, hne⟩ := hc
  have r1 := hr (i, j + 1) (by simp [rimD])
  have r2 := hr (i + 1, j + 1) (by simp [rimD])
  have r3 := hr (i, j - 1) (by simp [rimD])
  have r5 := hr (i - 1, j) (by simp [rimD])
  have r6 := hr (i + 2, j) (by simp [rimD])
  simp only [af] at r1 r2 r3 r5 r6
  refine ⟨f.2.1, f.2.2, fun hf => ?_, by linear_combination r1 - r2, by linear_combination r5 - r6⟩
  obtain ⟨h1, h2⟩ := hf
  rw [h1, h2] at r1 r3 r5
  have := hb (j - 1) j (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g.2.1 g.2.2
    (by linear_combination r3 - r5) (by linear_combination r5 - r1)
  exact hne ⟨h1, h2, this.1, this.2, by rw [this.1, this.2] at r1; linarith⟩

theorem capX {M : ℤ} (hb : NC X' Y' 0 M) {i j : ℤ} (hj1 : 1 ≤ j) (hj2 : j ≤ M - 1) (hc : Cap X Y X' Y' (rimX i j)) :
    ∃ v w : ℝ, ¬ (v = 0 ∧ w = 0) ∧ v * X (i - 1) + w * Y (i - 1) = v * X (i + 1) + w * Y (i + 1) ∧
      v * X (i - 2) + w * Y (i - 2) = v * X (i + 2) + w * Y (i + 2) := by
  obtain ⟨f, g, hr, hne⟩ := hc
  have r1 := hr (i - 1, j + 1) (by simp [rimX])
  have r2 := hr (i + 1, j + 1) (by simp [rimX])
  have r3 := hr (i - 1, j - 1) (by simp [rimX])
  have r5 := hr (i - 2, j) (by simp [rimX])
  have r6 := hr (i + 2, j) (by simp [rimX])
  simp only [af] at r1 r2 r3 r5 r6
  refine ⟨f.2.1, f.2.2, fun hf => ?_, by linear_combination r1 - r2, by linear_combination r5 - r6⟩
  obtain ⟨h1, h2⟩ := hf
  rw [h1, h2] at r1 r3 r5
  have := hb (j - 1) j (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g.2.1 g.2.2
    (by linear_combination r3 - r5) (by linear_combination r5 - r1)
  exact hne ⟨h1, h2, this.1, this.2, by rw [this.1, this.2] at r1; linarith⟩

theorem capD' {N : ℤ} (ha : NC X Y 0 N) {i j : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 1) (hc : Cap X Y X' Y' (rimD' i j)) :
    ∃ v w : ℝ, ¬ (v = 0 ∧ w = 0) ∧ v * X' j + w * Y' j = v * X' (j + 1) + w * Y' (j + 1) ∧
      v * X' (j - 1) + w * Y' (j - 1) = v * X' (j + 2) + w * Y' (j + 2) := by
  obtain ⟨f, g, hr, hne⟩ := hc
  have r1 := hr (i + 1, j) (by simp [rimD'])
  have r2 := hr (i + 1, j + 1) (by simp [rimD'])
  have r3 := hr (i - 1, j) (by simp [rimD'])
  have r5 := hr (i, j - 1) (by simp [rimD'])
  have r6 := hr (i, j + 2) (by simp [rimD'])
  simp only [af] at r1 r2 r3 r5 r6
  refine ⟨g.2.1, g.2.2, fun hg => ?_, by linear_combination r1 - r2, by linear_combination r5 - r6⟩
  obtain ⟨h1, h2⟩ := hg
  rw [h1, h2] at r1 r3 r5
  have := ha (i - 1) i (i + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f.2.1 f.2.2
    (by linear_combination r3 - r5) (by linear_combination r5 - r1)
  exact hne ⟨this.1, this.2, h1, h2, by rw [this.1, this.2] at r1; linarith⟩

theorem capX' {N : ℤ} (ha : NC X Y 0 N) {i j : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 1) (hc : Cap X Y X' Y' (rimX' i j)) :
    ∃ v w : ℝ, ¬ (v = 0 ∧ w = 0) ∧ v * X' (j - 1) + w * Y' (j - 1) = v * X' (j + 1) + w * Y' (j + 1) ∧
      v * X' (j - 2) + w * Y' (j - 2) = v * X' (j + 2) + w * Y' (j + 2) := by
  obtain ⟨f, g, hr, hne⟩ := hc
  have r1 := hr (i + 1, j - 1) (by simp [rimX'])
  have r2 := hr (i + 1, j + 1) (by simp [rimX'])
  have r3 := hr (i - 1, j - 1) (by simp [rimX'])
  have r5 := hr (i, j - 2) (by simp [rimX'])
  have r6 := hr (i, j + 2) (by simp [rimX'])
  simp only [af] at r1 r2 r3 r5 r6
  refine ⟨g.2.1, g.2.2, fun hg => ?_, by linear_combination r1 - r2, by linear_combination r5 - r6⟩
  obtain ⟨h1, h2⟩ := hg
  rw [h1, h2] at r1 r3 r5
  have := ha (i - 1) i (i + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f.2.1 f.2.2
    (by linear_combination r3 - r5) (by linear_combination r5 - r1)
  exact hne ⟨this.1, this.2, h1, h2, by rw [this.1, this.2] at r1; linarith⟩

/-! ## 6. Theorem 4.4 -/

theorem integer_points {N M : ℤ} (hN : 16 ≤ N) (hM : 16 ≤ M) (ha : NC X Y 0 N) (hb : NC X' Y' 0 M)
    (hD : ∀ i, 1 ≤ i → i ≤ N - 2 → ∃ j, 1 ≤ j ∧ j ≤ M - 1 ∧ Cap X Y X' Y' (rimD i j))
    (hX : ∀ i, 2 ≤ i → i ≤ N - 2 → ∃ j, 1 ≤ j ∧ j ≤ M - 1 ∧ Cap X Y X' Y' (rimX i j))
    (hD' : ∀ j, 1 ≤ j → j ≤ M - 2 → ∃ i, 1 ≤ i ∧ i ≤ N - 1 ∧ Cap X Y X' Y' (rimD' i j))
    (hX' : ∀ j, 2 ≤ j → j ≤ M - 2 → ∃ i, 1 ≤ i ∧ i ≤ N - 1 ∧ Cap X Y X' Y' (rimX' i j))
    {c d c' c1 c1' : ℤ} (hc : 2 ≤ c ∧ c ≤ N - 4) (hd : 4 ≤ d ∧ d ≤ N - 4) (hc' : 8 ≤ c' ∧ c' ≤ M - 8)
    (hc1 : 8 ≤ c1 ∧ c1 ≤ N - 8) (hc1' : 2 ≤ c1' ∧ c1' ≤ M - 4)
    (L1 : Cap X Y X' Y' (rimL1 c c')) (L2 : Cap X Y X' Y' (rimL2 d c')) (L3 : Cap X Y X' Y' (rimL3 c1 c1')) :
    (∃ px py ux uy wx wy : ℝ, ux * wy - uy * wx ≠ 0 ∧ ∀ k : ℤ, 0 ≤ k → k ≤ N →
      X k = px + (k : ℝ) * ux + (k : ℝ) ^ 2 * wx ∧ Y k = py + (k : ℝ) * uy + (k : ℝ) ^ 2 * wy) ∧
    (∃ px py ux uy wx wy : ℝ, ux * wy - uy * wx ≠ 0 ∧ ∀ k : ℤ, 0 ≤ k → k ≤ M →
      X' k = px + (k : ℝ) * ux + (k : ℝ) ^ 2 * wx ∧ Y' k = py + (k : ℝ) * uy + (k : ℝ) ^ 2 * wy) := by
  obtain ⟨κ, k0, k1, recA⟩ := one_number ha (by omega)
    (fun i h1 h2 => by obtain ⟨j, j1, j2, cp⟩ := hD i h1 h2; exact capD hb j1 j2 cp)
    (fun i h1 h2 => by obtain ⟨j, j1, j2, cp⟩ := hX i h1 h2; exact capX hb j1 j2 cp)
  obtain ⟨μ, m0, m1, recB⟩ := one_number hb (by omega)
    (fun j h1 h2 => by obtain ⟨i, i1, i2, cp⟩ := hD' j h1 h2; exact capD' ha i1 i2 cp)
    (fun j h1 h2 => by obtain ⟨i, i1, i2, cp⟩ := hX' j h1 h2; exact capX' ha i1 i2 cp)
  -- the caps L1 and L2 with the same rows: κ = 2
  have hκ : κ = 2 := by
    obtain ⟨f, g, r, ne⟩ := L1
    obtain ⟨f', g', r', ne'⟩ := L2
    have a1 := r (c, c' + 8) (by simp [rimL1])
    have a2 := r (c + 1, c' + 7) (by simp [rimL1])
    have a3 := r (c + 2, c' + 2) (by simp [rimL1])
    have a4 := r (c - 2, c' + 2) (by simp [rimL1])
    have a5 := r (c + 2, c' - 2) (by simp [rimL1])
    have b1 := r' (d, c' + 8) (by simp [rimL2])
    have b2 := r' (d + 2, c' + 7) (by simp [rimL2])
    have b3 := r' (d - 2, c' + 7) (by simp [rimL2])
    have b4 := r' (d + 4, c' + 2) (by simp [rimL2])
    have b5 := r' (d + 4, c' - 2) (by simp [rimL2])
    have b6 := r' (d + 2, c' - 7) (by simp [rimL2])
    simp only [af] at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 b6
    have fne : ¬ (f.2.1 = 0 ∧ f.2.2 = 0) := by
      rintro ⟨h1, h2⟩
      rw [h1, h2] at a1 a2 a3
      have := hb (c' + 8) (c' + 7) (c' + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        g.2.1 g.2.2 (by linear_combination a1 - a2) (by linear_combination a2 - a3)
      exact ne ⟨h1, h2, this.1, this.2, by rw [this.1, this.2] at a1; linarith⟩
    have fne' : ¬ (f'.2.1 = 0 ∧ f'.2.2 = 0) := by
      rintro ⟨h1, h2⟩
      rw [h1, h2] at b1 b2 b4
      have := hb (c' + 8) (c' + 7) (c' + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        g'.2.1 g'.2.2 (by linear_combination b1 - b2) (by linear_combination b2 - b4)
      exact ne' ⟨h1, h2, this.1, this.2, by rw [this.1, this.2] at b1; linarith⟩
    have gne' : ¬ (g'.2.1 = 0 ∧ g'.2.2 = 0) := by
      rintro ⟨h1, h2⟩
      rw [h1, h2] at b1 b2 b4
      have := ha d (d + 2) (d + 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        f'.2.1 f'.2.2 (by linear_combination b1 - b2) (by linear_combination b2 - b4)
      exact ne' ⟨this.1, this.2, h1, h2, by rw [this.1, this.2] at b1; linarith⟩
    obtain ⟨y0, y2, -⟩ := levels ha k0 recA hc.1 hc.2 fne (by linear_combination a4 - a3)
    obtain ⟨z0, z2, z4⟩ := levels ha k0 recA (c := d) (by omega) hd.2 fne' (by linear_combination b3 - b2)
    have lg : (X' (c' + 2) - X' (c' - 2)) * g.2.1 + (Y' (c' + 2) - Y' (c' - 2)) * g.2.2 = 0 := by linear_combination a3 - a5
    have lg' : (X' (c' + 2) - X' (c' - 2)) * g'.2.1 + (Y' (c' + 2) - Y' (c' - 2)) * g'.2.2 = 0 := by linear_combination b4 - b5
    have Δne : ¬ (X' (c' + 2) - X' (c' - 2) = 0 ∧ Y' (c' + 2) - Y' (c' - 2) = 0) := by
      rintro ⟨e1, e2⟩
      exact nsame hb (i := c' + 2) (j := c' - 2) (k := c') (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) ⟨by linarith, by linarith⟩
    have pg := par lg lg' Δne
    have cr : (g'.2.1 * (X' (c' + 2) - X' (c' + 8)) + g'.2.2 * (Y' (c' + 2) - Y' (c' + 8))) *
        (g.2.1 * (X' (c' + 7) - X' (c' + 8)) + g.2.2 * (Y' (c' + 7) - Y' (c' + 8))) =
        (g'.2.1 * (X' (c' + 7) - X' (c' + 8)) + g'.2.2 * (Y' (c' + 7) - Y' (c' + 8))) *
        (g.2.1 * (X' (c' + 2) - X' (c' + 8)) + g.2.2 * (Y' (c' + 2) - Y' (c' + 8))) := by
      linear_combination (-((X' (c' + 2) - X' (c' + 8)) * (Y' (c' + 7) - Y' (c' + 8)) - (Y' (c' + 2) - Y' (c' + 8)) * (X' (c' + 7) - X' (c' + 8)))) * pg
    have eG2 : g.2.1 * (X' (c' + 2) - X' (c' + 8)) + g.2.2 * (Y' (c' + 2) - Y' (c' + 8)) =
        -((κ + 2) * ((f.2.1 * X (c + 1) + f.2.2 * Y (c + 1)) - (f.2.1 * X c + f.2.2 * Y c))) := by linear_combination a3 - a1 - y2
    have eG7 : g.2.1 * (X' (c' + 7) - X' (c' + 8)) + g.2.2 * (Y' (c' + 7) - Y' (c' + 8)) =
        -((f.2.1 * X (c + 1) + f.2.2 * Y (c + 1)) - (f.2.1 * X c + f.2.2 * Y c)) := by linear_combination a2 - a1
    have eH2 : g'.2.1 * (X' (c' + 2) - X' (c' + 8)) + g'.2.2 * (Y' (c' + 2) - Y' (c' + 8)) =
        -(κ ^ 2 * (κ + 2) * ((f'.2.1 * X (d + 1) + f'.2.2 * Y (d + 1)) - (f'.2.1 * X d + f'.2.2 * Y d))) := by linear_combination b4 - b1 - z4
    have eH7 : g'.2.1 * (X' (c' + 7) - X' (c' + 8)) + g'.2.2 * (Y' (c' + 7) - Y' (c' + 8)) =
        -((κ + 2) * ((f'.2.1 * X (d + 1) + f'.2.2 * Y (d + 1)) - (f'.2.1 * X d + f'.2.2 * Y d))) := by linear_combination b2 - b1 - z2
    rw [eG2, eG7, eH2, eH7] at cr
    have key : (κ + 2) * (((f'.2.1 * X (d + 1) + f'.2.2 * Y (d + 1)) - (f'.2.1 * X d + f'.2.2 * Y d)) *
        ((f.2.1 * X (c + 1) + f.2.2 * Y (c + 1)) - (f.2.1 * X c + f.2.2 * Y c))) * ((κ - 2) * (κ + 1)) = 0 := by
      linear_combination cr
    have k2 : κ + 2 ≠ 0 := by
      intro e
      have := hb (c' - 7) (c' + 7) (c' + 8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        g'.2.1 g'.2.2 (by linear_combination b6 - b2)
        (by linear_combination b2 - b1 - z2 - ((f'.2.1 * X (d + 1) + f'.2.2 * Y (d + 1)) - (f'.2.1 * X d + f'.2.2 * Y d)) * e)
      exact gne' this
    have h1 := (mul_eq_zero.1 key).resolve_left (mul_ne_zero k2 (mul_ne_zero z0 y0))
    have h3 : κ + 1 ≠ 0 := fun e => k1 (by linarith)
    have := (mul_eq_zero.1 h1).resolve_right h3
    linarith
  obtain ⟨px, py, ux, uy, wx, wy, hcr, hpar⟩ := parabola ha (by omega) (fun k h1 h2 => by
    have := recA k h1 h2; rw [hκ] at this; exact this)
  -- the cap L3: μ = 2
  have hμ : μ = 2 := by
    obtain ⟨f, g, r, ne⟩ := L3
    have a1 := r (c1 + 8, c1') (by simp [rimL3])
    have a2 := r (c1 + 7, c1' + 1) (by simp [rimL3])
    have a3 := r (c1 + 2, c1' + 2) (by simp [rimL3])
    have a4 := r (c1 - 2, c1' + 2) (by simp [rimL3])
    have a5 := r (c1 + 2, c1' - 2) (by simp [rimL3])
    simp only [af] at a1 a2 a3 a4 a5
    have gne : ¬ (g.2.1 = 0 ∧ g.2.2 = 0) := by
      rintro ⟨h1, h2⟩
      rw [h1, h2] at a1 a2 a3
      have := ha (c1 + 8) (c1 + 7) (c1 + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        f.2.1 f.2.2 (by linear_combination a1 - a2) (by linear_combination a2 - a3)
      exact ne ⟨this.1, this.2, h1, h2, by rw [this.1, this.2] at a1; linarith⟩
    obtain ⟨yB0, yB2, -⟩ := levels hb m0 recB hc1'.1 hc1'.2 gne (by linear_combination a5 - a3)
    have p8 := hpar (c1 + 8) (by omega) (by omega)
    have p7 := hpar (c1 + 7) (by omega) (by omega)
    have p2 := hpar (c1 + 2) (by omega) (by omega)
    have pm := hpar (c1 - 2) (by omega) (by omega)
    push_cast at p8 p7 p2 pm
    have hb0 : 4 * (f.2.1 * ux + f.2.2 * uy) + 8 * (c1 : ℝ) * (f.2.1 * wx + f.2.2 * wy) = 0 := by
      linear_combination a3 - a4 + f.2.1 * pm.1 - f.2.1 * p2.1 + f.2.2 * pm.2 - f.2.2 * p2.2
    have e60 : g.2.1 * (X' (c1' + 2) - X' c1') + g.2.2 * (Y' (c1' + 2) - Y' c1') = 60 * (f.2.1 * wx + f.2.2 * wy) := by
      linear_combination (a3 - a1) - f.2.1 * (p2.1 - p8.1) - f.2.2 * (p2.2 - p8.2) + (3 / 2 : ℝ) * hb0
    have e15 : g.2.1 * (X' (c1' + 1) - X' c1') + g.2.2 * (Y' (c1' + 1) - Y' c1') = 15 * (f.2.1 * wx + f.2.2 * wy) := by
      linear_combination (a2 - a1) - f.2.1 * (p7.1 - p8.1) - f.2.2 * (p7.2 - p8.2) + (1 / 4 : ℝ) * hb0
    have h1 : 15 * (f.2.1 * wx + f.2.2 * wy) ≠ 0 := by
      intro h0
      apply yB0
      linear_combination e15 + h0
    have h2 : 15 * (f.2.1 * wx + f.2.2 * wy) * (μ - 2) = 0 := by
      linear_combination -yB2 + e60 - (μ + 2) * e15
    have := (mul_eq_zero.1 h2).resolve_left h1
    linarith
  exact ⟨⟨px, py, ux, uy, wx, wy, hcr, hpar⟩, parabola hb (by omega) (fun k h1 h2 => by
    have := recB k h1 h2; rw [hμ] at this; exact this)⟩

end caps

end PT4.Red.Int
