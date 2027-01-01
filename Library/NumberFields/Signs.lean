/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Columns

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

OBJECTS. An ellipse is a function F(x,z) = la (x-c)^2 + mu (z-d)^2 - rho of real x, z. For real x put xi(x) = 2 floor(x) if x is an integer and 2 floor(x)+1 if it is not. So for each integer i: x < i exactly when xi(x) < 2i, and x <= i exactly when xi(x) <= 2i. So an open interval (a,b) with integer ends becomes 2a < xi(x) < 2b, and a closed interval becomes 2a <= xi(x) <= 2b. The five caps are
D(i,j): (x-i)(x-i-1)/2 + (z-j)^2 - 1,
D'(i,j): (x-i)^2 - 1 + (z-j)(z-j-1)/2,
X(i,j): ((x-i)^2-1)/3 + (z-j)^2 - 1,
X'(i,j): (x-i)^2 - 1 + ((z-j)^2-1)/3,
and, for three numbers x0 < y0 < x1, the domino cap of the column y0: C: (s-x0)(s-x1)/((y0-x0)(x1-y0)) + (z-j)(z-j-1)/2.
In all statements z, i, j are integers and x is real.

1. sD. Put a = z-j. Then a^2 is 0, 1, 4 or at least 9.
a = 0: F = (x-i)(x-i-1)/2 - 1 = (x-i+1)(x-i-2)/2. It is < 0 exactly for i-1 < x < i+2 and <= 0 on the closed interval.
a = 1 or -1: F = (x-i)(x-i-1)/2, which is < 0 for i < x < i+1 and <= 0 on the closed interval.
a^2 >= 4: (x-i)(x-i-1)/2 >= -1/8, so F >= 3 - 1/8 > 0.

2. sX. a = 0: F = ((x-i)^2-4)/3, negative for |x-i| < 2. a = 1 or -1: F = ((x-i)^2-1)/3, negative for |x-i| < 1. a^2 >= 4: F >= -1/3+3 > 0. The closed forms follow in the same way.

3. sX'. a = 0: F = (x-i)^2 - 4/3. If F <= 0, then |x-i| < 2, and only this weaker bound is kept. a = 1 or -1: F = (x-i)^2-1. a = 2 or -2: F = (x-i)^2 >= 0, so F is never negative, and F = 0 only for x = i. a^2 >= 9: F >= -1+8/3 > 0.

4. sD'. The number a(a-1) is 0 for a = 0, 1; it is 2 for a = -1, 2; it is at least 6 in all other cases. In the first case F = (x-i)^2-1. In the second case F = (x-i)^2, so F is never negative, and F = 0 only for x = i. In the third case F >= -1+3 > 0.

5. eC_F. The definition of the ellipse C has la = 1/((y0-x0)(x1-y0)), centre (x0+x1)/2 and the constant rho = (x1-x0)^2/(4(y0-x0)(x1-y0)) + 1/8. Because (s-x0)(s-x1) = (s-(x0+x1)/2)^2 - (x1-x0)^2/4 and (z-j)(z-j-1) = (z-j-1/2)^2 - 1/4, the formula follows. The two factors y0-x0 and x1-y0 are not zero.

6. sC. Let f be strictly increasing on 0,...,n-1 and take x0 = f(u-1), y0 = f(u), x1 = f(u+1). At s = f(t) the first summand is -1 for t = u, it is 0 for t = u-1 and t = u+1, and it is positive for t < u-1 and t > u+1. The second summand is >= 0; it is 0 for z = j, j+1, it is 1 for z = j-1, j+2, and it is at least 3 for all other z. So F < 0 is possible only for t = u and z = j, j+1, and F <= 0 only for t = u, j-1 <= z <= j+2, or for t = u-1, u+1 and z = j, j+1.

7. sL. If F(x,z) <= 0, then la (x-i)^2 <= rho < la (a+1/2)^2 and mu (z-j)^2 <= rho < mu (b+1)^2. So |x-i| < a+1/2 and |z-j| < b+1. The first gives i-a-1 < x < i+a+1, that is, 2i-2a-1 <= xi(x) <= 2i+2a+1; the second gives j-b <= z <= j+b, because z is an integer.

=== STATEMENTS
* sD : For real x and integers i, j, z, with F the function of the cap D(i,j) and y = xi(x). If F(x,z) < 0, then z = j and 2i-2 < y < 2i+4, or z = j+1 or j-1 and 2i < y < 2i+2. If F(x,z) <= 0, then the same holds with <= in the place of < in the conditions on y. Only these two implications are stated, not their converses.
  Reader verdict: FAITHFUL
* sX : For real x and integers i, j, z, with F the function of the cap X(i,j) and y = xi(x). If F(x,z) < 0, then z = j and 2i-4 < y < 2i+4, or z = j+1 or j-1 and 2i-2 < y < 2i+2. If F(x,z) <= 0, then the same holds with <= in the conditions on y.
  Reader verdict: FAITHFUL
* sX' : For real x and integers i, j, z, with F the function of the cap X'(i,j) and y = xi(x). If F(x,z) < 0, then z = j and 2i-4 < y < 2i+4, or z = j+1 or j-1 and 2i-2 < y < 2i+2. If F(x,z) <= 0, then z = j and 2i-4 < y < 2i+4, or z = j+1 or j-1 and 2i-2 <= y <= 2i+2, or z = j+2 or j-2 and y = 2i.
  Reader verdict: FAITHFUL
* sD' : For real x and integers i, j, z, with F the function of the cap D'(i,j) and y = xi(x). If F(x,z) < 0, then z = j or j+1, and 2i-2 < y < 2i+2. If F(x,z) <= 0, then z = j or j+1 and 2i-2 <= y <= 2i+2, or z = j-1 or j+2 and y = 2i.
  Reader verdict: FAITHFUL
* eC_F : Let x0 < y0 < x1 be real. Then for all real s, j, z the domino cap of the column y0 with the neighbours x0, x1 has the value (s-x0)(s-x1)/((y0-x0)(x1-y0)) + (z-j)(z-j-1)/2 at (s,z).
  Reader verdict: FAITHFUL
* sC : Let f be a function from the natural numbers to the real numbers with f(a) < f(b) for a < b < n. Let 1 <= u, u+1 < n and t < n, and let j, z be integers. Let F be the domino cap of the column f(u) with the neighbours f(u-1), f(u+1). If F(f(t),z) < 0, then t = u and z = j or j+1. If F(f(t),z) <= 0, then t = u and j-1 <= z <= j+2, or t = u+1 or u-1 and z = j or j+1.
  Reader verdict: FAITHFUL
* sL : Let la > 0, mu > 0 and rho be real, let i, j, a, b be integers with a >= 0, b >= 0, rho < la (a+1/2)^2 and rho < mu (b+1)^2. For real x and integer z: if la (x-i)^2 + mu (z-j)^2 - rho <= 0, then 2i-2a-1 <= xi(x) <= 2i+2a+1 and j-b <= z <= j+b.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

namespace PT4.Arith

/-- D shape with the column i and the row j: F < 0 -/
def hD (i j y z : ℤ) : Prop := (z = j ∧ 2 * i - 2 < y ∧ y < 2 * i + 4) ∨ ((z = j + 1 ∨ z = j - 1) ∧ 2 * i < y ∧ y < 2 * i + 2)

def nD (i j y z : ℤ) : Prop := (z = j ∧ 2 * i - 2 ≤ y ∧ y ≤ 2 * i + 4) ∨ ((z = j + 1 ∨ z = j - 1) ∧ 2 * i ≤ y ∧ y ≤ 2 * i + 2)

def hD' (i j y z : ℤ) : Prop := (z = j ∨ z = j + 1) ∧ 2 * i - 2 < y ∧ y < 2 * i + 2

def nD' (i j y z : ℤ) : Prop := ((z = j ∨ z = j + 1) ∧ 2 * i - 2 ≤ y ∧ y ≤ 2 * i + 2) ∨ ((z = j - 1 ∨ z = j + 2) ∧ y = 2 * i)

def hX (i j y z : ℤ) : Prop := (z = j ∧ 2 * i - 4 < y ∧ y < 2 * i + 4) ∨ ((z = j + 1 ∨ z = j - 1) ∧ 2 * i - 2 < y ∧ y < 2 * i + 2)

def nX (i j y z : ℤ) : Prop := (z = j ∧ 2 * i - 4 ≤ y ∧ y ≤ 2 * i + 4) ∨ ((z = j + 1 ∨ z = j - 1) ∧ 2 * i - 2 ≤ y ∧ y ≤ 2 * i + 2)

def hX' (i j y z : ℤ) : Prop := (z = j ∧ 2 * i - 4 < y ∧ y < 2 * i + 4) ∨ ((z = j + 1 ∨ z = j - 1) ∧ 2 * i - 2 < y ∧ y < 2 * i + 2)

def nX' (i j y z : ℤ) : Prop := (z = j ∧ 2 * i - 4 < y ∧ y < 2 * i + 4) ∨ ((z = j + 1 ∨ z = j - 1) ∧ 2 * i - 2 ≤ y ∧ y ≤ 2 * i + 2) ∨ ((z = j + 2 ∨ z = j - 2) ∧ y = 2 * i)

def hC (u j t z : ℤ) : Prop := t = u ∧ (z = j ∨ z = j + 1)

def nC (u j t z : ℤ) : Prop := (t = u ∧ j - 1 ≤ z ∧ z ≤ j + 2) ∨ ((t = u + 1 ∨ t = u - 1) ∧ (z = j ∨ z = j + 1))

def bx (i j a b y z : ℤ) : Prop := 2 * i - 2 * a - 1 ≤ y ∧ y ≤ 2 * i + 2 * a + 1 ∧ j - b ≤ z ∧ z ≤ j + b

/-- the values of an integer square: 0, 1, or at least 4 -/
theorem zcase (a : ℤ) : a = 0 ∨ (a = 1 ∨ a = -1) ∨ (a = 2 ∨ a = -2) ∨ (9 : ℝ) ≤ (a : ℝ) ^ 2 := by
  by_cases h : -2 ≤ a ∧ a ≤ 2
  · omega
  · right; right; right
    have : (3 : ℤ) ≤ a ∨ a ≤ -3 := by omega
    have h9 : (9 : ℤ) ≤ a ^ 2 := by rcases this with h | h <;> nlinarith
    exact_mod_cast h9

/-- the row part (z-j)(z-j-1): 0, 2, or at least 6 -/
theorem zcase2 (a : ℤ) : (a = 0 ∨ a = 1) ∨ (a = -1 ∨ a = 2) ∨ (6 : ℝ) ≤ (a : ℝ) * (a - 1) := by
  by_cases h : -1 ≤ a ∧ a ≤ 2
  · omega
  · right; right
    have : (3 : ℤ) ≤ a ∨ a ≤ -2 := by omega
    have h9 : (6 : ℤ) ≤ a * (a - 1) := by rcases this with h | h <;> nlinarith
    exact_mod_cast h9

theorem gt_xi {x : ℝ} {i : ℤ} (h : (i : ℝ) < x) : 2 * i < xi x := by
  by_contra h2
  exact absurd ((le_iff_xi x i).2 (not_lt.1 h2)) (not_le.2 h)

theorem ge_xi {x : ℝ} {i : ℤ} (h : (i : ℝ) ≤ x) : 2 * i ≤ xi x := by
  by_contra h2
  exact absurd ((lt_iff_xi x i).2 (not_le.1 h2)) (not_lt.2 h)

/-- open and closed intervals -/
theorem ioo {x : ℝ} (a b : ℤ) (h1 : (a : ℝ) < x) (h2 : x < b) : 2 * a < xi x ∧ xi x < 2 * b := ⟨gt_xi h1, (lt_iff_xi x b).1 h2⟩

theorem icc {x : ℝ} (a b : ℤ) (h1 : (a : ℝ) ≤ x) (h2 : x ≤ b) : 2 * a ≤ xi x ∧ xi x ≤ 2 * b := ⟨ge_xi h1, (le_iff_xi x b).1 h2⟩

theorem sD (x : ℝ) (i j z : ℤ) : ((eD i j).F x z < 0 → hD i j (xi x) z) ∧ ((eD i j).F x z ≤ 0 → nD i j (xi x) z) := by
  have e : (eD i j).F x z = (x - i) * (x - i - 1) / 2 + ((z - j : ℤ) : ℝ) ^ 2 - 1 := by simp only [eD, Ell.F]; push_cast; ring
  rw [e]
  rcases zcase (z - j) with h | h | h | h
  · rw [h]; push_cast
    constructor
    · intro a
      have := ioo (x := x) (i - 1) (i + 2) (by push_cast; nlinarith) (by push_cast; nlinarith)
      left; omega
    · intro a
      have := icc (x := x) (i - 1) (i + 2) (by push_cast; nlinarith) (by push_cast; nlinarith)
      left; omega
  · have h2 : ((z - j : ℤ) : ℝ) ^ 2 = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
    rw [h2]
    constructor
    · intro a
      have := ioo (x := x) i (i + 1) (by nlinarith) (by push_cast; nlinarith)
      right; omega
    · intro a
      have := icc (x := x) i (i + 1) (by nlinarith) (by push_cast; nlinarith)
      right; omega
  · have h2 : ((z - j : ℤ) : ℝ) ^ 2 = 4 := by rcases h with h | h <;> rw [h] <;> norm_num
    rw [h2]
    constructor <;> intro a <;> exfalso <;> nlinarith [sq_nonneg (x - i - 1 / 2)]
  · constructor <;> intro a <;> exfalso <;> nlinarith [sq_nonneg (x - i - 1 / 2)]

theorem sX (x : ℝ) (i j z : ℤ) : ((eX i j).F x z < 0 → hX i j (xi x) z) ∧ ((eX i j).F x z ≤ 0 → nX i j (xi x) z) := by
  have e : (eX i j).F x z = ((x - i) ^ 2 - 1) / 3 + ((z - j : ℤ) : ℝ) ^ 2 - 1 := by simp only [eX, Ell.F]; push_cast; ring
  rw [e]
  rcases zcase (z - j) with h | h | h | h
  · rw [h]; push_cast
    constructor
    · intro a
      have := ioo (x := x) (i - 2) (i + 2) (by push_cast; nlinarith) (by push_cast; nlinarith)
      left; omega
    · intro a
      have := icc (x := x) (i - 2) (i + 2) (by push_cast; nlinarith) (by push_cast; nlinarith)
      left; omega
  · have h2 : ((z - j : ℤ) : ℝ) ^ 2 = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
    rw [h2]
    constructor
    · intro a
      have := ioo (x := x) (i - 1) (i + 1) (by push_cast; nlinarith) (by push_cast; nlinarith)
      right; omega
    · intro a
      have := icc (x := x) (i - 1) (i + 1) (by push_cast; nlinarith) (by push_cast; nlinarith)
      right; omega
  · have h2 : ((z - j : ℤ) : ℝ) ^ 2 = 4 := by rcases h with h | h <;> rw [h] <;> norm_num
    rw [h2]
    constructor <;> intro a <;> exfalso <;> nlinarith [sq_nonneg (x - i)]
  · constructor <;> intro a <;> exfalso <;> nlinarith [sq_nonneg (x - i)]

theorem sX' (x : ℝ) (i j z : ℤ) : ((eX' i j).F x z < 0 → hX' i j (xi x) z) ∧ ((eX' i j).F x z ≤ 0 → nX' i j (xi x) z) := by
  have e : (eX' i j).F x z = (x - i) ^ 2 - 1 + (((z - j : ℤ) : ℝ) ^ 2 - 1) / 3 := by simp only [eX', Ell.F]; push_cast; ring
  rw [e]
  rcases zcase (z - j) with h | h | h | h
  · rw [h]; push_cast
    have key : (x - i) ^ 2 - 1 + ((0 : ℝ) ^ 2 - 1) / 3 ≤ 0 → 2 * (i - 2) < xi x ∧ xi x < 2 * (i + 2) := fun a =>
      ioo (x := x) (i - 2) (i + 2) (by push_cast; nlinarith) (by push_cast; nlinarith)
    constructor
    · intro a; have := key a.le; left; omega
    · intro a; have := key a; left; omega
  · have h2 : ((z - j : ℤ) : ℝ) ^ 2 = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
    rw [h2]
    constructor
    · intro a
      have := ioo (x := x) (i - 1) (i + 1) (by push_cast; nlinarith) (by push_cast; nlinarith)
      right; omega
    · intro a
      have := icc (x := x) (i - 1) (i + 1) (by push_cast; nlinarith) (by push_cast; nlinarith)
      right; left; omega
  · have h2 : ((z - j : ℤ) : ℝ) ^ 2 = 4 := by rcases h with h | h <;> rw [h] <;> norm_num
    rw [h2]
    constructor
    · intro a; exfalso; nlinarith [sq_nonneg (x - i)]
    · intro a
      have h3 : x - i = 0 := by have : (x - i) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
                                exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have h4 : x = (i : ℝ) := by linarith
      right; right; rw [h4, xi_int]; omega
  · constructor <;> intro a <;> exfalso <;> nlinarith [sq_nonneg (x - i)]

theorem sD' (x : ℝ) (i j z : ℤ) : ((eD' i j).F x z < 0 → hD' i j (xi x) z) ∧ ((eD' i j).F x z ≤ 0 → nD' i j (xi x) z) := by
  have e : (eD' i j).F x z = (x - i) ^ 2 - 1 + ((z - j : ℤ) : ℝ) * (((z - j : ℤ) : ℝ) - 1) / 2 := by simp only [eD', Ell.F]; push_cast; ring
  rw [e]
  rcases zcase2 (z - j) with h | h | h
  · have h2 : ((z - j : ℤ) : ℝ) * (((z - j : ℤ) : ℝ) - 1) = 0 := by rcases h with h | h <;> rw [h] <;> norm_num
    rw [h2]
    constructor
    · intro a
      have := ioo (x := x) (i - 1) (i + 1) (by push_cast; nlinarith) (by push_cast; nlinarith)
      unfold hD'; omega
    · intro a
      have := icc (x := x) (i - 1) (i + 1) (by push_cast; nlinarith) (by push_cast; nlinarith)
      left; omega
  · have h2 : ((z - j : ℤ) : ℝ) * (((z - j : ℤ) : ℝ) - 1) = 2 := by rcases h with h | h <;> rw [h] <;> norm_num
    rw [h2]
    constructor
    · intro a; exfalso; nlinarith [sq_nonneg (x - i)]
    · intro a
      have h3 : x - i = 0 := by have : (x - i) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
                                exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have h4 : x = (i : ℝ) := by linarith
      right; rw [h4, xi_int]; omega
  · constructor <;> intro a <;> exfalso <;> nlinarith [sq_nonneg (x - i)]

theorem eC_F {x y x' : ℝ} (h1 : x < y) (h2 : y < x') (s j z : ℝ) :
    (eC x y x' j).F s z = (s - x) * (s - x') / ((y - x) * (x' - y)) + (z - j) * (z - j - 1) / 2 := by
  have a : y - x ≠ 0 := by linarith
  have b : x' - y ≠ 0 := by linarith
  simp only [eC, Ell.F]; field_simp; ring

/-- the domino cap of the column number u -/
theorem sC {f : ℕ → ℝ} {n : ℕ} (hf : ∀ a b, a < b → b < n → f a < f b) {u : ℕ} (hu : 1 ≤ u) (hu' : u + 1 < n) {t : ℕ} (ht : t < n) (j z : ℤ) :
    ((eC (f (u - 1)) (f u) (f (u + 1)) j).F (f t) z < 0 → hC u j t z) ∧ ((eC (f (u - 1)) (f u) (f (u + 1)) j).F (f t) z ≤ 0 → nC u j t z) := by
  have a := hf (u - 1) u (by omega) (by omega)
  have b := hf u (u + 1) (by omega) hu'
  have hp : 0 < (f u - f (u - 1)) * (f (u + 1) - f u) := mul_pos (by linarith) (by linarith)
  have e : (eC (f (u - 1)) (f u) (f (u + 1)) j).F (f t) z =
      (f t - f (u - 1)) * (f t - f (u + 1)) / ((f u - f (u - 1)) * (f (u + 1) - f u)) + ((z - j : ℤ) : ℝ) * (((z - j : ℤ) : ℝ) - 1) / 2 := by
    rw [eC_F a b]; push_cast; ring
  rw [e]
  have r0 : (0 : ℝ) ≤ ((z - j : ℤ) : ℝ) * (((z - j : ℤ) : ℝ) - 1) := by
    rcases zcase2 (z - j) with h | h | h
    · rcases h with h | h <;> rw [h] <;> norm_num
    · rcases h with h | h <;> rw [h] <;> norm_num
    · linarith
  rcases Nat.lt_trichotomy t u with h | h | h
  · rcases Nat.lt_or_eq_of_le (by omega : t ≤ u - 1) with h' | h'
    · have c := hf t (u - 1) h' (by omega)
      have : 0 < (f t - f (u - 1)) * (f t - f (u + 1)) / ((f u - f (u - 1)) * (f (u + 1) - f u)) := div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hp
      constructor <;> intro k <;> exfalso <;> linarith
    · rw [h', sub_self, zero_mul, zero_div]
      constructor
      · intro k; exfalso; linarith
      · intro k
        rcases zcase2 (z - j) with h2 | h2 | h2
        · right; omega
        · exfalso; have : ((z - j : ℤ) : ℝ) * (((z - j : ℤ) : ℝ) - 1) = 2 := by rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num
          linarith
        · exfalso; linarith
  · subst h
    have : (f t - f (t - 1)) * (f t - f (t + 1)) / ((f t - f (t - 1)) * (f (t + 1) - f t)) = -1 := by
      rw [div_eq_iff hp.ne']; ring
    rw [this]
    rcases zcase2 (z - j) with h2 | h2 | h2
    · exact ⟨fun _ => ⟨rfl, by omega⟩, fun _ => Or.inl ⟨rfl, by omega, by omega⟩⟩
    · have : ((z - j : ℤ) : ℝ) * (((z - j : ℤ) : ℝ) - 1) = 2 := by rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num
      rw [this]
      exact ⟨fun k => by norm_num at k, fun _ => Or.inl ⟨rfl, by omega, by omega⟩⟩
    · constructor <;> intro k <;> exfalso <;> linarith
  · rcases Nat.lt_or_eq_of_le (by omega : u + 1 ≤ t) with h' | h'
    · have c := hf (u + 1) t h' ht
      have : 0 < (f t - f (u - 1)) * (f t - f (u + 1)) / ((f u - f (u - 1)) * (f (u + 1) - f u)) := div_pos (mul_pos (by linarith) (by linarith)) hp
      constructor <;> intro k <;> exfalso <;> linarith
    · rw [← h', sub_self, mul_zero, zero_div]
      constructor
      · intro k; exfalso; linarith
      · intro k
        rcases zcase2 (z - j) with h2 | h2 | h2
        · right; push_cast; omega
        · exfalso; have : ((z - j : ℤ) : ℝ) * (((z - j : ℤ) : ℝ) - 1) = 2 := by rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num
          linarith
        · exfalso; linarith

/-- the box of a level cap -/
theorem sL {la mu rho : ℝ} (hl : 0 < la) (hm : 0 < mu) (i j a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ra : rho < la * (a + 1 / 2) ^ 2) (rb : rho < mu * (b + 1) ^ 2) (x : ℝ) (z : ℤ)
    (h : (⟨la, mu, rho, i, j⟩ : Ell).F x z ≤ 0) : bx i j a b (xi x) z := by
  simp only [Ell.F] at h
  have h1 : la * (x - i) ^ 2 < la * (a + 1 / 2) ^ 2 := by nlinarith [mul_nonneg hm.le (sq_nonneg ((z : ℝ) - j))]
  have h2 : mu * (z - j) ^ 2 < mu * (b + 1) ^ 2 := by nlinarith [mul_nonneg hl.le (sq_nonneg (x - i))]
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have h3 := abs_lt_of_sq_lt_sq' (lt_of_mul_lt_mul_left h1 hl.le) (by linarith)
  have h4 := abs_lt_of_sq_lt_sq' (lt_of_mul_lt_mul_left h2 hm.le) (by linarith)
  have h5 := ioo (x := x) (i - a - 1) (i + a + 1) (by push_cast; linarith) (by push_cast; linarith)
  have h6 : j - b - 1 < z := by have : ((j - b - 1 : ℤ) : ℝ) < z := by push_cast; linarith
                                exact_mod_cast this
  have h7 : z < j + b + 1 := by have : (z : ℝ) < ((j + b + 1 : ℤ) : ℝ) := by push_cast; linarith
                                exact_mod_cast this
  unfold bx; omega

end PT4.Arith
