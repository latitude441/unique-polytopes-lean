/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Defs
public import Library.Caps.Kernel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Let k >= 1, n >= 1 and th = 2 pi / n. Sp k is the space of the vectors x = (y, h) with y = (y_0, .., y_(k-1)), y_i in R^2, and h in R. A cell is t = (t_0, .., t_(k-1)) with t_i in Z/n. For a residue t the form dt(t) on R^2 is y -> cos(t th) y(0) + sin(t th) y(1), and the form of a cell is TT_t(y, h) = h - sum_i dt(t_i)(y_i). Let q >= 1 and rho = 100 k q th. For an integer a put
K(a) = 2 (1 - cos(a th)) / rho^2, S(a) = sin(a th) / rho.
The box Bx q c with centre c is the set of the cells t with t_i = c_i + a_i for some integers a_i, |a_i| < 150 k q. Offsets are integers e(l, b, i) for places l, i and a sign b; Small q e says that all |e(l, b, i)| <= q. The 2k cells pc(l, b) have in the place i the residue c_i + po(l, b, i), where po(l, b, i) = e(l, b, i) for i not l, and po(l, b, l) = 100 k q + e(l, b, l) for b = true, -100 k q + e(l, b, l) for b = false.
The numerical hypothesis is 6300 k^2 q <= n. With n th = 2 pi it gives rho k <= 1/10, so rho <= 1/10 (rho_le, rho_le').

Estimates for K and S. S(a)^2 <= K(a), because sin^2 = (1 - cos)(1 + cos) <= 2 (1 - cos) (S_sq); so K >= 0 (K_nonneg). If |a| <= q, then K(a) <= 1/(10000 k^2) and |S(a)| <= 1/(100 k), by 1 - cos x <= x^2/2 and |sin x| <= |x| (small_row). If |a - s 100 k q| <= q with s = 1 or s = -1, then |K(a) - 1| <= 22/(1000 k) and |S(a) - s| <= 12/1000: write a th = X rho with |X - s| <= 1/(100 k), and use the Taylor bounds of cos and sin at the small angle X rho, |X rho| <= 101/1000 (big_row). If |a| >= 150 k q and 2|a| <= n, then K(a) >= 2: the angle |a th| is between (3/2) rho and pi, cos is decreasing there, and 2 (1 - cos((3/2) rho)) >= 2 rho^2 (K_far).

Coordinates at the centre. For x = (y, h) let al_i(x) = (cos(c_i th) y_i(0) + sin(c_i th) y_i(1)) rho^2/2 and be_i(x) = -(cos(c_i th) y_i(1) - sin(c_i th) y_i(0)) rho. The addition theorems give (dt_rot, dt_norm, TT_norm)
TT_(c + a)(x) = sum_i (al_i K(a_i) + be_i S(a_i)) + TT_c(x) for integers a_i.
The rotation by the angle c_i th is invertible, so there is a vector x with any given values of al_i, be_i and TT_c(x) (exists_vec), and x = 0 if all these values are 0 (vec_zero: solve for y_i with sin^2 + cos^2 = 1, then TT_c gives h = 0).

bound. Let A, B be the coefficients of a system of 2k rows (l, b), where in the row (l, b) the place l has A near 1 (error 22/1000) and B near s_b = +1 or -1 (error 12/1000), and each other place has |A|, |B| <= 1/(100 k). Let all rows of (u, v) have absolute value <= d. Let M = max_i (|u_i| + |v_i|), attained at l. In the two rows (l, true), (l, false) the other places add at most k M/(100 k) = M/100, and the errors in the place l add at most 22 M/1000. So |u_l + v_l| and |u_l - v_l| are at most d + 32 M/1000, and M = max of these two numbers. Hence M (1 - 32/1000) <= d, so M <= (104/100) d.

solve. Take A(l, b, i) = K(po(l, b, i)), B(l, b, i) = S(po(l, b, i)). By big_row and small_row the hypotheses of bound hold. With d = 0 the homogeneous system has only the solution 0. So the linear map of the 2k unknowns to the 2k rows is injective, hence bijective, and there is a solution (u, v) for the right side 1. The vector (u - 1, v) has in the row (l, b) the value 1 - sum_i A(l, b, i), of absolute value at most 22/(1000 k) + 1/(10000 k) = 221/(10000 k). By bound |u_i - 1| + |v_i| <= (104/100) 221/(10000 k) <= 1/(40 k).

Signs. Let |u - 1|, |v| <= 1/(40 k), so u >= 39/40 and |v| <= 1/40.
low: u K(a) + v S(a) >= (39/40) S^2 + v S, and the minimum of this in S is at least -(1/(1000 k)).
far: if K(a) >= 2, then |S| <= K, since S^2 <= K and K >= 2 > 1; so u K + v S >= (39/40 - 1/40) K >= 19/10 >= 3/2.
dt_pos: if |a| < 150 k q, then u (2/rho^2) cos(a th) - (v/rho) sin(a th) > 0, because |a th| <= (3/2) rho <= 3/20, so cos >= 9/10 and the second term is small.
near_centre: if |a| <= q, then u K(a) + v S(a) <= 1/(200 k), by small_row.

box_even. Let (u, v) be the solution of solve. By exists_vec let w be the vector with al_i = u_i, be_i = v_i, TT_c(w) = -1. Then TT_(c+a)(w) = sum_i (u_i K(a_i) + v_i S(a_i)) - 1.
(1) At the 2k cells pc(l, b) this is 1 - 1 = 0.
(2) If TT is 0 at a vector x for all 2k cells, put x' = x + TT_c(x) w. Then TT_c(x') = 0 and x' is 0 at the 2k cells. So its coordinates solve the homogeneous system and are 0, and x' = 0 by vec_zero. So x = -TT_c(x) w.
(3) For a cell t in the box dt(t_i)(w_i) is the number in dt_pos, so it is positive.
(4) Height: dt(c_i)(w_i) = 2 u_i/rho^2 > 1 for each i, and k >= 1, so h = -1 + sum_i dt(c_i)(w_i) > 0.
(5) Box: let TT_t(w) <= 0 and let a_i be the representative of t_i - c_i of least absolute value, so 2|a_i| <= n. If |a_i| >= 150 k q for some i, then by K_far and far the place i adds at least 3/2, and by low all other places together add at least -1/1000. So TT_t(w) >= 3/2 - 1/1000 - 1 > 0, a contradiction. So t is in the box.
(6) If |a_i| <= q for all i, then by near_centre TT_(c+a)(w) <= 1/200 - 1 < 0.

=== STATEMENTS
* vec_zero : Let n >= 1, k and q be natural numbers, k >= 1, q >= 1, c a cell in (Z/n)^k, and x = (y, h) in (R^2)^k x R. If al_i(x) = (cos(c_i th) y_i(0) + sin(c_i th) y_i(1)) rho^2/2 = 0 and be_i(x) = -(cos(c_i th) y_i(1) - sin(c_i th) y_i(0)) rho = 0 for all i, and TT_c(x) = h - sum_i dt(c_i)(y_i) = 0, then x = 0. Here th = 2 pi/n and rho = 100 k q th.
  Reader verdict: FAITHFUL
* bound : Let k >= 1, let A, B be real arrays with indices (l, b, i), l and i in {0, .., k-1}, b in {true, false}, and let sg(true) = 1, sg(false) = -1. Suppose |A(l,b,l) - 1| <= 22/1000 and |B(l,b,l) - sg(b)| <= 12/1000 for all l, b, and |A(l,b,i)| <= 1/(100 k), |B(l,b,i)| <= 1/(100 k) for all l, b and all i not equal to l. Let u, v in R^k and d in R with |sum_i (u_i A(l,b,i) + v_i B(l,b,i))| <= d for all l, b. Then |u_i| + |v_i| <= (104/100) d for every i.
  Reader verdict: FAITHFUL
* solve : Let n >= 1, k >= 1, q >= 1 with 6300 k^2 q <= n, and let e be integer offsets with |e(l,b,i)| <= q for all l, b, i. Put po(l,b,i) = e(l,b,i) for i not l, po(l,true,l) = 100 k q + e(l,true,l), po(l,false,l) = -100 k q + e(l,false,l), K(a) = 2(1 - cos(a th))/rho^2 and S(a) = sin(a th)/rho with th = 2 pi/n, rho = 100 k q th. Then (1) if u, v in R^k satisfy sum_i (u_i K(po(l,b,i)) + v_i S(po(l,b,i))) = 0 for all l, b, then all u_i and v_i are 0; and (2) there are u, v in R^k with sum_i (u_i K(po(l,b,i)) + v_i S(po(l,b,i))) = 1 for all l, b, and |u_i - 1| <= 1/(40 k), |v_i| <= 1/(40 k) for all i.
  Reader verdict: FAITHFUL
* low : Let n >= 1, q any natural number, k >= 1, u, v real with |u - 1| <= 1/(40 k) and |v| <= 1/(40 k), and a an integer. Then u K(a) + v S(a) >= -(1/(1000 k)), with K and S as in solve. (For q = 0 the numbers K(a), S(a) are 0 by the convention that division by 0 gives 0.)
  Reader verdict: FAITHFUL
* far : Let n >= 1, q any natural number, k >= 1, u, v real with |u - 1| <= 1/(40 k) and |v| <= 1/(40 k), and a an integer with K(a) >= 2. Then u K(a) + v S(a) >= 3/2.
  Reader verdict: FAITHFUL
* box_even : Let n >= 1, k >= 1, q >= 1 with 6300 k^2 q <= n, c a cell in (Z/n)^k, and e integer offsets with all |e(l,b,i)| <= q. Then there is a vector w = (y, h) in (R^2)^k x R with these properties. (a) TT_c(w) = -1, h > 0, every cell t with TT_t(w) <= 0 lies in the box with centre c (t_i = c_i + a_i with integers |a_i| < 150 k q), and each x with TT_t(x) = 0 for all cells t with TT_t(w) = 0 is a real multiple of w. (b) TT is 0 at w for the 2k cells pc(l,b), whose place i is c_i + e(l,b,i), plus 100 k q (b = true) or minus 100 k q (b = false) if i = l. (c) Each x for which TT is 0 at these 2k cells is a real multiple of w. (d) For every cell t in the box and every i, cos(t_i th) y_i(0) + sin(t_i th) y_i(1) > 0. (e) TT_(c+a)(w) < 0 for all integer vectors a with |a_i| <= q for all i.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap

namespace BoxE

section
variable {n : ℕ} [NeZero n]

/-! ## 1. The numbers K and S -/

noncomputable def rho (n k q : ℕ) : ℝ := 100 * k * q * th n
noncomputable def K (n k q : ℕ) (a : ℤ) : ℝ := 2 * (1 - Real.cos (a * th n)) / rho n k q ^ 2
noncomputable def S (n k q : ℕ) (a : ℤ) : ℝ := Real.sin (a * th n) / rho n k q

theorem rho_pos (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) : 0 < rho n k q := by
  have h1 := Ker.th_pos (n := n)
  have h2 : (0 : ℝ) < q := by exact_mod_cast hq
  have h3 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold rho; positivity
theorem rho_le (k q : ℕ) (hqn : 6300 * k ^ 2 * q ≤ n) : rho n k q * k ≤ 1 / 10 := by
  have h1 := Ker.n_th (n := n)
  have h2 : (6300 : ℝ) * k ^ 2 * q ≤ n := by exact_mod_cast hqn
  have h3 := Ker.th_pos (n := n)
  have h4 : 6300 * k ^ 2 * q * th n ≤ 2 * Real.pi := by rw [← h1]; exact mul_le_mul_of_nonneg_right h2 h3.le
  have h5 := Real.pi_lt_d2
  have h6 : rho n k q * k = 6300 * k ^ 2 * q * th n / 63 := by unfold rho; ring
  rw [h6]; linarith
theorem rho_le' (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (hqn : 6300 * k ^ 2 * q ≤ n) : rho n k q ≤ 1 / 10 := by
  have h1 := rho_le (n := n) k q hqn
  have h2 := rho_pos (n := n) k q hk hq
  have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

omit [NeZero n] in
/-- S^2 <= K for all angles -/
theorem S_sq (k q : ℕ) (a : ℤ) : S n k q a ^ 2 ≤ K n k q a := by
  unfold S K
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h1 := Real.sin_sq_add_cos_sq (a * th n)
  have h2 := Real.cos_le_one (a * th n)
  have h3 := Real.neg_one_le_cos (a * th n)
  nlinarith

theorem K_nonneg (k q : ℕ) (a : ℤ) : 0 ≤ K n k q a := (sq_nonneg _).trans (S_sq k q a)

/-- an entry of another place: K and S are at most (a/R)^2 and |a/R| -/
theorem small_row (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (a : ℤ) (ha : |a| ≤ q) : K n k q a ≤ 1 / (10000 * k ^ 2) ∧ |S n k q a| ≤ 1 / (100 * k) := by
  have hr := rho_pos (n := n) k q hk hq
  have ht := Ker.th_pos (n := n)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ha' : |(a : ℝ)| ≤ q := by exact_mod_cast ha
  have e : rho n k q = 100 * k * (q * th n) := by unfold rho; ring
  have h1 : |(a : ℝ) * th n| ≤ q * th n := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right ha' ht.le
  have h2 := Real.one_sub_sq_div_two_le_cos (x := (a : ℝ) * th n)
  have h4 : ((a : ℝ) * th n) ^ 2 ≤ (q * th n) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  constructor
  · unfold K
    rw [div_le_iff₀ (by positivity), e]
    have : 1 / (10000 * (k : ℝ) ^ 2) * (100 * k * (q * th n)) ^ 2 = (q * th n) ^ 2 := by field_simp; ring
    rw [this]; linarith
  · unfold S
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, e]
    have : 1 / (100 * (k : ℝ)) * (100 * k * (q * th n)) = q * th n := by field_simp
    rw [this]
    exact Real.abs_sin_le_abs.trans h1

/-- the entries of the own place: K is near 1 and S is near sg -/
theorem big_row (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (hqn : 6300 * k ^ 2 * q ≤ n) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) (a : ℤ) (ha : |(a : ℝ) - sg * (100 * k * q)| ≤ q) :
    |K n k q a - 1| ≤ 22 / (1000 * k) ∧ |S n k q a - sg| ≤ 12 / 1000 := by
  have hr := rho_pos (n := n) k q hk hq
  have hr1 := rho_le' (n := n) k q hk hq hqn
  have hrk := rho_le (n := n) k q hqn
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  -- j = 1/k
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j = 1 / k := ⟨_, rfl⟩
  have hj0 : 0 < j := by rw [hj]; positivity
  have hj1 : j ≤ 1 := by rw [hj, div_le_one hk0]; exact hk1
  have hrj : rho n k q ≤ j / 10 := by
    rw [hj, div_div, le_div_iff₀ (by positivity)]; linarith
  have ej : 22 / (1000 * (k : ℝ)) = 22 / 1000 * j := by rw [hj]; field_simp
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (a : ℝ) / (100 * k * q) := ⟨_, rfl⟩
  have e : (a : ℝ) * th n = X * rho n k q := by rw [hX]; unfold rho; field_simp
  have hX1 : |X - sg| ≤ j / 100 := by
    have h1 : X - sg = ((a : ℝ) - sg * (100 * k * q)) / (100 * k * q) := by rw [hX]; field_simp
    have h2 : j / 100 * (100 * k * q) = q := by rw [hj]; field_simp
    rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 100 * k * q), div_le_iff₀ (by positivity), h2]
    exact ha
  obtain ⟨x1, x2⟩ := abs_le.1 hX1
  have hX2 : |X| ≤ 101 / 100 := by rcases hsg with h | h <;> rw [h] at x1 x2 <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  have hXs : |X ^ 2 - 1| ≤ 201 / 10000 * j := by
    have h1 : X ^ 2 - 1 = (X - sg) * (X + sg) := by rcases hsg with h | h <;> rw [h] <;> ring
    have h2 : |X + sg| ≤ 201 / 100 := by
      rcases hsg with h | h <;> rw [h] at x1 x2 ⊢ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [h1, abs_mul]
    calc |X - sg| * |X + sg| ≤ j / 100 * (201 / 100) := mul_le_mul hX1 h2 (abs_nonneg _) (by positivity)
      _ = 201 / 10000 * j := by ring
  obtain ⟨r, hr0⟩ : ∃ r, r = rho n k q := ⟨_, rfl⟩
  have hy : |X * r| ≤ 101 / 1000 := by
    rw [abs_mul, hr0, abs_of_pos hr]
    calc |X| * rho n k q ≤ 101 / 100 * (1 / 10) := mul_le_mul hX2 hr1 hr.le (by norm_num)
      _ = 101 / 1000 := by norm_num
  have y2 : (X * r) ^ 2 ≤ 11 / 1000 := by
    rw [← sq_abs]
    calc |X * r| ^ 2 ≤ (101 / 1000) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
      _ ≤ 11 / 1000 := by norm_num
  have X2 : X ^ 2 ≤ 103 / 100 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hX2 2).trans (by norm_num)
  rw [← hr0] at hr hrj hr1
  -- the fourth power has one factor j more
  have y2j : (X * r) ^ 2 ≤ 11 / 1000 * j := by
    have h1 : r ^ 2 ≤ j / 100 := by
      calc r ^ 2 = r * r := sq r
        _ ≤ j / 10 * (1 / 10) := mul_le_mul hrj hr1 hr.le (by positivity)
        _ = j / 100 := by ring
    calc (X * r) ^ 2 = X ^ 2 * r ^ 2 := by ring
      _ ≤ 103 / 100 * (j / 100) := mul_le_mul X2 h1 (sq_nonneg _) (by norm_num)
      _ ≤ 11 / 1000 * j := by linarith
  have y4 : |X * r| ^ 4 ≤ X ^ 2 * r ^ 2 * (11 / 1000 * j) := by
    have : |X * r| ^ 4 = (X * r) ^ 2 * (X * r) ^ 2 := by rw [← sq_abs (X * r)]; ring
    rw [this, show X ^ 2 * r ^ 2 = (X * r) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left y2j (sq_nonneg _)
  constructor
  · have k1 : |K n k q a - X ^ 2| ≤ 12 / 10000 * j := by
      unfold K
      rw [e, ← hr0]
      have : 2 * (1 - Real.cos (X * r)) / r ^ 2 - X ^ 2 = -2 * (Real.cos (X * r) - (1 - (X * r) ^ 2 / 2)) / r ^ 2 := by field_simp; ring
      rw [this, abs_div, abs_of_pos (by positivity : 0 < r ^ 2), div_le_iff₀ (by positivity), abs_mul]
      have h5 : |Real.cos (X * r) - (1 - (X * r) ^ 2 / 2)| ≤ X ^ 2 * r ^ 2 * (11 / 1000 * j) * (5 / 96) :=
        (Real.cos_bound (hy.trans (by norm_num))).trans (mul_le_mul_of_nonneg_right y4 (by norm_num))
      have h6 : X ^ 2 * r ^ 2 * (11 / 1000 * j) ≤ 103 / 100 * r ^ 2 * (11 / 1000 * j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right X2 (sq_nonneg _)) (by positivity)
      have h7 : |(-2 : ℝ)| = 2 := by norm_num
      have h8 : 0 ≤ r ^ 2 * j := by positivity
      rw [h7]
      nlinarith
    have k2 := abs_le.1 k1
    have k3 := abs_le.1 hXs
    rw [ej]
    exact abs_le.2 ⟨by linarith [k2.1, k3.1], by linarith [k2.2, k3.2]⟩
  · have k1 : |S n k q a - X| ≤ 2 / 1000 := by
      unfold S
      rw [e, ← hr0]
      have : Real.sin (X * r) / r - X = (Real.sin (X * r) - X * r) / r := by field_simp
      rw [this, abs_div, abs_of_pos hr, div_le_iff₀ hr]
      have h5 : |Real.sin (X * r) - X * r| ≤ |X * r| ^ 3 / 6 + |X * r| ^ 5 / 100 := by
        have h6 : Real.sin (X * r) - X * r = (Real.sin (X * r) - (X * r - (X * r) ^ 3 / 6)) + (-((X * r) ^ 3 / 6)) := by ring
        rw [h6]
        refine (abs_add_le _ _).trans ?_
        have h7 : |(-((X * r) ^ 3 / 6))| = |X * r| ^ 3 / 6 := by rw [abs_neg, abs_div, abs_pow]; norm_num
        rw [h7]
        have := Real.sin_bound (x := X * r) (hy.trans (by norm_num))
        linarith
      have h8 : |X * r| ≤ 101 / 100 * r := by rw [abs_mul, abs_of_pos hr]; exact mul_le_mul_of_nonneg_right hX2 hr.le
      have h9 : |X * r| ^ 2 ≤ 11 / 1000 := by rw [sq_abs]; exact y2
      have h10 : |X * r| ^ 3 ≤ 11 / 1000 * (101 / 100 * r) := by
        calc |X * r| ^ 3 = |X * r| ^ 2 * |X * r| := by ring
          _ ≤ 11 / 1000 * (101 / 100 * r) := mul_le_mul h9 h8 (abs_nonneg _) (by norm_num)
      have h11 : |X * r| ^ 5 ≤ 11 / 1000 * (11 / 1000 * (101 / 100 * r)) := by
        calc |X * r| ^ 5 = |X * r| ^ 2 * |X * r| ^ 3 := by ring
          _ ≤ 11 / 1000 * (11 / 1000 * (101 / 100 * r)) := mul_le_mul h9 h10 (by positivity) (by norm_num)
      linarith
    have k2 := abs_le.1 k1
    exact abs_le.2 ⟨by linarith [k2.1], by linarith [k2.2]⟩

/-- far from the centre K is large -/
theorem K_far (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (hqn : 6300 * k ^ 2 * q ≤ n) (a : ℤ) (h1 : 150 * (k : ℤ) * q ≤ |a|) (h2 : 2 * |a| ≤ n) : 2 ≤ K n k q a := by
  have hr := rho_pos (n := n) k q hk hq
  have hr1 := rho_le' (n := n) k q hk hq hqn
  have ht := Ker.th_pos (n := n)
  have hn := Ker.n_th (n := n)
  have e : rho n k q = 100 * k * q * th n := rfl
  have h1' : 150 * (k : ℝ) * q ≤ |(a : ℝ)| := by exact_mod_cast h1
  have h2' : 2 * |(a : ℝ)| ≤ n := by exact_mod_cast h2
  obtain ⟨r, hr0⟩ : ∃ r, r = rho n k q := ⟨_, rfl⟩
  rw [← hr0] at hr hr1 e
  have b1 : 3 / 2 * r ≤ |(a : ℝ) * th n| := by
    rw [abs_mul, abs_of_pos ht, e]
    have := mul_le_mul_of_nonneg_right h1' ht.le
    linarith
  have b2 : |(a : ℝ) * th n| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos ht]
    have := mul_le_mul_of_nonneg_right h2' ht.le
    linarith
  have c1 : Real.cos ((a : ℝ) * th n) ≤ Real.cos (3 / 2 * r) := by
    rw [← Real.cos_abs ((a : ℝ) * th n)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) b2 b1
  have b3 : |3 / 2 * r| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
  have c2 := (abs_le.1 (Real.cos_bound b3)).2
  have r2 : r ^ 2 ≤ 1 / 100 := by nlinarith
  have b4 : |3 / 2 * r| ^ 4 ≤ r ^ 2 / 10 := by
    rw [abs_of_pos (by positivity)]
    have : (3 / 2 * r) ^ 4 = 81 / 16 * (r ^ 2 * r ^ 2) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left r2 (sq_nonneg r)
    linarith [sq_nonneg r]
  unfold K
  rw [← hr0, le_div_iff₀ (by positivity)]
  nlinarith

/-! ## 2. Coordinates of a vector relative to the centre c -/

variable {k : ℕ}

noncomputable def al (c : Ce k n) (q : ℕ) (x : Sp k) (i : Fin k) : ℝ := (Real.cos (ang (c i)) * x.1 i 0 + Real.sin (ang (c i)) * x.1 i 1) * (rho n k q ^ 2 / 2)
noncomputable def be (c : Ce k n) (q : ℕ) (x : Sp k) (i : Fin k) : ℝ := -((Real.cos (ang (c i)) * x.1 i 1 - Real.sin (ang (c i)) * x.1 i 0) * rho n k q)

/-- (4.2): the part of one plane at the cell c + a -/
theorem dt_rot (q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (c : Ce k n) (x : Sp k) (i : Fin k) (a : ℤ) :
    dt (c i + (a : ZMod n)) (x.1 i) = al c q x i * (2 / rho n k q ^ 2) * Real.cos (a * th n) - be c q x i / rho n k q * Real.sin (a * th n) := by
  have hr := (rho_pos (n := n) k q hk hq).ne'
  rw [dt_apply, Ker.cos_add', Ker.sin_add', Real.cos_add, Real.sin_add]
  unfold al be
  field_simp
  ring

theorem dt_norm (q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (c : Ce k n) (x : Sp k) (i : Fin k) (a : ℤ) :
    dt (c i) (x.1 i) - dt (c i + (a : ZMod n)) (x.1 i) = al c q x i * K n k q a + be c q x i * S n k q a := by
  have hr := (rho_pos (n := n) k q hk hq).ne'
  have h0 := dt_rot q hk hq c x i 0
  rw [Int.cast_zero, add_zero, Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero] at h0
  rw [h0, dt_rot q hk hq]
  unfold K S
  field_simp
  ring

theorem TT_norm (q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (c : Ce k n) (x : Sp k) (a : Fin k → ℤ) :
    TT (fun i => c i + (a i : ZMod n)) x = ∑ i, (al c q x i * K n k q (a i) + be c q x i * S n k q (a i)) + TT c x := by
  rw [TT_apply, TT_apply, ← Finset.sum_congr rfl fun i _ => dt_norm q hk hq c x i (a i), Finset.sum_sub_distrib]
  ring

/-- a vector with given coordinates -/
theorem exists_vec (q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (c : Ce k n) (u v : Fin k → ℝ) (ta : ℝ) :
    ∃ x : Sp k, (∀ i, al c q x i = u i) ∧ (∀ i, be c q x i = v i) ∧ TT c x = ta := by
  have hr := (rho_pos (n := n) k q hk hq).ne'
  obtain ⟨r, hr0⟩ : ∃ r, r = rho n k q := ⟨_, rfl⟩
  rw [← hr0] at hr
  obtain ⟨y, hy⟩ : ∃ y : Fin k → Fin 2 → ℝ, ∀ i, y i 0 = 2 * u i / r ^ 2 * Real.cos (ang (c i)) - -v i / r * Real.sin (ang (c i)) ∧
      y i 1 = 2 * u i / r ^ 2 * Real.sin (ang (c i)) + -v i / r * Real.cos (ang (c i)) :=
    ⟨fun i => ![2 * u i / r ^ 2 * Real.cos (ang (c i)) - -v i / r * Real.sin (ang (c i)), 2 * u i / r ^ 2 * Real.sin (ang (c i)) + -v i / r * Real.cos (ang (c i))],
      fun i => ⟨rfl, rfl⟩⟩
  refine ⟨(y, ta + ∑ l, dt (c l) (y l)), fun i => ?_, fun i => ?_, ?_⟩
  · have h1 := Real.sin_sq_add_cos_sq (ang (c i))
    have a1 : 2 * u i / r ^ 2 * (r ^ 2 / 2) = u i := by field_simp
    rw [al, ← hr0]
    show (Real.cos (ang (c i)) * y i 0 + Real.sin (ang (c i)) * y i 1) * (r ^ 2 / 2) = u i
    rw [(hy i).1, (hy i).2]
    linear_combination (2 * u i / r ^ 2 * (r ^ 2 / 2)) * h1 + a1
  · have h1 := Real.sin_sq_add_cos_sq (ang (c i))
    have a1 : -(-v i / r * r) = v i := by field_simp
    rw [be, ← hr0]
    show -((Real.cos (ang (c i)) * y i 1 - Real.sin (ang (c i)) * y i 0) * r) = v i
    rw [(hy i).1, (hy i).2]
    linear_combination (-(-v i / r * r)) * h1 + a1
  · rw [TT_apply]; exact add_sub_cancel_right _ _

/-- a vector with all coordinates 0 is 0 -/
theorem vec_zero (q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (c : Ce k n) (x : Sp k) (h1 : ∀ i, al c q x i = 0) (h2 : ∀ i, be c q x i = 0) (h5 : TT c x = 0) : x = 0 := by
  have hr := (rho_pos (n := n) k q hk hq).ne'
  have hr2 : rho n k q ^ 2 / 2 ≠ 0 := by positivity
  have hx : x.1 = 0 := by
    funext i
    have s1 := Real.sin_sq_add_cos_sq (ang (c i))
    have a1 := (mul_eq_zero.1 (h1 i)).resolve_right hr2
    have a2 := (mul_eq_zero.1 (neg_eq_zero.1 (h2 i))).resolve_right hr
    have b0 : x.1 i 0 = 0 := by linear_combination Real.cos (ang (c i)) * a1 - Real.sin (ang (c i)) * a2 - x.1 i 0 * s1
    have b1 : x.1 i 1 = 0 := by linear_combination Real.sin (ang (c i)) * a1 + Real.cos (ang (c i)) * a2 - x.1 i 1 * s1
    funext e
    fin_cases e
    · exact b0
    · exact b1
  refine Prod.ext hx ?_
  rw [TT_apply, hx] at h5
  simpa using h5

end

/-! ## 3. The system of 2k equations -/

/-- the offsets of the 2k cells -/
def po {k : ℕ} (q : ℕ) (e : Of k) (l : Fin k) (b : Bool) (i : Fin k) : ℤ := (if i = l then (if b then 100 * (k : ℤ) * q else -(100 * (k : ℤ) * q)) else 0) + e l b i
theorem pc_eq {k n : ℕ} (q : ℕ) (c : Ce k n) (e : Of k) (l : Fin k) (b : Bool) : pc q c e l b = fun i => c i + (po q e l b i : ZMod n) := rfl

/-- the near-identity system: bound of the solution by the right side. s1 are the two signs of the rows -/
theorem bound {k : ℕ} (hk : 1 ≤ k) (A B : Fin k → Bool → Fin k → ℝ) (sg : Bool → ℝ) (s1 : sg true = 1) (s0 : sg false = -1)
    (h1 : ∀ l b, |A l b l - 1| ≤ 22 / 1000 ∧ |B l b l - sg b| ≤ 12 / 1000) (h2 : ∀ l b i, i ≠ l → |A l b i| ≤ 1 / (100 * k) ∧ |B l b i| ≤ 1 / (100 * k))
    (u v : Fin k → ℝ) (d : ℝ) (r : ∀ l b, |∑ i, (u i * A l b i + v i * B l b i)| ≤ d) (i : Fin k) : |u i| + |v i| ≤ 104 / 100 * d := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have : Nonempty (Fin k) := ⟨i⟩
  obtain ⟨l, hl⟩ := Finite.exists_max fun i => |u i| + |v i|
  obtain ⟨M, hM⟩ : ∃ M, M = |u l| + |v l| := ⟨_, rfl⟩
  have hl' : ∀ i, |u i| + |v i| ≤ M := fun i => by rw [hM]; exact hl i
  have a0 := abs_nonneg (u l)
  have a1 := abs_nonneg (v l)
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  -- one row of the place l
  have row : ∀ b, |u l + sg b * v l| ≤ d + 32 / 1000 * M := by
    intro b
    have e1 : u l + sg b * v l = ∑ i, (u i * A l b i + v i * B l b i) - ∑ i ∈ Finset.univ.erase l, (u i * A l b i + v i * B l b i) - (u l * (A l b l - 1) + v l * (B l b l - sg b)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]; ring
    have e2 : |∑ i ∈ Finset.univ.erase l, (u i * A l b i + v i * B l b i)| ≤ 1 / 100 * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have e3 : ∀ i ∈ Finset.univ.erase l, |u i * A l b i + v i * B l b i| ≤ M * (1 / (100 * k)) := by
        intro i hi
        obtain ⟨g1, g2⟩ := h2 l b i (Finset.ne_of_mem_erase hi)
        calc |u i * A l b i + v i * B l b i| ≤ |u i| * |A l b i| + |v i| * |B l b i| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ |u i| * (1 / (100 * k)) + |v i| * (1 / (100 * k)) := add_le_add (mul_le_mul_of_nonneg_left g1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left g2 (abs_nonneg _))
          _ = (|u i| + |v i|) * (1 / (100 * k)) := by ring
          _ ≤ M * (1 / (100 * k)) := mul_le_mul_of_nonneg_right (hl' i) (by positivity)
      refine (Finset.sum_le_sum e3).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have e4 : ((Finset.univ.erase l).card : ℝ) ≤ k := by
        have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin k))) (a := l)
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact_mod_cast this
      calc ((Finset.univ.erase l).card : ℝ) * (M * (1 / (100 * k))) ≤ k * (M * (1 / (100 * k))) := mul_le_mul_of_nonneg_right e4 (by positivity)
        _ = 1 / 100 * M := by field_simp
    have e5 : |u l * (A l b l - 1) + v l * (B l b l - sg b)| ≤ 22 / 1000 * M := by
      obtain ⟨g1, g2⟩ := h1 l b
      calc |u l * (A l b l - 1) + v l * (B l b l - sg b)| ≤ |u l| * |A l b l - 1| + |v l| * |B l b l - sg b| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |u l| * (22 / 1000) + |v l| * (22 / 1000) := add_le_add (mul_le_mul_of_nonneg_left g1 a0) (mul_le_mul_of_nonneg_left (g2.trans (by norm_num)) a1)
        _ = 22 / 1000 * M := by rw [hM]; ring
    have r1 := abs_le.1 (r l b)
    have r2 := abs_le.1 e2
    have r3 := abs_le.1 e5
    rw [e1]
    exact abs_le.2 ⟨by linarith [r1.1, r2.2, r3.2], by linarith [r1.2, r2.1, r3.1]⟩
  have t1 := abs_le.1 (row true)
  have t0 := abs_le.1 (row false)
  rw [s1, one_mul] at t1
  rw [s0, neg_one_mul] at t0
  have m1 : M ≤ d + 32 / 1000 * M := by
    have m2 : |u l| + |v l| ≤ d + 32 / 1000 * M := by
      rcases abs_choice (u l) with e1 | e1 <;> rcases abs_choice (v l) with e2 | e2 <;> rw [e1, e2] <;> linarith [t1.1, t1.2, t0.1, t0.2]
    rw [← hM] at m2; exact m2
  have := hl' i
  linarith

/-- the solved system: a solution near (1, 0), and only the solution 0 for the right side 0 -/
theorem solve {n k : ℕ} [NeZero n] (q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (hqn : 6300 * k ^ 2 * q ≤ n) (e : Of k) (he : Small q e) :
    (∀ u v : Fin k → ℝ, (∀ l b, ∑ i, (u i * K n k q (po q e l b i) + v i * S n k q (po q e l b i)) = 0) → ∀ i, u i = 0 ∧ v i = 0) ∧
    ∃ u v : Fin k → ℝ, (∀ l b, ∑ i, (u i * K n k q (po q e l b i) + v i * S n k q (po q e l b i)) = 1) ∧ ∀ i, |u i - 1| ≤ 1 / (40 * k) ∧ |v i| ≤ 1 / (40 * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- the rows of the system
  obtain ⟨A, hA⟩ : ∃ A : Fin k → Bool → Fin k → ℝ, ∀ l b i, A l b i = K n k q (po q e l b i) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin k → Bool → Fin k → ℝ, ∀ l b i, B l b i = S n k q (po q e l b i) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨sg, sg1, sg0⟩ : ∃ sg : Bool → ℝ, sg true = 1 ∧ sg false = -1 := ⟨fun b => if b then 1 else -1, rfl, rfl⟩
  have big : ∀ l b, |A l b l - 1| ≤ 22 / (1000 * k) ∧ |B l b l - sg b| ≤ 12 / 1000 := by
    intro l b
    have h1 : |((e l b l : ℤ) : ℝ)| ≤ q := by exact_mod_cast he l b l
    rw [hA, hB]
    refine big_row k q hk hq hqn (sg b) ?_ _ ?_
    · cases b
      · exact .inr sg0
      · exact .inl sg1
    · have h2 : ((po q e l b l : ℤ) : ℝ) - sg b * (100 * k * q) = ((e l b l : ℤ) : ℝ) := by
        cases b
        · rw [sg0]; simp [po]
        · rw [sg1]; simp [po]
      rw [h2]; exact h1
  have small : ∀ l b i, i ≠ l → A l b i ≤ 1 / (10000 * k ^ 2) ∧ |B l b i| ≤ 1 / (100 * k) := by
    intro l b i hi
    rw [hA, hB]
    refine small_row k q hk hq _ ?_
    have h2 : po q e l b i = e l b i := by simp [po, hi]
    rw [h2]; exact he l b i
  have pos : ∀ l b i, 0 ≤ A l b i := fun l b i => by rw [hA]; exact K_nonneg k q _
  have c1 : 22 / (1000 * (k : ℝ)) ≤ 22 / 1000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have c2 : 1 / (10000 * (k : ℝ) ^ 2) ≤ 1 / (100 * k) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have bd := bound hk A B sg sg1 sg0 (fun l b => ⟨(big l b).1.trans c1, (big l b).2⟩)
    (fun l b i hi => ⟨by rw [abs_of_nonneg (pos l b i)]; exact (small l b i hi).1.trans c2, (small l b i hi).2⟩)
  -- the system as a linear map
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ((Fin k → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] (Fin k × Bool → ℝ), ∀ y p, Φ y p = ∑ i, (y.1 i * A p.1 p.2 i + y.2 i * B p.1 p.2 i) :=
    ⟨{ toFun := fun y p => ∑ i, (y.1 i * A p.1 p.2 i + y.2 i * B p.1 p.2 i)
       map_add' := fun x y => by
        funext p
        show ∑ i, ((x.1 i + y.1 i) * A p.1 p.2 i + (x.2 i + y.2 i) * B p.1 p.2 i) = _ + _
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
       map_smul' := fun c x => by
        funext p
        show ∑ i, (c * x.1 i * A p.1 p.2 i + c * x.2 i * B p.1 p.2 i) = c * _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }, fun _ _ => rfl⟩
  have only_zero : ∀ u v : Fin k → ℝ, (∀ l b, ∑ i, (u i * A l b i + v i * B l b i) = 0) → ∀ i, u i = 0 ∧ v i = 0 := by
    intro u v h i
    have h4 := bd u v 0 (fun l b => by rw [h l b, abs_zero]) i
    have a0 := abs_nonneg (u i)
    have a1 := abs_nonneg (v i)
    exact ⟨abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith)⟩
  have inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h := only_zero y.1 y.2 (fun l b => by rw [← hΦ y (l, b), hy]; rfl)
    exact Prod.ext (funext fun i => (h i).1) (funext fun i => (h i).2)
  have dim : finrank ℝ ((Fin k → ℝ) × (Fin k → ℝ)) = finrank ℝ (Fin k × Bool → ℝ) := by
    rw [finrank_prod, finrank_pi, finrank_pi, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).1 inj (fun _ => 1)
  have hy' : ∀ l b, ∑ i, (y.1 i * A l b i + y.2 i * B l b i) = 1 := fun l b => by rw [← hΦ y (l, b), hy]
  refine ⟨fun u v h => only_zero u v fun l b => by simpa only [hA, hB] using h l b, y.1, y.2, fun l b => by simpa only [hA, hB] using hy' l b, ?_⟩
  -- the solution is near (1, 0)
  have near : ∀ i, |y.1 i - 1| + |y.2 i| ≤ 104 / 100 * (221 / (10000 * k)) := by
    refine bd (fun i => y.1 i - 1) y.2 _ fun l b => ?_
    have e1 : ∑ i, ((y.1 i - 1) * A l b i + y.2 i * B l b i) = 1 - ∑ i, A l b i := by
      rw [show 1 - ∑ i, A l b i = ∑ i, (y.1 i * A l b i + y.2 i * B l b i) - ∑ i, A l b i by rw [hy' l b], ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : 0 ≤ ∑ i ∈ Finset.univ.erase l, A l b i := Finset.sum_nonneg fun i _ => pos l b i
    have e3 : ∑ i ∈ Finset.univ.erase l, A l b i ≤ 1 / (10000 * k) := by
      refine (Finset.sum_le_sum fun i hi => (small l b i (Finset.ne_of_mem_erase hi)).1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have e4 : ((Finset.univ.erase l).card : ℝ) ≤ k := by
        have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin k))) (a := l)
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact_mod_cast this
      calc ((Finset.univ.erase l).card : ℝ) * (1 / (10000 * k ^ 2)) ≤ k * (1 / (10000 * k ^ 2)) := mul_le_mul_of_nonneg_right e4 (by positivity)
        _ = 1 / (10000 * k) := by field_simp
    have e5 := abs_le.1 (big l b).1
    have e6 : 221 / (10000 * (k : ℝ)) = 22 / (1000 * k) + 1 / (10000 * k) := by field_simp; norm_num
    show |∑ i, ((y.1 i - 1) * A l b i + y.2 i * B l b i)| ≤ _
    rw [e1, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), e6]
    have e7 : 0 ≤ 1 / (10000 * (k : ℝ)) := by positivity
    exact abs_le.2 ⟨by linarith [e5.2], by linarith [e5.1]⟩
  have c3 : 104 / 100 * (221 / (10000 * (k : ℝ))) ≤ 1 / (40 * k) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  intro i
  have n0 := abs_nonneg (y.1 i - 1)
  have n1 := abs_nonneg (y.2 i)
  have n2 := near i
  exact ⟨by linarith, by linarith⟩

/-! ## 4. The signs of the solution -/

section
variable {n k : ℕ} [NeZero n]

theorem near' (hk : 1 ≤ k) {u v : ℝ} (hu : |u - 1| ≤ 1 / (40 * k)) (hv : |v| ≤ 1 / (40 * k)) : 39 / 40 ≤ u ∧ u ≤ 41 / 40 ∧ |v| ≤ 1 / 40 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 / (40 * (k : ℝ)) ≤ 1 / 40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  obtain ⟨h2, h3⟩ := abs_le.1 hu
  exact ⟨by linarith, by linarith, by linarith⟩

theorem low (q : ℕ) (hk : 1 ≤ k) (u v : ℝ) (a : ℤ) (hu : |u - 1| ≤ 1 / (40 * k)) (hv : |v| ≤ 1 / (40 * k)) : -(1 / (1000 * k)) ≤ u * K n k q a + v * S n k q a := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨u1, _, _⟩ := near' hk hu hv
  have h3 := S_sq (n := n) k q a
  have h4 : v ^ 2 ≤ (1 / (40 * k)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  have h5 : 39 / 40 * S n k q a ^ 2 ≤ u * K n k q a := mul_le_mul u1 h3 (sq_nonneg _) (by linarith)
  have h6 : (1 / (40 * (k : ℝ))) ^ 2 ≤ 1 / (1600 * k) := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h7 : 1 / (1600 * (k : ℝ)) = 10 / 16 * (1 / (1000 * k)) := by field_simp; norm_num
  have h8 : 0 < 1 / (1000 * (k : ℝ)) := by positivity
  nlinarith [sq_nonneg (39 / 40 * S n k q a + v / 2)]

theorem far (q : ℕ) (hk : 1 ≤ k) (u v : ℝ) (a : ℤ) (hu : |u - 1| ≤ 1 / (40 * k)) (hv : |v| ≤ 1 / (40 * k)) (hK : 2 ≤ K n k q a) : 3 / 2 ≤ u * K n k q a + v * S n k q a := by
  obtain ⟨u1, _, v1⟩ := near' hk hu hv
  have h3 := S_sq (n := n) k q a
  have h4 : |S n k q a| ≤ K n k q a := by
    have h6 : |S n k q a| ^ 2 ≤ K n k q a := by rwa [sq_abs]
    nlinarith [abs_nonneg (S n k q a)]
  have h5 : -(1 / 40 * K n k q a) ≤ v * S n k q a := by
    have h6 : |v * S n k q a| ≤ 1 / 40 * K n k q a := by rw [abs_mul]; exact mul_le_mul v1 h4 (abs_nonneg _) (by norm_num)
    exact (abs_le.1 h6).1
  have h7 : 39 / 40 * K n k q a ≤ u * K n k q a := mul_le_mul_of_nonneg_right u1 (by linarith)
  linarith

/-- (4.2) inside the box is positive -/
theorem dt_pos (q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (hqn : 6300 * k ^ 2 * q ≤ n) (u v : ℝ) (a : ℤ) (hu : |u - 1| ≤ 1 / (40 * k)) (hv : |v| ≤ 1 / (40 * k)) (ha : |a| < 150 * k * q) :
    0 < u * (2 / rho n k q ^ 2) * Real.cos (a * th n) - v / rho n k q * Real.sin (a * th n) := by
  obtain ⟨u1, _, v1⟩ := near' hk hu hv
  have hr := rho_pos (n := n) k q hk hq
  have hr1 := rho_le' (n := n) k q hk hq hqn
  have ht := Ker.th_pos (n := n)
  have ha' : |(a : ℝ)| ≤ 150 * k * q := by exact_mod_cast ha.le
  have e : rho n k q = 100 * k * q * th n := rfl
  obtain ⟨r, hr0⟩ : ∃ r, r = rho n k q := ⟨_, rfl⟩
  rw [← hr0] at hr hr1 e ⊢
  have b1 : |(a : ℝ) * th n| ≤ 3 / 2 * r := by
    rw [abs_mul, abs_of_pos ht, e]
    have := mul_le_mul_of_nonneg_right ha' ht.le
    linarith
  have b2 : ((a : ℝ) * th n) ^ 2 ≤ 9 / 400 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (b1.trans (by linarith : 3 / 2 * r ≤ 3 / 20)) 2).trans (by norm_num)
  have c1 := Real.one_sub_sq_div_two_le_cos (x := (a : ℝ) * th n)
  have c2 : 9 / 10 ≤ Real.cos (a * th n) := by linarith
  have s1 : |Real.sin (a * th n)| ≤ 3 / 2 * r := Real.abs_sin_le_abs.trans b1
  have s2 : |v * Real.sin (a * th n)| ≤ 1 / 40 * (3 / 2 * r) := by rw [abs_mul]; exact mul_le_mul v1 s1 (abs_nonneg _) (by norm_num)
  have s3 := (abs_le.1 s2).2
  have d1 : 39 / 40 * (9 / 10) ≤ u * Real.cos (a * th n) := mul_le_mul u1 c2 (by norm_num) (by linarith)
  have d2 : u * (2 / r ^ 2) * Real.cos (a * th n) - v / r * Real.sin (a * th n) = (2 * (u * Real.cos (a * th n)) - r * (v * Real.sin (a * th n))) / r ^ 2 := by field_simp
  rw [d2]
  apply div_pos _ (by positivity)
  have d3 : r * (v * Real.sin (a * th n)) ≤ 1 / 10 * (1 / 40 * (3 / 2 * r)) :=
    (mul_le_mul_of_nonneg_left s3 hr.le).trans (mul_le_mul_of_nonneg_right hr1 (by positivity))
  linarith

/-- near the centre each place adds at most 1/(200 k) -/
theorem near_centre (q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (u v : ℝ) (a : ℤ) (hu : |u - 1| ≤ 1 / (40 * k)) (hv : |v| ≤ 1 / (40 * k)) (ha : |a| ≤ q) :
    u * K n k q a + v * S n k q a ≤ 1 / (200 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨u1, u2, v1⟩ := near' hk hu hv
  obtain ⟨h1, h2⟩ := small_row (n := n) k q hk hq a ha
  have h0 := K_nonneg (n := n) k q a
  have h3 : u * K n k q a ≤ 41 / 40 * (1 / (10000 * k ^ 2)) := mul_le_mul u2 h1 h0 (by norm_num)
  have h4 : |v * S n k q a| ≤ 1 / 40 * (1 / (100 * k)) := by rw [abs_mul]; exact mul_le_mul v1 h2 (abs_nonneg _) (by norm_num)
  have h5 := (abs_le.1 h4).2
  have h6 : 1 / (10000 * (k : ℝ) ^ 2) ≤ 1 / (10000 * k) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have h7 : 1 / (10000 * (k : ℝ)) = 2 / 100 * (1 / (200 * k)) := by field_simp; norm_num
  have h8 : 1 / (100 * (k : ℝ)) = 2 * (1 / (200 * k)) := by field_simp; norm_num
  have h9 : 0 < 1 / (200 * (k : ℝ)) := by positivity
  rw [h7] at h6
  rw [h8] at h5
  linarith

end

end BoxE
open BoxE

/-! ## 5. The statement -/

/-- (C1). Text, Lemma 4 with R = 100 k q. -/
theorem box_even {k n : ℕ} [NeZero n] (hk : 1 ≤ k) (q : ℕ) (hq : 1 ≤ q) (hqn : 6300 * k ^ 2 * q ≤ n) (c : Ce k n) (e : Of k) (he : Small q e) :
    ∃ w : Sp k, InBx q c w ∧ (∀ l b, TT (pc q c e l b) w = 0) ∧ (∀ x : Sp k, (∀ l b, TT (pc q c e l b) x = 0) → ∃ r : ℝ, x = r • w) ∧
      (∀ t : Ce k n, Bx q c t → ∀ i, 0 < dt (t i) (w.1 i)) ∧ ∀ a : Fin k → ℤ, (∀ i, |a i| ≤ q) → TT (fun i => c i + (a i : ZMod n)) w < 0 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hr := rho_pos (n := n) k q hk hq
  have hr1 := rho_le' (n := n) k q hk hq hqn
  obtain ⟨only_zero, u, v, huv, near⟩ := solve (n := n) q hk hq hqn e he
  -- the vector
  obtain ⟨w, w1, w2, w5⟩ := exists_vec q hk hq c u v (-1)
  have val : ∀ a : Fin k → ℤ, TT (fun i => c i + (a i : ZMod n)) w = ∑ i, (u i * K n k q (a i) + v i * S n k q (a i)) - 1 := by
    intro a
    rw [TT_norm q hk hq c w a, w5, Finset.sum_congr rfl fun i _ => by rw [w1 i, w2 i]]; ring
  have zero : ∀ l b, TT (pc q c e l b) w = 0 := by
    intro l b
    rw [pc_eq, val, huv l b, sub_self]
  have kern : ∀ x : Sp k, (∀ l b, TT (pc q c e l b) x = 0) → ∃ r : ℝ, x = r • w := by
    intro x hx
    obtain ⟨x', hx'⟩ : ∃ x', x' = x + (TT c x) • w := ⟨_, rfl⟩
    have t0 : TT c x' = 0 := by rw [hx', map_add, map_smul, w5, smul_eq_mul]; ring
    have t1 : ∀ l b, TT (pc q c e l b) x' = 0 := fun l b => by rw [hx', map_add, map_smul, zero l b, hx l b]; simp
    have z := only_zero (al c q x') (be c q x') (fun l b => by
      have h1 := TT_norm q hk hq c x' (po q e l b)
      rw [← pc_eq, t1 l b, t0, add_zero] at h1
      exact h1.symm)
    have h4 := vec_zero q hk hq c x' (fun i => (z i).1) (fun i => (z i).2) t0
    refine ⟨-(TT c x), ?_⟩
    rw [hx'] at h4
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h4
  have pos : ∀ t : Ce k n, Bx q c t → ∀ i, 0 < dt (t i) (w.1 i) := by
    rintro t ⟨a, ha, hta⟩ i
    rw [hta i, dt_rot q hk hq c w i (a i), w1 i, w2 i]
    exact dt_pos q hk hq hqn (u i) (v i) (a i) (near i).1 (near i).2 (ha i)
  refine ⟨w, ⟨w5, ?_, ?_, fun x hx => kern x fun l b => hx _ (zero l b)⟩, zero, kern, pos, ?_⟩
  · -- the height
    have h := TT_apply c w
    rw [w5] at h
    have b1 : ∀ i, 1 < dt (c i) (w.1 i) := by
      intro i
      have h0 := dt_rot q hk hq c w i 0
      rw [Int.cast_zero, add_zero, Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, w1 i] at h0
      obtain ⟨u1, _, _⟩ := near' hk (near i).1 (near i).2
      have r3 : 0 < rho n k q ^ 2 := by positivity
      have r2 : rho n k q ^ 2 ≤ 1 / 100 := by nlinarith
      rw [h0, ← mul_div_assoc, lt_div_iff₀ r3]
      linarith
    have b2 : 1 < ∑ i, dt (c i) (w.1 i) := by
      have i0 : Fin k := ⟨0, hk⟩
      exact (b1 i0).trans_le (Finset.single_le_sum (f := fun i => dt (c i) (w.1 i)) (fun i _ => by linarith [b1 i]) (Finset.mem_univ i0))
    linarith
  · -- the box
    intro t ht
    have e1 : t = fun i => c i + (((t i - c i).valMinAbs : ℤ) : ZMod n) := by
      funext i; simp
    have hh : ∀ z : ZMod n, 2 * |z.valMinAbs| ≤ (n : ℤ) := by
      intro z
      obtain ⟨a1, a2⟩ := ZMod.valMinAbs_mem_Ioc z
      rcases abs_choice z.valMinAbs with e | e <;> rw [e] <;> linarith
    rw [e1, val] at ht
    refine ⟨fun i => (t i - c i).valMinAbs, fun i => ?_, fun i => congrFun e1 i⟩
    by_contra hh1
    have k1 := K_far k q hk hq hqn _ (not_lt.1 hh1) (hh (t i - c i))
    have k2 := far q hk (u i) (v i) _ (near i).1 (near i).2 k1
    have k3 : -(1 / 1000) ≤ ∑ j ∈ Finset.univ.erase i, (u j * K n k q (t j - c j).valMinAbs + v j * S n k q (t j - c j).valMinAbs) := by
      have k4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) => low (n := n) q hk (u j) (v j) (t j - c j).valMinAbs (near j).1 (near j).2
      refine le_trans ?_ k4
      rw [Finset.sum_const, nsmul_eq_mul]
      have e4 : ((Finset.univ.erase i).card : ℝ) ≤ k := by
        have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin k))) (a := i)
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact_mod_cast this
      have e5 : ((Finset.univ.erase i).card : ℝ) * (1 / (1000 * k)) ≤ k * (1 / (1000 * k)) := mul_le_mul_of_nonneg_right e4 (by positivity)
      have e6 : (k : ℝ) * (1 / (1000 * k)) = 1 / 1000 := by field_simp
      linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at ht
    linarith
  · -- the cells near the centre
    intro a ha
    rw [val]
    have k4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => near_centre (n := n) q hk hq (u j) (v j) (a j) (near j).1 (near j).2 (ha j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at k4
    have e6 : (k : ℝ) * (1 / (200 * k)) = 1 / 200 := by field_simp
    linarith

end PT4.Dim

#print axioms PT4.Dim.box_even
