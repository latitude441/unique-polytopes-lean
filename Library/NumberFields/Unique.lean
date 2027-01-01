/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.NumberFields.Reduct
public import Library.NumberFields.IntegerPoints

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the main step of Theorem 10.2 (completion) of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", with the affine reduction from Proposition 8.2 and Proposition 9.1.

Objects. A polygon (Poly) is a map a from Z/n to R^2 such that for each i there is an affine function that is >= 0 at all points a(t) and is 0 exactly at t = i and t = i + 1. For two polygons a (n points) and b (m points), a cell is a pair (t, r), and T(a(t), b(r)) w = w_0 + a(t)_1 w_1 + a(t)_2 w_2 + b(r)_1 w_3 + b(r)_2 w_4 for w in R^5. ok says which cells are open, and rim(c, t, r) says which cells are on the rim of the cap c. CapCond says that T(a(t), b(r)) w(c) >= 0 at each open cell and = 0 exactly on the rim of c. E is a real vector space of dimension 5 with vectors V_t, U_r, W_c and forms F_{t,r}; the two hypotheses Side say that these have the incidences of the table, seen from the side of the columns and of the rows.

poly_ne. Suppose a(p) = a(q) with p not q. The affine function of the side p, p+1 is 0 at a(p) = a(q), so q = p or q = p + 1, hence q = p + 1. The function of the side p-1, p is 0 at a(p) too, so q = p - 1 or q = p, hence q = p - 1. So 2 = 0 in Z/n, which is false for n >= 3.

mid. Suppose a(p) is strictly between a(q) and a(s) on a line. The affine function of the side p, p+1 is 0 at a(p) and >= 0 at a(q) and a(s), so it is 0 at both. So q and s are both p + 1, but they are different.

poly_nc. Let v x_1 + w x_2 have the same value at a(p), a(q), a(s), with (v, w) not 0. Then the three points are on a line. They are different by poly_ne, so one is strictly between the other two, which mid excludes. nc_of_poly is the same statement for points a(iota(k)) with an injective index map iota on 0..N.

Affine maps. aff(p, u, v)(x) = p + x_1 u + x_2 v. If u_1 v_2 - u_2 v_1 is not 0, it is injective and surjective by Cramer's rule (aff_inj, aff_surj). If a = aff o a' and a is a polygon, then a' is a polygon: substitute the affine map in the functions of the sides (poly_aff). T_aff: T(aff(x), aff'(y)) w = T(x, y)(G w), where G is the linear map with the first component w_0 + p.(w_1, w_2) + q.(w_3, w_4) and the others u.(w_1, w_2), v.(w_1, w_2), u'.(w_3, w_4), v'.(w_3, w_4). It is a bijection if both determinants are not 0.

cap_of_lay. If the cells of a list R (with integer indices) are open and on the rim of the cap c, then the function T(., .) w(c) = f(column) + g(row) is 0 at all cells of R. It is not the zero function, since some open cell is not on the rim of c. So the points of the two polygons satisfy the relation "cap" for R that the theorem on integer points uses.

completion. By the reduction (the theorem `reduction` for the table) a realization gives polygons a and b in the plane and vectors w(c) with CapCond, and the forms F_{t,r} are positive multiples of T(a(t), b(r)) after a linear bijection. By nc_of_poly and cap_of_lay the points with integer indices 0..N and 0..M satisfy the hypotheses of the theorem on integer points (Int.integer_points, the printed Proposition 9.1): the caps D and X for all columns in the range, the caps D' and X' for the rows, and three level caps. So there are affine bijections that carry (k, k^2) to a(iota(k)) and to b(iota'(k)). Pull back a, b and the caps by them (aff_surj, poly_aff, T_aff). The new polygons a'', b'' have the points (k, k^2) at the integer indices (aff_inj). The hypothesis `rigid` says that then a'' = a_0 and b'' = b_0 for the model. So a and b are affine images of a_0 and b_0. The linear map G for these affine maps, composed with the first linear bijection, is Psi (cor_R1).

The other results of the file.
(0.1) from (C); Corollary R1 (rigidity of the planar conditions gives one projective class of facet forms); the completion step of Theorem 5.1: Theorem R + Theorem 4.4 + a rigidity statement for the normalized planar data give, for EVERY realization of the cap table, one linear isomorphism Psi with F(t,r) = k(t,r) * T(a0 t, b0 r) o Psi, k(t,r) > 0, for all valid cells (t,r).
(0.1): if three different vertices a_p, a_q, a_s are on a line, one of them, say a_q, is between the two others; the side function h_q is >= 0 at a_p and a_s and 0 at a_q, so it is 0 on the whole segment, so a_p and a_s are among a_q, a_(q+1): impossible. In the file: the three points are a_p + tau d (tau = 0, alpha, beta); the middle one is found by the order of 0, alpha, beta (`mid`). Corollary R1: Theorem R gives polygons a, b, a linear isomorphism Phi and k > 0 with F(t,r) = k(t,r) T(a t, b r) o Phi, and the planar conditions (c) for the vectors Phi(W c). If a = alpha o a0 and b = beta o b0 for affine bijections alpha(x) = p + x1 u + x2 v, beta(y) = q + y1 u' + y2 v', then T(alpha x, beta y)(w) = T(x, y)(G w) for the linear map G (`T_aff`), and G is bijective because det(u,v) and det(u',v') are not 0. So Psi = G o Phi.
Completion: the caps of table 4.3 have their rim cells among the valid cells (hypotheses cD .. cL3); by (0.1) and Theorem 4.4 the integer points of both polygons are p + k u + k^2 w; after the affine maps alpha^-1, beta^-1 they are (k, k^2); the hypothesis `rigid` (the rigidity of the normalized planar conditions, condition (I4) for the system) then gives a = alpha o a0, b = beta o b0, and Corollary R1 ends the proof.

Notes on the statements. `Side`, `Conn`, `Poly`, `T` are those (the table of ONE arbitrary realization, so the statements hold for EVERY realization, not near one). `CapCond` is (c) of Theorem R. `Lay ok rim iota iota' c R` says: the cells of the integer list R, put in place by iota (columns) and iota' (rows), are valid and in the rim of the cap c. `aff p u v` is the affine map x -> p + x1 u + x2 v; with det(u,v) /= 0 it is an affine bijection of the plane. No cited theorem, no table of numbers.

=== STATEMENTS
* poly_ne : Let n >= 3 and a : Z/n -> R^2 a polygon (for each i there are real A, B, C with A + B a(t)_1 + C a(t)_2 >= 0 for all t, with equality exactly for t = i and t = i + 1). If p and q are different, then a(p) and a(q) are different.
  Reader verdict: FAITHFUL
* mid : Let a : Z/n -> R^2 be a polygon (any natural n), p, q, s pairwise different indices, d_1, d_2 real, tau_1 < 0 < tau_2, a(q) = a(p) + tau_1 (d_1, d_2) and a(s) = a(p) + tau_2 (d_1, d_2). This is impossible.
  Reader verdict: FAITHFUL
* poly_nc : Let n >= 3, a : Z/n -> R^2 a polygon and p, q, s pairwise different indices. If v, w are real with v a(p)_1 + w a(p)_2 = v a(q)_1 + w a(q)_2 = v a(s)_1 + w a(s)_2, then v = 0 and w = 0.
  Reader verdict: FAITHFUL
* nc_of_poly : Let n >= 3, a : Z/n -> R^2 a polygon, N an integer and iota : Z -> Z/n injective on the integers 0..N. Then the points a(iota(k)), 0 <= k <= N, are in general position in the following sense: for pairwise different i, j, k in 0..N, a linear function v x_1 + w x_2 with the same value at the three points is 0 (v = 0 and w = 0).
  Reader verdict: FAITHFUL
* aff_inj : Let p, u, v in R^2 with u_1 v_2 - u_2 v_1 not 0. If p + x_1 u + x_2 v = p + y_1 u + y_2 v for x, y in R^2, then x = y.
  Reader verdict: FAITHFUL
* aff_surj : Let p, u, v in R^2 with u_1 v_2 - u_2 v_1 not 0, and y in R^2. Then there is x in R^2 with p + x_1 u + x_2 v = y.
  Reader verdict: FAITHFUL
* poly_aff : Let a, a' : Z/n -> R^2 and p, u, v in R^2 with a(t) = p + a'(t)_1 u + a'(t)_2 v for all t. If a is a polygon, then a' is a polygon. (No condition on the determinant of u, v is made.)
  Reader verdict: FAITHFUL
* T_aff : For p, u, v, q, u', v', x, y in R^2 and w in R^5: T(p + x_1 u + x_2 v, q + y_1 u' + y_2 v') w = T(x, y)(w'), where T(x, y) w = w_0 + x_1 w_1 + x_2 w_2 + y_1 w_3 + y_2 w_4 and w' = (w_0 + p.(w_1, w_2) + q.(w_3, w_4), u.(w_1, w_2), v.(w_1, w_2), u'.(w_3, w_4), v'.(w_3, w_4)).
  Reader verdict: FAITHFUL
* cap_of_lay : Let a : Z/n -> R^2, b : Z/m -> R^2 and w(c) in R^5 satisfy CapCond: for each cap c and each open cell (t, r), T(a(t), b(r)) w(c) >= 0, with equality exactly if (t, r) is on the rim of c. Assume that each cap has an open cell that is not on its rim. Let iota : Z -> Z/n and iota' : Z -> Z/m, c a cap and R a list of pairs of integers such that for each (i, j) in R the cell (iota(i), iota'(j)) is open and on the rim of c. Then the points a(iota(k)) and b(iota'(k)) satisfy the cap relation of R: there are affine functions f on the plane of the columns and g on the plane of the rows, not both without linear part and with sum of the constants 0, such that f(a(iota(i))) + g(b(iota'(j))) = 0 for all (i, j) in R.
  Reader verdict: FAITHFUL
* completion : Let n, m >= 4, E a real vector space of dimension 5 with vectors V_t (t in Z/n), U_r (r in Z/m), W_c and linear forms F_{t,r}, such that Side holds for (V, U, W, F) and for the exchanged data, and the set of open cells is connected (Conn). Let N, M >= 16 be integers, and iota : Z -> Z/n, iota' : Z -> Z/m injective on 0..N and on 0..M. Assume that open rim cells of caps are laid out as follows: for each i with 1 <= i <= N-2 a cap with the rim of D(i, j) for some j with 1 <= j <= M-1; for each i with 2 <= i <= N-2 a cap with the rim of X(i, j) for some j in the same range; for each j with 1 <= j <= M-2 a cap D'(i, j), and for each j with 2 <= j <= M-2 a cap X'(i, j), for some i with 1 <= i <= N-1; and caps with the rims L1(c, c'), L2(d, c'), L3(c1, c1') with 2 <= c <= N-4, 4 <= d <= N-4, 8 <= c' <= M-8, 8 <= c1 <= N-8, 2 <= c1' <= M-4. Let a_0 : Z/n -> R^2 and b_0 : Z/m -> R^2 be such that all polygons a, b and cap vectors w with CapCond, a(iota(k)) = (k, k^2) for 0 <= k <= N and b(iota'(k)) = (k, k^2) for 0 <= k <= M are equal to a_0 and b_0 (a = a_0, b = b_0). Then there is a linear bijection Psi : E -> R^5 such that for each open cell (t, r) there is k > 0 with F_{t,r}(x) = k T(a_0(t), b_0(r))(Psi(x)) for all x in E.
  Reader verdict: FAITHFUL
* CapCond, Lay, cor_R1 : In the setting of Theorem R: if every pair of polygons with the planar conditions of all caps is, up to an affine bijection of each plane, one given pair a0, b0, then there is one linear isomorphism Psi of E onto R^5 such that each F(t,r) is a positive multiple of the form of the cell (a0_t, b0_r) after Psi (cor_R1). If the caps of table (4.3) are among the caps, it is enough that this holds for pairs of polygons whose integer points are (k, k^2) (completion).
-/

/-! # Number fields: unique

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Red

open Module

/-! ## 1. (0.1): three vertices of a polygon are not on a line -/

theorem poly_ne {n : ℕ} (hn : 3 ≤ n) {a : ZMod n → ℝ × ℝ} (h : Poly a) {p q : ZMod n} (pq : p ≠ q) : a p ≠ a q := by
  intro e
  obtain ⟨A, B, C, hh⟩ := h p
  obtain ⟨A', B', C', hh'⟩ := h (p - 1)
  have z1 : A + B * (a q).1 + C * (a q).2 = 0 := by rw [← e]; exact (hh p).2.2 (Or.inl rfl)
  have z2 : A' + B' * (a q).1 + C' * (a q).2 = 0 := by rw [← e]; exact (hh' p).2.2 (Or.inr (by ring))
  rcases (hh q).2.1 z1 with e1 | e1
  · exact pq e1.symm
  rcases (hh' q).2.1 z2 with e2 | e2
  · have two : (2 : ZMod n) = 0 := by linear_combination e2 - e1
    exact (by simpa using nz (n := n) 2 (by norm_num) (by omega) : (2 : ZMod n) ≠ 0) two
  · exact pq (by rw [e2]; ring)

theorem mid {n : ℕ} {a : ZMod n → ℝ × ℝ} (h : Poly a) {p q s : ZMod n} (qs : q ≠ s) (pq : p ≠ q) (ps : p ≠ s) {d1 d2 τ1 τ2 : ℝ}
    (t1 : τ1 < 0) (t2 : 0 < τ2) (q1 : (a q).1 = (a p).1 + τ1 * d1) (q2 : (a q).2 = (a p).2 + τ1 * d2)
    (s1 : (a s).1 = (a p).1 + τ2 * d1) (s2 : (a s).2 = (a p).2 + τ2 * d2) : False := by
  obtain ⟨A, B, C, hh⟩ := h p
  have z := (hh p).2.2 (Or.inl rfl)
  have gq := (hh q).1
  have gs := (hh s).1
  have g1 : 0 ≤ τ1 * (B * d1 + C * d2) := by
    have : A + B * (a q).1 + C * (a q).2 = τ1 * (B * d1 + C * d2) := by rw [q1, q2]; linear_combination z
    linarith
  have g2 : 0 ≤ τ2 * (B * d1 + C * d2) := by
    have : A + B * (a s).1 + C * (a s).2 = τ2 * (B * d1 + C * d2) := by rw [s1, s2]; linear_combination z
    linarith
  have c0 : B * d1 + C * d2 = 0 := by
    rcases lt_trichotomy (B * d1 + C * d2) 0 with c | c | c
    · exact absurd g2 (not_le.2 (mul_neg_of_pos_of_neg t2 c))
    · exact c
    · exact absurd g1 (not_le.2 (mul_neg_of_neg_of_pos t1 c))
  have zq : A + B * (a q).1 + C * (a q).2 = 0 := by rw [q1, q2]; linear_combination z + τ1 * c0
  have zs : A + B * (a s).1 + C * (a s).2 = 0 := by rw [s1, s2]; linear_combination z + τ2 * c0
  rcases (hh q).2.1 zq with e | e
  · exact pq e.symm
  rcases (hh s).2.1 zs with e' | e'
  · exact ps e'.symm
  exact qs (e.trans e'.symm)

/-- (0.1) of the proof: a linear function with one value at three different vertices of a polygon is 0 -/
theorem poly_nc {n : ℕ} (hn : 3 ≤ n) {a : ZMod n → ℝ × ℝ} (h : Poly a) {p q s : ZMod n} (pq : p ≠ q) (qs : q ≠ s) (ps : p ≠ s) {v w : ℝ}
    (e1 : v * (a p).1 + w * (a p).2 = v * (a q).1 + w * (a q).2) (e2 : v * (a q).1 + w * (a q).2 = v * (a s).1 + w * (a s).2) :
    v = 0 ∧ w = 0 := by
  by_contra hvw
  have D0 : 0 < v ^ 2 + w ^ 2 := by
    rcases not_and_or.1 hvw with h1 | h1
    · have := lt_of_le_of_ne (sq_nonneg v) (Ne.symm (pow_ne_zero 2 h1)); nlinarith [sq_nonneg w]
    · have := lt_of_le_of_ne (sq_nonneg w) (Ne.symm (pow_ne_zero 2 h1)); nlinarith [sq_nonneg v]
  have e3 := e1.trans e2
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α * (v ^ 2 + w ^ 2) = -w * ((a q).1 - (a p).1) + v * ((a q).2 - (a p).2) :=
    ⟨_, div_mul_cancel₀ _ D0.ne'⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β * (v ^ 2 + w ^ 2) = -w * ((a s).1 - (a p).1) + v * ((a s).2 - (a p).2) :=
    ⟨_, div_mul_cancel₀ _ D0.ne'⟩
  have A1 : (a q).1 = (a p).1 + α * (-w) := by
    have k : (v ^ 2 + w ^ 2) * ((a q).1 - (a p).1 + α * w) = 0 := by linear_combination w * hα - v * e1
    linear_combination (mul_eq_zero.1 k).resolve_left D0.ne'
  have A2 : (a q).2 = (a p).2 + α * v := by
    have k : (v ^ 2 + w ^ 2) * ((a q).2 - (a p).2 - α * v) = 0 := by linear_combination -v * hα - w * e1
    linear_combination (mul_eq_zero.1 k).resolve_left D0.ne'
  have B1 : (a s).1 = (a p).1 + β * (-w) := by
    have k : (v ^ 2 + w ^ 2) * ((a s).1 - (a p).1 + β * w) = 0 := by linear_combination w * hβ - v * e3
    linear_combination (mul_eq_zero.1 k).resolve_left D0.ne'
  have B2 : (a s).2 = (a p).2 + β * v := by
    have k : (v ^ 2 + w ^ 2) * ((a s).2 - (a p).2 - β * v) = 0 := by linear_combination -v * hβ - w * e3
    linear_combination (mul_eq_zero.1 k).resolve_left D0.ne'
  have α0 : α ≠ 0 := fun h0 => poly_ne hn h pq (Prod.ext (by rw [A1, h0]; ring) (by rw [A2, h0]; ring))
  have β0 : β ≠ 0 := fun h0 => poly_ne hn h ps (Prod.ext (by rw [B1, h0]; ring) (by rw [B2, h0]; ring))
  have αβ : α ≠ β := fun h0 => poly_ne hn h qs (Prod.ext (by rw [A1, B1, h0]) (by rw [A2, B2, h0]))
  rcases lt_or_gt_of_ne α0 with ha | ha <;> rcases lt_or_gt_of_ne β0 with hb | hb
  · rcases lt_or_gt_of_ne αβ with h3 | h3
    · exact mid h (p := s) (q := q) (s := p) pq.symm qs.symm ps.symm (d1 := -w) (d2 := v) (τ1 := α - β) (τ2 := -β)
        (by linarith) (by linarith) (by linear_combination A1 - B1) (by linear_combination A2 - B2) (by linear_combination -B1)
        (by linear_combination -B2)
    · exact mid h (p := q) (q := s) (s := p) ps.symm qs pq.symm (d1 := -w) (d2 := v) (τ1 := β - α) (τ2 := -α)
        (by linarith) (by linarith) (by linear_combination B1 - A1) (by linear_combination B2 - A2) (by linear_combination -A1)
        (by linear_combination -A2)
  · exact mid h qs pq ps (d1 := -w) (d2 := v) ha hb A1 A2 B1 B2
  · exact mid h (p := p) (q := s) (s := q) qs.symm ps pq (d1 := -w) (d2 := v) hb ha B1 B2 A1 A2
  · rcases lt_or_gt_of_ne αβ with h3 | h3
    · exact mid h (p := q) (q := p) (s := s) ps pq.symm qs (d1 := -w) (d2 := v) (τ1 := -α) (τ2 := β - α)
        (by linarith) (by linarith) (by linear_combination -A1) (by linear_combination -A2) (by linear_combination B1 - A1)
        (by linear_combination B2 - A2)
    · exact mid h (p := s) (q := p) (s := q) pq ps.symm qs.symm (d1 := -w) (d2 := v) (τ1 := -β) (τ2 := α - β)
        (by linarith) (by linarith) (by linear_combination -B1) (by linear_combination -B2) (by linear_combination A1 - B1)
        (by linear_combination A2 - B2)

theorem nc_of_poly {n : ℕ} (hn : 3 ≤ n) {a : ZMod n → ℝ × ℝ} (h : Poly a) {ι : ℤ → ZMod n} {N : ℤ}
    (inj : ∀ k l, 0 ≤ k → k ≤ N → 0 ≤ l → l ≤ N → ι k = ι l → k = l) :
    Int.NC (fun k => (a (ι k)).1) (fun k => (a (ι k)).2) 0 N := by
  intro i j k hi1 hi2 hj1 hj2 hk1 hk2 dij djk dik v w e1 e2
  exact poly_nc hn h (fun e => dij (inj _ _ hi1 hi2 hj1 hj2 e)) (fun e => djk (inj _ _ hj1 hj2 hk1 hk2 e))
    (fun e => dik (inj _ _ hi1 hi2 hk1 hk2 e)) e1 e2

/-! ## 2. Affine maps of the planes and the induced linear map of W -/

/-- the affine map x ↦ p + x.1 u + x.2 v of the plane -/
def aff (p u v x : ℝ × ℝ) : ℝ × ℝ := (p.1 + x.1 * u.1 + x.2 * v.1, p.2 + x.1 * u.2 + x.2 * v.2)

theorem aff_inj {p u v : ℝ × ℝ} (hD : u.1 * v.2 - u.2 * v.1 ≠ 0) {x y : ℝ × ℝ} (e : aff p u v x = aff p u v y) : x = y := by
  simp only [aff, Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  have h1 : (x.1 - y.1) * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination v.2 * e1 - v.1 * e2
  have h2 : (x.2 - y.2) * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination -u.2 * e1 + u.1 * e2
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hD)) (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hD))

theorem aff_surj {p u v : ℝ × ℝ} (hD : u.1 * v.2 - u.2 * v.1 ≠ 0) (y : ℝ × ℝ) : ∃ x, aff p u v x = y := by
  obtain ⟨x1, h1⟩ : ∃ x1 : ℝ, x1 * (u.1 * v.2 - u.2 * v.1) = v.2 * (y.1 - p.1) - v.1 * (y.2 - p.2) := ⟨_, div_mul_cancel₀ _ hD⟩
  obtain ⟨x2, h2⟩ : ∃ x2 : ℝ, x2 * (u.1 * v.2 - u.2 * v.1) = -u.2 * (y.1 - p.1) + u.1 * (y.2 - p.2) := ⟨_, div_mul_cancel₀ _ hD⟩
  refine ⟨(x1, x2), Prod.ext ?_ ?_⟩
  · have k : (u.1 * v.2 - u.2 * v.1) * (p.1 + x1 * u.1 + x2 * v.1 - y.1) = 0 := by linear_combination u.1 * h1 + v.1 * h2
    have := (mul_eq_zero.1 k).resolve_left hD
    simp only [aff]; linarith
  · have k : (u.1 * v.2 - u.2 * v.1) * (p.2 + x1 * u.2 + x2 * v.2 - y.2) = 0 := by linear_combination u.2 * h1 + v.2 * h2
    have := (mul_eq_zero.1 k).resolve_left hD
    simp only [aff]; linarith

theorem poly_aff {n : ℕ} {a a' : ZMod n → ℝ × ℝ} {p u v : ℝ × ℝ} (e : ∀ t, a t = aff p u v (a' t)) (h : Poly a) : Poly a' := by
  intro i
  obtain ⟨A, B, C, hh⟩ := h i
  refine ⟨A + B * p.1 + C * p.2, B * u.1 + C * u.2, B * v.1 + C * v.2, fun t => ?_⟩
  have q : A + B * (a t).1 + C * (a t).2 = A + B * p.1 + C * p.2 + (B * u.1 + C * u.2) * (a' t).1 + (B * v.1 + C * v.2) * (a' t).2 := by
    rw [e t]; simp only [aff]; ring
  rw [← q]; exact hh t

/-- the linear map of W = R^5 that belongs to the two affine maps -/
def Gf (p u v q u' v' : ℝ × ℝ) (w : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![w 0 + p.1 * w 1 + p.2 * w 2 + q.1 * w 3 + q.2 * w 4, u.1 * w 1 + u.2 * w 2, v.1 * w 1 + v.2 * w 2,
    u'.1 * w 3 + u'.2 * w 4, v'.1 * w 3 + v'.2 * w 4]

theorem T_aff (p u v q u' v' x y : ℝ × ℝ) (w : Fin 5 → ℝ) : T (aff p u v x) (aff q u' v' y) w = T x y (Gf p u v q u' v' w) := by
  simp only [T, aff, Gf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  ring

def G (p u v q u' v' : ℝ × ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun := Gf p u v q u' v'
  map_add' x y := by funext i; fin_cases i <;> simp [Gf] <;> ring
  map_smul' c x := by funext i; fin_cases i <;> simp [Gf] <;> ring

theorem G_injective {p u v q u' v' : ℝ × ℝ} (d1 : u.1 * v.2 - u.2 * v.1 ≠ 0) (d2 : u'.1 * v'.2 - u'.2 * v'.1 ≠ 0) :
    Function.Injective (G p u v q u' v') := by
  intro x y e
  have z : ∀ i, Gf p u v q u' v' (x - y) i = 0 := by
    intro i
    have : G p u v q u' v' (x - y) = 0 := by rw [map_sub, e, sub_self]
    exact congrFun this i
  have z0 := z 0
  have z1 := z 1
  have z2 := z 2
  have z3 := z 3
  have z4 := z 4
  simp only [Gf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply] at z0 z1 z2 z3 z4
  have w1 : x 1 - y 1 = 0 := by
    have k : (x 1 - y 1) * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination v.2 * z1 - u.2 * z2
    exact (mul_eq_zero.1 k).resolve_right d1
  have w2 : x 2 - y 2 = 0 := by
    have k : (x 2 - y 2) * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination -v.1 * z1 + u.1 * z2
    exact (mul_eq_zero.1 k).resolve_right d1
  have w3 : x 3 - y 3 = 0 := by
    have k : (x 3 - y 3) * (u'.1 * v'.2 - u'.2 * v'.1) = 0 := by linear_combination v'.2 * z3 - u'.2 * z4
    exact (mul_eq_zero.1 k).resolve_right d2
  have w4 : x 4 - y 4 = 0 := by
    have k : (x 4 - y 4) * (u'.1 * v'.2 - u'.2 * v'.1) = 0 := by linear_combination -v'.1 * z3 + u'.1 * z4
    exact (mul_eq_zero.1 k).resolve_right d2
  have w0 : x 0 - y 0 = 0 := by linear_combination z0 - p.1 * w1 - p.2 * w2 - q.1 * w3 - q.2 * w4
  funext i
  fin_cases i
  · exact sub_eq_zero.1 w0
  · exact sub_eq_zero.1 w1
  · exact sub_eq_zero.1 w2
  · exact sub_eq_zero.1 w3
  · exact sub_eq_zero.1 w4

noncomputable def Ge {p u v q u' v' : ℝ × ℝ} (d1 : u.1 * v.2 - u.2 * v.1 ≠ 0) (d2 : u'.1 * v'.2 - u'.2 * v'.1 ≠ 0) :
    (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) :=
  LinearEquiv.ofBijective (G p u v q u' v') ⟨G_injective d1 d2, LinearMap.injective_iff_surjective.1 (G_injective d1 d2)⟩

/-! ## 3. Corollary R1 -/

/-- (c) of Theorem R: the planar conditions of the caps for polygons a, b and cap vectors w -/
def CapCond {n m : ℕ} {κ : Type} (ok : ZMod n → ZMod m → Prop) (rim : κ → ZMod n → ZMod m → Prop) (a : ZMod n → ℝ × ℝ)
    (b : ZMod m → ℝ × ℝ) (w : κ → Fin 5 → ℝ) : Prop :=
  ∀ c t r, ok t r → 0 ≤ T (a t) (b r) (w c) ∧ (T (a t) (b r) (w c) = 0 ↔ rim c t r)

/-- the cells of the list R (integer indices, placed by ι, ι') are valid and in the rim of the cap c -/
def Lay {n m : ℕ} {κ : Type} (ok : ZMod n → ZMod m → Prop) (rim : κ → ZMod n → ZMod m → Prop) (ι : ℤ → ZMod n) (ι' : ℤ → ZMod m)
    (c : κ) (R : List (ℤ × ℤ)) : Prop :=
  ∀ p ∈ R, ok (ι p.1) (ι' p.2) ∧ rim c (ι p.1) (ι' p.2)

theorem cap_of_lay {n m : ℕ} {κ : Type} {ok : ZMod n → ZMod m → Prop} {rim : κ → ZMod n → ZMod m → Prop} {a : ZMod n → ℝ × ℝ}
    {b : ZMod m → ℝ × ℝ} {w : κ → Fin 5 → ℝ} (cc : CapCond ok rim a b w) (off : ∀ c, ∃ t r, ok t r ∧ ¬ rim c t r)
    {ι : ℤ → ZMod n} {ι' : ℤ → ZMod m} {c : κ} {R : List (ℤ × ℤ)} (hl : Lay ok rim ι ι' c R) :
    Int.Cap (fun k => (a (ι k)).1) (fun k => (a (ι k)).2) (fun k => (b (ι' k)).1) (fun k => (b (ι' k)).2) R := by
  refine ⟨(w c 0, w c 1, w c 2), (0, w c 3, w c 4), fun p hp => ?_, fun hz => ?_⟩
  · have := ((cc c (ι p.1) (ι' p.2) (hl p hp).1).2).2 (hl p hp).2
    simp only [Int.af, T] at this ⊢
    linear_combination this
  · obtain ⟨h1, h2, h3, h4, h0⟩ := hz
    have h1' : w c 1 = 0 := h1
    have h2' : w c 2 = 0 := h2
    have h3' : w c 3 = 0 := h3
    have h4' : w c 4 = 0 := h4
    have h0' : w c 0 + 0 = 0 := h0
    obtain ⟨t, r, o, nr⟩ := off c
    apply nr
    apply ((cc c t r o).2).1
    simp only [T, h1', h2', h3', h4', mul_zero, add_zero]
    linarith

section

variable {n m : ℕ} [NeZero n] [NeZero m] {E κ : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {V : ZMod n → E} {U : ZMod m → E}
  {W : κ → E} {F : ZMod n → ZMod m → Dual ℝ E} {ok : ZMod n → ZMod m → Prop} {rim : κ → ZMod n → ZMod m → Prop}

/-- Corollary R1: if every planar solution of (c) is an affine image of (a₀, b₀), then every realization of the table has the facet forms
of the model, up to positive factors and one linear isomorphism -/
theorem cor_R1 (hn : 4 ≤ n) (hm : 4 ≤ m) (hd : finrank ℝ E = 5) (h : Side V U W F ok rim)
    (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r)) (conn : Conn ok)
    (a₀ : ZMod n → ℝ × ℝ) (b₀ : ZMod m → ℝ × ℝ)
    (rigid : ∀ (a : ZMod n → ℝ × ℝ) (b : ZMod m → ℝ × ℝ) (w : κ → Fin 5 → ℝ), Poly a → Poly b → CapCond ok rim a b w →
      ∃ p u v q u' v' : ℝ × ℝ, u.1 * v.2 - u.2 * v.1 ≠ 0 ∧ u'.1 * v'.2 - u'.2 * v'.1 ≠ 0 ∧
        (∀ t, a t = aff p u v (a₀ t)) ∧ ∀ r, b r = aff q u' v' (b₀ r)) :
    ∃ Ψ : E ≃ₗ[ℝ] (Fin 5 → ℝ), ∀ t r, ok t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (a₀ t) (b₀ r) (Ψ x) := by
  obtain ⟨a, b, Φ, k, pa, pb, hk, -, -⟩ := reduction hn hm hd h h' conn
  obtain ⟨p, u, v, q, u', v', d1, d2, ea, eb⟩ := rigid a b (fun c => Φ (W c)) pa pb (fun c t r o => reduction_caps h hk c t r o)
  refine ⟨Φ.trans (Ge (p := p) (q := q) d1 d2), fun t r o => ⟨k t r, (hk t r o).1, fun x => ?_⟩⟩
  rw [(hk t r o).2 x, ea t, eb r, T_aff]
  simp only [LinearEquiv.trans_apply, Ge, LinearEquiv.ofBijective_apply] <;> rfl

/-! ## 4. The completion theorem, for a layout with the caps of table 4.3 -/

theorem completion (hn : 4 ≤ n) (hm : 4 ≤ m) (hd : finrank ℝ E = 5) (h : Side V U W F ok rim)
    (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r)) (conn : Conn ok)
    {N M : ℤ} (hN : 16 ≤ N) (hM : 16 ≤ M) (ι : ℤ → ZMod n) (ι' : ℤ → ZMod m)
    (inj : ∀ k l, 0 ≤ k → k ≤ N → 0 ≤ l → l ≤ N → ι k = ι l → k = l)
    (inj' : ∀ k l, 0 ≤ k → k ≤ M → 0 ≤ l → l ≤ M → ι' k = ι' l → k = l)
    (cD : ∀ i, 1 ≤ i → i ≤ N - 2 → ∃ j, 1 ≤ j ∧ j ≤ M - 1 ∧ ∃ c, Lay ok rim ι ι' c (Int.rimD i j))
    (cX : ∀ i, 2 ≤ i → i ≤ N - 2 → ∃ j, 1 ≤ j ∧ j ≤ M - 1 ∧ ∃ c, Lay ok rim ι ι' c (Int.rimX i j))
    (cD' : ∀ j, 1 ≤ j → j ≤ M - 2 → ∃ i, 1 ≤ i ∧ i ≤ N - 1 ∧ ∃ c, Lay ok rim ι ι' c (Int.rimD' i j))
    (cX' : ∀ j, 2 ≤ j → j ≤ M - 2 → ∃ i, 1 ≤ i ∧ i ≤ N - 1 ∧ ∃ c, Lay ok rim ι ι' c (Int.rimX' i j))
    {c d c' c1 c1' : ℤ} (hc : 2 ≤ c ∧ c ≤ N - 4) (hd4 : 4 ≤ d ∧ d ≤ N - 4) (hc' : 8 ≤ c' ∧ c' ≤ M - 8)
    (hc1 : 8 ≤ c1 ∧ c1 ≤ N - 8) (hc1' : 2 ≤ c1' ∧ c1' ≤ M - 4)
    (cL1 : ∃ e, Lay ok rim ι ι' e (Int.rimL1 c c')) (cL2 : ∃ e, Lay ok rim ι ι' e (Int.rimL2 d c'))
    (cL3 : ∃ e, Lay ok rim ι ι' e (Int.rimL3 c1 c1'))
    (a₀ : ZMod n → ℝ × ℝ) (b₀ : ZMod m → ℝ × ℝ)
    (rigid : ∀ (a : ZMod n → ℝ × ℝ) (b : ZMod m → ℝ × ℝ) (w : κ → Fin 5 → ℝ), Poly a → Poly b → CapCond ok rim a b w →
      (∀ k, 0 ≤ k → k ≤ N → a (ι k) = ((k : ℝ), (k : ℝ) ^ 2)) → (∀ k, 0 ≤ k → k ≤ M → b (ι' k) = ((k : ℝ), (k : ℝ) ^ 2)) →
      (∀ t, a t = a₀ t) ∧ ∀ r, b r = b₀ r) :
    ∃ Ψ : E ≃ₗ[ℝ] (Fin 5 → ℝ), ∀ t r, ok t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (a₀ t) (b₀ r) (Ψ x) := by
  refine cor_R1 hn hm hd h h' conn a₀ b₀ (fun a b w pa pb cc => ?_)
  have cap : ∀ e R, Lay ok rim ι ι' e R →
      Int.Cap (fun k => (a (ι k)).1) (fun k => (a (ι k)).2) (fun k => (b (ι' k)).1) (fun k => (b (ι' k)).2) R :=
    fun e R hl => cap_of_lay cc h.off hl
  obtain ⟨⟨px, py, ux, uy, wx, wy, dA, eA⟩, ⟨qx, qy, ux', uy', wx', wy', dB, eB⟩⟩ := Int.integer_points hN hM
    (nc_of_poly (by omega) pa inj) (nc_of_poly (by omega) pb inj')
    (fun i h1 h2 => by obtain ⟨j, j1, j2, e, hl⟩ := cD i h1 h2; exact ⟨j, j1, j2, cap e _ hl⟩)
    (fun i h1 h2 => by obtain ⟨j, j1, j2, e, hl⟩ := cX i h1 h2; exact ⟨j, j1, j2, cap e _ hl⟩)
    (fun j h1 h2 => by obtain ⟨i, i1, i2, e, hl⟩ := cD' j h1 h2; exact ⟨i, i1, i2, cap e _ hl⟩)
    (fun j h1 h2 => by obtain ⟨i, i1, i2, e, hl⟩ := cX' j h1 h2; exact ⟨i, i1, i2, cap e _ hl⟩)
    hc hd4 hc' hc1 hc1' (cap _ _ cL1.choose_spec) (cap _ _ cL2.choose_spec) (cap _ _ cL3.choose_spec)
  choose a'' ha'' using fun t => aff_surj (p := (px, py)) (u := (ux, uy)) (v := (wx, wy)) dA (a t)
  choose b'' hb'' using fun r => aff_surj (p := (qx, qy)) (u := (ux', uy')) (v := (wx', wy')) dB (b r)
  have rg := rigid a'' b'' (fun e => Gf (px, py) (ux, uy) (wx, wy) (qx, qy) (ux', uy') (wx', wy') (w e))
    (poly_aff (fun t => (ha'' t).symm) pa) (poly_aff (fun r => (hb'' r).symm) pb)
    (fun e t r o => by rw [← T_aff, ha'' t, hb'' r]; exact cc e t r o)
    (fun k k0 kN => aff_inj (p := (px, py)) (u := (ux, uy)) (v := (wx, wy)) dA (by
      rw [ha'']
      have x1 : (a (ι k)).1 = px + (k : ℝ) * ux + (k : ℝ) ^ 2 * wx := (eA k k0 kN).1
      have x2 : (a (ι k)).2 = py + (k : ℝ) * uy + (k : ℝ) ^ 2 * wy := (eA k k0 kN).2
      exact Prod.ext (by simp only [aff]; linarith) (by simp only [aff]; linarith)))
    (fun k k0 kM => aff_inj (p := (qx, qy)) (u := (ux', uy')) (v := (wx', wy')) dB (by
      rw [hb'']
      have x1 : (b (ι' k)).1 = qx + (k : ℝ) * ux' + (k : ℝ) ^ 2 * wx' := (eB k k0 kM).1
      have x2 : (b (ι' k)).2 = qy + (k : ℝ) * uy' + (k : ℝ) ^ 2 * wy' := (eB k k0 kM).2
      exact Prod.ext (by simp only [aff]; linarith) (by simp only [aff]; linarith)))
  exact ⟨(px, py), (ux, uy), (wx, wy), (qx, qy), (ux', uy'), (wx', wy'), dA, dB, fun t => by rw [← ha'' t, rg.1 t],
    fun r => by rw [← hb'' r, rg.2 r]⟩

end

end PT4.Red
