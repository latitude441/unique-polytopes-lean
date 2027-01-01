/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 11.1 and Proposition 11.2 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" (chord caps, square caps, and the systems of caps for a number field).

Objects. pt(t) = (t, t^2). An ellipse is F(x, z) = la (x - c)^2 + mu (z - d)^2 - rho. First all caps have the centre row d = 0. A realization of a set A of columns is a map a: A -> R^2. It respects a cap (Loc) if there are an affine function f and numbers q, r with f(a_x) + q m + r m^2 = 0 for all x in A and all integers m with F(x, m) = 0, and f(a_x) > 0 for all x in A with F(x, 0) > 0. OK(w, B) says: la, mu, rho > 0, d = 0, F(x, 0) < 0 for some x in B, F(n, 0) > 0 for some integer n in B, and each e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 that is 0 at the zeros of F with x in B and z an integer is a multiple of F. Hyp(S, B, A, a) says: B is in A, a is injective on A, a_k = pt(k) for the integers k in A, and a respects all caps of the list S.

Chord caps. For x + y = u + v and |u - v| < |x - y| the cap chord has the zeros (x, 0), (y, 0), (u, +-1), (v, +-1) (chord_F). It is an OK cap (chord_ok): the values at (u, 1), (u, -1) give e_3 = 0, the values at (x, 0), (y, 0) give e_1 = -e_2 (x + y), and (u, 1) gives e_4. In a realization f has equal values at a_x, a_y and equal values at a_u, a_v, and the linear part of f is not 0, since f(a_n) > 0 for a far integer n; so a_y - a_x and a_v - a_u are parallel (chord_par, par_of_form). For x + y = u + v with x different from y, u, v one of the two orders of the pairs gives a chord cap (chord_ex). A far integer exists since la > 0 (exists_far).

Square caps. For P > 2 the cap sqc(P) = (48/(P(P^2-4))) ((s - P^2/4)^2 - (P^2/4 + 1)^2) + z^2 - 25 has the zeros (-1, +-5), (P^2/2 + 1, +-5), (P + 1, +-7), (1 - P, +-1), and it is negative at (P + 1, 0) (sqc_F, sqc_rim, a direct computation). It is an OK cap (sqc_ok), by the values at four of the zeros. In a realization with a_(-1) = pt(-1), a_(P^2/2+1) = pt(r+1), a_(P+1) = pt(p+1), a_(1-P) = pt(1-p) and r + 1 not -1, one gets r = p^2/2 (sqc_rel): q = 0 and f_1 = -f_2 r from the row +-5, and the sum of the equations in the rows 7 and 1 minus twice the one in the row 5 is a multiple of f_2 (r - p^2/2); f_2 = 0 would make f constant, which the far integer excludes.

Exclusion caps (excl). The chord cap with x = i, y = i + 3, u = i + 1, v = i + 2 for an integer i has f = f_2 (s - i)(s - i - 3) at the points pt(s), with f_2 > 0 by the far integer. So a column y outside [i, i + 3] with a_y = pt(s) has s outside [i, i + 3].

lemS. A point X on the line through pt(y) parallel to pt(u) pt(v), and on the line through pt(y2) parallel to pt(u2) pt(v2), with t = u + v - y = u2 + v2 - y2, is pt(t): the two lines are the lines through pt(t) with the slopes t + y and t + y2, and y is not y2. lemC. If the lines from pt(j-1) to Y and from pt(j) to X are parallel for j = 0, 1, 2, then the differences of the three equations give Y_1 = X_1 + 1, Y_2 = X_2 + 2 X_1 + 1 and X_2 = X_1^2.

Values as functions. Fix a real number al. Ev(S, B, x, psi) says that in each realization that satisfies Hyp(S, B) and has a_al = pt(t), a_(al+1) = pt(t+1), one has a_x = pt(psi(t)). Inv(S, B) says that B is finite, the caps of S are OK for B, and each x in B is in K and has such a function psi with psi(al) = x. D1(x, phi) says phi(al) = x and x is in some system (S, B) with Inv(S, B) and Ev(S, B, x, phi). All these properties are kept when caps and columns are added, so systems can be united (OK.mono, Hyp.mono, Ev.mono, Inv.union, Inv.extend), and several numbers can be put in one system (DL.nil, DL.cons). Inv.nil: the empty system has no cap and no column, so nothing is to prove. D1.congr: Ev uses only the number x and the values psi(t). Ev.int: Hyp gives a_n = pt(n) for each integer n in B. Integers and al have D1 (D1.int, D1.base).

Arithmetic. D1.chord: if x = u + v - y = u2 + v2 - y2, all these numbers have D1 and are different as needed, then two chord caps and lemS put a_x at pt(phi(t)). avoid: take n larger than p, q and r. The next four statements use D1.chord with integers m that are large by avoid; two different values of m give the two caps. D1.shift: for k = 0 nothing is to prove. For k not 0 write (s + k) + m = s + (m + k), with m different from s + k, s - k and s. D1.add: choose an integer j not equal to v and write (u + v) + m = (u + j) + (v + m - j), with m different from u + v, u + j and u - v + 2j; the two numbers on the right have D1 by D1.shift. D1.neg: choose an integer j not equal to -v and write -v + (v + m) = j + (m - j), with m different from -2v, 2j and j - v. D1.nsmul: induction on n with D1.add, from D1.int for n = 0. intK: K contains Q. newpt: for each R in K there is a system that puts a_R and a_(R+1) at pt(r), pt(r+1) for some r, by three chord caps and lemC, or because R is an integer. With the square cap this gives D1 for P^2/2 when P > 2 (D1.half2), and for each P with the shift P + 2k (D1.half). Then u v = (u+v)^2/2 - u^2/2 - v^2/2 gives products (D1.mul), and all integer polynomials in al have D1 (D1.poly).

The choice of the root. excl_sys: let b be different from al. Take m with m |al - b| > 5 and the integer i with i + 1 <= m b < i + 2. The exclusion cap at i and the system for m al force m t to be outside [i, i + 3], so t is not b. excl_all: this for all elements of a finite set except al, by induction.

rigid. Let p be a non-zero integer polynomial with p(al) = 0. Unite the system for p(al), the system of excl_all for the real roots of p, and the system newpt for R = al. In a realization a_al = pt(t), a_(al+1) = pt(t+1) for some t by newpt. The column p(al) = 0 is an integer, so pt(0) = a_0 = pt(p(t)) and p(t) = 0. By excl_all t = al. So each a_x is pt(psi(al)) = pt(x).

place. Give the n caps the centre rows (2i + 1) H, where H is so large that all zeros and negative values of a cap have |z| < H (list_bound: a finite list of real numbers has an upper bound that is a natural number; far_row: as H >= rho/mu + 1 >= 1 and d = 0, the value is at least mu z^2 - rho >= mu H^2 - rho >= mu H - rho >= mu > 0), and shift all columns by a natural number T so that they are positive; N1 and M1 are chosen so large that the caps are positive for x >= N1 or z >= M1 (far_col: as x - c >= rho/la + 1 >= 1, the value is at least la (x - c)^2 - rho >= la (x - c) - rho >= la > 0). Then (I1), (I2), (I3) hold: in the rows of one cap all others are positive. For (I4) compose a with the affine map sh_T(p, q) = (p - T, q - 2Tp + T^2), which is injective and maps pt(t) to pt(t - T) (sh_pt, sh_inj). For each cap the realization of its rows (D_i + m, (D_i + m)^2) gives the numbers q, r, and in the centre row of one cap no other cap is negative. So Hyp holds, and rigid gives the claim.

field_system. By the theorem on primitive elements K = Q(al) for some al, and al is a root of a non-zero integer polynomial. Take rigid and place. All columns are in K, so X is in K. If al is not an integer, then al + T is in X and al is in Q(X); if al is an integer, then K = Q. So Q(X) = K.

=== STATEMENTS
* OK.mono : If OK(w, B) holds for an ellipse w and a set B of real numbers, and B is contained in B', then OK(w, B') holds. (OK(w, B): la, mu, rho > 0, d = 0, F(x, 0) < 0 for some x in B, F(n, 0) > 0 for some integer n in B, and each e in R^5 with e_0 + e_1 x + e_2 x^2 + e_3 m + e_4 m^2 = 0 for all x in B and integers m with F(x, m) = 0 satisfies e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 = k F(x, z) for some real k and all real x, z.)
  AI reader verdict: FAITHFUL
* chord_F : For all real x, y, u, v, s, z: the function of the ellipse chord(x, y, u, v) at (s, z) is (s - (x+y)/2)^2 + (((x-y)^2 - (u-v)^2)/4) z^2 - (x-y)^2/4.
  AI reader verdict: FAITHFUL
* exists_far : For every ellipse with la > 0 and d = 0 there is an integer n with F(n, 0) > 0 (no condition on mu and rho).
  AI reader verdict: FAITHFUL
* par_of_form : For real f1, f2, u1, u2, v1, v2 with f1 u1 + f2 u2 = 0, f1 v1 + f2 v2 = 0 and f1, f2 not both 0: u1 v2 = u2 v1.
  AI reader verdict: FAITHFUL
* chord_ok : Let x + y = u + v and (u - v)^2 < (x - y)^2, let n be an integer at which chord(x, y, u, v) is positive in the row 0, and let B contain x, y, u, v, n. Then OK(chord(x, y, u, v), B). (u = v is permitted.)
  AI reader verdict: FAITHFUL
* chord_par : Let x + y = u + v, let n be an integer with chord(x, y, u, v)(n, 0) > 0, let A contain x, y, u, v, n, and let a: R -> R^2 respect the cap chord(x, y, u, v) on A: there are an affine f and real q, r with f(a_x) + q m + r m^2 = 0 for all x in A and integers m where the cap is 0 and f(a_x) > 0 for all x in A where the cap is positive in the row 0. Then a_y - a_x and a_v - a_u are parallel: (a_y - a_x)_1 (a_v - a_u)_2 = (a_y - a_x)_2 (a_v - a_u)_1.
  AI reader verdict: FAITHFUL
* sqc_F : For all real P, s, z the function of sqc(P) at (s, z) is (48/(P(P^2-4))) ((s - P^2/4)^2 - (P^2/4 + 1)^2) + z^2 - 25 (a quotient by 0 has the value 0).
  AI reader verdict: FAITHFUL
* sqc_rim : For real P > 2 the function of sqc(P) is 0 at (-1, 5), (-1, -5), (P^2/2 + 1, 5), (P + 1, 7), (1 - P, 1), and it is negative at (P + 1, 0).
  AI reader verdict: FAITHFUL
* sqc_ok : Let P > 2, let n be an integer with sqc(P)(n, 0) > 0, and let B contain -1, P^2/2 + 1, P + 1, 1 - P, n. Then OK(sqc(P), B).
  AI reader verdict: FAITHFUL
* lemS : Let X be in R^2 and y, u, v, y2, u2, v2, t real, with pt(s) = (s, s^2). If pt(y) - X is parallel to pt(v) - pt(u) and pt(y2) - X is parallel to pt(v2) - pt(u2) (as equations of 2 x 2 determinants), u is not v, u2 is not v2, y is not y2, and t = u + v - y = u2 + v2 - y2, then X = pt(t).
  AI reader verdict: FAITHFUL
* lemC : Let X, Y be in R^2 such that for j = 0, 1, 2 the vectors Y - pt(j-1) and X - pt(j) are parallel (determinant 0). Then X = pt(X_1) and Y = pt(X_1 + 1).
  AI reader verdict: FAITHFUL
* Hyp.mono : If Hyp(S', B', A, a) holds, S is contained in S' and B in B', then Hyp(S, B, A, a) holds. (Hyp(S, B, A, a): B is in A, a is injective on A, a_k = pt(k) for each integer k in A, and a respects each cap of S on A.)
  AI reader verdict: FAITHFUL
* Ev.mono : If Ev(al, S, B, x, psi) holds, S is contained in S' and B in B', then Ev(al, S', B', x, psi) holds. (Ev(al, S, B, x, psi): for all A, a, t with Hyp(S, B, A, a), a_al = pt(t), a_(al+1) = pt(t+1) one has a_x = pt(psi(t)).)
  AI reader verdict: FAITHFUL
* Inv.union : If Inv(S, B) and Inv(S', B') hold for the same K and al, then Inv holds for the union of the two lists of caps and the union of B and B'. (Inv(S, B): B is finite, OK(w, B) for each w in S, and each x in B is in K and has a function psi with psi(al) = x and Ev(al, S, B, x, psi).)
  AI reader verdict: FAITHFUL
* Inv.extend : Let Inv(S, B) hold, let B' be finite, let OK(w, B u B') hold for each cap w of a list S', and let each x in B' be in K and have a function psi with psi(al) = x and Ev(al, S + S', B u B', x, psi). Then Inv(S + S', B u B') holds.
  AI reader verdict: FAITHFUL
* Inv.nil : Inv holds for the empty list of caps and the empty set of columns, for every K and al.
  AI reader verdict: FAITHFUL
* DL.nil : The empty list of pairs (x, phi) has the property DL. (DL of a list: there are S, B with Inv(S, B) such that for each pair (x, phi) of the list phi(al) = x, x is in B and Ev(al, S, B, x, phi).)
  AI reader verdict: FAITHFUL
* DL.cons : If D1(x, phi) holds and a list l has the property DL, then the list with (x, phi) added in front has the property DL. (D1(x, phi): phi(al) = x and there are S, B with Inv(S, B), x in B and Ev(al, S, B, x, phi).)
  AI reader verdict: FAITHFUL
* D1.congr : If D1(x, phi) holds, x = x' and phi(t) = phi'(t) for all real t, then D1(x', phi') holds.
  AI reader verdict: FAITHFUL
* Ev.int : For every list S of caps, every set B and every integer n in B: Ev(al, S, B, n, psi) holds for the constant function psi = n.
  AI reader verdict: FAITHFUL
* intK : Every integer is in K, for every intermediate field K of R over Q.
  AI reader verdict: FAITHFUL
* D1.int : For every integer n: D1(n, phi) holds with the constant function phi = n.
  AI reader verdict: FAITHFUL
* D1.base : If al is in K, then D1(al, phi) holds with phi(t) = t.
  AI reader verdict: FAITHFUL
* D1.chord : Let D1 hold for (y, f_y), (u, f_u), (v, f_v), (y2, f_y2), (u2, f_u2), (v2, f_v2). Let x + y = u + v and x + y2 = u2 + v2, with x different from y, u, v, y2, u2, v2, and with u not v, u2 not v2, y not y2. Let phi(t) = f_u(t) + f_v(t) - f_y(t) = f_u2(t) + f_v2(t) - f_y2(t) for all t. Then D1(x, phi) holds.
  AI reader verdict: FAITHFUL
* avoid : For all real p, q, r there is an integer n such that each integer m >= n is different from p, q and r.
  AI reader verdict: FAITHFUL
* D1.shift : If D1(s, phi) holds and k is an integer, then D1(s + k, phi + k) holds.
  AI reader verdict: FAITHFUL
* D1.add : If D1(u, phi) and D1(v, chi) hold, then D1(u + v, phi + chi) holds.
  AI reader verdict: FAITHFUL
* D1.neg : If D1(v, phi) holds, then D1(-v, -phi) holds.
  AI reader verdict: FAITHFUL
* D1.nsmul : If D1(v, phi) holds and n is a natural number, then D1(n v, n phi) holds.
  AI reader verdict: FAITHFUL
* newpt : Let R be in K. Then there are a list S of caps and a finite set B such that OK(w, B) for each w in S, R and R + 1 are in B, each x in B is in K and is R, R + 1 or an integer, and for all A, a with Hyp(S, B, A, a) there is a real r with a_R = pt(r) and a_(R+1) = pt(r + 1).
  AI reader verdict: FAITHFUL
* D1.half2 : If D1(P, phi) holds and P > 2, then D1(P^2/2, phi^2/2) holds.
  AI reader verdict: FAITHFUL
* D1.half : If D1(P, phi) holds, then D1(P^2/2, phi^2/2) holds, for every real P.
  AI reader verdict: FAITHFUL
* D1.mul : If D1(u, phi) and D1(v, chi) hold, then D1(u v, phi chi) holds.
  AI reader verdict: FAITHFUL
* D1.poly : If al is in K and p is a polynomial with integer coefficients, then D1(p(al), phi) holds with phi(t) = p(t).
  AI reader verdict: FAITHFUL
* excl_sys : If al is in K and b is a real number different from al, then there are S, B with Inv(S, B) such that for all A, a, t with Hyp(S, B, A, a), a_al = pt(t), a_(al+1) = pt(t+1): t is not b.
  AI reader verdict: FAITHFUL
* excl_all : If al is in K and T is a finite set of real numbers, then there are S, B with Inv(S, B) such that for all A, a, t with Hyp(S, B, A, a), a_al = pt(t), a_(al+1) = pt(t+1): if t is in T, then t = al.
  AI reader verdict: FAITHFUL
* rigid : Let al be in K and p a non-zero polynomial with integer coefficients and p(al) = 0. Then there are a list S of caps and a finite set B of columns such that OK(w, B) for each w in S, B is contained in K, al is in B, and for all A, a with Hyp(S, B, A, a): a_x = (x, x^2) for each x in B.
  AI reader verdict: FAITHFUL
* list_bound : For every finite list S of ellipses and every real function g on ellipses there is a natural number N with g(w) <= N for all w in S.
  AI reader verdict: FAITHFUL
* far_row : Let OK(w, B) hold, let H be a natural number with rho/mu + 1 <= H, and let x, z be real with H^2 <= z^2. Then F(x, z) > 0.
  AI reader verdict: FAITHFUL
* far_col : Let OK(w, B) hold and let x, z be real with rho/la + 1 <= x - c. Then F(x, z) > 0.
  AI reader verdict: FAITHFUL
* sh_pt : For all real T, t: sh_T(t, t^2) = (t - T, (t - T)^2), where sh_T(p, q) = (p - T, q - 2Tp + T^2).
  AI reader verdict: FAITHFUL
* sh_inj : For every real T the map sh_T from R^2 to R^2 is injective.
  AI reader verdict: FAITHFUL
* field_system : Let K be a subfield of R that contains Q and has finite dimension over Q, and let N0 be a natural number. Then there are natural numbers N1, M1 >= N0, a number n, a finite set X of real numbers and n ellipses C_i with Q(X) = K that form an arithmetic system without extra rows. This means, with the columns {0, .., N1} and X and the rows 0, .., M1: 0 < x < N1 and x is not an integer for x in X; la, mu, rho > 0 for each C_i; (I1) C_i(x, z) > 0 for all real x, z with x >= N1 or z >= M1; (I2) each C_i is negative at some cell, and at a cell with C_i < 0 all C_j with j not i are positive; (I3) each function e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 that is 0 at the cells with C_i = 0 is a multiple of C_i; (I4) let a, b be maps from R to R^2, injective on the columns and on the rows, with a(k) = (k, k^2) for 0 <= k <= N1 and b(k) = (k, k^2) for 0 <= k <= M1. If for each i there are affine functions f, g with f(a(x)) + g(b(z)) = 0 at the cells with C_i = 0 and f(a(x)) + g(b(z)) > 0 at the cells with C_i > 0 and all C_j >= 0, then a(x) = (x, x^2) for all x in X. (In (I4) the unknown points are only assumed to be pairwise different, not in convex position.)
  AI reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

namespace PT4.Fld

/-- the point of the parabola with the parameter t -/
def pt (t : ℝ) : ℝ × ℝ := (t, t ^ 2)

/-- an ellipse F(x,z) = la (x-c)^2 + mu (z-d)^2 - rho -/
structure Ell where
  (la mu rho c d : ℝ)

/-- its equation -/
def Ell.F (w : Ell) (x z : ℝ) : ℝ := w.la * (x - w.c) ^ 2 + w.mu * (z - w.d) ^ 2 - w.rho

/-- an affine function on the plane -/
def aff (f : Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ := f 0 + f 1 * p.1 + f 2 * p.2

/-- the cap condition of an ellipse with centre row 0, seen from the columns in A; the rows are integers m and g(m, m^2) = q m + r m^2 -/
def Loc (A : Set ℝ) (a : ℝ → ℝ × ℝ) (w : Ell) : Prop :=
  ∃ (f : Fin 3 → ℝ) (q r : ℝ), (∀ x ∈ A, ∀ m : ℤ, w.F x m = 0 → aff f (a x) + q * m + r * m ^ 2 = 0) ∧ ∀ x ∈ A, 0 < w.F x 0 → 0 < aff f (a x)

/-- the conditions on one ellipse with centre row 0, relative to the columns B -/
structure OK (w : Ell) (B : Set ℝ) : Prop where
  la : 0 < w.la
  mu : 0 < w.mu
  rho : 0 < w.rho
  d : w.d = 0
  hole : ∃ x ∈ B, w.F x 0 < 0
  far : ∃ n : ℤ, (n : ℝ) ∈ B ∧ 0 < w.F n 0
  rank : ∀ e : Fin 5 → ℝ, (∀ x ∈ B, ∀ m : ℤ, w.F x m = 0 → e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * m + e 4 * m ^ 2 = 0) →
    ∃ k : ℝ, ∀ x z : ℝ, e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = k * w.F x z

theorem OK.mono {w : Ell} {B B' : Set ℝ} (h : OK w B) (hB : B ⊆ B') : OK w B' where
  la := h.la
  mu := h.mu
  rho := h.rho
  d := h.d
  hole := let ⟨x, h1, h2⟩ := h.hole; ⟨x, hB h1, h2⟩
  far := let ⟨n, h1, h2⟩ := h.far; ⟨n, hB h1, h2⟩
  rank := fun e he => h.rank e fun x hx m hm => he x (hB hx) m hm

/-! ## Chord caps -/
/-- the chord cap with the pair x, y in the row 0 and the pair u, v in the rows 1, -1 -/
noncomputable def chord (x y u v : ℝ) : Ell where
  la := 1
  mu := ((x - y) ^ 2 - (u - v) ^ 2) / 4
  rho := (x - y) ^ 2 / 4
  c := (x + y) / 2
  d := 0

theorem chord_F (x y u v s z : ℝ) :
    (chord x y u v).F s z = (s - (x + y) / 2) ^ 2 + ((x - y) ^ 2 - (u - v) ^ 2) / 4 * z ^ 2 - (x - y) ^ 2 / 4 := by
  simp only [chord, Ell.F]; ring

theorem exists_far (w : Ell) (hla : 0 < w.la) (hd : w.d = 0) : ∃ n : ℤ, 0 < w.F n 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|w.c| + |w.rho| / w.la + 1)
  refine ⟨n, ?_⟩
  have h1 := le_abs_self w.c
  have h2 : 0 ≤ |w.rho| / w.la := by positivity
  have h3 : |w.rho| / w.la + 1 < (n : ℝ) - w.c := by linarith
  have h4 : |w.rho| / w.la < ((n : ℝ) - w.c) ^ 2 := by nlinarith
  have h5 : |w.rho| < w.la * ((n : ℝ) - w.c) ^ 2 := by rwa [div_lt_iff₀ hla, mul_comm] at h4
  have h6 := le_abs_self w.rho
  simp only [Ell.F, hd, Int.cast_natCast]
  linarith

/-- two vectors that are both killed by a nonzero form are parallel -/
theorem par_of_form {f1 f2 u1 u2 v1 v2 : ℝ} (h1 : f1 * u1 + f2 * u2 = 0) (h2 : f1 * v1 + f2 * v2 = 0) (h : f1 ≠ 0 ∨ f2 ≠ 0) :
    u1 * v2 = u2 * v1 := by
  rcases h with h | h
  · apply mul_left_cancel₀ h; linear_combination v2 * h1 - u2 * h2
  · apply mul_left_cancel₀ h; linear_combination (-v1) * h1 + u1 * h2

/-- chord cap, long pair x, y: all conditions on one cap, and the lines a_x a_y and a_u a_v are parallel in every realization -/
theorem chord_ok {x y u v : ℝ} (h : x + y = u + v) (hlt : (u - v) ^ 2 < (x - y) ^ 2) {n : ℤ} (hn : 0 < (chord x y u v).F n 0)
    {B : Set ℝ} (hB : {x, y, u, v, (n : ℝ)} ⊆ B) : OK (chord x y u v) B := by
  have hx : x ∈ B := hB (by simp)
  have hy : y ∈ B := hB (by simp)
  have hu : u ∈ B := hB (by simp)
  have hv : v ∈ B := hB (by simp)
  have h0 : 0 ≤ (u - v) ^ 2 := sq_nonneg _
  refine ⟨by simp [chord], by simp only [chord]; linarith, by simp only [chord]; linarith, by simp [chord], ⟨u, hu, ?_⟩, ⟨n, hB (by simp), hn⟩, fun e he => ?_⟩
  · rw [chord_F, h]; nlinarith
  · have e1 := he x hx 0 (by rw [chord_F]; push_cast; ring)
    have e2 := he y hy 0 (by rw [chord_F]; push_cast; ring)
    have e3 := he u hu 1 (by rw [chord_F, h]; push_cast; ring)
    have e4 := he u hu (-1) (by rw [chord_F, h]; push_cast; ring)
    have e5 := he v hv 1 (by rw [chord_F, h]; push_cast; ring)
    push_cast at e1 e2 e3 e4 e5
    have h3 : e 3 = 0 := by linarith
    have hxy : x - y ≠ 0 := by rintro h'; rw [h'] at hlt; nlinarith
    have h1 : e 1 = -(e 2) * (x + y) := by
      apply mul_left_cancel₀ hxy; linear_combination e1 - e2
    have h4 : e 4 = e 2 * (((x - y) ^ 2 - (u - v) ^ 2) / 4) := by
      have hy' : y = u + v - x := by linarith
      rw [h1] at e1 e3; rw [h3] at e3; subst hy'; linear_combination e3 - e1
    refine ⟨e 2, fun s z => ?_⟩
    rw [chord_F, h3, h4, h1]; rw [h1] at e1; linear_combination e1

theorem chord_par {x y u v : ℝ} (h : x + y = u + v) {n : ℤ} (hn : 0 < (chord x y u v).F n 0) {A : Set ℝ} (hA : {x, y, u, v, (n : ℝ)} ⊆ A)
    {a : ℝ → ℝ × ℝ} (L : Loc A a (chord x y u v)) :
    ((a y).1 - (a x).1) * ((a v).2 - (a u).2) = ((a y).2 - (a x).2) * ((a v).1 - (a u).1) := by
  obtain ⟨f, q, r, L1, L2⟩ := L
  have e1 := L1 x (hA (by simp)) 0 (by rw [chord_F]; push_cast; ring)
  have e2 := L1 y (hA (by simp)) 0 (by rw [chord_F]; push_cast; ring)
  have e3 := L1 u (hA (by simp)) 1 (by rw [chord_F, h]; push_cast; ring)
  have e4 := L1 u (hA (by simp)) (-1) (by rw [chord_F, h]; push_cast; ring)
  have e5 := L1 v (hA (by simp)) 1 (by rw [chord_F, h]; push_cast; ring)
  have e6 := L2 n (hA (by simp)) hn
  push_cast at e1 e2 e3 e4 e5
  simp only [aff] at *
  refine par_of_form (f1 := f 1) (f2 := f 2) (by linarith) (by linarith) ?_
  by_contra hc
  obtain ⟨c1, c2⟩ : f 1 = 0 ∧ f 2 = 0 := by
    constructor <;> by_contra h' <;> exact hc (by tauto)
  rw [c1, c2] at e1 e3 e4 e6
  linarith

/-- for any two pairs with the same sum and four different columns there is a chord cap -/
theorem chord_ex {x y u v : ℝ} (h : x + y = u + v) (hxy : x ≠ y) (h1 : x ≠ u) (h2 : x ≠ v) :
    ∃ (w : Ell) (n : ℤ), OK w {x, y, u, v, (n : ℝ)} ∧ ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), {x, y, u, v, (n : ℝ)} ⊆ A → Loc A a w →
      ((a y).1 - (a x).1) * ((a v).2 - (a u).2) = ((a y).2 - (a x).2) * ((a v).1 - (a u).1) := by
  have hne : (x - y) ^ 2 ≠ (u - v) ^ 2 := by
    intro h'
    have : (x - u) * (x - v) = 0 := by
      have hy : y = u + v - x := by linarith
      subst hy; linear_combination h' / 4
    rcases mul_eq_zero.mp this with h' | h'
    · exact h1 (by linarith)
    · exact h2 (by linarith)
  rcases lt_or_gt_of_ne hne with hl | hl
  · obtain ⟨n, hn⟩ := exists_far (chord u v x y) (by simp [chord]) (by simp [chord])
    have hs : ({u, v, x, y, (n : ℝ)} : Set ℝ) = {x, y, u, v, (n : ℝ)} := by ext s; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    refine ⟨chord u v x y, n, chord_ok h.symm hl hn hs.subset, fun A a hA L => ?_⟩
    have := chord_par h.symm hn (hs.subset.trans hA) L
    linarith
  · obtain ⟨n, hn⟩ := exists_far (chord x y u v) (by simp [chord]) (by simp [chord])
    exact ⟨chord x y u v, n, chord_ok h hl hn subset_rfl, fun A a hA L => chord_par h hn hA L⟩

/-! ## Square caps -/
/-- the square cap: rim (-1, 5), (-1, -5), (P^2/2+1, 5), (P^2/2+1, -5), (P+1, 7), (P+1, -7), (1-P, 1), (1-P, -1) -/
noncomputable def sqc (P : ℝ) : Ell where
  la := 48 / (P * (P ^ 2 - 4))
  mu := 1
  rho := 48 / (P * (P ^ 2 - 4)) * (P ^ 2 / 4 + 1) ^ 2 + 25
  c := P ^ 2 / 4
  d := 0

theorem sqc_F (P s z : ℝ) : (sqc P).F s z = 48 / (P * (P ^ 2 - 4)) * ((s - P ^ 2 / 4) ^ 2 - (P ^ 2 / 4 + 1) ^ 2) + z ^ 2 - 25 := by
  simp only [sqc, Ell.F]; ring

theorem sqc_rim {P : ℝ} (hP : 2 < P) : (sqc P).F (-1) (5 : ℤ) = 0 ∧ (sqc P).F (-1) (-5 : ℤ) = 0 ∧ (sqc P).F (P ^ 2 / 2 + 1) (5 : ℤ) = 0 ∧
    (sqc P).F (P + 1) (7 : ℤ) = 0 ∧ (sqc P).F (-P + 1) (1 : ℤ) = 0 ∧ (sqc P).F (P + 1) 0 < 0 := by
  have h1 : P ≠ 0 := by linarith
  have h2 : P ^ 2 - 4 ≠ 0 := by nlinarith
  have h7 : (sqc P).F (P + 1) (7 : ℤ) = 0 := by rw [sqc_F]; push_cast; field_simp; ring
  refine ⟨?_, ?_, ?_, h7, ?_, ?_⟩
  · rw [sqc_F]; push_cast; ring
  · rw [sqc_F]; push_cast; ring
  · rw [sqc_F]; push_cast; ring
  · rw [sqc_F]; push_cast; field_simp; ring
  · rw [sqc_F] at h7 ⊢; push_cast at h7; linarith

theorem sqc_ok {P : ℝ} (hP : 2 < P) {n : ℤ} (hn : 0 < (sqc P).F n 0) {B : Set ℝ} (hB : {-1, P ^ 2 / 2 + 1, P + 1, -P + 1, (n : ℝ)} ⊆ B) :
    OK (sqc P) B := by
  have h0 : 0 < P * (P ^ 2 - 4) := mul_pos (by linarith) (by nlinarith)
  have hla : 0 < 48 / (P * (P ^ 2 - 4)) := by positivity
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sqc_rim hP
  refine ⟨hla, by simp [sqc], by simp only [sqc]; positivity, by simp [sqc], ⟨P + 1, hB (by simp), r6⟩, ⟨n, hB (by simp), hn⟩, fun e he => ?_⟩
  have e1 := he (-1) (hB (by simp)) 5 r1
  have e2 := he (-1) (hB (by simp)) (-5) r2
  have e3 := he _ (hB (by simp)) 5 r3
  have e4 := he (P + 1) (hB (by simp)) 7 r4
  push_cast at e1 e2 e3 e4
  have h3 : e 3 = 0 := by linarith
  have hR : P ^ 2 / 2 + 2 ≠ 0 := by positivity
  have h1 : e 1 = -(e 2) * (P ^ 2 / 2) := by
    apply mul_left_cancel₀ hR; linear_combination e3 - e1
  have h2 : e 2 * (P * (P ^ 2 - 4)) = 48 * e 4 := by
    rw [h1, h3] at e4 e1; linear_combination (-2) * e4 + 2 * e1
  have h2' : e 2 = e 4 * (48 / (P * (P ^ 2 - 4))) := by
    rw [mul_div_assoc', eq_div_iff h0.ne']; linarith
  refine ⟨e 4, fun s z => ?_⟩
  rw [sqc_F]
  rw [h3, h1] at e1
  have h0' : e 0 = -(e 2) * (P ^ 2 / 2 + 1) - 25 * e 4 := by linear_combination e1
  rw [h0', h1, h3, h2']; ring

/-- LEMMA M: the square cap forces r = p^2/2 in every realization -/
theorem sqc_rel {P : ℝ} (hP : 2 < P) {n : ℤ} (hn : 0 < (sqc P).F n 0) {A : Set ℝ} (hA : {-1, P ^ 2 / 2 + 1, P + 1, -P + 1, (n : ℝ)} ⊆ A)
    {a : ℝ → ℝ × ℝ} (L : Loc A a (sqc P)) {p r : ℝ} (a0 : a (-1) = pt (-1)) (a1 : a (P ^ 2 / 2 + 1) = pt (r + 1)) (a2 : a (P + 1) = pt (p + 1))
    (a3 : a (-P + 1) = pt (-p + 1)) (hne : r + 1 ≠ -1) : r = p ^ 2 / 2 := by
  obtain ⟨f, q, s, L1, L2⟩ := L
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sqc_rim hP
  have e1 := L1 (-1) (hA (by simp)) 5 r1
  have e2 := L1 (-1) (hA (by simp)) (-5) r2
  have e3 := L1 _ (hA (by simp)) 5 r3
  have e4 := L1 (P + 1) (hA (by simp)) 7 r4
  have e5 := L1 (-P + 1) (hA (by simp)) 1 r5
  have e6 := L2 n (hA (by simp)) hn
  rw [a0] at e1 e2; rw [a1] at e3; rw [a2] at e4; rw [a3] at e5
  simp only [aff, pt] at *
  push_cast at e1 e2 e3 e4 e5
  have hq : q = 0 := by linarith
  have hf : f 1 = -(f 2) * r := by
    have : r + 2 ≠ 0 := fun h => hne (by linarith)
    apply mul_left_cancel₀ this; linear_combination e3 - e1
  have key : f 2 * (r - p ^ 2 / 2) = 0 := by
    rw [hq, hf] at e1 e4 e5; linear_combination (-1 / 4) * (e4 + e5 - 2 * e1)
  rcases mul_eq_zero.mp key with h | h
  · exfalso
    rw [h] at hf
    have hf1 : f 1 = 0 := by rw [hf]; ring
    rw [h, hf1, hq] at e1 e4
    rw [h, hf1] at e6
    linarith
  · linarith

/-! ## Exclusion caps -/
/-- the chord cap on the integer columns i, i+1, i+2, i+3 forces the value of a column outside [i, i+3] to be outside [i, i+3] -/
theorem excl {i n : ℤ} (hn : 0 < (chord i (i + 3) (i + 1) (i + 2)).F n 0) {A : Set ℝ} (hA : {(i : ℝ), (i : ℝ) + 3, (i : ℝ) + 1, (i : ℝ) + 2, (n : ℝ)} ⊆ A)
    {a : ℝ → ℝ × ℝ} (L : Loc A a (chord i (i + 3) (i + 1) (i + 2))) (hint : ∀ k : ℤ, (k : ℝ) ∈ A → a k = pt k) {y s : ℝ} (hy : y ∈ A)
    (hy1 : 0 < (y - i) * (y - i - 3)) (ay : a y = pt s) : 0 < (s - i) * (s - i - 3) := by
  obtain ⟨f, q, r, L1, L2⟩ := L
  have e1 := L1 i (hA (by simp)) 0 (by rw [chord_F]; push_cast; ring)
  have e2 := L1 (i + 3) (hA (by simp)) 0 (by rw [chord_F]; push_cast; ring)
  have e3 := L2 n (hA (by simp)) hn
  have e4 := L2 y hy (by rw [chord_F]; nlinarith)
  have a1 := hint i (hA (by simp))
  have a2 := hint (i + 3) (by push_cast; exact hA (by simp))
  have a3 := hint n (hA (by simp))
  push_cast at a2
  rw [a1] at e1; rw [a2] at e2; rw [a3] at e3; rw [ay] at e4
  rw [chord_F] at hn
  simp only [aff, pt] at e1 e2 e3 e4
  push_cast at e1 e2
  have h1 : f 1 = -(f 2) * (2 * i + 3) := by linarith
  have h0 : f 0 = f 2 * (i * (i + 3)) := by rw [h1] at e1; linear_combination e1
  rw [h0, h1] at e3 e4
  have e3' : 0 < f 2 * (((n : ℝ) - i) * (n - i - 3)) := by linarith
  have e4' : 0 < f 2 * ((s - i) * (s - i - 3)) := by linarith
  have hn' : 0 < ((n : ℝ) - i) * (n - i - 3) := by nlinarith
  have hf : 0 < f 2 := by
    by_contra hc
    nlinarith
  exact (mul_pos_iff_of_pos_left hf).mp e4'

/-! ## The planar lemmas C and S -/
/-- LEMMA S: two lines with known directions through two different known points -/
theorem lemS {X : ℝ × ℝ} {y u v y2 u2 v2 t : ℝ} (h1 : ((pt y).1 - X.1) * ((pt v).2 - (pt u).2) = ((pt y).2 - X.2) * ((pt v).1 - (pt u).1))
    (h2 : ((pt y2).1 - X.1) * ((pt v2).2 - (pt u2).2) = ((pt y2).2 - X.2) * ((pt v2).1 - (pt u2).1)) (huv : u ≠ v) (huv2 : u2 ≠ v2) (hy : y ≠ y2)
    (e1 : t = u + v - y) (e2 : t = u2 + v2 - y2) : X = pt t := by
  obtain ⟨p, q⟩ := X
  simp only [pt] at *
  have g1 : q = p * t + p * y - y * t := by
    have : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    apply mul_left_cancel₀ this
    have hu : u = t + y - v := by linarith
    subst hu; linear_combination h1
  have g2 : q = p * t + p * y2 - y2 * t := by
    have : v2 - u2 ≠ 0 := sub_ne_zero.mpr huv2.symm
    apply mul_left_cancel₀ this
    have hu : u2 = t + y2 - v2 := by linarith
    subst hu; linear_combination h2
  have hp : p = t := by
    have : y - y2 ≠ 0 := sub_ne_zero.mpr hy
    apply mul_left_cancel₀ this; linear_combination g2 - g1
  subst hp
  rw [g1]; ext <;> simp; ring

/-- LEMMA C: three chord caps put two unknown points on the parabola -/
theorem lemC {X Y : ℝ × ℝ} (h : ∀ j : ℝ, j = 0 ∨ j = 1 ∨ j = 2 →
    (Y.1 - (pt (j - 1)).1) * (X.2 - (pt j).2) = (Y.2 - (pt (j - 1)).2) * (X.1 - (pt j).1)) : X = pt X.1 ∧ Y = pt (X.1 + 1) := by
  obtain ⟨u, y⟩ := X
  obtain ⟨v, w⟩ := Y
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  simp only [pt] at *
  have hv : v = u + 1 := by linear_combination (-1 / 2) * h0 + h1 - (1 / 2) * h2
  subst hv
  have hw : w = y + 2 * u + 1 := by linear_combination h1 - h0
  subst hw
  have hy : y = u ^ 2 := by linear_combination (1 / 2) * h0
  subst hy
  constructor <;> ext <;> simp; ring

/-! ## Systems of caps with centre row 0 -/
/-- the conditions on the unknown points a_x, x in A: different points, integer columns known, every cap of S -/
def Hyp (S : List Ell) (B A : Set ℝ) (a : ℝ → ℝ × ℝ) : Prop :=
  B ⊆ A ∧ Set.InjOn a A ∧ (∀ k : ℤ, (k : ℝ) ∈ A → a k = pt k) ∧ ∀ w ∈ S, Loc A a w

theorem Hyp.mono {S S' : List Ell} {B B' A : Set ℝ} {a : ℝ → ℝ × ℝ} (h : Hyp S' B' A a) (hS : S ⊆ S') (hB : B ⊆ B') : Hyp S B A a :=
  ⟨hB.trans h.1, h.2.1, h.2.2.1, fun w hw => h.2.2.2 w (hS hw)⟩

/-- the value of the column x is psi(t), where t is the value of the column al -/
def Ev (α : ℝ) (S : List Ell) (B : Set ℝ) (x : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ) (t : ℝ), Hyp S B A a → a α = pt t → a (α + 1) = pt (t + 1) → a x = pt (ψ t)

theorem Ev.mono {α : ℝ} {S S' : List Ell} {B B' : Set ℝ} {x : ℝ} {ψ : ℝ → ℝ} (h : Ev α S B x ψ) (hS : S ⊆ S') (hB : B ⊆ B') : Ev α S' B' x ψ :=
  fun A a t H => h A a t (H.mono hS hB)

variable (K : IntermediateField ℚ ℝ) (α : ℝ)

/-- a finite system in which each column has a value that is a function of t -/
def Inv (S : List Ell) (B : Set ℝ) : Prop :=
  B.Finite ∧ (∀ w ∈ S, OK w B) ∧ ∀ x ∈ B, x ∈ K ∧ ∃ ψ : ℝ → ℝ, ψ α = x ∧ Ev α S B x ψ

/-- the column x can be forced to have the value phi(t) -/
def D1 (x : ℝ) (φ : ℝ → ℝ) : Prop := φ α = x ∧ ∃ S B, Inv K α S B ∧ x ∈ B ∧ Ev α S B x φ

/-- a list of columns in one system -/
def DL (l : List (ℝ × (ℝ → ℝ))) : Prop := ∃ S B, Inv K α S B ∧ ∀ p ∈ l, p.2 α = p.1 ∧ p.1 ∈ B ∧ Ev α S B p.1 p.2

variable {K α}

theorem Inv.union {S S' : List Ell} {B B' : Set ℝ} (h : Inv K α S B) (h' : Inv K α S' B') : Inv K α (S ++ S') (B ∪ B') := by
  have s1 : S ⊆ S ++ S' := List.subset_append_left _ _
  have s2 : S' ⊆ S ++ S' := List.subset_append_right _ _
  refine ⟨h.1.union h'.1, fun w hw => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact (h.2.1 w hw).mono Set.subset_union_left
    · exact (h'.2.1 w hw).mono Set.subset_union_right
  · rcases hx with hx | hx
    · obtain ⟨h1, ψ, h2, h3⟩ := h.2.2 x hx
      exact ⟨h1, ψ, h2, h3.mono s1 Set.subset_union_left⟩
    · obtain ⟨h1, ψ, h2, h3⟩ := h'.2.2 x hx
      exact ⟨h1, ψ, h2, h3.mono s2 Set.subset_union_right⟩

/-- new caps and new columns -/
theorem Inv.extend {S S' : List Ell} {B B' : Set ℝ} (h : Inv K α S B) (f : B'.Finite) (ok : ∀ w ∈ S', OK w (B ∪ B'))
    (h' : ∀ x ∈ B', x ∈ K ∧ ∃ ψ : ℝ → ℝ, ψ α = x ∧ Ev α (S ++ S') (B ∪ B') x ψ) : Inv K α (S ++ S') (B ∪ B') := by
  refine ⟨h.1.union f, fun w hw => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact (h.2.1 w hw).mono Set.subset_union_left
    · exact ok w hw
  · rcases hx with hx | hx
    · obtain ⟨h1, ψ, h2, h3⟩ := h.2.2 x hx
      exact ⟨h1, ψ, h2, h3.mono (List.subset_append_left _ _) Set.subset_union_left⟩
    · exact h' x hx

theorem Inv.nil : Inv K α [] ∅ := ⟨Set.finite_empty, by simp, by simp⟩

theorem DL.nil : DL K α [] := ⟨[], ∅, Inv.nil, by simp⟩

theorem DL.cons {x : ℝ} {φ : ℝ → ℝ} {l : List (ℝ × (ℝ → ℝ))} (h : D1 K α x φ) (hl : DL K α l) : DL K α ((x, φ) :: l) := by
  obtain ⟨h0, S, B, h1, h2, h3⟩ := h
  obtain ⟨S', B', h1', h2'⟩ := hl
  refine ⟨S ++ S', B ∪ B', h1.union h1', fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨h0, .inl h2, h3.mono (List.subset_append_left _ _) Set.subset_union_left⟩
  · obtain ⟨a, b, c⟩ := h2' p hp
    exact ⟨a, .inr b, c.mono (List.subset_append_right _ _) Set.subset_union_right⟩

theorem D1.congr {x x' : ℝ} {φ φ' : ℝ → ℝ} (h : D1 K α x φ) (hx : x = x') (hφ : ∀ t, φ t = φ' t) : D1 K α x' φ' := by
  obtain rfl : φ = φ' := funext hφ
  subst hx; exact h

theorem Ev.int (S : List Ell) {B : Set ℝ} (n : ℤ) (hn : (n : ℝ) ∈ B) : Ev α S B n (fun _ => n) :=
  fun _ _ _ H _ _ => H.2.2.1 n (H.1 hn)

theorem intK (n : ℤ) : (n : ℝ) ∈ K := intCast_mem K n

theorem D1.int (n : ℤ) : D1 K α n (fun _ => n) := by
  refine ⟨rfl, [], {(n : ℝ)}, ⟨Set.finite_singleton _, by simp, fun x hx => ?_⟩, rfl, Ev.int _ n rfl⟩
  obtain rfl := hx
  exact ⟨intK n, _, rfl, Ev.int _ n rfl⟩

theorem D1.base (hα : α ∈ K) : D1 K α α id := by
  refine ⟨rfl, [], {α, α + 1}, ⟨by simp, by simp, fun x hx => ?_⟩, by simp, fun A a t _ h _ => h⟩
  rcases hx with rfl | hx
  · exact ⟨hα, id, rfl, fun A a t _ h _ => h⟩
  · obtain rfl := hx
    exact ⟨add_mem hα (one_mem K), fun t => t + 1, rfl, fun A a t _ _ h => h⟩

/-- LEMMA S for systems: two chord caps give a new column -/
theorem D1.chord {x y u v y2 u2 v2 : ℝ} {φ φy φu φv φy2 φu2 φv2 : ℝ → ℝ} (hy : D1 K α y φy) (hu : D1 K α u φu) (hv : D1 K α v φv)
    (hy2 : D1 K α y2 φy2) (hu2 : D1 K α u2 φu2) (hv2 : D1 K α v2 φv2) (e : x + y = u + v) (e2 : x + y2 = u2 + v2)
    (a1 : x ≠ y) (a2 : u ≠ v) (a3 : x ≠ u) (a4 : x ≠ v) (b1 : x ≠ y2) (b2 : u2 ≠ v2) (b3 : x ≠ u2) (b4 : x ≠ v2) (hyy : y ≠ y2)
    (hφ : ∀ t, φ t = φu t + φv t - φy t) (hφ2 : ∀ t, φ t = φu2 t + φv2 t - φy2 t) : D1 K α x φ := by
  obtain ⟨S, B, I, h⟩ := DL.cons hy (DL.cons hu (DL.cons hv (DL.cons hy2 (DL.cons hu2 (DL.cons hv2 DL.nil)))))
  obtain ⟨c1, m1, E1⟩ := h (y, φy) (by simp)
  obtain ⟨c2, m2, E2⟩ := h (u, φu) (by simp)
  obtain ⟨c3, m3, E3⟩ := h (v, φv) (by simp)
  obtain ⟨c4, m4, E4⟩ := h (y2, φy2) (by simp)
  obtain ⟨c5, m5, E5⟩ := h (u2, φu2) (by simp)
  obtain ⟨c6, m6, E6⟩ := h (v2, φv2) (by simp)
  simp only at c1 c2 c3 c4 c5 c6 m1 m2 m3 m4 m5 m6 E1 E2 E3 E4 E5 E6
  obtain ⟨w1, n1, o1, p1⟩ := chord_ex e a1 a3 a4
  obtain ⟨w2, n2, o2, p2⟩ := chord_ex e2 b1 b3 b4
  have hxa : φ α = x := by rw [hφ, c1, c2, c3]; linarith
  have hB1 : ({x, y, u, v, (n1 : ℝ)} : Set ℝ) ⊆ B ∪ {x, (n1 : ℝ), (n2 : ℝ)} := by
    rintro s (rfl | rfl | rfl | rfl | rfl) <;> simp [*]
  have hB2 : ({x, y2, u2, v2, (n2 : ℝ)} : Set ℝ) ⊆ B ∪ {x, (n1 : ℝ), (n2 : ℝ)} := by
    rintro s (rfl | rfl | rfl | rfl | rfl) <;> simp [*]
  have key : Ev α (S ++ [w1, w2]) (B ∪ {x, (n1 : ℝ), (n2 : ℝ)}) x φ := by
    intro A a t H g g'
    have H' : Hyp S B A a := H.mono (List.subset_append_left _ _) Set.subset_union_left
    have q1 := p1 A a (hB1.trans H.1) (H.2.2.2 w1 (by simp))
    have q2 := p2 A a (hB2.trans H.1) (H.2.2.2 w2 (by simp))
    rw [E1 A a t H' g g', E2 A a t H' g g', E3 A a t H' g g'] at q1
    rw [E4 A a t H' g g', E5 A a t H' g g', E6 A a t H' g g'] at q2
    have ne : ∀ {r s : ℝ} {ψ χ : ℝ → ℝ}, r ∈ B → s ∈ B → Ev α S B r ψ → Ev α S B s χ → r ≠ s → ψ t ≠ χ t := by
      intro r s ψ χ hr hs h1 h2 hrs h12
      refine hrs (H.2.1 (H'.1 hr) (H'.1 hs) ?_)
      rw [h1 A a t H' g g', h2 A a t H' g g', h12]
    exact lemS q1 q2 (ne m2 m3 E2 E3 a2) (ne m5 m6 E5 E6 b2) (ne m1 m4 E1 E4 hyy) (hφ t) (hφ2 t)
  refine ⟨hxa, S ++ [w1, w2], B ∪ {x, (n1 : ℝ), (n2 : ℝ)}, I.extend (by simp) (fun w hw => ?_) (fun s hs => ?_), by simp, key⟩
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact o1.mono hB1
    · obtain rfl := List.mem_singleton.mp hw
      exact o2.mono hB2
  · rcases hs with rfl | rfl | hs
    · refine ⟨?_, φ, hxa, key⟩
      have : s = u + v - y := by linarith
      rw [this]
      exact sub_mem (add_mem (I.2.2 u m2).1 (I.2.2 v m3).1) (I.2.2 y m1).1
    · exact ⟨intK n1, _, rfl, Ev.int _ n1 (by simp)⟩
    · obtain rfl := hs
      exact ⟨intK n2, _, rfl, Ev.int _ n2 (by simp)⟩

/-- there are integers as large as you like outside a finite list -/
theorem avoid (p q r : ℝ) : ∃ n : ℤ, ∀ m : ℤ, n ≤ m → (m : ℝ) ≠ p ∧ (m : ℝ) ≠ q ∧ (m : ℝ) ≠ r := by
  obtain ⟨n, hn⟩ := exists_int_gt (max p (max q r))
  refine ⟨n, fun m hm => ?_⟩
  have h1 : (n : ℝ) ≤ m := by exact_mod_cast hm
  have h2 := le_max_left p (max q r)
  have h3 := le_max_right p (max q r)
  have h4 := le_max_left q r
  have h5 := le_max_right q r
  exact ⟨by linarith |> ne_of_gt, by linarith |> ne_of_gt, by linarith |> ne_of_gt⟩

theorem D1.shift {s : ℝ} {φ : ℝ → ℝ} (h : D1 K α s φ) (k : ℤ) : D1 K α (s + k) (fun t => φ t + k) := by
  by_cases hs : ∃ n : ℤ, s = n
  · obtain ⟨n, rfl⟩ := hs
    obtain ⟨h0, S, B, I, hB, E⟩ := h
    have key : Ev α (S ++ []) (B ∪ {(n : ℝ) + k}) ((n : ℝ) + k) (fun t => φ t + k) := by
      intro A a t H g g'
      have H' : Hyp S B A a := H.mono (List.subset_append_left _ _) Set.subset_union_left
      have e1 := E A a t H' g g'
      rw [H.2.2.1 n (H'.1 hB)] at e1
      have e2 : (n : ℝ) = φ t := congrArg Prod.fst e1
      have e3 := H.2.2.1 (n + k) (by push_cast; exact H.1 (by simp))
      push_cast at e3
      rw [e3, e2]
    refine ⟨by simp [h0], S ++ [], B ∪ {(n : ℝ) + k}, I.extend (by simp) (by simp) (fun x hx => ?_), by simp, key⟩
    obtain rfl := hx
    exact ⟨by exact_mod_cast intK (n + k), _, by simp [h0], key⟩
  · by_cases hk : k = 0
    · subst hk; exact h.congr (by simp) (by simp)
    · have hs' : ∀ n : ℤ, s ≠ n := fun n hn => hs ⟨n, hn⟩
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      refine D1.chord (x := s + k) (D1.int 0) h (D1.int k) (D1.int 1) h (D1.int (k + 1)) (by push_cast; ring) (by push_cast; ring)
        ?_ (hs' k) ?_ ?_ ?_ (hs' (k + 1)) ?_ ?_ (by norm_num) (fun t => by push_cast; ring) (fun t => by push_cast; ring)
      · intro h'; exact hs' (-k) (by push_cast at *; linarith)
      · intro h'; exact hk' (by linarith)
      · intro h'; exact hs' 0 (by push_cast; linarith)
      · intro h'; exact hs' (1 - k) (by push_cast at *; linarith)
      · intro h'; exact hk' (by linarith)
      · intro h'; exact hs' 1 (by push_cast at *; linarith)

theorem D1.add {u v : ℝ} {φ χ : ℝ → ℝ} (hu : D1 K α u φ) (hv : D1 K α v χ) : D1 K α (u + v) (fun t => φ t + χ t) := by
  obtain ⟨i, hi⟩ : ∃ i : ℤ, (i : ℝ) ≠ v := by
    by_cases h : v = 0
    · exact ⟨1, by rw [h]; simp⟩
    · exact ⟨0, by simpa using Ne.symm h⟩
  obtain ⟨l, hl⟩ := avoid (u + v - i) (u - v + i) u
  obtain ⟨p1, p2, p3⟩ := hl l le_rfl
  obtain ⟨q1, q2, q3⟩ := hl (l + 1) (by omega)
  push_cast at q1 q2 q3
  refine D1.chord (x := u + v) (D1.int (i + l)) (hu.shift i) (hv.shift l) (D1.int (i + (l + 1))) (hu.shift i) (hv.shift (l + 1))
    (by push_cast; ring) (by push_cast; ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun t => by push_cast; ring) (fun t => by push_cast; ring)
  · intro h; exact p1 (by push_cast at h; linarith)
  · intro h; exact p2 (by linarith)
  · intro h; exact hi (by linarith)
  · intro h; exact p3 (by linarith)
  · intro h; exact q1 (by push_cast at h; linarith)
  · intro h; exact q2 (by push_cast at h; linarith)
  · intro h; exact hi (by linarith)
  · intro h; exact q3 (by push_cast at h; linarith)
  · push_cast; intro h; linarith

theorem D1.neg {v : ℝ} {φ : ℝ → ℝ} (hv : D1 K α v φ) : D1 K α (-v) (fun t => -φ t) := by
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (j : ℝ) ≠ -v := by
    by_cases h : -v = 0
    · exact ⟨1, by rw [h]; simp⟩
    · exact ⟨0, by simpa using Ne.symm h⟩
  obtain ⟨l, hl⟩ := avoid (-2 * v) (2 * j) (j - v)
  obtain ⟨p1, p2, p3⟩ := hl l le_rfl
  obtain ⟨q1, q2, q3⟩ := hl (l + 1) (by omega)
  push_cast at q1 q2 q3
  refine D1.chord (x := -v) (hv.shift l) (D1.int j) (D1.int (l - j)) (hv.shift (l + 1)) (D1.int j) (D1.int (l + 1 - j))
    (by push_cast; ring) (by push_cast; ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun t => by push_cast; ring) (fun t => by push_cast; ring)
  · intro h; exact p1 (by linarith)
  · intro h; exact p2 (by push_cast at h; linarith)
  · intro h; exact hj h.symm
  · intro h; exact p3 (by push_cast at h; linarith)
  · intro h; exact q1 (by push_cast at h; linarith)
  · intro h; exact q2 (by push_cast at h; linarith)
  · intro h; exact hj h.symm
  · intro h; exact q3 (by push_cast at h; linarith)
  · push_cast; intro h; linarith

theorem D1.nsmul {v : ℝ} {φ : ℝ → ℝ} (hv : D1 K α v φ) (n : ℕ) : D1 K α (n * v) (fun t => n * φ t) := by
  induction n with
  | zero => exact (D1.int 0).congr (by simp) (by simp)
  | succ n ih => exact (ih.add hv).congr (by push_cast; ring) (fun t => by push_cast; ring)

/-- LEMMA C for systems: a finite system that puts the columns R and R+1 on the parabola -/
theorem newpt {R : ℝ} (hR : R ∈ K) : ∃ (S : List Ell) (B : Set ℝ), B.Finite ∧ (∀ w ∈ S, OK w B) ∧ R ∈ B ∧ R + 1 ∈ B ∧
    (∀ x ∈ B, x ∈ K ∧ (x = R ∨ x = R + 1 ∨ ∃ n : ℤ, x = n)) ∧
    ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), Hyp S B A a → ∃ r, a R = pt r ∧ a (R + 1) = pt (r + 1) := by
  by_cases hs : ∃ n : ℤ, R = n
  · obtain ⟨n, rfl⟩ := hs
    refine ⟨[], {(n : ℝ), (n : ℝ) + 1}, by simp, by simp, by simp, by simp, ?_, fun A a H => ⟨n, H.2.2.1 n (H.1 (by simp)), ?_⟩⟩
    · rintro x (rfl | hx)
      · exact ⟨intK n, .inl rfl⟩
      · obtain rfl := hx
        exact ⟨by exact_mod_cast intK (n + 1), .inr (.inl rfl)⟩
    · have := H.2.2.1 (n + 1) (by push_cast; exact H.1 (by simp))
      push_cast at this; exact this
  · have hs' : ∀ n : ℤ, R ≠ n := fun n hn => hs ⟨n, hn⟩
    have ex : ∀ j : ℤ, ∃ (w : Ell) (n : ℤ), OK w {((j : ℝ) - 1), R + 1, (j : ℝ), R, (n : ℝ)} ∧ ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ),
        {((j : ℝ) - 1), R + 1, (j : ℝ), R, (n : ℝ)} ⊆ A → Loc A a w →
        ((a (R + 1)).1 - (a (j - 1)).1) * ((a R).2 - (a j).2) = ((a (R + 1)).2 - (a (j - 1)).2) * ((a R).1 - (a j).1) := fun j =>
      chord_ex (by ring) (fun h => hs' (j - 2) (by push_cast; linarith)) (by linarith) (fun h => hs' (j - 1) (by push_cast; linarith))
    choose w n ok par using ex
    let B : Set ℝ := {R, R + 1, ((-1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ), ((2 : ℤ) : ℝ), (n 0 : ℝ), (n 1 : ℝ), (n 2 : ℝ)}
    have b0 : ({(((0 : ℤ) : ℝ) - 1), R + 1, ((0 : ℤ) : ℝ), R, (n 0 : ℝ)} : Set ℝ) ⊆ B := by
      rintro s (rfl | rfl | rfl | rfl | rfl) <;> simp [B]
    have b1 : ({(((1 : ℤ) : ℝ) - 1), R + 1, ((1 : ℤ) : ℝ), R, (n 1 : ℝ)} : Set ℝ) ⊆ B := by
      rintro s (rfl | rfl | rfl | rfl | rfl) <;> simp [B]
    have b2 : ({(((2 : ℤ) : ℝ) - 1), R + 1, ((2 : ℤ) : ℝ), R, (n 2 : ℝ)} : Set ℝ) ⊆ B := by
      rintro s (rfl | rfl | rfl | rfl | rfl) <;> norm_num [B]
    refine ⟨[w 0, w 1, w 2], B, by simp [B], ?_, by simp [B], by simp [B], ?_, fun A a H => ?_⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact (ok 0).mono b0
      · exact (ok 1).mono b1
      · exact (ok 2).mono b2
    · rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx)
      · exact ⟨hR, .inl rfl⟩
      · exact ⟨add_mem hR (one_mem K), .inr (.inl rfl)⟩
      all_goals first
        | exact ⟨intK _, .inr (.inr ⟨_, rfl⟩)⟩
        | (obtain rfl := hx; exact ⟨intK _, .inr (.inr ⟨_, rfl⟩)⟩)
    · have q0 := par 0 A a (b0.trans H.1) (H.2.2.2 _ (by simp))
      have q1 := par 1 A a (b1.trans H.1) (H.2.2.2 _ (by simp))
      have q2 := par 2 A a (b2.trans H.1) (H.2.2.2 _ (by simp))
      have z0 := H.2.2.1 (-1) (H.1 (by simp [B]))
      have z1 := H.2.2.1 0 (H.1 (by simp [B]))
      have z2 := H.2.2.1 1 (H.1 (by simp [B]))
      have z3 := H.2.2.1 2 (H.1 (by simp [B]))
      refine ⟨(a R).1, lemC fun j hj => ?_⟩
      rcases hj with rfl | rfl | rfl
      · push_cast at q0 z0 z1
        rw [zero_sub, z0, z1] at q0
        rw [zero_sub]; exact q0
      · push_cast at q1 z1 z2
        rw [sub_self, z1, z2] at q1
        rw [sub_self]; exact q1
      · push_cast at q2 z2 z3
        rw [show (2 : ℝ) - 1 = 1 by norm_num, z2, z3] at q2
        rw [show (2 : ℝ) - 1 = 1 by norm_num]; exact q2

/-- LEMMA M for systems, P > 2 -/
theorem D1.half2 {P : ℝ} {φ : ℝ → ℝ} (h : D1 K α P φ) (hP : 2 < P) : D1 K α (P ^ 2 / 2) (fun t => φ t ^ 2 / 2) := by
  obtain ⟨S, B, I, hl⟩ := DL.cons (h.shift 1) (DL.cons (h.neg.shift 1) (DL.cons (D1.int (-1)) DL.nil))
  obtain ⟨c1, m1, E1⟩ := hl (P + (1 : ℤ), fun t => φ t + (1 : ℤ)) (by simp)
  obtain ⟨c2, m2, E2⟩ := hl (-P + (1 : ℤ), fun t => -φ t + (1 : ℤ)) (by simp)
  obtain ⟨c3, m3, E3⟩ := hl (((-1 : ℤ) : ℝ), fun _ => ((-1 : ℤ) : ℝ)) (by simp)
  simp only [Int.cast_one, Int.cast_neg] at c1 c2 c3 m1 m2 m3 E1 E2 E3
  have hc : φ α = P := by linarith
  have hPK : P ∈ K := by
    have := sub_mem (I.2.2 _ m1).1 (one_mem K)
    simpa using this
  have hRK : P ^ 2 / 2 ∈ K := div_mem (pow_mem hPK 2) (by exact_mod_cast intK 2)
  obtain ⟨S', B', f', ok', r1, r2, cov, new⟩ := newpt hRK
  have hpos : 0 < P * (P ^ 2 - 4) := mul_pos (by linarith) (by nlinarith)
  obtain ⟨n, hn⟩ := exists_far (sqc P) (by simp only [sqc]; positivity) (by simp [sqc])
  let B1 : Set ℝ := B' ∪ {(n : ℝ)}
  let S1 : List Ell := sqc P :: S'
  have hB : ({-1, P ^ 2 / 2 + 1, P + 1, -P + 1, (n : ℝ)} : Set ℝ) ⊆ B ∪ B1 := by
    rintro s (rfl | rfl | rfl | rfl | rfl)
    · exact .inl m3
    · exact .inr (.inl r2)
    · exact .inl m1
    · exact .inl m2
    · exact .inr (.inr rfl)
  have key : ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ) (t : ℝ), Hyp (S ++ S1) (B ∪ B1) A a → a α = pt t → a (α + 1) = pt (t + 1) →
      a (P ^ 2 / 2) = pt (φ t ^ 2 / 2) ∧ a (P ^ 2 / 2 + 1) = pt (φ t ^ 2 / 2 + 1) := by
    intro A a t H g g'
    have H' : Hyp S B A a := H.mono (List.subset_append_left _ _) Set.subset_union_left
    have H2 : Hyp S' B' A a := H.mono (fun w hw => by simp [S1, hw]) (fun x hx => .inr (.inl hx))
    obtain ⟨r, a1, a2⟩ := new A a H2
    have e1 := E1 A a t H' g g'
    have e2 := E2 A a t H' g g'
    have e3 := E3 A a t H' g g'
    have hne : r + 1 ≠ -1 := by
      intro hr
      have : a (P ^ 2 / 2 + 1) = a (-1) := by rw [a2, e3, hr]
      have := H.2.1 (H2.1 r2) (H'.1 m3) this
      nlinarith
    have hr := sqc_rel hP hn (hB.trans H.1) (H.2.2.2 (sqc P) (by simp [S1])) e3 a2 e1 e2 hne
    rw [← hr]; exact ⟨a1, a2⟩
  refine ⟨by simp only [hc], S ++ S1, B ∪ B1, I.extend (f'.union (Set.finite_singleton _)) (fun w hw => ?_) (fun x hx => ?_), .inr (.inl r1), fun A a t H g g' => (key A a t H g g').1⟩
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact sqc_ok hP hn hB
    · exact (ok' w hw).mono (fun x hx => .inr (.inl hx))
  · rcases hx with hx | hx
    · refine ⟨(cov x hx).1, ?_⟩
      rcases (cov x hx).2 with rfl | rfl | ⟨k, rfl⟩
      · exact ⟨fun t => φ t ^ 2 / 2, by simp only [hc], fun A a t H g g' => (key A a t H g g').1⟩
      · exact ⟨fun t => φ t ^ 2 / 2 + 1, by simp only [hc], fun A a t H g g' => (key A a t H g g').2⟩
      · exact ⟨_, rfl, Ev.int _ k (.inr (.inl hx))⟩
    · obtain rfl := hx
      exact ⟨intK n, _, rfl, Ev.int _ n (.inr (.inr rfl))⟩

theorem D1.half {P : ℝ} {φ : ℝ → ℝ} (h : D1 K α P φ) : D1 K α (P ^ 2 / 2) (fun t => φ t ^ 2 / 2) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 - P)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 := (h.shift (2 * k : ℕ)).half2 (by push_cast; linarith)
  have h2 := (h1.add (h.nsmul (2 * k)).neg).add (D1.int (-(2 * k ^ 2 : ℕ)))
  exact h2.congr (by push_cast; ring) (fun t => by push_cast; ring)

theorem D1.mul {u v : ℝ} {φ χ : ℝ → ℝ} (hu : D1 K α u φ) (hv : D1 K α v χ) : D1 K α (u * v) (fun t => φ t * χ t) :=
  (((hu.add hv).half.add hu.half.neg).add hv.half.neg).congr (by ring) (fun t => by ring)

open Polynomial in
theorem D1.poly (hα : α ∈ K) (p : ℤ[X]) : D1 K α (aeval α p) (fun t => aeval t p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.add hq).congr (by simp) (by simp)
  | monomial n c =>
    have hpow : D1 K α (α ^ n) (fun t => t ^ n) := by
      induction n with
      | zero => exact (D1.int 1).congr (by simp) (by simp)
      | succ n ih => exact (ih.mul (D1.base hα)).congr (by ring) (fun t => by simp only [id]; ring)
    exact ((D1.int c).mul hpow).congr (by simp [aeval_monomial]) (by simp [aeval_monomial])

/-! ## The choice of the root by caps -/
theorem excl_sys (hα : α ∈ K) {β : ℝ} (hβ : β ≠ α) : ∃ S B, Inv K α S B ∧
    ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ) (t : ℝ), Hyp S B A a → a α = pt t → a (α + 1) = pt (t + 1) → t ≠ β := by
  have hpos : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hβ.symm)
  obtain ⟨m, hm⟩ := exists_nat_gt (5 / |α - β|)
  have hm' : 5 < m * |α - β| := by rwa [div_lt_iff₀ hpos] at hm
  obtain ⟨-, S, B, I, hB, E⟩ := (D1.base (K := K) hα).nsmul m
  let i : ℤ := ⌊(m : ℝ) * β⌋ - 1
  have i1 : (i : ℝ) + 1 ≤ m * β := by simp only [i]; push_cast; linarith [Int.floor_le ((m : ℝ) * β)]
  have i2 : (m : ℝ) * β < i + 2 := by simp only [i]; push_cast; linarith [Int.lt_floor_add_one ((m : ℝ) * β)]
  have out : 0 < ((m : ℝ) * α - i) * (m * α - i - 3) := by
    have h5 : 5 < |(m : ℝ) * α - m * β| := by rw [← mul_sub, abs_mul, Nat.abs_cast]; exact hm'
    rcases lt_abs.mp h5 with h | h
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := exists_far (chord i (i + 3) (i + 1) (i + 2)) (by simp [chord]) (by simp [chord])
  let B' : Set ℝ := {(i : ℝ), (i : ℝ) + 3, (i : ℝ) + 1, (i : ℝ) + 2, (n : ℝ)}
  refine ⟨S ++ [chord i (i + 3) (i + 1) (i + 2)], B ∪ B', I.extend (by simp [B']) ?_ ?_, fun A a t H g g' ht => ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact chord_ok (by ring) (by norm_num) hn (fun x hx => .inr hx)
  · intro x hx
    have hx' : ∃ k : ℤ, x = k := by
      rcases hx with rfl | rfl | rfl | rfl | hx
      · exact ⟨i, rfl⟩
      · exact ⟨i + 3, by push_cast; rfl⟩
      · exact ⟨i + 1, by push_cast; rfl⟩
      · exact ⟨i + 2, by push_cast; rfl⟩
      · exact ⟨n, hx⟩
    obtain ⟨k, rfl⟩ := hx'
    exact ⟨intK k, _, rfl, Ev.int _ k (.inr hx)⟩
  · have H' : Hyp S B A a := H.mono (List.subset_append_left _ _) Set.subset_union_left
    have e := E A a t H' g g'
    have := excl hn (fun x hx => H.1 (.inr hx)) (H.2.2.2 _ (by simp)) H.2.2.1 (H'.1 hB) out e
    subst ht
    simp only [id] at this
    nlinarith

theorem excl_all (hα : α ∈ K) (T : Finset ℝ) : ∃ S B, Inv K α S B ∧
    ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ) (t : ℝ), Hyp S B A a → a α = pt t → a (α + 1) = pt (t + 1) → t ∈ T → t = α := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨[], ∅, Inv.nil, by simp⟩
  | insert β T _ ih =>
    obtain ⟨S, B, I, h⟩ := ih
    by_cases hβ : β = α
    · refine ⟨S, B, I, fun A a t H g g' ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hβ
      · exact h A a t H g g' ht
    · obtain ⟨S', B', I', h'⟩ := excl_sys hα hβ
      refine ⟨S ++ S', B ∪ B', I.union I', fun A a t H g g' ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact absurd rfl (h' A a t (H.mono (List.subset_append_right _ _) Set.subset_union_right) g g')
      · exact h A a t (H.mono (List.subset_append_left _ _) Set.subset_union_left) g g' ht

open Polynomial in
/-- the whole system with centre rows 0: every realization has all columns on the parabola in their places -/
theorem rigid (hα : α ∈ K) {p : ℤ[X]} (hp : p ≠ 0) (h0 : aeval α p = 0) : ∃ (S : List Ell) (B : Set ℝ), B.Finite ∧ (∀ w ∈ S, OK w B) ∧ (∀ x ∈ B, x ∈ K) ∧
    α ∈ B ∧ ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), Hyp S B A a → ∀ x ∈ B, a x = pt x := by
  obtain ⟨-, S1, B1, I1, m1, E1⟩ := D1.poly hα p
  obtain ⟨S2, B2, I2, h2⟩ := excl_all hα ((p.map (Int.castRingHom ℝ)).roots.toFinset)
  obtain ⟨S3, B3, f3, ok3, r1, r2, cov, new⟩ := newpt hα
  have I := I1.union I2
  have hS3 : S3 ⊆ (S1 ++ S2) ++ S3 := List.subset_append_right _ _
  have J : Inv K α ((S1 ++ S2) ++ S3) ((B1 ∪ B2) ∪ B3) := by
    refine I.extend f3 (fun w hw => (ok3 w hw).mono Set.subset_union_right) (fun x hx => ⟨(cov x hx).1, ?_⟩)
    rcases (cov x hx).2 with rfl | rfl | ⟨k, rfl⟩
    · exact ⟨id, rfl, fun A a t _ g _ => g⟩
    · exact ⟨fun t => t + 1, rfl, fun A a t _ _ g => g⟩
    · exact ⟨_, rfl, Ev.int _ k (.inr hx)⟩
  refine ⟨_, _, J.1, J.2.1, fun x hx => (J.2.2 x hx).1, .inr r1, fun A a H x hx => ?_⟩
  obtain ⟨t, g, g'⟩ := new A a (H.mono hS3 Set.subset_union_right)
  have H1 : Hyp S1 B1 A a := H.mono (fun w hw => by simp [hw]) (fun x hx => .inl (.inl hx))
  have H2 : Hyp S2 B2 A a := H.mono (fun w hw => by simp [hw]) (fun x hx => .inl (.inr hx))
  have e := E1 A a t H1 g g'
  rw [h0] at e m1
  have e' := H.2.2.1 0 (by push_cast; exact H1.1 m1)
  push_cast at e'
  rw [e'] at e
  have ht : aeval t p = 0 := (congrArg Prod.fst e).symm
  have hroot : t ∈ (p.map (Int.castRingHom ℝ)).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots']
    refine ⟨(Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hp, ?_⟩
    rw [IsRoot, eval_map]; exact ht
  obtain rfl := h2 A a t H2 g g' hroot
  obtain ⟨-, ψ, h3, h4⟩ := J.2.2 x hx
  rw [h4 A a t H g g', h3]

/-- the columns (or rows): the integers 0, .., N and the extra numbers X -/
def Cols (N : ℕ) (X : Finset ℝ) : Set ℝ := {x | x ∈ X ∨ ∃ k : ℕ, k ≤ N ∧ x = k}

/-- ARITHMETIC SYSTEM (conditions (I1) to (I4)). The caps are the ellipses C i. The hole of C i: cells with F < 0; the rim: cells with F = 0.
In I4 the convex position (ii) of the unknown points is replaced by its consequence "the points are pairwise different", so I4 here is stronger. -/
structure ArithSys (N1 M1 : ℕ) (X Z : Finset ℝ) {n : ℕ} (C : Fin n → Ell) : Prop where
  hX : ∀ x ∈ X, 0 < x ∧ x < N1 ∧ ∀ k : ℤ, x ≠ k
  hZ : ∀ z ∈ Z, 0 < z ∧ z < M1 ∧ ∀ k : ℤ, z ≠ k
  ell : ∀ i, 0 < (C i).la ∧ 0 < (C i).mu ∧ 0 < (C i).rho
  I1 : ∀ i, ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1 : ℝ) ≤ z → 0 < (C i).F x z
  I2hole : ∀ i, ∃ x ∈ Cols N1 X, ∃ z ∈ Cols M1 Z, (C i).F x z < 0
  I2 : ∀ i j, i ≠ j → ∀ x ∈ Cols N1 X, ∀ z ∈ Cols M1 Z, (C i).F x z < 0 → 0 < (C j).F x z
  I3 : ∀ i, ∀ e : Fin 5 → ℝ, (∀ x ∈ Cols N1 X, ∀ z ∈ Cols M1 Z, (C i).F x z = 0 → e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = 0) →
    ∃ k : ℝ, ∀ x z : ℝ, e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = k * (C i).F x z
  I4 : ∀ a b : ℝ → ℝ × ℝ, (∀ k : ℕ, k ≤ N1 → a k = pt k) → (∀ k : ℕ, k ≤ M1 → b k = pt k) → Set.InjOn a (Cols N1 X) → Set.InjOn b (Cols M1 Z) →
    (∀ i, ∃ f g : Fin 3 → ℝ, (∀ x ∈ Cols N1 X, ∀ z ∈ Cols M1 Z, (C i).F x z = 0 → aff f (a x) + aff g (b z) = 0) ∧
      ∀ x ∈ Cols N1 X, ∀ z ∈ Cols M1 Z, (∀ j, 0 ≤ (C j).F x z) → 0 < (C i).F x z → 0 < aff f (a x) + aff g (b z)) →
    (∀ x ∈ X, a x = pt x) ∧ ∀ z ∈ Z, b z = pt z

theorem list_bound (S : List Ell) (g : Ell → ℝ) : ∃ N : ℕ, ∀ w ∈ S, g w ≤ N := by
  induction S with
  | nil => exact ⟨0, by simp⟩
  | cons w S ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := exists_nat_ge (g w)
    refine ⟨max N M, fun v hv => ?_⟩
    push_cast
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hM.trans (le_max_right _ _)
    · exact (hN v hv).trans (le_max_left _ _)

theorem far_row {w : Ell} {B : Set ℝ} (h : OK w B) {H : ℕ} (hH : w.rho / w.mu + 1 ≤ H) {x z : ℝ} (hz : (H : ℝ) ^ 2 ≤ z ^ 2) : 0 < w.F x z := by
  have h1 : 0 ≤ w.rho / w.mu := (div_pos h.rho h.mu).le
  have h2 : w.rho / w.mu < z ^ 2 := by nlinarith
  have h3 : w.rho < w.mu * z ^ 2 := by rwa [div_lt_iff₀ h.mu, mul_comm] at h2
  have h4 : 0 ≤ w.la * (x - w.c) ^ 2 := mul_nonneg h.la.le (sq_nonneg _)
  simp only [Ell.F, h.d, sub_zero]; linarith

theorem far_col {w : Ell} {B : Set ℝ} (h : OK w B) {x z : ℝ} (hx : w.rho / w.la + 1 ≤ x - w.c) : 0 < w.F x z := by
  have h1 : 0 ≤ w.rho / w.la := (div_pos h.rho h.la).le
  have h2 : w.rho / w.la < (x - w.c) ^ 2 := by nlinarith
  have h3 : w.rho < w.la * (x - w.c) ^ 2 := by rwa [div_lt_iff₀ h.la, mul_comm] at h2
  have h4 : 0 ≤ w.mu * (z - w.d) ^ 2 := mul_nonneg h.mu.le (sq_nonneg _)
  simp only [Ell.F]; linarith

/-- the shift of the parabola by T -/
def sh (T : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - T, p.2 - 2 * T * p.1 + T ^ 2)

theorem sh_pt (T t : ℝ) : sh T (pt t) = pt (t - T) := by simp only [sh, pt]; ext <;> simp; ring

theorem sh_inj (T : ℝ) : Function.Injective (sh T) := by
  rintro ⟨p, q⟩ ⟨p', q'⟩ h
  simp only [sh, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain rfl : p = p' := by linarith
  ext <;> simp; linarith

/-- the caps of a system get disjoint blocks of rows, and all columns are moved by T -/
theorem place {S : List Ell} {B : Set ℝ} (hf : B.Finite) (ok : ∀ w ∈ S, OK w B) (rig : ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), Hyp S B A a → ∀ x ∈ B, a x = pt x)
    (N0 : ℕ) : ∃ (T N1 M1 n : ℕ) (X : Finset ℝ) (C : Fin n → Ell), N0 ≤ N1 ∧ N0 ≤ M1 ∧ ArithSys N1 M1 X ∅ C ∧
      ∀ x, x ∈ X ↔ ∃ b ∈ B, (∀ k : ℤ, b ≠ k) ∧ b + T = x := by
  classical
  obtain ⟨H, hH⟩ := list_bound S (fun w => w.rho / w.mu + 1)
  obtain ⟨R, hR⟩ := list_bound S (fun w => w.rho / w.la + 1 + w.c)
  obtain ⟨lo, hlo⟩ := hf.bddBelow
  obtain ⟨up, hup⟩ := hf.bddAbove
  obtain ⟨T, hT⟩ := exists_nat_gt (-lo)
  obtain ⟨U, hU⟩ := exists_nat_gt up
  have hB1 : ∀ x ∈ B, 0 < x + T := fun x hx => by linarith [hlo hx]
  have hB2 : ∀ x ∈ B, x < U := fun x hx => by linarith [hup hx]
  let n := S.length
  let N1 : ℕ := N0 + R + T + U
  let M1 : ℕ := 2 * n * H + N0
  let X : Finset ℝ := (hf.toFinset.filter (fun b : ℝ => ∀ k : ℤ, b ≠ k)).image (fun b : ℝ => b + T)
  let D : Fin n → ℝ := fun i => (2 * (i : ℝ) + 1) * H
  let C : Fin n → Ell := fun i => { S.get i with c := (S.get i).c + T, d := D i }
  have hN1 : (N1 : ℝ) = N0 + R + T + U := by simp [N1]
  have hM1 : (M1 : ℝ) = 2 * n * H + N0 := by simp [M1]
  have n0 : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
  have n1 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have n2 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have n4 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have okS : ∀ i : Fin n, OK (S.get i) B := fun i => ok _ (List.get_mem S i)
  have hHS : ∀ i : Fin n, (S.get i).rho / (S.get i).mu + 1 ≤ H := fun i => hH _ (List.get_mem S i)
  have hRS : ∀ i : Fin n, (S.get i).rho / (S.get i).la + 1 + (S.get i).c ≤ R := fun i => hR _ (List.get_mem S i)
  have CF : ∀ (i : Fin n) (x z : ℝ), (C i).F x z = (S.get i).F (x - T) (z - D i) := by
    intro i x z
    simp only [C, Ell.F, (okS i).d]; ring
  have hXm : ∀ x, x ∈ X ↔ ∃ b ∈ B, (∀ k : ℤ, b ≠ k) ∧ b + T = x := by
    intro x
    simp only [X, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, and_assoc]
  have colB : ∀ b ∈ B, b + T ∈ Cols N1 X := by
    intro b hb
    by_cases h : ∀ k : ℤ, b ≠ k
    · exact .inl ((hXm _).mpr ⟨b, hb, h, rfl⟩)
    · push Not at h
      obtain ⟨k, rfl⟩ := h
      have h1 : (0 : ℤ) < k + T := by exact_mod_cast hB1 _ hb
      have h2 : (k : ℤ) < U := by exact_mod_cast hB2 _ hb
      refine .inr ⟨(k + T).toNat, by simp only [N1]; omega, ?_⟩
      have : (((k + T).toNat : ℤ) : ℝ) = ((k + T : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h1.le]
      push_cast at this; linarith
  have small : ∀ (i : Fin n) (x z : ℝ), (S.get i).F x z ≤ 0 → |z| < H := by
    intro i x z h
    by_contra hc
    push Not at hc
    have : (H : ℝ) ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ n4 hc 2
    linarith [far_row (okS i) (hHS i) (x := x) this]
  have big : ∀ (i : Fin n) (x z : ℝ), (H : ℝ) ≤ |z| → 0 < (S.get i).F x z := by
    intro i x z h
    by_contra hc
    exact absurd (small i x z (not_lt.mp hc)) (not_lt.mpr h)
  have row : ∀ (i : Fin n) (m : ℤ), |(m : ℝ)| < H → ∃ k : ℕ, k ≤ M1 ∧ (k : ℝ) = D i + m := by
    intro i m hm
    have h1 : |m| < (H : ℤ) := by exact_mod_cast hm
    obtain ⟨h2, h3⟩ := abs_lt.mp h1
    have h4 : (i : ℕ) + 1 ≤ n := i.2
    have h5 : (2 * ((i : ℕ) : ℤ) + 2) * H ≤ 2 * n * H := by
      apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg H); omega
    have h6 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) * H := by positivity
    have h7 : 0 ≤ (2 * ((i : ℕ) : ℤ) + 1) * H + m := by linarith
    refine ⟨((2 * ((i : ℕ) : ℤ) + 1) * H + m).toNat, ?_, ?_⟩
    · have : (((2 * ((i : ℕ) : ℤ) + 1) * H + m).toNat : ℤ) ≤ (M1 : ℤ) := by
        rw [Int.toNat_of_nonneg h7]; simp only [M1]; push_cast; linarith [Int.natCast_nonneg N0]
      exact_mod_cast this
    · have : ((((2 * ((i : ℕ) : ℤ) + 1) * H + m).toNat : ℤ) : ℝ) = (((2 * ((i : ℕ) : ℤ) + 1) * H + m : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h7]
      push_cast at this; simp only [D]; linarith
  have sep : ∀ i j : Fin n, i ≠ j → ∀ z : ℝ, |z - D i| < H → (H : ℝ) ≤ |z - D j| := by
    intro i j hij z hz
    obtain ⟨h1, h2⟩ := abs_lt.mp hz
    rcases lt_or_gt_of_ne hij with h | h
    · have h3 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      have h4 : D i + 2 * H ≤ D j := by simp only [D]; nlinarith
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · have h3 : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
      have h4 : D j + 2 * H ≤ D i := by simp only [D]; nlinarith
      exact le_trans (by linarith) (le_abs_self _)
  have rowC : ∀ (i : Fin n) (m : ℤ), |(m : ℝ)| < H → D i + m ∈ Cols M1 ∅ := fun i m hm =>
    let ⟨k, h1, h2⟩ := row i m hm; .inr ⟨k, h1, h2.symm⟩
  have Hpos : ∀ i : Fin n, (0 : ℝ) < H := by
    intro i
    have h1 : 0 < (S.get i).rho / (S.get i).mu := div_pos (okS i).rho (okS i).mu
    linarith [hHS i]
  refine ⟨T, N1, M1, n, X, C, by simp only [N1]; omega, by simp only [M1]; omega, ⟨?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩, hXm⟩
  · intro x hx
    obtain ⟨b, hb, h1, rfl⟩ := (hXm x).mp hx
    refine ⟨hB1 b hb, by linarith [hB2 b hb], fun k hk => h1 (k - T) (by push_cast; linarith)⟩
  · intro i
    exact ⟨(okS i).la, (okS i).mu, (okS i).rho⟩
  · intro i x z h
    rw [CF]
    rcases h with h | h
    · exact far_col (okS i) (by linarith [hRS i])
    · refine big i _ _ (le_trans ?_ (le_abs_self _))
      have h4 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
      have : D i + H ≤ 2 * n * H := by simp only [D]; nlinarith
      linarith
  · intro i
    obtain ⟨x, hx, h⟩ := (okS i).hole
    have := rowC i 0 (by simpa using Hpos i)
    refine ⟨x + T, colB x hx, _, this, ?_⟩
    rw [CF]; simpa using h
  · intro i j hij x _ z _ h
    rw [CF] at h ⊢
    exact big j _ _ (sep i j hij z (small i _ _ h.le))
  · intro i e he
    obtain ⟨k, hk⟩ := (okS i).rank ![e 0 + e 1 * T + e 2 * T ^ 2 + e 3 * D i + e 4 * D i ^ 2, e 1 + 2 * T * e 2, e 2, e 3 + 2 * D i * e 4, e 4]
      (fun x hx m hm => by
        have h1 := he (x + T) (colB x hx) (D i + m) (rowC i m (small i _ _ hm.le)) (by rw [CF]; simpa using hm)
        simp only [Matrix.cons_val]
        linear_combination h1)
    refine ⟨k, fun x z => ?_⟩
    have := hk (x - T) (z - D i)
    simp only [Matrix.cons_val] at this
    rw [CF, ← this]; ring
  · intro a b ha hb injA _ hC
    refine ⟨fun x hx => ?_, by simp⟩
    let A : Set ℝ := {x | x + T ∈ Cols N1 X}
    have hyp : Hyp S B A (fun x => sh T (a (x + T))) := by
      refine ⟨fun b hb => colB b hb, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        have := injA hx hy (sh_inj T hxy)
        linarith
      · intro k hk
        rcases hk with hk | ⟨j, hj, hk⟩
        · obtain ⟨b, _, h1, h2⟩ := (hXm _).mp hk
          exact absurd (by linarith : b = k) (h1 k)
        · show sh T (a (k + T)) = pt k
          rw [hk, ha j hj, sh_pt, ← hk]; congr 1; ring
      · intro w hw
        obtain ⟨i, rfl⟩ := List.get_of_mem hw
        obtain ⟨f, g, h1, h2⟩ := hC i
        refine ⟨![f 0 + f 1 * T + f 2 * T ^ 2 + g 0 + g 1 * D i + g 2 * D i ^ 2, f 1 + 2 * T * f 2, f 2], g 1 + 2 * D i * g 2, g 2, ?_, ?_⟩
        · intro x hx m hm
          have hm' := small i _ _ hm.le
          obtain ⟨k, hk1, hk2⟩ := row i m hm'
          have h3 := h1 (x + T) hx (D i + m) (rowC i m hm') (by rw [CF]; simpa using hm)
          rw [← hk2, hb k hk1, hk2] at h3
          simp only [aff, sh, pt, Matrix.cons_val] at h3 ⊢
          linear_combination h3
        · intro x hx hm
          have h0 : |((0 : ℤ) : ℝ)| < H := by simpa using Hpos i
          obtain ⟨k, hk1, hk2⟩ := row i 0 h0
          have h3 := h2 (x + T) hx (D i + (0 : ℤ)) (rowC i 0 h0) (fun j => ?_) (by rw [CF]; simpa using hm)
          · rw [← hk2, hb k hk1, hk2] at h3
            simp only [aff, sh, pt, Matrix.cons_val] at h3 ⊢
            push_cast at h3
            linarith
          · rw [CF]
            by_cases hij : i = j
            · subst hij; simpa using hm.le
            · exact (big j _ _ (sep i j hij _ (by simpa using Hpos i))).le
    obtain ⟨b, hb, _, rfl⟩ := (hXm x).mp hx
    have := rig A _ hyp b hb
    apply sh_inj T
    rw [sh_pt, this]; congr 1; ring

/-- THEOREM 2.1: every real number field K is generated by the numbers X of an arithmetic system without extra rows; N1 and M1 are as large as you like. -/
theorem field_system (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (N0 : ℕ) : ∃ (N1 M1 n : ℕ) (X : Finset ℝ) (C : Fin n → Ell),
    N0 ≤ N1 ∧ N0 ≤ M1 ∧ ArithSys N1 M1 X ∅ C ∧ IntermediateField.adjoin ℚ (X : Set ℝ) = K := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ K
  let α : ℝ := θ
  have hα : α ∈ K := θ.2
  have hK : IntermediateField.adjoin ℚ {α} = K := by
    have h1 := congrArg (IntermediateField.map K.val) hθ
    rw [IntermediateField.adjoin_map] at h1
    simpa [α, ← AlgHom.fieldRange_eq_map] using h1
  have halg : IsAlgebraic ℤ α := by
    have h1 : IsAlgebraic ℚ θ := Algebra.IsAlgebraic.isAlgebraic θ
    have h2 : IsAlgebraic ℚ α := h1.algebraMap (A := ℝ)
    exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h2
  obtain ⟨p, hp, h0⟩ := halg
  obtain ⟨S, B, f, ok, hBK, hαB, rig⟩ := rigid hα hp h0
  obtain ⟨T, N1, M1, n, X, C, h1, h2, h3, h4⟩ := place f ok rig N0
  refine ⟨N1, M1, n, X, C, h1, h2, h3, le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    obtain ⟨b, hb, _, rfl⟩ := (h4 x).mp hx
    exact add_mem (hBK b hb) (natCast_mem K T)
  · conv_lhs => rw [← hK]
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    by_cases h : ∀ k : ℤ, α ≠ k
    · have : α + T ∈ IntermediateField.adjoin ℚ (X : Set ℝ) := IntermediateField.subset_adjoin _ _ ((h4 _).mpr ⟨α, hαB, h, rfl⟩)
      have h5 := sub_mem this (natCast_mem (IntermediateField.adjoin ℚ (X : Set ℝ)) T)
      simpa using h5
    · push Not at h
      obtain ⟨k, hk⟩ := h
      rw [hk]; exact intCast_mem _ k

end PT4.Fld
