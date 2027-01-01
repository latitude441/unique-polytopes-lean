/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridLayout.Polygon
public import Library.NumberFields.Columns
public import Library.NumberFields.System

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 11.2 (field_system_printed), with parts of Lemma 11.1, of 'Projectively unique polytopes in every dimension at least four: their number and their fields of realization'. The conditions (A1) to (A4) are those of Definition 10.1.

Objects. Write pt(t) = (t, t^2). A cap is a function F(x,z) = la (x-c)^2 + mu (z-d)^2 - rho with la, mu, rho > 0. In the first part all caps have the centre row d = 0, the rows are all integers, and the columns are real numbers. A family of points a_x in R^2, for x in a set A of columns, fits a cap weakly (LocW) if there are an affine function f and numbers q, r such that f(a_x) + q m + r m^2 = 0 at each rim cell (x,m), x in A, and is not 0 at some cell. Let S be a finite list of caps and B a set of columns. The hypothesis Hyp(S,B,A,a) says: B is a subset of A; a is injective on A; for x < y < y' in A the triangle a_x, a_y, a_y' has positive orientation; a_k = pt(k) for each integer k in A; and a fits all caps of S. Fix a real number alpha and a real field K. Ev(S,B,x,psi) says that under Hyp, if a_alpha = pt(t) and a_(alpha+1) = pt(t+1), then a_x = pt(psi(t)). A system is admissible (Inv) if B is finite, all caps of S satisfy the geometric condition OK for B (positive coefficients, a hole cell and an integer column with positive value in the row 0, and rigidity: a function of the space that is 0 at all rim cells is a multiple of the cap), and each x in B lies in K and has a function psi with psi(alpha) = x and Ev(S,B,x,psi). D1(x,phi) says that phi(alpha) = x and that some admissible system contains the column x and has Ev for x and phi.

1. Chord caps (chord_parW, chord_exW). Let x + y = u + v. The chord cap is 0 at (x,0), (y,0), (u,1), (u,-1), (v,1), (v,-1). If a fits it, then f(a_x) = f(a_y) and f(a_u) = f(a_v), because the terms in q cancel between the rows 1 and -1. If f is constant, then q = r = 0 and the sum is 0 at all cells, a contradiction. So the lines a_x a_y and a_u a_v are parallel. For x, y, u, v with x not y, x not u and x not v there is such a cap that satisfies OK, with one more integer column.

2. Square cap (sqc_relW). Let P > 2. This cap is 0 at (-1, +-5), (P^2/2 + 1, +-5), (P + 1, 7), (1 - P, 1). Let a_(-1) = pt(-1), a_(P^2/2+1) = pt(r+1), a_(P+1) = pt(p+1), a_(1-P) = pt(1-p) and r + 1 not -1. The rows 5 and -5 give q = 0. The two columns in the row 5 give f1 = -f2 r. As 49 + 1 = 2 . 25, the values in the columns P+1 and 1-P add to twice the value in the column -1, and this gives f2 (r - p^2/2) = 0. If f2 = 0, all terms are 0 and the sum is 0 at all cells, a contradiction. So r = p^2/2.

3. Bookkeeping (Hyp.mono, Ev.mono, Inv.union, Inv.extend, Inv.nil, DL.nil, DL.cons, D1.congr). Hyp for a larger system gives Hyp for a smaller one, so Ev stays true for a larger system. So two admissible systems can be put together, new caps and columns can be added if the new columns have their own functions, and finitely many D1-columns can be put into one system.

4. Integer columns and the base. The integer n has the constant function n (Ev.int, D1.int). If alpha is in K, the system without caps on the columns alpha, alpha + 1 shows D1(alpha, id) (D1.base).

5. Two chord caps (D1.chord). Let x + y = u + v and x + y2 = u2 + v2 with y, u, v, y2, u2, v2 already forced, and with the listed inequalities. Then a_x lies on the line through pt(phi_y(t)) with slope phi_u(t) + phi_v(t), and on the line through pt(phi_y2(t)) with slope phi_u2(t) + phi_v2(t). Both lines pass through pt(phi(t)) with phi = phi_u + phi_v - phi_y = phi_u2 + phi_v2 - phi_y2, and their slopes are different because phi_y(t) and phi_y2(t) are different (a is injective). So a_x = pt(phi(t)) (lemS).

6. Arithmetic. D1.shift: s + k for an integer k. For k = 0 there is nothing to prove. If s is an integer, use the integer column s + k. If not, use the two relations (s+k) + 0 = s + k and (s+k) + 1 = s + (k+1). D1.add: with suitable integers i, l use (u+v) + (i+l) = (u+i) + (v+l), and the same with l + 1. D1.neg: use -v + (v+l) = j + (l-j), and the same with l + 1. The integers are chosen so that no two columns that must differ are equal (avoid). D1.nsmul: induction with D1.add.

7. New points on the parabola (newpt). For R in K three chord caps with (j-1) + (R+1) = j + R, j = 0, 1, 2, force a_R = pt(r) and a_(R+1) = pt(r+1) for some real r (lemC). If R is an integer no cap is needed.

8. Squares and products. D1.half2: for P > 2 put the columns P+1, 1-P, -1 in one system, add the system of 7 for R = P^2/2 and the square cap; 2 gives r = phi(t)^2/2. Here r + 1 = -1 is impossible, because a is injective and P^2/2 + 1 is not -1. D1.half: for any P take a natural number k > 2 - P and use P^2/2 = (P+2k)^2/2 - 2k P - 2k^2. D1.mul: u v = (u+v)^2/2 - u^2/2 - v^2/2. D1.poly: induction over the monomials of p gives D1(p(alpha), p).

9. The choice of the root (excl_sys, excl_all). Let beta be different from alpha. Take a natural number m with m |alpha - beta| > 1 and i the integer part of m alpha. In the system for the column m alpha with the columns i, i+1 the value m t of this column lies between i and i+1, because three points of the parabola have positive orientation in the order of their parameters. (If m alpha is an integer, its column is an integer column, and m t = m alpha.) So |m t - m alpha| < 1, and t = beta is impossible. For a finite set T the systems are put together.

10. rigid. Let p be a nonzero integer polynomial with p(alpha) = 0. Put together the system of 8 for p(alpha) = 0, the system of 9 for the real roots of p, and the system of 7 for alpha. Under Hyp, a_alpha = pt(t) and a_(alpha+1) = pt(t+1) for some t. The column p(alpha) = 0 is an integer column, so p(t) = 0. So t is a root of p, and t = alpha by 9. So every column x of the system has a_x = pt(psi(alpha)) = pt(x).

11. placeP. Now the caps get different blocks of rows. Take a natural number H larger than rho/mu + 1 for all caps, and move the cap number i to the centre row (2i+1) H; move all columns by a natural number T so that they are positive. A cell where a cap is not positive has a row at distance less than H from its centre row, so the holes and rims of different caps do not meet. N1 and M1 are taken so large that all caps are positive for x >= N1 or z >= M1. This gives (A1), (A2), (A3). For (A4) let points alpha_x be given that are the vertices of a convex polygon in the order of the columns, with alpha_k = (k, k^2) at the integers, and that fit all caps. The map (p1, p2) -> (p1 - T, p2 - 2 T p1 + T^2) sends pt(x + T) to pt(x) and does not change orientations. A convex polygon with three known points in positive orientation has all triangles positive. So the moved points satisfy Hyp, and rigid gives alpha_x = (x, x^2) for each column x of the system.

12. field_system_printed. Let K be a real number field. It is generated over Q by one number alpha, which is a root of a nonzero integer polynomial. Apply 10 and 11. The set Y consists of the numbers b + T for the columns b that are not integers. All b lie in K, so Q(Y) is a subfield of K. If alpha is not an integer, alpha + T lies in Y, so Q(Y) contains alpha; if alpha is an integer, K = Q. So Q(Y) = K.

=== STATEMENTS
* Hyp.mono : Let S be contained in S' (lists of caps) and B in B' (sets of columns). If the points a on the column set A satisfy Hyp for (S', B'), then they satisfy Hyp for (S, B).
  Reader verdict: FAITHFUL
* Ev.mono : Let S be contained in S' and B in B'. If Ev(alpha, S, B, x, psi) holds (for all A, a, t with Hyp(S,B,A,a), a_alpha = pt(t) and a_(alpha+1) = pt(t+1): a_x = pt(psi(t))), then Ev(alpha, S', B', x, psi) holds.
  Reader verdict: FAITHFUL
* Inv.union : If (S, B) and (S', B') are admissible systems for K and alpha, then so is (S followed by S', union of B and B').
  Reader verdict: FAITHFUL
* Inv.extend : Let (S, B) be admissible, let B' be a finite set of real numbers, let every cap of the list S' satisfy OK for the union of B and B', and let every x in B' lie in K and have a function psi with psi(alpha) = x and Ev for x and psi in the joint system (S followed by S', union of B and B'). Then the joint system is admissible.
  Reader verdict: FAITHFUL
* Inv.nil : The empty list of caps with the empty set of columns is an admissible system, for every K and alpha.
  Reader verdict: FAITHFUL
* DL.nil : For the empty list of pairs (column, function) there is an admissible system that contains it, for every K and alpha.
  Reader verdict: FAITHFUL
* DL.cons : If the column x is forced to have the function phi (D1) and the pairs of the list l are together forced in one admissible system (DL), then the pairs (x, phi) and l are together forced in one admissible system.
  Reader verdict: FAITHFUL
* D1.congr : If D1(x, phi) holds, x = x' and phi(t) = phi'(t) for all real t, then D1(x', phi') holds.
  Reader verdict: FAITHFUL
* Ev.int : For every list S of caps, every set B of columns and every integer n with n in B: Ev(alpha, S, B, n, the constant function n) holds.
  Reader verdict: FAITHFUL
* D1.int : For every integer n, D1(n, the constant function n) holds (for every K and alpha).
  Reader verdict: FAITHFUL
* D1.base : If alpha lies in K, then D1(alpha, identity) holds.
  Reader verdict: FAITHFUL
* D1.chord : Let D1 hold for the pairs (y, phi_y), (u, phi_u), (v, phi_v), (y2, phi_y2), (u2, phi_u2), (v2, phi_v2), and let x + y = u + v and x + y2 = u2 + v2. Let x differ from y, u, v, y2, u2, v2, let u differ from v, u2 from v2 and y from y2. Let phi(t) = phi_u(t) + phi_v(t) - phi_y(t) = phi_u2(t) + phi_v2(t) - phi_y2(t) for all real t. Then D1(x, phi) holds.
  Reader verdict: FAITHFUL
* D1.shift : If D1(s, phi) holds and k is an integer, then D1(s + k, t -> phi(t) + k) holds.
  Reader verdict: FAITHFUL
* D1.add : If D1(u, phi) and D1(v, chi) hold, then D1(u + v, t -> phi(t) + chi(t)) holds.
  Reader verdict: FAITHFUL
* D1.neg : If D1(v, phi) holds, then D1(-v, t -> -phi(t)) holds.
  Reader verdict: FAITHFUL
* D1.nsmul : If D1(v, phi) holds and n is a natural number, then D1(n v, t -> n phi(t)) holds.
  Reader verdict: FAITHFUL
* newpt : Let R lie in K. Then there are a list S of caps and a finite set B of columns such that every cap of S satisfies OK for B; R and R + 1 lie in B; every x in B lies in K and is R, R + 1 or an integer; and for all A and a with Hyp(S,B,A,a) there is a real r with a_R = pt(r) and a_(R+1) = pt(r+1).
  Reader verdict: FAITHFUL
* D1.half2 : If D1(P, phi) holds and P > 2, then D1(P^2/2, t -> phi(t)^2/2) holds.
  Reader verdict: FAITHFUL
* D1.half : If D1(P, phi) holds, then D1(P^2/2, t -> phi(t)^2/2) holds, for every real P.
  Reader verdict: FAITHFUL
* D1.mul : If D1(u, phi) and D1(v, chi) hold, then D1(u v, t -> phi(t) chi(t)) holds.
  Reader verdict: FAITHFUL
* D1.poly : If alpha lies in K and p is a polynomial with integer coefficients, then D1(p(alpha), t -> p(t)) holds.
  Reader verdict: FAITHFUL
* excl_sys : Let alpha lie in K and let beta be a real number that is not alpha. Then there is an admissible system (S, B) such that for all A, a, t with Hyp(S,B,A,a), a_alpha = pt(t) and a_(alpha+1) = pt(t+1): t is not beta.
  Reader verdict: FAITHFUL
* excl_all : Let alpha lie in K and let T be a finite set of real numbers. Then there is an admissible system (S, B) such that for all A, a, t with Hyp(S,B,A,a), a_alpha = pt(t), a_(alpha+1) = pt(t+1) and t in T: t = alpha.
  Reader verdict: FAITHFUL
* rigid : Let alpha lie in K and let p be a nonzero polynomial with integer coefficients and p(alpha) = 0. Then there are a list S of caps and a finite set B of columns with every cap of S satisfying OK for B, B contained in K and alpha in B, such that for all A and a with Hyp(S,B,A,a): a_x = (x, x^2) for every x in B.
  Reader verdict: FAITHFUL
* field_system_printed : Let K be a subfield of R of finite degree over Q and N0 a natural number. Then there are natural numbers N1, M1, a finite set Y of real numbers and a finite set C1 of caps with N0 <= N1 that form an arithmetic system in the sense of Definition 10.1 (N1, M1 >= 1; Y in the open interval (0, N1) without integers; conditions (A1) to (A4) with the columns 0, ..., N1 + 100 and Y and the rows 0, ..., M1 + 100), and the field generated by Y over Q is K.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Polynomial

namespace PT4.PapSys

open PT4.Fld (pt Ell aff OK chord chord_F exists_far par_of_form chord_ok sqc sqc_F sqc_rim sqc_ok lemS lemC sh sh_pt sh_inj list_bound far_row far_col)

/-! ## 1. The weak cap condition and Lemma 11.1 (a), (d) for the centre row 0 -/
/-- the cap condition of an ellipse with centre row 0, seen from the columns in A: f(a_x) + g(m) is 0 on the rim and is not 0 at some cell; g(m) = q m + r m^2 (its constant
is put into f) -/
def LocW (A : Set ℝ) (a : ℝ → ℝ × ℝ) (w : Ell) : Prop :=
  ∃ (f : Fin 3 → ℝ) (q r : ℝ), (∀ x ∈ A, ∀ m : ℤ, w.F x m = 0 → aff f (a x) + q * m + r * m ^ 2 = 0) ∧ ∃ x ∈ A, ∃ m : ℤ, aff f (a x) + q * m + r * m ^ 2 ≠ 0

theorem chord_parW {x y u v : ℝ} (h : x + y = u + v) {A : Set ℝ} (hA : {x, y, u, v} ⊆ A)
    {a : ℝ → ℝ × ℝ} (L : LocW A a (chord x y u v)) :
    ((a y).1 - (a x).1) * ((a v).2 - (a u).2) = ((a y).2 - (a x).2) * ((a v).1 - (a u).1) := by
  obtain ⟨f, q, r, L1, x0, _, m0, L2⟩ := L
  have e1 := L1 x (hA (by simp)) 0 (by rw [chord_F]; push_cast; ring)
  have e2 := L1 y (hA (by simp)) 0 (by rw [chord_F]; push_cast; ring)
  have e3 := L1 u (hA (by simp)) 1 (by rw [chord_F, h]; push_cast; ring)
  have e4 := L1 u (hA (by simp)) (-1) (by rw [chord_F, h]; push_cast; ring)
  have e5 := L1 v (hA (by simp)) 1 (by rw [chord_F, h]; push_cast; ring)
  push_cast at e1 e2 e3 e4 e5
  simp only [aff] at *
  refine par_of_form (f1 := f 1) (f2 := f 2) (by linarith) (by linarith) ?_
  by_contra hc
  obtain ⟨c1, c2⟩ : f 1 = 0 ∧ f 2 = 0 := by
    constructor <;> by_contra h' <;> exact hc (by tauto)
  rw [c1, c2] at e1 e3 e4 L2
  have r0 : r = 0 := by linarith
  have q0 : q = 0 := by linarith
  rw [r0, q0] at L2
  apply L2; linear_combination e1

/-- for any two pairs with the same sum and four different columns there is a chord cap -/
theorem chord_exW {x y u v : ℝ} (h : x + y = u + v) (hxy : x ≠ y) (h1 : x ≠ u) (h2 : x ≠ v) :
    ∃ (w : Ell) (n : ℤ), OK w {x, y, u, v, (n : ℝ)} ∧ ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), {x, y, u, v, (n : ℝ)} ⊆ A → LocW A a w →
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
    have := chord_parW h.symm (fun s hs' => hA (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs' ⊢; tauto)) L
    linarith
  · obtain ⟨n, hn⟩ := exists_far (chord x y u v) (by simp [chord]) (by simp [chord])
    exact ⟨chord x y u v, n, chord_ok h hl hn subset_rfl, fun A a hA L =>
      chord_parW h (fun s hs' => hA (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs' ⊢; tauto)) L⟩

/-- the square cap forces r = p^2/2 -/
theorem sqc_relW {P : ℝ} (hP : 2 < P) {A : Set ℝ} (hA : {-1, P ^ 2 / 2 + 1, P + 1, -P + 1} ⊆ A)
    {a : ℝ → ℝ × ℝ} (L : LocW A a (sqc P)) {p r : ℝ} (a0 : a (-1) = pt (-1)) (a1 : a (P ^ 2 / 2 + 1) = pt (r + 1)) (a2 : a (P + 1) = pt (p + 1))
    (a3 : a (-P + 1) = pt (-p + 1)) (hne : r + 1 ≠ -1) : r = p ^ 2 / 2 := by
  obtain ⟨f, q, s, L1, x0, _, m0, L2⟩ := L
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sqc_rim hP
  have e1 := L1 (-1) (hA (by simp)) 5 r1
  have e2 := L1 (-1) (hA (by simp)) (-5) r2
  have e3 := L1 _ (hA (by simp)) 5 r3
  have e4 := L1 (P + 1) (hA (by simp)) 7 r4
  have e5 := L1 (-P + 1) (hA (by simp)) 1 r5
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
    have hf1 : f 1 = 0 := by rw [hf, h]; ring
    rw [h, hf1, hq] at e1 e4
    have hs : s = 0 := by linarith
    rw [h, hf1, hq, hs] at L2
    rw [hs] at e1
    apply L2; linear_combination e1
  · linarith

/-! ## Systems of caps with centre row 0 -/
/-- the conditions on the unknown points a_x, x in A: different points, each triangle with x < y < y' positively oriented, integer columns known, every cap of S fits
in the weak sense (`LocW`) -/
def Hyp (S : List Ell) (B A : Set ℝ) (a : ℝ → ℝ × ℝ) : Prop :=
  B ⊆ A ∧ (Set.InjOn a A ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ y' ∈ A, x < y → y < y' → 0 < PT4.PapLay.det3 (a x) (a y) (a y')) ∧ (∀ k : ℤ, (k : ℝ) ∈ A → a k = pt k) ∧ ∀ w ∈ S, LocW A a w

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

export PT4.Fld (intK)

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
  obtain ⟨w1, n1, o1, p1⟩ := chord_exW e a1 a3 a4
  obtain ⟨w2, n2, o2, p2⟩ := chord_exW e2 b1 b3 b4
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
      refine hrs (H.2.1.1 (H'.1 hr) (H'.1 hs) ?_)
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

export PT4.Fld (avoid)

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
        {((j : ℝ) - 1), R + 1, (j : ℝ), R, (n : ℝ)} ⊆ A → LocW A a w →
        ((a (R + 1)).1 - (a (j - 1)).1) * ((a R).2 - (a j).2) = ((a (R + 1)).2 - (a (j - 1)).2) * ((a R).1 - (a j).1) := fun j =>
      chord_exW (by ring) (fun h => hs' (j - 2) (by push_cast; linarith)) (by linarith) (fun h => hs' (j - 1) (by push_cast; linarith))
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
      have := H.2.1.1 (H2.1 r2) (H'.1 m3) this
      nlinarith
    have hr := sqc_relW hP (fun s hs => H.1 (hB (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢; tauto))) (H.2.2.2 (sqc P) (by simp [S1])) e3 a2 e1 e2 hne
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
/-- the choice of the root by the order of three columns: if beta is not al, the value t of the column al is not beta. With m |al - beta| > 1 the value m t of the column m al is
between the values of its two integer neighbours, so |t - al| < 1/m -/
theorem excl_sys (hα : α ∈ K) {β : ℝ} (hβ : β ≠ α) : ∃ S B, Inv K α S B ∧
    ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ) (t : ℝ), Hyp S B A a → a α = pt t → a (α + 1) = pt (t + 1) → t ≠ β := by
  have hpos : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hβ.symm)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / |α - β|)
  have hm' : 1 < m * |α - β| := by rwa [div_lt_iff₀ hpos] at hm
  obtain ⟨-, S, B, I, hB, E⟩ := (D1.base (K := K) hα).nsmul m
  obtain ⟨i, hi⟩ : ∃ i : ℤ, i = ⌊(m : ℝ) * α⌋ := ⟨_, rfl⟩
  have i1 : (i : ℝ) ≤ m * α := by rw [hi]; exact Int.floor_le _
  have i2 : (m : ℝ) * α < i + 1 := by rw [hi]; exact Int.lt_floor_add_one _
  refine ⟨S ++ [], B ∪ {(i : ℝ), (i : ℝ) + 1}, I.extend (by simp) (by simp) ?_, fun A a t H g g' ht => ?_⟩
  · rintro x (rfl | hx)
    · exact ⟨intK i, _, rfl, Ev.int _ i (.inr (.inl rfl))⟩
    · obtain rfl := hx
      refine ⟨by exact_mod_cast intK (i + 1), fun _ => ((i + 1 : ℤ) : ℝ), by push_cast; rfl, fun A a t H _ _ => ?_⟩
      have := H.2.2.1 (i + 1) (by push_cast; exact H.1 (.inr (.inr rfl)))
      push_cast at this ⊢; exact this
  · have H' : Hyp S B A a := H.mono (List.subset_append_left _ _) Set.subset_union_left
    have e := E A a t H' g g'
    simp only [id] at e
    have m1 : (i : ℝ) ∈ A := H.1 (.inr (.inl rfl))
    have m2 : (i : ℝ) + 1 ∈ A := H.1 (.inr (.inr rfl))
    have a1 := H.2.2.1 i m1
    have a2 := H.2.2.1 (i + 1) (by push_cast; exact m2)
    push_cast at a2
    have near : |(m : ℝ) * t - m * α| < 1 := by
      rcases i1.lt_or_eq with h | h
      · have o := H.2.1.2 _ m1 _ (H'.1 hB) _ m2 h i2
        rw [a1, a2, e] at o
        have o' : 0 < ((m : ℝ) * t - i) * (i + 1 - m * t) := by
          have : PT4.PapLay.det3 (pt (i : ℝ)) (pt ((m : ℝ) * t)) (pt ((i : ℝ) + 1)) = ((m : ℝ) * t - i) * (i + 1 - m * t) := by simp only [PT4.PapLay.det3, pt]; ring
          rwa [this] at o
        have o1 : (i : ℝ) < m * t := by by_contra k; nlinarith
        have o2 : (m : ℝ) * t < i + 1 := by by_contra k; nlinarith
        rw [abs_lt]; constructor <;> linarith
      · rw [← h, a1] at e
        have : (i : ℝ) = m * t := congrArg Prod.fst e
        rw [← h, ← this]; simp
    subst ht
    rw [← mul_sub, abs_mul, Nat.abs_cast, abs_sub_comm] at near
    linarith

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

/-! ## 4. The placement of the caps, and Proposition 11.2 -/
theorem sh_det (T : ℝ) (p q r : ℝ × ℝ) : PT4.PapLay.det3 (sh T p) (sh T q) (sh T r) = PT4.PapLay.det3 p q r := by simp only [PT4.PapLay.det3, sh]; ring

/-- the caps of a system get disjoint blocks of rows, and all columns are moved by T; the result is an arithmetic system of Definition 10.1 -/
theorem placeP {S : List Ell} {B : Set ℝ} (hf : B.Finite) (ok : ∀ w ∈ S, OK w B) (rig : ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), Hyp S B A a → ∀ x ∈ B, a x = pt x)
    (N0 : ℕ) (h1N : 1 ≤ N0) : ∃ (T N1 M1 : ℕ) (X : Finset ℝ) (C : Finset PT4.Arith.Ell), N0 ≤ N1 ∧ N0 ≤ M1 ∧ PT4.PapLay.System N1 M1 X C ∧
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
  let C : Fin n → PT4.Arith.Ell := fun i => ⟨(S.get i).la, (S.get i).mu, (S.get i).rho, (S.get i).c + T, D i⟩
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
    simp only [C, PT4.Arith.Ell.F, PT4.Fld.Ell.F, (okS i).d]; ring
  have hXm : ∀ x, x ∈ X ↔ ∃ b ∈ B, (∀ k : ℤ, b ≠ k) ∧ b + T = x := by
    intro x
    simp only [X, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, and_assoc]
  have colB : ∀ b ∈ B, b + T ∈ PT4.Arith.Cols (N1 + 100) X := by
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
  have row : ∀ (i : Fin n) (m : ℤ), |(m : ℝ)| < H → ∃ k : ℕ, k < PT4.Arith.mm M1 ∧ (k : ℝ) = D i + m := by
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
      have : ((2 * ((i : ℕ) : ℤ) + 1) * H + m).toNat ≤ M1 := by exact_mod_cast this
      simp only [PT4.Arith.mm]; omega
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
  have Hpos : ∀ i : Fin n, (0 : ℝ) < H := by
    intro i
    have h1 : 0 < (S.get i).rho / (S.get i).mu := div_pos (okS i).rho (okS i).mu
    linarith [hHS i]
  have hg : PT4.Arith.Good N1 X := by
    intro x hx
    obtain ⟨b, hb, h1, rfl⟩ := (hXm x).mp hx
    refine ⟨hB1 b hb, by linarith [hB2 b hb], fun k hk => h1 (k - T) (by push_cast; linarith)⟩
  have mem : ∀ {w}, w ∈ Finset.univ.image C → ∃ i, C i = w := by
    intro w hw
    obtain ⟨i, -, h⟩ := Finset.mem_image.1 hw
    exact ⟨i, h⟩
  have I1 : ∀ i, ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1 : ℝ) ≤ z → 0 < (C i).F x z := by
    intro i x z h
    rw [CF]
    rcases h with h | h
    · exact far_col (okS i) (by linarith [hRS i])
    · refine big i _ _ (le_trans ?_ (le_abs_self _))
      have h4 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
      have : D i + H ≤ 2 * n * H := by simp only [D]; nlinarith
      linarith
  refine ⟨T, N1, M1, X, Finset.univ.image C, by simp only [N1]; omega, by simp only [M1]; omega,
    ⟨by simp only [N1]; omega, by simp only [M1]; omega, hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hXm⟩
  · intro w hw
    obtain ⟨i, rfl⟩ := mem hw
    exact ⟨(okS i).la, (okS i).mu, (okS i).rho⟩
  · intro w hw
    obtain ⟨i, rfl⟩ := mem hw
    exact I1 i
  · intro w hw
    obtain ⟨i, rfl⟩ := mem hw
    obtain ⟨x, hx, h⟩ := (okS i).hole
    obtain ⟨t, ht, et⟩ := PT4.Arith.col_surj hg (colB x hx)
    obtain ⟨r, hr, er⟩ := row i 0 (by simpa using Hpos i)
    refine ⟨t, ht, r, hr, ?_⟩
    rw [CF, et, PT4.PapLay.row, er]; simpa using h
  · intro w hw w' hw' ne t _ r _ h
    obtain ⟨i, rfl⟩ := mem hw
    obtain ⟨j, rfl⟩ := mem hw'
    have hij : i ≠ j := fun e => ne (by rw [e])
    rw [CF, CF] at h
    exact absurd h.2 (not_lt.2 (big j _ _ (sep i j hij _ (small i _ _ h.1.le))).le)
  · intro w hw w' hw' t _ r _ h h'
    obtain ⟨i, rfl⟩ := mem hw
    obtain ⟨j, rfl⟩ := mem hw'
    by_cases hij : i = j
    · subst hij; rw [h] at h'; exact lt_irrefl _ h'
    · rw [CF] at h h'
      exact absurd h' (not_lt.2 (big j _ _ (sep i j hij _ (small i _ _ h.le))).le)
  · intro w hw e he
    obtain ⟨i, rfl⟩ := mem hw
    obtain ⟨k, hk⟩ := (okS i).rank ![e 0 + e 1 * T + e 2 * T ^ 2 + e 3 * D i + e 4 * D i ^ 2, e 1 + 2 * T * e 2, e 2, e 3 + 2 * D i * e 4, e 4]
      (fun x hx m hm => by
        obtain ⟨t, ht, et⟩ := PT4.Arith.col_surj hg (colB x hx)
        obtain ⟨r, hr, er⟩ := row i m (small i _ _ hm.le)
        have h1 := he t ht r hr (by rw [CF, et, PT4.PapLay.row, er]; simpa using hm)
        rw [et, PT4.PapLay.row, er] at h1
        simp only [PT4.PapLay.ev] at h1
        simp only [Matrix.cons_val]
        linear_combination h1)
    refine ⟨k, fun x z => ?_⟩
    have := hk (x - T) (z - D i)
    simp only [Matrix.cons_val] at this
    rw [CF, ← this, PT4.PapLay.ev]; ring
  · -- the printed condition (A4)
    intro α conv hint fit x hx
    let A : Set ℝ := {x | x + T ∈ PT4.Arith.Cols (N1 + 100) X}
    have hn3 : 3 ≤ PT4.Arith.nn N1 X := by simp only [PT4.Arith.nn]; omega
    have mono : ∀ a b, a < b → b < PT4.Arith.nn N1 X → PT4.Arith.col N1 X a < PT4.Arith.col N1 X b := fun a b h h' => PT4.Arith.col_mono hg h h'
    have intcol : ∀ k : ℕ, k ≤ N1 + 100 → ∃ t < PT4.Arith.nn N1 X, PT4.Arith.col N1 X t = k := by
      intro k hk
      obtain ⟨t, ht, e⟩ := PT4.Arith.col_surj hg (x := (k : ℝ)) (Or.inr ⟨k, hk, rfl⟩)
      exact ⟨t, ht, e⟩
    obtain ⟨t0, ht0, e0⟩ := intcol 0 (by omega)
    obtain ⟨t1, ht1, e1⟩ := intcol 1 (by omega)
    obtain ⟨t2, ht2, e2⟩ := intcol 2 (by omega)
    have ori : ∀ i j l, i < j → j < l → l < PT4.Arith.nn N1 X →
        0 < PT4.PapLay.det3 (α (PT4.Arith.col N1 X i)) (α (PT4.Arith.col N1 X j)) (α (PT4.Arith.col N1 X l)) := fun i j l h h' h'' =>
      PT4.PapLay.positive mono conv (k := 0) ht0 ht1 ht2 (by simpa using e0) (by simpa using e1) (by simpa using e2)
        (by have := hint 0 (by omega); simpa [PT4.Arith.pt] using this) (by have := hint 1 (by omega); simpa [PT4.Arith.pt] using this)
        (by have := hint 2 (by omega); simpa [PT4.Arith.pt] using this) h h' h''
    have hyp : Hyp S B A (fun x => sh T (α (x + T))) := by
      refine ⟨fun b hb => colB b hb, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨t, ht, e⟩ := PT4.Arith.col_surj hg hx
        obtain ⟨t', ht', e'⟩ := PT4.Arith.col_surj hg hy
        have q := sh_inj T hxy
        rw [← e, ← e'] at q
        have := conv.inj hn3 ht ht' q
        rw [this, e'] at e
        linarith
      · intro x hx y hy y' hy' h h'
        obtain ⟨i, hi, e⟩ := PT4.Arith.col_surj hg hx
        obtain ⟨j, hj, e'⟩ := PT4.Arith.col_surj hg hy
        obtain ⟨l, hl, e''⟩ := PT4.Arith.col_surj hg hy'
        have lt : ∀ {a b}, a < PT4.Arith.nn N1 X → b < PT4.Arith.nn N1 X → PT4.Arith.col N1 X a < PT4.Arith.col N1 X b → a < b :=
          fun ha hb h => (PT4.Arith.col_lt_iff hg ha hb).1 h
        rw [sh_det, ← e, ← e', ← e'']
        exact ori i j l (lt hi hj (by rw [e, e']; linarith)) (lt hj hl (by rw [e', e'']; linarith)) hl
      · intro k hk
        rcases hk with hk | ⟨j, hj, hk⟩
        · obtain ⟨b, _, h1, h2⟩ := (hXm _).mp hk
          exact absurd (by linarith : b = k) (h1 k)
        · show sh T (α (k + T)) = pt k
          rw [hk, hint j hj, show ((j : ℝ), (j : ℝ) ^ 2) = pt (j : ℝ) from rfl, sh_pt, ← hk]; congr 1; ring
      · intro w hw
        obtain ⟨i, rfl⟩ := List.get_of_mem hw
        obtain ⟨f, g, h1, t, ht, r, hr, h2⟩ := fit (C i) (Finset.mem_image_of_mem C (Finset.mem_univ i))
        refine ⟨![f 0 + f 1 * T + f 2 * T ^ 2 + g 0 + g 1 * D i + g 2 * D i ^ 2, f 1 + 2 * T * f 2, f 2], g 1 + 2 * D i * g 2, g 2, ?_, ?_⟩
        · intro x hx m hm
          obtain ⟨t, ht, et⟩ := PT4.Arith.col_surj hg hx
          obtain ⟨r, hr, er⟩ := row i m (small i _ _ hm.le)
          have h3 := h1 t ht r hr (by rw [CF, et, PT4.PapLay.row, er]; simpa using hm)
          rw [et, PT4.PapLay.row, er] at h3
          simp only [aff, PT4.Arith.aff, sh, Matrix.cons_val] at h3 ⊢
          linear_combination h3
        · have eT : PT4.Arith.col N1 X t - T + T = PT4.Arith.col N1 X t := by ring
          refine ⟨PT4.Arith.col N1 X t - T, ?_, (r : ℤ) - (2 * ((i : ℕ) : ℤ) + 1) * H, fun h3 => h2 ?_⟩
          · show PT4.Arith.col N1 X t - T + T ∈ PT4.Arith.Cols (N1 + 100) X
            rw [eT]; exact PT4.Arith.col_mem hg ht
          · simp only [eT] at h3
            simp only [aff, PT4.Arith.aff, sh, Matrix.cons_val, D, PT4.PapLay.row] at h3 ⊢
            push_cast at h3
            linear_combination h3
    obtain ⟨b, hb, _, rfl⟩ := (hXm x).mp hx
    have := rig A _ hyp b hb
    apply sh_inj T
    rw [show ((b + T : ℝ), (b + T : ℝ) ^ 2) = pt (b + T) from rfl, sh_pt, this]; congr 1; ring

/-- PROPOSITION 11.2: for each real number field K there are arithmetic systems (with the printed condition (A4)) with Q(Y) = K; N1 is as large as we want -/
theorem field_system_printed (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (N0 : ℕ) : ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell),
    N0 ≤ N1 ∧ PT4.PapLay.System N1 M1 Y C₁ ∧ IntermediateField.adjoin ℚ (Y : Set ℝ) = K := by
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
  obtain ⟨T, N1, M1, X, C, h1, h2, h3, h4⟩ := placeP f ok rig (N0 + 1) (by omega)
  refine ⟨N1, M1, X, C, by omega, h3, le_antisymm ?_ ?_⟩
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

end PT4.PapSys
