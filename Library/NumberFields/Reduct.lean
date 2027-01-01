/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Caps.Planes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Rows and columns are residues: t, i in Z/n and r, j in Z/m. E is a real vector space with vectors V_i, U_j, W_c (c in a set of caps) and linear forms F(t,r). Some cells (t,r) are valid, and each cap c has a rim, a set of cells.
Dom(c,i,j) (cap c is a domino in the row j at the column i): the cells (i,j-1), (i+1,j-1), (i,j+1), (i+1,j+1) are valid and in the rim of c, and some valid cell (t,j) with t not i and not i+1 is in the rim of c.
Three(j): there are three caps and columns i1, i2, i3 with Dom(c1,i1,j), Dom(c2,i2,j), Dom(c3,i3,j), and for each two of the columns i, i': i is not i', not i'+1, and i' is not i+1.
The table (S) is this list of conditions: (fv) for each valid (t,r) and each i, F(t,r)(V_i) >= 0, with the value 0 exactly if t = i or t = i+1; (fu) for each valid (t,r) and each j, F(t,r)(U_j) >= 0, with the value 0 exactly if r = j or r = j+1; (fw) for each valid (t,r) and each c, F(t,r)(W_c) >= 0, with the value 0 exactly if (t,r) is in the rim of c; (off) for each c some valid cell is not in the rim of c; (row) for each row r and all columns a, b there is a valid (t,r) with t not a and not b; (dom) there is j0 such that Three(j) holds for all j other than j0, j0+1, j0+2.
The transposed table (S') is the same with V and U, rows and columns, n and m exchanged.
Conn: if signs a(t), b(r) in {-1,0,1} satisfy a(t) = b(r) for each valid (t,r), then all a(t) and all b(r) are equal.

Simple facts. nz, nz1, nz2, nz3: a number k with 0 < k < n is not 0 modulo n. v0, u0, w0, vp, up are the cases of (fv), (fu), (fw). By (off), W_c is not 0.
two. From c*P + d*R = 0 and c'*P' + d'*R' = 0 with P, P' > 0: c'*P + d'*R = P*d'*(R/P - R'/P') and c*P' + d*R' = P'*d*(R'/P' - R/P). Both are positive, so d and d' have opposite signs.
three. a*b, a*c, b*c cannot all be negative, because their product is a square.

ind3. In a relation a*U_(r-1) + b*U_r + c*U_(r+1) = 0 apply the form of a valid cell in the row r: it is 0 at U_(r-1) and U_r and positive at U_(r+1), so c = 0. A valid cell in the row r+1 gives a = 0, and one in the row r-1 gives b = 0.
ind5. In a relation of V_(i-1), V_i, V_(i+1), U_(r-1), U_r with (i,r) and (i+1,r) valid, the form (i,r) is 0 at all of them but V_(i+1), and the form (i+1,r) at all but V_(i-1). A valid cell (t,r) with t not i, i+1 gives the coefficient of V_i. The rest is ind3.
comb. If dim E = 5, these five vectors are a basis. If F(i,r) and F(i+1,r) are 0 at w, the same two forms show that the coefficients of V_(i+1) and V_(i-1) are 0.

capV. Let U_(j-2), U_(j-1), U_j, U_(j+1) be independent and Dom(c,i,j). By comb in the rows j+1 and j-1, W_c = a*V_i + b*U_j + e*U_(j+1) = a'*V_i + b'*U_(j-2) + e'*U_(j-1). If a = a', independence gives W_c = a*V_i; the form of the fifth cell (t,j) is 0 at W_c and positive at V_i, so a = 0 and W_c = 0, a contradiction. So a is not a', and V_i is a combination of the four vectors.
val. For the valid cell (i,j-1) the form is 0 at U_(j-2), U_(j-1) and positive at U_j, U_(j+1); here m >= 4 is used.
dep. If Three(j) holds, these four vectors are dependent. Suppose not. By capV each V_i for the three columns is a combination, with the last two coefficients c_i, d_i. Apply F(i,j-1) to V_i (value 0) and to V_(i') (value > 0, as i is not i' and not i'+1). By two, d_i*d_(i') < 0 for each pair, against three.
next. In a non-trivial relation of the four vectors the coefficient of U_(j+1) is not 0 by ind3. So U_(j+1) is a combination of the three vectors before it.
planes. By next for j = j0+3, j0+4, ..., all U_k are in the span of U_(j0+1), U_(j0+2), U_(j0+3). This span has dimension at most 3. By ind3 each three neighbours are independent, so they span it.

sgn. Let the V_k be in the span of each three neighbours, and let y be in the span of the V. Write y = a*V_(t-1) + b*V_t + c*V_(t+1). For valid (t,r), F(t,r)(y) = c*F(t,r)(V_(t+1)), and the last factor is positive. So the sign of F(t,r)(y) is the sign of c for each r.
centre. By planes for both sides (here (S) and (S') are used) the spans of the V and of the U have dimension 3. By the basis of ind5 their sum is E. The vector U_(r+1) written in this basis gives a vector o, not 0, in both spans. By sgn, the sign of F(t,r)(o) depends only on t and depends only on r. By Conn it is constant. It is not 0, since a vector of the span of the V at which all valid forms are 0 is 0. So o or -o is positive at all valid forms.

reduction. The vectors o, V_0, V_1, U_0, U_1 span E, so they are a basis; let Phi give the coordinates. For y in the span of the V, the quotient F(t,r)(y)/F(t,r)(o) does not depend on r; for y in the span of the U it does not depend on t. Let a_t be the pair of quotients for V_0, V_1, and b_r the pair for U_0, U_1. Then F(t,r)(x) = F(t,r)(o)*(x_0 + a_t.(x_1,x_2) + b_r.(x_3,x_4)) with x_k the coordinates of Phi(x). The vector V_i has the coordinates 3 and 4 equal to 0, so its other coordinates give an affine function which is >= 0 at all a_t, and 0 exactly for t = i, i+1 (each column has a valid cell). The same is true for the U_j and b_r.
reduction_caps. Put x = W_c in this formula. The factor F(t,r)(o) is positive, so the affine sum has the sign and the zeros of F(t,r)(W_c).

The other results of the file.
The reduction theorem for capped free sums of two ARBITRARY convex polygons (n and m sides, n, m >= 4): in every realization both vertex cycles are planar, the two planes have one common centre, and the realization is a pair of convex polygons with the same cyclic order; each cap is a pair of affine functions on their planes.
Let V_i, U_j be the polygon vertices, W_c the caps, F(t,r) the facet form of the valid cell (t,r). F(t,r) is 0 at V_(t-1), V_t, U_(r-1), U_r and at the caps with (t,r) in the rim, and positive at all other vertices. Step 1. U(r-1), U r, U(r+1) are independent; if (i,r), (i+1,r) are valid, then V(i-1), V i, V(i+1), U(r-1), U r are a basis of E. So a vector killed by F(i,r), F(i+1,r) is a combination of V i, U(r-1), U r. Step 2. Let row j have three domino caps at the columns i1, i2, i3, and suppose that U(j-2), .., U(j+1) are independent. A domino cap W at i is a combination of V i, U j, U(j+1) and of V i, U(j-2), U(j-1). The further rim cell (t,j) shows that the two coefficients of V i differ. So V i is in the span of the four U. This holds for i1, i2, i3. The form F(i_s,j-1) is 0 at U(j-2), U(j-1), V(i_s) and positive at U j, U(j+1) and at the other two V(i_q). So the coefficients of U(j+1) in V(i1), V(i2), V(i3) have pairwise opposite signs, which is impossible. Step 3. So U(j+1) is in the span of the three before it for all j except j0, j0+1, j0+2. The three vectors U(j0+1), U(j0+2), U(j0+3) span all the U. So the U span a space UU of dimension 3; the V span a space VV of dimension 3 in the same way. Step 4. VV + UU = E by Step 1. A combination gives o in VV and UU, o not 0. The sign of F(t,r)(o) depends only on t and only on r; the valid cells are connected, so there is one sign, and it is not 0. We may take it positive. Step 5. o, V 0, V 1, U 0, U 1 is a basis of E. The quotients F(t,r)(V 0)/F(t,r)(o), F(t,r)(V 1)/F(t,r)(o) depend only on t: they are the coordinates of a point a t of the plane; in the same way b r. So F(t,r)(x) = F(t,r)(o) (x0 + a1 x1 + a2 x2 + b1 x3 + b2 x4). The values at V_i show that the a t are the vertices of a convex polygon in the cyclic order.

Notes on the statements. `Side` is the table of ONE realization, seen from one factor (V, U, W, F are arbitrary); the theorem uses it for both factors. So the statement is for EVERY realization of the table, not near one. `ok` is "valid", `rim` is the rim; nothing is said about the cells in the holes, except that domino caps in one row are Apart (their two-cell holes are disjoint). `Conn` is (H3), written with functions of signs. No cited theorem, no table.

=== STATEMENTS
* nz : For natural numbers k, n with 0 < k < n: the class of k in Z/n is not 0.
  Reader verdict: FAITHFUL
* nz1 : For n >= 4: 1 is not 0 in Z/n.
  Reader verdict: FAITHFUL
* nz2 : For n >= 4: 2 is not 0 in Z/n.
  Reader verdict: FAITHFUL
* nz3 : For n >= 4: 3 is not 0 in Z/n.
  Reader verdict: FAITHFUL
* two : For real numbers c, d, c', d', P, R, P', R' with P > 0, P' > 0, c*P + d*R = 0, c'*P' + d'*R' = 0, c'*P + d'*R > 0 and c*P' + d*R' > 0: d*d' < 0.
  Reader verdict: FAITHFUL
* three : There are no real numbers a, b, c with a*b < 0, a*c < 0 and b*c < 0.
  Reader verdict: FAITHFUL
* v0 : Let (S) hold (the table defined above). If (t,r) is valid and t = i or t = i+1, then F(t,r)(V_i) = 0.
  Reader verdict: FAITHFUL
* u0 : Let (S) hold. If (t,r) is valid and r = j or r = j+1, then F(t,r)(U_j) = 0.
  Reader verdict: FAITHFUL
* vp : Let (S) hold. If (t,r) is valid, t is not i and t is not i+1, then F(t,r)(V_i) > 0.
  Reader verdict: FAITHFUL
* up : Let (S) hold. If (t,r) is valid, r is not j and r is not j+1, then F(t,r)(U_j) > 0.
  Reader verdict: FAITHFUL
* w0 : Let (S) hold. If (t,r) is valid and in the rim of the cap c, then F(t,r)(W_c) = 0.
  Reader verdict: FAITHFUL
* ind3 : Let m >= 4 and let (S) hold. For every r in Z/m and real a, b, c: if a*U_(r-1) + b*U_r + c*U_(r+1) = 0, then a = b = c = 0.
  Reader verdict: FAITHFUL
* ind5 : Let n, m >= 4 and let (S) hold. Let (i,r) and (i+1,r) be valid. For real a, b, c, d, e: if a*V_(i-1) + b*V_i + c*V_(i+1) + d*U_(r-1) + e*U_r = 0, then a = b = c = d = e = 0.
  Reader verdict: FAITHFUL
* comb : Let n, m >= 4, let E be finite-dimensional with dim E = 5 and let (S) hold. Let (i,r) and (i+1,r) be valid, and let w in E have F(i,r)(w) = 0 and F(i+1,r)(w) = 0. Then w = a*V_i + b*U_(r-1) + c*U_r for some real a, b, c.
  Reader verdict: FAITHFUL
* capV : Let n, m >= 4, dim E = 5 and let (S) hold. Let U_(j-2), U_(j-1), U_j, U_(j+1) be linearly independent (every relation of them has only zero coefficients), and let Dom(c,i,j) hold for some cap c. Then V_i is a real linear combination of these four vectors.
  Reader verdict: FAITHFUL
* val : Let m >= 4 and let (S) hold. If the cell (i,j-1) is valid, then F(i,j-1) is 0 at U_(j-2) and at U_(j-1), and is positive at U_j and at U_(j+1).
  Reader verdict: FAITHFUL
* dep : Let n, m >= 4, dim E = 5, let (S) hold and let Three(j) hold. Then U_(j-2), U_(j-1), U_j, U_(j+1) are not linearly independent.
  Reader verdict: FAITHFUL
* next : Let n, m >= 4, dim E = 5, let (S) hold and let Three(j) hold. Then U_(j+1) = a*U_(j-2) + b*U_(j-1) + c*U_j for some real a, b, c.
  Reader verdict: FAITHFUL
* planes : Let n, m >= 4, dim E = 5 and let (S) hold. For all j, k in Z/m there are real a, b, c with U_k = a*U_(j-1) + b*U_j + c*U_(j+1).
  Reader verdict: FAITHFUL
* sgn : Let n >= 4 and let (S) hold. Suppose that for all i, k in Z/n the vector V_k is a linear combination of V_(i-1), V_i, V_(i+1). Let y be in the span of all V_i, and t in Z/n. Then there is one sign s in {-1, 0, 1} such that the sign of F(t,r)(y) is s for every r with (t,r) valid.
  Reader verdict: FAITHFUL
* centre : Let n, m >= 4, dim E = 5, and let (S), the transposed table (S') and Conn hold. Then there is o in E that is in the span of the V_i and in the span of the U_j, with F(t,r)(o) > 0 for every valid cell (t,r); and every x in E is the sum of a vector of the span of the V_i and a vector of the span of the U_j.
  Reader verdict: FAITHFUL
* reduction : Let n, m >= 4, dim E = 5, and let (S), the transposed table (S') and Conn hold. Then there are points a_t in R^2 (t in Z/n), b_r in R^2 (r in Z/m), a linear isomorphism Phi from E to R^5 (coordinates 0 to 4) and real numbers k(t,r) such that: for each i in Z/n there are real u, v, w with u + v*(a_t)_1 + w*(a_t)_2 >= 0 for all t, with equality exactly for t = i and t = i+1, and the same for the points b_r; for each valid (t,r), k(t,r) > 0 and for all x in E, F(t,r)(x) = k(t,r)*(X_0 + (a_t)_1*X_1 + (a_t)_2*X_2 + (b_r)_1*X_3 + (b_r)_2*X_4) with X = Phi(x); the coordinates 3 and 4 of Phi(V_i) are 0 for all i; and the coordinates 1 and 2 of Phi(U_j) are 0 for all j.
  Reader verdict: FAITHFUL
* reduction_caps : Let (S) hold, and let a_t, b_r in R^2, a linear isomorphism Phi from E to R^5 and numbers k(t,r) be such that for each valid (t,r), k(t,r) > 0 and F(t,r)(x) = k(t,r)*T(t,r,Phi(x)) for all x, where T(t,r,X) = X_0 + (a_t)_1*X_1 + (a_t)_2*X_2 + (b_r)_1*X_3 + (b_r)_2*X_4. Then for each cap c and each valid (t,r): T(t,r,Phi(W_c)) >= 0, with the value 0 exactly if (t,r) is in the rim of c. (The numbers n and m are not 0. No other condition on n and m is needed here, and the isomorphism Phi gives dim E = 5.)
  Reader verdict: FAITHFUL
* Side, Conn, Poly, T : Theorem R in the form of a table. Let E have dimension 5, n, m >= 4, and let vectors V_i (i in Z/n), U_j (j in Z/m), W_c (caps) and linear forms F(t,r) for the valid cells have the signs of the table (Side, for both factors): F(t,r) >= 0 at all of them, F(t,r) = 0 at V_i exactly for t = i, i+1, at U_j exactly for r = j, j+1, at W_c exactly if (t,r) is in the rim of c; each cap has a valid cell off its rim; each row (column) has a valid cell off any two given columns (rows); each row and each column, with at most three consecutive exceptions, has three domino caps with disjoint holes; the valid cells are connected. Then there are two polygons a, b in the plane (for each side an affine function that is 0 at its two ends and positive at all other vertices), a linear isomorphism Phi of E onto R^5 and numbers k(t,r) > 0 with F(t,r)(x) = k(t,r) (y0 + a1 y1 + a2 y2 + b1 y3 + b2 y4), a = a_t, b = b_r, y = Phi(x), for all valid cells; the V_i have the last two coordinates 0, the U_j the second and third coordinate 0 (reduction). The caps keep their zeros and signs in these coordinates (reduction_caps).
* colval : On the span of the V, a valid form is c F(t,r)(V(t+1)) with c independent of the row
* vzero : a vector of the span of the V at which all valid forms are 0 is 0
* ospan : The span of the V is spanned by o, V 0, V 1
-/

/-! # Number fields: reduct

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4.Red

section Defs

variable {n m : ℕ} {E κ : Type}

/-- two columns of domino caps with disjoint holes -/
def Apart (a b : ZMod n) : Prop := a ≠ b ∧ a ≠ b + 1 ∧ b ≠ a + 1

/-- the cap c is a domino cap in row j at column i: the four corners {i,i+1} x {j-1,j+1} and one more cell (t,j) are in the rim, all valid -/
def Dom (ok : ZMod n → ZMod m → Prop) (rim : κ → ZMod n → ZMod m → Prop) (c : κ) (i : ZMod n) (j : ZMod m) : Prop :=
  (ok i (j - 1) ∧ ok (i + 1) (j - 1) ∧ ok i (j + 1) ∧ ok (i + 1) (j + 1)) ∧
  (rim c i (j - 1) ∧ rim c (i + 1) (j - 1) ∧ rim c i (j + 1) ∧ rim c (i + 1) (j + 1)) ∧ ∃ t, ok t j ∧ rim c t j ∧ t ≠ i ∧ t ≠ i + 1

/-- three domino caps in row j -/
def Three (ok : ZMod n → ZMod m → Prop) (rim : κ → ZMod n → ZMod m → Prop) (j : ZMod m) : Prop :=
  ∃ c₁ c₂ c₃ i₁ i₂ i₃, Dom ok rim c₁ i₁ j ∧ Dom ok rim c₂ i₂ j ∧ Dom ok rim c₃ i₃ j ∧ Apart i₁ i₂ ∧ Apart i₁ i₃ ∧ Apart i₂ i₃

/-- (H3): the valid cells are connected through common rows and columns -/
def Conn (ok : ZMod n → ZMod m → Prop) : Prop :=
  ∀ (a : ZMod n → SignType) (b : ZMod m → SignType), (∀ t r, ok t r → a t = b r) → ∃ s, (∀ t, a t = s) ∧ ∀ r, b r = s

/-- The table of a realization, seen from one factor: V, U the polygon vertices, W the caps, F the facet forms of the valid cells. -/
structure Side [AddCommGroup E] [Module ℝ E] (V : ZMod n → E) (U : ZMod m → E) (W : κ → E) (F : ZMod n → ZMod m → Dual ℝ E)
    (ok : ZMod n → ZMod m → Prop) (rim : κ → ZMod n → ZMod m → Prop) : Prop where
  fv : ∀ t r, ok t r → ∀ i, 0 ≤ F t r (V i) ∧ (F t r (V i) = 0 ↔ t = i ∨ t = i + 1)
  fu : ∀ t r, ok t r → ∀ j, 0 ≤ F t r (U j) ∧ (F t r (U j) = 0 ↔ r = j ∨ r = j + 1)
  fw : ∀ t r, ok t r → ∀ c, 0 ≤ F t r (W c) ∧ (F t r (W c) = 0 ↔ rim c t r)
  off : ∀ c, ∃ t r, ok t r ∧ ¬ rim c t r
  row : ∀ r a b, ∃ t, ok t r ∧ t ≠ a ∧ t ≠ b
  dom : ∃ j₀ : ZMod m, ∀ j, j ≠ j₀ → j ≠ j₀ + 1 → j ≠ j₀ + 2 → Three ok rim j

end Defs

/-! ## 1. Residues and signs -/

theorem nz {n : ℕ} (k : ℕ) (h0 : 0 < k) (h1 : k < n) : ((k : ℕ) : ZMod n) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff (ZMod n) n k] at h
  have := Nat.le_of_dvd h0 h
  omega

theorem nz1 {n : ℕ} (hn : 4 ≤ n) : (1 : ZMod n) ≠ 0 := by simpa using nz (n := n) 1 (by norm_num) (by omega)

theorem nz2 {n : ℕ} (hn : 4 ≤ n) : (2 : ZMod n) ≠ 0 := by simpa using nz (n := n) 2 (by norm_num) (by omega)

theorem nz3 {n : ℕ} (hn : 4 ≤ n) : (3 : ZMod n) ≠ 0 := by simpa using nz (n := n) 3 (by norm_num) (by omega)

theorem two {c d c' d' P R P' R' : ℝ} (hP : 0 < P) (hP' : 0 < P') (e : c * P + d * R = 0) (e' : c' * P' + d' * R' = 0)
    (g : 0 < c' * P + d' * R) (g' : 0 < c * P' + d * R') : d * d' < 0 := PT4.Cap.Pl.two hP hP' e e' g g'

theorem three {a b c : ℝ} (h1 : a * b < 0) (h2 : a * c < 0) (h3 : b * c < 0) : False := PT4.Cap.Pl.three h1 h2 h3

section

variable {n m : ℕ} {E κ : Type} [AddCommGroup E] [Module ℝ E] {V : ZMod n → E} {U : ZMod m → E} {W : κ → E} {F : ZMod n → ZMod m → Dual ℝ E}
  {ok : ZMod n → ZMod m → Prop} {rim : κ → ZMod n → ZMod m → Prop}

theorem v0 (h : Side V U W F ok rim) {t : ZMod n} {r : ZMod m} {i : ZMod n} (hok : ok t r) (e : t = i ∨ t = i + 1) : F t r (V i) = 0 := (h.fv t r hok i).2.2 e

theorem u0 (h : Side V U W F ok rim) {t : ZMod n} {r j : ZMod m} (hok : ok t r) (e : r = j ∨ r = j + 1) : F t r (U j) = 0 := (h.fu t r hok j).2.2 e

theorem vp (h : Side V U W F ok rim) {t : ZMod n} {r : ZMod m} {i : ZMod n} (hok : ok t r) (h1 : t ≠ i) (h2 : t ≠ i + 1) : 0 < F t r (V i) :=
  lt_of_le_of_ne (h.fv t r hok i).1 fun e => ((h.fv t r hok i).2.1 e.symm).elim h1 h2

theorem up (h : Side V U W F ok rim) {t : ZMod n} {r j : ZMod m} (hok : ok t r) (h1 : r ≠ j) (h2 : r ≠ j + 1) : 0 < F t r (U j) :=
  lt_of_le_of_ne (h.fu t r hok j).1 fun e => ((h.fu t r hok j).2.1 e.symm).elim h1 h2

theorem w0 (h : Side V U W F ok rim) {t : ZMod n} {r : ZMod m} {c : κ} (hok : ok t r) (e : rim c t r) : F t r (W c) = 0 := (h.fw t r hok c).2.2 e

theorem Wne (h : Side V U W F ok rim) (c : κ) : W c ≠ 0 := by
  obtain ⟨t, r, k, e⟩ := h.off c
  intro q
  exact e ((h.fw t r k c).2.1 (by rw [q, map_zero]))

/-! ## 2. Step 1: independence -/

theorem ind3 (hm : 4 ≤ m) (h : Side V U W F ok rim) (r : ZMod m) {a b c : ℝ} (e : a • U (r - 1) + b • U r + c • U (r + 1) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have n1 := nz1 hm
  have n2 := nz2 hm
  have hc : c = 0 := by
    obtain ⟨t, ht, _⟩ := h.row r 0 0
    have e1 := congrArg (F t r) e
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at e1
    rw [u0 h ht (j := r - 1) (.inr (by ring)), u0 h ht (j := r) (.inl rfl)] at e1
    have p1 := up h ht (j := r + 1) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
    have : c * F t r (U (r + 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  have ha : a = 0 := by
    obtain ⟨t, ht, _⟩ := h.row (r + 1) 0 0
    have e1 := congrArg (F t (r + 1)) e
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at e1
    rw [u0 h ht (j := r) (.inr rfl), u0 h ht (j := r + 1) (.inl rfl)] at e1
    have p1 := up h ht (j := r - 1) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
    have : a * F t (r + 1) (U (r - 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  refine ⟨ha, ?_, hc⟩
  obtain ⟨t, ht, _⟩ := h.row (r - 1) 0 0
  have e1 := congrArg (F t (r - 1)) e
  rw [ha, hc] at e1
  simp only [map_add, map_smul, smul_eq_mul, map_zero, zero_mul, zero_add, add_zero] at e1
  have p1 := up h ht (j := r) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
  exact (mul_eq_zero.1 e1).resolve_right p1.ne'

theorem ind5 (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim) (i : ZMod n) (r : ZMod m) (o1 : ok i r) (o2 : ok (i + 1) r) {a b c d e : ℝ}
    (q : a • V (i - 1) + b • V i + c • V (i + 1) + d • U (r - 1) + e • U r = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  have hc : c = 0 := by
    have e1 := congrArg (F i r) q
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at e1
    rw [v0 h o1 (i := i - 1) (.inr (by ring)), v0 h o1 (i := i) (.inl rfl), u0 h o1 (j := r - 1) (.inr (by ring)), u0 h o1 (j := r) (.inl rfl)] at e1
    have p1 := vp h o1 (i := i + 1) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
    have : c * F i r (V (i + 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  have ha : a = 0 := by
    have e1 := congrArg (F (i + 1) r) q
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at e1
    rw [v0 h o2 (i := i) (.inr rfl), v0 h o2 (i := i + 1) (.inl rfl), u0 h o2 (j := r - 1) (.inr (by ring)), u0 h o2 (j := r) (.inl rfl)] at e1
    have p1 := vp h o2 (i := i - 1) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
    have : a * F (i + 1) r (V (i - 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  have hb : b = 0 := by
    obtain ⟨t, ht, t1, t2⟩ := h.row r i (i + 1)
    have e1 := congrArg (F t r) q
    rw [ha, hc] at e1
    simp only [map_add, map_smul, smul_eq_mul, map_zero, zero_mul, zero_add, add_zero] at e1
    rw [u0 h ht (j := r - 1) (.inr (by ring)), u0 h ht (j := r) (.inl rfl)] at e1
    have p1 := vp h ht t1 t2
    have : b * F t r (V i) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  rw [ha, hb, hc] at q
  have q' : d • U (r - 1) + e • U r + (0 : ℝ) • U (r + 1) = 0 := by simpa using q
  obtain ⟨hd, he, _⟩ := ind3 hm h r q'
  exact ⟨ha, hb, hc, hd, he⟩

theorem gen5 [FiniteDimensional ℝ E] (hn : 4 ≤ n) (hm : 4 ≤ m) (hd : finrank ℝ E = 5) (h : Side V U W F ok rim) (i : ZMod n) (r : ZMod m) (o1 : ok i r) (o2 : ok (i + 1) r)
    (w : E) : ∃ a b c d e : ℝ, a • V (i - 1) + b • V i + c • V (i + 1) + d • U (r - 1) + e • U r = w := by
  have li : LinearIndependent ℝ ![V (i - 1), V i, V (i + 1), U (r - 1), U r] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_five] at hg
    obtain ⟨a0, a1, a2, a3, a4⟩ := ind5 hn hm h i r o1 o2 hg
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp [hd])
  have hW : w ∈ Submodule.span ℝ (Set.range ![V (i - 1), V i, V (i + 1), U (r - 1), U r]) := by rw [sp]; trivial
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hW
  rw [Fin.sum_univ_five] at hg
  exact ⟨g 0, g 1, g 2, g 3, g 4, hg⟩

/-- a vector that is killed by F(i,r) and F(i+1,r) is a combination of V i, U(r-1), U r -/
theorem comb [FiniteDimensional ℝ E] (hn : 4 ≤ n) (hm : 4 ≤ m) (hd : finrank ℝ E = 5) (h : Side V U W F ok rim) (i : ZMod n) (r : ZMod m) (o1 : ok i r) (o2 : ok (i + 1) r) (w : E)
    (w1 : F i r w = 0) (w2 : F (i + 1) r w = 0) : ∃ a b c : ℝ, w = a • V i + b • U (r - 1) + c • U r := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  obtain ⟨g0, g1, g2, g3, g4, q⟩ := gen5 hn hm hd h i r o1 o2 w
  have hc : g2 = 0 := by
    have e1 := congrArg (F i r) q
    simp only [map_add, map_smul, smul_eq_mul] at e1
    rw [w1, v0 h o1 (i := i - 1) (.inr (by ring)), v0 h o1 (i := i) (.inl rfl), u0 h o1 (j := r - 1) (.inr (by ring)), u0 h o1 (j := r) (.inl rfl)] at e1
    have p1 := vp h o1 (i := i + 1) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
    have : g2 * F i r (V (i + 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  have ha : g0 = 0 := by
    have e1 := congrArg (F (i + 1) r) q
    simp only [map_add, map_smul, smul_eq_mul] at e1
    rw [w2, v0 h o2 (i := i) (.inr rfl), v0 h o2 (i := i + 1) (.inl rfl), u0 h o2 (j := r - 1) (.inr (by ring)), u0 h o2 (j := r) (.inl rfl)] at e1
    have p1 := vp h o2 (i := i - 1) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
    have : g0 * F (i + 1) r (V (i - 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  refine ⟨g1, g3, g4, ?_⟩
  rw [← q, ha, hc]
  simp

/-! ## 3. Step 2: four neighbours are dependent -/

/-- if U(j-2), .., U(j+1) are independent and there is a domino cap in row j at column i, then V i is in their span -/
theorem capV [FiniteDimensional ℝ E] (hn : 4 ≤ n) (hm : 4 ≤ m) (hd : finrank ℝ E = 5) (h : Side V U W F ok rim) (j : ZMod m)
    (H : ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) (i : ZMod n) (c : κ) (D : Dom ok rim c i j) :
    ∃ x y z u : ℝ, V i = x • U (j - 2) + y • U (j - 1) + z • U j + u • U (j + 1) := by
  obtain ⟨⟨o1, o2, o3, o4⟩, ⟨r1, r2, r3, r4⟩, t, ot, rt, t1, t2⟩ := D
  obtain ⟨a, b, e, q⟩ := comb hn hm hd h i (j + 1) o3 o4 (W c) (w0 h o3 r3) (w0 h o4 r4)
  obtain ⟨a', b', e', q'⟩ := comb hn hm hd h i (j - 1) o1 o2 (W c) (w0 h o1 r1) (w0 h o2 r2)
  rw [show j + 1 - 1 = j by ring] at q
  rw [show j - 1 - 1 = j - 2 by ring] at q'
  by_cases haa : a = a'
  · exfalso
    have z : (-b') • U (j - 2) + (-e') • U (j - 1) + b • U j + e • U (j + 1) = 0 := by
      have : a • V i + b • U j + e • U (j + 1) = a • V i + b' • U (j - 2) + e' • U (j - 1) := by rw [← q, q', haa]
      linear_combination (norm := module) this
    obtain ⟨_, _, hb, he⟩ := H _ _ _ _ z
    have q2 : W c = a • V i := by rw [q, hb, he]; simp
    have w1 := w0 h ot rt
    rw [q2, map_smul, smul_eq_mul] at w1
    have ha : a = 0 := (mul_eq_zero.1 w1).resolve_right (vp h ot t1 t2).ne'
    exact Wne h c (by rw [q2, ha, zero_smul])
  · have hne : a - a' ≠ 0 := sub_ne_zero.2 haa
    have z : (a - a') • V i = b' • U (j - 2) + e' • U (j - 1) + (-b) • U j + (-e) • U (j + 1) := by
      have : a • V i + b • U j + e • U (j + 1) = a' • V i + b' • U (j - 2) + e' • U (j - 1) := by rw [← q, q']
      linear_combination (norm := module) this
    refine ⟨(a - a')⁻¹ * b', (a - a')⁻¹ * e', (a - a')⁻¹ * (-b), (a - a')⁻¹ * (-e), ?_⟩
    calc V i = (a - a')⁻¹ • ((a - a') • V i) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = _ := by rw [z]; simp only [smul_add, smul_smul]

theorem val (hm : 4 ≤ m) (h : Side V U W F ok rim) (j : ZMod m) (i : ZMod n) (o : ok i (j - 1)) :
    F i (j - 1) (U (j - 2)) = 0 ∧ F i (j - 1) (U (j - 1)) = 0 ∧ 0 < F i (j - 1) (U j) ∧ 0 < F i (j - 1) (U (j + 1)) := by
  have n1 := nz1 hm
  have n2 := nz2 hm
  have n3 := nz3 hm
  exact ⟨u0 h o (.inr (by ring)), u0 h o (.inl rfl), up h o (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x)),
    up h o (fun x => n2 (by linear_combination -x)) (fun x => n3 (by linear_combination -x))⟩

/-- the claim of Step 2: this is the place where the three domino caps are used -/
theorem dep [FiniteDimensional ℝ E] (hn : 4 ≤ n) (hm : 4 ≤ m) (hd : finrank ℝ E = 5) (h : Side V U W F ok rim) (j : ZMod m) (D : Three ok rim j) :
    ¬ ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro H
  obtain ⟨c₁, c₂, c₃, i₁, i₂, i₃, D1, D2, D3, f12, f13, f23⟩ := D
  have pair : ∀ i i' (_ : Apart i i') (_ : ok i (j - 1)) (_ : ok i' (j - 1)), ∀ a b c d a' b' c' d' : ℝ,
      V i = a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) →
      V i' = a' • U (j - 2) + b' • U (j - 1) + c' • U j + d' • U (j + 1) → d * d' < 0 := by
    intro i i' f o o' a b c d a' b' c' d' q q'
    obtain ⟨f1, f2, f4⟩ := f
    obtain ⟨z1, z2, p1, _⟩ := val hm h j i o
    obtain ⟨z1', z2', p1', _⟩ := val hm h j i' o'
    have e1 := v0 h o (i := i) (.inl rfl)
    have e2 := v0 h o' (i := i') (.inl rfl)
    have g1 := vp h o (i := i') f1 f2
    have g2 := vp h o' (i := i) (fun x => f1 x.symm) f4
    rw [q] at e1 g2
    rw [q'] at e2 g1
    simp only [map_add, map_smul, smul_eq_mul, z1, z2, z1', z2', mul_zero, zero_add] at e1 e2 g1 g2
    exact two p1 p1' e1 e2 g1 g2
  obtain ⟨_, _, _, _, q1⟩ := capV hn hm hd h j H i₁ c₁ D1
  obtain ⟨_, _, _, _, q2⟩ := capV hn hm hd h j H i₂ c₂ D2
  obtain ⟨_, _, _, _, q3⟩ := capV hn hm hd h j H i₃ c₃ D3
  exact three (pair _ _ f12 D1.1.1 D2.1.1 _ _ _ _ _ _ _ _ q1 q2) (pair _ _ f13 D1.1.1 D3.1.1 _ _ _ _ _ _ _ _ q1 q3) (pair _ _ f23 D2.1.1 D3.1.1 _ _ _ _ _ _ _ _ q2 q3)

theorem next [FiniteDimensional ℝ E] (hn : 4 ≤ n) (hm : 4 ≤ m) (hd : finrank ℝ E = 5) (h : Side V U W F ok rim) (j : ZMod m) (D : Three ok rim j) :
    ∃ a b c : ℝ, U (j + 1) = a • U (j - 2) + b • U (j - 1) + c • U j := by
  have H := dep hn hm hd h j D
  push Not at H
  obtain ⟨a, b, c, d, e, hne⟩ := H
  have hd0 : d ≠ 0 := by
    intro hd0
    have q : a • U (j - 1 - 1) + b • U (j - 1) + c • U (j - 1 + 1) = 0 := by
      rw [show j - 1 - 1 = j - 2 by ring, show j - 1 + 1 = j by ring]
      rw [hd0, zero_smul, add_zero] at e
      exact e
    obtain ⟨ha, hb, hc⟩ := ind3 hm h (j - 1) q
    exact hne ha hb hc hd0
  refine ⟨-(d⁻¹ * a), -(d⁻¹ * b), -(d⁻¹ * c), ?_⟩
  have e' : d • U (j + 1) = -(a • U (j - 2) + b • U (j - 1) + c • U j) := by linear_combination (norm := module) e
  calc U (j + 1) = d⁻¹ • (d • U (j + 1)) := by rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
    _ = _ := by rw [e']; simp only [smul_neg, smul_add, smul_smul, neg_smul, neg_add]

/-! ## 4. Step 3: the planes -/

theorem planes [NeZero m] [FiniteDimensional ℝ E] (hn : 4 ≤ n) (hm : 4 ≤ m) (hd : finrank ℝ E = 5) (h : Side V U W F ok rim) (j k : ZMod m) :
    ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1) := by
  obtain ⟨j₀, hj⟩ := h.dom
  let S := Submodule.span ℝ ({U (j₀ + 1), U (j₀ + 2), U (j₀ + 3)} : Set E)
  have key : ∀ u : ℕ, u + 3 ≤ m → U (j₀ + 1 + u) ∈ S ∧ U (j₀ + 2 + u) ∈ S ∧ U (j₀ + 3 + u) ∈ S := by
    intro u
    induction u with
    | zero =>
      intro _
      simp only [Nat.cast_zero, add_zero]
      exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
    | succ u ih =>
      intro hu
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have e1 : j₀ + 1 + ((u + 1 : ℕ) : ZMod m) = j₀ + 2 + u := by push_cast; ring
      have e2 : j₀ + 2 + ((u + 1 : ℕ) : ZMod m) = j₀ + 3 + u := by push_cast; ring
      have e3 : j₀ + 3 + ((u + 1 : ℕ) : ZMod m) = j₀ + 3 + u + 1 := by push_cast; ring
      rw [e1, e2, e3]
      refine ⟨h2, h3, ?_⟩
      have k3 : ((u + 3 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      have k2 : ((u + 2 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      have k1 : ((u + 1 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      push_cast at k1 k2 k3
      obtain ⟨a, b, c, q⟩ := next hn hm hd h (j₀ + 3 + u) (hj _ (fun x => k3 (by linear_combination x)) (fun x => k2 (by linear_combination x)) (fun x => k1 (by linear_combination x)))
      rw [show j₀ + 3 + (u : ZMod m) - 2 = j₀ + 1 + u by ring, show j₀ + 3 + (u : ZMod m) - 1 = j₀ + 2 + u by ring] at q
      rw [q]
      exact S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ h2)) (S.smul_mem _ h3)
  have all : ∀ k, U k ∈ S := by
    intro k
    obtain ⟨w, hw, hk⟩ : ∃ w : ℕ, w < m ∧ k = j₀ + 1 + w := ⟨(k - j₀ - 1).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩
    obtain ⟨_, l2, l3⟩ := key (m - 3) (by omega)
    rcases Nat.lt_or_ge w (m - 2) with c | c
    · rw [hk]; exact (key w (by omega)).1
    rcases Nat.lt_or_ge w (m - 1) with c' | c'
    · have : ((w : ℕ) : ZMod m) = 1 + ((m - 3 : ℕ) : ZMod m) := by
        rw [show w = 1 + (m - 3) by omega]; push_cast; ring
      rw [hk, this]
      convert l2 using 2; ring
    · have : ((w : ℕ) : ZMod m) = 2 + ((m - 3 : ℕ) : ZMod m) := by
        rw [show w = 2 + (m - 3) by omega]; push_cast; ring
      rw [hk, this]
      convert l3 using 2; ring
  -- S has dimension at most 3, so three independent vectors of S span it
  have li : LinearIndependent ℝ ![U (j - 1), U j, U (j + 1)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    obtain ⟨a0, a1, a2⟩ := ind3 hm h j hg
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
  have le : Submodule.span ℝ (Set.range ![U (j - 1), U j, U (j + 1)]) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact all _
    · exact all _
    · exact all _
  have r1 : finrank ℝ (Submodule.span ℝ (Set.range ![U (j - 1), U j, U (j + 1)])) = 3 := by rw [finrank_span_eq_card li, Fintype.card_fin]
  have r2 : finrank ℝ S ≤ 3 := by
    classical
    have := finrank_span_finset_le_card (R := ℝ) (({U (j₀ + 1), U (j₀ + 2), U (j₀ + 3)} : Finset E))
    have c3 : (({U (j₀ + 1), U (j₀ + 2), U (j₀ + 3)} : Finset E)).card ≤ 3 := Finset.card_le_three
    simp only [Finset.coe_insert, Finset.coe_singleton] at this
    exact this.trans c3
  have eq := Submodule.eq_of_le_of_finrank_le le (by rw [r1]; exact r2)
  have hk : U k ∈ Submodule.span ℝ (Set.range ![U (j - 1), U j, U (j + 1)]) := by rw [eq]; exact all k
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hk
  rw [Fin.sum_univ_three] at hg
  exact ⟨g 0, g 1, g 2, hg.symm⟩

/-! ## 5. Step 4: the common centre -/

theorem in_three [NeZero n] (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) (i : ZMod n) {y : E}
    (hy : y ∈ Submodule.span ℝ (Set.range V)) : ∃ a b c : ℝ, y = a • V (i - 1) + b • V i + c • V (i + 1) := by
  have le : Submodule.span ℝ (Set.range V) ≤ Submodule.span ℝ ({V (i - 1), V i, V (i + 1)} : Set E) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨a, b, c, q⟩ := pV i k
    exact Submodule.mem_span_triple.2 ⟨a, b, c, q.symm⟩
  obtain ⟨a, b, c, q⟩ := Submodule.mem_span_triple.1 (le hy)
  exact ⟨a, b, c, q.symm⟩

/-- on the span of the V, a valid form is c F(t,r)(V(t+1)) with c independent of the row -/
theorem colval [NeZero n] (hn : 4 ≤ n) (h : Side V U W F ok rim) (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) (t : ZMod n) {y : E}
    (hy : y ∈ Submodule.span ℝ (Set.range V)) : ∃ c : ℝ, ∀ r, ok t r → F t r y = c * F t r (V (t + 1)) ∧ 0 < F t r (V (t + 1)) := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  obtain ⟨a, b, c, q⟩ := in_three pV t hy
  refine ⟨c, fun r k => ⟨?_, vp h k (i := t + 1) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))⟩⟩
  rw [q]
  simp only [map_add, map_smul, smul_eq_mul, v0 h k (i := t - 1) (.inr (by ring)), v0 h k (i := t) (.inl rfl), mul_zero, zero_add]

theorem sgn [NeZero n] (hn : 4 ≤ n) (h : Side V U W F ok rim) (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) {y : E}
    (hy : y ∈ Submodule.span ℝ (Set.range V)) (t : ZMod n) : ∃ s : SignType, ∀ r, ok t r → SignType.sign (F t r y) = s := by
  obtain ⟨c, hc⟩ := colval hn h pV t hy
  exact ⟨SignType.sign c, fun r k => by rw [(hc r k).1, sign_mul, sign_pos (hc r k).2, mul_one]⟩

/-- a vector of the span of the V at which all valid forms are 0 is 0 -/
theorem vzero [NeZero n] (hn : 4 ≤ n) (h : Side V U W F ok rim) (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r))
    (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) {y : E}
    (hy : y ∈ Submodule.span ℝ (Set.range V)) (e : ∀ t r, ok t r → F t r y = 0) : y = 0 := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  obtain ⟨a, b, c, q⟩ := in_three pV 0 hy
  have c0 : c = 0 := by
    obtain ⟨r, k, _⟩ := h'.row 0 0 0
    have e1 := e 0 r k
    rw [q] at e1
    simp only [map_add, map_smul, smul_eq_mul, v0 h k (i := 0 - 1) (.inr (by ring)), v0 h k (i := 0) (.inl rfl), mul_zero, zero_add] at e1
    have p1 := (vp h k (i := 0 + 1) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))).ne'
    rw [zero_add] at p1
    exact (mul_eq_zero.1 e1).resolve_right p1
  have a0 : a = 0 := by
    obtain ⟨r, k, _⟩ := h'.row (0 + 1) 0 0
    have e1 := e (0 + 1) r k
    rw [q] at e1
    simp only [map_add, map_smul, smul_eq_mul, v0 h k (i := 0 + 1) (.inl rfl), v0 h k (i := 0) (.inr rfl), mul_zero, add_zero] at e1
    exact (mul_eq_zero.1 e1).resolve_right (vp h k (i := 0 - 1) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))).ne'
  have b0 : b = 0 := by
    obtain ⟨r, k, _⟩ := h'.row (0 - 1) 0 0
    have e1 := e (0 - 1) r k
    rw [q, a0, c0] at e1
    simp only [map_add, map_smul, smul_eq_mul, zero_mul, zero_add, add_zero] at e1
    exact (mul_eq_zero.1 e1).resolve_right (vp h k (i := 0) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))).ne'
  rw [q, a0, b0, c0]; module

theorem centre [NeZero n] [NeZero m] [FiniteDimensional ℝ E] (hn : 4 ≤ n) (hm : 4 ≤ m) (hd : finrank ℝ E = 5) (h : Side V U W F ok rim)
    (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r)) (conn : Conn ok) :
    ∃ o : E, o ∈ Submodule.span ℝ (Set.range V) ∧ o ∈ Submodule.span ℝ (Set.range U) ∧ (∀ t r, ok t r → 0 < F t r o) ∧
      ∀ x : E, ∃ y ∈ Submodule.span ℝ (Set.range V), ∃ w ∈ Submodule.span ℝ (Set.range U), x = y + w := by
  have pU := planes hn hm hd h
  have pV := planes hm hn hd h'
  have n1 := nz1 hm
  have n2 := nz2 hm
  have n3 := nz3 hm
  have mV : ∀ i, V i ∈ Submodule.span ℝ (Set.range V) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have mU : ∀ i, U i ∈ Submodule.span ℝ (Set.range U) := fun i => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨j₀, hj⟩ := h.dom
  obtain ⟨c, _, _, i, _, _, ⟨⟨_, _, o3, o4⟩, _⟩, _⟩ := hj (j₀ + 3) (fun x => n3 (by linear_combination x)) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
  generalize j₀ + 3 + 1 = r at o3 o4
  have sum : ∀ x : E, ∃ y ∈ Submodule.span ℝ (Set.range V), ∃ w ∈ Submodule.span ℝ (Set.range U), x = y + w := by
    intro v
    obtain ⟨a, b, c, x, y, e⟩ := gen5 hn hm hd h i r o3 o4 v
    refine ⟨a • V (i - 1) + b • V i + c • V (i + 1), ?_, x • U (r - 1) + y • U r, ?_, by rw [← e]; module⟩
    · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mV _)) (Submodule.smul_mem _ _ (mV _))) (Submodule.smul_mem _ _ (mV _))
    · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _))
  obtain ⟨o, o1, o2, o0⟩ : ∃ o : E, o ∈ Submodule.span ℝ (Set.range V) ∧ o ∈ Submodule.span ℝ (Set.range U) ∧ o ≠ 0 := by
    obtain ⟨a, b, c, x, y, e⟩ := gen5 hn hm hd h i r o3 o4 (U (r + 1))
    have e' : a • V (i - 1) + b • V i + c • V (i + 1) = (-x) • U (r - 1) + (-y) • U r + (1 : ℝ) • U (r + 1) := by rw [← e]; module
    refine ⟨a • V (i - 1) + b • V i + c • V (i + 1), ?_, ?_, fun e0 => ?_⟩
    · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mV _)) (Submodule.smul_mem _ _ (mV _))) (Submodule.smul_mem _ _ (mV _))
    · rw [e']
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _))) (Submodule.smul_mem _ _ (mU _))
    · rw [e'] at e0
      exact one_ne_zero (ind3 hm h r e0).2.2
  choose s hs using sgn hn h pV o1
  choose s' hs' using sgn hm h' pU o2
  obtain ⟨z, za, _⟩ := conn s s' fun t r k => (hs t r k).symm.trans (hs' r t k)
  have all : ∀ t r, ok t r → SignType.sign (F t r o) = z := fun t r k => (hs t r k).trans (za t)
  rcases SignType.trichotomy z with c | c | c
  · refine ⟨-o, Submodule.neg_mem _ o1, Submodule.neg_mem _ o2, fun t r k => ?_, sum⟩
    have := sign_eq_neg_one_iff.1 ((all t r k).trans c)
    rw [map_neg]; linarith
  · exact absurd (vzero hn h h' pV o1 fun t r k => sign_eq_zero_iff.1 ((all t r k).trans c)) o0
  · exact ⟨o, o1, o2, fun t r k => sign_eq_one_iff.1 ((all t r k).trans c), sum⟩

/-- the span of the V is spanned by o, V 0, V 1 -/
theorem ospan [NeZero n] (h : Side V U W F ok rim) (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r))
    (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) {o : E} (o1 : o ∈ Submodule.span ℝ (Set.range V))
    (hp : ∀ t r, ok t r → 0 < F t r o) {y : E} (hy : y ∈ Submodule.span ℝ (Set.range V)) : ∃ a b c : ℝ, y = a • o + b • V 0 + c • V 1 := by
  obtain ⟨a, b, c, q⟩ := in_three pV 1 hy
  obtain ⟨a', b', c', q'⟩ := in_three pV 1 o1
  rw [show (1 : ZMod n) - 1 = 0 by ring] at q q'
  obtain ⟨r, k, _⟩ := h'.row 1 0 0
  have c0 : c' ≠ 0 := by
    intro c0
    have e := hp 1 r k
    rw [q', c0] at e
    simp only [map_add, map_smul, smul_eq_mul, zero_mul, add_zero, v0 h k (i := 0) (.inr (by ring)), v0 h k (i := 1) (.inl rfl), mul_zero] at e
    exact lt_irrefl _ e
  refine ⟨c * c'⁻¹, a - c * c'⁻¹ * a', b - c * c'⁻¹ * b', ?_⟩
  have e : c • V (1 + 1) = (c * c'⁻¹) • (c' • V (1 + 1)) := by rw [smul_smul, mul_assoc, inv_mul_cancel₀ c0, mul_one]
  rw [q, e, show c' • V (1 + 1) = o - a' • V 0 - b' • V 1 by rw [q']; module]
  module

end

/-! ## 6. Step 5: the two polygons -/

/-- the form of a cell in coordinates: x = [f,g], f = x0 + x1 p1 + x2 p2, g = x3 q1 + x4 q2 -/
def T (p q : ℝ × ℝ) (x : Fin 5 → ℝ) : ℝ := x 0 + p.1 * x 1 + p.2 * x 2 + q.1 * x 3 + q.2 * x 4

/-- (C): the points a t are the vertices of a strictly convex polygon in this cyclic order: each pair t, t+1 is on a side line -/
def Poly {n : ℕ} (a : ZMod n → ℝ × ℝ) : Prop :=
  ∀ i, ∃ u v w : ℝ, ∀ t, 0 ≤ u + v * (a t).1 + w * (a t).2 ∧ (u + v * (a t).1 + w * (a t).2 = 0 ↔ t = i ∨ t = i + 1)

section

variable {n m : ℕ} [NeZero n] [NeZero m] {E κ : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {V : ZMod n → E} {U : ZMod m → E} {W : κ → E}
  {F : ZMod n → ZMod m → Dual ℝ E} {ok : ZMod n → ZMod m → Prop} {rim : κ → ZMod n → ZMod m → Prop}

theorem reduction (hn : 4 ≤ n) (hm : 4 ≤ m) (hd : finrank ℝ E = 5) (h : Side V U W F ok rim)
    (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r)) (conn : Conn ok) :
    ∃ (a : ZMod n → ℝ × ℝ) (b : ZMod m → ℝ × ℝ) (Φ : E ≃ₗ[ℝ] (Fin 5 → ℝ)) (k : ZMod n → ZMod m → ℝ), Poly a ∧ Poly b ∧
      (∀ t r, ok t r → 0 < k t r ∧ ∀ x, F t r x = k t r * T (a t) (b r) (Φ x)) ∧
      (∀ i, Φ (V i) 3 = 0 ∧ Φ (V i) 4 = 0) ∧ (∀ j, Φ (U j) 1 = 0 ∧ Φ (U j) 2 = 0) := by
  obtain ⟨o, o1, o2, op, sum⟩ := centre hn hm hd h h' conn
  have pU := planes hn hm hd h
  have pV := planes hm hn hd h'
  have mV : ∀ i, V i ∈ Submodule.span ℝ (Set.range V) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have mU : ∀ i, U i ∈ Submodule.span ℝ (Set.range U) := fun i => Submodule.subset_span ⟨i, rfl⟩
  -- the basis o, V 0, V 1, U 0, U 1
  have top : ⊤ ≤ Submodule.span ℝ (Set.range ![o, V 0, V 1, U 0, U 1]) := by
    intro x _
    obtain ⟨y, hy, w, hw, e⟩ := sum x
    obtain ⟨a, b, c, q⟩ := ospan h h' pV o1 op hy
    obtain ⟨a', b', c', q'⟩ := ospan h' h pU o2 (fun r t k => op t r k) hw
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨![a + a', b, c, b', c'], ?_⟩
    rw [Fin.sum_univ_five, e, q, q']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    module
  let B : Basis (Fin 5) ℝ E := basisOfTopLeSpanOfCardEqFinrank ![o, V 0, V 1, U 0, U 1] top (by simp [hd])
  have hB : ∀ i, B i = ![o, V 0, V 1, U 0, U 1] i := fun i => by simp [B]
  have rep : ∀ x : E, x = B.equivFun x 0 • o + B.equivFun x 1 • V 0 + B.equivFun x 2 • V 1 + B.equivFun x 3 • U 0 + B.equivFun x 4 • U 1 := by
    intro x
    have e := B.sum_equivFun x
    rw [Fin.sum_univ_five, hB, hB, hB, hB, hB] at e
    exact e.symm
  have co : ∀ x0 x1 x2 x3 x4 : ℝ, B.equivFun (x0 • o + x1 • V 0 + x2 • V 1 + x3 • U 0 + x4 • U 1) = ![x0, x1, x2, x3, x4] := by
    intro x0 x1 x2 x3 x4
    have e : x0 • o + x1 • V 0 + x2 • V 1 + x3 • U 0 + x4 • U 1 = ∑ i, (![x0, x1, x2, x3, x4] : Fin 5 → ℝ) i • B i := by
      rw [Fin.sum_univ_five, hB, hB, hB, hB, hB]; rfl
    rw [e, ← B.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
  -- the quotients F(t,r)(y) / F(t,r)(o) depend on one index only
  have ratio : ∀ y ∈ Submodule.span ℝ (Set.range V), ∀ t, ∃ q : ℝ, ∀ r, ok t r → F t r y = F t r o * q := by
    intro y hy t
    obtain ⟨c, hc⟩ := colval hn h pV t hy
    obtain ⟨c', hc'⟩ := colval hn h pV t o1
    refine ⟨c / c', fun r k => ?_⟩
    have c0 : c' ≠ 0 := by
      intro c0
      have := op t r k
      rw [(hc' r k).1, c0, zero_mul] at this
      exact lt_irrefl _ this
    rw [(hc r k).1, (hc' r k).1]; field_simp
  have ratio' : ∀ y ∈ Submodule.span ℝ (Set.range U), ∀ r, ∃ q : ℝ, ∀ t, ok t r → F t r y = F t r o * q := by
    intro y hy r
    obtain ⟨c, hc⟩ := colval hm h' pU r hy
    obtain ⟨c', hc'⟩ := colval hm h' pU r o2
    refine ⟨c / c', fun t k => ?_⟩
    have c0 : c' ≠ 0 := by
      intro c0
      have := op t r k
      have e : F t r o = c' * F t r (U (r + 1)) := (hc' t k).1
      rw [e, c0, zero_mul] at this
      exact lt_irrefl _ this
    have e1 : F t r y = c * F t r (U (r + 1)) := (hc t k).1
    have e2 : F t r o = c' * F t r (U (r + 1)) := (hc' t k).1
    rw [e1, e2]; field_simp
  choose a0 ha0 using ratio (V 0) (mV 0)
  choose a1 ha1 using ratio (V 1) (mV 1)
  choose b0 hb0 using ratio' (U 0) (mU 0)
  choose b1 hb1 using ratio' (U 1) (mU 1)
  have key : ∀ t r, ok t r → ∀ x, F t r x = F t r o * T (a0 t, a1 t) (b0 r, b1 r) (B.equivFun x) := by
    intro t r k x
    conv_lhs => rw [rep x]
    simp only [map_add, map_smul, smul_eq_mul, ha0 t r k, ha1 t r k, hb0 r t k, hb1 r t k, T]
    ring
  have cV : ∀ i, B.equivFun (V i) 3 = 0 ∧ B.equivFun (V i) 4 = 0 := by
    intro i
    obtain ⟨a, b, c, q⟩ := ospan h h' pV o1 op (mV i)
    have e : V i = a • o + b • V 0 + c • V 1 + (0 : ℝ) • U 0 + (0 : ℝ) • U 1 := by rw [q]; module
    rw [e, co]; exact ⟨rfl, rfl⟩
  have cU : ∀ j, B.equivFun (U j) 1 = 0 ∧ B.equivFun (U j) 2 = 0 := by
    intro j
    obtain ⟨a, b, c, q⟩ := ospan h' h pU o2 (fun r t k => op t r k) (mU j)
    have e : U j = a • o + (0 : ℝ) • V 0 + (0 : ℝ) • V 1 + b • U 0 + c • U 1 := by rw [q]; module
    rw [e, co]; exact ⟨rfl, rfl⟩
  refine ⟨fun t => (a0 t, a1 t), fun r => (b0 r, b1 r), B.equivFun, fun t r => F t r o, ?_, ?_, fun t r k => ⟨op t r k, key t r k⟩, cV, cU⟩
  · intro i
    refine ⟨B.equivFun (V i) 0, B.equivFun (V i) 1, B.equivFun (V i) 2, fun t => ?_⟩
    obtain ⟨r, k, _⟩ := h'.row t 0 0
    have e := key t r k (V i)
    have s := h.fv t r k i
    have p := op t r k
    have e2 : T (a0 t, a1 t) (b0 r, b1 r) (B.equivFun (V i)) = B.equivFun (V i) 0 + B.equivFun (V i) 1 * a0 t + B.equivFun (V i) 2 * a1 t := by
      simp only [T, (cV i).1, (cV i).2]; ring
    rw [e, e2] at s
    exact ⟨nonneg_of_mul_nonneg_right s.1 p, by rw [← s.2, mul_eq_zero]; simp [p.ne']⟩
  · intro j
    refine ⟨B.equivFun (U j) 0, B.equivFun (U j) 3, B.equivFun (U j) 4, fun r => ?_⟩
    obtain ⟨t, k, _⟩ := h.row r 0 0
    have e := key t r k (U j)
    have s := h.fu t r k j
    have p := op t r k
    have e2 : T (a0 t, a1 t) (b0 r, b1 r) (B.equivFun (U j)) = B.equivFun (U j) 0 + B.equivFun (U j) 3 * b0 r + B.equivFun (U j) 4 * b1 r := by
      simp only [T, (cU j).1, (cU j).2]; ring
    rw [e, e2] at s
    exact ⟨nonneg_of_mul_nonneg_right s.1 p, by rw [← s.2, mul_eq_zero]; simp [p.ne']⟩

omit [NeZero n] [NeZero m] [FiniteDimensional ℝ E] in
/-- Theorem R (c): each cap is a pair of affine functions with the rim as zeros, positive at the other valid cells -/
theorem reduction_caps (h : Side V U W F ok rim) {a : ZMod n → ℝ × ℝ} {b : ZMod m → ℝ × ℝ} {Φ : E ≃ₗ[ℝ] (Fin 5 → ℝ)} {k : ZMod n → ZMod m → ℝ}
    (hk : ∀ t r, ok t r → 0 < k t r ∧ ∀ x, F t r x = k t r * T (a t) (b r) (Φ x)) (c : κ) :
    ∀ t r, ok t r → 0 ≤ T (a t) (b r) (Φ (W c)) ∧ (T (a t) (b r) (Φ (W c)) = 0 ↔ rim c t r) := by
  intro t r o
  obtain ⟨p, e⟩ := hk t r o
  have s := h.fw t r o c
  rw [e (W c)] at s
  exact ⟨nonneg_of_mul_nonneg_right s.1 p, by rw [← s.2, mul_eq_zero]; simp [p.ne']⟩

end

end PT4.Red
