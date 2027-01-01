/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagCounterexample.Layout
public import Library.NumberFields.Exist

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. An ellipse w has real parameters la, mu, rho, c, d and the function F_w(x, z) = la*(x-c)^2 + mu*(z-d)^2 - rho. Its coefficient vector vec(w) in R^5 lists the coefficients of 1, x, x^2, z, z^2. For real x, z and e in R^5 write T_(x,z)(e) = e_0 + e_1*x + e_2*x^2 + e_3*z + e_4*z^2. So T_(x,z)(vec w) = F_w(x, z).
Data. N1 and M1 are natural numbers, X is a finite set of real numbers, and (C_i) is a family of ellipses with any index set. For a number N let Cols(N, X) be the set of 0, 1, ..., N and the elements of X. The data form a weak system (Sys0) if:
(S1) each x in X has 0 < x < N1 and is not an integer;
(S2) la, mu, rho > 0 for each C_i;
(S3) F_{C_i}(x, z) > 0 for all real x, z with x >= N1 or z >= M1;
(S4) each C_i is negative at some (x, z) with x in Cols(N1, X) and z an integer, 0 <= z <= M1;
(S5) if i and j are different, x is in Cols(N1, X), 0 <= z <= M1 is an integer and F_{C_i}(x, z) < 0, then F_{C_j}(x, z) > 0;
(S6) each C_i is rigid: if e in R^5 has T_(x,z)(e) = 0 at all points (x, z) with x in Cols(N1, X), z an integer, 0 <= z <= M1 and F_{C_i}(x, z) = 0, then the function T_(.,.)(e) is a real multiple of F_{C_i}.
This is the arithmetic system of the paper without the condition that fixes the columns of X.
Layout. There are n = N1 + |X| + 101 columns, namely col(0) < col(1) < ..., the elements of Cols(N1 + 100, X) in increasing order, and m = M1 + 101 rows 0, ..., m-1. Column numbers t are residues modulo n and rows r are residues modulo m, each represented by the least non-negative number. The caps are the C_i and the explicit finite family C0 of ellipses in the margins: three domino caps in each inner row and in each inner column, further caps D, X, D', X', and three level caps. A cell (t, r) is valid (ok) if no cap is negative at (col t, r). It is a rim cell of a cap (rim) if the cap is 0 there.
Vertices. Their names are the residues t modulo n (sides of the first polygon), the residues r modulo m (sides of the second polygon) and the caps. vec gives a vector of R^5 for each name: for t with t+1 < n the coefficients of (x - col t)(x - col(t+1)), for t = n-1 those of (col(n-1) - x)(x - col 0); in the same way in z for a row; and vec(w) for a cap w. TT(t, r) is the form T_(x,z) at x = col t, z = r. Inc(t, r, v) says: t is v or v+1 for a column name; r is v or v+1 for a row name; (t, r) is a rim cell for a cap.
Height. hgt is the sum of the forms TT(t, r) over all valid cells. The point pol(v) in R^4 has the coordinates vec(v)_k / hgt(vec v), k = 1, ..., 4.

Proofs.
toSys, layout0, rim_ok, off, row_free, col_free, kernel. A weak system satisfies the conditions Sys, where (S5) is used in the form: a rim cell of one cap has a non-negative value of each other cap. (If the value of C_j were negative at a zero of C_i with i different from j, then (S5) would give F_{C_i} > 0 there.) The general layout theorem for Sys then gives all statements about the cells: the columns increase, all rim cells are valid, each cap has a valid cell off its rim, each row and each column has at least three valid cells, the domino caps are present, the graph of valid cells is connected, and each cap is known from its rim up to a factor. Here every C_i is rigid by (S6), so the last statement holds for all caps. The named lemmas are single parts of the layout.
disj. Let a cap c be negative and a cap c' be <= 0 at one cell. Two caps C_i, C_j are equal by (S5) and (S3): a cell with F <= 0 has x < N1 and z < M1, so it is a cell of the box. A cap C_i and a cap of C0 are never both <= 0 at one cell (lemma mix). For two caps of C0 this is the separation lemma disj0.
form_val. For a side t < n-1 the value of TT(t', r) is (col t' - col t)(col t' - col(t+1)). No column lies strictly between two consecutive columns, so it is >= 0, and it is 0 exactly for t' = t, t+1. For the last side the value is (col(n-1) - col t')(col t' - col 0), which is >= 0 and 0 exactly for the last and the first column. The rows are the same. For a cap the value is F at the cell, which is >= 0 since the cell is valid, and it is 0 exactly on the rim.
cap_pos. The coefficients of x^2 and z^2 are positive: by (S2) for the C_i and by the formulas for C0; for a domino cap in a column x with the neighbours x- < x < x+ the coefficient is 1/((x-x-)(x+-x)).
hole. Each cap is negative at some cell: by (S4) for the C_i; for the caps of C0 the centre cell, or a cell beside it, has a negative value by the formulas.
vec_ne. Let vec(c') = k*vec(c). The coefficient of z^2 is positive for both, so k > 0. A cell where c is negative has a negative value of c' too. By disj, c = c'.
known. Let every valid cell on v be on v'. Suppose v is a column side t. If v' is a column side t', a valid cell in the column t and one in the column t+1 give t in {t', t'+1} and t+1 in {t', t'+1}, so t = t'. If v' is a row side, the column t has a valid cell outside two given rows. If v' is a cap, the column t has three valid cells, and a quadratic polynomial in z with a non-zero leading coefficient would have three zeros. The case of a row side is the same. If v is a cap c, then all rim cells of c are valid and are on v', so by kernel vec(v') = k*vec(c). A side has one of the two square coefficients equal to 0 and the other one not 0, so v' is no side. By vec_ne, v' = c.
out, vec_pos, h0_pos. Each vertex has a valid cell that is not on it, by row_free, col_free and off. So all terms of hgt(vec v) are >= 0 and one is > 0. The constant function 1 has the value 1 at each valid cell, and there is a valid cell.
psi_inj, tht, tht_pol, chart_form. The map psi: e -> (hgt e, e_1, ..., e_4) is linear. If psi(e) = 0, then e = e_0*(1,0,0,0,0) and e_0*hgt(1,0,0,0,0) = 0, so e = 0. By dimension psi is a bijection from R^5 to R x R^4, and tht is its inverse. By definition of pol, psi(vec v) = hgt(vec v)*(1, pol v). So a linear form phi on R^5 has phi(vec v) = hgt(vec v)*(b + sum_k a_k*pol(v)_k) with b = phi(tht(1, 0)) and a_k = phi(tht(0, u_k)), u_k the unit vectors.
spans. Let a linear form phi be 0 on all vectors vec(v), and let p_0, ..., p_4 be its values at the unit vectors. The sides 0, 1, 2 of the first polygon give col(t)*col(t+1)*p_0 - (col t + col(t+1))*p_1 + p_2 = 0 for t = 0, 1, 2. The differences give col(1)*p_0 = p_1 and col(2)*p_0 = p_1, so p_0 = p_1 = 0 and p_2 = 0. Then the row sides 0 and 1 give -p_3 + p_4 = 0 and -3*p_3 + p_4 = 0, so p_3 = p_4 = 0.
hpoly. The vectors span R^5, hgt is positive on them, and for each v the sum of the forms of all valid cells on v is 0 at v and positive at each other vertex v', by known and form_val.
col_L, TT_L, cap_L, hgt_L, pol_L. Let L be a subfield of R that contains X. All columns are in L, so the values TT(t, r)(e) are in L if e has coordinates in L, and so is hgt(e). For a cap c put q = vec(c)/mu. Take an L-linear map pi from R to L that is the identity on L. Since the equations T_(col t, r)(q) = 0 at the rim cells have coefficients in L, the vector pi(q) satisfies them too. By kernel pi(q) is a multiple of vec(c), and its last coordinate is 1, so pi(q) = q. Hence q has its coordinates in L. The coordinates of pol(v) do not change when vec(v) is multiplied by a number that is not 0. So they are in L for each v.
exist. Let the index set of the C_i be finite. The points pol(v) are the vertices of a 4-polytope by hpoly and the chart tht (lemma poly_chart). For a valid cell, chart_form writes the form as hgt(vec v)*(b + a.pol(v)), so b + a.pol(v) is >= 0 at all vertices and 0 exactly at the vertices of Inc. This gives the face. The remaining two parts are vec_pos and pol_L.

The other results of the file.
The existence half without the rigidity condition (I4): for each system `Sys0` = (I1), (I2), (I3), WITHOUT (I4), the facts `Layout` hold and the points `pol` are the vertices of a 4-polytope whose valid cells are faces.
That: the form T(t,r) of a valid cell is >= 0 on all vertex vectors and is 0 exactly at the vectors of `Inc`; the sum of these forms over the cells of one vertex separates this vertex from all others; the sum of all of them is a height, so the chart x -> (x1,..,x4)/H(x) gives a 4-polytope. The rigidity (I4) is not needed for the existence.

Notes on the statements. It holds also for systems with several solutions, so for the k realizations of the class theorem. No cited theorem, no table.

=== STATEMENTS
* toSys : If (N1, M1, X, C) is a weak system (Sys0: conditions (S1) to (S6) of the hand proof, any index set), then it satisfies the conditions Sys in which every further cap counts as known from its rim: (S1); la > 0 and mu > 0 for each C_i; (S3); for all i, j, x in Cols(N1, X) and integers 0 <= z <= M1, F_{C_i}(x,z) = 0 implies F_{C_j}(x,z) >= 0; and (S6) for each i.
  Reader verdict: FAITHFUL
* layout0 : If (N1, M1, X, C) is a weak system, then the structure Layout holds: the columns col(0), ..., col(n-1) increase, lie in Cols(N1+100, X) and are all of it; each rim cell of a cap is valid; each cap has a valid cell off its rim; each row has a valid cell outside any two given columns, and each column has one outside any two given rows; for all rows except three consecutive ones (modulo m) there are three domino caps at pairwise distant columns, and the same for columns; the valid cells are connected through common rows and columns (in the form: two sign functions on columns and rows that agree at all valid cells are one constant); for each cap, a vector e of R^5 on which all rim forms vanish is a real multiple of the vector of the cap; a cell of the box Cols(N1, X) x {0, ..., M1} where all C_i are >= 0 is valid; and there are caps with the rims D(i, .) for 1 <= i <= N1+98, X(i, .) for 2 <= i <= N1+98, D'(., j) for 1 <= j <= M1+98, X'(., j) for 2 <= j <= M1+98, and the three level rims at (N1+40, M1+45), (N1+48, M1+45), (N1+47, M1+56).
  Reader verdict: FAITHFUL
* rim_ok : For a weak system, each cap c (a C_i or a cap of C0) and each cell (t, r): if (t, r) is a rim cell of c (value 0), then (t, r) is valid (all caps are >= 0 there).
  Reader verdict: FAITHFUL
* off : For a weak system and each cap c there is a valid cell (t, r) that is not a rim cell of c.
  Reader verdict: FAITHFUL
* row_free : For a weak system, each row r and any two columns a, b (equal or not) there is a column t different from a and b such that (t, r) is valid.
  Reader verdict: FAITHFUL
* col_free : For a weak system, each column t and any two rows a, b (equal or not) there is a row r different from a and b such that (t, r) is valid.
  Reader verdict: FAITHFUL
* kernel : For a weak system, each cap c and each e in R^5: if TT(t, r)(e) = 0 for all rim cells (t, r) of c, then e = k*vec(c) for some real number k (k = 0 is allowed).
  Reader verdict: FAITHFUL
* disj : For a weak system, caps c and c', a natural number t < n and a natural number r (r need not be a row of the layout): if F_c(col t, r) < 0 and F_{c'}(col t, r) <= 0, then c = c'.
  Reader verdict: FAITHFUL
* form_val : For a weak system, each valid cell (t, r) and each vertex name v: TT(t, r)(vec v) >= 0, and it is 0 if and only if Inc(t, r, v) holds (t = v or t = v+1 modulo n for a column side; r = v or r = v+1 modulo m for a row side; F_v(col t, r) = 0 for a cap).
  Reader verdict: FAITHFUL
* cap_pos : For a weak system the coefficients la and mu of every cap (a C_i or a cap of C0) are positive.
  Reader verdict: FAITHFUL
* hole : For a weak system and each cap c there are natural numbers t < n and r with F_c(col t, r) < 0. (The statement gives no upper bound for r.)
  Reader verdict: FAITHFUL
* vec_ne : For a weak system, caps c, c' and a real number k: if vec(c') = k*vec(c), then c = c'.
  Reader verdict: FAITHFUL
* known : For a weak system and vertex names v, v': if each valid cell (t, r) with Inc(t, r, v) also has Inc(t, r, v'), then v = v'.
  Reader verdict: FAITHFUL
* out : For a weak system and each vertex name v there is a valid cell (t, r) for which Inc(t, r, v) is false.
  Reader verdict: FAITHFUL
* vec_pos : For a weak system and each vertex name v, hgt(vec v) > 0, where hgt is the sum of the forms of all valid cells.
  Reader verdict: FAITHFUL
* h0_pos : For a weak system, hgt(1,0,0,0,0) > 0. (This vector is the constant function 1.)
  Reader verdict: FAITHFUL
* psi_inj : For a weak system the linear map psi: R^5 -> R x R^4, e -> (hgt e, (e_1, e_2, e_3, e_4)), is injective.
  Reader verdict: FAITHFUL
* tht_pol : For a weak system and each vertex name v, vec(v) = hgt(vec v) * tht(1, pol v), where tht: R x R^4 -> R^5 is the inverse of the linear bijection psi.
  Reader verdict: FAITHFUL
* chart_form : For a weak system and each linear form phi on R^5 there are a real number b and a vector a in R^4 with phi(vec v) = hgt(vec v) * (b + sum_k a_k*pol(v)_k) for all vertex names v.
  Reader verdict: FAITHFUL
* spans : For a weak system the vectors vec(v), v any vertex name, span R^5.
  Reader verdict: FAITHFUL
* hpoly : For a weak system the family vec(v) is a homogeneous polytope: the vectors span R^5; some linear form is positive on all of them; and for each v some linear form is 0 at vec(v) and positive at vec(v') for each v' different from v. (Finiteness of the index set is not assumed here.)
  Reader verdict: FAITHFUL
* col_L : For a weak system and a subfield L of R that contains X: col(t) is in L for each natural number t < n.
  Reader verdict: FAITHFUL
* TT_L : For a weak system, a subfield L of R that contains X, any cell (t, r) (valid or not) and e in R^5 with all coordinates in L: TT(t, r)(e) is in L.
  Reader verdict: FAITHFUL
* cap_L : For a weak system, a subfield L of R that contains X, each cap c and each coordinate j: vec(c)_j / mu(c) is in L, where mu(c) is the coefficient of z^2. (The parameters of the C_i are not assumed to be in L.)
  Reader verdict: FAITHFUL
* hgt_L : For a weak system, a subfield L of R that contains X and e in R^5 with all coordinates in L: hgt(e) is in L.
  Reader verdict: FAITHFUL
* pol_L : For a weak system and a subfield L of R that contains X, every coordinate of every point pol(v) is in L.
  Reader verdict: FAITHFUL
* exist : Let the index set of the C_i be finite and let (N1, M1, X, C) be a weak system. Then: the points pol(v), v any vertex name, are the vertices of a 4-dimensional polytope in R^4 (they span R^4 affinely and are convexly independent); for each valid cell (t, r) the set of all v with Inc(t, r, v) is the vertex set of a face (the zero set of an affine function that is >= 0 at all vertices); hgt(vec v) > 0 for each v; and for each subfield L of R that contains X all coordinates of all points pol(v) are in L.
  Reader verdict: FAITHFUL
* Sys0 : `Sys0` is the structure `PT4.Arith.ArithSys` without its last condition, the rigidity (I4).
-/

/-! # Classes: exist

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Cls

export PT4.Arith (Inc Good)

export PT4.Red (T)

end PT4.Cls

open Module PT4.Red PT4.Arith

namespace PT4.Cls

/-- the conditions (I1) to (I3) of `ArithSys`, without the rigidity (I4) -/
structure Sys0 {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → Ell) : Prop where
  hX : ∀ x ∈ X, 0 < x ∧ x < N1 ∧ ∀ k : ℤ, x ≠ k
  ell : ∀ i, 0 < (C i).la ∧ 0 < (C i).mu ∧ 0 < (C i).rho
  I1 : ∀ i, ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1 : ℝ) ≤ z → 0 < (C i).F x z
  I2hole : ∀ i, ∃ x ∈ Cols N1 X, ∃ z : ℕ, z ≤ M1 ∧ (C i).F x z < 0
  I2 : ∀ i j, i ≠ j → ∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z < 0 → 0 < (C j).F x z
  I3 : ∀ i, ∀ e : Fin 5 → ℝ, (∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z = 0 → e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = 0) →
    ∃ k : ℝ, ∀ x z : ℝ, e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = k * (C i).F x z

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

theorem toSys (hA : Sys0 N1 M1 X C) : PT4.Acn.Sys N1 M1 X C (fun _ => True) where
  hX := hA.hX
  ell := fun i => ⟨(hA.ell i).1, (hA.ell i).2.1⟩
  I1 := hA.I1
  R := by
    intro i j x hx z hz h
    by_contra k
    by_cases e : j = i
    · subst e; exact k h.ge
    · exact absurd (hA.I2 j i e x hx z hz (not_le.1 k)) (by rw [h]; exact lt_irrefl _)
  I3 := fun i _ => hA.I3 i

theorem layout0 (hA : Sys0 N1 M1 X C) : Layout N1 M1 X C where
  mono := (PT4.Acn.layout (toSys hA)).mono
  mem := (PT4.Acn.layout (toSys hA)).mem
  surj := (PT4.Acn.layout (toSys hA)).surj
  rim_ok := (PT4.Acn.layout (toSys hA)).rim_ok
  off := (PT4.Acn.layout (toSys hA)).off
  row := (PT4.Acn.layout (toSys hA)).row
  colu := (PT4.Acn.layout (toSys hA)).colu
  dom := (PT4.Acn.layout (toSys hA)).dom
  dom' := (PT4.Acn.layout (toSys hA)).dom'
  conn := (PT4.Acn.layout (toSys hA)).conn
  ker := fun c => (PT4.Acn.layout (toSys hA)).ker c (by rcases c with i | d <;> trivial)
  ok1 := (PT4.Acn.layout (toSys hA)).ok1
  capD := (PT4.Acn.layout (toSys hA)).capD
  capX := (PT4.Acn.layout (toSys hA)).capX
  capD' := (PT4.Acn.layout (toSys hA)).capD'
  capX' := (PT4.Acn.layout (toSys hA)).capX'
  capL1 := (PT4.Acn.layout (toSys hA)).capL1
  capL2 := (PT4.Acn.layout (toSys hA)).capL2
  capL3 := (PT4.Acn.layout (toSys hA)).capL3

theorem rim_ok (hA : Sys0 N1 M1 X C) (c : Kap ι N1 M1 X) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) (h : rim N1 M1 X C c t r) : ok N1 M1 X C t r := (layout0 hA).rim_ok c t r h

theorem off (hA : Sys0 N1 M1 X C) (c : Kap ι N1 M1 X) : ∃ t r, ok N1 M1 X C t r ∧ ¬ rim N1 M1 X C c t r := (layout0 hA).off c

theorem row_free (hA : Sys0 N1 M1 X C) (r : ZMod (mm M1)) (a b : ZMod (nn N1 X)) : ∃ t, ok N1 M1 X C t r ∧ t ≠ a ∧ t ≠ b := (layout0 hA).row r a b

theorem col_free (hA : Sys0 N1 M1 X C) (t : ZMod (nn N1 X)) (a b : ZMod (mm M1)) : ∃ r, ok N1 M1 X C t r ∧ r ≠ a ∧ r ≠ b := (layout0 hA).colu t a b

theorem kernel (hA : Sys0 N1 M1 X C) (c : Kap ι N1 M1 X) (e : Fin 5 → ℝ) (h : ∀ t r, rim N1 M1 X C c t r → TT N1 M1 X t r e = 0) :
    ∃ k : ℝ, e = k • (cap N1 M1 X C c).vec := (layout0 hA).ker c e h

/-- a hole cell of one cap is not in the hole or the rim of another cap -/
theorem disj (hA : Sys0 N1 M1 X C) (c c' : Kap ι N1 M1 X) {t : ℕ} (ht : t < nn N1 X) (r : ℕ)
    (h : (cap N1 M1 X C c).F (col N1 X t) r < 0) (h' : (cap N1 M1 X C c').F (col N1 X t) r ≤ 0) : c = c' := by
  have hg : Good N1 X := hA.hX
  rcases c with i | d <;> rcases c' with j | d'
  · by_contra k
    obtain ⟨a1, a2⟩ := PT4.Acn.c1_box (toSys hA) (i := i) h.le
    exact absurd (hA.I2 i j (fun e => k (by rw [e])) _ (cols_small hg ht a1.le) r a2.le h) (not_lt.2 h')
  · exact (PT4.Acn.mix (toSys hA) i d' ht r h.le h').elim
  · exact (PT4.Acn.mix (toSys hA) j d ht r h' h.le).elim
  · exact congrArg Sum.inr (PT4.Acn.disj0 (toSys hA) d d' ht r h h')

theorem form_val (hA : Sys0 N1 M1 X C) {t : ZMod (nn N1 X)} {r : ZMod (mm M1)} (h : ok N1 M1 X C t r) (v : Vtx ι N1 M1 X) :
    0 ≤ TT N1 M1 X t r (vec N1 M1 X C v) ∧ (TT N1 M1 X t r (vec N1 M1 X C v) = 0 ↔ Inc N1 M1 X C t r v) := by
  rcases v with i | j | c
  · have := side_val (n := nn N1 X) (by simp only [nn]; omega) (f := col N1 X) (fun a b h h' => col_mono hA.hX h h') i t
    have e : TT N1 M1 X t r (vec N1 M1 X C (.inl i)) = side (nn N1 X) (col N1 X) i.val 0 + col N1 X t.val * side (nn N1 X) (col N1 X) i.val 1 +
        col N1 X t.val ^ 2 * side (nn N1 X) (col N1 X) i.val 2 := by
      simp [TT, PT4.Red.T, vec, pt]
    rw [e]; exact this
  · have := side_val (n := mm M1) (by simp only [mm]; omega) (f := fun k => (k : ℝ)) (fun a b h _ => by exact_mod_cast h) j r
    have e : TT N1 M1 X t r (vec N1 M1 X C (.inr (.inl j))) = side (mm M1) (fun k => (k : ℝ)) j.val 0 + (r.val : ℝ) * side (mm M1) (fun k => (k : ℝ)) j.val 1 +
        (r.val : ℝ) ^ 2 * side (mm M1) (fun k => (k : ℝ)) j.val 2 := by
      simp [TT, PT4.Red.T, vec, pt]
    rw [e]; exact this
  · have e : TT N1 M1 X t r (vec N1 M1 X C (.inr (.inr c))) = PT4.Arith.val N1 M1 X C c t r := by
      simp only [TT, vec, PT4.Arith.val]; exact T_vec _ _ _
    rw [e]; exact ⟨h c, Iff.rfl⟩

theorem cap_pos (hA : Sys0 N1 M1 X C) (c : Kap ι N1 M1 X) : 0 < (cap N1 M1 X C c).la ∧ 0 < (cap N1 M1 X C c).mu := by
  rcases c with i | ⟨d, hd⟩
  · exact ⟨(hA.ell i).1, (hA.ell i).2.1⟩
  · show 0 < (cap0 N1 M1 X d).la ∧ 0 < (cap0 N1 M1 X d).mu
    cases d with
    | cdom t s =>
      simp only [Ix0.Ok] at hd
      have m1 := col_mono hA.hX (by omega : t - 1 < t) (by simp only [nn]; omega)
      have m2 := col_mono hA.hX (by omega : t < t + 1) (by simp only [nn]; omega)
      simp only [cap0, eC]
      exact ⟨one_div_pos.2 (mul_pos (by linarith) (by linarith)), by norm_num⟩
    | _ => simp only [cap0, eD, eD', eX, eX']; constructor <;> norm_num

theorem hole (hA : Sys0 N1 M1 X C) (c : Kap ι N1 M1 X) : ∃ t r : ℕ, t < nn N1 X ∧ (cap N1 M1 X C c).F (col N1 X t) r < 0 := by
  have hg : Good N1 X := hA.hX
  have I : ∀ (w : Ell) (a r : ℕ), a ≤ N1 + 100 → w.F a r < 0 → ∃ t r : ℕ, t < nn N1 X ∧ w.F (col N1 X t) r < 0 := by
    intro w a r ha hw
    obtain ⟨t, h1, h2⟩ := col_surj hg (Or.inr ⟨a, ha, rfl⟩)
    exact ⟨t, r, h1, by rw [h2]; exact hw⟩
  rcases c with i | ⟨d, hd⟩
  · obtain ⟨x, hx, z, -, h⟩ := hA.I2hole i
    obtain ⟨t, h1, h2⟩ := col_surj hg (x := x) (by rcases hx with a | ⟨k, k1, k2⟩
                                                   · exact Or.inl a
                                                   · exact Or.inr ⟨k, by omega, k2⟩)
    exact ⟨t, z, h1, by rw [h2]; exact h⟩
  · show ∃ t r : ℕ, t < nn N1 X ∧ (cap0 N1 M1 X d).F (col N1 X t) r < 0
    cases d with
    | rdom z s =>
      have hs := s.isLt
      have hP := PR_spec N1 M1 z
      refine I _ (PR N1 M1 z + 1 + 4 * (s : ℕ) + 2 * (z % 2)) z (by omega) ?_
      simp only [cap0, eD, Ell.F]; ring_nf; norm_num
    | rD j =>
      have hP := PR_spec N1 M1 j
      refine I _ (PR N1 M1 j + 15 + 3 * (j % 3)) j (by omega) ?_
      simp only [cap0, eD', Ell.F]; ring_nf; norm_num
    | rX j =>
      have hP := PR_spec N1 M1 j
      refine I _ (PR N1 M1 j + 24 + 3 * (j % 4)) j (by omega) ?_
      simp only [cap0, eX', Ell.F]; ring_nf; norm_num
    | cdom t s =>
      simp only [Ix0.Ok] at hd
      have m1 := col_mono hg (by omega : t - 1 < t) (by simp only [nn]; omega)
      have m2 := col_mono hg (by omega : t < t + 1) (by simp only [nn]; omega)
      refine ⟨t, PC (N1 + X.card) M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2), by simp only [nn]; omega, ?_⟩
      simp only [cap0]
      rw [eC_F m1 m2]
      have hp : 0 < (col N1 X t - col N1 X (t - 1)) * (col N1 X (t + 1) - col N1 X t) := mul_pos (by linarith) (by linarith)
      have : (col N1 X t - col N1 X (t - 1)) * (col N1 X t - col N1 X (t + 1)) / ((col N1 X t - col N1 X (t - 1)) * (col N1 X (t + 1) - col N1 X t)) = -1 := by
        rw [div_eq_iff hp.ne']; ring
      rw [this, sub_self]; norm_num
    | cD i =>
      simp only [Ix0.Ok] at hd
      refine I _ i (PC N1 M1 i + 15 + 3 * (i % 3)) (by omega) ?_
      simp only [cap0, eD, Ell.F]; ring_nf; norm_num
    | cX i =>
      simp only [Ix0.Ok] at hd
      refine I _ i (PC N1 M1 i + 24 + 3 * (i % 4)) (by omega) ?_
      simp only [cap0, eX, Ell.F]; ring_nf; norm_num
    | L1 => refine I _ (N1 + 40) (M1 + 45) (by omega) ?_; simp only [cap0, Ell.F]; push_cast; ring_nf; norm_num
    | L2 => refine I _ (N1 + 48) (M1 + 45) (by omega) ?_; simp only [cap0, Ell.F]; push_cast; ring_nf; norm_num
    | L3 => refine I _ (N1 + 47) (M1 + 56) (by omega) ?_; simp only [cap0, Ell.F]; push_cast; ring_nf; norm_num

theorem vec_ne (hA : Sys0 N1 M1 X C) {c c' : Kap ι N1 M1 X} {k : ℝ} (h : (cap N1 M1 X C c').vec = k • (cap N1 M1 X C c).vec) : c = c' := by
  have p := (cap_pos hA c).2
  have p' := (cap_pos hA c').2
  have h4 : (cap N1 M1 X C c').mu = k * (cap N1 M1 X C c).mu := congrFun h 4
  have hk : 0 < k := by rw [h4] at p'; exact (mul_pos_iff_of_pos_right p).1 p'
  obtain ⟨t, r, ht, hF⟩ := hole hA c
  refine disj hA c c' ht r hF ?_
  rw [← T_vec, h]
  have := (TL (pt (col N1 X t)) (pt (r : ℝ))).map_smul k (cap N1 M1 X C c).vec
  rw [TL_apply, TL_apply, T_vec] at this
  rw [this, smul_eq_mul]
  exact (mul_neg_of_pos_of_neg hk hF).le

theorem known (hA : Sys0 N1 M1 X C) (v v' : Vtx ι N1 M1 X) (h : ∀ t r, ok N1 M1 X C t r → Inc N1 M1 X C t r v → Inc N1 M1 X C t r v') : v = v' := by
  have hn : 3 ≤ nn N1 X := by simp only [nn]; omega
  have hm : 3 ≤ mm M1 := by simp only [mm]; omega
  rcases v with i | j | c
  · -- v is a side of A
    rcases v' with i' | j' | c'
    · obtain ⟨r, o, -⟩ := col_free hA i 0 0
      obtain ⟨r', o', -⟩ := col_free hA (i + 1) 0 0
      have a : i = i' ∨ i = i' + 1 := h i r o (Or.inl rfl)
      have b : i + 1 = i' ∨ i + 1 = i' + 1 := h (i + 1) r' o' (Or.inr rfl)
      rcases a with a | a
      · rw [a]
      · rcases b with b | b
        · exfalso; rw [a] at b; exact two_ne hn i' b.symm
        · rw [add_right_cancel b]
    · exfalso
      obtain ⟨r, o, o1, o2⟩ := col_free hA i j' (j' + 1)
      have a : r = j' ∨ r = j' + 1 := h i r o (Or.inl rfl)
      rcases a with a | a
      · exact o1 a
      · exact o2 a
    · exfalso
      obtain ⟨r1, o1, -⟩ := col_free hA i 0 0
      obtain ⟨r2, o2, n2, -⟩ := col_free hA i r1 r1
      obtain ⟨r3, o3, n3, n3'⟩ := col_free hA i r1 r2
      have a1 : rim N1 M1 X C c' i r1 := h i r1 o1 (Or.inl rfl)
      have a2 : rim N1 M1 X C c' i r2 := h i r2 o2 (Or.inl rfl)
      have a3 : rim N1 M1 X C c' i r3 := h i r3 o3 (Or.inl rfl)
      simp only [rim, PT4.Arith.val, Ell.F] at a1 a2 a3
      have ne : ∀ {a b : ZMod (mm M1)}, a ≠ b → ((a.val : ℕ) : ℝ) ≠ ((b.val : ℕ) : ℝ) := fun k => by exact_mod_cast val_inj k
      exact quad3 (m := (cap N1 M1 X C c').mu) (c := (cap N1 M1 X C c').d) (k := (cap N1 M1 X C c').la * (col N1 X i.val - (cap N1 M1 X C c').c) ^ 2 - (cap N1 M1 X C c').rho)
        (cap_pos hA c').2.ne' (by linear_combination a1) (by linear_combination a2) (by linear_combination a3) (ne n2.symm) (ne n3.symm) (ne n3'.symm)
  · -- v is a side of B
    rcases v' with i' | j' | c'
    · exfalso
      obtain ⟨t, o, o1, o2⟩ := row_free hA j i' (i' + 1)
      have a : t = i' ∨ t = i' + 1 := h t j o (Or.inl rfl)
      rcases a with a | a
      · exact o1 a
      · exact o2 a
    · obtain ⟨t, o, -⟩ := row_free hA j 0 0
      obtain ⟨t', o', -⟩ := row_free hA (j + 1) 0 0
      have a : j = j' ∨ j = j' + 1 := h t j o (Or.inl rfl)
      have b : j + 1 = j' ∨ j + 1 = j' + 1 := h t' (j + 1) o' (Or.inr rfl)
      rcases a with a | a
      · rw [a]
      · rcases b with b | b
        · exfalso; rw [a] at b; exact two_ne hm j' b.symm
        · rw [add_right_cancel b]
    · exfalso
      obtain ⟨t1, o1, -⟩ := row_free hA j 0 0
      obtain ⟨t2, o2, n2, -⟩ := row_free hA j t1 t1
      obtain ⟨t3, o3, n3, n3'⟩ := row_free hA j t1 t2
      have a1 : rim N1 M1 X C c' t1 j := h t1 j o1 (Or.inl rfl)
      have a2 : rim N1 M1 X C c' t2 j := h t2 j o2 (Or.inl rfl)
      have a3 : rim N1 M1 X C c' t3 j := h t3 j o3 (Or.inl rfl)
      simp only [rim, PT4.Arith.val, Ell.F] at a1 a2 a3
      have ne : ∀ {a b : ZMod (nn N1 X)}, a ≠ b → col N1 X a.val ≠ col N1 X b.val := fun {a b} k e =>
        val_inj k (col_inj hA.hX (ZMod.val_lt a) (ZMod.val_lt b) e)
      exact quad3 (m := (cap N1 M1 X C c').la) (c := (cap N1 M1 X C c').c) (k := (cap N1 M1 X C c').mu * ((j.val : ℝ) - (cap N1 M1 X C c').d) ^ 2 - (cap N1 M1 X C c').rho)
        (cap_pos hA c').1.ne' (by linear_combination a1) (by linear_combination a2) (by linear_combination a3) (ne n2.symm) (ne n3.symm) (ne n3'.symm)
  · -- v is a cap
    have K : ∃ k : ℝ, vec N1 M1 X C v' = k • (cap N1 M1 X C c).vec := by
      refine kernel hA c _ (fun t r a => ?_)
      have o := rim_ok hA c t r a
      exact ((form_val hA o v').2).2 (h t r o a)
    obtain ⟨k, hk⟩ := K
    have z2 : ∀ (n : ℕ) (f : ℕ → ℝ) (i : ℕ), side n f i 2 ≠ 0 := by
      intro n f i; unfold side; split_ifs <;> simp
    rcases v' with i' | j' | c'
    · exfalso
      have h4 : (0 : ℝ) = k * (cap N1 M1 X C c).mu := congrFun hk 4
      have h2 : side (nn N1 X) (col N1 X) i'.val 2 = k * (cap N1 M1 X C c).la := congrFun hk 2
      have : k = 0 := (mul_eq_zero.1 h4.symm).resolve_right (cap_pos hA c).2.ne'
      rw [this, zero_mul] at h2
      exact z2 _ _ _ h2
    · exfalso
      have h4 : (0 : ℝ) = k * (cap N1 M1 X C c).la := congrFun hk 2
      have h2 : side (mm M1) (fun k => (k : ℝ)) j'.val 2 = k * (cap N1 M1 X C c).mu := congrFun hk 4
      have : k = 0 := (mul_eq_zero.1 h4.symm).resolve_right (cap_pos hA c).1.ne'
      rw [this, zero_mul] at h2
      exact z2 _ _ _ h2
    · rw [vec_ne hA hk]

theorem out (hA : Sys0 N1 M1 X C) (v : Vtx ι N1 M1 X) : ∃ t r, ok N1 M1 X C t r ∧ ¬ Inc N1 M1 X C t r v := by
  rcases v with i | j | c
  · obtain ⟨t, o, h1, h2⟩ := row_free hA 0 i (i + 1)
    exact ⟨t, 0, o, fun h => h.elim h1 h2⟩
  · obtain ⟨r, o, h1, h2⟩ := col_free hA 0 j (j + 1)
    exact ⟨0, r, o, fun h => h.elim h1 h2⟩
  · exact off hA c

theorem vec_pos (hA : Sys0 N1 M1 X C) (v : Vtx ι N1 M1 X) : 0 < hgt N1 M1 X C (vec N1 M1 X C v) := by
  obtain ⟨t, r, o, h⟩ := out hA v
  refine hgt_pos (fun t r k => (form_val hA k v).1) ⟨t, r, o, ?_⟩
  have := form_val hA o v
  exact lt_of_le_of_ne this.1 (fun e => h (this.2.1 e.symm))

theorem h0_pos (hA : Sys0 N1 M1 X C) : 0 < hgt N1 M1 X C (Pi.single 0 1) := by
  have e : ∀ t r, TT N1 M1 X t r (Pi.single 0 1) = 1 := by intro t r; simp [TT, PT4.Red.T]
  obtain ⟨t, o, -⟩ := row_free hA 0 0 0
  exact hgt_pos (fun t r _ => by rw [e]; exact zero_le_one) ⟨t, 0, o, by rw [e]; exact one_pos⟩

theorem psi_inj (hA : Sys0 N1 M1 X C) : Function.Injective (psi N1 M1 X C) := by
  rw [injective_iff_map_eq_zero]
  intro e he
  have h1 : hL N1 M1 X C e = 0 := congrArg Prod.fst he
  have h2 : ∀ k : Fin 4, e k.succ = 0 := fun k => congrFun (congrArg Prod.snd he) k
  have h3 : e = e 0 • Pi.single 0 1 := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · rw [h2 k]; simp
  have h4 : e 0 = 0 := by
    rw [h3, map_smul, hL_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right (h0_pos hA).ne'
  rw [h3, h4, zero_smul]

noncomputable def tht (hA : Sys0 N1 M1 X C) : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ) :=
  (LinearEquiv.ofInjectiveOfFinrankEq (psi N1 M1 X C) (psi_inj hA) (by simp [Module.finrank_prod])).symm

theorem tht_pol (hA : Sys0 N1 M1 X C) (v : Vtx ι N1 M1 X) :
    vec N1 M1 X C v = hgt N1 M1 X C (vec N1 M1 X C v) • tht hA (1, pol N1 M1 X C v) := by
  have p := vec_pos hA v
  rw [← map_smul]
  unfold tht
  rw [LinearEquiv.eq_symm_apply]
  show psi N1 M1 X C (vec N1 M1 X C v) = _
  refine Prod.ext ?_ ?_
  · show hL N1 M1 X C (vec N1 M1 X C v) = hgt N1 M1 X C (vec N1 M1 X C v) * 1
    rw [hL_apply, mul_one]
  · ext k
    show vec N1 M1 X C v k.succ = hgt N1 M1 X C (vec N1 M1 X C v) * (vec N1 M1 X C v k.succ / hgt N1 M1 X C (vec N1 M1 X C v))
    field_simp

theorem chart_form (hA : Sys0 N1 M1 X C) (φ : Dual ℝ (Fin 5 → ℝ)) : ∃ (b : ℝ) (a : Fin 4 → ℝ), ∀ v,
    φ (vec N1 M1 X C v) = hgt N1 M1 X C (vec N1 M1 X C v) * (b + ∑ k, a k * pol N1 M1 X C v k) := by
  refine ⟨φ (tht hA (1, 0)), fun k => φ (tht hA (0, Pi.single k 1)), fun v => ?_⟩
  have e : ((1, pol N1 M1 X C v) : ℝ × (Fin 4 → ℝ)) = (1, 0) + ∑ k, pol N1 M1 X C v k • ((0, Pi.single k 1) : ℝ × (Fin 4 → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · ext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [tht_pol hA v, map_smul, e]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  congr 2
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem spans (hA : Sys0 N1 M1 X C) : Submodule.span ℝ (Set.range (vec N1 M1 X C)) = ⊤ := by
  by_contra h
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  apply h1
  have z : ∀ v, φ (vec N1 M1 X C v) = 0 := fun v => h2 (Submodule.subset_span ⟨v, rfl⟩)
  have E : ∀ e : Fin 5 → ℝ, φ e = e 0 * φ (Pi.single 0 1) + e 1 * φ (Pi.single 1 1) + e 2 * φ (Pi.single 2 1) + e 3 * φ (Pi.single 3 1) + e 4 * φ (Pi.single 4 1) := by
    intro e
    have h5 : e = ∑ i : Fin 5, e i • (Pi.single i (1 : ℝ) : Fin 5 → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h5, map_sum]
    simp only [map_smul, smul_eq_mul, Fin.sum_univ_five]
  have A : ∀ t : ℕ, t + 1 < nn N1 X → col N1 X t * col N1 X (t + 1) * φ (Pi.single 0 1) - (col N1 X t + col N1 X (t + 1)) * φ (Pi.single 1 1) + φ (Pi.single 2 1) = 0 := by
    intro t ht
    have := z (.inl (t : ZMod (nn N1 X)))
    rw [E] at this
    simp only [vec, vt (by omega : t < nn N1 X), side, ht, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at this
    linear_combination this
  have B : ∀ t : ℕ, t + 1 < mm M1 → (t : ℝ) * (t + 1) * φ (Pi.single 0 1) - (2 * t + 1) * φ (Pi.single 3 1) + φ (Pi.single 4 1) = 0 := by
    intro t ht
    have := z (.inr (.inl (t : ZMod (mm M1))))
    rw [E] at this
    simp only [vec, vr (by omega : t < mm M1), side, ht, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at this
    push_cast at this
    linear_combination this
  have m0 := col_mono hA.hX (by omega : 0 < 1) (by simp only [nn]; omega)
  have m1 := col_mono hA.hX (by omega : 1 < 2) (by simp only [nn]; omega)
  have m2 := col_mono hA.hX (by omega : 2 < 3) (by simp only [nn]; omega)
  have a0 := A 0 (by simp only [nn]; omega)
  have a1 := A 1 (by simp only [nn]; omega)
  have a2 := A 2 (by simp only [nn]; omega)
  have b0 := B 0 (by simp only [mm]; omega)
  have b1 := B 1 (by simp only [mm]; omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 a1 a2
  have c1 : col N1 X 1 * φ (Pi.single 0 1) - φ (Pi.single 1 1) = 0 := by
    have : (col N1 X 2 - col N1 X 0) * (col N1 X 1 * φ (Pi.single 0 1) - φ (Pi.single 1 1)) = 0 := by linear_combination a1 - a0
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have c2 : col N1 X 2 * φ (Pi.single 0 1) - φ (Pi.single 1 1) = 0 := by
    have : (col N1 X 3 - col N1 X 1) * (col N1 X 2 * φ (Pi.single 0 1) - φ (Pi.single 1 1)) = 0 := by linear_combination a2 - a1
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have d0 : φ (Pi.single 0 1) = 0 := by
    have : (col N1 X 2 - col N1 X 1) * φ (Pi.single 0 1) = 0 := by linear_combination c2 - c1
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have d1 : φ (Pi.single 1 1) = 0 := by rw [d0] at c1; linarith
  have d2 : φ (Pi.single 2 1) = 0 := by rw [d0, d1] at a0; linarith
  rw [d0] at b0 b1
  push_cast at b0 b1
  have d3 : φ (Pi.single 3 1) = 0 := by linarith
  have d4 : φ (Pi.single 4 1) = 0 := by linarith
  refine LinearMap.ext fun e => ?_
  rw [E, d0, d1, d2, d3, d4]; simp

theorem hpoly (hA : Sys0 N1 M1 X C) : PU6.HPoly (vec N1 M1 X C) where
  span := spans hA
  pos := ⟨hL N1 M1 X C, fun v => by rw [hL_apply]; exact vec_pos hA v⟩
  vert := by
    classical
    intro v
    refine ⟨∑ t : ZMod (nn N1 X), ∑ r : ZMod (mm M1), if ok N1 M1 X C t r ∧ Inc N1 M1 X C t r v then TL (pt (col N1 X t.val)) (pt (r.val : ℝ)) else 0, ?_, ?_⟩
    · rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with h
      · exact (form_val hA h.1 v).2.2 h.2
      · rfl
    · intro v' ne
      have ex : ∃ t r, (ok N1 M1 X C t r ∧ Inc N1 M1 X C t r v) ∧ ¬ Inc N1 M1 X C t r v' := by
        by_contra k
        push Not at k
        exact ne (known hA v v' fun t r o i => k t r ⟨o, i⟩).symm
      obtain ⟨t, r, h, h'⟩ := ex
      have nn1 : ∀ t r, 0 ≤ (if ok N1 M1 X C t r ∧ Inc N1 M1 X C t r v then TL (pt (col N1 X t.val)) (pt (r.val : ℝ)) else 0) (vec N1 M1 X C v') := by
        intro t r
        split_ifs with k
        · exact (form_val hA k.1 v').1
        · exact le_rfl
      rw [LinearMap.sum_apply]
      simp only [LinearMap.sum_apply]
      refine Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun r _ => nn1 t r) ⟨t, Finset.mem_univ _, ?_⟩
      refine Finset.sum_pos' (fun r _ => nn1 t r) ⟨r, Finset.mem_univ _, ?_⟩
      rw [if_pos h]
      have := form_val hA h.1 v'
      exact lt_of_le_of_ne this.1 (fun e => h' (this.2.1 e.symm))

theorem col_L (hA : Sys0 N1 M1 X C) (L : Subfield ℝ) (hX : ∀ x ∈ X, x ∈ L) {t : ℕ} (ht : t < nn N1 X) : col N1 X t ∈ L := by
  rcases col_mem hA.hX ht with a | ⟨k, -, e⟩
  · exact hX _ a
  · rw [e]; exact natCast_mem L k

theorem TT_L (hA : Sys0 N1 M1 X C) (L : Subfield ℝ) (hX : ∀ x ∈ X, x ∈ L) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) {e : Fin 5 → ℝ} (he : ∀ j, e j ∈ L) :
    TT N1 M1 X t r e ∈ L := by
  have h1 := col_L hA L hX (ZMod.val_lt t)
  have h2 : ((r.val : ℕ) : ℝ) ∈ L := natCast_mem L _
  simp only [TT, PT4.Red.T, pt]
  exact L.add_mem (L.add_mem (L.add_mem (L.add_mem (he 0) (L.mul_mem h1 (he 1))) (L.mul_mem (L.pow_mem h1 2) (he 2))) (L.mul_mem h2 (he 3))) (L.mul_mem (L.pow_mem h2 2) (he 4))

theorem cap_L (hA : Sys0 N1 M1 X C) (L : Subfield ℝ) (hX : ∀ x ∈ X, x ∈ L) (c : Kap ι N1 M1 X) (j : Fin 5) :
    (cap N1 M1 X C c).vec j / (cap N1 M1 X C c).mu ∈ L := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L ℝ) (LinearMap.ker_eq_bot.2 (algebraMap L ℝ).injective)
  have hπ' : ∀ l : L, π (l : ℝ) = l := fun l => by
    have := LinearMap.congr_fun hπ l
    exact this
  have mu := (cap_pos hA c).2
  let q : Fin 5 → ℝ := fun j => (cap N1 M1 X C c).vec j / (cap N1 M1 X C c).mu
  let q' : Fin 5 → ℝ := fun j => ((π (q j) : L) : ℝ)
  have ml : ∀ (a : ℝ) (_ : a ∈ L) (x : ℝ), ((π (a * x) : L) : ℝ) = a * ((π x : L) : ℝ) := by
    intro a ha x
    have : a * x = (⟨a, ha⟩ : L) • x := by rw [Subfield.smul_def, smul_eq_mul]
    rw [this, map_smul]; rfl
  obtain ⟨k, hk⟩ := kernel hA c q' (fun t r h => by
    have h1 := col_L hA L hX (ZMod.val_lt t)
    have h2 : ((r.val : ℕ) : ℝ) ∈ L := natCast_mem L _
    have e : PT4.Red.T (pt (col N1 X t.val)) (pt (r.val : ℝ)) q = 0 := by
      have e1 : q = (1 / (cap N1 M1 X C c).mu) • (cap N1 M1 X C c).vec := by ext j; simp only [q, Pi.smul_apply, smul_eq_mul]; ring
      have := (TL (pt (col N1 X t.val)) (pt (r.val : ℝ))).map_smul (1 / (cap N1 M1 X C c).mu) (cap N1 M1 X C c).vec
      rw [TL_apply, TL_apply, T_vec] at this
      rw [e1, this]
      have h : (cap N1 M1 X C c).F (col N1 X t.val) (r.val : ℝ) = 0 := h
      rw [h, smul_zero]
    have e2 := congrArg (fun x : ℝ => ((π x : L) : ℝ)) e
    simp only [PT4.Red.T, pt, map_add, map_zero, Subfield.coe_add, ZeroMemClass.coe_zero] at e2
    rw [ml _ h1, ml _ (L.pow_mem h1 2), ml _ h2, ml _ (L.pow_mem h2 2)] at e2
    simp only [TT, PT4.Red.T, pt]
    exact e2)
  have q4 : q 4 = 1 := div_self mu.ne'
  have q4' : q' 4 = 1 := by
    simp only [q', q4]
    have := hπ' 1
    rw [Subfield.coe_one] at this
    rw [this]; rfl
  have hk4 : 1 = k * (cap N1 M1 X C c).mu := by rw [← q4']; exact congrFun hk 4
  have hj : q' j = k * (cap N1 M1 X C c).vec j := congrFun hk j
  have : (cap N1 M1 X C c).vec j / (cap N1 M1 X C c).mu = q' j := by
    rw [hj, div_eq_iff mu.ne']; linear_combination (cap N1 M1 X C c).vec j * hk4
  rw [this]
  exact (π (q j)).2

theorem hgt_L (hA : Sys0 N1 M1 X C) (L : Subfield ℝ) (hX : ∀ x ∈ X, x ∈ L) {e : Fin 5 → ℝ} (he : ∀ j, e j ∈ L) : hgt N1 M1 X C e ∈ L := by
  classical
  unfold hgt
  refine sum_mem fun t _ => sum_mem fun r _ => ?_
  split_ifs
  · exact TT_L hA L hX t r he
  · exact L.zero_mem

theorem pol_L (hA : Sys0 N1 M1 X C) (L : Subfield ℝ) (hX : ∀ x ∈ X, x ∈ L) (v : Vtx ι N1 M1 X) (j : Fin 4) : pol N1 M1 X C v j ∈ L := by
  have fin : ∀ (m : ℝ) (u : Fin 5 → ℝ), m ≠ 0 → vec N1 M1 X C v = m • u → (∀ j, u j ∈ L) → pol N1 M1 X C v j ∈ L := by
    intro m u hm e hu
    unfold pol
    rw [e, ← hL_apply, map_smul, hL_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hm]
    exact L.div_mem (hu _) (hgt_L hA L hX hu)
  have sm := fun (i : ZMod (nn N1 X)) (k : Fin 3) => side_mem L (f := col N1 X) (fun t ht => col_L hA L hX ht) (ZMod.val_lt i) k
  have sm' := fun (i : ZMod (mm M1)) (k : Fin 3) => side_mem L (n := mm M1) (f := fun k => (k : ℝ)) (fun t _ => natCast_mem L t) (ZMod.val_lt i) k
  rcases v with i | r | c
  · refine fin 1 _ one_ne_zero (one_smul _ _).symm (fun k => ?_)
    fin_cases k
    · exact sm i 0
    · exact sm i 1
    · exact sm i 2
    · exact L.zero_mem
    · exact L.zero_mem
  · refine fin 1 _ one_ne_zero (one_smul _ _).symm (fun k => ?_)
    fin_cases k
    · exact sm' r 0
    · exact L.zero_mem
    · exact L.zero_mem
    · exact sm' r 1
    · exact sm' r 2
  · have mu := (cap_pos hA c).2.ne'
    refine fin (cap N1 M1 X C c).mu (fun k => (cap N1 M1 X C c).vec k / (cap N1 M1 X C c).mu) mu ?_ (cap_L hA L hX c)
    ext k
    show (cap N1 M1 X C c).vec k = (cap N1 M1 X C c).mu * ((cap N1 M1 X C c).vec k / (cap N1 M1 X C c).mu)
    field_simp

theorem exist [Finite ι] (hA : Sys0 N1 M1 X C) : Exist N1 M1 X C where
  poly := by
    have := Fintype.ofFinite (Vtx ι N1 M1 X)
    exact poly_chart (tht hA) (vec N1 M1 X C) (hpoly hA) (pol N1 M1 X C) (fun v => hgt N1 M1 X C (vec N1 M1 X C v)) (vec_pos hA) (tht_pol hA)
  face := by
    intro t r o
    obtain ⟨b, a, h⟩ := chart_form hA (TL (pt (col N1 X t.val)) (pt (r.val : ℝ)))
    have h' : ∀ v, TT N1 M1 X t r (vec N1 M1 X C v) = hgt N1 M1 X C (vec N1 M1 X C v) * (b + ∑ k, a k * pol N1 M1 X C v k) := h
    refine ⟨b, a, fun v => ?_, ?_⟩
    · have := (form_val hA o v).1
      rw [h' v] at this
      exact nonneg_of_mul_nonneg_right this (vec_pos hA v)
    · ext v
      show Inc N1 M1 X C t r v ↔ b + ∑ k, a k * pol N1 M1 X C v k = 0
      rw [← (form_val hA o v).2, h' v, mul_eq_zero]
      exact ⟨fun k => k.resolve_left (vec_pos hA v).ne', Or.inr⟩
  pos := vec_pos hA
  coord := pol_L hA

end

end PT4.Cls
