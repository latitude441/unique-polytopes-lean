/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Layout

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 10.3 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", in the variant that Section 12 uses. The conclusions are those that the proof of uniqueness needs. The caps of the first kind may have common hole cells, and only some of them need to be rigid.

Objects. N1 and M1 are natural numbers. X is a finite set of real numbers in (0, N1) that are not integers. The columns are the numbers in {0, 1, .., N1 + 100} and in X; there are n = N1 + |X| + 101 of them, and col(t), t = 0, .., n - 1, is the column number t in increasing order. The rows are 0, 1, .., m - 1 with m = M1 + 101. The indices t and r are taken cyclically, so n - 1 and 0 are neighbours. A cap is a function w(x, z) = l(x - c)^2 + u(z - d)^2 - q. A cell is a pair (t, r) and stands for the point (col(t), r). It is a rim cell of w if w is 0 there, and a hole cell if w < 0 there.
The caps of the first kind are a given family C_i. The caps of the second kind, C0, are fixed:
- three row dominoes (x - a)(x - a - 1)/2 + (z - j)^2 - 1 for each row 1 <= j <= M1 + 99, with a = p(j) + 1 + 4s + 2(j mod 2), s = 0, 1, 2;
- for the rows 1 <= j <= M1 + 98 a cap (x - a)^2 - 1 + (z - j)(z - j - 1)/2 with a = p(j) + 15 + 3(j mod 3), and for 2 <= j <= M1 + 98 a cap (x - a)^2 - 1 + ((z - j)^2 - 1)/3 with a = p(j) + 24 + 3(j mod 4);
- the same three kinds with rows and columns exchanged (for a column domino at a column y with the neighbours x' < y < x'' the term (x - y)^2 - 1 is replaced by (x - x')(x - x'')/((y - x')(x'' - y)), so that the cap is this term plus (z - a)(z - a - 1)/2);
- three larger caps with centres (N1 + 40, M1 + 45), (N1 + 48, M1 + 45), (N1 + 47, M1 + 56).
Here p(j) = N1 + 60 if M1 + 57 <= j <= M1 + 97, and p(j) = N1 otherwise. For the exchanged kinds the column dominoes are in all columns with the index t, 1 <= t <= N1 + |X| + 99, with the offset p'(t) = M1 + 60 if N1 + |X| <= t + 3 and t <= N1 + |X| + 37, and p'(t) = M1 otherwise; the other two kinds are in the integer columns up to N1 + 98, with the same rule for the offset where N1 replaces N1 + |X| and the integer column replaces its index.
A cell is open if no cap of the two kinds is negative there. The data satisfy the system conditions: the numbers in X are as above; l > 0 and u > 0 for each C_i; C_i(x, z) > 0 for all real x, z with x >= N1 or z >= M1; at each rim cell of a C_i in a column of {0, .., N1} or X and in a row 0, .., M1 all C_j are >= 0; and for the i of a given set K, each function e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 that is 0 at all these rim cells of C_i is a multiple of C_i. No assumption on the sign of q is made.

Two facts on C0 are imported. They are finite comparisons of the positions above: at a cell a cap of C0 is <= 0 only if the column is >= N1 or the row is >= M1 (non_out); and a hole cell of one cap of C0 is not a hole cell or a rim cell of another one (sep0). Also explicit lists are given that contain all hole cells and all cells with a value <= 0 of each cap of C0.

c1_box. If col(t) >= N1 or r >= M1, then C_i > 0 by the condition above.
mix. At a common cell with C_i <= 0 one has col(t) < N1 and r < M1 by c1_box, against non_out.
disj0 is sep0.
rim_ok. Let a cell be in the rim of a cap c and suppose that a cap c' is negative there. Two caps of the first kind: by c1_box the cell is in the box, and the fourth condition gives c' >= 0. One cap of each kind: mix. Two caps of C0: disj0 gives c = c', but c is 0 there.
ok_free. If t >= N1 + |X|, then col(t) >= N1. So in both cases all C_i are > 0. By assumption the cell is in no hole of C0.
ok1', ok2'. The explicit lists show that the cells named are in no hole of C0. The column with the index N1 + q + |X| is N1 + q. Apply ok_free.
row_free. For a row r < M1 or r > M1 + 34 the columns N1 + 96, N1 + 97, N1 + 98 give three open cells. For a row M1 <= r <= M1 + 34 use the columns N1, N1 + 3, N1 + 4 (r even) or N1, N1 + 1, N1 + 2 (r odd). One of three different columns is different from a and b.
col_free. The same with the rows M1 + 35, M1 + 36, M1 + 100 for a column index t < N1 + |X| or t > N1 + |X| + 34, and with the rows M1 + 60 + q, q in {0, 3, 4} (t even) or {0, 1, 2} (t odd), for the others.
connected. Let a(t) = b(r) at all open cells. The column N1 + 97 is open in all rows except M1, .., M1 + 34, so b is constant on these rows. A row M1 <= r <= M1 + 34 has an open cell in the column N1, and this column has an open cell in the row M1 + 35. So b is constant. Each column has an open cell, so a is the same constant.
off. The cell in the column N1 + 97 and the row M1 + 50 is open. It is in no rim: for C_i by c1_box, for C0 by the explicit lists.
dom_row. For the row domino at the row z with the number a, the value is 0 at the cells (a, z - 1), (a + 1, z - 1), (a, z + 1), (a + 1, z + 1) and (a + 2, z). They are open by rim_ok. dom_col is the same with rows and columns exchanged; there the values at the neighbour columns x', x'' and at y are computed from the formula above.
three_row, three_col. Use s = 0, 1, 2. The places differ by 4 or 8, so no two of them are equal or neighbours.
kernel. Let e = (e_0, .., e_4) be 0 at all rim cells of c. For c = C_i with i in K the last condition gives a number k with e_0 + .. + e_4 z^2 = k C_i(x, z) for all x, z, and the coefficients follow from the values at (0, 0), (1, 0), (-1, 0), (0, 1), (0, -1). For c in C0 there are four rim cells (x_1, z_1), (x_2, z_1), (x_3, z_3), (x_3, z_4) with x_1 + x_2 = 2c, z_3 + z_4 = 2d, x_1 not x_2, z_3 not z_4 and (x_1 - c)^2 not (x_3 - c)^2; they are given for each kind. The first two give e_1 = -2c e_2, the last two give e_3 = -2d e_4, and the difference of the two levels gives e_2/l = e_4/u. So e is a multiple of c.
layout. Collect the statements above. For the rows the three exceptional ones can be taken as m - 1, 0 and 1, since three_row covers all rows r with 1 <= r <= m - 2; the same holds for the columns. The required caps with their rim cells are members of C0, and their values at the listed cells are computed. The statement on the open cells of the box follows since a cap of C0 has a hole cell only if the column is > N1 or the row is > M1 (hol_out).

The other results of the file.
The host with further caps that may have NO rim cell. All facts of `Layout` hold for the caps C0 with any caps C that are positive at x >= N1 and at z >= M1 and whose rim cells are in no hole of C; only `ker` is asked for the caps of the first kind (`K`).
As: a cap of C is <= 0 only at x < N1, z < M1, and there no cap of C0 is <= 0. The free cells of (H1'), the domino caps (H2) and the connection (H3) are at x >= N1 or z >= M1. The disjoint holes of C are not needed: they enter only in the validity of the rim cells, which is a condition here.

Notes on the statements. `Sys` is weaker than `ArithSys`: the holes of C may meet, a cap may have an empty rim, and there is no condition (I4). No cited theorem, no table.

=== STATEMENTS
* c1_box : Let the system conditions hold. If C_i(col(t), r) <= 0 for natural numbers t and r, then col(t) < N1 and r < M1.
  Reader verdict: FAITHFUL
* mix : Let the system conditions hold, let t < n and r be natural numbers. It is not possible that a cap C_i of the first kind and a cap of C0 are both <= 0 at (col(t), r).
  Reader verdict: FAITHFUL
* disj0 : Let the system conditions hold, let t < n and r be natural numbers, and let d, d' be (admissible names of) caps of C0. If d < 0 and d' <= 0 at (col(t), r), then d = d'.
  Reader verdict: FAITHFUL
* rim_ok : Let the system conditions hold. Each rim cell (t, r), t modulo n and r modulo m, of a cap of any of the two kinds is open: all caps of the two kinds are >= 0 there.
  Reader verdict: FAITHFUL
* ok_free : Let the system conditions hold, t < n, r < m, and N1 + |X| <= t or M1 <= r. If the cell (t, r) is in the hole of no cap name of C0 (in the sense of the explicit description of the holes), then it is open.
  Reader verdict: FAITHFUL
* ok1' : Let the system conditions hold, 96 <= q <= 98, z < M1 or M1 + 34 < z, and z < m. Then the cell with the column index N1 + q + |X| and the row z is open.
  Reader verdict: FAITHFUL
* ok2' : Let the system conditions hold and M1 <= z <= M1 + 36. If z is even and q is 0, 3 or 4, or if z is odd and q is 0, 1 or 2, then the cell with the column index N1 + q + |X| and the row z is open.
  Reader verdict: FAITHFUL
* row_free : Let the system conditions hold. For each row r and all column indices a, b there is a t different from a and b such that (t, r) is open.
  Reader verdict: FAITHFUL
* col_free : Let the system conditions hold. For each column index t and all rows a, b there is an r different from a and b such that (t, r) is open.
  Reader verdict: FAITHFUL
* connected : Let the system conditions hold. The pattern of the open cells is connected in the sense of the imported definition: if a(t) and b(r) are labellings of the column indices and of the rows with values in {-1, 0, 1}, and a(t) = b(r) at each open cell (t, r), then all a(t) and all b(r) are one and the same value.
  Reader verdict: FAITHFUL
* off : Let the system conditions hold. For each cap c of any of the two kinds there is an open cell that is not in the rim of c.
  Reader verdict: FAITHFUL
* dom_row : Let the system conditions hold, let s be 0, 1 or 2 and 1 <= z <= M1 + 99. Put a = p(z) + 1 + 4s + 2(z mod 2) + |X| (a column index), where p(z) = N1 + 60 if M1 + 57 <= z <= M1 + 97 and p(z) = N1 otherwise. Then the row domino with the number s in the row z has the domino property at the place a in the row z: the four cells in the columns a, a + 1 and the rows z - 1, z + 1 are open and in its rim, and there is one more open cell in its rim that is in the row z and in a column different from a and a + 1.
  Reader verdict: FAITHFUL
* dom_col : Let the system conditions hold, let s be 0, 1 or 2 and 1 <= t <= N1 + |X| + 99. Put a = p'(t) + 1 + 4s + 2(t mod 2), where p'(t) = M1 + 60 if N1 + |X| <= t + 3 and t <= N1 + |X| + 37, and p'(t) = M1 otherwise. Then the column domino with the number s in the column with the index t has the domino property at the place a, with rows and columns exchanged: the four cells in the rows a, a + 1 and the column indices t - 1, t + 1 are open and in its rim, and there is one more open cell in its rim that is in the column t and in a row different from a and a + 1.
  Reader verdict: FAITHFUL
* three_row : Let the system conditions hold and let r be a row with 1 <= r <= M1 + 99. There are three caps with the domino property in the row r, at three places of which no two are equal or cyclic neighbours.
  Reader verdict: FAITHFUL
* three_col : Let the system conditions hold and let t be a column index with 1 <= t <= N1 + |X| + 99. There are three caps with the domino property in the column t (rows and columns exchanged), at three places of which no two are equal or cyclic neighbours.
  Reader verdict: FAITHFUL
* kernel : Let the system conditions hold, and let c be a cap of C0 or a cap C_i with i in K. If e in R^5 satisfies e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 = 0 at all rim cells of c, then e = k (l c^2 + u d^2 - q, -2lc, l, -2ud, u) for some real k; the second factor is the vector of the coefficients of c.
  Reader verdict: FAITHFUL
* layout : Let the system conditions hold. Then the following list holds. The function col is strictly increasing on 0, .., n - 1, and its values are exactly the columns. Every rim cell is open. For each cap there is an open cell outside its rim. The statements of row_free and col_free hold. For all rows except three cyclically consecutive ones, and for all columns except three consecutive ones, there are three domino caps as in three_row and three_col. The pattern is connected as in connected. The statement of kernel holds for the caps of C0 and for the C_i with i in K. A cell in a column of {0, .., N1} or X and in a row r <= M1 is open if all C_i are >= 0 there. There are caps with given zeros (points (x, z) with integer coordinates), as follows. For each integer 1 <= i <= N1 + 98 there is an integer 1 <= j <= M1 + 99 such that some cap is 0 at (i, j +- 1), (i + 1, j +- 1), (i - 1, j), (i + 2, j). For each integer 2 <= i <= N1 + 98 there is an integer 1 <= j <= M1 + 99 such that some cap is 0 at (i - 1, j +- 1), (i + 1, j +- 1), (i - 2, j), (i + 2, j). The same two claims hold with the two coordinates exchanged and N1, M1 exchanged. Some cap is 0 at the ten points (c, d +- 8), (c + 1, d +- 7), (c - 1, d +- 7), (c + 2, d +- 2), (c - 2, d +- 2) for (c, d) = (N1 + 40, M1 + 45). Some cap is 0 at the ten points (c, d +- 8), (c + 2, d +- 7), (c - 2, d +- 7), (c + 4, d +- 2), (c - 4, d +- 2) for (c, d) = (N1 + 48, M1 + 45). Some cap is 0 at the ten points (c +- 8, d), (c + 7, d +- 1), (c - 7, d +- 1), (c + 2, d +- 2), (c - 2, d +- 2) for (c, d) = (N1 + 47, M1 + 56).
  Reader verdict: FAITHFUL
* Sys, Lay1 : Let C be a family of functions la (x-c)^2 + mu (z-d)^2 - rho with la, mu > 0 on the columns {0,..,N1} + X and the rows 0,..,M1 with: each is positive for x >= N1 and for z >= M1; at a cell where one is 0 no other one is negative; each member of a chosen part K is known from its zero cells up to a factor (Sys). The holes may meet, and a member that is not in K may have no zero cell. Then C together with the host caps C0 has the facts of Lay1: each rim cell is valid; each row and column has valid cells off any two given places; each row and column, with at most three consecutive exceptions, has three domino caps; the valid cells are connected; each cap of C0 and of K is known from its rim; the caps D, X, D', X', L1, L2, L3 of the host are there (layout).
-/

/-! # Flag counterexample: layout

An extract: this file holds only the declarations that the theorems of this repository use. -/

open PT4.Red PT4.Red.Int PT4.Arith

namespace PT4.Acn

/-- Conditions on the further caps C. `K i`: the cap i is known from its rim. -/
structure Sys {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → Ell) (K : ι → Prop) : Prop where
  hX : ∀ x ∈ X, 0 < x ∧ x < N1 ∧ ∀ k : ℤ, x ≠ k
  ell : ∀ i, 0 < (C i).la ∧ 0 < (C i).mu
  I1 : ∀ i, ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1 : ℝ) ≤ z → 0 < (C i).F x z
  R : ∀ i j, ∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z = 0 → 0 ≤ (C j).F x z
  I3 : ∀ i, K i → ∀ e : Fin 5 → ℝ, (∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z = 0 → e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = 0) →
    ∃ k : ℝ, ∀ x z : ℝ, e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = k * (C i).F x z

/-- caps known from their rim: all of C0 and those of the first kind -/
def Kc {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} (K : ι → Prop) : Kap ι N1 M1 X → Prop
  | .inl i => K i
  | .inr _ => True

/-- What the uniqueness proof uses: the fields of `Layout`, with `ker` for the caps of the first kind only. -/
structure Lay1 {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → Ell) (K : ι → Prop) : Prop where
  mono : ∀ t t', t < t' → t' < nn N1 X → col N1 X t < col N1 X t'
  mem : ∀ t, t < nn N1 X → col N1 X t ∈ Cols (N1 + 100) X
  surj : ∀ x ∈ Cols (N1 + 100) X, ∃ t, t < nn N1 X ∧ col N1 X t = x
  rim_ok : ∀ c t r, rim N1 M1 X C c t r → ok N1 M1 X C t r
  off : ∀ c, ∃ t r, ok N1 M1 X C t r ∧ ¬ rim N1 M1 X C c t r
  row : ∀ r a b, ∃ t, ok N1 M1 X C t r ∧ t ≠ a ∧ t ≠ b
  colu : ∀ t a b, ∃ r, ok N1 M1 X C t r ∧ r ≠ a ∧ r ≠ b
  dom : ∃ j₀ : ZMod (mm M1), ∀ j, j ≠ j₀ → j ≠ j₀ + 1 → j ≠ j₀ + 2 → Three (ok N1 M1 X C) (rim N1 M1 X C) j
  dom' : ∃ i₀ : ZMod (nn N1 X), ∀ i, i ≠ i₀ → i ≠ i₀ + 1 → i ≠ i₀ + 2 → Three (fun r t => ok N1 M1 X C t r) (fun c r t => rim N1 M1 X C c t r) i
  conn : Conn (ok N1 M1 X C)
  /-- each cap of the first kind is known from its rim, up to a factor -/
  ker : ∀ c, Kc (N1 := N1) (M1 := M1) (X := X) K c → ∀ e : Fin 5 → ℝ, (∀ t r, rim N1 M1 X C c t r → TT N1 M1 X t r e = 0) → ∃ k : ℝ, e = k • (cap N1 M1 X C c).vec
  /-- a cell of the box that is in no hole of C is valid -/
  ok1 : ∀ t r, col N1 X t.val ∈ Cols N1 X → r.val ≤ M1 → (∀ i, 0 ≤ (C i).F (col N1 X t.val) (r.val : ℝ)) → ok N1 M1 X C t r
  capD : ∀ i : ℤ, 1 ≤ i → i ≤ (N1 + 100 : ℤ) - 2 → ∃ j : ℤ, 1 ≤ j ∧ j ≤ (M1 + 100 : ℤ) - 1 ∧ HasRim N1 M1 X C (rimD i j)
  capX : ∀ i : ℤ, 2 ≤ i → i ≤ (N1 + 100 : ℤ) - 2 → ∃ j : ℤ, 1 ≤ j ∧ j ≤ (M1 + 100 : ℤ) - 1 ∧ HasRim N1 M1 X C (rimX i j)
  capD' : ∀ j : ℤ, 1 ≤ j → j ≤ (M1 + 100 : ℤ) - 2 → ∃ i : ℤ, 1 ≤ i ∧ i ≤ (N1 + 100 : ℤ) - 1 ∧ HasRim N1 M1 X C (rimD' i j)
  capX' : ∀ j : ℤ, 2 ≤ j → j ≤ (M1 + 100 : ℤ) - 2 → ∃ i : ℤ, 1 ≤ i ∧ i ≤ (N1 + 100 : ℤ) - 1 ∧ HasRim N1 M1 X C (rimX' i j)
  capL1 : HasRim N1 M1 X C (rimL1 (N1 + 40) (M1 + 45))
  capL2 : HasRim N1 M1 X C (rimL2 (N1 + 48) (M1 + 45))
  capL3 : HasRim N1 M1 X C (rimL3 (N1 + 47) (M1 + 56))

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell} {K : ι → Prop}

theorem c1_box (hA : Sys N1 M1 X C K) {i : ι} {t r : ℕ} (h : (C i).F (col N1 X t) r ≤ 0) : col N1 X t < N1 ∧ r < M1 := by
  by_contra k
  have : (N1 : ℝ) ≤ col N1 X t ∨ (M1 : ℝ) ≤ (r : ℝ) := by
    by_cases a : (N1 : ℝ) ≤ col N1 X t
    · exact Or.inl a
    · right
      have : ¬ r < M1 := fun b => k ⟨not_le.1 a, b⟩
      exact_mod_cast not_lt.1 this
  exact absurd (hA.I1 i _ _ this) (not_lt.2 h)

/-- a cap of C and a cap of C0 are not both <= 0 at a cell -/
theorem mix (hA : Sys N1 M1 X C K) (i : ι) (d : {c : Ix0 // c.Ok N1 M1 X.card}) {t : ℕ} (ht : t < nn N1 X) (r : ℕ)
    (a : (C i).F (col N1 X t) r ≤ 0) (b : (cap0 N1 M1 X d.1).F (col N1 X t) r ≤ 0) : False := by
  have hg : Good N1 X := hA.hX
  have hc := cell hg ht
  obtain ⟨a1, a2⟩ := c1_box hA a
  have a3 := (lt_iff_xi (col N1 X t) N1).1 (by push_cast; exact a1)
  rcases non_out hc ((c0_signs hg d.2 ht r).2 b) with q | q <;> omega

/-- two caps of C0: a hole cell of the first is not in the hole or rim of the second -/
theorem disj0 (hA : Sys N1 M1 X C K) (d d' : {c : Ix0 // c.Ok N1 M1 X.card}) {t : ℕ} (ht : t < nn N1 X) (r : ℕ)
    (h : (cap0 N1 M1 X d.1).F (col N1 X t) r < 0) (h' : (cap0 N1 M1 X d'.1).F (col N1 X t) r ≤ 0) : d = d' :=
  Subtype.ext (sep0 (cell hA.hX ht) ((c0_signs hA.hX d.2 ht r).1 h) ((c0_signs hA.hX d'.2 ht r).2 h'))

theorem rim_ok (hA : Sys N1 M1 X C K) (c : Kap ι N1 M1 X) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) (h : rim N1 M1 X C c t r) : ok N1 M1 X C t r := by
  intro c'
  by_contra k
  have k := not_le.1 k
  have ht := ZMod.val_lt t
  unfold rim PT4.Arith.val at h
  unfold PT4.Arith.val at k
  rcases c with i | d <;> rcases c' with j | d'
  · obtain ⟨a1, a2⟩ := c1_box hA (le_of_eq h)
    exact absurd (hA.R i j _ (cols_small hA.hX ht a1.le) r.val a2.le h) (not_le.2 k)
  · exact mix hA i d' ht r.val (le_of_eq h) k.le
  · exact mix hA j d ht r.val k.le (le_of_eq h)
  · rw [disj0 hA d' d ht r.val k (le_of_eq h)] at k
    exact absurd h k.ne

theorem ok_free (hA : Sys N1 M1 X C K) {t r : ℕ} (ht : t < nn N1 X) (hr : r < mm M1) (h : N1 + X.card ≤ t ∨ M1 ≤ r)
    (k : ∀ c, ¬ Hol N1 M1 X.card t (xi (col N1 X t)) r c) : ok N1 M1 X C (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) := by
  have hg : Good N1 X := hA.hX
  intro c
  unfold PT4.Arith.val; rw [vt ht, vr hr]
  rcases c with i | d
  · refine (hA.I1 i _ _ ?_).le
    rcases h with h | h
    · left
      rcases col_cases hg ht with a | a
      · omega
      · rw [a.2.2]
        have : ((N1 + X.card : ℕ) : ℝ) ≤ t := by exact_mod_cast h
        push_cast at this; linarith
    · right; exact_mod_cast h
  · by_contra a
    exact k _ ((c0_signs hg d.2 ht r).1 (not_le.1 a))

theorem ok1' (hA : Sys N1 M1 X C K) {q z : ℕ} (hq : 96 ≤ q ∧ q ≤ 98) (hz : z < M1 ∨ M1 + 34 < z) (hz' : z < mm M1) :
    ok N1 M1 X C ((N1 + q + X.card : ℕ) : ZMod (nn N1 X)) (z : ZMod (mm M1)) := by
  obtain ⟨f1, f2⟩ := free_col (q := q) hA.hX (by omega)
  refine ok_free hA f1 hz' (Or.inl (by omega)) (fun c h => ?_)
  rw [f2] at h
  exact free1 hq hz c (hol_non h)

theorem ok2' (hA : Sys N1 M1 X C K) {q z : ℕ} (hz : M1 ≤ z ∧ z ≤ M1 + 36) (hq : (z % 2 = 0 ∧ (q = 0 ∨ q = 3 ∨ q = 4)) ∨ (z % 2 = 1 ∧ (q = 0 ∨ q = 1 ∨ q = 2))) :
    ok N1 M1 X C ((N1 + q + X.card : ℕ) : ZMod (nn N1 X)) (z : ZMod (mm M1)) := by
  obtain ⟨f1, f2⟩ := free_col (q := q) hA.hX (by omega)
  refine ok_free hA f1 (by simp only [mm]; omega) (Or.inl (by omega)) (fun c h => ?_)
  rw [f2] at h
  exact free2 hz hq c h

theorem row_free (hA : Sys N1 M1 X C K) (r : ZMod (mm M1)) (a b : ZMod (nn N1 X)) : ∃ t, ok N1 M1 X C t r ∧ t ≠ a ∧ t ≠ b := by
  have hr := ZMod.val_lt r
  have e : ((r.val : ℕ) : ZMod (mm M1)) = r := ZMod.natCast_zmod_val r
  have ne : ∀ q q' : ℕ, q ≤ 98 → q' ≤ 98 → q ≠ q' → ((N1 + q + X.card : ℕ) : ZMod (nn N1 X)) ≠ ((N1 + q' + X.card : ℕ) : ZMod (nn N1 X)) := fun q q' h h' h3 =>
    cast_ne (by simp only [nn]; omega) (by simp only [nn]; omega) (by omega)
  rw [← e]
  by_cases h : r.val < M1 ∨ M1 + 34 < r.val
  · exact pick3 (P := fun t => ok N1 M1 X C t _) (ok1' (q := 96) hA (by omega) h hr) (ok1' (q := 97) hA (by omega) h hr) (ok1' (q := 98) hA (by omega) h hr)
      (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega)) a b
  · rcases Nat.mod_two_eq_zero_or_one r.val with p | p
    · exact pick3 (P := fun t => ok N1 M1 X C t _) (ok2' (q := 0) hA (by omega) (by omega)) (ok2' (q := 3) hA (by omega) (by omega)) (ok2' (q := 4) hA (by omega) (by omega))
        (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega)) a b
    · exact pick3 (P := fun t => ok N1 M1 X C t _) (ok2' (q := 0) hA (by omega) (by omega)) (ok2' (q := 1) hA (by omega) (by omega)) (ok2' (q := 2) hA (by omega) (by omega))
        (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega)) a b

theorem col_free (hA : Sys N1 M1 X C K) (t : ZMod (nn N1 X)) (a b : ZMod (mm M1)) : ∃ r, ok N1 M1 X C t r ∧ r ≠ a ∧ r ≠ b := by
  have ht := ZMod.val_lt t
  have hc := cell hA.hX ht
  have e : ((t.val : ℕ) : ZMod (nn N1 X)) = t := ZMod.natCast_zmod_val t
  have ne : ∀ q q' : ℕ, q ≤ 100 → q' ≤ 100 → q ≠ q' → ((M1 + q : ℕ) : ZMod (mm M1)) ≠ ((M1 + q' : ℕ) : ZMod (mm M1)) := fun q q' h h' h3 =>
    cast_ne (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega)
  rw [← e]
  by_cases h : t.val < N1 + X.card ∨ N1 + X.card + 34 < t.val
  · have f : ∀ q, (q = 35 ∨ q = 36 ∨ q = 100) → ok N1 M1 X C (t.val : ZMod (nn N1 X)) ((M1 + q : ℕ) : ZMod (mm M1)) := fun q hq =>
      ok_free hA ht (by simp only [mm]; omega) (Or.inr (by omega)) (free3 hc h (by omega))
    exact pick3 (P := fun r => ok N1 M1 X C _ r) (f 35 (by omega)) (f 36 (by omega)) (f 100 (by omega)) (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega))
      (ne _ _ (by omega) (by omega) (by omega)) a b
  · have f : ∀ q, ((t.val % 2 = 0 ∧ (q = 0 ∨ q = 3 ∨ q = 4)) ∨ (t.val % 2 = 1 ∧ (q = 0 ∨ q = 1 ∨ q = 2))) →
        ok N1 M1 X C (t.val : ZMod (nn N1 X)) ((M1 + (60 + q) : ℕ) : ZMod (mm M1)) := fun q hq =>
      ok_free hA ht (by simp only [mm]; omega) (Or.inr (by omega)) (fun c => by rw [← Nat.add_assoc]; exact free4 hc (by omega) hq c)
    rcases Nat.mod_two_eq_zero_or_one t.val with p | p
    · exact pick3 (P := fun r => ok N1 M1 X C _ r) (f 0 (by omega)) (f 3 (by omega)) (f 4 (by omega)) (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega))
        (ne _ _ (by omega) (by omega) (by omega)) a b
    · exact pick3 (P := fun r => ok N1 M1 X C _ r) (f 0 (by omega)) (f 1 (by omega)) (f 2 (by omega)) (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega))
        (ne _ _ (by omega) (by omega) (by omega)) a b

theorem connected (hA : Sys N1 M1 X C K) : Conn (ok N1 M1 X C) := by
  intro a b h
  have h1 : ∀ r : ZMod (mm M1), (r.val < M1 ∨ M1 + 34 < r.val) → b r = a ((N1 + 97 + X.card : ℕ) : ZMod (nn N1 X)) := by
    intro r hr
    have := ok1' (q := 97) hA (by omega) hr (ZMod.val_lt r)
    rw [ZMod.natCast_zmod_val] at this
    exact (h _ _ this).symm
  have h2 : ∀ r, b r = a ((N1 + 97 + X.card : ℕ) : ZMod (nn N1 X)) := by
    intro r
    by_cases hr : r.val < M1 ∨ M1 + 34 < r.val
    · exact h1 r hr
    · have k1 := ok2' (q := 0) (z := r.val) hA (by omega) (by omega)
      have k2 := ok2' (q := 0) (z := M1 + 35) hA (by omega) (by omega)
      rw [ZMod.natCast_zmod_val] at k1
      rw [← h _ _ k1, h _ _ k2]
      exact h1 _ (by rw [vr (by simp only [mm]; omega)]; omega)
  refine ⟨_, fun t => ?_, h2⟩
  obtain ⟨r, k, -⟩ := col_free hA t 0 0
  rw [h t r k, h2]

theorem off (hA : Sys N1 M1 X C K) (c : Kap ι N1 M1 X) : ∃ t r, ok N1 M1 X C t r ∧ ¬ rim N1 M1 X C c t r := by
  have hg : Good N1 X := hA.hX
  have hr : M1 + 50 < mm M1 := by simp only [mm]; omega
  obtain ⟨f1, f2⟩ := free_col (q := 97) hg (by omega)
  refine ⟨_, _, ok1' (q := 97) (z := M1 + 50) hA (by omega) (by omega) hr, fun h => ?_⟩
  rw [rimN f1 hr] at h
  rcases c with i | d
  · have := (c1_box hA (le_of_eq h)).2
    omega
  · have := (c0_signs hg d.2 f1 (M1 + 50)).2 (le_of_eq h)
    rw [f2] at this
    exact free1 (by omega) (by omega) _ this

theorem dom_row (hA : Sys N1 M1 X C K) {z : ℕ} (s : Fin 3) (hd : (Ix0.rdom z s).Ok N1 M1 X.card) :
    Dom (ok N1 M1 X C) (rim N1 M1 X C) (.inr ⟨.rdom z s, hd⟩) ((PR N1 M1 z + 1 + 4 * (s : ℕ) + 2 * (z % 2) + X.card : ℕ) : ZMod (nn N1 X)) (z : ZMod (mm M1)) := by
  have hg : Good N1 X := hA.hX
  have h1 : 1 ≤ z := hd.1
  have h2 : z ≤ M1 + 99 := hd.2
  have hs := s.isLt
  have hP := PR_spec N1 M1 z
  obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 z + 1 + 4 * (s : ℕ) + 2 * (z % 2) := ⟨_, rfl⟩
  have ha1 : N1 + 1 ≤ a ∧ a ≤ N1 + 71 := by omega
  have e : ∀ x r, (cap N1 M1 X C (.inr ⟨.rdom z s, hd⟩)).F x r = (x - a) * (x - a - 1) / 2 + (r - z) ^ 2 - 1 := by
    intro x r; simp only [cap, cap0, ← ha, eD, Ell.F]; ring
  have R : ∀ b w : ℕ, N1 ≤ b → b ≤ N1 + 100 → w < mm M1 → ((b : ℝ) - a) * (b - a - 1) / 2 + ((w : ℝ) - z) ^ 2 - 1 = 0 →
      rim N1 M1 X C (.inr ⟨.rdom z s, hd⟩) ((b + X.card : ℕ) : ZMod (nn N1 X)) (w : ZMod (mm M1)) := by
    intro b w hb hb' hw h
    rw [rimN (by simp only [nn]; omega) hw, col_int hg hb hb', e, h]
  unfold Dom
  rw [← ha, pred_cast h1, succ_cast, succ_cast, show a + X.card + 1 = (a + 1) + X.card by omega]
  have c1 : ((z - 1 : ℕ) : ℝ) = z - 1 := by rw [Nat.cast_sub h1, Nat.cast_one]
  have r1 := R a (z - 1) (by omega) (by omega) (by simp only [mm]; omega) (by rw [c1]; ring)
  have r2 := R (a + 1) (z - 1) (by omega) (by omega) (by simp only [mm]; omega) (by rw [c1]; push_cast; ring)
  have r3 := R a (z + 1) (by omega) (by omega) (by simp only [mm]; omega) (by push_cast; ring)
  have r4 := R (a + 1) (z + 1) (by omega) (by omega) (by simp only [mm]; omega) (by push_cast; ring)
  have r5 := R (a + 2) z (by omega) (by omega) (by simp only [mm]; omega) (by push_cast; ring)
  exact ⟨⟨rim_ok hA _ _ _ r1, rim_ok hA _ _ _ r2, rim_ok hA _ _ _ r3, rim_ok hA _ _ _ r4⟩, ⟨r1, r2, r3, r4⟩, _, rim_ok hA _ _ _ r5, r5,
    cast_ne (by simp only [nn]; omega) (by simp only [nn]; omega) (by omega), cast_ne (by simp only [nn]; omega) (by simp only [nn]; omega) (by omega)⟩

theorem dom_col (hA : Sys N1 M1 X C K) {t : ℕ} (s : Fin 3) (hd : (Ix0.cdom t s).Ok N1 M1 X.card) :
    Dom (fun r t => ok N1 M1 X C t r) (fun c r t => rim N1 M1 X C c t r) (.inr ⟨.cdom t s, hd⟩)
      ((PC (N1 + X.card) M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2) : ℕ) : ZMod (mm M1)) (t : ZMod (nn N1 X)) := by
  have hg : Good N1 X := hA.hX
  have h1 : 1 ≤ t := hd.1
  have h2 : t ≤ N1 + X.card + 99 := hd.2
  have hs := s.isLt
  have hP := PC_spec (N1 + X.card) M1 t
  obtain ⟨a, ha⟩ : ∃ a, a = PC (N1 + X.card) M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2) := ⟨_, rfl⟩
  have ha1 : M1 + 1 ≤ a ∧ a ≤ M1 + 71 := by omega
  have m1 := col_mono hg (by omega : t - 1 < t) (by simp only [nn]; omega)
  have m2 := col_mono hg (by omega : t < t + 1) (by simp only [nn]; omega)
  have e : ∀ x r, (cap N1 M1 X C (.inr ⟨.cdom t s, hd⟩)).F x r = (x - col N1 X (t - 1)) * (x - col N1 X (t + 1)) /
      ((col N1 X t - col N1 X (t - 1)) * (col N1 X (t + 1) - col N1 X t)) + (r - a) * (r - a - 1) / 2 := by
    intro x r; simp only [cap, cap0, ← ha]; exact eC_F m1 m2 _ _ _
  have R : ∀ u w : ℕ, u < nn N1 X → w < mm M1 → (cap N1 M1 X C (.inr ⟨.cdom t s, hd⟩)).F (col N1 X u) w = 0 →
      rim N1 M1 X C (.inr ⟨.cdom t s, hd⟩) (u : ZMod (nn N1 X)) (w : ZMod (mm M1)) := fun u w hu hw h => (rimN hu hw).2 h
  have r1 := R (t - 1) a (by simp only [nn]; omega) (by simp only [mm]; omega) (by rw [e]; ring)
  have r2 := R (t - 1) (a + 1) (by simp only [nn]; omega) (by simp only [mm]; omega) (by rw [e]; push_cast; ring)
  have r3 := R (t + 1) a (by simp only [nn]; omega) (by simp only [mm]; omega) (by rw [e]; ring)
  have r4 := R (t + 1) (a + 1) (by simp only [nn]; omega) (by simp only [mm]; omega) (by rw [e]; push_cast; ring)
  have r5 := R t (a + 2) (by simp only [nn]; omega) (by simp only [mm]; omega) (by
    rw [e]
    have d1 : col N1 X t - col N1 X (t - 1) ≠ 0 := by linarith
    have d2 : col N1 X (t + 1) - col N1 X t ≠ 0 := by linarith
    push_cast; field_simp; ring)
  unfold Dom
  rw [← ha, pred_cast h1, succ_cast, succ_cast]
  exact ⟨⟨rim_ok hA _ _ _ r1, rim_ok hA _ _ _ r2, rim_ok hA _ _ _ r3, rim_ok hA _ _ _ r4⟩, ⟨r1, r2, r3, r4⟩, _, rim_ok hA _ _ _ r5, r5,
    cast_ne (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega), cast_ne (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega)⟩

theorem three_row (hA : Sys N1 M1 X C K) (r : ZMod (mm M1)) (h1 : 1 ≤ r.val) (h2 : r.val ≤ M1 + 99) : Three (ok N1 M1 X C) (rim N1 M1 X C) r := by
  have e : ((r.val : ℕ) : ZMod (mm M1)) = r := ZMod.natCast_zmod_val r
  have hP := PR_spec N1 M1 r.val
  rw [← e]
  refine ⟨_, _, _, _, _, _, dom_row hA 0 ⟨h1, h2⟩, dom_row hA 1 ⟨h1, h2⟩, dom_row hA 2 ⟨h1, h2⟩, ?_, ?_, ?_⟩ <;>
    exact apart (by simp only [nn, Fin.val_zero, Fin.val_one, Fin.val_two]; omega) (by simp only [nn, Fin.val_zero, Fin.val_one, Fin.val_two]; omega)
      (by simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega)

theorem three_col (hA : Sys N1 M1 X C K) (t : ZMod (nn N1 X)) (h1 : 1 ≤ t.val) (h2 : t.val ≤ N1 + X.card + 99) :
    Three (fun r t => ok N1 M1 X C t r) (fun c r t => rim N1 M1 X C c t r) t := by
  have e : ((t.val : ℕ) : ZMod (nn N1 X)) = t := ZMod.natCast_zmod_val t
  have hP := PC_spec (N1 + X.card) M1 t.val
  rw [← e]
  refine ⟨_, _, _, _, _, _, dom_col hA 0 ⟨h1, h2⟩, dom_col hA 1 ⟨h1, h2⟩, dom_col hA 2 ⟨h1, h2⟩, ?_, ?_, ?_⟩ <;>
    exact apart (by simp only [mm, Fin.val_zero, Fin.val_one, Fin.val_two]; omega) (by simp only [mm, Fin.val_zero, Fin.val_one, Fin.val_two]; omega)
      (by simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega)

theorem kernel (hA : Sys N1 M1 X C K) (c : Kap ι N1 M1 X) (hc : Kc K c) (e : Fin 5 → ℝ) (h : ∀ t r, rim N1 M1 X C c t r → TT N1 M1 X t r e = 0) :
    ∃ k : ℝ, e = k • (cap N1 M1 X C c).vec := by
  have hg : Good N1 X := hA.hX
  have H : ∀ x ∈ Cols (N1 + 100) X, ∀ w : ℕ, w < mm M1 → (cap N1 M1 X C c).F x w = 0 → e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * (w : ℝ) + e 4 * (w : ℝ) ^ 2 = 0 := by
    intro x hx w hw hF
    obtain ⟨t, ht, rfl⟩ := col_surj hg hx
    have := h (t : ZMod (nn N1 X)) (w : ZMod (mm M1)) ((rimN ht hw).2 hF)
    unfold TT at this
    rw [vt ht, vr hw] at this
    simp only [PT4.Red.T, pt] at this
    linarith
  have I : ∀ a : ℕ, a ≤ N1 + 100 → (a : ℝ) ∈ Cols (N1 + 100) X := fun a ha => Or.inr ⟨a, ha, rfl⟩
  rcases c with i | ⟨d, hd⟩
  · obtain ⟨k, hk⟩ := hA.I3 i hc e (fun x hx z hz hF => H x (hx.elim Or.inl (fun ⟨a, a1, a2⟩ => Or.inr ⟨a, by omega, a2⟩)) z (by simp only [mm]; omega) hF)
    refine ⟨k, ?_⟩
    simp only [Ell.F] at hk
    have k0 := hk 0 0
    have k1 := hk 1 0
    have k2 := hk (-1) 0
    have k3 := hk 0 1
    have k4 := hk 0 (-1)
    ext j
    fin_cases j
    · show e 0 = k * ((C i).la * (C i).c ^ 2 + (C i).mu * (C i).d ^ 2 - (C i).rho); linear_combination k0
    · show e 1 = k * (-2 * (C i).la * (C i).c); linear_combination (k1 - k2) / 2
    · show e 2 = k * (C i).la; linear_combination (k1 + k2) / 2 - k0
    · show e 3 = k * (-2 * (C i).mu * (C i).d); linear_combination (k3 - k4) / 2
    · show e 4 = k * (C i).mu; linear_combination (k3 + k4) / 2 - k0
  · have G : ∀ (x1 x2 x3 : ℝ) (z1 z3 z4 : ℕ), x1 ∈ Cols (N1 + 100) X → x2 ∈ Cols (N1 + 100) X → x3 ∈ Cols (N1 + 100) X → z1 < mm M1 → z3 < mm M1 → z4 < mm M1 →
        (cap0 N1 M1 X d).mu ≠ 0 → x1 ≠ x2 → (z3 : ℝ) ≠ z4 → x1 + x2 = 2 * (cap0 N1 M1 X d).c → (z3 : ℝ) + z4 = 2 * (cap0 N1 M1 X d).d →
        (x1 - (cap0 N1 M1 X d).c) ^ 2 ≠ (x3 - (cap0 N1 M1 X d).c) ^ 2 →
        (cap0 N1 M1 X d).F x1 z1 = 0 → (cap0 N1 M1 X d).F x2 z1 = 0 → (cap0 N1 M1 X d).F x3 z3 = 0 → (cap0 N1 M1 X d).F x3 z4 = 0 → ∃ k : ℝ, e = k • (cap0 N1 M1 X d).vec := by
      intro x1 x2 x3 z1 z3 z4 h1 h2 h3 h4 h5 h6 hm hx hz sx sz ne f1 f2 f3 f4
      exact kerG hm hx hz sx sz ne f1 f3 (H _ h1 _ h4 f1) (H _ h2 _ h4 f2) (H _ h3 _ h5 f3) (H _ h3 _ h6 f4)
    show ∃ k : ℝ, e = k • (cap0 N1 M1 X d).vec
    cases d with
    | rdom z s =>
      simp only [Ix0.Ok] at hd
      have hs := s.isLt
      have hP := PR_spec N1 M1 z
      obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 z + 1 + 4 * (s : ℕ) + 2 * (z % 2) := ⟨_, rfl⟩
      have c1 : ((z - 1 : ℕ) : ℝ) = z - 1 := by rw [Nat.cast_sub hd.1, Nat.cast_one]
      have c2 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine G ((a - 1 : ℕ) : ℝ) ((a + 2 : ℕ) : ℝ) (a : ℝ) z (z + 1) (z - 1) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, ← ha, eD, Ell.F, c1, c2]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)
    | rD j =>
      simp only [Ix0.Ok] at hd
      have hP := PR_spec N1 M1 j
      obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 j + 15 + 3 * (j % 3) := ⟨_, rfl⟩
      have c1 : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub hd.1, Nat.cast_one]
      have c2 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine G ((a - 1 : ℕ) : ℝ) ((a + 1 : ℕ) : ℝ) (a : ℝ) j (j + 2) (j - 1) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, ← ha, eD', Ell.F, c1, c2]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)
    | rX j =>
      simp only [Ix0.Ok] at hd
      have hP := PR_spec N1 M1 j
      obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 j + 24 + 3 * (j % 4) := ⟨_, rfl⟩
      have c1 : ((j - 2 : ℕ) : ℝ) = j - 2 := by rw [Nat.cast_sub hd.1, Nat.cast_two]
      have c2 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine G ((a - 1 : ℕ) : ℝ) ((a + 1 : ℕ) : ℝ) (a : ℝ) (j + 1) (j + 2) (j - 2) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, ← ha, eX', Ell.F, c1, c2]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)
    | cdom t s =>
      simp only [Ix0.Ok] at hd
      have hs := s.isLt
      have hP := PC_spec (N1 + X.card) M1 t
      obtain ⟨a, ha⟩ : ∃ a, a = PC (N1 + X.card) M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2) := ⟨_, rfl⟩
      have m1 := col_mono hg (by omega : t - 1 < t) (by simp only [nn]; omega)
      have m2 := col_mono hg (by omega : t < t + 1) (by simp only [nn]; omega)
      have d1 : col N1 X t - col N1 X (t - 1) ≠ 0 := by linarith
      have d2 : col N1 X (t + 1) - col N1 X t ≠ 0 := by linarith
      have c1 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine G (col N1 X (t - 1)) (col N1 X (t + 1)) (col N1 X t) a (a + 2) (a - 1) (col_mem hg (by simp only [nn]; omega)) (col_mem hg (by simp only [nn]; omega)) (col_mem hg (by simp only [nn]; omega))
        (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, ← ha])
      · norm_num [eC]
      · intro h; linarith
      · rw [c1]; push_cast; intro h; linarith
      · simp only [eC]; ring
      · rw [c1]; simp only [eC]; push_cast; ring
      · simp only [eC]
        intro h
        have : (col N1 X t - col N1 X (t - 1)) * (col N1 X (t + 1) - col N1 X t) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h | h
        · exact d1 h
        · exact d2 h
      · rw [eC_F m1 m2]; ring
      · rw [eC_F m1 m2]; ring
      · rw [eC_F m1 m2]; push_cast; field_simp; ring
      · rw [eC_F m1 m2, c1]; field_simp; ring
    | cD i =>
      simp only [Ix0.Ok] at hd
      have hP := PC_spec N1 M1 i
      obtain ⟨a, ha⟩ : ∃ a, a = PC N1 M1 i + 15 + 3 * (i % 3) := ⟨_, rfl⟩
      have c1 : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub hd.1, Nat.cast_one]
      have c2 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine G ((i - 1 : ℕ) : ℝ) ((i + 2 : ℕ) : ℝ) (i : ℝ) a (a + 1) (a - 1) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, ← ha, eD, Ell.F, c1, c2]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)
    | cX i =>
      simp only [Ix0.Ok] at hd
      have hP := PC_spec N1 M1 i
      obtain ⟨a, ha⟩ : ∃ a, a = PC N1 M1 i + 24 + 3 * (i % 4) := ⟨_, rfl⟩
      have c1 : ((i - 2 : ℕ) : ℝ) = i - 2 := by rw [Nat.cast_sub hd.1, Nat.cast_two]
      have c2 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine G ((i - 2 : ℕ) : ℝ) ((i + 2 : ℕ) : ℝ) ((i + 1 : ℕ) : ℝ) a (a + 1) (a - 1) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, ← ha, eX, Ell.F, c1, c2]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)
    | L1 =>
      refine G ((N1 + 39 : ℕ) : ℝ) ((N1 + 41 : ℕ) : ℝ) ((N1 + 40 : ℕ) : ℝ) (M1 + 52) (M1 + 53) (M1 + 37) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega)
        (by simp only [mm]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, Ell.F]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)
    | L2 =>
      refine G ((N1 + 46 : ℕ) : ℝ) ((N1 + 50 : ℕ) : ℝ) ((N1 + 48 : ℕ) : ℝ) (M1 + 52) (M1 + 53) (M1 + 37) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega)
        (by simp only [mm]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, Ell.F]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)
    | L3 =>
      refine G ((N1 + 39 : ℕ) : ℝ) ((N1 + 55 : ℕ) : ℝ) ((N1 + 54 : ℕ) : ℝ) (M1 + 56) (M1 + 57) (M1 + 55) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega)
        (by simp only [mm]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, Ell.F]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)

theorem layout (hA : Sys N1 M1 X C K) : Lay1 N1 M1 X C K where
  mono := fun _ _ h h' => col_mono hA.hX h h'
  mem := fun _ h => col_mem hA.hX h
  surj := fun _ h => col_surj hA.hX h
  rim_ok := rim_ok hA
  off := off hA
  row := row_free hA
  colu := col_free hA
  dom := ⟨((mm M1 - 1 : ℕ) : ZMod (mm M1)), fun j h0 h1 _ => by
    have := middle (n := mm M1) (by simp only [mm]; omega) j h0 h1
    exact three_row hA j this.1 (by simp only [mm] at this ⊢; omega)⟩
  dom' := ⟨((nn N1 X - 1 : ℕ) : ZMod (nn N1 X)), fun j h0 h1 _ => by
    have := middle (n := nn N1 X) (by simp only [nn]; omega) j h0 h1
    exact three_col hA j this.1 (by simp only [nn] at this ⊢; omega)⟩
  conn := connected hA
  ker := kernel hA
  ok1 := by
    intro t r ht hr h c
    rcases c with i | d
    · exact h i
    · by_contra k
      have hg : Good N1 X := hA.hX
      have k1 := (c0_signs hg d.2 (ZMod.val_lt t) r.val).1 (not_le.1 k)
      have k2 := hol_out (cell hg (ZMod.val_lt t)) k1
      have k3 : col N1 X t.val ≤ ((N1 : ℤ) : ℝ) := by
        rcases ht with a | ⟨a, a1, a2⟩
        · exact (hg _ a).2.1.le
        · rw [a2]; exact_mod_cast a1
      have k4 := (le_iff_xi _ _).1 k3
      omega
  capD := by
    intro i h1 h2
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    have hP := PC_spec N1 M1 n
    obtain ⟨a, ha⟩ : ∃ a, a = PC N1 M1 n + 15 + 3 * (n % 3) := ⟨_, rfl⟩
    refine ⟨a, by omega, by omega, .inr ⟨.cD n, by simp only [Ix0.Ok]; omega⟩, ?_⟩
    simp only [rimD, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cap, cap0, ← ha, eD, Ell.F]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  capX := by
    intro i h1 h2
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    have hP := PC_spec N1 M1 n
    obtain ⟨a, ha⟩ : ∃ a, a = PC N1 M1 n + 24 + 3 * (n % 4) := ⟨_, rfl⟩
    refine ⟨a, by omega, by omega, .inr ⟨.cX n, by simp only [Ix0.Ok]; omega⟩, ?_⟩
    simp only [rimX, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cap, cap0, ← ha, eX, Ell.F]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  capD' := by
    intro i h1 h2
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    have hP := PR_spec N1 M1 n
    obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 n + 15 + 3 * (n % 3) := ⟨_, rfl⟩
    refine ⟨a, by omega, by omega, .inr ⟨.rD n, by simp only [Ix0.Ok]; omega⟩, ?_⟩
    simp only [rimD', List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cap, cap0, ← ha, eD', Ell.F]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  capX' := by
    intro i h1 h2
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    have hP := PR_spec N1 M1 n
    obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 n + 24 + 3 * (n % 4) := ⟨_, rfl⟩
    refine ⟨a, by omega, by omega, .inr ⟨.rX n, by simp only [Ix0.Ok]; omega⟩, ?_⟩
    simp only [rimX', List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cap, cap0, ← ha, eX', Ell.F]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  capL1 := by
    refine ⟨.inr ⟨.L1, trivial⟩, ?_⟩
    simp only [rimL1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cap, cap0, Ell.F]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  capL2 := by
    refine ⟨.inr ⟨.L2, trivial⟩, ?_⟩
    simp only [rimL2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cap, cap0, Ell.F]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  capL3 := by
    refine ⟨.inr ⟨.L3, trivial⟩, ?_⟩
    simp only [rimL3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cap, cap0, Ell.F]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end

end PT4.Acn
