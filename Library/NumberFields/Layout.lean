/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Separation

@[expose] public section

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file serves Theorem 10.2 and Lemma 10.3 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

Objects. N1 and M1 are natural numbers, X is a finite set of k real numbers, and C = (C_i) is a finite family of functions C_i(x,z) = la (x - c)^2 + mu (z - d)^2 - rho. The condition ArithSys says: the numbers of X are in (0, N1) and are not integers (Good); la, mu, rho > 0; each C_i is negative at some point of the small grid; (I1) C_i(x,z) > 0 if x >= N1 or z >= M1; (I2) if i and j are different, x is in X or an integer from 0 to N1, z <= M1 is a natural number and C_i(x,z) < 0, then C_j(x,z) > 0; (I3) a combination of 1, x, x^2, z, z^2 that is 0 at all points of this small grid at which C_i is 0 is a multiple of C_i; and a condition (I4) on the uniqueness of the columns of X, which this file does not use.
The large grid has nn = N1 + k + 101 columns, namely the integers 0, ..., N1 + 100 and the numbers of X in increasing order, and mm = M1 + 101 rows 0, ..., M1 + 100. On it lie the caps C_i in the box x < N1, z < M1 and a fixed finite list of host caps outside this box: for each interior row three domino caps, one more domino cap and one cap of the kind X; the same for each interior column; and three large caps L1, L2, L3. The host cap of a name is present if the name is allowed (Ok). The place of the host caps of row z starts at the column PR(z), which is N1 + 60 for M1 + 57 <= z <= M1 + 97 and N1 otherwise; the place of the host caps of column t starts at the row PC(t), which is M1 + 60 for N1 + k - 3 <= t <= N1 + k + 37 and M1 otherwise. A cell (t,r) is ok if all caps are >= 0 there. A cell is in the rim of a cap if the cap is 0 there.
To treat all positions by integer arithmetic, a real number x has the code xi(x) = 2 floor(x), plus 1 if x is not an integer. For each host name c there are two lists of conditions on (t, y, z), with y the code of column t: Hol (a superset of the cells with c < 0) and Non (a superset of the cells with c <= 0).

Signs.
cell: column t is an integer t - k >= N1 if t >= N1 + k, and it is less than N1 with code less than 2 N1 otherwise.
c0_signs: for each kind of host cap, a direct check of the quadratic function gives the implications "negative implies Hol" and "not positive implies Non". Only these implications are proved, not the converses.
c1_box: this is (I1) read backwards. cols_small: the columns up to N1 are the numbers of X and the integers 0, ..., N1.
disj: let c < 0 and c' <= 0 at one cell. Two caps of the first kind are equal by (I2). A cap of the first kind is not positive only in the box x < N1, z < M1, where the list Non of each host cap is empty (non_out), so the mixed case is impossible. For two host caps the lists Hol and Non of different names have no common cell (sep0), by integer arithmetic on the places PR, PC and the residues modulo 2, 3 and 4.
rim_ok: at a rim cell of c, a cap c' with a negative value would be equal to c by disj, but c has the value 0 there. So all caps are >= 0.

Indices modulo n. vt and vr: a number below the modulus is its own representative. cast_ne, pred_cast, succ_cast: numbers below n that are different are different modulo n, and the representatives of a - 1 and a + 1 are the expected ones. apart: two numbers a, b with a + 1, b + 1 < n that differ by at least 2 are different and not neighbours modulo n. rimN: the rim relation for the classes of t and r is the equation cap(x_t, r) = 0. middle: a class r modulo n that is neither n-1 nor 0 has a representative from 1 to n-2.

Free cells.
ok_free: outside the box of the first caps those caps are positive by (I1), and a host cap with a negative value would have the cell in Hol. col_int, free_col: for N1 <= a <= N1 + 100 the column number a + k has the value a, and its code is 2a.
free1: the columns N1 + 96, N1 + 97, N1 + 98 meet no host cap in the rows z < M1 and z > M1 + 34. free2: in the rows M1, ..., M1 + 36 the columns N1 + q with q in {0,3,4} (z even) or q in {0,1,2} (z odd) are in no hole, because the domino caps of row z start at N1 + 1 + 2 (z mod 2). free3 and free4 are the same statements with the roles of rows and columns exchanged. All four follow by integer arithmetic for each name.
pick3: among three different elements one is different from two given ones.
ok1', ok2': free1 and free2 with ok_free give ok cells. row_free: each row has three ok cells, by ok1' if r < M1 or r > M1 + 34 and by ok2' otherwise; then use pick3. col_free: the same for columns with free3, free4 and, for the columns near the end, free1 and free2.
connected: let a be a sign function (values -1, 0, 1) on the columns and b one on the rows with a_t = b_r at each ok cell. The column N1 + 97 meets all rows except M1, ..., M1 + 34 in ok cells, so b is constant on these rows. Each row from M1 to M1 + 34 meets column N1 in an ok cell, and column N1 meets row M1 + 35 in an ok cell, so b is constant on all rows. Each column has an ok cell, so a has the same constant value.
off: the cell of column N1 + 97 and row M1 + 50 is ok and in the rim of no cap.

Domino caps. dom_row: the domino cap of row z with number s has the function (x - a)(x - a - 1)/2 + (r - z)^2 - 1 with a = PR(z) + 1 + 4s + 2(z mod 2). It is 0 at the four cells (a, z+-1), (a+1, z+-1) and at (a+2, z), and all rim cells are ok by rim_ok. dom_col: the same for columns, where the coordinate across uses the three consecutive columns t-1, t, t+1 that need not be equidistant. three_row, three_col: the starts a for s = 0, 1, 2 differ by 4, so the three dominoes of a row are pairwise apart.

A cap is known from its rim. kerG: let E(x,z) = e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 be 0 at (x1,z1), (x2,z1), (x3,z3), (x3,z4) with x1 + x2 = 2c, z3 + z4 = 2d, x1 not x2, z3 not z4. The differences give e_1 = -2c e_2 and e_3 = -2d e_4. So E = e_2 (x-c)^2 + e_4 (z-d)^2 + const. The zeros of w and of E at (x1,z1) and (x3,z3) give, with (x1-c)^2 not equal to (x3-c)^2 and mu not 0, e_2 mu = la e_4 and then the constant, so e = (e_4/mu) w. kernel: for a cap of the first kind this is (I3); for each kind of host cap four rim points as in kerG are written down.

layout: the fields of Layout are the statements above. The remaining fields are: at a cell with a column up to N1 and a row up to M1 at which all C_i are >= 0, no host cap is negative (hol_out), so the cell is ok; and explicit caps with prescribed rim points: for each integer 1 <= i <= N1 + 98 a domino cap at some row, for 2 <= i <= N1 + 98 a cap of kind X, the same with rows and columns exchanged, and the three large caps. Their rim points are checked by substitution.

=== STATEMENTS
* cell : If X is Good and t < nn (= N1 + |X| + 101), then with y the code of the value of column t: either t < N1 + |X| and y < 2 N1, or t >= N1 + |X| and y = 2(t - |X|).
  AI reader verdict: FAITHFUL
* c0_signs : If X is Good, c is an allowed host name, t < nn and r is a natural number: the value of the host cap c at (column t, r) < 0 implies that (t, code of column t, r) is in the list Hol of c, and the value <= 0 implies that it is in the list Non of c. The converses are not stated.
  AI reader verdict: FAITHFUL
* c1_box : Under ArithSys, if C_i(column t, r) <= 0 then the value of column t is < N1 and r < M1 (t and r any natural numbers).
  AI reader verdict: FAITHFUL
* cols_small : If X is Good, t < nn and column t is <= N1, then column t is a number of X or an integer from 0 to N1.
  AI reader verdict: FAITHFUL
* disj : Under ArithSys, for caps c, c' of the large grid (of either kind), t < nn and any natural number r: if c < 0 and c' <= 0 at (column t, r), then c = c'.
  AI reader verdict: FAITHFUL
* vt : For t < nn the representative of the class of t modulo nn is t.
  AI reader verdict: FAITHFUL
* vr : For r < mm (= M1 + 101) the representative of the class of r modulo mm is r.
  AI reader verdict: FAITHFUL
* cast_ne : For a, b < n with a not equal to b, the classes of a and b modulo n are different.
  AI reader verdict: FAITHFUL
* apart : For natural numbers a, b with a + 1 < n and b + 1 < n, and a not b, a not b + 1, b not a + 1: the classes of a and b modulo n are different and neither is the other plus 1 (Apart).
  AI reader verdict: FAITHFUL
* pred_cast : For natural numbers n and a >= 1: the class of a minus 1 is the class of a - 1 modulo n.
  AI reader verdict: FAITHFUL
* succ_cast : For natural numbers n and a: the class of a plus 1 is the class of a + 1 modulo n.
  AI reader verdict: FAITHFUL
* rimN : For t < nn, r < mm and a cap c: the cell of the classes of t and r is in the rim of c if and only if the value of c at (column t, r) is 0.
  AI reader verdict: FAITHFUL
* rim_ok : Under ArithSys each cell (t,r) in the rim of a cap c is ok: all caps have values >= 0 there.
  AI reader verdict: FAITHFUL
* ok_free : Under ArithSys, for t < nn, r < mm with N1 + |X| <= t or M1 <= r: if (t, code of column t, r) is in the list Hol of no host name (allowed or not), then the cell (t,r) is ok.
  AI reader verdict: FAITHFUL
* col_int : If X is Good and N1 <= a <= N1 + 100, then the value of column a + |X| is a.
  AI reader verdict: FAITHFUL
* free_col : If X is Good and q <= 100, then N1 + q + |X| < nn and the code of the value of this column is 2(N1 + q).
  AI reader verdict: FAITHFUL
* free1 : For 96 <= q <= 98 and z < M1 or z > M1 + 34, the triple (N1 + q + k, 2(N1 + q), z) is in the list Non of no host name c (allowed or not).
  AI reader verdict: FAITHFUL
* free2 : For M1 <= z <= M1 + 36 with z even and q in {0,3,4}, or z odd and q in {0,1,2}, the triple (N1 + q + k, 2(N1 + q), z) is in the list Hol of no host name.
  AI reader verdict: FAITHFUL
* free3 : If t, y satisfy the condition Cl of the statement cell, t < N1 + k or t > N1 + k + 34, and z is M1 + 35, M1 + 36 or M1 + 100, then (t, y, z) is in the list Hol of no host name.
  AI reader verdict: FAITHFUL
* free4 : If t, y satisfy Cl, N1 + k <= t <= N1 + k + 34, and t is even with q in {0,3,4} or t is odd with q in {0,1,2}, then (t, y, M1 + 60 + q) is in the list Hol of no host name.
  AI reader verdict: FAITHFUL
* pick3 : If P holds at three pairwise different elements u, v, w, then for all a, b some t with P(t) is different from a and from b.
  AI reader verdict: FAITHFUL
* ok1' : Under ArithSys, for 96 <= q <= 98, z < mm and z < M1 or z > M1 + 34, the cell of column number N1 + q + |X| and row z is ok.
  AI reader verdict: FAITHFUL
* ok2' : Under ArithSys, for M1 <= z <= M1 + 36 with z even and q in {0,3,4}, or z odd and q in {0,1,2}, the cell of column number N1 + q + |X| and row z is ok.
  AI reader verdict: FAITHFUL
* row_free : Under ArithSys, for each row r modulo mm and all columns a, b there is a column t different from a and b such that the cell (t,r) is ok.
  AI reader verdict: FAITHFUL
* col_free : Under ArithSys, for each column t modulo nn and all rows a, b there is a row r different from a and b such that the cell (t,r) is ok.
  AI reader verdict: FAITHFUL
* connected : Under ArithSys the ok cells connect the grid (Conn): functions a on the columns and b on the rows with values in the three signs -1, 0, 1 and with a_t = b_r at each ok cell are constant with one common value.
  AI reader verdict: FAITHFUL
* off : Under ArithSys for each cap c there is an ok cell that is not in the rim of c.
  AI reader verdict: FAITHFUL
* dom_row : Under ArithSys, if the host name "row domino of row z with number s" (s = 0, 1, 2) is allowed (1 <= z <= M1 + 99), then this cap is a domino (Dom) in row z at column number i = PR(z) + 1 + 4s + 2(z mod 2) + |X|: the four cells (i, z-1), (i+1, z-1), (i, z+1), (i+1, z+1) are ok and in its rim, and one more cell of row z is.
  AI reader verdict: FAITHFUL
* dom_col : Under ArithSys, if the host name "column domino of column t with number s" (s = 0, 1, 2) is allowed (1 <= t <= N1 + |X| + 99), then this cap is a domino in column t at row PC(t) + 1 + 4s + 2(t mod 2), with the roles of rows and columns exchanged.
  AI reader verdict: FAITHFUL
* middle : For n >= 1 and a class r modulo n with r not n-1 and r not (n-1)+1, the representative of r is >= 1 and <= n - 2.
  AI reader verdict: FAITHFUL
* three_row : Under ArithSys, for a row r with representative from 1 to M1 + 99 there are three domino caps in row r whose places are pairwise Apart (Three).
  AI reader verdict: FAITHFUL
* three_col : Under ArithSys, for a column t with representative from 1 to N1 + |X| + 99 there are three domino caps in column t whose places are pairwise Apart.
  AI reader verdict: FAITHFUL
* kerG : Let w(x,z) = la (x-c)^2 + mu (z-d)^2 - rho with mu not 0, e in R^5, x1 not x2, z3 not z4, x1 + x2 = 2c, z3 + z4 = 2d, (x1-c)^2 not (x3-c)^2, w(x1,z1) = 0 and w(x3,z3) = 0. If e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 is 0 at (x1,z1), (x2,z1), (x3,z3) and (x3,z4), then e is a real multiple of the coefficient vector of w.
  AI reader verdict: FAITHFUL
* kernel : Under ArithSys, for a cap c and e in R^5: if the form of each rim cell of c is 0 at e (that is, e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 is 0 at all rim cells of c), then e is a real multiple of the coefficient vector of c.
  AI reader verdict: FAITHFUL
* layout : Under ArithSys the structure Layout holds for N1, M1, X, C: the columns are strictly increasing; their values are exactly X and the integers 0..N1+100; rim cells are ok; each cap has an ok cell not in its rim; each row (column) has an ok cell off any two given columns (rows); for some j0 all rows except possibly j0, j0+1, j0+2 have three pairwise apart dominoes, and the same for the columns; the ok cells connect the grid; a vector killed by the forms of the rim cells of a cap is a multiple of the cap; a cell with column value in X or an integer from 0 to N1, row <= M1 and all C_i >= 0 is ok; for each integer 1 <= i <= N1 + 98 there are an integer j with 1 <= j <= M1 + 99 and a cap with the six rim points of the domino pattern at (i, j) (for the rows: for each integer 1 <= j <= M1 + 98 an integer i with 1 <= i <= N1 + 99, and the pattern with the coordinates exchanged); for 2 <= i <= N1 + 98 (rows: 2 <= j <= M1 + 98) the same, with the same ranges of the other integer, for the six rim points of the pattern X; and there are caps with the ten rim points of the large patterns L1 at (N1+40, M1+45), L2 at (N1+48, M1+45) and L3 at (N1+47, M1+56).
  AI reader verdict: FAITHFUL
-/

/-! # Number fields: layout

An extract: this file holds only the declarations that the theorems of this repository use. -/

open PT4.Red PT4.Red.Int

namespace PT4.Arith

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

/-! ## Signs of the caps at the cells -/

theorem cell (hg : Good N1 X) {t : ℕ} (ht : t < nn N1 X) : Cl N1 X.card t (xi (col N1 X t)) := by
  rcases col_cases hg ht with h | h
  · exact Or.inl ⟨by exact_mod_cast h.1, h.2⟩
  · exact Or.inr ⟨by exact_mod_cast h.1, h.2.1⟩

theorem c0_signs (hg : Good N1 X) {c : Ix0} (hc : c.Ok N1 M1 X.card) {t : ℕ} (ht : t < nn N1 X) (r : ℕ) :
    ((cap0 N1 M1 X c).F (col N1 X t) r < 0 → Hol N1 M1 X.card t (xi (col N1 X t)) r c) ∧
    ((cap0 N1 M1 X c).F (col N1 X t) r ≤ 0 → Non N1 M1 X.card t (xi (col N1 X t)) r c) := by
  cases c with
  | rdom j s => have := sD (col N1 X t) ((PR N1 M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) : ℕ) : ℤ) j r; simp only [Int.cast_natCast] at this; exact this
  | rD j => have := sD' (col N1 X t) ((PR N1 M1 j + 15 + 3 * (j % 3) : ℕ) : ℤ) j r; simp only [Int.cast_natCast] at this; exact this
  | rX j => have := sX' (col N1 X t) ((PR N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℤ) j r; simp only [Int.cast_natCast] at this; exact this
  | cdom u s =>
    simp only [Ix0.Ok] at hc
    have := sC (f := col N1 X) (n := nn N1 X) (fun a b h h' => col_mono hg h h') hc.1 (by simp only [nn]; omega) ht ((PC (N1 + X.card) M1 u + 1 + 4 * (s : ℕ) + 2 * (u % 2) : ℕ) : ℤ) r
    simp only [Int.cast_natCast] at this; exact this
  | cD i => have := sD (col N1 X t) i ((PC N1 M1 i + 15 + 3 * (i % 3) : ℕ) : ℤ) r; simp only [Int.cast_natCast] at this; exact this
  | cX i => have := sX (col N1 X t) i ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℤ) r; simp only [Int.cast_natCast] at this; exact this
  | L1 =>
    have := sL (la := 15) (mu := 1) (rho := 64) (by norm_num) (by norm_num) (N1 + 40) (M1 + 45) 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (col N1 X t) r
    push_cast at this; exact ⟨fun h => this h.le, this⟩
  | L2 =>
    have := sL (la := 15) (mu := 4) (rho := 256) (by norm_num) (by norm_num) (N1 + 48) (M1 + 45) 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (col N1 X t) r
    push_cast at this; exact ⟨fun h => this h.le, this⟩
  | L3 =>
    have := sL (la := 1) (mu := 15) (rho := 64) (by norm_num) (by norm_num) (N1 + 47) (M1 + 56) 8 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (col N1 X t) r
    push_cast at this; exact ⟨fun h => this h.le, this⟩

theorem c1_box (hA : ArithSys N1 M1 X C) {i : ι} {t r : ℕ} (h : (C i).F (col N1 X t) r ≤ 0) : col N1 X t < N1 ∧ r < M1 := by
  by_contra k
  have : (N1 : ℝ) ≤ col N1 X t ∨ (M1 : ℝ) ≤ (r : ℝ) := by
    by_cases a : (N1 : ℝ) ≤ col N1 X t
    · exact Or.inl a
    · right
      have : ¬ r < M1 := fun b => k ⟨not_le.1 a, b⟩
      exact_mod_cast not_lt.1 this
  exact absurd (hA.I1 i _ _ this) (not_lt.2 h)

theorem cols_small (hg : Good N1 X) {t : ℕ} (ht : t < nn N1 X) (h : col N1 X t ≤ N1) : col N1 X t ∈ Cols N1 X := by
  rcases col_mem hg ht with a | ⟨k, -, e⟩
  · exact Or.inl a
  · exact Or.inr ⟨k, by rw [e] at h; exact_mod_cast h, e⟩

/-- the holes are disjoint, and no rim cell is in a hole -/
theorem disj (hA : ArithSys N1 M1 X C) (c c' : Kap ι N1 M1 X) {t : ℕ} (ht : t < nn N1 X) (r : ℕ)
    (h : (cap N1 M1 X C c).F (col N1 X t) r < 0) (h' : (cap N1 M1 X C c').F (col N1 X t) r ≤ 0) : c = c' := by
  have hg : Good N1 X := hA.hX
  have hc := cell hg ht
  have mix : ∀ (i : ι) (d : {c : Ix0 // c.Ok N1 M1 X.card}), (C i).F (col N1 X t) r ≤ 0 → (cap0 N1 M1 X d.1).F (col N1 X t) r ≤ 0 → False := by
    intro i d a b
    obtain ⟨a1, a2⟩ := c1_box hA a
    have a3 := (lt_iff_xi (col N1 X t) N1).1 (by push_cast; exact a1)
    rcases non_out hc ((c0_signs hg d.2 ht r).2 b) with q | q <;> omega
  rcases c with i | d <;> rcases c' with j | d'
  · by_contra ne
    obtain ⟨a1, a2⟩ := c1_box hA h.le
    exact absurd (hA.I2 i j (fun e => ne (by rw [e])) _ (cols_small hg ht a1.le) r a2.le h) (not_lt.2 h')
  · exact (mix i d' h.le h').elim
  · exact (mix j d h' h.le).elim
  · have := sep0 hc ((c0_signs hg d.2 ht r).1 h) ((c0_signs hg d'.2 ht r).2 h')
    rw [Subtype.ext this]

/-! ## Numbers in ZMod -/

theorem vt {t : ℕ} (h : t < nn N1 X) : ((t : ZMod (nn N1 X))).val = t := ZMod.val_natCast_of_lt h

theorem vr {r : ℕ} (h : r < mm M1) : ((r : ZMod (mm M1))).val = r := ZMod.val_natCast_of_lt h

theorem cast_ne {n a b : ℕ} (ha : a < n) (hb : b < n) (h : a ≠ b) : (a : ZMod n) ≠ (b : ZMod n) := by
  intro e
  have := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  exact h this

theorem apart {n a b : ℕ} (ha : a + 1 < n) (hb : b + 1 < n) (h : a ≠ b ∧ a ≠ b + 1 ∧ b ≠ a + 1) : Apart (a : ZMod n) (b : ZMod n) := by
  refine ⟨cast_ne (by omega) (by omega) h.1, ?_, ?_⟩
  · have := cast_ne (by omega : a < n) hb h.2.1; push_cast at this; exact this
  · have := cast_ne (by omega : b < n) ha h.2.2; push_cast at this; exact this

theorem pred_cast {n a : ℕ} (h : 1 ≤ a) : (a : ZMod n) - 1 = ((a - 1 : ℕ) : ZMod n) := by rw [Nat.cast_sub h, Nat.cast_one]

theorem succ_cast {n a : ℕ} : (a : ZMod n) + 1 = ((a + 1 : ℕ) : ZMod n) := by push_cast; rfl

theorem rimN {c : Kap ι N1 M1 X} {t r : ℕ} (ht : t < nn N1 X) (hr : r < mm M1) :
    rim N1 M1 X C c (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) ↔ (cap N1 M1 X C c).F (col N1 X t) r = 0 := by
  unfold rim val; rw [vt ht, vr hr]

theorem rim_ok (hA : ArithSys N1 M1 X C) (c : Kap ι N1 M1 X) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) (h : rim N1 M1 X C c t r) : ok N1 M1 X C t r := by
  intro c'
  by_contra k
  have k := not_le.1 k
  have := disj hA c' c (ZMod.val_lt t) r.val k (le_of_eq h)
  rw [this] at k
  unfold rim at h
  linarith

/-- a cell outside the box of C1 and in no hole of C0 is valid -/
theorem ok_free (hA : ArithSys N1 M1 X C) {t r : ℕ} (ht : t < nn N1 X) (hr : r < mm M1) (h : N1 + X.card ≤ t ∨ M1 ≤ r)
    (k : ∀ c, ¬ Hol N1 M1 X.card t (xi (col N1 X t)) r c) : ok N1 M1 X C (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) := by
  have hg : Good N1 X := hA.hX
  intro c
  unfold val; rw [vt ht, vr hr]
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

theorem col_int (hg : Good N1 X) {a : ℕ} (h : N1 ≤ a) (h' : a ≤ N1 + 100) : col N1 X (a + X.card) = a := by
  have := col_big hg (a - N1) (by omega)
  rw [show N1 + X.card + (a - N1) = a + X.card by omega] at this
  rw [this, Nat.cast_sub h]; ring

/-- a cell in the columns N1 + q -/
theorem free_col (hg : Good N1 X) {q : ℕ} (hq : q ≤ 100) : N1 + q + X.card < nn N1 X ∧ xi (col N1 X (N1 + q + X.card)) = 2 * (N1 + q : ℤ) := by
  refine ⟨by simp only [nn]; omega, ?_⟩
  rw [col_int hg (by omega) (by omega)]
  have := xi_int (N1 + q : ℤ)
  push_cast at this ⊢; exact this

section free

variable {k q z : ℕ}

theorem free1 (hq : 96 ≤ q ∧ q ≤ 98) (hz : z < M1 ∨ M1 + 34 < z) (c : Ix0) : ¬ Non N1 M1 k ((N1 + q + k : ℕ) : ℤ) (2 * (N1 + q : ℤ)) z c := by
  intro h
  have p := non_pl (Or.inr ⟨by push_cast; omega, by push_cast; ring⟩) h
  cases c <;> simp only [Pl] at p <;> push_cast at p
  case rdom j s => have := PR_spec N1 M1 j; omega
  case rD j => have := PR_spec N1 M1 j; omega
  case rX j => have := PR_spec N1 M1 j; omega
  case cdom j s => have := PC_spec (N1 + k) M1 j; omega
  case cD j => have := PC_spec N1 M1 j; omega
  case cX j => have := PC_spec N1 M1 j; omega
  all_goals omega

theorem free2 (hz : M1 ≤ z ∧ z ≤ M1 + 36) (hq : (z % 2 = 0 ∧ (q = 0 ∨ q = 3 ∨ q = 4)) ∨ (z % 2 = 1 ∧ (q = 0 ∨ q = 1 ∨ q = 2))) (c : Ix0) :
    ¬ Hol N1 M1 k ((N1 + q + k : ℕ) : ℤ) (2 * (N1 + q : ℤ)) z c := by
  intro h
  have p := non_pl (Or.inr ⟨by push_cast; omega, by push_cast; ring⟩) (hol_non h)
  cases c <;> simp only [Pl] at p <;> push_cast at p
  case rdom j s =>
    have := PR_spec N1 M1 j; have := s.isLt; simp only [Hol, hD] at h; push_cast at h
    have e : z = j := by omega
    subst e; omega
  case rD j => have := PR_spec N1 M1 j; omega
  case rX j => have := PR_spec N1 M1 j; omega
  case cdom j s => have := PC_spec (N1 + k) M1 j; omega
  case cD j => have := PC_spec N1 M1 j; omega
  case cX j => have := PC_spec N1 M1 j; omega
  all_goals omega

theorem free3 {t : ℕ} {y : ℤ} (hc : Cl N1 k t y) (ht : t < N1 + k ∨ N1 + k + 34 < t) (hz : z = M1 + 35 ∨ z = M1 + 36 ∨ z = M1 + 100) (c : Ix0) :
    ¬ Hol N1 M1 k t y z c := by
  intro h
  have p := non_pl hc (hol_non h)
  unfold Cl at hc
  cases c <;> simp only [Pl] at p
  case rdom j s => have := PR_spec N1 M1 j; omega
  case rD j => have := PR_spec N1 M1 j; omega
  case rX j => have := PR_spec N1 M1 j; omega
  case cdom j s => have := PC_spec (N1 + k) M1 j; omega
  case cD j => have := PC_spec N1 M1 j; omega
  case cX j => have := PC_spec N1 M1 j; omega
  all_goals omega

theorem free4 {t : ℕ} {y : ℤ} (hc : Cl N1 k t y) (ht : N1 + k ≤ t ∧ t ≤ N1 + k + 34)
    (hq : (t % 2 = 0 ∧ (q = 0 ∨ q = 3 ∨ q = 4)) ∨ (t % 2 = 1 ∧ (q = 0 ∨ q = 1 ∨ q = 2))) (c : Ix0) :
    ¬ Hol N1 M1 k t y ((M1 + 60 + q : ℕ) : ℤ) c := by
  intro h
  have p := non_pl hc (hol_non h)
  unfold Cl at hc
  cases c <;> simp only [Pl] at p <;> push_cast at p
  case rdom j s => have := PR_spec N1 M1 j; omega
  case rD j => have := PR_spec N1 M1 j; omega
  case rX j => have := PR_spec N1 M1 j; omega
  case cdom j s =>
    have := PC_spec (N1 + k) M1 j; have := s.isLt; simp only [Hol, hC] at h; push_cast at h
    have e : t = j := by omega
    subst e; omega
  case cD j => have := PC_spec N1 M1 j; omega
  case cX j => have := PC_spec N1 M1 j; omega
  all_goals omega

end free

theorem pick3 {α : Type} {P : α → Prop} {u v w : α} (hu : P u) (hv : P v) (hw : P w) (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w) (a b : α) : ∃ t, P t ∧ t ≠ a ∧ t ≠ b := by
  by_contra h
  push Not at h
  by_cases ha : u = a
  · have e1 := h v hv (by rw [← ha]; exact h1.symm)
    have e2 := h w hw (by rw [← ha]; exact h2.symm)
    exact h3 (e1.trans e2.symm)
  · have e0 := h u hu ha
    by_cases hb : v = a
    · have e2 := h w hw (by rw [← hb]; exact h3.symm)
      exact h2 (e0.trans e2.symm)
    · exact h1 (e0.trans (h v hv hb).symm)

theorem ok1' (hA : ArithSys N1 M1 X C) {q z : ℕ} (hq : 96 ≤ q ∧ q ≤ 98) (hz : z < M1 ∨ M1 + 34 < z) (hz' : z < mm M1) :
    ok N1 M1 X C ((N1 + q + X.card : ℕ) : ZMod (nn N1 X)) (z : ZMod (mm M1)) := by
  obtain ⟨f1, f2⟩ := free_col (q := q) hA.hX (by omega)
  refine ok_free hA f1 hz' (Or.inl (by omega)) (fun c h => ?_)
  rw [f2] at h
  exact free1 hq hz c (hol_non h)

theorem ok2' (hA : ArithSys N1 M1 X C) {q z : ℕ} (hz : M1 ≤ z ∧ z ≤ M1 + 36) (hq : (z % 2 = 0 ∧ (q = 0 ∨ q = 3 ∨ q = 4)) ∨ (z % 2 = 1 ∧ (q = 0 ∨ q = 1 ∨ q = 2))) :
    ok N1 M1 X C ((N1 + q + X.card : ℕ) : ZMod (nn N1 X)) (z : ZMod (mm M1)) := by
  obtain ⟨f1, f2⟩ := free_col (q := q) hA.hX (by omega)
  refine ok_free hA f1 (by simp only [mm]; omega) (Or.inl (by omega)) (fun c h => ?_)
  rw [f2] at h
  exact free2 hz hq c h

theorem row_free (hA : ArithSys N1 M1 X C) (r : ZMod (mm M1)) (a b : ZMod (nn N1 X)) : ∃ t, ok N1 M1 X C t r ∧ t ≠ a ∧ t ≠ b := by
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

theorem col_free (hA : ArithSys N1 M1 X C) (t : ZMod (nn N1 X)) (a b : ZMod (mm M1)) : ∃ r, ok N1 M1 X C t r ∧ r ≠ a ∧ r ≠ b := by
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

/-- (H3) -/
theorem connected (hA : ArithSys N1 M1 X C) : Conn (ok N1 M1 X C) := by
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

theorem off (hA : ArithSys N1 M1 X C) (c : Kap ι N1 M1 X) : ∃ t r, ok N1 M1 X C t r ∧ ¬ rim N1 M1 X C c t r := by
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

/-! ## Three domino caps in each row and each column -/

theorem dom_row (hA : ArithSys N1 M1 X C) {z : ℕ} (s : Fin 3) (hd : (Ix0.rdom z s).Ok N1 M1 X.card) :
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

theorem dom_col (hA : ArithSys N1 M1 X C) {t : ℕ} (s : Fin 3) (hd : (Ix0.cdom t s).Ok N1 M1 X.card) :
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

/-- a number that is not n-1, n, n+1 modulo n is 1, .., n-2 -/
theorem middle {n : ℕ} [NeZero n] (hn : 1 ≤ n) (r : ZMod n) (h1 : r ≠ ((n - 1 : ℕ) : ZMod n)) (h2 : r ≠ ((n - 1 : ℕ) : ZMod n) + 1) : 1 ≤ r.val ∧ r.val + 2 ≤ n := by
  have hr := ZMod.val_lt r
  have e : ((r.val : ℕ) : ZMod n) = r := ZMod.natCast_zmod_val r
  constructor
  · by_contra k
    apply h2
    rw [succ_cast, Nat.sub_add_cancel hn, ZMod.natCast_self, ← e, show r.val = 0 by omega, Nat.cast_zero]
  · by_contra k
    apply h1
    rw [← e]; congr 1; omega

theorem three_row (hA : ArithSys N1 M1 X C) (r : ZMod (mm M1)) (h1 : 1 ≤ r.val) (h2 : r.val ≤ M1 + 99) : Three (ok N1 M1 X C) (rim N1 M1 X C) r := by
  have e : ((r.val : ℕ) : ZMod (mm M1)) = r := ZMod.natCast_zmod_val r
  have hP := PR_spec N1 M1 r.val
  rw [← e]
  refine ⟨_, _, _, _, _, _, dom_row hA 0 ⟨h1, h2⟩, dom_row hA 1 ⟨h1, h2⟩, dom_row hA 2 ⟨h1, h2⟩, ?_, ?_, ?_⟩ <;>
    exact apart (by simp only [nn, Fin.val_zero, Fin.val_one, Fin.val_two]; omega) (by simp only [nn, Fin.val_zero, Fin.val_one, Fin.val_two]; omega)
      (by simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega)

theorem three_col (hA : ArithSys N1 M1 X C) (t : ZMod (nn N1 X)) (h1 : 1 ≤ t.val) (h2 : t.val ≤ N1 + X.card + 99) :
    Three (fun r t => ok N1 M1 X C t r) (fun c r t => rim N1 M1 X C c t r) t := by
  have e : ((t.val : ℕ) : ZMod (nn N1 X)) = t := ZMod.natCast_zmod_val t
  have hP := PC_spec (N1 + X.card) M1 t.val
  rw [← e]
  refine ⟨_, _, _, _, _, _, dom_col hA 0 ⟨h1, h2⟩, dom_col hA 1 ⟨h1, h2⟩, dom_col hA 2 ⟨h1, h2⟩, ?_, ?_, ?_⟩ <;>
    exact apart (by simp only [mm, Fin.val_zero, Fin.val_one, Fin.val_two]; omega) (by simp only [mm, Fin.val_zero, Fin.val_one, Fin.val_two]; omega)
      (by simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega)

/-! ## (H0): a cap is known from its rim -/

theorem kerG {w : Ell} (hm : w.mu ≠ 0) {e : Fin 5 → ℝ} {x1 x2 x3 z1 z3 z4 : ℝ} (hx : x1 ≠ x2) (hz : z3 ≠ z4) (sx : x1 + x2 = 2 * w.c) (sz : z3 + z4 = 2 * w.d)
    (ne : (x1 - w.c) ^ 2 ≠ (x3 - w.c) ^ 2) (f1 : w.F x1 z1 = 0) (f3 : w.F x3 z3 = 0)
    (e1 : e 0 + e 1 * x1 + e 2 * x1 ^ 2 + e 3 * z1 + e 4 * z1 ^ 2 = 0) (e2 : e 0 + e 1 * x2 + e 2 * x2 ^ 2 + e 3 * z1 + e 4 * z1 ^ 2 = 0)
    (e3 : e 0 + e 1 * x3 + e 2 * x3 ^ 2 + e 3 * z3 + e 4 * z3 ^ 2 = 0) (e4 : e 0 + e 1 * x3 + e 2 * x3 ^ 2 + e 3 * z4 + e 4 * z4 ^ 2 = 0) : ∃ k : ℝ, e = k • w.vec := by
  have a1 : e 1 = -2 * w.c * e 2 := by
    have : (x1 - x2) * (e 1 + 2 * w.c * e 2) = 0 := by rw [← sx]; linear_combination e1 - e2
    linear_combination (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hx)
  have a3 : e 3 = -2 * w.d * e 4 := by
    have : (z3 - z4) * (e 3 + 2 * w.d * e 4) = 0 := by rw [← sz]; linear_combination e3 - e4
    linear_combination (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hz)
  simp only [Ell.F] at f1 f3
  have a2 : e 2 * w.mu = w.la * e 4 := by
    have : ((x1 - w.c) ^ 2 - (x3 - w.c) ^ 2) * (e 2 * w.mu - w.la * e 4) = 0 := by
      rw [a1, a3] at e1 e3; linear_combination w.mu * (e1 - e3) - e 4 * (f1 - f3)
    linear_combination (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ne)
  have b2 : e 2 = e 4 / w.mu * w.la := by field_simp; linear_combination a2
  have b4 : e 4 = e 4 / w.mu * w.mu := by field_simp
  have b0 : e 0 = e 4 / w.mu * (w.la * w.c ^ 2 + w.mu * w.d ^ 2 - w.rho) := by
    rw [a1, a3] at e1
    field_simp
    linear_combination w.mu * e1 - e 4 * f1 - (x1 - w.c) ^ 2 * a2 + w.c ^ 2 * a2
  refine ⟨e 4 / w.mu, ?_⟩
  ext i
  fin_cases i
  · exact b0
  · show e 1 = e 4 / w.mu * (-2 * w.la * w.c)
    rw [a1]; linear_combination (-2 * w.c) * b2
  · exact b2
  · show e 3 = e 4 / w.mu * (-2 * w.mu * w.d)
    rw [a3]; linear_combination (-2 * w.d) * b4
  · exact b4

theorem kernel (hA : ArithSys N1 M1 X C) (c : Kap ι N1 M1 X) (e : Fin 5 → ℝ) (h : ∀ t r, rim N1 M1 X C c t r → TT N1 M1 X t r e = 0) :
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
  · obtain ⟨k, hk⟩ := hA.I3 i e (fun x hx z hz hF => H x (by rcases hx with a | ⟨a, a1, a2⟩
                                                             · exact Or.inl a
                                                             · exact Or.inr ⟨a, by omega, a2⟩) z (by simp only [mm]; omega) hF)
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

/-! ## The theorem -/

/-- All facts of `Layout` hold for each arithmetic system. -/
theorem layout (hA : ArithSys N1 M1 X C) : Layout N1 M1 X C where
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

end PT4.Arith
