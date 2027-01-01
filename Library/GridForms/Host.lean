/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridForms.HostCaps
public import Library.NumberFields.Exist

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 10.3 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

Objects. N1, M1 >= 1 are integers, Y is a finite set of real numbers in (0, N1) that are not integers, and C1 is a finite set of caps (the hypothesis Dat). A cap is a function w(x, z) = la (x - c)^2 + mu (z - d)^2 - rho with la, mu, rho > 0. The columns are the numbers 0, ..., N1 + 100 and the elements of Y in increasing order; col t is the column with the number t, there are nn = N1 + |Y| + 101 of them, and the column N1 + q has the number N1 + |Y| + q. The rows are 0, ..., M1 + 100, so there are mm = M1 + 101 rows. The hole of a cap consists of the cells where it is negative, the rim of the cells where it is 0. A cell is open (OpenC) if it is in no hole. The set C0 is the set of the paper: the row services, the column services and three level caps. By `mem_C0` its elements are the caps capP c, where the name c is in a finite list with the ranges Ok. (A1) says that w(x, z) > 0 for w in C1 and all real x, z with x >= N1 or z >= M1.

three_le. A set of natural numbers below n is finite, and a set with three different elements has at least three elements.

(a), rigid. By the criterion (8.2) (`rigid_crit`) a cap is rigid if its rim contains four cells {x, x'} x {z, z'} with x, x' different and z, z' different, and one more cell that is not in the columns x, x' or not in the rows z, z'. The theorem `capP_rigid` names these five cells for each cap; the formulas give the values.
The cap D(i, j) = (x - i)(x - i - 1)/2 + (z - j)^2 - 1: the columns i, i + 1, the rows j - 1, j + 1, and the cell (i - 1, j).
D'(i, j) = (x - i)^2 - 1 + (z - j)(z - j - 1)/2: the columns i - 1, i + 1, the rows j, j + 1, and the cell (i, j - 1).
X(i, j) = ((x - i)^2 - 1)/3 + (z - j)^2 - 1: the columns i - 1, i + 1, the rows j - 1, j + 1, and the cell (i - 2, j). X'(i, j): the same with (i, j - 2).
The cap D'_x(j) in a column x with the neighbours x- < x < x+: the columns x-, x+, the rows j, j + 1, and the cell (x, j - 1).
L1 = 15 (x - i)^2 + (z - j)^2 - 64 with (i, j) = (N1 + 40, M1 + 45): the columns i - 1, i + 1, the rows j - 7, j + 7, and the cell (i, j - 8).
L2 = 15 (x - i)^2 + 4 (z - j)^2 - 256 with (N1 + 48, M1 + 45): the columns i - 2, i + 2, the rows j - 7, j + 7, and the cell (i, j - 8).
L3 = (x - i)^2 + 15 (z - j)^2 - 64 with (N1 + 47, M1 + 56): the columns i - 7, i + 7, the rows j - 1, j + 1, and the cell (i - 8, j).

(a), holes. The centre cell of each cap is in its hole (`capP_hole`). The signs of the caps at the cells are given by `signsP`: the hole cells and rim cells of each cap are in an explicit short list or, for the level caps, in a box. A comparison of these lists for each pair of names shows (`sepP`): if a cell is in the hole of the cap c and in the hole or the rim of c', then c = c'. The comparison uses the places of the services: the row service of the row j is in the columns p to p + 34 with p = N1 + 60 for M1 + 57 <= j <= M1 + 97 and p = N1 for the other j, the column services are in the rows q to q + 34 with q = M1 + 60 for N1 - 3 <= x <= N1 + 37 and q = M1 for the other x, and in each service the positions depend on the number of the row or column modulo 2, 3 and 4. So the holes of C0 are disjoint and no rim cell of a cap in C0 is in a hole of C0. By `outP` all hole cells and rim cells of C0 have x >= N1 or z >= M1, where the caps of C1 are positive by (A1). So they are in no hole of C1. This gives the disjoint holes, and all rim cells of C0 are open (`open_rim`). By `edgeP` no hole cell of C0 is in the first or the last column or row.

(b), (G4). The last column x = N1 + 100 has no hole cells: none of C0 by `edgeP` and none of C1 by (A1). So its cells are open (`open_last`). An open cell (t, r) is joined to the open cell (last, r) in its row, this is joined to (last, r') in the last column, and this to each open cell (t', r') in the row r'. So the graph of the open cells is connected.

(b), (G2). Three open cells are named for each row and each column; `open_free` says that a cell with x >= N1 or z >= M1 that is in no hole of C0 is open.
Row r outside M1, ..., M1 + 34: the columns N1 + 96, N1 + 97, N1 + 98 (`free1`). Row r in M1, ..., M1 + 34: the columns N1 + 0, N1 + 3, N1 + 4 if r is even and N1 + 0, N1 + 1, N1 + 2 if r is odd (`free2`); here only the first three caps of the row service count, and their hole columns in the row r are N1 + {1, 2, 5, 6, 9, 10} or N1 + {3, 4, 7, 8, 11, 12}; a cap D(i, j) has no hole cells in the rows j - 1 and j + 1.
Column with the number t outside N1 + |Y|, ..., N1 + |Y| + 34: the rows M1 + 35, M1 + 36, M1 + 100 (`free3`). Column with the number t in this range: the rows M1 + 60 + {0, 3, 4} if t is even and M1 + 60 + {0, 1, 2} if t is odd (`free4`).

(b), (G3). For a row r with 1 <= r <= mm - 2 take the three caps D(i, r) of its service, i = p + 1 + 4 s + 2 (r mod 2) for s = 0, 1, 2. The four cells (i, r - 1), (i, r + 1), (i + 1, r - 1), (i + 1, r + 1) are in the rim and so they are open. The three numbers i differ by at least 4, and all are smaller than the number of columns minus 1, so no two of them are equal or neighbours modulo nn. For a column with the number t, 1 <= t <= nn - 2, take the three caps D'_x(j), j = q + 1 + 4 s + 2 (t mod 2), and the cells (t - 1, j), (t - 1, j + 1), (t + 1, j), (t + 1, j + 1).

(b), (G1). Let C1 satisfy (A2). The holes in C0 are not empty by (a), and those in C1 by (A2). Two different caps of C0 and C1 have disjoint holes by (a) or by (A2). A rim cell of a cap in C0 is open by (a). A rim cell of a cap w in C1 is in no hole of C1 by (A2), and in no hole of C0, since w is positive at the hole cells of C0 by (A1).

=== STATEMENTS
* three_le : Let S be a set of natural numbers that are all smaller than some n, and let a, b, c be three pairwise different elements of S. Then S has at least 3 elements.
  Reader verdict: FAITHFUL
* g4 : Let N1, M1, Y, C1 satisfy Dat (N1 >= 1, M1 >= 1, each y in Y satisfies 0 < y < N1 and is not an integer, C1 is a finite set of caps) and (A1) (each w in C1 is positive at all real (x, z) with x >= N1 or z >= M1). Then C0 together with C1 satisfies (G4) on the nn columns and mm rows: any two open cells are connected by a chain of open cells in which two consecutive cells are in one row or in one column.
  Reader verdict: FAITHFUL
* g2 : Let N1, M1, Y, C1 satisfy Dat and (A1), as in g4. Then C0 together with C1 satisfies (G2): each of the mm rows has at least three open cells, and each of the nn columns has at least three open cells.
  Reader verdict: FAITHFUL
* lemma_10_3 : Let N1, M1, Y, C1 satisfy Dat and (A1), as in g4; (A2) is a hypothesis of the last part only. The columns are 0, ..., N1 + 100 and the elements of Y, the rows are 0, ..., M1 + 100. Then: C0 is finite, and each w in C0 is a cap and is rigid (each function e0 + e1 x + e2 x^2 + e3 z + e4 z^2 that is 0 at all rim cells of w is a multiple of w); each w in C0 has a hole cell; for w in C0 and w' in C0 or C1 with w not equal to w', no cell is in both holes; each rim cell of each w in C0 is open for C0 together with C1; each hole cell and each rim cell of each w in C0 is in a column x >= N1 or in a row z >= M1; no hole cell of a cap in C0 is in the first or last column or in the first or last row; C0 together with C1 satisfies (G2), (G3) and (G4); and if C1 satisfies (A2) on these cells (holes not empty, holes of different caps disjoint, no rim cell of a cap in C1 in a hole of a cap in C1), then C0 together with C1 satisfies (G1).
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open PT4.Arith

namespace PT4.PapForm

/-- the conditions of Definition 10.1 on N1, M1, Y and on the finite set C1 of caps, without (A1) to (A4) -/
structure Dat (N1 M1 : ℕ) (Y : Finset ℝ) (C1 : Set Ell) : Prop where
  n1 : 1 ≤ N1
  m1 : 1 ≤ M1
  y : ∀ y ∈ Y, 0 < y ∧ y < N1 ∧ ∀ k : ℤ, y ≠ k
  fin : C1.Finite
  cap : ∀ w ∈ C1, IsCap w

/-- (A1) -/
def A1 (N1 M1 : ℕ) (C1 : Set Ell) : Prop := ∀ w ∈ C1, ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1 : ℝ) ≤ z → 0 < w.F x z

/-- (A2): on the cells of the system -/
def A2 (n m : ℕ) (x z : ℕ → ℝ) (C1 : Set Ell) : Prop := (∀ w ∈ C1, ∃ t r, t < n ∧ r < m ∧ w.F (x t) (z r) < 0) ∧
  (∀ w ∈ C1, ∀ w' ∈ C1, w ≠ w' → ∀ t r, t < n → r < m → ¬ (w.F (x t) (z r) < 0 ∧ w'.F (x t) (z r) < 0)) ∧
  ∀ w ∈ C1, ∀ w' ∈ C1, ∀ t r, t < n → r < m → ¬ (w.F (x t) (z r) = 0 ∧ w'.F (x t) (z r) < 0)

/-- the rows 0, 1, 2, .. -/
def row (r : ℕ) : ℝ := r

theorem three_le {S : Set ℕ} {n : ℕ} (hS : ∀ s ∈ S, s < n) {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : 3 ≤ S.ncard := by
  have f : S.Finite := (Set.finite_lt_nat n).subset hS
  have e : ({a, b, c} : Set ℕ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h1, h2]), Set.ncard_insert_of_notMem (by simpa using h3), Set.ncard_singleton]
  rw [← e]
  exact Set.ncard_le_ncard (by rintro s (rfl | rfl | rfl) <;> assumption) f

section

variable {N1 M1 : ℕ} {Y : Finset ℝ} {C1 : Set Ell}

theorem ex_col (hg : PT4.Arith.Good N1 Y) (i : ℕ) (hi : i ≤ N1 + 100) : ∃ t, t < nn N1 Y ∧ col N1 Y t = (i : ℝ) := col_surj hg (Or.inr ⟨i, hi, rfl⟩)

/-- criterion (8.2) at integer columns -/
theorem rigidN (hg : PT4.Arith.Good N1 Y) {w : Ell} (hw : IsCap w) (a a' b r r' s : ℕ) (ha : a ≤ N1 + 100) (ha' : a' ≤ N1 + 100) (hb : b ≤ N1 + 100) (hr : r < mm M1) (hr' : r' < mm M1) (hs : s < mm M1)
    (n1 : a ≠ a') (n2 : r ≠ r') (h1 : w.F a r = 0) (h2 : w.F a r' = 0) (h3 : w.F a' r = 0) (h4 : w.F a' r' = 0) (h5 : w.F b s = 0) (o : (b ≠ a ∧ b ≠ a') ∨ (s ≠ r ∧ s ≠ r')) :
    Rigid (nn N1 Y) (mm M1) (col N1 Y) row w := by
  obtain ⟨t, ht, e⟩ := ex_col hg a ha
  obtain ⟨t', ht', e'⟩ := ex_col hg a' ha'
  obtain ⟨u, hu, eu⟩ := ex_col hg b hb
  refine rigid_crit hw ht ht' hr hr' hu hs ?_ ?_ (by rw [e]; exact h1) (by rw [e]; exact h2) (by rw [e']; exact h3) (by rw [e']; exact h4) (by rw [eu]; exact h5) ?_
  · rw [e, e']; exact_mod_cast n1
  · show (r : ℝ) ≠ r'; exact_mod_cast n2
  · rw [e, e', eu]
    rcases o with ⟨o1, o2⟩ | ⟨o1, o2⟩
    · left; exact ⟨by exact_mod_cast o1, by exact_mod_cast o2⟩
    · right; exact ⟨show (s : ℝ) ≠ r by exact_mod_cast o1, show (s : ℝ) ≠ r' by exact_mod_cast o2⟩

theorem nb_col (hg : PT4.Arith.Good N1 Y) {t : ℕ} (h1 : 1 ≤ t) (h2 : t + 1 < nn N1 Y) : col N1 Y (t - 1) < col N1 Y t ∧ col N1 Y t < col N1 Y (t + 1) :=
  ⟨col_mono hg (by omega) (by omega), col_mono hg (by omega) h2⟩

theorem capP_cap (hg : PT4.Arith.Good N1 Y) {c : Ix0} (o : c.Ok N1 M1 Y.card) : IsCap (capP N1 M1 Y c) := by
  cases c with
  | cdom u s =>
    obtain ⟨a, b⟩ := nb_col hg o.1 (by have := o.2; simp only [nn]; omega)
    have p : 0 < (col N1 Y u - col N1 Y (u - 1)) * (col N1 Y (u + 1) - col N1 Y u) := mul_pos (by linarith) (by linarith)
    refine ⟨one_div_pos.2 p, by simp only [capP, Dcol, eC]; norm_num, ?_⟩
    show 0 < (col N1 Y (u + 1) - col N1 Y (u - 1)) ^ 2 / (4 * _) + 1 / 8
    positivity
  | _ => simp only [IsCap, capP, cap0, eD, eD', eX, eX']; norm_num

/-- a cell of the hole -/
theorem capP_hole (hg : PT4.Arith.Good N1 Y) {c : Ix0} (o : c.Ok N1 M1 Y.card) : ∃ t r : ℕ, t < nn N1 Y ∧ r < mm M1 ∧ (capP N1 M1 Y c).F (col N1 Y t) (row r) < 0 := by
  cases c with
  | cdom u s =>
    have o1 := o.1; have o2 := o.2; have := s.isLt
    obtain ⟨a, b⟩ := nb_col hg o1 (by simp only [nn]; omega)
    refine ⟨u, qx N1 M1 (col N1 Y u) + (1 + 4 * (s : ℕ) + 2 * (u % 2)), by simp only [nn]; omega, ?_, ?_⟩
    · unfold qx; split_ifs <;> simp only [mm] <;> omega
    · simp only [capP, Dcol, row]
      rw [eC_F a b]
      have a' : col N1 Y u - col N1 Y (u - 1) ≠ 0 := by linarith
      have b' : col N1 Y (u + 1) - col N1 Y u ≠ 0 := by linarith
      have : (col N1 Y u - col N1 Y (u - 1)) * (col N1 Y u - col N1 Y (u + 1)) / ((col N1 Y u - col N1 Y (u - 1)) * (col N1 Y (u + 1) - col N1 Y u)) = -1 := by
        field_simp; ring
      rw [this]; norm_num
  | rdom j s =>
    have o1 := o.1; have o2 := o.2; have := s.isLt; have := PR_spec N1 M1 j
    obtain ⟨t, ht, e⟩ := ex_col hg (PR N1 M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2)) (by omega)
    exact ⟨t, j, ht, by simp only [mm]; omega, by rw [e]; simp only [capP, cap0, eD, Ell.F, row]; ring_nf; norm_num⟩
  | rD j =>
    have o1 := o.1; have o2 := o.2; have := PR_spec N1 M1 j
    obtain ⟨t, ht, e⟩ := ex_col hg (PR N1 M1 j + 15 + 3 * (j % 3)) (by omega)
    exact ⟨t, j, ht, by simp only [mm]; omega, by rw [e]; simp only [capP, cap0, eD', Ell.F, row]; ring_nf; norm_num⟩
  | rX j =>
    have o1 := o.1; have o2 := o.2; have := PR_spec N1 M1 j
    obtain ⟨t, ht, e⟩ := ex_col hg (PR N1 M1 j + 24 + 3 * (j % 4)) (by omega)
    exact ⟨t, j, ht, by simp only [mm]; omega, by rw [e]; simp only [capP, cap0, eX', Ell.F, row]; ring_nf; norm_num⟩
  | cD i =>
    have o1 := o.1; have o2 := o.2; have := PC_spec N1 M1 i
    obtain ⟨t, ht, e⟩ := ex_col hg i (by omega)
    exact ⟨t, PC N1 M1 i + 15 + 3 * (i % 3), ht, by simp only [mm]; omega, by rw [e]; simp only [capP, cap0, eD, Ell.F, row]; ring_nf; norm_num⟩
  | cX i =>
    have o1 := o.1; have o2 := o.2; have := PC_spec N1 M1 i
    obtain ⟨t, ht, e⟩ := ex_col hg i (by omega)
    exact ⟨t, PC N1 M1 i + 24 + 3 * (i % 4), ht, by simp only [mm]; omega, by rw [e]; simp only [capP, cap0, eX, Ell.F, row]; ring_nf; norm_num⟩
  | L1 =>
    obtain ⟨t, ht, e⟩ := ex_col hg (N1 + 40) (by omega)
    exact ⟨t, M1 + 45, ht, by simp only [mm]; omega, by rw [e]; simp only [capP, cap0, Ell.F, row]; push_cast; ring_nf; norm_num⟩
  | L2 =>
    obtain ⟨t, ht, e⟩ := ex_col hg (N1 + 48) (by omega)
    exact ⟨t, M1 + 45, ht, by simp only [mm]; omega, by rw [e]; simp only [capP, cap0, Ell.F, row]; push_cast; ring_nf; norm_num⟩
  | L3 =>
    obtain ⟨t, ht, e⟩ := ex_col hg (N1 + 47) (by omega)
    exact ⟨t, M1 + 56, ht, by simp only [mm]; omega, by rw [e]; simp only [capP, cap0, Ell.F, row]; push_cast; ring_nf; norm_num⟩

theorem capP_rigid (hg : PT4.Arith.Good N1 Y) {c : Ix0} (o : c.Ok N1 M1 Y.card) : Rigid (nn N1 Y) (mm M1) (col N1 Y) row (capP N1 M1 Y c) := by
  have hw := capP_cap hg o
  cases c with
  | cdom u s =>
    have o1 := o.1; have o2 := o.2; have := s.isLt
    have hu : u + 1 < nn N1 Y := by simp only [nn]; omega
    obtain ⟨a, b⟩ := nb_col hg o1 hu
    obtain ⟨j, hj⟩ : ∃ j, j = qx N1 M1 (col N1 Y u) + (1 + 4 * (s : ℕ) + 2 * (u % 2)) := ⟨_, rfl⟩
    have hj1 : 1 ≤ j ∧ j + 1 < mm M1 := by rw [hj]; unfold qx; split_ifs <;> simp only [mm] <;> omega
    have E : ∀ x z, (capP N1 M1 Y (.cdom u s)).F x z = (x - col N1 Y (u - 1)) * (x - col N1 Y (u + 1)) / ((col N1 Y u - col N1 Y (u - 1)) * (col N1 Y (u + 1) - col N1 Y u)) + (z - j) * (z - j - 1) / 2 := fun x z => by
      show (eC (col N1 Y (u - 1)) (col N1 Y u) (col N1 Y (u + 1)) ((qx N1 M1 (col N1 Y u) + (1 + 4 * (s : ℕ) + 2 * (u % 2)) : ℕ) : ℝ)).F x z = _
      rw [← hj]; exact eC_F a b x j z
    have a' : col N1 Y u - col N1 Y (u - 1) ≠ 0 := by linarith
    have b' : col N1 Y (u + 1) - col N1 Y u ≠ 0 := by linarith
    refine rigid_crit hw (t := u - 1) (t' := u + 1) (r := j) (r' := j + 1) (a := u) (b := j - 1) (by omega) hu (by omega) hj1.2 (by omega) (by omega) (by linarith) (by simp [row]) ?_ ?_ ?_ ?_ ?_ (.inl ⟨by linarith, by linarith⟩)
    · rw [E]; simp [row]
    · rw [E]; simp [row]
    · rw [E]; simp [row]
    · rw [E]; simp [row]
    · rw [E]
      simp only [row]; rw [Nat.cast_sub hj1.1]; field_simp; push_cast; ring
  | rdom j s =>
    have o1 := o.1; have o2 := o.2; have := s.isLt; have := PR_spec N1 M1 j
    obtain ⟨i, hi⟩ : ∃ i, i = PR N1 M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) := ⟨_, rfl⟩
    have E : ∀ x z, (capP N1 M1 Y (.rdom j s)).F x z = (x - i) * (x - i - 1) / 2 + (z - j) ^ 2 - 1 := fun x z => by show (eD ((PR N1 M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) : ℕ) : ℝ) (j : ℝ)).F x z = _; rw [← hi]; exact (formulas _ _ x z).1
    refine rigidN hg hw i (i + 1) (i - 1) (j - 1) (j + 1) j (by omega) (by omega) (by omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ (by omega) <;>
      rw [E] <;> (try rw [Nat.cast_sub o1]) <;> (try rw [Nat.cast_sub (show 1 ≤ i by omega)]) <;> push_cast <;> ring
  | rD j =>
    have o1 := o.1; have o2 := o.2; have := PR_spec N1 M1 j
    obtain ⟨i, hi⟩ : ∃ i, i = PR N1 M1 j + 15 + 3 * (j % 3) := ⟨_, rfl⟩
    have E : ∀ x z, (capP N1 M1 Y (.rD j)).F x z = (x - i) ^ 2 - 1 + (z - j) * (z - j - 1) / 2 := fun x z => by show (eD' ((PR N1 M1 j + 15 + 3 * (j % 3) : ℕ) : ℝ) (j : ℝ)).F x z = _; rw [← hi]; exact (formulas _ _ x z).2.1
    refine rigidN hg hw (i - 1) (i + 1) i j (j + 1) (j - 1) (by omega) (by omega) (by omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ (by omega) <;>
      rw [E] <;> (try rw [Nat.cast_sub o1]) <;> (try rw [Nat.cast_sub (show 1 ≤ i by omega)]) <;> push_cast <;> ring
  | rX j =>
    have o1 := o.1; have o2 := o.2; have := PR_spec N1 M1 j
    obtain ⟨i, hi⟩ : ∃ i, i = PR N1 M1 j + 24 + 3 * (j % 4) := ⟨_, rfl⟩
    have E : ∀ x z, (capP N1 M1 Y (.rX j)).F x z = (x - i) ^ 2 - 1 + ((z - j) ^ 2 - 1) / 3 := fun x z => by show (eX' ((PR N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℝ) (j : ℝ)).F x z = _; rw [← hi]; exact (formulas _ _ x z).2.2.2
    refine rigidN hg hw (i - 1) (i + 1) i (j - 1) (j + 1) (j - 2) (by omega) (by omega) (by omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ (by omega) <;>
      rw [E] <;> (try rw [Nat.cast_sub (show 1 ≤ j by omega)]) <;> (try rw [Nat.cast_sub o1]) <;> (try rw [Nat.cast_sub (show 1 ≤ i by omega)]) <;> push_cast <;> ring
  | cD i =>
    have o1 := o.1; have o2 := o.2; have := PC_spec N1 M1 i
    obtain ⟨j, hj⟩ : ∃ j, j = PC N1 M1 i + 15 + 3 * (i % 3) := ⟨_, rfl⟩
    have E : ∀ x z, (capP N1 M1 Y (.cD i)).F x z = (x - i) * (x - i - 1) / 2 + (z - j) ^ 2 - 1 := fun x z => by show (eD (i : ℝ) ((PC N1 M1 i + 15 + 3 * (i % 3) : ℕ) : ℝ)).F x z = _; rw [← hj]; exact (formulas _ _ x z).1
    refine rigidN hg hw i (i + 1) (i - 1) (j - 1) (j + 1) j (by omega) (by omega) (by omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ (by omega) <;>
      rw [E] <;> (try rw [Nat.cast_sub (show 1 ≤ j by omega)]) <;> (try rw [Nat.cast_sub (show 1 ≤ i by omega)]) <;> push_cast <;> ring
  | cX i =>
    have o1 := o.1; have o2 := o.2; have := PC_spec N1 M1 i
    obtain ⟨j, hj⟩ : ∃ j, j = PC N1 M1 i + 24 + 3 * (i % 4) := ⟨_, rfl⟩
    have E : ∀ x z, (capP N1 M1 Y (.cX i)).F x z = ((x - i) ^ 2 - 1) / 3 + (z - j) ^ 2 - 1 := fun x z => by show (eX (i : ℝ) ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℝ)).F x z = _; rw [← hj]; exact (formulas _ _ x z).2.2.1
    refine rigidN hg hw (i - 1) (i + 1) (i - 2) (j - 1) (j + 1) j (by omega) (by omega) (by omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ (by omega) <;>
      rw [E] <;> (try rw [Nat.cast_sub (show 1 ≤ j by omega)]) <;> (try rw [Nat.cast_sub (show 1 ≤ i by omega)]) <;> (try rw [Nat.cast_sub (show 2 ≤ i by omega)]) <;> push_cast <;> ring
  | L1 =>
    refine rigidN hg hw (N1 + 39) (N1 + 41) (N1 + 40) (M1 + 38) (M1 + 52) (M1 + 37) (by omega) (by omega) (by omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ (by omega) <;>
      simp only [capP, cap0, Ell.F] <;> push_cast <;> ring
  | L2 =>
    refine rigidN hg hw (N1 + 46) (N1 + 50) (N1 + 48) (M1 + 38) (M1 + 52) (M1 + 37) (by omega) (by omega) (by omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ (by omega) <;>
      simp only [capP, cap0, Ell.F] <;> push_cast <;> ring
  | L3 =>
    refine rigidN hg hw (N1 + 40) (N1 + 54) (N1 + 39) (M1 + 55) (M1 + 57) (M1 + 56) (by omega) (by omega) (by omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ (by omega) <;>
      simp only [capP, cap0, Ell.F] <;> push_cast <;> ring

/-- all caps C = C0 + C1 -/
abbrev CC (N1 M1 : ℕ) (Y : Finset ℝ) (C1 : Set Ell) : Set Ell := C0 N1 M1 Y ∪ C1

/-- hole and rim cells of C0 are at x >= N1 or z >= M1 -/
theorem capP_out (hg : PT4.Arith.Good N1 Y) (h1 : 1 ≤ N1) {c : Ix0} (o : c.Ok N1 M1 Y.card) {t r : ℕ} (ht : t < nn N1 Y) (h : (capP N1 M1 Y c).F (col N1 Y t) (row r) ≤ 0) :
    (N1 : ℝ) ≤ col N1 Y t ∨ (M1 : ℝ) ≤ row r := by
  rcases outP (qs hg h1) (cell hg ht) o ((signsP hg o ht r).2 h) with a | a
  · left
    by_contra k
    have := (lt_iff_xi (col N1 Y t) N1).1 (by push_cast; exact not_le.1 k)
    omega
  · right; show (M1 : ℝ) ≤ (r : ℝ); exact_mod_cast a

theorem capP_sep (hg : PT4.Arith.Good N1 Y) (h1 : 1 ≤ N1) {c c' : Ix0} (o : c.Ok N1 M1 Y.card) (o' : c'.Ok N1 M1 Y.card) {t r : ℕ} (ht : t < nn N1 Y)
    (h : (capP N1 M1 Y c).F (col N1 Y t) (row r) < 0) (h' : (capP N1 M1 Y c').F (col N1 Y t) (row r) ≤ 0) : c = c' :=
  sepP (qs hg h1) (cell hg ht) o o' ((signsP hg o ht r).1 h) ((signsP hg o' ht r).2 h')

theorem open_free (hD : Dat N1 M1 Y C1) (hA : A1 N1 M1 C1) {t r : ℕ} (ht : t < nn N1 Y) (h : N1 + Y.card ≤ t ∨ M1 ≤ r)
    (k : ∀ c : Ix0, c.Ok N1 M1 Y.card → ¬ HolP N1 M1 Y.card (fun u => qx N1 M1 (col N1 Y u)) t (xi (col N1 Y t)) r c) : OpenC (col N1 Y) row (CC N1 M1 Y C1) t r := by
  have hg : PT4.Arith.Good N1 Y := hD.y
  rintro w (hw | hw) a
  · obtain ⟨c, o, rfl⟩ := (mem_C0 hg hD.n1 w).1 hw
    exact k c o ((signsP hg o ht r).1 a)
  · refine absurd (hA w hw _ _ ?_) (not_lt.2 a.le)
    rcases h with h | h
    · left
      rcases col_cases hg ht with b | b
      · omega
      · rw [b.2.2]
        have : ((N1 + Y.card : ℕ) : ℝ) ≤ t := by exact_mod_cast h
        push_cast at this; linarith
    · right; show (M1 : ℝ) ≤ (r : ℝ); exact_mod_cast h

/-- rim cells of C0 are open -/
theorem open_rim (hD : Dat N1 M1 Y C1) (hA : A1 N1 M1 C1) {c : Ix0} (o : c.Ok N1 M1 Y.card) {t r : ℕ} (ht : t < nn N1 Y) (h : (capP N1 M1 Y c).F (col N1 Y t) (row r) = 0) :
    OpenC (col N1 Y) row (CC N1 M1 Y C1) t r := by
  have hg : PT4.Arith.Good N1 Y := hD.y
  rintro w (hw | hw) a
  · obtain ⟨c', o', rfl⟩ := (mem_C0 hg hD.n1 w).1 hw
    rw [capP_sep hg hD.n1 o' o ht a h.le] at a
    exact absurd h a.ne
  · exact absurd (hA w hw _ _ (capP_out hg hD.n1 o ht h.le)) (not_lt.2 a.le)

/-- the last column is open -/
theorem open_last (hD : Dat N1 M1 Y C1) (hA : A1 N1 M1 C1) (r : ℕ) : OpenC (col N1 Y) row (CC N1 M1 Y C1) (nn N1 Y - 1) r := by
  have hg : PT4.Arith.Good N1 Y := hD.y
  have ht : nn N1 Y - 1 < nn N1 Y := by simp only [nn]; omega
  refine open_free hD hA ht (.inl (by simp only [nn]; omega)) fun c o h => ?_
  refine (edgeP hD.n1 (cell hg ht) (fun h0 => ?_) (qs hg hD.n1) o h).2.1 (by simp only [nn]; push_cast; omega)
  exfalso; simp only [nn] at h0; omega

theorem g4 (hD : Dat N1 M1 Y C1) (hA : A1 N1 M1 C1) : G4 (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C1) := by
  intro p q hp hq
  have ht : nn N1 Y - 1 < nn N1 Y := by simp only [nn]; omega
  have a : Join (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C1) p (nn N1 Y - 1, p.2) := ⟨hp, ⟨ht, hp.2.1, open_last hD hA _⟩, .inr rfl⟩
  have b : Join (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C1) (nn N1 Y - 1, p.2) (nn N1 Y - 1, q.2) :=
    ⟨⟨ht, hp.2.1, open_last hD hA _⟩, ⟨ht, hq.2.1, open_last hD hA _⟩, .inl rfl⟩
  have c : Join (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C1) (nn N1 Y - 1, q.2) q := ⟨⟨ht, hq.2.1, open_last hD hA _⟩, hq, .inr rfl⟩
  exact ((Relation.ReflTransGen.single a).tail b).tail c

theorem holP_cases {k : ℕ} {q : ℕ → ℕ} {t y z : ℤ} {c : Ix0} (o : c.Ok N1 M1 k) (hq : QS N1 M1 k q) (h : HolP N1 M1 k q t y z c) :
    (∃ (u v s : ℕ), s < 3 ∧ t = u ∧ (z = v + 1 + 4 * s + 2 * (u % 2) ∨ z = v + 2 + 4 * s + 2 * (u % 2)) ∧
      ((N1 + k ≤ u ∧ u ≤ N1 + k + 37 ∧ v = M1 + 60) ∨ (N1 + k + 37 < u ∧ v = M1) ∨ (u + 1 = N1 + k ∧ v = M1 + 60) ∨ (u + 1 < N1 + k ∧ (v = M1 ∨ v = M1 + 60)))) ∨ Hol N1 M1 k t y z c := by
  cases c with
  | cdom u s => left; refine ⟨u, q u, s, s.isLt, ?_, ?_, hq u o.2⟩ <;> (simp only [HolP, hC] at h; push_cast at h; omega)
  | rdom _ _ => right; exact h
  | rD _ => right; exact h
  | rX _ => right; exact h
  | cD _ => right; exact h
  | cX _ => right; exact h
  | L1 => right; exact h
  | L2 => right; exact h
  | L3 => right; exact h

theorem g2 (hD : Dat N1 M1 Y C1) (hA : A1 N1 M1 C1) : G2 (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C1) := by
  have hg : PT4.Arith.Good N1 Y := hD.y
  have hq := qs (M1 := M1) hg hD.n1
  constructor
  · intro r hr
    have f : ∀ q, q ≤ 98 → (∀ c : Ix0, c.Ok N1 M1 Y.card → ¬ HolP N1 M1 Y.card (fun u => qx N1 M1 (col N1 Y u)) ((N1 + q + Y.card : ℕ) : ℤ) (2 * (N1 + q : ℤ)) r c) →
        N1 + q + Y.card ∈ {t | t < nn N1 Y ∧ OpenC (col N1 Y) row (CC N1 M1 Y C1) t r} := fun q h k => by
      obtain ⟨f1, f2⟩ := free_col (q := q) hg (by omega)
      exact ⟨f1, open_free hD hA f1 (.inl (by omega)) (by rw [f2]; exact k)⟩
    by_cases h : r < M1 ∨ M1 + 34 < r
    · have g : ∀ q, 96 ≤ q ∧ q ≤ 98 → ∀ c : Ix0, c.Ok N1 M1 Y.card → ¬ HolP N1 M1 Y.card (fun u => qx N1 M1 (col N1 Y u)) ((N1 + q + Y.card : ℕ) : ℤ) (2 * (N1 + q : ℤ)) r c := by
        intro q' h' c o k
        rcases holP_cases o hq k with ⟨u, v, s, k1, k2, k3, k4⟩ | k
        · push_cast at k2 k3; omega
        · exact free1 (z := r) h' h _ (hol_non k)
      exact three_le (fun s hs => hs.1) (f 96 (by omega) (g 96 (by omega))) (f 97 (by omega) (g 97 (by omega))) (f 98 (by omega) (g 98 (by omega))) (by omega) (by omega) (by omega)
    · have g : ∀ q, ((r % 2 = 0 ∧ (q = 0 ∨ q = 3 ∨ q = 4)) ∨ (r % 2 = 1 ∧ (q = 0 ∨ q = 1 ∨ q = 2))) →
          ∀ c : Ix0, c.Ok N1 M1 Y.card → ¬ HolP N1 M1 Y.card (fun u => qx N1 M1 (col N1 Y u)) ((N1 + q + Y.card : ℕ) : ℤ) (2 * (N1 + q : ℤ)) r c := by
        intro q' h' c o k
        rcases holP_cases o hq k with ⟨u, v, s, k1, k2, k3, k4⟩ | k
        · push_cast at k2 k3; omega
        · exact free2 (z := r) (by omega) h' _ k
      rcases Nat.mod_two_eq_zero_or_one r with p | p
      · exact three_le (fun s hs => hs.1) (f 0 (by omega) (g 0 (by omega))) (f 3 (by omega) (g 3 (by omega))) (f 4 (by omega) (g 4 (by omega))) (by omega) (by omega) (by omega)
      · exact three_le (fun s hs => hs.1) (f 0 (by omega) (g 0 (by omega))) (f 1 (by omega) (g 1 (by omega))) (f 2 (by omega) (g 2 (by omega))) (by omega) (by omega) (by omega)
  · intro t ht
    have hc := cell hg ht
    have f : ∀ r, r < mm M1 → M1 ≤ r → (∀ c : Ix0, c.Ok N1 M1 Y.card → ¬ HolP N1 M1 Y.card (fun u => qx N1 M1 (col N1 Y u)) t (xi (col N1 Y t)) r c) →
        r ∈ {r | r < mm M1 ∧ OpenC (col N1 Y) row (CC N1 M1 Y C1) t r} := fun r h h' k => ⟨h, open_free hD hA ht (.inr h') k⟩
    by_cases h : t < N1 + Y.card ∨ N1 + Y.card + 34 < t
    · have g : ∀ q, (q = 35 ∨ q = 36 ∨ q = 100) → ∀ c : Ix0, c.Ok N1 M1 Y.card → ¬ HolP N1 M1 Y.card (fun u => qx N1 M1 (col N1 Y u)) t (xi (col N1 Y t)) ((M1 + q : ℕ) : ℤ) c := by
        intro q' h' c o k
        rcases holP_cases o hq k with ⟨u, v, s, k1, k2, k3, k4⟩ | k
        · push_cast at k2 k3; omega
        · exact free3 hc h (by push_cast; omega) _ k
      exact three_le (fun s hs => hs.1) (f (M1 + 35) (by simp only [mm]; omega) (by omega) (g 35 (by omega))) (f (M1 + 36) (by simp only [mm]; omega) (by omega) (g 36 (by omega)))
        (f (M1 + 100) (by simp only [mm]; omega) (by omega) (g 100 (by omega))) (by omega) (by omega) (by omega)
    · have g : ∀ q, ((t % 2 = 0 ∧ (q = 0 ∨ q = 3 ∨ q = 4)) ∨ (t % 2 = 1 ∧ (q = 0 ∨ q = 1 ∨ q = 2))) →
          ∀ c : Ix0, c.Ok N1 M1 Y.card → ¬ HolP N1 M1 Y.card (fun u => qx N1 M1 (col N1 Y u)) t (xi (col N1 Y t)) ((M1 + 60 + q : ℕ) : ℤ) c := by
        intro q' h' c o k
        rcases holP_cases o hq k with ⟨u, v, s, k1, k2, k3, k4⟩ | k
        · push_cast at k2 k3; omega
        · exact free4 hc (by omega) h' _ k
      rcases Nat.mod_two_eq_zero_or_one t with p | p
      · exact three_le (fun s hs => hs.1) (f (M1 + 60 + 0) (by simp only [mm]; omega) (by omega) (g 0 (by omega))) (f (M1 + 60 + 3) (by simp only [mm]; omega) (by omega) (g 3 (by omega)))
          (f (M1 + 60 + 4) (by simp only [mm]; omega) (by omega) (g 4 (by omega))) (by omega) (by omega) (by omega)
      · exact three_le (fun s hs => hs.1) (f (M1 + 60 + 0) (by simp only [mm]; omega) (by omega) (g 0 (by omega))) (f (M1 + 60 + 1) (by simp only [mm]; omega) (by omega) (g 1 (by omega)))
          (f (M1 + 60 + 2) (by simp only [mm]; omega) (by omega) (g 2 (by omega))) (by omega) (by omega) (by omega)

theorem not_nb {n a b : ℕ} (ha : a + 1 < n) (hb : b + 1 < n) (h : a + 2 ≤ b ∨ b + 2 ≤ a) : a ≠ b ∧ ¬ Nb n a b := by
  refine ⟨by omega, ?_⟩
  rintro (k | k)
  · have := Nat.ModEq.eq_of_lt_of_lt k ha (by omega); omega
  · have := Nat.ModEq.eq_of_lt_of_lt k hb (by omega); omega

theorem g3r (hD : Dat N1 M1 Y C1) (hA : A1 N1 M1 C1) : G3r (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C1) := by
  have hg : PT4.Arith.Good N1 Y := hD.y
  intro r h1 h2
  have hr : r ≤ M1 + 99 := by simp only [mm] at h2; omega
  have hP := PR_spec N1 M1 r
  obtain ⟨p, hp⟩ : ∃ p, p = PR N1 M1 r := ⟨_, rfl⟩
  rw [← hp] at hP
  refine ⟨fun s => p + 1 + 4 * (s : ℕ) + 2 * (r % 2) + Y.card, fun s => by have := s.isLt; simp only [nn]; omega, fun s l hsl => ?_, fun s => ?_⟩
  · have := s.isLt; have := l.isLt
    have : (s : ℕ) ≠ l := fun e => hsl (Fin.ext e)
    refine not_nb ?_ ?_ ?_ <;> simp only [nn] <;> omega
  · have hs := s.isLt
    have o : (Ix0.rdom r s).Ok N1 M1 Y.card := ⟨h1, hr⟩
    refine ⟨_, .inl ((mem_C0 hg hD.n1 _).2 ⟨_, o, rfl⟩), fun a ha b hb => ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, i = p + 1 + 4 * (s : ℕ) + 2 * (r % 2) := ⟨_, rfl⟩
    have ha' : a = i + Y.card ∨ a = (i + 1) + Y.card := by simp only [← hi] at ha; omega
    have an : a < nn N1 Y := by simp only [nn]; omega
    have z : (capP N1 M1 Y (.rdom r s)).F (col N1 Y a) (row b) = 0 := by
      show (eD ((PR N1 M1 r + 1 + 4 * (s : ℕ) + 2 * (r % 2) : ℕ) : ℝ) r).F _ _ = 0
      rw [← hp, ← hi, (formulas _ _ _ _).1]
      have e1 : col N1 Y a = i ∨ col N1 Y a = i + 1 := by
        rcases ha' with rfl | rfl
        · left; exact col_int hg (by omega) (by omega)
        · right; rw [col_int hg (by omega) (by omega)]; push_cast; ring
      have e2 : row b = r - 1 ∨ row b = r + 1 := by
        unfold row
        rcases hb with rfl | rfl
        · left; rw [Nat.cast_sub h1, Nat.cast_one]
        · right; push_cast; ring
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2] <;> ring
    exact ⟨open_rim hD hA o an z, z⟩

theorem g3c (hD : Dat N1 M1 Y C1) (hA : A1 N1 M1 C1) : G3c (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C1) := by
  have hg : PT4.Arith.Good N1 Y := hD.y
  intro t h1 h2
  obtain ⟨p, hp⟩ : ∃ p, p = qx N1 M1 (col N1 Y t) := ⟨_, rfl⟩
  have hP : p = M1 ∨ p = M1 + 60 := by rw [hp]; unfold qx; split_ifs <;> omega
  refine ⟨fun s => p + (1 + 4 * (s : ℕ) + 2 * (t % 2)), fun s => by have := s.isLt; simp only [mm]; omega, fun s l hsl => ?_, fun s => ?_⟩
  · have := s.isLt; have := l.isLt
    have : (s : ℕ) ≠ l := fun e => hsl (Fin.ext e)
    refine not_nb ?_ ?_ ?_ <;> simp only [mm] <;> omega
  · have o : (Ix0.cdom t s).Ok N1 M1 Y.card := ⟨h1, by simp only [nn] at h2; omega⟩
    refine ⟨_, .inl ((mem_C0 hg hD.n1 _).2 ⟨_, o, rfl⟩), fun a ha b hb => ?_⟩
    obtain ⟨l1, l2⟩ := nb_col hg h1 (by omega)
    have an : a < nn N1 Y := by omega
    have z : (capP N1 M1 Y (.cdom t s)).F (col N1 Y a) (row b) = 0 := by
      show (eC (col N1 Y (t - 1)) (col N1 Y t) (col N1 Y (t + 1)) ((qx N1 M1 (col N1 Y t) + (1 + 4 * (s : ℕ) + 2 * (t % 2)) : ℕ) : ℝ)).F _ _ = 0
      rw [← hp, eC_F l1 l2]
      have e2 : (row b - ((p + (1 + 4 * (s : ℕ) + 2 * (t % 2)) : ℕ) : ℝ)) * (row b - ((p + (1 + 4 * (s : ℕ) + 2 * (t % 2)) : ℕ) : ℝ) - 1) = 0 := by
        rcases hb with rfl | rfl
        · simp [row]
        · simp only [row]; push_cast; ring
      rw [e2]
      rcases ha with rfl | rfl <;> simp
    exact ⟨open_rim hD hA o an z, z⟩

/-- LEMMA 10.3, printed form. C1 is a finite set of caps with (A1). -/
theorem lemma_10_3 (hD : Dat N1 M1 Y C1) (hA : A1 N1 M1 C1) :
    -- (a) all caps of C0 are rigid (and C0 is a finite set of caps)
    ((C0 N1 M1 Y).Finite ∧ ∀ w ∈ C0 N1 M1 Y, IsCap w ∧ Rigid (nn N1 Y) (mm M1) (col N1 Y) row w) ∧
    -- their holes are not empty, are disjoint from each other and from the holes of C1
    (∀ w ∈ C0 N1 M1 Y, ∃ t r, t < nn N1 Y ∧ r < mm M1 ∧ w.F (col N1 Y t) (row r) < 0) ∧
    (∀ w ∈ C0 N1 M1 Y, ∀ w' ∈ C0 N1 M1 Y ∪ C1, w ≠ w' → ∀ t r, t < nn N1 Y → r < mm M1 → ¬ (w.F (col N1 Y t) (row r) < 0 ∧ w'.F (col N1 Y t) (row r) < 0)) ∧
    -- all their rim cells are open
    (∀ w ∈ C0 N1 M1 Y, ∀ t r, t < nn N1 Y → r < mm M1 → w.F (col N1 Y t) (row r) = 0 → OpenC (col N1 Y) row (C0 N1 M1 Y ∪ C1) t r) ∧
    -- hole cells and rim cells are at x >= N1 or z >= M1
    (∀ w ∈ C0 N1 M1 Y, ∀ t r, t < nn N1 Y → r < mm M1 → (w.F (col N1 Y t) (row r) < 0 ∨ w.F (col N1 Y t) (row r) = 0) → (N1 : ℝ) ≤ col N1 Y t ∨ (M1 : ℝ) ≤ row r) ∧
    -- no hole cell in the first or the last column or row
    (∀ w ∈ C0 N1 M1 Y, ∀ t r, t < nn N1 Y → r < mm M1 → w.F (col N1 Y t) (row r) < 0 → t ≠ 0 ∧ t ≠ nn N1 Y - 1 ∧ r ≠ 0 ∧ r ≠ mm M1 - 1) ∧
    -- (b)
    G2 (nn N1 Y) (mm M1) (col N1 Y) row (C0 N1 M1 Y ∪ C1) ∧ G3 (nn N1 Y) (mm M1) (col N1 Y) row (C0 N1 M1 Y ∪ C1) ∧ G4 (nn N1 Y) (mm M1) (col N1 Y) row (C0 N1 M1 Y ∪ C1) ∧
    (A2 (nn N1 Y) (mm M1) (col N1 Y) row C1 → G1 (nn N1 Y) (mm M1) (col N1 Y) row (C0 N1 M1 Y ∪ C1)) := by
  have hg : PT4.Arith.Good N1 Y := hD.y
  have mem := mem_C0 (M1 := M1) hg hD.n1
  have hole : ∀ w ∈ C0 N1 M1 Y, ∃ t r, t < nn N1 Y ∧ r < mm M1 ∧ w.F (col N1 Y t) (row r) < 0 := by
    intro w hw; obtain ⟨c, o, rfl⟩ := (mem w).1 hw; exact capP_hole hg o
  have dis : ∀ w ∈ C0 N1 M1 Y, ∀ w' ∈ C0 N1 M1 Y ∪ C1, w ≠ w' → ∀ t r, t < nn N1 Y → r < mm M1 → ¬ (w.F (col N1 Y t) (row r) < 0 ∧ w'.F (col N1 Y t) (row r) < 0) := by
    rintro w hw w' hw' ne t r ht - ⟨a, b⟩
    obtain ⟨c, o, rfl⟩ := (mem w).1 hw
    rcases hw' with hw' | hw'
    · obtain ⟨c', o', rfl⟩ := (mem w').1 hw'
      exact ne (by rw [capP_sep hg hD.n1 o o' ht a b.le])
    · exact absurd (hA w' hw' _ _ (capP_out hg hD.n1 o ht a.le)) (not_lt.2 b.le)
  have rimo : ∀ w ∈ C0 N1 M1 Y, ∀ t r, t < nn N1 Y → r < mm M1 → w.F (col N1 Y t) (row r) = 0 → OpenC (col N1 Y) row (C0 N1 M1 Y ∪ C1) t r := by
    intro w hw t r ht _ h; obtain ⟨c, o, rfl⟩ := (mem w).1 hw; exact open_rim hD hA o ht h
  refine ⟨⟨?_, ?_⟩, hole, dis, rimo, ?_, ?_, g2 hD hA, ⟨g3r hD hA, g3c hD hA⟩, g4 hD hA, ?_⟩
  · have : C0 N1 M1 Y = Set.range (fun c : {c : Ix0 // c.Ok N1 M1 Y.card} => capP N1 M1 Y c.1) := by
      ext w; rw [mem]; exact ⟨fun ⟨c, o, e⟩ => ⟨⟨c, o⟩, e.symm⟩, fun ⟨c, e⟩ => ⟨c.1, c.2, e.symm⟩⟩
    rw [this]; exact Set.finite_range _
  · intro w hw; obtain ⟨c, o, rfl⟩ := (mem w).1 hw; exact ⟨capP_cap hg o, capP_rigid hg o⟩
  · intro w hw t r ht _ h
    obtain ⟨c, o, rfl⟩ := (mem w).1 hw
    exact capP_out hg hD.n1 o ht (h.elim le_of_lt le_of_eq)
  · intro w hw t r ht _ h
    obtain ⟨c, o, rfl⟩ := (mem w).1 hw
    have := edgeP hD.n1 (cell hg ht) (fun h0 => by
      have h0 : t = 0 := by exact_mod_cast h0
      rw [h0, col_zero hg]; simpa using xi_int 0) (qs hg hD.n1) o ((signsP hg o ht r).1 h)
    simp only [nn, mm]; omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro w (hw | hw)
      exacts [hole w hw, h1 w hw]
    · rintro w (hw | hw) w' hw' ne t r ht hr ⟨a, b⟩
      · exact dis w hw w' hw' ne t r ht hr ⟨a, b⟩
      · rcases hw' with hw' | hw'
        · exact dis w' hw' w (.inr hw) ne.symm t r ht hr ⟨b, a⟩
        · exact h2 w hw w' hw' ne t r ht hr ⟨a, b⟩
    · rintro w (hw | hw) t r ht hr h
      · exact rimo w hw t r ht hr h
      · rintro w' (hw' | hw') a
        · obtain ⟨c, o, rfl⟩ := (mem w').1 hw'
          exact absurd (hA w hw _ _ (capP_out hg hD.n1 o ht a.le)) (by rw [h]; exact lt_irrefl _)
        · exact h3 w hw w' hw' t r ht hr ⟨h, a⟩

end

end PT4.PapForm
