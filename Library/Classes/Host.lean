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
Printed: part of Lemma 10.3 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" (the statement that no hole of a fixed cap touches the border).

Objects. N1, M1, k are natural numbers. The grid has the columns 0, ..., N1 + k + 100 and the rows 0, ..., M1 + 100. A cell is given by the column number t, the row z, and the doubled coordinate y of the column (y = 2x when x is an integer or a half integer; for the other columns only the bound on y is used). The relation Cl N1 k t y says: either t < N1 + k and y < 2 N1, or t >= N1 + k and y = 2(t - k). So the columns from number N1 + k on are the integers N1, N1 + 1, ..., and all earlier columns are to the left of N1.

The fixed caps have nine kinds: three domino caps in each row, the caps D' and X' for the rows, three domino caps in each column, the caps D and X for the integer columns, and three level caps L1, L2, L3. The relation Hol N1 M1 k t y z c is the explicit list of integer inequalities that describes the hole of the cap c. For the level caps it is a box that contains the hole. The condition Ok gives the range of the number of the cap: the row number j or z is from 1 to M1 + 99 (domino caps), from 1 to M1 + 98 (D') or from 2 to M1 + 98 (X'); the column number is from 1 to N1 + k + 99 (domino caps); the integer i is from 1 to N1 + 98 (D) or from 2 to N1 + 98 (X). The service blocks have the first column PR = N1 or N1 + 60 and the first row PC = M1 or M1 + 60 (PR_spec and PC_spec give the two cases).

bord. Take the nine kinds one at a time.
1. Domino cap number s in row j. The hole has z = j - 1, j or j + 1. In row j it has 2i - 2 < y < 2i + 4, and in the rows j - 1 and j + 1 it has 2i < y < 2i + 2, where i = PR + 1 + 4s + 2(j mod 2) and s is 0, 1 or 2. So N1 + 1 <= i <= N1 + 71. In row j, y > 2 N1, thus the column is not one of the early columns, and y = 2(t - k) gives i - 1 < t - k < i + 2, that is t - k is i or i + 1. In the rows j - 1 and j + 1 the number t - k is strictly between i and i + 1, which is impossible. So z = j is in the range 1, ..., M1 + 99, and t is in the range.
2. The caps D' and X' in row j, with i = PR + 15 + 3(j mod 3) or i = PR + 24 + 3(j mod 4). The same argument gives y > 2 N1, so t = k + y/2 is between 1 and N1 + k + 99. The rows of the hole are j, j + 1 for D' and j - 1, j, j + 1 for X'. The ranges of j give 1 <= z <= M1 + 99.
3. Domino cap in column u: t = u is in the range by Ok, and z is j or j + 1 with j = PC + 1 + 4s + 2(u mod 2), so 1 <= z <= M1 + 72.
4. The caps D and X at the integer i, with the row j = PC + 15 + 3(i mod 3) or j = PC + 24 + 3(i mod 4). The rows are in the range. For the columns: the hole has y > 2i - 2 >= 0 for D and y > 2i - 4 >= 0 for X in the central row, and y > 2i > 0 or y > 2i - 2 > 0 in the other two rows. So y > 0. The hypothesis "t <= 0 implies y <= 0" gives t >= 1. For the upper bound, either t < N1 + k, or y = 2(t - k) and i <= N1 + 98 gives t - k <= N1 + 99.
5. The level caps: the box of L1 has the half widths 2 and 8 about (N1 + 40, M1 + 45), the box of L2 has the half widths 4 and 8 about (N1 + 48, M1 + 45), and the box of L3 has the half widths 8 and 2 about (N1 + 47, M1 + 56). All these cells are in the range.
In each case the conclusion is linear integer arithmetic.

The other results of the file.
The host caps C0 for the class theorem. If all further columns lie at places p = 3 or 7 mod 12 (p < x < p+1), then no hole cell of a cap of C0 is a neighbour (same row or same column, next number) of a hole cell of another cap of C0. `bord`: no hole meets the first or last row and column.
A hole cell (t,r) of a cap satisfies linear conditions with mod in t, y = xi(column t) and r (`Hol`; the level caps have the hole rows |r - d| <= 7). Neighbouring cells in a row have y <= y' <= 2[y/2] + 2, because all integers are columns. The three groups of caps are in regions with a gap of two; in a group the kinds are separated by columns or rows with a gap of two, but for D(i,.) in row PC+22 and X(i',.) in row PC+23: this needs i = 2 mod 3 and a column between i and i+1. Two caps X(i,.), X(i',.) meet only if i' = i+1 and i is not 3 mod 4, again at a column between i and i+1. The places 3, 7 mod 12 are 0 or 1 mod 3 and 3 mod 4.

Notes on the statements. `Od`: the columns that are not integers lie in the unit intervals [p,p+1], p = 3, 7 mod 12. The statements are for all N1, M1 and all finite sets X with this condition. No table, no cited theorem.

=== STATEMENTS
* bord : Let N1, M1, k be natural numbers and let t, y, z be integers. Assume Cl N1 k t y, that is: (t < N1 + k and y < 2 N1) or (N1 + k <= t and y = 2(t - k)). Assume that t <= 0 implies y <= 0. Let c be a name of a fixed cap whose number is in its range (c.Ok N1 M1 k), and assume that the cell (t, y, z) satisfies the hole inequalities of c (Hol N1 M1 k t y z c; for the level caps this is a box around the centre, not the exact hole). Then 1 <= t, t <= N1 + k + 99, 1 <= z and z <= M1 + 99. The statement is about integers only; that the inequalities describe the holes of the caps is proved elsewhere.
  Reader verdict: FAITHFUL
* sep1 : If all columns that are not integers lie in unit intervals [p,p+1] with p = 3 or 7 mod 12, then no hole cell of a host cap is a neighbour of a hole cell of another host cap.
-/

/-! # Classes: host

An extract: this file holds only the declarations that the theorems of this repository use. -/

open PT4.Red PT4.Arith

set_option linter.unusedVariables false

namespace PT4.Cls

/-! ## 1. Neighbouring holes -/
/-- the place of a column: an integer, or between p and p+1 with p = 3, 7 mod 12; y = xi(x) -/
def Od (y : ℤ) : Prop := y % 2 = 0 ∨ y % 24 = 7 ∨ y % 24 = 15

/-- the rows of the holes of the level caps -/
def Rf (M1 : ℕ) (z : ℤ) : Ix0 → Prop
  | .L1 => (M1 : ℤ) + 38 ≤ z ∧ z ≤ M1 + 52
  | .L2 => (M1 : ℤ) + 38 ≤ z ∧ z ≤ M1 + 52
  | _ => True

/-- the two cells are equal or neighbours in a row or a column -/
def Nb (t y z t' y' z' : ℤ) : Prop := (t = t' ∧ y = y' ∧ z ≤ z' + 1 ∧ z' ≤ z + 1) ∨ (z = z' ∧ t' = t + 1 ∧ y ≤ y' ∧ y' ≤ 2 * (y / 2) + 2) ∨ (z = z' ∧ t = t' + 1 ∧ y' ≤ y ∧ y ≤ 2 * (y' / 2) + 2)

/-- the regions of the holes of the groups -/
def Zo1 (N1 M1 : ℕ) (y z : ℤ) : ℕ → Prop
  | 0 => (2 * (N1 : ℤ) + 2 ≤ y ∧ y ≤ 2 * N1 + 68 ∧ (z ≤ M1 + 58 ∨ M1 + 96 ≤ z)) ∨ (2 * (N1 : ℤ) + 120 ≤ y ∧ (M1 : ℤ) + 55 ≤ z)
  | 1 => ((M1 : ℤ) ≤ z ∧ z ≤ M1 + 34 ∧ (y < 2 * N1 ∨ 2 * (N1 : ℤ) + 72 ≤ y)) ∨ ((M1 : ℤ) + 60 ≤ z ∧ z ≤ M1 + 94 ∧ y ≤ 2 * N1 + 78)
  | _ => 2 * (N1 : ℤ) + 76 ≤ y ∧ y ≤ 2 * N1 + 110 ∧ (M1 : ℤ) + 38 ≤ z ∧ z ≤ M1 + 58

variable {N1 M1 k : ℕ} {t y z t' y' z' : ℤ}

theorem zone1 (hc : Cl N1 k t y) {c : Ix0} (h : Hol N1 M1 k t y z c) (hr : Rf M1 z c) : Zo1 N1 M1 y z (grp c) := by
  have q := zone hc (non_pl hc (hol_non h))
  cases c with
  | rdom j s =>
    simp only [grp, Zo, Zo1] at q ⊢
    simp only [Hol, hD] at h
    unfold Cl at hc
    have := PR_spec N1 M1 j; have := s.isLt; push_cast at h; omega
  | rD j =>
    simp only [grp, Zo, Zo1] at q ⊢
    simp only [Hol, hD'] at h
    unfold Cl at hc
    have := PR_spec N1 M1 j; push_cast at h; omega
  | rX j =>
    simp only [grp, Zo, Zo1] at q ⊢
    simp only [Hol, hX'] at h
    unfold Cl at hc
    have := PR_spec N1 M1 j; push_cast at h; omega
  | cdom j s => simpa only [grp, Zo, Zo1] using q
  | cD j => simpa only [grp, Zo, Zo1] using q
  | cX j => simpa only [grp, Zo, Zo1] using q
  | L1 => simp only [grp, Zo, Zo1, Rf] at q hr ⊢; omega
  | L2 => simp only [grp, Zo, Zo1, Rf] at q hr ⊢; omega
  | L3 => simp only [grp, Zo, Zo1, Hol, bx] at q h ⊢; omega

theorem grp_eq (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') {c c' : Ix0} (h : Hol N1 M1 k t y z c) (hr : Rf M1 z c) (h' : Hol N1 M1 k t' y' z' c') (hr' : Rf M1 z' c') : grp c = grp c' := by
  have a := zone1 hc h hr
  have b := zone1 hc' h' hr'
  have g : grp c = 0 ∨ grp c = 1 ∨ grp c = 2 := by cases c <;> simp [grp]
  have g' : grp c' = 0 ∨ grp c' = 1 ∨ grp c' = 2 := by cases c' <;> simp [grp]
  unfold Nb at nb
  unfold Cl at hc hc'
  rcases g with g | g | g <;> rcases g' with g' | g' | g' <;> rw [g] at a ⊢ <;> rw [g'] at b ⊢ <;> exfalso <;> simp only [Zo1] at a b <;> omega

theorem ev_R (hc : Cl N1 k t y) (j : ℕ) (s : Fin 3) (h : Hol N1 M1 k t y z (.rdom j s)) : y % 2 = 0 := by
  have q := PR_spec N1 M1 j
  simp only [Hol, hD] at h
  push_cast at h
  unfold Cl at hc
  have a : 2 * (N1 : ℤ) ≤ y := by clear hc; omega
  clear h q; omega

set_option maxHeartbeats 2000000 in
theorem s_rdom_rdom (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') (j : ℕ) (s : Fin 3) (j' : ℕ) (s' : Fin 3) (h : Hol N1 M1 k t y z (.rdom j s))
    (h' : Hol N1 M1 k t' y' z' (.rdom j' s')) : j = j' ∧ s = s' := by
  have e0 := ev_R hc j s h
  have e0' := ev_R hc' j' s' h'
  clear hc hc'
  unfold Nb at nb
  simp only [Hol, hD] at h h'
  have k1 := s.isLt; have k2 := s'.isLt
  have q := PR_spec N1 M1 j; have q' := PR_spec N1 M1 j'
  push_cast at h h'
  have e1 : j = j' := by
    rcases nb with nb | nb | nb <;> rcases h with h | h <;> rcases h' with h' | h' <;> rcases q with q | q <;> rcases q' with q' | q' <;> omega
  subst e1
  exact ⟨rfl, Fin.ext (by rcases nb with nb | nb | nb <;> rcases h with h | h <;> rcases h' with h' | h' <;> omega)⟩

theorem s_rdom_rD (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (s : Fin 3) (j' : ℕ) (h : Hol N1 M1 k t y z (.rdom j s)) (h' : Hol N1 M1 k t' y' z' (.rD j')) : False := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hD, hD'] at h h'
  have k1 := s.isLt; have q := PR_spec N1 M1 j; have q' := PR_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem s_rdom_rX (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (s : Fin 3) (j' : ℕ) (h : Hol N1 M1 k t y z (.rdom j s)) (h' : Hol N1 M1 k t' y' z' (.rX j')) : False := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hD, hX'] at h h'
  have k1 := s.isLt; have q := PR_spec N1 M1 j; have q' := PR_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> rcases h with h | h <;> rcases h' with h' | h' <;> omega

theorem s_rD_rdom (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (s' : Fin 3) (h : Hol N1 M1 k t y z (.rD j)) (h' : Hol N1 M1 k t' y' z' (.rdom j' s')) : False := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hD, hD'] at h h'
  have k2 := s'.isLt; have q := PR_spec N1 M1 j; have q' := PR_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem s_rD_rD (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (h : Hol N1 M1 k t y z (.rD j)) (h' : Hol N1 M1 k t' y' z' (.rD j')) : j = j' := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hD'] at h h'
  have q := PR_spec N1 M1 j; have q' := PR_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem s_rD_rX (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (h : Hol N1 M1 k t y z (.rD j)) (h' : Hol N1 M1 k t' y' z' (.rX j')) : False := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hD', hX'] at h h'
  have q := PR_spec N1 M1 j; have q' := PR_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem s_rX_rdom (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (s' : Fin 3) (h : Hol N1 M1 k t y z (.rX j)) (h' : Hol N1 M1 k t' y' z' (.rdom j' s')) : False := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hD, hX'] at h h'
  have k2 := s'.isLt; have q := PR_spec N1 M1 j; have q' := PR_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> rcases h with h | h <;> rcases h' with h' | h' <;> omega

theorem s_rX_rD (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (h : Hol N1 M1 k t y z (.rX j)) (h' : Hol N1 M1 k t' y' z' (.rD j')) : False := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hD', hX'] at h h'
  have q := PR_spec N1 M1 j; have q' := PR_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem s_rX_rX (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (h : Hol N1 M1 k t y z (.rX j)) (h' : Hol N1 M1 k t' y' z' (.rX j')) : j = j' := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hX'] at h h'
  have q := PR_spec N1 M1 j; have q' := PR_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem s_cdom_cdom (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (s : Fin 3) (j' : ℕ) (s' : Fin 3) (h : Hol N1 M1 k t y z (.cdom j s)) (h' : Hol N1 M1 k t' y' z' (.cdom j' s')) : j = j' ∧ s = s' := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hC] at h h'
  have k1 := s.isLt; have k2 := s'.isLt; have q := PC_spec (N1 + k) M1 j; have q' := PC_spec (N1 + k) M1 j'
  push_cast at h h'
  have e1 : j = j' := by rcases nb with nb | nb | nb <;> omega
  subst e1
  exact ⟨rfl, Fin.ext (by rcases nb with nb | nb | nb <;> omega)⟩

theorem s_cdom_cD (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (s : Fin 3) (j' : ℕ) (h : Hol N1 M1 k t y z (.cdom j s)) (h' : Hol N1 M1 k t' y' z' (.cD j')) : False := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hC, hD] at h h'
  have k1 := s.isLt; have q := PC_spec (N1 + k) M1 j; have q' := PC_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem s_cdom_cX (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (s : Fin 3) (j' : ℕ) (h : Hol N1 M1 k t y z (.cdom j s)) (h' : Hol N1 M1 k t' y' z' (.cX j')) : False := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hC, hX] at h h'
  have k1 := s.isLt; have q := PC_spec (N1 + k) M1 j; have q' := PC_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem s_cD_cdom (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (s' : Fin 3) (h : Hol N1 M1 k t y z (.cD j)) (h' : Hol N1 M1 k t' y' z' (.cdom j' s')) : False := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hC, hD] at h h'
  have k2 := s'.isLt; have q := PC_spec N1 M1 j; have q' := PC_spec (N1 + k) M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem s_cD_cD (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (h : Hol N1 M1 k t y z (.cD j)) (h' : Hol N1 M1 k t' y' z' (.cD j')) : j = j' := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hD] at h h'
  have q := PC_spec N1 M1 j; have q' := PC_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem s_cD_cX (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (h : Hol N1 M1 k t y z (.cD j)) (h' : Hol N1 M1 k t' y' z' (.cX j')) : False := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hD, hX] at h h'
  have q := PC_spec N1 M1 j; have q' := PC_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> rcases h with h | h <;> rcases h' with h' | h' <;> omega

theorem s_cX_cdom (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (s' : Fin 3) (h : Hol N1 M1 k t y z (.cX j)) (h' : Hol N1 M1 k t' y' z' (.cdom j' s')) : False := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hC, hX] at h h'
  have k2 := s'.isLt; have q := PC_spec N1 M1 j; have q' := PC_spec (N1 + k) M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem s_cX_cD (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (h : Hol N1 M1 k t y z (.cX j)) (h' : Hol N1 M1 k t' y' z' (.cD j')) : False := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hD, hX] at h h'
  have q := PC_spec N1 M1 j; have q' := PC_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> rcases h with h | h <;> rcases h' with h' | h' <;> omega

theorem s_cX_cX (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (h : Hol N1 M1 k t y z (.cX j)) (h' : Hol N1 M1 k t' y' z' (.cX j')) : j = j' := by
  unfold Cl at hc hc'; unfold Od at od od'; unfold Nb at nb
  simp only [Hol, hX] at h h'
  have q := PC_spec N1 M1 j; have q' := PC_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem s_L {c c' : Ix0} (g : grp c = 2) (g' : grp c' = 2) (nb : Nb t y z t' y' z') (h : Hol N1 M1 k t y z c) (hr : Rf M1 z c) (h' : Hol N1 M1 k t' y' z' c') (hr' : Rf M1 z' c') : c = c' := by
  unfold Nb at nb
  cases c <;> simp only [grp] at g <;> first | exact absurd g (by decide) | skip
  all_goals (cases c' <;> simp only [grp] at g' <;> first | exact absurd g' (by decide) | rfl | (exfalso; simp only [Hol, bx, Rf] at h h' hr hr'; omega))

/-- hole cells of two different caps of C0 are not neighbours -/
theorem sep1 (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') {c c' : Ix0} (h : Hol N1 M1 k t y z c) (hr : Rf M1 z c)
    (h' : Hol N1 M1 k t' y' z' c') (hr' : Rf M1 z' c') : c = c' := by
  have e := grp_eq hc hc' nb h hr h' hr'
  by_cases g : grp c = 2
  · exact s_L g (e ▸ g) nb h hr h' hr'
  cases c <;> cases c' <;> simp only [grp] at e g <;> first | exact absurd e (by decide) | exact absurd trivial g | skip
  case rdom.rdom j s j' s' => obtain ⟨e1, e2⟩ := s_rdom_rdom hc hc' nb _ _ _ _ h h'; rw [e1, e2]
  case rdom.rD j s j' => exact (s_rdom_rD hc hc' od od' nb _ _ _ h h').elim
  case rdom.rX j s j' => exact (s_rdom_rX hc hc' od od' nb _ _ _ h h').elim
  case rD.rdom j j' s' => exact (s_rD_rdom hc hc' od od' nb _ _ _ h h').elim
  case rD.rD j j' => rw [s_rD_rD hc hc' od od' nb _ _ h h']
  case rD.rX j j' => exact (s_rD_rX hc hc' od od' nb _ _ h h').elim
  case rX.rdom j j' s' => exact (s_rX_rdom hc hc' od od' nb _ _ _ h h').elim
  case rX.rD j j' => exact (s_rX_rD hc hc' od od' nb _ _ h h').elim
  case rX.rX j j' => rw [s_rX_rX hc hc' od od' nb _ _ h h']
  case cdom.cdom j s j' s' => obtain ⟨e1, e2⟩ := s_cdom_cdom hc hc' od od' nb _ _ _ _ h h'; rw [e1, e2]
  case cdom.cD j s j' => exact (s_cdom_cD hc hc' od od' nb _ _ _ h h').elim
  case cdom.cX j s j' => exact (s_cdom_cX hc hc' od od' nb _ _ _ h h').elim
  case cD.cdom j j' s' => exact (s_cD_cdom hc hc' od od' nb _ _ _ h h').elim
  case cD.cD j j' => rw [s_cD_cD hc hc' od od' nb _ _ h h']
  case cD.cX j j' => exact (s_cD_cX hc hc' od od' nb _ _ h h').elim
  case cX.cdom j j' s' => exact (s_cX_cdom hc hc' od od' nb _ _ _ h h').elim
  case cX.cD j j' => exact (s_cX_cD hc hc' od od' nb _ _ h h').elim
  case cX.cX j j' => rw [s_cX_cX hc hc' od od' nb _ _ h h']

/-- the holes of C0 do not meet the first and the last row and column -/
theorem bord (hc : Cl N1 k t y) (h0 : t ≤ 0 → y ≤ 0) {c : Ix0} (h : Hol N1 M1 k t y z c) (hk : c.Ok N1 M1 k) : 1 ≤ t ∧ t ≤ N1 + k + 99 ∧ 1 ≤ z ∧ z ≤ M1 + 99 := by
  unfold Cl at hc
  cases c with
  | rdom j s => simp only [Hol, hD, Ix0.Ok] at h hk; have := s.isLt; have := PR_spec N1 M1 j; push_cast at h; omega
  | rD j => simp only [Hol, hD', Ix0.Ok] at h hk; have := PR_spec N1 M1 j; push_cast at h; omega
  | rX j => simp only [Hol, hX', Ix0.Ok] at h hk; have := PR_spec N1 M1 j; push_cast at h; omega
  | cdom j s => simp only [Hol, hC, Ix0.Ok] at h hk; have := s.isLt; have := PC_spec (N1 + k) M1 j; push_cast at h; omega
  | cD j => simp only [Hol, hD, Ix0.Ok] at h hk; have := PC_spec N1 M1 j; push_cast at h; omega
  | cX j => simp only [Hol, hX, Ix0.Ok] at h hk; have := PC_spec N1 M1 j; push_cast at h; omega
  | L1 => simp only [Hol, bx] at h; omega
  | L2 => simp only [Hol, bx] at h; omega
  | L3 => simp only [Hol, bx] at h; omega

end PT4.Cls
