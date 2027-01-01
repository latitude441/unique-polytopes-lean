/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Signs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

OBJECTS. A layout has columns with the numbers t = 0, 1, ..., and rows z = 0, 1, .... A column is a real number x, and y = xi(x) denotes 2x for an integer x and 2 floor(x)+1 for x that is not an integer. N1, M1 and k are natural numbers; k is the number of columns that are not integers. All further conditions are linear conditions on the integers t, y, z. The condition CELL(t,y) says: either t < N1+k and y < 2 N1, or t >= N1+k and y = 2(t-k). It is the only fact on the columns that is used. The file treats a finite list of families of caps: in each row j three domino caps, one cap D' and one cap X'; in each column three domino caps; for each integer column i one cap D and one cap X; and three single level caps L1, L2, L3. The position of the cap in its row or column is given by two functions:
PR(z) = N1+60 if M1+57 <= z <= M1+97, and PR(z) = N1 in all other cases;
PC(e,t) = M1+60 if e <= t+3 and t <= e+37, and PC(e,t) = M1 in all other cases.
For each cap c, HOLE(c) and NEAR(c) are explicit sets of cells (t,y,z). HOLE(c) contains the cells where the function of the cap is negative, NEAR(c) the cells where it is at most 0 (Signs file). For the three level caps both are the same box.

1. PR_spec, PC_spec. These are the two definitions, written as two cases. Each later proof uses them in this form.

2. hol_non. For each family the inequalities of HOLE(c) are strict or equal to those of NEAR(c). So HOLE(c) is contained in NEAR(c).

3. non_pl. Each NEAR(c) is contained in a rectangle PLACE(c): for example, for the domino caps of row j, 2 PR(j) <= y <= 2 PR(j)+26 and j-1 <= z <= j+1; for D' of the row j the offsets are 28 to 44, and for X' they are 46 to 68; for the column families the offsets of z from PC are 0 to 13, 14 to 22 and 23 to 34. The numbers follow from the positions 1+4s+2(j mod 2), 15+3(j mod 3) and 24+3(j mod 4) and from the size of each cap. For the caps X' of the rows, the two cells with z = j+2, j-2 are included. The condition CELL is used to know that y is in the correct range for the domino caps of a column.

4. sep0. Let the cell be in HOLE(c) and in NEAR(c'). By 2 and 3 it is in PLACE(c) and PLACE(c'). First the group is the same: the places of the row families, of the column families and of the level caps lie in three regions of the (y,z)-plane that are pairwise disjoint (theorems zone and same_grp). This is why PR and PC jump by 60 in a middle range. Second, inside a group the offsets of the families are different, so the family is the same (theorem same_kind). Third, inside a family two different caps are separated: the positions depend on j mod 2, j mod 3 or j mod 4, and on s, so that a cell of HOLE(c) is not in NEAR(c') for a neighbouring row or column number j', or for another s. In each case this is a contradiction between linear inequalities of integers with the remainders of j and j'. So c = c'.

5. non_out. By 3 the cell is in PLACE(c). In the row families y >= 2 PR(j) >= 2 N1; in the column families z >= PC >= M1; for the three level caps both inequalities hold.

6. hol_out. The same, with HOLE in the place of NEAR. For the domino caps the strict inequalities of the hole give y > 2 N1 or z > M1; for the other families the offsets of the place are positive.

The other results of the file.
The holes of the caps C0 are disjoint, no rim cell is in a hole, and C0 does not meet the cells of the arithmetic system.

Notes on the statements. `Hol`, `Non` are the conditions for the names Ix0; `Cl` is what is known of a column number t and y = xi(column). All N1, M1, k. No cited theorem, no table.

=== STATEMENTS
* PR_spec : For all natural numbers N1, M1, z: either M1+57 <= z <= M1+97 and PR(z) = N1+60, or z < M1+57 or M1+97 < z, and PR(z) = N1.
  Reader verdict: FAITHFUL
* PC_spec : For all natural numbers e, M1, t: either e <= t+3 and t <= e+37 and PC(e,t) = M1+60, or t+3 < e or e+37 < t, and PC(e,t) = M1. (Written with t+3, so that no subtraction of natural numbers occurs.)
  Reader verdict: FAITHFUL
* hol_non : For all natural N1, M1, k, all integers t, y, z and each cap name c: if (t,y,z) is in the hole set of c, it is in the near set of c. The names have no range condition.
  Reader verdict: FAITHFUL
* non_pl : Let the column condition hold for t and y (t < N1+k and y < 2 N1, or t >= N1+k and y = 2(t-k)). If (t,y,z) is in the near set of the cap c, it is in the place rectangle of c.
  Reader verdict: FAITHFUL
* sep0 : Let the column condition hold for t and y. If (t,y,z) is in the hole set of the cap c and in the near set of the cap c', then c = c'. So a cell in the hole of one cap is not in the hole or the rim of another cap. The names have no range condition.
  Reader verdict: FAITHFUL
* non_out : Let the column condition hold for t and y. If (t,y,z) is in the near set of a cap c, then y >= 2 N1 or z >= M1.
  Reader verdict: FAITHFUL
* hol_out : Let the column condition hold for t and y. If (t,y,z) is in the hole set of a cap c, then y > 2 N1 or z > M1.
  Reader verdict: FAITHFUL
* Hol, Non : If a cell is in the hole list of a cap c of C0 and in the list of hole and rim of a cap c' of C0, then c = c' (sep0). A cell in a list of hole and rim has its column at N1 or later, or its row at M1 or later (non_out); so C0 does not meet the cells of the arithmetic system.
* same_kind : Offset of the kinds in a block, twice the column (rows: twice the row)
-/

/-! # Number fields: separation

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Arith

theorem PR_spec (N1 M1 z : ℕ) : (M1 + 57 ≤ z ∧ z ≤ M1 + 97 ∧ PR N1 M1 z = N1 + 60) ∨ ((z < M1 + 57 ∨ M1 + 97 < z) ∧ PR N1 M1 z = N1) := by
  unfold PR; split_ifs <;> omega

theorem PC_spec (e M1 t : ℕ) : (e ≤ t + 3 ∧ t ≤ e + 37 ∧ PC e M1 t = M1 + 60) ∨ ((t + 3 < e ∨ e + 37 < t) ∧ PC e M1 t = M1) := by
  unfold PC; split_ifs <;> omega

/-- column number t and y = xi(column) -/
def Cl (N1 k : ℕ) (t y : ℤ) : Prop := (t < N1 + k ∧ y < 2 * N1) ∨ (N1 + k ≤ t ∧ y = 2 * (t - k))

def Hol (N1 M1 k : ℕ) (t y z : ℤ) : Ix0 → Prop
  | .rdom j s => hD ((PR N1 M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) : ℕ) : ℤ) j y z
  | .rD j => hD' ((PR N1 M1 j + 15 + 3 * (j % 3) : ℕ) : ℤ) j y z
  | .rX j => hX' ((PR N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℤ) j y z
  | .cdom u s => hC u ((PC (N1 + k) M1 u + 1 + 4 * (s : ℕ) + 2 * (u % 2) : ℕ) : ℤ) t z
  | .cD i => hD i ((PC N1 M1 i + 15 + 3 * (i % 3) : ℕ) : ℤ) y z
  | .cX i => hX i ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℤ) y z
  | .L1 => bx (N1 + 40) (M1 + 45) 2 8 y z
  | .L2 => bx (N1 + 48) (M1 + 45) 4 8 y z
  | .L3 => bx (N1 + 47) (M1 + 56) 8 2 y z

def Non (N1 M1 k : ℕ) (t y z : ℤ) : Ix0 → Prop
  | .rdom j s => nD ((PR N1 M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) : ℕ) : ℤ) j y z
  | .rD j => nD' ((PR N1 M1 j + 15 + 3 * (j % 3) : ℕ) : ℤ) j y z
  | .rX j => nX' ((PR N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℤ) j y z
  | .cdom u s => nC u ((PC (N1 + k) M1 u + 1 + 4 * (s : ℕ) + 2 * (u % 2) : ℕ) : ℤ) t z
  | .cD i => nD i ((PC N1 M1 i + 15 + 3 * (i % 3) : ℕ) : ℤ) y z
  | .cX i => nX i ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℤ) y z
  | .L1 => bx (N1 + 40) (M1 + 45) 2 8 y z
  | .L2 => bx (N1 + 48) (M1 + 45) 4 8 y z
  | .L3 => bx (N1 + 47) (M1 + 56) 8 2 y z

/-- the seven kinds of places: offset of the column or the row in its block -/
def Pl (N1 M1 k : ℕ) (t y z : ℤ) : Ix0 → Prop
  | .rdom j _ => (PR N1 M1 j : ℤ) * 2 ≤ y ∧ y ≤ 2 * PR N1 M1 j + 26 ∧ j - 1 ≤ z ∧ z ≤ j + 1
  | .rD j => (PR N1 M1 j : ℤ) * 2 + 28 ≤ y ∧ y ≤ 2 * PR N1 M1 j + 44 ∧ j - 1 ≤ z ∧ z ≤ j + 2
  | .rX j => (PR N1 M1 j : ℤ) * 2 + 46 ≤ y ∧ y ≤ 2 * PR N1 M1 j + 68 ∧ j - 2 ≤ z ∧ z ≤ j + 2
  | .cdom u _ => (PC (N1 + k) M1 u : ℤ) ≤ z ∧ z ≤ PC (N1 + k) M1 u + 13 ∧ u - 1 ≤ t ∧ t ≤ u + 1
  | .cD i => (PC N1 M1 i : ℤ) + 14 ≤ z ∧ z ≤ PC N1 M1 i + 22 ∧ 2 * i - 2 ≤ y ∧ y ≤ 2 * i + 4
  | .cX i => (PC N1 M1 i : ℤ) + 23 ≤ z ∧ z ≤ PC N1 M1 i + 34 ∧ 2 * i - 4 ≤ y ∧ y ≤ 2 * i + 4
  | .L1 => 2 * (N1 + 38 : ℤ) ≤ y ∧ y ≤ 2 * (N1 + 42) ∧ M1 + 37 ≤ z ∧ z ≤ M1 + 53
  | .L2 => 2 * (N1 + 44 : ℤ) ≤ y ∧ y ≤ 2 * (N1 + 52) ∧ M1 + 37 ≤ z ∧ z ≤ M1 + 53
  | .L3 => 2 * (N1 + 39 : ℤ) ≤ y ∧ y ≤ 2 * (N1 + 55) ∧ M1 + 54 ≤ z ∧ z ≤ M1 + 58

variable {N1 M1 k : ℕ} {t y z : ℤ}

theorem hol_non {c : Ix0} (h : Hol N1 M1 k t y z c) : Non N1 M1 k t y z c := by
  cases c <;> simp only [Hol, Non, hD, nD, hD', nD', hX, nX, hX', nX', hC, nC] at h ⊢ <;> first | exact h | omega

theorem non_pl (hc : Cl N1 k t y) {c : Ix0} (h : Non N1 M1 k t y z c) : Pl N1 M1 k t y z c := by
  unfold Cl at hc
  cases c with
  | rdom j s => simp only [Non, Pl, nD] at h ⊢; have := s.isLt; push_cast at h; omega
  | rD j => simp only [Non, Pl, nD'] at h ⊢; push_cast at h; omega
  | rX j => simp only [Non, Pl, nX'] at h ⊢; have := PR_spec N1 M1 j; push_cast at h; omega
  | cdom u s => simp only [Non, Pl, nC] at h ⊢; have := s.isLt; push_cast at h; omega
  | cD i => simp only [Non, Pl, nD] at h ⊢; push_cast at h; omega
  | cX i => simp only [Non, Pl, nX] at h ⊢; push_cast at h; omega
  | L1 => simp only [Non, Pl, bx] at h ⊢; omega
  | L2 => simp only [Non, Pl, bx] at h ⊢; omega
  | L3 => simp only [Non, Pl, bx] at h ⊢; omega

/-- the kind of a cap -/
def kind : Ix0 → ℕ
  | .rdom _ _ => 0
  | .rD _ => 1
  | .rX _ => 2
  | .cdom _ _ => 3
  | .cD _ => 4
  | .cX _ => 5
  | .L1 => 6
  | .L2 => 7
  | .L3 => 8

/-- group of a cap: row service, column service, level cap -/
def grp : Ix0 → ℕ
  | .rdom _ _ => 0
  | .rD _ => 0
  | .rX _ => 0
  | .cdom _ _ => 1
  | .cD _ => 1
  | .cX _ => 1
  | _ => 2

/-- the regions of the groups -/
def Zo (N1 M1 : ℕ) (y z : ℤ) : ℕ → Prop
  | 0 => (2 * (N1 : ℤ) ≤ y ∧ y ≤ 2 * N1 + 68 ∧ (z ≤ M1 + 58 ∨ M1 + 96 ≤ z)) ∨ (2 * (N1 : ℤ) + 120 ≤ y ∧ (M1 : ℤ) + 55 ≤ z)
  | 1 => ((M1 : ℤ) ≤ z ∧ z ≤ M1 + 34 ∧ (y < 2 * N1 ∨ 2 * (N1 : ℤ) + 72 ≤ y)) ∨ ((M1 : ℤ) + 60 ≤ z ∧ z ≤ M1 + 94 ∧ y ≤ 2 * N1 + 78)
  | _ => 2 * (N1 : ℤ) + 76 ≤ y ∧ y ≤ 2 * N1 + 110 ∧ (M1 : ℤ) + 37 ≤ z ∧ z ≤ M1 + 58

theorem zone (hc : Cl N1 k t y) {c : Ix0} (h : Pl N1 M1 k t y z c) : Zo N1 M1 y z (grp c) := by
  unfold Cl at hc
  cases c with
  | rdom j s => simp only [Pl, grp, Zo] at h ⊢; have := PR_spec N1 M1 j; omega
  | rD j => simp only [Pl, grp, Zo] at h ⊢; have := PR_spec N1 M1 j; omega
  | rX j => simp only [Pl, grp, Zo] at h ⊢; have := PR_spec N1 M1 j; omega
  | cdom j s => simp only [Pl, grp, Zo] at h ⊢; have := PC_spec (N1 + k) M1 j; omega
  | cD j => simp only [Pl, grp, Zo] at h ⊢; have := PC_spec N1 M1 j; omega
  | cX j => simp only [Pl, grp, Zo] at h ⊢; have := PC_spec N1 M1 j; omega
  | L1 => simp only [Pl, grp, Zo] at h ⊢; omega
  | L2 => simp only [Pl, grp, Zo] at h ⊢; omega
  | L3 => simp only [Pl, grp, Zo] at h ⊢; omega

theorem same_grp (hc : Cl N1 k t y) {c c' : Ix0} (h : Pl N1 M1 k t y z c) (h' : Pl N1 M1 k t y z c') : grp c = grp c' := by
  have a := zone hc h
  have b := zone hc h'
  have g : grp c = 0 ∨ grp c = 1 ∨ grp c = 2 := by cases c <;> simp [grp]
  have g' : grp c' = 0 ∨ grp c' = 1 ∨ grp c' = 2 := by cases c' <;> simp [grp]
  rcases g with g | g | g <;> rcases g' with g' | g' | g' <;> rw [g] at a ⊢ <;> rw [g'] at b ⊢ <;> exfalso <;> simp only [Zo] at a b <;> omega

/-- offset of the kinds in a block, twice the column (rows: twice the row) -/
theorem same_kind (hc : Cl N1 k t y) {c c' : Ix0} (h : Pl N1 M1 k t y z c) (h' : Pl N1 M1 k t y z c') : kind c = kind c' := by
  have e := same_grp hc h h'
  cases c <;> cases c' <;> simp only [grp] at e <;> first | exact absurd e (by decide) | skip
  all_goals first | rfl | skip
  case rdom.rD j s j' => exfalso; simp only [Pl] at h h'; have := PR_spec N1 M1 j; have := PR_spec N1 M1 j'; omega
  case rdom.rX j s j' => exfalso; simp only [Pl] at h h'; have := PR_spec N1 M1 j; have := PR_spec N1 M1 j'; omega
  case rD.rdom j j' s => exfalso; simp only [Pl] at h h'; have := PR_spec N1 M1 j; have := PR_spec N1 M1 j'; omega
  case rD.rX j j' => exfalso; simp only [Pl] at h h'; have := PR_spec N1 M1 j; have := PR_spec N1 M1 j'; omega
  case rX.rdom j j' s => exfalso; simp only [Pl] at h h'; have := PR_spec N1 M1 j; have := PR_spec N1 M1 j'; omega
  case rX.rD j j' => exfalso; simp only [Pl] at h h'; have := PR_spec N1 M1 j; have := PR_spec N1 M1 j'; omega
  case cdom.cD j s j' => exfalso; simp only [Pl] at h h'; have := PC_spec (N1 + k) M1 j; have := PC_spec N1 M1 j'; omega
  case cdom.cX j s j' => exfalso; simp only [Pl] at h h'; have := PC_spec (N1 + k) M1 j; have := PC_spec N1 M1 j'; omega
  case cD.cdom j j' s => exfalso; simp only [Pl] at h h'; have := PC_spec N1 M1 j; have := PC_spec (N1 + k) M1 j'; omega
  case cD.cX j j' => exfalso; simp only [Pl] at h h'; have := PC_spec N1 M1 j; have := PC_spec N1 M1 j'; omega
  case cX.cdom j j' s => exfalso; simp only [Pl] at h h'; have := PC_spec N1 M1 j; have := PC_spec (N1 + k) M1 j'; omega
  case cX.cD j j' => exfalso; simp only [Pl] at h h'; have := PC_spec N1 M1 j; have := PC_spec N1 M1 j'; omega
  all_goals (exfalso; simp only [Pl] at h h'; omega)

/-- two different caps of C0: a hole cell of one is not in the hole or the rim of the other -/
theorem sep0 (hc : Cl N1 k t y) {c c' : Ix0} (h : Hol N1 M1 k t y z c) (h' : Non N1 M1 k t y z c') : c = c' := by
  have p := non_pl hc (hol_non h)
  have p' := non_pl hc h'
  have e := same_kind hc p p'
  unfold Cl at hc
  cases c <;> cases c' <;> simp only [kind] at e <;> first | exact absurd e (by decide) | skip
  case rdom.rdom j s j' s' =>
    simp only [Hol, Non, hD, nD] at h h'
    have := s.isLt; have := s'.isLt; have := PR_spec N1 M1 j; have := PR_spec N1 M1 j'
    push_cast at h h'
    have e1 : j = j' := by omega
    subst e1
    have e2 : s = s' := Fin.ext (by omega)
    rw [e2]
  case rD.rD j j' =>
    simp only [Hol, Non, hD', nD'] at h h'
    have := PR_spec N1 M1 j; have := PR_spec N1 M1 j'
    push_cast at h h'
    have e1 : j = j' := by omega
    rw [e1]
  case rX.rX j j' =>
    simp only [Hol, Non, hX', nX'] at h h'
    have := PR_spec N1 M1 j; have := PR_spec N1 M1 j'
    push_cast at h h'
    have e1 : j = j' := by omega
    rw [e1]
  case cdom.cdom j s j' s' =>
    simp only [Hol, Non, hC, nC] at h h'
    have := s.isLt; have := s'.isLt; have := PC_spec (N1 + k) M1 j; have := PC_spec (N1 + k) M1 j'
    push_cast at h h'
    have e1 : j = j' := by omega
    subst e1
    have e2 : s = s' := Fin.ext (by omega)
    rw [e2]
  case cD.cD j j' =>
    simp only [Hol, Non, hD, nD] at h h'
    have := PC_spec N1 M1 j; have := PC_spec N1 M1 j'
    push_cast at h h'
    have e1 : j = j' := by omega
    rw [e1]
  case cX.cX j j' =>
    simp only [Hol, Non, hX, nX] at h h'
    have := PC_spec N1 M1 j; have := PC_spec N1 M1 j'
    push_cast at h h'
    have e1 : j = j' := by omega
    rw [e1]
  all_goals rfl

/-- C0 is outside the open box of the arithmetic system -/
theorem non_out (hc : Cl N1 k t y) {c : Ix0} (h : Non N1 M1 k t y z c) : 2 * (N1 : ℤ) ≤ y ∨ (M1 : ℤ) ≤ z := by
  have p := non_pl hc h
  cases c <;> simp only [Pl] at p
  case rdom j s => have := PR_spec N1 M1 j; omega
  case rD j => have := PR_spec N1 M1 j; omega
  case rX j => have := PR_spec N1 M1 j; omega
  case cdom j s => have := PC_spec (N1 + k) M1 j; omega
  case cD j => have := PC_spec N1 M1 j; omega
  case cX j => have := PC_spec N1 M1 j; omega
  all_goals omega

/-- the holes of C0 are outside the closed box -/
theorem hol_out (hc : Cl N1 k t y) {c : Ix0} (h : Hol N1 M1 k t y z c) : 2 * (N1 : ℤ) < y ∨ (M1 : ℤ) < z := by
  have p := non_pl hc (hol_non h)
  cases c <;> simp only [Pl] at p
  case rdom j s => have := PR_spec N1 M1 j; simp only [Hol, hD] at h; push_cast at h; omega
  case rD j => have := PR_spec N1 M1 j; omega
  case rX j => have := PR_spec N1 M1 j; omega
  case cdom j s => have := PC_spec (N1 + k) M1 j; simp only [Hol, hC] at h; push_cast at h; omega
  case cD j => have := PC_spec N1 M1 j; omega
  case cX j => have := PC_spec N1 M1 j; omega
  all_goals omega

end PT4.Arith
