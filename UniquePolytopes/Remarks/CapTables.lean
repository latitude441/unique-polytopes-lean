/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PaperForms.CapTable
public import Library.PaperForms.IntegerPoints
public import Library.GridForms.EdgeFacets

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Table 3.2 (hole residues), Table 9.1 (functions and rims), Section 12 ((G1) fails for `P(a,b)`).

HAND PROOF. `table_3_2`. Lemma 3.1 (`lem_holes`) gives the hole of each cap as a set of cells `(i+k, j+l)`. The residue of this cell is `(i - 5j) + k - 5l`. Put in the pairs `(k,l)`.
`table_9_1`. With `s = x - i`, `t = z - j`, the seven equations are `s(s-1) + 2t² = 2`, `2s² + t(t-1) = 2`, `s² + 3t² = 4`, `3s² + t² = 4`, `15s² + t² = 64`, `15s² + 4t² = 256`, `s² + 15t² = 64`.
Each has finitely many integer solutions; `|s|, |t| ≤ 3` in the first four and `≤ 8` in the last three, and the list of solutions is the printed one (one finite check
for one concrete equation each, uniform in `i`, `j`).
`g1_fails`. In the copy `(i,j)` both caps `W_1`, `W_2` are negative at the cell with the local coordinates `(0,1)`. The two caps are different. So the second part of (G1) fails.

FIDELITY. Printed (Table 3.2): "caps in C / residue of the place / residues of the cells in the holes: $X(i,j)$, $0$, $-5,-1,0,1,5$; $X'(i,j)$, $8$, $3,7,8,9,13$; $D(i,j)$, $19$ and $22$,
$19,20$ and $22,23$; $D'(i,j)$, $16$ and $31$, $11,16$ and $26,31$; $O(i,j)$ with $(i,j)\in T$, odd, from $37$ to $n-11$, the same". Lean (`table_3_2`): for a place with the residue of
the second column, the set of the residues of the hole cells is the set of the third column, modulo `n`.
Printed (Table 9.1): the functions and the rim cells of `D, D', X, X', L_1, L_2, L_3`. Lean (`table_9_1`): at integers `x`, `z` the printed function (`fD`, ..., `fL3`) is 0 if and only if
`(x - i, z - j)` is one of the printed rim places, both directions.
Printed (Section 12): "The caps $W_1$ and $W_2$ of a copy have common hole cells, so (G1) does not hold." Lean (`g1_fails`): for `a, b ≥ 1` the two caps of each copy are different and
have a common hole cell, and `G1` is false for the caps of `P(a,b)`. In Lean the caps of a copy have the numbers 0 to 5; `W_1` and `W_2` are the numbers 4 and 5.

Fidelity (verdict of a reader who did not write the file): `table_3_2` SAME; `table_9_1` SAME; `g1_fails` SAME (it states at least one common hole cell; the paper has the plural).
-/

namespace UniquePolytopes.Text

section table32
open PT4.Cap (Cl)
open PT4.Lnk (capPt)
open PT4.PapForm (phi)
variable {n : ℕ}

/-- the residue of a cell -/
def residue (s : Cl n) : ZMod n := s.1 - 5 * s.2

/-- the residues of the cells in the hole of the cap `w` -/
def holeResidues (w : Fin 4 → ℝ) : Set (ZMod n) := residue '' {s : Cl n | phi s w < 0}

/-- Table 3.2, third column. -/
theorem table_3_2 (hn : 42 ≤ n) (h5 : n.Coprime 5) (i j : ZMod n) :
    (residue (i, j) = 0 → holeResidues (capPt .X (i, j)) = ({-5, -1, 0, 1, 5} : Set (ZMod n))) ∧
    (residue (i, j) = 8 → holeResidues (capPt .X' (i, j)) = ({3, 7, 8, 9, 13} : Set (ZMod n))) ∧
    (residue (i, j) = 19 → holeResidues (capPt .D (i, j)) = ({19, 20} : Set (ZMod n))) ∧
    (residue (i, j) = 22 → holeResidues (capPt .D (i, j)) = ({22, 23} : Set (ZMod n))) ∧
    (residue (i, j) = 16 → holeResidues (capPt .D' (i, j)) = ({11, 16} : Set (ZMod n))) ∧
    (residue (i, j) = 31 → holeResidues (capPt .D' (i, j)) = ({26, 31} : Set (ZMod n))) ∧
    holeResidues (capPt .O (i, j)) = {residue (i, j)} := by
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩, ⟨h6, -⟩⟩ := PL.U1.lem_holes hn h5 i j
  unfold holeResidues residue
  rw [h1, h2, h3, h4, h6]
  simp only [Set.image_insert_eq, Set.image_singleton]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, trivial⟩ <;>
    (have e : i = _ + 5 * j := sub_eq_iff_eq_add.1 h
     subst e; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; ring_nf; try tauto)
end table32

section table91
open PT4.PapForm PaperU

/-- Table 9.1: the rim cells of the seven caps. -/
theorem table_9_1 (i j x z : ℤ) :
    (fD i j x z = 0 ↔ (x - i, z - j) ∈ ([(0, 1), (0, -1), (1, 1), (1, -1), (-1, 0), (2, 0)] : List (ℤ × ℤ))) ∧
    (fD' i j x z = 0 ↔ (x - i, z - j) ∈ ([(1, 0), (-1, 0), (1, 1), (-1, 1), (0, -1), (0, 2)] : List (ℤ × ℤ))) ∧
    (fX i j x z = 0 ↔ (x - i, z - j) ∈ ([(1, 1), (1, -1), (-1, 1), (-1, -1), (2, 0), (-2, 0)] : List (ℤ × ℤ))) ∧
    (fX' i j x z = 0 ↔ (x - i, z - j) ∈ ([(1, 1), (1, -1), (-1, 1), (-1, -1), (0, 2), (0, -2)] : List (ℤ × ℤ))) ∧
    (fL1 i j x z = 0 ↔ (x - i, z - j) ∈ ([(0, 8), (0, -8), (1, 7), (1, -7), (-1, 7), (-1, -7), (2, 2), (2, -2), (-2, 2), (-2, -2)] : List (ℤ × ℤ))) ∧
    (fL2 i j x z = 0 ↔ (x - i, z - j) ∈ ([(0, 8), (0, -8), (2, 7), (2, -7), (-2, 7), (-2, -7), (4, 2), (4, -2), (-4, 2), (-4, -2)] : List (ℤ × ℤ))) ∧
    (fL3 i j x z = 0 ↔ (x - i, z - j) ∈ ([(8, 0), (-8, 0), (7, 1), (7, -1), (-7, 1), (-7, -1), (2, 2), (2, -2), (-2, 2), (-2, -2)] : List (ℤ × ℤ))) := by
  obtain ⟨s, rfl⟩ : ∃ s, x = i + s := ⟨x - i, by ring⟩
  obtain ⟨t, rfl⟩ : ∃ t, z = j + t := ⟨z - j, by ring⟩
  simp only [add_sub_cancel_left]
  have b : ∀ {u : ℤ} {c : ℕ}, u ^ 2 ≤ (c : ℤ) ^ 2 → -(c : ℤ) ≤ u ∧ u ≤ c := fun {u c} h => abs_le.1 (abs_le_of_sq_le_sq h (by positivity))
  have e1 : fD i j ((i + s : ℤ) : ℝ) ((j + t : ℤ) : ℝ) = 0 ↔ s * (s - 1) + 2 * t ^ 2 = 2 := by
    rw [← @Int.cast_inj ℝ]; simp only [fD]; push_cast; constructor <;> intro h <;> linarith
  have e2 : fD' i j ((i + s : ℤ) : ℝ) ((j + t : ℤ) : ℝ) = 0 ↔ 2 * s ^ 2 + t * (t - 1) = 2 := by
    rw [← @Int.cast_inj ℝ]; simp only [fD']; push_cast; constructor <;> intro h <;> linarith
  have e3 : fX i j ((i + s : ℤ) : ℝ) ((j + t : ℤ) : ℝ) = 0 ↔ s ^ 2 + 3 * t ^ 2 = 4 := by
    rw [← @Int.cast_inj ℝ]; simp only [fX]; push_cast; constructor <;> intro h <;> linarith
  have e4 : fX' i j ((i + s : ℤ) : ℝ) ((j + t : ℤ) : ℝ) = 0 ↔ 3 * s ^ 2 + t ^ 2 = 4 := by
    rw [← @Int.cast_inj ℝ]; simp only [fX']; push_cast; constructor <;> intro h <;> linarith
  have e5 : fL1 i j ((i + s : ℤ) : ℝ) ((j + t : ℤ) : ℝ) = 0 ↔ 15 * s ^ 2 + t ^ 2 = 64 := by
    rw [← @Int.cast_inj ℝ]; simp only [fL1]; push_cast; constructor <;> intro h <;> linarith
  have e6 : fL2 i j ((i + s : ℤ) : ℝ) ((j + t : ℤ) : ℝ) = 0 ↔ 15 * s ^ 2 + 4 * t ^ 2 = 256 := by
    rw [← @Int.cast_inj ℝ]; simp only [fL2]; push_cast; constructor <;> intro h <;> linarith
  have e7 : fL3 i j ((i + s : ℤ) : ℝ) ((j + t : ℤ) : ℝ) = 0 ↔ s ^ 2 + 15 * t ^ 2 = 64 := by
    rw [← @Int.cast_inj ℝ]; simp only [fL3]; push_cast; constructor <;> intro h <;> linarith
  rw [e1, e2, e3, e4, e5, e6, e7]
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  case refine_1 | refine_3 | refine_5 | refine_7 =>
    obtain ⟨a1, a2⟩ := b (u := s) (c := 3) (by push_cast; nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg (s - 1), sq_nonneg (t - 1)])
    obtain ⟨a3, a4⟩ := b (u := t) (c := 3) (by push_cast; nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg (s - 1), sq_nonneg (t - 1)])
    push_cast at a1 a2 a3 a4
    interval_cases s <;> interval_cases t <;> first | (exfalso; omega) | decide
  case refine_9 | refine_11 | refine_13 =>
    obtain ⟨a1, a2⟩ := b (u := s) (c := 8) (by push_cast; nlinarith [sq_nonneg s, sq_nonneg t])
    obtain ⟨a3, a4⟩ := b (u := t) (c := 8) (by push_cast; nlinarith [sq_nonneg s, sq_nonneg t])
    push_cast at a1 a2 a3 a4
    interval_cases s <;> interval_cases t <;> first | (exfalso; omega) | decide
  all_goals
    intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    first
    | (rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num; done)
    | (rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num; done)
end table91

section g1fails
open PT4.Arith PT4.PapForm PT4.Acn PT4.Red

/-- The caps `W₁`, `W₂` of each copy have a common hole cell, so (G1) fails for `P(a,b)`. -/
theorem g1_fails (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ (i : Fin a) (j : Fin b), (cpy i j 4).1 ≠ (cpy i j 5).1 ∧ ∃ t r, t < nn (17 * a + 1) ∅ ∧ r < mm (14 * b + 1) ∧
      (cpy i j 4).1.F (col (17 * a + 1) ∅ t) (row r) < 0 ∧ (cpy i j 5).1.F (col (17 * a + 1) ∅ t) (row r) < 0) ∧
    ¬ G1 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) := by
  have key : ∀ (i : Fin a) (j : Fin b), (cpy i j 4).1 ≠ (cpy i j 5).1 ∧ ∃ t r, t < nn (17 * a + 1) ∅ ∧ r < mm (14 * b + 1) ∧
      (cpy i j 4).1.F (col (17 * a + 1) ∅ t) (row r) < 0 ∧ (cpy i j 5).1.F (col (17 * a + 1) ∅ t) (row r) < 0 := by
    intro i j
    have h1 := i.isLt
    have h2 := j.isLt
    refine ⟨fun h => ?_, 12 + 17 * i, 7 + 14 * j, ?_, ?_, ?_, ?_⟩
    · have := gad_ne (a := a) (b := b) (i, j, 5) (i, j, 4) 1 (by rw [one_smul]; exact congrArg Ell.vec h)
      simp at this
    · simp only [nn, Finset.card_empty]; omega
    · simp only [mm]; omega
    all_goals
      rw [col0 (by simp only [nn, Finset.card_empty]; omega)]
      first
      | (refine lt_of_eq_of_lt (gad_int (a := a) (b := b) (i, j, 4) 0 1 (by push_cast; ring) (by push_cast; ring)) ?_; exact_mod_cast (by decide : Pz 4 0 1 < 0))
      | (refine lt_of_eq_of_lt (gad_int (a := a) (b := b) (i, j, 5) 0 1 (by push_cast; ring) (by push_cast; ring)) ?_; exact_mod_cast (by decide : Pz 5 0 1 < 0))
  refine ⟨key, fun h => ?_⟩
  obtain ⟨h1, t, r, ht, hr, h2, h3⟩ := key ⟨0, ha⟩ ⟨0, hb⟩
  exact h.2.1 _ (cpy _ _ 4).2 _ (cpy _ _ 5).2 h1 t r ht hr ⟨h2, h3⟩
end g1fails

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.table_3_2
#print axioms UniquePolytopes.Text.table_9_1
#print axioms UniquePolytopes.Text.g1_fails
