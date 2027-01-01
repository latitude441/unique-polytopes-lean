/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 12: the printed numbers in the proof of Lemma 12.2

## Hand proof

All claims are on six given polynomials with integer coefficients, so each one is a finite computation.

`centres`, `boundary_minimum`. Each cap is A(x - x0)^2 + C(z - z0)^2 + const with A, C > 0. The centres (x0, z0) are (-201/34, 51/13), (-39/38, 349/54), (41/14, -15/8), (-7/3, -19/10), (1, 1141/578), (0, 5/2), and they are in the box. On
the line x = b the cap has the least value A(b - x0)^2 + const, and on z = b the least value C(b - z0)^2 + const. The smallest of these 24 numbers is 59/4: the cap R_4 has it at (-7/3, -11/2).

`sums_minimum`. Each of the ten functions is again a sum of two squares and a constant, with the centre in the list `tenCentre`. The smallest of the ten constants is 16539/2404, the value of 4R_1 + W_1 at (-3/2, 3589/1202).

`cells_and_edges`. The integer points of the box are -10 ≤ x ≤ 5 and -5 ≤ z ≤ 8, so 16 · 14 = 224 points. The horizontal grid edges with an end among them start at -11 ≤ k ≤ 5, so there are 17 · 14 = 238, and there are 16 · 15 = 240 vertical
ones. 238 + 240 = 478.

`rim_minima`, `determinants`, `sign_changes`: evaluation at the listed cells, points and edges.

`coincidences`. Let both caps of a pair have the value 0 at a point inside a grid edge. By Lemma 12.2 (d) the point is one of s_1, …, s_7 and the edge is horizontal. The table of the values gives the points at which both caps of the pair are 0.

## Fidelity statement

Printed (Section 12, proof of Lemma 12.2):

"Completing squares puts all six centres inside the box, and the least value of a cap on the four boundary lines is 59/4." — `centres`, `boundary_minimum`

"The least of the minima of the ten functions in (e) is 16539/2404." — `sums_minimum`

"Substitution on the 224 enclosed integer cells gives the listed rims. Over their union with {(-3,1),(4,1)} the respective minima are (0,0,0,0,120,36)." — `cells_and_edges`, `rim_minima` (the listed rims themselves are Lemma 12.2 (b))

"Evaluating (1,x,z,z²) at each cap's first four listed zeros (rim cells for R_i, points in (c) for W_i) gives determinants 102, -38, -42, 144, 108/5, -168/5 in table order." — `determinants`

"For the other six pairs we consider the 478 grid edges pq with at least one end among the 224 cells. We count the edges on which both caps of the pair change sign, and we compare the parameters F(p)/(F(p)-F(q)) of their zeros." The table has
the edges 2, 2, 3, 4, 2, 6 and the coincidences ∅, s_6, s_7, s_4, s_5, {s_1,s_2,s_3} for R_1R_2, R_1W_2, R_2W_2, R_3W_1, R_4W_1, W_1W_2. — `cells_and_edges`, `sign_changes`, `coincidences`

Lean: `Cap 0, …, Cap 5` are R_1, …, R_4, W_1, W_2 and the points s_1, …, s_7 have the numbers 0, …, 6, as in Lemma 12.2. `Pz` is the cap with integer values at integer cells (`Cap_Pz`). The values at a point s_ν are the values F[e] of (12.5),
also for the four functions 1, x, z, z². For W_1 the first four points are s_1, s_2, s_3, s_4, for W_2 they are s_1, s_2, s_3, s_6. "Change sign" is: the product of the values at the two ends is negative. "Coincidence" is: a point inside a grid
edge at which both caps have the value 0; `coincidences` is for all grid edges, not only for the 478.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `centres`, `boundary_minimum`, `sums_minimum`, `cells_and_edges`, `rim_minima`, `determinants`, `sign_changes` : SAME.
* `coincidences` : STRONGER: it holds for all grid edges, not only for the 478, and it is an "if and only if".
-/

namespace UniquePolytopes.Text

open PL.U3
open PT4.Acn (Pz)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- The centres of the six caps. -/
noncomputable def capCentre : Fin 6 → ℝ × ℝ :=
  ![(-201 / 34, 51 / 13), (-39 / 38, 349 / 54), (41 / 14, -15 / 8), (-7 / 3, -19 / 10), (1, 1141 / 578), (0, 5 / 2)]

/-- Each cap has its least value at its centre, and the centre is in the open box. -/
theorem centres (i : Fin 6) : (∀ x z, Cap i (capCentre i).1 (capCentre i).2 ≤ Cap i x z) ∧
    -11 < (capCentre i).1 ∧ (capCentre i).1 < 6 ∧ -(11 / 2) < (capCentre i).2 ∧ (capCentre i).2 < 17 / 2 := by
  refine ⟨fun x z => ?_, ?_⟩
  · have X := sq_nonneg (x - (capCentre i).1)
    have Z := sq_nonneg (z - (capCentre i).2)
    fin_cases i <;> simp [Cap, capCentre] at X Z ⊢ <;> nlinarith only [X, Z]
  · fin_cases i <;> simp [capCentre] <;> norm_num

/-- The least value of a cap on the four boundary lines of the box is 59/4. -/
theorem boundary_minimum : IsLeast {y : ℝ | ∃ (i : Fin 6) (x z : ℝ), (x = -11 ∨ x = 6 ∨ z = -(11 / 2) ∨ z = 17 / 2) ∧ y = Cap i x z} (59 / 4) := by
  constructor
  · exact ⟨3, -7 / 3, -(11 / 2), by simp, by simp [Cap]; norm_num⟩
  · rintro _ ⟨i, x, z, h, rfl⟩
    have X := sq_nonneg (x - (capCentre i).1)
    have Z := sq_nonneg (z - (capCentre i).2)
    rcases h with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [Cap, capCentre] at X Z ⊢ <;> nlinarith only [X, Z]

/-- The ten functions of Lemma 12.2 (e). -/
noncomputable def ten (x z : ℝ) : Fin 10 → ℝ :=
  ![Cap 0 x z + Cap 2 x z, Cap 0 x z + 3 * Cap 3 x z, 4 * Cap 0 x z + Cap 4 x z, Cap 1 x z + Cap 2 x z, Cap 1 x z + Cap 3 x z,
    2 * Cap 1 x z + Cap 4 x z, Cap 2 x z + Cap 3 x z, 2 * Cap 2 x z + Cap 5 x z, 3 * Cap 3 x z + Cap 5 x z, Cap 0 x z + Cap 1 x z + Cap 5 x z]

/-- The points at which the ten functions have their least values. -/
noncomputable def tenCentre : Fin 10 → ℝ × ℝ :=
  ![(-10 / 3, 291 / 86), (-453 / 142, 185 / 62), (-3 / 2, 3589 / 1202), (1 / 26, 1017 / 178), (-123 / 74, 257 / 43),
    (81 / 158, 3235 / 902), (-43 / 50, -49 / 26), (41 / 54, 45 / 74), (-63 / 47, 2 / 3), (-30 / 19, 49 / 10)]

/-- Each of the ten functions has a least value, and the least of these ten numbers is 16539/2404. -/
theorem sums_minimum : (∀ j x z, ten (tenCentre j).1 (tenCentre j).2 j ≤ ten x z j) ∧
    IsLeast (Set.range fun j => ten (tenCentre j).1 (tenCentre j).2 j) (16539 / 2404) := by
  refine ⟨fun j x z => ?_, ⟨2, ?_⟩, ?_⟩
  · have X := sq_nonneg (x - (tenCentre j).1)
    have Z := sq_nonneg (z - (tenCentre j).2)
    fin_cases j <;> simp [ten, Cap, tenCentre] at X Z ⊢ <;> nlinarith only [X, Z]
  · simp [ten, Cap, tenCentre]; norm_num
  · rintro _ ⟨j, rfl⟩
    fin_cases j <;> simp [ten, Cap, tenCentre] <;> norm_num

/-- The integer cells in the open box. -/
def boxCells : Finset (ℤ × ℤ) := Finset.Icc (-10) 5 ×ˢ Finset.Icc (-5) 8

/-- The horizontal grid edges (k,l),(k+1,l) with an end in the box, given by (k,l). -/
def hEdges : Finset (ℤ × ℤ) := Finset.Icc (-11) 5 ×ˢ Finset.Icc (-5) 8

/-- The vertical grid edges (k,l),(k,l+1) with an end in the box, given by (k,l). -/
def vEdges : Finset (ℤ × ℤ) := Finset.Icc (-10) 5 ×ˢ Finset.Icc (-6) 8

/-- The open box contains 224 integer cells, and 478 grid edges have at least one end among them. -/
theorem cells_and_edges :
    (∀ u v : ℤ, (u, v) ∈ boxCells ↔ -11 < (u : ℝ) ∧ (u : ℝ) < 6 ∧ -(11 / 2 : ℝ) < v ∧ (v : ℝ) < 17 / 2) ∧ boxCells.card = 224 ∧
    (∀ k l : ℤ, (k, l) ∈ hEdges ↔ (k, l) ∈ boxCells ∨ (k + 1, l) ∈ boxCells) ∧
    (∀ k l : ℤ, (k, l) ∈ vEdges ↔ (k, l) ∈ boxCells ∨ (k, l + 1) ∈ boxCells) ∧ hEdges.card + vEdges.card = 478 := by
  refine ⟨fun u v => ?_, by decide +kernel, fun k l => ?_, fun k l => ?_, by decide +kernel⟩
  · simp only [boxCells, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩
      have a' : (-10 : ℝ) ≤ u := by exact_mod_cast a
      have b' : (u : ℝ) ≤ 5 := by exact_mod_cast b
      have c' : (-5 : ℝ) ≤ v := by exact_mod_cast c
      have d' : (v : ℝ) ≤ 8 := by exact_mod_cast d
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨a, b, c, d⟩
      have a' : (-11 : ℤ) < u := by exact_mod_cast a
      have b' : u < (6 : ℤ) := by exact_mod_cast b
      have c' : (-6 : ℤ) < v := by exact_mod_cast (by linarith : (-6 : ℝ) < v)
      have d' : v < (9 : ℤ) := by exact_mod_cast (by linarith : (v : ℝ) < 9)
      omega
  · simp only [boxCells, hEdges, Finset.mem_product, Finset.mem_Icc]; omega
  · simp only [boxCells, vEdges, Finset.mem_product, Finset.mem_Icc]; omega

/-- The union of the six rims and the two cells (-3,1), (4,1). -/
def rimCells : Finset (ℤ × ℤ) := (Finset.univ.biUnion fun i => (Rim i).toFinset) ∪ {(-3, 1), (4, 1)}

/-- The least values of the six caps over the union of the rims with (-3,1), (4,1) are 0, 0, 0, 0, 120, 36. -/
theorem rim_minima (i : Fin 6) : IsLeast {y : ℝ | ∃ p ∈ rimCells, y = Cap i p.1 p.2} ((![0, 0, 0, 0, 120, 36] : Fin 6 → ℝ) i) := by
  have low : ∀ i : Fin 6, ∀ p ∈ rimCells, (![0, 0, 0, 0, 120, 36] : Fin 6 → ℤ) i ≤ Pz i p.1 p.2 := by decide +kernel
  have att : ∀ i : Fin 6, ∃ p ∈ rimCells, (![0, 0, 0, 0, 120, 36] : Fin 6 → ℤ) i = Pz i p.1 p.2 := by decide +kernel
  have cast : (![0, 0, 0, 0, 120, 36] : Fin 6 → ℝ) i = (((![0, 0, 0, 0, 120, 36] : Fin 6 → ℤ) i : ℤ) : ℝ) := by fin_cases i <;> simp
  rw [cast]
  constructor
  · obtain ⟨p, hp, h⟩ := att i
    exact ⟨p, hp, by rw [Cap_Pz, h]⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [Cap_Pz]
    exact_mod_cast low i p hp

/-- The four functions 1, x, z, z². -/
def fourFunctions : Fin 4 → ℝ → ℝ → ℝ := ![fun _ _ => 1, fun x _ => x, fun _ z => z, fun _ z => z ^ 2]

/-- The first four listed rim cells of R_1, …, R_4. -/
def firstRim (i : Fin 4) (k : Fin 4) : ℤ × ℤ := (Rim (i.castLE (by norm_num))).getD k (0, 0)

/-- The first four listed zeros of W_1 are s_1, s_2, s_3, s_4 and those of W_2 are s_1, s_2, s_3, s_6. -/
def firstPoint : Fin 2 → Fin 4 → Fin 7 := ![![0, 1, 2, 3], ![0, 1, 2, 5]]

/-- The six determinants. -/
theorem determinants :
    (∀ i : Fin 4, (Matrix.of fun k j => fourFunctions j (firstRim i k).1 (firstRim i k).2).det = (![102, -38, -42, 144] : Fin 4 → ℝ) i) ∧
    ∀ i : Fin 2, (Matrix.of fun k j => edgeH (fourFunctions j) (sK (firstPoint i k)) (sL (firstPoint i k)) (sT (firstPoint i k))).det = (![108 / 5, -168 / 5] : Fin 2 → ℝ) i := by
  constructor
  · intro i
    fin_cases i <;> rw [Matrix.det_succ_row_zero] <;>
      simp [Fin.sum_univ_succ, Matrix.det_fin_three, fourFunctions, firstRim, Rim, Fin.succAbove, Matrix.submatrix] <;> norm_num
  · intro i
    fin_cases i <;> rw [Matrix.det_succ_row_zero] <;>
      simp [Fin.sum_univ_succ, Matrix.det_fin_three, fourFunctions, firstPoint, edgeH, sK, sL, sT, Fin.succAbove, Matrix.submatrix] <;> norm_num

/-- The six pairs R_1R_2, R_1W_2, R_2W_2, R_3W_1, R_4W_1, W_1W_2. -/
def pairs : Fin 6 → Fin 6 × Fin 6 := ![(0, 1), (0, 5), (1, 5), (2, 4), (3, 4), (4, 5)]

/-- The numbers of the edges among the 478 on which both caps of the pair change the sign: 2, 2, 3, 4, 2, 6. -/
theorem sign_changes (r : Fin 6) :
    (hEdges.filter fun e => Pz (pairs r).1 e.1 e.2 * Pz (pairs r).1 (e.1 + 1) e.2 < 0 ∧ Pz (pairs r).2 e.1 e.2 * Pz (pairs r).2 (e.1 + 1) e.2 < 0).card +
    (vEdges.filter fun e => Pz (pairs r).1 e.1 e.2 * Pz (pairs r).1 e.1 (e.2 + 1) < 0 ∧ Pz (pairs r).2 e.1 e.2 * Pz (pairs r).2 e.1 (e.2 + 1) < 0).card =
      (![2, 2, 3, 4, 2, 6] : Fin 6 → ℕ) r := by
  revert r; decide +kernel

/-- The coincidences: none, s_6, s_7, s_4, s_5, and s_1, s_2, s_3. -/
def coincide : Fin 6 → Finset (Fin 7) := ![∅, {5}, {6}, {3}, {4}, {0, 1, 2}]

/-- The points inside grid edges at which both caps of a pair have the value 0. -/
theorem coincidences (r : Fin 6) (k l : ℤ) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    ((edgeH (Cap (pairs r).1) k l t = 0 ∧ edgeH (Cap (pairs r).2) k l t = 0) ↔ ∃ s ∈ coincide r, k = sK s ∧ l = sL s ∧ t = sT s) ∧
    ¬ (edgeV (Cap (pairs r).1) k l t = 0 ∧ edgeV (Cap (pairs r).2) k l t = 0) := by
  obtain ⟨-, -, ⟨val, -⟩, two, -⟩ := UniquePolytopes.lem_gadget
  have ne : ∀ r, (pairs r).1 ≠ (pairs r).2 := by decide
  obtain ⟨H, V⟩ := two _ _ (ne r) k l t h0 h1
  refine ⟨⟨fun ⟨a, b⟩ => ?_, ?_⟩, V⟩
  · obtain ⟨s, rfl, rfl, rfl⟩ := H a b
    rw [val] at a b
    refine ⟨s, ?_, rfl, rfl, rfl⟩
    clear H V h0 h1
    fin_cases r <;> fin_cases s <;> simp [pairs, Val, coincide] at a b ⊢
  · rintro ⟨s, hs, rfl, rfl, rfl⟩
    rw [val, val]
    clear H V h0 h1
    fin_cases r <;> fin_cases s <;> simp [pairs, Val, coincide] at hs ⊢

end UniquePolytopes.Text

#print axioms UniquePolytopes.Text.centres
#print axioms UniquePolytopes.Text.boundary_minimum
#print axioms UniquePolytopes.Text.sums_minimum
#print axioms UniquePolytopes.Text.cells_and_edges
#print axioms UniquePolytopes.Text.rim_minima
#print axioms UniquePolytopes.Text.determinants
#print axioms UniquePolytopes.Text.sign_changes
#print axioms UniquePolytopes.Text.coincidences
