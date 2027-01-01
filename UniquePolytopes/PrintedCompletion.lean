/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.PrintedCompletion

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Theorem 10.2 with the printed set C₀

The paper states that there is a finite set C₀ of rigid caps, and then it describes this set in the subsection on the caps in C₀. `UniquePolytopes.thm_completion` says only that some set C₀ exists, and its proof uses a set in which the rows of the caps D'_x depend on the number of the column. The theorem `thm_completion_printed` of this file is the same statement for the set that the paper describes. `printed_caps` and `printed_blocks` compare the Lean set with the printed formulas.

HAND PROOF AND FIDELITY. They are in the heading of `Library/LocalSystems/PrintedCompletion.lean`. -/

open PT4.PapLay
open PT4.Arith (Ell nn mm col)

namespace UniquePolytopes

section
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset Ell}

/-- **Theorem 10.2, for the printed set C₀.** The completion of an arithmetic system.
Printed words: "Let an arithmetic system be given. There is a finite set C₀ of rigid caps such that the set C = C₀ ∪ C₁ satisfies (G1) to (G4), and the polytope P(C) is projectively unique. For each subfield L of R, the polytope P(C) has a realization over L if and only if Y ⊂ L."
STATEMENT IN WORDS. Let (N₁, M₁, Y, C₁) be an arithmetic system. The set C₀ of the paper (`PT4.PapForm.C0`: the row services, the column services and the three level caps) is a finite set of rigid caps. Its union C with C₁ satisfies (G1), (G2), (G3), (G4) for the columns 0, ..., N₁ + 100 and Y and the rows 0, ..., M₁ + 100. A polytope P(C) exists. Each P(C) is projectively unique, and for each subfield L of R there is a polytope with the same face lattice and with all coordinates of the vertices in L if and only if each number of Y is in L.
HAND PROOF. Lemma 10.3 gives the rigid caps and (G1) to (G4), and Lemma 8.1 gives P(C). Let Q be a polytope with the face lattice of P(C). The caps in C₀ force the integer columns and rows (Proposition 9.1), (A4) forces the columns in Y, and Proposition 8.2 (c) gives the projective map. If Y ⊂ L, then the functions v_t, u_r and, by rigidity, positive multiples of the caps have coefficients in L, and a form with rational coefficients that is positive at all these functions gives a realization over L. If Q has coordinates in L, then the linear relations between the sides at the columns N₁, ..., N₁ + 4 and the sides at y give that y is in L. All steps are in the heading of the library file.
FIDELITY. The only hypothesis is `System`, the printed definition of an arithmetic system with (A1) to (A4). The first clause says that the finite set C₀ has exactly the elements of the printed set. -/
theorem thm_completion_printed (hs : System N1 M1 Y C₁) :
    ∃ C₀ C : Finset Ell, (C₀ : Set Ell) = PT4.PapForm.C0 N1 M1 Y ∧ (∀ w, w ∈ C ↔ w ∈ C₀ ∨ w ∈ C₁) ∧ (∀ w ∈ C₀, IsCap w ∧ Rigid (nn N1 Y) (mm M1) (col N1 Y) row w) ∧
      G1 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G2 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G3 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G4 (nn N1 Y) (mm M1) (col N1 Y) row C ∧
      (∃ p, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p) ∧
      ∀ p, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p → PU6.ProjectivelyUnique p ∧
        ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), PU6.IsPolytope w ∧ PU6.CombEquiv p w ∧ ∀ i j, w i j ∈ L) ↔ ∀ y ∈ Y, y ∈ L := by
  have f := (PT4.PapForm.lemma_10_3 (PT4.LocSys.dat_of hs) hs.A1).1.1
  obtain ⟨C, hC⟩ := PT4.LocSys.exists_union hs
  obtain ⟨a, b⟩ := PT4.LocSys.completion_printed_set hs hC
  exact ⟨f.toFinset, C, f.coe_toFinset, fun w => by rw [hC, Set.Finite.mem_toFinset], fun w hw => a w (f.mem_toFinset.1 hw), b⟩

/-- The caps of the Lean set C₀ are the functions of the paper.
STATEMENT IN WORDS. Let x be the column with the number t, let x⁻, x⁺ be the columns with the numbers t - 1, t + 1, and let j be an integer ≥ 0. Then the cap D'_x(j) of the Lean set (`Dcol`) is the function (y - x⁻)(y - x⁺)/((x - x⁻)(x⁺ - x)) + (z - j)(z - j - 1)/2 of formula (10.1). And for all i, j the caps D, D', X, X' and the level caps with the centre (i, j) are the functions of Table 9.1.
HAND PROOF. Complete the squares. FIDELITY. In the set C₀ only columns occur that are not the first and not the last one; for them x⁻ < x < x⁺, and the quotient is a true quotient. -/
theorem printed_caps :
    (∀ t j : ℕ, ∀ y z : ℝ, (PT4.PapForm.Dcol N1 Y t j).F y z =
      (y - col N1 Y (t - 1)) * (y - col N1 Y (t + 1)) / ((col N1 Y t - col N1 Y (t - 1)) * (col N1 Y (t + 1) - col N1 Y t)) + 1 / 2 * (z - j) * (z - j - 1)) ∧
    ∀ i j x z : ℝ, (PT4.Arith.eD i j).F x z = 1 / 2 * (x - i) * (x - i - 1) + (z - j) ^ 2 - 1 ∧ (PT4.Arith.eD' i j).F x z = (x - i) ^ 2 - 1 + 1 / 2 * (z - j) * (z - j - 1) ∧
      (PT4.Arith.eX i j).F x z = 1 / 3 * ((x - i) ^ 2 - 1) + (z - j) ^ 2 - 1 ∧ (PT4.Arith.eX' i j).F x z = (x - i) ^ 2 - 1 + 1 / 3 * ((z - j) ^ 2 - 1) ∧
      (⟨15, 1, 64, i, j⟩ : Ell).F x z = 15 * (x - i) ^ 2 + (z - j) ^ 2 - 64 ∧ (⟨15, 4, 256, i, j⟩ : Ell).F x z = 15 * (x - i) ^ 2 + 4 * (z - j) ^ 2 - 256 ∧
      (⟨1, 15, 64, i, j⟩ : Ell).F x z = (x - i) ^ 2 + 15 * (z - j) ^ 2 - 64 := by
  constructor
  · intro t j y z
    simp only [PT4.PapForm.Dcol, PT4.Arith.eC, PT4.Arith.Ell.F]
    generalize (col N1 Y t - col N1 Y (t - 1)) * (col N1 Y (t + 1) - col N1 Y t) = K
    ring
  · intro i j x z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [PT4.Arith.eD, PT4.Arith.eD', PT4.Arith.eX, PT4.Arith.eX', PT4.Arith.Ell.F] <;> ring

/-- The rule for the blocks in the Lean set C₀ is the printed rule: for a row j, p = N₁ + 60 if M₁ + 57 ≤ j ≤ M₁ + 97 and p = N₁ if not; for a column x, q = M₁ + 60 if N₁ - 3 ≤ x ≤ N₁ + 37 and q = M₁ if not. The number q depends on the value x and not on the number of the column. HAND PROOF. These are the definitions of `pj` and `qx`. -/
theorem printed_blocks : (∀ j : ℕ, (M1 + 57 ≤ j ∧ j ≤ M1 + 97 → PT4.PapForm.pj N1 M1 j = N1 + 60) ∧ (¬ (M1 + 57 ≤ j ∧ j ≤ M1 + 97) → PT4.PapForm.pj N1 M1 j = N1)) ∧
    ∀ x : ℝ, ((N1 : ℝ) - 3 ≤ x ∧ x ≤ N1 + 37 → PT4.PapForm.qx N1 M1 x = M1 + 60) ∧ (¬ ((N1 : ℝ) - 3 ≤ x ∧ x ≤ N1 + 37) → PT4.PapForm.qx N1 M1 x = M1) :=
  ⟨fun _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩, fun _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩⟩

end

end UniquePolytopes
