/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.ShortPaper.Main

@[expose] public section

/-! The proofs of the statements of `Challenge.lean`. -/

namespace Palomar

open UniquePolytopes.Challenge

theorem theorem_1_1 (d : ℕ) (hd : 4 ≤ d) :
    (∀ N : ℕ, 384 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v) ∧
      InfinitelyManyTypes (d := d) fun v => ProjectivelyUnique v :=
  UniquePolytopes.ShortPaper.theorem_1_1 d hd

theorem theorem_1_2 (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) :
    InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L :=
  UniquePolytopes.ShortPaper.theorem_1_2 K hK

theorem theorem_1_3 :
    (∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
        f03 v + k < 4 * (f0 v + f3 v)) ∧
      ∀ C : ℝ, InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
        ¬ ((f03 v : ℝ) ≥ 4 * (f0 v + f3 v) - C) :=
  UniquePolytopes.ShortPaper.theorem_1_3

theorem theorem_3_4 (n : ℕ) (hn : 42 ≤ n) (h5 : n.Coprime 5) (T : Finset (ZMod n × ZMod n)) (hT : Allowed T) :
    (convexHull ℝ (points T)).extremePoints ℝ = points T ∧ (points T).ncard = 8 * n + T.card ∧
      ∃ (ι : Type) (_ : Fintype ι) (p : ι → Fin 4 → ℝ), Set.range p = points T ∧ IsPolytope p ∧ ProjectivelyUnique p :=
  UniquePolytopes.ShortPaper.theorem_3_4 n hn h5 T hT

theorem proposition_4_1 (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((1 - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) :=
  UniquePolytopes.ShortPaper.proposition_4_1 d hd ε hε

theorem proposition_8_3 :
    (∀ (d : ℕ) (ι : Type) [Fintype ι] (v : ι → Fin d → ℝ), IsPolytope v → ProjectivelyUnique v →
      ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) ∧
    ∀ K : Subfield ℝ,
      ((∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧
          ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) ↔ FiniteDimensional ℚ K) ∧
        (FiniteDimensional ℚ K →
          InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) :=
  UniquePolytopes.ShortPaper.proposition_8_3

end Palomar
