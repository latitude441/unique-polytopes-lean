/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.FlagCountExact
public import UniquePolytopes.Remarks.ComplexFamily
public import UniquePolytopes.Remarks.SmallestExample

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Two examples: P(1,1) and P(173,212)

HAND PROOF. (1) `small_example`: put `a = b = 1` in `f_0 = 6ab + 102a + 84b + 1201` and in `4(f_0 + f_3) - f_03 = ab - 102a - 84b - 1190`. This gives `1393` and `-1375`. The polytope is projectively unique and not a pyramid by
Proposition 12.6, and it is not isolated over the complex numbers by `not_isolated`.
(2) `least_example`: for `a = 173`, `b = 212` the two formulas give `256711` and `32`. By the exact formula the inequality `4(f_0 + f_3) - f_03 <= 24` fails for `P(a,b)` if and only if `(a-84)(b-102) > 9782`. By the lemma
`least_count` the least number of vertices for these pairs is `256711`, and only the pair `(173,212)` has it.

FIDELITY. Printed (Corollary 12.11): "The polytope P(1,1) has 1393 vertices, and 4(f_0+f_3)-f_03 = -1375. It is projectively unique and not a pyramid, but it is not isolated over C." Lean (`small_example`): this, for each polytope that is `P(1,1)`, and such a polytope exists.
Printed (Corollary 12.12): "The polytope P(173,212) has 256711 vertices, and 4(f_0+f_3)-f_03 = 32. It is projectively unique and not a pyramid, and it violates (1.1). Each other polytope P(a,b) that violates (1.1) has more than 256711 vertices." Lean (`least_example`): this; 256711 is the least number of vertices among all `P(a,b)` with
`4(f_0+f_3)-f_03 > 24`, and no other pair has this number. The numbers `a`, `b` may be 0. Reader, who saw the Lean statement without its comments and without the paper: SAME, for both corollaries.
-/

namespace UniquePolytopes.Strength

open PL.U3 UniquePolytopes.Challenge

/-- the numbers of `P(a,b)`, for the definitions of the Challenge file -/
theorem pab_numbers (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) :
    IsPolytope P ∧ f0 P = 6 * a * b + 102 * a + 84 * b + 1201 ∧ 4 * ((f0 P : ℤ) + f3 P) - f03 P = (a * b : ℤ) - 102 * a - 84 * b - 1190 := by
  obtain ⟨h1, -, -⟩ := (prop_acnunique a b).2 P hP
  refine ⟨h1, (prop_acncount a b hP).1.1, ?_⟩
  have : Finite (NmP a b) := Nat.finite_of_card_ne_zero (by rw [(prop_acncount a b hP).1.1]; omega)
  let : Fintype (NmP a b) := Fintype.ofFinite _
  rw [← flag_exact a b hP]
  have e : ∀ Z : Set (NmP a b), PT4Fin.IsFacet P Z ↔ _ := PT4Fin.isFacet_iff P h1
  have e1 : f3 P = Nat.card {Z : Set (NmP a b) // PT4Fin.IsFacet P Z} := (Nat.card_congr (Equiv.subtypeEquivRight e)).symm
  have e2 : f03 P = Nat.card {p : {Z : Set (NmP a b) // PT4Fin.IsFacet P Z} × NmP a b // p.2 ∈ p.1.1} :=
    (Nat.card_congr (((Equiv.subtypeEquivRight e).prodCongr (Equiv.refl _)).subtypeEquiv fun _ => Iff.rfl)).symm
  rw [e1, e2]; rfl

theorem pab_unique (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) : ProjectivelyUnique P ∧ ¬ IsPyramid P := by
  obtain ⟨h1, h2, h3⟩ := (prop_acnunique a b).2 P hP
  have : Finite (NmP a b) := Nat.finite_of_card_ne_zero (by rw [(prop_acncount a b hP).1.1]; omega)
  let : Fintype (NmP a b) := Fintype.ofFinite _
  exact ⟨h2, fun k => h3 ((Solution.isPyramid_iff P h1).1 k)⟩

/-- **`P(1,1)`** has 1393 vertices and the value `-1375`, and it is not isolated over `ℂ`. -/
theorem small_example : (∃ P : NmP 1 1 → Fin 4 → ℝ, IsPab 1 1 P) ∧ ∀ P : NmP 1 1 → Fin 4 → ℝ, IsPab 1 1 P →
    IsPolytope P ∧ ProjectivelyUnique P ∧ ¬ IsPyramid P ∧ f0 P = 1393 ∧ 4 * ((f0 P : ℤ) + f3 P) - f03 P = -1375 ∧ ¬ IsolatedOverC P := by
  refine ⟨(prop_acnunique 1 1).1, fun P hP => ?_⟩
  obtain ⟨h1, h2, h3⟩ := pab_numbers 1 1 hP
  obtain ⟨h4, h5⟩ := pab_unique 1 1 hP
  exact ⟨h1, h4, h5, by rw [h2], by rw [h3]; norm_num, not_isolated 1 1 le_rfl le_rfl hP⟩

/-- **`P(173,212)`** has 256711 vertices and the value 32, and it is the smallest `P(a,b)` with a value greater than 24. -/
theorem least_example : (∃ P : NmP 173 212 → Fin 4 → ℝ, IsPab 173 212 P) ∧
    (∀ P : NmP 173 212 → Fin 4 → ℝ, IsPab 173 212 P → IsPolytope P ∧ ProjectivelyUnique P ∧ ¬ IsPyramid P ∧ f0 P = 256711 ∧ 4 * ((f0 P : ℤ) + f3 P) - f03 P = 32) ∧
    ∀ (a b : ℕ) (P : NmP a b → Fin 4 → ℝ), IsPab a b P → 24 < 4 * ((f0 P : ℤ) + f3 P) - f03 P → 256711 ≤ f0 P ∧ (f0 P = 256711 → a = 173 ∧ b = 212) := by
  refine ⟨(prop_acnunique 173 212).1, fun P hP => ?_, fun a b P hP h => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := pab_numbers 173 212 hP
    obtain ⟨h4, h5⟩ := pab_unique 173 212 hP
    exact ⟨h1, h4, h5, by rw [h2], by rw [h3]; norm_num⟩
  · rw [(pab_numbers a b hP).2.2] at h
    exact Remarks.smallest_example.2.2 a b h P hP

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.small_example
#print axioms UniquePolytopes.Strength.least_example
