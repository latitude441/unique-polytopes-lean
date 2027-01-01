/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.UsualForms
public import UniquePolytopes.Remarks.LocalStructure
public import UniquePolytopes.Remarks.LinearFlagBound

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Two printed statements in their printed form

HAND PROOF. (`natural_guess`) `T1` is f0 + 4 f3 ≤ f03 + 5. Add 3 f0 to both sides: 4 (f0 + f3) ≤ f03 + 3 f0 + 5. `T2` is 4 f0 + f3 ≤ f03 + 5. Add 3 f3 to both sides.
(`local_structure`, first part) `germ_zero` gives for each N a polytope with the property and with more than N vertices. Choose such polytopes one after the other, each with more vertices than the one before (`infinite_of_card`). Polytopes of one type have the same number of vertices, so no two of the chosen ones have the same type.
(`local_structure`, second part) `exists_norm` gives the five vertices and the tree, and `germ_conv` gives the system.
(`double_point`) The equation y^2 = 0 has the only real solution 0. Use the first part.

STATEMENTS.
* `natural_guess` : for each projectively unique 4-polytope, NG = 4 (f0 + f3) - f03 is at most 3 f0 + 5 if f0 ≥ 7, and at most 3 f3 + 5 if f3 ≥ 7. This is Proposition 12.27 (c).
* `local_structure` : the theorem on local structure as it is stated in Section 1, with infinitely many types, and with its converse.
* `double_point` : the example after it, for the equation y^2 = 0 at 0.

FIDELITY. The polytopes, the facets, the three flag numbers, pyramids, projective uniqueness and `InfinitelyManyTypes` are those of `Challenge.lean`. NG is an integer, and the subtraction is that of the integers.
"Isolated real zero" is `IsoZ`, "locally isomorphic" is `LocIso`, and the normalized equations are `nsys v a b T` with the point `npt v a`, for supporting forms a of the facets, five vertices b and a spanning tree T. `local_structure` says: each choice of supporting forms has a choice of b and T, and the isomorphism holds for every choice of a, b, T.
In the second part one system serves for all choices. The theorems do not give a number of vertices, and they do not say that the vertices are rational. No published theorem is a hypothesis.
-/

open MvPolynomial UniquePolytopes.Challenge PT4.Ger PT4.LocSco

namespace UniquePolytopes.PrintedForms

/-- The natural guess NG(P) = 4 (f0 + f3) - f03, an integer. -/
noncomputable def NG {ι : Type} (v : ι → Fin 4 → ℝ) : ℤ := 4 * ((f0 v : ℤ) + f3 v) - f03 v

/-- **Proposition 12.27 (c).** Let P be a projectively unique 4-polytope. If f0 ≥ 7, then NG(P) ≤ 3 f0 + 5. If f3 ≥ 7, then NG(P) ≤ 3 f3 + 5.
HAND PROOF. Add 3 f0 to both sides of f0 + 4 f3 ≤ f03 + 5, and 3 f3 to both sides of 4 f0 + f3 ≤ f03 + 5. -/
theorem natural_guess {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) :
    (7 ≤ f0 v → NG v ≤ 3 * f0 v + 5) ∧ (7 ≤ f3 v → NG v ≤ 3 * f3 v + 5) := by
  have e0 : f0 v = Fintype.card ι := Nat.card_eq_fintype_card
  have e3 : f3 v = {Z : Set ι | PT4Fin.IsFacet v Z}.ncard := (PT4.LinB.card_facets v hv).symm
  have e03 : f03 v = {p : Set ι × ι | PT4Fin.IsFacet v p.1 ∧ p.2 ∈ p.1}.ncard := (PT4.LinB.card_incident v hv).symm
  constructor
  · intro h
    have := PT4.LinB.T1 v hv hU (e0 ▸ h)
    rw [← e0, ← e3, ← e03] at this
    unfold NG; omega
  · intro h
    have := PT4.LinB.T2 v hv hU (e3 ▸ h)
    rw [← e0, ← e3, ← e03] at this
    unfold NG; omega

/-- The two definitions of a pyramid agree: the facets are the maximal proper faces, and they are the faces of dimension d - 1. -/
theorem pyramid_iff {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) : IsPyramid v ↔ PT4FlagP.IsPyramid v :=
  ⟨fun ⟨F, i, h⟩ => ⟨i, h ▸ (PT4Fin.isFacet_iff v hv _).2 F.2⟩, fun ⟨i, h⟩ => ⟨⟨_, (PT4Fin.isFacet_iff v hv _).1 h⟩, i, rfl⟩⟩

/-- **The theorem on local structure, as stated in Section 1.** Let c be an isolated point of the set of real zeros of a system of polynomials with rational coefficients. Then there are infinitely many types of projectively unique 4-polytopes, not pyramids, whose normalized equations are locally isomorphic to this system at c. Conversely, the normalized equations of each projectively unique 4-polytope that is not a pyramid are locally isomorphic to such a system.
HAND PROOF. `germ_zero` and `infinite_of_card`; `exists_norm` and `germ_conv`. -/
theorem local_structure :
    (∀ {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ), IsoZ g c →
      InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ¬ IsPyramid v ∧ (∀ a, Supp v a → ∃ b T, Norm v a b T) ∧
        ∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun j => map (algebraMap ℚ ℝ) (g j)) c) ∧
    ∀ {V : Type} [Fintype V] (v : V → Fin 4 → ℝ), IsPolytope v → ProjectivelyUnique v → ¬ IsPyramid v →
      (∀ a, Supp v a → ∃ b T, Norm v a b T) ∧
      ∃ (n r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ), IsoZ g c ∧
        ∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun j => map (algebraMap ℚ ℝ) (g j)) c := by
  refine ⟨fun {n r} g c hc => ?_, fun {V} _ v hv hu hp => ⟨fun a ha => PT4.Ger.exists_norm hv (fun h => hp ((pyramid_iff v hv).2 h)) ha, germ_conv hv hu⟩⟩
  refine UsualForms.infinite_of_card (d := 4) (fun {ι} v => ProjectivelyUnique v ∧ ¬ IsPyramid v ∧ (∀ a, Supp v a → ∃ b T, Norm v a b T) ∧
        ∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun j => map (algebraMap ℚ ℝ) (g j)) c) fun N => ?_
  obtain ⟨V, fV, v, h1, hv, hu, hp, h2, h3⟩ := germ_zero g c hc N
  exact ⟨V, fV, v, h1, hv, hu, fun h => hp ((pyramid_iff v hv).1 h), h2, h3⟩

/-- **The example after the theorem.** There are infinitely many types of projectively unique 4-polytopes, not pyramids, whose normalized equations are locally isomorphic to the equation y^2 = 0 at 0.
HAND PROOF. The only real solution of y^2 = 0 is 0. Use `local_structure`. -/
theorem double_point : InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ¬ IsPyramid v ∧ (∀ a, Supp v a → ∃ b T, Norm v a b T) ∧
    ∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun _ : Fin 1 => (X 0 : MvPolynomial (Fin 1) ℝ) ^ 2) (fun _ => 0) := by
  have h := local_structure.1 (n := 1) (r := 1) (fun _ => X 0 ^ 2) (fun _ => 0) ⟨fun j => by simp [PT4.LocShp.pev], 1, one_pos, fun x hx _ => by
    funext i
    have := hx 0
    rw [Subsingleton.elim i 0]
    simpa [PT4.LocShp.pev] using this⟩
  simpa using h

end UniquePolytopes.PrintedForms
