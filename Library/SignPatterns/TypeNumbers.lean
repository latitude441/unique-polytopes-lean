/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DimSix.Main

@[expose] public section

/-!
# The numbers of the types of polytopes

The definitions and the first lemmas for the comparison in Remark 1.3 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization". They were in `UniquePolytopes/Remarks/S1_3.lean`, and their text is unchanged. They are
in the library because `Library/SignPatterns/AlonBound.lean` uses them. The names keep the prefix `UniquePolytopes.Remark13`.

=== HAND PROOF
type_le, labelled_le. Each labelled type gives a type, and each type arises. So there are at most as many types as labelled types. Each type has at most N! labellings: all labelled types of one type come from one polytope by a permutation of the names.

=== STATEMENTS AND FIDELITY
A labelled type of d-polytopes with N vertices is the family of the vertex sets of the faces of a polytope whose vertices have the names 0, .., N - 1. A type without labels is a class of polytopes with isomorphic face lattices.
* labelledNumber, typeNumber, uniqueNumber : the number of the labelled types, of the types without labels, and of the types without labels of the projectively unique polytopes.
* PadrolPhilippeSantos_Theorem_1_1 : the statement of Theorem 1.1 of A. Padrol, E. Philippe, F. Santos, Math. Ann. 389 (2024), 745-763. `UniquePolytopes.Remark13.published_lower` in `UniquePolytopes/Remarks/S1_3.lean` proves it.
* Alon_Theorem_5_1 : the statement of Theorem 5.1 of N. Alon, Mathematika 33 (1986), 62-71, in the form below. `SignPatterns.alon` in `Library/SignPatterns/AlonBound.lean` proves it.
-/

set_option autoImplicit false

namespace UniquePolytopes.Remark13

open PU6 (IsPolytope IsFace IsCombIso CombEquiv ProjectivelyUnique)

/-! ## The numbers of types -/

/-- The labelled `d`-polytopes with `N` vertices: the vertices are named by `0, .., N - 1`. -/
abbrev Pol (N d : ℕ) := {p : Fin N → Fin d → ℝ // IsPolytope p}

/-- The labelled types: a labelled type is the family of the vertex sets of the faces. -/
def Labelled (N d : ℕ) : Set (Set (Set (Fin N))) := {T | ∃ p : Pol N d, T = {Z | IsFace p.1 Z}}

theorem refl' {N d : ℕ} (p : Fin N → Fin d → ℝ) : CombEquiv p p := ⟨Equiv.refl _, fun Z => by rw [Equiv.coe_refl, Set.image_id]⟩

theorem symm' {N d : ℕ} {p q : Fin N → Fin d → ℝ} (h : CombEquiv p q) : CombEquiv q p := by
  obtain ⟨σ, h⟩ := h
  exact ⟨σ.symm, fun Z => by rw [h (σ.symm '' Z), Equiv.image_symm_image]⟩

theorem trans' {N d : ℕ} {p q r : Fin N → Fin d → ℝ} (h : CombEquiv p q) (h' : CombEquiv q r) : CombEquiv p r := by
  obtain ⟨σ, h⟩ := h; obtain ⟨τ, h'⟩ := h'
  exact ⟨σ.trans τ, fun Z => by rw [h Z, h' (σ '' Z), Set.image_image]; rfl⟩

/-- Two polytopes have the same type if their face lattices are isomorphic. -/
instance typeSetoid (N d : ℕ) : Setoid (Pol N d) := ⟨fun p q => CombEquiv p.1 q.1, fun p => refl' p.1, fun h => symm' h, fun h h' => trans' h h'⟩

/-- The types without labels of the `d`-polytopes with `N` vertices. -/
abbrev Types (N d : ℕ) := Quotient (typeSetoid N d)

/-- The number of the labelled types. -/
noncomputable def labelledNumber (N d : ℕ) : ℕ := (Labelled N d).ncard
/-- The number of the types without labels. -/
noncomputable def typeNumber (N d : ℕ) : ℕ := Nat.card (Types N d)
/-- The number of the types without labels of the projectively unique polytopes. -/
noncomputable def uniqueNumber (N d : ℕ) : ℕ := {t : Types N d | ∃ p : Pol N d, ProjectivelyUnique p.1 ∧ t = ⟦p⟧}.ncard

theorem surj (N d : ℕ) : ∃ f : Labelled N d → Types N d, Function.Surjective f := by
  refine ⟨fun T => ⟦T.2.choose⟧, fun t => ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep t
  refine ⟨⟨_, p, rfl⟩, Quotient.sound ⟨Equiv.refl _, fun Z => ?_⟩⟩
  have h : {Z | IsFace p.1 Z} = {Z | IsFace (Exists.choose (⟨p, rfl⟩ : ∃ q : Pol N d, {Z | IsFace p.1 Z} = {Z | IsFace q.1 Z})).1 Z} :=
    Exists.choose_spec (⟨p, rfl⟩ : ∃ q : Pol N d, {Z | IsFace p.1 Z} = {Z | IsFace q.1 Z})
  rw [Equiv.coe_refl, Set.image_id]
  exact (Set.ext_iff.1 h Z).symm

instance types_finite (N d : ℕ) : Finite (Types N d) := by
  obtain ⟨f, hf⟩ := surj N d
  exact Finite.of_surjective f hf

/-- There are at most as many types without labels as labelled types. -/
theorem type_le (N d : ℕ) : typeNumber N d ≤ labelledNumber N d := by
  obtain ⟨f, hf⟩ := surj N d
  rw [typeNumber, labelledNumber, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective f hf

theorem unique_le (N d : ℕ) : uniqueNumber N d ≤ typeNumber N d := by
  rw [uniqueNumber, typeNumber, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

/-- Each type has at most `N!` labellings. -/
theorem labelled_le (N d : ℕ) : labelledNumber N d ≤ N.factorial * typeNumber N d := by
  classical
  have h1 : Nat.card (Equiv.Perm (Fin N) × Types N d) = N.factorial * typeNumber N d := by
    rw [Nat.card_prod, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin, typeNumber]
  rw [labelledNumber, ← Nat.card_coe_set_eq, ← h1]
  have h2 : ∀ x : Equiv.Perm (Fin N) × Types N d, ∃ q : Pol N d, ∀ Z, IsFace q.1 Z ↔ IsFace x.2.out.1 (x.1 '' Z) := by
    rintro ⟨σ, t⟩
    have h3 : Set.range (t.out.1 ∘ σ) = Set.range t.out.1 := σ.surjective.range_comp _
    refine ⟨⟨t.out.1 ∘ σ, by rw [h3]; exact t.out.2.1, t.out.2.2.comp_embedding σ.toEmbedding⟩, fun Z => ?_⟩
    constructor
    · rintro ⟨b, a, h4, rfl⟩
      refine ⟨b, a, fun i => by simpa using h4 (σ.symm i), Set.ext fun i => ?_⟩
      rw [Equiv.image_eq_preimage_symm]; simp
    · rintro ⟨b, a, h4, h5⟩
      refine ⟨b, a, fun i => h4 (σ i), Set.ext fun i => ?_⟩
      have h6 := Set.ext_iff.1 h5 (σ i)
      rw [σ.injective.mem_set_image] at h6
      exact h6
  choose q hq using h2
  refine Nat.card_le_card_of_surjective (fun x => (⟨_, q x, rfl⟩ : Labelled N d)) ?_
  rintro ⟨_, p, rfl⟩
  obtain ⟨σ, hσ⟩ : CombEquiv p.1 (⟦p⟧ : Types N d).out.1 := symm' (Quotient.exact (Quotient.out_eq (⟦p⟧ : Types N d)))
  exact ⟨(σ, ⟦p⟧), Subtype.ext (Set.ext fun Z => (hq _ Z).trans (hσ Z).symm)⟩

/-! ## The published bounds, as named statements -/

/-- [PPS, Theorem 1.1] (A. Padrol, E. Philippe, F. Santos, Many regular triangulations and many polytopes, Math. Ann. 389 (2024), 745-763):
for fixed `d > 3` the number of the labelled types of `d`-polytopes with `N` vertices is at least `(N!)^(d - 2 - o(1))` for growing `N`. -/
def PadrolPhilippeSantos_Theorem_1_1 : Prop :=
  ∀ d : ℕ, 3 < d → ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N.factorial : ℝ) ^ ((d : ℝ) - 2 - δ) ≤ labelledNumber N d

/-- [Al, Theorem 5.1] (N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), 62-71), as follows:
for fixed `d ≥ 4` and `ε > 0` there are at most `N^((d² + ε) N)` labelled types of `d`-polytopes with `N` vertices, if `N` is large. The printed remark does not use this bound. -/
def Alon_Theorem_5_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (labelledNumber N d : ℝ) ≤ (N : ℝ) ^ (((d : ℝ) ^ 2 + ε) * N)

end UniquePolytopes.Remark13
