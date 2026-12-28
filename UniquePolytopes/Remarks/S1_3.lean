/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UniquePolytopes.Statements

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Remark 1.3 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", the comparison with a published bound. This file has the numbers of the types, the bound for N! and the cited theorem. The module S1_3b has the sentence on the labellings, and the module ComparisonDimFour has the comparison.

Let d >= 4. A labelled type of d-polytopes with N vertices is the family of the vertex sets of the faces of a polytope whose vertices have the names 0, .., N - 1. A type without labels is a class of polytopes with isomorphic face lattices.

type_le, labelled_le. Each labelled type gives a type, and each type arises. So there are at most as many types as labelled types. Each type has at most N! labellings: all labelled types of one type come from one polytope by a permutation of the names.

factorial_lower. From N^N/N! <= e^N we get N! >= N^((1 - eta) N) as soon as eta log N >= 1.

=== STATEMENTS
* type_le : For all natural numbers N and d the number of the types without labels of d-polytopes with N vertices is at most the number of the labelled types.
* labelled_le : For all natural numbers N and d the number of the labelled types of d-polytopes with N vertices is at most N! times the number of the types without labels.
* factorial_lower : For each real eta > 0 and all sufficiently large N, N! >= N^((1 - eta)N).

A published theorem that enters as a hypothesis in the module ComparisonDimFour.
* PadrolPhilippeSantos_Theorem_1_1 : A. Padrol, E. Philippe, F. Santos, Many regular triangulations and many polytopes, Math. Ann. 389 (2024), 745-763, Theorem 1.1 (arXiv 2207.01985). For each fixed d > 3 and delta > 0 there are at least (N!)^(d-2-delta) labelled types of d-polytopes with N vertices, for all sufficiently large N. The statement was compared with the arXiv version.

Parts (a) and (b) of the remark are not proved in this repository, except for part (b) with d = 4. The printed text names another paper for them.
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

/-! ## The published bound, as a named statement -/

/-- [PPS, Theorem 1.1] (A. Padrol, E. Philippe, F. Santos, Many regular triangulations and many polytopes, Math. Ann. 389 (2024), 745-763):
for fixed `d > 3` the number of the labelled types of `d`-polytopes with `N` vertices is at least `(N!)^(d - 2 - o(1))` for growing `N`. -/
def PadrolPhilippeSantos_Theorem_1_1 : Prop :=
  ∀ d : ℕ, 3 < d → ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N.factorial : ℝ) ^ ((d : ℝ) - 2 - δ) ≤ labelledNumber N d

/-! ## The factorial -/

/-- `N! ≥ N^((1 - η) N)` for large `N`. -/
theorem factorial_lower (η : ℝ) (hη : 0 < η) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ ((1 - η) * N) ≤ N.factorial := by
  obtain ⟨N0, h0⟩ := exists_nat_ge (Real.exp (1 / η))
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have h1 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h2 : 1 / η ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le h1]
    exact h0.trans (by exact_mod_cast (by omega : N0 ≤ N))
  have h3 : 1 ≤ η * Real.log N := by
    have := mul_le_mul_of_nonneg_left h2 hη.le
    rwa [mul_one_div_cancel hη.ne'] at this
  have h4 : (N : ℝ) ^ N / N.factorial ≤ Real.exp N := by
    have := Real.pow_div_factorial_le_exp (N : ℝ) h1.le N
    exact this
  have h5 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  rw [div_le_iff₀ h5] at h4
  rw [Real.rpow_def_of_pos h1]
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (N : ℝ))
  refine le_trans ?_ h4
  rw [← Real.exp_add, ← Real.rpow_natCast (N : ℝ) N, Real.rpow_def_of_pos h1]
  apply Real.exp_le_exp.2
  nlinarith

end UniquePolytopes.Remark13
