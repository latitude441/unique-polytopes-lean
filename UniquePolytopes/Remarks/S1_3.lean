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
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Remark 1.3 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", the paragraphs that compare part (b) with the published bounds. The proof is the printed one.

Let d >= 4. A labelled type of d-polytopes with N vertices is the family of the vertex sets of the faces of a polytope whose vertices have the names 0, .., N - 1. A type without labels is a class of polytopes with isomorphic face lattices.

The constants. For d = 2e the number d (e - 1) is d(d - 2)/2, and for d = 2e + 1 it is d(d - 3)/2. If d >= 4, then the floor of d/2 is at least 2, and d (floor(d/2) - 1) >= d > d - 3.

type_le, labelled_le. Each labelled type gives a type, and each type arises. So there are at most as many types as labelled types. Each type has at most N! labellings: all labelled types of one type come from one polytope by a permutation of the names.

factorial_lower. From N^N/N! <= e^N we get N! >= N^((1 - eta) N) as soon as eta log N >= 1.

The lower bound. By the hypothesis `pps` there are at least (N!)^(d-2-delta) labelled types, for large N. So there are at least (N!)^(d-3-delta) types. With delta = min(eps/2, 1/2) and the bound for N! this is at least N^((d-3-eps)N).

The upper bound. By the hypothesis `alon` there are at most N^((d^2+eps)N) labelled types, for large N, and so at most as many types.

Projectively unique polytopes. By part (b) of the remark, which is proved in this library, there are at least N^((d(floor(d/2)-1)-eps)N) projectively unique d-polytopes with N vertices, no two of them of one type. So the number of their types has this lower bound, and it is at most the number of all types.

=== STATEMENTS
* remark_1_3_comparison : Suppose the two published bounds below. (1) The number d(floor(d/2) - 1) is 4, 5, 12, 14, 24, 27 for d = 4, .., 9. It is d(d-2)/2 for even d and d(d-3)/2 for odd d, and it is larger than d - 3 for each d >= 4. (2) Let d >= 4 and eps > 0. For all sufficiently large N the number of the types without labels of d-polytopes with N vertices is at least N^((d-3-eps)N) and at most N^((d^2+eps)N); the number of the types without labels of projectively unique d-polytopes with N vertices is at least N^((d(floor(d/2)-1)-eps)N) and at most the number of all types.
  Reader verdict: WEAKER. Missing: part (a) of the remark and the step "each type has at most N! labellings"; both are in S1_3b. Part (b) and the comparison of the exponents are there. The lower bound for the labelled types is a cited hypothesis, as in the print. The upper bound is not in the print. The hypothesis Alon_Theorem_5_1 is a hypothesis of the whole theorem, also of the lower bound, and the print does not use it; `lower_bound_all_types` in `AllTypesLowerBound.lean` has the lower bound without it.

Published theorems that enter as hypotheses.
* PadrolPhilippeSantos_Theorem_1_1 : A. Padrol, E. Philippe, F. Santos, Many regular triangulations and many polytopes, Math. Ann. 389 (2024), 745-763, Theorem 1.1 (arXiv 2207.01985). For each fixed d > 3 and delta > 0 there are at least (N!)^(d-2-delta) labelled types of d-polytopes with N vertices, for all sufficiently large N. The statement was compared with the arXiv version.
* Alon_Theorem_5_1 : N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), 62-71, Theorem 5.1, DOI 10.1112/S0025579300013875. For fixed d >= 4 and eps > 0 there are at most N^((d^2+eps)N) labelled types of d-polytopes with N vertices, for all sufficiently large N. It gives the upper bounds in (2) only. The printed remark has no upper bound and does not use this theorem. The statement was not compared with the article.

Differences from the printed text. (1) The print compares the two bounds for d = 4 only, where the exponents are 4 and 1. Here this is the case d = 4 of a statement for each d >= 4. (2) The upper bound with d^2 and the values for d = 5, .., 9 are not in the print.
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

/-! ## The comparison -/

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

/-- **Remark 1.3, the comparison with the published bounds.** Let `d ≥ 4`. The two published bounds enter as the hypotheses `pps` and `alon`.
(1) `d (⌊d/2⌋ - 1)` is `4, 5, 12, 14, 24, 27` for `d = 4, .., 9`; it is `d (d - 2)/2` for even `d` and `d (d - 3)/2` for odd `d`; and it is larger than `d - 3` for each `d ≥ 4`.
(2) There are at least `N^((d - 3 - ε) N)` types without labels of `d`-polytopes with `N` vertices, for large `N`.
(3) There are at most `N^((d² + ε) N)` types without labels, for large `N`.
(4) The number of the types without labels of projectively unique `d`-polytopes with `N` vertices is between `N^((d (⌊d/2⌋ - 1) - ε) N)` and `N^((d² + ε) N)`, for large `N`. -/
theorem remark_1_3_comparison (pps : PadrolPhilippeSantos_Theorem_1_1) (alon : Alon_Theorem_5_1) :
    ((4 * (4 / 2 - 1) = 4 ∧ 5 * (5 / 2 - 1) = 5 ∧ 6 * (6 / 2 - 1) = 12 ∧ 7 * (7 / 2 - 1) = 14 ∧ 8 * (8 / 2 - 1) = 24 ∧ 9 * (9 / 2 - 1) = 27) ∧
      (∀ d : ℕ, Even d → (d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) = d * (d - 2) / 2) ∧
      (∀ d : ℕ, Odd d → (d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) = d * (d - 3) / 2) ∧
      ∀ d : ℕ, 4 ≤ d → (d : ℝ) - 3 < d * (((d / 2 : ℕ) : ℝ) - 1)) ∧
    ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (N : ℝ) ^ (((d : ℝ) - 3 - ε) * N) ≤ typeNumber N d ∧
      (typeNumber N d : ℝ) ≤ (N : ℝ) ^ (((d : ℝ) ^ 2 + ε) * N) ∧
      (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ uniqueNumber N d ∧
      uniqueNumber N d ≤ typeNumber N d := by
  refine ⟨⟨by norm_num, ?_, ?_, ?_⟩, ?_⟩
  · rintro d ⟨e, rfl⟩
    rw [show (e + e) / 2 = e by omega]; push_cast; ring
  · rintro d ⟨e, rfl⟩
    rw [show (2 * e + 1) / 2 = e by omega]; push_cast; ring
  · intro d hd
    have h1 : (2 : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d / 2)
    have h2 : (4 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  intro d hd ε hε
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  -- the lower bound
  set δ : ℝ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨N1, h1⟩ := pps d (by omega) δ hδ0
  obtain ⟨N2, h2⟩ := factorial_lower (ε / (2 * d)) (by positivity)
  obtain ⟨N3, h3⟩ := alon d hd ε hε
  obtain ⟨N4, h4⟩ := thm_strong_dim d hd ε hε
  refine ⟨N1 + N2 + N3 + N4 + 1, fun N hN => ⟨?_, ?_, ?_, unique_le N d⟩⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    have h5 := h1 N (by omega)
    have h6 : (labelledNumber N d : ℝ) ≤ N.factorial * typeNumber N d := by exact_mod_cast labelled_le N d
    have h7 : (N.factorial : ℝ) ^ ((d : ℝ) - 3 - δ) ≤ typeNumber N d := by
      refine le_of_mul_le_mul_left ?_ hf
      refine le_trans (le_of_eq ?_) (h5.trans h6)
      rw [show (d : ℝ) - 2 - δ = 1 + ((d : ℝ) - 3 - δ) by ring, Real.rpow_add hf, Real.rpow_one]
    refine le_trans ?_ h7
    have h8 : ((N : ℝ) ^ ((1 - ε / (2 * d)) * N)) ^ ((d : ℝ) - 3 - δ) ≤ (N.factorial : ℝ) ^ ((d : ℝ) - 3 - δ) :=
      Real.rpow_le_rpow (by positivity) (h2 N (by omega)) (by linarith)
    refine le_trans ?_ h8
    rw [← Real.rpow_mul (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have h9 : ε / (2 * d) * ((d : ℝ) - 3 - δ) ≤ ε / 2 := by
      have : ε / (2 * d) * d = ε / 2 := by field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  · exact le_trans (by exact_mod_cast type_le N d) (h3 N (by omega))
  · obtain ⟨K, v, h5, h6, h7⟩ := h4 N (by omega)
    refine h5.trans ?_
    have h8 : K ≤ uniqueNumber N d := by
      let f : Fin K → Types N d := fun t => ⟦⟨v t, (h6 t).1⟩⟧
      have hf : Function.Injective f := fun t t' h => by
        by_contra hne
        exact h7 t t' hne (Quotient.exact h)
      have h9 : (Set.range f).ncard = K := by rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hf, Nat.card_fin]
      rw [← h9]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨t, rfl⟩
      exact ⟨⟨v t, (h6 t).1⟩, (h6 t).2, rfl⟩
    exact_mod_cast h8

end UniquePolytopes.Remark13
