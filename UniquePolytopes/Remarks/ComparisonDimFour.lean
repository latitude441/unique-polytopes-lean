/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UniquePolytopes.Remarks.S1_3
import UniquePolytopes.Remarks.LargeDimension
import UniquePolytopes.Remarks.FieldCountFour

/-!
# Remark 1.3: the comparison with the published lower bound, for d = 4

HAND PROOF. Let `ε > 0`.
(1) `types_dim_four`. By Theorem 1.1 of Padrol, Philippe and Santos, with `d = 4`, there are at least `(N!)^(2-δ)` labelled types of 4-polytopes with `N` vertices, for large `N`. Each type has at most `N!` labellings (`labelled_le`). So there are at least `(N!)^(1-δ)` types without labels.
We take `δ = min(ε/2, 1/2)`. For large `N` we have `N! ≥ N^((1-ε/8)N)` (`factorial_lower`). So the number of the types is at least `N^((1-ε)N)`, because `(1-ε/8)(1-δ) ≥ 1 - ε/8 - ε/2 ≥ 1 - ε`.
(2) `unique_dim_four`. Proposition 11.6 for the field `ℚ` gives, for large `N`, a list of at least `N^((4-ε)N)` projectively unique 4-polytopes with exactly `N` vertices, no two of them of one type. We give the vertices of each one the names `0, …, N - 1`. This changes neither the type nor the projective uniqueness.
So the types of these polytopes are different elements of the finite set of the types of projectively unique 4-polytopes with `N` vertices.
`comparison_dim_four` is (1) and (2) together.

FIDELITY. Printed: "For d = 4 the bound in (b) is N^((4-ε)N). We compare it with a published lower bound for the number of all 4-polytopes. There are at least (N!)^(2-o(1)) labelled types of 4-polytopes with N vertices [PPS, Theorem 1.1]. Each type has at most N! labellings, so this gives at least N^((1-ε)N) types without labels
for all sufficiently large N. Our types are counted without labels too. So Theorem 1.2 for d = 4 has the same exponent as this bound for all types, and the exponent in (b) is larger." Lean: `comparison_dim_four` has the two lower bounds, with the exponents `1 - ε` and `4 - ε`.
The only hypothesis is the published theorem that the print cites: A. Padrol, E. Philippe, F. Santos, Many regular triangulations and many polytopes, Math. Ann. 389 (2024), 745-763, Theorem 1.1, as the named hypothesis `PadrolPhilippeSantos_Theorem_1_1`. Only the first bound uses it; `unique_dim_four` has no hypothesis.
For `d > 4` part (b) of the remark is not proved in this repository.

Reader verdict (the Lean statement was read without the printed text, and then compared with it): `comparison_dim_four` SAME. The statement has the cited theorem as a hypothesis, so it does not give Remark 1.3 (b), which is printed without a condition. The two steps `types_dim_four` and `unique_dim_four` had no reading of their own.
-/

set_option autoImplicit false

namespace UniquePolytopes.Remark13

open PU6 (IsPolytope IsFace IsCombIso CombEquiv ProjectivelyUnique)

/-- From the theorem of Padrol, Philippe and Santos: for large `N` there are at least `N^((1-ε)N)` types without labels of 4-polytopes with `N` vertices. -/
theorem types_dim_four (pps : PadrolPhilippeSantos_Theorem_1_1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ ((1 - ε) * N) ≤ typeNumber N 4 := by
  set δ : ℝ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨N1, h1⟩ := pps 4 (by norm_num) δ hδ0
  obtain ⟨N2, h2⟩ := factorial_lower (ε / 8) (by positivity)
  refine ⟨N1 + N2 + 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h5 := h1 N (by omega)
  have h6 : (labelledNumber N 4 : ℝ) ≤ N.factorial * typeNumber N 4 := by exact_mod_cast labelled_le N 4
  have h7 : (N.factorial : ℝ) ^ (1 - δ) ≤ typeNumber N 4 := by
    refine le_of_mul_le_mul_left ?_ hf
    refine le_trans (le_of_eq ?_) (h5.trans h6)
    rw [show ((4 : ℕ) : ℝ) - 2 - δ = 1 + (1 - δ) by push_cast; ring, Real.rpow_add hf, Real.rpow_one]
  refine le_trans ?_ h7
  have h8 : ((N : ℝ) ^ ((1 - ε / 8) * N)) ^ (1 - δ) ≤ (N.factorial : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow (by positivity) (h2 N (by omega)) (by linarith)
  refine le_trans ?_ h8
  rw [← Real.rpow_mul (by positivity)]
  refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
  have h9 : 1 - ε ≤ (1 - ε / 8) * (1 - δ) := by nlinarith [mul_pos hε hδ0]
  have h10 : (0 : ℝ) ≤ N := by linarith
  calc (1 - ε) * N ≤ (1 - ε / 8) * (1 - δ) * N := mul_le_mul_of_nonneg_right h9 h10
    _ = (1 - ε / 8) * N * (1 - δ) := by ring

/-- New names of the vertices do not change the type. -/
theorem rename_type {ι ι' : Type} {d : ℕ} (s : ι' ≃ ι) (v : ι → Fin d → ℝ) : CombEquiv (v ∘ s) v := by
  refine ⟨s, fun Z => ⟨?_, ?_⟩⟩
  · rintro ⟨b, a, h1, h2⟩
    refine ⟨b, a, fun i => by simpa using h1 (s.symm i), Set.ext fun i => ?_⟩
    have := Set.ext_iff.1 h2 (s.symm i)
    rw [Equiv.image_eq_preimage_symm]
    simpa using this
  · rintro ⟨b, a, h1, h2⟩
    refine ⟨b, a, fun i => h1 (s i), Set.ext fun i => ?_⟩
    have := Set.ext_iff.1 h2 (s i)
    rw [s.injective.mem_set_image] at this
    exact this

/-- For large `N` there are at least `N^((4-ε)N)` types without labels of projectively unique 4-polytopes with `N` vertices: Proposition 11.6 for the field `ℚ`. -/
theorem unique_dim_four (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ ((4 - ε) * N) ≤ uniqueNumber N 4 := by
  have fin : FiniteDimensional ℚ (⊥ : IntermediateField ℚ ℝ) := inferInstance
  obtain ⟨N0, h⟩ := Strength.field_count_four (⊥ : IntermediateField ℚ ℝ).toSubfield fin ε hε
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨k, V, fV, v, h5, h6, h7⟩ := h N hN
  refine h5.trans ?_
  let e : ∀ t, Fin N ≃ V t := fun t => (Fintype.equivFinOfCardEq (h6 t).2.2.1).symm
  have hv : ∀ t, IsPolytope (v t ∘ e t) ∧ ProjectivelyUnique (v t ∘ e t) := fun t => Text.relabel (e t) ⟨(h6 t).1, (h6 t).2.1⟩
  have h8 : k ≤ uniqueNumber N 4 := by
    let f : Fin k → Types N 4 := fun t => ⟦⟨v t ∘ e t, (hv t).1⟩⟧
    have hf : Function.Injective f := fun t t' h => by
      by_contra hne
      have h9 : CombEquiv (v t ∘ e t) (v t' ∘ e t') := Quotient.exact h
      exact h7 t t' hne (PT4.Cap.Cnt.ce_trans (PT4.Cap.Cnt.ce_symm (rename_type (e t) (v t))) (PT4.Cap.Cnt.ce_trans h9 (rename_type (e t') (v t'))))
    have h9 : (Set.range f).ncard = k := by rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hf, Nat.card_fin]
    rw [← h9]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨v t ∘ e t, (hv t).1⟩, (hv t).2, rfl⟩
  exact_mod_cast h8

/-- **Remark 1.3, the comparison as printed, `d = 4`.** From the theorem of Padrol, Philippe and Santos: for large `N` there are at least `N^((1-ε)N)` types without labels of 4-polytopes with `N` vertices, and at least `N^((4-ε)N)` types of projectively unique ones. -/
theorem comparison_dim_four (pps : PadrolPhilippeSantos_Theorem_1_1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ ((1 - ε) * N) ≤ typeNumber N 4 ∧ (N : ℝ) ^ ((4 - ε) * N) ≤ uniqueNumber N 4 := by
  obtain ⟨N1, h1⟩ := types_dim_four pps ε hε
  obtain ⟨N2, h2⟩ := unique_dim_four ε hε
  exact ⟨N1 + N2, fun N hN => ⟨h1 N (by omega), h2 N (by omega)⟩⟩

end UniquePolytopes.Remark13
