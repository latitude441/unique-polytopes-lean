/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.S1_3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Remark 1.3: the comparison from the published lower bound alone

HAND PROOF. Let `d ≥ 4` and `ε > 0`. By Theorem 1.1 of Padrol, Philippe and Santos there are at least `(N!)^(d-2-δ)` labelled types of `d`-polytopes with `N` vertices, for large `N`. Each type has at most `N!` labellings (`labelled_le`). So there are at least
`(N!)^(d-3-δ)` types without labels. We take `δ = min(ε/2, 1/2)`. For large `N` we have `N! ≥ N^((1-ε/(2d))N)` (`factorial_lower`). So the number of the types is at least `N^((d-3-ε)N)`. For `d = 4` this is `N^((1-ε)N)`.
By part (b) of the remark (`thm_strong_dim`, which has no hypothesis) there are at least `N^((d(⌊d/2⌋-1)-ε)N)` types of projectively unique `d`-polytopes with `N` vertices. If `d ≥ 4`, then `⌊d/2⌋ - 1 ≥ 1`, so `d(⌊d/2⌋-1) ≥ d > d - 3`.

FIDELITY. Printed: "For d = 4 we compare the bound N^((4-ε)N) of Theorem 1.2 with a published lower bound for the number of all 4-polytopes. There are at least (N!)^(2-o(1)) labelled types of 4-polytopes with N vertices [PPS, Theorem 1.1]. Each type has
at most N! labellings, so this gives at least N^((1-ε)N) types without labels for all sufficiently large N. Our types are counted without labels too.
So for d = 4 the exponent 4 in Theorem 1.2 is larger than the exponent 1 of this bound for all types." Lean: `lower_bound_all_types` has this for each `d ≥ 4`, and `comparison_dim_four` is the printed case `d = 4`, with the exponents `1 - ε` and `4 - ε`.
The only hypothesis is the published theorem that the print cites: A. Padrol, E. Philippe, F. Santos, Many regular triangulations and many polytopes, Math. Ann. 389 (2024), 745-763, Theorem 1.1, as the named hypothesis `PadrolPhilippeSantos_Theorem_1_1`.
`remark_1_3_comparison` has also an upper bound, and for it a second published theorem as a hypothesis; the two theorems here do not have that hypothesis.

Reader verdict (the Lean statements were read without the printed text, and then compared with it): `comparison_dim_four` SAME. `lower_bound_all_types` STRONGER: it is for each `d ≥ 4`, and the paper compares for `d = 4` only. Both have the cited theorem as a hypothesis, so they do not give Remark 1.3 (b), which is printed without a condition.
-/

set_option autoImplicit false

namespace UniquePolytopes.Remark13

/-- **Remark 1.3, the comparison, for each `d ≥ 4`.** From the theorem of Padrol, Philippe and Santos alone: there are at least `N^((d-3-ε)N)` types without labels of `d`-polytopes with `N` vertices, for large `N`. There are at least
`N^((d(⌊d/2⌋-1)-ε)N)` types of projectively unique ones, and this exponent is the larger one. -/
theorem lower_bound_all_types (pps : PadrolPhilippeSantos_Theorem_1_1) (d : ℕ) (hd : 4 ≤ d) :
    (d : ℝ) - 3 < d * (((d / 2 : ℕ) : ℝ) - 1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (N : ℝ) ^ (((d : ℝ) - 3 - ε) * N) ≤ typeNumber N d ∧
      (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ uniqueNumber N d ∧
      uniqueNumber N d ≤ typeNumber N d := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨?_, fun ε hε => ?_⟩
  · have h1 : (2 : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d / 2)
    nlinarith
  set δ : ℝ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨N1, h1⟩ := pps d (by omega) δ hδ0
  obtain ⟨N2, h2⟩ := factorial_lower (ε / (2 * d)) (by positivity)
  obtain ⟨N4, h4⟩ := thm_strong_dim d hd ε hε
  refine ⟨N1 + N2 + N4 + 1, fun N hN => ⟨?_, ?_, unique_le N d⟩⟩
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

/-- **Remark 1.3, the comparison as printed, `d = 4`.** From the theorem of Padrol, Philippe and Santos: for large `N` there are at least `N^((1-ε)N)` types without labels of 4-polytopes with `N` vertices, and at least `N^((4-ε)N)` types of projectively unique ones. -/
theorem comparison_dim_four (pps : PadrolPhilippeSantos_Theorem_1_1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ ((1 - ε) * N) ≤ typeNumber N 4 ∧ (N : ℝ) ^ ((4 - ε) * N) ≤ uniqueNumber N 4 := by
  obtain ⟨N0, h⟩ := (lower_bound_all_types pps 4 le_rfl).2 ε hε
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1, h2, -⟩ := h N hN
  have e1 : ((4 : ℕ) : ℝ) - 3 - ε = 1 - ε := by push_cast; ring
  have e2 : ((4 : ℕ) : ℝ) * (((4 / 2 : ℕ) : ℝ) - 1) - ε = 4 - ε := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

end UniquePolytopes.Remark13
