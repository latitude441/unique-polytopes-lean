/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements
public import Library.SignPatterns.AlonBound

@[expose] public section

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Remark 1.3 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", the paragraphs that compare part (b) with the published bounds. The proof is the printed one.

Let d >= 4. A labelled type of d-polytopes with N vertices is the family of the vertex sets of the faces of a polytope whose vertices have the names 0, .., N - 1. A type without labels is a class of polytopes with isomorphic face lattices.

The constants. For d = 2e the number d (e - 1) is d(d - 2)/2, and for d = 2e + 1 it is d(d - 3)/2. If d >= 4, then the floor of d/2 is at least 2, and d (floor(d/2) - 1) >= d > d - 3.

type_le, labelled_le (in `Library/SignPatterns/TypeNumbers.lean`, with the definitions). Each labelled type gives a type, and each type arises. So there are at most as many types as labelled types. Each type has at most N! labellings: all labelled types of one type come from one polytope by a permutation of the names.

factorial_lower. From N^N/N! <= e^N we get N! >= N^((1 - eta) N) as soon as eta log N >= 1.

published_lower. Write c(d) = d (floor(d/2) - 1), so c(d) >= d. By part (b) of the remark with eps = 1 there are, for large N, at least N^((c(d) - 1) N) >= N^((d - 2) N) = (N^N)^(d - 2) >= (N!)^(d - 2) >= (N!)^(d - 2 - delta) types of projectively unique d-polytopes with N vertices, because N^N >= N! >= 1. There are at least as many labelled types as types without labels. This is the inequality of Theorem 1.1 of Padrol, Philippe and Santos. The proof here is not theirs: it uses the count of the projectively unique polytopes.

The lower bound. By `published_lower` there are at least (N!)^(d-2-delta) labelled types, for large N. So there are at least (N!)^(d-3-delta) types. With delta = min(eps/2, 1/2) and the bound for N! this is at least N^((d-3-eps)N).

The upper bound. By the theorem of Alon, which `Library/SignPatterns/AlonBound.lean` proves (`SignPatterns.alon`), there are at most N^((d^2+eps)N) labelled types, for large N, and so at most as many types.

Projectively unique polytopes. By part (b) of the remark, which is proved in this library, there are at least N^((d(floor(d/2)-1)-eps)N) projectively unique d-polytopes with N vertices, no two of them of one type. So the number of their types has this lower bound, and it is at most the number of all types.

=== STATEMENTS
* published_lower : for each d > 3, each delta > 0 and all large N there are at least (N!)^(d-2-delta) labelled types of d-polytopes with N vertices. This is the inequality of Padrol, Philippe and Santos alone. Their construction from regular triangulations is not formalized.
* lower, constant, constant_large : the lower bound of part (b) as a bound for uniqueNumber, the constant d(floor(d/2) - 1), and the fact that it is at least d.
* remark_1_3_comparison : No hypothesis. (1) The number d(floor(d/2) - 1) is 4, 5, 12, 14, 24, 27 for d = 4, .., 9. It is d(d-2)/2 for even d and d(d-3)/2 for odd d, and it is larger than d - 3 for each d >= 4. (2) Let d >= 4 and eps > 0. For all sufficiently large N the number of the types without labels of d-polytopes with N vertices is at least N^((d-3-eps)N) and at most N^((d^2+eps)N); the number of the types without labels of projectively unique d-polytopes with N vertices is at least N^((d(floor(d/2)-1)-eps)N) and at most the number of all types.
  AI reader verdict: WEAKER. Missing: part (a) of the remark and the step "each type has at most N! labellings"; both are in S1_3b. Part (b) and the comparison of the exponents are there. The upper bound is not in the print. When this verdict was given, the two published bounds were named hypotheses; they are now proved, and nothing else in the statement changed.

Published theorems. Both were hypotheses of `remark_1_3_comparison` up to `unique-polytopes-v2.11`. Now both are proved, and the files of the proofs come from the repository of the paper "Lower bounds for the numbers of simplicial and of projectively unique polytopes".
* PadrolPhilippeSantos_Theorem_1_1 : A. Padrol, E. Philippe, F. Santos, Many regular triangulations and many polytopes, Math. Ann. 389 (2024), 745-763, Theorem 1.1 (arXiv 2207.01985). For each fixed d > 3 and delta > 0 there are at least (N!)^(d-2-delta) labelled types of d-polytopes with N vertices, for all sufficiently large N. The statement was compared with the arXiv version. Proof: `published_lower`.
* Alon_Theorem_5_1 : N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), 62-71, Theorem 5.1, DOI 10.1112/S0025579300013875. For fixed d >= 4 and eps > 0 there are at most N^((d^2+eps)N) labelled types of d-polytopes with N vertices, for all sufficiently large N. It gives the upper bounds in (2) only. The printed remark has no upper bound and does not use this theorem. The statement was not compared with the article. Proof: `SignPatterns.alon`.

Differences from the printed text. (1) The print compares the two bounds for d = 4 only, where the exponents are 4 and 1. Here this is the case d = 4 of a statement for each d >= 4. (2) The upper bound with d^2 and the values for d = 5, .., 9 are not in the print.
-/

set_option autoImplicit false

namespace UniquePolytopes.Remark13

open PU6 (IsPolytope IsFace IsCombIso CombEquiv ProjectivelyUnique)

/-! ## The published lower bound -/

/-- The constant `d (⌊d/2⌋ - 1)` of part (b) of the remark. -/
noncomputable def constant (d : ℕ) : ℝ := d * (((d / 2 : ℕ) : ℝ) - 1)

theorem constant_large (d : ℕ) (hd : 4 ≤ d) : (d : ℝ) ≤ constant d := by
  have h1 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (2 : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d / 2)
  unfold constant; nlinarith

/-- **Remark 1.3 (b), as a bound for the number of the types.** -/
theorem lower (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ ((constant d - ε) * N) ≤ uniqueNumber N d := by
  obtain ⟨N4, h4⟩ := thm_strong_dim d hd ε hε
  refine ⟨N4, fun N hN => ?_⟩
  obtain ⟨K, v, h5, h6, h7⟩ := h4 N hN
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

/-- The inequality of Padrol, Philippe and Santos (Math. Ann. 389 (2024), Theorem 1.1): for each `d > 3` and each `δ > 0` there are, for all large `N`, at least
`(N!)^(d - 2 - δ)` labelled types of `d`-polytopes with `N` vertices. Here it follows from the count of the projectively unique polytopes (`lower`). -/
theorem published_lower : PadrolPhilippeSantos_Theorem_1_1 := by
  intro d hd δ hδ
  have h4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hc := constant_large d hd
  obtain ⟨N1, h1⟩ := lower d hd 1 one_pos
  refine ⟨N1 + 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hf : (1 : ℝ) ≤ N.factorial := by exact_mod_cast N.factorial_pos
  have h2 : (N.factorial : ℝ) ≤ (N : ℝ) ^ (N : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast N.factorial_le_pow
  calc (N.factorial : ℝ) ^ ((d : ℝ) - 2 - δ) ≤ (N.factorial : ℝ) ^ ((d : ℝ) - 2) := Real.rpow_le_rpow_of_exponent_le hf (by linarith)
    _ ≤ ((N : ℝ) ^ (N : ℝ)) ^ ((d : ℝ) - 2) := Real.rpow_le_rpow (by linarith) h2 (by linarith)
    _ = (N : ℝ) ^ ((N : ℝ) * ((d : ℝ) - 2)) := (Real.rpow_mul (by linarith) _ _).symm
    _ ≤ (N : ℝ) ^ ((constant d - 1) * N) := Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
    _ ≤ uniqueNumber N d := h1 N (by omega)
    _ ≤ labelledNumber N d := by exact_mod_cast (unique_le N d).trans (type_le N d)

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

/-- **Remark 1.3, the comparison with the published bounds.** Let `d ≥ 4`. No hypothesis: the two published bounds are proved (`published_lower` and `SignPatterns.alon`).
(1) `d (⌊d/2⌋ - 1)` is `4, 5, 12, 14, 24, 27` for `d = 4, .., 9`; it is `d (d - 2)/2` for even `d` and `d (d - 3)/2` for odd `d`; and it is larger than `d - 3` for each `d ≥ 4`.
(2) There are at least `N^((d - 3 - ε) N)` types without labels of `d`-polytopes with `N` vertices, for large `N`.
(3) There are at most `N^((d² + ε) N)` types without labels, for large `N`.
(4) The number of the types without labels of projectively unique `d`-polytopes with `N` vertices is between `N^((d (⌊d/2⌋ - 1) - ε) N)` and `N^((d² + ε) N)`, for large `N`. -/
theorem remark_1_3_comparison :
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
  obtain ⟨N1, h1⟩ := published_lower d (by omega) δ hδ0
  obtain ⟨N2, h2⟩ := factorial_lower (ε / (2 * d)) (by positivity)
  obtain ⟨N3, h3⟩ := SignPatterns.alon d hd ε hε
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
