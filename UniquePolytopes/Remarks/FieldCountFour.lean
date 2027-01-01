/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.DenseSystem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# N^((4-ε)N) types for each real number field

HAND PROOF. Let `ε <= 1`, `η = ε/100`, `r = floor(N^(1/2 - η))`, `s = floor(sqrt N) + 1`. Take the polytopes of the module `DenseSystem` with the scale `r`, with `s^2 >= N` squares and with the pool of at least `r^(8 - ε/10)` caps. The host has
`B <= a + 120 r s <= a + 240 N^(1-η)` vertices, where `a` depends only on `K`. Fill `M = N - B` squares. Then each polytope has exactly `N` vertices, and `M >= (1-η) N` for all large `N`. There are at least
`r^((8 - ε/10) M) >= N^((1/2 - 2η)(8 - ε/10)(1-η) N) >= N^((4 - ε/2) N)` choices, and at most `N^8` of them have one combinatorial type. So there are at least `N^((4 - ε/2) N - 8) >= N^((4-ε) N)` types for all large `N`.

FIDELITY. Printed (Proposition 11.6): "Let K be a real number field and let ε > 0. For all sufficiently large N there are at least N^((4-ε)N) combinatorial types of projectively unique 4-polytopes with
exactly N vertices and with the least field of realization K." Lean (`field_count_four`): for each subfield `K` of `ℝ` of finite degree over `ℚ` and each `ε > 0` there is `N0` such that for each `N ≥ N0` there is a list of `k ≥ N^((4-ε)N)`
polytopes of dimension 4, each projectively unique, with exactly `N` vertices, with a realization over a subfield `L` of `ℝ` if and only if `K ≤ L`, and no two of them combinatorially equivalent. Reader, who saw the Lean statement without its comments and without the paper: SAME.
-/

namespace UniquePolytopes.Strength

open Module

theorem numbers_four (a r0 : ℕ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ r s : ℕ, 0 < r ∧ r0 ≤ r ∧ N ≤ s * s ∧ a + 120 * (r * s) ≤ N ∧
    ∀ M : ℕ, N ≤ a + 120 * (r * s) + M → ∀ Q : ℝ, (r : ℝ) ^ (8 - ε / 10) ≤ Q → ((N : ℝ) ^ ((4 - ε) * N) + 1) * (N : ℝ) ^ 8 ≤ Q ^ M := by
  let η : ℝ := ε / 100
  have hη : 0 < η := by simp only [η]; positivity
  have hη1 : η ≤ 1 / 100 := by simp only [η]; linarith
  have t1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η) Filter.atTop Filter.atTop := (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  have t2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 2 * η)) Filter.atTop Filter.atTop := (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have t3 : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 ((t1.eventually_ge_atTop (max 2 ((a + 240) / η))).and ((t2.eventually_ge_atTop (max 1 r0)).and (t3.eventually_ge_atTop (max 2 (18 / ε)))))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hN0 N hN
  obtain ⟨e1, e1'⟩ := max_le_iff.1 e1
  obtain ⟨e2, e2'⟩ := max_le_iff.1 e2
  obtain ⟨e3, e3'⟩ := max_le_iff.1 e3
  have Npos : (0 : ℝ) < N := by linarith
  have N1 : (1 : ℝ) ≤ N := by linarith
  let r : ℕ := ⌊(N : ℝ) ^ (1 / 2 - η)⌋₊
  let s : ℕ := Nat.sqrt N + 1
  have split : (N : ℝ) ^ (1 / 2 - η) = (N : ℝ) ^ (1 / 2 - 2 * η) * (N : ℝ) ^ η := by rw [← Real.rpow_add Npos]; congr 1; ring
  have rlow : (N : ℝ) ^ (1 / 2 - 2 * η) ≤ r := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 2 - η))
    have h2 : (N : ℝ) ^ (1 / 2 - 2 * η) * 2 ≤ (N : ℝ) ^ (1 / 2 - η) := by rw [split]; gcongr
    show _ ≤ ((⌊(N : ℝ) ^ (1 / 2 - η)⌋₊ : ℕ) : ℝ)
    linarith
  have rup : (r : ℝ) ≤ (N : ℝ) ^ (1 / 2 - η) := Nat.floor_le (by positivity)
  have r1 : (1 : ℝ) ≤ r := e2.trans rlow
  have sup : (s : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h2 : ((Nat.sqrt N : ℕ) : ℝ) ≤ √N := Real.nat_sqrt_le_real_sqrt
    have h3 : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 N1
    simp only [s]; push_cast; linarith
  have rs : ((a : ℝ) + 120 * (r * s)) ≤ η * N := by
    have h2 : (r : ℝ) * s ≤ 2 * (N : ℝ) ^ (1 - η) := by
      calc (r : ℝ) * s ≤ (N : ℝ) ^ (1 / 2 - η) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
        _ = 2 * ((N : ℝ) ^ (1 / 2 - η) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add Npos]; congr 2; ring
    have h3 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - η) := Real.one_le_rpow N1 (by linarith)
    have h4 : (N : ℝ) = (N : ℝ) ^ (1 - η) * (N : ℝ) ^ η := by rw [← Real.rpow_add Npos]; simp
    rw [div_le_iff₀ hη] at e1'
    have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    calc (a : ℝ) + 120 * (r * s) ≤ (a + 240) * (N : ℝ) ^ (1 - η) := by nlinarith
      _ ≤ ((N : ℝ) ^ η * η) * (N : ℝ) ^ (1 - η) := by gcongr
      _ = η * ((N : ℝ) ^ (1 - η) * (N : ℝ) ^ η) := by ring
      _ = _ := by rw [← h4]
  refine ⟨r, s, by exact_mod_cast (by linarith : (0 : ℝ) < r), by exact_mod_cast e2'.trans rlow, ?_, ?_, fun M hM Q hQ => ?_⟩
  · exact (Nat.lt_succ_sqrt N).le
  · have : ((a : ℝ) + 120 * (r * s)) ≤ N := rs.trans (by nlinarith)
    exact_mod_cast this
  have hM' : (N : ℝ) ≤ a + 120 * (r * s) + M := by exact_mod_cast hM
  have Mlow : (1 - η) * N ≤ M := by linarith
  have ex : (4 - ε / 2) ≤ (1 / 2 - 2 * η) * (8 - ε / 10) * (1 - η) := by simp only [η]; nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]
  have big : (N : ℝ) ^ ((4 - ε / 2) * N) ≤ Q ^ M := by
    have p1 : 0 ≤ 8 - ε / 10 := by linarith
    have p2 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 / 2 - 2 * η) * (8 - ε / 10)) := Real.one_le_rpow N1 (mul_nonneg (by linarith) p1)
    calc (N : ℝ) ^ ((4 - ε / 2) * N) ≤ (N : ℝ) ^ ((1 / 2 - 2 * η) * (8 - ε / 10) * (1 - η) * N) := Real.rpow_le_rpow_of_exponent_le N1 (by gcongr)
      _ = ((N : ℝ) ^ ((1 / 2 - 2 * η) * (8 - ε / 10))) ^ ((1 - η) * N) := by rw [← Real.rpow_mul Npos.le]; congr 1; ring
      _ ≤ ((N : ℝ) ^ ((1 / 2 - 2 * η) * (8 - ε / 10))) ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_le p2 Mlow
      _ = ((N : ℝ) ^ ((1 / 2 - 2 * η) * (8 - ε / 10))) ^ M := Real.rpow_natCast _ _
      _ = (((N : ℝ) ^ (1 / 2 - 2 * η)) ^ (8 - ε / 10)) ^ M := by rw [← Real.rpow_mul Npos.le]
      _ ≤ ((r : ℝ) ^ (8 - ε / 10)) ^ M := by
          refine pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by positivity) rlow p1) _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hQ _
  refine le_trans ?_ big
  have b1 : (1 : ℝ) ≤ (N : ℝ) ^ ((4 - ε) * N) := Real.one_le_rpow N1 (mul_nonneg (by linarith) Npos.le)
  calc ((N : ℝ) ^ ((4 - ε) * N) + 1) * (N : ℝ) ^ 8 ≤ ((N : ℝ) ^ ((4 - ε) * N) * N) * (N : ℝ) ^ 8 := by gcongr; nlinarith
    _ = (N : ℝ) ^ ((4 - ε) * N + 9) := by rw [Real.rpow_add Npos, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le N1 ?_
        rw [div_le_iff₀ h0] at e3'
        linarith

/-- **`N^((4-ε)N)` types for each real number field**, with exactly `N` vertices. -/
theorem field_count_four (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (k : ℕ) (V : Fin k → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ Fintype.card (V t) = N ∧
        ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ K ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') := by
  classical
  let δ := min ε 1
  have d0 : 0 < δ := lt_min hε one_pos
  obtain ⟨a, fam⟩ := Dense.dense K hK
  obtain ⟨r0, hr0⟩ := Pool.pool (δ / 10) (by positivity)
  obtain ⟨N0, hN0⟩ := numbers_four a r0 δ d0 (min_le_right _ _)
  refine ⟨max N0 1, fun N hN => ?_⟩
  obtain ⟨hN, N1⟩ := max_le_iff.1 hN
  obtain ⟨r, s, rp, rr, hs, hB, est⟩ := hN0 N hN
  obtain ⟨B, B1, fam⟩ := fam r s rp
  obtain ⟨P, nice, cP⟩ := hr0 r rr
  obtain ⟨M, hM⟩ : ∃ M, B + M = N := ⟨N - B, by omega⟩
  obtain ⟨I, fI, v, h1, h2⟩ := fam M (by omega) P nice
  rw [hM] at h2
  have est := est M (by omega) P.card cP
  let k := ⌈(N : ℝ) ^ ((4 - δ) * N)⌉₊
  have size : k * N ^ 8 ≤ Fintype.card (Fin M → P) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have h3 : (k : ℝ) ≤ (N : ℝ) ^ ((4 - δ) * N) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have : ((k * N ^ 8 : ℕ) : ℝ) ≤ (P.card : ℝ) ^ M := by
      refine le_trans ?_ est
      rw [Nat.cast_mul, Nat.cast_pow]; gcongr
    exact_mod_cast this
  obtain ⟨φ, hφ⟩ := PT4.Cap.Cnt.classes (fun f g => Challenge.CombEquiv (v f) (v g))
    (fun _ => PT4.Cap.Cnt.ce_refl _) (fun _ _ h => PT4.Cap.Cnt.ce_symm h) (fun _ _ _ h h' => PT4.Cap.Cnt.ce_trans h h')
    _ (pow_pos N1 8) h2 k size
  refine ⟨k, fun t => I (φ t), fun t => fI _, fun t => v (φ t), le_trans ?_ (Nat.le_ceil _), fun t => ?_, hφ⟩
  · have : (1 : ℝ) ≤ N := by exact_mod_cast N1
    refine Real.rpow_le_rpow_of_exponent_le this ?_
    have := min_le_left ε 1
    gcongr
  · obtain ⟨p1, p2, p3, p4⟩ := h1 (φ t)
    exact ⟨p1, p2, p3.trans hM, p4⟩

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.field_count_four
