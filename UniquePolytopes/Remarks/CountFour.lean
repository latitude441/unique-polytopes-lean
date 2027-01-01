/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.LargeDimension
public import UniquePolytopes.Remarks.FieldCountFour

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem 1.2 with the exponent 4: N^((4-ε)N) projectively unique d-polytopes for each d ≥ 4

HAND PROOF. Let `T(d)` be the statement: for each `ε > 0` there is `N0` such that for each `N ≥ N0` there are at least `N^((4-ε)N)`
projectively unique `d`-polytopes with exactly `N` vertices, no two of them combinatorially equivalent.

1. `T(4)`. Use Proposition 11.6 (`field_count_four`) for the number field `ℚ`, and forget the condition on the field. The vertices get the names
`0, ..., N-1`. New names change neither the polytope nor its type, and they keep projective uniqueness.

2. `T(d)` gives `T(d+1)`. Let `ε > 0`, and take `N0` from `T(d)` for `ε/2`. Let `N = M + 1` with `M ≥ N0`, `M ≥ 3` and `M ≥ 24/ε`. There are
`k ≥ M^((4-ε/2)M)` polytopes of dimension `d` with `M` vertices. The pyramid over each of them is a projectively unique `(d+1)`-polytope (Lemma 2.1 (a)). It has
`M + 1 = N` vertices. If two of the pyramids are combinatorially equivalent, then so are the bases (Lemma 2.1 (b)). So the `k` pyramids have `k` different types.

3. The numbers. We show `(M+1)^((4-ε)(M+1)) ≤ M^((4-ε/2)M)`. Put `l = log M`; then `l ≥ 1`. We have `log(M+1) ≤ l + 1/M`, so `(M+1) log(M+1) ≤ M l + l + 2 ≤ M l + 3 l`.
If `ε ≤ 4`, then `(4-ε)(M+1) log(M+1) ≤ (4-ε) M l + 12 l ≤ (4-ε) M l + (ε/2) M l`, because `(ε/2) M ≥ 12`. This is `(4-ε/2) M l`.
If `ε > 4`, then `4 - ε < 0`, and `(M+1) log(M+1) ≥ M l` gives `(4-ε)(M+1) log(M+1) ≤ (4-ε) M l ≤ (4-ε/2) M l`.

4. Induction on `d` from `d = 4` gives `T(d)` for each `d ≥ 4`. The polytopes for `d > 4` are iterated pyramids over 4-polytopes with `N - (d-4)` vertices.

FIDELITY. This is Theorem 1.2 as printed. The theorem `UniquePolytopes.thm_count` is the first count of Section 7, with `1 - ε` in the place of `4 - ε`. Lean
(`count_four`): for each natural `d ≥ 4` and each real `ε > 0` there is `N0` such that for each natural `N ≥ N0` there are a natural number `K ≥ N^((4-ε)N)` (real power)
and `K` families `Fin N → ℝ^d`, each of them a projectively unique `d`-polytope that lists its `N` vertices once, and no two of them combinatorially equivalent.
The types are counted without labels: `CombEquiv` allows each bijection of the vertices. `N0` depends on `d` and `ε`.
The statement does not give a field of realization, and it does not say that the polytopes are pyramids or that they are not pyramids. No published result is assumed.

RELATION TO OTHER STATEMENTS. The theorem `thm_strong_dim` (Remark 1.3 (b)) has the exponent `d(⌊d/2⌋ - 1) - ε`. This is `4 - ε` for `d = 4`,
`5 - ε` for `d = 5` and at least `12 - ε` for `d ≥ 6`. The proof here uses only Proposition 11.6 and Lemma 2.1.

`Remarks.lean` does not import this module, because it uses `FieldCountFour`; the reason is in the first comment of `Separate.lean`.
-/

namespace UniquePolytopes.Strength

open PU6 (IsPolytope ProjectivelyUnique CombEquiv)

/-- Step 3 of the hand proof: one vertex more costs only a part of `ε`. -/
theorem numbers_pyramid (ε : ℝ) (hε : 0 < ε) (M : ℕ) (h3 : 3 ≤ M) (hM : 24 / ε ≤ M) :
    ((M + 1 : ℕ) : ℝ) ^ ((4 - ε) * ((M + 1 : ℕ) : ℝ)) ≤ (M : ℝ) ^ ((4 - ε / 2) * M) := by
  have m3 : (3 : ℝ) ≤ M := by exact_mod_cast h3
  have m0 : (0 : ℝ) < M := by linarith
  have l1 : 1 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le m0]
    linarith [Real.exp_one_lt_d9]
  have up : Real.log ((M : ℝ) + 1) ≤ Real.log M + 1 / M := by
    have e : (M : ℝ) + 1 = M * (1 + 1 / M) := by field_simp
    have p : (0 : ℝ) < 1 + 1 / M := by positivity
    rw [e, Real.log_mul m0.ne' p.ne']
    linarith [Real.log_le_sub_one_of_pos p]
  have low : Real.log M ≤ Real.log ((M : ℝ) + 1) := Real.log_le_log m0 (by linarith)
  have big : ((M : ℝ) + 1) * Real.log ((M : ℝ) + 1) ≤ M * Real.log M + 3 * Real.log M := by
    have h1 : ((M : ℝ) + 1) * Real.log ((M : ℝ) + 1) ≤ (M + 1) * (Real.log M + 1 / M) := by gcongr
    have h2 : ((M : ℝ) + 1) * (Real.log M + 1 / M) = M * Real.log M + Real.log M + 1 + 1 / M := by field_simp; ring
    have h4 : 1 / (M : ℝ) ≤ 1 := by rw [div_le_one m0]; linarith
    linarith
  have small : (M : ℝ) * Real.log M ≤ ((M : ℝ) + 1) * Real.log ((M : ℝ) + 1) := by gcongr; linarith
  have eM : 24 ≤ (M : ℝ) * ε := by rwa [div_le_iff₀ hε] at hM
  have main : (4 - ε) * (((M : ℝ) + 1) * Real.log ((M : ℝ) + 1)) ≤ (4 - ε / 2) * (M * Real.log M) := by
    have l0 : 0 ≤ Real.log M := by linarith
    rcases le_total ε 4 with h | h
    · have h1 := mul_le_mul_of_nonneg_left big (sub_nonneg.2 h)
      have h2 := mul_le_mul_of_nonneg_right eM l0
      nlinarith [mul_nonneg hε.le l0]
    · have h1 := mul_le_mul_of_nonpos_left small (sub_nonpos.2 h)
      nlinarith [mul_nonneg hε.le (mul_nonneg m0.le l0)]
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos m0]
  refine Real.exp_le_exp.2 ?_
  push_cast
  linarith

/-- New names `0, ..., N-1` for the vertices of each polytope of a list with pairwise different types. -/
theorem rename_list {k N d : ℕ} (V : Fin k → Type) [∀ t, Fintype (V t)] (v : ∀ t, V t → Fin d → ℝ) (c : ∀ t, Fintype.card (V t) = N)
    (h : ∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) (h' : ∀ t t', t ≠ t' → ¬ CombEquiv (v t) (v t')) :
    ∃ w : Fin k → Fin N → Fin d → ℝ, (∀ t, IsPolytope (w t) ∧ ProjectivelyUnique (w t)) ∧ ∀ t t', t ≠ t' → ¬ CombEquiv (w t) (w t') := by
  let s : ∀ t, Fin N ≃ V t := fun t => (finCongr (c t).symm).trans (Fintype.equivFin (V t)).symm
  have e : ∀ t, CombEquiv (fun i => v t (s t i)) (v t) := fun t => ⟨s t, PT4.G.face_rename (v t) (s t)⟩
  refine ⟨fun t i => v t (s t i), fun t => Text.relabel (s t) (h t), fun t t' n q => h' t t' n ?_⟩
  exact PT4.Cap.Cnt.ce_trans (PT4.Cap.Cnt.ce_symm (e t)) (PT4.Cap.Cnt.ce_trans q (e t'))

/-- The number field `ℚ`, as the least subfield of `ℝ`. -/
theorem finite_bot : FiniteDimensional ℚ (⊥ : Subfield ℝ) := by
  let f : ℚ →ₗ[ℚ] (⊥ : Subfield ℝ) :=
    { toFun := fun r => (r : (⊥ : Subfield ℝ))
      map_add' := fun x y => by simp
      map_smul' := fun r x => by simp [Rat.smul_def] }
  refine Module.Finite.of_surjective f fun x => ?_
  have : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange := bot_le
  obtain ⟨r, hr⟩ := this x.2
  exact ⟨r, Subtype.ext (by simpa [f] using hr)⟩

/-- **Theorem 1.2 with the exponent 4.** For each `d ≥ 4` and each `ε > 0` there are, for all large `N`, at least `N ^ ((4 - ε) N)` projectively unique `d`-polytopes with exactly `N` vertices,
no two of them combinatorially equivalent. The hand proof and the fidelity statement are in the first comment of this file. -/
theorem count_four (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ t t', t ≠ t' → ¬ CombEquiv (v t) (v t') := by
  induction d, hd using Nat.le_induction generalizing ε with
  | base =>
    obtain ⟨N0, h⟩ := field_count_four ⊥ finite_bot ε hε
    refine ⟨N0, fun N hN => ?_⟩
    obtain ⟨k, V, _, v, hk, hv, hv'⟩ := h N hN
    obtain ⟨w, hw, hw'⟩ := rename_list V v (fun t => (hv t).2.2.1) (fun t => ⟨(hv t).1, (hv t).2.1⟩) hv'
    exact ⟨k, w, hk, hw, hw'⟩
  | succ d _ ih =>
    obtain ⟨N0, h⟩ := ih (ε / 2) (by positivity)
    refine ⟨max N0 (max 3 ⌈24 / ε⌉₊) + 1, fun N hN => ?_⟩
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    obtain ⟨h0, h1⟩ := max_le_iff.1 (Nat.le_of_succ_le_succ hN)
    obtain ⟨h3, h24⟩ := max_le_iff.1 h1
    obtain ⟨k, v, hk, hv, hv'⟩ := h M h0
    obtain ⟨w, hw, hw'⟩ := rename_list (N := M + 1) (fun _ : Fin k => Option (Fin M)) (fun t => PT4.G.pyr (v t))
      (fun _ => by rw [Fintype.card_option, Fintype.card_fin])
      (fun t => PL.U1.lem_pyramid_a (hv t).1 (hv t).2 (Text.pyr_over (v t)))
      (fun t t' n q => hv' t t' n (PL.U1.lem_pyramid_b (Text.pyr_over (v t)) (Text.pyr_over (v t')) q))
    exact ⟨k, w, (numbers_pyramid ε hε M h3 (Nat.ceil_le.1 h24)).trans hk, hw, hw'⟩

end UniquePolytopes.Strength
