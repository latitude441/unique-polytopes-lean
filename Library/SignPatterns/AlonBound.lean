/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SignPatterns.Signs
public import Library.SignPatterns.FacesFromSigns
public import Library.SignPatterns.TypeNumbers

@[expose] public section

/-!
# Hand proof and fidelity statement

An upper bound for the number of the labelled types of d-polytopes with N vertices: N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), 62-71, Theorem 5.1, in the form in which the paper "Lower bounds for the numbers of simplicial and of projectively unique polytopes" cites it. That is "the paper" below. The printed Remark 1.3 (numbers as in `UniquePolytopes/CORRESPONDENCE.md`) does not use this theorem. Here it has a formal proof.

=== HAND PROOF
labelled_count. Take Nd variables, one for each coordinate of N points in R^d. For each list s of d + 1 indices take the determinant of the vectors (1, v_{s(r)}). These are m = N^(d+1) polynomials of degree at most d + 1. Choose one polytope for each labelled type. Let two of the chosen polytopes have the same signs at all these determinants. By `face_of_signs`, used in both directions, they have the same faces, so they have the same labelled type and are equal. By `sign_count` with D = d + 1 and n = Nd the number of the labelled types is at most (2(d+1)+2)^(2Nd) times the sum of the C(2N^(d+1), j) for j ≤ Nd.

labelled_upper. For N > d we have Nd ≤ 2N^(d+1), so by `choose_sum` the sum is at most (2e N^(d+1)/(Nd))^(Nd) ≤ (2e N^d)^(Nd). Let A = 2e(2(d+1)+2)². The number of the labelled types is at most A^(Nd) N^(d·Nd) = (A^d)^N N^(d² N). If N ≥ (A^d)^(1/ε), then A^d ≤ N^ε, and the bound is at most N^((d²+ε)N).

alon. This is `labelled_upper` for d ≥ 4.

Remark on the method. The known proofs count sign patterns with theorems of Milnor, Thom or Warren. Here the count is `sign_count`, which has an elementary proof in the files of this folder.

=== STATEMENTS AND FIDELITY
* alon : the statement `UniquePolytopes.Remark13.Alon_Theorem_5_1`, with no hypothesis: for each d ≥ 4 and each ε > 0 there is an N0 such that for each N ≥ N0 there are at most N^((d²+ε)N) labelled types of d-polytopes with N vertices.
* labelled_upper : the same bound for each d ≥ 1.
* labelled_count : an explicit bound for all N and d.
`labelledNumber N d` is the number of the sets of subsets of {0, ..., N-1} that are the family of the vertex sets of the faces of a d-polytope in R^d whose vertices are the N points v_0, ..., v_{N-1} (`Labelled`, in `Library/SignPatterns/TypeNumbers.lean`). So two polytopes have the same labelled type exactly if the identity of the labels is an isomorphism of the face lattices, and `Labelled N d` is a finite set, so that `ncard` is the true number.
Printed (introduction of the paper, on the number of labelled types): "Alon proved the upper bound N^{(d²+ε)N} for all d-polytopes and large N [2, Theorem 5.1]".
Difference from the source: this file proves the form that the paper cites. The article was not compared again with this form.
-/

set_option autoImplicit false

namespace SignPatterns

open MvPolynomial UniquePolytopes.Remark13

variable {N d : ℕ}

/-- the matrix of the vectors `(1, v i)` for the indices `s`, with variables for the coordinates -/
noncomputable def mat (s : Fin (d + 1) → Fin N) : Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial (Fin N × Fin d) ℝ) :=
  Matrix.of fun r => Fin.cons 1 fun k => X (s r, k)

theorem eval_det (s : Fin (d + 1) → Fin N) (v : Fin N → Fin d → ℝ) :
    eval (fun p : Fin N × Fin d => v p.1 p.2) (mat s).det = Matrix.det (Matrix.of fun r => lift (v (s r))) := by
  rw [RingHom.map_det]
  congr 1
  ext r k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [mat, lift]

theorem degree_det (s : Fin (d + 1) → Fin N) : (mat s).det.totalDegree ≤ d + 1 := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun σ _ => ?_
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  generalize σ i = r
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [mat]

/-- The number of the labelled types, for all `N` and `d`. -/
theorem labelled_count (N d : ℕ) :
    labelledNumber N d ≤ (2 * (d + 1) + 2) ^ (2 * (N * d)) * ∑ j ∈ Finset.range (N * d + 1), (2 * N ^ (d + 1)).choose j := by
  classical
  have fin : (Labelled N d).Finite := Set.toFinite _
  have rep : ∀ T : Set (Set (Fin N)), ∃ v : Fin N → Fin d → ℝ, T ∈ Labelled N d → PU6.IsPolytope v ∧ T = {Z | PU6.IsFace v Z} := by
    intro T
    by_cases h : T ∈ Labelled N d
    · obtain ⟨p, hp⟩ := h
      exact ⟨p.1, fun _ => ⟨p.2, hp⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose v hv using rep
  let g : Set (Set (Fin N)) → (Fin N × Fin d → ℝ) := fun T p => v T p.1 p.2
  have same : ∀ T ∈ Labelled N d, ∀ T' ∈ Labelled N d,
      (∀ s : Fin (d + 1) → Fin N, SignType.sign (eval (g T) (mat s).det) = SignType.sign (eval (g T') (mat s).det)) → T = T' := by
    intro T hT T' hT' h
    simp only [g, eval_det] at h
    rw [(hv T hT).2, (hv T' hT').2]
    ext Z
    exact ⟨face_of_signs _ _ (hv T hT).1.1 h Z, face_of_signs _ _ (hv T' hT').1.1 (fun s => (h s).symm) Z⟩
  have inj : Set.InjOn g fin.toFinset := by
    intro T hT T' hT' h
    exact same T (fin.mem_toFinset.1 hT) T' (fin.mem_toFinset.1 hT') fun s => by rw [h]
  have h := sign_count (fun s : Fin (d + 1) → Fin N => (mat s).det) (d + 1) (by omega) degree_det (fin.toFinset.image g) (by
    intro x hx x' hx' h
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hx'
    rw [same T (fin.mem_toFinset.1 hT) T' (fin.mem_toFinset.1 hT') h])
  rw [Finset.card_image_of_injOn inj, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  rwa [labelledNumber, Set.ncard_eq_toFinset_card _ fin]

/-- **The bound of Alon for labelled types**, for each `d ≥ 1`: for each `ε > 0` and all large `N` there are at most `N^((d² + ε) N)` labelled types of `d`-polytopes
with `N` vertices. -/
theorem labelled_upper (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (labelledNumber N d : ℝ) ≤ (N : ℝ) ^ (((d : ℝ) ^ 2 + ε) * N) := by
  set A : ℝ := (2 * (d + 1) + 2) ^ 2 * (Real.exp 1 * 2) with hA
  have A1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : (1 : ℝ) ≤ (2 * (d + 1) + 2) ^ 2 := one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    rw [hA]; nlinarith
  have A0 : 0 < A := by linarith
  obtain ⟨N1, h1⟩ := exists_nat_ge ((A ^ d) ^ (1 / ε))
  refine ⟨N1 + d + 1, fun N hN => ?_⟩
  have n0 : 0 < N := by omega
  have p : (0 : ℝ) < N := by exact_mod_cast n0
  have p1 : (1 : ℝ) ≤ N := by exact_mod_cast n0
  have q : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : A ^ d ≤ (N : ℝ) ^ ε := by
    have h3 : (A ^ d) ^ (1 / ε) ≤ (N : ℝ) := h1.trans (by exact_mod_cast (by omega : N1 ≤ N))
    have h4 := Real.rpow_le_rpow (by positivity) h3 hε.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at h4
  have h3 : N * d ≤ 2 * N ^ (d + 1) := by
    have h4 : d ≤ N ^ d := (by omega : d ≤ N).trans (Nat.le_self_pow (by omega) N)
    calc N * d ≤ N * N ^ d := Nat.mul_le_mul_left _ h4
      _ = N ^ (d + 1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := by omega
  have h4 := choose_sum (N * d) (2 * N ^ (d + 1)) (Nat.mul_pos n0 (by omega)) h3
  have h5 : (labelledNumber N d : ℝ) ≤ (2 * (d + 1) + 2) ^ (2 * (N * d)) * ∑ j ∈ Finset.range (N * d + 1), ((2 * N ^ (d + 1)).choose j : ℝ) := by
    exact_mod_cast labelled_count N d
  refine h5.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_)
  have h6 : Real.exp 1 * ((2 * N ^ (d + 1) : ℕ) : ℝ) / ((N * d : ℕ) : ℝ) ≤ Real.exp 1 * 2 * (N : ℝ) ^ d := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have : Real.exp 1 * (2 * (N : ℝ) ^ (d + 1)) = Real.exp 1 * 2 * (N : ℝ) ^ d * (N * 1) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q p.le) (by positivity)
  calc (2 * ((d : ℝ) + 1) + 2) ^ (2 * (N * d)) * (Real.exp 1 * ((2 * N ^ (d + 1) : ℕ) : ℝ) / ((N * d : ℕ) : ℝ)) ^ (N * d)
      ≤ (2 * ((d : ℝ) + 1) + 2) ^ (2 * (N * d)) * (Real.exp 1 * 2 * (N : ℝ) ^ d) ^ (N * d) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h6 _) (by positivity)
    _ = (A ^ d) ^ N * ((N : ℝ) ^ (d ^ 2)) ^ N := by
        rw [hA]
        generalize 2 * ((d : ℝ) + 1) + 2 = b
        generalize Real.exp 1 * 2 = c
        generalize (N : ℝ) = y
        ring
    _ ≤ ((N : ℝ) ^ ε) ^ N * ((N : ℝ) ^ (d ^ 2)) ^ N := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)
    _ = (N : ℝ) ^ (((d : ℝ) ^ 2 + ε) * N) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ ε), ← Real.rpow_mul p.le, ← Real.rpow_natCast ((N : ℝ) ^ (d ^ 2)), ← Real.rpow_natCast (N : ℝ) (d ^ 2),
          ← Real.rpow_mul p.le, ← Real.rpow_add p]
        congr 1
        push_cast; ring

/-- **N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1**, in the form of `UniquePolytopes.Remark13.Alon_Theorem_5_1`: a bound for fixed `d ≥ 4` and all large `N`. -/
theorem alon : Alon_Theorem_5_1 := fun d hd ε hε => labelled_upper d (by omega) ε hε

end SignPatterns
