/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Section 1, "Realizations over number fields": the three real roots of `x³ - 4x - 1`.

HAND PROOF. Let `f = x³ - 4x - 1`. A rational root is an integer `n` with `n(n² - 4) = 1`, so `n = 1` or `n = -1`, and both fail. So `f` is irreducible and each root has
degree 3 over the rational numbers. The signs of `f` at `-2, -1, 0, 3` are `-, +, -, +`, so there are three real roots `a < b < c`. Then `a + b + c = 0`, `abc = 1` and
`a² + ab + b² = 4`, and the square of `δ = (a-b)(b-c)(c-a)` is the discriminant `4·4³ - 27 = 229`. If two roots generate the same field, then this field contains all
three roots, so it contains `δ`. The degree of `δ` divides 3 and is at most 2, so `δ` is rational. But 229 is not a square of a rational number. The fields are isomorphic,
because the roots have the same minimal polynomial.

FIDELITY. Printed: "Isomorphic subfields of $\RR$ can be different. For example, the three real roots of $x^3-4x-1$ generate three different real number fields."
Lean (`three_fields`): there are three different real numbers that are exactly the real roots; each field `ℚ⟮a i⟯` has degree 3 over the rational numbers; two different
roots generate different subfields of the real numbers; all three fields are isomorphic. This is the printed sentence.

Fidelity (verdict of a reader who did not write the file): `three_fields` SAME.
-/

open Polynomial IntermediateField

namespace UniquePolytopes.Text

theorem no_rat (q : ℚ) : q ^ 3 - 4 * q - 1 ≠ 0 := by
  intro h
  have hi : IsIntegral ℤ q := ⟨X ^ 3 - 4 * X - 1, by monicity!, by simpa using h⟩
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  have h1 : n * (n ^ 2 - 4) = 1 := by
    have : ((n * (n ^ 2 - 4) : ℤ) : ℚ) = 1 := by push_cast; simp at h; linear_combination h
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl <;> norm_num at h1

theorem irr : Irreducible (X ^ 3 - 4 * X - 1 : ℚ[X]) := by
  have hd : (X ^ 3 - 4 * X - 1 : ℚ[X]).natDegree = 3 := by compute_degree!
  have h0 : (X ^ 3 - 4 * X - 1 : ℚ[X]) ≠ 0 := by intro h; rw [h] at hd; simp at hd
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun q hq => no_rat q ?_
  have := (mem_roots h0).1 hq
  simpa using this

theorem minpoly_eq {a : ℝ} (h : a ^ 3 - 4 * a - 1 = 0) : minpoly ℚ a = X ^ 3 - 4 * X - 1 :=
  (minpoly.eq_of_irreducible_of_monic irr (by rw [map_sub, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one]; exact h) (by monicity!)).symm

theorem deg {a : ℝ} (h : a ^ 3 - 4 * a - 1 = 0) : IsIntegral ℚ a ∧ Module.finrank ℚ ℚ⟮a⟯ = 3 := by
  have hi : IsIntegral ℚ a := ⟨X ^ 3 - 4 * X - 1, by monicity!, by simpa using h⟩
  refine ⟨hi, ?_⟩
  rw [IntermediateField.adjoin.finrank hi, minpoly_eq h]; compute_degree!

theorem field_ne {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (ha : a ^ 3 - 4 * a - 1 = 0) (hb : b ^ 3 - 4 * b - 1 = 0)
    (hc : c ^ 3 - 4 * c - 1 = 0) : ℚ⟮a⟯ ≠ ℚ⟮b⟯ := by
  intro h
  have e1 : a ^ 2 + a * b + b ^ 2 = 4 := mul_left_cancel₀ (sub_ne_zero.2 hab) (by linear_combination ha - hb)
  have e2 : b ^ 2 + b * c + c ^ 2 = 4 := mul_left_cancel₀ (sub_ne_zero.2 hbc) (by linear_combination hb - hc)
  have e3 : a + b + c = 0 := mul_left_cancel₀ (sub_ne_zero.2 hca) (by linear_combination e2 - e1)
  have e4 : c = -a - b := by linarith
  have hA : a ∈ ℚ⟮a⟯ := mem_adjoin_simple_self ℚ a
  have hB : b ∈ ℚ⟮a⟯ := h ▸ mem_adjoin_simple_self ℚ b
  have hC : c ∈ ℚ⟮a⟯ := e4 ▸ sub_mem (neg_mem hA) hB
  have hD : (a - b) * (b - c) * (c - a) ∈ ℚ⟮a⟯ := mul_mem (mul_mem (sub_mem hA hB) (sub_mem hB hC)) (sub_mem hC hA)
  have sq : ((a - b) * (b - c) * (c - a)) ^ 2 = 229 := by
    subst e4
    have p : a * b * (-a - b) = 1 := by linear_combination ha - a * e1
    linear_combination (4 * (a ^ 2 + a * b + b ^ 2) ^ 2 + 16 * (a ^ 2 + a * b + b ^ 2) + 64) * e1 - 27 * (a * b * (-a - b) + 1) * p
  have fin : FiniteDimensional ℚ ℚ⟮a⟯ := adjoin.finiteDimensional (deg ha).1
  let d : ℚ⟮a⟯ := ⟨_, hD⟩
  have hd2 : d ^ 2 = 229 := Subtype.ext (sq.trans (map_ofNat (algebraMap ℚ⟮a⟯ ℝ) 229).symm)
  have hdi : IsIntegral ℚ d := Algebra.IsIntegral.isIntegral d
  have dv : (minpoly ℚ d).natDegree ∣ 3 := (deg ha).2 ▸ minpoly.degree_dvd hdi
  have le : (minpoly ℚ d).natDegree ≤ 2 := by
    have m : (X ^ 2 - 229 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [← m]
    refine natDegree_le_of_dvd (minpoly.dvd ℚ d ?_) (fun h => by rw [h] at m; simp at m)
    rw [map_sub, map_pow, aeval_X, hd2, map_ofNat, sub_self]
  have one : (minpoly ℚ d).natDegree = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).1 dv with h | h
    · exact h
    · omega
  obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.1 one
  have hq2 : q ^ 2 = 229 := by
    have : (algebraMap ℚ ℚ⟮a⟯) (q ^ 2) = algebraMap ℚ ℚ⟮a⟯ 229 := by rw [map_pow, hq, hd2]; simp
    exact (algebraMap ℚ ℚ⟮a⟯).injective this
  have hi : IsIntegral ℤ q := ⟨X ^ 2 - 229, by monicity!, by simp [hq2]⟩
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  have h1 : n ^ 2 = 229 := by simp at hq2; exact_mod_cast hq2
  have h2 : n ≤ 16 := by nlinarith
  have h3 : -16 ≤ n := by nlinarith
  interval_cases n <;> omega

/-- The three real roots of `x³ - 4x - 1` generate three different real number fields, and these fields are isomorphic. -/
theorem three_fields : ∃ a : Fin 3 → ℝ, Function.Injective a ∧ {x : ℝ | x ^ 3 - 4 * x - 1 = 0} = Set.range a ∧
    (∀ i, Module.finrank ℚ ℚ⟮a i⟯ = 3) ∧ (∀ i j, i ≠ j → ℚ⟮a i⟯ ≠ ℚ⟮a j⟯) ∧ ∀ i j, Nonempty (ℚ⟮a i⟯ ≃ₐ[ℚ] ℚ⟮a j⟯) := by
  let f : ℝ → ℝ := fun x => x ^ 3 - 4 * x - 1
  have hf : ∀ s, ContinuousOn f s := fun s => by unfold f; fun_prop
  obtain ⟨a, ha, ha0⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1) (hf _) (show (0 : ℝ) ∈ Set.Icc (f (-2)) (f (-1)) by norm_num [f])
  obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) (hf _) (show (0 : ℝ) ∈ Set.Icc (f 0) (f (-1)) by norm_num [f])
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3) (hf _) (show (0 : ℝ) ∈ Set.Icc (f 0) (f 3) by norm_num [f])
  simp only [f] at ha0 hb0 hc0
  have h1 : a ≠ b := by
    rintro rfl
    have : a = -1 := le_antisymm ha.2 hb.1
    rw [this] at ha0; norm_num at ha0
  have h2 : b ≠ c := by
    rintro rfl
    have : b = 0 := le_antisymm hb.2 hc.1
    rw [this] at hb0; norm_num at hb0
  have h3 : c ≠ a := by rintro rfl; linarith [hc.1, ha.2]
  have r : ∀ i : Fin 3, (![a, b, c] i) ^ 3 - 4 * (![a, b, c] i) - 1 = 0 := by
    intro i; fin_cases i <;> simpa
  refine ⟨![a, b, c], ?_, ?_, fun i => (deg (r i)).2, ?_, fun i j => ⟨minpoly.algEquiv (deg (r i)).1.isAlgebraic ((minpoly_eq (r i)).trans (minpoly_eq (r j)).symm)⟩⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first | exact h1 h | exact h1 h.symm | exact h2 h | exact h2 h.symm | exact h3 h | exact h3 h.symm
  · ext x
    constructor
    · intro hx
      have e1 : a ^ 2 + a * b + b ^ 2 = 4 := mul_left_cancel₀ (sub_ne_zero.2 h1) (by linear_combination ha0 - hb0)
      have e2 : b ^ 2 + b * c + c ^ 2 = 4 := mul_left_cancel₀ (sub_ne_zero.2 h2) (by linear_combination hb0 - hc0)
      have e3 : a + b + c = 0 := mul_left_cancel₀ (sub_ne_zero.2 h3) (by linear_combination e2 - e1)
      have e4 : c = -a - b := by linarith
      have k : (x - a) * (x - b) * (x - c) = 0 := by
        have hx' : x ^ 3 - 4 * x - 1 = 0 := hx
        subst e4
        linear_combination hx' - ha0 + (a - x) * e1
      rcases mul_eq_zero.1 k with k | k
      · rcases mul_eq_zero.1 k with k | k
        · exact ⟨0, by simp; linarith⟩
        · exact ⟨1, by simp; linarith⟩
      · exact ⟨2, by simp; linarith⟩
    · rintro ⟨i, rfl⟩; exact r i
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | skip
    · exact field_ne h1 h2 h3 ha0 hb0 hc0
    · exact (field_ne h3 h1 h2 hc0 ha0 hb0).symm
    · exact (field_ne h1 h2 h3 ha0 hb0 hc0).symm
    · exact field_ne h2 h3 h1 hb0 hc0 ha0
    · exact field_ne h3 h1 h2 hc0 ha0 hb0
    · exact (field_ne h2 h3 h1 hb0 hc0 ha0).symm

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.three_fields
