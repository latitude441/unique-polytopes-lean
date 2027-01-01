/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SignPatterns.Strict

@[expose] public section

/-!
# Hand proof and fidelity statement

The number of the sign patterns of real polynomials, where the sign can be zero. It is a step of the proof of the theorem of Alon in `Library/SignPatterns/AlonBound.lean`.

=== HAND PROOF
sign_count. Let η > 0 be a lower bound for all |P_e(x)| that are not 0, for x in X. Take the 2m polynomials P_e - η/2 and P_e + η/2. None of them is 0 at a point of X. Let x and x' be in X and let all the 2m polynomials have the same signs at x and at x'. Then P_e(x) > 0 exactly if P_e(x) ≥ η, exactly if P_e(x) - η/2 > 0; and P_e(x) < 0 exactly if P_e(x) + η/2 < 0. So P_e has the same sign at x and at x' for all e, and x = x'. Use `strict_count` for the 2m polynomials.

choose_sum. Let 0 < n ≤ m and t = n/m ≤ 1. Then t^n times the sum of the C(m,j) for j ≤ n is at most the sum of the t^j C(m,j) for all j ≤ m. This is (1+t)^m ≤ e^(tm) = e^n. So the sum is at most (em/n)^n.

=== STATEMENTS AND FIDELITY
* sign_count : let P_e be m real polynomials of degree at most D ≥ 1 in n variables, and let X be a finite set of points such that two points of X with the same signs (negative, zero or positive) at all P_e are equal. Then X has at most (2D+2)^(2n) (C(2m,0) + ... + C(2m,n)) points.
* choose_sum : C(m,0) + ... + C(m,n) ≤ (em/n)^n for 0 < n ≤ m.
No statement of this file is in the paper. No hypothesis from the literature is used.
-/

set_option autoImplicit false

namespace SignPatterns

open MvPolynomial

variable {V ι : Type} [Fintype V] [Fintype ι]

/-- **The number of the sign patterns, with zeros.** Let `P e` be finitely many real polynomials of degree at most `D`, and let `X` be a finite set of points such that
two different points of `X` have different signs (negative, zero or positive) at some `P e`. Then `X` has at most `(2D + 2)^(2n) * (C(2m,0) + ... + C(2m,n))` points. -/
theorem sign_count (P : ι → MvPolynomial V ℝ) (D : ℕ) (hD : 1 ≤ D) (hP : ∀ e, (P e).totalDegree ≤ D) (X : Finset (V → ℝ))
    (hs : ∀ x ∈ X, ∀ x' ∈ X, (∀ e, SignType.sign (eval x (P e)) = SignType.sign (eval x' (P e))) → x = x') :
    X.card ≤ (2 * D + 2) ^ (2 * Fintype.card V) * ∑ j ∈ Finset.range (Fintype.card V + 1), (2 * Fintype.card ι).choose j := by
  classical
  obtain ⟨η, η0, hη⟩ := low (X ×ˢ (Finset.univ : Finset ι)) (fun p => if eval p.1 (P p.2) = 0 then 1 else |eval p.1 (P p.2)|) fun p _ => by
    split_ifs with h
    · exact one_pos
    · exact abs_pos.2 h
  have hη' : ∀ x ∈ X, ∀ e, eval x (P e) ≠ 0 → η ≤ |eval x (P e)| := fun x hx e h => by
    have := hη (x, e) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
    rwa [ite_eq_right h] at this
  have pos : ∀ x ∈ X, ∀ e, 0 < eval x (P e) → η ≤ eval x (P e) := fun x hx e h => by
    have := hη' x hx e h.ne'
    rwa [abs_of_pos h] at this
  have neg : ∀ x ∈ X, ∀ e, eval x (P e) < 0 → eval x (P e) ≤ -η := fun x hx e h => by
    have := hη' x hx e h.ne
    rw [abs_of_neg h] at this
    linarith
  let Q : ι ⊕ ι → MvPolynomial V ℝ := Sum.elim (fun e => P e - C (η / 2)) fun e => P e + C (η / 2)
  have hQ : ∀ e, (Q e).totalDegree ≤ D := by
    rintro (e | e)
    · exact (totalDegree_sub _ _).trans (max_le (hP e) (by rw [totalDegree_C]; exact Nat.zero_le _))
    · exact (totalDegree_add _ _).trans (max_le (hP e) (by rw [totalDegree_C]; exact Nat.zero_le _))
  have ev1 : ∀ x e, eval x (Q (Sum.inl e)) = eval x (P e) - η / 2 := fun x e => by simp [Q]
  have ev2 : ∀ x e, eval x (Q (Sum.inr e)) = eval x (P e) + η / 2 := fun x e => by simp [Q]
  have h := strict_count Q D hD hQ X ?_ ?_
  · rwa [Fintype.card_sum, ← two_mul] at h
  · rintro x hx (e | e) h0
    · rw [ev1] at h0
      have := pos x hx e (by linarith)
      linarith
    · rw [ev2] at h0
      have := neg x hx e (by linarith)
      linarith
  · intro x hx x' hx' h
    refine hs x hx x' hx' fun e => ?_
    have h1 := h (Sum.inl e)
    have h2 := h (Sum.inr e)
    rw [ev1, ev1] at h1
    rw [ev2, ev2] at h2
    have key : ∀ y ∈ X, ∀ y' ∈ X, 0 < (eval y (P e) - η / 2) * (eval y' (P e) - η / 2) → 0 < (eval y (P e) + η / 2) * (eval y' (P e) + η / 2) →
        (0 < eval y (P e) → 0 < eval y' (P e)) ∧ (eval y (P e) < 0 → eval y' (P e) < 0) := by
      intro y hy y' hy' k1 k2
      constructor
      · intro k
        have := pos y hy e k
        have k5 : 0 < eval y (P e) - η / 2 := by linarith
        have := (mul_pos_iff_of_pos_left k5).1 k1
        linarith
      · intro k
        have k3 := neg y hy e k
        by_contra k4
        nlinarith
    obtain ⟨a1, a2⟩ := key x hx x' hx' h1 h2
    obtain ⟨b1, b2⟩ := key x' hx' x hx (by rwa [mul_comm] at h1) (by rwa [mul_comm] at h2)
    rcases lt_trichotomy (eval x (P e)) 0 with k | k | k
    · rw [sign_neg k, sign_neg (a2 k)]
    · rcases lt_trichotomy (eval x' (P e)) 0 with k' | k' | k'
      · exact absurd (b2 k') (by rw [k]; exact lt_irrefl _)
      · rw [k, k']
      · exact absurd (b1 k') (by rw [k]; exact lt_irrefl _)
    · rw [sign_pos k, sign_pos (a1 k)]

/-- a bound for the first binomial coefficients -/
theorem choose_sum (n m : ℕ) (hn : 0 < n) (h : n ≤ m) : (∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ)) ≤ (Real.exp 1 * m / n) ^ n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m0 : (0 : ℝ) < m := by exact_mod_cast hn.trans_le h
  set t : ℝ := n / m with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one m0]; exact_mod_cast h
  have h1 : (∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ)) * t ^ n ≤ Real.exp n := by
    calc (∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ)) * t ^ n = ∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ) * t ^ n := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), t ^ j * 1 ^ (m - j) * (m.choose j : ℝ) := Finset.sum_le_sum fun j hj => by
          rw [one_pow, mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0.le t1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (m + 1), t ^ j * 1 ^ (m - j) * (m.choose j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun j _ _ => by positivity
      _ = (t + 1) ^ m := (add_pow t 1 m).symm
      _ ≤ (Real.exp t) ^ m := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp t) m
      _ = Real.exp n := by rw [← Real.exp_nat_mul, ht]; congr 1; field_simp
  rw [← le_div_iff₀ (by positivity)] at h1
  refine h1.trans (le_of_eq ?_)
  rw [ht, ← Real.exp_one_pow, ← div_pow]
  congr 1
  field_simp

end SignPatterns
