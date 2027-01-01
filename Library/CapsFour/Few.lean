/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsFour.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. n >= 1, z = e^(2 pi i / n), and for a residue e modulo n the exponent e.val is the representative of e in 0, ..., n-1. chi(e) = z^(e.val). Also th = 2 pi / n and ang(e) = e.val times th.

root_sum. Let n be prime and c(e), e modulo n, integers with sum over e of c(e) z^(e.val) = 0. Let P = sum over e of c(e) X^(e.val), a polynomial with integer coefficients. The exponents e.val are different for different e, so the coefficient of X^(e.val) in P is c(e), and P has degree at most n - 1. P(z) = 0. The number z is a primitive n-th root of unity, and its minimal polynomial over the integers is the cyclotomic polynomial Phi_n = 1 + X + ... + X^(n-1). So P = Phi_n R with an integer polynomial R. If R = 0, it is the constant 0. If R is not 0, then deg P = (n - 1) + deg R, as Phi_n is monic of degree n - 1; since deg P <= n - 1, R is a constant k. So all coefficients of P of the degrees 0, ..., n-1 are k, and c(e) = k for all e.

The character. prim: z is a primitive n-th root of unity. chi_zero: 0.val = 0, so chi(0) = 1. chi_add: (a + b).val is a.val + b.val reduced modulo n, and z^n = 1; so chi(a + b) = z^(a.val + b.val) = chi(a) chi(b). chi_neg_mul: chi(-a) chi(a) = chi(0) = 1.
chi_eq: z^(a.val) = e^(i a.val 2 pi / n) = e^(i ang a) = cos(ang a) + i sin(ang a).
chi_neg_eq: (cos(ang a) - i sin(ang a)) chi(a) = cos^2 + sin^2 = 1 by chi_eq. So chi(a) is not 0. By chi_neg_mul, chi(-a) and cos(ang a) - i sin(ang a) have the same product with chi(a), so they are equal.

=== STATEMENTS
* root_sum : Let n be a prime number and c a function from the residues modulo n to the integers. If the sum over all residues e of c(e) (e^(2 pi i / n))^(e.val) is 0, where e.val is the representative of e in 0, ..., n-1, then c(e) = c(e') for all residues e and e'.
  Reader verdict: FAITHFUL
* prim : For every integer n >= 1 the complex number e^(2 pi i / n) is a primitive n-th root of unity.
  Reader verdict: FAITHFUL
* chi_zero : For every integer n >= 1, chi(0) = 1, where chi(e) = (e^(2 pi i / n))^(e.val) for e in Z/n and e.val is the representative of e in 0, ..., n-1.
  Reader verdict: FAITHFUL
* chi_add : For n >= 1 and residues a, b modulo n, chi(a + b) = chi(a) chi(b), where chi(e) = (e^(2 pi i / n))^(e.val).
  Reader verdict: FAITHFUL
* chi_eq : For every integer n >= 1 and a residue a modulo n, chi(a) = cos(ang a) + i sin(ang a), where chi(a) = (e^(2 pi i / n))^(a.val) and ang(a) = a.val times 2 pi / n.
  Reader verdict: FAITHFUL
* chi_neg_eq : For n >= 1 and a residue a modulo n, chi(-a) = cos(ang a) - i sin(ang a), where chi(e) = (e^(2 pi i / n))^(e.val) and ang(a) = a.val times 2 pi / n.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4.Cap

/-- integer relations between the n-th roots of unity, n prime -/
theorem root_sum {n : ℕ} [Fact n.Prime] (c : ZMod n → ℤ) (h : ∑ e : ZMod n, (c e : ℂ) * Complex.exp (2 * Real.pi * Complex.I / n) ^ e.val = 0) (e e' : ZMod n) :
    c e = c e' := by
  classical
  have hp : n.Prime := Fact.out
  have hz : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n := Complex.isPrimitiveRoot_exp n hp.ne_zero
  set z := Complex.exp (2 * Real.pi * Complex.I / n) with hzdef
  let P : Polynomial ℤ := ∑ e : ZMod n, Polynomial.C (c e) * Polynomial.X ^ e.val
  have hP0 : Polynomial.aeval z P = 0 := by
    simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    simpa using h
  have hdvd : Polynomial.cyclotomic n ℤ ∣ P := by
    rw [Polynomial.cyclotomic_eq_minpoly hz hp.pos]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hp.pos) hP0
  have hcoef : ∀ e : ZMod n, P.coeff e.val = c e := by
    intro e
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro hv
      exact hb (ZMod.val_injective n hv.symm)
    · simp
  have hdeg : P.natDegree ≤ n - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro b _
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := ZMod.val_lt b
    omega
  obtain ⟨R, hR⟩ := hdvd
  have hRc : ∃ k : ℤ, R = Polynomial.C k := by
    by_cases hR0 : R = 0
    · exact ⟨0, by simp [hR0]⟩
    · have h1 := Polynomial.Monic.natDegree_mul' (Polynomial.cyclotomic.monic n ℤ) hR0
      rw [← hR, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp] at h1
      exact ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (by omega)⟩
  obtain ⟨k, hk⟩ := hRc
  have hall : ∀ e : ZMod n, c e = k := by
    intro e
    rw [← hcoef e, hR, hk, Polynomial.coeff_mul_C, Polynomial.cyclotomic_prime ℤ n, Polynomial.finsetSum_coeff]
    simp [Polynomial.coeff_X_pow, ZMod.val_lt e]
  rw [hall e, hall e']

namespace Few

/-- the character e -> ze^e -/
noncomputable def chi {n : ℕ} (e : ZMod n) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) ^ e.val

section

variable {n : ℕ} [NeZero n]

theorem prim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)

omit [NeZero n] in
theorem chi_zero : chi (0 : ZMod n) = 1 := by simp [chi]

theorem chi_add (a b : ZMod n) : chi (a + b) = chi a * chi b := by
  unfold chi
  rw [← pow_add, ZMod.val_add]
  exact (pow_eq_pow_mod _ (prim (n := n)).pow_eq_one).symm

theorem chi_neg_mul (a : ZMod n) : chi (-a) * chi a = 1 := by rw [← chi_add, neg_add_cancel, chi_zero]

omit [NeZero n] in
theorem chi_eq (a : ZMod n) : chi a = (Real.cos (ang a) : ℂ) + (Real.sin (ang a) : ℂ) * Complex.I := by
  unfold chi
  rw [← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
  congr 1
  unfold ang th
  push_cast
  ring

theorem chi_neg_eq (a : ZMod n) : chi (-a) = (Real.cos (ang a) : ℂ) - (Real.sin (ang a) : ℂ) * Complex.I := by
  have h1 : ((Real.cos (ang a) : ℂ) - (Real.sin (ang a) : ℂ) * Complex.I) * chi a = 1 := by
    rw [chi_eq]
    have h2 : (Real.cos (ang a) : ℂ) ^ 2 + (Real.sin (ang a) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (ang a)
    linear_combination h2 - (Real.sin (ang a) : ℂ) ^ 2 * Complex.I_sq
  have h3 : chi a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ h3 ((chi_neg_mul a).trans h1.symm)

end

end Few

end PT4.Cap
