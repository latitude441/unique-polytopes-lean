/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagInequality.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file gives two steps of the proof of Proposition 12.9 of the paper Projectively unique polytopes in every dimension at least four: their number and their fields of realization (label prop:slack); it proves no printed statement completely.

Objects. X is a set of variables x_j, and A_j in Z^n is an exponent vector for each j. LR is the ring of the Laurent polynomials in n variables t = (t_1, ..., t_n) over C; its elements are finite sums of c_m*t^m with m in Z^n. For a family S of complex numbers S_j let tw_S be the algebra map C[x_j] -> LR with x_j -> S_j*t^(A_j). The toric ideal of A is the kernel I of tw_1, where 1 is the family with all entries 1. For s in R^n let chi_s(m) = exp(m_1*s_1 + ... + m_n*s_n), a character of Z^n.

tw_monomial. A monomial c*x^u goes to c*S^u*t^(A u), with A u = sum over j of u_j*A_j. This follows from the multiplicativity (tw_monomial_one by induction on u).

part_ex. For a polynomial f and a in Z^n let f_a be the sum of the terms c*x^u of f with A u = a. Then f_a(S) is the coefficient of t^a in tw_S(f), for every S, and tw_1(f_a) = (coefficient of t^a in tw_1(f))*t^a. For a monomial this is tw_monomial, and both sides are additive in f.

tw_zero. Let S be a common zero of I, and let f be in I. The coefficient of t^a in tw_1(f) is 0, so tw_1(f_a) = 0 and f_a is in I. Hence f_a(S) = 0, and this is the coefficient of t^a in tw_S(f). As this holds for all a, tw_S(f) = 0.

eval_shift. Both sides, as functions of f, are algebra maps from C[x_j] to C. The left side sends x_j to S_j*chi_s(A_j). The right side sends x_j to S_j*t^(A_j) and then t^m to chi_s(m), so it has the same value at x_j. So the maps are equal. Together with tw_zero this says that the torus acts on the zeros of a toric ideal: if S is a zero of I, then so is (S_j*chi_s(A_j)).

exp_sum_zero. Let P = sum of c_m*t^m be a Laurent polynomial, and let E(s) = sum of c_m*chi_s(m) be 0 for all s in a neighbourhood of 0 in R^n. E is a real analytic function on R^n, and R^n is connected, so E = 0 everywhere. For fixed m the function s -> chi_s(m) is a homomorphism from the additive group R^n to the multiplicative monoid of C. Different m give different homomorphisms: the value at the i-th unit vector is exp(m_i), and exp is injective on R. Different homomorphisms into C are linearly independent (Dedekind), so all c_m are 0 and P = 0.

=== STATEMENTS
* tw_zero : Let X be any index type, n a natural number, A_j in Z^n and S_j in C for j in X. Suppose that every polynomial f in the variables x_j over C with tw_1(f) = 0 satisfies f(S) = 0. Then every polynomial f with tw_1(f) = 0 satisfies tw_S(f) = 0. Here tw_S is the C-algebra map from the polynomial ring to the Laurent polynomials in n variables with x_j -> S_j*t^(A_j), and tw_1 is this map for the family that is constantly 1.
  Reader verdict: FAITHFUL
* eval_shift : For every A_j in Z^n, S_j in C (j in X), every s in R^n and every polynomial f in the x_j over C: the value of f at the point (S_j*exp(sum over i of (A_j)_i*s_i)) is the image of tw_S(f) under the C-linear ring map from the Laurent polynomials to C with t^m -> exp(sum over i of m_i*s_i). There is no hypothesis on S.
  Reader verdict: FAITHFUL
* exp_sum_zero : Let P be a Laurent polynomial in n variables over C. If for all s in some neighbourhood of 0 in R^n the number (sum over m of (coefficient of t^m in P)*exp(sum over i of m_i*s_i)) is 0, then P = 0. The s are real.
  Reader verdict: FAITHFUL
-/

/-! # Toric ideals: the torus acts on the zeros, and an exponential sum that vanishes near 0 is 0

SOURCE. Steps 2 and 4 of the proof of Proposition 12.9 of the paper (label prop:slack). The argument is standard.

HAND PROOF. Let x_j -> t^(A_j) have the kernel I. (1) `tw_zero`: let S be a zero of I and f in I. The part f_α of f of the degree α (the monomials u with A u = α) is in I, because its image is the part of degree α of the image of f. The map
x_j -> S_j t^(A_j) sends f to the sum of f_α(S) t^α = 0. So (S_j χ(A_j)) is a zero of I for each character χ. (2) `exp_sum_zero`: a finite sum of c_m exp(m . s) that is 0 near s = 0 is 0 for all s (it is analytic), and different characters are
linearly independent (Dedekind). FIDELITY. Characters χ_s(m) = exp(m . s) with real s.
-/

open MvPolynomial Module Topology

namespace PL.F2

variable {σ : Type} {n : ℕ}

/-- Laurent polynomials in n variables -/
abbrev LR (n : ℕ) : Type := AddMonoidAlgebra ℂ (Fin n → ℤ)

/-- the map x_j -> S_j t^(A_j) -/
noncomputable def tw (A : σ → Fin n → ℤ) (S : σ → ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] LR n := aeval fun j => (AddMonoidAlgebra.single (A j) (S j) : LR n)

theorem tw_monomial_one (A : σ → Fin n → ℤ) (S : σ → ℂ) (u : σ →₀ ℕ) :
    tw A S (monomial u 1) = (AddMonoidAlgebra.single (u.sum fun j k => k • A j) (u.prod fun j k => S j ^ k) : LR n) := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp only [Finsupp.sum_zero_index, Finsupp.prod_zero_index]; exact map_one _
  | add u w h1 h2 =>
    rw [← one_mul (1 : ℂ), ← monomial_mul_monomial, map_mul, h1, h2, AddMonoidAlgebra.single_mul_single,
      Finsupp.sum_add_index' (h := fun j (k : ℕ) => k • A j) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _),
      Finsupp.prod_add_index' (h := fun j (k : ℕ) => S j ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  | single j k =>
    rw [← X_pow_eq_monomial, map_pow, tw, aeval_X, AddMonoidAlgebra.single_pow, Finsupp.sum_single_index (h := fun j (k : ℕ) => k • A j) (zero_smul _ _),
      Finsupp.prod_single_index (h := fun j (k : ℕ) => S j ^ k) (pow_zero _)]

theorem tw_monomial (A : σ → Fin n → ℤ) (S : σ → ℂ) (u : σ →₀ ℕ) (c : ℂ) :
    tw A S (monomial u c) = (AddMonoidAlgebra.single (u.sum fun j k => k • A j) (c * u.prod fun j k => S j ^ k) : LR n) := by
  have h : (monomial u c : MvPolynomial σ ℂ) = c • monomial u 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, tw_monomial_one, AddMonoidAlgebra.smul_single, smul_eq_mul]

/-- the part of the degree α -/
theorem part_ex (A : σ → Fin n → ℤ) (α : Fin n → ℤ) (f : MvPolynomial σ ℂ) :
    ∃ g : MvPolynomial σ ℂ, (∀ S, eval S g = (tw A S f).coeff α) ∧ tw A (fun _ => 1) g = (AddMonoidAlgebra.single α ((tw A (fun _ => 1) f).coeff α) : LR n) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial u c =>
    by_cases h : (u.sum fun j k => k • A j) = α
    · refine ⟨monomial u c, fun S => ?_, ?_⟩
      · rw [tw_monomial, h, eval_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left rfl]
      · rw [tw_monomial, h, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left rfl]
    · refine ⟨0, fun S => ?_, ?_⟩
      · rw [tw_monomial, map_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right h]
      · rw [tw_monomial, map_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right h, AddMonoidAlgebra.single_zero]
  | add p q hp hq =>
    obtain ⟨g1, h1, h2⟩ := hp
    obtain ⟨g2, h3, h4⟩ := hq
    refine ⟨g1 + g2, fun S => ?_, ?_⟩
    · rw [map_add, map_add, h1, h3]; rfl
    · rw [map_add, map_add, h2, h4, ← AddMonoidAlgebra.single_add]; rfl

theorem tw_zero (A : σ → Fin n → ℤ) (S : σ → ℂ) (hS : ∀ f, tw A (fun _ => 1) f = 0 → eval S f = 0) (f : MvPolynomial σ ℂ) (hf : tw A (fun _ => 1) f = 0) :
    tw A S f = 0 := by
  ext α
  obtain ⟨g, h1, h2⟩ := part_ex A α f
  rw [← h1]
  refine hS g ?_
  rw [h2, hf]
  exact AddMonoidAlgebra.single_zero _

/-- the character m -> exp(m . s) -/
noncomputable def chi (s : Fin n → ℝ) : Multiplicative (Fin n → ℤ) →* ℂ where
  toFun m := ((Real.exp (∑ i, (m.toAdd i : ℝ) * s i) : ℝ) : ℂ)
  map_one' := by simp
  map_mul' a b := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toAdd_mul, Pi.add_apply]; push_cast; ring

theorem eval_shift (A : σ → Fin n → ℤ) (S : σ → ℂ) (s : Fin n → ℝ) (f : MvPolynomial σ ℂ) :
    eval (fun j => S j * chi s (Multiplicative.ofAdd (A j))) f = AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ) (chi s) (tw A S f) := by
  have h : (aeval (fun j => S j * chi s (Multiplicative.ofAdd (A j))) : MvPolynomial σ ℂ →ₐ[ℂ] ℂ) =
      (AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ) (chi s)).comp (tw A S) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [aeval_X, AlgHom.comp_apply, tw, aeval_X, AddMonoidAlgebra.lift_single, smul_eq_mul]
  have := AlgHom.congr_fun h f
  rw [aeval_eq_eval] at this
  exact this

/-- a Laurent polynomial whose exponential sum is 0 near 0 is 0 -/
theorem exp_sum_zero (P : LR n) (h : ∀ᶠ s in 𝓝 (0 : Fin n → ℝ), AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ) (chi s) P = 0) : P = 0 := by
  classical
  let E : (Fin n → ℝ) → ℂ := fun s => ∑ m ∈ P.coeff.support, P.coeff m * ((Real.exp (∑ i, (m i : ℝ) * s i) : ℝ) : ℂ)
  have hE : ∀ s, AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ) (chi s) P = E s := fun s => by
    rw [AddMonoidAlgebra.lift_apply]; rfl
  have han : AnalyticOnNhd ℝ E Set.univ := by
    intro s _
    refine Finset.analyticAt_fun_sum _ fun m _ => analyticAt_const.mul ?_
    have h1 : AnalyticAt ℝ (fun s : Fin n → ℝ => Real.exp (∑ i, (m i : ℝ) * s i)) s :=
      (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticAt s)).rexp
    exact (Complex.ofRealCLM.analyticAt _).comp h1
  have hz : ∀ s, E s = 0 := fun s => by
    have h1 : E =ᶠ[𝓝 0] 0 := h.mono fun s hs => by rw [hE] at hs; exact hs
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) h1 (Set.mem_univ s)
  let Χ : (Fin n → ℤ) → (Multiplicative (Fin n → ℝ) →* ℂ) := fun m =>
    { toFun := fun s => ((Real.exp (∑ i, (m i : ℝ) * s.toAdd i) : ℝ) : ℂ)
      map_one' := by simp
      map_mul' := fun a b => by
        rw [← Complex.ofReal_mul, ← Real.exp_add, ← Finset.sum_add_distrib]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [toAdd_mul, Pi.add_apply]; ring }
  have hinj : Function.Injective Χ := by
    intro m m' he
    funext i
    have h1 := DFunLike.congr_fun he (Multiplicative.ofAdd (Pi.single i 1))
    have h2 : Real.exp (∑ k, (m k : ℝ) * (Pi.single i 1 : Fin n → ℝ) k) = Real.exp (∑ k, (m' k : ℝ) * (Pi.single i 1 : Fin n → ℝ) k) := Complex.ofReal_injective h1
    have h3 := Real.exp_injective h2
    simpa [Pi.single_apply] using h3
  have hli := (linearIndependent_monoidHom (Multiplicative (Fin n → ℝ)) ℂ).comp Χ hinj
  have h1 := linearIndependent_iff'.1 hli P.coeff.support (fun m => P.coeff m) (by
    funext s
    rw [Finset.sum_apply]
    exact hz s.toAdd)
  ext m
  by_cases hm : m ∈ P.coeff.support
  · exact h1 m hm
  · exact Finsupp.notMem_support_iff.1 hm

end PL.F2

#print axioms PL.F2.tw_zero
#print axioms PL.F2.eval_shift
#print axioms PL.F2.exp_sum_zero
