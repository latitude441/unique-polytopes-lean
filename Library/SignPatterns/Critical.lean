/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SignPatterns.Fibres

@[expose] public section

/-!
# Hand proof and fidelity statement

The point of a region that is nearest to a given point, for a region that is given by polynomial inequalities. It is a step of the proof of the theorem of Alon in `Library/SignPatterns/AlonBound.lean`.

=== HAND PROOF
hasStrict. The derivative of a polynomial function has the partial derivatives as coefficients: this is true for constants, and it goes over to sums and to products with a variable.

degree_pderiv_le. The derivative of a monomial is a number times a monomial with an exponent that is not larger.

critical. Let F(z) be the sum of the squares (z_v - a_v)². The region C of all z with δ_e ≤ σ_e Q_e(z) for all e is closed, and it contains x. Let r = F(x) + 1 ≥ 1. A point z outside the closed ball with centre a and radius r (for the maximum norm) has a coordinate with |z_v - a_v| > r, so F(z) ≥ r² ≥ r > F(x). The part of C in this ball is compact and contains x, so F has a minimum there, at y say, and y is a minimum of F on all of C. Let S be the set of all e with σ_e Q_e(y) = δ_e. Near y the other inequalities stay strict. So y is a local minimum of F on the set of all z with Q_e(z) = Q_e(y) for all e in S. The rule of Lagrange (in Mathlib) gives numbers L_e for e in S and m, not all 0, with L_e grad Q_e(y) summed over S plus m grad F(y) equal to 0. The coordinate v of grad F(y) is 2(y_v - a_v).

=== STATEMENTS AND FIDELITY
* critical : let the Q_e be finitely many real polynomials, a a point, σ_e and δ_e real numbers, and x a point with δ_e ≤ σ_e Q_e(x) for all e. There are a point y with the same inequalities, a set S of indices with equality at y, and numbers L_e and m as above.
* dv : the derivative of a polynomial function at a point, with the partial derivatives as coefficients.
* hasStrict, degree_pderiv_le : the steps above.
No statement of this file is in the paper. No hypothesis from the literature is used.
-/

set_option autoImplicit false

namespace SignPatterns

open MvPolynomial Topology

variable {V ι : Type} [Fintype V] [Fintype ι]

/-- the derivative of a polynomial function -/
noncomputable def dv (p : MvPolynomial V ℝ) (y : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
  ∑ v, eval y (pderiv v p) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v

theorem dv_apply (p : MvPolynomial V ℝ) (y z : V → ℝ) : dv p y z = ∑ v, eval y (pderiv v p) * z v := by
  simp [dv]

theorem hasStrict (p : MvPolynomial V ℝ) (y : V → ℝ) : HasStrictFDerivAt (fun x : V → ℝ => eval x p) (dv p y) y := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : dv (C a) y = 0 := by ext z; simp [dv_apply]
    rw [h]
    simpa using hasStrictFDerivAt_const (𝕜 := ℝ) a y
  | add p q hp hq =>
    have h : dv (p + q) y = dv p y + dv q y := by
      ext z; simp [dv_apply, add_mul, Finset.sum_add_distrib]
    have h' : (fun x : V → ℝ => eval x (p + q)) = (fun x => eval x p) + fun x => eval x q := by ext x; simp
    rw [h, h']
    exact hp.add hq
  | mul_X p v hp =>
    have h : dv (p * X v) y = eval y p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v + (y v) • dv p y := by
      ext z
      simp only [dv_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hw; simp [hw.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · exact Finset.sum_congr rfl fun w _ => by ring
    have h' : (fun x : V → ℝ => eval x (p * X v)) = (fun x => eval x p) * fun x => x v := by ext x; simp
    rw [h, h']
    exact hp.mul (hasStrictFDerivAt_apply (𝕜 := ℝ) v y)

theorem degree_pderiv_le (p : MvPolynomial V ℝ) (v : V) : (pderiv v p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.sum_le_sum fun i _ => by simp

/-- **The nearest point of a region.** Let the region of all `y` with `δ e ≤ σ e * Q e (y)` for all `e` contain a point. It has a point `y` that is nearest to `a`. The
active constraints at `y` satisfy the rule of Lagrange, with a multiplier `m` of the distance, and the multipliers are not all zero. -/
theorem critical (Q : ι → MvPolynomial V ℝ) (a : V → ℝ) (σ δ : ι → ℝ) (x : V → ℝ) (hx : ∀ e, δ e ≤ σ e * eval x (Q e)) :
    ∃ (y : V → ℝ) (S : Finset ι) (L : ι → ℝ) (m : ℝ), (∀ e, δ e ≤ σ e * eval y (Q e)) ∧ (∀ e ∈ S, σ e * eval y (Q e) = δ e) ∧
      (∀ v, ∑ e ∈ S, L e * eval y (pderiv v (Q e)) + m * (2 * (y v - a v)) = 0) ∧ (m ≠ 0 ∨ ∃ e ∈ S, L e ≠ 0) := by
  classical
  let F : MvPolynomial V ℝ := ∑ v, (X v - C (a v)) ^ 2
  have hF : ∀ z, eval z F = ∑ v, (z v - a v) ^ 2 := fun z => by simp [F]
  have hF' : ∀ z v, eval z (pderiv v F) = 2 * (z v - a v) := by
    intro z v
    simp only [F, map_sum]
    rw [Finset.sum_eq_single v]
    · simp [Derivation.leibniz_pow]
    · intro w _ hw
      simp [Derivation.leibniz_pow, pderiv_X, hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have cl : IsClosed {y : V → ℝ | ∀ e, δ e ≤ σ e * eval y (Q e)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_const.mul (continuous_eval (Q e)))
  set r : ℝ := eval x F + 1 with hr
  have pos : ∀ z, 0 ≤ eval z F := fun z => by rw [hF]; positivity
  have r1 : 1 ≤ r := by have := pos x; linarith
  have one : ∀ z v, (z v - a v) ^ 2 ≤ eval z F := fun z v => by
    rw [hF]; exact Finset.single_le_sum (f := fun v => (z v - a v) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ v)
  have far : ∀ z, z ∉ Metric.closedBall a r → eval x F < eval z F := by
    intro z hz
    rw [Metric.mem_closedBall, dist_pi_le_iff (by linarith)] at hz
    push Not at hz
    obtain ⟨v, hv⟩ := hz
    rw [Real.dist_eq] at hv
    have h1 := one z v
    have h2 : r ^ 2 ≤ (z v - a v) ^ 2 := by
      rw [← sq_abs (z v - a v)]
      exact pow_le_pow_left₀ (by linarith) hv.le 2
    nlinarith
  obtain ⟨y, ⟨hy1, -⟩, hy2⟩ := ((isCompact_closedBall a r).inter_left cl).exists_isMinOn (f := fun z => eval z F)
    ⟨x, hx, by by_contra h; exact lt_irrefl _ (far x h)⟩ (continuous_eval F).continuousOn
  have hmin : ∀ z, (∀ e, δ e ≤ σ e * eval z (Q e)) → eval y F ≤ eval z F := by
    intro z hz
    by_cases h : z ∈ Metric.closedBall a r
    · exact hy2 ⟨hz, h⟩
    · have hxK : x ∈ Metric.closedBall a r := by by_contra h; exact lt_irrefl _ (far x h)
      exact (hy2 ⟨hx, hxK⟩ : eval y F ≤ eval x F).trans (far z h).le
  let S : Finset ι := Finset.univ.filter fun e => σ e * eval y (Q e) = δ e
  have ext : IsLocalExtrOn (fun z : V → ℝ => eval z F) {z | ∀ i : S, eval z (Q i) = eval y (Q i)} y := by
    refine Or.inl ?_
    have h1 : ∀ᶠ z in 𝓝 y, ∀ e, e ∉ S → δ e < σ e * eval z (Q e) := by
      refine Filter.eventually_all.2 fun e => ?_
      by_cases h : e ∈ S
      · exact Filter.Eventually.of_forall fun z h' => absurd h h'
      · have h2 : δ e < σ e * eval y (Q e) := lt_of_le_of_ne (hy1 e) fun h3 => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3.symm⟩)
        have h3 := (continuous_const.mul (continuous_eval (Q e)) : Continuous fun z : V → ℝ => σ e * eval z (Q e)).continuousAt.eventually (lt_mem_nhds h2)
        exact h3.mono fun z hz _ => hz
    refine eventually_nhdsWithin_iff.2 (h1.mono fun z hz hz' => hmin z fun e => ?_)
    by_cases h : e ∈ S
    · have := hz' ⟨e, h⟩
      simp only at this
      rw [this]; exact hy1 e
    · exact (hz e h).le
  obtain ⟨L, m, h1, h2⟩ := ext.exists_multipliers_of_hasStrictFDerivAt (fun i : S => hasStrict (Q i) y) (hasStrict F y)
  refine ⟨y, S, fun e => if h : e ∈ S then L ⟨e, h⟩ else 0, m, hy1, fun e he => (Finset.mem_filter.1 he).2, fun v => ?_, ?_⟩
  · have h3 := congrArg (fun T : (V → ℝ) →L[ℝ] ℝ => T (Pi.single v 1)) h2
    simp only [add_apply, sum_apply, smul_apply, zero_apply, dv_apply, smul_eq_mul] at h3
    have h4 : ∀ p : MvPolynomial V ℝ, ∑ w, eval y (pderiv w p) * (Pi.single v 1 : V → ℝ) w = eval y (pderiv v p) := by
      intro p
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [h4] at h3
    rw [hF'] at h3
    rw [← h3, ← Finset.sum_coe_sort S]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp
  · by_contra hc
    push Not at hc
    refine h1 (Prod.ext (funext fun i => ?_) hc.1)
    have := hc.2 i.1 i.2
    simpa using this

end SignPatterns
