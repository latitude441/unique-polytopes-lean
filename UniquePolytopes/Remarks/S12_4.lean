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
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Remark 12.4 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization". The proof is the printed one.

Let c(xi, zeta) = (28 - 20 zeta) xi^2 - 36 xi zeta + (135 - 150 xi) zeta^2 be the left side of (12.5).

elimination. By (12.3), 10(9 - 4 xi) eta = 10 xi zeta - 3 xi - 9 zeta. So where 10(9 - 4 xi) is not 0, eta is determined by xi and zeta. We multiply (12.4) by 9 - 4 xi and insert this. The result is c(xi, zeta) = 0. Conversely, if c(xi, zeta) = 0, then the eta of the first equation solves (12.4) too.

cubicPoly_degree. The five terms of c have degree at most 3, and the coefficient of xi^2 zeta is -20.

form_pos. 28 xi^2 - 36 xi zeta + 135 zeta^2 = 28 (xi - 9 zeta/14)^2 + (864/7) zeta^2.

range_only_zero. Let xi < 9/34 and zeta < 3/5. Then 28 - 20 zeta > 16 and 135 - 150 xi > 95. So c(xi, zeta) >= 16 xi^2 - 36 xi zeta + 95 zeta^2 = 16 (xi - 9 zeta/8)^2 + (299/4) zeta^2, and this is positive if (xi, zeta) is not (0, 0).

remark_12_4. The set 9 - 4 xi != 0 is an open neighbourhood of 0 in C^2, and the elimination gives the statement on the solutions. The set xi < 9/34, zeta < 3/5 is an open neighbourhood of 0 in R^2 that contains no other real point of the curve. So 0 is isolated.

=== STATEMENTS
* remark_12_4 : (1) The polynomial of (12.5) in the variables xi, zeta over C has the total degree 3, and 0 is a zero of it. (2) There is a neighbourhood U of 0 in C^2 such that 10(9 - 4 xi) is not 0 in U, and for each point (xi, zeta) of the curve in U there is exactly one eta such that (xi, eta, zeta) solves (12.3) and (12.4). (3) The form 28 xi^2 - 36 xi zeta + 135 zeta^2 is positive at each real point other than (0, 0), and there is a neighbourhood of 0 in R^2 in which 0 is the only real point of the curve. (4) For real xi < 9/34 and zeta < 3/5 the point (xi, zeta) is on the curve if and only if it is (0, 0).
  Reader verdict: WEAKER. Missing: one clause, that the form 28 xi^2 - 36 xi zeta + 135 zeta^2 is the part of degree 2 of (12.5). `remark_12_4` does not state it; `degree_two_part` in `DegreeTwoPart.lean` does (reader verdict there: STRONGER). All other clauses are here, and the range xi < 9/34, zeta < 3/5 is stated too.
* elimination : Let xi, zeta in C with 10(9 - 4 xi) != 0. Then (xi, zeta) is on the curve if and only if some eta solves (12.3) and (12.4), and two solutions eta of (12.3) are equal.
  Reader verdict: STRONGER (compared with this clause of the remark only). It holds for all xi other than 9/4, not only near 0.

Differences from the printed text. (1) "Cubic curve" is the statement that the polynomial has the total degree 3. (2) "Near 0" is a neighbourhood in the usual topology of C^2. (3) The word "acnode" is a name for an isolated real point of this kind. (4) The sentence on the figure is given as part (4): in the range of the figure the curve has no real point but 0. (5) The sentence that no proof uses the remark has no mathematical content. (6) The print calls the quadratic form in (3) the part of degree 2 of (12.5). This is seen from the expansion 28 xi^2 - 36 xi zeta + 135 zeta^2 - 20 xi^2 zeta - 150 xi zeta^2 of the left side. `remark_12_4` states that the form is positive; `degree_two_part` in `DegreeTwoPart.lean` states that the form is this part.
-/

namespace UniquePolytopes.Remark124

open Topology

/-- The left side of equation (12.5): `(28 - 20 ζ) ξ² - 36 ξ ζ + (135 - 150 ξ) ζ²`. -/
def cubic {K : Type*} [Field K] (ξ ζ : K) : K := (28 - 20 * ζ) * ξ ^ 2 - 36 * ξ * ζ + (135 - 150 * ξ) * ζ ^ 2

/-- Equation (12.3): `3 (ξ + 30 η + 3 ζ) = 10 ξ (4 η + ζ)`. -/
def First {K : Type*} [Field K] (ξ η ζ : K) : Prop := 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ)

/-- Equation (12.4): `7 (ξ + 30 η + 3 ζ) = 5 ζ (ξ - 30 η)`. -/
def Second {K : Type*} [Field K] (ξ η ζ : K) : Prop := 7 * (ξ + 30 * η + 3 * ζ) = 5 * ζ * (ξ - 30 * η)

/-- The polynomial of (12.5) in the two variables `X 0 = ξ` and `X 1 = ζ`. -/
noncomputable def cubicPoly : MvPolynomial (Fin 2) ℂ :=
  (28 - 20 * .X 1) * .X 0 ^ 2 - 36 * .X 0 * .X 1 + (135 - 150 * .X 0) * .X 1 ^ 2

/-- The elimination: where `10 (9 - 4 ξ) ≠ 0`, a point `(ξ, ζ)` lies on the curve (12.5) if and only if some `η` solves (12.3) and (12.4), and
then this `η` is unique. -/
theorem elimination {ξ ζ : ℂ} (h : 10 * (9 - 4 * ξ) ≠ 0) :
    (cubic ξ ζ = 0 ↔ ∃ η, First ξ η ζ ∧ Second ξ η ζ) ∧ ∀ η η', First ξ η ζ → First ξ η' ζ → η = η' := by
  have h9 : 9 - 4 * ξ ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
  refine ⟨⟨fun hc => ?_, ?_⟩, fun η η' h1 h2 => ?_⟩
  · have ht : (9 - 4 * ξ) * (9 - 4 * ξ)⁻¹ = 1 := mul_inv_cancel₀ h9
    refine ⟨(10 * ξ * ζ - 3 * ξ - 9 * ζ) * (9 - 4 * ξ)⁻¹ / 10, ?_, ?_⟩
    · unfold First; linear_combination (10 * ξ * ζ - 3 * ξ - 9 * ζ) * ht
    · unfold Second; unfold cubic at hc
      linear_combination (-(9 - 4 * ξ)⁻¹) * hc - (7 * ξ + 21 * ζ - 5 * ξ * ζ) * ht
  · rintro ⟨η, h1, h2⟩
    unfold First at h1; unfold Second at h2; unfold cubic
    linear_combination (-(9 - 4 * ξ)) * h2 + (21 + 15 * ζ) * h1
  · unfold First at h1 h2
    refine mul_left_cancel₀ h ?_
    linear_combination h1 - h2

/-- The quadratic form `28 ξ² - 36 ξ ζ + 135 ζ²` is positive definite. -/
theorem form_pos {ξ ζ : ℝ} (h : (ξ, ζ) ≠ (0, 0)) : 0 < 28 * ξ ^ 2 - 36 * ξ * ζ + 135 * ζ ^ 2 := by
  have e : 28 * ξ ^ 2 - 36 * ξ * ζ + 135 * ζ ^ 2 = 28 * (ξ - 9 / 14 * ζ) ^ 2 + 864 / 7 * ζ ^ 2 := by ring
  rw [e]
  by_cases hz : ζ = 0
  · subst hz
    have hx : ξ ≠ 0 := fun hx => h (by rw [hx])
    have := pow_pos (abs_pos.mpr hx) 2
    rw [sq_abs] at this
    nlinarith
  · have := pow_pos (abs_pos.mpr hz) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (ξ - 9 / 14 * ζ)]

/-- In the range of the proof of Lemma 12.3 the curve has only the real point `0`. -/
theorem range_only_zero {ξ ζ : ℝ} (h1 : ξ < 9 / 34) (h2 : ζ < 3 / 5) : cubic ξ ζ = 0 ↔ ξ = 0 ∧ ζ = 0 := by
  constructor
  · intro h
    by_contra hne
    have a1 : 16 < 28 - 20 * ζ := by linarith
    have a2 : 95 < 135 - 150 * ξ := by linarith
    have key : 0 < 16 * ξ ^ 2 - 36 * ξ * ζ + 95 * ζ ^ 2 := by
      have e : 16 * ξ ^ 2 - 36 * ξ * ζ + 95 * ζ ^ 2 = 16 * (ξ - 9 / 8 * ζ) ^ 2 + 299 / 4 * ζ ^ 2 := by ring
      rw [e]
      by_cases hz : ζ = 0
      · subst hz
        have hx : ξ ≠ 0 := fun hx => hne ⟨hx, rfl⟩
        have := pow_pos (abs_pos.mpr hx) 2
        rw [sq_abs] at this
        nlinarith
      · have := pow_pos (abs_pos.mpr hz) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg (ξ - 9 / 8 * ζ)]
    unfold cubic at h
    nlinarith [sq_nonneg ξ, sq_nonneg ζ, mul_nonneg (sub_nonneg.mpr a1.le) (sq_nonneg ξ), mul_nonneg (sub_nonneg.mpr a2.le) (sq_nonneg ζ)]
  · rintro ⟨rfl, rfl⟩; simp [cubic]

theorem cubicPoly_eval (ξ ζ : ℂ) : MvPolynomial.eval ![ξ, ζ] cubicPoly = cubic ξ ζ := by simp [cubicPoly, cubic]

theorem cubicPoly_degree : cubicPoly.totalDegree = 3 := by
  classical
  have e : cubicPoly = MvPolynomial.monomial (Finsupp.single 0 2) 28 + MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) (-20)
      + MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (-36) + MvPolynomial.monomial (Finsupp.single 1 2) 135
      + MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) (-150) := by
    simp only [MvPolynomial.monomial_eq, cubicPoly]
    simp only [map_neg, map_ofNat]
    rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), Finsupp.prod_add_index' (by simp) (by intros; ring),
      Finsupp.prod_add_index' (by simp) (by intros; ring), Finsupp.prod_add_index' (by simp) (by intros; ring)]
    simp only [Finsupp.prod_single_index, pow_zero, pow_one]
    ring
  refine le_antisymm ?_ ?_
  · rw [e]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_) <;>
    · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      simp [Finsupp.sum_add_index', Finsupp.sum_single_index]
  · have hc : cubicPoly.coeff (Finsupp.single 0 2 + Finsupp.single 1 1) ≠ 0 := by
      rw [e]
      have ne : ∀ a b : Fin 2 →₀ ℕ, (a 0 ≠ b 0 ∨ a 1 ≠ b 1) → a ≠ b := fun a b h hab => by subst hab; simp at h
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right (ne _ _ (by simp)), ite_eq_left rfl, ite_eq_right (ne _ _ (by simp)), ite_eq_right (ne _ _ (by simp)), ite_eq_right (ne _ _ (by simp))]
      norm_num
    have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
    refine le_trans (le_of_eq ?_) this
    simp [Finsupp.sum_add_index', Finsupp.sum_single_index]

/-- **Remark 12.4.** (1) The polynomial of (12.5) has degree `3`, and its zero set contains `0`. (2) There is a neighbourhood of `0` in `ℂ²` in which
`10 (9 - 4 ξ) ≠ 0`, and in which each point of the curve belongs to exactly one solution `(ξ, η, ζ)` of (12.3) and (12.4). (3) The quadratic form
`28 ξ² - 36 ξ ζ + 135 ζ²` is definite over `ℝ`, and `0` is an isolated point of the set of the real points of the curve. (4) In the range `ξ < 9/34`,
`ζ < 3/5` that the proof of Lemma 12.3 uses, `0` is the only real point. -/
theorem remark_12_4 :
    (cubicPoly.totalDegree = 3 ∧ (∀ ξ ζ : ℂ, MvPolynomial.eval ![ξ, ζ] cubicPoly = cubic ξ ζ) ∧ cubic (0 : ℂ) 0 = 0) ∧
    (∃ U ∈ 𝓝 ((0, 0) : ℂ × ℂ), ∀ p ∈ U, 10 * (9 - 4 * p.1) ≠ 0 ∧ (cubic p.1 p.2 = 0 → ∃! η, First p.1 η p.2 ∧ Second p.1 η p.2)) ∧
    ((∀ ξ ζ : ℝ, (ξ, ζ) ≠ (0, 0) → 0 < 28 * ξ ^ 2 - 36 * ξ * ζ + 135 * ζ ^ 2) ∧
      ∃ U ∈ 𝓝 ((0, 0) : ℝ × ℝ), U ∩ {p | cubic p.1 p.2 = 0} = {(0, 0)}) ∧
    ∀ ξ ζ : ℝ, ξ < 9 / 34 → ζ < 3 / 5 → (cubic ξ ζ = 0 ↔ ξ = 0 ∧ ζ = 0) := by
  refine ⟨⟨cubicPoly_degree, cubicPoly_eval, by simp [cubic]⟩, ⟨{p | 10 * (9 - 4 * p.1) ≠ 0}, ?_, fun p hp => ⟨hp, fun hc => ?_⟩⟩,
    ⟨fun _ _ h => form_pos h, ⟨{p | p.1 < 9 / 34 ∧ p.2 < 3 / 5}, ?_, ?_⟩⟩, fun _ _ h1 h2 => range_only_zero h1 h2⟩
  · refine (isOpen_ne_fun (by fun_prop) (by fun_prop)).mem_nhds ?_
    simp
  · obtain ⟨η, h⟩ := (elimination hp).1.mp hc
    exact ⟨η, h, fun η' h' => (elimination hp).2 _ _ h'.1 h.1⟩
  · exact ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds
      (show (0 : ℝ) < 9 / 34 ∧ (0 : ℝ) < 3 / 5 by constructor <;> norm_num)
  · ext ⟨ξ, ζ⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact (range_only_zero h1 h2).mp h3
    · rintro ⟨rfl, rfl⟩; exact ⟨by constructor <;> norm_num, by simp [cubic]⟩

end UniquePolytopes.Remark124
