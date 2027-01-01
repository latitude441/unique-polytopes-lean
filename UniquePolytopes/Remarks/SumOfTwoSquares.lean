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
# The model equation `x^2 + y^2 = 0`

SOURCE. "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", Section 1, after Theorem 1.5: "The simplest model of such a failure is the equation x^2 + y^2 = 0. It is one equation for two unknowns, and 0 is an
isolated real solution, but over C the solutions are two lines through 0."

HAND PROOF. For real x, y both squares are `≥ 0`, so both are 0. Over the complex numbers `x^2 + y^2 = (y - i x)(y + i x)`. So the solutions are the line spanned by `(1, i)` and the line spanned by `(1, -i)`; these vectors are independent.

FIDELITY. The first part says that 0 is the only real solution, which is more than isolated. The second part gives the two lines as subspaces of dimension 1 of `ℂ × ℂ`, which are different. No cited hypothesis. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* sum_of_squares : SAME.
-/

namespace UniquePolytopes.Model

/-- **The model equation.** Over `ℝ` the only solution of `x² + y² = 0` is 0; over `ℂ` the solutions are two different lines through 0. -/
theorem sum_of_squares : {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 0} = {0} ∧
    ∃ L L' : Submodule ℂ (ℂ × ℂ), Module.finrank ℂ L = 1 ∧ Module.finrank ℂ L' = 1 ∧ L ≠ L' ∧ {q : ℂ × ℂ | q.1 ^ 2 + q.2 ^ 2 = 0} = (L : Set (ℂ × ℂ)) ∪ L' := by
  constructor
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk_eq_zero]
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    · rintro ⟨rfl, rfl⟩; norm_num
  · have mem : ∀ (c : ℂ) (q : ℂ × ℂ), q ∈ Submodule.span ℂ {((1, c) : ℂ × ℂ)} ↔ q.2 = q.1 * c := by
      intro c q
      rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨t, rfl⟩; simp
      · intro h; exact ⟨q.1, Prod.ext (by simp) (by simp [h])⟩
    refine ⟨Submodule.span ℂ {(1, Complex.I)}, Submodule.span ℂ {(1, -Complex.I)}, finrank_span_singleton (by simp), finrank_span_singleton (by simp), fun h => ?_, ?_⟩
    · have h1 : ((1, Complex.I) : ℂ × ℂ) ∈ Submodule.span ℂ {((1, -Complex.I) : ℂ × ℂ)} := h ▸ Submodule.mem_span_singleton_self _
      rw [mem] at h1
      have := congrArg Complex.im h1
      norm_num at this
    · ext q
      simp only [Set.mem_ofPred_eq, Set.mem_union, SetLike.mem_coe, mem]
      constructor
      · intro h
        have : (q.2 - q.1 * Complex.I) * (q.2 - q.1 * -Complex.I) = 0 := by linear_combination h - q.1 ^ 2 * Complex.I_sq
        rcases mul_eq_zero.1 this with h' | h'
        · exact .inl (sub_eq_zero.1 h')
        · exact .inr (sub_eq_zero.1 h')
      · rintro (h | h) <;> rw [h] <;> linear_combination q.1 ^ 2 * Complex.I_sq

end UniquePolytopes.Model

#print axioms UniquePolytopes.Model.sum_of_squares
