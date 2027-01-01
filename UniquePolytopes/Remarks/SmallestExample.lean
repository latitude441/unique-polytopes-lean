/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The polytope P(173,212)

## Hand proof

Write B(a,b) = ab - 102a - 84b - 1190 for the bound of Proposition 12.7 and N(a,b) = 6ab + 102a + 84b + 1201 for the number of vertices.

Numbers. N(173,212) = 220056 + 17646 + 17808 + 1201 = 256711 and B(173,212) = 36676 - 17646 - 17808 - 1190 = 32.

The condition. (a - 84)(b - 102) = ab - 102a - 84b + 8568, so B(a,b) > 24 if and only if (a - 84)(b - 102) > 9782.

The smallest number of vertices. Let B(a,b) > 24, and put x = a - 84, y = b - 102, so xy ≥ 9783. If x and y are both negative, then |x| ≤ 84 and |y| ≤ 102, so xy ≤ 8568, which is false. So x and y are positive. We have
N = 6xy + 714x + 588y + 69745. If N ≤ 256711, then 714x ≤ 256711 - 69745 - 6·9783 = 128268, so x ≤ 179. For each of the values x = 1, ..., 179 the least y with xy ≥ 9783 gives the least N. This finite check
gives N ≥ 256711, with equality only for x = 89 and y = 110, that is, for (a,b) = (173,212).

The polytope. By Propositions 12.6 and 12.7 the polytopes P(173,212) exist, they are projectively unique and not pyramids, and 4(f_0 + f_3) - f_03 ≥ 32 > 24. By Theorem 1.5 (b) a polytope that is not a pyramid and
is isolated over ℂ has 4(f_0 + f_3) - f_03 ≤ 24. So P(173,212) is not isolated over ℂ.

## Fidelity statement

Fidelity (verdicts of a reader who did not write the file): `smallest_example` SAME. `least_count` WEAKER: it has the lower bound and the uniqueness only. Missing: that (173,212) is one of the pairs with the value 256711, and that
the formula is f_0; `smallest_example` gives the value and f_0. That (173,212) is one of the pairs (89 * 110 = 9790 > 9782) is pair_qualifies in PairQualifies; least_f0 there says that 256711 is the least value of f_0.

Printed (Section 12, after the proof of Theorem 1.5 (a)): "For example, P(173,212) violates (1.1). It has 256711 vertices, and its natural guess is 32. This is the smallest example that our proof gives; see Corollary 12.12.
By Theorem 1.5 (b) this polytope is not isolated over ℂ, although it is projectively unique." The natural guess is 4(f_0+f_3)-f_{03}. Lean has "≥ 32" here; `least_example` in the module `TwoExamples` has the equality. The proof of Corollary 12.12 has the factors a-84 and b-102. Section 1 has the same statement: "The smallest one for which our proof gives a violation of (1.1) has 256711 vertices".

Lean states: (1) a polytope P(173,212) exists, and each such polytope has 256711 vertices, satisfies 4(f_0 + f_3) - f_03 ≥ 32, is projectively unique, is not a pyramid and is not isolated over ℂ; (2) for all natural numbers a and b the
bound ab - 102a - 84b - 1190 is larger than 24 if and only if (a - 84)(b - 102) > 9782; (3) if the bound is larger than 24, then each polytope P(a,b) has at least 256711 vertices, and exactly 256711 only for (a,b) = (173,212).
Differences: "is not a pyramid" is added (it is Proposition 12.6). The finite check is about the numbers of the two formulas only; it is a check of 179 values of a, each for all b. The numbers a and b may also be 0. "The smallest example that our proof
gives" is read as the paper explains it: the least number of vertices among the pairs for which the bound of Proposition 12.7 is larger than 24.
-/

namespace UniquePolytopes.Remarks

open PU6 (IsPolytope ProjectivelyUnique)
open PL.U1 (f0 f3 f03)
open PL.U3 (NmP IsPab)

/-- The condition on the pair (a,b), as printed. -/
theorem bound_iff (a b : ℤ) : 24 < a * b - 102 * a - 84 * b - 1190 ↔ 9782 < (a - 84) * (b - 102) := by
  have h : (a - 84) * (b - 102) = a * b - 102 * a - 84 * b + 8568 := by ring
  rw [h]; constructor <;> intro h <;> linarith

/-- The finite check: the least value of the number of vertices, and the only pair for it. -/
theorem least_count (a b : ℕ) (h : (9782 : ℤ) < ((a : ℤ) - 84) * ((b : ℤ) - 102)) :
    256711 ≤ 6 * a * b + 102 * a + 84 * b + 1201 ∧ (6 * a * b + 102 * a + 84 * b + 1201 = 256711 → a = 173 ∧ b = 212) := by
  have ha : 84 < a := by
    by_contra hc
    have h1 : (a : ℤ) ≤ 84 := by exact_mod_cast not_lt.1 hc
    have h2 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
    have h3 : (0 : ℤ) ≤ b := Int.natCast_nonneg b
    nlinarith [mul_nonneg (sub_nonneg.2 h1) h3]
  have hb : 102 < b := by
    by_contra hc
    have h1 : (b : ℤ) ≤ 102 := by exact_mod_cast not_lt.1 hc
    have h2 : (84 : ℤ) < a := by exact_mod_cast ha
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)]
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 84 := ⟨a - 84, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 102 := ⟨b - 102, by omega⟩
  have hxy : 9783 ≤ x * y := by
    push_cast at h
    have : (9782 : ℤ) < (x : ℤ) * y := by linarith
    have : 9782 < x * y := by exact_mod_cast this
    omega
  have hN : 6 * (x + 84) * (y + 102) + 102 * (x + 84) + 84 * (y + 102) + 1201 = 6 * (x * y) + 714 * x + 588 * y + 69745 := by ring
  rw [hN]
  rcases Nat.lt_or_ge 179 x with hx | hx
  · constructor
    · omega
    · intro; omega
  · have key : 256711 ≤ 6 * (x * y) + 714 * x + 588 * y + 69745 ∧
        (6 * (x * y) + 714 * x + 588 * y + 69745 = 256711 → x = 89 ∧ y = 110) := by
      clear hN h ha hb
      interval_cases x <;> omega
    exact ⟨key.1, fun h => by obtain ⟨h1, h2⟩ := key.2 h; omega⟩

/-- **Section 12, the example after the proof of Theorem 1.5 (a).** The polytope P(173,212) has 256711 vertices, and it is the smallest example of the proof. -/
theorem smallest_example :
    ((∃ P : NmP 173 212 → Fin 4 → ℝ, IsPab 173 212 P) ∧
      ∀ P : NmP 173 212 → Fin 4 → ℝ, IsPab 173 212 P →
        f0 P = 256711 ∧ (32 : ℤ) ≤ 4 * ((f0 P : ℤ) + f3 P) - f03 P ∧
        IsPolytope P ∧ ProjectivelyUnique P ∧ ¬ PT4FlagP.IsPyramid P ∧ ¬ PT4FlagP.ComplexIsolated P) ∧
    (∀ a b : ℕ, (24 : ℤ) < a * b - 102 * a - 84 * b - 1190 ↔ (9782 : ℤ) < ((a : ℤ) - 84) * ((b : ℤ) - 102)) ∧
    ∀ a b : ℕ, (24 : ℤ) < a * b - 102 * a - 84 * b - 1190 → ∀ P : NmP a b → Fin 4 → ℝ, IsPab a b P →
      256711 ≤ f0 P ∧ (f0 P = 256711 → a = 173 ∧ b = 212) := by
  refine ⟨⟨(UniquePolytopes.prop_acnunique 173 212).1, fun P hP => ?_⟩, fun a b => bound_iff a b, fun a b hab P hP => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (UniquePolytopes.prop_acnunique 173 212).2 P hP
    obtain ⟨⟨h4, -⟩, h5⟩ := UniquePolytopes.prop_acncount 173 212 hP
    have h4' : Nat.card (NmP 173 212) = 256711 := h4.trans (by norm_num)
    have : Finite (NmP 173 212) := Nat.finite_of_card_ne_zero (by rw [h4']; norm_num)
    have := Fintype.ofFinite (NmP 173 212)
    obtain ⟨g1, g2⟩ := PL.U3.f3_fct h1
    have h6 : (32 : ℤ) ≤ 4 * ((f0 P : ℤ) + f3 P) - f03 P := by
      unfold f0 f3 f03
      rw [g1, g2]
      refine le_trans (le_of_eq ?_) h5
      norm_num
    refine ⟨h4', h6, h1, h2, h3, fun hc => ?_⟩
    have h7 := UniquePolytopes.thm_flag_iso P h1 h3 hc
    have h8 : (32 : ℝ) ≤ 4 * ((f0 P : ℝ) + f3 P) - f03 P := by exact_mod_cast h6
    linarith
  · obtain ⟨⟨h4, -⟩, -⟩ := UniquePolytopes.prop_acncount a b hP
    have h := least_count a b ((bound_iff a b).1 hab)
    unfold f0
    rw [h4]; exact h

end UniquePolytopes.Remarks

#print axioms UniquePolytopes.Remarks.least_count
#print axioms UniquePolytopes.Remarks.smallest_example
