/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.SmallestExample

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The pair (173,212) is one of the pairs with (a-84)(b-102) > 9782

=== HAND PROOF
(173 - 84)(212 - 102) = 89 · 110 = 9790 > 9782. So the pair (173,212) satisfies the condition, and by bound_iff the bound ab - 102a - 84b - 1190 of Proposition 12.7 is larger than 24 for it; its value is 32 = 24 + (9790 - 9782).
The polytope P(173,212) exists and has 256711 vertices (smallest_example). By the finite check (least_count) each polytope P(a,b) for a pair with the condition has at least 256711 vertices, with equality only for (173,212). So 256711 is a value of f_0 on these pairs, and it is the least one.

=== FIDELITY STATEMENT
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* pair_qualifies : WEAKER: one case in numbers. Missing: the equivalence for all a and b; it is bound_iff, a clause of smallest_example.
* least_f0 : WEAKER. Missing: that the points that f_0 counts are the different vertices of the polytope; the theorem has the least value and the only pair.
Printed (Section 12, after the proof of Theorem 1.5 (a)): "This is the smallest example that our proof gives. Indeed, the bound of Proposition 12.7 is larger than 24 if and only if (a-84)(b-102)>9782, and a finite check shows that the least f_0 for these pairs belongs to (173,212)."
The numbers 89 · 110 = 9790 are not printed. They are the step that the words "for these pairs belongs to (173,212)" use: the pair (173,212) is one of these pairs.
Lean states: pair_qualifies: (173 - 84)(212 - 102) = 89 · 110, 89 · 110 = 9790, 9790 > 9782, and the bound for (173,212) is larger than 24. least_f0: 256711 is the least element of the set of the numbers f_0(P) for the polytopes P = P(a,b) with natural numbers a, b and (a-84)(b-102) > 9782; a polytope P(173,212) exists and has this number; and only the pair (173,212) has it.
Differences: the numbers a and b may also be 0. "belongs to (173,212)" is read as: the least value is attained for (173,212), and for no other pair.
-/

namespace UniquePolytopes.Remarks

open PL.U1 (f0)
open PL.U3 (NmP IsPab)

/-- **The pair (173,212) satisfies the condition**: `89 · 110 = 9790 > 9782`. -/
theorem pair_qualifies :
    ((173 : ℤ) - 84) * (212 - 102) = 89 * 110 ∧ (89 : ℤ) * 110 = 9790 ∧ (9782 : ℤ) < 9790 ∧ (9782 : ℤ) < (173 - 84) * (212 - 102) ∧
      (24 : ℤ) < 173 * 212 - 102 * 173 - 84 * 212 - 1190 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, (bound_iff 173 212).2 (by norm_num)⟩

/-- **The least `f₀` for these pairs belongs to (173,212).** -/
theorem least_f0 :
    IsLeast {N : ℕ | ∃ (a b : ℕ) (P : NmP a b → Fin 4 → ℝ), (9782 : ℤ) < ((a : ℤ) - 84) * ((b : ℤ) - 102) ∧ IsPab a b P ∧ f0 P = N} 256711 ∧
    (∃ P : NmP 173 212 → Fin 4 → ℝ, IsPab 173 212 P ∧ f0 P = 256711) ∧
    ∀ (a b : ℕ) (P : NmP a b → Fin 4 → ℝ), (9782 : ℤ) < ((a : ℤ) - 84) * ((b : ℤ) - 102) → IsPab a b P → f0 P = 256711 → a = 173 ∧ b = 212 := by
  obtain ⟨⟨⟨P, hP⟩, h1⟩, h2, h3⟩ := smallest_example
  have hf := (h1 P hP).1
  refine ⟨⟨⟨173, 212, P, by exact_mod_cast pair_qualifies.2.2.2.1, hP, hf⟩, ?_⟩, ⟨P, hP, hf⟩, fun a b Q hab hQ hN => (h3 a b ((h2 a b).2 hab) Q hQ).2 hN⟩
  rintro N ⟨a, b, Q, hab, hQ, rfl⟩
  exact (h3 a b ((h2 a b).2 hab) Q hQ).1

end UniquePolytopes.Remarks

#print axioms UniquePolytopes.Remarks.pair_qualifies
#print axioms UniquePolytopes.Remarks.least_f0
