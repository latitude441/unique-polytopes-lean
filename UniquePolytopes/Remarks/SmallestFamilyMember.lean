/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.TwoExamples

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# P(1,1) is the smallest of the polytopes P(a,b) with a, b ≥ 1

HAND PROOF. By Proposition 12.7 the polytope `P(a,b)` has `6ab + 102a + 84b + 1201` vertices. Let `a, b ≥ 1`. Then `ab ≥ 1`, so this number is at least `6 + 102 + 84 + 1201 = 1393`. If `a ≥ 2` or `b ≥ 2`, then `102a + 84b` is larger than `102 + 84`, so the number
is larger than 1393. The polytopes `P(1,1)` exist and are not isolated over the complex numbers (Corollary 12.11).

FIDELITY. Printed (the text after the proof of Proposition 12.8): "The smallest polytope to which (d) and (e) apply is P(1,1), with 1393 vertices". The parts (d) and (e) are about `P(a,b)` with `a, b ≥ 1`. Lean (`smallest_family_member`): a polytope `P(1,1)` exists, each one
has 1393 vertices, and for `a, b ≥ 1` each polytope `P(a,b)` has at least 1393 vertices, and exactly 1393 only for `a = b = 1`. "Smallest" is read as the least number of vertices. No hypothesis.

Reader verdict (the Lean statements were read without the printed text, and then compared with it): `smallest_family_member` WEAKER. Missing: that the names counted by `f0` are the vertices of `P(a,b)`; the number 1393 and the minimum are numbers of names. The printed clause "the smallest" is proved in part.
The missing words are in `smallest_family_member_polytope` (`Remarks/SmallestPolytope.lean`).
-/

namespace UniquePolytopes.Strength

open PL.U3 UniquePolytopes.Challenge

/-- **`P(1,1)` is the smallest** of the polytopes `P(a,b)` with `a, b ≥ 1`: it has 1393 vertices, and each other one has more. -/
theorem smallest_family_member : (∃ P : NmP 1 1 → Fin 4 → ℝ, IsPab 1 1 P) ∧ (∀ P : NmP 1 1 → Fin 4 → ℝ, IsPab 1 1 P → f0 P = 1393) ∧
    ∀ (a b : ℕ) (P : NmP a b → Fin 4 → ℝ), 1 ≤ a → 1 ≤ b → IsPab a b P → 1393 ≤ f0 P ∧ (f0 P = 1393 → a = 1 ∧ b = 1) := by
  refine ⟨(prop_acnunique 1 1).1, fun P hP => (pab_numbers 1 1 hP).2.1, fun a b P ha hb hP => ?_⟩
  rw [(pab_numbers a b hP).2.1, mul_assoc]
  have h : 1 ≤ a * b := Nat.mul_pos ha hb
  exact ⟨by omega, fun _ => by omega⟩

end UniquePolytopes.Strength
