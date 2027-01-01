/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Twenty.Existence

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Twenty.Table: the table R20 as signs, and five independent vertices.
SOURCE: a list of rational coordinates (the table).
HAND PROOF. `zq`, `pq` read one entry of the table. `indep5`: the forms 11, 9, 12, 1, 0 are triangular on the vertices 15, 8, 1, 17, 2.
FIDELITY. Statements on one configuration with the table R20.
-/

namespace PT4
namespace R20
open T21

/-- incidence of facet f and vertex v, and its negation, as Booleans -/
def inc (f v : ℕ) : Bool := decide (f < 28) && decide (v < 20) && (Tab20.getD f []).contains v
def ofc (f v : ℕ) : Bool := decide (f < 28) && decide (v < 20) && !(Tab20.getD f []).contains v

section
variable {x h : ℕ → E5}

theorem zq (R : Re Tab20 20 F20 x h) (f v : ℕ) (i : inc f v = true) : h f ⬝ᵥ x v = 0 := by
  simp only [inc, Bool.and_eq_true, decide_eq_true_eq] at i
  exact (R f (List.mem_range.mpr i.1.1) v i.1.2).2.mpr i.2

theorem pq (R : Re Tab20 20 F20 x h) (f v : ℕ) (i : ofc f v = true) : 0 < h f ⬝ᵥ x v := by
  simp only [ofc, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at i
  have k := R f (List.mem_range.mpr i.1.1) v i.1.2
  refine lt_of_le_of_ne k.1 fun h0 => ?_
  have k2 := k.2.mp h0.symm
  rw [i.2] at k2
  exact Bool.false_ne_true k2

theorem indep5 (R : Re Tab20 20 F20 x h) : LinearIndependent ℝ ![x 15, x 8, x 1, x 17, x 2] := by
  refine Z.tri _ ![h 11, h 9, h 12, h 1, h 0] (fun i => ?_) (fun i j hij => ?_)
  · fin_cases i
    · exact (pq R 11 15 rfl).ne'
    · exact (pq R 9 8 rfl).ne'
    · exact (pq R 12 1 rfl).ne'
    · exact (pq R 1 17 rfl).ne'
    · exact (pq R 0 2 rfl).ne'
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact zq R 11 _ rfl
      | exact zq R 9 _ rfl
      | exact zq R 12 _ rfl
      | exact zq R 1 _ rfl
end

end R20
end PT4
