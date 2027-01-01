/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwentyOne.Model

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Twenty.Existence: the type R20 (20 vertices, 28 facets) is the table of a rational configuration. Written by a script.
SOURCE: a list of rational coordinates (fields facets, points, eps).
HAND PROOF. VV holds the 20 points times their signs eps and positive integers; FF holds one integer form per facet. The 168 incident pairs give 0 and the
392 other pairs give a positive integer (a check of 560 products of integers).
FIDELITY. `model20` says: there are vectors x_0, .., x_19 and forms h_0, .., h_27 with h_f(x_v) >= 0 for all f and v, and h_f(x_v) = 0 exactly when v is in the
facet f of the table. Completeness of the facet list is not stated and not used (as for T21).
-/

namespace PT4
namespace R20
open T21

/-- the facets of R20 -/
def Tab20 : List (List Nat) := [[1, 3, 4, 6, 8], [1, 2, 4, 7, 8], [0, 1, 3, 5, 9, 11], [3, 5, 9, 10, 11, 13], [1, 3, 4, 12, 13], [1, 3, 9, 10, 12, 13], [0, 2, 4, 7, 9, 10, 14], [1, 2, 4, 12, 14], [0, 1, 2, 9, 10, 12, 14], [0, 1, 2, 5, 11, 17], [1, 3, 5, 6, 8, 16, 17], [1, 2, 7, 8, 16, 17], [0, 2, 7, 11, 16, 17], [3, 4, 5, 6, 13, 16, 17], [0, 6, 7, 8, 9, 15, 18], [0, 9, 11, 15, 18], [4, 6, 12, 14, 15, 18], [0, 6, 7, 8, 11, 16, 18], [4, 6, 12, 13, 16, 18], [11, 15, 16, 17, 18], [12, 13, 15, 16, 17, 18], [4, 7, 8, 10, 14, 19], [5, 10, 11, 12, 13, 14, 19], [7, 8, 9, 10, 15, 19], [9, 10, 11, 15, 19], [4, 6, 8, 14, 15, 19], [5, 11, 15, 17, 19], [5, 12, 13, 14, 15, 17, 19]]
/-- the numbers of the facets -/
def F20 : List Nat := List.range 28
/-- the points -/
def VV : List (List Int) := [[2, 6, 3, -6, 10], [-16, 24, 3, 21, 40], [-4, 24, 3, 3, 52], [-28, 24, 21, 21, 28], [-16, -12, -15, 3, 4], [-4, 6, 12, 3, 4], [0, -1, 0, 0, 0], [0, 0, 0, 0, 1], [-2, -24, -3, 6, 14], [0, 0, 0, -1, 0], [-20, -24, -21, -39, -28], [4, 0, 9, -9, -4], [-38, -24, -30, -21, -22], [-1, 0, 0, 0, 0], [-1, -1, -1, -1, -1], [-2, -24, -3, -21, -22], [4, -24, 15, -3, -4], [0, 0, 1, 0, 0], [10, -96, 15, -30, -34], [-62, -96, -66, -111, -106]]
/-- the forms -/
def FF : List (List Int) := [[-3, 0, 2, -14, 6], [-9, -2, 10, -6, 0], [-3, -28, 8, 0, 15], [0, -14, 4, 0, 9], [0, -7, 6, -10, 9], [0, -21, 8, 0, 12], [-3, -1, 4, 0, 0], [-6, -9, 14, -2, 3], [-3, -8, 8, 0, 3], [-15, -8, 0, -8, 3], [-3, 0, 0, -8, 3], [-12, -1, 0, -8, 0], [-9, -1, 0, -4, 0], [0, 0, 0, -4, 3], [-3, 0, 2, 0, 0], [-33, -2, 16, 0, 3], [-3, 0, 4, -16, 15], [-9, 0, 2, -2, 0], [0, 0, 2, -50, 45], [-15, -4, 0, -16, 21], [0, -1, 0, -24, 24], [-45, -3, 50, -2, 0], [0, -9, 2, -2, 9], [-24, -1, 24, 0, 0], [-21, -14, 16, 0, 15], [-15, 0, 16, -4, 3], [-3, -16, 0, -16, 33], [0, -1, 0, -2, 3]]
/-- entry i of row v -/
def ent (M : List (List Int)) (v i : Nat) : Int := (M.getD v []).getD i 0
def dt (f v : Nat) : Int := ent FF f 0 * ent VV v 0 + ent FF f 1 * ent VV v 1 + ent FF f 2 * ent VV v 2 + ent FF f 3 * ent VV v 3 + ent FF f 4 * ent VV v 4

theorem c20 : (F20.all fun f => (List.range 20).all fun v => cond ((Tab20.getD f []).contains v) (decide (dt f v = 0)) (decide (0 < dt f v))) = true := by
  decide +kernel

/-- **R20 exists** -/
theorem model20 : ∃ x h : ℕ → E5, Re Tab20 20 F20 x h := by
  refine ⟨fun v i => (ent VV v i : ℝ), fun f i => (ent FF f i : ℝ), fun f hf v hv => ?_⟩
  have e : (fun i : Fin 5 => (ent FF f i : ℝ)) ⬝ᵥ (fun i : Fin 5 => (ent VV v i : ℝ)) = (dt f v : ℝ) := by
    simp only [dotProduct, Fin.sum_univ_five, dt]; push_cast; rfl
  have h := List.all_eq_true.mp (List.all_eq_true.mp c20 f hf) v (List.mem_range.mpr hv)
  show 0 ≤ (fun i : Fin 5 => (ent FF f i : ℝ)) ⬝ᵥ (fun i : Fin 5 => (ent VV v i : ℝ)) ∧ ((fun i : Fin 5 => (ent FF f i : ℝ)) ⬝ᵥ (fun i : Fin 5 => (ent VV v i : ℝ)) = 0 ↔ _)
  rw [e]
  cases hi : (Tab20.getD f []).contains v with
  | true =>
    rw [hi, cond_true, decide_eq_true_eq] at h
    rw [h]; simp
  | false =>
    rw [hi, cond_false, decide_eq_true_eq] at h
    have h3 : (0 : ℝ) < dt f v := by exact_mod_cast h
    exact ⟨h3.le, by simp [h3.ne']⟩

end R20
end PT4
