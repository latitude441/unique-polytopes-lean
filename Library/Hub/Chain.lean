/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Frame

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. E5 = R^5 with the standard dot product. For u, P in R^5, Pm u P says that u = c P with a real number c > 0. The file also defines the frame conditions Fr on the points x(v) of a realization: the first points of the two chains and the auxiliary points are positive multiples of fixed vectors.

If u = c P with c > 0, then B.u = c (B.P). So B.u = 0 gives c (B.P) = 0, and B.P = 0 since c is not 0 (Pm.zero). If B.P = 0, then B.u = 0 (Pm.zero'). If B.u > 0, then c (B.P) > 0, and division by c > 0 gives B.P > 0 (Pm.pos). So the sign of a linear form is the same at u and at P. These three rules let one replace each vertex of a realization by its normal form in all incidence conditions.

=== STATEMENTS
* Pm.zero : Let u, P, B be vectors of R^5 and u = c P for some real c > 0. If B.u = 0, then B.P = 0.
  Reader verdict: FAITHFUL
* Pm.zero' : Let u, P, B be vectors of R^5 and u = c P for some real c > 0. If B.P = 0, then B.u = 0.
  Reader verdict: FAITHFUL
* Pm.pos : Let u, P, B be vectors of R^5 and u = c P for some real c > 0. If 0 < B.u, then 0 < B.P.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

namespace HubN

section

variable {n : ℕ} {x : V → E5} {h : F → E5}

/-- the five frame points and the two lines, as given by `Real.basis` -/
structure Fr (x : V → E5) : Prop where
  A0 : Pm (x (.A 0)) ![1, 0, 0, 0, 0]
  Z0 : Pm (x (.Z 0)) ![1, 1, 0, 0, 0]
  A1 : Pm (x (.A 1)) ![1, 1, 0, 1, 0]
  Z1 : Pm (x (.Z 1)) ![1, 1, 1, 1, 0]
  A2 : Pm (x (.A 2)) ![1, 1, 1, 1, 1]
  lk : ∀ B : E5, B ⬝ᵥ x (.s 2) = 0 → B ⬝ᵥ x (.s 3) = 0 → B 1 = 0 ∧ B 2 = 0
  lh : ∀ B : E5, B ⬝ᵥ x (.s 0) = 0 → B ⬝ᵥ x (.s 1) = 0 → B 3 = 0 ∧ B 4 = 0

theorem Pm.zero {u P B : E5} (k : Pm u P) (e : B ⬝ᵥ u = 0) : B ⬝ᵥ P = 0 := by
  obtain ⟨c, hc, rfl⟩ := k
  rw [dotProduct_smul, smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left hc.ne'

theorem Pm.zero' {u P B : E5} (k : Pm u P) (e : B ⬝ᵥ P = 0) : B ⬝ᵥ u = 0 := by
  obtain ⟨c, hc, rfl⟩ := k
  rw [dotProduct_smul, e, smul_zero]

theorem Pm.pos {u P B : E5} (k : Pm u P) (e : 0 < B ⬝ᵥ u) : 0 < B ⬝ᵥ P := by
  obtain ⟨c, hc, rfl⟩ := k
  rw [dotProduct_smul, smul_eq_mul] at e
  exact Z.pr e hc

end

end HubN

end PT4
