/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Chain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. For real numbers T, D let the pairs (a_k, b_k) be given by (a_0, b_0) = (0, 0) and (a_(k+1), b_(k+1)) = (1 - D b_k, a_k + T b_k). The points of the two chains are the vectors of R^5
  PA(k) = (1, a_k, b_k, a_k, b_k)   and   PZ(k) = (1, a_(k+1), b_(k+1), a_k, b_k).
Pm(u, P) says that u = c P with a real c > 0.

The first points. The recursion gives (a_1, b_1) = (1, 0), (a_2, b_2) = (1, 1), (a_3, b_3) = (1 - D, 1 + T) and (a_4, b_4) = (1 - D(1 + T), 1 - D + T(1 + T)). Putting these into the definitions of PA and PZ gives PA0, PA1, PA2, PA3 and PZ0, PZ1, PZ2, PZ3.

Positive multiples. Pm.of_eq: the vector P can be replaced by an equal vector. Pm.scale: if u = c P with c > 0 and Q = a P with a > 0, then u = (c/a) Q and c/a > 0.

=== STATEMENTS
* PA0 : For all real T, D: PA(T, D, 0) = (1, 0, 0, 0, 0).
  Reader verdict: FAITHFUL
* PA1 : For all real T, D: PA(T, D, 1) = (1, 1, 0, 1, 0).
  Reader verdict: FAITHFUL
* PA2 : For all real T, D: PA(T, D, 2) = (1, 1, 1, 1, 1).
  Reader verdict: FAITHFUL
* PA3 : For all real T, D: PA(T, D, 3) = (1, 1 - D, 1 + T, 1 - D, 1 + T).
  Reader verdict: FAITHFUL
* PZ0 : For all real T, D: PZ(T, D, 0) = (1, 1, 0, 0, 0).
  Reader verdict: FAITHFUL
* PZ1 : For all real T, D: PZ(T, D, 1) = (1, 1, 1, 1, 0).
  Reader verdict: FAITHFUL
* PZ2 : For all real T, D: PZ(T, D, 2) = (1, 1 - D, 1 + T, 1, 1).
  Reader verdict: FAITHFUL
* PZ3 : For all real T, D: PZ(T, D, 3) = (1, 1 - D (1 + T), 1 - D + T (1 + T), 1 - D, 1 + T).
  Reader verdict: FAITHFUL
* Pm.of_eq : Let u, P, Q be vectors of R^5. If u = c P for some real c > 0 and P = Q, then u = c Q for some real c > 0.
  Reader verdict: FAITHFUL
* Pm.scale : Let u, P, Q be vectors of R^5 and a > 0 a real number. If u = c P for some real c > 0 and Q = a P, then u = c' Q for some real c' > 0.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

namespace HubN

section

variable {n : ℕ} {x : V → E5} {h : F → E5}

theorem PA0 (T D : ℝ) : PA T D 0 = ![1, 0, 0, 0, 0] := by simp [PA, sg]

theorem PA1 (T D : ℝ) : PA T D 1 = ![1, 1, 0, 1, 0] := by simp [PA, sg]

theorem PA2 (T D : ℝ) : PA T D 2 = ![1, 1, 1, 1, 1] := by simp [PA, sg]

theorem PA3 (T D : ℝ) : PA T D 3 = ![1, 1 - D, 1 + T, 1 - D, 1 + T] := by simp [PA, sg]

theorem PZ0 (T D : ℝ) : PZ T D 0 = ![1, 1, 0, 0, 0] := by simp [PZ, sg]

theorem PZ1 (T D : ℝ) : PZ T D 1 = ![1, 1, 1, 1, 0] := by simp [PZ, sg]

theorem PZ2 (T D : ℝ) : PZ T D 2 = ![1, 1 - D, 1 + T, 1, 1] := by simp [PZ, sg]

theorem PZ3 (T D : ℝ) : PZ T D 3 = ![1, 1 - D * (1 + T), 1 - D + T * (1 + T), 1 - D, 1 + T] := by simp [PZ, sg]

theorem Pm.of_eq {u P Q : E5} (k : Pm u P) (e : P = Q) : Pm u Q := e ▸ k

/-- a positive multiple may be changed -/
theorem Pm.scale {u P Q : E5} (k : Pm u P) {a : ℝ} (ha : 0 < a) (e : Q = a • P) : Pm u Q := by
  obtain ⟨c, hc, rfl⟩ := k
  exact ⟨c / a, div_pos hc ha, by rw [e, smul_smul, div_mul_cancel₀ _ ha.ne']⟩

end

end HubN

end PT4
