/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.DimFour.Zero

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

This file proves no theorem that is used by name; it fixes the incidence data of a family of 4-polytopes. The family has a parameter n (the length of a zigzag of vertices).

Names of points: s_i for natural numbers i, and A_k, Z_k for natural numbers k. Names of linear forms: f_i for natural numbers i, L_k and M_k for natural numbers k, and three single names Om, W, U. All vectors of points and of forms are in R^5.

Incidence lists for the fixed forms f_0, .., f_20 (a point of the list is a zero of the form).

Points s_j: f_0: 0, 4, 5, 6, 7. f_1: 5, 7, 10, 11, 13. f_2: 1, 4. f_3: 4, 5, 6. f_4: 0, 1, 2, 3, 4, 5, 9, 10, 12. f_5: 0, 1, 4, 6. f_6: 0, 1, 13. f_7: 2, 3. f_8: 2, 3, 13, 14. f_9: 2, 3, 8, 13, 14. f_10: 2, 3, 8. f_11: 2, 6, 7, 8, 9, 12, 14. f_12: 2, 3, 6, 7, 12. f_13: 6, 7, 8, 9, 11, 14. f_14: 13, 14. f_15: 5, 6, 7, 10, 11. f_16: 8, 9, 10, 11. f_17: 8, 9, 10. f_18: 3, 10, 13. f_19: 3, 9, 10, 11, 12, 13. f_20: 7, 9, 11, 12.

Points A_k: f_0 and f_1 contain all A_k. f_5: 0, 1. f_6: 1, 2. f_7: 0, 1. f_8: 1. f_9: 2. f_10: 2, 3. f_12: 0. f_14: 2. f_18: 2, 3. f_19: 0, 1. f_20: 0. The other forms contain none.

Points Z_k: f_2 and f_3 contain all Z_k. f_5: 0. f_6: 0, 1. f_7: 0, 1. f_8: 1. f_9: 2. f_10: 2, 3. f_11: 0, 1. f_12: 0. f_13: 1, 2. f_14: 1, 2. f_15: 2, 3. f_16: 2, 3. f_17: 3, 4. The other forms contain none.

Which names are present for the parameter n. Points: s_i for i < 15, A_k for 2k <= n + 1, Z_k for 2k <= n. Forms: f_i for i < 21, L_k for k >= 1 and 2k + 2 <= n, M_k for k >= 3 and 2k + 1 <= n, Om for all n, W for even n, U for odd n.

The relation Pm between two vectors u and P says that u = r P for some real r > 0.

=== STATEMENTS
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

namespace HubN

inductive V | s (i : ℕ) | A (k : ℕ) | Z (k : ℕ)
  deriving DecidableEq

inductive F | f (i : ℕ) | L (k : ℕ) | M (k : ℕ) | Om | W | U
  deriving DecidableEq

/-- fixed points on the fixed forms -/
def tS : ℕ → List ℕ
  | 0 => [0, 4, 5, 6, 7] | 1 => [5, 7, 10, 11, 13] | 2 => [1, 4] | 3 => [4, 5, 6] | 4 => [0, 1, 2, 3, 4, 5, 9, 10, 12]
  | 5 => [0, 1, 4, 6] | 6 => [0, 1, 13] | 7 => [2, 3] | 8 => [2, 3, 13, 14] | 9 => [2, 3, 8, 13, 14] | 10 => [2, 3, 8]
  | 11 => [2, 6, 7, 8, 9, 12, 14] | 12 => [2, 3, 6, 7, 12] | 13 => [6, 7, 8, 9, 11, 14] | 14 => [13, 14] | 15 => [5, 6, 7, 10, 11]
  | 16 => [8, 9, 10, 11] | 17 => [8, 9, 10] | 18 => [3, 10, 13] | 19 => [3, 9, 10, 11, 12, 13] | 20 => [7, 9, 11, 12] | _ => []

/-- points A_k on the fixed forms 2, 3, ... (the forms 0 and 1 hold all of them) -/
def tA : ℕ → List ℕ
  | 5 => [0, 1] | 6 => [1, 2] | 7 => [0, 1] | 8 => [1] | 9 => [2] | 10 => [2, 3] | 12 => [0] | 14 => [2] | 18 => [2, 3] | 19 => [0, 1]
  | 20 => [0] | _ => []

/-- points Z_k on the fixed forms other than 2 and 3 (which hold all of them) -/
def tZ : ℕ → List ℕ
  | 5 => [0] | 6 => [0, 1] | 7 => [0, 1] | 8 => [1] | 9 => [2] | 10 => [2, 3] | 11 => [0, 1] | 12 => [0] | 13 => [1, 2] | 14 => [1, 2]
  | 15 => [2, 3] | 16 => [2, 3] | 17 => [3, 4] | _ => []

/-- the vertices and forms that are present at length n -/
def Ok (n : ℕ) : V → Prop
  | .s i => i < 15 | .A k => 2 * k ≤ n + 1 | .Z k => 2 * k ≤ n

def OkF (n : ℕ) : F → Prop
  | .f i => i < 21 | .L k => 1 ≤ k ∧ 2 * k + 2 ≤ n | .M k => 3 ≤ k ∧ 2 * k + 1 ≤ n | .Om => True | .W => n % 2 = 0 | .U => n % 2 = 1

/-- closes the side goals `Ok`, `OkF` -/
macro "ok" : tactic => `(tactic| first
  | (simp [Ok, OkF]; done) | (simp [Ok, OkF]; omega) | (refine ⟨?_, ?_⟩ <;> first | (simp [Ok, OkF]; done) | (simp [Ok, OkF]; omega))
  | (refine ⟨?_, ?_, ?_⟩ <;> first | (simp [Ok, OkF]; done) | (simp [Ok, OkF]; omega))
  | (refine ⟨?_, ?_, ?_, ?_⟩ <;> first | (simp [Ok, OkF]; done) | (simp [Ok, OkF]; omega)))

/-- `u` is a positive multiple of `P` -/
def Pm (u P : E5) : Prop := ∃ c : ℝ, 0 < c ∧ u = c • P

end HubN

end PT4
