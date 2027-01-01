/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.NumberFields.Defs
public import Library.NumberFields.System

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 11.2 (the systems of caps for a number field) of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", in the form that the later files use.

Objects. A finite set X of real numbers and natural numbers N1, M1 give the columns {0, .., N1} together with X, and the rows 0, .., M1. The caps are ellipses F(x, z) = la (x - c)^2 + mu (z - d)^2 - rho. An arithmetic system satisfies: each x in X is not an integer and 0 < x < N1; la, mu, rho > 0 for each cap; (I1) each cap is positive at (x, z) for real x, z with x >= N1 or z >= M1; (I2) each cap is negative at some cell, and where one cap is negative each other cap is positive; (I3) each function e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 that is 0 at all cells where a cap is 0 is a multiple of this cap; (I4) let a_x be points of the plane for real x, different for different columns, with a_k = (k, k^2) for the integers 0 <= k <= N1. Suppose for each cap there are affine functions f, g with f(a_x) + g(z, z^2) = 0 at the cells where the cap is 0, and f(a_x) + g(z, z^2) > 0 at the cells where the cap is positive and no cap is negative. Then a_x = (x, x^2) for all x in X.

of_Fld. The theorem of the imported file on systems uses a form of the conditions in which extra rows Z are also permitted. For Z = {} the rows are exactly the integers 0, .., M1 (mem_Cols_empty), and the conditions become the ones above. In (I4) one takes the points b_z = (z, z^2) for the rows, which are different for different z.

field_system. This is the theorem of the same name of the imported file on systems, with of_Fld.

field_system_subfield. A subfield K of R contains the rational numbers, so it is an intermediate field of R over Q; its dimension over Q is the same. field_system gives a system with Q(X) = K. A subfield L of R also contains Q, so L contains X if and only if L contains Q(X) = K.

The other results of the file.
PT4.Fld.ArithSys with Z empty and PT4.Arith.ArithSys are the same conditions: the rows of Cols M1 {} are the integers 0, .., M1, and the unknown points b_z of the first form are the known points (z,z^2) (take b = pt). A finite extension K of Q in R is an intermediate field; X generates K, so a subfield L of R contains X exactly if it contains K.

Notes on the statements. field_system: K : IntermediateField Q R of finite degree, N0 any natural number: N1, M1 >= N0, a finite X, ellipses C i (i in Fin n) with ArithSys N1 M1 X C and Q(X) = K. field_system_subfield: K : Subfield R with FiniteDimensional Q K; for each subfield L of R: X is in L if and only if K <= L.

=== STATEMENTS
* field_system : Let K be a subfield of R that contains Q and has finite dimension over Q, and let N0 be a natural number. Then there are natural numbers N1, M1 >= N0, a number n, a finite set X of real numbers and n ellipses C_i(x, z) = la_i (x - c_i)^2 + mu_i (z - d_i)^2 - rho_i that form an arithmetic system, with Q(X) = K. Arithmetic system means, with the columns {0, .., N1} and X and the rows 0, .., M1: 0 < x < N1 and x is not an integer for x in X; la_i, mu_i, rho_i > 0; (I1) C_i(x, z) > 0 for all real x, z with x >= N1 or z >= M1; (I2) C_i < 0 at some cell, and if C_i < 0 at a cell, then C_j > 0 there for each j not equal to i; (I3) if e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 is 0 at all cells with C_i = 0, then it is a real multiple of C_i; (I4) for every map a from R to R^2 with a(k) = (k, k^2) for 0 <= k <= N1 that is injective on the columns: if for each i there are affine functions f, g on R^2 with f(a(x)) + g(z, z^2) = 0 at the cells (x, z) with C_i = 0 and with f(a(x)) + g(z, z^2) > 0 at the cells with C_i > 0 and all C_j >= 0, then a(x) = (x, x^2) for all x in X.
  Reader verdict: FAITHFUL
* field_system_subfield : Let K be a subfield of R of finite dimension over Q, and let N0 be a natural number. Then there are natural numbers N1, M1 >= N0, a number n, a finite set X of real numbers and n ellipses that form an arithmetic system in the sense of field_system, such that for every subfield L of R: all elements of X are in L if and only if K is contained in L.
  Reader verdict: FAITHFUL
* of_Fld : a system without further rows is a system in the shared sense
-/

/-! # Number fields: shared

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Arith

theorem mem_Cols_empty {M1 : ℕ} {z : ℝ} (hz : z ∈ PT4.Fld.Cols M1 ∅) : ∃ k : ℕ, k ≤ M1 ∧ z = k := by
  rcases hz with h | h
  · exact absurd h (Finset.notMem_empty z)
  · exact h

/-- a system `PT4.Fld.ArithSys` without further rows is a system `ArithSys` of this file -/
theorem of_Fld {N1 M1 n : ℕ} {X : Finset ℝ} {C : Fin n → PT4.Fld.Ell} (h : PT4.Fld.ArithSys N1 M1 X ∅ C) :
    ArithSys N1 M1 X (fun i => (⟨(C i).la, (C i).mu, (C i).rho, (C i).c, (C i).d⟩ : Ell)) where
  hX := h.hX
  ell := h.ell
  I1 := h.I1
  I2hole := fun i => by
    obtain ⟨x, hx, z, hz, hF⟩ := h.I2hole i
    obtain ⟨k, hk, rfl⟩ := mem_Cols_empty hz
    exact ⟨x, hx, k, hk, hF⟩
  I2 := fun i j hij x hx z hz hF => h.I2 i j hij x hx z (.inr ⟨z, hz, rfl⟩) hF
  I3 := fun i e he => h.I3 i e fun x hx z hz hF => by
    obtain ⟨k, hk, rfl⟩ := mem_Cols_empty hz
    exact he x hx k hk hF
  I4 := fun a ha injA hC => by
    refine (h.I4 a PT4.Fld.pt ha (fun _ _ => rfl) injA (fun s _ t _ hst => congrArg Prod.fst hst) fun i => ?_).1
    obtain ⟨f, g, h1, h2⟩ := hC i
    refine ⟨f, g, fun x hx z hz hF => ?_, fun x hx z hz hj hF => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := mem_Cols_empty hz
      exact h1 x hx k hk hF
    · obtain ⟨k, hk, rfl⟩ := mem_Cols_empty hz
      exact h2 x hx k hk hj hF

/-- THEOREM 2.1 in the shared form: every real number field is generated by the numbers X of an arithmetic system; N1 and M1 are as large as you like. -/
theorem field_system (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (N0 : ℕ) : ∃ (N1 M1 n : ℕ) (X : Finset ℝ) (C : Fin n → Ell),
    N0 ≤ N1 ∧ N0 ≤ M1 ∧ ArithSys N1 M1 X C ∧ IntermediateField.adjoin ℚ (X : Set ℝ) = K := by
  obtain ⟨N1, M1, n, X, C, h1, h2, h3, h4⟩ := PT4.Fld.field_system K N0
  exact ⟨N1, M1, n, X, _, h1, h2, of_Fld h3, h4⟩

/-- the same for K given as a subfield of R; a subfield L of R contains X exactly if it contains K -/
theorem field_system_subfield (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) (N0 : ℕ) : ∃ (N1 M1 n : ℕ) (X : Finset ℝ) (C : Fin n → Ell),
    N0 ≤ N1 ∧ N0 ≤ M1 ∧ ArithSys N1 M1 X C ∧ ∀ L : Subfield ℝ, (∀ x ∈ X, x ∈ L) ↔ K ≤ L := by
  let K' : IntermediateField ℚ ℝ := K.toIntermediateField (fun q => by simp)
  have : FiniteDimensional ℚ K' := by
    let e : K ≃+* K' := RingEquiv.refl _
    exact FiniteDimensional.of_injective (e.symm.toAddMonoidHom.toRatLinearMap) e.symm.injective
  obtain ⟨N1, M1, n, X, C, h1, h2, h3, h4⟩ := field_system K' N0
  refine ⟨N1, M1, n, X, C, h1, h2, h3, fun L => ?_⟩
  let L' : IntermediateField ℚ ℝ := L.toIntermediateField (fun q => by simp)
  have h5 : (∀ x ∈ X, x ∈ L) ↔ IntermediateField.adjoin ℚ (X : Set ℝ) ≤ L' := by
    rw [IntermediateField.adjoin_le_iff]; exact Iff.rfl
  rw [h5, h4]; exact Iff.rfl

end PT4.Arith
