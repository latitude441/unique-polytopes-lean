/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.ProjectiveUniqueness
public import Library.NumberFields.Layout
public import Library.NumberFields.Exist
public import Library.NumberFields.Down
public import Library.NumberFields.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem 1.4, Projectively unique polytopes in every dimension at least four: their number and their fields of realization (here in the form: for each b one polytope with at least b vertices).

Objects. A real number field K is a subfield of R of finite degree over Q. An arithmetic system has natural numbers N1, M1, a finite set X of real numbers in (0, N1) that are not integers, and finitely many caps; its polytope pol in R^4 has one vertex for each of the N1 + |X| + 101 sides of the column polygon, one for each of the M1 + 101 sides of the row polygon and one for each cap. A polytope is given by the family of its vertices, and projectively unique means that each isomorphism of the face lattice onto that of a polytope with labelled vertices is induced by a projective map.

projUnique_sys. The polytope of each arithmetic system with finitely many caps is projectively unique. The theorem layout gives the combinatorial conditions on the caps (their rims lie in valid cells, each row and column has enough of them, the valid cells are connected), the theorem exist gives that pol is a polytope whose valid cells are faces, and the theorem projUnique derives the uniqueness from these two and from the last condition of the system.

real_fields_many. Let K be a real number field and b a natural number. The theorem field_system_subfield gives an arithmetic system with n caps and N1 >= b such that for each subfield L of R, X is contained in L if and only if K is contained in L. Its polytope pol is a polytope by exist, and projectively unique by projUnique_sys. The N1 + |X| + 101 sides of the column polygon are different names of vertices, so there are at least b vertices. By field_iff, pol has a realization over L if and only if X is contained in L, that is, if and only if K is contained in L.
Since b is arbitrary and combinatorially equivalent polytopes have the same number of vertices, there are infinitely many combinatorial types; this last deduction is not in this file.

=== STATEMENTS
* real_fields_many : Let K be a subfield of R that has finite dimension over Q, and b a natural number. There are a finite index set V and a family v of points of R^4 indexed by V such that V has at least b elements, v is the family of the vertices of a 4-dimensional polytope (the points span R^4 affinely and are in convex position), v is projectively unique, and for each subfield L of R: there is a finite family w of points of R^4 that is a polytope, is combinatorially equivalent to v and has all coordinates in L if and only if K is contained in L.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

namespace PT4.Arith

/-- the polytope of each arithmetic system is projectively unique -/
theorem projUnique_sys {N1 M1 n : ℕ} {X : Finset ℝ} {C : Fin n → Ell} (hA : ArithSys N1 M1 X C) :
    PU6.ProjectivelyUnique (pol N1 M1 X C) :=
  projUnique (layout hA) (exist hA) hA

/-- infinitely many combinatorial types for each K: one with at least b vertices, for each b -/
theorem real_fields_many (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) (b : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), b ≤ Nat.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧
      ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), PU6.IsPolytope w ∧ PU6.CombEquiv v w ∧
        ∀ i j, w i j ∈ L) ↔ K ≤ L := by
  obtain ⟨N1, M1, n, X, C, hb, -, hA, hX⟩ := field_system_subfield K hK b
  refine ⟨Vtx (Fin n) N1 M1 X, Fintype.ofFinite _, pol N1 M1 X C, ?_, (exist hA).poly, projUnique_sys hA, fun L => ?_⟩
  · have h1 : Nat.card (ZMod (nn N1 X)) ≤ Nat.card (Vtx (Fin n) N1 M1 X) :=
      Nat.card_le_card_of_injective _ Sum.inl_injective
    rw [Nat.card_zmod] at h1
    simp only [nn] at h1
    omega
  · rw [field_iff hA (projUnique_sys hA) L, hX L]

end PT4.Arith
