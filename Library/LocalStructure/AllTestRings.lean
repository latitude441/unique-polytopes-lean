/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Germs
public import Library.LocalStructure.Lifts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE BIJECTION FOR ALL TEST RINGS, WITHOUT HYPOTHESIS. For each step system E at a real solution v0 (near the given numbers), each N and every commutative ℝ-algebra A with residue map onto ℝ, such that each element with residue ≠ 0 is a unit: the A-points of the system with residue v0 are in bijection with the classes Def(A) of A-realizations
of the polytope of v0, naturally in A. Corollaries: `germS` (each finite system of sums and products with the only real solution 0) and `pow_poly`: for each m ≥ 1 a projectively unique 4-polytope with rational coordinates and Def(A) = {y in A : y^m = 0}.
HAND PROOF. intA gives IntA for every system, so surjS_of_int gives SurjS, endS the bijection, nat_pmap the naturality; germ and pow_germ lose their hypothesis. `pow_poly` with m = n + 1. Witness `two`: over ℝ[ε] the polytope of m = 2 has two different classes (y = 0 and y = ε); `one`: that of m = 1 has exactly one class over every A.
FIDELITY. `surjS` is `SurjS` of `Library/LocalStructure/Injectivity.lean` word for word. `theoremS`: the map is `pmap` of `Library/LocalStructure/FromSolutions.lean`, z ↦ class of XZ z. A is every commutative ℝ-algebra with a Loc structure; the local Artinian ℝ-algebras with residue field ℝ are of this kind. "Near v0": Def(A) are the classes of the A-realizations that reduce to the polytope of v0
(up to positive factors), so the statement is about the germ of the realization space at this class. For the polytopes of `germS`, `pow_poly` this is the only real class (PU6.ProjectivelyUnique).

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
The statements of `Library/LocalStructure/Injectivity.lean` and `Library/LocalStructure/Germs.lean` without their hypothesis. (`surjS`, `theoremS`) For each good step system at a real solution v0 near the given numbers, the A-points are in bijection with the classes Def(A) of the polytope of v0, compatible with all maps of test rings. (`germS`, `pow_poly`) The two statements of `Library/LocalStructure/Powers.lean`, in the form of bijections onto Def(A). (`one`) For m = 1 there is exactly one class over each test ring. (`two`) For m = 2 the classes over R[e]/(e^2) are in bijection with the real numbers.
-/

/-! # Local structure: all test rings

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch
namespace PT4.LocSb

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] [DecidableEq I] [DecidableEq K] {E : ES I K R} {v0 : I → ℝ}
/-- SURJECTIVITY: each A-realization of the polytope of v0 is equivalent to the A-realization of an A-point -/
theorem surjS (N : ℕ) (h : E.Ok) (h0 : E.Sl v0) (n0 : E.Nr v0) : SurjS N h h0 n0 := surjS_of_int N h h0 n0 (intA N h h0 n0)

/-- THE BIJECTION AT v0: the A-points of the step system with residue v0 are Def(A) of the polytope of v0, for every A, naturally in A -/
theorem theoremS (N : ℕ) (h : E.Ok) (h0 : E.Sl v0) (n0 : E.Nr v0) :
    (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (pmap (L := L) (N := N) h h0 n0)) ∧
    ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (z : I → A) (hz : APt LA E v0 z),
      dmap φ hφ _ (pmap (L := LA) (N := N) h h0 n0 ⟨z, hz⟩) = pmap (L := LB) (N := N) h h0 n0 ⟨_, apt_map φ hφ hz⟩ :=
  ⟨fun A _ _ L => endS N h h0 n0 (surjS N h h0 n0) A L, fun _ _ _ _ _ _ _ _ φ hφ _ hz => nat_pmap φ hφ N h h0 n0 hz⟩

end

/-- FOR EACH m ≥ 1 AND N A PROJECTIVELY UNIQUE RATIONAL 4-POLYTOPE WITH MORE THAN N VERTICES WHOSE DEFORMATION FUNCTOR IS A ↦ {y ∈ A : y^m = 0} -/
theorem pow_poly (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
      ∃ f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), {y : A // y ^ m = 0} → Def L v,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (y : {y : A // y ^ m = 0}),
          dmap φ hφ v (f A LA y) = f B LB (powMap m φ y) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact pow_germ n N (intA N _ _ _)

end PT4.LocSb
