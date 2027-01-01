/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.NormalizedSystem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The class of a solution of the normalized system is the class of its vectors

HAND PROOF. The vectors of a solution are an A-realization: the forms of the solution are 0 on the facets and have the supporting forms as residues. Two solutions with equivalent vectors are equal, and each A-realization is equivalent to the vectors of a solution (steps (2) and (3) of the lemma on the normalized system). A homomorphism maps the
vectors of a solution to the vectors of the image. So the map "solution ↦ class of its vectors" is a natural bijection.

FIDELITY. `vc x i` is the vector of the vertex i in the solution x. The map of the lemma is written out in the statement, so the statement contains the sentence "The class of a solution is the class of its vectors". Dimension, choice of the vertices and the tree as in `PT4.Ger.norm_iso`. -/

namespace PT4.LocSys

open PT4.LocSch PT4.GConv PT4.LocSco PT4.Ger
open PU6 (IsPolytope)

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {a : Fac v → Fin (d + 1) → ℝ} {b : Fin (d + 1) → V} {T : SimpleGraph (V ⊕ Fac v)}

/-- LEMMA. Printed words: "Let P be a 4-polytope that is not a pyramid, with a choice of the five vertices and of the tree. The solutions over A of the normalized system with the residue p correspond bijectively and naturally to the classes of A-realizations of P. The class of a solution is the class of its vectors."
HAND PROOF. See the heading. FIDELITY. See the heading. The first part says that the vectors of each solution are an A-realization; the second that "solution ↦ class of its vectors" is a bijection; the third that it is natural. -/
theorem class_of_vectors [Finite V] (hv : IsPolytope v) (N : Norm v a b T) :
    ∃ h : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (x : Zl (nsys v a b T) (npt v a) L), AReal L v (vc x.1),
      (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective fun x : Zl (nsys v a b T) (npt v a) L => (Quotient.mk _ ⟨vc x.1, h A L x⟩ : Def L v)) ∧
      ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zl (nsys v a b T) (npt v a) LA),
        dmap φ hφ v (Quotient.mk _ ⟨vc x.1, h A LA x⟩ : Def LA v) = (Quotient.mk _ ⟨vc (zlMap (nsys v a b T) (npt v a) φ hφ x).1, h B LB _⟩ : Def LB v) := by
  refine ⟨fun A _ _ L x => zl_real N x, fun A _ _ L => ⟨fun x y e => zl_inj hv N x y (Quotient.exact e), fun D => ?_⟩, fun A B _ _ _ _ LA LB φ hφ x => rfl⟩
  obtain ⟨X, rfl⟩ := Quotient.exists_rep D
  obtain ⟨x, hx⟩ := zl_surj hv N X.2
  exact ⟨x, Quotient.sound hx⟩

end PT4.LocSys
