/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PolytopeCones.Faces
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

This file has one definition and no theorem, so there is nothing to prove.

THE DEFINITION. Let P be a subset of a normed real vector space X. Faces(P) is the set of the exposed faces of P, ordered by inclusion. An exposed face is the empty set or the set of the points of P at which some continuous linear functional has its maximum on P. For a subset Q of a normed space, let Hom(Q) be the linear span of the vectors (1,x), x in Q. Two sets Q and R, in two spaces that can be different, are PROJECTIVELY EQUIVALENT if there are a linear bijection m from Hom(Q) to Hom(R) and a bijection f from Q to R such that, for each x in Q, m(1,x) is a positive multiple of (1,f(x)).

WeightedSlack.ProjectivelyUnique(P) says: for any two finite-dimensional normed real spaces Y and Z, each set Q in Y that is the convex hull of a finite set, and each set R in Z that is the convex hull of a finite set, if there are order isomorphisms from Faces(P) to Faces(Q) and from Faces(P) to Faces(R), then Q and R are projectively equivalent.

CONVENTIONS. (1) P itself does not have to be a polytope in the definition; for a polytope P one can take Q = P. (2) The dimensions of Y and Z are not fixed. (3) The definition is the form without labels: it asks for one projective equivalence between Q and R, and it does not say that the equivalence induces the given isomorphisms of the face lattices. The labelled form is a separate definition in the modules on the constructions, and a theorem there derives this form from the labelled form.

=== STATEMENTS
-/

/-! An extract: this file holds only the declarations that the other files of `Library/` use. -/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open Module

open scoped Classical ComplexOrder

namespace WeightedSlack

/-- All realizations of the face lattice of P are projectively equivalent. -/
def ProjectivelyUnique {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (P : Set X) : Prop :=
  ∀ (Y Z : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (Q T : Set Y) (R H : Set Z), T.Finite → convexHull ℝ T = Q → H.Finite → convexHull ℝ H = R →
      (Faces P ≃o Faces Q) → (Faces P ≃o Faces R) → ProjectivelyEquivalent Q R

end WeightedSlack

end

end
