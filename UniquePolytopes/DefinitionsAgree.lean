/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`Challenge.lean` states the main theorems with its own definitions. The files of `Library/` and `Statements.lean` use definitions with other names. This file says that fourteen pairs of these definitions are the same. Each example is proved by unfolding both sides: the two terms agree, so there is nothing else to prove.
The facets are not in this list, and so the pyramids, the normalized systems and the slack ideals are not in it. The two definitions of a facet agree for polytopes: `facet_eq` in `Solution.lean`. For the pyramids this gives the theorem `isPyramid_iff`; the proofs of `local_form` and `slack_power` in the same file compare the normalized systems and the slack ideals.

=== STATEMENTS
The file has examples without names. Each one states that a definition of `Challenge.lean` and a definition of `Library/` are equal: polytope, face, isomorphism of face lattices, combinatorial equivalence, projective isomorphism, projectively unique, isolated over the complex numbers, the three flag numbers, allowed set of cells, the points of `P_{n,T}`, the vector `(1, y)`, and locally isomorphic systems.
-/

namespace UniquePolytopes

example : @Challenge.IsPolytope = @PU6.IsPolytope := rfl
example : @Challenge.IsFace = @PU6.IsFace := rfl
example : @Challenge.IsCombIso = @PU6.IsCombIso := rfl
example : @Challenge.CombEquiv = @PU6.CombEquiv := rfl
example : @Challenge.IsProjIso = @PU6.IsProjIso := rfl
example : @Challenge.ProjectivelyUnique = @PU6.ProjectivelyUnique := rfl
example : @Challenge.IsolatedOverC = @PT4FlagP.ComplexIsolated := rfl
example : @Challenge.f0 = @PL.U1.f0 := rfl
example : @Challenge.f3 = @PL.U1.f3 := rfl
example : @Challenge.f03 = @PL.U1.f03 := rfl
example : @Challenge.Allowed = @PT4.Lnk.Allowed := rfl
example : @Challenge.points = @PL.U1.Points := rfl
example : @Challenge.homVector = @PT4.LocSch.hz := rfl
example : @Challenge.LocallyIsomorphic = @PT4.Ger.LocIso := rfl

end UniquePolytopes
