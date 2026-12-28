/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UniquePolytopes.Solution

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`Challenge.lean` states the main theorems with its own definitions. The files of `Library/` and `Statements.lean` use definitions with other names. This file says that twelve pairs of these definitions are the same. Each example is proved by unfolding both sides: the two terms agree, so there is nothing else to prove.
The pyramids are not in this list. Their two definitions agree for polytopes, and this is the theorem `isPyramid_iff` in `Solution.lean`.

=== STATEMENTS
The file has examples without names. Each one states that a definition of `Challenge.lean` and a definition of `Library/` are equal: polytope, face, isomorphism of face lattices, combinatorial equivalence, projective isomorphism, projectively unique, isolated over the complex numbers, the three flag numbers, allowed set of cells, and the points of `P_{n,T}`.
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

end UniquePolytopes
