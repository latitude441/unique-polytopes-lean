/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.LeastFieldDegree
public import UniquePolytopes.Remarks.DegreeCount
public import UniquePolytopes.Remarks.LocalStructure
public import UniquePolytopes.Remarks.OneSolution
public import UniquePolytopes.Remarks.SlackNotRadical
public import UniquePolytopes.Remarks.AllNodes
public import UniquePolytopes.Remarks.LinearFlagBound
public import UniquePolytopes.Remarks.PrintedLocalStructure
public import UniquePolytopes.Remarks.DegreeCountFloor

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The statements that the second version of the paper adds

* `Remarks/LeastFieldDegree.lean`: an upper bound for the degree of the least field of realization.
* `Remarks/DegreeCount.lean`: many types with exactly `N` vertices and a least field of exponential degree.
* `Remarks/LocalStructure.lean`, `Remarks/FlexOrder.lean`: the normalized system near a realization, and flexes of exact order.
* `Remarks/OneSolution.lean`: the number of vertices is linear in the size of a system with one solution.
* `Remarks/SlackNotRadical.lean`: slack ideals that are not radical.
* `Remarks/AllNodes.lean`: near `P(a,b)` the complex solutions are exactly a product of `ab` plane curves with a node.
* `Remarks/LinearFlagBound.lean`: linear inequalities for the flag numbers of each projectively unique polytope.
* `Remarks/PrintedLocalStructure.lean`: Proposition 12.27 (c) and the theorem on local structure of Section 1 in their printed form.
* `Remarks/DegreeCountFloor.lean`: the text after Proposition 11.7 with one number `c₀` and the named field.

The table `CLAIMS.tsv` lists the theorems. -/
