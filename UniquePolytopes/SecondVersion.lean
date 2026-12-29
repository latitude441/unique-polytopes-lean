/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UniquePolytopes.Remarks.LeastFieldDegree
import UniquePolytopes.Remarks.DegreeCount
import UniquePolytopes.Remarks.LocalStructure
import UniquePolytopes.Remarks.OneSolution
import UniquePolytopes.Remarks.SlackNotRadical
import UniquePolytopes.Remarks.AllNodes
import UniquePolytopes.Remarks.LinearFlagBound
import UniquePolytopes.Remarks.PrintedLocalStructure
import UniquePolytopes.Remarks.DegreeCountFloor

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
