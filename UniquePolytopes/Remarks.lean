/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.AcnodeArc
public import UniquePolytopes.Remarks.AllTypesLowerBound
public import UniquePolytopes.Remarks.CapFunctions
public import UniquePolytopes.Remarks.CapTables
public import UniquePolytopes.Remarks.ComplexFamily
public import UniquePolytopes.Remarks.ConicRecurrence
public import UniquePolytopes.Remarks.Constructions
public import UniquePolytopes.Remarks.Definitions
public import UniquePolytopes.Remarks.DegreeTwoPart
public import UniquePolytopes.Remarks.DegreeGrowth
public import UniquePolytopes.Remarks.DisjointHoles
public import UniquePolytopes.Remarks.FaceCondition
public import UniquePolytopes.Remarks.FacetPoints
public import UniquePolytopes.Remarks.FacetVertices
public import UniquePolytopes.Remarks.FigureCaption
public import UniquePolytopes.Remarks.FigureFrame
public import UniquePolytopes.Remarks.FirstOrderFlexCount
public import UniquePolytopes.Remarks.FirstOrderFlexes
public import UniquePolytopes.Remarks.FlagCountExact
public import UniquePolytopes.Remarks.FlagCountRational
public import UniquePolytopes.Remarks.FreeSum
public import UniquePolytopes.Remarks.GadgetNumbers
public import UniquePolytopes.Remarks.GridPolytope
public import UniquePolytopes.Remarks.HolomorphicNormalization
public import UniquePolytopes.Remarks.HostLastLine
public import UniquePolytopes.Remarks.HostTable
public import UniquePolytopes.Remarks.Introduction
public import UniquePolytopes.Remarks.IsolatedInvariant
public import UniquePolytopes.Remarks.JacobianKernel
public import UniquePolytopes.Remarks.KappaForced
public import UniquePolytopes.Remarks.LabelledForm
public import UniquePolytopes.Remarks.LargeDimension
public import UniquePolytopes.Remarks.LeastField
public import UniquePolytopes.Remarks.LeastFieldOfPnT
public import UniquePolytopes.Remarks.ManyVertices
public import UniquePolytopes.Remarks.NearSolutions
public import UniquePolytopes.Remarks.NodesOpenSets
public import UniquePolytopes.Remarks.NonPyramidCount
public import UniquePolytopes.Remarks.NonPyramids
public import UniquePolytopes.Remarks.OpenCells
public import UniquePolytopes.Remarks.PairQualifies
public import UniquePolytopes.Remarks.PentagonSpace
public import UniquePolytopes.Remarks.ProductOfNodes
public import UniquePolytopes.Remarks.PsdRank
public import UniquePolytopes.Remarks.PyramidField
public import UniquePolytopes.Remarks.RealizationRecurrence
public import UniquePolytopes.Remarks.RealizationDimension
public import UniquePolytopes.Remarks.RegularPolygon
public import UniquePolytopes.Remarks.RigidCaps
public import UniquePolytopes.Remarks.S12_4
public import UniquePolytopes.Remarks.S1_3
public import UniquePolytopes.Remarks.S1_3b
public import UniquePolytopes.Remarks.SixVertices
public import UniquePolytopes.Remarks.SlackRank
public import UniquePolytopes.Remarks.SmallestDimension
public import UniquePolytopes.Remarks.SmallestExample
public import UniquePolytopes.Remarks.SmallestFamilyMember
public import UniquePolytopes.Remarks.SmallestPolytope
public import UniquePolytopes.Remarks.SqrtTwoSystem
public import UniquePolytopes.Remarks.StarPolygon
public import UniquePolytopes.Remarks.SumOfTwoSquares
public import UniquePolytopes.Remarks.TangentFlex
public import UniquePolytopes.Remarks.ThreeFacts
public import UniquePolytopes.Remarks.ThreeFields
public import UniquePolytopes.Remarks.Translation
public import UniquePolytopes.Remarks.TwoExamples

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The remarks and definitions of the paper and the claims in the text

This file imports the modules of `Remarks/`: Remark 1.3 (`S1_3`, `S1_3b`), the printed forms of Definitions 3.3, 10.1 and 12.1 (`Definitions`), Remark 12.4 (`S12_4`), the example after Definition 12.1 (`SixVertices`), the polytope
`P(173,212)` (`SmallestExample`, `PairQualifies`) and the sentence on infinitely many types after Proposition 12.9 (`ManyVertices`). The other modules have more numbered statements and claims in the text without a number:

* Numbered statements: `NonPyramids` and `NonPyramidCount` (Proposition 7.1), `LeastField` (11.3), `LeastFieldOfPnT` (11.4), `DegreeGrowth` (11.5), `FlagCountExact` and `FlagCountRational` (12.7), `ComplexFamily` (12.8 (d)), `ProductOfNodes` with `HolomorphicNormalization`, and `JacobianKernel` (12.8 (e)),
  `FirstOrderFlexes` and `FirstOrderFlexCount` (12.10), `TwoExamples` (Corollaries 12.11 and 12.12).
  `FieldCountFour` (11.6), with `DivisorBound`, `CapPool`, `DenseSystem` and `ManyTypesPerField`, is not imported here, because `ManyTypesPerField` has a name that is also in `ComplexFamily`; the theorem is in `Separate.lean`. `CountFour` (Theorem 1.2) uses it and is in `Separate.lean` too.
* Clauses of the text that the other modules leave out: `DegreeTwoPart` (Remark 12.4), `AllTypesLowerBound` (Remark 1.3, the comparison from one published theorem), `RealizationRecurrence` (Section 1, the recurrence in each realization), `FacetVertices` (12.7), `SmallestFamilyMember` and `SmallestPolytope` (after Proposition 12.8), `NodesOpenSets` (Proposition 12.8 (e) with open sets), `Constructions` (Section 1, products, pyramids and vertex sums), `FaceCondition` (Section 7, the face condition and the definition of projective uniqueness).
* Further claims in the text: `ConicRecurrence`, `TangentFlex`, `SumOfTwoSquares` and `PentagonSpace` (Section 1), `StarPolygon` (the proof of Lemma 5.2),
  `SqrtTwoSystem` (the example for the field of the square root of 2 in Section 11), `PsdRank` (the text after Proposition 12.9, with one published theorem as a named hypothesis), `SlackRank` (the 0/1 matrix of a toric slack ideal, in the proof of Proposition 12.9).
* Section 1: `Introduction` (the list of eleven types; joins of two faces), `RealizationDimension` (the dimension 24), `ThreeFields` (three real number fields), `NearSolutions` (the real solutions near `P`; also Section 12), `FreeSum` (the free sum of two polygons),
  `SmallestDimension` (dimension at most 3, and four as the smallest dimension), `LargeDimension` (`d ≥ 76` from published results).
* Sections 2 and 3: `PyramidField` (Lemma 2.1 (c), and the least field of a pyramid), `LabelledForm`, `ThreeFacts` ((F1), (F2)), `RegularPolygon` (the points `v_t`; also the free sum of two regular polygons), `CapTables` (Table 3.2; also Table 9.1 and Section 12, (G1) for `P(a,b)`), `OpenCells` ((P2), (P3), (P4)).
* Sections 8 to 11: `CapFunctions` ((8.4), (8.5)), `GridPolytope`, `DisjointHoles`, `HostTable` and `HostLastLine` (Table 10.1), `Translation`, `RigidCaps`.
* Section 12: `GadgetNumbers` (the numbers in the proof of Lemma 12.2), `IsolatedInvariant`, `AcnodeArc`, `FigureFrame` and `FigureCaption` (Figure 12.3), `FacetPoints` (12.7).

Each module has its hand proof and its fidelity statement in the first comment. `Constructions`, `NodesOpenSets` and `SmallestPolytope` have them in the comment before each theorem.

HAND PROOF. This file has only imports and no theorem of its own, so there is nothing to prove here.
The proofs are in the imported modules.

FIDELITY. This file states no printed result. The comparison with the printed text is in the
comments of each module.
-/
