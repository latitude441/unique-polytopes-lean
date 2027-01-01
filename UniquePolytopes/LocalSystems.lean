/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.FourVerticesSystem
public import Library.LocalSystems.PrintedCaps
public import Library.LocalSystems.ClassOfVectors
public import Library.LocalSystems.SystemCorrespondence
public import Library.LocalSystems.PolytopeOfZero

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The steps of the proof of the theorem on the local structure

The modules are in `Library/LocalSystems/`.

* `FourVertices.lean`, `FourVerticesSystem.lean`, `PrintedCaps.lean`: each facet that is not the facet of an open cell has four vertices.
* `ClassOfVectors.lean`: the class of a solution of the normalized system is the class of its vectors.
* `Families.lean`, `LocalCorrespondence.lean`, `PointsOfClass.lean`, `SystemCorrespondence.lean`: classes of realizations and families of points.
* `SquareForm.lean`: polynomial equations as linear equations and squares.
* `Caps.lean`, `FewRimCells.lean`: caps with free row distances, and caps whose rim has only the named cells.
* `LiftedCaps.lean`: arithmetic with lifted caps over a local ring.
* `Names.lean`, `ColumnChoice.lean`, `Placement.lean`, `Layout.lean`, `ArithmeticSystem.lean`: the arithmetic system of an isolated zero, with the caps of the printed list of names. The theorem `card_caps` of `Layout.lean` counts them.
* `ProjectiveClasses.lean`, `PolytopeOfZero.lean`: projective isomorphisms and classes, and the polytope of an isolated zero.

The table `CLAIMS.tsv` lists the theorems.

In `four_vertices_system` and `local_correspondence` the set C₀ is `PT4.PapForm.C0`, the printed set: it places the three caps D'_x of a column by the value x. The theorems `four_vertices_numbers` and `local_correspondence_numbers` are for the set `PT4.PapLay.C0`, which places these caps by the number of the column. The polytope of an isolated zero (`PolytopeOfZero.lean`) is the polytope P(C) for the printed set, and `Remarks/LocalStructure.lean` uses it. `PrintedCompletion.lean` has the theorem on completion (Theorem 10.2) for the printed set. -/
