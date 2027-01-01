/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.FromSolutions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE EXACT STATEMENT IntA (definitions only, no proof).
HAND PROOF. None: this file has definitions, and one lemma that unfolds a dot product.
FIDELITY. A is a commutative ℝ-algebra with residue map π onto ℝ, such that each element with residue ≠ 0 is a unit (`Loc` of `Library/LocalStructure/TestRings.lean`). `IntD` lists the planar data over A in the coordinates (1, x, x2, z, z2) of ℝ^5 used by gvec, okc, Incc of `Library/LocalStructure/Helpers.lean`:
 - points a t = (a1, a2) in A × A for every column t (ZMod n, n = N1 + c + 101), with residue the real point (x, x^2), x = col t (`res1`, `res2`); at each column with an integer value k the point is exactly (k, k^2) over A (`int`);
 - a vector Y v in A^5 for each vertex v (column sides, row sides, caps), with residue exactly the real vector gv v (`resY`);
 - for each valid cell (t, r) and each vertex v on its facet the form (1, a1 t, a2 t, r, r^2) kills Y v (`van`). The rows are 0 .. m-1 and all of them are integers, so all row points are the real ones (r, r^2).
`IntA`: for every A and every A-realization X of the polytope of the step system near v0 there are planar data a, Y such that the vectors P Y v (P the real matrix of the chart, the same matrix as in `XA` of `Library/LocalStructure/Columns.lean`, so XZ z = P gvecA) are an A-realization
equivalent to X. At a column that is not an integer nothing is said beyond residue and `van`: these points are found in `Library/LocalStructure/PlanarSystem.lean`.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Definitions only: planar data over A for an A-realization of the polytope of a step system, with the integer points equal to the real ones (`IntD`), and the statement that each A-realization has such data (`IntA`). IntA is proved in `Library/LocalStructure/Lifts.lean`.
-/

/-! # Local structure: integer faces

An extract: this file holds only the declarations that the theorems of this repository use. -/

open scoped Matrix
open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil
namespace PT4.LocSch

section

variable {A : Type} [CommRing A] [Algebra ℝ A]
/-- the point (x, x^2) of the parabola over A -/
def ptA (x : A) : A × A := (x, x ^ 2)

/-- the form of a cell with the planar points a, b over A: (1, a1, a2, b1, b2) -/
def tP (a b : A × A) : Fin 5 → A := ![1, a.1, a.2, b.1, b.2]

theorem tP_dot (a b : A × A) (x : Fin 5 → A) : tP a b ⬝ᵥ x = x 0 + a.1 * x 1 + a.2 * x 2 + b.1 * x 3 + b.2 * x 4 := by
  simp [tP, dotProduct, Fin.sum_univ_five]

/-- PLANAR DATA OVER A WITH THE REAL INTEGER POINTS -/
structure IntD (L : Loc A) {ι : Type} (N1 M1 c : ℕ) (X : Finset ℝ) (C : ι → Ell) (a : ZMod (N1 + c + 100 + 1) → A × A) (Y : VV ι N1 M1 c → Fin 5 → A) : Prop where
  res1 : ∀ t, L.π (a t).1 = col N1 X t.val
  res2 : ∀ t, L.π (a t).2 = col N1 X t.val ^ 2
  int : ∀ t, ∀ k : ℕ, col N1 X t.val = k → a t = ptA (k : A)
  resY : ∀ v, L.pv (Y v) = gv N1 M1 c X C v
  van : ∀ t r v, okc N1 M1 c X C t r → Incc N1 M1 c X C t r v → tP (a t) (ptA (r.val : A)) ⬝ᵥ Y v = 0

/-- the vectors of planar data in the real chart of the engine (the chart of XA) -/
noncomputable def XY {ι : Type} [Finite ι] {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell} (hA : Sys0 N1 M1 X C) (h : X.card = c) (Y : VV ι N1 M1 c → Fin 5 → A) (v : VV ι N1 M1 c) : Fin 5 → A :=
  (Pm (thC hA h)).map (algebraMap ℝ A) *ᵥ Y v

/-- the statement for one weak system of the engine -/
def IntG {ι : Type} [Finite ι] {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell} (hA : Sys0 N1 M1 X C) (h : X.card = c) (L : Loc A) : Prop :=
  ∀ X0 : VV ι N1 M1 c → Fin 5 → A, AReal L (Qc N1 M1 c X C h) X0 →
    ∃ (a : ZMod (N1 + c + 100 + 1) → A × A) (Y : VV ι N1 M1 c → Fin 5 → A), IntD L N1 M1 c X C a Y ∧ AReal L (Qc N1 M1 c X C h) (XY hA h Y) ∧ Eqv L (XY hA h Y) X0

end

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] [DecidableEq I] [DecidableEq K] {E : ES I K R} {x0 : I → ℝ}
/-- THE INTERFACE: each A-realization of the polytope of the step system E at x0 is equivalent to one with planar data whose integer points are the real ones -/
def IntA (N : ℕ) (h : E.Ok) (h0 : E.Sl x0) (n0 : E.Nr x0) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), IntG (lay_grid N h h0 n0).1 (lay_grid N h h0 n0).2.1 L

end

end PT4.LocSch
