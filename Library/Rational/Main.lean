/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Rational.FormsRecovered
public import Library.Rational.Polytopes
public import Library.Rational.SmallNumbers
public import Library.Rational.LargeNumbers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Rational.Main

Rational projectively unique polytopes for every vertex number from 105 on. Order of the files: Defs, OnePlane,
Coordinates, FormsRecovered, Polytopes, BasicFunctions, Checker, Tables, SmallNumbers, LargeNumbers, Main.

CREDIT. The integer grid, the quadratic functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler,
*Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3.
There the points of the grid are the vertices. Here, as in Section 14 of the paper, the functions are the vertices and the points of the grid are linear forms.
-/

namespace RatPU

/-- every vertex number from 105 on has an admissible grid set and a list of exactly `v` facet forms: 105 to 275 by the two finite tables,
from 276 on by the family with 58 rows -/
theorem has_all (v : ℕ) (hv : 105 ≤ v) : Has v := by
  rcases Nat.lt_or_ge v 276 with h | h
  · exact partB_finite_proved v hv (by omega)
  · exact partB_family_proved v h

/-- For every `d ≥ 4` and every `v ≥ 105 + (d - 4)` there are `v` points with rational coordinates in dimension `d` that are the vertices of
a projectively unique polytope.

SOURCE. Section 14 of the paper.

HAND PROOF. Put `w = v - (d - 4) ≥ 105`. By `has_all` there are a grid set `S`, centres `O` and a list `H` of exactly `w` integer forms that
contains the selected forms and in which each form is a facet form of the points `pts m n S`. By `partA_proved` the zeros and the signs of the
selected forms alone fix the labelled points up to a linear map and positive factors. So by `partB_dual_proved` the `w` forms, cut at a
rational level, are the vertices of a rational projectively unique polytope of dimension 4, and `d - 4` pyramids add `d - 4` vertices and
`d - 4` dimensions. The hand proofs of the parts are at `partA_proved`, `partB_dual_proved`, `B0_adm`, `partB_finite_proved` and
`partB_family_proved`.

FIDELITY. `p i k` is coordinate `k` of point `i`. `PU6.IsPolytope p`: the `v` points are the vertices, each listed once, of a polytope of
dimension exactly `d` in `ℝ^d`. `PU6.ProjectivelyUnique p`: for every REAL polytope and every isomorphism of the face lattices, one projective
map carries each vertex to the vertex that the isomorphism names. Rational: each coordinate is the image of a rational number. There is no
other hypothesis. The finite checks inside the parts are done by the kernel (`decide +kernel`); no compiled code is used. -/
theorem rational_every_vertex_number_all_dim (d : ℕ) (hd : 4 ≤ d) (v : ℕ) (hv : 105 + (d - 4) ≤ v) :
    ∃ p : Fin v → Fin d → ℝ, (∀ i k, ∃ q : ℚ, p i k = (q : ℝ)) ∧ PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p := by
  obtain ⟨m, n, O, S, H, hA, hD, hc⟩ := has_all (v - (d - 4)) (by omega)
  have h := partB_dual_proved _ _ H (partA_proved m n O S hA) hD d hd
  rw [hc, show v - (d - 4) + (d - 4) = v by omega] at h
  exact h

/-- For every `v ≥ 105` there are `v` points with rational coordinates in dimension 4 that are the vertices of a projectively unique
polytope.

SOURCE. As for `rational_every_vertex_number_all_dim`.

HAND PROOF. It is the case `d = 4` of `rational_every_vertex_number_all_dim`, with no pyramid.

FIDELITY. As for `rational_every_vertex_number_all_dim`, in dimension exactly 4. There is no hypothesis but `105 ≤ v`. -/
theorem rational_every_vertex_number (v : ℕ) (hv : 105 ≤ v) :
    ∃ p : Fin v → Fin 4 → ℝ, (∀ i k, ∃ q : ℚ, p i k = (q : ℝ)) ∧ PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p :=
  rational_every_vertex_number_all_dim 4 le_rfl v (by simpa using hv)

end RatPU
