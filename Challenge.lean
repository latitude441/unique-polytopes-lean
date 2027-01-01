/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Projectively unique polytopes in every dimension at least four: the statements

Paper: W. J. Cahill, *Projectively unique polytopes in every dimension at least four*, version 2, December 2026.

This file is all that a reader has to trust about the statements. It imports Mathlib and nothing else, and every further notion is defined here.
The six theorems at the end are the main statements of the paper, with the printed numbers. Their proofs are left as `sorry` here and are given in
`Solution.lean`.

A polytope is projectively unique if its combinatorial type determines it up to projective transformations. In dimensions two and three only
finitely many types have this property. Adiprasito and G. M. Ziegler (2015) found infinitely many types in each dimension `d ≥ 69`, and
G. M. Ziegler conjectured in 2022 that there are infinitely many for each `d ≥ 4`. Theorem 1.1 proves this conjecture; A. S. Ziegler proved it
concurrently (preprint of 27 December 2026). The other statements say which polytopes are found (3.4), how many there are (4.1), which numbers
their coordinates need (1.2 and 8.3), and that an expected inequality for their numbers of faces is false (1.3).

A `d`-polytope is given by the family `v : ι → Fin d → ℝ` of its vertices. Its faces are given by their sets of vertices, as subsets of `ι`. So a
face lattice isomorphism is a bijection of the vertices that carries faces to faces in both directions.
-/

namespace UniquePolytopes.Challenge

open Matrix

/-! ## Polytopes, faces, projective uniqueness -/

/-- `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position (`ConvexIndependent`: no point is
in the convex hull of the others, so the points are distinct), and they span `ℝ^d` affinely. The polytope is their convex hull. -/
def IsPolytope {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

/-- `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
The empty face (`a = 0`, `b = 1`) and the whole polytope (`a = 0`, `b = 0`) are faces. -/
def IsFace {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}

/-- The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions. -/
def IsCombIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∀ Z : Set ι, IsFace v Z ↔ IsFace w (σ '' Z)

/-- Combinatorial equivalence: the face lattices are isomorphic. -/
def CombEquiv {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) : Prop :=
  ∃ σ : ι ≃ κ, IsCombIso v w σ

/-- `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of
`(1, w (σ i))`. The factors are positive, so the map is defined on the whole polytope. -/
def IsProjIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : ι → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))

/-- `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a `d`-polytope `w` is induced by a projective
map. -/
def ProjectivelyUnique {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), IsPolytope w → ∀ σ : ι ≃ κ, IsCombIso v w σ → IsProjIso v w σ

/-- `v` has a realization over the subfield `L` of `ℝ`: a polytope with the same face lattice whose vertices have all coordinates in `L`. -/
def HasRealizationOver {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (L : Subfield ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin d → ℝ), IsPolytope w ∧ CombEquiv v w ∧ ∀ i j, w i j ∈ L

/-- There are infinitely many combinatorial types of polytopes with the property `P`: a sequence of such polytopes, no two of them
combinatorially equivalent. -/
def InfinitelyManyTypes {d : ℕ} (P : ∀ {ι : Type}, (ι → Fin d → ℝ) → Prop) : Prop :=
  ∃ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin d → ℝ),
    (∀ t, IsPolytope (v t) ∧ P (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)

/-! ## Facets and flag numbers -/

/-- The facets, as sets of vertices: the faces of dimension `d - 1`, that is, the faces `Z` for which the vectors `(1, v i)` with
`i ∈ Z` span a space of dimension `d`. -/
def Facet {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Type :=
  {Z : Set ι // IsFace v Z ∧ Module.finrank ℝ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' Z)) = d}

/-- `f_0`: the number of the vertices. The three numbers `f_0`, `f_3`, `f_03` are for polytopes of dimension four; `Nat.card` is the number of
elements, as the sets are finite. -/
noncomputable def f0 {ι : Type} (_ : ι → Fin 4 → ℝ) : ℕ := Nat.card ι

/-- `f_3`: the number of the facets. -/
noncomputable def f3 {ι : Type} (v : ι → Fin 4 → ℝ) : ℕ := Nat.card (Facet v)

/-- `f_03`: the number of the pairs of a facet and a vertex on it. -/
noncomputable def f03 {ι : Type} (v : ι → Fin 4 → ℝ) : ℕ := Nat.card {p : Facet v × ι // p.2 ∈ p.1.1}

/-- `v` is a pyramid: some facet contains all vertices except one. -/
def IsPyramid {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop := ∃ (F : Facet v) (i : ι), F.1 = {j | j ≠ i}

/-! ## The polytopes `P_{n,T}` (Section 3)

These definitions serve Theorem 3.4 alone. Take a regular `n`-gon in each of two complementary planes of `ℝ^4`, with the same centre. The facets
of the convex hull of the two polygons form a grid of `n × n` cells `(i,j)`. In some cells a further vertex is added, called a cap. The polygons
have the vertices `vertex t`, and `a t` is the normal vector of the side between two of them. -/

/-- The angle `2π/n`. -/
noncomputable def theta (n : ℕ) : ℝ := 2 * Real.pi / n

/-- The angle `t θ` of a residue `t` modulo `n`. -/
noncomputable def angle {n : ℕ} (t : ZMod n) : ℝ := (t.val : ℝ) * theta n

/-- `a_t = (cos t θ, sin t θ)`. -/
noncomputable def a {n : ℕ} (t : ZMod n) : Fin 2 → ℝ := ![Real.cos (angle t), Real.sin (angle t)]

/-- `v_t`, the point with `a_t · v_t = a_{t+1} · v_t = 1`: it has the angle `(t + 1/2) θ` and the length `1 / cos (θ/2)`. The two equations are
proved in `UniquePolytopes/ShortPaper/Main.lean` (`vertex_spec`). -/
noncomputable def vertex {n : ℕ} (t : ZMod n) : Fin 2 → ℝ :=
  ![Real.cos (angle t + theta n / 2) / Real.cos (theta n / 2), Real.sin (angle t + theta n / 2) / Real.cos (theta n / 2)]

/-- The point `(y, z)` of `ℝ^4 = ℝ^2 × ℝ^2`. -/
def pair (y z : Fin 2 → ℝ) : Fin 4 → ℝ := ![y 0, y 1, z 0, z 1]

/-- `c = cos θ` with `θ = 2π/n`. -/
noncomputable def c (n : ℕ) : ℝ := Real.cos (theta n)

/-- The cap `D(i,j) = (v_i, 2 a_j) / (1 + 2c)`. -/
noncomputable def capD {n : ℕ} (i j : ZMod n) : Fin 4 → ℝ := (1 / (1 + 2 * c n)) • pair (vertex i) ((2 : ℝ) • a j)

/-- The cap `D'(i,j) = (2 a_i, v_j) / (1 + 2c)`. -/
noncomputable def capD' {n : ℕ} (i j : ZMod n) : Fin 4 → ℝ := (1 / (1 + 2 * c n)) • pair ((2 : ℝ) • a i) (vertex j)

/-- The cap `X(i,j) = (a_i, (1 + 2c) a_j) / (2c (1 + c))`. -/
noncomputable def capX {n : ℕ} (i j : ZMod n) : Fin 4 → ℝ := (1 / (2 * c n * (1 + c n))) • pair (a i) ((1 + 2 * c n) • a j)

/-- The cap `X'(i,j) = ((1 + 2c) a_i, a_j) / (2c (1 + c))`. -/
noncomputable def capX' {n : ℕ} (i j : ZMod n) : Fin 4 → ℝ := (1 / (2 * c n * (1 + c n))) • pair ((1 + 2 * c n) • a i) (a j)

/-- The cap `O(i,j) = (a_i, a_j) / (1 + c)`. -/
noncomputable def capO {n : ℕ} (i j : ZMod n) : Fin 4 → ℝ := (1 / (1 + c n)) • pair (a i) (a j)

/-- The set `𝒞` of caps in Table 3.2 of the paper. The residue of the place `(i,j)` is `i - 5j` modulo `n`, and it decides which cap is there:
`X` at the residue `0`, `X'` at `8`, `D` at `19` and `22`, `D'` at `16` and `31`. Each residue has `n` places, so these are `6n` caps. The places
in `T` get a cap `O`. -/
def caps {n : ℕ} (T : Finset (ZMod n × ZMod n)) : Set (Fin 4 → ℝ) :=
  {w | ∃ i j : ZMod n, (i - 5 * j = 0 ∧ w = capX i j) ∨ (i - 5 * j = 8 ∧ w = capX' i j) ∨
    ((i - 5 * j = 19 ∨ i - 5 * j = 22) ∧ w = capD i j) ∨ ((i - 5 * j = 16 ∨ i - 5 * j = 31) ∧ w = capD' i j) ∨
    ((i, j) ∈ T ∧ w = capO i j)}

/-- The points `(v_t, 0)` and `(0, v_r)`, which are the vertices of the two polygons, and the caps. `P_{n,T}` is their convex hull. -/
def points {n : ℕ} (T : Finset (ZMod n × ZMod n)) : Set (Fin 4 → ℝ) :=
  {x | (∃ t : ZMod n, x = pair (vertex t) 0) ∨ (∃ r : ZMod n, x = pair 0 (vertex r)) ∨ x ∈ caps T}

/-- The sets `T` that the paper allows: the residues of all cells of `T` are odd numbers from `37` to `n - 11`. The empty set is allowed. -/
def Allowed {n : ℕ} (T : Finset (ZMod n × ZMod n)) : Prop :=
  ∀ s ∈ T, ∃ r : ℕ, Odd r ∧ 37 ≤ r ∧ r + 11 ≤ n ∧ s.1 - 5 * s.2 = (r : ZMod n)

end UniquePolytopes.Challenge

/-! ## The theorems -/

namespace Palomar

open UniquePolytopes.Challenge

/-- **Theorem 1.1.** Let `d ≥ 4`. For each `N ≥ 384 + (d - 4)` there is a projectively unique `d`-polytope with exactly `N` vertices.
Hence there are infinitely many combinatorial types of projectively unique `d`-polytopes. -/
theorem theorem_1_1 (d : ℕ) (hd : 4 ≤ d) :
    (∀ N : ℕ, 384 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v) ∧
      InfinitelyManyTypes (d := d) fun v => ProjectivelyUnique v := sorry

/-- **Theorem 1.2.** Let `K` be a real number field, that is, a subfield of `ℝ` of finite degree over `ℚ`. There are infinitely many combinatorial
types of projectively unique `4`-polytopes `P` with the following property: for each subfield `L` of `ℝ`, the polytope `P` has a realization over
`L` if and only if `K ⊆ L`. -/
theorem theorem_1_2 (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) :
    InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L := sorry

/-- **Theorem 1.3.** Let `f_0` and `f_3` be the numbers of vertices and of facets of a `4`-polytope, and let `f_03` be the number of pairs of a facet
and a vertex on it. A count of variables and equations suggests `f_03 ≥ 4 (f_0 + f_3) - 24` for projectively unique `4`-polytopes that are not
pyramids; this is the inequality (1.1) of the paper. It is false, with any constant: for each integer `k ≥ 0` there is a projectively unique
`4`-polytope that is not a pyramid and has `f_03 + k < 4 (f_0 + f_3)`, and for each real constant `C` the inequality
`f_03 ≥ 4 (f_0 + f_3) - C` fails for infinitely many types of projectively unique `4`-polytopes that are not pyramids. -/
theorem theorem_1_3 :
    (∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
        f03 v + k < 4 * (f0 v + f3 v)) ∧
      ∀ C : ℝ, InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
        ¬ ((f03 v : ℝ) ≥ 4 * (f0 v + f3 v) - C) := sorry

/-- **Theorem 3.4.** Let `n ≥ 42` be prime to `5`, and let `T` be an allowed set of cells. Then `P_{n,T}` has exactly `8n + |T|` vertices and is
projectively unique: the points are the vertices of their convex hull, there are `8n + |T|` of them, and the polytope that they form is
projectively unique. The `8n` vertices are the `2n` of the two polygons and `6n` caps. Theorem 1.1 in dimension four comes from these polytopes
with `n ≥ 48`, so `8n ≥ 384`; each higher dimension adds a pyramid, and so one vertex. -/
theorem theorem_3_4 (n : ℕ) (hn : 42 ≤ n) (h5 : n.Coprime 5) (T : Finset (ZMod n × ZMod n)) (hT : Allowed T) :
    (convexHull ℝ (points T)).extremePoints ℝ = points T ∧ (points T).ncard = 8 * n + T.card ∧
      ∃ (ι : Type) (_ : Fintype ι) (p : ι → Fin 4 → ℝ), Set.range p = points T ∧ IsPolytope p ∧ ProjectivelyUnique p := sorry

/-- **Proposition 4.1.** Let `d ≥ 4` and `ε > 0`. For all sufficiently large `N` there are at least `N ^ ((1 - ε) N)` projectively unique
`d`-polytopes with exactly `N` vertices, no two of them combinatorially equivalent. In Lean: there is a list of `K` such polytopes, and `K` is
at least this number. So the number of types grows faster than exponentially with `N`. -/
theorem proposition_4_1 (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((1 - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) := sorry

/-- **Proposition 8.3.** Each projectively unique polytope has a least field of realization, and it is a real number field: a subfield `K` of `ℝ` of
finite degree over `ℚ` such that, for each subfield `L` of `ℝ`, the polytope has a realization over `L` if and only if `K ⊆ L`. In dimension `4` the
least fields of realization of the projectively unique polytopes are exactly the real number fields, and each of them belongs to infinitely many
combinatorial types. -/
theorem proposition_8_3 :
    (∀ (d : ℕ) (ι : Type) [Fintype ι] (v : ι → Fin d → ℝ), IsPolytope v → ProjectivelyUnique v →
      ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) ∧
    ∀ K : Subfield ℝ,
      ((∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧
          ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) ↔ FiniteDimensional ℚ K) ∧
        (FiniteDimensional ℚ K →
          InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) := sorry

end Palomar
