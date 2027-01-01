/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

This file holds definitions only. It states Theorems 1.1, 1.2, 1.4, 1.5, 3.4 and 12.13, Proposition 12.25 and Remark 1.3 (a), (b), and Theorem 1.1 of version 1, of the paper Projectively unique polytopes in every dimension at least four: their number and their fields of realization, and it proves none of them. Each theorem is a proposition with a name; the proofs are in another file. So there is no argument to check here, only the agreement of the definitions with the paper.

Polytopes. A family v of points of R^d is a polytope if the points span R^d affinely and are convexly independent; so v lists the vertices, each of them once. A set Z of labels is a face if some affine function is >= 0 at all points and Z is the set of the labels where it is 0; the empty face and the whole polytope are faces. An isomorphism of face lattices is a bijection of the labels that carries faces to faces in both directions (IsCombIso). For polytopes this is the usual notion, because a face is determined by its vertices. Two families are combinatorially equivalent if there is such a bijection. The bijection is induced by a projective map (IsProjIso) if a linear bijection of R x R^d carries each (1, v_i) to a positive multiple of (1, w_(s(i))). A family v is projectively unique if every isomorphism of its face lattice with that of a polytope w, with a finite set of labels, is induced by a projective map.
Realizations. A realization of v over a subfield L of R is a polytope w with the same face lattice whose coordinates are all in L. "Infinitely many types with a property" means a sequence of polytopes with this property, no two of them combinatorially equivalent.
Facets and flag numbers. A facet is a face whose vectors (1, v_i) span a space of dimension d. For d = 4, f_0 is the number of the labels, f_3 the number of the facets, and f_03 the number of the pairs of a facet and a vertex on it. A pyramid has a facet that contains all vertices except one.
Isolated over C. Choose for each facet F an affine function that is >= 0 at the vertices and 0 exactly at the vertices on F. The vectors (1, v_i) and the coefficient vectors of these functions are a system in C^(d+1). Two systems are equivalent if they differ by a linear bijection and nonzero factors. The family v is isolated if a polynomial h in all coordinates is not 0 at this system, and every complex system with a'_F(x'_i) = 0 for all i on F and with h not 0 is equivalent to it.
The polytopes P_(n,T). Put theta = 2 pi/n and c = cos(theta). For residues t modulo n let a_t = (cos(t theta), sin(t theta)), and let v_t have the angle (t + 1/2) theta and the length 1/cos(theta/2). The points are (v_t, 0), (0, v_r) and the caps D(i,j) = (v_i, 2 a_j)/(1+2c), D'(i,j) = (2 a_i, v_j)/(1+2c), X(i,j) = (a_i, (1+2c) a_j)/(2c(1+c)), X'(i,j) = ((1+2c) a_i, a_j)/(2c(1+c)), O(i,j) = (a_i, a_j)/(1+c). The set of caps contains X(i,j) for i - 5j = 0, X'(i,j) for i - 5j = 8, D(i,j) for i - 5j = 19 or 22, D'(i,j) for i - 5j = 16 or 31, all modulo n, and O(i,j) for (i,j) in T. A set T is allowed if for each (i,j) in T the residue i - 5j is that of an odd number from 37 to n - 11.
Normalized equations. Take a form a_F for each facet F: a vector of R^(d+1) with a_F . (1, v_i) >= 0 for all i, and = 0 exactly for the vertices on F. Take d+1 vertices with linearly independent vectors (1, v_i) (five vertices for d = 4) and a spanning tree T of the graph that joins a vertex and a facet if the vertex is not on the facet. The normalized system has the coordinates of vectors x'_i and forms a'_F as unknowns, and the equations a'_F . x'_i = 0 for each vertex i on F, x'_i = (1, v_i) for the chosen vertices, and a'_F . x'_i = a_F . (1, v_i) for the edges of T. Its point p has x'_i = (1, v_i) and a'_F = a_F.
Locally isomorphic. A system G at a real solution p and a system H at a real solution q are locally isomorphic if there are real polynomials D, E with D(p) and E(q) not 0, and tuples N/D and M/E of quotients of real polynomials, that take p to q and q to p and that are, over each commutative R-algebra B, inverse bijections between the solutions of G at which D is a unit and the solutions of H at which E is a unit. The paper allows denominators that divide a power of D; one can take that power in place of D. The algebras B are types of the lowest universe of Lean.
Slack ideal of a 4-polytope. The matrix has a row for each facet F and a column for each vertex i, with the entry 0 if i is on F and an unknown X_(F,i) if not. The slack ideal consists of the complex polynomials h for which the product of h and some monomial is in the ideal of the 6 x 6 minors. The file defines it as a set, because it contains no proof; it is an ideal (slackIdeal_isIdeal in Solution.lean). "Not radical" means that a power of some h is in the set and h is not.

The twelve propositions.
Theorem_1_1: for every d >= 4 and every N >= 105 + (d-4) there is a projectively unique d-polytope with exactly N vertices whose coordinates are all rational, and there are infinitely many types of projectively unique d-polytopes. Theorem_1_1_version_1, at the end of the file, is Theorem 1.1 of version 1 of the paper: the same for every N >= 384 + (d-4), without a statement on the coordinates.
Theorem_1_2: for every d >= 4 and every real e > 0 there is N_0 such that for all N >= N_0 there are K projectively unique d-polytopes with exactly N vertices, no two of them combinatorially equivalent, with K >= N^((4-e)N).
Remark_1_3_a: for every d >= 4 and every N >= d + 15 there is a projectively unique d-polytope with exactly N vertices.
Remark_1_3_b: as Theorem_1_2, with K >= N^((d(floor(d/2) - 1) - e)N).
Theorem_1_4: for every subfield K of R of finite degree over Q there are infinitely many types of projectively unique 4-polytopes P such that for every subfield L of R, P has a realization over L if and only if L contains K.
Theorem_1_5_a: for each natural number k there is a projectively unique 4-polytope that is not a pyramid and has f_03 + k < 4(f_0 + f_3); and for each real C there are infinitely many types of projectively unique 4-polytopes that are not pyramids and for which f_03 >= 4(f_0 + f_3) - C is false. The second part covers the constant 24 of the inequality (1.1) and the printed sentence on every other constant.
Theorem_1_5_b: a 4-polytope that is not a pyramid and is isolated over C has f_03 >= 4(f_0 + f_3) - 24.
Theorem_3_4: for n >= 42 prime to 5 and every allowed finite set T, the points above are the extreme points of their convex hull, there are 8n + |T| of them, and a family that lists them is a polytope and is projectively unique.
Theorem_12_13_a: for rational polynomials g_1, ..., g_r in n unknowns, an isolated point c of the set of their real common zeros, and every N, there is a projectively unique 4-polytope with more than N vertices, not a pyramid, such that for each choice of the forms, of the five vertices and of the tree the normalized system at p is locally isomorphic to the system g_1 = ... = g_r = 0 at c. It says also that for each choice of the forms there is a choice of five vertices and a tree.
Theorem_12_13_b: for each projectively unique 4-polytope that is not a pyramid, each normalized system at p is locally isomorphic to a system of polynomials with rational coefficients at an isolated point of its set of real zeros. It says also that for each choice of the forms there is a normalized system.
Proposition_12_25: for all m >= 2 and N >= 1 there are a projectively unique 4-polytope with rational vertices and more than N vertices, and a complex polynomial h, such that h^m is in the slack ideal and h^(m-1) is not; and there are infinitely many types of projectively unique 4-polytopes whose slack ideal is not radical.

=== STATEMENTS
-/

/-!
# The main theorems, stated from Mathlib definitions only

This file is all that a reader has to trust about the statements: it imports Mathlib and nothing else, every further notion is defined
here, and it contains no proof. Each theorem is a definition of type `Prop`. `Solution.lean` proves each of them.

A `d`-polytope is given by the family `v : ι → Fin d → ℝ` of its vertices. Its faces are given by their sets of vertices, as subsets
of `ι`. So a face lattice isomorphism is a bijection of the vertices that carries faces to faces in both directions.
-/

namespace UniquePolytopes.Challenge

open Matrix

/-! ## Polytopes, faces, projective uniqueness -/

/-- `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely. -/
def IsPolytope {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

/-- `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
The empty face and the whole polytope are faces. -/
def IsFace {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}

/-- The bijection `σ` of the vertices is an isomorphism of the face lattices. -/
def IsCombIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∀ Z : Set ι, IsFace v Z ↔ IsFace w (σ '' Z)

/-- Combinatorial equivalence: the face lattices are isomorphic. -/
def CombEquiv {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) : Prop :=
  ∃ σ : ι ≃ κ, IsCombIso v w σ

/-- `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of
`(1, w (σ i))`. -/
def IsProjIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : ι → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))

/-- `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map. -/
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

/-- The number of the vertices. -/
noncomputable def f0 {ι : Type} (_ : ι → Fin 4 → ℝ) : ℕ := Nat.card ι

/-- The number of the facets. -/
noncomputable def f3 {ι : Type} (v : ι → Fin 4 → ℝ) : ℕ := Nat.card (Facet v)

/-- The number of the pairs of a facet and a vertex on it. -/
noncomputable def f03 {ι : Type} (v : ι → Fin 4 → ℝ) : ℕ := Nat.card {p : Facet v × ι // p.2 ∈ p.1.1}

/-- `v` is a pyramid: some facet contains all vertices except one. -/
def IsPyramid {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop := ∃ (F : Facet v) (i : ι), F.1 = {j | j ≠ i}

/-! ## Polytopes that are isolated over the complex numbers (Definition 12.1) -/

/-- The vector `(1, v i)` with complex coordinates. -/
def vertexVector {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (i : ι) : Fin (d + 1) → ℂ := Fin.cons 1 fun k => (v i k : ℂ)

/-- The affine function `b + ∑ a_k y_k` as a linear form on `ℂ^(d+1)`, given by its coefficients. -/
def formVector {d : ℕ} (b : ℝ) (a : Fin d → ℝ) : Fin (d + 1) → ℂ := Fin.cons (b : ℂ) fun k => (a k : ℂ)

/-- The affine function of the facet `F` is `b F + ∑ a F k * y_k`: it is `≥ 0` at all vertices, and it is `0` exactly at the vertices on `F`. -/
def AreFacetForms {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : Facet v → ℝ) (a : Facet v → Fin d → ℝ) : Prop :=
  ∀ F i, 0 ≤ b F + ∑ k, a F k * v i k ∧ (b F + ∑ k, a F k * v i k = 0 ↔ i ∈ F.1)

/-- All coordinates of a system of vectors `x` and of linear forms `a` on `ℂ^r`, in one family. -/
def coordinates {ι Φ : Type} {r : ℕ} (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) : (ι ⊕ Φ) × Fin r → ℂ := fun s => Sum.elim x a s.1 s.2

/-- Two systems of vectors and linear forms on `ℂ^r` are equivalent: `x' i = c i • g (x i)` and `a' F = d F • (a F ∘ g⁻¹)` for a linear bijection
`g` and numbers `c i, d F ≠ 0`. -/
def SystemEquiv {ι Φ : Type} {r : ℕ} (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) (x' : ι → Fin r → ℂ) (a' : Φ → Fin r → ℂ) : Prop :=
  ∃ (g : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ)) (c : ι → ℂ) (d : Φ → ℂ), (∀ i, c i ≠ 0 ∧ x' i = c i • g (x i)) ∧
    ∀ F, d F ≠ 0 ∧ ∀ y, a' F ⬝ᵥ g y = d F * (a F ⬝ᵥ y)

/-- `v` is isolated over `ℂ`: there is a complex polynomial `h` in the coordinates of vectors and forms that is not `0` at the vertices and facet
forms of `v`, such that each complex system `x', a'` with `a' F (x' i) = 0` for `i ∈ F` and with `h ≠ 0` is equivalent to that of `v`. -/
def IsolatedOverC {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∃ (b : Facet v → ℝ) (a : Facet v → Fin d → ℝ), AreFacetForms v b a ∧ ∃ h : MvPolynomial ((ι ⊕ Facet v) × Fin (d + 1)) ℂ,
    MvPolynomial.eval (coordinates (vertexVector v) fun F => formVector (b F) (a F)) h ≠ 0 ∧
      ∀ (x' : ι → Fin (d + 1) → ℂ) (a' : Facet v → Fin (d + 1) → ℂ), (∀ F i, i ∈ F.1 → a' F ⬝ᵥ x' i = 0) →
        MvPolynomial.eval (coordinates x' a') h ≠ 0 → SystemEquiv (vertexVector v) (fun F => formVector (b F) (a F)) x' a'

/-! ## The polytopes `P_{n,T}` (Section 3) -/

/-- The angle `2π/n`. -/
noncomputable def theta (n : ℕ) : ℝ := 2 * Real.pi / n

/-- The angle `t θ` of a residue `t` modulo `n`. -/
noncomputable def angle {n : ℕ} (t : ZMod n) : ℝ := (t.val : ℝ) * theta n

/-- `a_t = (cos t θ, sin t θ)`. -/
noncomputable def a {n : ℕ} (t : ZMod n) : Fin 2 → ℝ := ![Real.cos (angle t), Real.sin (angle t)]

/-- `v_t`, the point with `a_t · v_t = a_{t+1} · v_t = 1`: it has the angle `(t + 1/2) θ` and the length `1 / cos (θ/2)`. The two equations are
proved in `Solution.lean` (`vertex_spec`). -/
noncomputable def vertex {n : ℕ} (t : ZMod n) : Fin 2 → ℝ :=
  ![Real.cos (angle t + theta n / 2) / Real.cos (theta n / 2), Real.sin (angle t + theta n / 2) / Real.cos (theta n / 2)]

/-- The point `(y, z)` of `ℝ^4 = ℝ^2 × ℝ^2`. -/
def pair (y z : Fin 2 → ℝ) : Fin 4 → ℝ := ![y 0, y 1, z 0, z 1]

/-- `c = cos θ`. -/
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

/-- The set `𝒞` of caps in Table 3.2: the residue of the place `(i,j)` is `i - 5j` modulo `n`. -/
def caps {n : ℕ} (T : Finset (ZMod n × ZMod n)) : Set (Fin 4 → ℝ) :=
  {w | ∃ i j : ZMod n, (i - 5 * j = 0 ∧ w = capX i j) ∨ (i - 5 * j = 8 ∧ w = capX' i j) ∨
    ((i - 5 * j = 19 ∨ i - 5 * j = 22) ∧ w = capD i j) ∨ ((i - 5 * j = 16 ∨ i - 5 * j = 31) ∧ w = capD' i j) ∨
    ((i, j) ∈ T ∧ w = capO i j)}

/-- The points `v_t = (v_t, 0)`, `u_r = (0, v_r)` and the caps. `P_{n,T}` is their convex hull. -/
def points {n : ℕ} (T : Finset (ZMod n × ZMod n)) : Set (Fin 4 → ℝ) :=
  {x | (∃ t : ZMod n, x = pair (vertex t) 0) ∨ (∃ r : ZMod n, x = pair 0 (vertex r)) ∨ x ∈ caps T}

/-- The sets `T` that the paper allows: the residues of all cells of `T` are odd numbers from `37` to `n - 11`. -/
def Allowed {n : ℕ} (T : Finset (ZMod n × ZMod n)) : Prop :=
  ∀ s ∈ T, ∃ r : ℕ, Odd r ∧ 37 ≤ r ∧ r + 11 ≤ n ∧ s.1 - 5 * s.2 = (r : ZMod n)

/-! ## The normalized equations of a polytope (Section 12) -/

/-- The vector `(1, y)`. -/
def homVector {d : ℕ} (y : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons 1 y

/-- `a F` is the coefficient vector of a form of the facet `F`, for each facet `F`: the form is `≥ 0` at all vectors `(1, v i)`, and it is `0`
exactly at those of the vertices on `F`. -/
def AreFormVectors {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (a : Facet v → Fin (d + 1) → ℝ) : Prop :=
  (∀ F i, 0 ≤ a F ⬝ᵥ homVector (v i)) ∧ ∀ F i, a F ⬝ᵥ homVector (v i) = 0 ↔ i ∈ F.1

/-- The graph `Γ` whose nodes are the vertices and the facets: a vertex and a facet are joined if the vertex is not on the facet. -/
def nonincidenceGraph {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : SimpleGraph (ι ⊕ Facet v) :=
  SimpleGraph.fromRel fun s t => ∃ (i : ι) (F : Facet v), s = .inl i ∧ t = .inr F ∧ i ∉ F.1

/-- The choices for a normalized system: a form `a F` for each facet, `d + 1` vertices `b s` whose vectors `(1, v (b s))` are linearly independent
(so they are a basis; five vertices for `d = 4`), and a spanning tree `T` of the graph `Γ`. -/
def IsNormalization {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (a : Facet v → Fin (d + 1) → ℝ) (b : Fin (d + 1) → ι)
    (T : SimpleGraph (ι ⊕ Facet v)) : Prop :=
  AreFormVectors v a ∧ (LinearIndependent ℝ fun s => homVector (v (b s))) ∧ T ≤ nonincidenceGraph v ∧ T.IsTree

/-- The names of the equations of the normalized system: the pairs of a vertex and a facet with the vertex on the facet, the coordinates of the
`d + 1` chosen vertices, and the edges of the tree. -/
abbrev Equation {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (T : SimpleGraph (ι ⊕ Facet v)) : Type :=
  {p : ι × Facet v // p.1 ∈ p.2.1} ⊕ (Fin (d + 1) × Fin (d + 1)) ⊕ {p : ι × Facet v // T.Adj (.inl p.1) (.inr p.2)}

/-- The value `a'_F (x'_i)` of the unknown form of `F` at the unknown vector of `i`. The unknowns are the coordinates of a vector `x'_i` for each
vertex `i` and of a form `a'_F` for each facet `F`. -/
noncomputable def unknownValue {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (F : Facet v) (i : ι) : MvPolynomial ((ι ⊕ Facet v) × Fin (d + 1)) ℝ :=
  ∑ k, MvPolynomial.X (.inr F, k) * MvPolynomial.X (.inl i, k)

/-- The normalized system: `a'_F (x'_i) = 0` if the vertex `i` is on `F`; `x'_i = (1, v i)` for the chosen vertices `i = b s`; and
`a'_F (x'_i) = a_F (1, v i)` for the edges of the tree. Each equation is a polynomial that has to be `0`. -/
noncomputable def normalizedSystem {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (a : Facet v → Fin (d + 1) → ℝ) (b : Fin (d + 1) → ι)
    (T : SimpleGraph (ι ⊕ Facet v)) : Equation v T → MvPolynomial ((ι ⊕ Facet v) × Fin (d + 1)) ℝ
  | .inl p => unknownValue v p.1.2 p.1.1
  | .inr (.inl q) => MvPolynomial.X (.inl (b q.1), q.2) - MvPolynomial.C (homVector (v (b q.1)) q.2)
  | .inr (.inr p) => unknownValue v p.1.2 p.1.1 - MvPolynomial.C (a p.1.2 ⬝ᵥ homVector (v p.1.1))

/-- The solution `p` of the normalized system that belongs to the polytope: the vectors `(1, v i)` and the forms `a F`. -/
def basePoint {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (a : Facet v → Fin (d + 1) → ℝ) : (ι ⊕ Facet v) × Fin (d + 1) → ℝ
  | (.inl i, k) => homVector (v i) k
  | (.inr F, k) => a F k

/-- `c` is an isolated point of the set of the real common zeros of the polynomials `g j`. -/
def IsIsolatedZero {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) : Prop :=
  (∀ j, MvPolynomial.aeval c (g j) = 0) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin n → ℝ, (∀ j, MvPolynomial.aeval x (g j) = 0) → (∀ i, |x i - c i| < ε) → x = c

open MvPolynomial in
/-- The system `G = 0` at its solution `p` and the system `H = 0` at its solution `q` are locally isomorphic. There are real polynomials `D`, `E`
with `D(p) ≠ 0`, `E(q) ≠ 0` and polynomials `N j`, `M i` such that the maps `φ = N / D` and `ψ = M / E` have `φ(p) = q` and `ψ(q) = p`, and such
that over each commutative `ℝ`-algebra `B` they are inverse bijections between the solutions `x` of `G` for which `D(x)` is a unit and the solutions
`y` of `H` for which `E(y)` is a unit. In the text `u` is the inverse of `D(x)`, and `w` is the inverse of `E(y)`. -/
def LocallyIsomorphic {σ κ τ l : Type} (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) (H : l → MvPolynomial τ ℝ) (q : τ → ℝ) : Prop :=
  ∃ (D : MvPolynomial σ ℝ) (N : τ → MvPolynomial σ ℝ) (E : MvPolynomial τ ℝ) (M : σ → MvPolynomial τ ℝ),
    aeval p D ≠ 0 ∧ aeval q E ≠ 0 ∧ (∀ j, aeval p (N j) = q j * aeval p D) ∧ (∀ i, aeval q (M i) = p i * aeval q E) ∧
    (∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : σ → B) (u : B), (∀ k, aeval x (G k) = 0) → aeval x D * u = 1 →
      (∀ k, aeval (fun j => aeval x (N j) * u) (H k) = 0) ∧
        ∃ w, aeval (fun j => aeval x (N j) * u) E * w = 1 ∧ ∀ i, aeval (fun j => aeval x (N j) * u) (M i) * w = x i) ∧
    ∀ (B : Type) [CommRing B] [Algebra ℝ B] (y : τ → B) (w : B), (∀ k, aeval y (H k) = 0) → aeval y E * w = 1 →
      (∀ k, aeval (fun i => aeval y (M i) * w) (G k) = 0) ∧
        ∃ u, aeval (fun i => aeval y (M i) * w) D * u = 1 ∧ ∀ j, aeval (fun i => aeval y (M i) * w) (N j) * u = y j

/-! ## The slack ideal of a `4`-polytope (Section 12) -/

/-- The names of the unknowns `X_{F,i}`: the pairs of a facet `F` and a vertex `i` that is not on `F`. -/
abbrev Nonincident {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Type := {p : Facet v × ι // p.2 ∉ p.1.1}

open Classical in
/-- The matrix with the entry `0` in the row `F` and the column `i` if the vertex `i` is on the facet `F`, and with the entry `X_{F,i}` if not. -/
noncomputable def slackMatrix {ι : Type} (v : ι → Fin 4 → ℝ) : Matrix (Facet v) ι (MvPolynomial (Nonincident v) ℂ) :=
  fun F i => if h : i ∈ F.1 then 0 else MvPolynomial.X ⟨(F, i), h⟩

/-- The slack ideal, as a set: the complex polynomials `h` for which the product of `h` and some monomial is in the ideal of the `6 × 6` minors of
`slackMatrix v`. It is an ideal (`slackIdeal_isIdeal` in `Solution.lean`). -/
def slackIdeal {ι : Type} (v : ι → Fin 4 → ℝ) : Set (MvPolynomial (Nonincident v) ℂ) :=
  {h | ∃ s : Nonincident v →₀ ℕ, MvPolynomial.monomial s (1 : ℂ) * h ∈
    Ideal.span {g | ∃ (r : Fin 6 → Facet v) (c : Fin 6 → ι), g = ((slackMatrix v).submatrix r c).det}}

/-! ## The theorems -/

/-- **Theorem 1.1.** Let `d ≥ 4`. For each `N ≥ 105 + (d - 4)` there is a projectively unique `d`-polytope with exactly `N` vertices, and all its vertices have rational coordinates.
Hence there are infinitely many combinatorial types of projectively unique `d`-polytopes. -/
def Theorem_1_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    (∀ N : ℕ, 105 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧ ∀ i k, ∃ q : ℚ, v i k = q) ∧
      InfinitelyManyTypes (d := d) fun v => ProjectivelyUnique v

/-- **Theorem 1.2.** Let `d ≥ 4` and `ε > 0`. For all sufficiently large `N` there are at least `N ^ ((4 - ε) N)` projectively unique
`d`-polytopes with exactly `N` vertices, no two of them combinatorially equivalent. -/
def Theorem_1_2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)

/-- **Remark 1.3 (a).** Let `d ≥ 4`. For each `N ≥ d + 15` there is a projectively unique `d`-polytope with exactly `N` vertices. -/
def Remark_1_3_a : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ N : ℕ, d + 15 ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v

/-- **Remark 1.3 (b).** Let `d ≥ 4` and `ε > 0`. For all sufficiently large `N` there are at least `N ^ ((d (⌊d/2⌋ - 1) - ε) N)` projectively
unique `d`-polytopes with exactly `N` vertices, no two of them combinatorially equivalent. -/
def Remark_1_3_b : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)

/-- **Theorem 1.4.** Let `K` be a real number field, that is, a subfield of `ℝ` of finite degree over `ℚ`. There are infinitely many
combinatorial types of projectively unique `4`-polytopes `P` such that, for each subfield `L` of `ℝ`, the polytope `P` has a realization
over `L` if and only if `K ⊆ L`. -/
def Theorem_1_4 : Prop :=
  ∀ K : Subfield ℝ, FiniteDimensional ℚ K →
    InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L

/-- **Theorem 1.5 (a).** For each `k ≥ 0` there is a projectively unique `4`-polytope that is not a pyramid and has
`f_03 + k < 4 (f_0 + f_3)`. For each real constant `C` (the paper has `C = 24`) the inequality `f_03 ≥ 4 (f_0 + f_3) - C` fails for infinitely
many types of projectively unique `4`-polytopes that are not pyramids. -/
def Theorem_1_5_a : Prop :=
  (∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
      f03 v + k < 4 * (f0 v + f3 v)) ∧
    ∀ C : ℝ, InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
      ¬ ((f03 v : ℝ) ≥ 4 * (f0 v + f3 v) - C)

/-- **Theorem 1.5 (b).** Let `P` be a `4`-polytope that is not a pyramid. If `P` is isolated over `ℂ`, then `f_03 ≥ 4 (f_0 + f_3) - 24`. -/
def Theorem_1_5_b : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ), IsPolytope v → ¬ IsPyramid v → IsolatedOverC v →
    (f03 v : ℝ) ≥ 4 * (f0 v + f3 v) - 24

/-- **Theorem 3.4.** Let `n ≥ 42` be prime to `5`, and let `T` be an allowed set of cells. Then `P_{n,T}` has exactly `8n + |T|` vertices and is
projectively unique: the points are the vertices of their convex hull, there are `8n + |T|` of them, and the polytope that they form is
projectively unique. -/
def Theorem_3_4 : Prop :=
  ∀ n : ℕ, 42 ≤ n → n.Coprime 5 → ∀ T : Finset (ZMod n × ZMod n), Allowed T →
    (convexHull ℝ (points T)).extremePoints ℝ = points T ∧ (points T).ncard = 8 * n + T.card ∧
      ∃ (ι : Type) (_ : Fintype ι) (p : ι → Fin 4 → ℝ), Set.range p = points T ∧ IsPolytope p ∧ ProjectivelyUnique p

/-- **Theorem 12.13 (a).** Let `g_1, …, g_r` be polynomials in `n` unknowns with rational coefficients, and let `c` be an isolated point of the set of
their real common zeros. For each `N` there is a projectively unique `4`-polytope with more than `N` vertices, not a pyramid, such that for each
choice of the forms, of the five vertices and of the tree the normalized system at `p` is locally isomorphic to the system `g_1 = … = g_r = 0` at
`c`. The statement says also that there is such a choice of the five vertices and of the tree, for each choice of the forms. -/
def Theorem_12_13_a : Prop :=
  ∀ (n r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ), IsIsolatedZero g c → ∀ N : ℕ,
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), N < Fintype.card ι ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
      (∀ a, AreFormVectors v a → ∃ b T, IsNormalization v a b T) ∧
      ∀ a b T, IsNormalization v a b T →
        LocallyIsomorphic (normalizedSystem v a b T) (basePoint v a) (fun j => MvPolynomial.map (algebraMap ℚ ℝ) (g j)) c

/-- **Theorem 12.13 (b).** Let `P` be a projectively unique `4`-polytope that is not a pyramid. Each normalized system of `P` at `p` is locally
isomorphic to a system of polynomials with rational coefficients at an isolated point of its set of real zeros. The statement says also that there
is a normalized system, for each choice of the forms. -/
def Theorem_12_13_b : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ), IsPolytope v → ProjectivelyUnique v → ¬ IsPyramid v →
    (∀ a, AreFormVectors v a → ∃ b T, IsNormalization v a b T) ∧
    ∀ a b T, IsNormalization v a b T →
      ∃ (n r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ), IsIsolatedZero g c ∧
        LocallyIsomorphic (normalizedSystem v a b T) (basePoint v a) (fun j => MvPolynomial.map (algebraMap ℚ ℝ) (g j)) c

/-- **Proposition 12.25.** For all integers `m ≥ 2` and `N ≥ 1` there are a projectively unique `4`-polytope `P` with rational vertices and more than
`N` vertices, and a polynomial `h` in the unknowns `X_{F,i}`, such that `h^m` is in the slack ideal of `P` and `h^(m-1)` is not. In particular, there
are infinitely many types of projectively unique `4`-polytopes whose slack ideal is not radical: some power of a polynomial `h` is in it, and `h` is not. -/
def Proposition_12_25 : Prop :=
  (∀ m : ℕ, 2 ≤ m → ∀ N : ℕ, 1 ≤ N → ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), N < Fintype.card ι ∧ IsPolytope v ∧ ProjectivelyUnique v ∧
      (∀ i k, ∃ q : ℚ, v i k = q) ∧ ∃ h : MvPolynomial (Nonincident v) ℂ, h ^ m ∈ slackIdeal v ∧ h ^ (m - 1) ∉ slackIdeal v) ∧
    InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧
      ∃ (h : MvPolynomial (Nonincident v) ℂ) (k : ℕ), h ^ k ∈ slackIdeal v ∧ h ∉ slackIdeal v

/-- **Theorem 1.1 of version 1 of the paper.** Let `d ≥ 4`. For each `N ≥ 384 + (d - 4)` there is a projectively unique `d`-polytope with exactly `N` vertices.
Hence there are infinitely many combinatorial types of projectively unique `d`-polytopes. Theorem 1.1 of the present version implies it. -/
def Theorem_1_1_version_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    (∀ N : ℕ, 384 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v) ∧
      InfinitelyManyTypes (d := d) fun v => ProjectivelyUnique v

end UniquePolytopes.Challenge
