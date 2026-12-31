# Specification audit: the definitions

This file compares each definition of `Challenge.lean`, and the definitions of the normalized system and of slack ideals, with the definition in the
literature. It is a reading of definitions. It does not check proofs; Lean does that. The test examples are stated here and are not run in Lean.
`CORRESPONDENCE.md` compares the theorems with the printed text.

## 1. Result

| No. | Definition | Lean name | Compared with | Mark |
|---|---|---|---|---|
| 1 | polytope | `IsPolytope` | textbook | SAME WITH A CONVENTION (list of vertices; the definition allows an infinite list, and no theorem uses one) |
| 2 | face | `IsFace` | textbook | SAME (the empty face and the whole polytope are faces) |
| 3 | isomorphism of face lattices, combinatorial type | `IsCombIso`, `CombEquiv` | textbook | SAME |
| 4 | projective equivalence | `IsProjIso` | Richter-Gebert, Definition 2.3.3 | SAME (reflections are allowed) |
| 5a | projectively unique, with labels | `ProjectivelyUnique` | Adiprasito and Ziegler, Definition 2.0.1 and Section 5.1; Section 2 of the paper | SAME WITH A CONVENTION (labels) |
| 5b | the same Lean definition | `ProjectivelyUnique` | the form without labels, for example Gouveia, Macchia, Thomas and Wiebe, Section 4 | DIFFERS: the Lean form is stronger |
| 6 | realization over a field | `HasRealizationOver` | the paper, before Theorem 1.4 | SAME |
| 7 | infinitely many types | `InfinitelyManyTypes` | textbook | SAME |
| 8 | facet, flag numbers, pyramid | `Facet`, `f0`, `f3`, `f03`, `IsPyramid` | textbook | SAME |
| 9 | isolated over the complex numbers | `IsolatedOverC` and its parts | the paper, Definition 12.1 | SAME (a notion of the paper, not a textbook notion) |
| 10 | the polytopes `P_{n,T}` | `points`, `caps`, `Allowed` | the paper, Section 3 and Table 3.2 | SAME for `n ≥ 42`, the range of the theorem |
| 11 | normalized system, dimension at a point | `normalizedSystem`, `IsNormalization`, `sys`, `IsNorm`, `LocDim` | the paper, Section 12 | SAME WITH A CONVENTION (dimension of a local ring) |
| 12 | slack ideal (three Lean definitions), toric ideal | `PL.F2.slackIdeal`, `PT4.Slk.slackIdeal`, `slackIdeal`, `IsToric` | Gouveia, Macchia, Thomas and Wiebe, Sections 2 and 3 | SAME |

This reading found no hidden hypothesis that makes a printed theorem weaker than its words. Section 5 needs care.

## 2. How to read the Lean text

- `v : ι → Fin d → ℝ` is a list of points of `ℝ^d`. The set `ι` holds the labels, and `v i k` is coordinate `k` of point `i`.
- `σ : ι ≃ κ` is a bijection between two sets of labels. `Fintype` and `Finite` say that a set is finite. `Prop` means "a statement".

The definitions 1 to 10 are quoted from `Challenge.lean`, which imports Mathlib only. That file has the notions of definitions 11 and 12 too, for Theorem 12.13 and Proposition 12.25; the dimension at a point and toric ideals are not in it. `Library/` has its own copies, and `Solution.lean` proves the theorems for
the definitions of `Challenge.lean`.

## 3. Polytope, face, combinatorial type (definitions 1, 2, 3)

### 3.1 Polytope

```lean
def IsPolytope {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

**In words.** The points of the list span `ℝ^d` as an affine space, and no point is in the convex hull of the others. So the list is exactly the list of the
vertices of a `d`-dimensional polytope in `ℝ^d`, and each vertex is listed once.

**Textbook.** A `d`-polytope is the convex hull of finitely many points, of dimension `d`. It is given by its vertices. The two notions agree for finite lists.

**Conventions.**
- The polytope is a list, not a set. Two lists with a different order are two objects.
- The polytope has full dimension in its space. A square in `ℝ^3` is not a 3-polytope and must be given in `ℝ^2`.
- For `d = 0` the only polytope is one point. The empty list is not a polytope.
- **Finiteness is not in the definition.** All points `(t, t^2)` with `t = 0, 1, 2, ...` satisfy it, but they are not the vertices of a polytope. Each theorem of
  `Challenge.lean` adds finiteness: the labels are `Fin N`, or the statement contains `Fintype`.

**Mark: SAME WITH A CONVENTION.**

**Test.** True for the four corners of a square in `ℝ^2`. False if the centre of the square is added. False for the four corners of a square that lies in a plane
of `ℝ^3`.

### 3.2 Face

```lean
def IsFace {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}
```

**In words.** A set `Z` of labels is a face if some affine function is `≥ 0` at all vertices and is `0` exactly at the vertices in `Z`.

**Textbook.** A face is the set where a valid linear inequality is an equality. This is the same definition, written with the vertices of the face. The function `0`
gives the whole polytope, and the function `1` gives the empty face. Both are faces in the usual face lattice.

**Mark: SAME.**

**Test.** For a square with the corners 1, 2, 3, 4 in cyclic order the faces are the empty set, the four corners, the four sides {1,2}, {2,3}, {3,4}, {4,1}, and
{1,2,3,4}. The diagonal {1,3} is not a face.

### 3.3 Combinatorial type

```lean
def IsCombIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∀ Z : Set ι, IsFace v Z ↔ IsFace w (σ '' Z)

def CombEquiv {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) : Prop :=
  ∃ σ : ι ≃ κ, IsCombIso v w σ
```

**In words.** A bijection of the vertices is an isomorphism if it takes faces to faces and non-faces to non-faces. Two polytopes have the same type if there is such a
bijection.

**Textbook.** Two polytopes have the same combinatorial type if their face lattices are isomorphic. Each face is determined by its vertices, and an isomorphism of the
lattices takes vertices to vertices. So it is the same as a bijection of the vertices of this kind.

**Convention.** Both polytopes have the same dimension `d`. Nothing is lost, because polytopes with isomorphic face lattices have equal dimension.

**In Lean.** `combEquiv_iff` in `UsualForms.lean`: `CombEquiv v w` holds if and only if the ordered sets of the exposed faces of the two convex hulls are isomorphic.

**Mark: SAME.**

**Test.** True for a square and any convex quadrilateral, with the corners matched in cyclic order. False for the bijection that keeps 1 and 2 and exchanges 3 and 4:
the side {2,3} goes to the diagonal {2,4}. There is no such bijection between a square and a pentagon.

## 4. Projective equivalence (definition 4)

```lean
def IsProjIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : ι → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))
```

**In words.** Write the point `x` of `ℝ^d` as the vector `(1, x)` of `ℝ^(d+1)`. An invertible linear map `g` takes the vector of each vertex `v i` to a **positive** multiple
of the vector of the vertex `w (σ i)`.

**Textbook.** Richter-Gebert, Definition 2.3.3: two polytopes are projectively equivalent if the cones over them are linearly equivalent. This is the same. A
projective map `x ↦ (Ax + b)/(c·x + e)` that is defined on the whole polytope has a denominator without a zero there. So the denominator has one sign on the polytope, and
after a change of the sign of the matrix it is positive.

**In Lean.** `projIso_iff` in `UsualForms.lean`: `IsProjIso v w σ` holds if and only if the projective map of some linear bijection of `ℝ^(d+1)` is defined at all points of the convex hull of `v`, takes it onto the convex hull of `w`, and takes each `v i` to `w (σ i)`.

**Conventions.** Reflections are allowed. The condition "positive" is necessary. It says that the hyperplane that goes to infinity does not meet the polytope.

**Mark: SAME.**

**Test.** True for the square (0,0), (1,0), (1,1), (0,1) and the points (0,0), (1,0), (1/2,1/2), (0,1/2) in this order: use `x ↦ x/(1+x_2)`; the positive factors are
1, 1, 2, 2. The map `x ↦ x/(1-2x_2)` takes the same square to (0,0), (1,0), (-1,-1), (0,-1), with the factors 1, 1, -1, -1. This matching is false in the Lean sense, and it
does not keep the sides.

## 5. Projectively unique (definition 5): the point that needs care

```lean
def ProjectivelyUnique {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), IsPolytope w → ∀ σ : ι ≃ κ, IsCombIso v w σ → IsProjIso v w σ
```

**In words.** Take any polytope `w` and **any** isomorphism `σ` from the face lattice of `v` to that of `w`. Then a projective map takes each vertex `v i` to the vertex
`w (σ i)`. So each isomorphism comes from a projective map.

**Two forms in the literature.**
- *With labels.* Adiprasito and Ziegler, Section 5.1: the projective transformations act transitively on the realization space, and its points are polytopes with labelled
  vertices (Definition 2.0.1). They work on the sphere. This is the Lean form.
- *Without labels.* Gouveia, Macchia, Thomas and Wiebe, Section 4: each polytope that is combinatorially equivalent to `P` is projectively equivalent to `P`. Here **some**
  projective map is enough, and it can match the vertices in another way.

**The Lean form is the stronger one.** It implies the form without labels (`UniquePolytopes.Text.labelled_implies_unlabelled` in `Remarks/LabelledForm.lean`). The converse
is not claimed, and nothing here uses it.

**Effect on the paper.**
- The theorems that say "there is a projectively unique polytope" are proved in the stronger form. So they are true in both forms.
- The numbers of types in Theorem 1.2 and Remark 1.3 (b) are lower bounds. So they also hold in both forms.
- Theorem 1.5 (b) does not use the notion.
- Lemma 2.1, Proposition 12.8 (a) and Proposition 12.9 (a) have "projectively unique" as a hypothesis. There the Lean form covers the definition with labels only, and this is the
  definition of the paper.

**Special values.**
- `v` itself is not asked to be a polytope. Each theorem says `IsPolytope v ∧ ProjectivelyUnique v`, or it has both as hypotheses.
- If the list `v` is infinite, the statement is true for no reason: no finite set `κ` has a bijection with `ι`. In all theorems the list is finite.
- `w` lies in the same `ℝ^d`. Nothing is lost, see 3.3. For the form without labels this is a theorem: `PU8.Lib.bridge_unique` (`Library/DimEight/Main.lean`) says that the convex hull of `v` is projectively unique among the convex hulls of finite sets in all spaces of finite dimension.

**Marks: SAME WITH A CONVENTION** against Adiprasito and Ziegler and against the paper. **DIFFERS** (stronger) against the form without labels.

**Test.** True for a triangle and for a square. False for a regular pentagon: its cross ratios can change. For a square each of the 8 symmetries of the face lattice must
come from a projective map, and it does.

## 6. Realizations over a field (definition 6)

```lean
def HasRealizationOver {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (L : Subfield ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin d → ℝ), IsPolytope w ∧ CombEquiv v w ∧ ∀ i j, w i j ∈ L
```

**In words.** Some polytope of the type of `v` has all coordinates in the subfield `L` of `ℝ`.

**Convention.** `L` is a subfield of `ℝ`. So "each number field" in Theorem 1.4 means a number field inside `ℝ`, and the paper says so.

**Mark: SAME.**

**Test.** The regular pentagon has a realization over `ℚ` in this sense, because there is a convex pentagon with rational corners.

## 7. Infinitely many types (definition 7)

```lean
def InfinitelyManyTypes {d : ℕ} (P : ∀ {ι : Type}, (ι → Fin d → ℝ) → Prop) : Prop :=
  ∃ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin d → ℝ),
    (∀ t, IsPolytope (v t) ∧ P (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)
```

**In words.** There is a sequence of finite lists that are polytopes with the property `P`, and no two of them have the same type. This is the same as "the set of these types is
infinite".

**Mark: SAME.**

**Test.** True for `d = 2` and no further property: the polygons with `t + 3` corners. False for `d = 1`, where the segment is the only type.

## 8. Facets, flag numbers, pyramids (definition 8)

```lean
def Facet {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Type :=
  {Z : Set ι // IsFace v Z ∧ Module.finrank ℝ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' Z)) = d}

noncomputable def f0 {ι : Type} (_ : ι → Fin 4 → ℝ) : ℕ := Nat.card ι

noncomputable def f3 {ι : Type} (v : ι → Fin 4 → ℝ) : ℕ := Nat.card (Facet v)

noncomputable def f03 {ι : Type} (v : ι → Fin 4 → ℝ) : ℕ := Nat.card {p : Facet v × ι // p.2 ∈ p.1.1}

def IsPyramid {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop := ∃ (F : Facet v) (i : ι), F.1 = {j | j ≠ i}
```

**In words.** A facet is a face whose vertices span an affine space of dimension `d - 1`. In `ℝ^(d+1)` the vectors `(1, v i)` then span a space of dimension `d`. `f0`, `f3` and `f03`
count the vertices, the facets, and the pairs of a facet and a vertex on it, for a polytope in `ℝ^4`. A pyramid has a facet that contains all vertices except one.

**Textbook.** All of these agree. `Library/` uses "maximal proper face" for a facet, and Lean proves that both notions agree for polytopes (`PT4Fin.isFacet_iff`, and
`isPyramid_iff` in `Solution.lean`).

**Special value.** `Nat.card` gives 0 for an infinite set. All sets here are finite, because the theorems have finite lists.

**Mark: SAME.**

**Test.** For the simplex in `ℝ^4`: `f0 = 5`, `f3 = 5`, `f03 = 20`, and it is a pyramid. For the free sum of two triangles: `f0 = 6`, `f3 = 9`, `f03 = 36`, and it is not a pyramid.

## 9. Isolated over the complex numbers (definition 9)

```lean
def vertexVector {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (i : ι) : Fin (d + 1) → ℂ := Fin.cons 1 fun k => (v i k : ℂ)

def formVector {d : ℕ} (b : ℝ) (a : Fin d → ℝ) : Fin (d + 1) → ℂ := Fin.cons (b : ℂ) fun k => (a k : ℂ)

def AreFacetForms {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : Facet v → ℝ) (a : Facet v → Fin d → ℝ) : Prop :=
  ∀ F i, 0 ≤ b F + ∑ k, a F k * v i k ∧ (b F + ∑ k, a F k * v i k = 0 ↔ i ∈ F.1)

def coordinates {ι Φ : Type} {r : ℕ} (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) : (ι ⊕ Φ) × Fin r → ℂ := fun s => Sum.elim x a s.1 s.2

def SystemEquiv {ι Φ : Type} {r : ℕ} (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) (x' : ι → Fin r → ℂ) (a' : Φ → Fin r → ℂ) : Prop :=
  ∃ (g : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ)) (c : ι → ℂ) (d : Φ → ℂ), (∀ i, c i ≠ 0 ∧ x' i = c i • g (x i)) ∧
    ∀ F, d F ≠ 0 ∧ ∀ y, a' F ⬝ᵥ g y = d F * (a F ⬝ᵥ y)

def IsolatedOverC {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∃ (b : Facet v → ℝ) (a : Facet v → Fin d → ℝ), AreFacetForms v b a ∧ ∃ h : MvPolynomial ((ι ⊕ Facet v) × Fin (d + 1)) ℂ,
    MvPolynomial.eval (coordinates (vertexVector v) fun F => formVector (b F) (a F)) h ≠ 0 ∧
      ∀ (x' : ι → Fin (d + 1) → ℂ) (a' : Facet v → Fin (d + 1) → ℂ), (∀ F i, i ∈ F.1 → a' F ⬝ᵥ x' i = 0) →
        MvPolynomial.eval (coordinates x' a') h ≠ 0 → SystemEquiv (vertexVector v) (fun F => formVector (b F) (a F)) x' a'
```

**In words.** Take the vectors `(1, v i)` of the vertices and one linear form for each facet. A complex system has a complex vector for each vertex and a complex form for each facet,
and a form is `0` at the vector if the vertex is on the facet. The polytope is isolated if a polynomial `h` exists that is not `0` at the polytope, such that each complex system with
`h` not `0` is the system of the polytope, up to a complex linear bijection and factors that are not `0`.

**The paper, Definition 12.1.** Same. In Lean the facet forms are chosen under "there are". The choice has no effect: the form of a facet is unique up to a positive factor, and `h`
can be changed by the same factors.

**What it does not say.** The system need only have the zeros of the polytope. It can have more zeros, but then `h` can exclude it. The condition is on the polytope and not on its
type. The paper says this.

**Mark: SAME.** It is a notion of the paper. It is not in a textbook.

**Test.** The paper gives the example: each simplicial 4-polytope with six vertices is isolated. For the free sum of two triangles Theorem 1.5 (b) reads `36 ≥ 4·(6 + 9) - 24 = 36`.

## 10. The polytopes P_{n,T} (definition 10)

```lean
noncomputable def theta (n : ℕ) : ℝ := 2 * Real.pi / n

noncomputable def angle {n : ℕ} (t : ZMod n) : ℝ := (t.val : ℝ) * theta n

noncomputable def a {n : ℕ} (t : ZMod n) : Fin 2 → ℝ := ![Real.cos (angle t), Real.sin (angle t)]

noncomputable def vertex {n : ℕ} (t : ZMod n) : Fin 2 → ℝ :=
  ![Real.cos (angle t + theta n / 2) / Real.cos (theta n / 2), Real.sin (angle t + theta n / 2) / Real.cos (theta n / 2)]

def pair (y z : Fin 2 → ℝ) : Fin 4 → ℝ := ![y 0, y 1, z 0, z 1]

noncomputable def c (n : ℕ) : ℝ := Real.cos (theta n)

noncomputable def capD {n : ℕ} (i j : ZMod n) : Fin 4 → ℝ := (1 / (1 + 2 * c n)) • pair (vertex i) ((2 : ℝ) • a j)

noncomputable def capD' {n : ℕ} (i j : ZMod n) : Fin 4 → ℝ := (1 / (1 + 2 * c n)) • pair ((2 : ℝ) • a i) (vertex j)

noncomputable def capX {n : ℕ} (i j : ZMod n) : Fin 4 → ℝ := (1 / (2 * c n * (1 + c n))) • pair (a i) ((1 + 2 * c n) • a j)

noncomputable def capX' {n : ℕ} (i j : ZMod n) : Fin 4 → ℝ := (1 / (2 * c n * (1 + c n))) • pair ((1 + 2 * c n) • a i) (a j)

noncomputable def capO {n : ℕ} (i j : ZMod n) : Fin 4 → ℝ := (1 / (1 + c n)) • pair (a i) (a j)

def caps {n : ℕ} (T : Finset (ZMod n × ZMod n)) : Set (Fin 4 → ℝ) :=
  {w | ∃ i j : ZMod n, (i - 5 * j = 0 ∧ w = capX i j) ∨ (i - 5 * j = 8 ∧ w = capX' i j) ∨
    ((i - 5 * j = 19 ∨ i - 5 * j = 22) ∧ w = capD i j) ∨ ((i - 5 * j = 16 ∨ i - 5 * j = 31) ∧ w = capD' i j) ∨
    ((i, j) ∈ T ∧ w = capO i j)}

def points {n : ℕ} (T : Finset (ZMod n × ZMod n)) : Set (Fin 4 → ℝ) :=
  {x | (∃ t : ZMod n, x = pair (vertex t) 0) ∨ (∃ r : ZMod n, x = pair 0 (vertex r)) ∨ x ∈ caps T}

def Allowed {n : ℕ} (T : Finset (ZMod n × ZMod n)) : Prop :=
  ∀ s ∈ T, ∃ r : ℕ, Odd r ∧ 37 ≤ r ∧ r + 11 ≤ n ∧ s.1 - 5 * s.2 = (r : ZMod n)
```

**Compared with Section 3 of the paper.** The five formulas for the caps, the residues 0, 8, 19 and 22, 16 and 31 of Table 3.2, and the condition on `T` (odd residues from 37 to `n - 11`)
agree. The point `v_t` is given by its angle and length. The two equations that define it in the paper are proved in Lean for `n ≥ 7` (`vertex_spec` in `Solution.lean`).

**Special values.** In Lean a division by 0 gives 0. For `n = 0`, `n = 3` (where `1 + 2 cos θ = 0`) and `n = 4` (where `cos θ = 0`) some formulas have no geometric meaning. The theorem has
`n ≥ 42`, so these cases do not occur. `ZMod n` is used for the indices, and the angle uses the residue from 0 to `n - 1`. A full turn has no effect on sine and cosine.

**Mark: SAME** for `n ≥ 42`.

**Test.** For `n = 42` only the empty set `T` is allowed, because `37 > 31`. For `n = 48` the only allowed residue is 37. So `T = {(37, 0)}` is allowed, and the polytope has
`8·48 + 1 = 385` vertices.

## 11. The normalized system and the dimension at a point (definition 11)

```lean
abbrev Vars (v : ι → Fin d → ℝ) : Type := (ι ⊕ Fct v) × Fin (d + 1)

noncomputable def base (v : ι → Fin d → ℝ) (b : Fct v → ℝ) (a : Fct v → Fin d → ℝ) : Vars v → ℝ :=
  fun s => Sum.elim (fun i => (Fin.cons 1 (v i) : Fin (d + 1) → ℝ)) (fun F => Fin.cons (b F) (a F)) s.1 s.2

noncomputable def sys (v : ι → Fin d → ℝ) (b : Fct v → ℝ) (a : Fct v → Fin d → ℝ) (B : Fin (d + 1) → ι) (T : SimpleGraph (ι ⊕ Fct v)) :
    Eqs v T → MvPolynomial (Vars v) ℂ :=
  Sum.elim (fun p => val p.1.1 p.1.2) (Sum.elim (fun q => X (.inl (B q.1), q.2) - C (cx v (B q.1) q.2))
    (fun e => edgePoly (cx v) (fun F => cf (b F) (a F)) (Quot.out e.1).1 (Quot.out e.1).2))

structure IsNorm (v : ι → Fin d → ℝ) (B : Fin (d + 1) → ι) (T : SimpleGraph (ι ⊕ Fct v)) : Prop where
  indep : LinearIndependent ℝ (hom v ∘ B)
  tree : T.IsTree
  edge : ∀ u w, T.Adj u w → ∃ i F, ((u = .inl i ∧ w = .inr F) ∨ (w = .inl i ∧ u = .inr F)) ∧ i ∉ F.1

noncomputable def LocDim {σ : Type} (I : Ideal (MvPolynomial σ ℂ)) (p : σ → ℂ) : WithBot ℕ∞ :=
  ringKrullDim (Localization.AtPrime (vanishingIdeal ℂ {p} : Ideal (MvPolynomial σ ℂ)) ⧸
    I.map (algebraMap (MvPolynomial σ ℂ) (Localization.AtPrime (vanishingIdeal ℂ {p} : Ideal (MvPolynomial σ ℂ)))))
```

**In words.** `Vars v` names the unknowns: `d + 1` coordinates for each vertex and for each facet. `sys` has one polynomial for each equation of the paper: the form of a facet is `0` at the
vector of each vertex on it; the vectors of the `d + 1` chosen vertices `B` are the given ones; on each edge of the tree `T` the form has the given value at the vector. `IsNorm` says that the
chosen vertex vectors are independent and that `T` is a spanning tree of the graph of the pairs of a vertex and a facet that does not contain it. `base` is the point of the polytope.
`LocDim I p` is the Krull dimension of the local ring at `p` of the closed subscheme of the ideal `I`.

**The definitions of `Challenge.lean`.** `normalizedSystem`, `IsNormalization` and `basePoint` are for Theorem 12.13. They have the same unknowns and the same equations, with real coefficients, and the form of a facet is one vector `a F` of length `d + 1`. `IsNormalization` contains the choice of the forms, and there the chosen vectors are
linearly independent, and `T` is a tree that contains all vertices and all facets and has only edges of the graph `nonincidenceGraph`. `LocallyIsomorphic` and `IsIsolatedZero` are the notions of the paper before Theorem 12.13: the algebras `B` are commutative `ℝ`-algebras in the lowest universe of Lean, and one denominator `D` (or `E`) serves for all quotients, which is no restriction, because one can take a power of `D` in its place.

**The paper, Section 12.** The equations are the same for `d = 4`. The paper uses the largest dimension of a component of the solution set through `p`. For a point `p` of the solution set the two
numbers agree by standard commutative algebra. This fact is not proved in Lean.

**Special value.** If `p` is not a solution, the local ring is the zero ring and its dimension is `⊥`. The theorems say that `p` is a solution.

**Mark: SAME WITH A CONVENTION.**

**Test.** In the plane, for the ideal of the polynomial `x y` the number `LocDim` is 1 at the origin. For the ideal of `x` and `y` it is 0 at the origin.

## 12. Slack ideals and toric ideals (definition 12)

```lean
abbrev NI (v : ι → Fin d → ℝ) : Type := {p : Fct v × ι // p.2 ∉ p.1.1}

noncomputable def symSlack (v : ι → Fin d → ℝ) : Matrix (Fct v) ι (MvPolynomial (NI v) ℂ) := fun F i => if h : i ∉ F.1 then X ⟨(F, i), h⟩ else 0

noncomputable def minorIdeal (v : ι → Fin d → ℝ) : Ideal (MvPolynomial (NI v) ℂ) :=
  Ideal.span {f | ∃ (r : Fin (d + 2) → Fct v) (c : Fin (d + 2) → ι), f = ((symSlack v).submatrix r c).det}

def IsToric {σ : Type} (I : Ideal (MvPolynomial σ ℂ)) : Prop :=
  ∃ (n : ℕ) (A : σ → Fin n → ℤ), I = RingHom.ker (aeval fun j => (AddMonoidAlgebra.single (A j) 1 : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    MvPolynomial σ ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ))
```

`slackIdeal v` is the ideal of all polynomials `f` for which `(∏ p, X p) ^ k * f` is in `minorIdeal v` for some `k`. Its Lean text also holds the proofs that this set is an ideal; see
`Library/ComplexSolutions/SlackIdeal.lean`.

**The second definition.** The definition above is `PL.F2.slackIdeal`, for Proposition 12.9. Proposition 12.25 uses `PT4.Slk.slackIdeal` (`Remarks/SlackNotRadical.lean`), for each commutative ring `K` and with the facets as maximal proper faces. Its elements are the polynomials `h` for which some
monomial times `h` is in the ideal of the minors:

```lean
noncomputable def slackIdeal (K : Type*) [CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Ideal (MvPolynomial (Pr v) K) where
  carrier := {h | ∃ s : Pr v →₀ ℕ, monomial s (1 : K) * h ∈ minorIdeal K v}
```

`UsualForms.lean` proves that this is the same notion: `slack_iff_pow` (the saturation by the product of all unknowns, for each `K`) and `slack_agree` (the two definitions give the same ideal over `ℂ`, up to the names of the facets).

**The definition of `Challenge.lean`.** `slackIdeal` is the second definition for `K = ℂ` and `d = 4`, with the facets as faces of dimension 3. It is a set there, because that file contains no proof; `slackIdeal_isIdeal` in `Solution.lean` shows that it is an ideal.

**In words.** There is one unknown for each pair of a facet and a vertex that is not on it. The matrix has these unknowns at their places and `0` at the other places. The slack ideal is the
saturation of the ideal of the `(d+2)`-minors by the product of the unknowns, over `ℂ`. A toric ideal is the kernel of a homomorphism that takes each unknown to a Laurent monomial.

**Literature.** Gouveia, Macchia, Thomas and Wiebe, Section 2, equation (2), and Section 3. They have the vertices as rows and the facets as columns. The minors of a matrix and of its transpose are the
same.

**Mark: SAME.**

**Test.** For a triangle the matrix is a `3 × 3` matrix, and it has no `4 × 4` minor without a repeated row. So the slack ideal is `0`. It is toric: take three different unknowns as the monomials.

## 13. Sources and limits

**Published definitions, read at the source.**
- J. Richter-Gebert, *Realization Spaces of Polytopes*, Lecture Notes in Mathematics 1643, 1996: Definitions 2.3.1 and 2.3.3.
- K. A. Adiprasito and G. M. Ziegler, *Many projectively unique polytopes*, arXiv 1212.5812: Definition 2.0.1 and Section 5.1.
- J. Gouveia, A. Macchia, R. R. Thomas and A. Wiebe, *Projectively unique polytopes and toric slack ideals*, arXiv 1808.01692: Sections 2 to 4.

"Textbook" means the standard definition from general knowledge. No book page was opened for these.

**Not covered.** Whether the theorems are proved: that is the work of `check.sh`. The definitions of the grids and caps of Sections 8 to 12 of the paper: `CORRESPONDENCE.md` describes
them.
