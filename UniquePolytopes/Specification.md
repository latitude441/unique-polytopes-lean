# Specification: the definitions and the main theorems

Paper: "Projectively unique polytopes in every dimension at least four: their number and their fields of realization". This page was made for the release `unique-polytopes-v2.5` and has the numbers of a longer version of the paper, which is not published.

Section 1 has the 14 notions that the main theorems use, Section 2 has the statements, and Section 3 has the axioms. If these definitions and statements are right, then the proofs need no reading: Lean checks them. Each Lean block is copied from the named file by a script; comments and section headers are left out. `v : ι → Fin d → ℝ` is a list of points of `ℝ^d` with the names `ι`. Items 1 to 10 are in the namespace `UniquePolytopes.Challenge`, and their file imports Mathlib only. The library uses the same definitions under other names; `UniquePolytopes/DefinitionsAgree.lean` proves this by `rfl` for items 1 to 5, 10 and the flag numbers, and `isPyramid_iff` in `UniquePolytopes/Solution.lean` proves it for the pyramid of a polytope. Items 11 to 14 are quoted from the files that prove the theorems; `Challenge.lean` has them too, for the facets of item 8, and `facet_eq` in `Solution.lean` shows that the facets are the same. `UniquePolytopes/UsualForms.lean` proves that items 3, 4 and 12 are the usual notions for convex hulls and ideals.

## 1. The basic notions

**1. Polytope.** A `d`-polytope is the list of its vertices: the points span `ℝ^d` affinely and no point is in the convex hull of the others. Print: a polytope is a convex hull; the list has each vertex once. Finiteness is not in this line; each theorem adds it (`Fin N` or `Fintype`). Source: `UniquePolytopes/Challenge.lean`, line 57

```lean
def IsPolytope {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

**2. Face.** A set of vertex names is a face if an affine function is `≥ 0` at all vertices and is `0` exactly there. Print: the usual face; the empty face and the whole polytope are included. Source: `UniquePolytopes/Challenge.lean`, line 62

```lean
def IsFace {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}
```

**3. Isomorphism of face lattices, combinatorial type.** A bijection of the vertices is an isomorphism if it carries faces to faces in both directions; two polytopes have the same type if one exists. Print (Section 2): the face lattices are isomorphic. Source: `UniquePolytopes/Challenge.lean`, lines 66, 70

```lean
def IsCombIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∀ Z : Set ι, IsFace v Z ↔ IsFace w (σ '' Z)
def CombEquiv {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) : Prop :=
  ∃ σ : ι ≃ κ, IsCombIso v w σ
```

**4. Projective map.** A linear bijection of `ℝ^(d+1)` carries each `(1, v_i)` to a positive multiple of `(1, w_σ(i))`. Print (Section 2): a map induced by a linear bijection of `ℝ^(d+1)` and defined at all points of `P`. Source: `UniquePolytopes/Challenge.lean`, line 75

```lean
def IsProjIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : ι → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))
```

**5. Projectively unique.** Every isomorphism from the face lattice of `v` to that of a polytope `w` is induced by a projective map. Print (Section 2): the same, the labelled form. Source: `UniquePolytopes/Challenge.lean`, line 80

```lean
def ProjectivelyUnique {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), IsPolytope w → ∀ σ : ι ≃ κ, IsCombIso v w σ → IsProjIso v w σ
```

**6. Realization over a field.** Some polytope of the same type has all vertex coordinates in the subfield `L` of `ℝ`. Print (before Theorem 1.4): the same. The least field `K` is given by "`HasRealizationOver v L ↔ K ≤ L` for each `L`". Source: `UniquePolytopes/Challenge.lean`, line 84

```lean
def HasRealizationOver {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (L : Subfield ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin d → ℝ), IsPolytope w ∧ CombEquiv v w ∧ ∀ i j, w i j ∈ L
```

**7. Infinitely many types.** There is a sequence of finite polytopes with the property, no two of the same type. Print: infinitely many combinatorial types. Source: `UniquePolytopes/Challenge.lean`, line 89

```lean
def InfinitelyManyTypes {d : ℕ} (P : ∀ {ι : Type}, (ι → Fin d → ℝ) → Prop) : Prop :=
  ∃ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin d → ℝ),
    (∀ t, IsPolytope (v t) ∧ P (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)
```

**8. Facets and flag numbers.** A facet is a face of dimension `d - 1`; `f0`, `f3`, `f03` count vertices, facets, and pairs of a facet and a vertex on it. Print (before Theorem 1.5): the same. Source: `UniquePolytopes/Challenge.lean`, lines 97, 101, 104, 107

```lean
def Facet {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Type :=
  {Z : Set ι // IsFace v Z ∧ Module.finrank ℝ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' Z)) = d}
noncomputable def f0 {ι : Type} (_ : ι → Fin 4 → ℝ) : ℕ := Nat.card ι
noncomputable def f3 {ι : Type} (v : ι → Fin 4 → ℝ) : ℕ := Nat.card (Facet v)
noncomputable def f03 {ι : Type} (v : ι → Fin 4 → ℝ) : ℕ := Nat.card {p : Facet v × ι // p.2 ∈ p.1.1}
```

**9. Pyramid.** Some facet contains all vertices except one. Print: the usual pyramid. Source: `UniquePolytopes/Challenge.lean`, line 110

```lean
def IsPyramid {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop := ∃ (F : Facet v) (i : ι), F.1 = {j | j ≠ i}
```

**10. Isolated over ℂ.** A polynomial `h` is not `0` at the vertices and facet forms of `v`, and each complex system with the incidences of `v` and `h ≠ 0` is that of `v` up to a linear bijection and nonzero factors. Print: Definition 12.1. Lean takes one choice of the facet forms; the choice has no effect (`definition_12_1` in `UniquePolytopes/Remarks/Definitions.lean`). Source: `UniquePolytopes/Challenge.lean`, lines 115, 118, 121, 125, 129, 135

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

**11. Slack matrix.** One unknown for each facet and each vertex not on it, and `0` at the incident pairs. `PT4Fin.IsFacet` is "maximal proper face", which is the facet of item 8 for a polytope (`PT4Fin.isFacet_iff`). Print (Section 12, "Slack ideals"): the same matrix. Source: `UniquePolytopes/Remarks/SlackNotRadical.lean`, lines 51, 54, 59

```lean
abbrev Fct {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {Z : Set V // PT4Fin.IsFacet v Z}
abbrev Pr {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {p : Fct v × V // p.2 ∉ p.1.1}
noncomputable def slackMatrix (K : Type*) [CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Matrix (Fct v) V (MvPolynomial (Pr v) K) :=
  fun F i => if h : i ∈ F.1 then 0 else X ⟨(F, i), h⟩
```

**12. Slack ideal.** The polynomials `h` for which some monomial times `h` is in the ideal of the `(d+2)`-minors; for `d = 4` and `K = ℂ` these are the `6 × 6` minors over `ℂ`. Print: the same words. The first two lines of `slackIdeal` are shown; its other lines only prove that the set `carrier` is an ideal. Source: `UniquePolytopes/Remarks/SlackNotRadical.lean`, lines 63, 67

```lean
noncomputable def minorIdeal (K : Type*) [CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Ideal (MvPolynomial (Pr v) K) :=
  Ideal.span {g | ∃ (r : Fin (d + 2) → Fct v) (c : Fin (d + 2) → V), g = ((slackMatrix K v).submatrix r c).det}
noncomputable def slackIdeal (K : Type*) [CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Ideal (MvPolynomial (Pr v) K) where
  carrier := {h | ∃ s : Pr v →₀ ℕ, monomial s (1 : K) * h ∈ minorIdeal K v}
```

**13. Normalized system.** A normalization is a choice of facet forms `a`, five vertices `b` with independent vectors and a spanning tree `T` of the graph of non-incident pairs. The equations are the incidences, the fixed vectors, and the given values on the tree. Print (Section 12, proof of Theorem 1.5 (b) and Proposition 12.8): the same. Here `hz x` is the vector `(1, x)`, `val v Z i` is the unknown form of `Z` at the unknown vector of `i`, `npt v a` is the point of `v`, and `Fac v` is the type of the facets. These helpers are in the same file and in `Library/LocalStructure/TestRings.lean` (`hz`) and `Library/Restrict/Slack.lean` (`Fac`, `graph`). Source: `Library/LocalStructure/NormalizedSystem.lean`, lines 45, 63

```lean
structure Norm (v : V → Fin d → ℝ) (a : Fac v → Fin (d + 1) → ℝ) (b : Fin (d + 1) → V) (T : SimpleGraph (V ⊕ Fac v)) : Prop where
  nn : ∀ Z i, 0 ≤ a Z ⬝ᵥ hz (v i)
  inc : ∀ Z i, a Z ⬝ᵥ hz (v i) = 0 ↔ i ∈ Z.1
  ind : (Matrix.of fun s => hz (v (b s))).det ≠ 0
  sub : T ≤ graph v
  tree : T.IsTree
noncomputable def nsys (v : V → Fin d → ℝ) (a : Fac v → Fin (d + 1) → ℝ) (b : Fin (d + 1) → V) (T : SimpleGraph (V ⊕ Fac v)) : Eq v T → MvPolynomial (Vr v) ℝ
  | .inl p => val v p.1.2 p.1.1
  | .inr (.inl q) => X (.inl (b q.1), q.2) - C (hz (v (b q.1)) q.2)
  | .inr (.inr p) => val v p.1.2 p.1.1 - C (a p.1.2 ⬝ᵥ hz (v p.1.1))
```

**14. Locally isomorphic; isolated real zero.** Maps with denominators `D` and `E` carry `p` to `q` and back, and they are inverse bijections between the solutions with `D`, `E` units over every commutative `ℝ`-algebra. `IsoZ g c`: `c` is a real zero of `g` and the only one near `c` (`pev g x` is the value of `g` at `x`). Print (before Theorem 12.13): the same. Source: `Library/LocalStructure/LocalIsomorphism.lean`, line 50; `Library/LocalStructure/Equations.lean`, line 49

```lean
def LocIso {σ κ τ l : Type} (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) (H : l → MvPolynomial τ ℝ) (q : τ → ℝ) : Prop :=
  ∃ (D : MvPolynomial σ ℝ) (N : τ → MvPolynomial σ ℝ) (E : MvPolynomial τ ℝ) (M : σ → MvPolynomial τ ℝ),
    aeval p D ≠ 0 ∧ aeval q E ≠ 0 ∧ (∀ j, aeval p (N j) = q j * aeval p D) ∧ (∀ i, aeval q (M i) = p i * aeval q E) ∧
    (∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : σ → B) (u : B), (∀ k, aeval x (G k) = 0) → aeval x D * u = 1 →
      (∀ k, aeval (fun j => aeval x (N j) * u) (H k) = 0) ∧
      ∃ w, aeval (fun j => aeval x (N j) * u) E * w = 1 ∧ ∀ i, aeval (fun j => aeval x (N j) * u) (M i) * w = x i) ∧
    ∀ (B : Type) [CommRing B] [Algebra ℝ B] (y : τ → B) (w : B), (∀ k, aeval y (H k) = 0) → aeval y E * w = 1 →
      (∀ k, aeval (fun i => aeval y (M i) * w) (G k) = 0) ∧
      ∃ u, aeval (fun i => aeval y (M i) * w) D * u = 1 ∧ ∀ j, aeval (fun i => aeval y (M i) * w) (N j) * u = y j
def IsoZ {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) : Prop :=
  (∀ j, pev (g j) c = 0) ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin n → ℝ, (∀ j, pev (g j) x = 0) → (∀ i, |x i - c i| < ε) → x = c
```

## 2. The main theorems

For Theorems 1.1 to 1.5, for Theorem 1.1 of version 1, and for Theorem 12.13 and Proposition 12.25 the statement is a definition of type `Prop`, and the theorem of the named declaration has exactly this type. Theorem 1.2 has two proofs: `theorem_1_2` follows from Remark 1.3 (b), and `count_four` has the printed proof and the same statement in the terms of `Library/`. `PU6.IsPolytope` and `PU6.ProjectivelyUnique` are items 1 and 5. `Supp v a` says that `a` is a list of facet forms.

**Theorem 1.1.** Declaration: `UniquePolytopes.Solution.theorem_1_1`. Source: `UniquePolytopes/Challenge.lean`, line 275

```lean
def Theorem_1_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    (∀ N : ℕ, 105 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧ ∀ i k, ∃ q : ℚ, v i k = q) ∧
      InfinitelyManyTypes (d := d) fun v => ProjectivelyUnique v
```

**Theorem 1.1 of version 1 of the paper.** It has $N\ge384+(d-4)$ and no statement on the coordinates. Declaration: `UniquePolytopes.Solution.theorem_1_1_version_1`. Source: `UniquePolytopes/Challenge.lean`, line 359

```lean
def Theorem_1_1_version_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    (∀ N : ℕ, 384 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v) ∧
      InfinitelyManyTypes (d := d) fun v => ProjectivelyUnique v
```

**Theorem 1.2.** Declaration: `UniquePolytopes.Solution.theorem_1_2`, `UniquePolytopes.count_four`. Source: `UniquePolytopes/Challenge.lean`, line 282

```lean
def Theorem_1_2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)
```

**Theorem 1.4.** Declaration: `UniquePolytopes.Solution.theorem_1_4`. Source: `UniquePolytopes/Challenge.lean`, line 301

```lean
def Theorem_1_4 : Prop :=
  ∀ K : Subfield ℝ, FiniteDimensional ℚ K →
    InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L
```

**Theorem 1.5 (a), (b).** Declaration: `UniquePolytopes.Solution.theorem_1_5_a`, `UniquePolytopes.Solution.theorem_1_5_b`. Source: `UniquePolytopes/Challenge.lean`, lines 308, 315

```lean
def Theorem_1_5_a : Prop :=
  (∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
      f03 v + k < 4 * (f0 v + f3 v)) ∧
    ∀ C : ℝ, InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
      ¬ ((f03 v : ℝ) ≥ 4 * (f0 v + f3 v) - C)
def Theorem_1_5_b : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ), IsPolytope v → ¬ IsPyramid v → IsolatedOverC v →
    (f03 v : ℝ) ≥ 4 * (f0 v + f3 v) - 24
```

**Theorem 12.13 (a), (b), local structure.** Declaration: `UniquePolytopes.Solution.theorem_12_13_a`, `UniquePolytopes.Solution.theorem_12_13_b`. Source: `UniquePolytopes/Challenge.lean`, lines 331, 341. `AreFormVectors`, `IsNormalization` and `normalizedSystem` with `basePoint` are item 13, `IsIsolatedZero` and `LocallyIsomorphic` are item 14 (lines 199, 208, 224, 231, 236, 245).

```lean
def Theorem_12_13_a : Prop :=
  ∀ (n r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ), IsIsolatedZero g c → ∀ N : ℕ,
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), N < Fintype.card ι ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
      (∀ a, AreFormVectors v a → ∃ b T, IsNormalization v a b T) ∧
      ∀ a b T, IsNormalization v a b T →
        LocallyIsomorphic (normalizedSystem v a b T) (basePoint v a) (fun j => MvPolynomial.map (algebraMap ℚ ℝ) (g j)) c
def Theorem_12_13_b : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ), IsPolytope v → ProjectivelyUnique v → ¬ IsPyramid v →
    (∀ a, AreFormVectors v a → ∃ b T, IsNormalization v a b T) ∧
    ∀ a b T, IsNormalization v a b T →
      ∃ (n r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ), IsIsolatedZero g c ∧
        LocallyIsomorphic (normalizedSystem v a b T) (basePoint v a) (fun j => MvPolynomial.map (algebraMap ℚ ℝ) (g j)) c
```

They are proved from the next two theorems. Declaration: `PT4.Ger.germ_zero`, `PT4.Ger.germ_conv`. Source: `UniquePolytopes/Remarks/LocalStructure.lean`, lines 54, 67

```lean
theorem germ_zero {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : IsoZ g c) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
    ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧ (∀ a, Supp v a → ∃ b T, Norm v a b T) ∧
    ∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun j => map (algebraMap ℚ ℝ) (g j)) c
theorem germ_conv {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v) : ∃ (n r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ), IsoZ g c ∧
    ∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun j => map (algebraMap ℚ ℝ) (g j)) c
```

**Proposition 12.25, slack ideals that are not radical.** Declaration: `UniquePolytopes.Solution.proposition_12_25`. Source: `UniquePolytopes/Challenge.lean`, line 351. `slackMatrix` and `slackIdeal` are items 11 and 12 for `K = ℂ` (lines 262, 267); the slack ideal is a set there, and "not radical" is written out.

```lean
def Proposition_12_25 : Prop :=
  (∀ m : ℕ, 2 ≤ m → ∀ N : ℕ, 1 ≤ N → ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), N < Fintype.card ι ∧ IsPolytope v ∧ ProjectivelyUnique v ∧
      (∀ i k, ∃ q : ℚ, v i k = q) ∧ ∃ h : MvPolynomial (Nonincident v) ℂ, h ^ m ∈ slackIdeal v ∧ h ^ (m - 1) ∉ slackIdeal v) ∧
    InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧
      ∃ (h : MvPolynomial (Nonincident v) ℂ) (k : ℕ), h ^ k ∈ slackIdeal v ∧ h ∉ slackIdeal v
```

It is proved from the first of the next two theorems. Declaration: `PT4.Slk.slack_nilpotent`, `PT4.Slk.slack_not_radical`. Source: `UniquePolytopes/Remarks/SlackNotRadical.lean`, lines 887, 897

```lean
theorem slack_nilpotent (m : ℕ) (hm : 2 ≤ m) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧
    (∀ i k, ∃ q : ℚ, v i k = q) ∧ ∃ h : MvPolynomial (Pr v) ℝ, ∀ (K : Type*) [Field K] [Algebra ℝ K],
      (MvPolynomial.map (algebraMap ℝ K) h) ^ m ∈ slackIdeal K v ∧ (MvPolynomial.map (algebraMap ℝ K) h) ^ (m - 1) ∉ slackIdeal K v
theorem slack_not_radical (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧
    (∀ i k, ∃ q : ℚ, v i k = q) ∧ ¬ (slackIdeal ℂ v).IsRadical ∧ ¬ (slackIdeal ℝ v).IsRadical
```

In `germ_zero`, `slack_nilpotent` and `slack_not_radical` "infinitely many types" is "for each `N` more than `N` vertices". Polytopes of one type have the same number of vertices, so this gives infinitely many types. `slack_infinitely_many` in `UniquePolytopes/UsualForms.lean` states it for the slack ideals in the printed form, and `local_structure` in `UniquePolytopes/Remarks/PrintedLocalStructure.lean` states it for the local structure.

## 3. The axioms

Output of `#print axioms` with the toolchain `leanprover/lean4:v4.36.0-rc1`:

```
'UniquePolytopes.Solution.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniquePolytopes.Solution.theorem_1_1_version_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniquePolytopes.Solution.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniquePolytopes.count_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniquePolytopes.Solution.theorem_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniquePolytopes.Solution.theorem_1_5_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniquePolytopes.Solution.theorem_1_5_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniquePolytopes.Solution.theorem_12_13_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniquePolytopes.Solution.theorem_12_13_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniquePolytopes.Solution.proposition_12_25' depends on axioms: [propext, Classical.choice, Quot.sound]
'PT4.Ger.germ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PT4.Ger.germ_conv' depends on axioms: [propext, Classical.choice, Quot.sound]
'PT4.Slk.slack_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PT4.Slk.slack_not_radical' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms of Lean and Mathlib. `sorryAx` does not occur, and no theorem of the literature is a hypothesis in the statements above. `bash check.sh UniquePolytopes` repeats this test for all listed theorems.
