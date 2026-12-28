# Verification guide: *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*

This guide says, for each theorem of the paper, what Lean has proved and how you can check it yourself. It is for release `unique-polytopes-v1`.
The repository is https://github.com/latitude441/unique-polytopes-lean. The statements and the axiom lists below were printed by Lean from the compiled files. `CORRESPONDENCE.md` compares each statement with the printed text.
The numbers and the quotations are those of the version of the paper dated December 2026 (DOI [10.5281/zenodo.25703394](https://doi.org/10.5281/zenodo.25703394)).

What you must trust, and what you need not:

- **Read these.** The statement of a theorem and the definitions that it uses. Lean cannot tell you if they say what the paper says. For the main theorems all of this
  is in one file, `UniquePolytopes/Challenge.lean`, which imports Mathlib only.
- **You need not read the proofs.** Lean checks them. Section 5 has the commands, and an independent comparison of `Challenge.lean` with `Solution.lean`.

| Section | Content |
|---|---|
| 1 | The main theorems (6) |
| 2 | The other statements of the paper: a pointer to `VERIFY-STATEMENTS.md` |
| 3 | The definitions that the main theorems use; the others are in `VERIFY-DEFINITIONS.md` |
| 4 | Commit, toolchain and versions |
| 5 | How to repeat the check |
| 6 | What this does not show |

## 1. The main theorems

### Theorem 1.1

**Informal statement.** (printed text)

> Let $d\ge4$. For each $N\ge384+(d-4)$ there is a projectively unique $d$-polytope with exactly $N$ vertices.
> Hence there are infinitely many combinatorial types of projectively unique $d$-polytopes.

**Lean theorem.** `UniquePolytopes.Solution.theorem_1_1` (file `UniquePolytopes/Solution.lean`). Names for the same printed entry in the terms of `Library/`: `UniquePolytopes.thm_main`.

**Exact statement**, printed by Lean:

```lean
theorem UniquePolytopes.Solution.theorem_1_1 : UniquePolytopes.Challenge.Theorem_1_1

def UniquePolytopes.Challenge.Theorem_1_1 : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    (∀ (N : ℕ), 384 + (d - 4) ≤ N → ∃ (v : Fin N → Fin d → ℝ), IsPolytope v ∧ ProjectivelyUnique v) ∧
      InfinitelyManyTypes fun {ι : Type} (v : ι → Fin d → ℝ) ↦ ProjectivelyUnique v
```

**The principal definitions, in words.** A `d`-polytope is given by the list `v` of its vertices in `ℝ^d` (`IsPolytope`): no point of the list is in the convex hull of the others, and the points do not all lie in one hyperplane. A face is given by the set of its vertices (`IsFace`): the vertices where an affine function is 0 that is `≥ 0` at all of them. Two polytopes are combinatorially equivalent (`CombEquiv`) if a bijection of the vertices carries faces to faces in both directions (`IsCombIso`). The list is projectively unique (`ProjectivelyUnique`) if each such bijection to the vertices of any other polytope comes from a projective map (`IsProjIso`). A projective map is written as an invertible linear map of `ℝ × ℝ^d` that carries each `(1, vertex)` to a positive multiple of `(1, image vertex)`. Infinitely many types (`InfinitelyManyTypes`) means an infinite sequence of polytopes with the property, no two of them combinatorially equivalent.

**All definitions of the statement.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`UniquePolytopes.Challenge.InfinitelyManyTypes`](#def-uniquepolytopes-challenge-infinitelymanytypes): There are infinitely many combinatorial types of polytopes with the property `P`: a sequence of such polytopes, no two of them combinatorially equivalent.
- [`UniquePolytopes.Challenge.ProjectivelyUnique`](#def-uniquepolytopes-challenge-projectivelyunique): `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.
- [`UniquePolytopes.Challenge.CombEquiv`](#def-uniquepolytopes-challenge-combequiv): Combinatorial equivalence: the face lattices are isomorphic.
- [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`UniquePolytopes.Challenge.IsProjIso`](#def-uniquepolytopes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

**`#print axioms`:**

```text
'UniquePolytopes.Solution.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`

**Note.** A projectively unique polytope is one for which every isomorphism of its face lattice with that of another polytope is induced by a projective map (the form with labels). It implies the form without labels.

**Hand proof** (the proof in words): the first comment of `UniquePolytopes/Solution.lean` (the deduction), then the first comments of `UniquePolytopes/Statements.lean` and `Library/PaperForms/MainTheorems.lean` (entry thm_main), and of `Library/LinkedCaps/Main.lean` (the polytopes and the pyramids).

**Commit and toolchain.** Release `unique-polytopes-v1` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

### Theorem 1.2

**Informal statement.** (printed text)

> Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(1-\varepsilon)N}$ projectively unique
> $d$-polytopes with exactly $N$ vertices, no two of them combinatorially equivalent.

**Lean theorem.** `UniquePolytopes.Solution.theorem_1_2` (file `UniquePolytopes/Solution.lean`). Names for the same printed entry in the terms of `Library/`: `UniquePolytopes.thm_count`.

**Exact statement**, printed by Lean:

```lean
theorem UniquePolytopes.Solution.theorem_1_2 : UniquePolytopes.Challenge.Theorem_1_2

def UniquePolytopes.Challenge.Theorem_1_2 : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (ε : ℝ),
      0 < ε →
        ∃ (N₀ : ℕ),
          ∀ (N : ℕ),
            N₀ ≤ N →
              ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
                ↑N ^ ((1 - ε) * ↑N) ≤ ↑K ∧
                  (∀ (t : Fin K), IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧
                    ∀ (s t : Fin K), s ≠ t → ¬CombEquiv (v s) (v t)
```

**The principal definitions, in words.** A `d`-polytope is given by the list `v` of its vertices in `ℝ^d` (`IsPolytope`): no point of the list is in the convex hull of the others, and the points do not all lie in one hyperplane. A face is given by the set of its vertices (`IsFace`): the vertices where an affine function is 0 that is `≥ 0` at all of them. Two polytopes are combinatorially equivalent (`CombEquiv`) if a bijection of the vertices carries faces to faces in both directions (`IsCombIso`). The list is projectively unique (`ProjectivelyUnique`) if each such bijection to the vertices of any other polytope comes from a projective map (`IsProjIso`). A projective map is written as an invertible linear map of `ℝ × ℝ^d` that carries each `(1, vertex)` to a positive multiple of `(1, image vertex)`. `K` is the length of the list of polytopes, and "sufficiently large" is a number `N₀` that depends on `d` and `ε`.

**All definitions of the statement.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`UniquePolytopes.Challenge.CombEquiv`](#def-uniquepolytopes-challenge-combequiv): Combinatorial equivalence: the face lattices are isomorphic.
- [`UniquePolytopes.Challenge.ProjectivelyUnique`](#def-uniquepolytopes-challenge-projectivelyunique): `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.
- [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`UniquePolytopes.Challenge.IsProjIso`](#def-uniquepolytopes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

**`#print axioms`:**

```text
'UniquePolytopes.Solution.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `0 < ε`

**Note.** The proof follows the printed one: it counts the polytopes `P_{n,T}`. The power is the power of real numbers.

**Hand proof** (the proof in words): the first comment of `UniquePolytopes/Solution.lean` (the deduction), then the first comments of `Library/PaperForms/Count.lean` (the count, in five steps) and `Library/PaperForms/MainTheorems.lean` (entry thm_count).

**Commit and toolchain.** Release `unique-polytopes-v1` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

### Theorem 1.4

**Informal statement.** (printed text)

> Let $K$ be a real number field. There are infinitely many combinatorial types of projectively unique $4$-polytopes $P$ with the following property.
> For each subfield $L$ of $\mathbb R$, the polytope $P$ has a realization over $L$ if and only if $K\subseteq L$.

**Lean theorem.** `UniquePolytopes.Solution.theorem_1_4` (file `UniquePolytopes/Solution.lean`). Names for the same printed entry in the terms of `Library/`: `UniquePolytopes.thm_field`.

**Exact statement**, printed by Lean:

```lean
theorem UniquePolytopes.Solution.theorem_1_4 : UniquePolytopes.Challenge.Theorem_1_4

def UniquePolytopes.Challenge.Theorem_1_4 : Prop :=
∀ (K : Subfield ℝ),
  FiniteDimensional ℚ ↥K →
    InfinitelyManyTypes fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦
      ProjectivelyUnique v ∧ ∀ (L : Subfield ℝ), HasRealizationOver v L ↔ K ≤ L
```

**The principal definitions, in words.** A `d`-polytope is given by the list `v` of its vertices in `ℝ^d` (`IsPolytope`): no point of the list is in the convex hull of the others, and the points do not all lie in one hyperplane. A face is given by the set of its vertices (`IsFace`): the vertices where an affine function is 0 that is `≥ 0` at all of them. Two polytopes are combinatorially equivalent (`CombEquiv`) if a bijection of the vertices carries faces to faces in both directions (`IsCombIso`). The list is projectively unique (`ProjectivelyUnique`) if each such bijection to the vertices of any other polytope comes from a projective map (`IsProjIso`). A projective map is written as an invertible linear map of `ℝ × ℝ^d` that carries each `(1, vertex)` to a positive multiple of `(1, image vertex)`. Infinitely many types (`InfinitelyManyTypes`) means an infinite sequence of polytopes with the property, no two of them combinatorially equivalent. A realization over `L` (`HasRealizationOver`) is a polytope of the same combinatorial type whose vertices have all their coordinates in `L`.

**All definitions of the statement.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`UniquePolytopes.Challenge.InfinitelyManyTypes`](#def-uniquepolytopes-challenge-infinitelymanytypes): There are infinitely many combinatorial types of polytopes with the property `P`: a sequence of such polytopes, no two of them combinatorially equivalent.
- [`UniquePolytopes.Challenge.HasRealizationOver`](#def-uniquepolytopes-challenge-hasrealizationover): `v` has a realization over the subfield `L` of `ℝ`: a polytope with the same face lattice whose vertices have all coordinates in `L`.
- [`UniquePolytopes.Challenge.ProjectivelyUnique`](#def-uniquepolytopes-challenge-projectivelyunique): `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.
- [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`UniquePolytopes.Challenge.CombEquiv`](#def-uniquepolytopes-challenge-combequiv): Combinatorial equivalence: the face lattices are isomorphic.
- [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`UniquePolytopes.Challenge.IsProjIso`](#def-uniquepolytopes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

**`#print axioms`:**

```text
'UniquePolytopes.Solution.theorem_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `FiniteDimensional ℚ ↥K`

**Note.** A real number field is a subfield of `ℝ` of finite degree over `ℚ`. In Lean, `K ≤ L` between subfields means `K ⊆ L`.

**Hand proof** (the proof in words): the first comment of `UniquePolytopes/Solution.lean` (the deduction), then the first comments of `Library/PaperForms/MainTheorems.lean` (entry thm_field) and `Library/NumberFields/Main.lean` (the polytope of an arithmetic system).

**Commit and toolchain.** Release `unique-polytopes-v1` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

### Theorem 1.5 (a)

**Informal statement.** (printed text)

> The following holds for $4$-polytopes.
>
> **(a)** For each integer $k\ge0$ there is a projectively unique $4$-polytope that is not a pyramid and has $f_{03}+k<4(f_0+f_3)$. So (1.1) fails for infinitely many types of projectively unique $4$-polytopes that are not pyramids. This stays so for every other constant in place of $24$.
>
> **(b)** Let $P$ be a $4$-polytope that is not a pyramid. If $P$ is isolated over $\mathbb C$ in the sense of Definition 12.1, then $P$ satisfies (1.1).

**Lean theorem.** `UniquePolytopes.Solution.theorem_1_5_a` (file `UniquePolytopes/Solution.lean`). Names for the same printed entry in the terms of `Library/`: `UniquePolytopes.thm_flag_false`.

**Exact statement**, printed by Lean:

```lean
theorem UniquePolytopes.Solution.theorem_1_5_a : UniquePolytopes.Challenge.Theorem_1_5_a

def UniquePolytopes.Challenge.Theorem_1_5_a : Prop :=
(∀ (k : ℕ),
    ∃ (ι : Type) (x : Fintype ι) (v : ι → Fin 4 → ℝ),
      IsPolytope v ∧ ProjectivelyUnique v ∧ ¬IsPyramid v ∧ f03 v + k < 4 * (f0 v + f3 v)) ∧
  ∀ (C : ℝ),
    InfinitelyManyTypes fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦
      ProjectivelyUnique v ∧ ¬IsPyramid v ∧ ¬↑(f03 v) ≥ 4 * (↑(f0 v) + ↑(f3 v)) - C
```

**The principal definitions, in words.** A `d`-polytope is given by the list `v` of its vertices in `ℝ^d` (`IsPolytope`): no point of the list is in the convex hull of the others, and the points do not all lie in one hyperplane. A face is given by the set of its vertices (`IsFace`): the vertices where an affine function is 0 that is `≥ 0` at all of them. Two polytopes are combinatorially equivalent (`CombEquiv`) if a bijection of the vertices carries faces to faces in both directions (`IsCombIso`). The list is projectively unique (`ProjectivelyUnique`) if each such bijection to the vertices of any other polytope comes from a projective map (`IsProjIso`). A projective map is written as an invertible linear map of `ℝ × ℝ^d` that carries each `(1, vertex)` to a positive multiple of `(1, image vertex)`. Infinitely many types (`InfinitelyManyTypes`) means an infinite sequence of polytopes with the property, no two of them combinatorially equivalent. A facet (`Facet`) is a face of dimension `d - 1`. For a `4`-polytope `f0` is the number of vertices, `f3` the number of facets, and `f03` the number of pairs of a facet and a vertex on it. A pyramid (`IsPyramid`) has a facet that contains all vertices except one.

**All definitions of the statement.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`UniquePolytopes.Challenge.f03`](#def-uniquepolytopes-challenge-f03): The number of the pairs of a facet and a vertex on it.
- [`UniquePolytopes.Challenge.InfinitelyManyTypes`](#def-uniquepolytopes-challenge-infinitelymanytypes): There are infinitely many combinatorial types of polytopes with the property `P`: a sequence of such polytopes, no two of them combinatorially equivalent.
- [`UniquePolytopes.Challenge.f3`](#def-uniquepolytopes-challenge-f3): The number of the facets.
- [`UniquePolytopes.Challenge.f0`](#def-uniquepolytopes-challenge-f0): The number of the vertices.
- [`UniquePolytopes.Challenge.ProjectivelyUnique`](#def-uniquepolytopes-challenge-projectivelyunique): `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.
- [`UniquePolytopes.Challenge.IsPyramid`](#def-uniquepolytopes-challenge-ispyramid): `v` is a pyramid: some facet contains all vertices except one.
- [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet): The facets, as sets of vertices: the faces of dimension `d - 1`, that is, the faces `Z` for which the vectors `(1, v i)` with `i ∈ Z` span a space of dimension `d`.
- [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`UniquePolytopes.Challenge.CombEquiv`](#def-uniquepolytopes-challenge-combequiv): Combinatorial equivalence: the face lattices are isomorphic.
- [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`UniquePolytopes.Challenge.IsProjIso`](#def-uniquepolytopes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

**`#print axioms`:**

```text
'UniquePolytopes.Solution.theorem_1_5_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Note.** This entry is part (a). The inequality (1.1) is `f_03 ≥ 4(f_0 + f_3) - 24`. "Every other constant" is every real number `C` in Lean.

**Hand proof** (the proof in words): the first comments of `Library/PaperForms/MainTheorems.lean` (entries flag_family and thm_flag_a), `Library/PaperForms/AcnodeFamily.lean` (the polytopes `P(a,b)` and their numbers), `Library/FlagCounterexample/End.lean` and `Library/FlagCounterexample/Main.lean`; `UniquePolytopes/Statements.lean` has a short form.

**Commit and toolchain.** Release `unique-polytopes-v1` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

### Theorem 1.5 (b)

**Informal statement.** (printed text)

> The following holds for $4$-polytopes.
>
> **(a)** For each integer $k\ge0$ there is a projectively unique $4$-polytope that is not a pyramid and has $f_{03}+k<4(f_0+f_3)$. So (1.1) fails for infinitely many types of projectively unique $4$-polytopes that are not pyramids. This stays so for every other constant in place of $24$.
>
> **(b)** Let $P$ be a $4$-polytope that is not a pyramid. If $P$ is isolated over $\mathbb C$ in the sense of Definition 12.1, then $P$ satisfies (1.1).

**Lean theorem.** `UniquePolytopes.Solution.theorem_1_5_b` (file `UniquePolytopes/Solution.lean`). Names for the same printed entry in the terms of `Library/`: `UniquePolytopes.thm_flag_iso`.

**Exact statement**, printed by Lean:

```lean
theorem UniquePolytopes.Solution.theorem_1_5_b : UniquePolytopes.Challenge.Theorem_1_5_b

def UniquePolytopes.Challenge.Theorem_1_5_b : Prop :=
∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ),
  IsPolytope v → ¬IsPyramid v → IsolatedOverC v → ↑(f03 v) ≥ 4 * (↑(f0 v) + ↑(f3 v)) - 24
```

**The principal definitions, in words.** A `d`-polytope is given by the list `v` of its vertices in `ℝ^d` (`IsPolytope`): no point of the list is in the convex hull of the others, and the points do not all lie in one hyperplane. A face is given by the set of its vertices (`IsFace`): the vertices where an affine function is 0 that is `≥ 0` at all of them. Two polytopes are combinatorially equivalent (`CombEquiv`) if a bijection of the vertices carries faces to faces in both directions (`IsCombIso`). A facet (`Facet`) is a face of dimension `d - 1`. For a `4`-polytope `f0` is the number of vertices, `f3` the number of facets, and `f03` the number of pairs of a facet and a vertex on it. A pyramid (`IsPyramid`) has a facet that contains all vertices except one. Isolated over `ℂ` (`IsolatedOverC`): take the vectors `(1, vertex)` (`vertexVector`) and one linear form for each facet, which is 0 exactly at the vertices on the facet (`AreFacetForms`, `formVector`). They are a system of vectors and forms with complex coordinates (`coordinates`). Some polynomial `h` in all coordinates is not 0 at this system, and each other complex system with the same incidences and with `h ≠ 0` differs from it only by an invertible linear map and by nonzero factors (`SystemEquiv`). So near the polytope, in this sense, there is no other solution of the incidence equations.

**All definitions of the statement.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`UniquePolytopes.Challenge.f03`](#def-uniquepolytopes-challenge-f03): The number of the pairs of a facet and a vertex on it.
- [`UniquePolytopes.Challenge.f3`](#def-uniquepolytopes-challenge-f3): The number of the facets.
- [`UniquePolytopes.Challenge.IsolatedOverC`](#def-uniquepolytopes-challenge-isolatedoverc): `v` is isolated over `ℂ`: there is a complex polynomial `h` in the coordinates of vectors and forms that is not `0` at the vertices and facet forms of `v`, such that each complex system `x', a'` with `a' F (x' i) = 0` for `i ∈ F` and with `h ≠ 0` is equivalent to that of `v`.
- [`UniquePolytopes.Challenge.f0`](#def-uniquepolytopes-challenge-f0): The number of the vertices.
- [`UniquePolytopes.Challenge.IsPyramid`](#def-uniquepolytopes-challenge-ispyramid): `v` is a pyramid: some facet contains all vertices except one.
- [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet): The facets, as sets of vertices: the faces of dimension `d - 1`, that is, the faces `Z` for which the vectors `(1, v i)` with `i ∈ Z` span a space of dimension `d`.
- [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`UniquePolytopes.Challenge.vertexVector`](#def-uniquepolytopes-challenge-vertexvector): The vector `(1, v i)` with complex coordinates.
- [`UniquePolytopes.Challenge.coordinates`](#def-uniquepolytopes-challenge-coordinates): All coordinates of a system of vectors `x` and of linear forms `a` on `ℂ^r`, in one family.
- [`UniquePolytopes.Challenge.AreFacetForms`](#def-uniquepolytopes-challenge-arefacetforms): The affine function of the facet `F` is `b F + ∑ a F k * y_k`: it is `≥ 0` at all vertices, and it is `0` exactly at the vertices on `F`.
- [`UniquePolytopes.Challenge.SystemEquiv`](#def-uniquepolytopes-challenge-systemequiv): Two systems of vectors and linear forms on `ℂ^r` are equivalent: `x' i = c i • g (x i)` and `a' F = d F • (a F ∘ g⁻¹)` for a linear bijection `g` and numbers `c i, d F ≠ 0`.
- [`UniquePolytopes.Challenge.formVector`](#def-uniquepolytopes-challenge-formvector): The affine function `b + ∑ a_k y_k` as a linear form on `ℂ^(d+1)`, given by its coefficients.

**`#print axioms`:**

```text
'UniquePolytopes.Solution.theorem_1_5_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v`
  - `¬UniquePolytopes.Challenge.IsPyramid v`
  - `UniquePolytopes.Challenge.IsolatedOverC v`

**Note.** This entry is part (b). The inequality (1.1) is `f_03 ≥ 4(f_0 + f_3) - 24`. The three conditions in the list are the assumptions of the printed theorem: a polytope, not a pyramid, isolated over `ℂ`. "Isolated" is a notion of the paper and not a textbook notion. The choice of the facet forms: the print (Definition 12.1) uses the forms of the facets, which are fixed up to positive factors, and the Lean definition asks for one choice of these factors. The printed condition gives the Lean condition, so the Lean theorem covers every polytope of the printed one.

**Hand proof** (the proof in words): the first comments of `Library/PaperForms/MainTheorems.lean` (entry thm_flag_b) and `Library/FlagInequality/Main.lean`; `UniquePolytopes/Statements.lean` has a short form.

**Commit and toolchain.** Release `unique-polytopes-v1` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

### Theorem 3.4

**Informal statement.** (printed text)

> Let $n\ge42$ be prime to $5$, and let $T$ be a set of cells as above. Then $P_{n,T}$ has exactly $8n+|T|$ vertices and is projectively unique.

**Lean theorem.** `UniquePolytopes.Solution.theorem_3_4` (file `UniquePolytopes/Solution.lean`). Names for the same printed entry in the terms of `Library/`: `UniquePolytopes.thm_PnT`.

**Exact statement**, printed by Lean:

```lean
theorem UniquePolytopes.Solution.theorem_3_4 : UniquePolytopes.Challenge.Theorem_3_4

def UniquePolytopes.Challenge.Theorem_3_4 : Prop :=
∀ (n : ℕ),
  42 ≤ n →
    n.Coprime 5 →
      ∀ (T : Finset (ZMod n × ZMod n)),
        Allowed T →
          Set.extremePoints ℝ ((convexHull ℝ) (points T)) = points T ∧
            (points T).ncard = 8 * n + T.card ∧
              ∃ (ι : Type) (x : Fintype ι) (p : ι → Fin 4 → ℝ),
                Set.range p = points T ∧ IsPolytope p ∧ ProjectivelyUnique p
```

**The principal definitions, in words.** `P_{n,T}` is the convex hull of the set `points T` in `ℝ^4 = ℝ^2 × ℝ^2`. The set has the `n` vertices of a regular `n`-gon in the first plane, the `n` vertices of the same `n`-gon in the second plane, and the caps (`caps`). A cap belongs to a cell `(i,j)` of the `n × n` grid, with indices modulo `n`, and its formula depends on its kind: `capX`, `capX'`, `capD`, `capD'` and `capO`. The residue `i - 5j` decides which cells have caps of the first four kinds; there are `6n` such caps. The caps `capO` are optional: `T` is the set of their cells. `T` is allowed (`Allowed`) if the residue `i - 5j` of each of its cells is an odd number from 37 to `n - 11`. A `d`-polytope is given by the list `v` of its vertices in `ℝ^d` (`IsPolytope`): no point of the list is in the convex hull of the others, and the points do not all lie in one hyperplane. A face is given by the set of its vertices (`IsFace`): the vertices where an affine function is 0 that is `≥ 0` at all of them. Two polytopes are combinatorially equivalent (`CombEquiv`) if a bijection of the vertices carries faces to faces in both directions (`IsCombIso`). The list is projectively unique (`ProjectivelyUnique`) if each such bijection to the vertices of any other polytope comes from a projective map (`IsProjIso`). A projective map is written as an invertible linear map of `ℝ × ℝ^d` that carries each `(1, vertex)` to a positive multiple of `(1, image vertex)`.

**All definitions of the statement.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`UniquePolytopes.Challenge.points`](#def-uniquepolytopes-challenge-points): The points `v_t = (v_t, 0)`, `u_r = (0, v_r)` and the caps.
- [`UniquePolytopes.Challenge.Allowed`](#def-uniquepolytopes-challenge-allowed): The sets `T` that the paper allows: the residues of all cells of `T` are odd numbers from `37` to `n - 11`.
- [`UniquePolytopes.Challenge.ProjectivelyUnique`](#def-uniquepolytopes-challenge-projectivelyunique): `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.
- [`UniquePolytopes.Challenge.caps`](#def-uniquepolytopes-challenge-caps): The set `𝒞` of caps in Table 3.2: the residue of the place `(i,j)` is `i - 5j` modulo `n`.
- [`UniquePolytopes.Challenge.pair`](#def-uniquepolytopes-challenge-pair): The point `(y, z)` of `ℝ^4 = ℝ^2 × ℝ^2`.
- [`UniquePolytopes.Challenge.vertex`](#def-uniquepolytopes-challenge-vertex): `v_t`, the point with `a_t · v_t = a_{t+1} · v_t = 1`: it has the angle `(t + 1/2) θ` and the length `1 / cos (θ/2)`.
- [`UniquePolytopes.Challenge.capX`](#def-uniquepolytopes-challenge-capx): The cap `X(i,j) = (a_i, (1 + 2c) a_j) / (2c (1 + c))`.
- [`UniquePolytopes.Challenge.capO`](#def-uniquepolytopes-challenge-capo): The cap `O(i,j) = (a_i, a_j) / (1 + c)`.
- [`UniquePolytopes.Challenge.capD`](#def-uniquepolytopes-challenge-capd): The cap `D(i,j) = (v_i, 2 a_j) / (1 + 2c)`.
- [`UniquePolytopes.Challenge.capX'`](#def-uniquepolytopes-challenge-capx-prime): The cap `X'(i,j) = ((1 + 2c) a_i, a_j) / (2c (1 + c))`.
- [`UniquePolytopes.Challenge.capD'`](#def-uniquepolytopes-challenge-capd-prime): The cap `D'(i,j) = (2 a_i, v_j) / (1 + 2c)`.
- [`UniquePolytopes.Challenge.a`](#def-uniquepolytopes-challenge-a): `a_t = (cos t θ, sin t θ)`.
- [`UniquePolytopes.Challenge.c`](#def-uniquepolytopes-challenge-c): `c = cos θ`.
- [`UniquePolytopes.Challenge.angle`](#def-uniquepolytopes-challenge-angle): The angle `t θ` of a residue `t` modulo `n`.
- [`UniquePolytopes.Challenge.theta`](#def-uniquepolytopes-challenge-theta): The angle `2π/n`.
- [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`UniquePolytopes.Challenge.IsProjIso`](#def-uniquepolytopes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

**`#print axioms`:**

```text
'UniquePolytopes.Solution.theorem_3_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n`
  - `n.Coprime 5`
  - `UniquePolytopes.Challenge.Allowed T`

**Note.** "A set of cells as above" in the print is the condition `Allowed T`. Theorems 1.1 and 1.2 are proved from it, so it is in this list.

**Hand proof** (the proof in words): the first comments of `UniquePolytopes/Statements.lean` (entry thm_PnT) and `Library/PaperForms/CapTable.lean`, and of the files in `Library/LinkedCaps/`.

**Commit and toolchain.** Release `unique-polytopes-v1` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

## 2. The other statements of the paper

The other rows of `CLAIMS.tsv` are in [VERIFY-STATEMENTS.md](VERIFY-STATEMENTS.md), in the same form: printed text, Lean name, exact statement, axioms and hypotheses. The definitions that only these statements use are in [VERIFY-DEFINITIONS.md](VERIFY-DEFINITIONS.md).

## 3. The definitions that the main theorems use

Each definition of the project that a statement of Section 1 uses, directly or through another definition. The text is what Lean prints for the compiled definition. `SpecificationAudit.md` compares the main ones with the literature and gives examples on which you can test them.

### File `UniquePolytopes/Challenge.lean`

<a id="def-uniquepolytopes-challenge-ispolytope"></a>
**`UniquePolytopes.Challenge.IsPolytope`** (line 48). `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.

```lean
def UniquePolytopes.Challenge.IsPolytope : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

<a id="def-uniquepolytopes-challenge-isface"></a>
**`UniquePolytopes.Challenge.IsFace`** (line 52). `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

```lean
def UniquePolytopes.Challenge.IsFace : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  ∃ (b : ℝ) (a : Fin d → ℝ),
    (∀ (i : ι), 0 ≤ b + ∑ k : Fin d, a k * v i k) ∧ Z = {i : ι | b + ∑ k : Fin d, a k * v i k = 0}
```

<a id="def-uniquepolytopes-challenge-iscombiso"></a>
**`UniquePolytopes.Challenge.IsCombIso`** (line 57). The bijection `σ` of the vertices is an isomorphism of the face lattices.

```lean
def UniquePolytopes.Challenge.IsCombIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∀ (Z : Set ι), IsFace v Z ↔ IsFace w (⇑σ '' Z)
```

Uses: [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface).

<a id="def-uniquepolytopes-challenge-combequiv"></a>
**`UniquePolytopes.Challenge.CombEquiv`** (line 61). Combinatorial equivalence: the face lattices are isomorphic.

```lean
def UniquePolytopes.Challenge.CombEquiv : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) ↦ ∃ (σ : ι ≃ κ), IsCombIso v w σ
```

Uses: [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso).

<a id="def-uniquepolytopes-challenge-isprojiso"></a>
**`UniquePolytopes.Challenge.IsProjIso`** (line 65). `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

```lean
def UniquePolytopes.Challenge.IsProjIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : ι → ℝ), ∀ (i : ι), 0 < k i ∧ g (1, v i) = k i • (1, w (σ i))
```

<a id="def-uniquepolytopes-challenge-projectivelyunique"></a>
**`UniquePolytopes.Challenge.ProjectivelyUnique`** (line 71). `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.

```lean
def UniquePolytopes.Challenge.ProjectivelyUnique : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), IsPolytope w → ∀ (σ : ι ≃ κ), IsCombIso v w σ → IsProjIso v w σ
```

Uses: [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso), [`UniquePolytopes.Challenge.IsProjIso`](#def-uniquepolytopes-challenge-isprojiso).

<a id="def-uniquepolytopes-challenge-hasrealizationover"></a>
**`UniquePolytopes.Challenge.HasRealizationOver`** (line 75). `v` has a realization over the subfield `L` of `ℝ`: a polytope with the same face lattice whose vertices have all coordinates in `L`.

```lean
def UniquePolytopes.Challenge.HasRealizationOver : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Subfield ℝ → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (L : Subfield ℝ) ↦
  ∃ (κ : Type) (x : Fintype κ) (w : κ → Fin d → ℝ), IsPolytope w ∧ CombEquiv v w ∧ ∀ (i : κ) (j : Fin d), w i j ∈ L
```

Uses: [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.CombEquiv`](#def-uniquepolytopes-challenge-combequiv).

<a id="def-uniquepolytopes-challenge-infinitelymanytypes"></a>
**`UniquePolytopes.Challenge.InfinitelyManyTypes`** (line 79). There are infinitely many combinatorial types of polytopes with the property `P`: a sequence of such polytopes, no two of them combinatorially equivalent.

```lean
def UniquePolytopes.Challenge.InfinitelyManyTypes : {d : ℕ} → ({ι : Type} → (ι → Fin d → ℝ) → Prop) → Prop :=
fun {d : ℕ} (P : {ι : Type} → (ι → Fin d → ℝ) → Prop) ↦
  ∃ (V : ℕ → Type) (x : (t : ℕ) → Fintype (V t)) (v : (t : ℕ) → V t → Fin d → ℝ),
    (∀ (t : ℕ), IsPolytope (v t) ∧ P (v t)) ∧ ∀ (s t : ℕ), s ≠ t → ¬CombEquiv (v s) (v t)
```

Uses: [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.CombEquiv`](#def-uniquepolytopes-challenge-combequiv).

<a id="def-uniquepolytopes-challenge-facet"></a>
**`UniquePolytopes.Challenge.Facet`** (line 87). The facets, as sets of vertices: the faces of dimension `d - 1`, that is, the faces `Z` for which the vectors `(1, v i)` with `i ∈ Z` span a space of dimension `d`.

```lean
def UniquePolytopes.Challenge.Facet : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Type :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  { Z : Set ι // IsFace v Z ∧ Module.finrank ℝ ↥(Submodule.span ℝ ((fun (i : ι) ↦ (1, v i)) '' Z)) = d }
```

Uses: [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface).

<a id="def-uniquepolytopes-challenge-f0"></a>
**`UniquePolytopes.Challenge.f0`** (line 92). The number of the vertices.

```lean
def UniquePolytopes.Challenge.f0 : {ι : Type} → (ι → Fin 4 → ℝ) → ℕ :=
fun {ι : Type} (x : ι → Fin 4 → ℝ) ↦ Nat.card ι
```

<a id="def-uniquepolytopes-challenge-f3"></a>
**`UniquePolytopes.Challenge.f3`** (line 95). The number of the facets.

```lean
def UniquePolytopes.Challenge.f3 : {ι : Type} → (ι → Fin 4 → ℝ) → ℕ :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦ Nat.card (Facet v)
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet).

<a id="def-uniquepolytopes-challenge-f03"></a>
**`UniquePolytopes.Challenge.f03`** (line 98). The number of the pairs of a facet and a vertex on it.

```lean
def UniquePolytopes.Challenge.f03 : {ι : Type} → (ι → Fin 4 → ℝ) → ℕ :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦ Nat.card { p : Facet v × ι // p.2 ∈ ↑p.1 }
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface).

<a id="def-uniquepolytopes-challenge-ispyramid"></a>
**`UniquePolytopes.Challenge.IsPyramid`** (line 101). `v` is a pyramid: some facet contains all vertices except one.

```lean
def UniquePolytopes.Challenge.IsPyramid : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ ∃ (F : Facet v) (i : ι), ↑F = {j : ι | j ≠ i}
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface).

<a id="def-uniquepolytopes-challenge-vertexvector"></a>
**`UniquePolytopes.Challenge.vertexVector`** (line 106). The vector `(1, v i)` with complex coordinates.

```lean
def UniquePolytopes.Challenge.vertexVector : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → ι → Fin (d + 1) → ℂ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (i : ι) ↦ Fin.cons 1 fun (k : Fin d) ↦ ↑(v i k)
```

<a id="def-uniquepolytopes-challenge-formvector"></a>
**`UniquePolytopes.Challenge.formVector`** (line 109). The affine function `b + ∑ a_k y_k` as a linear form on `ℂ^(d+1)`, given by its coefficients.

```lean
def UniquePolytopes.Challenge.formVector : {d : ℕ} → ℝ → (Fin d → ℝ) → Fin (d + 1) → ℂ :=
fun {d : ℕ} (b : ℝ) (a : Fin d → ℝ) ↦ Fin.cons ↑b fun (k : Fin d) ↦ ↑(a k)
```

<a id="def-uniquepolytopes-challenge-arefacetforms"></a>
**`UniquePolytopes.Challenge.AreFacetForms`** (line 112). The affine function of the facet `F` is `b F + ∑ a F k * y_k`: it is `≥ 0` at all vertices, and it is `0` exactly at the vertices on `F`.

```lean
def UniquePolytopes.Challenge.AreFacetForms : {ι : Type} →
  {d : ℕ} → (v : ι → Fin d → ℝ) → (Facet v → ℝ) → (Facet v → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : Facet v → ℝ) (a : Facet v → Fin d → ℝ) ↦
  ∀ (F : Facet v) (i : ι), 0 ≤ b F + ∑ k : Fin d, a F k * v i k ∧ (b F + ∑ k : Fin d, a F k * v i k = 0 ↔ i ∈ ↑F)
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface).

<a id="def-uniquepolytopes-challenge-coordinates"></a>
**`UniquePolytopes.Challenge.coordinates`** (line 116). All coordinates of a system of vectors `x` and of linear forms `a` on `ℂ^r`, in one family.

```lean
def UniquePolytopes.Challenge.coordinates : {ι Φ : Type} →
  {r : ℕ} → (ι → Fin r → ℂ) → (Φ → Fin r → ℂ) → (ι ⊕ Φ) × Fin r → ℂ :=
fun {ι Φ : Type} {r : ℕ} (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) (s : (ι ⊕ Φ) × Fin r) ↦ Sum.elim x a s.1 s.2
```

<a id="def-uniquepolytopes-challenge-systemequiv"></a>
**`UniquePolytopes.Challenge.SystemEquiv`** (line 119). Two systems of vectors and linear forms on `ℂ^r` are equivalent: `x' i = c i • g (x i)` and `a' F = d F • (a F ∘ g⁻¹)` for a linear bijection `g` and numbers `c i, d F ≠ 0`.

```lean
def UniquePolytopes.Challenge.SystemEquiv : {ι Φ : Type} →
  {r : ℕ} → (ι → Fin r → ℂ) → (Φ → Fin r → ℂ) → (ι → Fin r → ℂ) → (Φ → Fin r → ℂ) → Prop :=
fun {ι Φ : Type} {r : ℕ} (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) (x' : ι → Fin r → ℂ) (a' : Φ → Fin r → ℂ) ↦
  ∃ (g : (Fin r → ℂ) ≃ₗ[ℂ] Fin r → ℂ) (c : ι → ℂ) (d : Φ → ℂ),
    (∀ (i : ι), c i ≠ 0 ∧ x' i = c i • g (x i)) ∧ ∀ (F : Φ), d F ≠ 0 ∧ ∀ (y : Fin r → ℂ), a' F ⬝ᵥ g y = d F * a F ⬝ᵥ y
```

<a id="def-uniquepolytopes-challenge-isolatedoverc"></a>
**`UniquePolytopes.Challenge.IsolatedOverC`** (line 125). `v` is isolated over `ℂ`: there is a complex polynomial `h` in the coordinates of vectors and forms that is not `0` at the vertices and facet forms of `v`, such that each complex system `x', a'` with `a' F (x' i) = 0` for `i ∈ F` and with `h ≠ 0` is equivalent to that of `v`.

```lean
def UniquePolytopes.Challenge.IsolatedOverC : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  ∃ (b : Facet v → ℝ) (a : Facet v → Fin d → ℝ),
    AreFacetForms v b a ∧
      ∃ (h : MvPolynomial ((ι ⊕ Facet v) × Fin (d + 1)) ℂ),
        (MvPolynomial.eval (coordinates (vertexVector v) fun (F : Facet v) ↦ formVector (b F) (a F))) h ≠ 0 ∧
          ∀ (x' : ι → Fin (d + 1) → ℂ) (a' : Facet v → Fin (d + 1) → ℂ),
            (∀ (F : Facet v), ∀ i ∈ ↑F, a' F ⬝ᵥ x' i = 0) →
              (MvPolynomial.eval (coordinates x' a')) h ≠ 0 →
                SystemEquiv (vertexVector v) (fun (F : Facet v) ↦ formVector (b F) (a F)) x' a'
```

Uses: [`UniquePolytopes.Challenge.vertexVector`](#def-uniquepolytopes-challenge-vertexvector), [`UniquePolytopes.Challenge.coordinates`](#def-uniquepolytopes-challenge-coordinates), [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.AreFacetForms`](#def-uniquepolytopes-challenge-arefacetforms), [`UniquePolytopes.Challenge.SystemEquiv`](#def-uniquepolytopes-challenge-systemequiv), [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface), [`UniquePolytopes.Challenge.formVector`](#def-uniquepolytopes-challenge-formvector).

<a id="def-uniquepolytopes-challenge-theta"></a>
**`UniquePolytopes.Challenge.theta`** (line 135). The angle `2π/n`.

```lean
def UniquePolytopes.Challenge.theta : ℕ → ℝ :=
fun (n : ℕ) ↦ 2 * Real.pi / ↑n
```

<a id="def-uniquepolytopes-challenge-angle"></a>
**`UniquePolytopes.Challenge.angle`** (line 138). The angle `t θ` of a residue `t` modulo `n`.

```lean
def UniquePolytopes.Challenge.angle : {n : ℕ} → ZMod n → ℝ :=
fun {n : ℕ} (t : ZMod n) ↦ ↑t.val * theta n
```

Uses: [`UniquePolytopes.Challenge.theta`](#def-uniquepolytopes-challenge-theta).

<a id="def-uniquepolytopes-challenge-a"></a>
**`UniquePolytopes.Challenge.a`** (line 141). `a_t = (cos t θ, sin t θ)`.

```lean
def UniquePolytopes.Challenge.a : {n : ℕ} → ZMod n → Fin 2 → ℝ :=
fun {n : ℕ} (t : ZMod n) ↦ ![Real.cos (angle t), Real.sin (angle t)]
```

Uses: [`UniquePolytopes.Challenge.angle`](#def-uniquepolytopes-challenge-angle).

<a id="def-uniquepolytopes-challenge-vertex"></a>
**`UniquePolytopes.Challenge.vertex`** (line 144). `v_t`, the point with `a_t · v_t = a_{t+1} · v_t = 1`: it has the angle `(t + 1/2) θ` and the length `1 / cos (θ/2)`.

```lean
def UniquePolytopes.Challenge.vertex : {n : ℕ} → ZMod n → Fin 2 → ℝ :=
fun {n : ℕ} (t : ZMod n) ↦
  ![Real.cos (angle t + theta n / 2) / Real.cos (theta n / 2),
    Real.sin (angle t + theta n / 2) / Real.cos (theta n / 2)]
```

Uses: [`UniquePolytopes.Challenge.angle`](#def-uniquepolytopes-challenge-angle), [`UniquePolytopes.Challenge.theta`](#def-uniquepolytopes-challenge-theta).

<a id="def-uniquepolytopes-challenge-pair"></a>
**`UniquePolytopes.Challenge.pair`** (line 149). The point `(y, z)` of `ℝ^4 = ℝ^2 × ℝ^2`.

```lean
def UniquePolytopes.Challenge.pair : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 4 → ℝ :=
fun (y z : Fin 2 → ℝ) ↦ ![y 0, y 1, z 0, z 1]
```

<a id="def-uniquepolytopes-challenge-c"></a>
**`UniquePolytopes.Challenge.c`** (line 152). `c = cos θ`.

```lean
def UniquePolytopes.Challenge.c : ℕ → ℝ :=
fun (n : ℕ) ↦ Real.cos (theta n)
```

Uses: [`UniquePolytopes.Challenge.theta`](#def-uniquepolytopes-challenge-theta).

<a id="def-uniquepolytopes-challenge-capd"></a>
**`UniquePolytopes.Challenge.capD`** (line 155). The cap `D(i,j) = (v_i, 2 a_j) / (1 + 2c)`.

```lean
def UniquePolytopes.Challenge.capD : {n : ℕ} → ZMod n → ZMod n → Fin 4 → ℝ :=
fun {n : ℕ} (i j : ZMod n) ↦ (1 / (1 + 2 * c n)) • pair (vertex i) (2 • a j)
```

Uses: [`UniquePolytopes.Challenge.pair`](#def-uniquepolytopes-challenge-pair), [`UniquePolytopes.Challenge.vertex`](#def-uniquepolytopes-challenge-vertex), [`UniquePolytopes.Challenge.a`](#def-uniquepolytopes-challenge-a), [`UniquePolytopes.Challenge.c`](#def-uniquepolytopes-challenge-c).

<a id="def-uniquepolytopes-challenge-capd-prime"></a>
**`UniquePolytopes.Challenge.capD'`** (line 158). The cap `D'(i,j) = (2 a_i, v_j) / (1 + 2c)`.

```lean
def UniquePolytopes.Challenge.capD' : {n : ℕ} → ZMod n → ZMod n → Fin 4 → ℝ :=
fun {n : ℕ} (i j : ZMod n) ↦ (1 / (1 + 2 * c n)) • pair (2 • a i) (vertex j)
```

Uses: [`UniquePolytopes.Challenge.pair`](#def-uniquepolytopes-challenge-pair), [`UniquePolytopes.Challenge.vertex`](#def-uniquepolytopes-challenge-vertex), [`UniquePolytopes.Challenge.a`](#def-uniquepolytopes-challenge-a), [`UniquePolytopes.Challenge.c`](#def-uniquepolytopes-challenge-c).

<a id="def-uniquepolytopes-challenge-capx"></a>
**`UniquePolytopes.Challenge.capX`** (line 161). The cap `X(i,j) = (a_i, (1 + 2c) a_j) / (2c (1 + c))`.

```lean
def UniquePolytopes.Challenge.capX : {n : ℕ} → ZMod n → ZMod n → Fin 4 → ℝ :=
fun {n : ℕ} (i j : ZMod n) ↦ (1 / (2 * c n * (1 + c n))) • pair (a i) ((1 + 2 * c n) • a j)
```

Uses: [`UniquePolytopes.Challenge.pair`](#def-uniquepolytopes-challenge-pair), [`UniquePolytopes.Challenge.a`](#def-uniquepolytopes-challenge-a), [`UniquePolytopes.Challenge.c`](#def-uniquepolytopes-challenge-c).

<a id="def-uniquepolytopes-challenge-capx-prime"></a>
**`UniquePolytopes.Challenge.capX'`** (line 164). The cap `X'(i,j) = ((1 + 2c) a_i, a_j) / (2c (1 + c))`.

```lean
def UniquePolytopes.Challenge.capX' : {n : ℕ} → ZMod n → ZMod n → Fin 4 → ℝ :=
fun {n : ℕ} (i j : ZMod n) ↦ (1 / (2 * c n * (1 + c n))) • pair ((1 + 2 * c n) • a i) (a j)
```

Uses: [`UniquePolytopes.Challenge.pair`](#def-uniquepolytopes-challenge-pair), [`UniquePolytopes.Challenge.a`](#def-uniquepolytopes-challenge-a), [`UniquePolytopes.Challenge.c`](#def-uniquepolytopes-challenge-c).

<a id="def-uniquepolytopes-challenge-capo"></a>
**`UniquePolytopes.Challenge.capO`** (line 167). The cap `O(i,j) = (a_i, a_j) / (1 + c)`.

```lean
def UniquePolytopes.Challenge.capO : {n : ℕ} → ZMod n → ZMod n → Fin 4 → ℝ :=
fun {n : ℕ} (i j : ZMod n) ↦ (1 / (1 + c n)) • pair (a i) (a j)
```

Uses: [`UniquePolytopes.Challenge.pair`](#def-uniquepolytopes-challenge-pair), [`UniquePolytopes.Challenge.a`](#def-uniquepolytopes-challenge-a), [`UniquePolytopes.Challenge.c`](#def-uniquepolytopes-challenge-c).

<a id="def-uniquepolytopes-challenge-caps"></a>
**`UniquePolytopes.Challenge.caps`** (line 170). The set `𝒞` of caps in Table 3.2: the residue of the place `(i,j)` is `i - 5j` modulo `n`.

```lean
def UniquePolytopes.Challenge.caps : {n : ℕ} → Finset (ZMod n × ZMod n) → Set (Fin 4 → ℝ) :=
fun {n : ℕ} (T : Finset (ZMod n × ZMod n)) ↦
  {w : Fin 4 → ℝ |
    ∃ (i : ZMod n) (j : ZMod n),
      i - 5 * j = 0 ∧ w = capX i j ∨
        i - 5 * j = 8 ∧ w = capX' i j ∨
          (i - 5 * j = 19 ∨ i - 5 * j = 22) ∧ w = capD i j ∨
            (i - 5 * j = 16 ∨ i - 5 * j = 31) ∧ w = capD' i j ∨ (i, j) ∈ T ∧ w = capO i j}
```

Uses: [`UniquePolytopes.Challenge.capX`](#def-uniquepolytopes-challenge-capx), [`UniquePolytopes.Challenge.capO`](#def-uniquepolytopes-challenge-capo), [`UniquePolytopes.Challenge.capD`](#def-uniquepolytopes-challenge-capd), [`UniquePolytopes.Challenge.capX'`](#def-uniquepolytopes-challenge-capx-prime), [`UniquePolytopes.Challenge.capD'`](#def-uniquepolytopes-challenge-capd-prime).

<a id="def-uniquepolytopes-challenge-points"></a>
**`UniquePolytopes.Challenge.points`** (line 176). The points `v_t = (v_t, 0)`, `u_r = (0, v_r)` and the caps.

```lean
def UniquePolytopes.Challenge.points : {n : ℕ} → Finset (ZMod n × ZMod n) → Set (Fin 4 → ℝ) :=
fun {n : ℕ} (T : Finset (ZMod n × ZMod n)) ↦
  {x : Fin 4 → ℝ | (∃ (t : ZMod n), x = pair (vertex t) 0) ∨ (∃ (r : ZMod n), x = pair 0 (vertex r)) ∨ x ∈ caps T}
```

Uses: [`UniquePolytopes.Challenge.caps`](#def-uniquepolytopes-challenge-caps), [`UniquePolytopes.Challenge.pair`](#def-uniquepolytopes-challenge-pair), [`UniquePolytopes.Challenge.vertex`](#def-uniquepolytopes-challenge-vertex).

<a id="def-uniquepolytopes-challenge-allowed"></a>
**`UniquePolytopes.Challenge.Allowed`** (line 180). The sets `T` that the paper allows: the residues of all cells of `T` are odd numbers from `37` to `n - 11`.

```lean
def UniquePolytopes.Challenge.Allowed : {n : ℕ} → Finset (ZMod n × ZMod n) → Prop :=
fun {n : ℕ} (T : Finset (ZMod n × ZMod n)) ↦ ∀ s ∈ T, ∃ (r : ℕ), Odd r ∧ 37 ≤ r ∧ r + 11 ≤ n ∧ s.1 - 5 * s.2 = ↑r
```

## 4. Commit, toolchain and versions

| What | Value |
|---|---|
| Repository | https://github.com/latitude441/unique-polytopes-lean |
| Release tag | `unique-polytopes-v1` |
| Lean toolchain | `leanprover/lean4:v4.36.0-rc1` |
| Mathlib | `957aaac3eedba59f06dde6e25469a7a0c556097c` |

All packages, from `lake-manifest.json`:

| Package | Commit |
|---|---|
| mathlib | `957aaac3eedba59f06dde6e25469a7a0c556097c` |
| plausible | `c2d7840c65673533e15b499f25beecdc6227f7d8` |
| LeanSearchClient | `9d39f9bb0c30aa2f6200808805ff16e6ce950890` |
| importGraph | `19a8e822bfeace1ae4e090045aad81e0c930e6cf` |
| proofwidgets | `eef6bb95363c38103535ac2df08b6bb141f0a764` |
| aesop | `29c64c56cc38211d39b306db2df11701e3d3de11` |
| Qq | `6d26f8bb4b2bb78f929ad160feac508866821316` |
| batteries | `8e746d768c73b716c7d4bc07bd8e73f2a75bdb60` |
| Cli | `34d2efffcb6dc8d5f3537cf6a7f88bfaa999ec49` |

**The commit of this release.** A file cannot contain the hash of its own commit. So the hash is not here, and you check it in two steps.

1. Ask git for the commit of the tag. This is the exact commit of the release. Write it down when you cite a check. If the paper or an archive record of the release prints a hash, compare the two:

```bash
git rev-parse 'unique-polytopes-v1^{commit}'
```

2. Compare the files with this guide. This guide lies outside the two folders of Lean files, so it can hold their hashes. The command must print exactly the lines below:

```bash
for f in check.sh lakefile.toml lake-manifest.json lean-toolchain Library UniquePolytopes; do echo "$(git rev-parse "unique-polytopes-v1:$f")  $f"; done
```

```text
6a27f8ac97ecca6289c488517260ce28acc816bb  check.sh
313d59cb42603aea5cacb3532c2ba69be01e3716  lakefile.toml
4447f614203d2ed55c1f504c0b475e279dd1ddb9  lake-manifest.json
2afd38716ad6182657562d3dac3c98461c1385f2  lean-toolchain
6ed28c5ca04498b92b77934d4903593361606065  Library
a5f75008cf56c3b6ea98b3699952cc10e1bcb43c  UniquePolytopes
```

These hashes cover the Lean files, the settings and the check script. This guide (three files `VERIFY*.md`), `README.md`, `CITATION.cff` and the licences are covered by the commit hash only.

If step 2 agrees, the Lean files, the settings and the check script are the ones that this guide describes, whatever the commit is. Run it before you build. If only step 1 fails, the tag was moved
or a different revision was cited; `git log --oneline unique-polytopes-v1` and the changes of this file show what is new. A later revision gets a new tag (`-v2`, `-v3`); a published tag is not moved.

## 5. How to repeat the check

You need Linux or macOS, `git`, `curl`, `bash` and [elan](https://github.com/leanprover/elan). elan installs the Lean version that `lean-toolchain` names. The optional comparison at the end of this section also needs `python3`, Linux and the program `bwrap` (package `bubblewrap`).

```bash
git clone https://github.com/latitude441/unique-polytopes-lean
cd unique-polytopes-lean
git checkout unique-polytopes-v1
# now compare the hashes of Section 4
lake exe cache get                          # compiled Mathlib
bash check.sh UniquePolytopes
```

The last line must be `CHECK PASS: UniquePolytopes`. The script builds the paper and its library, lists the axioms of 195 theorems, and compares the list with `UniquePolytopes/AXIOMS.txt`. The script prints the number 196 and the list has 196 lines, because `ShortProofs.Slack.toric_vertices_le` is in two columns of `CLAIMS.tsv`.

**What it costs.** With a compiled Mathlib, `check.sh` took 197 seconds on a shared machine with 32 processors (all files of this repository compiled); the build folder had between 1.5 and 1.8 GB in our tests. On top of this: `lake exe cache get` took about one minute from an empty folder in a test (9,072 files, 7.3 GB on disk), and the Lean toolchain has 3.1 GB.

**Look at one theorem yourself.** This prints the type, the statement and the axioms from the compiled files:

```bash
cat > .lake/look.lean <<'EOF'
import UniquePolytopes.Solution
#check @UniquePolytopes.Solution.theorem_1_1
#print UniquePolytopes.Challenge.Theorem_1_1
#print axioms UniquePolytopes.Solution.theorem_1_1
EOF
lake env lean .lake/look.lean
```

**Optional: compare the solution with the challenge.** `check.sh` does not need this step. The Lean toolchain has a program for this, `lake comparator`. It checks that each main theorem of `Solution.lean` has exactly the statement in
`Challenge.lean`, that it uses only the three standard axioms, and that the kernel of Lean accepts the whole proof again from an export. The first file below states the main theorems again, from `Challenge.lean` only, without a proof.
The `sorry` in it is the place of the proof that the solution must give.

```bash
mkdir -p .lake/compare
cat > .lake/compare/VerifyChallenge.lean <<'EOF'
import UniquePolytopes.Challenge
theorem UniquePolytopes.Solution.theorem_1_1 : UniquePolytopes.Challenge.Theorem_1_1 := sorry
theorem UniquePolytopes.Solution.theorem_1_2 : UniquePolytopes.Challenge.Theorem_1_2 := sorry
theorem UniquePolytopes.Solution.theorem_1_4 : UniquePolytopes.Challenge.Theorem_1_4 := sorry
theorem UniquePolytopes.Solution.theorem_1_5_a : UniquePolytopes.Challenge.Theorem_1_5_a := sorry
theorem UniquePolytopes.Solution.theorem_1_5_b : UniquePolytopes.Challenge.Theorem_1_5_b := sorry
theorem UniquePolytopes.Solution.theorem_3_4 : UniquePolytopes.Challenge.Theorem_3_4 := sorry
EOF
cat > .lake/compare/comparator.json <<'EOF'
{"challenge_module": "VerifyChallenge", "solution_module": "UniquePolytopes.Solution",
 "theorem_names": ["UniquePolytopes.Solution.theorem_1_1", "UniquePolytopes.Solution.theorem_1_2", "UniquePolytopes.Solution.theorem_1_4", "UniquePolytopes.Solution.theorem_1_5_a", "UniquePolytopes.Solution.theorem_1_5_b", "UniquePolytopes.Solution.theorem_3_4"],
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}
EOF
KERNEL="Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
THEOREMS="$(sed -n 's/^theorem \([^ ]*\) .*/\1/p' .lake/compare/VerifyChallenge.lean | tr '\n' ' ')"
BIN="$(dirname "$(elan which lean)")"
lake env lean -o .lake/compare/VerifyChallenge.olean .lake/compare/VerifyChallenge.lean
export LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/.lake/compare"
"$BIN/leanexport" VerifyChallenge -- $KERNEL $THEOREMS > .lake/compare/VerifyChallenge.ndjson
"$BIN/leanexport" UniquePolytopes.Solution -- $KERNEL $THEOREMS > .lake/compare/Solution.ndjson
unset LEAN_PATH
lake comparator --config .lake/compare/comparator.json --challenge-from-export .lake/compare/VerifyChallenge.ndjson --solution-from-export .lake/compare/Solution.ndjson
```

Our run ended with the line `Your solution is okay!`, after 146 seconds: the statements and the axioms of the 6 theorems agree, and the kernel of Lean accepted the whole export. We also gave the program two false inputs, a challenge with one changed statement and a solution that uses `sorry`; it refused both. In this Lean version `lake comparator` runs on Linux only and needs the program `bwrap` (package `bubblewrap`). Our machine has no `bwrap`, so we ran it with the option `--inadvisably-no-sandbox`. Lean then prints that the run is not trustworthy, because the sandbox protects the verdict against hostile files. Run it with the sandbox, as above. The exports need 0.7 GB of disk.

**Optional: run the kernel again on the compiled files.**

```bash
lake env bash -c 'find Library UniquePolytopes -name "*.lean" | while read -r f; do [ -d "${f%.lean}" ] || echo "${f%.lean}"; done | tr / . | sort > .lake/modules.txt
  xargs -P 4 -I{} sh -c "leanchecker {} > /dev/null 2>&1 || echo FAIL {}" < .lake/modules.txt | tee .lake/failed.txt
  echo "$(wc -l < .lake/modules.txt) modules checked, $(wc -l < .lake/failed.txt) failed"'
```

Our run ended with `190 modules checked, 0 failed`, in 228 seconds with twelve processes. Give `leanchecker` one module in each call: in this Lean version a call that checks two or more modules crashed in our tests (exit code 139), also for two modules that pass one by one. A name stands for all modules that begin with it. So the command leaves out `UniquePolytopes/Remarks.lean`, whose name stands for the whole folder `Remarks/`; this file only imports other modules, and a copy of it under another name passes.

This is the same kernel, not an independent one. It finds a file in which something other than the kernel put a theorem.

## 6. What this does not show

**No program checks the meaning.** Lean shows that the statements above follow from the definitions above. Whether they say what the paper says is a question for a reader. `CORRESPONDENCE.md` and `SpecificationAudit.md` are our answer; they are not a proof.

**Text without a Lean statement.**

- Remark 1.3, parts (a) and (b): there is no Lean proof here. The paper names a companion paper for them, except for part (b) with `d = 4`. That case follows from Proposition 11.6, which is proved here (`UniquePolytopes.field_count_four`); the step from it is the lemma `UniquePolytopes.Remark13.unique_dim_four`, and no separate reader compared this lemma with the print.
- After Proposition 12.8: the remark that `Z` has only points that are not equivalent to `p` near `p` has no statement of its own.
- After Proposition 12.9: the sentences on published results (the classification of the 4-polytopes with a toric slack ideal; finitely many types in each dimension) are citations.
- Section 1: the eleven known types have at most nine vertices. This is a fact of a cited table. The theorem on the list does not use it.
- Section 1, the idea: the recurrence with one number `κ` is proved for the closed polygon of each realization of `P_{n,T}` and for the open chain. For the open chain the caps of Proposition 9.1 are a hypothesis; that the polytopes of the paper have these caps is not a part of that theorem.
- Section 1: seven types in the list of Shephard are not pyramids and satisfy (1.1) with equality. This is a fact of the same cited table.
- The drawings. For Figure 12.3 the statements of the caption are proved; the names of these theorems have the number 12.1 (`figure_12_1_caption` and three others). That the conditions on `w_1` and `w_2` give (12.3) and (12.5) is not part of that theorem.
- The steps inside a printed proof have no entry of their own.

**Published theorems that are assumed.** Several entries of `VERIFY-STATEMENTS.md` have them, all on remarks and on the text without a number: the comparison in Remark 1.3 (Padrol, Philippe and Santos, Theorem 1.1), the dimensions at most three (Adiprasito and Ziegler, Section 1), the large dimensions (Adiprasito and Ziegler, Theorem II; McMullen, Theorem 5.2 and Section 6), and the positive semidefinite rank (Gouveia, Pashkovich, Robinson and Thomas, Theorem 4.1 and Section 1). If one of them were false, the entry that uses it would show nothing. No main theorem and no numbered statement uses them.

**The readers were AI systems.** The Lean statements and proofs were written by AI systems. The "reader verdicts" in the comments and in `CORRESPONDENCE.md` are from separate AI readers. This repository has no record of a check of the statements by a person.

**Examples.** The assumptions can be satisfied. `UniquePolytopes.Remarks.smallest_example` and `UniquePolytopes.Remarks.simplicial_six_isolated` give a counterexample to (1.1) and isolated polytopes (simplicial, with six vertices). `DefinitionsAgree.lean` shows that twelve definitions of `Challenge.lean` are the same as definitions of `Library/`. The two definitions of a pyramid agree for polytopes (`UniquePolytopes.Solution.isPyramid_iff`). `HasRealizationOver` and `InfinitelyManyTypes` have no such pair in that file: `Challenge.lean` is the only place that defines them for the main theorems.

**A standard fact that is used in the reading only.** Proposition 12.8 (b) uses the Krull dimension of a local ring. The paper uses the largest dimension of a component through the point. That the two numbers agree is standard commutative algebra and is not proved here.

**Where Lean and print differ.**

- *Projectively unique* has two forms in the literature. The Lean form, with labels, is the form of the paper. It implies the form without labels. So the theorems that give such polytopes are true in both forms. Lemma 2.1, Proposition 12.8 (a) and Proposition 12.9 (a) assume the notion, and there Lean covers the form with labels only.
- Theorem 1.2 follows the printed proof. For Proposition 12.9 (b) the main Lean proof is not the printed one; there is a second proof along the printed one (`ShortProofs/`).
- `prop_slack_not` (Proposition 12.9 (b)) has the condition `193 ≤ t`. The printed statement, for each `t ≥ 1`, is `ShortProofs.Slack.prop_slack_not_printed`.
- Some Lean theorems state less than the printed text by themselves, for example `remark_12_4`, `prop_acncount`, `flag_exact`, `every_integer`, `least_example`, `small_example`, `smallest_family_member`, `prop_slack_not`, `recurrence_parabola_polygon`, `caps_force_two`, `table_10_1`, `least_count`, `least_f0`, `pair_qualifies`, `free_sum_facets`, `not_proportional`, `figure_12_1`, `figure_12_1_frame`, `Occurs.product`, `Occurs.pyramid`, `Occurs.sum`. The notes in `VERIFY-STATEMENTS.md` say for each what is missing and, where there is one, which other theorem has it. Some of these theorems are only steps of a printed proof.
- The polytope that is compared with the given one (in *projectively unique*, and the realization over `L` in Theorem 1.4) lies in the same `ℝ^d` in Lean, and its vertices have names in a type of Lean's lowest universe. Nothing is lost: a `d`-polytope spans a space of dimension `d`, and it has finitely many vertices, so one can use numbers as names.

**What the check of the proofs trusts.** The kernel of Lean, the three standard axioms, Mathlib's definitions, and the compiled Mathlib files that `lake exe cache get` downloads. To remove the last point, build Mathlib yourself (`lake build` without the cache step; this takes hours).
