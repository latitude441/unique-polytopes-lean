# Verification guide: *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*

This guide says, for each theorem of the paper, what Lean has proved and how you can check it yourself. It is for release `unique-polytopes-v2.5`.
The repository is https://github.com/latitude441/unique-polytopes-lean. The statements and the axiom lists below were printed by Lean from the compiled files. `CORRESPONDENCE.md` compares each statement with the printed text.
The numbers and the quotations are those of the version of the paper dated December 2026, version 2 ([10.5281/zenodo.25703393](https://doi.org/10.5281/zenodo.25703393) is the DOI of all versions; it leads to the newest one that is published).

What you must trust, and what you need not:

- **Read these.** The statement of a theorem and the definitions that it uses. Lean cannot tell you if they say what the paper says. For the main theorems all of this
  is in one file, `UniquePolytopes/Challenge.lean`, which imports Mathlib only.
- **You need not read the proofs.** Lean checks them. Section 5 has the commands, and an independent comparison of `Challenge.lean` with `Solution.lean`.

| Section | Content |
|---|---|
| 1 | The main theorems (12): Theorem 1.1 and the other eleven theorems of `Challenge.lean`, with Theorem 1.1 of version 1 |
| 2 | The other statements of the paper: a pointer to `VERIFY-STATEMENTS.md` and `VERIFY-ADDED.md` |
| 3 | The definitions that the main theorems use; the others are in `VERIFY-DEFINITIONS.md` |
| 4 | Commit, toolchain and versions |
| 5 | How to repeat the check |
| 6 | What this does not show |

## 1. The main theorems

### Theorem 1.1

**Informal statement.** (printed text)

> Let $d\ge4$. For each $N\ge105+(d-4)$ there is a projectively unique $d$-polytope with exactly $N$ vertices, and all its vertices have rational coordinates.
> Hence there are infinitely many combinatorial types of projectively unique $d$-polytopes.

**Lean theorem** `UniquePolytopes.Solution.theorem_1_1` (file `UniquePolytopes/Solution.lean`):

```lean
theorem UniquePolytopes.Solution.theorem_1_1 : UniquePolytopes.Challenge.Theorem_1_1

def UniquePolytopes.Challenge.Theorem_1_1 : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    (∀ (N : ℕ),
        105 + (d - 4) ≤ N →
          ∃ (v : Fin N → Fin d → ℝ),
            UniquePolytopes.Challenge.IsPolytope v ∧
              UniquePolytopes.Challenge.ProjectivelyUnique v ∧ ∀ (i : Fin N) (k : Fin d), ∃ (q : ℚ), v i k = ↑q) ∧
      UniquePolytopes.Challenge.InfinitelyManyTypes fun {ι : Type} (v : ι → Fin d → ℝ) ↦
        UniquePolytopes.Challenge.ProjectivelyUnique v
```

```text
'UniquePolytopes.Solution.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**The same theorem in other forms.**

**Lean theorem** `UniquePolytopes.RationalVertexNumbers.theorem_1_1` (file `UniquePolytopes/RationalVertexNumbers.lean`):

```lean
theorem UniquePolytopes.RationalVertexNumbers.theorem_1_1 (d : ℕ) (hd : 4 ≤ d) :
  (∀ (N : ℕ),
      105 + (d - 4) ≤ N →
        ∃ (v : Fin N → Fin d → ℝ),
          UniquePolytopes.Challenge.IsPolytope v ∧
            UniquePolytopes.Challenge.ProjectivelyUnique v ∧ ∀ (i : Fin N) (k : Fin d), ∃ (q : ℚ), v i k = ↑q) ∧
    UniquePolytopes.Challenge.InfinitelyManyTypes fun {ι : Type} (v : ι → Fin d → ℝ) ↦
      UniquePolytopes.Challenge.ProjectivelyUnique v ∧ ∀ (i : ι) (k : Fin d), ∃ (q : ℚ), v i k = ↑q
```

```text
'UniquePolytopes.RationalVertexNumbers.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Lean theorem** `UniquePolytopes.RationalVertexNumbers.rational_every_number` (file `UniquePolytopes/RationalVertexNumbers.lean`):

```lean
theorem UniquePolytopes.RationalVertexNumbers.rational_every_number (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : 105 + (d - 4) ≤ N) :
  ∃ (v : Fin N → Fin d → ℝ),
    UniquePolytopes.Challenge.IsPolytope v ∧
      UniquePolytopes.Challenge.ProjectivelyUnique v ∧ ∀ (i : Fin N) (k : Fin d), ∃ (q : ℚ), v i k = ↑q
```

```text
'UniquePolytopes.RationalVertexNumbers.rational_every_number' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `105 + (d - 4) ≤ N` (named `hN`)

**Lean theorem** `UniquePolytopes.RationalVertexNumbers.rational_every_number_four` (file `UniquePolytopes/RationalVertexNumbers.lean`):

```lean
theorem UniquePolytopes.RationalVertexNumbers.rational_every_number_four (N : ℕ) (hN : 105 ≤ N) :
  ∃ (v : Fin N → Fin 4 → ℝ),
    UniquePolytopes.Challenge.IsPolytope v ∧
      UniquePolytopes.Challenge.ProjectivelyUnique v ∧ ∀ (i : Fin N) (k : Fin 4), ∃ (q : ℚ), v i k = ↑q
```

```text
'UniquePolytopes.RationalVertexNumbers.rational_every_number_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `105 ≤ N` (named `hN`)

**Lean theorem** `UniquePolytopes.AsPrinted.first_sentence` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.first_sentence : UniquePolytopes.AsPrinted.FirstSentence

def UniquePolytopes.AsPrinted.FirstSentence : Prop :=
∀ (d N : ℕ),
  4 ≤ d →
    105 + (d - 4) ≤ N →
      ∃ (P : Set (Fin d → ℝ)),
        UniquePolytopes.AsPrinted.IsPolytope P ∧
          UniquePolytopes.AsPrinted.ProjectivelyUnique P ∧
            (UniquePolytopes.AsPrinted.Vertices P).ncard = N ∧
              ∀ v ∈ UniquePolytopes.AsPrinted.Vertices P, ∀ (i : Fin d), ∃ (q : ℚ), v i = ↑q
```

```text
'UniquePolytopes.AsPrinted.first_sentence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.AsPrinted.second_sentence` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.second_sentence : UniquePolytopes.AsPrinted.SecondSentence

def UniquePolytopes.AsPrinted.SecondSentence : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∃ (P : ℕ → Set (Fin d → ℝ)),
      (∀ (k : ℕ), UniquePolytopes.AsPrinted.IsPolytope (P k) ∧ UniquePolytopes.AsPrinted.ProjectivelyUnique (P k)) ∧
        ∀ (j k : ℕ),
          j ≠ k → IsEmpty (UniquePolytopes.AsPrinted.FaceLattice (P j) ≃o UniquePolytopes.AsPrinted.FaceLattice (P k))
```

```text
'UniquePolytopes.AsPrinted.second_sentence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**The principal definitions, in words.** They are those of `Challenge.lean`, as in the next entry. The coordinates of the vertices are rational if each `v i k` is the image of a rational number `q`.

**Definitions of the project:** [`UniquePolytopes.Challenge.Theorem_1_1`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-challenge-theorem-1-1), [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.InfinitelyManyTypes`](#def-uniquepolytopes-challenge-infinitelymanytypes), [`UniquePolytopes.Challenge.ProjectivelyUnique`](#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.CombEquiv`](#def-uniquepolytopes-challenge-combequiv), [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso), [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface), [`UniquePolytopes.Challenge.IsProjIso`](#def-uniquepolytopes-challenge-isprojiso).

The two theorems of `AsPrinted.lean` have definitions of their own, with sets in place of lists. **Definitions of the project:** [`UniquePolytopes.AsPrinted.FirstSentence`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-firstsentence), [`UniquePolytopes.AsPrinted.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-projectivelyunique), [`UniquePolytopes.AsPrinted.IsPolytope`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-ispolytope), [`UniquePolytopes.AsPrinted.Vertices`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-vertices), [`UniquePolytopes.AsPrinted.FaceLattice`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-facelattice), [`UniquePolytopes.AsPrinted.lift`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-lift), [`UniquePolytopes.AsPrinted.IsFace`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-isface), [`UniquePolytopes.AsPrinted.projMap`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-projmap), [`UniquePolytopes.AsPrinted.SecondSentence`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-secondsentence).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- "Rational coordinates" is: each coordinate of each vertex is the image of a rational number. Projective uniqueness is among all real polytopes.
- `Theorem_1_1` of `Challenge.lean` is the printed theorem, and `UniquePolytopes.Solution.theorem_1_1` proves it. `RationalVertexNumbers.theorem_1_1` says a little more than the print: the infinitely many types have rational vertices too.
- `AsPrinted.lean` has the theorem once more, with sets in place of lists of vertices: `first_sentence` and `second_sentence`. There a polytope is the convex hull of a finite set, a vertex is an extreme point, and the face lattice is the set of all faces ordered by inclusion. An AI system wrote this text from the printed theorem before it had read the Lean statements of `Library/Rational/`, and Lean proved it from `RatPU.rational_every_vertex_number_all_dim`. No separate reader has compared this text or `Theorem_1_1` with the print.
- A separate AI reader read the two library theorems `RatPU.rational_every_vertex_number` and `RatPU.rational_every_vertex_number_all_dim` and their definitions without the paper and without the proofs, and compared them with the first sentence in words: FAITHFUL for both. `rational_every_number_four` and `rational_every_number` are these theorems for the definitions of `Challenge.lean`.
- `Theorem_1_1_version_1` of `Challenge.lean` is the theorem of version 1 of the paper, with $N\ge384+(d-4)$ and no statement on the coordinates. `first_version` shows that the present theorem implies it. The next entry has it.
- Credit: the integer grid, the functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler, *Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3. Here the roles of vertices and facets are exchanged, as in Section 14 of the paper.

**Hand proof** (the proof in words): the first comments of `UniquePolytopes/Solution.lean`, `UniquePolytopes/RationalVertexNumbers.lean` and `UniquePolytopes/AsPrinted.lean`, then the comments before the two theorems of `Library/Rational/Main.lean`, and the comments before `partA_proved`, `partB_dual_proved`, `B0_adm`, `partB_finite_proved` and `partB_family_proved` in the other files of `Library/Rational/`.

**Commit and toolchain.** Release `unique-polytopes-v2.5` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

### Theorem 1.1 of version 1 of the paper

**Informal statement.** (printed text of version 1; the present text says after Theorem 1.1 that the first proof gives this for $d=4$)

> Let $d\ge4$. For each $N\ge384+(d-4)$ there is a projectively unique $d$-polytope with exactly $N$ vertices.
> Hence there are infinitely many combinatorial types of projectively unique $d$-polytopes.

**Lean theorem.** `UniquePolytopes.Solution.theorem_1_1_version_1` (file `UniquePolytopes/Solution.lean`). Names for the same printed entry in the terms of `Library/`: `UniquePolytopes.thm_main`.

**Exact statement**, printed by Lean:

```lean
theorem UniquePolytopes.Solution.theorem_1_1_version_1 : UniquePolytopes.Challenge.Theorem_1_1_version_1

def UniquePolytopes.Challenge.Theorem_1_1_version_1 : Prop :=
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
'UniquePolytopes.Solution.theorem_1_1_version_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`

**Note.** A projectively unique polytope is one for which every isomorphism of its face lattice with that of another polytope is induced by a projective map (the form with labels). It implies the form without labels.

**Hand proof** (the proof in words): the first comment of `UniquePolytopes/Solution.lean` (the deduction), then the first comments of `UniquePolytopes/Statements.lean` and `Library/PaperForms/MainTheorems.lean` (entry thm_main), and of `Library/LinkedCaps/Main.lean` (the polytopes and the pyramids).

**Commit and toolchain.** Release `unique-polytopes-v2.5` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

### Theorem 1.2

**Informal statement.** (printed text)

> Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(4-\varepsilon)N}$ projectively unique
> $d$-polytopes with exactly $N$ vertices, no two of them combinatorially equivalent.

**Lean theorem.** `UniquePolytopes.Solution.theorem_1_2` (file `UniquePolytopes/Solution.lean`). Names for the same printed entry in the terms of `Library/`: `UniquePolytopes.count_four`.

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
                ↑N ^ ((4 - ε) * ↑N) ≤ ↑K ∧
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

**Note.** The power is the power of real numbers. This statement has two proofs. `theorem_1_2` follows from Remark 1.3 (b), whose exponent `d(⌊d/2⌋ - 1)` is at least 4. The printed proof takes pyramids over the `4`-polytopes of Proposition 11.6; it is `UniquePolytopes.count_four` in `UniquePolytopes/Separate.lean`, and the last line of that file checks that the two statements are the same.

**Hand proof** (the proof in words): the first comment of `UniquePolytopes/Solution.lean` (the deduction), then the first comments of `Library/CapsAllDims/Main.lean` (entry count_dim). The printed proof in words is the first comment of `UniquePolytopes/Remarks/CountFour.lean`.

**Commit and toolchain.** Release `unique-polytopes-v2.5` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

### Remark 1.3 (a)

**Informal statement.** (printed text)

> The following bounds are [CU, Theorems 1.2 and 1.1], in this order. The proofs there do not use the present paper. Here we prove only the case $d=4$ of part (b), which is the case $d=4$ of Theorem 1.2. None of our proofs uses any other case of the two bounds. Let $d\ge4$.
>
> **(a)** For each $N\ge d+15$ there is a projectively unique $d$-polytope with exactly $N$ vertices. For $d=4$ this is each $N\ge19$.
>
> **(b)** Let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices, no two of them combinatorially equivalent.
>
> We do not claim that the constant $d(\lfloor d/2\rfloor-1)$ in (b) is the best possible. The bound $d+15$ in (a) is not the best possible for $d\ge8$: then each $N\ge d+1$ occurs [CU, Proposition 7.3]. For $d=4$ see question (1) in Section 13.
>
> For $d=4$ we compare the bound $N^{(4-\varepsilon)N}$ of Theorem 1.2 with a published lower bound for the number of all $4$-polytopes. There are at least $(N!)^{2-o(1)}$ labelled types of $4$-polytopes with $N$ vertices [Padrol, Philippe and Santos 2024, Theorem 1.1].
> Each type has at most $N!$ labellings, so this gives at least $N^{(1-\varepsilon)N}$ types without labels for all sufficiently large $N$. Our types are counted without labels too. So for $d=4$ the exponent $4$ in Theorem 1.2 is larger than the exponent $1$ of this bound for all types. These are comparisons of lower bounds. They do not say that the projectively unique types are a positive proportion of all types.

**Lean theorem.** `UniquePolytopes.Solution.remark_1_3_a` (file `UniquePolytopes/Solution.lean`). The same statement with its proof: `UniquePolytopes.VertexNumbers.every_number` (file `UniquePolytopes/VertexNumbers.lean`); `VERIFY-ADDED.md` has the notes on it, in the entry on question (1) of Section 13.

**Exact statement**, printed by Lean:

```lean
theorem UniquePolytopes.Solution.remark_1_3_a : UniquePolytopes.Challenge.Remark_1_3_a

def UniquePolytopes.Challenge.Remark_1_3_a : Prop :=
∀ (d : ℕ), 4 ≤ d → ∀ (N : ℕ), d + 15 ≤ N → ∃ (v : Fin N → Fin d → ℝ), IsPolytope v ∧ ProjectivelyUnique v
```

**The principal definitions, in words.** A `d`-polytope is given by the list `v` of its vertices in `ℝ^d` (`IsPolytope`): no point of the list is in the convex hull of the others, and the points do not all lie in one hyperplane. A face is given by the set of its vertices (`IsFace`): the vertices where an affine function is 0 that is `≥ 0` at all of them. Two polytopes are combinatorially equivalent (`CombEquiv`) if a bijection of the vertices carries faces to faces in both directions (`IsCombIso`). The list is projectively unique (`ProjectivelyUnique`) if each such bijection to the vertices of any other polytope comes from a projective map (`IsProjIso`). A projective map is written as an invertible linear map of `ℝ × ℝ^d` that carries each `(1, vertex)` to a positive multiple of `(1, image vertex)`.

**All definitions of the statement.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`UniquePolytopes.Challenge.ProjectivelyUnique`](#def-uniquepolytopes-challenge-projectivelyunique): `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.
- [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`UniquePolytopes.Challenge.IsProjIso`](#def-uniquepolytopes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

**`#print axioms`:**

```text
'UniquePolytopes.Solution.remark_1_3_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `d + 15 ≤ N`

**Note.** This entry is part (a). The paper cites another paper for it and prints no proof; the Lean proof has no hypothesis. The sentence for `d = 4` is the case `d = 4`. The releases up to `unique-polytopes-v2.4` had the bound `d + 17` of an earlier text of the paper here; `UniquePolytopes.thm_strong_hub` still has it. The paper cites the sentence on `d ≥ 8` too; it has no Lean statement in this repository.

**Hand proof** (the proof in words): the first comment of `UniquePolytopes/Solution.lean` (the deduction), then the first comment of `UniquePolytopes/VertexNumbers.lean` (19 and 20 vertices, and the join of the cases) and the first comments of `Library/TwentyOne/Main.lean` (the polytopes with 21 and 22 vertices) and `Library/Hub/Main.lean` (the family for the larger numbers and the pyramids).

**Commit and toolchain.** Release `unique-polytopes-v2.5` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

### Remark 1.3 (b)

**Informal statement.** (printed text)

> The following bounds are [CU, Theorems 1.2 and 1.1], in this order. The proofs there do not use the present paper. Here we prove only the case $d=4$ of part (b), which is the case $d=4$ of Theorem 1.2. None of our proofs uses any other case of the two bounds. Let $d\ge4$.
>
> **(a)** For each $N\ge d+15$ there is a projectively unique $d$-polytope with exactly $N$ vertices. For $d=4$ this is each $N\ge19$.
>
> **(b)** Let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices, no two of them combinatorially equivalent.
>
> We do not claim that the constant $d(\lfloor d/2\rfloor-1)$ in (b) is the best possible. The bound $d+15$ in (a) is not the best possible for $d\ge8$: then each $N\ge d+1$ occurs [CU, Proposition 7.3]. For $d=4$ see question (1) in Section 13.
>
> For $d=4$ we compare the bound $N^{(4-\varepsilon)N}$ of Theorem 1.2 with a published lower bound for the number of all $4$-polytopes. There are at least $(N!)^{2-o(1)}$ labelled types of $4$-polytopes with $N$ vertices [Padrol, Philippe and Santos 2024, Theorem 1.1].
> Each type has at most $N!$ labellings, so this gives at least $N^{(1-\varepsilon)N}$ types without labels for all sufficiently large $N$. Our types are counted without labels too. So for $d=4$ the exponent $4$ in Theorem 1.2 is larger than the exponent $1$ of this bound for all types. These are comparisons of lower bounds. They do not say that the projectively unique types are a positive proportion of all types.

**Lean theorem.** `UniquePolytopes.Solution.remark_1_3_b` (file `UniquePolytopes/Solution.lean`). Names for the same printed entry in the terms of `Library/`: `UniquePolytopes.thm_strong_dim`.

**Exact statement**, printed by Lean:

```lean
theorem UniquePolytopes.Solution.remark_1_3_b : UniquePolytopes.Challenge.Remark_1_3_b

def UniquePolytopes.Challenge.Remark_1_3_b : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (ε : ℝ),
      0 < ε →
        ∃ (N₀ : ℕ),
          ∀ (N : ℕ),
            N₀ ≤ N →
              ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
                ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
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
'UniquePolytopes.Solution.remark_1_3_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `0 < ε`

**Note.** This entry is part (b). The paper cites another paper for it and prints a proof for `d = 4` only (Proposition 11.6); the Lean proof has no hypothesis. In the Lean text `d / 2` between natural numbers is the quotient without remainder, `⌊d/2⌋`.

**Hand proof** (the proof in words): the first comment of `UniquePolytopes/Solution.lean` (the deduction), then the first comments of `Library/CapsAllDims/Main.lean` (entry count_dim).

**Commit and toolchain.** Release `unique-polytopes-v2.5` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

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

**Commit and toolchain.** Release `unique-polytopes-v2.5` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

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

**Commit and toolchain.** Release `unique-polytopes-v2.5` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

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

**Commit and toolchain.** Release `unique-polytopes-v2.5` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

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

**Note.** "A set of cells as above" in the print is the condition `Allowed T`. It is the source of Theorem 1.1 of version 1, so it is in this list.

**Hand proof** (the proof in words): the first comments of `UniquePolytopes/Statements.lean` (entry thm_PnT) and `Library/PaperForms/CapTable.lean`, and of the files in `Library/LinkedCaps/`.

**Commit and toolchain.** Release `unique-polytopes-v2.5` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

### Theorem 12.13 (a)

**Informal statement.** (printed text)

> (a) Let $g_1,\dots,g_r$ be polynomials in $n$ unknowns with rational coefficients, and let $c\in\mathbb R^n$ be an isolated point of the set of their real common zeros. For each $N$ there is a projectively unique $4$-polytope with more than $N$ vertices, not a pyramid, such that for each choice of the five vertices and of the tree the normalized system at $p$ is locally isomorphic to the system $g_1=\dots=g_r=0$ at $c$.

**Lean theorem.** `UniquePolytopes.Solution.theorem_12_13_a` (file `UniquePolytopes/Solution.lean`). Names for the same printed entry in the terms of `Library/`: `PT4.Ger.germ_zero`.

**Exact statement**, printed by Lean:

```lean
theorem UniquePolytopes.Solution.theorem_12_13_a : UniquePolytopes.Challenge.Theorem_12_13_a

def UniquePolytopes.Challenge.Theorem_12_13_a : Prop :=
∀ (n r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ),
  IsIsolatedZero g c →
    ∀ (N : ℕ),
      ∃ (ι : Type) (x : Fintype ι) (v : ι → Fin 4 → ℝ),
        N < Fintype.card ι ∧
          IsPolytope v ∧
            ProjectivelyUnique v ∧
              ¬IsPyramid v ∧
                (∀ (a : Facet v → Fin (4 + 1) → ℝ),
                    AreFormVectors v a →
                      ∃ (b : Fin (4 + 1) → ι) (T : SimpleGraph (ι ⊕ Facet v)), IsNormalization v a b T) ∧
                  ∀ (a : Facet v → Fin (4 + 1) → ℝ) (b : Fin (4 + 1) → ι) (T : SimpleGraph (ι ⊕ Facet v)),
                    IsNormalization v a b T →
                      LocallyIsomorphic (normalizedSystem v a b T) (basePoint v a)
                        (fun (j : Fin r) ↦ (MvPolynomial.map (algebraMap ℚ ℝ)) (g j)) c
```

**The principal definitions, in words.** For a normalized system one chooses a form for each facet (`AreFormVectors`), five vertices whose vectors `(1, v i)` are a basis, and a spanning tree of the graph that joins a vertex and a facet if the vertex is not on the facet (`IsNormalization`). The unknowns of the system are the coordinates of a vector for each vertex and of a form for each facet. Its equations are the incidences, the given vectors of the five vertices, and the given values on the edges of the tree (`normalizedSystem`). The point `p` of the polytope is `basePoint`. `IsIsolatedZero g c` says that `c` is an isolated point of the set of the real common zeros of the polynomials `g j`. Two systems with marked solutions are locally isomorphic (`LocallyIsomorphic`) if quotients of real polynomials take the one point to the other and back, and are inverse bijections between the solutions at which the denominators `D` and `E` are units, over each commutative `ℝ`-algebra.

**All definitions of the statement.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`UniquePolytopes.Challenge.ProjectivelyUnique`](#def-uniquepolytopes-challenge-projectivelyunique): `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.
- [`UniquePolytopes.Challenge.IsPyramid`](#def-uniquepolytopes-challenge-ispyramid): `v` is a pyramid: some facet contains all vertices except one.
- [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet): The facets, as sets of vertices: the faces of dimension `d - 1`, that is, the faces `Z` for which the vectors `(1, v i)` with `i ∈ Z` span a space of dimension `d`.
- [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`UniquePolytopes.Challenge.IsProjIso`](#def-uniquepolytopes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`UniquePolytopes.Challenge.homVector`](#def-uniquepolytopes-challenge-homvector): The vector `(1, y)`.
- [`UniquePolytopes.Challenge.AreFormVectors`](#def-uniquepolytopes-challenge-areformvectors): `a F` is the coefficient vector of a form of the facet `F`, for each facet `F`: the form is `≥ 0` at all vectors `(1, v i)`, and it is `0` exactly at those of the vertices on `F`.
- [`UniquePolytopes.Challenge.nonincidenceGraph`](#def-uniquepolytopes-challenge-nonincidencegraph): The graph `Γ` whose nodes are the vertices and the facets: a vertex and a facet are joined if the vertex is not on the facet.
- [`UniquePolytopes.Challenge.IsNormalization`](#def-uniquepolytopes-challenge-isnormalization): The choices for a normalized system: a form `a F` for each facet, `d + 1` vertices `b s` whose vectors `(1, v (b s))` are linearly independent (so they are a basis; five vertices for `d = 4`), and a spanning tree `T` of the graph `Γ`.
- [`UniquePolytopes.Challenge.Equation`](#def-uniquepolytopes-challenge-equation): The names of the equations of the normalized system: the pairs of a vertex and a facet with the vertex on the facet, the coordinates of the `d + 1` chosen vertices, and the edges of the tree.
- [`UniquePolytopes.Challenge.unknownValue`](#def-uniquepolytopes-challenge-unknownvalue): The value `a'_F (x'_i)` of the unknown form of `F` at the unknown vector of `i`.
- [`UniquePolytopes.Challenge.normalizedSystem`](#def-uniquepolytopes-challenge-normalizedsystem): The normalized system: `a'_F (x'_i) = 0` if the vertex `i` is on `F`; `x'_i = (1, v i)` for the chosen vertices `i = b s`; and `a'_F (x'_i) = a_F (1, v i)` for the edges of the tree.
- [`UniquePolytopes.Challenge.basePoint`](#def-uniquepolytopes-challenge-basepoint): The solution `p` of the normalized system that belongs to the polytope: the vectors `(1, v i)` and the forms `a F`.
- [`UniquePolytopes.Challenge.IsIsolatedZero`](#def-uniquepolytopes-challenge-isisolatedzero): `c` is an isolated point of the set of the real common zeros of the polynomials `g j`.
- [`UniquePolytopes.Challenge.LocallyIsomorphic`](#def-uniquepolytopes-challenge-locallyisomorphic): The system `G = 0` at its solution `p` and the system `H = 0` at its solution `q` are locally isomorphic.

**`#print axioms`:**

```text
'UniquePolytopes.Solution.theorem_12_13_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `IsIsolatedZero g c`

**Note.** This entry is part (a). The print names the choice of the five vertices and of the tree. The Lean statement names the choice of the facet forms too, and it says also that there is a choice of the five vertices and of the tree for each choice of the forms, so that the last clause is not empty. The paper allows denominators that divide a power of `D`; in Lean the denominator is `D`, and one can take the power in place of `D`. No separate reader has compared this form with the print. A statement reader compared `germ_zero`, from which Lean proves it: SAME.

**Hand proof** (the proof in words): the comment of `germ_zero` in `UniquePolytopes/Remarks/LocalStructure.lean`; the first comment of `UniquePolytopes/Solution.lean` says how the two lists of definitions are compared.

**Commit and toolchain.** Release `unique-polytopes-v2.5` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

### Theorem 12.13 (b)

**Informal statement.** (printed text)

> (b) Conversely, let $P$ be a projectively unique $4$-polytope that is not a pyramid. Each normalized system of $P$ at $p$ is locally isomorphic to a system of polynomials with rational coefficients at an isolated point of its set of real zeros.

**Lean theorem.** `UniquePolytopes.Solution.theorem_12_13_b` (file `UniquePolytopes/Solution.lean`). Names for the same printed entry in the terms of `Library/`: `PT4.Ger.germ_conv`.

**Exact statement**, printed by Lean:

```lean
theorem UniquePolytopes.Solution.theorem_12_13_b : UniquePolytopes.Challenge.Theorem_12_13_b

def UniquePolytopes.Challenge.Theorem_12_13_b : Prop :=
∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ),
  IsPolytope v →
    ProjectivelyUnique v →
      ¬IsPyramid v →
        (∀ (a : Facet v → Fin (4 + 1) → ℝ),
            AreFormVectors v a → ∃ (b : Fin (4 + 1) → ι) (T : SimpleGraph (ι ⊕ Facet v)), IsNormalization v a b T) ∧
          ∀ (a : Facet v → Fin (4 + 1) → ℝ) (b : Fin (4 + 1) → ι) (T : SimpleGraph (ι ⊕ Facet v)),
            IsNormalization v a b T →
              ∃ (n : ℕ) (r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ),
                IsIsolatedZero g c ∧
                  LocallyIsomorphic (normalizedSystem v a b T) (basePoint v a)
                    (fun (j : Fin r) ↦ (MvPolynomial.map (algebraMap ℚ ℝ)) (g j)) c
```

**The principal definitions, in words.** As in part (a). For a normalized system one chooses a form for each facet (`AreFormVectors`), five vertices whose vectors `(1, v i)` are a basis, and a spanning tree of the graph that joins a vertex and a facet if the vertex is not on the facet (`IsNormalization`). The unknowns of the system are the coordinates of a vector for each vertex and of a form for each facet. Its equations are the incidences, the given vectors of the five vertices, and the given values on the edges of the tree (`normalizedSystem`). The point `p` of the polytope is `basePoint`. `IsIsolatedZero g c` says that `c` is an isolated point of the set of the real common zeros of the polynomials `g j`. Two systems with marked solutions are locally isomorphic (`LocallyIsomorphic`) if quotients of real polynomials take the one point to the other and back, and are inverse bijections between the solutions at which the denominators `D` and `E` are units, over each commutative `ℝ`-algebra.

**All definitions of the statement.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`UniquePolytopes.Challenge.ProjectivelyUnique`](#def-uniquepolytopes-challenge-projectivelyunique): `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.
- [`UniquePolytopes.Challenge.IsPyramid`](#def-uniquepolytopes-challenge-ispyramid): `v` is a pyramid: some facet contains all vertices except one.
- [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet): The facets, as sets of vertices: the faces of dimension `d - 1`, that is, the faces `Z` for which the vectors `(1, v i)` with `i ∈ Z` span a space of dimension `d`.
- [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`UniquePolytopes.Challenge.IsProjIso`](#def-uniquepolytopes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`UniquePolytopes.Challenge.homVector`](#def-uniquepolytopes-challenge-homvector): The vector `(1, y)`.
- [`UniquePolytopes.Challenge.AreFormVectors`](#def-uniquepolytopes-challenge-areformvectors): `a F` is the coefficient vector of a form of the facet `F`, for each facet `F`: the form is `≥ 0` at all vectors `(1, v i)`, and it is `0` exactly at those of the vertices on `F`.
- [`UniquePolytopes.Challenge.nonincidenceGraph`](#def-uniquepolytopes-challenge-nonincidencegraph): The graph `Γ` whose nodes are the vertices and the facets: a vertex and a facet are joined if the vertex is not on the facet.
- [`UniquePolytopes.Challenge.IsNormalization`](#def-uniquepolytopes-challenge-isnormalization): The choices for a normalized system: a form `a F` for each facet, `d + 1` vertices `b s` whose vectors `(1, v (b s))` are linearly independent (so they are a basis; five vertices for `d = 4`), and a spanning tree `T` of the graph `Γ`.
- [`UniquePolytopes.Challenge.Equation`](#def-uniquepolytopes-challenge-equation): The names of the equations of the normalized system: the pairs of a vertex and a facet with the vertex on the facet, the coordinates of the `d + 1` chosen vertices, and the edges of the tree.
- [`UniquePolytopes.Challenge.unknownValue`](#def-uniquepolytopes-challenge-unknownvalue): The value `a'_F (x'_i)` of the unknown form of `F` at the unknown vector of `i`.
- [`UniquePolytopes.Challenge.normalizedSystem`](#def-uniquepolytopes-challenge-normalizedsystem): The normalized system: `a'_F (x'_i) = 0` if the vertex `i` is on `F`; `x'_i = (1, v i)` for the chosen vertices `i = b s`; and `a'_F (x'_i) = a_F (1, v i)` for the edges of the tree.
- [`UniquePolytopes.Challenge.basePoint`](#def-uniquepolytopes-challenge-basepoint): The solution `p` of the normalized system that belongs to the polytope: the vectors `(1, v i)` and the forms `a F`.
- [`UniquePolytopes.Challenge.IsIsolatedZero`](#def-uniquepolytopes-challenge-isisolatedzero): `c` is an isolated point of the set of the real common zeros of the polynomials `g j`.
- [`UniquePolytopes.Challenge.LocallyIsomorphic`](#def-uniquepolytopes-challenge-locallyisomorphic): The system `G = 0` at its solution `p` and the system `H = 0` at its solution `q` are locally isomorphic.

**`#print axioms`:**

```text
'UniquePolytopes.Solution.theorem_12_13_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v`
  - `UniquePolytopes.Challenge.ProjectivelyUnique v`
  - `¬UniquePolytopes.Challenge.IsPyramid v`

**Note.** This entry is part (b). The three conditions in the list are the assumptions of the printed theorem. The Lean statement says also that there is a normalized system. `germ_conv` says more: one system of rational polynomials serves for all choices. No separate reader has compared this form with the print. A statement reader compared `germ_conv`, from which Lean proves it: STRONGER than the print.

**Hand proof** (the proof in words): the comment of `germ_conv` in `UniquePolytopes/Remarks/LocalStructure.lean`.

**Commit and toolchain.** Release `unique-polytopes-v2.5` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

### Proposition 12.25

**Informal statement.** (printed text)

> For all integers $m\ge2$ and $N\ge1$ there are a projectively unique $4$-polytope $P$ with rational vertices and more than $N$ vertices, and a polynomial $h$ in the unknowns $X_{F,i}$, such that
> $h^m$ is in the slack ideal of $P$ and $h^{m-1}$ is not. In particular, there are infinitely many types of projectively unique $4$-polytopes whose slack ideal is not radical.

**Lean theorem.** `UniquePolytopes.Solution.proposition_12_25` (file `UniquePolytopes/Solution.lean`). Names for the same printed entry in the terms of `Library/`: `PT4.Slk.slack_nilpotent`, `PT4.Slk.slack_not_radical`, `UniquePolytopes.UsualForms.slack_infinitely_many`.

**Exact statement**, printed by Lean:

```lean
theorem UniquePolytopes.Solution.proposition_12_25 : UniquePolytopes.Challenge.Proposition_12_25

def UniquePolytopes.Challenge.Proposition_12_25 : Prop :=
(∀ (m : ℕ),
    2 ≤ m →
      ∀ (N : ℕ),
        1 ≤ N →
          ∃ (ι : Type) (x : Fintype ι) (v : ι → Fin 4 → ℝ),
            N < Fintype.card ι ∧
              IsPolytope v ∧
                ProjectivelyUnique v ∧
                  (∀ (i : ι) (k : Fin 4), ∃ (q : ℚ), v i k = ↑q) ∧
                    ∃ (h : MvPolynomial (Nonincident v) ℂ), h ^ m ∈ slackIdeal v ∧ h ^ (m - 1) ∉ slackIdeal v) ∧
  InfinitelyManyTypes fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦
    ProjectivelyUnique v ∧ ∃ (h : MvPolynomial (Nonincident v) ℂ) (k : ℕ), h ^ k ∈ slackIdeal v ∧ h ∉ slackIdeal v
```

**The principal definitions, in words.** The slack matrix (`slackMatrix`) has a row for each facet and a column for each vertex. The entry is `0` if the vertex is on the facet, and an unknown of its own if not. The slack ideal (`slackIdeal`) is the set of the complex polynomials `h` for which the product of `h` and some monomial is in the ideal of the `6 × 6` minors. An ideal is not radical if it contains a power of some `h` that is not in it. "Infinitely many types" is a sequence of polytopes, no two of them combinatorially equivalent (`InfinitelyManyTypes`).

**All definitions of the statement.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`UniquePolytopes.Challenge.ProjectivelyUnique`](#def-uniquepolytopes-challenge-projectivelyunique): `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.
- [`UniquePolytopes.Challenge.InfinitelyManyTypes`](#def-uniquepolytopes-challenge-infinitelymanytypes): There are infinitely many combinatorial types of polytopes with the property `P`: a sequence of such polytopes, no two of them combinatorially equivalent.
- [`UniquePolytopes.Challenge.CombEquiv`](#def-uniquepolytopes-challenge-combequiv): Combinatorial equivalence: the face lattices are isomorphic.
- [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`UniquePolytopes.Challenge.IsProjIso`](#def-uniquepolytopes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet): The facets, as sets of vertices: the faces of dimension `d - 1`, that is, the faces `Z` for which the vectors `(1, v i)` with `i ∈ Z` span a space of dimension `d`.
- [`UniquePolytopes.Challenge.Nonincident`](#def-uniquepolytopes-challenge-nonincident): The names of the unknowns `X_{F,i}`: the pairs of a facet `F` and a vertex `i` that is not on `F`.
- [`UniquePolytopes.Challenge.slackMatrix`](#def-uniquepolytopes-challenge-slackmatrix): The matrix with the entry `0` in the row `F` and the column `i` if the vertex `i` is on the facet `F`, and with the entry `X_{F,i}` if not.
- [`UniquePolytopes.Challenge.slackIdeal`](#def-uniquepolytopes-challenge-slackideal): The slack ideal, as a set: the complex polynomials `h` for which the product of `h` and some monomial is in the ideal of the `6 × 6` minors of `slackMatrix v`.

**`#print axioms`:**

```text
'UniquePolytopes.Solution.proposition_12_25' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Note.** `Challenge.lean` contains no proof, so it defines the slack ideal as a set and writes out "not radical". `slackIdeal_isIdeal` in `Solution.lean` shows that the set is an ideal. No separate reader has compared this form with the print. A statement reader compared `slack_nilpotent`, from which Lean proves it: STRONGER than the print.

**Hand proof** (the proof in words): the first comment of `UniquePolytopes/Remarks/SlackNotRadical.lean`; the first comment of `UniquePolytopes/Solution.lean` has the step to infinitely many types.

**Commit and toolchain.** Release `unique-polytopes-v2.5` of https://github.com/latitude441/unique-polytopes-lean, `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the commit: Section 4. **Reproduction:** Section 5.

### Other theorems of the axiom list

These theorems have no entry of their own above or in the other files. Most of them are the main theorems again, in the terms of `Library/`; `UniquePolytopes.Solution.vertex_spec` gives the two equations that define the points `vertex t` of `Challenge.lean`, and `UniquePolytopes.Solution.isPyramid_iff` shows that the two definitions of a pyramid agree. `facet_eq`, `independent_iff`, `local_form`, `isolated_iff` and `slack_power` in the same file compare the facets, the normalized systems, the isolated zeros and the slack ideals of `Challenge.lean` with those of `Library/`, and `slackIdeal_isIdeal` shows that `slackIdeal v` is an ideal.

**Lean theorem** `UniquePolytopes.Solution.isPyramid_iff` (file `UniquePolytopes/Solution.lean`):

```lean
theorem UniquePolytopes.Solution.isPyramid_iff {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ)
  (hv : UniquePolytopes.Challenge.IsPolytope v) : UniquePolytopes.Challenge.IsPyramid v ↔ PT4FlagP.IsPyramid v
```

```text
'UniquePolytopes.Solution.isPyramid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)

**Lean theorem** `UniquePolytopes.Solution.vertex_spec` (file `UniquePolytopes/Solution.lean`):

```lean
theorem UniquePolytopes.Solution.vertex_spec {n : ℕ} (hn : 7 ≤ n) (t : ZMod n) :
  UniquePolytopes.Challenge.a t ⬝ᵥ UniquePolytopes.Challenge.vertex t = 1 ∧
    UniquePolytopes.Challenge.a (t + 1) ⬝ᵥ UniquePolytopes.Challenge.vertex t = 1
```

```text
'UniquePolytopes.Solution.vertex_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `7 ≤ n` (named `hn`)

**Lean theorem** `UniquePolytopes.Solution.facet_eq` (file `UniquePolytopes/Solution.lean`):

```lean
theorem UniquePolytopes.Solution.facet_eq : ∀ {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ),
  UniquePolytopes.Challenge.IsPolytope v →
    (fun (Z : Set ι) ↦
        UniquePolytopes.Challenge.IsFace v Z ∧
          Module.finrank ℝ ↥(Submodule.span ℝ ((fun (i : ι) ↦ (1, v i)) '' Z)) = d) =
      PT4Fin.IsFacet v
```

```text
'UniquePolytopes.Solution.facet_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)

**Lean theorem** `UniquePolytopes.Solution.independent_iff` (file `UniquePolytopes/Solution.lean`):

```lean
theorem UniquePolytopes.Solution.independent_iff : ∀ {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : Fin (d + 1) → ι),
  (LinearIndependent ℝ fun (s : Fin (d + 1)) ↦ UniquePolytopes.Challenge.homVector (v (b s))) ↔
    (Matrix.of fun (s : Fin (d + 1)) ↦ PT4.LocSch.hz (v (b s))).det ≠ 0
```

```text
'UniquePolytopes.Solution.independent_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Solution.local_form` (file `UniquePolytopes/Solution.lean`):

```lean
theorem UniquePolytopes.Solution.local_form : ∀ {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ),
  UniquePolytopes.Challenge.IsPolytope v →
    ∀ {l τ : Type} (H : l → MvPolynomial τ ℝ) (c : τ → ℝ),
      (∀ (a : PT4.GConv.Fac v → Fin (d + 1) → ℝ),
          PT4.Ger.Supp v a → ∃ (b : Fin (d + 1) → ι) (T : SimpleGraph (ι ⊕ PT4.GConv.Fac v)), PT4.Ger.Norm v a b T) →
        (∀ (a : PT4.GConv.Fac v → Fin (d + 1) → ℝ) (b : Fin (d + 1) → ι) (T : SimpleGraph (ι ⊕ PT4.GConv.Fac v)),
            PT4.Ger.Norm v a b T → PT4.Ger.LocIso (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a) H c) →
          (∀ (a : UniquePolytopes.Challenge.Facet v → Fin (d + 1) → ℝ),
              UniquePolytopes.Challenge.AreFormVectors v a →
                ∃ (b : Fin (d + 1) → ι) (T : SimpleGraph (ι ⊕ UniquePolytopes.Challenge.Facet v)),
                  UniquePolytopes.Challenge.IsNormalization v a b T) ∧
            ∀ (a : UniquePolytopes.Challenge.Facet v → Fin (d + 1) → ℝ) (b : Fin (d + 1) → ι)
              (T : SimpleGraph (ι ⊕ UniquePolytopes.Challenge.Facet v)),
              UniquePolytopes.Challenge.IsNormalization v a b T →
                UniquePolytopes.Challenge.LocallyIsomorphic (UniquePolytopes.Challenge.normalizedSystem v a b T)
                  (UniquePolytopes.Challenge.basePoint v a) H c
```

```text
'UniquePolytopes.Solution.local_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)
  - (the two hypotheses `h1` and `h2` in the statement: the same two sentences in the terms of `Library/`)

**Lean theorem** `UniquePolytopes.Solution.isolated_iff` (file `UniquePolytopes/Solution.lean`):

```lean
theorem UniquePolytopes.Solution.isolated_iff : ∀ {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ),
  UniquePolytopes.Challenge.IsIsolatedZero g c ↔ PT4.LocSco.IsoZ g c
```

```text
'UniquePolytopes.Solution.isolated_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Solution.slackIdeal_isIdeal` (file `UniquePolytopes/Solution.lean`):

```lean
theorem UniquePolytopes.Solution.slackIdeal_isIdeal : ∀ {ι : Type} (v : ι → Fin 4 → ℝ),
  ∃ (I : Ideal (MvPolynomial (UniquePolytopes.Challenge.Nonincident v) ℂ)), ↑I = UniquePolytopes.Challenge.slackIdeal v
```

```text
'UniquePolytopes.Solution.slackIdeal_isIdeal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Solution.slack_power` (file `UniquePolytopes/Solution.lean`):

```lean
theorem UniquePolytopes.Solution.slack_power : ∀ (m : ℕ),
  2 ≤ m →
    ∀ (N : ℕ),
      ∃ (ι : Type) (x : Fintype ι) (v : ι → Fin 4 → ℝ),
        N < Fintype.card ι ∧
          UniquePolytopes.Challenge.IsPolytope v ∧
            UniquePolytopes.Challenge.ProjectivelyUnique v ∧
              (∀ (i : ι) (k : Fin 4), ∃ (q : ℚ), v i k = ↑q) ∧
                ∃ (h : MvPolynomial (UniquePolytopes.Challenge.Nonincident v) ℂ),
                  h ^ m ∈ UniquePolytopes.Challenge.slackIdeal v ∧ h ^ (m - 1) ∉ UniquePolytopes.Challenge.slackIdeal v
```

```text
'UniquePolytopes.Solution.slack_power' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 ≤ m` (named `hm`)

**Lean theorem** `UniquePolytopes.thm_main` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.thm_main (d : ℕ) (hd : 4 ≤ d) :
  (∀ (N : ℕ), 384 + (d - 4) ≤ N → ∃ (v : Fin N → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v) ∧
    ∃ (V : ℕ → Type) (x : (t : ℕ) → Fintype (V t)) (v : (t : ℕ) → V t → Fin d → ℝ),
      (∀ (t : ℕ), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
        ∀ (s t : ℕ), s ≠ t → ¬PU6.CombEquiv (v s) (v t)
```

```text
'UniquePolytopes.thm_main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Lean theorem** `UniquePolytopes.thm_strong_hub` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.thm_strong_hub (d : ℕ) (hd : 4 ≤ d) (v : ℕ) (hv : d + 17 ≤ v) :
  ∃ (p : Fin v → Fin d → ℝ), PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p
```

```text
'UniquePolytopes.thm_strong_hub' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `d + 17 ≤ v` (named `hv`)

**Lean theorem** `UniquePolytopes.thm_strong_dim` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.thm_strong_dim (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
          ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
            (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
              ∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')
```

```text
'UniquePolytopes.thm_strong_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

**Lean theorem** `UniquePolytopes.Remark13.remark_1_3_a` (file `UniquePolytopes/Remarks/S1_3b.lean`):

```lean
theorem UniquePolytopes.Remark13.remark_1_3_a :
  (∀ (d : ℕ), 4 ≤ d → ∀ (N : ℕ), d + 17 ≤ N → ∃ (p : UniquePolytopes.Remark13.Pol N d), PU6.ProjectivelyUnique ↑p) ∧
    ∀ (N : ℕ), 21 ≤ N → ∃ (p : UniquePolytopes.Remark13.Pol N 4), PU6.ProjectivelyUnique ↑p
```

```text
'UniquePolytopes.Remark13.remark_1_3_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.thm_field` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.thm_field (K : Subfield ℝ) (hK : FiniteDimensional ℚ ↥K) :
  ∃ (V : ℕ → Type) (x : (t : ℕ) → Fintype (V t)) (v : (t : ℕ) → V t → Fin 4 → ℝ),
    (∀ (t : ℕ),
        PU6.IsPolytope (v t) ∧
          PU6.ProjectivelyUnique (v t) ∧
            ∀ (L : Subfield ℝ),
              (∃ (κ : Type) (x : Fintype κ) (w : κ → Fin 4 → ℝ),
                  PU6.IsPolytope w ∧ PU6.CombEquiv (v t) w ∧ ∀ (i : κ) (j : Fin 4), w i j ∈ L) ↔
                K ≤ L) ∧
      ∀ (s t : ℕ), s ≠ t → ¬PU6.CombEquiv (v s) (v t)
```

```text
'UniquePolytopes.thm_field' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `FiniteDimensional ℚ ↥K` (named `hK`)

**Lean theorem** `UniquePolytopes.thm_flag_false` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.thm_flag_false :
  (∀ (k : ℕ),
      ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ),
        PU6.IsPolytope v ∧
          PU6.ProjectivelyUnique v ∧ ¬PT4FlagP.IsPyramid v ∧ PL.U1.f03 v + k < 4 * (PL.U1.f0 v + PL.U1.f3 v)) ∧
    ∀ (C : ℝ),
      ∃ (V : ℕ → Type) (x : (t : ℕ) → Fintype (V t)) (v : (t : ℕ) → V t → Fin 4 → ℝ),
        (∀ (t : ℕ),
            PU6.IsPolytope (v t) ∧
              PU6.ProjectivelyUnique (v t) ∧
                ¬PT4FlagP.IsPyramid (v t) ∧ ¬4 * (↑(PL.U1.f0 (v t)) + ↑(PL.U1.f3 (v t))) - C ≤ ↑(PL.U1.f03 (v t))) ∧
          ∀ (s t : ℕ), s ≠ t → ¬PU6.CombEquiv (v s) (v t)
```

```text
'UniquePolytopes.thm_flag_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.thm_flag_iso` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.thm_flag_iso {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : PU6.IsPolytope v)
  (hnp : ¬PT4FlagP.IsPyramid v) (hiso : PT4FlagP.ComplexIsolated v) :
  4 * (↑(PL.U1.f0 v) + ↑(PL.U1.f3 v)) - 24 ≤ ↑(PL.U1.f03 v)
```

```text
'UniquePolytopes.thm_flag_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `¬PT4FlagP.IsPyramid v` (named `hnp`)
  - `PT4FlagP.ComplexIsolated v` (named `hiso`)

**Lean theorem** `UniquePolytopes.thm_PnT` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.thm_PnT {n : ℕ} (hn : 42 ≤ n) (h5 : n.Coprime 5) (S : Finset (PT4.Cap.Cl n))
  (hS : PT4.Lnk.Allowed S) :
  Set.extremePoints ℝ ((convexHull ℝ) (PL.U1.Points S)) = PL.U1.Points S ∧
    (PL.U1.Points S).ncard = 8 * n + S.card ∧
      ∃ (p : PT4.Lnk.Vx n ↥S → Fin 4 → ℝ), Set.range p = PL.U1.Points S ∧ PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p
```

```text
'UniquePolytopes.thm_PnT' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `h5`)
  - `PT4.Lnk.Allowed S` (named `hS`)

**Lean theorem** `UniquePolytopes.count_four` (file `UniquePolytopes/Separate.lean`):

```lean
theorem UniquePolytopes.count_four (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
          ↑N ^ ((4 - ε) * ↑N) ≤ ↑K ∧
            (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
              ∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')
```

```text
'UniquePolytopes.count_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

## 2. The other statements of the paper

The other rows of `CLAIMS.tsv` are in [VERIFY-STATEMENTS.md](VERIFY-STATEMENTS.md) and, for the statements that version 2 adds, in [VERIFY-ADDED.md](VERIFY-ADDED.md), in the same form: printed text, Lean name, exact statement, axioms and hypotheses. The definitions that only these statements use are in [VERIFY-DEFINITIONS.md](VERIFY-DEFINITIONS.md).

## 3. The definitions that the main theorems use

Each definition of the project that a statement of Section 1 uses, directly or through another definition. The text is what Lean prints for the compiled definition. `SpecificationAudit.md` compares the main ones with the literature and gives examples on which you can test them.

### File `UniquePolytopes/Challenge.lean`

<a id="def-uniquepolytopes-challenge-ispolytope"></a>
**`UniquePolytopes.Challenge.IsPolytope`** (line 56). `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.

```lean
def UniquePolytopes.Challenge.IsPolytope : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

<a id="def-uniquepolytopes-challenge-isface"></a>
**`UniquePolytopes.Challenge.IsFace`** (line 60). `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

```lean
def UniquePolytopes.Challenge.IsFace : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  ∃ (b : ℝ) (a : Fin d → ℝ),
    (∀ (i : ι), 0 ≤ b + ∑ k : Fin d, a k * v i k) ∧ Z = {i : ι | b + ∑ k : Fin d, a k * v i k = 0}
```

<a id="def-uniquepolytopes-challenge-iscombiso"></a>
**`UniquePolytopes.Challenge.IsCombIso`** (line 65). The bijection `σ` of the vertices is an isomorphism of the face lattices.

```lean
def UniquePolytopes.Challenge.IsCombIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∀ (Z : Set ι), IsFace v Z ↔ IsFace w (⇑σ '' Z)
```

Uses: [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface).

<a id="def-uniquepolytopes-challenge-combequiv"></a>
**`UniquePolytopes.Challenge.CombEquiv`** (line 69). Combinatorial equivalence: the face lattices are isomorphic.

```lean
def UniquePolytopes.Challenge.CombEquiv : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) ↦ ∃ (σ : ι ≃ κ), IsCombIso v w σ
```

Uses: [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso).

<a id="def-uniquepolytopes-challenge-isprojiso"></a>
**`UniquePolytopes.Challenge.IsProjIso`** (line 73). `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

```lean
def UniquePolytopes.Challenge.IsProjIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : ι → ℝ), ∀ (i : ι), 0 < k i ∧ g (1, v i) = k i • (1, w (σ i))
```

<a id="def-uniquepolytopes-challenge-projectivelyunique"></a>
**`UniquePolytopes.Challenge.ProjectivelyUnique`** (line 79). `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.

```lean
def UniquePolytopes.Challenge.ProjectivelyUnique : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), IsPolytope w → ∀ (σ : ι ≃ κ), IsCombIso v w σ → IsProjIso v w σ
```

Uses: [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso), [`UniquePolytopes.Challenge.IsProjIso`](#def-uniquepolytopes-challenge-isprojiso).

<a id="def-uniquepolytopes-challenge-hasrealizationover"></a>
**`UniquePolytopes.Challenge.HasRealizationOver`** (line 83). `v` has a realization over the subfield `L` of `ℝ`: a polytope with the same face lattice whose vertices have all coordinates in `L`.

```lean
def UniquePolytopes.Challenge.HasRealizationOver : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Subfield ℝ → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (L : Subfield ℝ) ↦
  ∃ (κ : Type) (x : Fintype κ) (w : κ → Fin d → ℝ), IsPolytope w ∧ CombEquiv v w ∧ ∀ (i : κ) (j : Fin d), w i j ∈ L
```

Uses: [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.CombEquiv`](#def-uniquepolytopes-challenge-combequiv).

<a id="def-uniquepolytopes-challenge-infinitelymanytypes"></a>
**`UniquePolytopes.Challenge.InfinitelyManyTypes`** (line 87). There are infinitely many combinatorial types of polytopes with the property `P`: a sequence of such polytopes, no two of them combinatorially equivalent.

```lean
def UniquePolytopes.Challenge.InfinitelyManyTypes : {d : ℕ} → ({ι : Type} → (ι → Fin d → ℝ) → Prop) → Prop :=
fun {d : ℕ} (P : {ι : Type} → (ι → Fin d → ℝ) → Prop) ↦
  ∃ (V : ℕ → Type) (x : (t : ℕ) → Fintype (V t)) (v : (t : ℕ) → V t → Fin d → ℝ),
    (∀ (t : ℕ), IsPolytope (v t) ∧ P (v t)) ∧ ∀ (s t : ℕ), s ≠ t → ¬CombEquiv (v s) (v t)
```

Uses: [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.CombEquiv`](#def-uniquepolytopes-challenge-combequiv).

<a id="def-uniquepolytopes-challenge-facet"></a>
**`UniquePolytopes.Challenge.Facet`** (line 95). The facets, as sets of vertices: the faces of dimension `d - 1`, that is, the faces `Z` for which the vectors `(1, v i)` with `i ∈ Z` span a space of dimension `d`.

```lean
def UniquePolytopes.Challenge.Facet : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Type :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  { Z : Set ι // IsFace v Z ∧ Module.finrank ℝ ↥(Submodule.span ℝ ((fun (i : ι) ↦ (1, v i)) '' Z)) = d }
```

Uses: [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface).

<a id="def-uniquepolytopes-challenge-f0"></a>
**`UniquePolytopes.Challenge.f0`** (line 100). The number of the vertices.

```lean
def UniquePolytopes.Challenge.f0 : {ι : Type} → (ι → Fin 4 → ℝ) → ℕ :=
fun {ι : Type} (x : ι → Fin 4 → ℝ) ↦ Nat.card ι
```

<a id="def-uniquepolytopes-challenge-f3"></a>
**`UniquePolytopes.Challenge.f3`** (line 103). The number of the facets.

```lean
def UniquePolytopes.Challenge.f3 : {ι : Type} → (ι → Fin 4 → ℝ) → ℕ :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦ Nat.card (Facet v)
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet).

<a id="def-uniquepolytopes-challenge-f03"></a>
**`UniquePolytopes.Challenge.f03`** (line 106). The number of the pairs of a facet and a vertex on it.

```lean
def UniquePolytopes.Challenge.f03 : {ι : Type} → (ι → Fin 4 → ℝ) → ℕ :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦ Nat.card { p : Facet v × ι // p.2 ∈ ↑p.1 }
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface).

<a id="def-uniquepolytopes-challenge-ispyramid"></a>
**`UniquePolytopes.Challenge.IsPyramid`** (line 109). `v` is a pyramid: some facet contains all vertices except one.

```lean
def UniquePolytopes.Challenge.IsPyramid : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ ∃ (F : Facet v) (i : ι), ↑F = {j : ι | j ≠ i}
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface).

<a id="def-uniquepolytopes-challenge-vertexvector"></a>
**`UniquePolytopes.Challenge.vertexVector`** (line 114). The vector `(1, v i)` with complex coordinates.

```lean
def UniquePolytopes.Challenge.vertexVector : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → ι → Fin (d + 1) → ℂ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (i : ι) ↦ Fin.cons 1 fun (k : Fin d) ↦ ↑(v i k)
```

<a id="def-uniquepolytopes-challenge-formvector"></a>
**`UniquePolytopes.Challenge.formVector`** (line 117). The affine function `b + ∑ a_k y_k` as a linear form on `ℂ^(d+1)`, given by its coefficients.

```lean
def UniquePolytopes.Challenge.formVector : {d : ℕ} → ℝ → (Fin d → ℝ) → Fin (d + 1) → ℂ :=
fun {d : ℕ} (b : ℝ) (a : Fin d → ℝ) ↦ Fin.cons ↑b fun (k : Fin d) ↦ ↑(a k)
```

<a id="def-uniquepolytopes-challenge-arefacetforms"></a>
**`UniquePolytopes.Challenge.AreFacetForms`** (line 120). The affine function of the facet `F` is `b F + ∑ a F k * y_k`: it is `≥ 0` at all vertices, and it is `0` exactly at the vertices on `F`.

```lean
def UniquePolytopes.Challenge.AreFacetForms : {ι : Type} →
  {d : ℕ} → (v : ι → Fin d → ℝ) → (Facet v → ℝ) → (Facet v → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : Facet v → ℝ) (a : Facet v → Fin d → ℝ) ↦
  ∀ (F : Facet v) (i : ι), 0 ≤ b F + ∑ k : Fin d, a F k * v i k ∧ (b F + ∑ k : Fin d, a F k * v i k = 0 ↔ i ∈ ↑F)
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface).

<a id="def-uniquepolytopes-challenge-coordinates"></a>
**`UniquePolytopes.Challenge.coordinates`** (line 124). All coordinates of a system of vectors `x` and of linear forms `a` on `ℂ^r`, in one family.

```lean
def UniquePolytopes.Challenge.coordinates : {ι Φ : Type} →
  {r : ℕ} → (ι → Fin r → ℂ) → (Φ → Fin r → ℂ) → (ι ⊕ Φ) × Fin r → ℂ :=
fun {ι Φ : Type} {r : ℕ} (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) (s : (ι ⊕ Φ) × Fin r) ↦ Sum.elim x a s.1 s.2
```

<a id="def-uniquepolytopes-challenge-systemequiv"></a>
**`UniquePolytopes.Challenge.SystemEquiv`** (line 127). Two systems of vectors and linear forms on `ℂ^r` are equivalent: `x' i = c i • g (x i)` and `a' F = d F • (a F ∘ g⁻¹)` for a linear bijection `g` and numbers `c i, d F ≠ 0`.

```lean
def UniquePolytopes.Challenge.SystemEquiv : {ι Φ : Type} →
  {r : ℕ} → (ι → Fin r → ℂ) → (Φ → Fin r → ℂ) → (ι → Fin r → ℂ) → (Φ → Fin r → ℂ) → Prop :=
fun {ι Φ : Type} {r : ℕ} (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) (x' : ι → Fin r → ℂ) (a' : Φ → Fin r → ℂ) ↦
  ∃ (g : (Fin r → ℂ) ≃ₗ[ℂ] Fin r → ℂ) (c : ι → ℂ) (d : Φ → ℂ),
    (∀ (i : ι), c i ≠ 0 ∧ x' i = c i • g (x i)) ∧ ∀ (F : Φ), d F ≠ 0 ∧ ∀ (y : Fin r → ℂ), a' F ⬝ᵥ g y = d F * a F ⬝ᵥ y
```

<a id="def-uniquepolytopes-challenge-isolatedoverc"></a>
**`UniquePolytopes.Challenge.IsolatedOverC`** (line 133). `v` is isolated over `ℂ`: there is a complex polynomial `h` in the coordinates of vectors and forms that is not `0` at the vertices and facet forms of `v`, such that each complex system `x', a'` with `a' F (x' i) = 0` for `i ∈ F` and with `h ≠ 0` is equivalent to that of `v`.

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
**`UniquePolytopes.Challenge.theta`** (line 143). The angle `2π/n`.

```lean
def UniquePolytopes.Challenge.theta : ℕ → ℝ :=
fun (n : ℕ) ↦ 2 * Real.pi / ↑n
```

<a id="def-uniquepolytopes-challenge-angle"></a>
**`UniquePolytopes.Challenge.angle`** (line 146). The angle `t θ` of a residue `t` modulo `n`.

```lean
def UniquePolytopes.Challenge.angle : {n : ℕ} → ZMod n → ℝ :=
fun {n : ℕ} (t : ZMod n) ↦ ↑t.val * theta n
```

Uses: [`UniquePolytopes.Challenge.theta`](#def-uniquepolytopes-challenge-theta).

<a id="def-uniquepolytopes-challenge-a"></a>
**`UniquePolytopes.Challenge.a`** (line 149). `a_t = (cos t θ, sin t θ)`.

```lean
def UniquePolytopes.Challenge.a : {n : ℕ} → ZMod n → Fin 2 → ℝ :=
fun {n : ℕ} (t : ZMod n) ↦ ![Real.cos (angle t), Real.sin (angle t)]
```

Uses: [`UniquePolytopes.Challenge.angle`](#def-uniquepolytopes-challenge-angle).

<a id="def-uniquepolytopes-challenge-vertex"></a>
**`UniquePolytopes.Challenge.vertex`** (line 152). `v_t`, the point with `a_t · v_t = a_{t+1} · v_t = 1`: it has the angle `(t + 1/2) θ` and the length `1 / cos (θ/2)`.

```lean
def UniquePolytopes.Challenge.vertex : {n : ℕ} → ZMod n → Fin 2 → ℝ :=
fun {n : ℕ} (t : ZMod n) ↦
  ![Real.cos (angle t + theta n / 2) / Real.cos (theta n / 2),
    Real.sin (angle t + theta n / 2) / Real.cos (theta n / 2)]
```

Uses: [`UniquePolytopes.Challenge.angle`](#def-uniquepolytopes-challenge-angle), [`UniquePolytopes.Challenge.theta`](#def-uniquepolytopes-challenge-theta).

<a id="def-uniquepolytopes-challenge-pair"></a>
**`UniquePolytopes.Challenge.pair`** (line 157). The point `(y, z)` of `ℝ^4 = ℝ^2 × ℝ^2`.

```lean
def UniquePolytopes.Challenge.pair : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 4 → ℝ :=
fun (y z : Fin 2 → ℝ) ↦ ![y 0, y 1, z 0, z 1]
```

<a id="def-uniquepolytopes-challenge-c"></a>
**`UniquePolytopes.Challenge.c`** (line 160). `c = cos θ`.

```lean
def UniquePolytopes.Challenge.c : ℕ → ℝ :=
fun (n : ℕ) ↦ Real.cos (theta n)
```

Uses: [`UniquePolytopes.Challenge.theta`](#def-uniquepolytopes-challenge-theta).

<a id="def-uniquepolytopes-challenge-capd"></a>
**`UniquePolytopes.Challenge.capD`** (line 163). The cap `D(i,j) = (v_i, 2 a_j) / (1 + 2c)`.

```lean
def UniquePolytopes.Challenge.capD : {n : ℕ} → ZMod n → ZMod n → Fin 4 → ℝ :=
fun {n : ℕ} (i j : ZMod n) ↦ (1 / (1 + 2 * c n)) • pair (vertex i) (2 • a j)
```

Uses: [`UniquePolytopes.Challenge.pair`](#def-uniquepolytopes-challenge-pair), [`UniquePolytopes.Challenge.vertex`](#def-uniquepolytopes-challenge-vertex), [`UniquePolytopes.Challenge.a`](#def-uniquepolytopes-challenge-a), [`UniquePolytopes.Challenge.c`](#def-uniquepolytopes-challenge-c).

<a id="def-uniquepolytopes-challenge-capd-prime"></a>
**`UniquePolytopes.Challenge.capD'`** (line 166). The cap `D'(i,j) = (2 a_i, v_j) / (1 + 2c)`.

```lean
def UniquePolytopes.Challenge.capD' : {n : ℕ} → ZMod n → ZMod n → Fin 4 → ℝ :=
fun {n : ℕ} (i j : ZMod n) ↦ (1 / (1 + 2 * c n)) • pair (2 • a i) (vertex j)
```

Uses: [`UniquePolytopes.Challenge.pair`](#def-uniquepolytopes-challenge-pair), [`UniquePolytopes.Challenge.vertex`](#def-uniquepolytopes-challenge-vertex), [`UniquePolytopes.Challenge.a`](#def-uniquepolytopes-challenge-a), [`UniquePolytopes.Challenge.c`](#def-uniquepolytopes-challenge-c).

<a id="def-uniquepolytopes-challenge-capx"></a>
**`UniquePolytopes.Challenge.capX`** (line 169). The cap `X(i,j) = (a_i, (1 + 2c) a_j) / (2c (1 + c))`.

```lean
def UniquePolytopes.Challenge.capX : {n : ℕ} → ZMod n → ZMod n → Fin 4 → ℝ :=
fun {n : ℕ} (i j : ZMod n) ↦ (1 / (2 * c n * (1 + c n))) • pair (a i) ((1 + 2 * c n) • a j)
```

Uses: [`UniquePolytopes.Challenge.pair`](#def-uniquepolytopes-challenge-pair), [`UniquePolytopes.Challenge.a`](#def-uniquepolytopes-challenge-a), [`UniquePolytopes.Challenge.c`](#def-uniquepolytopes-challenge-c).

<a id="def-uniquepolytopes-challenge-capx-prime"></a>
**`UniquePolytopes.Challenge.capX'`** (line 172). The cap `X'(i,j) = ((1 + 2c) a_i, a_j) / (2c (1 + c))`.

```lean
def UniquePolytopes.Challenge.capX' : {n : ℕ} → ZMod n → ZMod n → Fin 4 → ℝ :=
fun {n : ℕ} (i j : ZMod n) ↦ (1 / (2 * c n * (1 + c n))) • pair ((1 + 2 * c n) • a i) (a j)
```

Uses: [`UniquePolytopes.Challenge.pair`](#def-uniquepolytopes-challenge-pair), [`UniquePolytopes.Challenge.a`](#def-uniquepolytopes-challenge-a), [`UniquePolytopes.Challenge.c`](#def-uniquepolytopes-challenge-c).

<a id="def-uniquepolytopes-challenge-capo"></a>
**`UniquePolytopes.Challenge.capO`** (line 175). The cap `O(i,j) = (a_i, a_j) / (1 + c)`.

```lean
def UniquePolytopes.Challenge.capO : {n : ℕ} → ZMod n → ZMod n → Fin 4 → ℝ :=
fun {n : ℕ} (i j : ZMod n) ↦ (1 / (1 + c n)) • pair (a i) (a j)
```

Uses: [`UniquePolytopes.Challenge.pair`](#def-uniquepolytopes-challenge-pair), [`UniquePolytopes.Challenge.a`](#def-uniquepolytopes-challenge-a), [`UniquePolytopes.Challenge.c`](#def-uniquepolytopes-challenge-c).

<a id="def-uniquepolytopes-challenge-caps"></a>
**`UniquePolytopes.Challenge.caps`** (line 178). The set `𝒞` of caps in Table 3.2: the residue of the place `(i,j)` is `i - 5j` modulo `n`.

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
**`UniquePolytopes.Challenge.points`** (line 184). The points `v_t = (v_t, 0)`, `u_r = (0, v_r)` and the caps.

```lean
def UniquePolytopes.Challenge.points : {n : ℕ} → Finset (ZMod n × ZMod n) → Set (Fin 4 → ℝ) :=
fun {n : ℕ} (T : Finset (ZMod n × ZMod n)) ↦
  {x : Fin 4 → ℝ | (∃ (t : ZMod n), x = pair (vertex t) 0) ∨ (∃ (r : ZMod n), x = pair 0 (vertex r)) ∨ x ∈ caps T}
```

Uses: [`UniquePolytopes.Challenge.caps`](#def-uniquepolytopes-challenge-caps), [`UniquePolytopes.Challenge.pair`](#def-uniquepolytopes-challenge-pair), [`UniquePolytopes.Challenge.vertex`](#def-uniquepolytopes-challenge-vertex).

<a id="def-uniquepolytopes-challenge-allowed"></a>
**`UniquePolytopes.Challenge.Allowed`** (line 188). The sets `T` that the paper allows: the residues of all cells of `T` are odd numbers from `37` to `n - 11`.

```lean
def UniquePolytopes.Challenge.Allowed : {n : ℕ} → Finset (ZMod n × ZMod n) → Prop :=
fun {n : ℕ} (T : Finset (ZMod n × ZMod n)) ↦ ∀ s ∈ T, ∃ (r : ℕ), Odd r ∧ 37 ≤ r ∧ r + 11 ≤ n ∧ s.1 - 5 * s.2 = ↑r
```

<a id="def-uniquepolytopes-challenge-homvector"></a>
**`UniquePolytopes.Challenge.homVector`** (line 194). The vector `(1, y)`.

```lean
def UniquePolytopes.Challenge.homVector : {d : ℕ} → (Fin d → ℝ) → Fin (d + 1) → ℝ :=
fun {d : ℕ} (y : Fin d → ℝ) ↦ Fin.cons 1 y
```

<a id="def-uniquepolytopes-challenge-areformvectors"></a>
**`UniquePolytopes.Challenge.AreFormVectors`** (line 197). `a F` is the coefficient vector of a form of the facet `F`, for each facet `F`: the form is `≥ 0` at all vectors `(1, v i)`, and it is `0` exactly at those of the vertices on `F`.

```lean
def UniquePolytopes.Challenge.AreFormVectors : {ι : Type} →
  {d : ℕ} → (v : ι → Fin d → ℝ) → (Facet v → Fin (d + 1) → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (a : Facet v → Fin (d + 1) → ℝ) ↦
  (∀ (F : Facet v) (i : ι), 0 ≤ a F ⬝ᵥ homVector (v i)) ∧ ∀ (F : Facet v) (i : ι), a F ⬝ᵥ homVector (v i) = 0 ↔ i ∈ ↑F
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.homVector`](#def-uniquepolytopes-challenge-homvector).

<a id="def-uniquepolytopes-challenge-nonincidencegraph"></a>
**`UniquePolytopes.Challenge.nonincidenceGraph`** (line 202). The graph `Γ` whose nodes are the vertices and the facets: a vertex and a facet are joined if the vertex is not on the facet.

```lean
def UniquePolytopes.Challenge.nonincidenceGraph : {ι : Type} →
  {d : ℕ} → (v : ι → Fin d → ℝ) → SimpleGraph (ι ⊕ Facet v) :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  SimpleGraph.fromRel fun (s t : ι ⊕ Facet v) ↦ ∃ (i : ι) (F : Facet v), s = Sum.inl i ∧ t = Sum.inr F ∧ i ∉ ↑F
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet).

<a id="def-uniquepolytopes-challenge-isnormalization"></a>
**`UniquePolytopes.Challenge.IsNormalization`** (line 206). The choices for a normalized system: a form `a F` for each facet, `d + 1` vertices `b s` whose vectors `(1, v (b s))` are linearly independent (so they are a basis; five vertices for `d = 4`), and a spanning tree `T` of the graph `Γ`.

```lean
def UniquePolytopes.Challenge.IsNormalization : {ι : Type} →
  {d : ℕ} → (v : ι → Fin d → ℝ) → (Facet v → Fin (d + 1) → ℝ) → (Fin (d + 1) → ι) → SimpleGraph (ι ⊕ Facet v) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (a : Facet v → Fin (d + 1) → ℝ) (b : Fin (d + 1) → ι)
    (T : SimpleGraph (ι ⊕ Facet v)) ↦
  AreFormVectors v a ∧
    (LinearIndependent ℝ fun (s : Fin (d + 1)) ↦ homVector (v (b s))) ∧ T ≤ nonincidenceGraph v ∧ T.IsTree
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.AreFormVectors`](#def-uniquepolytopes-challenge-areformvectors), [`UniquePolytopes.Challenge.homVector`](#def-uniquepolytopes-challenge-homvector), [`UniquePolytopes.Challenge.nonincidenceGraph`](#def-uniquepolytopes-challenge-nonincidencegraph).

<a id="def-uniquepolytopes-challenge-equation"></a>
**`UniquePolytopes.Challenge.Equation`** (line 212). The names of the equations of the normalized system: the pairs of a vertex and a facet with the vertex on the facet, the coordinates of the `d + 1` chosen vertices, and the edges of the tree.

```lean
@[reducible] def UniquePolytopes.Challenge.Equation : {ι : Type} →
  {d : ℕ} → (v : ι → Fin d → ℝ) → SimpleGraph (ι ⊕ Facet v) → Type :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (T : SimpleGraph (ι ⊕ Facet v)) ↦
  { p : ι × Facet v // p.1 ∈ ↑p.2 } ⊕
    Fin (d + 1) × Fin (d + 1) ⊕ { p : ι × Facet v // T.Adj (Sum.inl p.1) (Sum.inr p.2) }
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet).

<a id="def-uniquepolytopes-challenge-unknownvalue"></a>
**`UniquePolytopes.Challenge.unknownValue`** (line 217). The value `a'_F (x'_i)` of the unknown form of `F` at the unknown vector of `i`. The unknowns are the coordinates of a vector `x'_i` for each vertex `i` and of a form `a'_F` for each facet `F`.

```lean
def UniquePolytopes.Challenge.unknownValue : {ι : Type} →
  {d : ℕ} → (v : ι → Fin d → ℝ) → Facet v → ι → MvPolynomial ((ι ⊕ Facet v) × Fin (d + 1)) ℝ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (F : Facet v) (i : ι) ↦
  ∑ k : Fin (d + 1), MvPolynomial.X (Sum.inr F, k) * MvPolynomial.X (Sum.inl i, k)
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet).

<a id="def-uniquepolytopes-challenge-normalizedsystem"></a>
**`UniquePolytopes.Challenge.normalizedSystem`** (line 222). The normalized system: `a'_F (x'_i) = 0` if the vertex `i` is on `F`; `x'_i = (1, v i)` for the chosen vertices `i = b s`; and `a'_F (x'_i) = a_F (1, v i)` for the edges of the tree. Each equation is a polynomial that has to be `0`.

```lean
def UniquePolytopes.Challenge.normalizedSystem : {ι : Type} →
  {d : ℕ} →
    (v : ι → Fin d → ℝ) →
      (Facet v → Fin (d + 1) → ℝ) →
        (Fin (d + 1) → ι) →
          (T : SimpleGraph (ι ⊕ Facet v)) → Equation v T → MvPolynomial ((ι ⊕ Facet v) × Fin (d + 1)) ℝ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (a : Facet v → Fin (d + 1) → ℝ) (b : Fin (d + 1) → ι)
    (T : SimpleGraph (ι ⊕ Facet v)) (x : Equation v T) ↦
  match x with
  | Sum.inl p => unknownValue v (↑p).2 (↑p).1
  | Sum.inr (Sum.inl q) => MvPolynomial.X (Sum.inl (b q.1), q.2) - MvPolynomial.C (homVector (v (b q.1)) q.2)
  | Sum.inr (Sum.inr p) => unknownValue v (↑p).2 (↑p).1 - MvPolynomial.C (a (↑p).2 ⬝ᵥ homVector (v (↑p).1))
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.Equation`](#def-uniquepolytopes-challenge-equation), [`UniquePolytopes.Challenge.unknownValue`](#def-uniquepolytopes-challenge-unknownvalue), [`UniquePolytopes.Challenge.homVector`](#def-uniquepolytopes-challenge-homvector).

<a id="def-uniquepolytopes-challenge-basepoint"></a>
**`UniquePolytopes.Challenge.basePoint`** (line 230). The solution `p` of the normalized system that belongs to the polytope: the vectors `(1, v i)` and the forms `a F`.

```lean
def UniquePolytopes.Challenge.basePoint : {ι : Type} →
  {d : ℕ} → (v : ι → Fin d → ℝ) → (Facet v → Fin (d + 1) → ℝ) → (ι ⊕ Facet v) × Fin (d + 1) → ℝ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (a : Facet v → Fin (d + 1) → ℝ) (x : (ι ⊕ Facet v) × Fin (d + 1)) ↦
  match x with
  | (Sum.inl i, k) => homVector (v i) k
  | (Sum.inr F, k) => a F k
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.homVector`](#def-uniquepolytopes-challenge-homvector).

<a id="def-uniquepolytopes-challenge-isisolatedzero"></a>
**`UniquePolytopes.Challenge.IsIsolatedZero`** (line 235). `c` is an isolated point of the set of the real common zeros of the polynomials `g j`.

```lean
def UniquePolytopes.Challenge.IsIsolatedZero : {n r : ℕ} → (Fin r → MvPolynomial (Fin n) ℚ) → (Fin n → ℝ) → Prop :=
fun {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) ↦
  (∀ (j : Fin r), (MvPolynomial.aeval c) (g j) = 0) ∧
    ∃ (ε : ℝ),
      0 < ε ∧
        ∀ (x : Fin n → ℝ), (∀ (j : Fin r), (MvPolynomial.aeval x) (g j) = 0) → (∀ (i : Fin n), |x i - c i| < ε) → x = c
```

<a id="def-uniquepolytopes-challenge-locallyisomorphic"></a>
**`UniquePolytopes.Challenge.LocallyIsomorphic`** (line 241). The system `G = 0` at its solution `p` and the system `H = 0` at its solution `q` are locally isomorphic. There are real polynomials `D`, `E` with `D(p) ≠ 0`, `E(q) ≠ 0` and polynomials `N j`, `M i` such that the maps `φ = N / D` and `ψ = M / E` have `φ(p) = q` and `ψ(q) = p`, and such that over each commutative `ℝ`-algebra `B` they are inverse bijections between the solutions `x` of `G` for which `D(x)` is a unit and the solutions `y` of `H` for which `E(y)` is a unit. In the text `u` is the inverse of `D(x)`, and `w` is the inverse of `E(y)`.

```lean
def UniquePolytopes.Challenge.LocallyIsomorphic : {σ κ τ l : Type} →
  (κ → MvPolynomial σ ℝ) → (σ → ℝ) → (l → MvPolynomial τ ℝ) → (τ → ℝ) → Prop :=
fun {σ κ τ l : Type} (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) (H : l → MvPolynomial τ ℝ) (q : τ → ℝ) ↦
  ∃ (D : MvPolynomial σ ℝ) (N : τ → MvPolynomial σ ℝ) (E : MvPolynomial τ ℝ) (M : σ → MvPolynomial τ ℝ),
    (MvPolynomial.aeval p) D ≠ 0 ∧
      (MvPolynomial.aeval q) E ≠ 0 ∧
        (∀ (j : τ), (MvPolynomial.aeval p) (N j) = q j * (MvPolynomial.aeval p) D) ∧
          (∀ (i : σ), (MvPolynomial.aeval q) (M i) = p i * (MvPolynomial.aeval q) E) ∧
            (∀ (B : Type) [inst : CommRing B] [inst_1 : Algebra ℝ B] (x : σ → B) (u : B),
                (∀ (k : κ), (MvPolynomial.aeval x) (G k) = 0) →
                  (MvPolynomial.aeval x) D * u = 1 →
                    (∀ (k : l), (MvPolynomial.aeval fun (j : τ) ↦ (MvPolynomial.aeval x) (N j) * u) (H k) = 0) ∧
                      ∃ (w : B),
                        (MvPolynomial.aeval fun (j : τ) ↦ (MvPolynomial.aeval x) (N j) * u) E * w = 1 ∧
                          ∀ (i : σ),
                            (MvPolynomial.aeval fun (j : τ) ↦ (MvPolynomial.aeval x) (N j) * u) (M i) * w = x i) ∧
              ∀ (B : Type) [inst : CommRing B] [inst_1 : Algebra ℝ B] (y : τ → B) (w : B),
                (∀ (k : l), (MvPolynomial.aeval y) (H k) = 0) →
                  (MvPolynomial.aeval y) E * w = 1 →
                    (∀ (k : κ), (MvPolynomial.aeval fun (i : σ) ↦ (MvPolynomial.aeval y) (M i) * w) (G k) = 0) ∧
                      ∃ (u : B),
                        (MvPolynomial.aeval fun (i : σ) ↦ (MvPolynomial.aeval y) (M i) * w) D * u = 1 ∧
                          ∀ (j : τ), (MvPolynomial.aeval fun (i : σ) ↦ (MvPolynomial.aeval y) (M i) * w) (N j) * u = y j
```

<a id="def-uniquepolytopes-challenge-nonincident"></a>
**`UniquePolytopes.Challenge.Nonincident`** (line 257). The names of the unknowns `X_{F,i}`: the pairs of a facet `F` and a vertex `i` that is not on `F`.

```lean
@[reducible] def UniquePolytopes.Challenge.Nonincident : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Type :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ { p : Facet v × ι // p.2 ∉ ↑p.1 }
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet).

<a id="def-uniquepolytopes-challenge-slackmatrix"></a>
**`UniquePolytopes.Challenge.slackMatrix`** (line 261). The matrix with the entry `0` in the row `F` and the column `i` if the vertex `i` is on the facet `F`, and with the entry `X_{F,i}` if not.

```lean
def UniquePolytopes.Challenge.slackMatrix : {ι : Type} →
  (v : ι → Fin 4 → ℝ) → Matrix (Facet v) ι (MvPolynomial (Nonincident v) ℂ) :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) (F : Facet v) (i : ι) ↦ if h : i ∈ ↑F then 0 else MvPolynomial.X ⟨(F, i), h⟩
```

Uses: [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.Nonincident`](#def-uniquepolytopes-challenge-nonincident).

<a id="def-uniquepolytopes-challenge-slackideal"></a>
**`UniquePolytopes.Challenge.slackIdeal`** (line 265). The slack ideal, as a set: the complex polynomials `h` for which the product of `h` and some monomial is in the ideal of the `6 × 6` minors of `slackMatrix v`. It is an ideal (`slackIdeal_isIdeal` in `Solution.lean`).

```lean
def UniquePolytopes.Challenge.slackIdeal : {ι : Type} → (v : ι → Fin 4 → ℝ) → Set (MvPolynomial (Nonincident v) ℂ) :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦
  {h : MvPolynomial (Nonincident v) ℂ |
    ∃ (s : Nonincident v →₀ ℕ),
      (MvPolynomial.monomial s) 1 * h ∈
        Ideal.span
          {g : MvPolynomial (Nonincident v) ℂ |
            ∃ (r : Fin 6 → Facet v) (c : Fin 6 → ι), g = ((slackMatrix v).submatrix r c).det}}
```

Uses: [`UniquePolytopes.Challenge.Nonincident`](#def-uniquepolytopes-challenge-nonincident), [`UniquePolytopes.Challenge.Facet`](#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.slackMatrix`](#def-uniquepolytopes-challenge-slackmatrix).

## 4. Commit, toolchain and versions

| What | Value |
|---|---|
| Repository | https://github.com/latitude441/unique-polytopes-lean |
| Release tag | `unique-polytopes-v2.5` |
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
git rev-parse 'unique-polytopes-v2.5^{commit}'
```

2. Compare the files with this guide. This guide lies outside the two folders of Lean files, so it can hold their hashes. The command must print exactly the lines below:

```bash
for f in check.sh lakefile.toml lake-manifest.json lean-toolchain Library UniquePolytopes; do echo "$(git rev-parse "unique-polytopes-v2.5:$f")  $f"; done
```

```text
3389c7b28445983ff657ef6f7f40c84232cc3d1d  check.sh
313d59cb42603aea5cacb3532c2ba69be01e3716  lakefile.toml
4447f614203d2ed55c1f504c0b475e279dd1ddb9  lake-manifest.json
2afd38716ad6182657562d3dac3c98461c1385f2  lean-toolchain
3191ed398e3bb8b4ac2a41ccaa915ff48e9aebce  Library
4ed52ec506366da352bb8653c7ae03c4e2b5a759  UniquePolytopes
```

These hashes cover the Lean files, the settings and the check script. This guide (four files `VERIFY*.md`), `README.md`, `CITATION.cff` and the licences are covered by the commit hash only.

If step 2 agrees, the Lean files, the settings and the check script are the ones that this guide describes, whatever the commit is. Run it before you build. If only step 1 fails, the tag was moved
or a different revision was cited; `git log --oneline unique-polytopes-v2.5` and the changes of this file show what is new. A later revision gets a new tag, as this one did after `unique-polytopes-v2.4`; a published tag is not moved.

This release changes four Lean files in `UniquePolytopes/`: `Challenge.lean`, `Solution.lean`, `DefinitionsAgree.lean`, and one `open` line of `Remarks/LeastFieldDegree.lean` (two definitions had the same short name there; no statement changes). It changes the list `AXIOMS.txt` and text pages too. `Library/`, the settings and the check script are those of `unique-polytopes-v2.4`, byte for byte.

## 5. How to repeat the check

You need Linux (macOS is not tested), `git`, `curl` and `bash`. The first two lines install [elan](https://github.com/leanprover/elan), which installs the Lean version that `lean-toolchain` names. The optional comparison at the end of this section also needs `python3` and the program `bwrap` (package `bubblewrap`).

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y   # only if you have no elan
. "$HOME/.elan/env"                                                # puts lake on the PATH of this shell
git clone https://github.com/latitude441/unique-polytopes-lean
cd unique-polytopes-lean
git checkout unique-polytopes-v2.5    # the tag of this release
for f in check.sh lakefile.toml lake-manifest.json lean-toolchain Library UniquePolytopes; do echo "$(git rev-parse "unique-polytopes-v2.5:$f")  $f"; done
                                      # these lines must be those of Section 4 of VERIFY.md
lake exe cache get                    # compiled Mathlib, for the commit in lake-manifest.json
LEAN_NUM_THREADS=8 bash check.sh UniquePolytopes    # for 64 GB of memory; with 32 GB put 2 in place of 8
```

The last line must be `CHECK PASS: UniquePolytopes`. After the line `step 1` the script prints nothing until the build is complete. To see the progress, run `tail -f .lake/build-UniquePolytopes.log` in a second terminal. The count in the log starts near 18,200 of 19,052, because it includes the files of Mathlib; so it is near the end from the start and then moves slowly. The log has about 1,000 warnings (style, deprecated names, the module system), and none of them is on a `sorry`: `grep -c 'declaration uses' .lake/build-UniquePolytopes.log` prints `0` (and ends with exit code 1, as `grep` does when it finds nothing). The script builds the paper and its library, lists the axioms of 337 theorems and two definitions, and compares the list with `UniquePolytopes/AXIOMS.txt`. The script prints the number 340 and the list has 340 lines, because `ShortProofs.Slack.toric_vertices_le` is in two columns of `CLAIMS.tsv`.

**What it costs.** We measured one run of `unique-polytopes-v2.1`, which has 16 files fewer, from an empty build folder with this command, 8 threads, on a shared and busy machine: 1,231 seconds (21 minutes) for `check.sh`, after about one minute for `lake exe cache get`.
- **Memory: have 64 GB for 8 threads, and not less than 32 GB for 2.** The largest single process reached 18.3 GB; with 8 threads all processes of the build together reached 52 GB (file `Library/TwentyOne/RunC.lean` for the largest one). Two other checks of ours ran on the machine at the same time. The release `unique-polytopes-v2`, with 63 fewer files, took 460 seconds there with 8 threads, with 50 GB for all processes. 13 of the 16 files that are new since `unique-polytopes-v2.1` took 135 seconds together, `UniquePolytopes/AsPrintedForms.lean` took 24 seconds, `Library/LinearSize/PrintedNames.lean` 48 seconds and `Library/LinearSize/PrintedLength.lean` 27 seconds; the longest of the 13 are `Library/Rational/SmallNumbers.lean` (44 seconds) and `UniquePolytopes/AsPrinted.lean` (22 seconds).
- **Threads.** `LEAN_NUM_THREADS` limits the number of files that are compiled at the same time. Without it Lean uses all cores. With 32 GB use `LEAN_NUM_THREADS=2`; we tested only 8 threads.
- **Disk: have 16 GB free.** The Lean toolchain has 3.1 GB, Mathlib and its packages 7.3 GB, the download cache of Mathlib 0.5 GB, and the build folder 3.9 GB.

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

Replace the names by any other names of this guide. The text can differ from the guide in its layout, and Lean writes short names where a namespace is open. To see the types of the bound variables and the proofs inside a statement as the guide does, put these lines after the `import`:

```lean
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.proofs true
```


**Optional: compare the solution with the challenge.** `check.sh` does not need this step. The Lean toolchain has a program for this, `lake comparator`. It checks that each main theorem of `Solution.lean` has exactly the statement in
`Challenge.lean`, that it uses only the three standard axioms, and that the kernel of Lean accepts the whole proof again from an export. The first file below states the main theorems again, from `Challenge.lean` only, without a proof.
The `sorry` in it is the place of the proof that the solution must give.

```bash
mkdir -p .lake/compare
cat > .lake/compare/VerifyChallenge.lean <<'EOF'
import UniquePolytopes.Challenge
theorem UniquePolytopes.Solution.theorem_1_1 : UniquePolytopes.Challenge.Theorem_1_1 := sorry
theorem UniquePolytopes.Solution.theorem_1_1_version_1 : UniquePolytopes.Challenge.Theorem_1_1_version_1 := sorry
theorem UniquePolytopes.Solution.theorem_1_2 : UniquePolytopes.Challenge.Theorem_1_2 := sorry
theorem UniquePolytopes.Solution.remark_1_3_a : UniquePolytopes.Challenge.Remark_1_3_a := sorry
theorem UniquePolytopes.Solution.remark_1_3_b : UniquePolytopes.Challenge.Remark_1_3_b := sorry
theorem UniquePolytopes.Solution.theorem_1_4 : UniquePolytopes.Challenge.Theorem_1_4 := sorry
theorem UniquePolytopes.Solution.theorem_1_5_a : UniquePolytopes.Challenge.Theorem_1_5_a := sorry
theorem UniquePolytopes.Solution.theorem_1_5_b : UniquePolytopes.Challenge.Theorem_1_5_b := sorry
theorem UniquePolytopes.Solution.theorem_3_4 : UniquePolytopes.Challenge.Theorem_3_4 := sorry
theorem UniquePolytopes.Solution.theorem_12_13_a : UniquePolytopes.Challenge.Theorem_12_13_a := sorry
theorem UniquePolytopes.Solution.theorem_12_13_b : UniquePolytopes.Challenge.Theorem_12_13_b := sorry
theorem UniquePolytopes.Solution.proposition_12_25 : UniquePolytopes.Challenge.Proposition_12_25 := sorry
EOF
cat > .lake/compare/comparator.json <<'EOF'
{"challenge_module": "VerifyChallenge", "solution_module": "UniquePolytopes.Solution",
 "theorem_names": ["UniquePolytopes.Solution.theorem_1_1", "UniquePolytopes.Solution.theorem_1_1_version_1", "UniquePolytopes.Solution.theorem_1_2", "UniquePolytopes.Solution.remark_1_3_a", "UniquePolytopes.Solution.remark_1_3_b", "UniquePolytopes.Solution.theorem_1_4", "UniquePolytopes.Solution.theorem_1_5_a", "UniquePolytopes.Solution.theorem_1_5_b", "UniquePolytopes.Solution.theorem_3_4", "UniquePolytopes.Solution.theorem_12_13_a", "UniquePolytopes.Solution.theorem_12_13_b", "UniquePolytopes.Solution.proposition_12_25"],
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

The first command that builds the challenge prints 12 warnings "declaration uses `sorry`"; they are expected. The last line of a complete run is `Your solution is okay!`.

Our run for `unique-polytopes-v2.3`, with the nine theorems that `Challenge.lean` had then and with the option `--paranoid`, ended with `Your solution is okay!` (exit code 0, 8,008 seconds). With this option six programs check the export, one after the other: `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron` and the kernel of Lean accepted the solution. The printed command, without the option, runs the kernel of Lean only; it took 1,418 seconds on another, busy machine. After the run we changed comments and documents only; we then built and exported again, and the two exports are the same, byte for byte.

For this release we started the printed command, without the option, on all twelve theorems. The program found that the twelve statements are the same. Its last step, the kernel on the export of the proofs, accepted the solution, and the run ended with `Your solution is okay!` (exit code 0, 4,176 seconds). It refused two false challenges for this release: one with the bound `d + 14` in `Remark_1_3_a`, and one with the exponent `m - 2` in place of `m - 1` in `Proposition_12_25` (exit code 1 for each of them). The kernel accepted the changed files in the build and with `leanchecker` (below).

For `unique-polytopes-v2.3` we gave the program a false input: a challenge in which Theorem 1.1 is replaced by Theorem 1.1 of version 1. It refused it after 46 seconds. For an earlier state of these files it also refused a solution that uses `sorry`.

For `unique-polytopes-v2.3` we also ran the program on `eq_14_3_real`, `eq_14_6`, `eq_14_7` and `eq_14_8` of `AsPrintedForms.lean`, against a challenge file with the same statements and `sorry` for the proofs, and with the option `--paranoid`. The same six programs accepted the solution (exit code 0, 321 seconds). It refused a challenge with `κ ^ 2 - 1` in place of `κ ^ 2 - 2` in (14.8), and one with `1 - a` in place of `1 + a` in (14.3).

In this Lean version `lake comparator` runs on Linux only and needs the program `bwrap`: `sudo apt install bubblewrap`. `bwrap` needs user namespaces that a normal user can make, or an installation with the setuid bit of root.

**In a container** (Docker, a rented machine) this is often not allowed, and `lake comparator` then stops. Two ways out: run it on a machine or a virtual machine with user namespaces, or put the option `--inadvisably-no-sandbox` after `lake comparator`. With this option Lean prints that the run is not trustworthy, because the sandbox protects the verdict against hostile files; the result then says something only if you trust the code that you built. Our machine for `unique-polytopes-v2.3` was a container that has `bwrap` but refuses a new `/proc`. There we kept the sandbox and set the variable `COMPARATOR_BWRAP` to a small script: it starts `bwrap` in a process and mount namespace of its own, and it replaces the option `--proc /proc` by a read-only view of the private `/proc` of that namespace. All other options of `bwrap` stay as Lean gives them. The exports need 1 GB of disk.

**Optional: run the kernel again on the compiled files.**

```bash
lake env bash -c 'find Library UniquePolytopes -name "*.lean" | while read -r f; do [ -d "${f%.lean}" ] || echo "${f%.lean}"; done | tr / . | sort > .lake/modules.txt
  xargs -P 4 -I{} sh -c "leanchecker {} > /dev/null 2>&1 || echo FAIL {}" < .lake/modules.txt | tee .lake/failed.txt
  echo "$(wc -l < .lake/modules.txt) modules checked, $(wc -l < .lake/failed.txt) failed"'
```

Our run for `unique-polytopes-v2`, with four processes, checked all its modules with this command: `366 modules checked, 0 failed`, in 1,263 seconds. For `unique-polytopes-v2.1` we ran `leanchecker` on the 67 modules that were new, that changed, or that import such a module: 0 failed. For `unique-polytopes-v2.3` we ran it on the 70 modules that are new or that changed since `unique-polytopes-v2.1`, or that import such a module: 0 failed. For this release we ran it on the 40 modules that changed or that import a changed module: 0 failed. Give `leanchecker` one module in each call: in this Lean version a call that checks two or more modules crashed in our tests (exit code 139), also for two modules that pass one by one. A name stands for all modules that begin with it. So the command leaves out `UniquePolytopes/Remarks.lean`, whose name stands for the whole folder `Remarks/`; this file only imports other modules, and a copy of it under another name passes.

This is the same kernel, not an independent one. It finds a file in which something other than the kernel put a theorem.

## 6. What this does not show

**No program checks the meaning.** Lean shows that the statements above follow from the definitions above. Whether they say what the paper says is a question for a reader. `CORRESPONDENCE.md` and `SpecificationAudit.md` are our answer; they are not a proof.

**Text without a Lean statement.**

- After Proposition 12.8: the remark that `Z` has only points that are not equivalent to `p` near `p` has no statement of its own.
- After Proposition 12.9: the sentences on published results (the classification of the 4-polytopes with a toric slack ideal; finitely many types in each dimension) are citations.
- Section 1: the eleven known types have at most nine vertices. This is a fact of a cited table. The theorem on the list does not use it.
- Section 1, the idea: the recurrence with one number `κ` is proved for the closed polygon of each realization of `P_{n,T}` and for the open chain. For the open chain the caps of Proposition 9.1 are a hypothesis; that the polytopes of the paper have these caps is not a part of that theorem.
- Section 1, after Theorem 1.1, and Section 13, question (1): that 105 is only what the construction gives, and the question on a rational polytope with fewer vertices.
- Remark 1.3: that each `N ≥ d + 1` occurs for `d ≥ 8`. The paper cites this from [CU]. The repository of [CU], https://github.com/latitude441/counting-polytopes-lean, has it: `CountingPolytopes.FromEight.all_from_eight`.
- Section 14: the steps of the proof of Theorem 14.3, except the formulas (14.6), (14.7) and (14.8), have no statement of their own. The numbers of Tables 14.2 to 14.4 in `AsPrinted.lean` came from the source of the paper by a script.
- Section 12, before Theorem 12.13: the equation `y^m = 0` has the solution `y = t` over `ℝ[t]/(t^m)`. After Proposition 12.25: no power of the radical of the slack ideal with an exponent less than `m` is in the slack ideal. Both follow at once, the second from Proposition 12.25.
- Section 1: seven types in the list of Shephard are not pyramids and satisfy (1.1) with equality. This is a fact of the same cited table.
- Section 1, on least fields: the largest degree of the least field for `N` vertices lies between `2^{cN}` and `2^{c'N}`. The lower bound is `degree_large`, and the upper bound follows from `vertices_ge`; there is no Lean statement on the largest degree.
- Sections 1 and 11: in each dimension `d ≥ 4` the least fields are exactly the real number fields, and for `d > 4` the bound of Theorem 1.2 holds also with a prescribed least field. In this repository the existence of the polytopes is proved for `d = 4` only (`least_fields_of_dim_four`, `field_count_four`). The repository of the paper [CU], https://github.com/latitude441/counting-polytopes-lean, has both for each `d ≥ 4`: `CountingPolytopes.FieldTypes.types_with_field`.
- Section 3: that the number five in the residues `t - 5r` is the smallest possible. Section 9: that 8 is the smallest `e` for the equation of the level caps. No proof uses these two sentences.
- Section 13: what is open, and the facts of the list of Shephard. The part of question (1) that is not open, 19 vertices, 20 vertices and each larger number, is proved in `VertexNumbers.lean`.
- The drawings. For Figure 12.3 the statements of the caption are proved; the names of these theorems have the number 12.1 (`figure_12_1_caption` and three others). That the conditions on `w_1` and `w_2` give (12.3) and (12.5) is not part of that theorem.
- The steps inside a printed proof have no entry of their own, except the formulas (14.6), (14.7) and (14.8).

**Published theorems that are assumed.** Several entries of `VERIFY-STATEMENTS.md` have them, all on remarks and on the text without a number: the comparison in Remark 1.3 (Padrol, Philippe and Santos, Theorem 1.1; for an added upper bound that the paper does not print also Alon, Theorem 5.1), the dimensions at most three (Adiprasito and Ziegler, Section 1), the large dimensions (Adiprasito and Ziegler, Theorem II; McMullen, Theorem 5.2 and Section 6), and the positive semidefinite rank (Gouveia, Pashkovich, Robinson and Thomas, Theorem 4.1 and Section 1). If one of them were false, the entry that uses it would show nothing. No theorem, proposition, corollary or lemma of the paper uses them.

**The readers were AI systems.** The Lean statements and proofs were written by AI systems. The "reader verdicts" in the comments and in `CORRESPONDENCE.md` are from separate AI readers. This repository has no record of a check of the statements by a person.

**Examples.** The assumptions can be satisfied. `UniquePolytopes.Remarks.smallest_example` and `UniquePolytopes.Remarks.simplicial_six_isolated` give a counterexample to (1.1) and isolated polytopes (simplicial, with six vertices). `DefinitionsAgree.lean` shows that fourteen definitions of `Challenge.lean` are the same as definitions of `Library/`. The two definitions of a pyramid agree for polytopes (`UniquePolytopes.Solution.isPyramid_iff`), and so do the two definitions of a facet (`UniquePolytopes.Solution.facet_eq`). `UsualForms.lean` shows that the definitions of projective map, combinatorial type and slack ideal are the usual ones for convex hulls and ideals. `HasRealizationOver` and `InfinitelyManyTypes` have no such pair in that file: `Challenge.lean` is the only place that defines them for the main theorems.

**A standard fact that is used in the reading only.** Proposition 12.8 (b) uses the Krull dimension of a local ring. The paper uses the largest dimension of a component through the point. That the two numbers agree is standard commutative algebra and is not proved here.

**Where Lean and print differ.**

- Remark 1.3 (a) is printed with `N ≥ d + 15`, and `Remark_1_3_a` of `Challenge.lean` has this bound. `thm_strong_hub` and `Remark13.remark_1_3_a` have the bound `N ≥ d + 17` of an earlier text, and so have the comments of the Lean files on them.
- Theorem 12.13 and Proposition 12.25 in `Challenge.lean` (`Theorem_12_13_a`, `Theorem_12_13_b`, `Proposition_12_25`) were written by an AI system from the print and from `germ_zero`, `germ_conv` and `slack_nilpotent`, and Lean proves them from these theorems. No separate reader has compared the new form with the print.
- *Projectively unique* has two forms in the literature. The Lean form, with labels, is the form of the paper. It implies the form without labels. So the theorems that give such polytopes are true in both forms. Lemma 2.1, Proposition 12.8 (a) and Proposition 12.9 (a) assume the notion, and there Lean covers the form with labels only.
- Theorem 1.2 has two Lean proofs: `theorem_1_2` in `Solution.lean` follows from Remark 1.3 (b), and `count_four` in `Separate.lean` is the printed one. For Proposition 12.9 (b) the main Lean proof is not the printed one; `ShortProofs/Slack.lean` has a second proof along the print. The same holds for the first count at the beginning of Section 7 (`ShortProofs/Count.lean`).
- The Lean proofs of Proposition 11.9, Theorem 12.13 (a), Corollary 12.14 (a) and Proposition 12.25 use the polytopes of the paper. Proposition 11.9 has a second theorem, `one_solution`, with another polytope and a smaller constant.
- *The set `C_0` of Section 10.* `thm_completion_printed` (Theorem 10.2), `four_vertices_system` (Lemma 12.18) and `local_correspondence` (Proposition 12.19) are for the set that the paper describes, `PT4.PapForm.C0`. `Library/` has a second set, `PT4.PapLay.C0`: there the rows of the three caps `D'_x` of a column `x` depend on the number of the column, and in the print they depend on the value of `x`. The polytope of an isolated zero (Theorem 12.13 (a), Corollary 12.14 (a), Proposition 12.25) and the polytope of Proposition 11.9 have the printed set too. `thm_completion`, `four_vertices_numbers` and `local_correspondence_numbers` are for the second set. Theorems 1.4 and 12.13 do not name a set of caps, so their statements do not depend on this choice.
- `UniquePolytopes/PROOF-ROUTES.md` lists all numbered statements whose Lean proof differs from the printed one, in the whole argument or in at least one step. There are 19 of them.
- The statements that version 2 adds were read twice. The first statement readers saw them before the last wording of the paper. After it, a reader saw the Lean statements only, and another reader compared that reading with the final text. The entries of `CORRESPONDENCE.md` have the results ("Second reading"). The theorems of `UsualForms.lean` were read once. Separate AI readers also compared the Lean statements of all numbered items with the print once more, with the Lean files open. They found one difference: the hypothesis of `flex_order` is not the printed one of Corollary 12.14 (b). `flex_order_locIso` has the printed hypothesis.
- Later readings, without the proofs: `flex_order_locIso`, `degree_large`, `local_structure` and `degree_count_floor` are FAITHFUL. On a smaller scope than the print, or with a note: `degree_count_large` does not name the field for `k = ⌊c₀ ε N⌋` (`degree_count_floor` does); `natural_guess` has the condition "projectively unique", which stands at the head of the printed proposition; `double_point` is for the equation `y^2 = 0`, which the print names in the sentence before.
- Theorem 1.1 and Section 14: `AsPrinted.lean` states them as they are printed, and Lean proves these statements from `Library/Rational/`. An AI system wrote the statements, and the same system wrote the proofs. It wrote the statement of Theorem 1.1 before it had read the Lean statements of `Library/Rational/`; for Section 14 it had read the Lean definitions first. It then made 24 planted changes, each in one printed statement, and with each of them the proof failed. This finds a false statement, not a statement that says less than the print. `AsPrintedForms.lean` has the formulas (14.6) to (14.8) and formula (14.3) for real coefficients; they were written in the same way, with 10 and 5 planted changes. Separate AI readers of two model families then compared 17 items of Section 14 with the print: Definition 14.1, the number of the basic functions, Lemmas 14.2 and 14.4, Theorem 14.3, the three parts of Proposition 14.5, Table 14.1 and the formulas (14.1), (14.3) and (14.5) to (14.10). They saw the Lean statements and definitions without the names and without the proofs. Each item was there three times, in three separate packets: as it is, with one planted change, and written in another way with the same content. One family refused 17 of 17 changed items and accepted 17 of 17 rewritten items and 17 of 17 items of this repository. The other family refused 17 of 17 changed items and accepted 16 of 17 rewritten items and 16 of 17 items of this repository. Its two other verdicts are one finding: `eq_14_3` is formula (14.3) for integers $a,b,A,B,L$ only, and the print does not restrict these numbers. We then added `eq_14_3_real`, for all real numbers. No separate reader has compared `eq_14_3_real` with the print. No separate reader has compared the statement of Theorem 1.1 in `Challenge.lean` and in `AsPrinted.lean` with the print. A separate AI reader read the two library theorems that give Theorem 1.1, and `RatPU.partA_proved`, without the proofs: FAITHFUL to their statements in words.
- New statements for Sections 11 and 12: `one_solution_printed` and `printed_length` (Proposition 11.9), `arithmetic_system_counted` (Proposition 12.23), and `polytope_of_zero`, `polytope_of_zero_over` and `power_polytope` (the polytopes of Theorem 12.13 (a) and Corollary 12.14 (a)). No separate reader has compared their present form with the print. The Lean statements `germ_zero`, `germ_pow`, `arithmetic_system`, `slack_nilpotent` and `slack_not_radical` did not change with the new proofs.
- The four theorems of `VertexNumbers.lean`: a separate AI reader compared them with question (1) of Section 13 and with the end of the paper, without the proofs: FAITHFUL. The table of the 26 facets in `nineteen_facets` was not in this reading, and the paper gives no facets. Lemma 12.22: the text of part (c) became longer after the second reading, and the Lean theorem did not change. A separate AI reader then compared the seven Lean theorems with the present text of (a) to (d), without the proofs: FAITHFUL, on the scope of the hypotheses that the notes in `CORRESPONDENCE.md` name.
- `prop_slack_not` (Proposition 12.9 (b)) has the condition `193 ≤ t`. The printed statement, for each `t ≥ 1`, is `ShortProofs.Slack.prop_slack_not_printed`.
- Some Lean theorems state less than the printed text by themselves, for example `remark_12_4`, `prop_acncount`, `flag_exact`, `every_integer`, `least_example`, `small_example`, `smallest_family_member`, `prop_slack_not`, `recurrence_parabola_polygon`, `caps_force_two`, `table_10_1`, `least_count`, `least_f0`, `pair_qualifies`, `free_sum_facets`, `not_proportional`, `figure_12_1`, `figure_12_1_frame`, `Occurs.product`, `Occurs.pyramid`, `Occurs.sum`. The notes in `VERIFY-STATEMENTS.md` say for each what is missing and, where there is one, which other theorem has it. Some of these theorems are only steps of a printed proof.
- The polytope that is compared with the given one (in *projectively unique*, and the realization over `L` in Theorem 1.4) lies in the same `ℝ^d` in Lean, and its vertices have names in a type of Lean's lowest universe. Nothing is lost: a `d`-polytope spans a space of dimension `d`, and it has finitely many vertices, so one can use numbers as names.

**What the check of the proofs trusts.** The kernel of Lean, the three standard axioms, Mathlib's definitions, and the compiled Mathlib files that `lake exe cache get` downloads. To remove the last point, build Mathlib yourself (`lake build` without the cache step; this takes hours).
