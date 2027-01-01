# Correspondence between the paper and the Lean statements

Paper: *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*. The numbers are the printed ones. In this folder "version 1" is the first version of the paper, of 28 December 2026. "The second version" and "version 2" mean a longer text that is not published; they do not mean version 2 in the public record of the paper, which is the shorter paper of this release (January 2027).

For each numbered statement: the printed text, the Lean statement, and every difference between them. The full files are `Statements.lean`
(the numbered statements), the folder `Remarks/` (Propositions 7.1, 11.3 to 11.6 and 12.10, Corollaries 12.11 and 12.12, parts of Propositions 12.7 and 12.8, the remarks, the printed form of the definitions, and claims in the text), `Separate.lean` (Theorem 1.2 and Proposition 11.6), `PrintedCompletion.lean` (Theorem 10.2 for the printed set of caps), `UsualForms.lean` (the definitions in their usual form), `RationalVertexNumbers.lean` (Theorem 1.1), `AsPrinted.lean` (Theorem 1.1 and Section 14 in the words of the paper), `AsPrintedForms.lean` (formulas (14.6) to (14.8), and (14.3) for real coefficients) and `Challenge.lean` (the main theorems, stated from Mathlib definitions only).
`CLAIMS.tsv` is the same list as a table. "Proved" means that the theorem compiles without `sorry` and uses the axioms `propext`, `Classical.choice` and
`Quot.sound` only; see `AXIOMS.txt`. These statements have published theorems as hypotheses, and no other statement of the folder uses them:

- the text of Sections 1 and 7 on earlier bounds in high dimensions (Adiprasito and Ziegler, Theorem II; McMullen, Discrete Math. 14 (1976), Theorem 5.2 and Section 6);
- the text after Proposition 12.9 on the positive semidefinite rank (Gouveia, Pashkovich, Robinson and Thomas, J. Combin. Theory Ser. A 145 (2017), Theorem 4.1).

Extracts: many files of `Library/` for this paper are extracts of larger files. A comment in such a file says so. An extract holds a part of the
declarations of the larger file, and each of these declarations is unchanged.

Proofs: each theorem of `Statements.lean` has a proof in `Library/`. For 10 statements the folder `ShortProofs/` has a second proof of the
same statement, written along the proof that the paper prints. The last note of each such entry below names it and says where it differs from the print, and `CLAIMS.tsv` lists it
in the column `second_proof`. Where the text uses another statement of the paper, a file of `ShortProofs/` can use the proof of that statement in `Library/`.

Numbers of statements and of figures in the names and in the comments of the Lean files, and quotations of the paper in these comments, can be those of an earlier version of the paper; the numbers of `CLAIMS.tsv` and of this file are the printed ones.

References: a printed text below is a quotation. The keys [CU], [AZ], [McM], [HKLMT] and [GPRT] in a quotation stand for the numbers of these references in the paper: [CU] is W. J. Cahill, *Projective uniqueness and the number of convex polytopes*, a manuscript of December 2026 that is not published (the shorter paper *Lower bounds for the numbers of simplicial and of projectively unique polytopes*, January 2027, came from it); [AZ] is Adiprasito and Ziegler, Invent. Math. 199 (2015); [McM] is McMullen, Discrete Math. 14 (1976); [HKLMT] is Hansen, Koucký, Lauritzen, Miltersen and Tsigaridas, arXiv:1202.3898; [GPRT] is Gouveia, Pashkovich, Robinson and Thomas, J. Combin. Theory Ser. A 145 (2017).

Conventions of the Lean files:

- A `d`-polytope is the family `v : ι → Fin d → ℝ` of its vertices: the points are in convex position and span `ℝ^d` (`IsPolytope`).
- A face is a set of vertices: the zeros of an affine function that is `≥ 0` at all vertices (`IsFace`). An isomorphism of face lattices is a bijection of the vertices that carries faces to faces in both directions (`IsCombIso`).
- A projective map is a linear bijection of `ℝ × ℝ^d` that carries each `(1, v i)` to a positive multiple of `(1, w (σ i))` (`IsProjIso`).
- The space `ℝ^5` of the paper is `ℝ × ℝ^4` or `Fin 5 → ℝ`.

Every numbered statement of the first version of the paper has a Lean proof. The part after these statements has the claims in the text without a number, and the last part has the statements that the second version adds.

"Reader" in some entries is a reader who saw the Lean statement without its comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the print.
"Statement reader" in the other entries is a reader who wrote no proof and no note of this folder and compared the Lean statement and its definitions, without their comments, with the printed statement. The three words have the same meaning: SAME, the Lean statement says what the print says; STRONGER, it says more and implies the print; WEAKER, it says less, and the note says what is missing.
In the comments of the Lean files "AI reader verdict: FAITHFUL" means that the reader compared the Lean statement with the statement in words that stands in the same comment and found that the two say the same.

## Theorem 1.1

Printed text:

> Let $d\ge4$. For each $N\ge105+(d-4)$ there is a projectively unique $d$-polytope with exactly $N$ vertices, and all its vertices have rational coordinates.
> Hence there are infinitely many combinatorial types of projectively unique $d$-polytopes.

Status: proved. Lean: `UniquePolytopes.RationalVertexNumbers.theorem_1_1`, `UniquePolytopes.RationalVertexNumbers.rational_every_number`, `UniquePolytopes.RationalVertexNumbers.rational_every_number_four` (file `RationalVertexNumbers.lean`; the proof is in `Library/Rational/`), `UniquePolytopes.AsPrinted.first_sentence`, `UniquePolytopes.AsPrinted.second_sentence` (file `AsPrinted.lean`); in `Challenge.lean`: `Theorem_1_1`.

In `Challenge.lean`:

```lean
def Theorem_1_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    (∀ N : ℕ, 105 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧ ∀ i k, ∃ q : ℚ, v i k = q) ∧
      InfinitelyManyTypes (d := d) fun v => ProjectivelyUnique v
```

In `RationalVertexNumbers.lean` and in `AsPrinted.lean`:

```lean
theorem theorem_1_1 (d : ℕ) (hd : 4 ≤ d) :
    (∀ N : ℕ, 105 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧ ∀ i k, ∃ q : ℚ, v i k = q) ∧
      InfinitelyManyTypes (d := d) fun v => ProjectivelyUnique v ∧ ∀ i k, ∃ q : ℚ, v i k = q
theorem rational_every_number (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : 105 + (d - 4) ≤ N) :
    ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧ ∀ i k, ∃ q : ℚ, v i k = q
theorem rational_every_number_four (N : ℕ) (hN : 105 ≤ N) :
    ∃ v : Fin N → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧ ∀ i k, ∃ q : ℚ, v i k = q
def FirstSentence : Prop :=
  ∀ d N : ℕ, 4 ≤ d → 105 + (d - 4) ≤ N →
    ∃ P : Set (Fin d → ℝ), IsPolytope P ∧ ProjectivelyUnique P ∧ (Vertices P).ncard = N ∧
      ∀ v ∈ Vertices P, ∀ i, ∃ q : ℚ, v i = (q : ℝ)
def SecondSentence : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    ∃ P : ℕ → Set (Fin d → ℝ), (∀ k, IsPolytope (P k) ∧ ProjectivelyUnique (P k)) ∧
      ∀ j k, j ≠ k → IsEmpty (FaceLattice (P j) ≃o FaceLattice (P k))
```

Differences and notes:

- "Rational coordinates" is: each coordinate of each vertex is the image of a rational number. Projective uniqueness is among all real polytopes.
- `Theorem_1_1` of `Challenge.lean` is the printed theorem, and `UniquePolytopes.Solution.theorem_1_1` proves it. `RationalVertexNumbers.theorem_1_1` says a little more than the print: the infinitely many types have rational vertices too.
- `AsPrinted.lean` has the theorem once more, with sets in place of lists of vertices: `first_sentence` and `second_sentence`. There a polytope is the convex hull of a finite set, a vertex is an extreme point, and the face lattice is the set of all faces ordered by inclusion. An AI system wrote this text from the printed theorem before it had read the Lean statements of `Library/Rational/`, and Lean proved it from `RatPU.rational_every_vertex_number_all_dim`. No separate reader has compared this text or `Theorem_1_1` with the print.
- A separate AI reader read the two library theorems `RatPU.rational_every_vertex_number` and `RatPU.rational_every_vertex_number_all_dim` and their definitions without the paper and without the proofs, and compared them with the first sentence in words: FAITHFUL for both. `rational_every_number_four` and `rational_every_number` are these theorems for the definitions of `Challenge.lean`.
- `Theorem_1_1_version_1` of `Challenge.lean` is the theorem of version 1 of the paper, with $N\ge384+(d-4)$ and no statement on the coordinates. `first_version` shows that the present theorem implies it. The next entry has it.
- Credit: the integer grid, the functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler, *Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3. Here the roles of vertices and facets are exchanged, as in Section 14 of the paper.
- "Infinitely many combinatorial types" is a sequence of such polytopes, no two of them combinatorially equivalent.
- The paper uses labelled polytopes: `ProjectivelyUnique v` says that every isomorphism from the face lattice of `v` to the face lattice of a polytope is induced by a projective map.

## Section 1, after Theorem 1.1: the first proof, from two regular polygons (Theorem 1.1 of version 1)

Printed text:

> The first one starts from two regular $n$-gons (Sections 3 to 6). For $d=4$ it gives every number of vertices from $384$ on; Section 3 explains this number. [...]

Status: proved. Lean: `UniquePolytopes.thm_main`; in `Challenge.lean`: `Theorem_1_1_version_1`. That Theorem 1.1 of the present version implies it: `UniquePolytopes.RationalVertexNumbers.first_version`.

In `Challenge.lean`:

```lean
def Theorem_1_1_version_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    (∀ N : ℕ, 384 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v) ∧
      InfinitelyManyTypes (d := d) fun v => ProjectivelyUnique v
```

Differences and notes:

- Version 1 of the paper printed this as its Theorem 1.1: "Let $d\ge4$. For each $N\ge384+(d-4)$ there is a projectively unique $d$-polytope with exactly $N$ vertices. Hence there are infinitely many combinatorial types of projectively unique $d$-polytopes." The Lean theorem is this one, for each $d\ge4$.
- The words after "[...]", that the polytopes $P_{n,T}$ have no realization with rational coordinates, are not a part of this theorem.
- Reader: SAME for `thm_main`. A separate AI reader read the Lean statement and its definitions without the paper and without the proof; a comparison of that reading with the print found no difference in content. This was for version 1 of the paper; the Lean statement did not change after it.
- "Infinitely many combinatorial types" is a sequence of such polytopes, no two of them combinatorially equivalent.
- The paper uses labelled polytopes: `ProjectivelyUnique v` says that every isomorphism from the face lattice of `v` to the face lattice of a polytope is induced by a projective map.

## Theorem 1.2

Printed text:

> Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(4-\varepsilon)N}$ projectively unique
> $d$-polytopes with exactly $N$ vertices, no two of them combinatorially equivalent.

Status: proved. Lean: `UniquePolytopes.count_four` (file `Separate.lean`; the proof is in `Remarks/CountFour.lean`); in `Challenge.lean`: `Theorem_1_2`.

In `Challenge.lean`:

```lean
def Theorem_1_2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)
```

Differences and notes:

- Reader: `count_four` SAME. The reader saw only the Lean statement and its definitions, and another reader compared this reading with the print.
- The polytopes are listed as `v 0, .., v (K-1)` with `K ≥ N^((4-ε)N)`, and no two of them are combinatorially equivalent.
- `count_four` has the printed proof: Proposition 11.6 for $K=\mathbb Q$, and pyramids. The theorem `theorem_1_2` of `Solution.lean` has the same statement and another proof: it follows from Remark 1.3 (b), whose exponent is at least 4.
- `field_count_four` uses a module that cannot be imported together with others, so `count_four` is in `Separate.lean`; the last line of that file checks that its statement is `Theorem_1_2`.
- The first count at the beginning of Section 7 has the exponent 1; it has an entry of its own below, among the claims in the text.

## Remark 1.3 (parts (a) and (b))

Printed text:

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

Status: proved. Lean, for part (a): `Remark_1_3_a` in `Challenge.lean`, and `UniquePolytopes.VertexNumbers.every_number` (file `VertexNumbers.lean`), which proves it; for part (b): `UniquePolytopes.thm_strong_dim`, and `Remark_1_3_b` in `Challenge.lean`. Lean, for part (a) with the bound $N\ge d+17$ of an earlier text of the paper: `UniquePolytopes.thm_strong_hub` and `UniquePolytopes.Remark13.remark_1_3_a` (file `Remarks/S1_3b.lean`).

In `VertexNumbers.lean`, part (a) as it is printed:

```lean
theorem every_number (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : d + 15 ≤ N) : ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v
```

In `Challenge.lean`, part (a):

```lean
def Remark_1_3_a : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ N : ℕ, d + 15 ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v
```

In `Challenge.lean`:

```lean
def Remark_1_3_b : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)
```

Differences and notes:

- Statement reader, for `Remark_1_3_a` and `Remark_1_3_b` in `Challenge.lean` (proved in `Solution.lean`): SAME for parts (a) and (b). For (a) the reader saw an earlier text and an earlier form of `Remark_1_3_a`, both with the bound $N\ge d+17$. The present text and the present `Remark_1_3_a` have $N\ge d+15$. `every_number` has the same statement as `Remark_1_3_a`. For the reading of `every_number` see the entry "Section 13, question (1)".
- The paper cites [CU] for the two parts and does not print a proof. The Lean proofs are in this repository.
- The sentence "For d=4 this is each N ≥ 19" is the case `d = 4` of `Remark_1_3_a`. `Remark13.remark_1_3_a` states part (a) of the earlier text, with the sentence "For d=4 this is each N ≥ 21"; reader: SAME as that text.
- The sentence on the constant in (b) says what is not claimed. The sentence that each $N\ge d+1$ occurs for $d\ge8$ is cited from [CU] and has no Lean statement in this repository. The repository of [CU], https://github.com/latitude441/counting-polytopes-lean, has it: `CountingPolytopes.FromEight.all_from_eight`.

## Remark 1.3 (comparison with published bounds)

Printed text: the text of Remark 1.3 above, after part (b).

Status: proved. Lean: `UniquePolytopes.Remark13.lower_bound_all_types`, `UniquePolytopes.Remark13.comparison_dim_four` (file `Remarks/AllTypesLowerBound.lean`); `UniquePolytopes.Remark13.remark_1_3_comparison`, `UniquePolytopes.Remark13.published_lower` (file `Remarks/S1_3.lean`); `UniquePolytopes.Remark13.labellings_le` (file `Remarks/S1_3b.lean`); `SignPatterns.alon` (file `Library/SignPatterns/AlonBound.lean`). No published theorem is a hypothesis. `published_lower` proves the inequality of Padrol, Philippe and Santos, Math. Ann. 389 (2024), Theorem 1.1, and `alon` proves the bound of Alon, Mathematika 33 (1986), Theorem 5.1, in the form below; it gives an upper bound that the printed remark does not have.

Formal text:

```lean
def PadrolPhilippeSantos_Theorem_1_1 : Prop :=
  ∀ d : ℕ, 3 < d → ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N.factorial : ℝ) ^ ((d : ℝ) - 2 - δ) ≤ labelledNumber N d
```

Formal text:

```lean
def Alon_Theorem_5_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (labelledNumber N d : ℝ) ≤ (N : ℝ) ^ (((d : ℝ) ^ 2 + ε) * N)
```

Formal text:

```lean
theorem published_lower : PadrolPhilippeSantos_Theorem_1_1
```

Formal text:

```lean
theorem alon : Alon_Theorem_5_1
```

Formal text:

```lean
theorem remark_1_3_comparison :
    ((4 * (4 / 2 - 1) = 4 ∧ 5 * (5 / 2 - 1) = 5 ∧ 6 * (6 / 2 - 1) = 12 ∧ 7 * (7 / 2 - 1) = 14 ∧ 8 * (8 / 2 - 1) = 24 ∧ 9 * (9 / 2 - 1) = 27) ∧
      (∀ d : ℕ, Even d → (d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) = d * (d - 2) / 2) ∧
      (∀ d : ℕ, Odd d → (d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) = d * (d - 3) / 2) ∧
      ∀ d : ℕ, 4 ≤ d → (d : ℝ) - 3 < d * (((d / 2 : ℕ) : ℝ) - 1)) ∧
    ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (N : ℝ) ^ (((d : ℝ) - 3 - ε) * N) ≤ typeNumber N d ∧
      (typeNumber N d : ℝ) ≤ (N : ℝ) ^ (((d : ℝ) ^ 2 + ε) * N) ∧
      (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ uniqueNumber N d ∧
      uniqueNumber N d ≤ typeNumber N d
```

Formal text:

```lean
def labellings {N d : ℕ} (t : Types N d) : Set (Set (Set (Fin N))) := {L | ∃ p : Pol N d, (⟦p⟧ : Types N d) = t ∧ L = {Z | IsFace p.1 Z}}
```

Formal text:

```lean
theorem labellings_le (N d : ℕ) :
    (∀ t : Types N d, (labellings t).Finite ∧ (labellings t).ncard ≤ N.factorial) ∧ (⋃ t : Types N d, labellings t) = Labelled N d ∧ labelledNumber N d ≤ N.factorial * typeNumber N d
```

Formal text:

```lean
theorem lower_bound_all_types (d : ℕ) (hd : 4 ≤ d) :
    (d : ℝ) - 3 < d * (((d / 2 : ℕ) : ℝ) - 1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (N : ℝ) ^ (((d : ℝ) - 3 - ε) * N) ≤ typeNumber N d ∧
      (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ uniqueNumber N d ∧
      uniqueNumber N d ≤ typeNumber N d
```

Formal text:

```lean
theorem comparison_dim_four (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ ((1 - ε) * N) ≤ typeNumber N 4 ∧ (N : ℝ) ^ ((4 - ε) * N) ≤ uniqueNumber N 4
```

Differences and notes:

- Statement reader: `remark_1_3_comparison` WEAKER. Missing: part (a) and the step on the N! labellings; `VertexNumbers.every_number` and `labellings_le` have them. When this reading was made, the two published bounds were hypotheses; they are now proved, and nothing else in the statement changed.
- Reader: `comparison_dim_four` SAME as the printed comparison for `d = 4`. `lower_bound_all_types` STRONGER: each `d ≥ 4`. When this reading was made, both had the cited theorem as a hypothesis; it is now proved, and nothing else in the statements changed.
- Reader: `remark_1_3_comparison` WEAKER than the whole remark, missing part (a) and the step on the `N!` labellings; these are `VertexNumbers.every_number` and `labellings_le` (STRONGER). No reading compared all of them together with the print.
- Reading of 1 January 2027, of the present statements: an AI reader put them into words from the Lean code without its comments and then compared them with the print and with this entry. `comparison_dim_four` SAME and `lower_bound_all_types` STRONGER, as above; `remark_1_3_comparison` WEAKER than the whole remark, with the same missing parts. `published_lower` and `alon` say what the formal texts above say. The article of Alon was not at hand, so this reading does not decide whether the article states more.
- The print compares the bounds for `d = 4`, where the exponents are 4 and 1. The theorem has this for each `d ≥ 4`, with the exponents `d(⌊d/2⌋ - 1)` and `d - 3`.
- "So for $d=4$ the exponent $4$ in Theorem 1.2 is larger" is `comparison_dim_four`, which has the two exponents `1 - ε` and `4 - ε`. The last two sentences of the remark say what the comparison does not claim.
- The upper bound `N^((d^2+ε)N)` and the values of the constant for `d = 5, .., 9` are not in the print. The theorem `SignPatterns.alon` serves the upper bound only.
- `typeNumber N d` is the number of the types without labels, `labelledNumber N d` that of the labelled types, and `uniqueNumber N d` that of the types of the projectively unique polytopes.

## Theorem 1.4

Printed text:

> Let $K$ be a real number field. There are infinitely many combinatorial types of projectively unique $4$-polytopes $P$ with the following property.
> For each subfield $L$ of $\mathbb R$, the polytope $P$ has a realization over $L$ if and only if $K\subseteq L$.

Status: proved. Lean: `UniquePolytopes.thm_field`; in `Challenge.lean`: `Theorem_1_4`.

In `Challenge.lean`:

```lean
def Theorem_1_4 : Prop :=
  ∀ K : Subfield ℝ, FiniteDimensional ℚ K →
    InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L
```

Differences and notes:

- Reader: SAME for `thm_field`. A separate AI reader read the Lean statement and its definitions without the paper and without the proof; a comparison of that reading with the print found no difference in content. This was before version 2 of the paper; the Lean statement did not change after it.
- A real number field is a subfield `K` of `ℝ` of finite degree over `ℚ`.
- A realization over `L` is a polytope with an isomorphic face lattice whose vertices have all coordinates in `L`, as in the paper.

## Theorem 1.5

Printed text:

> The following holds for $4$-polytopes.
>
> **(a)** For each integer $k\ge0$ there is a projectively unique $4$-polytope that is not a pyramid and has $f_{03}+k<4(f_0+f_3)$. So (1.1) fails for infinitely many types of projectively unique $4$-polytopes that are not pyramids. This stays so for every other constant in place of $24$.
>
> **(b)** Let $P$ be a $4$-polytope that is not a pyramid. If $P$ is isolated over $\mathbb C$ in the sense of Definition 12.1, then $P$ satisfies (1.1).

Status: proved. Lean: `UniquePolytopes.thm_flag_false`, `UniquePolytopes.thm_flag_iso`; in `Challenge.lean`: `Theorem_1_5_a`, `Theorem_1_5_b`.

In `Challenge.lean`:

```lean
def Theorem_1_5_a : Prop :=
  (∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
      f03 v + k < 4 * (f0 v + f3 v)) ∧
    ∀ C : ℝ, InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
      ¬ ((f03 v : ℝ) ≥ 4 * (f0 v + f3 v) - C)
```

In `Challenge.lean`:

```lean
def Theorem_1_5_b : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ), IsPolytope v → ¬ IsPyramid v → IsolatedOverC v →
    (f03 v : ℝ) ≥ 4 * (f0 v + f3 v) - 24
```

Differences and notes:

- Statement reader, for `Theorem_1_5_a` and `Theorem_1_5_b` in `Challenge.lean` (proved in `Solution.lean`): SAME for parts (a) and (b).
- (a) "Every other constant" is every real number `C`.
- (a) and (b): `f_0`, `f_3` and `f_03` are the numbers of vertices, of facets, and of pairs of a facet and a vertex on it. In `Challenge.lean` a facet is a face of dimension `d - 1`.
- (b) Definition 12.1 is stated for the facet forms `a_F` of `P`, which are fixed up to positive factors. The Lean definition asks for one choice of these factors. The printed condition gives the Lean condition, so the Lean theorem covers every polytope of the printed one.
- (b) The Lean theorem has no hypothesis on heights of ideals or on dimensions of varieties: what the proof needs of this kind is proved in `Library/FlagInequality/Core.lean`.

## Lemma 2.1

Printed text:

> Let $d\ge2$.
>
> **(a)** The pyramid over a projectively unique $d$-polytope is a projectively unique $(d+1)$-polytope.
>
> **(b)** If the pyramids over two $d$-polytopes $P$ and $P'$ are combinatorially equivalent, then $P$ and $P'$ are combinatorially equivalent.
>
> **(c)** Let $L$ be a subfield of $\mathbb R$. The pyramid over a $d$-polytope $P$ has a realization over $L$ if and only if $P$ has one.

Status: proved. Lean: `UniquePolytopes.lem_pyramid_pu`, `UniquePolytopes.lem_pyramid_type`, `UniquePolytopes.PyramidField.pyramid_realization` (part (c); file `Remarks/PyramidField.lean`).

Formal text:

```lean
theorem lem_pyramid_pu {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v)
    {w : Option V → Fin (d + 1) → ℝ} (h : IsPyramidOver v w) : IsPolytope w ∧ ProjectivelyUnique w
```

Formal text:

```lean
theorem lem_pyramid_type {V V' : Type} {d : ℕ} {v : V → Fin d → ℝ} {v' : V' → Fin d → ℝ} {w : Option V → Fin (d + 1) → ℝ}
    {w' : Option V' → Fin (d + 1) → ℝ} (h : IsPyramidOver v w) (h' : IsPyramidOver v' w') (hc : CombEquiv w w') : CombEquiv v v'
```

Formal text:

```lean
theorem pyramid_realization {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {w : Option V → Fin (d + 1) → ℝ}
    (hw : PL.U1.IsPyramidOver v w) (L : Subfield ℝ) : HasRealizationOver w L ↔ HasRealizationOver v L
```

Differences and notes:

- Statement reader: `lem_pyramid_pu` STRONGER. Each natural number d, not only d >= 2. `lem_pyramid_type` STRONGER. Each natural number d, and the two families need not be polytopes.
- `IsPyramidOver v w`: the base of `w` is the image of `v` under an injective affine map, and the apex is outside of the affine hull of the base.
- More general than the print: `d` is any natural number, and part (b) holds for all families of points.
- Reader for part (c): STRONGER, only in the range of `d`: `pyramid_realization` has every `d`. The pyramid is any pyramid over `v`, with any apex, and `v` need not be projectively unique. The Lean proof is the printed one.
- The Lean proof of (b) is not the printed one: it exchanges the two possible apexes, and the print compares two facets.

## Lemma 3.1

Printed text:

> The holes and rims are given in Table 3.1, with all choices of signs. For $D'$ and $X'$ we exchange the two coordinates in $D$ and $X$.

Status: proved. Lean: `UniquePolytopes.lem_holes`.

Formal text:

```lean
variable {n : ℕ}
theorem lem_holes (hn : 42 ≤ n) (_h5 : n.Coprime 5) (i j : ZMod n) :
    ({s : Cl n | phi s (capPt .D (i, j)) < 0} = {(i, j), (i + 1, j)} ∧
      {s : Cl n | phi s (capPt .D (i, j)) = 0} = {(i - 1, j), (i + 2, j), (i, j + 1), (i, j - 1), (i + 1, j + 1), (i + 1, j - 1)}) ∧
    ({s : Cl n | phi s (capPt .D' (i, j)) < 0} = {(i, j), (i, j + 1)} ∧
      {s : Cl n | phi s (capPt .D' (i, j)) = 0} = {(i, j - 1), (i, j + 2), (i + 1, j), (i - 1, j), (i + 1, j + 1), (i - 1, j + 1)}) ∧
    ({s : Cl n | phi s (capPt .X (i, j)) < 0} = {(i, j), (i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)} ∧
      {s : Cl n | phi s (capPt .X (i, j)) = 0} = {(i + 2, j), (i - 2, j), (i + 1, j + 1), (i + 1, j - 1), (i - 1, j + 1), (i - 1, j - 1)}) ∧
    ({s : Cl n | phi s (capPt .X' (i, j)) < 0} = {(i, j), (i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)} ∧
      {s : Cl n | phi s (capPt .X' (i, j)) = 0} = {(i, j + 2), (i, j - 2), (i + 1, j + 1), (i + 1, j - 1), (i - 1, j + 1), (i - 1, j - 1)}) ∧
    ({s : Cl n | phi s (capPt .O (i, j)) < 0} = {(i, j)} ∧
      {s : Cl n | phi s (capPt .O (i, j)) = 0} = {(i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)})
```

Differences and notes:

- Reader: SAME for `lem_holes`. A separate AI reader read the Lean statement and its definitions without the paper and without the proof; a comparison of that reading with the print found no difference in content. This was before version 2 of the paper; the Lean statement did not change after it.
- Table 3.1 is written out: for each of the five kinds of caps, the set of the cells where the form is negative (the hole) and the set where it is `0` (the rim).
- The assumptions of Section 3 on `n` are hypotheses: `n ≥ 42`, `n` prime to `5`.

## Lemma 3.2

Printed text:

> If two cells are equal or adjacent and each of them lies in the hole of a cap in $\mathcal C$, then it is the same cap.

Status: proved. Lean: `UniquePolytopes.lem_samecap`.

Formal text:

```lean
variable {n : ℕ}
theorem lem_samecap (hn : 42 ≤ n) (_h5 : n.Coprime 5) (S : Finset (Cl n)) (hS : Allowed S) {w w' : Fin 4 → ℝ} (hw : w ∈ CapSet S) (hw' : w' ∈ CapSet S)
    {s s' : Cl n} (hs : s = s' ∨ Adj s s') (h : phi s w < 0) (h' : phi s' w' < 0) : w = w'
```

Differences and notes:

- Statement reader: `lem_samecap` SAME. `lem_samecap_short` SAME.
- A cap is given as a point, and "the same cap" says that the two points are equal.
- The set `T` of the paper is `S`.
- Second proof: `ShortProofs.SameCap.lem_samecap_short` in `ShortProofs/SameCap.lean`, with the same statement. It follows the printed proof.

## Definition 3.3

Printed text:

> $P_{n,T}$ is the convex hull of the $2n$ points $v_t,u_r$ and the $6n+|T|$ caps in $\mathcal C$.

Status: definition. Lean: `PL.U1.Points`; the printed form is `UniquePolytopes.PrintedDefinitions.P`, `UniquePolytopes.PrintedDefinitions.definition_3_3`, `UniquePolytopes.PrintedDefinitions.points_formal` (file `Remarks/Definitions.lean`).

Formal text (`Library/PaperForms/CapTable.lean`):

```lean
def Points (S : Finset (Cl n)) : Set (Fin 4 → ℝ) := {x | (∃ t : ZMod n, x = pr (v t) 0) ∨ (∃ r : ZMod n, x = pr 0 (v r)) ∨ x ∈ CapSet S}
```

Formal text:

```lean
noncomputable def P (n : ℕ) (T : Finset (ZMod n × ZMod n)) : Set (Fin 4 → ℝ) :=
  convexHull ℝ (Set.range (fun t : ZMod n => pair (vertex t) 0) ∪ Set.range (fun r : ZMod n => pair 0 (vertex r)) ∪ caps T)
```

Formal text:

```lean
theorem definition_3_3 {n : ℕ} (hn : 42 ≤ n) (h5 : n.Coprime 5) (T : Finset (ZMod n × ZMod n)) (hT : Allowed T) :
    P n T = convexHull ℝ (points T) ∧
    (Set.range (fun t : ZMod n => pair (vertex t) 0) ∪ Set.range (fun r : ZMod n => pair 0 (vertex r))).ncard = 2 * n ∧
    (caps T).ncard = 6 * n + T.card ∧ (P n T).extremePoints ℝ = points T
```

Formal text:

```lean
theorem points_formal {n : ℕ} [NeZero n] (T : Finset (ZMod n × ZMod n)) : points T = PL.U1.Points T
```

Differences and notes:

- Statement reader: `Points` SAME. The set of the points v_t, u_r and the caps; the polytope is its convex hull. `P` SAME.
- The definition has the set of the points `v_t`, `u_r` and the caps. `P_{n,T}` is the convex hull of this set (Theorem 3.4). `PT4.Lnk.P S` is the same set as a family with named points, and `PL.U1.points_range` says so.
- `P n T` is the convex hull as printed. `definition_3_3` proves the numbers `2n` and `6n + |T|` for `n ≥ 42` prime to 5, and that the extreme points are these points. `points_formal` says that the point sets of the two forms are equal. Reader: `definition_3_3` STRONGER, `points_formal` SAME.

## Theorem 3.4

Printed text:

> Let $n\ge42$ be prime to $5$, and let $T$ be a set of cells as above. Then $P_{n,T}$ has exactly $8n+|T|$ vertices and is projectively unique.

Status: proved. Lean: `UniquePolytopes.thm_PnT`; in `Challenge.lean`: `Theorem_3_4`.

In `Challenge.lean`:

```lean
def Theorem_3_4 : Prop :=
  ∀ n : ℕ, 42 ≤ n → n.Coprime 5 → ∀ T : Finset (ZMod n × ZMod n), Allowed T →
    (convexHull ℝ (points T)).extremePoints ℝ = points T ∧ (points T).ncard = 8 * n + T.card ∧
      ∃ (ι : Type) (_ : Fintype ι) (p : ι → Fin 4 → ℝ), Set.range p = points T ∧ IsPolytope p ∧ ProjectivelyUnique p
```

Differences and notes:

- Statement reader, for `Theorem_3_4` in `Challenge.lean` (proved in `Solution.lean`): SAME.
- The Lean statement has three parts: the listed points are the extreme points of their convex hull; there are `8n + |T|` of them; the family of the vertices is projectively unique.
- "A set of cells as above" is `Allowed`: the residue of each cell of `T` is an odd number from `37` to `n - 11`.

## Lemma 3.5

Printed text:

> Let $x$ be one of the points $v_t$, $u_r$, $w\in\mathcal C$. The forms $\varphi_{t,r}$ of all open cells $(t,r)$ with $\varphi_{t,r}(x)=0$ have the common kernel $\langle x\rangle$ in $\mathbb R^5$.

Status: proved. Lean: `UniquePolytopes.lem_kernel`.

Formal text:

```lean
variable {n : ℕ}
theorem lem_kernel (hn : 42 ≤ n) (h5 : n.Coprime 5) (S : Finset (Cl n)) (hS : Allowed S) {x : Fin 4 → ℝ} (hx : x ∈ Points S) :
    (⨅ s ∈ {s : Cl n | Open S s ∧ phi s x = 0}, LinearMap.ker (phiL s)) = Submodule.span ℝ {((1, x) : ℝ × (Fin 4 → ℝ))}
```

Differences and notes:

- Statement reader: `lem_kernel_short` SAME.
- `phiL s` is the linear form `φ_{t,r}` on `ℝ × ℝ^4`, and the point `x` has the vector `(1, x)`.
- Second proof: `ShortProofs.Kernel.lem_kernel_short` in `ShortProofs/Kernel.lean`, with the same statement. It follows the printed proof.

## Lemma 3.6

Printed text:

> The following holds for $P_{n,T}$.
>
> **(a)** For each open cell $(t,r)$ the function $\varphi_{t,r}$ is the form of a facet of $P_{n,T}$. The vertices of this facet are $v_{t-1},v_t,u_{r-1},u_r$ and the caps in $\mathcal C$ that have $(t,r)$ in the rim.
>
> **(b)** The $8n+|T|$ points $v_t$, $u_r$ and $w\in\mathcal C$ are different vertices of $P_{n,T}$.

Status: proved. Lean: `UniquePolytopes.lem_facets`.

Formal text:

```lean
variable {n : ℕ} {S : Finset (Cl n)}
theorem lem_facets (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) :
    (∀ t r, Open S (t, r) → (∀ b, 0 ≤ phi (t, r) (P S b)) ∧ {b | phi (t, r) (P S b) = 0} = FacetNames S t r ∧ PT4.PapForm.IsFacet (P S) (FacetNames S t r)) ∧
    (Function.Injective (P S) ∧ affineSpan ℝ (Set.range (P S)) = ⊤ ∧ (convexHull ℝ (Set.range (P S))).extremePoints ℝ = Set.range (P S) ∧
      Nat.card (PT4.Lnk.Vx n S) = 8 * n + S.card ∧ (Set.range (P S)).ncard = 8 * n + S.card ∧ Set.range (fun c => P S (.inr c)) = CapSet S)
```

Differences and notes:

- Reader: SAME for `lem_facets`. A separate AI reader read the Lean statement and its definitions without the paper and without the proof; a comparison of that reading with the print found no difference in content. This was before version 2 of the paper; the Lean statement did not change after it.
- (a) The Lean statement has three parts: the form is `≥ 0` at all vertices; its zeros are the vertices named in the print; they are the vertices of a facet.
- (b) The points are different, they are the extreme points of their convex hull, and there are `8n + |T|` of them.

## Lemma 4.1

Printed text:

> $\dim V=\dim U=3$.

Status: proved. Lean: `UniquePolytopes.lem_planes`.

Formal text:

```lean
variable {n : ℕ} {S : Finset (Cl n)}
theorem lem_planes (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : PT4.Lnk.Vx n S ≃ κ) (hσ : PU6.IsCombIso (P S) q σ) :
    finrank ℝ (VV (S := S) fun b => (1, q (σ b))) = 3 ∧ finrank ℝ (UU (S := S) fun b => (1, q (σ b))) = 3
```

Differences and notes:

- Reader: SAME for `lem_planes`. A separate AI reader read the Lean statement and its definitions without the paper and without the proof; a comparison of that reading with the print found no difference in content. This was before version 2 of the paper; the Lean statement did not change after it.
- The setting of Section 4 is written out: `σ` is an isomorphism from the face lattice of `P_{n,T}` to that of `q`. The Lean statement asks nothing else of the family `q`; the paper has a polytope.

## Lemma 4.2

Printed text:

> $V\cap U$ is a line $\langle o\rangle$, and $V+U=\mathbb R^5$. For a suitable $o$ and suitable positive factors of the forms, there are linear forms $\alpha_t$ on $V$ and $\beta_r$ on $U$ with $\alpha_t(o)=\beta_r(o)=1$ and
>
> $$\psi_{t,r}|_V=\alpha_t,\qquad\psi_{t,r}|_U=\beta_r\qquad\text{for all open cells }(t,r).\tag{4.1}$$

Status: proved. Lean: `UniquePolytopes.lem_centre`.

Formal text:

```lean
variable {n : ℕ} {S : Finset (Cl n)}
theorem lem_centre (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : PT4.Lnk.Vx n S ≃ κ) (_hσ : PU6.IsCombIso (P S) q σ)
    (ψ : Cl n → Dual ℝ R5) (hψ : CellForms S (fun b => (1, q (σ b))) ψ) :
    ∃ (o : R5) (c : Cl n → ℝ) (α : ZMod n → Dual ℝ (VV (S := S) fun b => (1, q (σ b)))) (β : ZMod n → Dual ℝ (UU (S := S) fun b => (1, q (σ b)))),
      VV (S := S) (fun b => (1, q (σ b))) ⊓ UU (S := S) (fun b => (1, q (σ b))) = Submodule.span ℝ {o} ∧ o ≠ 0 ∧
      VV (S := S) (fun b => (1, q (σ b))) ⊔ UU (S := S) (fun b => (1, q (σ b))) = ⊤ ∧
      (∀ s, 0 < c s) ∧ CellForms S (fun b => (1, q (σ b))) (fun s => c s • ψ s) ∧ Centre42 S (fun b => (1, q (σ b))) (fun s => c s • ψ s) o α β
```

Differences and notes:

- Reader: SAME for `lem_centre`. A separate AI reader read the Lean statement and its definitions without the paper and without the proof; a comparison of that reading with the print found no difference in content. This was before version 2 of the paper; the Lean statement did not change after it.
- `CellForms` says that `ψ_{t,r}` is a form of the facet of the open cell `(t,r)`. The factors are the numbers `c s > 0`. `Centre42` holds the equations `α_t(o) = β_r(o) = 1` and (4.1).

## Lemma 5.1

Printed text:

> For each $i$ the line $\alpha_{i-1}\alpha_{i+2}$ is parallel to the line $\alpha_i\alpha_{i+1}$, and the line $\alpha_{i-2}\alpha_{i+2}$ is parallel to the line $\alpha_{i-1}\alpha_{i+1}$. The same holds for the points $\beta_r$.

Status: proved. Lean: `UniquePolytopes.lem_parallel`.

Formal text:

```lean
variable {n : ℕ} {S : Finset (Cl n)}
theorem lem_parallel (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (_hq : PU6.IsPolytope q) (σ : Vx n S ≃ κ)
    (_hσ : PU6.IsCombIso (P S) q σ) (ψ : Cl n → Dual ℝ R5) (hψ : CellForms S (fun a => (1, q (σ a))) ψ) (o : R5)
    (α : ZMod n → Dual ℝ (VV (S := S) fun a => (1, q (σ a)))) (β : ZMod n → Dual ℝ (UU (S := S) fun a => (1, q (σ a))))
    (hc : Centre42 S (fun a => (1, q (σ a))) ψ o α β) :
    (∀ i, (α (i - 1) ≠ α (i + 2) ∧ α i ≠ α (i + 1) ∧ line[ℝ, α (i - 1), α (i + 2)] ∥ line[ℝ, α i, α (i + 1)]) ∧
      (α (i - 2) ≠ α (i + 2) ∧ α (i - 1) ≠ α (i + 1) ∧ line[ℝ, α (i - 2), α (i + 2)] ∥ line[ℝ, α (i - 1), α (i + 1)])) ∧
    ∀ i, (β (i - 1) ≠ β (i + 2) ∧ β i ≠ β (i + 1) ∧ line[ℝ, β (i - 1), β (i + 2)] ∥ line[ℝ, β i, β (i + 1)]) ∧
      (β (i - 2) ≠ β (i + 2) ∧ β (i - 1) ≠ β (i + 1) ∧ line[ℝ, β (i - 2), β (i + 2)] ∥ line[ℝ, β (i - 1), β (i + 1)])
```

Differences and notes:

- Statement reader: `lem_parallel` SAME. The forms, the point o and the points alpha_t, beta_r are those of Lemma 4.2, and lem_centre says that they exist.
- `∥` is the relation `AffineSubspace.Parallel` of Mathlib: one of the lines is a translate of the other. Lean also proves that the two points of each line are different.

## Lemma 5.2

Printed text:

> There is an affine bijection $\mathbb R^2\to E_V$ that maps $a_t$ to $\alpha_t$ for all $t$. The same holds for $E_U$ and the points $\beta_t$.

Status: proved. Lean: `UniquePolytopes.lem_regular`.

Formal text:

```lean
variable {n : ℕ} {S : Finset (Cl n)}
theorem lem_regular (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : PT4.Lnk.Vx n S ≃ κ) (hσ : PU6.IsCombIso (P S) q σ)
    (ψ : Cl n → Dual ℝ R5) (hψ : CellForms S (fun b => (1, q (σ b))) ψ) (o : R5) (α : ZMod n → Dual ℝ (VV (S := S) fun b => (1, q (σ b)))) (β : ZMod n → Dual ℝ (UU (S := S) fun b => (1, q (σ b))))
    (hc : Centre42 S (fun b => (1, q (σ b))) ψ o α β) :
    (∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (VV (S := S) fun b => (1, q (σ b))), Function.Injective γ ∧ Set.range γ = {f | f ⟨o, hc.oV⟩ = 1} ∧ ∀ t, γ (a t 0, a t 1) = α t) ∧
    ∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (UU (S := S) fun b => (1, q (σ b))), Function.Injective γ ∧ Set.range γ = {f | f ⟨o, hc.oU⟩ = 1} ∧ ∀ r, γ (a r 0, a r 1) = β r
```

Differences and notes:

- Reader: SAME for `lem_regular`. A separate AI reader read the Lean statement and its definitions without the paper and without the proof; a comparison of that reading with the print found no difference in content. This was before version 2 of the paper; the Lean statement did not change after it.
- An affine bijection from the plane to `E_V` is an injective affine map to the dual of `V` with the image `E_V`.
- The Lean proof is not the printed one: it uses a theorem on the caps as level sets, and not the rotation of the polygon.

## Proposition 7.1

Printed text:

> Let $d\ge4$.
>
> **(a)** For each $N\ge384+(d-4)$ there is a projectively unique $d$-polytope with exactly $N$ vertices that is not a pyramid. Hence there are infinitely many combinatorial types of such polytopes.
>
> **(b)** Let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(1-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices that are not pyramids, no two of them combinatorially equivalent.

Status: proved. Lean: `UniquePolytopes.Strength.non_pyramids`, `UniquePolytopes.Strength.non_pyramids_infinite`, `UniquePolytopes.Strength.non_pyramid_count` (files `Remarks/NonPyramids.lean`, `Remarks/NonPyramidCount.lean`).

Formal text:

```lean
theorem non_pyramids (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : 384 + (d - 4) ≤ N) :
    ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v
theorem non_pyramids_infinite (d : ℕ) (hd : 4 ≤ d) : InfinitelyManyTypes (d := d) fun v => ProjectivelyUnique v ∧ ¬ IsPyramid v
```

Formal text:

```lean
theorem non_pyramid_count (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((1 - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t) ∧ ¬ IsPyramid (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)
```

Differences and notes:

- Reader: `non_pyramids` SAME, for the first sentence of part (a). STRONGER than the first sentence of Theorem 1.1. `non_pyramids_infinite` SAME, for the second sentence of part (a). STRONGER than the second sentence of Theorem 1.1. `non_pyramid_count` SAME, for part (b). The exponent is 1 here and 4 in Theorem 1.2.
- The definitions `IsPolytope`, `ProjectivelyUnique` and `CombEquiv` are those of `Challenge.lean`; `IsPyramid` says that a facet contains all vertices except one.

## Lemma 8.1

Printed text:

> Let (G2) hold, and let no two caps in $\mathcal C$ be proportional. Let $S$ be a finite set of linear forms on $\mathcal F$ that contains the values at all open cells. Suppose that each form in $S$ is non-negative on the set $\mathcal L=\{v_0,\dots,v_{n-1},u_0,\dots,u_{m-1}\}\cup\mathcal C$. Suppose also that for each $w\in\mathcal C$ the forms in $S$ that are $0$ at $w$ have the common kernel $\langle w\rangle$. Then there are a linear bijection from $\mathcal F$ to $\mathbb R^5$ and a polytope $P$ with the following properties.
>
> **(a)** The bijection maps the elements of $\mathcal L$ to positive multiples of the vectors of the vertices of $P$, and $P$ has $n+m+|\mathcal C|$ vertices.
>
> **(b)** For each open cell $s=(x_t,z_r)$ the value at $s$ is the form of a facet of $P$. The vertices of this facet are $v_{t-1},v_t,u_{r-1},u_r$ and the caps with $s$ in the rim.

Status: proved. Lean: `UniquePolytopes.lem_model`.

Formal text:

```lean
variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}
theorem lem_model (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (fin : CC.Finite) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (np : ∀ w ∈ CC, ∀ w' ∈ CC, w ≠ w' → ∀ k : ℝ, w'.vec ≠ k • w.vec)
    (S : Set (Dual ℝ (Fin 5 → ℝ))) (hS : S.Finite) (val : ∀ t r, t < n → r < m → OpenC x z CC t r → ∃ ψ ∈ S, ∀ e, ψ e = fn e (x t) (z r))
    (nonneg : ∀ ψ ∈ S, ∀ y, 0 ≤ ψ (vec8 n m x z CC y)) (ker : ∀ w ∈ CC, ∀ e, (∀ ψ ∈ S, ψ w.vec = 0 → ψ e = 0) → ∃ k : ℝ, e = k • w.vec) :
    ∃ p, IsModel n m x z CC p ∧ Function.Injective p ∧ Nat.card (Nm n m CC) = n + m + CC.ncard
```

Differences and notes:

- Statement reader: `lem_model` SAME. `lem_model_short` SAME.
- `IsModel p` holds the linear bijection, part (a) and part (b).
- The hypothesis on the common kernel asks for one inclusion only. The other one is clear, so the hypothesis is not stronger.
- The columns and rows are strictly increasing sequences with `n, m ≥ 5`, as in Section 8.
- Second proof: `ShortProofs.Model.lem_model_short` in `ShortProofs/Model.lean`, with the same statement. It follows the printed proof.

## Proposition 8.2

Printed text:

> The following holds for $P$ and $Q$.
>
> **(a)** $\dim V=\dim U=3$, and $V\cap U$ is a line $\langle o\rangle$.
>
> **(b)** The statements (4.1), (5.1) and (5.2) hold here, with $n$ points $\alpha_t$ and $m$ points $\beta_r$.
>
> **(c)** Suppose that there are affine bijections $\mathbb R^2\to E_V$ with $(x_t,x_t^2)\mapsto\alpha_t$ for all $t$ and $\mathbb R^2\to E_U$ with $(z_r,z_r^2)\mapsto\beta_r$ for all $r$. Then there is a linear bijection $G:\mathbb R^5\to\mathcal F$ with
>
> $$(Gy)(s)=\psi_s(y)\qquad\text{for all }y\in\mathbb R^5\text{ and all open cells }s .\tag{8.3}$$
>
> It maps each vertex $v_t$, $u_r$ of $Q$ to a positive multiple of the function with the same name. The same holds for each vertex of $Q$ that belongs to a rigid cap with an open rim.

Status: proved. Lean: `UniquePolytopes.prop_reduction`.

Formal text:

```lean
variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}
theorem prop_reduction (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ) :
    (finrank ℝ (V8 (Xq q σ)) = 3 ∧ finrank ℝ (U8 (Xq q σ)) = 3 ∧ ∃ o : E5, o ≠ 0 ∧ V8 (Xq q σ) ⊓ U8 (Xq q σ) = Submodule.span ℝ {o}) ∧
    (∃ ψ, CellForms8 x z (Xq q σ) ψ) ∧
    (∀ φ, CellForms8 x z (Xq q σ) φ → ∃ (c : ZMod n → ZMod m → ℝ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))),
      (∀ t r, 0 < c t r) ∧ CellForms8 x z (Xq q σ) (fun t r => c t r • φ t r) ∧ Centre8 x z (Xq q σ) (fun t r => c t r • φ t r) o α β) ∧
    ∀ (ψ : ZMod n → ZMod m → Dual ℝ E5) (_ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))) (C : Centre8 x z (Xq q σ) ψ o α β),
      V8 (Xq q σ) ⊓ U8 (Xq q σ) = Submodule.span ℝ {o} ∧
      (ConvexGon (⟨o, C.oV⟩ : V8 (Xq q σ)) α ∧ ConvexGon (⟨o, C.oU⟩ : U8 (Xq q σ)) β) ∧
      ((∀ w : E5, ∃ (y : V8 (Xq q σ)) (y' : U8 (Xq q σ)), w = y + y') ∧
        ∀ (y : V8 (Xq q σ)) (y' : U8 (Xq q σ)) t r, OpenC x z CC t.val r.val → ψ t r (y + y') = α t y + β r y') ∧
      ∀ (γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (V8 (Xq q σ))) (_ : Function.Injective γ) (_ : Set.range γ = {a | a ⟨o, C.oV⟩ = 1}) (_ : ∀ t : ZMod n, γ (x t.val, x t.val ^ 2) = α t)
        (γ' : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (U8 (Xq q σ))) (_ : Function.Injective γ') (_ : Set.range γ' = {b | b ⟨o, C.oU⟩ = 1}) (_ : ∀ r : ZMod m, γ' (z r.val, z r.val ^ 2) = β r),
        ∃ G : E5 ≃ₗ[ℝ] (Fin 5 → ℝ), (∀ y, ∀ t r, OpenC x z CC t.val r.val → fn (G y) (x t.val) (z r.val) = ψ t r y) ∧
          (∀ t : ZMod n, ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inl t))) = k • vec8 n m x z CC (.inl t)) ∧
          (∀ r : ZMod m, ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inr (.inl r)))) = k • vec8 n m x z CC (.inr (.inl r))) ∧
          ∀ w : CC, Rigid n m x z w.1 → (∀ t r, t < n → r < m → w.1.F (x t) (z r) = 0 → OpenC x z CC t r) → ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inr (.inr w)))) = k • vec8 n m x z CC (.inr (.inr w))
```

Differences and notes:

- Statement reader: `prop_reduction_short` SAME.
- The setting is written out: `P` is a polytope as in Lemma 8.1 with (G2), (G3), (G4), and `Q` is a polytope with an isomorphism from the face lattice of `P`.
- Part (b) holds for each choice of the facet forms: there are positive factors, a vector `o` and forms `α_t`, `β_r` with (4.1), and (5.1) and (5.2) hold for all such choices.
- Second proof: `ShortProofs.Reduction.prop_reduction_short` in `ShortProofs/Reduction.lean`, with the same statement. It follows the printed proof.

## Proposition 9.1

Printed text:

> Let $P$ and $Q$ be as in Proposition 8.2. We write $\alpha_x$ and $\beta_z$ for the points of the column $x$ and of the row $z$. Suppose that $\mathcal C$ contains the following caps, that all points in the third column of Table 9.1 are cells for these caps, and that these cells are open:
> a cap $D(i,\cdot)$ for each $i=1,\dots,N-2$ and a cap $X(i,\cdot)$ for each $i=2,\dots,N-2$;
> a cap $D'(\cdot,j)$ for each $j=1,\dots,M-2$ and a cap $X'(\cdot,j)$ for each $j=2,\dots,M-2$;
> and three level caps $L_1(c,c')$, $L_2(d,c')$, $L_3(e,e')$ with integers $c,d,c',e,e'$ such that $4\le c,d\le N-4$, $8\le c'\le M-8$, $8\le e\le N-8$, $4\le e'\le M-4$.
> Then there are affine bijections $\mathbb R^2\to E_V$ with $(k,k^2)\mapsto\alpha_k$ for $k=0,\dots,N$, and $\mathbb R^2\to E_U$ with $(k,k^2)\mapsto\beta_k$ for $k=0,\dots,M$.

Status: proved. Lean: `UniquePolytopes.prop_integer`.

Formal text:

```lean
variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}
theorem prop_integer (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))) (C : Centre8 x z (Xq q σ) ψ o α β)
    {N M : ℤ} (hcol : ∀ k : ℤ, 0 ≤ k → k ≤ N → ∃ t, t < n ∧ x t = k) (hrow : ∀ k : ℤ, 0 ≤ k → k ≤ M → ∃ r, r < m ∧ z r = k)
    (hD : ∀ i : ℤ, 1 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fD i j) (cD i j))
    (hX : ∀ i : ℤ, 2 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fX i j) (cX i j))
    (hD' : ∀ j : ℤ, 1 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fD' i j) (cD' i j))
    (hX' : ∀ j : ℤ, 2 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fX' i j) (cX' i j))
    {c d c' e e' : ℤ} (hc4 : 4 ≤ c ∧ c ≤ N - 4) (hd4 : 4 ≤ d ∧ d ≤ N - 4) (hc8 : 8 ≤ c' ∧ c' ≤ M - 8) (he8 : 8 ≤ e ∧ e ≤ N - 8) (he4 : 4 ≤ e' ∧ e' ≤ M - 4)
    (hL1 : HasCap n m x z CC (fL1 c c') (cL1 c c')) (hL2 : HasCap n m x z CC (fL2 d c') (cL2 d c')) (hL3 : HasCap n m x z CC (fL3 e e') (cL3 e e')) :
    (∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (V8 (Xq q σ)), Function.Injective γ ∧ Set.range γ = {f | f ⟨o, C.oV⟩ = 1} ∧
      ∀ (k : ℤ) (t : ZMod n), 0 ≤ k → k ≤ N → x t.val = k → γ ((k : ℝ), (k : ℝ) ^ 2) = α t) ∧
    ∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (U8 (Xq q σ)), Function.Injective γ ∧ Set.range γ = {f | f ⟨o, C.oU⟩ = 1} ∧
      ∀ (k : ℤ) (r : ZMod m), 0 ≤ k → k ≤ M → z r.val = k → γ ((k : ℝ), (k : ℝ) ^ 2) = β r
```

Differences and notes:

- Statement reader: `prop_integer_short` SAME.
- `HasCap` says that `𝒞` contains the cap with the given formula of Table 9.1, and that the points of the third column of the table are open cells.
- The affine bijections are given as in Lemma 5.2.
- Second proof: `ShortProofs.IntegerPoints.prop_integer_short` in `ShortProofs/IntegerPoints.lean`, with the same statement. It follows the printed proof.

## Definition 10.1

Printed text:

> An *arithmetic system* consists of integers $N_1,M_1\ge1$, a finite set $Y\subset(0,N_1)$ of real numbers that are not integers, and a finite set $\mathcal C_1$ of caps. Put $N=N_1+100$ and $M=M_1+100$. The columns are the numbers in $\{0,1,\dots,N\}\cup Y$, and the rows are $0,1,\dots,M$. The conditions are as follows.
>
> **(A1)** For $w\in\mathcal C_1$ we have $w(x,z)>0$ if $x\ge N_1$ or $z\ge M_1$.
>
> **(A2)** The hole of each cap in $\mathcal C_1$ is not empty. The holes of different caps in $\mathcal C_1$ are disjoint, and no rim cell of a cap in $\mathcal C_1$ lies in a hole of a cap in $\mathcal C_1$.
>
> **(A3)** All caps in $\mathcal C_1$ are rigid.
>
> **(A4)** The following holds for each family of points $\alpha_x\in\mathbb R^2$, where $x$ runs through the columns. Suppose that the points $\alpha_x$ are the vertices of a convex polygon in the cyclic order of the columns, and that $\alpha_k=(k,k^2)$ for the integers $k=0,\dots,N$. Suppose also that for each $w\in\mathcal C_1$ there are an affine function $f_w$ on $\mathbb R^2$ and a polynomial $g_w$ of degree at most $2$ such that $f_w(\alpha_x)+g_w(z)$ is $0$ at all rim cells $(x,z)$ of $w$ and is not $0$ at some cell. Then $\alpha_x=(x,x^2)$ for all $x\in Y$.

Status: definition. Lean: `PT4.PapLay.System`; the printed form is `UniquePolytopes.PrintedDefinitions.ArithmeticSystem`, `UniquePolytopes.PrintedDefinitions.definition_10_1`, `UniquePolytopes.PrintedDefinitions.caps_by_numbers` (file `Remarks/Definitions.lean`).

Formal text (`Library/GridLayout/Definitions.lean`):

```lean
structure System (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell) : Prop where
  hN : 1 ≤ N1
  hM : 1 ≤ M1
  hY : ∀ y ∈ Y, 0 < y ∧ y < N1 ∧ ∀ k : ℤ, y ≠ k
  caps : ∀ w ∈ C₁, IsCap w
  A1 : ∀ w ∈ C₁, ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1 : ℝ) ≤ z → 0 < w.F x z
  A2hole : ∀ w ∈ C₁, ∃ t < nn N1 Y, ∃ r < mm M1, w.F (col N1 Y t) (row r) < 0
  A2disj : ∀ w ∈ C₁, ∀ w' ∈ C₁, w ≠ w' → ∀ t < nn N1 Y, ∀ r < mm M1, ¬ (w.F (col N1 Y t) (row r) < 0 ∧ w'.F (col N1 Y t) (row r) < 0)
  A2rim : ∀ w ∈ C₁, ∀ w' ∈ C₁, ∀ t < nn N1 Y, ∀ r < mm M1, w.F (col N1 Y t) (row r) = 0 → ¬ w'.F (col N1 Y t) (row r) < 0
  A3 : ∀ w ∈ C₁, Rigid (nn N1 Y) (mm M1) (col N1 Y) row w
  A4 : A4 N1 M1 Y C₁
```

Formal text:

```lean
structure ArithmeticSystem (N₁ M₁ : ℕ) (Y : Set ℝ) (C₁ : Set (ℝ → ℝ → ℝ)) : Prop where
  one_le : 1 ≤ N₁ ∧ 1 ≤ M₁
  finite_Y : Y.Finite
  mem_Y : ∀ y ∈ Y, 0 < y ∧ y < N₁ ∧ ∀ k : ℤ, y ≠ k
  finite_C : C₁.Finite
  cap : ∀ w ∈ C₁, IsCap w
  A1 : ∀ w ∈ C₁, ∀ x z : ℝ, (N₁ : ℝ) ≤ x ∨ (M₁ : ℝ) ≤ z → 0 < w x z
  A2 : (∀ w ∈ C₁, (hole (columns N₁ Y) (rows M₁) w).Nonempty) ∧
    (∀ w ∈ C₁, ∀ w' ∈ C₁, w ≠ w' → Disjoint (hole (columns N₁ Y) (rows M₁) w) (hole (columns N₁ Y) (rows M₁) w')) ∧
    ∀ w ∈ C₁, ∀ w' ∈ C₁, Disjoint (rim (columns N₁ Y) (rows M₁) w) (hole (columns N₁ Y) (rows M₁) w')
  A3 : ∀ w ∈ C₁, ∀ F, InF F → (∀ p ∈ rim (columns N₁ Y) (rows M₁) w, F p.1 p.2 = 0) → ∃ k : ℝ, ∀ x z, F x z = k * w x z
  A4 : ∀ α : columns N₁ Y → ℝ × ℝ, IsPolygon (columns N₁ Y) α →
    (∀ x : columns N₁ Y, ∀ k : ℕ, (x : ℝ) = k → α x = ((k : ℝ), (k : ℝ) ^ 2)) →
    (∀ w ∈ C₁, ∃ (f : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (g : Polynomial ℝ), g.natDegree ≤ 2 ∧
      (∀ x : columns N₁ Y, ∀ z ∈ rows M₁, w x z = 0 → f (α x) + g.eval z = 0) ∧ ∃ x : columns N₁ Y, ∃ z ∈ rows M₁, f (α x) + g.eval z ≠ 0) →
    ∀ x : columns N₁ Y, (x : ℝ) ∈ Y → α x = ((x : ℝ), (x : ℝ) ^ 2)
```

Formal text:

```lean
theorem definition_10_1 (N₁ M₁ : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell) (hC : ∀ w ∈ C₁, PT4.PapLay.IsCap w) :
    PT4.PapLay.System N₁ M₁ Y C₁ ↔ ArithmeticSystem N₁ M₁ (Y : Set ℝ) (Ell.F '' (C₁ : Set Ell))
```

Formal text:

```lean
theorem caps_by_numbers {C₁ : Set (ℝ → ℝ → ℝ)} (hf : C₁.Finite) (hC : ∀ w ∈ C₁, IsCap w) :
    ∃ C : Finset Ell, (∀ w ∈ C, PT4.PapLay.IsCap w) ∧ Ell.F '' (C : Set Ell) = C₁
```

Differences and notes:

- (A4): "the vertices of a convex polygon in the cyclic order of the columns" says that for any two successive points there is an affine function that is `0` at these two and positive at all others.
- `System` gives a cap by five numbers and the columns by their place in the order. `ArithmeticSystem` has the printed conditions, with caps as functions. `definition_10_1` proves that the two agree, and `caps_by_numbers` that each finite set of printed caps comes from such numbers. Reader: SAME for both.

## Theorem 10.2

Printed text:

> Let an arithmetic system be given. There is a finite set $\mathcal C_0$ of rigid caps such that the set $\mathcal C=\mathcal C_0\cup\mathcal C_1$ satisfies (G1) to (G4), and the polytope $P(\mathcal C)$ is projectively unique. For each subfield $L$ of $\mathbb R$, the polytope $P(\mathcal C)$ has a realization over $L$ if and only if $Y\subset L$.

Status: proved. Lean: `UniquePolytopes.thm_completion_printed`, `UniquePolytopes.printed_caps`, `UniquePolytopes.printed_blocks` (file `PrintedCompletion.lean`), `UniquePolytopes.thm_completion` (file `Statements.lean`).

Formal text:

```lean
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset Ell}
theorem thm_completion_printed (hs : System N1 M1 Y C₁) :
    ∃ C₀ C : Finset Ell, (C₀ : Set Ell) = PT4.PapForm.C0 N1 M1 Y ∧ (∀ w, w ∈ C ↔ w ∈ C₀ ∨ w ∈ C₁) ∧ (∀ w ∈ C₀, IsCap w ∧ Rigid (nn N1 Y) (mm M1) (col N1 Y) row w) ∧
      G1 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G2 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G3 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G4 (nn N1 Y) (mm M1) (col N1 Y) row C ∧
      (∃ p, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p) ∧
      ∀ p, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p → PU6.ProjectivelyUnique p ∧
        ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), PU6.IsPolytope w ∧ PU6.CombEquiv p w ∧ ∀ i j, w i j ∈ L) ↔ ∀ y ∈ Y, y ∈ L
theorem printed_caps :
    (∀ t j : ℕ, ∀ y z : ℝ, (PT4.PapForm.Dcol N1 Y t j).F y z =
      (y - col N1 Y (t - 1)) * (y - col N1 Y (t + 1)) / ((col N1 Y t - col N1 Y (t - 1)) * (col N1 Y (t + 1) - col N1 Y t)) + 1 / 2 * (z - j) * (z - j - 1)) ∧
    ∀ i j x z : ℝ, (PT4.Arith.eD i j).F x z = 1 / 2 * (x - i) * (x - i - 1) + (z - j) ^ 2 - 1 ∧ (PT4.Arith.eD' i j).F x z = (x - i) ^ 2 - 1 + 1 / 2 * (z - j) * (z - j - 1) ∧
      (PT4.Arith.eX i j).F x z = 1 / 3 * ((x - i) ^ 2 - 1) + (z - j) ^ 2 - 1 ∧ (PT4.Arith.eX' i j).F x z = (x - i) ^ 2 - 1 + 1 / 3 * ((z - j) ^ 2 - 1) ∧
      (⟨15, 1, 64, i, j⟩ : Ell).F x z = 15 * (x - i) ^ 2 + (z - j) ^ 2 - 64 ∧ (⟨15, 4, 256, i, j⟩ : Ell).F x z = 15 * (x - i) ^ 2 + 4 * (z - j) ^ 2 - 256 ∧
      (⟨1, 15, 64, i, j⟩ : Ell).F x z = (x - i) ^ 2 + 15 * (z - j) ^ 2 - 64
theorem printed_blocks : (∀ j : ℕ, (M1 + 57 ≤ j ∧ j ≤ M1 + 97 → PT4.PapForm.pj N1 M1 j = N1 + 60) ∧ (¬ (M1 + 57 ≤ j ∧ j ≤ M1 + 97) → PT4.PapForm.pj N1 M1 j = N1)) ∧
    ∀ x : ℝ, ((N1 : ℝ) - 3 ≤ x ∧ x ≤ N1 + 37 → PT4.PapForm.qx N1 M1 x = M1 + 60) ∧ (¬ ((N1 : ℝ) - 3 ≤ x ∧ x ≤ N1 + 37) → PT4.PapForm.qx N1 M1 x = M1)
theorem thm_completion (hs : System N1 M1 Y C₁) :
    ∃ C₀ C : Finset Ell, (∀ w, w ∈ C ↔ w ∈ C₀ ∨ w ∈ C₁) ∧ (∀ w ∈ C₀, IsCap w ∧ Rigid (nn N1 Y) (mm M1) (col N1 Y) row w) ∧
      G1 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G2 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G3 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G4 (nn N1 Y) (mm M1) (col N1 Y) row C ∧
      (∃ p, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p) ∧
      ∀ p, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p → PU6.ProjectivelyUnique p ∧
        ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), PU6.IsPolytope w ∧ PU6.CombEquiv p w ∧ ∀ i j, w i j ∈ L) ↔ ∀ y ∈ Y, y ∈ L
```

Differences and notes:

- Reader: `thm_completion_printed` STRONGER than the printed sentence, because it names the set $\mathcal C_0$; SAME together with the description of the set that the paper gives after the theorem. The reader saw only the Lean statements and their definitions, and another reader compared this reading with the print.
- The set $\mathcal C_0$ of the paper is `PT4.PapForm.C0`. `printed_caps` compares its caps with (10.1) and with the functions of Table 9.1; the table has also the rim cells of the caps, and they are not in this theorem. `printed_blocks` is the printed rule for the numbers $p$ and $q$.
- `thm_completion` says only that some set $\mathcal C_0$ exists, as the printed sentence does (statement reader: SAME for that sentence). Its proof uses another set, `PT4.PapLay.C0`: there the rows of the three caps $D'_x$ depend on the number of the column $x$ in the order of the columns, and in the print they depend on the value of $x$. So `thm_completion` alone does not give the theorem for the set that the paper describes.
- The proof of `thm_completion_printed` follows the print with one difference: that $Y\subset L$ if $P(\mathcal C)$ has a realization over $L$ is shown with linear relations between the functions $v_t$, and not with affine coordinates of the points.
- The condition `Y ⊂ L` is `∀ y ∈ Y, y ∈ L`.
- `IsP p` says that `p` is the polytope `P(𝒞)`, by parts (a) and (b) of Lemma 8.1. The theorem says that such a `p` exists, and that the two properties hold for each of them.

## Lemma 10.3

Printed text:

> Let $\mathcal C_1$ be a finite set of caps with (A1), and let $\mathcal C=\mathcal C_0\cup\mathcal C_1$.
>
> **(a)** All caps in $\mathcal C_0$ are rigid. Their holes are not empty, are disjoint from each other and from the holes of the caps in $\mathcal C_1$, and all their rim cells are open. All these hole cells and rim cells are in the columns $x\ge N_1$ or in the rows $z\ge M_1$. No hole cell of a cap in $\mathcal C_0$ is in the first or the last column or row.
>
> **(b)** $\mathcal C$ satisfies (G2), (G3) and (G4). If $\mathcal C_1$ satisfies (A2), then $\mathcal C$ satisfies (G1) too.

Status: proved. Lean: `UniquePolytopes.lem_host`.

Formal text:

```lean
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C1 : Set Ell}
theorem lem_host (hD : Dat N1 M1 Y C1) (hA : A1 N1 M1 C1) :
    ((C0 N1 M1 Y).Finite ∧ ∀ w ∈ C0 N1 M1 Y, IsCap w ∧ Rigid (nn N1 Y) (mm M1) (col N1 Y) row w) ∧
    (∀ w ∈ C0 N1 M1 Y, ∃ t r, t < nn N1 Y ∧ r < mm M1 ∧ w.F (col N1 Y t) (row r) < 0) ∧
    (∀ w ∈ C0 N1 M1 Y, ∀ w' ∈ C0 N1 M1 Y ∪ C1, w ≠ w' → ∀ t r, t < nn N1 Y → r < mm M1 → ¬ (w.F (col N1 Y t) (row r) < 0 ∧ w'.F (col N1 Y t) (row r) < 0)) ∧
    (∀ w ∈ C0 N1 M1 Y, ∀ t r, t < nn N1 Y → r < mm M1 → w.F (col N1 Y t) (row r) = 0 → OpenC (col N1 Y) row (C0 N1 M1 Y ∪ C1) t r) ∧
    (∀ w ∈ C0 N1 M1 Y, ∀ t r, t < nn N1 Y → r < mm M1 → (w.F (col N1 Y t) (row r) < 0 ∨ w.F (col N1 Y t) (row r) = 0) → (N1 : ℝ) ≤ col N1 Y t ∨ (M1 : ℝ) ≤ row r) ∧
    (∀ w ∈ C0 N1 M1 Y, ∀ t r, t < nn N1 Y → r < mm M1 → w.F (col N1 Y t) (row r) < 0 → t ≠ 0 ∧ t ≠ nn N1 Y - 1 ∧ r ≠ 0 ∧ r ≠ mm M1 - 1) ∧
    G2 (nn N1 Y) (mm M1) (col N1 Y) row (C0 N1 M1 Y ∪ C1) ∧ G3 (nn N1 Y) (mm M1) (col N1 Y) row (C0 N1 M1 Y ∪ C1) ∧ G4 (nn N1 Y) (mm M1) (col N1 Y) row (C0 N1 M1 Y ∪ C1) ∧
    (A2 (nn N1 Y) (mm M1) (col N1 Y) row C1 → G1 (nn N1 Y) (mm M1) (col N1 Y) row (C0 N1 M1 Y ∪ C1))
```

Differences and notes:

- Statement reader: `lem_host` SAME.
- `C0 N1 M1 Y` is the set of caps `𝒞_0` that Section 10 defines, with the formulas of Table 9.1 and (10.1).
- `Dat` holds the conditions of Definition 10.1 on the numbers and on `𝒞_1` before (A1).

## Lemma 11.1

Printed text:

> Suppose that $\mathcal C_1$ contains the caps that are named in each part.
>
> **(a)** The chord cap for $\{x_1,x_2\},\{x_3,x_4\}$ forces that the lines $\alpha_{x_1}\alpha_{x_2}$ and $\alpha_{x_3}\alpha_{x_4}$ are parallel.
>
> **(b)** Let $s$ be a real number that is not an integer, and let $s$ and $s+1$ be columns. For three different integers $j<s$, take a chord cap for $\{j-1,s+1\},\{j,s\}$. Then there is a real number $s'$ such that $s$ is good with the value $s'$ and $s+1$ is good with the value $s'+1$.
>
> **(c)** Let $x$ be a column, and let $y,y_1,y_2$ and $\bar y,\bar y_1,\bar y_2$ be good columns with $y\ne\bar y$, $x+y=y_1+y_2$ and $x+\bar y=\bar y_1+\bar y_2$. Take the chord caps for $\{x,y\},\{y_1,y_2\}$ and for $\{x,\bar y\},\{\bar y_1,\bar y_2\}$. If $y_1'+y_2'-y'=\bar y_1'+\bar y_2'-\bar y'$, then $x$ is good with this value.
>
> **(d)** Let $r+1,p+1,1-p$ be good with the values $r'+1,p'+1,1-p'$. The square cap for $p$ forces $r'=\frac12p'^2$.

Status: proved. Lean: `UniquePolytopes.lem_arith_par`, `UniquePolytopes.lem_arith_new`, `UniquePolytopes.lem_arith_sum`, `UniquePolytopes.lem_arith_square`.

Formal text:

```lean
variable {n m : ℕ} {x z : ℕ → ℝ} {C₁ : Finset Ell} {α : ℝ → ℝ × ℝ}
theorem lem_arith_par (S : Setting n m x z C₁ α) {p q r s d : ℝ} {w : Ell} (hc : ChordFor p q r s d w) (hw : w ∈ C₁)
    (c1 : IsCol n x p) (c2 : IsCol n x q) (c3 : IsCol n x r) (c4 : IsCol n x s)
    (r0 : IsCol m z d) (r1 : IsCol m z (d - 1)) (r2 : IsCol m z (d + 1)) : Par (α p) (α q) (α r) (α s)
```

Formal text:

```lean
variable {n m : ℕ} {x z : ℕ → ℝ} {C₁ : Finset Ell} {α : ℝ → ℝ × ℝ}
theorem lem_arith_new (S : Setting n m x z C₁ α) {s : ℝ} (_hs : ∀ k : ℤ, s ≠ k) (c0 : IsCol n x s) (c1 : IsCol n x (s + 1))
    (j : Fin 3 → ℤ) (hj : Function.Injective j) (_js : ∀ i, (j i : ℝ) < s) (w : Fin 3 → Ell) (d : Fin 3 → ℝ)
    (hc : ∀ i, ChordFor (j i - 1) (s + 1) (j i) s (d i) (w i)) (hw : ∀ i, w i ∈ C₁)
    (cj : ∀ i, IsCol n x (j i)) (cj' : ∀ i, IsCol n x (j i - 1))
    (r0 : ∀ i, IsCol m z (d i)) (r1 : ∀ i, IsCol m z (d i - 1)) (r2 : ∀ i, IsCol m z (d i + 1)) :
    ∃ s' : ℝ, Good n x α s s' ∧ Good n x α (s + 1) (s' + 1)
```

Formal text:

```lean
variable {n m : ℕ} {x z : ℕ → ℝ} {C₁ : Finset Ell} {α : ℝ → ℝ × ℝ}
theorem lem_arith_sum (S : Setting n m x z C₁ α) {c y y₁ y₂ e e₁ e₂ : ℝ} {v v₁ v₂ u u₁ u₂ : ℝ} (cx : IsCol n x c)
    (gy : Good n x α y v) (gy₁ : Good n x α y₁ v₁) (gy₂ : Good n x α y₂ v₂)
    (ge : Good n x α e u) (ge₁ : Good n x α e₁ u₁) (ge₂ : Good n x α e₂ u₂) (hne : y ≠ e)
    (_s1 : c + y = y₁ + y₂) (_s2 : c + e = e₁ + e₂) {w w' : Ell} {d d' : ℝ}
    (hc : ChordFor c y y₁ y₂ d w) (hw : w ∈ C₁) (hc' : ChordFor c e e₁ e₂ d' w') (hw' : w' ∈ C₁)
    (r0 : IsCol m z d) (r1 : IsCol m z (d - 1)) (r2 : IsCol m z (d + 1))
    (r0' : IsCol m z d') (r1' : IsCol m z (d' - 1)) (r2' : IsCol m z (d' + 1))
    (ht : v₁ + v₂ - v = u₁ + u₂ - u) : Good n x α c (v₁ + v₂ - v)
```

Formal text:

```lean
variable {n m : ℕ} {x z : ℕ → ℝ} {C₁ : Finset Ell} {α : ℝ → ℝ × ℝ}
theorem lem_arith_square (S : Setting n m x z C₁ α) {p p' r' d : ℝ} (hp : 2 < p) (cm : IsCol n x (-1)) (gr : Good n x α (p ^ 2 / 2 + 1) (r' + 1))
    (gp : Good n x α (p + 1) (p' + 1)) (gm : Good n x α (1 - p) (1 - p')) (hw : squareCap p d ∈ C₁)
    (hr : ∀ i : ℤ, -7 ≤ i → i ≤ 7 → IsCol m z (d + i)) : r' = p' ^ 2 / 2
```

Differences and notes:

- Statement reader: `lem_arith_par` SAME. `lem_arith_new` SAME. `lem_arith_sum` SAME. `lem_arith_square` SAME.
- `Setting` holds the hypotheses of (A4): the points `α_x` are a convex polygon, `α_k = (k, k^2)` for the integer columns, and each cap has its functions `f_w`, `g_w`.
- The columns and rows that the definition of a chord cap or a square cap asks for are written as hypotheses.

## Proposition 11.2

Printed text:

> Let $K$ be a real number field. There are arithmetic systems with $\mathbb Q(Y)=K$ in which $N_1$ is as large as we want.

Status: proved. Lean: `UniquePolytopes.prop_system`.

Formal text:

```lean
theorem prop_system (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (N0 : ℕ) : ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell),
    N0 ≤ N1 ∧ PT4.PapLay.System N1 M1 Y C₁ ∧ IntermediateField.adjoin ℚ (Y : Set ℝ) = K
```

Differences and notes:

- Statement reader: `prop_system` SAME. `prop_system_short` SAME.
- "As large as we want" is: for each `N0` there is such a system with `N1 ≥ N0`. `K` is a subfield of `ℝ` of finite degree over `ℚ`.
- Second proof: `ShortProofs.FieldSystem.prop_system_short` in `ShortProofs/FieldSystem.lean`, with the same statement. It follows the printed proof.

## Proposition 11.3

Printed text:

> Each projectively unique polytope has a least field of realization, and it is a real number field. In dimension $4$ the least fields of realization of the projectively unique polytopes are exactly the real number fields, and each of them belongs to infinitely many combinatorial types.

Status: proved. Lean: `UniquePolytopes.Strength.least_field`, `UniquePolytopes.Strength.least_fields_of_dim_four` (file `Remarks/LeastField.lean`).

Formal text:

```lean
theorem least_field {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hu : ProjectivelyUnique v) :
    ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L
theorem least_fields_of_dim_four (K : Subfield ℝ) :
    ((∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) ↔ FiniteDimensional ℚ K) ∧
    (FiniteDimensional ℚ K → InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L)
```

Differences and notes:

- Reader: `least_field` SAME, for the first sentence. `least_fields_of_dim_four` SAME, for the second sentence. Its second part is Theorem 1.4.
- "Least field" is: a realization over `L` exists if and only if `K ≤ L`, for each subfield `L` of `ℝ`.

## Proposition 11.4

Printed text:

> Let $P_{n,T}$ be as in Theorem 3.4. For each subfield $L$ of $\mathbb{R}$, the polytope $P_{n,T}$ has a realization over $L$ if and only if $\cos(2\pi/n)\in L$.

Status: proved. Lean: `UniquePolytopes.Strength.least_field_PnT` (file `Remarks/LeastFieldOfPnT.lean`).

Formal text:

```lean
variable {n : ℕ}
theorem least_field_PnT (hn : 42 ≤ n) (h5 : n.Coprime 5) (T : Finset (ZMod n × ZMod n)) (hT : Allowed T) {ι : Type} [Fintype ι] (p : ι → Fin 4 → ℝ)
    (hr : Set.range p = points T) (hp : IsPolytope p) (L : Subfield ℝ) : HasRealizationOver p L ↔ Real.cos (2 * Real.pi / n) ∈ L
```

Differences and notes:

- Reader: `least_field_PnT` SAME. That the points are the vertices of a polytope is a hypothesis; Theorem 3.4 gives it.
- Not stated: the text after the proposition on the degree of this field and on examples.

## Proposition 11.5

Printed text:

> There is a constant $C$ such that for each $i\ge0$ there is a projectively unique $4$-polytope with at most $C(i+1)$ vertices whose least field of realization has degree $2^i$ over $\mathbb{Q}$.

Status: proved. Lean: `UniquePolytopes.Strength.degree_growth` (file `Remarks/DegreeGrowth.lean`).

Formal text:

```lean
theorem degree_growth : ∃ c : ℕ, ∀ i : ℕ, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ) (K : Subfield ℝ),
    Challenge.IsPolytope v ∧ Challenge.ProjectivelyUnique v ∧ Fintype.card ι ≤ c * (i + 1) ∧ finrank ℚ K = 2 ^ i ∧
      ∀ L : Subfield ℝ, Challenge.HasRealizationOver v L ↔ K ≤ L
```

Differences and notes:

- Reader: `degree_growth` SAME, with one constant for all `i`.
- The least field is described as in Proposition 11.3.

## Proposition 11.6

Printed text:

> Let $K$ be a real number field and let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(4-\varepsilon)N}$ combinatorial types of projectively unique $4$-polytopes with exactly $N$ vertices and with the least field of realization $K$.

Status: proved. Lean: `UniquePolytopes.field_count_four` (file `Separate.lean`).

Formal text:

```lean
theorem field_count_four (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (k : ℕ) (V : Fin k → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ Fintype.card (V t) = N ∧
        ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ K ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t')
```

Differences and notes:

- Reader: SAME. The number `N0` depends on `K` and on `ε`. "The least field of realization is `K`" is: the polytope has a realization over a subfield `L` of the real numbers if and only if `L` contains `K`.
- The types are a list of `k ≥ N^((4-ε)N)` polytopes with exactly `N` vertices, no two of them combinatorially equivalent. For `ε ≥ 4` the bound is at most 1, in the paper too.
- The proof is `UniquePolytopes.Strength.field_count_four` in `Remarks/FieldCountFour.lean`, with the same statement. It uses `Remarks/DivisorBound.lean` (the number of the integer points on an ellipse), `Remarks/CapPool.lean` (many rigid caps in one square) and `Remarks/DenseSystem.lean` (the arithmetic systems and the equivalent choices). No theorem of number theory is a hypothesis.
- `Remarks/ManyTypesPerField.lean` has a weaker theorem, `UniquePolytopes.Strength.field_count`: at least `N^(cN)` types for some `c > 0`, with at most `N` vertices. The paper does not print this statement. `Remarks/DenseSystem.lean` uses lemmas of this module.
- That module and `Remarks/ComplexFamily.lean` use one name for two different lemmas, so they cannot be imported together; the theorem is in `Separate.lean` for this reason.

## Definition 12.1

Printed text:

> $P$ is *isolated over $\mathbb C$* if there is a complex polynomial $h$ in the coordinates of vectors and forms with $h(x_i,a_F)\ne0$ such that each complex system for $P$ with $h(x_i',a_F')\ne0$ is equivalent to $(x_i,a_F)$.

Status: definition. Lean: `PT4FlagP.ComplexIsolated`; the printed form is `UniquePolytopes.PrintedDefinitions.IsolatedWith`, `UniquePolytopes.PrintedDefinitions.definition_12_1` (file `Remarks/Definitions.lean`).

Formal text (`Library/FlagInequality/Main.lean`):

```lean
def ComplexIsolated {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∃ (b : Fct v → ℝ) (a : Fct v → Fin d → ℝ), FacetForms v b a ∧ ∃ h : MvPolynomial ((ι ⊕ Fct v) × Fin (d + 1)) ℂ,
    eval (pt (cx v) fun F => cf (b F) (a F)) h ≠ 0 ∧ ∀ (x' : ι → Fin (d + 1) → ℂ) (a' : Fct v → Fin (d + 1) → ℂ),
      (∀ F i, i ∈ F.1 → a' F ⬝ᵥ x' i = 0) → eval (pt x' a') h ≠ 0 → Equivalent (cx v) (fun F => cf (b F) (a F)) x' a'
```

Formal text:

```lean
def IsolatedWith {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : Facet v → ℝ) (a : Facet v → Fin d → ℝ) : Prop :=
  ∃ h : MvPolynomial ((ι ⊕ Facet v) × Fin (d + 1)) ℂ,
    eval (coordinates (vertexVector v) fun F => formVector (b F) (a F)) h ≠ 0 ∧
      ∀ (x' : ι → Fin (d + 1) → ℂ) (a' : Facet v → Fin (d + 1) → ℂ), (∀ F i, i ∈ F.1 → a' F ⬝ᵥ x' i = 0) →
        eval (coordinates x' a') h ≠ 0 → SystemEquiv (vertexVector v) (fun F => formVector (b F) (a F)) x' a'
```

Formal text:

```lean
theorem definition_12_1 {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) :
    (IsolatedOverC v ↔ PT4FlagP.ComplexIsolated v) ∧ (∃ b a, AreFacetForms v b a) ∧ ∀ b a, AreFacetForms v b a → (IsolatedOverC v ↔ IsolatedWith v b a)
```

Differences and notes:

- Statement reader: `ComplexIsolated` SAME. For d = 4; the definition is given for each dimension d and asks for one list of facet forms. The choice of the list has no effect (definition_12_1). `IsolatedWith` SAME. For d = 4; the definition is given for each dimension d and for one list of facet forms.
- The Lean definition asks for one choice of the positive factors of the facet forms; see Theorem 1.5 (b). In `Challenge.lean` it is `IsolatedOverC`.
- `IsolatedWith v b a` is the printed condition for one list of facet forms. `definition_12_1` proves that the choice of the list has no effect. Reader: STRONGER (each dimension, not only 4).

Printed text after the definition (first sentence of the example, and its end):

> Each simplicial $4$-polytope $P$ with six vertices is isolated over $\mathbb C$; examples are the free sum of a tetrahedron and a segment and the free sum of two triangles. [...] Here $f_0=6$ and $f_{03}=4f_3$, so (1.1) holds with equality.

Status of this text: proved. Lean: `UniquePolytopes.Remarks.simplicial_six_isolated` (file `Remarks/SixVertices.lean`).

Formal text:

```lean
def Simplicial {ι : Type} (v : ι → Fin 4 → ℝ) : Prop := ∀ Z : Set ι, IsFacet v Z → Z.ncard = 4
```

Formal text:

```lean
theorem simplicial_six_isolated :
    (∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ), IsPolytope v → Simplicial v → Fintype.card ι = 6 →
      ComplexIsolated v ∧ f0 v = 6 ∧ f03 v = 4 * f3 v ∧ (4 : ℤ) * (f0 v + f3 v) - 24 = f03 v) ∧
    (IsPolytope sumTetrahedronSegment ∧ Simplicial sumTetrahedronSegment) ∧
    (IsPolytope sumTriangles ∧ Simplicial sumTriangles)
```

Differences and notes:

- Reader: SAME.
- The two free sums are given by coordinates.
- The proof differs from the printed one: the graph of the pairs of a vertex and a facet that does not contain it takes the place of the six determinants.

## Lemma 12.2

Printed text:

> The six caps and the seven points have the following properties.
>
> **(a)** The set of all points $(x,z)\in\mathbb R^2$ at which one of the six caps is $\le0$ lies in the open box $-11<x<6$, $-\frac{11}2<z<\frac{17}2$.
>
> **(b)** The rims are as in the table. The caps $R_1,\dots,R_4$ are rigid. No rim cell lies in the hole of one of the six caps, and neither do the cells $(-3,1)$ and $(4,1)$.
>
> **(c)** The values of the six caps at the points $s_1,\dots,s_7$ are those in the table. So at each point two caps have the value $0$, and the other four are positive. Each function in $\mathcal F$ that has the value $0$ at $s_1,s_2,s_3,s_4,s_5$ is a multiple of $W_1$. Each function in $\mathcal F$ that has the value $0$ at $s_1,s_2,s_3,s_6,s_7$ is a multiple of $W_2$.
>
> **(d)** A point inside a grid edge at which two of the six caps have the value $0$ is one of the points $s_1,\dots,s_7$.
>
> **(e)** The following ten functions are positive on $\mathbb R^2$:
>
> $$R_1+R_3,\ R_1+3R_4,\ 4R_1+W_1,\ R_2+R_3,\ R_2+R_4,\ 2R_2+W_1,\ R_3+R_4,\ 2R_3+W_2,\ 3R_4+W_2,\ R_1+R_2+W_2 .$$

Status: proved. Lean: `UniquePolytopes.lem_gadget`.

Formal text:

```lean
theorem lem_gadget :
    (∀ κ x z, Cap κ x z ≤ 0 → -11 < x ∧ x < 6 ∧ -(11 / 2) < z ∧ z < 17 / 2) ∧
    ((∀ κ, ∀ u v : ℤ, Cap κ u v = 0 ↔ (u, v) ∈ Rim κ) ∧
      (∀ κ : Fin 6, (κ : ℕ) < 4 → ∀ F, FF F → (∀ u v : ℤ, Cap κ u v = 0 → F u v = 0) → ∃ k : ℝ, ∀ x z, F x z = k * Cap κ x z) ∧
      ∀ κ κ' : Fin 6, ∀ u v : ℤ, (u, v) ∈ Rim κ ∨ (u, v) = (-3, 1) ∨ (u, v) = (4, 1) → 0 ≤ Cap κ' u v) ∧
    ((∀ κ s, edgeH (Cap κ) (sK s) (sL s) (sT s) = Val κ s) ∧
      (∀ s, ∃ κ₁ κ₂ : Fin 6, κ₁ ≠ κ₂ ∧ ∀ κ, (κ = κ₁ ∨ κ = κ₂ → edgeH (Cap κ) (sK s) (sL s) (sT s) = 0) ∧ (κ ≠ κ₁ → κ ≠ κ₂ → 0 < edgeH (Cap κ) (sK s) (sL s) (sT s))) ∧
      (∀ F, FF F → (∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 → edgeH F (sK s) (sL s) (sT s) = 0) → ∃ k : ℝ, ∀ x z, F x z = k * Cap 4 x z) ∧
      ∀ F, FF F → (∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 6 → edgeH F (sK s) (sL s) (sT s) = 0) → ∃ k : ℝ, ∀ x z, F x z = k * Cap 5 x z) ∧
    (∀ κ κ' : Fin 6, κ ≠ κ' → ∀ (k l : ℤ) (t : ℝ), 0 < t → t < 1 →
      (edgeH (Cap κ) k l t = 0 → edgeH (Cap κ') k l t = 0 → ∃ s, k = sK s ∧ l = sL s ∧ t = sT s) ∧ ¬(edgeV (Cap κ) k l t = 0 ∧ edgeV (Cap κ') k l t = 0)) ∧
    ∀ x z, 0 < Cap 0 x z + Cap 2 x z ∧ 0 < Cap 0 x z + 3 * Cap 3 x z ∧ 0 < 4 * Cap 0 x z + Cap 4 x z ∧ 0 < Cap 1 x z + Cap 2 x z ∧ 0 < Cap 1 x z + Cap 3 x z ∧
      0 < 2 * Cap 1 x z + Cap 4 x z ∧ 0 < Cap 2 x z + Cap 3 x z ∧ 0 < 2 * Cap 2 x z + Cap 5 x z ∧ 0 < 3 * Cap 3 x z + Cap 5 x z ∧ 0 < Cap 0 x z + Cap 1 x z + Cap 5 x z
```

Differences and notes:

- Statement reader: `lem_gadget_short` SAME.
- The six caps are `Cap 0, .., Cap 5` for `R_1, .., R_4, W_1, W_2`, and the seven points are numbered from `0`. Table 12.1 is written out in `Rim` and `Val`.
- Parts (b) to (d) are finite computations with rational numbers. The kernel of Lean checks them.
- Second proof: `ShortProofs.Gadget.lem_gadget_short` in `ShortProofs/Gadget.lean`, with the same statement. It follows the printed proof. The least values are proved positive; the numbers that the print gives for them are not in the statement.

## Lemma 12.3

Printed text:

> For $\nu=1,2,3$ let $s_\nu^*$ be a point inside the grid edge of $s_\nu$. Let $w_1\in\mathcal F$ have the value $0$ at $s_1^*,s_2^*,s_3^*,s_4,s_5$, and let $w_1$ be positive at the cells $(-3,1)$ and $(4,1)$. Let $w_2\in\mathcal F$ have the value $0$ at $s_1^*,s_2^*,s_3^*,s_6,s_7$, and let $w_2$ be positive at the cell $(4,1)$. Then $s_\nu^*=s_\nu$ for $\nu=1,2,3$, and $w_1,w_2$ are positive multiples of $W_1,W_2$.

Status: proved. Lean: `UniquePolytopes.lem_acnode`.

Formal text:

```lean
theorem lem_acnode (t₁ t₂ t₃ : ℝ) (h1 : 0 < t₁ ∧ t₁ < 1) (_h2 : 0 < t₂ ∧ t₂ < 1) (h3 : 0 < t₃ ∧ t₃ < 1) (w₁ w₂ : ℝ → ℝ → ℝ) (F1 : FF w₁) (F2 : FF w₂)
    (a1 : edgeH w₁ (sK 0) (sL 0) t₁ = 0) (a2 : edgeH w₁ (sK 1) (sL 1) t₂ = 0) (a3 : edgeH w₁ (sK 2) (sL 2) t₃ = 0)
    (a4 : edgeH w₁ (sK 3) (sL 3) (sT 3) = 0) (a5 : edgeH w₁ (sK 4) (sL 4) (sT 4) = 0) (p1 : 0 < w₁ (-3) 1) (p2 : 0 < w₁ 4 1)
    (b1 : edgeH w₂ (sK 0) (sL 0) t₁ = 0) (b2 : edgeH w₂ (sK 1) (sL 1) t₂ = 0) (b3 : edgeH w₂ (sK 2) (sL 2) t₃ = 0)
    (b4 : edgeH w₂ (sK 5) (sL 5) (sT 5) = 0) (b5 : edgeH w₂ (sK 6) (sL 6) (sT 6) = 0) (p3 : 0 < w₂ 4 1) :
    (t₁ = sT 0 ∧ t₂ = sT 1 ∧ t₃ = sT 2) ∧ (∃ k : ℝ, 0 < k ∧ ∀ x z, w₁ x z = k * Cap 4 x z) ∧ ∃ k : ℝ, 0 < k ∧ ∀ x z, w₂ x z = k * Cap 5 x z
```

Differences and notes:

- Reader: SAME for `lem_acnode`. A separate AI reader read the Lean statement and its definitions without the paper and without the proof; a comparison of that reading with the print found no difference in content. This was before version 2 of the paper; the Lean statement did not change after it.
- The point `s_ν^*` inside the grid edge is given by its place `t_ν` with `0 < t_ν < 1`.

## Remark 12.4

Printed text:

> Over $\mathbb C$ the equation (12.5) defines a cubic curve through $0$. Near $0$ each point $(\xi,\zeta)$ of this curve belongs to exactly one solution $(\xi,\eta,\zeta)$ of (12.3) and (12.4), because the factor $10(9-4\xi)$ of $\eta$ is not $0$ there. The point $0$ is an isolated point of the set of its real points, because the part of degree $2$ of (12.5), the quadratic form $28\xi^2-36\xi\zeta+135\zeta^2$, is positive definite. Such a point is called an *acnode*. The proof of Theorem 1.5 does not use this. Figure 12.3 shows the real points of (12.5) in the range that the proof of Lemma 12.3 uses.

Status: proved. Lean: `UniquePolytopes.Remark124.remark_12_4`, `UniquePolytopes.Remark124.elimination` (file `Remarks/S12_4.lean`), `UniquePolytopes.Remark124.degree_two_part` (file `Remarks/DegreeTwoPart.lean`).

Formal text:

```lean
def First {K : Type*} [Field K] (ξ η ζ : K) : Prop := 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ)
```

Formal text:

```lean
def Second {K : Type*} [Field K] (ξ η ζ : K) : Prop := 7 * (ξ + 30 * η + 3 * ζ) = 5 * ζ * (ξ - 30 * η)
```

Formal text:

```lean
def cubic {K : Type*} [Field K] (ξ ζ : K) : K := (28 - 20 * ζ) * ξ ^ 2 - 36 * ξ * ζ + (135 - 150 * ξ) * ζ ^ 2
```

Formal text:

```lean
theorem remark_12_4 :
    (cubicPoly.totalDegree = 3 ∧ (∀ ξ ζ : ℂ, MvPolynomial.eval ![ξ, ζ] cubicPoly = cubic ξ ζ) ∧ cubic (0 : ℂ) 0 = 0) ∧
    (∃ U ∈ 𝓝 ((0, 0) : ℂ × ℂ), ∀ p ∈ U, 10 * (9 - 4 * p.1) ≠ 0 ∧ (cubic p.1 p.2 = 0 → ∃! η, First p.1 η p.2 ∧ Second p.1 η p.2)) ∧
    ((∀ ξ ζ : ℝ, (ξ, ζ) ≠ (0, 0) → 0 < 28 * ξ ^ 2 - 36 * ξ * ζ + 135 * ζ ^ 2) ∧
      ∃ U ∈ 𝓝 ((0, 0) : ℝ × ℝ), U ∩ {p | cubic p.1 p.2 = 0} = {(0, 0)}) ∧
    ∀ ξ ζ : ℝ, ξ < 9 / 34 → ζ < 3 / 5 → (cubic ξ ζ = 0 ↔ ξ = 0 ∧ ζ = 0)
```

Formal text:

```lean
theorem elimination {ξ ζ : ℂ} (h : 10 * (9 - 4 * ξ) ≠ 0) :
    (cubic ξ ζ = 0 ↔ ∃ η, First ξ η ζ ∧ Second ξ η ζ) ∧ ∀ η η', First ξ η ζ → First ξ η' ζ → η = η'
```

Formal text:

```lean
theorem degree_two_part :
    homogeneousComponent 2 cubicPoly = 28 * X 0 ^ 2 - 36 * X 0 * X 1 + 135 * X 1 ^ 2 ∧
    homogeneousComponent 0 cubicPoly = 0 ∧ homogeneousComponent 1 cubicPoly = 0 ∧
    ∀ ξ ζ : ℝ, (ξ, ζ) ≠ (0, 0) → ∃ r : ℝ, 0 < r ∧ eval ![(ξ : ℂ), (ζ : ℂ)] (homogeneousComponent 2 cubicPoly) = r
```

Differences and notes:

- Statement reader: `remark_12_4` WEAKER. Missing: one clause, that the form 28 xi^2 - 36 xi zeta + 135 zeta^2 is the part of degree 2 of (12.5). `degree_two_part` states it, with the parts of degree 0 and 1, which are 0. All other clauses are here, and the range xi < 9/34, zeta < 3/5 is stated too.
- Reader: `degree_two_part` STRONGER than its clause of the remark: it also says that the parts of degree 0 and 1 are 0.
- Reader: `elimination` STRONGER than its clause of the remark. It holds for each `ξ` other than `9/4`.
- "Near 0" is a neighbourhood in the usual topology. "Cubic" says that the polynomial has the total degree 3.

## Lemma 12.5

Printed text:

> For each point $e=s_\nu$ of a copy, the form $F\mapsto F[e]$ defines a facet of $P(a,b)$ with exactly five vertices. If $e$ is inside the grid edge of $(k,l),(k+1,l)$, these are $v_k,u_{l-1},u_l$ and the two caps of the copy that have the value $0$ at $s_\nu$ in Table 12.1.

Status: proved. Lean: `UniquePolytopes.lem_five`.

Formal text:

```lean
theorem lem_five (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) (i : Fin a) (j : Fin b) (ν : Fin 7) :
    (∀ y, 0 ≤ edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y))) ∧
    IsFacet P {y | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y)) = 0} ∧
    {y | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y)) = 0} =
      {.inl ((kC i ν : ℤ) : ZMod _), .inr (.inl ((lC j ν - 1 : ℤ) : ZMod _)), .inr (.inl ((lC j ν : ℤ) : ZMod _)), .inr (.inr (cpy i j (z1 ν))), .inr (.inr (cpy i j (z2 ν)))} ∧
    {y | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y)) = 0}.ncard = 5
```

Differences and notes:

- Statement reader: `lem_five` SAME.
- `IsPab a b P` says that `P` is made as in the paper: the caps of `P(a,b)`, and the linear bijection of Lemma 8.1 whose first coordinate is the sum of the forms in the set `S`.
- The value `F[e]` of (12.1) is `edgeVal`. All seven points are inside horizontal grid edges, so the names `v_k, u_(l-1), u_l` of the print cover all of them.

## Proposition 12.6

Printed text:

> The polytopes $P(a,b)$ are projectively unique, and they are not pyramids.

Status: proved. Lean: `UniquePolytopes.prop_acnunique`.

Formal text:

```lean
theorem prop_acnunique (a b : ℕ) : (∃ P : NmP a b → Fin 4 → ℝ, IsPab a b P) ∧
    ∀ P : NmP a b → Fin 4 → ℝ, IsPab a b P → PU6.IsPolytope P ∧ PU6.ProjectivelyUnique P ∧ ¬ PT4FlagP.IsPyramid P
```

Differences and notes:

- Statement reader: `prop_acnunique` STRONGER. It also says that P(a,b) exists and is a polytope, and it allows a = 0 and b = 0.
- The Lean statement also says that `P(a,b)` exists and is a polytope. It holds for all `a, b ≥ 0`.

## Proposition 12.7

Printed text:

> **(a)** For $P(a,b)$ we have $f_0=6ab+102a+84b+1201$ and
>
> $$4(f_0+f_3)-f_{03}=ab-102a-84b-1190=(a-84)(b-102)-9758 .$$
>
> **(b)** For each integer $z$ there is a projectively unique $4$-polytope that is not a pyramid, has a realization over $\mathbb{Q}$ and has $4(f_0+f_3)-f_{03}=z$.

Status: proved. Lean: `UniquePolytopes.prop_acncount` and `UniquePolytopes.Strength.flag_exact` for part (a), `UniquePolytopes.Strength.every_integer_rational` for part (b) (files `Statements.lean`, `Remarks/FlagCountExact.lean`, `Remarks/FlagCountRational.lean`). `UniquePolytopes.Strength.every_integer` is a step of the proof of (b).

Formal text:

```lean
theorem prop_acncount (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) :
    (Nat.card (NmP a b) = 6 * a * b + 102 * a + 84 * b + 1201 ∧ Function.Injective P) ∧
    (a * b : ℤ) - 102 * a - 84 * b - 1190 ≤
      4 * ((Nat.card (NmP a b) : ℤ) + Nat.card {Z : Set (NmP a b) // PT4Fin.IsFacet P Z}) - Nat.card {p : {Z : Set (NmP a b) // PT4Fin.IsFacet P Z} × NmP a b // p.2 ∈ p.1.1}
```

Formal text:

```lean
theorem flag_exact (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) :
    4 * ((Nat.card (NmP a b) : ℤ) + Nat.card {Z : Set (NmP a b) // PT4Fin.IsFacet P Z}) -
      Nat.card {p : {Z : Set (NmP a b) // PT4Fin.IsFacet P Z} × NmP a b // p.2 ∈ p.1.1} = (a * b : ℤ) - 102 * a - 84 * b - 1190
```

Formal text:

```lean
theorem every_integer (z : ℤ) : ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
    4 * ((f0 v : ℤ) + f3 v) - f03 v = z
```

Formal text:

```lean
theorem every_integer_rational (z : ℤ) : ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
    HasRealizationOver v ⊥ ∧ 4 * ((f0 v : ℤ) + f3 v) - f03 v = z
```

Differences and notes:

- Statement reader: `prop_acncount` and `prop_acncount_short` WEAKER. Missing from Proposition 12.7: the equation in part (a), where this theorem has one inequality, and part (b). `UniquePolytopes.Strength.flag_exact` has the equation, and `UniquePolytopes.Strength.every_integer_rational` has part (b).
- Reader: `flag_exact` has the second equation of part (a), also for `a = 0` and `b = 0`; WEAKER than part (a), because the formula for `f_0` is not in it. That formula is `UniquePolytopes.prop_acncount`. `every_integer` WEAKER than part (b), because the realization over the rational numbers is not in it; `every_integer_rational` has it. STRONGER than Theorem 1.5 (a). `every_integer_rational` SAME, for part (b). STRONGER than Theorem 1.5 (a).
- `prop_acncount` has the formula for `f_0` and one direction of the equation. `flag_exact` has the equation. The product `(a-84)(b-102) - 9758` is the same number by expansion.
- The facets are the maximal proper faces, and `f_03` counts the pairs of a facet and a vertex on it. The inequality and the equation are stated in the integers. They hold for all `a, b ≥ 0`.
- Second proof: `ShortProofs.FlagCount.prop_acncount_short` in `ShortProofs/FlagCount.lean`, with the same statement. It follows the printed proof of the inequality, with two differences: the step on the domino caps takes the least value of a sum of forms on the section (the print uses a convex combination), and the boxes have coordinates that are multiples of 1/2.

Printed text after the proof of Theorem 1.5 (a):

> For example, $P(173,212)$ violates (1.1). It has $256711$ vertices, and its natural guess is $32$. This is the smallest example among the polytopes $P(a,b)$; see Corollary 12.12. By Theorem 1.5 (b) this polytope is not isolated over $\mathbb C$, although it is projectively unique.

Status of this text: proved. Lean: `UniquePolytopes.Strength.least_example` (file `Remarks/TwoExamples.lean`), `UniquePolytopes.Strength.not_isolated` (file `Remarks/ComplexFamily.lean`), `UniquePolytopes.Remarks.smallest_example` (file `Remarks/SmallestExample.lean`).

The formal text of `least_example` is in the entry on Corollary 12.12, and that of `not_isolated` in the entry on Proposition 12.8.

Formal text:

```lean
theorem smallest_example :
    ((∃ P : NmP 173 212 → Fin 4 → ℝ, IsPab 173 212 P) ∧
      ∀ P : NmP 173 212 → Fin 4 → ℝ, IsPab 173 212 P →
        f0 P = 256711 ∧ (32 : ℤ) ≤ 4 * ((f0 P : ℤ) + f3 P) - f03 P ∧
        IsPolytope P ∧ ProjectivelyUnique P ∧ ¬ PT4FlagP.IsPyramid P ∧ ¬ PT4FlagP.ComplexIsolated P) ∧
    (∀ a b : ℕ, (24 : ℤ) < a * b - 102 * a - 84 * b - 1190 ↔ (9782 : ℤ) < ((a : ℤ) - 84) * ((b : ℤ) - 102)) ∧
    ∀ a b : ℕ, (24 : ℤ) < a * b - 102 * a - 84 * b - 1190 → ∀ P : NmP a b → Fin 4 → ℝ, IsPab a b P →
      256711 ≤ f0 P ∧ (f0 P = 256711 → a = 173 ∧ b = 212)
```

Differences and notes:

- Reader: `least_example` WEAKER than this text, because "not isolated over the complex numbers" is not in it; all other parts are. `not_isolated` has the missing part, for all `a, b ≥ 1`. `smallest_example` has it for `P(173,212)`, but it has `32 ≤ 4(f_0+f_3) - f_03` in place of the equality.
- "Violates (1.1)" is: `4(f_0+f_3) - f_03` is larger than 24.
- The condition `(a-84)(b-102) > 9782` is a clause of `smallest_example`. The paper has this step in the proof of Corollary 12.12.

## Proposition 12.8

Printed text:

> Let $P$ be a projectively unique $4$-polytope that is not a pyramid. Parts (a) to (c) hold for each choice of the five vertices and of the tree.
>
> **(a)** The point $p$ has a neighbourhood that contains no other real point of $Z$.
>
> **(b)** The dimension of $Z$ at $p$ is at least $4(f_0+f_3)-f_{03}-24$.
>
> **(c)** Let $P=P(t,t)$ with $t\ge1$, so $f_0=6t^2+186t+1201$. The dimension of $Z$ at $p$ is at least $t^2-186t-1214$. For each real number $c<\frac16$ it is at least $cf_0$ if $t$ is sufficiently large.
>
> **(d)** Let $P=P(a,b)$ with $a,b\ge1$. For a suitable choice of the five vertices and of the tree the dimension of $Z$ at $p$ is at least $ab$. The polytope $P(a,b)$ is not isolated over $\mathbb{C}$.
>
> **(e)** Let $P=P(a,b)$ with $a,b\ge1$, and let the five vertices and the tree be chosen in any way. Let $\Delta\subset\mathbb{C}^2$ be the set of all $(\xi,\zeta)$ with (12.5). There are an open neighbourhood $\mathcal U$ of $0$ in $\mathbb{C}^2$, an open neighbourhood $\mathcal V$ of $p$ in the space of the $5(f_0+f_3)$ unknowns, and holomorphic maps
>
> $$\Psi:\mathcal U^{ab}\to\mathcal V,\qquad \Lambda:\mathcal V\to(\mathbb{C}^2)^{ab}$$
>
> with $\Psi(0)=p$, with $\Lambda(\Psi(t))=t$ for all $t\in\mathcal U^{ab}$, and with $\Psi(t)\in Z$ for all $t\in(\Delta\cap\mathcal U)^{ab}$. The linearized equations of the normalized system at $p$ have at least $2ab$ independent complex solutions.

Status: proved. Lean: `UniquePolytopes.prop_cxdim_choice`, `UniquePolytopes.prop_cxdim_real`, `UniquePolytopes.prop_cxdim_dim`, `UniquePolytopes.prop_cxdim_rate`; for part (d) `UniquePolytopes.Strength.complex_family`, `UniquePolytopes.Strength.not_isolated` (file `Remarks/ComplexFamily.lean`); for part (e) `UniquePolytopes.Strength.nodes_openSets` (file `Remarks/NodesOpenSets.lean`), `UniquePolytopes.Strength.nodes` (file `Remarks/ProductOfNodes.lean`), `UniquePolytopes.Strength.jacobian_kernel` (file `Remarks/JacobianKernel.lean`).

Formal text:

```lean
theorem prop_cxdim_choice {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : IsPolytope v) (hnp : ¬ IsPyramid v) :
    (∃ b a, FacetForms v b a) ∧ ∃ B T, IsNorm v B T
```

Formal text:

```lean
theorem prop_cxdim_real {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v)
    {b : PT4Fin.Fct v → ℝ} {a : PT4Fin.Fct v → Fin 4 → ℝ} (hf : FacetForms v b a) {B : Fin 5 → ι} {T : SimpleGraph (ι ⊕ PT4Fin.Fct v)} (hN : IsNorm v B T) :
    ∃ U : Set (Vars v → ℝ), IsOpen U ∧ base v b a ∈ U ∧ ∀ z ∈ U, (∀ k, eval (toC z) (sys v b a B T k) = 0) → z = base v b a
```

Formal text:

```lean
theorem prop_cxdim_dim {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ}
    {b : PT4Fin.Fct v → ℝ} {a : PT4Fin.Fct v → Fin 4 → ℝ} (hf : FacetForms v b a) {B : Fin 5 → ι} {T : SimpleGraph (ι ⊕ PT4Fin.Fct v)} (hN : IsNorm v B T) :
    (∀ k, eval (toC (base v b a)) (sys v b a B T k) = 0) ∧
    ∀ n : ℕ, (n : ℤ) ≤ 4 * ((f0 v : ℤ) + f3 v) - f03 v - 24 → (n : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys v b a B T))) (toC (base v b a))
```

Formal text:

```lean
theorem prop_cxdim_rate :
    (∀ (t : ℕ) (P : NmP t t → Fin 4 → ℝ), IsPab t t P → Nat.card (NmP t t) = 6 * t ^ 2 + 186 * t + 1201 ∧
      ∀ b a, FacetForms P b a → ∀ B T, IsNorm P B T → ∀ n : ℕ, (n : ℤ) ≤ (t : ℤ) ^ 2 - 186 * t - 1214 →
        (n : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys P b a B T))) (toC (base P b a))) ∧
    ∀ c : ℝ, c < 1 / 6 → ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ P : NmP t t → Fin 4 → ℝ, IsPab t t P → ∀ b a, FacetForms P b a → ∀ B T, IsNorm P B T →
      ∃ n : ℕ, c * Nat.card (NmP t t) ≤ n ∧ (n : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys P b a B T))) (toC (base P b a))
```

Formal text:

```lean
variable {a b : ℕ}
theorem complex_family (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {β : PT4Fin.Fct P → ℝ} {α : PT4Fin.Fct P → Fin 4 → ℝ} (hf : FacetForms P β α) :
    ∃ B Tr, IsNorm P B Tr ∧ ((a * b : ℕ) : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys P β α B Tr))) (toC (base P β α))
```

Formal text:

```lean
variable {a b : ℕ}
theorem not_isolated (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) : ¬ Challenge.IsolatedOverC P
```

Formal text:

```lean
def cubic (x y : ℂ) : ℂ := (28 - 20 * y) * x ^ 2 - 36 * x * y + (135 - 150 * x) * y ^ 2
variable {a b : ℕ}
theorem nodes (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {β : PT4Fin.Fct P → ℝ} {α : PT4Fin.Fct P → Fin 4 → ℝ} (hf : FacetForms P β α)
    {B : Fin (4 + 1) → NmP a b} {Tr : SimpleGraph (NmP a b ⊕ PT4Fin.Fct P)} (hN : IsNorm P B Tr) [Fintype (Vars P)] :
    ∃ (Ψ : (Fin a × Fin b → ℂ × ℂ) → Vars P → ℂ) (Λ : (Vars P → ℂ) → Fin a × Fin b → ℂ × ℂ),
      AnalyticAt ℂ Ψ 0 ∧ AnalyticAt ℂ Λ (toC (base P β α)) ∧ Ψ 0 = toC (base P β α) ∧ (∀ᶠ t in 𝓝 0, Λ (Ψ t) = t) ∧
        ∀ᶠ t in 𝓝 0, (∀ c, cubic (t c).1 (t c).2 = 0) → ∀ k, MvPolynomial.eval (Ψ t) (sys P β α B Tr k) = 0
```

Formal text:

```lean
theorem nodes_openSets (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {β : PT4Fin.Fct P → ℝ} {α : PT4Fin.Fct P → Fin 4 → ℝ} (hf : FacetForms P β α)
    {B : Fin (4 + 1) → NmP a b} {Tr : SimpleGraph (NmP a b ⊕ PT4Fin.Fct P)} (hN : IsNorm P B Tr) [Fintype (Vars P)] :
    ∃ (U : Set (ℂ × ℂ)) (V : Set (Vars P → ℂ)) (Ψ : (Fin a × Fin b → ℂ × ℂ) → Vars P → ℂ) (Λ : (Vars P → ℂ) → Fin a × Fin b → ℂ × ℂ),
      IsOpen U ∧ (0 : ℂ × ℂ) ∈ U ∧ IsOpen V ∧ toC (base P β α) ∈ V ∧
      AnalyticOnNhd ℂ Ψ (Set.univ.pi fun _ => U) ∧ AnalyticOnNhd ℂ Λ V ∧
      Set.MapsTo Ψ (Set.univ.pi fun _ => U) V ∧ Ψ 0 = toC (base P β α) ∧
      (∀ t ∈ Set.univ.pi (fun _ : Fin a × Fin b => U), Λ (Ψ t) = t) ∧
      ∀ t ∈ Set.univ.pi (fun _ : Fin a × Fin b => {w : ℂ × ℂ | cubic w.1 w.2 = 0} ∩ U),
        ∀ k, MvPolynomial.eval (Ψ t) (sys P β α B Tr k) = 0
```

Formal text:

```lean
theorem jacobian_kernel (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {β : PT4Fin.Fct P → ℝ} {α : PT4Fin.Fct P → Fin 4 → ℝ} (hf : FacetForms P β α)
    {B : Fin (4 + 1) → NmP a b} {Tr : SimpleGraph (NmP a b ⊕ PT4Fin.Fct P)} (hN : IsNorm P B Tr) [Fintype (Vars P)] :
    2 * (a * b) ≤ finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Matrix.of fun k s => MvPolynomial.eval (toC (base P β α)) (MvPolynomial.pderiv s (sys P β α B Tr k)))))
```

Differences and notes:

- Statement reader: `prop_cxdim_choice` SAME. Compared with the sentence before Proposition 12.8 on the choice of the five vertices and of the tree; the proposition itself has no such claim. `prop_cxdim_real` SAME. Compared with part (a). `prop_cxdim_dim` STRONGER. Compared with part (b): it needs neither projective uniqueness nor "not a pyramid". The dimension is the Krull dimension of the local ring at p. `prop_cxdim_rate` SAME. Compared with part (c). The dimension is the Krull dimension of the local ring at p.
- `Vars v` names the unknowns: 5 coordinates for each vertex and for each facet. `sys v b a B T` is the normalized system for the facet forms `(b, a)`, the five vertices `B` and the tree `T`; `IsNorm v B T` holds the conditions on `B` and `T`. `base v b a` is the point `p`, with the vertex vectors `(1, v i)`. The theorem holds for each choice, and `prop_cxdim_choice` says that there is a choice.
- (a) A real point is a point with real coordinates (`toC`). The Lean proof of the face lattice of a system near `p` is not the printed one: it does not use complete flags.
- (b) `LocDim I p` is the Krull dimension of the local ring at `p` of the closed subscheme that the equations define. For a point of the solution set this is the largest dimension of a component through `p`, as in the paper. This standard fact is not proved in Lean.
- (b) "At least the integer `E`" is: at least each natural number `n ≤ E`. Lean needs neither projective uniqueness nor "not a pyramid" here, only the facet forms and the choice.
- (c) `IsPab t t P` says that `P` is made as in the paper. Lean allows `t = 0` also. "If `t` is sufficiently large" is: for all `t ≥ t₀`, with one `t₀` for each `c`.
- (d) Reader: `complex_family` SAME, for the first sentence of part (d). `a = 0` or `b = 0` is allowed and trivial. `not_isolated` SAME, for the second sentence of part (d).
- (e) Reader: `nodes` SAME, for the statement on the maps. `jacobian_kernel` SAME, for the last sentence. Both hold for each choice of the five vertices and of the tree (`IsNorm`); `prop_cxdim_choice` says that there is a choice. `a = 0` or `b = 0` is allowed and trivial.
- (e) `cubic x y = 0` is (12.5) with `x` for `ξ` and `y` for `ζ`. Lean has germs in place of the two open sets: `Ψ` is analytic at 0, `Λ` is analytic at `p`, `Ψ 0 = p`, and the two other conditions hold for all `t` near 0. This gives open sets `U` and `V` as in the print, if `U` is small, because `Ψ` is continuous at 0; `nodes_openSets` states this form.
- (e) Statement reader: `nodes_openSets` SAME, for the statement on the maps. `U^(ab)` is `Set.univ.pi fun _ => U`, and "holomorphic" is `AnalyticOnNhd ℂ`, analytic at each point of the set. `Ψ` and `Λ` are functions on the whole spaces, and the statement is about their values on the two open sets only. `a = 0` or `b = 0` is allowed and trivial.
- (e) The solutions of the linearized equations are the kernel of the matrix of the partial derivatives of the equations at `p`.
- (d), (e) The print claims the bound `ab` for the dimension of `Z` at `p` for a suitable choice only, and so does `complex_family`. No theorem here states it for each choice.
- The remark after the proposition, that `Z` has only points that are not equivalent to `p` near `p`, is a part of the printed text before the proposition. It has no Lean statement of its own.

Printed text after the proof:

> The smallest polytope to which (d) and (e) apply is $P(1,1)$, with $1393$ vertices; see Corollary 12.11. It has only one realization up to projective maps. For each choice of the five vertices and of the tree, $p$ is an isolated real point of $Z$ by (a). But by (e) the image under $\Psi$ of the curve $\Delta$ near $0$ lies in $Z$ and passes through $p$. Here the count of parameters in (b) gives nothing, because $\operatorname{NG}(P(1,1))=-1375$. The bounds in (d) and (e) are sharp by Proposition 12.26. The bounds in (b) and (c) are not sharp for $P(t,t)$, where the dimension is $t^2$.

Status of this text: proved. Lean: `UniquePolytopes.Strength.smallest_family_member_polytope` (file `Remarks/SmallestPolytope.lean`), `UniquePolytopes.Strength.small_example` (file `Remarks/TwoExamples.lean`), `UniquePolytopes.Strength.smallest_family_member` (file `Remarks/SmallestFamilyMember.lean`), `UniquePolytopes.Strength.complex_family` (file `Remarks/ComplexFamily.lean`), `UniquePolytopes.prop_acncount` (file `Statements.lean`).

$\operatorname{NG}(P)=4(f_0+f_3)-f_{03}$ is the natural guess. The formal text of `small_example` is in the entry on Corollary 12.11, that of `complex_family` is above, and that of `prop_acncount` is in the entry on Proposition 12.7.

Formal text:

```lean
theorem smallest_family_member : (∃ P : NmP 1 1 → Fin 4 → ℝ, IsPab 1 1 P) ∧ (∀ P : NmP 1 1 → Fin 4 → ℝ, IsPab 1 1 P → f0 P = 1393) ∧
    ∀ (a b : ℕ) (P : NmP a b → Fin 4 → ℝ), 1 ≤ a → 1 ≤ b → IsPab a b P → 1393 ≤ f0 P ∧ (f0 P = 1393 → a = 1 ∧ b = 1)
```

Formal text:

```lean
theorem smallest_family_member_polytope :
    (∀ a b : ℕ, ∃ P : NmP a b → Fin 4 → ℝ, IsPab a b P) ∧
    (∀ P : NmP 1 1 → Fin 4 → ℝ, IsPab 1 1 P → IsPolytope P ∧ ProjectivelyUnique P ∧
      ((convexHull ℝ (Set.range P)).extremePoints ℝ).ncard = 1393 ∧ f0 P = 1393) ∧
    ∀ (a b : ℕ) (P : NmP a b → Fin 4 → ℝ), 1 ≤ a → 1 ≤ b → IsPab a b P →
      IsPolytope P ∧ ProjectivelyUnique P ∧ Function.Injective P ∧
      (convexHull ℝ (Set.range P)).extremePoints ℝ = Set.range P ∧
      ((convexHull ℝ (Set.range P)).extremePoints ℝ).ncard = f0 P ∧
      1393 ≤ ((convexHull ℝ (Set.range P)).extremePoints ℝ).ncard ∧
      (((convexHull ℝ (Set.range P)).extremePoints ℝ).ncard = 1393 → a = 1 ∧ b = 1)
```

Differences and notes:

- Reader: `small_example` WEAKER than this text; it has the two numbers and that the polytope is projectively unique. The family of positive dimension is `complex_family` for `a = b = 1`: the dimension of `Z` at `p` is at least 1 for a suitable choice. For each choice, `nodes` with `a = b = 1` gives the image under `Ψ` of the curve (12.5) near 0, which lies in `Z` and passes through `p`.
- "The smallest": by `prop_acncount` the number of vertices of `P(a,b)` is `6ab + 102a + 84b + 1201`. For `a, b ≥ 1` it is at least 1393, with equality only for `a = b = 1`. This is `smallest_family_member`. "Smallest" is read as the least number of vertices.
- Reader: `smallest_family_member` WEAKER. Missing: that the names counted by `f0` are the vertices of `P(a,b)`; the number 1393 and the minimum are numbers of names. `smallest_family_member_polytope` has the missing words.
- Statement reader: `smallest_family_member_polytope` SAME, for the words on the smallest polytope, the number 1393 and the one realization up to projective maps. The vertices are the extreme points of the convex hull. The range `a, b ≥ 1` is the printed one for (d) and (e); the two parts themselves are not restated in this theorem.
- Section 1 has a part of this text: "Such a family exists already for a polytope with $1393$ vertices, which satisfies (1.1)". The inequality (1.1) for this polytope follows from Corollary 12.11.

## Proposition 12.9

Printed text:

> **(a)** Let $P$ be a projectively unique $4$-polytope that is not a pyramid. If the slack ideal of $P$ is toric, then $P$ satisfies (1.1).
>
> **(b)** For each $t\ge1$ the slack ideal of $P(t,t)$ is not toric.

Status: proved. Lean: `UniquePolytopes.prop_slack_toric` for part (a), `ShortProofs.Slack.prop_slack_not_printed` for part (b); `UniquePolytopes.prop_slack_not` is part (b) for `t ≥ 193`.

Formal text:

```lean
theorem prop_slack_toric {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v)
    (hnp : ¬ IsPyramid v) (hT : IsToric (slackIdeal v)) : 4 * (f0 v + f3 v) ≤ f03 v + 24
```

Formal text:

```lean
theorem prop_slack_not (t : ℕ) (ht : 193 ≤ t) (P : NmP t t → Fin 4 → ℝ) (hP : IsPab t t P) : ¬ IsToric (slackIdeal P)
```

Formal text, in `ShortProofs/Slack.lean`:

```lean
theorem toric_vertices_le {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : IsPolytope v)
    (hT : IsToric (slackIdeal v)) : Fintype.card ι ≤ 32

theorem prop_slack_not_printed (t : ℕ) (_ht : 1 ≤ t) (P : NmP t t → Fin 4 → ℝ) (hP : IsPab t t P) :
    ¬ IsToric (slackIdeal P)
```

Differences and notes:

- Statement reader: `prop_slack_toric` SAME. Compared with part (a). `prop_slack_not` WEAKER. Missing from part (b): the numbers t from 1 to 192. `ShortProofs.Slack.prop_slack_not_printed` has part (b) for each t >= 1. `prop_slack_toric_short` SAME. Compared with part (a). `prop_slack_not_short` WEAKER. Missing from part (b): the numbers t from 1 to 192. `ShortProofs.Slack.prop_slack_not_printed` has part (b) for each t >= 1.
- Part (b) as printed, for each `t ≥ 1`, is `prop_slack_not_printed`, and `CLAIMS.tsv` lists it for this statement. The theorem `prop_slack_not` of `Statements.lean` has the hypothesis `193 ≤ t`, so it is weaker.
- `toric_vertices_le` is a step of the printed proof of (b): a 4-polytope with a toric slack ideal has at most 32 vertices.
- The proof of `prop_slack_not` in `Library/` is not the printed one. It takes part (a) and the violation of the inequality (1.1) from Proposition 12.7.
- `slackIdeal v` consists of the polynomials `f` for which the product of `f` and a power of the product of all unknowns is in the ideal of the minors. This is the same as "some monomial": each monomial divides such a power, and each such power is a monomial.
- The minors are the determinants for all lists of 6 rows and 6 columns. Lists with a repetition give 0, and another order changes the sign only, so the ideal is that of the `6 × 6` minors.
- `IsToric` is the definition of the paper: the kernel of the homomorphism to the Laurent polynomials that takes each unknown to a monomial.
- The proof of part (a) in `Library/` has a parametrization of the graph in the place of the binomials of closed walks.
- Of the sentences after the proof, those on published results (the classification of the 4-polytopes with a toric slack ideal; finitely many types in each dimension) are citations and have no Lean statement. The sentence on infinitely many types is below.
- Reader, for `prop_slack_not_printed` and part (b): SAME.
- Second proof: `ShortProofs/Slack.lean`. `ShortProofs.Slack.prop_slack_toric_short` and `ShortProofs.Slack.prop_slack_not_short` have the statements of `prop_slack_toric` and `prop_slack_not`. The proofs follow the printed ones, except that in part (a) the vector `s` has only one coordinate that is not 0, and the logarithms of the factors are linear in it.

Printed text after the proof:

> By Theorem 1.1 there are infinitely many types of projectively unique $4$-polytopes with more than $32$ vertices. The proof of Proposition 12.9 (b) excludes a toric slack ideal for a polytope with so many vertices. So their slack ideals are not toric.

Status of this text: proved. Lean: `UniquePolytopes.Remarks.infinitely_many_not_toric`, `UniquePolytopes.Remarks.slack_not_toric_of_many` (file `Remarks/ManyVertices.lean`).

Formal text:

```lean
theorem infinitely_many_not_toric :
    (∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ), IsPolytope v → 32 < Fintype.card ι → ¬ IsToric (slackIdeal v)) ∧
    ∃ v : ∀ t : ℕ, Fin (384 + t) → Fin 4 → ℝ,
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t) ∧ 32 < Nat.card (Fin (384 + t)) ∧ ¬ IsToric (slackIdeal (v t))) ∧
      ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)
```

Formal text:

```lean
theorem slack_not_toric_of_many {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : IsPolytope v) (hN : 32 < Fintype.card ι) :
    ¬ IsToric (slackIdeal v)
```

Differences and notes:

- Reader: STRONGER for both: one polytope for each number of vertices from 384 on, and the clause on slack ideals for every 4-polytope with more than 32 vertices.

## Proposition 12.10

Printed text:

> **(a)** For each $4$-polytope the space of flexes modulo trivial flexes has dimension at least $4(f_0+f_3)-f_{03}-24$.
>
> **(b)** For each integer $m\ge0$ there is a projectively unique $4$-polytope that is not a pyramid and for which this dimension is at least $m$.
>
> **(c)** For the polytope $P(a,b)$ with $a,b\ge1$ this dimension is at least $2ab$.

Status: proved. Lean: `UniquePolytopes.Strength.first_order`, `UniquePolytopes.Strength.unique_with_flexes` (file `Remarks/FirstOrderFlexes.lean`), `UniquePolytopes.Strength.flexes_pab` for part (c) (file `Remarks/FirstOrderFlexCount.lean`).

Formal text:

```lean
variable {ι : Type} (v : ι → Fin 4 → ℝ) (b : Facet v → ℝ) (a : Facet v → Fin 4 → ℝ)
def flexes : Submodule ℝ ((ι → Fin 5 → ℝ) × (Facet v → Fin 5 → ℝ)) where
  carrier := {p | ∀ F i, i ∈ F.1 → p.2 F ⬝ᵥ xv v i + av v b a F ⬝ᵥ p.1 i = 0}
  zero_mem' := fun F i _ => by simp
  add_mem' := fun {p q} hp hq F i h => by
    have h1 := hp F i h; have h2 := hq F i h
    show (p.2 F + q.2 F) ⬝ᵥ xv v i + av v b a F ⬝ᵥ (p.1 i + q.1 i) = 0
    rw [add_dotProduct, dotProduct_add]; linear_combination h1 + h2
  smul_mem' := fun c p hp F i h => by
    have h1 := hp F i h
    show (c • p.2 F) ⬝ᵥ xv v i + av v b a F ⬝ᵥ (c • p.1 i) = 0
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; linear_combination c * h1
def trivialFlexes : Submodule ℝ ((ι → Fin 5 → ℝ) × (Facet v → Fin 5 → ℝ)) := LinearMap.range (trivialMap v b a)
theorem first_order [Fintype ι] (hf : AreFacetForms v b a) :
    trivialFlexes v b a ≤ flexes v b a ∧
      4 * ((f0 v : ℤ) + f3 v) - f03 v - 24 ≤ finrank ℝ (flexes v b a ⧸ (trivialFlexes v b a).comap (flexes v b a).subtype)
theorem unique_with_flexes (n : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
    ∀ b a, AreFacetForms v b a → n ≤ finrank ℝ (flexes v b a ⧸ (trivialFlexes v b a).comap (flexes v b a).subtype)
```

Formal text:

```lean
variable {a b : ℕ}
theorem flexes_pab (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {β : Facet P → ℝ} {α : Facet P → Fin 4 → ℝ} (hf : AreFacetForms P β α) :
    2 * (a * b) ≤ finrank ℝ (flexes P β α ⧸ (trivialFlexes P β α).comap (flexes P β α).subtype)
```

Differences and notes:

- Reader: `first_order` STRONGER than part (a): it holds for each finite family of points with facet forms, polytope or not. `unique_with_flexes` SAME, for part (b), for each choice of the facet forms. `flexes_pab` SAME, for part (c), for each choice of the facet forms; `a = 0` or `b = 0` is allowed and trivial.
- `first_order` says also that the trivial flexes are flexes. The dimension modulo the trivial flexes is the difference of the two dimensions.
- The choice of the forms of the facets (`AreFacetForms`) is free in all parts.
- The text after the proof says that `P(1,1)` already has nontrivial solutions of the linearized equations. This is `flexes_pab` for `a = b = 1`, with the bound 2.

## Corollary 12.11

Printed text:

> The polytope $P(1,1)$ has $1393$ vertices, and $4(f_0+f_3)-f_{03}=-1375$. It is projectively unique and not a pyramid, but it is not isolated over $\mathbb{C}$.

Status: proved. Lean: `UniquePolytopes.Strength.small_example` (file `Remarks/TwoExamples.lean`).

Formal text:

```lean
theorem small_example : (∃ P : NmP 1 1 → Fin 4 → ℝ, IsPab 1 1 P) ∧ ∀ P : NmP 1 1 → Fin 4 → ℝ, IsPab 1 1 P →
    IsPolytope P ∧ ProjectivelyUnique P ∧ ¬ IsPyramid P ∧ f0 P = 1393 ∧ 4 * ((f0 P : ℤ) + f3 P) - f03 P = -1375 ∧ ¬ IsolatedOverC P
```

Differences and notes:

- Reader: SAME.
- The theorem says that a polytope `P(1,1)` exists and that each family of vertices made as in the paper (`IsPab 1 1 P`) has these properties. `f0`, `f3` and `f03` are the numbers of the vertices, of the facets and of the pairs of a facet and a vertex on it.
- The sentence after the proof, that the converse of Theorem 1.5 (b) is false, is this theorem with `-1375 ≤ 24`: `P(1,1)` satisfies (1.1), but it is not isolated over the complex numbers.

## Corollary 12.12

Printed text:

> The polytope $P(173,212)$ has $256711$ vertices, and $4(f_0+f_3)-f_{03}=32$. It is projectively unique and not a pyramid, and it violates (1.1). Each other polytope $P(a,b)$ that violates (1.1) has more than $256711$ vertices.

Status: proved. Lean: `UniquePolytopes.Strength.least_example` (file `Remarks/TwoExamples.lean`). Steps of the proof: `UniquePolytopes.Remarks.least_count` (file `Remarks/SmallestExample.lean`), `UniquePolytopes.Remarks.pair_qualifies`, `UniquePolytopes.Remarks.least_f0` (file `Remarks/PairQualifies.lean`).

Formal text:

```lean
theorem least_example : (∃ P : NmP 173 212 → Fin 4 → ℝ, IsPab 173 212 P) ∧
    (∀ P : NmP 173 212 → Fin 4 → ℝ, IsPab 173 212 P → IsPolytope P ∧ ProjectivelyUnique P ∧ ¬ IsPyramid P ∧ f0 P = 256711 ∧ 4 * ((f0 P : ℤ) + f3 P) - f03 P = 32) ∧
    ∀ (a b : ℕ) (P : NmP a b → Fin 4 → ℝ), IsPab a b P → 24 < 4 * ((f0 P : ℤ) + f3 P) - f03 P → 256711 ≤ f0 P ∧ (f0 P = 256711 → a = 173 ∧ b = 212)
```

Formal text:

```lean
theorem least_count (a b : ℕ) (h : (9782 : ℤ) < ((a : ℤ) - 84) * ((b : ℤ) - 102)) :
    256711 ≤ 6 * a * b + 102 * a + 84 * b + 1201 ∧ (6 * a * b + 102 * a + 84 * b + 1201 = 256711 → a = 173 ∧ b = 212)
```

Formal text:

```lean
theorem pair_qualifies :
    ((173 : ℤ) - 84) * (212 - 102) = 89 * 110 ∧ (89 : ℤ) * 110 = 9790 ∧ (9782 : ℤ) < 9790 ∧ (9782 : ℤ) < (173 - 84) * (212 - 102) ∧
      (24 : ℤ) < 173 * 212 - 102 * 173 - 84 * 212 - 1190
```

Formal text:

```lean
theorem least_f0 :
    IsLeast {N : ℕ | ∃ (a b : ℕ) (P : NmP a b → Fin 4 → ℝ), (9782 : ℤ) < ((a : ℤ) - 84) * ((b : ℤ) - 102) ∧ IsPab a b P ∧ f0 P = N} 256711 ∧
    (∃ P : NmP 173 212 → Fin 4 → ℝ, IsPab 173 212 P ∧ f0 P = 256711) ∧
    ∀ (a b : ℕ) (P : NmP a b → Fin 4 → ℝ), (9782 : ℤ) < ((a : ℤ) - 84) * ((b : ℤ) - 102) → IsPab a b P → f0 P = 256711 → a = 173 ∧ b = 212
```

Differences and notes:

- Reader: `least_example` SAME. "Violates (1.1)" is: `4(f_0+f_3) - f_03` is larger than 24. The last clause of the theorem says that such a `P(a,b)` has at least 256711 vertices, and exactly 256711 only for `(a,b) = (173,212)`; so each other one has more. The numbers `a` and `b` can also be 0.
- Reader, for the steps: each is WEAKER than the corollary. `least_count` is the last part of the printed proof, on the numbers only: with `u = a - 84` and `v = b - 102`, the inequality `uv ≥ 9783` gives at least 256711 vertices, and equality only for `(173,212)`. `pair_qualifies` has the numbers for `(173,212)`: `89 · 110 = 9790`. `least_f0` says that 256711 is the least value of `f_0` for these pairs.
- The proof of `least_count` is not the printed one: it goes through more values of `a`.

## Claims in the text without a number

These entries are in the order of the paper. The namespace of most of the theorems is `UniquePolytopes.Text`. "Reader" has the same meaning as above. Four other claims in the text have a Lean
proof and are in the entries of the numbered statements: the example after Definition 12.1, the polytope `P(173,212)` (Proposition 12.7), the polytope `P(1,1)` (Proposition 12.8), and the last text of Proposition 12.9. Most steps inside a printed proof have no entry of their own.

### Section 1: dimension at most three

Printed text:

> In dimension at most $3$ there are only finitely many combinatorial types of projectively unique polytopes [Adiprasito and Ziegler, Section 1].
>
> [...]
>
> The main point of the theorem is the dimension: four is the smallest dimension with infinitely many types.

Status: proved. Lean: `UniquePolytopes.Text.low_dimension`, `UniquePolytopes.Text.four_smallest` (file `Remarks/SmallestDimension.lean`).

Formal text:

```lean
def InfinitelyManyUnique (d : ℕ) : Prop :=
  ∃ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin d → ℝ), (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)
theorem low_dimension {d : ℕ} (hd : d ≤ 3) : ¬ InfinitelyManyUnique d
theorem four_smallest : IsLeast {d | InfinitelyManyUnique d} 4
```

Notes:

- Reader: `low_dimension` SAME. `four_smallest` SAME.
- The paper cites the classification in Adiprasito and Ziegler, Section 1, for the first sentence. The Lean proof does not use it. It proves that a projectively unique polygon has at most 4 vertices and a projectively unique 3-polytope has at most 11 vertices, and these bounds give finitely many types. The classification itself is not proved here. The part of `four_smallest` that dimension 4 has infinitely many types is Theorem 1.1.

### Section 1, after Theorem 1.1: the list of eleven types

Printed text:

> In particular, the list of Shephard is not complete, since each of its eleven types has at most nine vertices [Adiprasito and Ziegler, Table A.1].

Status: proved. Lean: `UniquePolytopes.Text.no_finite_list` (file `Remarks/Introduction.lean`).

Formal text:

```lean
theorem no_finite_list {k : ℕ} (V : Fin k → Type) (w : ∀ j, V j → Fin 4 → ℝ) :
    ∃ (N : ℕ) (v : Fin N → Fin 4 → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ ∀ j, ¬ PU6.CombEquiv v (w j)
```

Notes:

- Statement reader: `no_finite_list` STRONGER. Compared with "the list of Shephard is not complete": no finite list is complete. The printed reason, at most nine vertices, is a fact of the cited table and is not stated.
- Reader: STRONGER. No finite list of any length is complete.
- The printed reason, that the eleven types have at most nine vertices, is a fact of the cited table. It is not stated in Lean, and the theorem does not use it.

### Section 1 and the end of Section 7: earlier bounds in high dimensions

Printed text:

> For $d\ge76$ the statement on the numbers of vertices in Theorem 1.1 also follows from results of Adiprasito and Ziegler and of McMullen, and we claim no novelty there.

> We call $N-d-1$ the excess of a $d$-polytope with $N$ vertices. The $69$-dimensional polytopes in [AZ, Theorem II] have the excesses $83,95,107,\dots$, an arithmetic progression with difference $12$. The other facts that we need are in [McM, Sections 3, 5 and 6].
>
> To fill the gaps in the progression, we first need small polytopes with all excesses below its difference. A simplex has excess $0$. The product of two simplices of dimensions $a,b\ge1$ is projectively unique, and it has dimension $a+b$ and excess $ab$. For $a,b\ge2$ there is also a projectively unique $(a+b)$-polytope with excess $ab-1$. So each excess from $0$ to $11$ occurs in a dimension at most $7$.
>
> Pyramids and vertex sums of projectively unique polytopes are projectively unique. A pyramid has the same excess as its base, and in a vertex sum both the dimensions and the excesses add. So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess $\ge83$ in a dimension at most $69+7=76$, and pyramids give it in each dimension $d\ge76$. Theorem 1.1 needs only the excesses $\ge100$. This argument does not give rational coordinates. Remark 1.3 (a) follows for $d\ge76$ in a similar way, with vertex sums of the small polytopes for the smaller excesses; see [CU, Section 7].

Status: proved, for each sentence on polytopes that is not a citation, from published theorems as hypotheses where the notes say so. Lean, for the two conclusions on the numbers of vertices: `UniquePolytopes.Text.large_dimension`, `UniquePolytopes.Text.every_number_of_published` (file `Remarks/LargeDimension.lean`). Lean, for the steps: `UniquePolytopes.RemarkForms.product_two_simplices`, `UniquePolytopes.RemarkForms.pyramid_excess`, `UniquePolytopes.RemarkForms.vertex_sum_excess`, `UniquePolytopes.RemarkForms.excess_69`, `UniquePolytopes.RemarkForms.gaps_filled_unique`, `UniquePolytopes.RemarkForms.every_excess` (file `Remarks/Constructions.lean`); with the numbers only: `UniquePolytopes.Text.Occurs.pyramid`, `UniquePolytopes.Text.Occurs.product`, `UniquePolytopes.Text.Occurs.sum`, `UniquePolytopes.Text.small` (file `Remarks/LargeDimension.lean`).

Formal text:

```lean
def AdiprasitoZiegler_Theorem_II : Prop :=
  ∀ d : ℕ, 69 ≤ d → ∀ n : ℕ, 1 ≤ n → ∃ v : Fin (12 * (n + 1) + 60 + d) → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v
def IsVertexSum {ι κ : Type} {d e : ℕ} (v : ι → Fin d → ℝ) (a : ι) (w : κ → Fin e → ℝ) (b : κ) (u : ι ⊕ {j : κ // j ≠ b} → Fin (d + e) → ℝ) : Prop :=
  ∃ (A : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + e) → ℝ)) (B : (Fin e → ℝ) →ᵃ[ℝ] (Fin (d + e) → ℝ)), Function.Injective A ∧ Function.Injective B ∧
    A (v a) = B (w b) ∧ Set.range A ∩ Set.range B = {A (v a)} ∧ (∀ i, u (.inl i) = A (v i)) ∧ ∀ j, u (.inr j) = B (w j.1)
def McMullen_Theorem_5_2 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (d e : ℕ), 1 ≤ d → 1 ≤ e → ∀ (v : ι → Fin d → ℝ) (w : κ → Fin e → ℝ),
    IsPolytope v → ProjectivelyUnique v → IsPolytope w → ProjectivelyUnique w →
    ∀ (a : ι) (b : κ) (u : ι ⊕ {j : κ // j ≠ b} → Fin (d + e) → ℝ), IsVertexSum v a w b u → IsPolytope u ∧ ProjectivelyUnique u
def McMullen_Section_6 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∃ v : Fin (a + b + a * b) → Fin (a + b) → ℝ, IsPolytope v ∧ ProjectivelyUnique v
theorem every_number_of_published (AZ : AdiprasitoZiegler_Theorem_II) (M5 : McMullen_Theorem_5_2) (M6 : McMullen_Section_6)
    (d : ℕ) (hd : 76 ≤ d) (N : ℕ) (hN : d + 17 ≤ N) : ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v
theorem large_dimension (AZ : AdiprasitoZiegler_Theorem_II) (M5 : McMullen_Theorem_5_2) (M6 : McMullen_Section_6) (d : ℕ) (hd : 76 ≤ d) :
    (∀ N : ℕ, 384 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v) ∧
    ∀ N : ℕ, d + 17 ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v
```

Formal text:

```lean
def Occurs (d e : ℕ) : Prop := ∃ v : Fin (d + 1 + e) → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v
theorem Occurs.pyramid {d e : ℕ} (h : Occurs d e) : Occurs (d + 1) e
theorem Occurs.sum (M : McMullen_Theorem_5_2) {d e d' e' : ℕ} (hd : 1 ≤ d) (hd' : 1 ≤ d') (h : Occurs d e) (h' : Occurs d' e') : Occurs (d + d') (e + e')
theorem Occurs.product (a b : ℕ) : Occurs (a + b) (a * b)
theorem small (M6 : McMullen_Section_6) {e : ℕ} (he : e ≤ 12) : Occurs 7 e
```

Formal text:

```lean
def simplexVertex (d : ℕ) (o : Option (Fin d)) : Fin d → ℝ := o.elim 0 fun k => Pi.single k 1
def simplexProduct (a b : ℕ) : Option (Fin a) × Option (Fin b) → Fin (a + b) → ℝ :=
  fun p => Fin.append (simplexVertex a p.1) (simplexVertex b p.2)
theorem product_two_simplices (a b : ℕ) :
    IsPolytope (simplexProduct a b) ∧ ProjectivelyUnique (simplexProduct a b) ∧
      Fintype.card (Option (Fin a) × Option (Fin b)) = (a + b) + 1 + a * b
theorem pyramid_excess {V : Type} [Fintype V] {d e : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v)
    (hc : Fintype.card V = d + 1 + e) {z : Option V → Fin (d + 1) → ℝ} (h : PL.U1.IsPyramidOver v z) :
    IsPolytope z ∧ ProjectivelyUnique z ∧ Fintype.card (Option V) = (d + 1) + 1 + e
theorem vertex_sum_excess (M : McMullen_Theorem_5_2) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {d d' e e' : ℕ} (hd : 1 ≤ d)
    (hd' : 1 ≤ d') {v : ι → Fin d → ℝ} {w : κ → Fin d' → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v) (hw : IsPolytope w)
    (hw' : ProjectivelyUnique w) (cv : Fintype.card ι = d + 1 + e) (cw : Fintype.card κ = d' + 1 + e') (a : ι) (b : κ)
    (u : ι ⊕ {j : κ // j ≠ b} → Fin (d + d') → ℝ) (h : IsVertexSum v a w b u) :
    IsPolytope u ∧ ProjectivelyUnique u ∧ Fintype.card (ι ⊕ {j : κ // j ≠ b}) = (d + d') + 1 + (e + e')
theorem excess_69 (AZ : AdiprasitoZiegler_Theorem_II) (j : ℕ) : Occurs 69 (83 + 12 * j)
theorem gaps_filled_unique (AZ : AdiprasitoZiegler_Theorem_II) (M5 : McMullen_Theorem_5_2) (M6 : McMullen_Section_6) (j r : ℕ) (hr : r ≤ 11) :
    ∃ (v : Fin (69 + 1 + (83 + 12 * j)) → Fin 69 → ℝ) (w : Fin (7 + 1 + r) → Fin 7 → ℝ) (a : Fin (69 + 1 + (83 + 12 * j)))
      (b : Fin (7 + 1 + r)) (u : Fin (69 + 1 + (83 + 12 * j)) ⊕ {i : Fin (7 + 1 + r) // i ≠ b} → Fin (69 + 7) → ℝ),
      IsPolytope v ∧ ProjectivelyUnique v ∧ IsPolytope w ∧ ProjectivelyUnique w ∧
        IsVertexSum v a w b u ∧ IsPolytope u ∧ ProjectivelyUnique u ∧
        Fintype.card (Fin (69 + 1 + (83 + 12 * j)) ⊕ {i : Fin (7 + 1 + r) // i ≠ b}) = 76 + 1 + (83 + 12 * j + r)
theorem every_excess (AZ : AdiprasitoZiegler_Theorem_II) (M5 : McMullen_Theorem_5_2) (M6 : McMullen_Section_6) (d e : ℕ)
    (hd : 76 ≤ d) (he : 83 ≤ e) : Occurs d e
```

Notes:

- Reader: `large_dimension` SAME, from the three published theorems that are its hypotheses. The readers saw earlier wordings of this remark; its two conclusions on the numbers of vertices are the same in the final print. `every_number_of_published` is the second half of `large_dimension`.
- [AZ] is Adiprasito and Ziegler, Invent. Math. 199 (2015); [McM] is McMullen, Discrete Math. 14 (1976); [CU] is the paper that the remark names for its parts (a) and (b).
- The three definitions are the named hypotheses. `AdiprasitoZiegler_Theorem_II` was compared with the text of the preprint arXiv:1212.5812. `McMullen_Theorem_5_2` and `McMullen_Section_6` were compared with the printed article, pages 355 to 357.
- Theorem 1.1 is proved in this folder for all `d ≥ 4` without these hypotheses. `every_number_of_published` has each $N\ge d+17$, so it contains the excesses $\ge100$ of the printed sentence.
- The excess of a `d`-polytope with `N` vertices is `N - d - 1`. So the excesses $\ge83$ are the numbers `N ≥ d + 84`, and `every_excess` is the sentence on them. `Occurs d e` says that there is a projectively unique `d`-polytope with the excess `e`. The steps: `Occurs.product` (the product of two simplices; for `b = 0` the simplex with the excess 0), `Occurs.pyramid` (a pyramid keeps the excess), `Occurs.sum` (in a vertex sum the dimensions and the excesses add; from `McMullen_Theorem_5_2`) and `small` (each excess up to 12 occurs in dimension 7; from `McMullen_Section_6`). The polytopes with the excess `ab - 1` are the hypothesis `McMullen_Section_6`.
- Reader: `Occurs.product` WEAKER: missing is that the polytope is the product of two simplices. `Occurs.pyramid` WEAKER: missing is that the pyramid over the given polytope is projectively unique. `Occurs.sum` WEAKER: missing is that the vertex sum is projectively unique; that is the hypothesis `McMullen_Theorem_5_2`. `small` STRONGER: each excess from 0 to 12, in dimension exactly 7. The theorems of `Remarks/Constructions.lean` have the missing words.
- Statement reader: `product_two_simplices` STRONGER: all `a, b ≥ 0`, with coordinates and without a cited theorem; `b = 0` is the sentence on a simplex. `pyramid_excess` SAME, without a cited theorem. `vertex_sum_excess` SAME, from `McMullen_Theorem_5_2`; it asks `d, d' ≥ 1`, and the print names no bound. `excess_69` SAME, from `AdiprasitoZiegler_Theorem_II`; for each `j` such a polytope exists. `every_excess` SAME, from the three published theorems.
- `gaps_filled_unique` is the step "So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess $\ge83$ in a dimension at most $69+7=76$": the two summands and the vertex sum are projectively unique polytopes. A separate reader compared it with an earlier wording of this step ("We fill the gaps in this progression by vertex sums with small polytopes") and found them the same. An earlier form, `gaps_filled` in the same file, was read as WEAKER: missing is that the two summands are projectively unique polytopes.

### Section 1, before Theorem 1.4: three real number fields

Printed text:

> Isomorphic subfields of $\mathbb R$ can be different. For example, the three real roots of $x^3-4x-1$ generate three different real number fields.

Status: proved. Lean: `UniquePolytopes.Text.three_fields` (file `Remarks/ThreeFields.lean`).

Formal text:

```lean
theorem three_fields : ∃ a : Fin 3 → ℝ, Function.Injective a ∧ {x : ℝ | x ^ 3 - 4 * x - 1 = 0} = Set.range a ∧
    (∀ i, Module.finrank ℚ ℚ⟮a i⟯ = 3) ∧ (∀ i j, i ≠ j → ℚ⟮a i⟯ ≠ ℚ⟮a j⟯) ∧ ∀ i j, Nonempty (ℚ⟮a i⟯ ≃ₐ[ℚ] ℚ⟮a j⟯)
```

Notes:

- Reader: SAME.
- The statement also says that the three fields have degree 3 and are isomorphic.

### Section 1, before (1.1): the dimension 24

Printed text:

> If $P$ is projectively unique and not a pyramid, then the dimension of its realization space is $24$, the dimension of the group of projective transformations of $\mathbb R^4$. Indeed, all realizations are images of one of them, and it remains to compare the images with the transformations. The transformations that are defined on a given realization form an open part of this group. So the group acts on the realization space only in this partial sense. This action is free if $P$ is not a join of two proper faces [Adiprasito and Ziegler, Section 1]. In other words, a transformation that fixes each vertex of a realization is then the identity. A $4$-polytope that is such a join is a pyramid, so here the action is free. Hence the realization space has the dimension of the group. If $P$ is a projectively unique pyramid, then the dimension is smaller, because a family of projective maps with one real parameter fixes the apex and all points of the base.

Status: proved. Lean: `UniquePolytopes.Text.dimension_24`, `UniquePolytopes.Text.projective_maps_free`, `UniquePolytopes.Text.join_is_pyramid`, `UniquePolytopes.Text.dimension_pyramid` (files `Remarks/RealizationDimension.lean`, `Remarks/Introduction.lean`).

Formal text:

```lean
def realizationSpace (p : ι → Fin 4 → ℝ) : Set ((ι → Fin 4 → ℝ) × (Fct p → Fin 4 → ℝ)) :=
  {s | PU6.IsPolytope s.1 ∧ PU6.IsCombIso p s.1 (Equiv.refl ι) ∧ ∀ F i, ∑ k, s.2 F k * s.1 i k ≤ 1 ∧ (∑ k, s.2 F k * s.1 i k = 1 ↔ i ∈ F.1)}
```

Formal text:

```lean
noncomputable def imageBy (p : ι → Fin 4 → ℝ) (M : H5) : ι → Fin 4 → ℝ := fun i => ((M (1, p i)).1)⁻¹ • (M (1, p i)).2
```

Formal text:

```lean
theorem dimension_24 {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) (hu : PU6.ProjectivelyUnique p) (hnp : ¬ IsPyramid p) : dimH (realizationSpace p) = 24
```

Formal text:

```lean
theorem projective_maps_free {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) :
    finrank ℝ H5 = 24 + 1 ∧ IsOpen {M : H5 | IsUnit M ∧ ∀ i, 0 < (M (1, p i)).1} ∧ (1 : H5) ∈ {M : H5 | IsUnit M ∧ ∀ i, 0 < (M (1, p i)).1} ∧
    (¬ IsPyramid p → ∀ M ∈ {M : H5 | IsUnit M ∧ ∀ i, 0 < (M (1, p i)).1}, ∀ M' ∈ {M : H5 | IsUnit M ∧ ∀ i, 0 < (M (1, p i)).1},
      imageBy p M = imageBy p M' → ∃ c : ℝ, 0 < c ∧ M' = c • M)
```

Formal text:

```lean
theorem dimension_pyramid {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) (hu : PU6.ProjectivelyUnique p) (hpy : IsPyramid p) :
    (realizationSpace p).Nonempty ∧ dimH (realizationSpace p) ≤ 23 ∧ dimH (realizationSpace p) < 24 ∧
    ∃ (i0 : ι) (T : ℝ → (E5 →ₗ[ℝ] E5)), PT4Fin.IsFacet p {j | j ≠ i0} ∧ ∀ s, 0 < s → Function.Bijective (T s) ∧ T s (1, p i0) = s • ((1, p i0) : E5) ∧
      (∀ y ∈ convexHull ℝ (p '' {j | j ≠ i0}), T s (1, y) = (1, y)) ∧ ∀ s', (∃ c : ℝ, T s' = c • T s) → s' = s
```

Formal text:

```lean
theorem join_is_pyramid {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : PU6.IsPolytope v) {F G : Set ι} (hF : F.Nonempty) (hG : G.Nonempty)
    (hFG : F ∪ G = Set.univ) (hd : Disjoint (Submodule.span ℝ (hom v '' F)) (Submodule.span ℝ (hom v '' G))) : PT4FlagP.IsPyramid v
```

Notes:

- The realization space has four numbers for each vertex and four for each facet, and one equation for each incidence, as in the text before this one. The point 0 is inside each realization.
- "Dimension" is the Hausdorff dimension; the paper does not name a notion of dimension.
- Reader: `dimension_24` SAME; `projective_maps_free` SAME; `join_is_pyramid` STRONGER (any two non-empty vertex sets that cover, with independent spans; they need not be faces); `dimension_pyramid` STRONGER (the space is not empty, its dimension is at most 23, and the family of maps is given).
- `projective_maps_free` is stated on linear maps of `ℝ⁵`. The number 24 for the group appears as `25 = 24 + 1`, and the quotient by scalars is not formed. The paper cites the free action; here it is proved, for each 4-polytope that is not a pyramid.

### Section 1, after Theorem 1.4: a space that is stably equivalent to a point

Printed text:

> That theorem prescribes a realization space only up to stable equivalence, and a space that is stably equivalent to a point can still have positive dimension modulo projective maps.

Status: proved. Lean: `UniquePolytopes.Pentagon.pentagon_space` (file `Remarks/PentagonSpace.lean`).

Formal text:

```lean
def proj {n d : ℕ} (z : Fin (n + d) → ℝ) : Fin n → ℝ := fun i => z (Fin.castAdd d i)
def IsStableProjection {n d : ℕ} (V : Set (Fin n → ℝ)) (W : Set (Fin (n + d) → ℝ)) : Prop :=
  proj '' W = V ∧ ∃ (a b : ℕ) (φ : Fin a → Fin d → MvPolynomial (Fin n) ℤ) (ψ : Fin b → Fin d → MvPolynomial (Fin n) ℤ),
    W = {z | proj z ∈ V ∧ (∀ i, 0 < ∑ k, aeval (proj z) (φ i k) * z (Fin.natAdd n k)) ∧ ∀ j, ∑ k, aeval (proj z) (ψ j k) * z (Fin.natAdd n k) = 0}
def IsRational {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)} (f : V → W) : Prop :=
  ∃ num den : Fin m → MvPolynomial (Fin n) ℤ, ∀ (v : V) (i : Fin m), aeval v.1 (den i) ≠ (0 : ℝ) ∧ (f v).1 i = aeval v.1 (num i) / aeval v.1 (den i)
def RationallyEquivalent {n m : ℕ} (V : Set (Fin n → ℝ)) (W : Set (Fin m → ℝ)) : Prop := ∃ f : V ≃ₜ W, IsRational f ∧ IsRational f.symm
inductive Step : (Σ n, Set (Fin n → ℝ)) → (Σ n, Set (Fin n → ℝ)) → Prop
  | projection {n d : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin (n + d) → ℝ)} : IsStableProjection V W → Step ⟨n, V⟩ ⟨n + d, W⟩
  | rational {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)} : RationallyEquivalent V W → Step ⟨n, V⟩ ⟨m, W⟩
def StablyEquivalent {n m : ℕ} (V : Set (Fin n → ℝ)) (W : Set (Fin m → ℝ)) : Prop := Relation.EqvGen Step ⟨n, V⟩ ⟨m, W⟩
def params : Set (Fin 2 → ℝ) := {s | s 0 < 0 ∧ 0 < s 1 ∧ s 1 < 1}
def penta (s : Fin 2 → ℝ) : Fin 5 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![1, 1], ![0, 1], s]
theorem pentagon_space : StablyEquivalent params (Set.univ : Set (Fin 0 → ℝ)) ∧ (IsOpen params ∧ params.Nonempty) ∧
    (∀ s ∈ params, IsPolytope (penta s)) ∧ (∀ s ∈ params, ∀ s' ∈ params, IsCombIso (penta s) (penta s') (Equiv.refl _)) ∧
    (∀ s ∈ params, ∀ s' ∈ params, IsProjIso (penta s) (penta s') (Equiv.refl _) → s = s') ∧
    ∀ s ∈ params, ∀ (κ : Type) (w : κ → Fin 2 → ℝ) (σ : Fin 5 ≃ κ), IsPolytope w → IsCombIso (penta s) w σ → ∃ s' ∈ params, IsProjIso (penta s') w σ
```

Notes:

- Reader: SAME for the sentence on "a space". The first part of the sentence, on the theorem of Richter-Gebert, is a citation and has no Lean statement.
- The example is the space of the labelled pentagons modulo projective maps, with four vertices at the corners of a square. It is open and not empty in the plane, it is stably equivalent to a point, and different points of it are pentagons that are not projectively equivalent with the labels.
- The stable equivalence is stated for this normalized space, not for the full realization space of the pentagon.
- The definition of stable equivalence is Definition 3 in Richter-Gebert and Ziegler, with integer coefficients for the rational functions.

### Section 1, after Theorem 1.4: the least field of a pyramid

Printed text:

> By taking pyramids over these polytopes, we get the same in each dimension $d\ge4$, because a polytope and the pyramid over it have the same least field (Lemma 2.1 (c)), and the pyramid is again projectively unique (Lemma 2.1 (a)).

Status: proved. Lean: `UniquePolytopes.PyramidField.pyramid_leastField` (file `Remarks/PyramidField.lean`).

Formal text:

```lean
theorem pyramid_leastField {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {w : Option V → Fin (d + 1) → ℝ}
    (hw : PL.U1.IsPyramidOver v w) (K : Subfield ℝ) :
    (∀ L : Subfield ℝ, HasRealizationOver w L ↔ K ≤ L) ↔ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L
```

Differences and notes:

- Reader: STRONGER than "a polytope and the pyramid over it have the same least field": every polytope with finitely many vertices, projectively unique or not, in every dimension. The statement does not say that a least field exists; for a projectively unique polytope this is Proposition 11.3.
- The conclusion for each dimension $d\ge4$ is not a Lean statement of its own. It follows from Theorem 1.4, this theorem and `lem_pyramid_pu`, used $d-4$ times. The repository of the paper [CU], https://github.com/latitude441/counting-polytopes-lean, has this conclusion as a theorem: `CountingPolytopes.FieldTypes.types_with_field` says for each $d\ge4$ and each real number field $K$ that for all large $N$ at least $N^{(4-\varepsilon)N}$ types of projectively unique $d$-polytopes with $N$ vertices have the least field $K$. With `least_field` of this repository the least fields in each dimension $d\ge4$ are exactly the real number fields.

### Section 1, after Theorem 1.5: the equation $x^2+y^2=0$

Printed text:

> The simplest model of such a failure is the equation $x^2+y^2=0$. It is one equation for two unknowns, and $0$ is an isolated real solution, but over $\mathbb{C}$ the solutions are two lines through $0$.

Status: proved. Lean: `UniquePolytopes.Model.sum_of_squares` (file `Remarks/SumOfTwoSquares.lean`).

Formal text:

```lean
theorem sum_of_squares : {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 0} = {0} ∧
    ∃ L L' : Submodule ℂ (ℂ × ℂ), Module.finrank ℂ L = 1 ∧ Module.finrank ℂ L' = 1 ∧ L ≠ L' ∧ {q : ℂ × ℂ | q.1 ^ 2 + q.2 ^ 2 = 0} = (L : Set (ℂ × ℂ)) ∪ L'
```

Notes:

- Reader: SAME. The set of the real solutions is `{0}`. The set of the complex solutions is the union of two different lines through 0.

### Section 1, after Theorem 1.5: the linearized equations

Printed text:

> This limits how one can prove that a polytope is projectively unique: the normalized complex solutions near it can still have positive dimension. The linearized equations always have solutions that come from projective maps and from the factors of the vectors and forms. These solutions are called trivial. If the normalized complex solutions near $P$ have positive dimension, then the linearized equations have other solutions too.

Status: proved. Lean: `UniquePolytopes.Tangent.flex_of_positive_dimension` (file `Remarks/TangentFlex.lean`).

Formal text:

```lean
variable {ι : Type} {d : ℕ}
def xv (v : ι → Fin d → ℝ) (i : ι) : Fin (d + 1) → ℝ := Fin.cons 1 (v i)
def av {v : ι → Fin d → ℝ} (b : Fct v → ℝ) (a : Fct v → Fin d → ℝ) (F : Fct v) : Fin (d + 1) → ℝ := Fin.cons (b F) (a F)
def IsFlex (v : ι → Fin d → ℝ) (b : Fct v → ℝ) (a : Fct v → Fin d → ℝ) (ξ : ι → Fin (d + 1) → ℝ) (η : Fct v → Fin (d + 1) → ℝ) : Prop :=
  ∀ F i, i ∈ F.1 → η F ⬝ᵥ xv v i + av b a F ⬝ᵥ ξ i = 0
def IsTrivialFlex (v : ι → Fin d → ℝ) (b : Fct v → ℝ) (a : Fct v → Fin d → ℝ) (ξ : ι → Fin (d + 1) → ℝ) (η : Fct v → Fin (d + 1) → ℝ) : Prop :=
  ∃ (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (s : ι → ℝ) (t : Fct v → ℝ), (∀ i, ξ i = A *ᵥ xv v i + s i • xv v i) ∧ ∀ F, η F = -(av b a F ᵥ* A) + t F • av b a F
variable {v : ι → Fin d → ℝ} {b : Fct v → ℝ} {a : Fct v → Fin d → ℝ} {B : Fin (d + 1) → ι} {T : SimpleGraph (ι ⊕ Fct v)}
theorem flex_of_positive_dimension [Fintype ι] (hf : FacetForms v b a) (hN : IsNorm v B T)
    (h : 1 ≤ LocDim (Ideal.span (Set.range (sys v b a B T))) (toC (base v b a))) :
    ∃ ξ η, IsFlex v b a ξ η ∧ ¬ IsTrivialFlex v b a ξ η
```

Notes:

- Reader: STRONGER. It holds in every dimension, for each choice of the `d+1` fixed vertices and of the spanning tree, and it does not need a polytope or projective uniqueness.
- "Positive dimension" is `1 ≤ LocDim` for the normalized system of Section 12. The theorem says nothing if there is no such tree; this happens for pyramids, which the paper excludes.
- The theorem gives one solution that is not trivial. The bound in a later sentence of the text is Proposition 12.10.

### Section 1, after Theorem 1.1: the real solutions near $P$

Printed text:

> If $P$ is a projectively unique $4$-polytope that is not a pyramid, then $P$ is an isolated real solution of its normalized equations (Proposition 12.8 (a)).

Status: proved. Lean: `UniquePolytopes.Text.near_real_solutions` (file `Remarks/NearSolutions.lean`).

Formal text:

```lean
theorem near_real_solutions [Fintype ι] (hv : IsPolytope v) (hu : ProjectivelyUnique v) (hf : FacetForms v b a) :
    ∃ U : Set (Vars v → ℝ), IsOpen U ∧ base v b a ∈ U ∧ ∀ z ∈ U, (∀ F i, i ∈ F.1 → forms z F (vecs z i) = 0) →
      ∃ (g : Eh d ≃ₗ[ℝ] Eh d) (c : ι → ℝ) (e : Fct v → ℝ), (∀ i, 0 < c i ∧ vecs z i = c i • g (1, v i)) ∧
        ∀ F, 0 < e F ∧ ∀ y, forms z F (g y) = e F * forms (base v b a) F y
```

Notes:

- The sentence itself is Proposition 12.8 (a); its Lean theorem is `UniquePolytopes.prop_cxdim_real`. The theorem of this entry is the same fact before the normalization: near $P$, each real solution of the incidence equations is an image of $P$ under a projective map. An earlier version of the paper printed it in this form.
- Reader, for that form: STRONGER. Every dimension `d`, pyramids included; the factors of the vectors and of the forms are positive.
- `U` is the neighbourhood of `P`. The system is all incidence equations, without a normalization.

### Section 1, the idea: the facets of the free sum

Printed text:

> Let $A$ and $B$ be two $n$-gons in complementary planes of $\mathbb R^4$ that have an interior point $o$ in common. The facets of the *free sum* $\operatorname{conv}(A\cup B)$ are the $n^2$ tetrahedra $\operatorname{conv}(e\cup e')$, where $e$ is a side of $A$ and $e'$ is a side of $B$. We arrange them in a square grid that closes up in both directions, with a column for each side of $A$ and a row for each side of $B$. Two facets share a ridge if and only if they are neighbours in the grid.

Status: proved. Lean: `UniquePolytopes.Text.free_sum_facets_general`, `UniquePolytopes.Text.free_sum_facets` (files `Remarks/FreeSum.lean`, `Remarks/RegularPolygon.lean`).

Formal text:

```lean
structure IsGon {d n : ℕ} (A : ZMod n → Fin d → ℝ) : Prop where
  three : 3 ≤ n
  plane : finrank ℝ (vectorSpan ℝ (Set.range A)) = 2
  side : ∀ t : ZMod n, ∃ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, ∀ i, 0 ≤ f (A i) ∧ (f (A i) = 0 ↔ i = t - 1 ∨ i = t)
```

Formal text:

```lean
def cellOf {n m : ℕ} (t : ZMod n) (r : ZMod m) : Set (ZMod n ⊕ ZMod m) := {.inl (t - 1), .inl t, .inr (r - 1), .inr r}
```

Formal text:

```lean
theorem free_sum_facets_general {n m : ℕ} {A : ZMod n → Fin 4 → ℝ} {B : ZMod m → Fin 4 → ℝ} (hA : IsGon A) (hB : IsGon B)
    (hc : IsCompl (vectorSpan ℝ (Set.range A)) (vectorSpan ℝ (Set.range B))) {o : Fin 4 → ℝ}
    (oA : o ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range A))) (oB : o ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range B))) :
    PU6.IsPolytope (Sum.elim A B) ∧
    (∀ Z : Set (ZMod n ⊕ ZMod m), PT4Fin.IsFacet (Sum.elim A B) Z ↔ ∃ t r, Z = cellOf t r) ∧
    Function.Injective (fun c : ZMod n × ZMod m => cellOf c.1 c.2) ∧
    (∀ (t : ZMod n) (r : ZMod m), AffineIndependent ℝ ![A (t - 1), A t, B (r - 1), B r]) ∧
    ∀ c c' : ZMod n × ZMod m, c ≠ c' → ((cellOf c.1 c.2 ∩ cellOf c'.1 c'.2).ncard = 3 ↔
      (c.1 = c'.1 ∧ (c'.2 = c.2 + 1 ∨ c.2 = c'.2 + 1)) ∨ (c.2 = c'.2 ∧ (c'.1 = c.1 + 1 ∨ c.1 = c'.1 + 1)))
```

Notes:

- Reader: `free_sum_facets_general` STRONGER. It is about an `n`-gon and an `m`-gon for all `n, m ≥ 3`; the printed case is `n = m`.
- The grid: the column `t` is the side of `A` with the ends `t - 1` and `t`, and the row `r` is the side of `B` with the ends `r - 1` and `r`. Two different facets have three common vertices if and only if their cells are neighbours, with the indices modulo `n` and modulo `m`.
- `free_sum_facets` (file `Remarks/RegularPolygon.lean`) is the case of two regular `n`-gons, `n ≥ 7`, with a common centre. Reader: WEAKER than the printed text, for this reason.

### Section 1, the idea: one recurrence for the regular polygon and the parabola

Printed text:

> The regular polygon and the parabola are two cases of one recurrence. In both cases there are vectors $e_i$, the steps from one point to the next, and the dominoes make the chord $e_{i-1}+e_i+e_{i+1}$ parallel to $e_i$. So $e_{i-1}+e_{i+1}$ is a multiple of $e_i$. The crosses make the longer chord $e_{i-2}+e_{i-1}+e_i+e_{i+1}$ parallel to $e_{i-1}+e_i$. Since $e_{i-1}$ and $e_i$ are independent, this shows that the factor is the same for all $i$, so $e_{i-1}+e_{i+1}=\kappa e_i$ with one number $\kappa$.
>
> In the first case the $e_i$ are the edge vectors of the polar polygon, and in the second case they are the differences of the points for consecutive integers $x$. The regular polygon closes up after $n$ steps and is convex, and this forces $\kappa=2\cos(2\pi/n)$. On the parabola there is only an open chain of points, and further caps force $\kappa=2$.

Status: proved. Lean: `UniquePolytopes.Recurrence.parallels_give_recurrence`, `UniquePolytopes.Recurrence.closed_recurrence`, `UniquePolytopes.Recurrence.chain_recurrence` (file `Remarks/RealizationRecurrence.lean`), `UniquePolytopes.Conics.recurrence_parabola_polygon` (file `Remarks/ConicRecurrence.lean`), `UniquePolytopes.KappaForced.closed_polygon`, `UniquePolytopes.KappaForced.caps_force_two` (file `Remarks/KappaForced.lean`), and `PT4.PapForm.prop_8_2_a` (file `Library/GridForms/Reduction.lean`).

Formal text:

```lean
def Recurrence (κ : ℝ) (N : ℕ) (α : ℕ → ℝ × ℝ) : Prop :=
  ∀ i, i + 3 ≤ N → (α (i + 1) - α i) + (α (i + 3) - α (i + 2)) = κ • (α (i + 2) - α (i + 1))
theorem recurrence_parabola_polygon (N : ℕ) :
    Recurrence 2 N (fun k => ((k : ℝ), (k : ℝ) ^ 2)) ∧
    ∀ n : ℕ, Recurrence (2 * Real.cos (2 * Real.pi / n)) N (fun t => (Real.cos (t * (2 * Real.pi / n)), Real.sin (t * (2 * Real.pi / n))))

def crs (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1
def side (p q r : ℝ × ℝ) : ℝ := crs (q - p) (r - p)
theorem closed_polygon {n : ℕ} (hn : 3 ≤ n) (α : ZMod n → ℝ × ℝ)
    (conv : ∀ i t t', t ≠ i → t ≠ i + 1 → t' ≠ i → t' ≠ i + 1 → 0 < side (α i) (α (i + 1)) (α t) * side (α i) (α (i + 1)) (α t'))
    {κ : ℝ} (rec : ∀ i, (α i - α (i - 1)) + (α (i + 2) - α (i + 1)) = κ • (α (i + 1) - α i)) : κ = 2 * Real.cos (2 * Real.pi / n)

theorem caps_force_two (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {μ : Type} (q : μ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ μ) (hσ : PU6.IsCombIso p q σ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))) (C : Centre8 x z (Xq q σ) ψ o α β)
    {N M : ℤ} (hcol : ∀ k : ℤ, 0 ≤ k → k ≤ N → ∃ t, t < n ∧ x t = k) (hrow : ∀ k : ℤ, 0 ≤ k → k ≤ M → ∃ r, r < m ∧ z r = k)
    (hD : ∀ i : ℤ, 1 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fD i j) (cD i j))
    (hX : ∀ i : ℤ, 2 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fX i j) (cX i j))
    (hD' : ∀ j : ℤ, 1 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fD' i j) (cD' i j))
    (hX' : ∀ j : ℤ, 2 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fX' i j) (cX' i j))
    {c d c' e e' : ℤ} (hc4 : 4 ≤ c ∧ c ≤ N - 4) (hd4 : 4 ≤ d ∧ d ≤ N - 4) (hc8 : 8 ≤ c' ∧ c' ≤ M - 8) (he8 : 8 ≤ e ∧ e ≤ N - 8) (he4 : 4 ≤ e' ∧ e' ≤ M - 4)
    (hL1 : HasCap n m x z CC (fL1 c c') (cL1 c c')) (hL2 : HasCap n m x z CC (fL2 d c') (cL2 d c')) (hL3 : HasCap n m x z CC (fL3 e e') (cL3 e e')) :
    (∀ A : ℤ → Dual ℝ (V8 (Xq q σ)), (∀ (k : ℤ) (t : ZMod n), 0 ≤ k → k ≤ N → x t.val = k → A k = α t) → ∀ κ : ℝ,
      (∀ i : ℤ, 1 ≤ i → i ≤ N - 2 → (A i - A (i - 1)) + (A (i + 2) - A (i + 1)) = κ • (A (i + 1) - A i)) ↔ κ = 2) ∧
    ∀ B : ℤ → Dual ℝ (U8 (Xq q σ)), (∀ (k : ℤ) (r : ZMod m), 0 ≤ k → k ≤ M → z r.val = k → B k = β r) → ∀ κ : ℝ,
      (∀ i : ℤ, 1 ≤ i → i ≤ M - 2 → (B i - B (i - 1)) + (B (i + 2) - B (i + 1)) = κ • (B (i + 1) - B i)) ↔ κ = 2
```

Formal text:

```lean
theorem parallels_give_recurrence {N : ℤ} (α : ℤ → E) (h1 : ∀ i, 1 ≤ i → i ≤ N - 2 → line[ℝ, α (i - 1), α (i + 2)] ∥ line[ℝ, α i, α (i + 1)])
    (h2 : ∀ i, 2 ≤ i → i ≤ N - 2 → line[ℝ, α (i - 2), α (i + 2)] ∥ line[ℝ, α (i - 1), α (i + 1)])
    (ind : ∀ i, 1 ≤ i → i ≤ N - 1 → LinearIndependent ℝ ![α i - α (i - 1), α (i + 1) - α i]) :
    ∃ κ : ℝ, ∀ i, 1 ≤ i → i ≤ N - 2 → (α i - α (i - 1)) + (α (i + 2) - α (i + 1)) = κ • (α (i + 1) - α i)
```

Formal text:

```lean
theorem closed_recurrence (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ' : Type} (q : κ' → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : PT4.Lnk.Vx n S ≃ κ') (hσ : PU6.IsCombIso (P S) q σ) :
    (∃ (ψ : Cl n → Dual ℝ R5) (o : R5) (α : ZMod n → Dual ℝ (VV (S := S) fun b => (1, q (σ b)))) (β : ZMod n → Dual ℝ (UU (S := S) fun b => (1, q (σ b)))),
      CellForms S (fun b => (1, q (σ b))) ψ ∧ Centre42 S (fun b => (1, q (σ b))) ψ o α β) ∧
    ∀ (ψ : Cl n → Dual ℝ R5) (o : R5) (α : ZMod n → Dual ℝ (VV (S := S) fun b => (1, q (σ b)))) (β : ZMod n → Dual ℝ (UU (S := S) fun b => (1, q (σ b)))),
      CellForms S (fun b => (1, q (σ b))) ψ → Centre42 S (fun b => (1, q (σ b))) ψ o α β → ∀ κ : ℝ,
        ((∀ i, (α i - α (i - 1)) + (α (i + 2) - α (i + 1)) = κ • (α (i + 1) - α i)) ↔ κ = 2 * Real.cos (2 * Real.pi / n)) ∧
        ((∀ i, (β i - β (i - 1)) + (β (i + 2) - β (i + 1)) = κ • (β (i + 1) - β i)) ↔ κ = 2 * Real.cos (2 * Real.pi / n))
```

Formal text:

```lean
theorem chain_recurrence (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {μ : Type} (q : μ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ μ) (hσ : PU6.IsCombIso p q σ)
    {N M : ℤ} (hcol : ∀ k : ℤ, 0 ≤ k → k ≤ N → ∃ t, t < n ∧ x t = k) (hrow : ∀ k : ℤ, 0 ≤ k → k ≤ M → ∃ r, r < m ∧ z r = k)
    (hD : ∀ i : ℤ, 1 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fD i j) (cD i j))
    (hX : ∀ i : ℤ, 2 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fX i j) (cX i j))
    (hD' : ∀ j : ℤ, 1 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fD' i j) (cD' i j))
    (hX' : ∀ j : ℤ, 2 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fX' i j) (cX' i j))
    {c d c' e e' : ℤ} (hc4 : 4 ≤ c ∧ c ≤ N - 4) (hd4 : 4 ≤ d ∧ d ≤ N - 4) (hc8 : 8 ≤ c' ∧ c' ≤ M - 8) (he8 : 8 ≤ e ∧ e ≤ N - 8) (he4 : 4 ≤ e' ∧ e' ≤ M - 4)
    (hL1 : HasCap n m x z CC (fL1 c c') (cL1 c c')) (hL2 : HasCap n m x z CC (fL2 d c') (cL2 d c')) (hL3 : HasCap n m x z CC (fL3 e e') (cL3 e e')) :
    (∃ (ψ : ZMod n → ZMod m → Dual ℝ E5) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))), CellForms8 x z (Xq q σ) ψ ∧ Centre8 x z (Xq q σ) ψ o α β) ∧
    ∀ (ψ : ZMod n → ZMod m → Dual ℝ E5) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))), CellForms8 x z (Xq q σ) ψ → Centre8 x z (Xq q σ) ψ o α β →
      (∀ A : ℤ → Dual ℝ (V8 (Xq q σ)), (∀ (k : ℤ) (t : ZMod n), 0 ≤ k → k ≤ N → x t.val = k → A k = α t) → ∀ κ : ℝ,
        (∀ i : ℤ, 1 ≤ i → i ≤ N - 2 → (A i - A (i - 1)) + (A (i + 2) - A (i + 1)) = κ • (A (i + 1) - A i)) ↔ κ = 2) ∧
      ∀ B : ℤ → Dual ℝ (U8 (Xq q σ)), (∀ (k : ℤ) (r : ZMod m), 0 ≤ k → k ≤ M → z r.val = k → B k = β r) → ∀ κ : ℝ,
        (∀ i : ℤ, 1 ≤ i → i ≤ M - 2 → (B i - B (i - 1)) + (B (i + 2) - B (i + 1)) = κ • (B (i + 1) - B i)) ↔ κ = 2
```

Notes:

- Reader: `recurrence_parabola_polygon` WEAKER. The theorem has the recurrence and both values of `κ` for the two model sequences.
- Reader: `closed_polygon` SAME, for "the polygon closes up after `n` steps, and this forces `κ = 2cos(2π/n)`". It is for each `n ≥ 3` and each strictly convex `n`-gon with the recurrence. Convexity is the printed context (the polar polygon); without it the statement is false, because of the regular star polygons. The recurrence is a hypothesis, as in the sentence. Note of 30 December 2026: the reader saw an earlier wording of the sentence. The present one says that the polygon "closes up after $n$ steps and is convex", so it names the condition itself.
- Reader: `caps_force_two` WEAKER by itself, for "further caps force `κ = 2`". Missing part: that the facet forms `ψ`, the common point `o` and the points `α`, `β` exist for each polytope `Q` of the type; they are hypotheses. The library theorem `prop_8_2_a`, a part of Proposition 8.2, says that they exist for each such `Q`. The two theorems together give the printed clause. All caps, rims and ranges are those of Proposition 9.1.
- `caps_force_two` is derived from Proposition 9.1 (`prop_integer`), not from the equation `κ² = κ + 2` of the printed proof. It says that the recurrence holds with the number `κ` if and only if `κ = 2`, for the columns and for the rows.
- The step from the two families of parallel chords to the recurrence with one number `κ`: `parallels_give_recurrence` is this step for any points with the two families of parallel chords and with independent consecutive edge vectors. `closed_recurrence` is the closed polygon for each polytope `Q` with the face lattice of `P_{n,T}`: the polar points exist, and for all such points the recurrence holds with `κ` if and only if `κ = 2cos(2π/n)`. Its proof uses Lemma 5.2. `chain_recurrence` is the open chain for each `Q`: the data of Proposition 8.2 exist, and the recurrence holds with `κ` if and only if `κ = 2`.
- Reader: `parallels_give_recurrence` SAME; the independence of consecutive edge vectors is a hypothesis, which the paper has from convexity. `closed_recurrence` SAME, for the closed polygon. `chain_recurrence` SAME, for the open chain; that the polytopes of the paper meet its hypotheses on the caps is not a part of it.

### Section 1, the idea, and Section 13, Question 5: the conics

Printed text:

> In general, if two consecutive edge vectors are independent, the points of such a sequence lie on an ellipse if $|\kappa|<2$, on a parabola if $\kappa=2$, and on a hyperbola if $\kappa>2$ [...].

Status: proved. Lean: `UniquePolytopes.Conics.recurrence_conic` (file `Remarks/ConicRecurrence.lean`).

Formal text:

```lean
def IsEllipse (C : Set (ℝ × ℝ)) : Prop := ∃ γ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), C = γ '' {q | q.1 ^ 2 + q.2 ^ 2 = 1}
def IsParabola (C : Set (ℝ × ℝ)) : Prop := ∃ γ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), C = γ '' {q | q.2 = q.1 ^ 2}
def IsHyperbola (C : Set (ℝ × ℝ)) : Prop := ∃ γ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), C = γ '' {q | q.1 * q.2 = 1}
def tri (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
theorem recurrence_conic (κ : ℝ) (N : ℕ) (α : ℕ → ℝ × ℝ) (h : Recurrence κ N α)
    (ind : LinearIndependent ℝ ![α 1 - α 0, α 2 - α 1]) :
    (|κ| < 2 → ∃ C, IsEllipse C ∧ ∀ i ≤ N, α i ∈ C) ∧
    (κ = 2 → ∃ C, IsParabola C ∧ ∀ i ≤ N, α i ∈ C) ∧
    (2 < κ → ∃ C, IsHyperbola C ∧ ∀ i ≤ N, α i ∈ C)
```

Notes:

- Reader: SAME. `Recurrence` is in the entry before this one.
- The sequence is a finite chain of points whose first two edges are independent. This is the printed condition: by the recurrence the determinant of two consecutive edges is the same number along the chain. As in the paper, there is no statement for `κ ≤ -2`.
- Question 5 of Section 13 begins with a similar sentence. The question itself is open.

### Section 2: the labelled form

Printed text:

> This is the labelled form of the definition, as in [Adiprasito and Ziegler, Definition 2.0.1 and Section 5.1]. It implies the form without labels: any two polytopes of the type of $P$ are projectively equivalent.

Status: proved. Lean: `UniquePolytopes.Text.labelled_implies_unlabelled` (file `Remarks/LabelledForm.lean`).

Formal text:

```lean
theorem labelled_implies_unlabelled {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} (hu : ProjectivelyUnique v) {κ μ : Type} [Fintype κ] [Fintype μ]
    {w : κ → Fin d → ℝ} {u : μ → Fin d → ℝ} (hw : IsPolytope w) (hu' : IsPolytope u) (h : CombEquiv v w) (h' : CombEquiv v u) : ProjEquiv w u
```

Notes:

- Reader: SAME.

### Section 2: the form of a facet

Printed text:

> The *form of a facet* is the linear form that is $0$ on the facet and positive at all other vertices. It is unique up to a positive factor.

Status: proved. Lean: `UniquePolytopes.PrintedDefinitions.facetForms_unique` (file `Remarks/Definitions.lean`).

Formal text:

```lean
theorem facetForms_unique {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : IsPolytope v) {b b' : Facet v → ℝ} {a a' : Facet v → Fin d → ℝ}
    (h : AreFacetForms v b a) (h' : AreFacetForms v b' a') : ∃ k : Facet v → ℝ, (∀ F, 0 < k F) ∧ (∀ F, b' F = k F * b F) ∧ ∀ F, a' F = k F • a F
```

Notes:

- Reader: STRONGER. Every dimension `d`.
- `AreFacetForms v b a` says that, for each facet, the affine function with the numbers `b F` and `a F` is 0 on the facet and positive at all other vertices.

### Section 2: (F1), (F2)

Printed text:

> (F1) Three different vertices of a polytope are linearly independent, because no line contains three vertices. (F2) Let $\psi,\psi'$ be the forms of two different facets, and let $x,y,z$ be three different vertices on both facets. Then $\ker\psi\cap\ker\psi'=\langle x,y,z\rangle$, because both sides have dimension $3$. So $\langle x,y,z\rangle$ contains every common vertex of the two facets.

Status: proved. Lean: `UniquePolytopes.Text.fact_F1`, `UniquePolytopes.Text.fact_F2` (file `Remarks/ThreeFacts.lean`).

Formal text:

```lean
def IsFormOf (v : ι → Fin d → ℝ) (F : Fct v) (ψ : Dual ℝ (Eh d)) : Prop := ∀ i, (i ∈ F.1 → ψ (1, v i) = 0) ∧ (i ∉ F.1 → 0 < ψ (1, v i))
```

Formal text:

```lean
theorem fact_F1 (hv : IsPolytope v) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    LinearIndependent ℝ ![((1, v i) : Eh d), (1, v j), (1, v k)]
```

Formal text:

```lean
theorem fact_F2 {v : ι → Fin 4 → ℝ} (hv : IsPolytope v) {F G : Fct v} (hFG : F ≠ G) {ψ ψ' : Dual ℝ (Eh 4)} (h : IsFormOf v F ψ) (h' : IsFormOf v G ψ') {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : i ∈ F.1 ∧ i ∈ G.1) (hj : j ∈ F.1 ∧ j ∈ G.1) (hk : k ∈ F.1 ∧ k ∈ G.1) :
    LinearMap.ker ψ ⊓ LinearMap.ker ψ' = Submodule.span ℝ {((1, v i) : Eh 4), (1, v j), (1, v k)} ∧
      ∀ l, l ∈ F.1 → l ∈ G.1 → ((1, v l) : Eh 4) ∈ Submodule.span ℝ {((1, v i) : Eh 4), (1, v j), (1, v k)}
```

Notes:

- Reader: `fact_F1` STRONGER (every dimension `d`); `fact_F2` SAME. That the span in (F2) has dimension 3 follows with (F1).
- The file has also `fact_F3`, on the forms of three different facets. The paper does not print this statement.

### Section 3: the points $v_t$

Printed text:

> The points $v_t$ are the vertices of the regular $n$-gon $\{y:a_t\cdot y\le1\text{ for all }t\}$, and its side on the line $a_t\cdot y=1$ is $[v_{t-1},v_t]$.

Status: proved. Lean: `UniquePolytopes.Text.regular_polygon` (file `Remarks/RegularPolygon.lean`).

Formal text:

```lean
def polygon (n : ℕ) : Set (Fin 2 → ℝ) := {y | ∀ t : ZMod n, a t ⬝ᵥ y ≤ 1}
```

Formal text:

```lean
theorem regular_polygon [NeZero n] (hn : 7 ≤ n) :
    convexHull ℝ (Set.range (v : ZMod n → Fin 2 → ℝ)) = polygon n ∧ (polygon n).extremePoints ℝ = Set.range (v : ZMod n → Fin 2 → ℝ) ∧
    (∀ t : ZMod n, {y ∈ polygon n | a t ⬝ᵥ y = 1} = segment ℝ (v (t - 1)) (v t)) ∧ Function.Injective (v : ZMod n → Fin 2 → ℝ) ∧
    ∀ t : ZMod n, v t = (1 / Real.cos (Real.pi / n)) • ![Real.cos (2 * Real.pi * t.val / n + Real.pi / n), Real.sin (2 * Real.pi * t.val / n + Real.pi / n)]
```

Notes:

- Reader: STRONGER. All printed parts, for `n ≥ 7` in place of `n ≥ 42` prime to 5.

### Table 3.2, third column

What the paper has there, in words (not a quotation): Table 3.2, "The caps of $P_{n,T}$": for each cap, the residue of the place, then the residues of the cells in the holes. $X(i,j)$: $0$; $-5,-1,0,1,5$. $X'(i,j)$: $8$; $3,7,8,9,13$. $D(i,j)$: $19$ and $22$; $19,20$ and $22,23$. $D'(i,j)$: $16$ and $31$; $11,16$ and $26,31$. $O(i,j)$ with $(i,j)\in T$: odd, from $37$ to $n-11$; the same.

Status: proved. Lean: `UniquePolytopes.Text.table_3_2` (file `Remarks/CapTables.lean`).

Formal text:

```lean
def residue (s : Cl n) : ZMod n := s.1 - 5 * s.2
```

Formal text:

```lean
def holeResidues (w : Fin 4 → ℝ) : Set (ZMod n) := residue '' {s : Cl n | phi s w < 0}
```

Formal text:

```lean
theorem table_3_2 (hn : 42 ≤ n) (h5 : n.Coprime 5) (i j : ZMod n) :
    (residue (i, j) = 0 → holeResidues (capPt .X (i, j)) = ({-5, -1, 0, 1, 5} : Set (ZMod n))) ∧
    (residue (i, j) = 8 → holeResidues (capPt .X' (i, j)) = ({3, 7, 8, 9, 13} : Set (ZMod n))) ∧
    (residue (i, j) = 19 → holeResidues (capPt .D (i, j)) = ({19, 20} : Set (ZMod n))) ∧
    (residue (i, j) = 22 → holeResidues (capPt .D (i, j)) = ({22, 23} : Set (ZMod n))) ∧
    (residue (i, j) = 16 → holeResidues (capPt .D' (i, j)) = ({11, 16} : Set (ZMod n))) ∧
    (residue (i, j) = 31 → holeResidues (capPt .D' (i, j)) = ({26, 31} : Set (ZMod n))) ∧
    holeResidues (capPt .O (i, j)) = {residue (i, j)}
```

Notes:

- Reader: SAME. The row for `O` holds for every residue.

### Section 3: (P1)

Printed text:

> (P1) Each cell in the rim of a cap in $\mathcal C$ is open. By Lemma 3.1 it is adjacent to a cell in the hole of this cap and does not lie in this hole. So Lemma 3.2 applies.

Status: proved. Lean: `UniquePolytopes.Text.rim_open` (file `Remarks/OpenCells.lean`).

Formal text:

```lean
variable {n : ℕ} {S : Finset (Cl n)}
theorem rim_open (hn : 42 ≤ n) (hS : Allowed S) {w : Fin 4 → ℝ} (hw : w ∈ CapSet S) {s : Cl n} (h : phi s w = 0) : Open S s
```

Notes:

- Reader: STRONGER. It does not need that `n` is prime to 5.
- The notation is that of the next entry.

### Section 3: (P2), (P3), (P4)

Printed text:

> (P2) Each column and each row has at least three open cells. By Lemma 3.2, every run of consecutive cells of a column that are not open lies in one hole, and so it has at most three cells. Hence at least $n/4$ cells of the column are open. The rows are similar.
>
> (P3) For each $i$ there are caps $D(i,\cdot)$ and $X(i,\cdot)$ in $\mathcal C$. For each $j$ there is an $i$ such that $D(i,j)$ and $D(i+3,j)$ are in $\mathcal C$. The same holds for $D',X'$ with the coordinates exchanged. Indeed, each residue occurs in every row, and it occurs in every column because $5$ is invertible modulo $n$. The residues of the two dominoes in one row satisfy $22=19+3$, and those of the two dominoes in one column satisfy $16=31-5\cdot3$.
>
> (P4) For each $i$ there is a row in which the cells of the columns $i$ and $i+1$ are both open. The same holds with rows and columns exchanged.

Status: proved. Lean: `UniquePolytopes.Text.open_in_four`, `UniquePolytopes.Text.fact_P2`, `UniquePolytopes.Text.fact_P3`, `UniquePolytopes.Text.fact_P4` (file `Remarks/OpenCells.lean`).

Formal text:

```lean
variable {n : ℕ} {S : Finset (Cl n)}
theorem open_in_four (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) (t r : ZMod n) :
    (Open S (t, r) ∨ Open S (t, r + 1) ∨ Open S (t, r + 2) ∨ Open S (t, r + 3)) ∧
    (Open S (t, r) ∨ Open S (t + 1, r) ∨ Open S (t + 2, r) ∨ Open S (t + 3, r))
theorem fact_P2 (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) :
    (∀ t : ZMod n, 3 ≤ {r | Open S (t, r)}.ncard ∧ n ≤ 4 * {r | Open S (t, r)}.ncard) ∧
    ∀ r : ZMod n, 3 ≤ {t | Open S (t, r)}.ncard ∧ n ≤ 4 * {t | Open S (t, r)}.ncard
theorem fact_P3 (h5 : n.Coprime 5) (S : Finset (Cl n)) :
    ((∀ i : ZMod n, (∃ j, capPt .D (i, j) ∈ CapSet S) ∧ ∃ j, capPt .X (i, j) ∈ CapSet S) ∧
      ∀ j : ZMod n, ∃ i, capPt .D (i, j) ∈ CapSet S ∧ capPt .D (i + 3, j) ∈ CapSet S) ∧
    (∀ j : ZMod n, (∃ i, capPt .D' (i, j) ∈ CapSet S) ∧ ∃ i, capPt .X' (i, j) ∈ CapSet S) ∧
      ∀ i : ZMod n, ∃ j, capPt .D' (i, j) ∈ CapSet S ∧ capPt .D' (i, j + 3) ∈ CapSet S
theorem fact_P4 (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) :
    (∀ i : ZMod n, ∃ r, Open S (i, r) ∧ Open S (i + 1, r)) ∧ ∀ j : ZMod n, ∃ t, Open S (t, j) ∧ Open S (t, j + 1)
```

Notes:

- Reader: `fact_P2` SAME. The printed reason, that a run of cells that are not open lies in one hole, is in the hand proof and is not a clause. `open_in_four` SAME, for "at most three cells". `fact_P3` STRONGER: only n prime to 5 is needed. `fact_P4` SAME.
- `Allowed S` says that `S` is a set `T` of the text, `CapSet S` is the set `C` of the caps, `capPt k (i,j)` is the cap of the kind `k` at the place `(i,j)`, and `Open S s` says that no cap of `C` is negative at the cell `s`.
- (P1) has its own entry above.

### Section 5, the proof of Lemma 5.2: star polygons

Printed text:

> *Here convexity is needed*, since the points $a_{ht}$ of a star polygon satisfy all conditions of Lemma 5.1. By (5.1) all other points $\alpha_t$ lie on one side of the line $\alpha_0\alpha_1$. In a regular $n$-gon this holds only for two neighbouring vertices.

Status: proved. Lean: `UniquePolytopes.Star.star_parallel`, `UniquePolytopes.Star.star_not_convex` (file `Remarks/StarPolygon.lean`).

Formal text:

```lean
noncomputable def P (n : ℕ) (h t : ℤ) : ℝ × ℝ := (cos (2 * π * (h * t) / n), sin (2 * π * (h * t) / n))
def side (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
theorem star_parallel {n : ℕ} (hn : 5 ≤ n) {h : ℤ} (hh : IsCoprime h (n : ℤ)) (i : ℤ) :
    (P n h (i - 1) ≠ P n h (i + 2) ∧ P n h i ≠ P n h (i + 1) ∧ line[ℝ, P n h (i - 1), P n h (i + 2)] ∥ line[ℝ, P n h i, P n h (i + 1)]) ∧
    (P n h (i - 2) ≠ P n h (i + 2) ∧ P n h (i - 1) ≠ P n h (i + 1) ∧ line[ℝ, P n h (i - 2), P n h (i + 2)] ∥ line[ℝ, P n h (i - 1), P n h (i + 1)])
theorem star_not_convex {n : ℕ} {h : ℤ} (h2 : 2 ≤ h) (hn : h + 2 ≤ n) :
    side (P n h 0) (P n h 1) (P n 1 1) < 0 ∧ 0 < side (P n h 0) (P n h 1) (P n 1 (h + 1))
```

Notes:

- Reader: SAME for both theorems.
- `P n h t` is the point `a_{ht}`. `star_parallel` has all conditions of Lemma 5.1, for `n ≥ 5` and `h` prime to `n`.
- `star_not_convex`: for `2 ≤ h ≤ n-2` the vertices `a_1` and `a_{h+1}` are strictly on different sides of the line through `a_0` and `a_h`. A rotation gives the same for each other chord.

### Section 7: the first count

Printed text:

> In this section we count the polytopes $P_{n,T}$. This gives Theorem 1.2 with the exponent $1$ in place of $4$: *Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(1-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices, no two of them combinatorially equivalent.*

Status: proved. Lean: `UniquePolytopes.thm_count`.

Formal text:

```lean
theorem thm_count (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((1 - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ t t', t ≠ t' → ¬ CombEquiv (v t) (v t')
```

Differences and notes:

- Statement reader: `thm_count_short` SAME, for this statement, which is also that of `thm_count`.
- The proof of `thm_count` in `Library/` is not the printed one. It takes the polytopes of Remark 1.3 (b), whose exponent is larger.
- Second proof: `ShortProofs.Count.thm_count_short` in `ShortProofs/Count.lean`, with the same statement. It follows the printed proof, with the polytopes `P_{n,T}` and their pyramids. An explicit threshold takes the place of the term `o(1)`.

### Section 7: the four steps of the proof of Proposition 7.1

Printed text:

> *Step 1. If $w\ne v$ is a vertex such that no proper face of $P$ contains $v$ and $w$, then $v$ satisfies (7.1).* [...]
>
> *Step 2. If $P$ is projectively unique and $v$ satisfies (7.1), then $P^v$ is projectively unique.* [...] The faces of $P^v$ that contain $(x_v,1)$ correspond to the faces of $P$ [...]
>
> *Step 3. If $P$ is not a pyramid and $v$ satisfies (7.1), then the vertex $(x_v,1)$ of $P^v$ satisfies (7.1) too.* [...]
>
> *Step 4. No proper face of $P_{n,T}$ contains $v_0$ and $v_2$, and $P_{n,T}$ is not a pyramid.*

Status: proved. Lean: `UniquePolytopes.Strength.Split.rig_of_far`, `UniquePolytopes.Strength.Split.HPU_spl`, `UniquePolytopes.Strength.Split.link`, `UniquePolytopes.Strength.Split.Rig_spl`, `UniquePolytopes.Strength.Split.far`, `UniquePolytopes.Strength.Split.np` (files `Remarks/NonPyramids.lean`, `Remarks/NonPyramidCount.lean`), `UniquePolytopes.FaceCondition.hpu_iff` (file `Remarks/FaceCondition.lean`).

Formal text:

```lean
variable {ι E : Type} [AddCommGroup E] [Module ℝ E]
def spl [DecidableEq ι] (x : ι → E) (v : ι) : Option ι → E × ℝ
  | none => (x v, -1)
  | some i => (x i, if i = v then 1 else 0)
def Rig (x : ι → E) (v : ι) : Prop :=
  ∀ (φ : E →ₗ[ℝ] E) (r : ι → ℝ), (∃ c : ℝ, φ (x v) = c • x v) → (∀ u, u ≠ v → ∃ c : ℝ, φ (x u) = r u • x u + c • x v) →
    ∀ u u', u ≠ v → u' ≠ v → r u = r u'
def Np (x : ι → E) : Prop := ∀ i, Submodule.span ℝ (x '' {j | j ≠ i}) = ⊤
theorem rig_of_far {x : ι → E} (h : HPoly x) {v w : ι} (hw : w ≠ v)
    (far : ∀ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) → H (x v) = 0 → H (x w) = 0 → ∀ i, H (x i) = 0) : Rig x v
theorem HPU_spl [FiniteDimensional ℝ E] {x : ι → E} (hp : HPoly x) (h : HPU x) {v : ι} (hr : Rig x v) : HPU (spl x v)
theorem Rig_spl {x : ι → E} (h : HPoly x) (hn : Np x) {v : ι} (hr : Rig x v) : Rig (spl x v) (some v)
variable {n : ℕ} [NeZero n] {κ : Type}
theorem np (hn : 42 ≤ n) (z : κ → Cl n) : Np (vx z)
theorem far (hn : 42 ≤ n) (z : κ → Cl n) (H : Dual ℝ E5) (hH : ∀ a, 0 ≤ H (vx z a)) (h0 : H (vx z (.inl (.inl 0))) = 0)
    (h2 : H (vx z (.inl (.inl (2 : ℕ)))) = 0) (a) : H (vx z a) = 0
```

Formal text:

```lean
variable {ι κ E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
def HFace (x : ι → E) (Z : Set ι) : Prop := ∃ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) ∧ Z = {i | H (x i) = 0}
def nm [DecidableEq ι] (v u : ι) : Option ι := if u = v then none else some u
theorem link [DecidableEq ι] (x : ι → E) (v : ι) (Z : Set ι) : HFace x Z ↔ HFace (spl x v) (insert (some v) (nm v '' Z))
```

Formal text:

```lean
variable {ι : Type} {E E' : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
def FaceMap (x : ι → E) (x' : ι → E') : Prop :=
  ∀ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) → ∃ H' : Dual ℝ E', ∀ i, 0 ≤ H' (x' i) ∧ (H' (x' i) = 0 ↔ H (x i) = 0)
theorem same_faces [Fintype ι] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {x : ι → E} {x' : ι → E'} (hd : finrank ℝ E' = finrank ℝ E) (hs : Submodule.span ℝ (Set.range x) = ⊤)
    (pos : ∃ l : Dual ℝ E, ∀ i, 0 < l (x i)) (F : FaceMap x x') (Z : Set ι) :
    (∃ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) ∧ Z = {i | H (x i) = 0}) ↔ ∃ H' : Dual ℝ E', (∀ i, 0 ≤ H' (x' i)) ∧ Z = {i | H' (x' i) = 0}
```

Formal text:

```lean
theorem hpu_iff [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : IsPolytope v) : HPU (fun i => ((1, v i) : ℝ × (Fin d → ℝ))) ↔ ProjectivelyUnique v
```

Notes:

- Reader: `rig_of_far` (Step 1) STRONGER. `HPU_spl` (Step 2) SAME. `link` (Step 2, the faces of `P^v` that contain `(x_v,1)`) STRONGER; in these faces `(x_v,-1)` has the place of `v`. `Rig_spl` (Step 3) STRONGER. `far` and `np` (Step 4) STRONGER: `n` prime to 5 is not needed, and `T` is any family of places.
- `spl x v` is the family of the vectors of `P^v`: `none` is `(x_v,-1)`, and `some v` is `(x_v,1)`. `Rig x v` is the condition (7.1), and `Np x` says that the vectors without any one of them span the space. `vx z` is the family of the vectors of `P_{n,T}`, up to positive factors.
- `HPU x` ("projectively unique") asks only that each face of `P` goes to a face of the other family. For polytopes this is equal to the printed definition: `hpu_iff`, in every dimension. The reason is `same_faces`: if each face of a first family is a face of a second one of the same dimension, then the two have the same faces. The proof is by induction on the dimension and does not use flags.
- Reader: `hpu_iff` SAME as the printed definition of projective uniqueness, on its right side; the face condition and the equivalence are not printed. `same_faces` DIFFERENT: the paper does not print this statement; it supports `hpu_iff`, and no printed clause is credited to it.
- The steps alone do not give Proposition 7.1. Its theorems are in the entry on that proposition.

### Section 8, before Lemma 8.1: (8.2)

Printed text:

> A cap is rigid if its rim contains the four cells $\{x,x'\}\times\{z,z'\}$ with $x\ne x'$, $z\ne z'$, and one more cell that is not in the columns $x,x'$ or not in the rows $z,z'$. (8.2)

Status: proved. Lean: `PT4.PapForm.rigid_crit` (file `Library/GridForms/Grid.lean`).

Formal text:

```lean
variable (n m : ℕ) (x z : ℕ → ℝ) (CC : Set Ell)
def Rigid (w : Ell) : Prop := ∀ e : Fin 5 → ℝ, (∀ t r, t < n → r < m → w.F (x t) (z r) = 0 → fn e (x t) (z r) = 0) → ∃ k : ℝ, e = k • w.vec
theorem rigid_crit {n m : ℕ} {x z : ℕ → ℝ} {w : Ell} (hw : IsCap w) {t t' r r' a b : ℕ} (ht : t < n) (ht' : t' < n) (hr : r < m) (hr' : r' < m) (ha : a < n) (hb : b < m)
    (nx : x t ≠ x t') (nz : z r ≠ z r') (h1 : w.F (x t) (z r) = 0) (h2 : w.F (x t) (z r') = 0) (h3 : w.F (x t') (z r) = 0) (h4 : w.F (x t') (z r') = 0) (h5 : w.F (x a) (z b) = 0)
    (off : (x a ≠ x t ∧ x a ≠ x t') ∨ (z b ≠ z r ∧ z b ≠ z r')) : Rigid n m x z w
```

Notes:

- Reader: STRONGER. The numbers of the columns and of the rows need not be increasing, and there need not be five of them.

### Section 8, after Lemma 8.1

Printed text:

> If (G1) and (G2) hold and all caps in $\mathcal C$ are rigid, then we can take for $S$ the values at the open cells. Two caps with disjoint holes that are not empty are not proportional, since the factor would be positive and the holes would be equal. In this case we write $P(\mathcal C)$ for the polytope. Its type is determined by the columns, the rows and $\mathcal C$.

Status: proved. Lean: `UniquePolytopes.Text.grid_polytope`, `UniquePolytopes.Text.disjoint_holes_not_proportional`, `UniquePolytopes.Text.not_proportional` (files `Remarks/GridPolytope.lean`, `Remarks/DisjointHoles.lean`).

Formal text:

```lean
theorem grid_polytope (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (fin : CC.Finite)
    (hc : ∀ w ∈ CC, IsCap w) (g1 : G1 n m x z CC) (g2 : G2 n m x z CC) (rig : ∀ w ∈ CC, Rigid n m x z w) :
    (let S : Set (Dual ℝ (Fin 5 → ℝ)) := {ψ | ∃ t r, t < n ∧ r < m ∧ OpenC x z CC t r ∧ ψ = valueAt (x t) (z r)};
      S.Finite ∧ (∀ ψ ∈ S, ∀ y, 0 ≤ ψ (vec8 n m x z CC y)) ∧
        ∀ w ∈ CC, (⨅ ψ ∈ {ψ ∈ S | ψ w.vec = 0}, LinearMap.ker ψ) = Submodule.span ℝ {w.vec}) ∧
    (∃ p, IsModel n m x z CC p ∧ Function.Injective p ∧ Nat.card (Nm n m CC) = n + m + CC.ncard) ∧
    ∀ p q : Nm n m CC → Fin 4 → ℝ, IsModel n m x z CC p → IsModel n m x z CC q → PU6.IsProjIso p q (Equiv.refl _) ∧ PU6.IsCombIso p q (Equiv.refl _)
```

Formal text:

```lean
def holeOf (n m : ℕ) (x z : ℕ → ℝ) (w : Ell) : Set (ℕ × ℕ) := {c | c.1 < n ∧ c.2 < m ∧ w.F (x c.1) (z c.2) < 0}
```

Formal text:

```lean
theorem disjoint_holes_not_proportional {n m : ℕ} {x z : ℕ → ℝ} {w w' : Ell} (hw : IsCap w) (hw' : IsCap w') (h : (holeOf n m x z w).Nonempty)
    (h' : (holeOf n m x z w').Nonempty) (hd : Disjoint (holeOf n m x z w) (holeOf n m x z w')) :
    (¬ ∃ k : ℝ, ∀ a b : ℝ, w'.F a b = k * w.F a b) ∧ ¬ ∃ k : ℝ, ∀ a b : ℝ, w.F a b = k * w'.F a b
```

Notes:

- Reader: `grid_polytope` SAME; `disjoint_holes_not_proportional`, the second sentence, SAME.
- `not_proportional` (file `Remarks/GridPolytope.lean`) is the second sentence for caps with (G1). Reader: WEAKER, for this reason.
- Two polytopes for the same data have the same type; `grid_polytope` proves also that they are projectively equivalent.

### Section 8, after Proposition 8.2: (8.4) and (8.5)

Printed text:

> Let $w$ be a vertex of $Q$ that belongs to a cap, and let $f,g$ be its functions in (5.2). Then
>
> $$f(\alpha_t)+g(\beta_r)=0\ \text{at the open rim cells of }w,\qquad f(\alpha_t)+g(\beta_r)>0\ \text{at the other open cells}. \qquad (8.4)$$
>
> There is an open cell of the second kind. Indeed, the function of the cap is not $0$, and by (G2) the values at the open cells have the common kernel $0$; see the beginning of the proof of Lemma 8.1. So in $P$, and hence in $Q$, some facet of an open cell does not contain this vertex.
>
> [...] if the rim of a cap has open cells in three different rows and in three different columns, then its functions $f$ and $g$ are not constant. (8.5)

Status: proved. Lean: `UniquePolytopes.Text.cap_values`, `UniquePolytopes.Text.second_kind`, `UniquePolytopes.Text.not_constant` (file `Remarks/CapFunctions.lean`).

Formal text:

```lean
variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}
theorem cap_values {κ : Type} (q : κ → Fin 4 → ℝ) (σ : Nm n m CC ≃ κ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ)))
    (C : Centre8 x z (Xq q σ) ψ o α β) (w : CC) (y : V8 (Xq q σ)) (y' : U8 (Xq q σ)) (e : Xq q σ (.inr (.inr w)) = y + y')
    (t : ZMod n) (r : ZMod m) (ok : OpenC x z CC t.val r.val) :
    (w.1.F (x t.val) (z r.val) = 0 → α t y + β r y' = 0) ∧ (w.1.F (x t.val) (z r.val) ≠ 0 → 0 < α t y + β r y')
theorem second_kind (hn : 5 ≤ n) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b)
    (hc : ∀ w ∈ CC, IsCap w) (g2 : G2 n m x z CC) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : Nm n m CC ≃ κ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (w : CC) :
    ∃ (t : ZMod n) (r : ZMod m), OpenC x z CC t.val r.val ∧ w.1.F (x t.val) (z r.val) ≠ 0 ∧ 0 < ψ t r (Xq q σ (.inr (.inr w)))
theorem not_constant (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ)))
    (C : Centre8 x z (Xq q σ) ψ o α β) (w : CC) (y : V8 (Xq q σ)) (y' : U8 (Xq q σ)) (e : Xq q σ (.inr (.inr w)) = y + y') :
    ((∃ (t : Fin 3 → ZMod n) (r : Fin 3 → ZMod m), Function.Injective r ∧ ∀ k, OpenC x z CC (t k).val (r k).val ∧ w.1.F (x (t k).val) (z (r k).val) = 0) →
      ¬ ∃ c : ℝ, ∀ a : Dual ℝ (V8 (Xq q σ)), a ⟨o, C.oV⟩ = 1 → a y = c) ∧
    ((∃ (t : Fin 3 → ZMod n) (r : Fin 3 → ZMod m), Function.Injective t ∧ ∀ k, OpenC x z CC (t k).val (r k).val ∧ w.1.F (x (t k).val) (z (r k).val) = 0) →
      ¬ ∃ c : ℝ, ∀ b : Dual ℝ (U8 (Xq q σ)), b ⟨o, C.oU⟩ = 1 → b y' = c)
```

Notes:

- Reader: `cap_values` SAME, for given cell forms and a given centre; in the paper they come from Proposition 8.2. `second_kind` STRONGER: of the conditions on the grid it uses only (G2). `not_constant` STRONGER: each half is stated alone. The two halves together give (8.5).
- The hypotheses are those of Proposition 8.2 (`prop_reduction`). `Xq q σ (.inr (.inr w))` is the vector `(1, vertex)` of `Q` with the name of the cap `w`, and `OpenC` says that a cell is open. The vector is `y + y'` with `y` in `V` and `y'` in `U`; its functions are `f(α) = α(y)` and `g(β) = β(y')`.
- "`f` is constant" is: there is `c` with `α(y) = c` for all linear forms `α` on `V` with `α(o) = 1`.

### Table 9.1

What the paper has there, in words (not a quotation): Table 9.1, "Caps on the integer points": for each of the caps $D,D',X,X',L_1,L_2,L_3$, the function and the cells in the rim. For example $D(i,j)$: $\frac12(x-i)(x-i-1)+(z-j)^2-1$; $(i,j\pm1),(i+1,j\pm1),(i-1,j),(i+2,j)$.

Status: proved. Lean: `UniquePolytopes.Text.table_9_1` (file `Remarks/CapTables.lean`).

Formal text:

```lean
theorem table_9_1 (i j x z : ℤ) :
    (fD i j x z = 0 ↔ (x - i, z - j) ∈ ([(0, 1), (0, -1), (1, 1), (1, -1), (-1, 0), (2, 0)] : List (ℤ × ℤ))) ∧
    (fD' i j x z = 0 ↔ (x - i, z - j) ∈ ([(1, 0), (-1, 0), (1, 1), (-1, 1), (0, -1), (0, 2)] : List (ℤ × ℤ))) ∧
    (fX i j x z = 0 ↔ (x - i, z - j) ∈ ([(1, 1), (1, -1), (-1, 1), (-1, -1), (2, 0), (-2, 0)] : List (ℤ × ℤ))) ∧
    (fX' i j x z = 0 ↔ (x - i, z - j) ∈ ([(1, 1), (1, -1), (-1, 1), (-1, -1), (0, 2), (0, -2)] : List (ℤ × ℤ))) ∧
    (fL1 i j x z = 0 ↔ (x - i, z - j) ∈ ([(0, 8), (0, -8), (1, 7), (1, -7), (-1, 7), (-1, -7), (2, 2), (2, -2), (-2, 2), (-2, -2)] : List (ℤ × ℤ))) ∧
    (fL2 i j x z = 0 ↔ (x - i, z - j) ∈ ([(0, 8), (0, -8), (2, 7), (2, -7), (-2, 7), (-2, -7), (4, 2), (4, -2), (-4, 2), (-4, -2)] : List (ℤ × ℤ))) ∧
    (fL3 i j x z = 0 ↔ (x - i, z - j) ∈ ([(8, 0), (-8, 0), (7, 1), (7, -1), (-7, 1), (-7, -1), (2, 2), (2, -2), (-2, 2), (-2, -2)] : List (ℤ × ℤ)))
```

Notes:

- Reader: SAME, at integer columns and rows, which is the scope of the table.
- `fD`, ..., `fL3` are the seven printed functions.

### Table 10.1

What the paper has there, in words (not a quotation): Table 10.1, "The columns and the rows that the caps use". Row services, $p=N_1$: $N_1\le x\le N_1+34$; $z\le M_1+58$ or $z\ge M_1+96$. Row services, $p=N_1+60$: $N_1+60\le x\le N_1+94$; $M_1+55\le z\le M_1+99$. Column services, $q=M_1$: $x\le N_1-2$ or $x\ge N_1+36$; $M_1\le z\le M_1+34$. Column services, $q=M_1+60$: $N_1-5\le x\le N_1+39$; $M_1+60\le z\le M_1+94$. $L_1$: $N_1+38\le x\le N_1+42$; $M_1+37\le z\le M_1+53$. $L_2$: $N_1+44\le x\le N_1+52$; $M_1+37\le z\le M_1+53$. $L_3$: $N_1+39\le x\le N_1+55$; $M_1+54\le z\le M_1+58$. The caps in $\mathcal C_1$: $x<N_1$; $z<M_1$.

Status: proved. Lean: `UniquePolytopes.Text.table_10_1`, `UniquePolytopes.Text.table_10_1_last` (files `Remarks/HostTable.lean`, `Remarks/HostLastLine.lean`).

Formal text:

```lean
theorem table_10_1 (hg : PT4.Arith.Good N1 Y) (h1 : 1 ≤ N1) {t r : ℕ} (ht : t < nn N1 Y) :
    (∀ j, 1 ≤ j → j ≤ M1 + 100 - 1 → ∀ w ∈ rowService N1 M1 j, w.F (col N1 Y t) r ≤ 0 →
      (pj N1 M1 j = N1 → (N1 : ℝ) ≤ col N1 Y t ∧ col N1 Y t ≤ N1 + 34 ∧ (r ≤ M1 + 58 ∨ M1 + 96 ≤ r)) ∧
      (pj N1 M1 j = N1 + 60 → (N1 : ℝ) + 60 ≤ col N1 Y t ∧ col N1 Y t ≤ N1 + 94 ∧ M1 + 55 ≤ r ∧ r ≤ M1 + 99)) ∧
    (∀ u, 1 ≤ u → u + 2 ≤ nn N1 Y → ∀ w ∈ columnService N1 M1 Y u, w.F (col N1 Y t) r ≤ 0 →
      (qx N1 M1 (col N1 Y u) = M1 → (col N1 Y t ≤ (N1 : ℝ) - 2 ∨ (N1 : ℝ) + 36 ≤ col N1 Y t) ∧ M1 ≤ r ∧ r ≤ M1 + 34) ∧
      (qx N1 M1 (col N1 Y u) = M1 + 60 → (N1 : ℝ) - 5 ≤ col N1 Y t ∧ col N1 Y t ≤ N1 + 39 ∧ M1 + 60 ≤ r ∧ r ≤ M1 + 94)) ∧
    ((cap0 N1 M1 Y .L1).F (col N1 Y t) r ≤ 0 → (N1 : ℝ) + 38 ≤ col N1 Y t ∧ col N1 Y t ≤ N1 + 42 ∧ M1 + 37 ≤ r ∧ r ≤ M1 + 53) ∧
    ((cap0 N1 M1 Y .L2).F (col N1 Y t) r ≤ 0 → (N1 : ℝ) + 44 ≤ col N1 Y t ∧ col N1 Y t ≤ N1 + 52 ∧ M1 + 37 ≤ r ∧ r ≤ M1 + 53) ∧
    ((cap0 N1 M1 Y .L3).F (col N1 Y t) r ≤ 0 → (N1 : ℝ) + 39 ≤ col N1 Y t ∧ col N1 Y t ≤ N1 + 55 ∧ M1 + 54 ≤ r ∧ r ≤ M1 + 58)
```

Formal text:

```lean
theorem table_10_1_last {N1 M1 : ℕ} {Y : Finset ℝ} {C1 : Set Ell} (hA1 : A1 N1 M1 C1) {w : Ell} (hw : w ∈ C1) {t r : ℕ}
    (h : w.F (col N1 Y t) r < 0 ∨ w.F (col N1 Y t) r = 0) : col N1 Y t < N1 ∧ r < M1
```

Notes:

- `table_10_1` is about lines 1 to 7 and `table_10_1_last` about line 8. Reader: `table_10_1` WEAKER than the whole table, because line 8 is not in it; `table_10_1_last` SAME for line 8. The two theorems together have all lines.
- A cap uses the cells of its hole and of its rim: its value there is `≤ 0`.

### Section 10: the caps in $\mathcal C_0$

What the paper has there, in words (not a quotation): The set $\mathcal C_0$ consists of the row services, the column services and the level caps $L_1(N_1+40,M_1+45)$, $L_2(N_1+48,M_1+45)$, $L_3(N_1+47,M_1+56)$, as the paragraphs "Row service", "Column service" and "Level caps" of Section 10 list them.

Status: proved. Lean: `UniquePolytopes.Text.C0_services` (file `Remarks/HostTable.lean`).

Formal text:

```lean
def rowService (N1 M1 j : ℕ) : Set Ell := {w |
  (∃ s, s < 3 ∧ w = eD ((pj N1 M1 j + (1 + 4 * s + 2 * (j % 2)) : ℕ) : ℝ) j) ∨
  (j ≤ M1 + 100 - 2 ∧ w = eD' ((pj N1 M1 j + 15 + 3 * (j % 3) : ℕ) : ℝ) j) ∨
  (2 ≤ j ∧ j ≤ M1 + 100 - 2 ∧ w = eX' ((pj N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℝ) j)}
```

Formal text:

```lean
def columnService (N1 M1 : ℕ) (Y : Finset ℝ) (t : ℕ) : Set Ell := {w |
  (∃ s, s < 3 ∧ w = Dcol N1 Y t (qx N1 M1 (col N1 Y t) + (1 + 4 * s + 2 * (t % 2)))) ∨
  ∃ i : ℕ, col N1 Y t = i ∧ (
    (i ≤ N1 + 100 - 2 ∧ w = eD i ((qx N1 M1 i + 15 + 3 * (i % 3) : ℕ) : ℝ)) ∨
    (2 ≤ i ∧ i ≤ N1 + 100 - 2 ∧ w = eX i ((qx N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℝ)))}
```

Formal text:

```lean
theorem C0_services : C0 N1 M1 Y = {w | (∃ j, 1 ≤ j ∧ j ≤ M1 + 100 - 1 ∧ w ∈ rowService N1 M1 j) ∨
    (∃ t, 1 ≤ t ∧ t + 2 ≤ nn N1 Y ∧ w ∈ columnService N1 M1 Y t) ∨ w = cap0 N1 M1 Y .L1 ∨ w = cap0 N1 M1 Y .L2 ∨ w = cap0 N1 M1 Y .L3}
```

Notes:

- Reader: SAME. The theorem is true by the definition of `C0`, as the printed text is.

### Section 11, first paragraph: translation

Printed text:

> At the end of each construction we translate all columns and all caps by one integer $a$, so that the first column is $0$. Then we replace the points $\alpha_x$ by their images under the affine map $(x,y)\mapsto(x+a,\,y+2ax+a^2)$, which maps $(k,k^2)$ to $(k+a,(k+a)^2)$. Holes, rims, rigid caps and the condition (A4) are preserved.

Status: proved. Lean: `UniquePolytopes.Text.translation` (file `Remarks/Translation.lean`).

Formal text:

```lean
def shiftCap (a : ℝ) (w : Ell) : Ell := ⟨w.la, w.mu, w.rho, w.c + a, w.d⟩
```

Formal text:

```lean
def tau (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + a, p.2 + 2 * a * p.1 + a ^ 2)
```

Formal text:

```lean
def FixesColumns (n m : ℕ) (x z : ℕ → ℝ) (C : Set Ell) : Prop :=
  ∀ α : ℝ → ℝ × ℝ, ConvexPolygon n (fun t => α (x t)) → (∀ t < n, ∀ k : ℤ, x t = k → α (x t) = (x t, x t ^ 2)) →
    (∀ w ∈ C, Fits n m x z α w) → ∀ t < n, α (x t) = (x t, x t ^ 2)
```

Formal text:

```lean
theorem translation (n m : ℕ) (x z : ℕ → ℝ) (a : ℤ) :
    (∀ w : Ell, {p : ℕ × ℕ | p.1 < n ∧ p.2 < m ∧ (shiftCap a w).F (x p.1 + a) (z p.2) < 0} = {p | p.1 < n ∧ p.2 < m ∧ w.F (x p.1) (z p.2) < 0} ∧
      {p : ℕ × ℕ | p.1 < n ∧ p.2 < m ∧ (shiftCap a w).F (x p.1 + a) (z p.2) = 0} = {p | p.1 < n ∧ p.2 < m ∧ w.F (x p.1) (z p.2) = 0} ∧
      (IsCap (shiftCap a w) ↔ IsCap w) ∧ (Rigid n m (fun t => x t + a) z (shiftCap a w) ↔ Rigid n m x z w)) ∧
    (∀ C : Set Ell, FixesColumns n m (fun t => x t + a) z (shiftCap a '' C) ↔ FixesColumns n m x z C) ∧
    (∀ t : ℝ, tau a (t, t ^ 2) = (t + a, (t + a) ^ 2))
```

Notes:

- Reader: SAME.
- `FixesColumns` is the condition (A4) for all columns; the integer columns are fixed.

### Section 11, after (11.1) and (11.2): rims and holes

Printed text:

> Its rim contains $(x_1,d),(x_2,d),(x_3,d\pm1),(x_4,d\pm1)$, and its hole contains $(x_3,d)$. [...] Its rim contains $(-1,d\pm5),(r+1,d\pm5),(p+1,d\pm7),(1-p,d\pm1)$, and its hole contains $(p+1,d)$.

Status: proved. Lean: `PT4.PapLay.chord_rim`, `PT4.PapLay.square_rim` (file `Library/GridLayout/CapLemma.lean`).

Formal text:

```lean
theorem chord_rim {x₁ x₂ x₃ x₄ : ℝ} (h1 : x₁ < x₃) (h2 : x₃ < x₄) (h3 : x₄ < x₂) (e : x₁ + x₂ = x₃ + x₄) (d : ℝ) :
    (chordCap x₁ x₂ x₄ d).F x₁ d = 0 ∧ (chordCap x₁ x₂ x₄ d).F x₂ d = 0 ∧
    (∀ s, s = d - 1 ∨ s = d + 1 → (chordCap x₁ x₂ x₄ d).F x₃ s = 0 ∧ (chordCap x₁ x₂ x₄ d).F x₄ s = 0) ∧ (chordCap x₁ x₂ x₄ d).F x₃ d < 0
```

Formal text:

```lean
theorem square_rim {p : ℝ} (hp : 2 < p) (d : ℝ) :
    (∀ s, s = d - 5 ∨ s = d + 5 → (squareCap p d).F (-1) s = 0 ∧ (squareCap p d).F (p ^ 2 / 2 + 1) s = 0) ∧
    (∀ s, s = d - 7 ∨ s = d + 7 → (squareCap p d).F (p + 1) s = 0) ∧ (∀ s, s = d - 1 ∨ s = d + 1 → (squareCap p d).F (1 - p) s = 0) ∧
    (squareCap p d).F (p + 1) d < 0
```

Notes:

- Reader: SAME for both: the six printed rim cells and the hole cell of the chord cap, and the eight printed rim cells and the hole cell of the square cap.

### Section 11, after (11.2): rigid caps

Printed text:

> By (8.2) the chord caps and the square caps are rigid.

Status: proved. Lean: `UniquePolytopes.Text.chord_cap_rigid`, `UniquePolytopes.Text.square_cap_rigid` (file `Remarks/RigidCaps.lean`).

Formal text:

```lean
theorem chord_cap_rigid {n m : ℕ} {x z : ℕ → ℝ} {x₁ x₂ x₃ x₄ d : ℝ} (h1 : x₁ < x₃) (h2 : x₃ < x₄) (h3 : x₄ < x₂) (e : x₁ + x₂ = x₃ + x₄)
    (c1 : IsCol n x x₁) (c3 : IsCol n x x₃) (c4 : IsCol n x x₄) (r1 : IsCol m z (d - 1)) (r2 : IsCol m z d) (r3 : IsCol m z (d + 1)) :
    PT4.PapForm.IsCap (chordCap x₁ x₂ x₄ d) ∧ PT4.PapForm.Rigid n m x z (chordCap x₁ x₂ x₄ d)
```

Formal text:

```lean
theorem square_cap_rigid {n m : ℕ} {x z : ℕ → ℝ} {p d : ℝ} (hp : 2 < p)
    (c1 : IsCol n x (-1)) (c2 : IsCol n x (p ^ 2 / 2 + 1)) (c3 : IsCol n x (p + 1)) (r1 : IsCol m z (d - 5)) (r2 : IsCol m z (d + 5)) (r3 : IsCol m z (d + 7)) :
    PT4.PapForm.IsCap (squareCap p d) ∧ PT4.PapForm.Rigid n m x z (squareCap p d)
```

Notes:

- Reader: STRONGER for both. The number `x₂` need not be a column, and the square cap needs three of the four columns and three of the rows. The theorems also give the positive factors.

### Section 11, the example for $\mathbb Q(\sqrt2)$

Printed text:

> *Example.* We want a system with $\mathbb{Q}(Y)=K$ for a given real number field $K$. For $K=\mathbb{Q}(\sqrt2)$ the construction is short, and it shows the idea of the general proof. Let $p=2\sqrt2$. Then $p>2$ and $\frac12p^2=4$. We use the columns $p$, $p+1$, $1-p$ and integer columns. The three caps of Lemma 11.1(b) for $s=p$ and $j=0,1,2$ give a real number $p'$ such that $p$ and $p+1$ are good with the values $p'$ and $p'+1$. The chord caps for $\{1-p,p\},\{0,1\}$ and for $\{1-p,p+1\},\{0,2\}$ make $1-p$ good with the value $1-p'$, by Lemma 11.1(c); Figure 11.2 shows this step. The column $\frac12p^2+1=5$ is an integer, so it is good with the value $5$. Hence the square cap for $p$ gives $4=\frac12p'^2$ by Lemma 11.1(d). So $p'=2\sqrt2$ or $p'=-2\sqrt2$. The column $p$ lies between the columns $2$ and $3$. By the cyclic order of the vertices of the convex polygon, the points of the columns $2,p,3$ have the same orientation as those of three increasing integer columns. They are the points $(k,k^2)$ for $k=2,p',3$, so $(p'-2)(3-p')>0$, that is, $2<p'<3$. So $p'=p$. After a translation by an integer, these six caps, with disjoint sets of rows, and the three columns in $Y$ are an arithmetic system with $\mathbb{Q}(Y)=\mathbb{Q}(\sqrt2)$.

Status: proved. Lean: `UniquePolytopes.SqrtTwo.sqrt_two_system` (file `Remarks/SqrtTwoSystem.lean`).

Formal text:

```lean
theorem sqrt_two_system : ∃ (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell),
    PT4.PapLay.System 29 781 Y C₁ ∧
    (Y : Set ℝ) = {2 * √2 + 2, 2 * √2 + 3, 3 - 2 * √2} ∧ Y.card = 3 ∧
    (C₁ : Set PT4.Arith.Ell) = {chordCap 1 (2 * √2 + 3) (2 * √2 + 2) 65, chordCap 2 (2 * √2 + 3) (2 * √2 + 2) 195, chordCap 3 (2 * √2 + 3) (2 * √2 + 2) 325,
      chordCap (3 - 2 * √2) (2 * √2 + 2) 3 455, chordCap (3 - 2 * √2) (2 * √2 + 3) 4 585,
      { squareCap (2 * √2) 715 with c := (squareCap (2 * √2) 715).c + 2 }} ∧ C₁.card = 6 ∧
    IntermediateField.adjoin ℚ (Y : Set ℝ) = ℚ⟮√2⟯
```

Notes:

- Reader: SAME, for the last sentence of the passage. The sentences before it are the proof and have no statement of their own.
- All columns are moved by 2. The numbers `N_1 = 29`, `M_1 = 781` and the rows of the centres are a choice of this file; the paper says only that a translation and disjoint sets of rows exist.
- That the caps use disjoint sets of rows is not a part of the statement. The reader computed it from the rows of the centres.

### Section 12, after Definition 12.1: projective images

Printed text:

> It does not change if we replace $P$ by a projective image.

Status: proved. Lean: `UniquePolytopes.Text.isolated_of_proj` (file `Remarks/IsolatedInvariant.lean`).

Formal text:

```lean
theorem isolated_of_proj (h : PU6.IsProjIso v w σ) (hv : ComplexIsolated v) : ComplexIsolated w
```

Notes:

- Reader: STRONGER. Every dimension `d`. One direction for all pairs gives both, because the inverse of a projective map is projective.

### Caption of Figure 12.3

Printed text:

> The real points of the cubic (12.5) in the frame $-1/10<\xi<9/10$, $-2/5<\zeta<3/5$. Here $\xi,\eta,\zeta$ are the shifts of $s_1^*,s_2^*,s_3^*$ from $s_1,s_2,s_3$, and $\eta$ follows from (12.3); in the frame $s_1^*$ and $s_3^*$ are inside their grid edges. In Lemma 12.3, $w_1$ is positive at the cells $(-3,1)$ and $(4,1)$, and these two conditions together give $\xi<9/34$ (grey). There the cubic has only the point $0$, an isolated point of the curve. So $\xi=\eta=\zeta=0$, that is, $s_\nu^*=s_\nu$, as the lemma asserts. The other real points in the frame form one arc (thick). On it $s_2^*$ is inside its grid edge too, but $w_1$ is not positive at both cells.

Status: proved. Lean: `UniquePolytopes.Text.figure_12_1_caption`, `UniquePolytopes.Text.figure_12_1_arc`, `UniquePolytopes.Text.figure_12_1_frame`, `UniquePolytopes.Text.figure_12_1` (files `Remarks/FigureCaption.lean`, `Remarks/FigureFrame.lean`, `Remarks/AcnodeArc.lean`).

Formal text:

```lean
def cubic (ξ ζ : ℝ) : ℝ := (28 - 20 * ζ) * ξ ^ 2 - 36 * ξ * ζ + (135 - 150 * ξ) * ζ ^ 2
```

Formal text:

```lean
def InFrame (p : ℝ × ℝ) : Prop := -1 / 10 < p.1 ∧ p.1 < 9 / 10 ∧ -2 / 5 < p.2 ∧ p.2 < 3 / 5
```

Formal text:

```lean
theorem figure_12_1_caption :
    (∀ ξ ζ : ℝ, InFrame (ξ, ζ) ↔ (0 < 1 / 10 + ξ ∧ 1 / 10 + ξ < 1) ∧ (1 < 7 / 5 + ζ ∧ 7 / 5 + ζ < 2)) ∧
    (∀ ξ ζ : ℝ, InFrame (ξ, ζ) → ∃! η : ℝ, 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ)) ∧
    (∀ ξ ζ : ℝ, InFrame (ξ, ζ) → ∀ w : ℝ → ℝ → ℝ, FF w → edgeH w (sK 0) (sL 0) (1 / 10 + ξ) = 0 →
      edgeH w (sK 3) (sL 3) (sT 3) = 0 → edgeH w (sK 4) (sL 4) (sT 4) = 0 → 0 < w (-3) 1 → 0 < w 4 1 → ξ < 9 / 34) ∧
    {p : ℝ × ℝ | InFrame p ∧ p.1 < 9 / 34 ∧ cubic p.1 p.2 = 0} = {(0, 0)} ∧
    (∃ U : Set (ℝ × ℝ), IsOpen U ∧ U ∩ {p : ℝ × ℝ | cubic p.1 p.2 = 0} = {(0, 0)}) ∧
    (∀ ξ η ζ : ℝ, InFrame (ξ, ζ) → ξ < 9 / 34 → cubic ξ ζ = 0 → 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ) → ξ = 0 ∧ η = 0 ∧ ζ = 0) ∧
    Nonempty ({p : ℝ × ℝ | InFrame p ∧ cubic p.1 p.2 = 0 ∧ p ≠ (0, 0)} ≃ₜ Set.Ioo (0 : ℝ) 1) ∧
    ∀ ξ η ζ : ℝ, InFrame (ξ, ζ) → cubic ξ ζ = 0 → (ξ, ζ) ≠ (0, 0) → 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ) →
      (-2 < -7 / 4 + η ∧ -7 / 4 + η < -1) ∧
      ∀ w : ℝ → ℝ → ℝ, FF w → edgeH w (sK 0) (sL 0) (1 / 10 + ξ) = 0 → edgeH w (sK 1) (sL 1) (1 / 4 + η) = 0 → edgeH w (sK 2) (sL 2) (2 / 5 + ζ) = 0 →
        edgeH w (sK 3) (sL 3) (sT 3) = 0 → edgeH w (sK 4) (sL 4) (sT 4) = 0 → ¬ (0 < w (-3) 1 ∧ 0 < w 4 1)
```

Notes:

- Reader: `figure_12_1_caption` SAME, compared with the whole caption.
- "One arc" is read as "homeomorphic to an open interval"; the frame is open.
- The theorem does not prove that the conditions on `w_1` and `w_2` give (12.3) and (12.5). The caption only cites these equations; that step is Lemma 12.3. The drawing itself has no Lean statement.
- `figure_12_1_arc` is the part on the arc (Reader: SAME for its two clauses). `figure_12_1` (file `Remarks/AcnodeArc.lean`) and `figure_12_1_frame` (file `Remarks/FigureFrame.lean`) are steps of the proof; each has only a part of the caption (Reader: WEAKER).
- The names of the theorems have the number 12.1. In the paper the figure is Figure 12.3.

### Section 12, the proof of Lemma 12.2: the numbers

Printed text:

> Completing squares puts all six centres inside the box, and the least value of a cap on the four boundary lines is $59/4$. [...] The least of the minima of the ten functions in (e) is $16539/2404$. [...]
>
> Substitution on the $224$ enclosed integer cells gives the listed rims. The least values of the six caps on the set of all listed rim cells and the two cells $(-3,1),(4,1)$ are $0,0,0,0,120,36$, in the order of the table. [...] Evaluating $(1,x,z,z^2)$ at each cap's first four listed zeros (rim cells for $R_i$, the first four points of its list in (c) for $W_i$) gives determinants
>
> $$102,\quad-38,\quad-42,\quad144,\quad108/5,\quad-168/5$$
>
> in table order. [...]
>
> [...] For the other six pairs we consider the $478$ grid edges $pq$ with at least one end among the $224$ cells. We count the edges on which both caps of the pair change sign, and we compare the parameters $F(p)/(F(p)-F(q))$ of their zeros. The result is
>
> |  | $R_1R_2$ | $R_1W_2$ | $R_2W_2$ | $R_3W_1$ | $R_4W_1$ | $W_1W_2$ |
> |---|---|---|---|---|---|---|
> | edges | 2 | 2 | 3 | 4 | 2 | 6 |
> | coincidences | $\varnothing$ | $s_6$ | $s_7$ | $s_4$ | $s_5$ | $s_1,s_2,s_3$ |

Status: proved. Lean: `UniquePolytopes.Text.centres`, `UniquePolytopes.Text.boundary_minimum`, `UniquePolytopes.Text.sums_minimum`, `UniquePolytopes.Text.cells_and_edges`, `UniquePolytopes.Text.rim_minima`, `UniquePolytopes.Text.determinants`, `UniquePolytopes.Text.sign_changes`, `UniquePolytopes.Text.coincidences` (file `Remarks/GadgetNumbers.lean`).

Formal text:

```lean
noncomputable def capCentre : Fin 6 → ℝ × ℝ :=
  ![(-201 / 34, 51 / 13), (-39 / 38, 349 / 54), (41 / 14, -15 / 8), (-7 / 3, -19 / 10), (1, 1141 / 578), (0, 5 / 2)]
noncomputable def ten (x z : ℝ) : Fin 10 → ℝ :=
  ![Cap 0 x z + Cap 2 x z, Cap 0 x z + 3 * Cap 3 x z, 4 * Cap 0 x z + Cap 4 x z, Cap 1 x z + Cap 2 x z, Cap 1 x z + Cap 3 x z,
    2 * Cap 1 x z + Cap 4 x z, Cap 2 x z + Cap 3 x z, 2 * Cap 2 x z + Cap 5 x z, 3 * Cap 3 x z + Cap 5 x z, Cap 0 x z + Cap 1 x z + Cap 5 x z]
noncomputable def tenCentre : Fin 10 → ℝ × ℝ :=
  ![(-10 / 3, 291 / 86), (-453 / 142, 185 / 62), (-3 / 2, 3589 / 1202), (1 / 26, 1017 / 178), (-123 / 74, 257 / 43),
    (81 / 158, 3235 / 902), (-43 / 50, -49 / 26), (41 / 54, 45 / 74), (-63 / 47, 2 / 3), (-30 / 19, 49 / 10)]
def boxCells : Finset (ℤ × ℤ) := Finset.Icc (-10) 5 ×ˢ Finset.Icc (-5) 8
def hEdges : Finset (ℤ × ℤ) := Finset.Icc (-11) 5 ×ˢ Finset.Icc (-5) 8
def vEdges : Finset (ℤ × ℤ) := Finset.Icc (-10) 5 ×ˢ Finset.Icc (-6) 8
def rimCells : Finset (ℤ × ℤ) := (Finset.univ.biUnion fun i => (Rim i).toFinset) ∪ {(-3, 1), (4, 1)}
def fourFunctions : Fin 4 → ℝ → ℝ → ℝ := ![fun _ _ => 1, fun x _ => x, fun _ z => z, fun _ z => z ^ 2]
def firstRim (i : Fin 4) (k : Fin 4) : ℤ × ℤ := (Rim (i.castLE (by norm_num))).getD k (0, 0)
def firstPoint : Fin 2 → Fin 4 → Fin 7 := ![![0, 1, 2, 3], ![0, 1, 2, 5]]
def pairs : Fin 6 → Fin 6 × Fin 6 := ![(0, 1), (0, 5), (1, 5), (2, 4), (3, 4), (4, 5)]
def coincide : Fin 6 → Finset (Fin 7) := ![∅, {5}, {6}, {3}, {4}, {0, 1, 2}]
theorem centres (i : Fin 6) : (∀ x z, Cap i (capCentre i).1 (capCentre i).2 ≤ Cap i x z) ∧
    -11 < (capCentre i).1 ∧ (capCentre i).1 < 6 ∧ -(11 / 2) < (capCentre i).2 ∧ (capCentre i).2 < 17 / 2
theorem boundary_minimum : IsLeast {y : ℝ | ∃ (i : Fin 6) (x z : ℝ), (x = -11 ∨ x = 6 ∨ z = -(11 / 2) ∨ z = 17 / 2) ∧ y = Cap i x z} (59 / 4)
theorem sums_minimum : (∀ j x z, ten (tenCentre j).1 (tenCentre j).2 j ≤ ten x z j) ∧
    IsLeast (Set.range fun j => ten (tenCentre j).1 (tenCentre j).2 j) (16539 / 2404)
theorem cells_and_edges :
    (∀ u v : ℤ, (u, v) ∈ boxCells ↔ -11 < (u : ℝ) ∧ (u : ℝ) < 6 ∧ -(11 / 2 : ℝ) < v ∧ (v : ℝ) < 17 / 2) ∧ boxCells.card = 224 ∧
    (∀ k l : ℤ, (k, l) ∈ hEdges ↔ (k, l) ∈ boxCells ∨ (k + 1, l) ∈ boxCells) ∧
    (∀ k l : ℤ, (k, l) ∈ vEdges ↔ (k, l) ∈ boxCells ∨ (k, l + 1) ∈ boxCells) ∧ hEdges.card + vEdges.card = 478
theorem rim_minima (i : Fin 6) : IsLeast {y : ℝ | ∃ p ∈ rimCells, y = Cap i p.1 p.2} ((![0, 0, 0, 0, 120, 36] : Fin 6 → ℝ) i)
theorem determinants :
    (∀ i : Fin 4, (Matrix.of fun k j => fourFunctions j (firstRim i k).1 (firstRim i k).2).det = (![102, -38, -42, 144] : Fin 4 → ℝ) i) ∧
    ∀ i : Fin 2, (Matrix.of fun k j => edgeH (fourFunctions j) (sK (firstPoint i k)) (sL (firstPoint i k)) (sT (firstPoint i k))).det = (![108 / 5, -168 / 5] : Fin 2 → ℝ) i
theorem sign_changes (r : Fin 6) :
    (hEdges.filter fun e => Pz (pairs r).1 e.1 e.2 * Pz (pairs r).1 (e.1 + 1) e.2 < 0 ∧ Pz (pairs r).2 e.1 e.2 * Pz (pairs r).2 (e.1 + 1) e.2 < 0).card +
    (vEdges.filter fun e => Pz (pairs r).1 e.1 e.2 * Pz (pairs r).1 e.1 (e.2 + 1) < 0 ∧ Pz (pairs r).2 e.1 e.2 * Pz (pairs r).2 e.1 (e.2 + 1) < 0).card =
      (![2, 2, 3, 4, 2, 6] : Fin 6 → ℕ) r
theorem coincidences (r : Fin 6) (k l : ℤ) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    ((edgeH (Cap (pairs r).1) k l t = 0 ∧ edgeH (Cap (pairs r).2) k l t = 0) ↔ ∃ s ∈ coincide r, k = sK s ∧ l = sL s ∧ t = sT s) ∧
    ¬ (edgeV (Cap (pairs r).1) k l t = 0 ∧ edgeV (Cap (pairs r).2) k l t = 0)
```

Notes:

- Reader: `centres`, `boundary_minimum`, `sums_minimum`, `cells_and_edges`, `rim_minima`, `determinants`, `sign_changes` SAME. `coincidences` STRONGER: it holds for all grid edges, not only for the 478, and it is an "if and only if".
- `Cap 0`, …, `Cap 5` are `R_1, R_2, R_3, R_4, W_1, W_2`. `edgeH F k l t` and `edgeV F k l t` are the form (12.1) of the function `F` at the point with the parameter `t` inside a grid edge.
- Lemma 12.2 itself is `UniquePolytopes.lem_gadget`.

### Section 12, before Lemma 12.5: (G1) for $P(a,b)$

Printed text:

> The caps $W_1$ and $W_2$ of a copy have common hole cells, so (G1) does not hold and Theorem 10.2 does not apply.

Status: proved. Lean: `UniquePolytopes.Text.g1_fails` (file `Remarks/CapTables.lean`).

Formal text:

```lean
theorem g1_fails (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ (i : Fin a) (j : Fin b), (cpy i j 4).1 ≠ (cpy i j 5).1 ∧ ∃ t r, t < nn (17 * a + 1) ∅ ∧ r < mm (14 * b + 1) ∧
      (cpy i j 4).1.F (col (17 * a + 1) ∅ t) (row r) < 0 ∧ (cpy i j 5).1.F (col (17 * a + 1) ∅ t) (row r) < 0) ∧
    ¬ G1 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b)
```

Notes:

- Reader: SAME. The statement gives at least one common hole cell in each copy; the paper has the plural.
- The caps of a copy have the numbers 0 to 5; `W_1` and `W_2` have the numbers 4 and 5.

### Section 12, (12.7)

Printed text:

> the facet $\Phi$ contains two of the vertices $v_t$ if $y$ is a vertex of $\mathcal A$, one if $y$ is inside a side of $\mathcal A$, and none if not. The same holds for $y'$, $\mathcal B$ and the vertices $u_r$.

Status: proved. Lean: `UniquePolytopes.Text.facet_vertices` (file `Remarks/FacetVertices.lean`), `UniquePolytopes.Text.facet_points` (file `Remarks/FacetPoints.lean`).

Formal text:

```lean
def tl (N t : ℕ) (y : ℝ × ℝ) : ℝ := if t < N then y.2 - (2 * t + 1) * y.1 + t * (t + 1) else N * y.1 - y.2
```

Formal text:

```lean
def IsVert (N : ℕ) (y : ℝ × ℝ) : Prop := ∃ k : ℕ, k ≤ N ∧ y = ((k : ℝ), (k : ℝ) ^ 2)
```

Formal text:

```lean
def InsideSide (N : ℕ) (y : ℝ × ℝ) : Prop :=
  (∃ k : ℕ, k < N ∧ y ∈ openSegment ℝ ((k : ℝ), (k : ℝ) ^ 2) (((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ 2)) ∨ y ∈ openSegment ℝ ((0 : ℝ), (0 : ℝ)) ((N : ℝ), (N : ℝ) ^ 2)
```

Formal text:

```lean
def vVec (N t : ℕ) : Fin 5 → ℝ := if t < N then ![t * (t + 1), -(2 * t + 1), 1, 0, 0] else ![0, N, -1, 0, 0]
```

Formal text:

```lean
def uVec (M r : ℕ) : Fin 5 → ℝ := if r < M then ![r * (r + 1), 0, 0, -(2 * r + 1), 1] else ![0, 0, 0, M, -1]
```

Formal text:

```lean
def tilde (e : Fin 5 → ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := e 0 + e 1 * q.1.1 + e 2 * q.1.2 + e 3 * q.2.1 + e 4 * q.2.2
```

Formal text:

```lean
theorem facet_points {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (ψ : Dual ℝ (Fin 5 → ℝ)) (h0 : ψ ≠ 0) (hv : ∀ t ≤ N, 0 ≤ ψ (vVec N t)) (hu : ∀ r ≤ M, 0 ≤ ψ (uVec M r)) :
    0 < ψ (Pi.single 0 1) ∧ ∃! q : (ℝ × ℝ) × (ℝ × ℝ), (∀ e, ψ e = ψ (Pi.single 0 1) * tilde e q) ∧
      ((IsVert N q.1 → {t | t ≤ N ∧ ψ (vVec N t) = 0}.ncard = 2) ∧ (InsideSide N q.1 → {t | t ≤ N ∧ ψ (vVec N t) = 0}.ncard = 1) ∧
        (¬ IsVert N q.1 → ¬ InsideSide N q.1 → {t | t ≤ N ∧ ψ (vVec N t) = 0} = ∅)) ∧
      ((IsVert M q.2 → {r | r ≤ M ∧ ψ (uVec M r) = 0}.ncard = 2) ∧ (InsideSide M q.2 → {r | r ≤ M ∧ ψ (uVec M r) = 0}.ncard = 1) ∧
        (¬ IsVert M q.2 → ¬ InsideSide M q.2 → {r | r ≤ M ∧ ψ (uVec M r) = 0} = ∅))
```

Formal text:

```lean
noncomputable abbrev fnP (a b : ℕ) (y : NmP a b) : Fin 5 → ℝ := vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y
```

Formal text:

```lean
def BelongsTo (a b : ℕ) (Z : Set (NmP a b)) (q : (ℝ × ℝ) × (ℝ × ℝ)) : Prop := ∀ y, 0 ≤ tilde (fnP a b y) q ∧ (tilde (fnP a b y) q = 0 ↔ y ∈ Z)
```

Formal text:

```lean
theorem facet_vertices (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {Z : Set (NmP a b)} (hZ : PT4Fin.IsFacet P Z) :
    (∃ q, BelongsTo a b Z q) ∧ ∀ q, BelongsTo a b Z q →
      ((IsVert (17 * a + 101) q.1 → {t | (.inl t : NmP a b) ∈ Z}.ncard = 2) ∧ (InsideSide (17 * a + 101) q.1 → {t | (.inl t : NmP a b) ∈ Z}.ncard = 1) ∧
        (¬ IsVert (17 * a + 101) q.1 → ¬ InsideSide (17 * a + 101) q.1 → {t | (.inl t : NmP a b) ∈ Z}.ncard = 0)) ∧
      ((IsVert (14 * b + 101) q.2 → {r | (.inr (.inl r) : NmP a b) ∈ Z}.ncard = 2) ∧ (InsideSide (14 * b + 101) q.2 → {r | (.inr (.inl r) : NmP a b) ∈ Z}.ncard = 1) ∧
        (¬ IsVert (14 * b + 101) q.2 → ¬ InsideSide (14 * b + 101) q.2 → {r | (.inr (.inl r) : NmP a b) ∈ Z}.ncard = 0))
```

Notes:

- Reader: STRONGER. The counts 2, 1, 0 hold for every non-zero form that is nonnegative at all `v_t` and `u_r`, so for the form of each facet.
- The step from a facet of `P(a,b)` to its form is not in the statement of `facet_points`; it is in `facet_vertices`, which is about the vertices on a facet of `P(a,b)`. The facet belongs to the point `q` if `F̃(q) ≥ 0` for the function of each vertex, with the value 0 exactly for the vertices on the facet.
- Reader: `facet_vertices` SAME.
- The statement also gives the unique point `q` of the text before (12.7).

### Section 12, the proof of Proposition 12.7: (12.8)

Printed text:

> A facet whose point $q=(y,y')$ in (12.7) is a vertex of $\mathcal A\times\mathcal B$ belongs to an open cell by nonnegativity. We show
>
> Every other facet has at most four vertices except the $7ab$ five-vertex facets of Lemma 12.5. (12.8)

Status: proved. Lean: `PT4.Acn.classify` (file `Library/FlagCounterexample/Closure.lean`).

Formal text:

```lean
variable {a b : ℕ}
theorem classify {Z : Set (Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅)} (hZ : PU6.IsFace (acn a b) Z) (hne : Z ≠ Set.univ)
    (hmax : ∀ Z', PU6.IsFace (acn a b) Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ) :
    (∃ t r, ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r ∧ Z = {v | Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r v}) ∨
    (∃ s : Gs a b, Z = {v | SI pk pr p1 p2 s v}) ∨ Z.ncard ≤ 4
```

Notes:

- Reader: STRONGER. Each facet of `P(a,b)` is the facet of an open cell, or one of the `7ab` sets of Lemma 12.5, or it has at most four vertices. It holds also for `a = 0` or `b = 0`.
- `acn a b` is `P(a,b)` with the normalization by the open cells only; the paper adds the `7ab` points. The two are projective images of each other, and their facets are the same sets of names.
- That the `7ab` sets are facets is Lemma 12.5.

### Section 12, around Proposition 12.8: the point $p$ of $Z$

Printed text:

> Let $Z$ be the set of all complex solutions. It contains $p$. By the computation in that proof, a point of $Z$ that is equivalent to $p$ is equal to $p$. So all other points of $Z$ are complex systems that are not equivalent to $p$.

Status: proved. Lean: `UniquePolytopes.Text.equivalent_point_eq` (file `Remarks/NearSolutions.lean`).

Formal text:

```lean
theorem equivalent_point_eq [Fintype ι] (hf : FacetForms v b a) (hN : IsNorm v B T) :
    (∀ k, eval (toC (base v b a)) (sys v b a B T k) = 0) ∧
    ∀ z : Vars v → ℂ, (∀ k, eval z (sys v b a B T k) = 0) →
      Equivalent (cx v) (fun F => cf (b F) (a F)) (fun i k => z (.inl i, k)) (fun F k => z (.inr F, k)) → z = toC (base v b a)
```

Notes:

- Reader: STRONGER. Every dimension `d`, and only a basis and a spanning tree are assumed.
- The last sentence is the same statement for the other points of `Z`.

### Section 12, the proof of Proposition 12.9: the matrix with the entries 0 and 1

Printed text:

> Setting every $t_j=1$ gives the binary nonincidence matrix as a zero of any toric slack ideal. Its rank is at most five, so at most five basis rows determine its columns. These columns are distinct, because a vertex is determined by the set of the facets that contain it. Hence $f_0\le2^5=32$ [...]

Status: proved. Lean: `UniquePolytopes.Text.zero_one_matrix`, `ShortProofs.Slack.toric_vertices_le` (files `Remarks/SlackRank.lean`, `ShortProofs/Slack.lean`).

Formal text:

```lean
variable {ι : Type} [Fintype ι]
noncomputable def matrix01 {d : ℕ} (v : ι → Fin d → ℝ) : Matrix (Fct v) ι ℝ := fun F i => if i ∈ F.1 then 0 else 1
theorem zero_one_matrix {v : ι → Fin 4 → ℝ} (hv : IsPolytope v) (hT : IsToric (slackIdeal v)) :
    (matrix01 v).rank ≤ 5 ∧ ∀ i j : ι, i ≠ j → (fun F => matrix01 v F i) ≠ fun F => matrix01 v F j
```

Notes:

- Reader: `zero_one_matrix` SAME, for the rank and the different columns. The bound 32 is `ShortProofs.Slack.toric_vertices_le`, SAME.
- The bound 32 is `ShortProofs.Slack.toric_vertices_le`; its statement is in the entry on Proposition 12.9.
- The first sentence is a step of the Lean proof. It is not a part of the formal statement.

### Section 12, after Proposition 12.9: the positive semidefinite rank

Printed text:

> It is at least $5$ for each $4$-polytope, and there are exactly $31$ combinatorial types of $4$-polytopes for which it can be equal to $5$. In eleven of them each realization has the rank $5$, and these are the types in the list of Shephard [GPRT]. So all but finitely many types in Theorem 1.1 for $d=4$ have a rank larger than $5$.

Status: proved relative to a cited hypothesis. Lean: `UniquePolytopes.PsdRank.rank_of_unique`, `UniquePolytopes.PsdRank.rank_larger` (file `Remarks/PsdRank.lean`).

Formal text:

```lean
variable {ι : Type}
def slack {d : ℕ} (v : ι → Fin d → ℝ) (b : Fct v → ℝ) (a : Fct v → Fin d → ℝ) (F : Fct v) (i : ι) : ℝ := b F + ∑ k, a F k * v i k
def PsdFactorization {Φ : Type} (S : Φ → ι → ℝ) (k : ℕ) : Prop :=
  ∃ (W : Φ → Matrix (Fin k) (Fin k) ℝ) (U : ι → Matrix (Fin k) (Fin k) ℝ), (∀ F, (W F).PosSemidef) ∧ (∀ i, (U i).PosSemidef) ∧ ∀ F i, S F i = (W F * U i).trace
noncomputable def psdRank {d : ℕ} (v : ι → Fin d → ℝ) : ℕ := sInf {k | ∃ b a, FacetForms v b a ∧ PsdFactorization (slack v b a) k}
structure GPRT : Prop where
  lower : ∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ), IsPolytope v → 5 ≤ psdRank v
  classes : ∃ (V : Fin 31 → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (∀ t, IsPolytope (v t) ∧ psdRank (v t) = 5) ∧
    (∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)) ∧ ∀ (κ : Type) [Fintype κ] (w : κ → Fin 4 → ℝ), IsPolytope w → psdRank w = 5 → ∃ t, CombEquiv (v t) w
theorem rank_larger (cited : GPRT) {T : Type} (V : T → Type) [∀ t, Fintype (V t)] (v : ∀ t, V t → Fin 4 → ℝ) (ne : ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)) :
    {t | ¬ ∀ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), IsPolytope w → CombEquiv (v t) w → 5 < psdRank w}.encard ≤ 31
theorem rank_of_unique (cited : GPRT) :
    (∃ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)) ∧
    ∀ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) → (∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)) →
      {t | ¬ ∀ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), IsPolytope w → CombEquiv (v t) w → 5 < psdRank w}.encard ≤ 31
```

Notes:

- Reader: STRONGER for both theorems. At most 31 types are left out, and the bound is for each realization of a type.
- `GPRT` is a hypothesis: the rank is at least 5 for each 4-polytope, and there are exactly 31 types for which it can be 5 (Gouveia, Pashkovich, Robinson and Thomas, J. Combin. Theory Ser. A 145 (2017), Theorem 4.1 and Section 1; read in arXiv:1506.00187). The paper cites the same source.
- `rank_of_unique` is the sentence on Theorem 1.1. `rank_larger` is the same for each family of 4-polytopes of pairwise different types.
- Not stated: that for the eleven types in the list of Shephard each realization has the rank 5. This is a citation.

### Sections 2 and 12: the definitions in their usual form

Printed text:

> A *projective map* of a polytope $P\subset\mathbb R^d$ is a map that is induced by a linear bijection of $\mathbb R^{d+1}$ and is defined at all points of $P$. [...] Two polytopes are *combinatorially equivalent*, or have the same *combinatorial type*, if their face lattices are isomorphic. [...]
>
> The slack ideal consists of all complex polynomials $h$ in the unknowns for which the product of $h$ and some monomial is in the ideal of the $6\times6$ minors of this matrix.

Status: proved. Lean: `UniquePolytopes.UsualForms.projIso_iff`, `UniquePolytopes.UsualForms.combEquiv_iff`, `UniquePolytopes.UsualForms.slack_iff_pow`, `UniquePolytopes.UsualForms.slack_agree` (file `UsualForms.lean`).

Formal text:

```lean
theorem projIso_iff {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : IsProjIso v w σ ↔
    ∃ g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)), (∀ x ∈ convexHull ℝ (Set.range v), (g (1, x)).1 ≠ 0) ∧ pm g '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) ∧ ∀ i, pm g (v i) = w (σ i)
theorem combEquiv_iff {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} (hv : IsPolytope v) (hw : IsPolytope w) :
    CombEquiv v w ↔ Nonempty ({F : Set (Fin d → ℝ) // IsExposed ℝ (convexHull ℝ (Set.range v)) F} ≃o {F : Set (Fin d → ℝ) // IsExposed ℝ (convexHull ℝ (Set.range w)) F})
theorem slack_iff_pow (K : Type*) [CommRing K] {V : Type} [Finite V] {d : ℕ} (v : V → Fin d → ℝ) (f : MvPolynomial (PT4.Slk.Pr v) K) :
    f ∈ PT4.Slk.slackIdeal K v ↔ ∃ k : ℕ, (∏ᶠ p : PT4.Slk.Pr v, (X p : MvPolynomial (PT4.Slk.Pr v) K)) ^ k * f ∈ PT4.Slk.minorIdeal K v
theorem slack_agree {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (f : MvPolynomial (PL.F2.NI v) ℂ) :
    f ∈ PL.F2.slackIdeal v ↔ rename (pairs hv) f ∈ PT4.Slk.slackIdeal ℂ v
```

Differences and notes:

- These theorems are not in the paper. They show that the Lean definitions, which are for lists of vertices, are the printed ones. A separate reader read the Lean statements, without comments and proofs, and compared them with the print: `projIso_iff`, `combEquiv_iff` and `slack_agree` SAME, `slack_iff_pow` STRONGER (each dimension and each commutative ring).
- `projIso_iff`: `IsProjIso` has one condition for each vertex. It is the same as a projective map that is defined at all points of the convex hull, takes it onto the other convex hull, and induces the given bijection of the vertices.
- `combEquiv_iff`: `CombEquiv` is the same as an isomorphism of the ordered sets of all exposed faces of the two convex hulls. The empty face and the whole polytope are in these sets.
- `slack_iff_pow`: the slack ideal of Proposition 12.25 (`PT4.Slk.slackIdeal`) is the saturation of the ideal of the minors by the product of all unknowns. `slack_agree`: over $\mathbb C$ it is the slack ideal of Proposition 12.9 (`PL.F2.slackIdeal`), up to the names of the facets.

## Statements that the second version of the paper adds

The numbers are the printed ones; the label in the source of the paper stands in parentheses. The file `SecondVersion.lean` imports the modules. "Statement reader" has the same meaning as above. No published theorem is a hypothesis of a theorem in this part. "Second reading": a reader saw only the Lean statements and their definitions, without comments and without the paper, and another reader compared this reading with the final text of version 2 of the paper. The words SAME, STRONGER and WEAKER have the same meaning as above; DIFFERENT means that the Lean statement is another one, and the note says how.

### Proposition 11.8 (`prop:degreeupper`): the degree of the least field, an upper bound

Printed text:

> Let $P$ be a projectively unique $d$-polytope with $N$ vertices. Then the degree over $\mathbb Q$ of the least field of realization of $P$ is at most $(2d+3)^{d(N-d-1)}$.
>
> For $d=4$ this is $11^{4(N-5)}$. So a projectively unique $4$-polytope with the least field $K$ has at least
> \[
> 5+\frac{\log\,[K:\mathbb Q]}{4\log 11}
> \]
> vertices.
>
> [...] If a system of polynomials of degree at most $D$ in $s$ unknowns has integer coefficients, then each coordinate of an isolated real solution is an algebraic number of degree at most $(2D+1)^s$ [HKLMT, Theorem 23]. The same bound holds for the degree of the field that all coordinates $c_1,\dots,c_s$ of the solution generate.

Status: proved. Lean: `UniquePolytopes.Degree.least_field_degree_printed` (file `Remarks/LeastFieldDegree.lean`), `UniquePolytopes.Degree.least_field_degree` (file `Remarks/LeastFieldDegree.lean`), `UniquePolytopes.Degree.small_field` (file `Remarks/LeastFieldDegree.lean`), `UniquePolytopes.Degree.vertices_ge` (file `Remarks/LeastFieldDegree.lean`), `UniquePolytopes.Degree.isolated_degree` (file `Remarks/LeastFieldDegree.lean`).

Formal text:

```lean
theorem least_field_degree_printed {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hu : ProjectivelyUnique v) :
    ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ (∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) ∧ finrank ℚ K ≤ (2 * d + 3) ^ (d * (Fintype.card ι - d - 1))
theorem least_field_degree {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hu : ProjectivelyUnique v) :
    ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ (∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) ∧ finrank ℚ K ≤ (2 * d + 2) ^ (d * (Fintype.card ι - d - 1))
theorem small_field {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hu : ProjectivelyUnique v) :
    ∃ L : IntermediateField ℚ ℝ, FiniteDimensional ℚ L ∧ finrank ℚ L ≤ (2 * d + 2) ^ (d * (Fintype.card ι - d - 1)) ∧ HasRealizationOver v L.toSubfield
theorem vertices_ge {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hu : ProjectivelyUnique v) (K : Subfield ℝ) (hK : ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) :
    finrank ℚ K ≤ 11 ^ (4 * (Fintype.card ι - 5)) ∧ 5 + Real.log (finrank ℚ K) / (4 * Real.log 11) ≤ Fintype.card ι
theorem isolated_degree (he : 1 ≤ e) (g : MvPolynomial σ ℚ) (hg : g.totalDegree ≤ e) (pos : ∀ x : σ → ℝ, 0 ≤ aeval x g) {a : σ → ℝ} (h0 : aeval a g = 0)
    (hi : ∀ᶠ x : σ → ℝ in 𝓝 a, aeval x g = 0 → x = a) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range a)) ∧ Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range a)) ≤ e ^ Fintype.card σ
```

Notes:

- Statement reader: `least_field_degree_printed` SAME. `isolated_degree` STRONGER.
- Second reading: `least_field_degree` STRONGER and `small_field` STRONGER: they have the base `2d+2` in place of `2d+3`. `small_field` gives some field with a realization and this degree, and does not name the least field. `least_field_degree_printed` follows from them.
- The proof of Proposition 11.8 in Lean differs from the print in one step: the bound for isolated solutions is proved, and the paper cites it.
- `vertices_ge`: the statement reader said WEAKER for this statement alone, because it does not say that the least field has finite degree over ℚ. `least_field_degree_printed` says it, and the two together are SAME.
- `HasRealizationOver v L`: the polytope with the vertex list `v` has a realization with all coordinates in the subfield `L` of ℝ. The least field `K` is given by its definition.
- `isolated_degree` is the bound for isolated real zeros for one polynomial `g ≥ 0` of degree at most `e`, with the bound `e^s`. For a system of polynomials of degree at most `D` take the sum of their squares and `e = 2D`; this step is not in the Lean statement. The paper cites a bound with the base `2D+1` for systems. It is proved here, so no published theorem is a hypothesis.

### Proposition 11.7 (`prop:degreecount`): many types with a least field of exponential degree

Printed text:

> There is a number $c_0>0$ with the following property. Let $0<\varepsilon\le1$. For all sufficiently large $N$ and for each integer $k$ with $0\le k\le c_0\varepsilon N$ there are at least $N^{(4-\varepsilon)N}$ combinatorial types of projectively unique $4$-polytopes with exactly $N$ vertices and with the least field of realization $\mathbb Q(2^{1/2^k})$. This field has degree $2^k$ over $\mathbb Q$.
>
> Here the bound for $N$ depends only on $\varepsilon$, and not on $k$. For $k=\lfloor c_0\varepsilon N\rfloor$ the degree is more than $2^{c_0\varepsilon N-1}$. With $\varepsilon=1$ this gives, for every sufficiently large $N$, a projectively unique $4$-polytope with exactly $N$ vertices whose least field of realization has degree more than $2^{c_0N-1}$.

Status: proved. Lean: `UniquePolytopes.Strength.degree_count` (file `Remarks/DegreeCount.lean`), `UniquePolytopes.Strength.finrank_two` (file `Remarks/DegreeCount.lean`), `UniquePolytopes.Strength.degree_count_large` (file `Remarks/DegreeCount.lean`), `UniquePolytopes.Strength.degree_large` (file `Remarks/DegreeCount.lean`), `UniquePolytopes.Strength.degree_count_field` (file `Remarks/DegreeCount.lean`), `UniquePolytopes.PrintedForms.degree_count_floor` (file `Remarks/DegreeCountFloor.lean`).

Formal text:

```lean
theorem degree_count : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ i : ℕ, (i : ℝ) ≤ c₀ * ε * N →
    ∃ (k : ℕ) (V : Fin k → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ Fintype.card (V t) = N ∧
        ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ ℚ⟮(2 : ℝ) ^ (1 / 2 ^ i : ℝ)⟯.toSubfield ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t')
theorem finrank_two (i : ℕ) : finrank ℚ (ℚ⟮(2 : ℝ) ^ (1 / 2 ^ i : ℝ)⟯.toSubfield) = 2 ^ i
theorem degree_count_large : ∃ c₀ : ℝ, 0 < c₀ ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ i : ℕ, (i : ℝ) ≤ c₀ * ε * N →
      ∃ (k : ℕ) (V : Fin k → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
        (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ Fintype.card (V t) = N ∧
          ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ ℚ⟮(2 : ℝ) ^ (1 / 2 ^ i : ℝ)⟯.toSubfield ≤ L) ∧
        ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t')) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ (2 : ℝ) ^ (c₀ * ε * N - 1) < finrank ℚ K ∧
      ∃ (k : ℕ) (V : Fin k → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
        (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ Fintype.card (V t) = N ∧
          ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ K ≤ L) ∧
        ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t')
theorem degree_large : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (K : Subfield ℝ), Challenge.IsPolytope v ∧ Challenge.ProjectivelyUnique v ∧ Fintype.card V = N ∧
      FiniteDimensional ℚ K ∧ (∀ L : Subfield ℝ, Challenge.HasRealizationOver v L ↔ K ≤ L) ∧ (2 : ℝ) ^ (c₀ * N - 1) < finrank ℚ K
theorem degree_count_field (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ (2 : ℝ) ^ (c * N) ≤ finrank ℚ K ∧
    ∃ (k : ℕ) (V : Fin k → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ Fintype.card (V t) = N ∧
        ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ K ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t')
noncomputable def rootField (k : ℕ) : Subfield ℝ := ℚ⟮(2 : ℝ) ^ (1 / 2 ^ k : ℝ)⟯.toSubfield
def ManyTypes (ε : ℝ) (N : ℕ) (K : Subfield ℝ) : Prop :=
  ∃ (n : ℕ) (V : Fin n → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ n ∧
    (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ Fintype.card (V t) = N ∧
      ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ K ≤ L) ∧
    ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t')
theorem degree_count_floor : ∃ c₀ : ℝ, 0 < c₀ ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (∀ k : ℕ, (k : ℝ) ≤ c₀ * ε * N → ManyTypes ε N (rootField k) ∧ finrank ℚ (rootField k) = 2 ^ k) ∧
      ∀ k : ℕ, k = ⌊c₀ * ε * N⌋₊ → ManyTypes ε N (rootField k) ∧ finrank ℚ (rootField k) = 2 ^ k ∧
        (2 : ℝ) ^ (c₀ * ε * N - 1) < finrank ℚ (rootField k)) ∧
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k : ℕ, k = ⌊c₀ * N⌋₊ →
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), Challenge.IsPolytope v ∧ Challenge.ProjectivelyUnique v ∧ Fintype.card V = N ∧
        (∀ L : Subfield ℝ, Challenge.HasRealizationOver v L ↔ rootField k ≤ L) ∧
        finrank ℚ (rootField k) = 2 ^ k ∧ (2 : ℝ) ^ (c₀ * N - 1) < finrank ℚ (rootField k)
```

Notes:

- Statement reader: `degree_count` with `finrank_two` SAME. `degree_count_field` SAME, for an earlier wording; it also gives $N^{(4-\varepsilon)N}$ types for one field.
- The two sentences after the proposition are `degree_count_large` (with $k=\lfloor c_0\varepsilon N\rfloor$; the number `c₀` is that of the proposition) and `degree_large` (with $\varepsilon=1$). `degree_count_large` is also the text of Section 1 on many types with one common least field of degree more than $2^{c_0\varepsilon N-1}$. A separate AI reader compared these two theorems with the print, without the proofs. `degree_large`: FAITHFUL. `degree_count_large`: FAITHFUL for the first printed sentence and for the sentence of Section 1, and only on a smaller scope for the second printed sentence, because it does not name the field $\mathbb Q(2^{1/2^k})$ with $k=\lfloor c_0\varepsilon N\rfloor$ and its degree. `degree_count_floor` has the full text.
- `degree_count_floor` (file `Remarks/DegreeCountFloor.lean`) has the proposition and the three sentences after it with one number `c₀`: for $k=\lfloor c_0\varepsilon N\rfloor$ the field is `rootField k`, that is $\mathbb Q(2^{1/2^k})$, its degree is $2^k$, and this is more than $2^{c_0\varepsilon N-1}$. `ManyTypes ε N K` says that at least $N^{(4-\varepsilon)N}$ types have the least field `K`. A separate AI reader compared it with the print, without the proof: FAITHFUL, with no difference that weakens the printed text.
- `degree_count_field` has each $\varepsilon>0$ and a degree of at least `2 ^ (c * N)` with some number `c > 0`; its reader compared it with an earlier wording.
- The bound `N0` depends only on `ε`. The printed `k` is `i` in Lean.
- The declarations of `Remarks/DegreeCountSteps.lean` are also in `Remarks/DenseSystem.lean` and `Remarks/ManyTypesPerField.lean`. They are repeated under another name, so that these theorems can be imported together with the other modules of this folder.

### Lemma 12.15 (`lem:normal`): normalized systems and classes of realizations over local rings

Printed text:

> Let $P$ be a $4$-polytope that is not a pyramid, with a choice of the five vertices and of the tree. The solutions over $A$ of the normalized system with the residue $p$ correspond bijectively and naturally to the classes of $A$-realizations of $P$. The class of a solution is the class of its vectors.

Status: proved. Lean: `PT4.Ger.norm_iso` (file `Library/LocalStructure/NormalizedSystem.lean`), and `PT4.LocSys.class_of_vectors` (file `Library/LocalSystems/ClassOfVectors.lean`) for the last sentence.

Formal text:

```lean
structure Loc (A : Type) [CommRing A] [Algebra ℝ A] where
  π : A →ₐ[ℝ] ℝ
  unt : ∀ a, π a ≠ 0 → IsUnit a
structure Norm (v : V → Fin d → ℝ) (a : Fac v → Fin (d + 1) → ℝ) (b : Fin (d + 1) → V) (T : SimpleGraph (V ⊕ Fac v)) : Prop where
  nn : ∀ Z i, 0 ≤ a Z ⬝ᵥ hz (v i)
  inc : ∀ Z i, a Z ⬝ᵥ hz (v i) = 0 ↔ i ∈ Z.1
  ind : (Matrix.of fun s => hz (v (b s))).det ≠ 0
  sub : T ≤ graph v
  tree : T.IsTree
theorem norm_iso (hv : IsPolytope v) (N : Norm v a b T) : ∃ f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zl (nsys v a b T) (npt v a) L → Def L v,
    (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L)) ∧
    ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zl (nsys v a b T) (npt v a) LA),
      dmap φ hφ v (f A LA x) = f B LB (zlMap (nsys v a b T) (npt v a) φ hφ x)
```

Notes:

- Second reading: `norm_iso` STRONGER than the first printed sentence, `class_of_vectors` STRONGER than the whole lemma. The dimension is any `d`, and "not a pyramid" is replaced by the choice of the vertices and of the spanning tree.
- The statement of `norm_iso` gives a natural bijection, but it does not say that the class of a solution is the class of its vectors. `class_of_vectors` says it. Both are STRONGER than the printed text in one point: the dimension is any `d`.

```lean
theorem class_of_vectors [Finite V] (hv : IsPolytope v) (N : Norm v a b T) :
    ∃ h : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (x : Zl (nsys v a b T) (npt v a) L), AReal L v (vc x.1),
      (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective fun x : Zl (nsys v a b T) (npt v a) L => (Quotient.mk _ ⟨vc x.1, h A L x⟩ : Def L v)) ∧
      ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zl (nsys v a b T) (npt v a) LA),
        dmap φ hφ v (Quotient.mk _ ⟨vc x.1, h A LA x⟩ : Def LA v) = (Quotient.mk _ ⟨vc (zlMap (nsys v a b T) (npt v a) φ hφ x).1, h B LB _⟩ : Def LB v)
```

- In the file `v : V → Fin d → ℝ` is the vertex list, `V` is finite, and `a`, `b`, `T` are the forms, the chosen vertices and the tree. `Loc A` is a commutative ℝ-algebra with a residue map to ℝ such that each element with a residue that is not 0 is a unit. `Def L v` is the set of the classes of `A`-realizations of `v`.

### Lemma 12.16 (`lem:yoneda`): from local rings to local isomorphism

Printed text:

> Let $G$ at $p$ and $H$ at $q$ be as in the definition of locally isomorphic. Suppose that for all $A$ there are natural bijections $\Phi$ from the solutions of $G$ over $A$ with the residue $p$ to the solutions of $H$ over $A$ with the residue $q$. Then $G$ at $p$ and $H$ at $q$ are locally isomorphic.

Status: proved. Lean: `PT4.Ger.locIso_of` (file `Library/LocalStructure/LocalIsomorphism.lean`).

Formal text:

```lean
def Zl {σ κ : Type} (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) : Type :=
  {x : σ → A // (∀ s, L.π (x s) = p s) ∧ ∀ k, aeval x (G k) = 0}
def LocIso {σ κ τ l : Type} (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) (H : l → MvPolynomial τ ℝ) (q : τ → ℝ) : Prop :=
  ∃ (D : MvPolynomial σ ℝ) (N : τ → MvPolynomial σ ℝ) (E : MvPolynomial τ ℝ) (M : σ → MvPolynomial τ ℝ),
    aeval p D ≠ 0 ∧ aeval q E ≠ 0 ∧ (∀ j, aeval p (N j) = q j * aeval p D) ∧ (∀ i, aeval q (M i) = p i * aeval q E) ∧
    (∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : σ → B) (u : B), (∀ k, aeval x (G k) = 0) → aeval x D * u = 1 →
      (∀ k, aeval (fun j => aeval x (N j) * u) (H k) = 0) ∧
      ∃ w, aeval (fun j => aeval x (N j) * u) E * w = 1 ∧ ∀ i, aeval (fun j => aeval x (N j) * u) (M i) * w = x i) ∧
    ∀ (B : Type) [CommRing B] [Algebra ℝ B] (y : τ → B) (w : B), (∀ k, aeval y (H k) = 0) → aeval y E * w = 1 →
      (∀ k, aeval (fun i => aeval y (M i) * w) (G k) = 0) ∧
      ∃ u, aeval (fun i => aeval y (M i) * w) D * u = 1 ∧ ∀ j, aeval (fun i => aeval y (M i) * w) (N j) * u = y j
theorem locIso_of {σ κ τ l : Type} [Finite σ] [Finite κ] [Finite τ] [Finite l] {G : κ → MvPolynomial σ ℝ} {p : σ → ℝ} (hp : ∀ k, aeval p (G k) = 0)
    {H : l → MvPolynomial τ ℝ} {q : τ → ℝ} (hq : ∀ k, aeval q (H k) = 0)
    (f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zl G p L → Zl H q L)
    (hf : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L))
    (hn : ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zl G p LA),
      zlMap H q φ hφ (f A LA x) = f B LB (zlMap G p φ hφ x)) : LocIso G p H q
```

Notes:

- Statement reader: SAME.
- `Zl G p L` is the set of the solutions of `G` over `A` with the residue `p`. `LocIso` is the printed relation "locally isomorphic", for each commutative ℝ-algebra.

### Theorem 12.13 (`thm:local`): local structure near a realization

Printed text:

> (a) Let $g_1,\dots,g_r$ be polynomials in $n$ unknowns with rational coefficients, and let $c\in\mathbb R^n$ be an isolated point of the set of their real common zeros. For each $N$ there is a projectively unique $4$-polytope with more than $N$ vertices, not a pyramid, such that for each choice of the five vertices and of the tree the normalized system at $p$ is locally isomorphic to the system $g_1=\dots=g_r=0$ at $c$.
>
> (b) Conversely, let $P$ be a projectively unique $4$-polytope that is not a pyramid. Each normalized system of $P$ at $p$ is locally isomorphic to a system of polynomials with rational coefficients at an isolated point of its set of real zeros.

Status: proved. Lean: `PT4.Ger.germ_zero` (file `Remarks/LocalStructure.lean`), `PT4.Ger.germ_conv` (file `Remarks/LocalStructure.lean`); and `Theorem_12_13_a`, `Theorem_12_13_b` in `Challenge.lean` (proved in `Solution.lean`). The form of Section 1 is in the next entry.

Formal text:

```lean
theorem germ_zero {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : IsoZ g c) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
    ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧ (∀ a, Supp v a → ∃ b T, Norm v a b T) ∧
    ∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun j => map (algebraMap ℚ ℝ) (g j)) c
theorem germ_conv {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v) : ∃ (n r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ), IsoZ g c ∧
    ∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun j => map (algebraMap ℚ ℝ) (g j)) c
```

In `Challenge.lean`:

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

Notes:

- Statement reader, for `germ_zero` and `germ_conv`: (a) SAME. (b) STRONGER: one rational system serves all choices of the forms, of the five vertices and of the tree.
- `Norm v a b T` is a choice of the forms, of the five vertices and of the tree. `germ_zero` says also that such a choice exists for each choice of the forms. In `germ_conv` "not a pyramid" is used only for this existence, so it is not a hypothesis.
- The proof of `germ_zero` in Lean is the printed one: Lemma 12.20, Proposition 12.23, the polytope $P(\mathcal C)$ of Theorem 10.2 for the printed set $\mathcal C_0$, and Proposition 12.19. See the entries of these results and of the polytope of an isolated zero below.
- `Theorem_12_13_a` and `Theorem_12_13_b` have all their definitions in `Challenge.lean`. `AreFormVectors v a`: `a` is a choice of the forms. `IsNormalization v a b T`: a choice of the forms, of the five vertices and of the tree. `normalizedSystem` and `basePoint` are the system and the point $p$. The facets are the faces of dimension 3 there and the maximal proper faces in `germ_zero`; for a polytope they are the same (`facet_eq` in `Solution.lean`). Part (b) has the printed order: for each choice there is a system of rational polynomials. Both parts say also that there is a normalization for each choice of the forms. The paper allows denominators that divide a power of $D$; in Lean the denominator is $D$, and one can take the power in place of $D$. No separate reader has compared these two statements with the print.

### Section 1: the theorem on local structure, and the example after it

Printed text:

> Let $c$ be an isolated point of the set of real zeros of a system of polynomials with rational coefficients. Then there are infinitely many types of projectively unique $4$-polytopes, not pyramids, whose normalized equations at $P$ are locally isomorphic to this system at $c$. Conversely, the normalized equations of each projectively unique $4$-polytope that is not a pyramid are locally isomorphic to such a system.
>
> [...] For example, the equation $y^2=0$ has one real solution, and this solution is double. By the theorem there are infinitely many types of projectively unique $4$-polytopes whose normalized equations are locally isomorphic to this equation at $0$.

Status: proved. Lean: `UniquePolytopes.PrintedForms.local_structure`, `UniquePolytopes.PrintedForms.double_point` (file `Remarks/PrintedLocalStructure.lean`).

Formal text:

```lean
theorem local_structure :
    (∀ {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ), IsoZ g c →
      InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ¬ IsPyramid v ∧ (∀ a, Supp v a → ∃ b T, Norm v a b T) ∧
        ∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun j => map (algebraMap ℚ ℝ) (g j)) c) ∧
    ∀ {V : Type} [Fintype V] (v : V → Fin 4 → ℝ), IsPolytope v → ProjectivelyUnique v → ¬ IsPyramid v →
      (∀ a, Supp v a → ∃ b T, Norm v a b T) ∧
      ∃ (n r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ), IsoZ g c ∧
        ∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun j => map (algebraMap ℚ ℝ) (g j)) c
theorem double_point : InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ¬ IsPyramid v ∧ (∀ a, Supp v a → ∃ b T, Norm v a b T) ∧
    ∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun _ : Fin 1 => (X 0 : MvPolynomial (Fin 1) ℝ) ^ 2) (fun _ => 0)
```

Notes:

- A separate AI reader compared the two theorems with the print, without the proofs. `local_structure`: FAITHFUL. `double_point`: FAITHFUL, with the scope that "this equation" is $y^2=0$ in one unknown at $0$; the reader had only the last sentence of the print, without the sentence with the equation. The theorem says also "not pyramids".
- "Infinitely many types" is a sequence of such polytopes, no two of them combinatorially equivalent (`InfinitelyManyTypes` of `Challenge.lean`). `Supp v a`: `a` is a choice of the forms of the facets. `Norm v a b T`: `b` is a choice of the five vertices and `T` of the tree. `nsys v a b T` is the normalized system, `npt v a` is the point of the polytope, `IsoZ g c` says that `c` is an isolated real zero of the system `g`, and `LocIso` is "locally isomorphic".
- The isomorphism is there for each choice of the forms, of the five vertices and of the tree, and such a choice exists. In the converse one system serves for all choices.
- The theorems follow from `germ_zero` and `germ_conv` of the entry before.

### Corollary 12.14 (`cor:order`): flexes of exact order

Printed text:

> (a) For all $m\ge1$ and $N$ there is a projectively unique $4$-polytope with rational vertices and with more than $N$ vertices, not a pyramid, whose normalized systems at $p$ are locally isomorphic to the equation $y^m=0$ at $0$.
>
> (b) Let $k\ge1$. A polytope as in (a) with $m=k+1$ has a nontrivial first-order flex that extends up to order $k$, and none of its nontrivial first-order flexes extends up to order $k+1$.

Status: proved. Lean: `PT4.Ger.germ_pow` (file `Remarks/LocalStructure.lean`), `PT4.Ger.flex_order_locIso` (file `Remarks/FlexOrder.lean`), `PT4.Ger.flex_order` (file `Remarks/FlexOrder.lean`).

Formal text:

```lean
structure Fam {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (a : Fac v → Fin (d + 1) → ℝ) (k : ℕ) (x : V → Fin (d + 1) → ℝ[X]) (α : Fac v → Fin (d + 1) → ℝ[X]) : Prop where
  x0 : ∀ i j, (x i j).coeff 0 = hz (v i) j
  a0 : ∀ Z j, (α Z j).coeff 0 = a Z j
  inc : ∀ Z i, i ∈ Z.1 → Polynomial.X ^ (k + 1) ∣ ∑ j, α Z j * x i j
def Triv {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (a : Fac v → Fin (d + 1) → ℝ) (ξ : V → Fin (d + 1) → ℝ) (η : Fac v → Fin (d + 1) → ℝ) : Prop :=
  ∃ (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (s : V → ℝ) (t : Fac v → ℝ), (∀ i, ξ i = A *ᵥ hz (v i) + s i • hz (v i)) ∧ ∀ Z, η Z = -(a Z ᵥ* A) + t Z • a Z
theorem germ_pow (m : ℕ) (hm : 1 ≤ m) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧
    (∀ i k, ∃ q : ℚ, v i k = q) ∧ PowRep v m ∧ (∀ a, Supp v a → ∃ b T, Norm v a b T) ∧
    (∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun _ : Unit => (X () : MvPolynomial Unit ℝ) ^ m) fun _ => 0) ∧
    ∀ k, 1 ≤ k → m = k + 1 → ∀ a, Supp v a → (∃ x α, Fam v a k x α ∧ ¬ Triv v a (fun i j => (x i j).coeff 1) fun Z j => (α Z j).coeff 1) ∧
      ∀ x α, Fam v a (k + 1) x α → Triv v a (fun i j => (x i j).coeff 1) fun Z j => (α Z j).coeff 1
theorem flex_order_locIso {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : IsPolytope v) (hnp : ¬ PT4FlagP.IsPyramid v) {k : ℕ} (hk : 1 ≤ k) {a : Fac v → Fin 5 → ℝ} {b : Fin 5 → V} {T : SimpleGraph (V ⊕ Fac v)} (N : Norm v a b T)
    (h : LocIso (nsys v a b T) (npt v a) (fun _ : Unit => (MvPolynomial.X () : MvPolynomial Unit ℝ) ^ (k + 1)) fun _ => 0) {a' : Fac v → Fin 5 → ℝ} (ha : Supp v a') :
    (∃ x α, Fam v a' k x α ∧ ¬ Triv v a' (fun i j => (x i j).coeff 1) fun Z j => (α Z j).coeff 1) ∧
    ∀ x α, Fam v a' (k + 1) x α → Triv v a' (fun i j => (x i j).coeff 1) fun Z j => (α Z j).coeff 1
theorem flex_order {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : IsPolytope v) (hnp : ¬ PT4FlagP.IsPyramid v) {k : ℕ} (hk : 1 ≤ k) (h : PowRep v (k + 1)) {a : Fac v → Fin 5 → ℝ} (ha : Supp v a) :
    (∃ x α, Fam v a k x α ∧ ¬ Triv v a (fun i j => (x i j).coeff 1) fun Z j => (α Z j).coeff 1) ∧
    ∀ x α, Fam v a (k + 1) x α → Triv v a (fun i j => (x i j).coeff 1) fun Z j => (α Z j).coeff 1
```

Notes:

- Statement reader: (a) SAME for the final print: `germ_pow` has the rational vertices as the clause on `ℚ`. For (b), `flex_order` SAME, and `germ_pow` alone is WEAKER if (b) is read for each polytope as in (a). `flex_order` is the general form. Its hypothesis `PowRep v (k + 1)` says that the classes of realizations over all local rings are, naturally, the solutions of $y^{k+1}=0$.
- `flex_order_locIso` is (b) with the printed hypothesis: a normalized system is locally isomorphic to $y^{k+1}=0$ at $0$. One normalized system is enough. The theorem follows from `flex_order`, because `powRep_of_locIso` gives `PowRep v (k + 1)` from this hypothesis. A separate AI reader compared `flex_order_locIso` with the print, without the proof: FAITHFUL. The theorem is more general than the print: it asks nothing about rational vertices, projective uniqueness or the number of vertices. That such polytopes exist is part (a) and is not in this theorem.
- `Fam v a k x α`: a family of vectors and forms that solves the incidence equations modulo $t^{k+1}$. `Triv`: the trivial first-order flexes.

### Lemma 12.17 (`lem:four`): facets with four vertices

Printed text:

> Let $\mathcal C$ satisfy (G1) and (G2), let all caps in $\mathcal C$ be rigid, and let no hole cell be in the first or the last column or row. Suppose also:
>
> (X) if the ends $s,s'$ of a grid edge are in the holes of two different caps $w,w'$, then $w'>0$ at the point of this edge where $w=0$.
>
> Then each facet of $P(\mathcal C)$ that is not the facet of an open cell has exactly four vertices.

Status: proved. Lean: `PT4.LocSys.four_vertices` (folder `Library/LocalSystems/`).

Formal text:

```lean
theorem four_vertices (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (caps : ∀ w ∈ C, IsCap w)
    (h1 : G1 n m x z C) (h2 : G2 n m x z C) (hb : NoBorder n m x z C) (hX : CondX n m x z C) (hn : 0 < n) (hm : 0 < m)
    {p : Name n m C → Fin 4 → ℝ} (hp : IsP n m x z C p) {Z : Set (Name n m C)} (hZ : IsFacet p Z) :
    (∃ t < n, ∃ r < m, Opn x z C t r ∧ Z = {i | fun_ n m x z C i (x t) (z r) = 0}) ∨ Z.ncard = 4
```

Notes:

- Second reading: STRONGER. The rigidity of the caps and $n,m\ge5$ are not assumed. The polytope is each `p` with `IsP`; this condition contains the facets of the open cells, which the print has from Lemma 8.1.
- Two steps of the proof differ from the print; the comment in `Library/LocalSystems/FourVertices.lean` names them.
- The hypotheses are the printed ones, with (X) for each pair of neighbouring cells of a row or of a column. The facets are the sets `Z` with `IsFacet p Z`.

### Lemma 12.18 (`lem:foursys`): facets of an arithmetic system

Printed text:

> For an arithmetic system with (A5) each facet of $P(\mathcal C)$ that is not the facet of an open cell has exactly four vertices.

Status: proved. Lean: `PT4.LocSys.four_vertices_system`, `PT4.LocSys.exists_union` (file `Library/LocalSystems/PrintedCaps.lean`).

Formal text:

```lean
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ C : Finset Ell}
theorem four_vertices_system (hs : System N1 M1 Y C₁) (h5 : A5 N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) {p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ}
    (hp : IsP (nn N1 Y) (mm M1) (col N1 Y) row C p) {Z : Set (Name (nn N1 Y) (mm M1) C)} (hZ : IsFacet p Z) :
    (∃ t < nn N1 Y, ∃ r < mm M1, Opn (col N1 Y) row C t r ∧ Z = {i | fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i (col N1 Y t) (row r) = 0}) ∨ Z.ncard = 4
theorem exists_union (hs : System N1 M1 Y C₁) : ∃ C : Finset Ell, ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁
```

Notes:

- Second reading: SAME.
- The set $\mathcal C_0$ is the printed one, `PT4.PapForm.C0`. The hypothesis `hC` says that `C` is its union with $\mathcal C_1$; `exists_union` shows that this finite set exists. There is no condition on $Y$.
- `four_vertices_numbers` (file `Library/LocalSystems/FourVerticesSystem.lean`) is the same statement for the set `PT4.PapLay.C0`, in which the rows of the caps $D'_x$ depend on the number of the column $x$. No other entry of Section 12 uses that set.
- `System` is the definition of an arithmetic system, and `A5` is (A5).

### Proposition 12.19 (`prop:local`): classes of realizations and families of points

Printed text:

> Let an arithmetic system with (A5) be given, and let $P(\mathcal C)$ be the polytope of Theorem 10.2. The classes of $A$-realizations of $P(\mathcal C)$ correspond bijectively and naturally to the families $(\alpha_x)_{x\in Y}$ of points $\alpha_x\in A^2$ with the residues $(x,x^2)$ that satisfy the following condition, where $\alpha_k=(k,k^2)$ for the integer columns $k$:
> \[\tag{12.14}
> \text{for each $w\in\mathcal C_1$ there is a function $F_w=f+g\in\mathcal F_A$ with the residue $w$ and with $f(\alpha_x)+g(z)=0$ at all rim cells $(x,z)$ of $w$.}
> \]

Status: proved. Lean: `PT4.LocSys.local_correspondence`, `PT4.LocSys.exists_polytope` (file `Library/LocalSystems/SystemCorrespondence.lean`).

Formal text:

```lean
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ C : Finset Ell}
theorem local_correspondence (hs : System N1 M1 Y C₁) (h5 : A5 N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) {p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ} (hp : IsP (nn N1 Y) (mm M1) (col N1 Y) row C p) :
    ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Fam N1 M1 Y C₁ L → Def L p,
      (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
      ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (α : Fam N1 M1 Y C₁ LA),
        F B LB (famMap φ hφ α) = dmap φ hφ p (F A LA α)
theorem exists_polytope (hs : System N1 M1 Y C₁) (h5 : A5 N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) : ∃ p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p
```

Notes:

- Second reading: SAME: the set $\mathcal C_0$, the families, the condition (12.14), the classes, "bijective" and "natural" agree.
- The set $\mathcal C_0$ is the printed one, `PT4.PapForm.C0`. The hypothesis `hC` says that `C` is its union with $\mathcal C_1$; `exists_union` in `Library/LocalSystems/PrintedCaps.lean` shows that this finite set exists, and `exists_polytope` that the polytope $P(\mathcal C)$ exists. There is no condition on $Y$.
- `local_correspondence_numbers` (file `Library/LocalSystems/LocalCorrespondence.lean`) is the same statement for the set `PT4.PapLay.C0`, in which the rows of the caps $D'_x$ depend on the number of the column $x$. No other entry of Section 12 uses that set.
- One step of the proof differs from the print: that the points depend only on the class. Lean compares the values at four rows and at four pairs of neighbouring integer columns.
- `Fam N1 M1 Y C₁ L` is the set of the families with (12.14), `Def L p` is the set of the classes of A-realizations. The bijection goes from the families to the classes.

### Lemma 12.20 (`lem:nform`): linear equations and squares

Printed text:

> There are a system $G$ and a real zero $\zeta$ of it with the following properties. The unknowns are $p_1,\dots,p_m$ and $r_a$ for the elements $a$ of a set $S\subset\{1,\dots,m\}$. The equations are $r_a=\frac12p_a^2$ for $a\in S$ and finitely many linear equations with integer coefficients. The solutions of $G$ over $A$ with the residue $\zeta$ correspond bijectively and naturally to the solutions of $g_1=\dots=g_r=0$ over $A$ with the residue $c$, and $\zeta$ is an isolated real zero of $G$. At $\zeta$ we have $p_a>2$ for all $a$, no $p_a$ is an integer, and for $a\in S$ none of the numbers
> \[\tag{12.16}
> 2p_a,\quad r_a,\quad r_a\pm p_a,\quad r_a\pm2p_a
> \]
> is an integer.

Status: proved. Lean: `PT4.LocSys.square_form` (folder `Library/LocalSystems/`).

Formal text:

```lean
theorem square_form {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : IsoZ g c) :
    ∃ (I K : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype K) (G : NSys I K) (ζ : I → ℝ) (ρ : {a // a ∈ G.S} → ℝ), G.Sol ζ ρ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ (p : I → ℝ) (r : {a // a ∈ G.S} → ℝ), G.Sol p r → (∀ a, |p a - ζ a| < ε) → p = ζ ∧ r = ρ) ∧
      (∀ a, 2 < ζ a ∧ NI (ζ a)) ∧
      (∀ a : {a // a ∈ G.S}, NI (2 * ζ a) ∧ NI (ρ a) ∧ NI (ρ a + ζ a) ∧ NI (ρ a - ζ a) ∧ NI (ρ a + 2 * ζ a) ∧ NI (ρ a - 2 * ζ a)) ∧
      (∀ L : Subfield ℝ, (∀ i, c i ∈ L) → ∀ a, ζ a ∈ L) ∧
      ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → G.Zs ζ ρ L,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
          F B LB (zrMap g c φ hφ x) = G.zsMap ζ ρ φ hφ (F A LA x)
```

Notes:

- Second reading: STRONGER, by the additional conclusion in the next note.
- The system in the Lean proof is another one: its unknowns come from all monomials up to a degree, and the printed proof takes the results of a computation of the polynomials.
- `IsoZ g c` says that c is an isolated real zero of g. The theorem has one more conclusion: each field that contains the coordinates of c contains the numbers ζ.

### Lemma 12.21 (`lem:norim`): caps with only the named rim cells

Printed text:

> Let a finite set of columns be given.
>
> (a) For each choice of $x_1,\dots,x_4$ there is an integer $B\ge2$ for which the rim of (12.17) has only the eight named cells.
>
> (b) Suppose that each of the two numbers $h+r-p-1$ and $h+r+p-1$ is not a column or is one of the four named columns. Then there are integers $\mu,\nu$ with $\nu>0$ and $2\nu<\mu<3\nu$ for which the rim of the translate of (12.19) by $h$ has only the eight named cells.
>

Status: proved. Lean: `PT4.LocSys.chordB_rim`, `PT4.LocSys.squareB_rim` (folder `Library/LocalSystems/`).

Formal text:

```lean
theorem chordB_rim (S : Finset ℝ) {x₁ x₂ x₃ x₄ : ℝ} (h13 : x₁ < x₃) (h34 : x₃ < x₄) (hs : x₁ + x₂ = x₃ + x₄) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ d : ℤ, ∀ x ∈ S, ∀ z : ℤ, (chordB x₁ x₂ x₄ d B).F x z = 0 →
      ((x = x₁ ∨ x = x₂) ∧ ((z : ℝ) = d + 1 ∨ (z : ℝ) = d - 1)) ∨ ((x = x₃ ∨ x = x₄) ∧ ((z : ℝ) = d + B ∨ (z : ℝ) = d - B))
theorem squareB_rim (S : Finset ℝ) {p h : ℝ} (hp : 2 < p)
    (c1 : h + p ^ 2 / 2 - p - 1 ∈ S → h + p ^ 2 / 2 - p - 1 ∈ ({h - 1, h + p ^ 2 / 2 + 1, h + p + 1, h + 1 - p} : Set ℝ))
    (c2 : h + p ^ 2 / 2 + p - 1 ∈ S → h + p ^ 2 / 2 + p - 1 ∈ ({h - 1, h + p ^ 2 / 2 + 1, h + p + 1, h + 1 - p} : Set ℝ)) :
    ∃ μ ν : ℤ, 0 < ν ∧ 2 * ν < μ ∧ μ < 3 * ν ∧ ∀ d : ℤ, ∀ x ∈ S, ∀ z : ℤ, (squareB p h d μ ν).F x z = 0 →
      ((x = h - 1 ∨ x = h + p ^ 2 / 2 + 1) ∧ ((z : ℝ) = d + b2 μ ν ∨ (z : ℝ) = d - b2 μ ν)) ∨ (x = h + p + 1 ∧ ((z : ℝ) = d + b3 μ ν ∨ (z : ℝ) = d - b3 μ ν)) ∨
        (x = h + 1 - p ∧ ((z : ℝ) = d + b1 μ ν ∨ (z : ℝ) = d - b1 μ ν))
```

Notes:

- Second reading: `chordB_rim` SAME for (a): "only the eight named cells" is stated as an inclusion. `squareB_rim` STRONGER for (b): `h` is a real number. One choice of the numbers serves for all integer centres `d`.
- The proof of (b) is the printed one: first $\nu=1$, where the number is between two neighbouring squares, and then a residue class of pairs. The proof of (a) differs in the step modulo a prime: it uses the sum of the squares, and the print counts the points of a conic.
- The rows are all integers, and the numbers do not depend on the centre d.

### Lemma 12.22 (`lem:arithA`): arithmetic over a local ring

Printed text:

> Let all caps have only their named rim cells.
>
> (a) The cap (12.17) can be lifted if and only if $\alpha_{x_2}-\alpha_{x_1}$ and $\alpha_{x_4}-\alpha_{x_3}$ are multiples of each other. If the four columns are good, this means $x_1'+x_2'=x_3'+x_4'$.
>
> (b) If $s$ is not an integer, and the caps for $\{j-1,s+1\},\{j,s\}$ can be lifted for three integers $j<s$, then there is $s'\in A$ such that $s$ and $s+1$ are good with the values $s'$ and $s'+1$.
>
> (c) Let $x$ be a column, and let $y,y_1,y_2$ and $\bar y,\bar y_1,\bar y_2$ be good columns with $y\ne\bar y$, $x+y=y_1+y_2$ and $x+\bar y=\bar y_1+\bar y_2$. If the caps for $\{x,y\},\{y_1,y_2\}$ and for $\{x,\bar y\},\{\bar y_1,\bar y_2\}$ can be lifted and $y_1'+y_2'-y'=\bar y_1'+\bar y_2'-\bar y'$, then $x$ is good with this value.
>
> (d) Let $h+r+1$, $h+p+1$, $h+1-p$ be good with the values $h+r'+1$, $h+p'+1$, $h+1-p'$. The translate of (12.19) by $h$ can be lifted if and only if $r'=\frac12p'^2$.
>

Status: proved. Lean: `PT4.LocSys.chord_lift`, `PT4.LocSys.good_mult`, `PT4.LocSys.new_good`, `PT4.LocSys.new_mult`, `PT4.LocSys.sum_good`, `PT4.LocSys.sum_mult`, `PT4.LocSys.square_lift` (folder `Library/LocalSystems/`).

Formal text:

```lean
theorem chord_lift (L : Loc A) {cols rows : Set ℝ} {α : ℝ → A × A} {x₁ x₂ x₃ x₄ d B : ℝ} (h13 : x₁ < x₃) (h34 : x₃ < x₄) (hs : x₁ + x₂ = x₃ + x₄) (hB : 1 < B)
    (c₁ : x₁ ∈ cols) (c₂ : x₂ ∈ cols) (c₃ : x₃ ∈ cols) (c₄ : x₄ ∈ cols) (r₁ : d + 1 ∈ rows) (r₂ : d + B ∈ rows)
    (e₁ : ResP L α x₁) (e₂ : ResP L α x₂) (e₃ : ResP L α x₃) (e₄ : ResP L α x₄)
    (named : ∀ x ∈ cols, ∀ z ∈ rows, (chordB x₁ x₂ x₄ d B).F x z = 0 → ((x = x₁ ∨ x = x₂) ∧ (z = d + 1 ∨ z = d - 1)) ∨ ((x = x₃ ∨ x = x₄) ∧ (z = d + B ∨ z = d - B))) :
    Lifts L cols rows α (chordB x₁ x₂ x₄ d B) ↔ Mult (α x₂ - α x₁) (α x₄ - α x₃)
theorem good_mult (L : Loc A) {α : ℝ → A × A} {x₁ x₂ x₃ x₄ : ℝ} {y₁ y₂ y₃ y₄ : A} (h12 : x₁ ≠ x₂) (h34 : x₃ ≠ x₄)
    (e₁ : ResP L α x₁) (e₂ : ResP L α x₂) (e₃ : ResP L α x₃) (e₄ : ResP L α x₄) (g₁ : Good α x₁ y₁) (g₂ : Good α x₂ y₂) (g₃ : Good α x₃ y₃) (g₄ : Good α x₄ y₄) :
    Mult (α x₂ - α x₁) (α x₄ - α x₃) ↔ y₁ + y₂ = y₃ + y₄
theorem new_good (L : Loc A) {cols rows : Set ℝ} {α : ℝ → A × A} {s : ℝ} (j : Fin 3 → ℤ) (hj : Function.Injective j) (hs : ∀ k, (j k : ℝ) < s) (w : Fin 3 → Ell)
    (int : ∀ k, Good α (j k) (algebraMap ℝ A (j k)) ∧ Good α ((j k : ℝ) - 1) (algebraMap ℝ A (j k - 1))) (e : ResP L α s) (e' : ResP L α (s + 1))
    (cp : ∀ k, CapOf cols rows (w k) ((j k : ℝ) - 1) (s + 1) (j k) s) (l : ∀ k, Lifts L cols rows α (w k)) : ∃ s' : A, Good α s s' ∧ Good α (s + 1) (s' + 1)
theorem new_mult (L : Loc A) {α : ℝ → A × A} {s : ℝ} (j : Fin 3 → ℤ) (hj : Function.Injective j) (hs : ∀ k, (j k : ℝ) < s)
    (int : ∀ k, Good α (j k) (algebraMap ℝ A (j k)) ∧ Good α ((j k : ℝ) - 1) (algebraMap ℝ A (j k - 1)))
    (e : ResP L α s) (e' : ResP L α (s + 1)) (h : ∀ k, Mult (α (s + 1) - α ((j k : ℝ) - 1)) (α s - α (j k))) :
    ∃ s' : A, Good α s s' ∧ Good α (s + 1) (s' + 1)
theorem sum_good (L : Loc A) {cols rows : Set ℝ} {α : ℝ → A × A} {w w' : Ell} {x y y₁ y₂ z z₁ z₂ : ℝ} {y' y₁' y₂' z' z₁' z₂' : A} (hyz : y ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hy : y₁ ≠ y₂) (hz : z₁ ≠ z₂)
    (ex : ResP L α x) (ey : ResP L α y) (ey₁ : ResP L α y₁) (ey₂ : ResP L α y₂) (ez : ResP L α z) (ez₁ : ResP L α z₁) (ez₂ : ResP L α z₂)
    (gy : Good α y y') (gy₁ : Good α y₁ y₁') (gy₂ : Good α y₂ y₂') (gz : Good α z z') (gz₁ : Good α z₁ z₁') (gz₂ : Good α z₂ z₂')
    (cp : CapOf cols rows w y x y₁ y₂) (cp' : CapOf cols rows w' z x z₁ z₂) (l : Lifts L cols rows α w) (l' : Lifts L cols rows α w') (e : y₁' + y₂' - y' = z₁' + z₂' - z') : Good α x (y₁' + y₂' - y')
theorem sum_mult (L : Loc A) {α : ℝ → A × A} {x y y₁ y₂ z z₁ z₂ : ℝ} {y' y₁' y₂' z' z₁' z₂' : A} (hyz : y ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hy : y₁ ≠ y₂) (hz : z₁ ≠ z₂)
    (ex : ResP L α x) (ey : ResP L α y) (ey₁ : ResP L α y₁) (ey₂ : ResP L α y₂) (ez : ResP L α z) (ez₁ : ResP L α z₁) (ez₂ : ResP L α z₂)
    (gy : Good α y y') (gy₁ : Good α y₁ y₁') (gy₂ : Good α y₂ y₂') (gz : Good α z z') (gz₁ : Good α z₁ z₁') (gz₂ : Good α z₂ z₂')
    (h : Mult (α x - α y) (α y₂ - α y₁)) (h' : Mult (α x - α z) (α z₂ - α z₁)) (e : y₁' + y₂' - y' = z₁' + z₂' - z') : Good α x (y₁' + y₂' - y')
theorem square_lift (L : Loc A) {cols rows : Set ℝ} {α : ℝ → A × A} {p h d : ℝ} {μ ν : ℤ} {p' r' : A} (hp : 2 < p) (h0 : 0 < ν) (h1 : 2 * ν < μ) (h2 : μ < 3 * ν)
    (c₁ : h - 1 ∈ cols) (c₂ : h + p ^ 2 / 2 + 1 ∈ cols) (c₃ : h + p + 1 ∈ cols) (c₄ : h + 1 - p ∈ cols)
    (r₁ : d + b1 μ ν ∈ rows) (r₂ : d + b2 μ ν ∈ rows) (r₂' : d - b2 μ ν ∈ rows) (r₃ : d + b3 μ ν ∈ rows)
    (πp : L.π p' = p) (πr : L.π r' = p ^ 2 / 2)
    (g₁ : Good α (h - 1) (algebraMap ℝ A (h - 1))) (g₂ : Good α (h + p ^ 2 / 2 + 1) (algebraMap ℝ A h + r' + 1)) (g₃ : Good α (h + p + 1) (algebraMap ℝ A h + p' + 1)) (g₄ : Good α (h + 1 - p) (algebraMap ℝ A h + 1 - p'))
    (named : ∀ x ∈ cols, ∀ z ∈ rows, (squareB p h d μ ν).F x z = 0 →
      ((x = h - 1 ∨ x = h + p ^ 2 / 2 + 1) ∧ (z = d + b2 μ ν ∨ z = d - b2 μ ν)) ∨ (x = h + p + 1 ∧ (z = d + b3 μ ν ∨ z = d - b3 μ ν)) ∨
      (x = h + 1 - p ∧ (z = d + b1 μ ν ∨ z = d - b1 μ ν))) :
    Lifts L cols rows α (squareB p h d μ ν) ↔ r' = algebraMap ℝ A (1 / 2) * p' ^ 2
```

Notes:

- Second reading: STRONGER for the seven theorems. The columns and rows are any sets that contain the named ones, and `B` is any real number larger than 1. `good_mult`, `new_mult` and `sum_mult` have the relation of part (a) as the hypothesis and not the caps; `chord_lift` gives this relation from the caps. In `new_mult` and `new_good` the number `s` can be an integer. In `square_lift` the number `h` is real, and it is a hypothesis that the column `h-1` is good; for an integer `h` this holds.
- Part (c) was printed in a shorter form at the second reading ("Lemma 11.1 (c) holds for values in $A$"). The present text has the condition that the caps can be lifted, as `sum_good` has it (`l`, `l'`); the Lean theorem did not change. After that a separate AI reader compared the seven theorems with the present text of (a) to (d), without the proofs: FAITHFUL for each part, on the scope of the hypotheses. The hypotheses in question are: in (a) the four columns are in the order $x_1<x_3<x_4<x_2$; in (c) the two columns of each pair are different; in (b) the integer columns $j-1$ and $j$, and in (d) the column $h-1$, are good with their own values. The paper has them too: Section 11 has this order of the columns of a cap, the number $h$ is an integer there, and an integer column $k$ is good with the value $k$. The reader did not have the definition of `CapOf`. We compared it afterwards: it allows the two pairs, and the two columns of a pair, in each order.
- `new_good` and `sum_good` are (b) and (c) with the caps; `CapOf` says that a cap belongs to two pairs of columns and has only its named rim cells. In `new_mult` and `sum_mult` the caps enter by part (a).

### Proposition 12.23 (`prop:sysA`): the arithmetic system of an isolated zero

Printed text:

> For $g_1,\dots,g_r$ and $c$ as in Theorem 12.13 (a) there are arithmetic systems with (A5) and with $N_1$ as large as we want, for which the families (12.14) correspond bijectively and naturally to the solutions of $g_1=\dots=g_r=0$ over $A$ with the residue $c$.

Status: proved. Lean: `PT4.LocSys.arithmetic_system`, `PT4.LocSys.arithmetic_system_counted` (folder `Library/LocalSystems/`).

Formal text:

```lean
theorem arithmetic_system {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : IsoZ g c) (N : ℕ) :
    ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell), N ≤ N1 ∧ System N1 M1 Y C₁ ∧ A5 N1 M1 Y C₁ ∧ (∀ S : Subfield ℝ, (∀ i, c i ∈ S) → ∀ y ∈ Y, y ∈ S) ∧
      ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → Fam N1 M1 Y C₁ L,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
          F B LB (zrMap g c φ hφ x) = famMap φ hφ (F A LA x)
theorem arithmetic_system_counted {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : IsoZ g c) (N : ℕ) :
    ∃ (I K : Type) (_ : Fintype I) (_ : Fintype K) (G : NSys I K) (ζ : Zt G → ℝ) (l : K → List (Bool × Zt G)) (J Kn N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell),
      (G.Sol (fun a => ζ (.inl a)) (fun a => ζ (.inr a)) ∧ (∀ e, ∀ z : Zt G → ℝ, ls (l e) z = ∑ a, (G.cp e a : ℝ) * z (.inl a) + ∑ a, (G.cr e a : ℝ) * z (.inr a)) ∧ 2 ≤ J ∧ 1 ≤ Kn ∧
        (∃ (T : ℤ) (W : ℤ × ℤ) (t : Nm G J Kn l → ℤ), Lay T W t ζ N1 M1 Y C₁) ∧
        C₁.card = 3 * (Fintype.card I + G.S.card + 1) + 4 * (G.S.card + (J - 1) + Fintype.card I * Kn + ∑ e, ((l e).length - 1)) + 1 + (Finset.univ.filter fun e : K => 2 ≤ (l e).length).card + G.S.card) ∧
      N ≤ N1 ∧ System N1 M1 Y C₁ ∧ A5 N1 M1 Y C₁ ∧ (∀ S : Subfield ℝ, (∀ i, c i ∈ S) → ∀ y ∈ Y, y ∈ S) ∧
      ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → Fam N1 M1 Y C₁ L,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
          F B LB (zrMap g c φ hφ x) = famMap φ hφ (F A LA x)
```

Notes:

- Second reading: STRONGER, by the additional conclusion in the last note.
- The Lean construction has the printed names, columns and caps. `arithmetic_system_counted` has the list and the number of the caps in its statement: `Lay` says that `C₁` consists of one cap for each printed chord (`Pc`, `pq`) and one square cap for each $a\in S$. For $m$ unknowns $p_a$ and equations with $q_e$ terms the number is $3(m+|S|+1)+4(|S|+(J-1)+mK+\sum_e(q_e-1))+1+\#\{e:q_e\ge2\}+|S|$. The paper does not print this number. No separate reader compared this statement with the print.
- The theorem has one more conclusion: each field that contains the coordinates of c contains Y.

### The polytope of an isolated zero (in the proofs of Theorem 12.13 (a) and Corollary 12.14)

Printed text:

> Let $P(\mathcal C)$ be the polytope of Theorem 10.2 for a system of Proposition 12.23 with $N_1>N$. It is projectively unique and has more than $N$ vertices. It is not a pyramid [...].
>
> [...] Then $(X_i)\mapsto(g(X_i))$ is a natural bijection from the classes of $A$-realizations of $P(\mathcal C)$ to those of $P'$.

Status: proved. Lean: `PT4.LocSys.polytope_of_zero`, `PT4.LocSys.polytope_of_zero_over`, `PT4.LocSys.power_polytope`, `PT4.LocSys.classes_proj` (folder `Library/LocalSystems/`).

Formal text:

```lean
theorem polytope_of_zero {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : IsoZ g c) (N : ℕ) :
    ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ C : Finset Ell) (p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ), N < N1 ∧ System N1 M1 Y C₁ ∧ A5 N1 M1 Y C₁ ∧ (∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) ∧
      IsP (nn N1 Y) (mm M1) (col N1 Y) row C p ∧ N < Fintype.card (Name (nn N1 Y) (mm M1) C) ∧ PU6.ProjectivelyUnique p ∧ ¬ PT4FlagP.IsPyramid p ∧
      (∀ S : Subfield ℝ, (∀ i, c i ∈ S) → ∀ y ∈ Y, y ∈ S) ∧
      ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → Def L p,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
          F B LB (zrMap g c φ hφ x) = dmap φ hφ p (F A LA x)
theorem polytope_of_zero_over {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : IsoZ g c) (N : ℕ) (S : Subfield ℝ) (hS : ∀ i, c i ∈ S) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧ (∀ i k, v i k ∈ S) ∧
      ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → Def L v,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
          F B LB (zrMap g c φ hφ x) = dmap φ hφ v (F A LA x)
theorem power_polytope (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
      ∃ f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), {y : A // y ^ m = 0} → Def L v,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (y : {y : A // y ^ m = 0}),
          dmap φ hφ v (f A LA y) = f B LB (PT4.LocSb.powMap m φ y)
theorem classes_proj {V W : Type} {d : ℕ} {v : V → Fin d → ℝ} {w : W → Fin d → ℝ} {σ : V ≃ W} (h : PU6.IsProjIso v w σ) :
    ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Def L w → Def L v,
      (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
      ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Def LA w),
        F B LB (dmap φ hφ w x) = dmap φ hφ v (F A LA x)
```

Notes:

- The polytope in Lean is the printed one: $P(\mathcal C)$ for the printed set $\mathcal C_0$ (`PT4.PapForm.C0`) and the system of Proposition 12.23. `polytope_of_zero` names the system, the set of caps and the polytope in its statement.
- `polytope_of_zero_over` gives the polytope $P'$ of the proof of Corollary 12.14: a projective image with vertices in a field that contains the coordinates of $c$. `power_polytope` is the case of the equation $y^m=0$, with rational vertices.
- No separate reader compared the present form of these statements with the print.

### Not a pyramid (in the proof of Theorem 12.13 (a))

Printed text:

> It is not a pyramid: a facet with all vertices but one would contain three consecutive $v_t$ and three consecutive $u_r$. These functions span $\mathcal F$, so the form of the facet would be $0$.

Status: proved. Lean: `PT4.Ger.not_pyramid` (file `Library/LocalStructure/NoPyramid.lean`).

Formal text:

```lean
theorem not_pyramid {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v) (hc : 12 < Fintype.card V) : ¬ PT4FlagP.IsPyramid v
```

Notes:

- Statement reader: no printed statement of its own.
- The printed argument is for the polytopes of the proof. The Lean theorem is for each projectively unique 4-polytope with more than 12 vertices. `PT4FlagP.IsPyramid v`: all vertices but one are the vertices of one facet.

### Lemma 12.24 (`lem:slackA`): slack matrices over local rings

Printed text:

> Let $\sigma=(c_id_F\,a_F(x_i))$ with real numbers $c_i,d_F>0$.
>
> (a) Let $M$ be a matrix over $A$ with the residue $\sigma$. Let $M_{F,i}=0$ for $p_i\in F$, and let all $6\times6$ minors of $M$ be $0$. Then $M$ is a slack
> matrix of an $A$-realization of $P$.
>
> (b) Let $M$ and $M'$ be slack matrices of two equivalent $A$-realizations of $P$. Then there are $r_F,s_i\in A$ with $M_{F,i}=r_Fs_iM'_{F,i}$ for all $F$ and $i$.

Status: proved. Lean: `PT4.Slk.real_of_slack` (file `Remarks/SlackNotRadical.lean`), `PT4.Slk.scale_of_eqv` (file `Remarks/SlackNotRadical.lean`).

Formal text:

```lean
theorem real_of_slack (hv : PU6.IsPolytope v) (a : Fct v → Fin (d + 1) → ℝ) (h0 : ∀ F i, 0 ≤ a F ⬝ᵥ hz (v i)) (h1 : ∀ F i, a F ⬝ᵥ hz (v i) = 0 ↔ i ∈ F.1)
    (ρ : V → ℝ) (hρ : ∀ i, 0 < ρ i) (M : Matrix (Fct v) V A) (hM : ∀ F i, L.π (M F i) = a F ⬝ᵥ (ρ i • hz (v i))) (hz' : ∀ F i, i ∈ F.1 → M F i = 0)
    (h6 : ∀ (f : Fin (d + 2) → Fct v) (g : Fin (d + 2) → V), (M.submatrix f g).det = 0) :
    ∃ (α : Fct v → Fin (d + 1) → A) (Y : V → Fin (d + 1) → A), (∀ F i, M F i = α F ⬝ᵥ Y i) ∧ AReal L v Y
theorem scale_of_eqv (hv : PU6.IsPolytope v) (T : V → Fin (d + 1) → A) (hT : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ L.pv (T i) = ρ • hz (v i)) (β : Fct v → Fin (d + 1) → A)
    (b1 : ∀ F i, L.pv (β F) ⬝ᵥ hz (v i) = 0 ↔ i ∈ F.1) (b2 : ∀ F, ∀ i ∈ F.1, β F ⬝ᵥ T i = 0) (M : Matrix (Fct v) V A) (hz' : ∀ F i, i ∈ F.1 → M F i = 0)
    (α : Fct v → Fin (d + 1) → A) (Y : V → Fin (d + 1) → A) (e : ∀ F i, M F i = α F ⬝ᵥ Y i) (q : Eqv L T Y) :
    ∃ (r : Fct v → A) (c : V → A), ∀ F i, M F i = r F * c i * (β F ⬝ᵥ T i)
```

Notes:

- Statement reader: (a) SAME, (b) STRONGER, because the hypotheses on the forms are weaker. The dimension is any `d`.
- The factors $d_F>0$ of the printed residue are in the forms `a`, which are any supporting forms.

### Proposition 12.25 (`prop:notradical`): slack ideals that are not radical

Printed text:

> For all integers $m\ge2$ and $N\ge1$ there are a projectively unique $4$-polytope $P$ with rational vertices and more than $N$ vertices, and a polynomial $h$ in the unknowns $X_{F,i}$, such that
> $h^m$ is in the slack ideal of $P$ and $h^{m-1}$ is not. In particular, there are infinitely many types of projectively unique $4$-polytopes whose slack ideal is not radical.

Status: proved. Lean: `PT4.Slk.slack_nilpotent` (file `Remarks/SlackNotRadical.lean`), `PT4.Slk.slack_not_radical` (file `Remarks/SlackNotRadical.lean`), `PT4.Slk.slack_of_param` (file `Remarks/SlackNotRadical.lean`), `UniquePolytopes.UsualForms.slack_infinitely_many` (file `UsualForms.lean`); and `Proposition_12_25` in `Challenge.lean` (proved in `Solution.lean`).

Formal text:

```lean
noncomputable def slackMatrix (K : Type*) [CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Matrix (Fct v) V (MvPolynomial (Pr v) K) :=
  fun F i => if h : i ∈ F.1 then 0 else X ⟨(F, i), h⟩
noncomputable def minorIdeal (K : Type*) [CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Ideal (MvPolynomial (Pr v) K) :=
  Ideal.span {g | ∃ (r : Fin (d + 2) → Fct v) (c : Fin (d + 2) → V), g = ((slackMatrix K v).submatrix r c).det}
noncomputable def slackIdeal (K : Type*) [CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Ideal (MvPolynomial (Pr v) K) where
  carrier := {h | ∃ s : Pr v →₀ ℕ, monomial s (1 : K) * h ∈ minorIdeal K v}
def Param (m : ℕ) {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (_ : Loc A), {y : A // y ^ m = 0} → V → Fin (d + 1) → A) : Prop :=
  (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), (∀ y, AReal L v (F A L y)) ∧ (∀ y y', Eqv L (F A L y) (F A L y') → y = y') ∧ ∀ X, AReal L v X → ∃ y, Eqv L (F A L y) X) ∧
  ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B), (∀ a, LB.π (φ a) = LA.π a) →
    ∀ (y : {y : A // y ^ m = 0}) (z : {z : B // z ^ m = 0}), z.1 = φ y.1 → Eqv LB (fun i k => φ (F A LA y i k)) (F B LB z)
theorem slack_nilpotent (m : ℕ) (hm : 2 ≤ m) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧
    (∀ i k, ∃ q : ℚ, v i k = q) ∧ ∃ h : MvPolynomial (Pr v) ℝ, ∀ (K : Type*) [Field K] [Algebra ℝ K],
      (MvPolynomial.map (algebraMap ℝ K) h) ^ m ∈ slackIdeal K v ∧ (MvPolynomial.map (algebraMap ℝ K) h) ^ (m - 1) ∉ slackIdeal K v
theorem slack_not_radical (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧
    (∀ i k, ∃ q : ℚ, v i k = q) ∧ ¬ (slackIdeal ℂ v).IsRadical ∧ ¬ (slackIdeal ℝ v).IsRadical
theorem slack_infinitely_many (m : ℕ) (hm : 2 ≤ m) : InfinitelyManyTypes (d := 4) fun {ι} v => ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
    (∃ h : MvPolynomial (PT4.Slk.Pr v) ℂ, h ^ m ∈ PT4.Slk.slackIdeal ℂ v ∧ h ^ (m - 1) ∉ PT4.Slk.slackIdeal ℂ v) ∧ ¬ (PT4.Slk.slackIdeal ℂ v).IsRadical
theorem slack_of_param {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v) (m : ℕ) (hm : 2 ≤ m)
    (F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (_ : Loc A), {y : A // y ^ m = 0} → V → Fin (d + 1) → A) (hF : Param m v F) :
    ∃ h : MvPolynomial (Pr v) ℝ, ∀ (K : Type*) [Field K] [Algebra ℝ K],
      (MvPolynomial.map (algebraMap ℝ K) h) ^ m ∈ slackIdeal K v ∧ (MvPolynomial.map (algebraMap ℝ K) h) ^ (m - 1) ∉ slackIdeal K v
```

In `Challenge.lean`:

```lean
noncomputable def slackMatrix {ι : Type} (v : ι → Fin 4 → ℝ) : Matrix (Facet v) ι (MvPolynomial (Nonincident v) ℂ) :=
  fun F i => if h : i ∈ F.1 then 0 else MvPolynomial.X ⟨(F, i), h⟩
def slackIdeal {ι : Type} (v : ι → Fin 4 → ℝ) : Set (MvPolynomial (Nonincident v) ℂ) :=
  {h | ∃ s : Nonincident v →₀ ℕ, MvPolynomial.monomial s (1 : ℂ) * h ∈
    Ideal.span {g | ∃ (r : Fin 6 → Facet v) (c : Fin 6 → ι), g = ((slackMatrix v).submatrix r c).det}}
def Proposition_12_25 : Prop :=
  (∀ m : ℕ, 2 ≤ m → ∀ N : ℕ, 1 ≤ N → ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), N < Fintype.card ι ∧ IsPolytope v ∧ ProjectivelyUnique v ∧
      (∀ i k, ∃ q : ℚ, v i k = q) ∧ ∃ h : MvPolynomial (Nonincident v) ℂ, h ^ m ∈ slackIdeal v ∧ h ^ (m - 1) ∉ slackIdeal v) ∧
    InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧
      ∃ (h : MvPolynomial (Nonincident v) ℂ) (k : ℕ), h ^ k ∈ slackIdeal v ∧ h ∉ slackIdeal v
```

Notes:

- Statement reader: STRONGER for the three theorems. The polynomial `h` has real coefficients, and the conclusion holds over ℝ and over each field that contains ℝ.
- `slackIdeal K v` is the set of the polynomials whose product with some monomial is in the ideal of the 6-minors of the symbolic slack matrix (for `d = 4`).
- "Infinitely many types" is "for each `N` more than `N` vertices" in `slack_nilpotent` and `slack_not_radical`. `slack_infinitely_many` has it as printed, over $\mathbb C$ and for each $m\ge2$. A separate reader compared this last theorem with the print: SAME as the statement in Section 1, and STRONGER than the last sentence of the proposition.
- `Proposition_12_25` has all its definitions in `Challenge.lean`, over $\mathbb C$. That file contains no proof, so `slackIdeal v` is a set there, and "not radical" is written out: a power of some `h` is in the set and `h` is not. `slackIdeal_isIdeal` in `Solution.lean` shows that the set is an ideal. No separate reader has compared this statement with the print.

### Proposition 11.9 (`prop:length`): the size of a polytope for a system with one solution

Printed text:

> There is a constant $C$ with the following property. Let a system consist of $B$ unknowns and conditions in all, where each condition has one of the forms
> \[
> x_a+x_b=x_c,\qquad x_ax_b=x_c,\qquad x_a=1,\qquad x_a>0,
> \]
> and let it have exactly one real solution $x$. Then there is a projectively unique $4$-polytope, not a pyramid, with at most $C(B+1)$ vertices and with the least field of realization $\mathbb Q(x)$, the field that the coordinates of $x$ generate.

Status: proved. Lean: `PT4.Ger.one_solution_printed` (file `Remarks/OneSolution.lean`), `PT4.OneSol.printed_length` (file `Library/LinearSize/PrintedLength.lean`), `PT4.Ger.one_solution` (file `Remarks/OneSolution.lean`).

Formal text:

```lean
theorem one_solution_printed : ∃ c : ℕ, ∀ (P : Prog) (x : Fin P.n → ℝ), x ∈ P.Sol → (∀ y ∈ P.Sol, y = x) →
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), Fintype.card V ≤ c * (P.size + 1) ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧
      ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ) (σ : V ≃ κ), IsPolytope w ∧ IsCombIso v w σ ∧ ∀ i l, w i l ∈ L) ↔ Subfield.closure (Set.range x) ≤ L
theorem printed_length (P : Prog) (x : Fin P.n → ℝ) (hx : x ∈ P.Sol) (h1 : ∀ y ∈ P.Sol, y = x) :
    ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ C : Finset PT4.Arith.Ell) (p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ), N1 ≤ 2723 ∧ M1 ≤ 10 ^ 8 * (P.size + 1) ∧ System N1 M1 Y C₁ ∧
      (∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) ∧ IsP (nn N1 Y) (mm M1) (col N1 Y) PT4.PapLay.row C p ∧ Fintype.card (Name (nn N1 Y) (mm M1) C) ≤ 6 * 10 ^ 8 * (P.size + 1) ∧
      PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p ∧ ¬ PT4FlagP.IsPyramid p ∧
      ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), PU6.IsPolytope w ∧ PU6.CombEquiv p w ∧ ∀ i j, w i j ∈ L) ↔ Subfield.closure (Set.range x) ≤ L
theorem one_solution (P : Prog) (x : Fin P.n → ℝ) (hx : x ∈ P.Sol) (h1 : ∀ y ∈ P.Sol, y = x) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), Fintype.card V ≤ 53785 * P.size + 111373 ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧
      ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ) (σ : V ≃ κ), IsPolytope w ∧ IsCombIso v w σ ∧ ∀ i l, w i l ∈ L) ↔ Subfield.closure (Set.range x) ≤ L
```

Notes:

- `one_solution_printed` is the printed statement with the printed proof. No separate reader compared this statement with the print.
- `printed_length` says more about its polytope: it is $P(\mathcal C)$ for the printed set $\mathcal C_0$ and an arithmetic system with $N_1\le2723$ and $M_1\le10^8(B+1)$. The constant is $6\cdot10^8$; the paper gives no number. In Lean a name that is used several times is formed again each time, so the constant is larger than necessary.
- `one_solution` is a second theorem with another polytope and a better constant: at most $53785B+111373$ vertices. Statement reader for this theorem: STRONGER.
- `P.size` counts the unknowns and the conditions of the system `P`, and `P.Sol` is the set of its real solutions.

### Proposition 12.26 (`prop:pabgerm`): all complex solutions near $P(a,b)$

Printed text:

> Let $P=P(a,b)$ with $a,b\ge1$, and let the five vertices and the tree be chosen in any way.
>
> (a) The normalized system of $P$ at $p$ is locally isomorphic to the system of the $ab$ equations
> \[
> (28-20\zeta_c)\xi_c^2-36\,\xi_c\zeta_c+(135-150\xi_c)\zeta_c^2=0\qquad(c=1,\dots,ab)
> \]
> in the $2ab$ unknowns $\xi_c,\zeta_c$ at $0$. So holomorphic maps that are inverse to each other identify the set $Z$ of the complex solutions near $p$ with the product of $ab$ plane curves with a node, near $0$. There are no other complex solutions near $p$.
>
> (b) The dimension of $Z$ at $p$ is $ab$.
>
> (c) The linearized equations of the normalized system at $p$ have exactly $2ab$ independent solutions, and the space of flexes of $P$ modulo trivial flexes has dimension exactly $2ab$.

Status: proved. Lean: `UniquePolytopes.Germ.locIso_cubs` (file `Remarks/AllNodes.lean`), `UniquePolytopes.Germ.germ_nodes` (file `Remarks/AllNodes.lean`), `UniquePolytopes.Germ.dim_nsys` (file `Remarks/AllNodes.lean`), `UniquePolytopes.Germ.lin_nsys` (file `Remarks/AllNodes.lean`), `UniquePolytopes.Germ.flexes_exact` (file `Remarks/AllNodes.lean`), `UniquePolytopes.Germ.exists_norm_pab` (file `Remarks/AllNodes.lean`).

Formal text:

```lean
theorem locIso_cubs {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {α : Fac P → Fin 5 → ℝ} {B : Fin 5 → NmP a b} {T : SimpleGraph (NmP a b ⊕ Fac P)} (N : Norm P α B T) :
    LocIso (nsys P α B T) (npt P α) (cubs a b) fun _ => 0
theorem germ_nodes {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {α : Fac P → Fin 5 → ℝ} {B : Fin 5 → NmP a b} {T : SimpleGraph (NmP a b ⊕ Fac P)} (N : Norm P α B T) [Fintype (Vr P)] :
    ∃ (Λ : (Vr P → ℂ) → Fin a × Fin b → ℂ × ℂ) (Ψ : (Fin a × Fin b → ℂ × ℂ) → Vr P → ℂ),
      AnalyticAt ℂ Λ (fun s => (npt P α s : ℂ)) ∧ AnalyticAt ℂ Ψ 0 ∧ Λ (fun s => (npt P α s : ℂ)) = 0 ∧ Ψ 0 = (fun s => (npt P α s : ℂ)) ∧
      (∀ᶠ x in 𝓝 (fun s => (npt P α s : ℂ)), (∀ k, aeval x (nsys P α B T k) = 0) → (∀ c, Strength.cubic (Λ x c).1 (Λ x c).2 = 0) ∧ Ψ (Λ x) = x) ∧
      ∀ᶠ t in 𝓝 0, (∀ c, Strength.cubic (t c).1 (t c).2 = 0) → (∀ k, aeval (Ψ t) (nsys P α B T k) = 0) ∧ Λ (Ψ t) = t
theorem dim_nsys {a b : ℕ} {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {α : Fac P → Fin 5 → ℝ} {B : Fin 5 → NmP a b} {T : SimpleGraph (NmP a b ⊕ Fac P)} (N : Norm P α B T) :
    LocDim (Ideal.span (Set.range fun k => mp (nsys P α B T k))) (fun s => (npt P α s : ℂ)) = (a * b : ℕ)
theorem lin_nsys (K : Type) [Field K] [Algebra ℝ K] {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {α : Fac P → Fin 5 → ℝ} {B : Fin 5 → NmP a b} {T : SimpleGraph (NmP a b ⊕ Fac P)} (N : Norm P α B T) [Fintype (Vr P)] :
    finrank K (lin K (nsys P α B T) (npt P α)) = 2 * (a * b)
theorem flexes_exact (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {β : Facet P → ℝ} {α : Facet P → Fin 4 → ℝ} (hf : AreFacetForms P β α) :
    finrank ℝ (flexes P β α ⧸ (trivialFlexes P β α).comap (flexes P β α).subtype) = 2 * (a * b)
theorem exists_norm_pab (a b : ℕ) : (∃ P, IsPab a b P) ∧ ∀ P, IsPab a b P → ∀ α : Fac P → Fin 5 → ℝ, Supp P α → ∃ B T, Norm P α B T
```

Notes:

- (a) Statement reader: `locIso_cubs` SAME for the first sentence, `germ_nodes` SAME for the two other sentences. `LocIso` is the printed relation "locally isomorphic", for each commutative ℝ-algebra. In `germ_nodes` the maps `Λ` and `Ψ` are analytic at `p` and at 0, and "near" is "for all points of a neighbourhood". `Strength.cubic` is the left side of (12.5).
- (a) That each plane curve has a node at 0 is not a separate statement: it is read from the quadratic part $28\xi^2-36\xi\zeta+135\zeta^2$, which has a discriminant that is not 0.
- (b) Statement reader: `dim_nsys` SAME. The dimension is the Krull dimension of the local ring at `p` of the complex solutions.
- (c) Statement reader: `lin_nsys` SAME, for each field that contains ℝ. `flexes_exact` SAME.
- `exists_norm_pab` says that a polytope P(a,b) exists, and that for each P(a,b) and each choice of the forms there are five vertices and a tree. Statement reader: SAME, compared with the text on the choice.
- In all these theorems `a = 0` and `b = 0` are allowed. `IsPab a b P` says that `P` is the polytope P(a,b), as in Proposition 12.6.
- Parts (d) and (e) of Proposition 12.8 and part (c) of Proposition 12.10 give the lower bounds. The theorems here show that near `p` there are no other solutions and that the bounds $ab$ and $2ab$ are exact.

### Proposition 12.27 (`prop:linbound`): linear bounds for the flag numbers

Printed text:

> Let $d\ge2$, and let $P$ be a projectively unique $d$-polytope.
>
> (a) The inequality $f_0+d\,f_{d-1}\le f_{0,d-1}+d+1$ holds if and only if $f_0\ne d+2$ or $P$ is a pyramid.
>
> (b) The inequality $d\,f_0+f_{d-1}\le f_{0,d-1}+d+1$ holds if and only if $f_{d-1}\ne d+2$ or $P$ is a pyramid.
>
> (c) Let $d=4$. If $f_0\ge7$, then $\operatorname{NG}(P)\le3f_0+5$. If $f_3\ge7$, then $\operatorname{NG}(P)\le3f_3+5$.

Status: proved. Lean: `PT4.LinB.T1` (file `Remarks/LinearFlagBound.lean`), `PT4.LinB.T2` (file `Remarks/LinearFlagBound.lean`), `PT4.LinB.vertices_iff` (file `Remarks/LinearFlagBound.lean`), `PT4.LinB.facets_iff` (file `Remarks/LinearFlagBound.lean`), `PT4.LinB.vertices_exception` (file `Remarks/LinearFlagBound.lean`), `PT4.LinB.facets_exception` (file `Remarks/LinearFlagBound.lean`), `PT4.LinB.simplicial` (file `Remarks/LinearFlagBound.lean`), `PT4.LinB.simple` (file `Remarks/LinearFlagBound.lean`), `PT4.LinB.T3_simplicial` (file `Remarks/LinearFlagBound.lean`), `UniquePolytopes.PrintedForms.natural_guess` (file `Remarks/PrintedLocalStructure.lean`).

Formal text:

```lean
variable {ι : Type} [Fintype ι] {d : ℕ}
theorem T1 (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (h7 : 7 ≤ Fintype.card ι) :
    Fintype.card ι + 4 * {Z : Set ι | IsFacet v Z}.ncard ≤ {p : Set ι × ι | IsFacet v p.1 ∧ p.2 ∈ p.1}.ncard + 5
theorem T2 (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (h7 : 7 ≤ {Z : Set ι | IsFacet v Z}.ncard) :
    4 * Fintype.card ι + {Z : Set ι | IsFacet v Z}.ncard ≤ {p : Set ι × ι | IsFacet v p.1 ∧ p.2 ∈ p.1}.ncard + 5
theorem vertices_iff (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (hd : 2 ≤ d) :
    Fintype.card ι + d * Nat.card (Fct v) ≤ Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + (d + 1) ↔ (Fintype.card ι ≠ d + 2 ∨ IsPyramid v)
theorem facets_iff (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (hd : 2 ≤ d) :
    d * Fintype.card ι + Nat.card (Fct v) ≤ Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + (d + 1) ↔ (Nat.card (Fct v) ≠ d + 2 ∨ IsPyramid v)
theorem vertices_exception (v : ι → Fin d → ℝ) (hc : Fintype.card ι = d + 2) (hv : IsPolytope v) (hp : ¬ IsPyramid v) :
    Fintype.card ι + d * Nat.card (Fct v) = Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + (d + 2)
theorem facets_exception (v : ι → Fin d → ℝ) (hc : Nat.card (Fct v) = d + 2) (hv : IsPolytope v) (hp : ¬ IsPyramid v) :
    d * Fintype.card ι + Nat.card (Fct v) = Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + (d + 2)
theorem simplicial (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (hd : 2 ≤ d) (hs : ∀ F : Fct v, F.1.ncard = d) :
    Fintype.card ι ≤ d + 2
theorem simple (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (hd : 2 ≤ d) (hs : ∀ i, {F : Fct v | i ∈ F.1}.ncard = d) :
    Nat.card (Fct v) ≤ d + 2
theorem T3_simplicial (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (hs : ∀ Z, IsFacet v Z → Z.ncard = 4) : Fintype.card ι ≤ 6
noncomputable def NG {ι : Type} (v : ι → Fin 4 → ℝ) : ℤ := 4 * ((f0 v : ℤ) + f3 v) - f03 v
theorem natural_guess {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) :
    (7 ≤ f0 v → NG v ≤ 3 * f0 v + 5) ∧ (7 ≤ f3 v → NG v ≤ 3 * f3 v + 5)
```

Notes:

- Part (a) is `vertices_iff` and part (b) is `facets_iff`. Part (c) is `T1` and `T2`: `T1` is $f_0+4f_3\le f_{03}+5$. Add $3f_0$ to the two sides to get the printed form, with $\operatorname{NG}(P)=4(f_0+f_3)-f_{03}$. `natural_guess` (file `Remarks/PrintedLocalStructure.lean`) is part (c) as printed, for the flag numbers of `Challenge.lean`; the number `NG v` is an integer. A separate AI reader compared `natural_guess` with the print, without the proof: FAITHFUL, with the scope that the polytope is projectively unique, as in the first sentence of the proposition.
- `T2` is the same for at least 7 facets, with vertices and facets exchanged: $4f_0+f_3\le f_{03}+5$.
- `vertices_iff` and `facets_iff` are for each dimension $d\ge2$: $f_0+d\,f_{d-1}\le f_{0,d-1}+d+1$ holds if and only if the polytope does not have exactly $d+2$ vertices or is a pyramid, and the same with vertices and facets exchanged.
- Statement reader: `T1`, `T2`, `vertices_iff`, `facets_iff` SAME, for the inequalities in words. Second reading: `vertices_exception` and `facets_exception` STRONGER than the "only if" parts of (a) and (b): they do not assume projective uniqueness, and they give the exact equality with $d+2$. `simplicial`, `simple` and `T3_simplicial` have no printed statement; they follow from (a) and (b).
- The proof of (b) in Lean does not use the polar polytope; the printed proof does.
- `ProjectivelyUnique` is the labelled form for every realization. `Fct v` is the type of the facets as faces of dimension $d-1$, and `IsFacet` is "maximal proper face"; for a polytope the two are the same.
- It is not claimed that the constant 5 is attained by a projectively unique 4-polytope with at least 7 vertices.

### Section 13, question (1): 19 vertices, 20 vertices, and every larger number

Printed text:

> For which $N$ with $10\le N\le18$ is there a projectively unique $4$-polytope with $N$ vertices? The types in the list of Shephard have at most nine vertices [Adiprasito and Ziegler, Table A.1], and there is an example for each $N\ge19$ by Remark 1.3 (a), which is proved in [CU, Theorem 1.2]. These examples need not be rational. For which $N$ with $10\le N\le104$ is there a projectively unique $4$-polytope with $N$ vertices that all have rational coordinates?

Status: proved. Lean: `UniquePolytopes.VertexNumbers.nineteen`, `UniquePolytopes.VertexNumbers.nineteen_facets`, `UniquePolytopes.VertexNumbers.twenty`, `UniquePolytopes.VertexNumbers.every_number` (file `VertexNumbers.lean`; the proofs are in `Library/Nineteen/` and `Library/Twenty/`).

Formal text:

```lean
theorem nineteen : ∃ v : Fin 19 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v
theorem nineteen_facets : ∃ v : Fin 19 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧
    ∀ Z : Set (Fin 19), (IsFace v Z ∧ Module.finrank ℝ (vectorSpan ℝ (v '' Z)) = 3) ↔ ∃ f < 26, ∀ i : Fin 19, i ∈ Z ↔ (i : ℕ) ∈ PT4.R19.Tab19.getD f []
theorem twenty : ∃ v : Fin 20 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v
theorem every_number (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : d + 15 ≤ N) : ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v
```

Notes:

- **The paper prints no proof of this.** The proofs in words are in the comments of the Lean files. The numbers of formulas and the names of sections in the lines "SOURCE" of `Library/Nineteen/` and `Library/Twenty/` are those of longer proofs in words that this repository does not have.
- Two separate AI readers, one for 19 and one for 20 vertices, read the library theorems (`PT4.R19.r19`, `PT4.R19.projectively_unique_19`, `PT4.R19.projectively_unique_all_dim`, `PT4.R20.projectively_unique_20`, `PT4.R20.projectively_unique_all_dim`, `PT4.R20.every_vertex_number`, `PT4.R20.every_vertex_number_all_dim`) without the proofs. They found that each one says what its words say: there is such a polytope with 19 vertices and exactly the 26 listed facets; with 20 vertices; with each number $N\ge d+16$.
- `nineteen`, `nineteen_facets` and `twenty` are these theorems for the definitions of `Challenge.lean`. `every_number` joins the cases $N=d+15$ and $N\ge d+16$. A separate AI reader compared these four theorems and the definitions of `Challenge.lean` with question (1) and with the note on formal verification at the end of the paper, without the proofs: FAITHFUL for each of the four. `nineteen_facets` says more than the print, which gives no facets; the reader did not have the table `Tab19` and did not check it. `every_number` states the existence only, and not that the polytope is a pyramid. The reader saw an earlier text of question (1), which had the sentence on all $d\ge4$ and $N\ge d+15$; in the present text this is Remark 1.3 (a). This repository has no record of a separate reading of `every_number` beside the present text.
- The proof for 19 vertices uses large computations: a table of integers that the kernel of Lean checks. The table was found by a program that is not in this repository and that the proof does not trust.
- For rational coordinates, `UniquePolytopes.RationalVertexNumbers.rational_every_number_four` has each $N\ge105$. The last sentence of the print asks a question and has no Lean statement.
- Not stated: the numbers $N\le18$, the face numbers of the polytopes, and a list of the facets of the polytope with 20 vertices.
- The facts of the cited table (the types in the list of Shephard have at most nine vertices) have no Lean statement.

### Section 14: rational polytopes with every number of vertices from 105 on

The entries below are the numbered statements of Section 14, and the numbered formulas that have a Lean statement. Theorem 1.1 has its own entry. The proofs are in `Library/Rational/`; `UniquePolytopes/AsPrinted.lean` has the statements in the words of the paper.

### Definition 14.1 (`def:admissible`)

Printed text:

> Let $\mathcal K$ be a finite set of centres. Let $S(\mathcal K)$ be the set of all sites at which the functions $w_{a,b}$ with $(a,b)\in\mathcal K$ and $w_1,\dots,w_5$ are non-negative. The set $\mathcal K$ is admissible for $(m,n)$ if the following holds.
> (S1) Each integer from $3$ to $2m-3$ is the first coordinate of a centre in $\mathcal K$, and each integer from $3$ to $2n-3$ is the second coordinate of one.
> (S2) For each centre in $\mathcal K$, at least three corners of each of its two rectangles are in $S(\mathcal K)$.
> (S3) The twenty contacts in Table 14.1 are in $S(\mathcal K)$.

Status: definition. Lean: `UniquePolytopes.AsPrinted.Section14.Admissible`, `RatPU.Adm` (files `Library/Rational/Defs.lean`, `UniquePolytopes/AsPrinted.lean`).

Formal text:

```lean
structure Admissible (m n : ℤ) (K : Finset (ℤ × ℤ)) : Prop where
  hm : 11 ≤ m
  hn : 11 ≤ n
  centres : ∀ c ∈ K, IsCentre m n c
  S1a : ∀ a, 3 ≤ a → a ≤ 2 * m - 3 → ∃ b, (a, b) ∈ K
  S1b : ∀ b, 3 ≤ b → b ≤ 2 * n - 3 → ∃ a, (a, b) ∈ K
  S2 : ∀ c ∈ K, ThreeCorners (S m n K) c (r c.1) (R c.2) ∧ ThreeCorners (S m n K) c (R c.1) (r c.2)
  S3 : ∀ i j, contacts m n i j ∈ S m n K
structure Adm (m n : ℤ) (O : Finset (ℤ × ℤ)) (S : Set (ℤ × ℤ)) : Prop where
  hm : 11 ≤ m
  hn : 11 ≤ n
  box : ∀ s ∈ S, 0 ≤ s.1 ∧ s.1 ≤ m ∧ 0 ≤ s.2 ∧ s.2 ≤ n
  col : ∀ x, 0 ≤ x → x ≤ m → ∃ z, (x, z) ∈ S
  row : ∀ z, 0 ≤ z → z ≤ n → ∃ x, (x, z) ∈ S
  cen : ∀ c ∈ O, 3 ≤ c.1 ∧ c.1 ≤ 2 * m - 3 ∧ 3 ≤ c.2 ∧ c.2 ≤ 2 * n - 3
  cenA : ∀ a, 3 ≤ a → a ≤ 2 * m - 3 → ∃ b, (a, b) ∈ O
  cenB : ∀ b, 3 ≤ b → b ≤ 2 * n - 3 → ∃ a, (a, b) ∈ O
  rect1 : ∀ c ∈ O, Three S c.1 c.2 (rr c.1) (rr c.2 + 2)
  rect2 : ∀ c ∈ O, Three S c.1 c.2 (rr c.1 + 2) (rr c.2)
  sp : ∀ s ∈ req m n, s ∈ S
  nnO : ∀ c ∈ O, ∀ s ∈ S, 0 ≤ ord c ⬝ᵥ site s
  nnS : ∀ f ∈ spec m n, ∀ s ∈ S, 0 ≤ f ⬝ᵥ site s
```

Notes:

- `Adm m n O S` is for a set `O` of centres and a set `S` of sites. `nnO` and `nnS` say that all these functions are non-negative on `S`, so `S` is a subset of $S(\mathcal K)$ and can be smaller. `cen` says that `O` has only centres, `cenA` and `cenB` are (S1), `rect1` and `rect2` are (S2), and `sp` is (S3). `hm`, `hn` are $m,n\ge11$.
- `col` and `row` say that `S` meets each column and each row. The paper derives this from (S1) and (S2); in Lean it is a part of the definition.
- If `Adm m n O S` holds, then (S1), (S2) and (S3) hold for $S(\mathcal K)$, because $S\subseteq S(\mathcal K)$. This is `of_adm` in `AsPrinted.lean`.
- A site `(x, z)` is the vector `site (x, z)` $=(1,x,x^2,z,z^2)$, and a function $c_0+c_1x+c_2x^2+c_3z+c_4z^2$ is the vector of its five coefficients. `pts m n S` is the set $E(\mathcal K)$ (for `S` in place of $S(\mathcal K)$), and `sel m n O` is the set of the basic functions.
- `Section14.Admissible` in `AsPrinted.lean` is the printed definition, for the full set $S(\mathcal K)$ (`Section14.S`). `adm_of` and `of_adm` there show that it gives `Adm` for this set, and that `Adm` for any set of sites gives it. An AI system wrote this definition from the print. Separate AI readers of two model families compared `Section14.Admissible` with the print, without its name and without the proofs, among altered statements. Both said that it is the printed one. They did not read `Adm`.

### Lemma 14.2 (`lem:basic`)

Printed text:

> Let $\mathcal K$ be admissible. The basic functions of $\mathcal K$ are extreme for $\mathcal K$, and no two of them are proportional.

Status: proved. Lean: `UniquePolytopes.AsPrinted.Section14.count`, `UniquePolytopes.AsPrinted.Section14.lemma_14_2`, `RatPU.B0_adm` (files `Library/Rational/BasicFunctions.lean`, `UniquePolytopes/AsPrinted.lean`).

Formal text:

```lean
def Count : Prop := ∀ (m n : ℤ) (K : Finset (ℤ × ℤ)), Admissible m n K → ((basic m n K).ncard : ℤ) = m + n + 10 + K.card
def Lemma_14_2 : Prop := ∀ (m n : ℤ) (K : Finset (ℤ × ℤ)), Admissible m n K →
  (∀ F ∈ basic m n K, Extreme m n K F) ∧ NoTwoProportional (basic m n K)
theorem B0_adm (m n : ℤ) (O : Finset (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (h : Adm m n O S) :
    ∃ H : Finset Z5, (H : Set Z5) = sel m n O ∧ DualData (pts m n S) (sel m n O) H ∧ (H.card : ℤ) = m + n + 10 + O.card
```

Notes:

- `H` is the set of the basic functions. In `DualData X F H` the fields `nonneg`, `pos` and `rank` say that each function in `H` is extreme: it is non-negative at the forms in `X`, positive at one of them, and the forms at which it is $0$ have the common kernel spanned by it. `indep` says that no two functions in `H` are proportional, and `span` says that they span the space.
- The theorem also has the number $m+n+10+|\mathcal K|$ of the basic functions, which the paper counts in the text before the lemma.
- The set of sites can be smaller than $S(\mathcal K)$; see Definition 14.1.
- `Section14.lemma_14_2` in `AsPrinted.lean` is the printed lemma, and `Section14.count` is the number of the basic functions. An AI system wrote this statement from the print, and Lean proved it from the theorems of `Library/Rational/`. Separate AI readers of two model families compared this statement with the print, without its name and without the proofs, among altered statements. Both said that it is the printed one.

### Theorem 14.3 (`thm:rational`)

Printed text:

> Let $\mathcal K$ be admissible for $(m,n)$. Let $\mathcal G\subset\mathcal F$ be a finite set of functions with rational coefficients that contains the basic functions of $\mathcal K$. Suppose that all functions in $\mathcal G$ are extreme for $\mathcal K$ and that no two of them are proportional. Then there are a linear bijection from $\mathcal F$ to $\mathbb R^5$ and a $4$-polytope $P(\mathcal G)$ with rational vertices such that the bijection maps the functions in $\mathcal G$ to positive multiples of the vectors of the vertices. This polytope has exactly $|\mathcal G|$ vertices, and it is projectively unique.

Status: proved. Lean: `UniquePolytopes.AsPrinted.Section14.theorem_14_3`, `RatPU.partA_proved`, `RatPU.partB_dual_proved` (files `Library/Rational/FormsRecovered.lean`, `Library/Rational/Polytopes.lean`, `UniquePolytopes/AsPrinted.lean`).

Formal text:

```lean
def Theorem_14_3 : Prop := ∀ (m n : ℤ) (K : Finset (ℤ × ℤ)), Admissible m n K → ∀ G : Finset Fn,
  (∀ F ∈ G, ∀ i, ∃ t : ℚ, F i = (t : ℝ)) → basic m n K ⊆ G → (∀ F ∈ G, Extreme m n K F) → NoTwoProportional (G : Set Fn) →
  ∃ (e : Fn ≃ₗ[ℝ] (Fin 5 → ℝ)) (P : Set (Fin 4 → ℝ)), IsPolytope P ∧ ProjectivelyUnique P ∧ (Vertices P).ncard = G.card ∧
    (∀ v ∈ Vertices P, ∀ i, ∃ t : ℚ, v i = (t : ℝ)) ∧
    ∃ p : Fn → Fin 4 → ℝ, Set.BijOn p G (Vertices P) ∧ ∀ F ∈ G, ∃ c : ℝ, 0 < c ∧ e F = c • lift (p F)
theorem partA_proved (m n : ℤ) (O : Finset (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (h : Adm m n O S) : Rigid (pts m n S) (sel m n O)
theorem partB_dual_proved (X F : Set Z5) (H : Finset Z5) (hR : Rigid X F) (hD : DualData X F H) (d : ℕ) (hd : 4 ≤ d) :
    Good d (H.card + (d - 4))
```

Notes:

- `Library/Rational/` has two theorems in place of the printed one. `partA_proved` recovers the forms: the zeros and the signs of the basic functions alone fix the vectors in `pts m n S` up to a linear bijection and positive factors (`Rigid`). This is the claim (14.7) of the printed proof. `partB_dual_proved` recovers the vertices from the forms and gives the polytope.
- `Good d N` says that there is a projectively unique $d$-polytope with $N$ vertices and rational coordinates. So `partB_dual_proved` does not name the linear bijection from $\mathcal F$ to $\mathbb R^5$ of the print; it is in the proof. It is for each $d\ge4$, with $d-4$ pyramids.
- The functions in $\mathcal G$ have integer coefficients in Lean. Nothing is lost: a function with rational coefficients has a positive multiple with integer coefficients, and this multiple gives the same vertex.
- The set of sites can be smaller than $S(\mathcal K)$; see Definition 14.1.
- A separate AI reader compared `partA_proved` with the statement in words in its comment: FAITHFUL. The comment was made more exact after this reading; the Lean statement did not change.
- Credit: the integer grid, the functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler, *Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3. Here the roles of vertices and facets are exchanged, as in Section 14 of the paper.
- `Section14.theorem_14_3` in `AsPrinted.lean` is the whole printed theorem: rational coefficients, the linear bijection, the positive multiples, the number of the vertices, rational coordinates and projective uniqueness. An AI system wrote this statement from the print, and Lean proved it from the theorems of `Library/Rational/`. Separate AI readers of two model families compared this statement with the print, without its name and without the proofs, among altered statements. Both said that it is the printed one.

### Lemma 14.4 (`lem:endid`)

Printed text:

> Write $F_1,\dots,F_4$ for the values of $F\in\mathcal F$ at the four contacts of a function in Table 14.1, in the order of the table. Then
> $2\sigma_-(F)=-F_1+3F_2-3F_3+F_4$ for $w_1$, $2\rho_-(F)=-F_1+3F_2-3F_3+F_4$ for $w_3$, $2\rho_+(F)=3F_1-8F_2+6F_3-F_4$ for $w_5$, $2\sigma_+(F)=-F_1+6F_2-8F_3+3F_4$ for $w_5$.

Status: proved. Lean: `UniquePolytopes.AsPrinted.Section14.lemma_14_4` (file `UniquePolytopes/AsPrinted.lean`).

Formal text:

```lean
def Lemma_14_4 : Prop := ∀ (m n : ℤ) (F : Fn), let v := fun i j => ev F (contacts m n i j).1 (contacts m n i j).2
  2 * sigM F = -v 0 0 + 3 * v 0 1 - 3 * v 0 2 + v 0 3 ∧ 2 * rhoM F = -v 2 0 + 3 * v 2 1 - 3 * v 2 2 + v 2 3 ∧
  2 * rhoP m F = 3 * v 4 0 - 8 * v 4 1 + 6 * v 4 2 - v 4 3 ∧ 2 * sigP n F = -v 4 0 + 6 * v 4 1 - 8 * v 4 2 + 3 * v 4 3
```

Notes:

- The four contacts are those of `Section14.contacts`, in the order of Table 14.1. In `Library/Rational/` these identities are a step inside the proof of `partA_proved`.
- An AI system wrote this statement from the print, and Lean proved it from the theorems of `Library/Rational/`. Separate AI readers of two model families compared this statement with the print, without its name and without the proofs, among altered statements. Both said that it is the printed one.

### Proposition 14.5 (`prop:sets`)

Printed text:

> The following sets are admissible.
> (a) Let $m=n=25$, and let $\mathcal K_{25}$ be the set of the $45$ centres $(a,b(a))$ of the first row of Table 14.2. It has $105$ basic functions. The $119$ functions in Table 14.3 are extreme for $\mathcal K_{25}$. No two of these $224$ functions are proportional.
> (b) Let $m=n=32$, and let $\mathcal K_{32}$ be the set of the $59$ centres $(a,b(a))$ of the second row of Table 14.2. It has $133$ basic functions. The $142$ functions in Table 14.4 are extreme for $\mathcal K_{32}$. No two of these $275$ functions are proportional.
> (c) Let $n=58$, let $m\ge71$ and $0\le j\le2$. Let $\mathcal K_{m,j}$ consist of the $2m-5$ centres $(a,b(a))$ of the last row of Table 14.2 and of the first $j$ of the two centres $(20,59),(60,43)$. It has $3m+63+j$ basic functions.

Status: proved. Lean: `UniquePolytopes.AsPrinted.Section14.prop_14_5_a`, `UniquePolytopes.AsPrinted.Section14.prop_14_5_b`, `UniquePolytopes.AsPrinted.Section14.prop_14_5_c`, `UniquePolytopes.AsPrinted.Section14.b58_exists`, `RatPU.partB_finite_proved`, `RatPU.partB_family_proved`, `RatPU.a25`, `RatPU.f25`, `RatPU.p25`, `RatPU.a32`, `RatPU.f32`, `RatPU.p32`, `RatPU.admB_spec`, `RatPU.okF_spec`, `RatPU.has_of`, `RatPU.fam_adm`, `RatPU.Os_card` (files `Library/Rational/Checker.lean`, `Library/Rational/LargeNumbers.lean`, `Library/Rational/SmallNumbers.lean`, `UniquePolytopes/AsPrinted.lean`).

Formal text:

```lean
def Prop_14_5_a : Prop := Admissible 25 25 (centresOf row25) ∧ (centresOf row25).card = 45 ∧ (basic 25 25 (centresOf row25)).ncard = 105 ∧
  add25.length = 119 ∧ (∀ f ∈ add25, Extreme 25 25 (centresOf row25) (fn f)) ∧
  (basic 25 25 (centresOf row25) ∪ fn '' {f | f ∈ add25}).ncard = 224 ∧ NoTwoProportional (basic 25 25 (centresOf row25) ∪ fn '' {f | f ∈ add25})
def Prop_14_5_b : Prop := Admissible 32 32 (centresOf row32) ∧ (centresOf row32).card = 59 ∧ (basic 32 32 (centresOf row32)).ncard = 133 ∧
  add32.length = 142 ∧ (∀ f ∈ add32, Extreme 32 32 (centresOf row32) (fn f)) ∧
  (basic 32 32 (centresOf row32) ∪ fn '' {f | f ∈ add32}).ncard = 275 ∧ NoTwoProportional (basic 32 32 (centresOf row32) ∪ fn '' {f | f ∈ add32})
def Prop_14_5_c : Prop := ∀ b, IsB58 b → ∀ (m : ℤ) (j : ℕ), 71 ≤ m → j ≤ 2 →
  Admissible m 58 (Kmj b m j) ∧ ((basic m 58 (Kmj b m j)).ncard : ℤ) = 3 * m + 63 + j
theorem b58_exists : ∃ b, IsB58 b
theorem partB_finite_proved (v : ℕ) (h1 : 105 ≤ v) (h2 : v ≤ 275) : Has v
theorem partB_family_proved (v : ℕ) (h : 276 ≤ v) : Has v
theorem a25 : admB 25 25 O25 R25 = true
theorem f25 : L25.all (okF 25 25 R25) = true
theorem p25 : npB 25 25 O25 L25 = true
theorem a32 : admB 32 32 O32 R32 = true
theorem f32 : L32.all (okF 32 32 R32) = true
theorem p32 : npB 32 32 O32 L32 = true
theorem admB_spec {m n : ℕ} {O : List (ℤ × ℤ)} {R : Rows} (h : admB m n O R = true) : Adm m n O.toFinset (Sof R)
theorem okF_spec {m n : ℕ} {R : Rows} {c : Cert} (h : okF m n R c = true) : Fine m n R c.1
theorem has_of (m n : ℕ) (O : List (ℤ × ℤ)) (R : Rows) (L : List Cert) (h1 : admB m n O R = true) (h2 : L.all (okF m n R) = true)
    (h3 : npB m n O L = true) (j : ℕ) (hj : j ≤ L.length) : Has (m + n + 10 + O.length + j)
theorem fam_adm {m : ℤ} (hm : 71 ≤ m) (j : ℕ) : Adm m 58 (Os m j) (Sm m (Os m j))
theorem Os_card {m : ℤ} (hm : 71 ≤ m) {j : ℕ} (hj : j ≤ 2) : ((Os m j).card : ℤ) = 2 * m - 5 + j
```

Notes:

- Parts (a) and (b) are finite checks of tables of integers. `O25`, `R25`, `L25` are the centres, the sites and the further functions for (a), and `O32`, `R32`, `L32` those for (b). `a25` and `a32` with `admB_spec` say that the sets are admissible, `f25` and `f32` with `okF_spec` say that the further functions are extreme, and `p25` and `p32` with the proof of `has_of` that no two functions are proportional. The kernel of Lean does the calculations (`decide +kernel`).
- A script outside this repository compared the tables: the centres and the further functions of `Library/Rational/Tables.lean` and the first $132$ values $b(a)$ of `Library/Rational/LargeNumbers.lean` are those of Tables 14.2 to 14.4, in the same order, and `R25` and `R32` are the full sets $S(\mathcal K_{25})$ and $S(\mathcal K_{32})$, with $286$ and $546$ sites. `AsPrinted.lean` now has these equalities in Lean.
- Part (c) is `fam_adm` and `Os_card`: the set `Os m j` is admissible and has $2m-5+j$ centres. With `B0_adm` it has $m+58+10+2m-5+j=3m+63+j$ basic functions.
- `Has N` says that there are such an admissible set and a set of $N$ functions as in Theorem 14.3. `partB_finite_proved` and `partB_family_proved` have the conclusion that the proof of Theorem 1.1 uses: `Has N` for $105\le N\le275$ and for $N\ge276$.
- `Section14.prop_14_5_a`, `prop_14_5_b` and `prop_14_5_c` in `AsPrinted.lean` are the three printed parts with the printed tables. Lean checks there that the centres and the functions are those of `Library/Rational/Tables.lean`, and that the listed sites are the full sets $S(\mathcal K_{25})$ and $S(\mathcal K_{32})$. `b58_exists` says that there is a function $b(a)$ as in the last row of Table 14.2. An AI system wrote these statements; the numbers of the tables came from the source of the paper by a script. Separate AI readers of two model families compared these statements with the print, without their names and without the proofs, among altered statements. Both said that they are the printed ones.

### Section 14: formulas and Table 14.1

Printed text:

> At the other end forms the functions are positive.

Status: proved. Lean: `UniquePolytopes.AsPrinted.Section14.eq_14_1`, `UniquePolytopes.AsPrinted.Section14.eq_14_3`, `UniquePolytopes.AsPrinted.Section14.eq_14_5`, `UniquePolytopes.AsPrinted.Section14.eq_14_9`, `UniquePolytopes.AsPrinted.Section14.eq_14_10`, `UniquePolytopes.AsPrinted.Section14.table_14_1` (file `UniquePolytopes/AsPrinted.lean`), `UniquePolytopes.AsPrinted.Section14.eq_14_3_real` (file `UniquePolytopes/AsPrintedForms.lean`).

Formal text:

```lean
def Eq_14_1 : Prop := ∀ (m n : ℤ) (F : Fn), (rhoM F = F 2 - F 1 ∧ rhoP m F = (2 * m + 1) * F 2 + F 1 ∧ sigM F = F 4 - F 3 ∧ sigP n F = (2 * n + 1) * F 4 + F 3) ∧
  ∀ t : ℝ, rhoM F = ev F (-1) t - ev F 0 t ∧ rhoP m F = ev F (m + 1) t - ev F m t ∧ sigM F = ev F t (-1) - ev F t 0 ∧ sigP n F = ev F t (n + 1) - ev F t n
def Eq_14_3 : Prop := ∀ (m n a b A B L : ℤ) (F : Fn), (∀ x z, ev F x z = q a b A B L x z) →
  rhoM F = 4 * A * (1 + a) ∧ rhoP m F = 4 * A * (2 * m + 1 - a) ∧ sigM F = 4 * B * (1 + b) ∧ sigP n F = 4 * B * (2 * n + 1 - b)
def Eq_14_3_real : Prop := ∀ (m n : ℤ) (a b A B L : ℝ) (F : Fn), (∀ x z : ℝ, ev F x z = A * (2 * x - a) ^ 2 + B * (2 * z - b) ^ 2 - L) →
  rhoM F = 4 * A * (1 + a) ∧ rhoP m F = 4 * A * (2 * m + 1 - a) ∧ sigM F = 4 * B * (1 + b) ∧ sigP n F = 4 * B * (2 * n + 1 - b)
def Eq_14_5 : Prop := ∀ (c : ℤ × ℤ) (x z : ℤ), 5 ≤ |2 * x - c.1| ∨ 5 ≤ |2 * z - c.2| → 0 < w c x z
def Eq_14_9 : Prop := ∀ (m x z : ℤ), 71 ≤ m → 0 ≤ x → x ≤ m → 0 ≤ z → z ≤ 58 → 6 ≤ x → 0 ≤ ws m 58 0 x z ∧ 0 ≤ ws m 58 2 x z ∧ 0 ≤ ws m 58 3 x z
def Eq_14_10 : Prop := ∀ (m x z : ℤ), 71 ≤ m → 0 ≤ x → x ≤ m → 0 ≤ z → z ≤ 58 → x ≤ m - 7 ∨ (6 ≤ z ∧ z ≤ 52) → 0 ≤ ws m 58 1 x z ∧ 0 ≤ ws m 58 4 x z
def Table_14_1 : Prop := ∀ m n : ℤ, 11 ≤ m → 11 ≤ n → (∀ i j, ws m n i (contacts m n i j).1 (contacts m n i j).2 = 0) ∧
  ∀ (i : Fin 5) (F : Fn), (∀ x z, ev F x z = ws m n i x z) →
    (if i = 2 ∨ i = 3 then rhoM F = 0 else 0 < rhoM F) ∧ (if i = 4 then rhoP m F = 0 else 0 < rhoP m F) ∧
    (if i = 0 ∨ i = 1 then sigM F = 0 else 0 < sigM F) ∧ (if i = 4 then sigP n F = 0 else 0 < sigP n F)
```

Notes:

- The formulas are named by their printed numbers. (14.1) has the end forms and also their form as differences. Formulas (14.2) and (14.4) are part of the definitions `Section14.basic` and `Section14.w`.
- Formula (14.3) has two statements. `eq_14_3_real` is the printed formula: the numbers $a,b,A,B,L$ are any real numbers, because the print puts no condition on them. `eq_14_3` is the case of integers, which the proof of `table_14_1` uses.
- `table_14_1` says that each of the five functions is $0$ at its four contacts and at the end forms that the table lists, and positive at the other end forms (the quoted sentence).
- (14.9) and (14.10) are for $n=58$ and $m\ge71$, as in the proof of Proposition 14.5 (c).
- The next entry has the formulas (14.6), (14.7) and (14.8).
- An AI system wrote these statements from the print, and Lean proved them from the theorems of `Library/Rational/`. Separate AI readers of two model families compared these statements with the print, without their names and without the proofs, among altered statements. Both said that they are the printed ones, with one exception: one family found that `eq_14_3` is formula (14.3) for integers $a,b,A,B,L$ only, and the print does not restrict these numbers. `eq_14_3_real` was written after this finding. No separate reader has compared it with the print.

### Section 14: formulas (14.6), (14.7) and (14.8)

Printed text:

> For $F\in\mathcal G$ let $F'\in\mathbb R^5$ be the vector of the corresponding vertex of $Q$. [...] So there is a linear form $\varepsilon'$ on $\mathbb R^5$ that defines the corresponding face of $Q$. This means that
> $\varepsilon'(F')=0$ if $\varepsilon(F)=0$, $\quad\varepsilon'(F')>0$ if $\varepsilon(F)>0\quad(F\in\mathcal G)$. (14.6)
>
> [...] There is a linear bijection $g$ from the space $\mathcal F^*$ of linear forms on $\mathcal F$ to $W$ such that $\varepsilon'$ is a positive multiple of $g(\varepsilon)$ for each $\varepsilon\in E$. (14.7)
>
> [...] Thus there is one number $\kappa$ with $e_{i-1}+e_{i+1}=\kappa e_i\ (1\le i\le m-2)$, $\ e_{i-2}+e_{i+2}=(\kappa^2-2)e_i\ (2\le i\le m-3)$. (14.8)
> [...] We have $\kappa\ne-1$. [...] For the rows we get (14.8) for the $f_i$, with a number $\kappa'\ne-1$.

Status: proved. Lean: `UniquePolytopes.AsPrinted.Section14.eq_14_6`, `UniquePolytopes.AsPrinted.Section14.eq_14_7`, `UniquePolytopes.AsPrinted.Section14.eq_14_8`, `UniquePolytopes.AsPrinted.Section14.pg_exists`, `UniquePolytopes.AsPrinted.Section14.E_linear` (file `UniquePolytopes/AsPrintedForms.lean`).

Formal text:

```lean
structure Choice (m n : ℤ) (K : Finset (ℤ × ℤ)) (G : Finset Fn) : Prop where
  rational : ∀ F ∈ G, ∀ i, ∃ t : ℚ, F i = (t : ℝ)
  basic_sub : basic m n K ⊆ G
  extreme : ∀ F ∈ G, Extreme m n K F
  noTwo : NoTwoProportional (G : Set Fn)
structure IsPG (G : Finset Fn) (e : Fn ≃ₗ[ℝ] (Fin 5 → ℝ)) (P : Set (Fin 4 → ℝ)) (p : Fn → Fin 4 → ℝ) : Prop where
  polytope : IsPolytope P
  vertices : Set.BijOn p G (Vertices P)
  multiple : ∀ F ∈ G, ∃ c : ℝ, 0 < c ∧ e F = c • lift (p F)
def Signs (m n : ℤ) (K : Finset (ℤ × ℤ)) (A : Set Fn) (F' : Fn → Fin 5 → ℝ) (ε' : Dual ℝ Fn → Dual ℝ (Fin 5 → ℝ)) : Prop :=
  ∀ ε : Dual ℝ Fn, (ε : Fn → ℝ) ∈ E m n K → ∀ F ∈ A, (ε F = 0 → ε' ε (F' F) = 0) ∧ (0 < ε F → 0 < ε' ε (F' F))
def Eq_14_6 : Prop := ∀ (m n : ℤ) (K : Finset (ℤ × ℤ)), Admissible m n K → ∀ G : Finset Fn, Choice m n K G →
  ∀ (e : Fn ≃ₗ[ℝ] (Fin 5 → ℝ)) (P : Set (Fin 4 → ℝ)) (p : Fn → Fin 4 → ℝ), IsPG G e P p →
  ∀ Q : Set (Fin 4 → ℝ), IsPolytope Q → ∀ φ : FaceLattice P ≃o FaceLattice Q,
  ∃ q : Fn → Fin 4 → ℝ, Set.BijOn q G (Vertices Q) ∧
    (∀ F ∈ G, ∃ A : FaceLattice P, (A : Set (Fin 4 → ℝ)) = {p F} ∧ (φ A : Set (Fin 4 → ℝ)) = {q F}) ∧
    ∃ ε' : Dual ℝ Fn → Dual ℝ (Fin 5 → ℝ), Signs m n K G (fun F => lift (q F)) ε' ∧
      ∀ ε : Dual ℝ Fn, (ε : Fn → ℝ) ∈ E m n K → (∀ y ∈ Q, 0 ≤ ε' ε (lift y)) ∧
        ∃ A : FaceLattice P, (A : Set (Fin 4 → ℝ)) = {x | x ∈ P ∧ ε (e.symm (lift x)) = 0} ∧
          (φ A : Set (Fin 4 → ℝ)) = {y | y ∈ Q ∧ ε' ε (lift y) = 0}
def Eq_14_7 : Prop := ∀ (m n : ℤ) (K : Finset (ℤ × ℤ)), Admissible m n K →
  ∀ (F' : Fn → Fin 5 → ℝ) (ε' : Dual ℝ Fn → Dual ℝ (Fin 5 → ℝ)), Signs m n K (basic m n K) F' ε' →
  ∃ g : Dual ℝ Fn ≃ₗ[ℝ] Dual ℝ (Fin 5 → ℝ), ∀ ε : Dual ℝ Fn, (ε : Fn → ℝ) ∈ E m n K → ∃ c : ℝ, 0 < c ∧ ε' ε = c • g ε
noncomputable def normSite (F' : Fn → Fin 5 → ℝ) (ε' : Dual ℝ Fn → Dual ℝ (Fin 5 → ℝ)) (s : ℤ × ℤ) : Dual ℝ (Fin 5 → ℝ) :=
  (ε' (siteForm s) (F' oneFn))⁻¹ • ε' (siteForm s)
structure Split (m n : ℤ) (K : Finset (ℤ × ℤ)) (F' : Fn → Fin 5 → ℝ) (ε' : Dual ℝ Fn → Dual ℝ (Fin 5 → ℝ)) (s₀ : ℤ × ℤ)
    (p q : ℤ → Dual ℝ (Fin 5 → ℝ)) : Prop where
  inR : ∀ x, 0 ≤ x → x ≤ m → p x ∈ Submodule.span ℝ {ε' rhoMForm, ε' (rhoPForm m)}
  inT : ∀ z, 0 ≤ z → z ≤ n → q z ∈ Submodule.span ℝ {ε' sigMForm, ε' (sigPForm n)}
  site : ∀ s ∈ S m n K, normSite F' ε' s = normSite F' ε' s₀ + p s.1 + q s.2
def Recurrence (m : ℤ) (p : ℤ → Dual ℝ (Fin 5 → ℝ)) (κ : ℝ) : Prop :=
  let e := fun i => p (i + 1) - p i
  (∀ i, 1 ≤ i → i ≤ m - 2 → e (i - 1) + e (i + 1) = κ • e i) ∧ ∀ i, 2 ≤ i → i ≤ m - 3 → e (i - 2) + e (i + 2) = (κ ^ 2 - 2) • e i
def Eq_14_8 : Prop := ∀ (m n : ℤ) (K : Finset (ℤ × ℤ)), Admissible m n K →
  ∀ (F' : Fn → Fin 5 → ℝ) (ε' : Dual ℝ Fn → Dual ℝ (Fin 5 → ℝ)), Signs m n K (basic m n K) F' ε' → ∀ s₀ ∈ S m n K,
  (∃ p q, Split m n K F' ε' s₀ p q) ∧ ∀ p q, Split m n K F' ε' s₀ p q →
    (∃ κ : ℝ, κ ≠ -1 ∧ Recurrence m p κ) ∧ ∃ κ' : ℝ, κ' ≠ -1 ∧ Recurrence n q κ'
```

Notes:

- `Eq_14_6` is for each polytope $P(\mathcal G)$ with the two bijections of Theorem 14.3 (`IsPG`). The printed one, the convex hull of the points $F/\Lambda(F)$, is one of them, and `pg_exists` says that there is one. The form $\varepsilon'$ is non-negative on $Q$ and is $0$ on exactly the face of $Q$ that corresponds to the face of $P(\mathcal G)$ at which $\varepsilon$ is $0$.
- `Eq_14_7` and `Eq_14_8` are for all vectors $F'$ and forms $\varepsilon'$ that satisfy (14.6) for the basic functions. The paper has them for the vectors of a polytope $Q$ and says that the proof uses (14.6) only for the basic functions. So the Lean statements say more.
- In `Eq_14_8` the vectors $p_x\in R$ and $q_z\in T$ are given by the properties that Step 3 of the printed proof has for them (`Split`): they exist, and the formula holds for each choice of them. The numbers $\kappa$ and $\kappa'$ are not $-1$.
- `E_linear` says that each element of $E(\mathcal K)$ is a linear form, so "for each linear form in $E(\mathcal K)$" leaves out nothing.
- The Lean proofs take another order than the print. (14.7) comes from `RatPU.partA_proved`, whose proof follows the printed steps, and (14.8) then comes from (14.7), with $\kappa=\kappa'=2$. The printed order, first an unknown number and then the value $2$, is in `RatPU.chain` and `RatPU.two` (`Library/Rational/OnePlane.lean`).
- An AI system wrote these statements from the print, and the same system wrote the proofs. It then made 10 planted changes, each in one definition or statement, and with each of them a proof failed. Separate AI readers of two model families compared these statements with the print, without their names and without the proofs, among altered statements. Both said that they are the printed ones.
