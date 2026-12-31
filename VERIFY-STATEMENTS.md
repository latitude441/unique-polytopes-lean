# Verification guide, second part: the other statements

This file belongs to [VERIFY.md](VERIFY.md), release `unique-polytopes-v2.5`. "Section 1", "Section 4" and "Section 5" of the guide are sections of that file. "Section 12" and the like are sections of the paper.

One entry for each row of `CLAIMS.tsv` that Section 1 does not cover, in the order of that table. The printed text is quoted from `CORRESPONDENCE.md`. In a quotation the keys [CU], [AZ] and [McM] stand for references of the paper; the first part of `CORRESPONDENCE.md` says which, and it explains the words of the readers (SAME, STRONGER, WEAKER). Commit and toolchain: Section 4. Reproduction: Section 5.

A long statement can use many definitions. The entry names those that the statement mentions directly; the text of each definition names those that it uses in turn.

**One habit of the printer.** Lean prints `(⋃ t, f t) = S` without the brackets, as `⋃ t, f t = S`, and the same for `⋂`, `⨅` and `⨆`. The brackets are in the source file. This concerns: `UniquePolytopes.Remark13.labellings_le`, `UniquePolytopes.lem_kernel`, `UniquePolytopes.Text.grid_polytope`, `ShortProofs.Kernel.lem_kernel_short`.

### 1.3, remark, comparison with the published lower bound

**Informal statement** (printed text):

Printed text: the text of Remark 1.3 above, after part (b).

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): Padrol, Philippe and Santos, Math. Ann. 389 (2024), Theorem 1.1, is the named hypothesis PadrolPhilippeSantos_Theorem_1_1.

**Lean theorem** `UniquePolytopes.Remark13.lower_bound_all_types` (file `UniquePolytopes/Remarks/AllTypesLowerBound.lean`):

```lean
theorem UniquePolytopes.Remark13.lower_bound_all_types (pps : UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1)
  (d : ℕ) (hd : 4 ≤ d) :
  ↑d - 3 < ↑d * (↑(d / 2) - 1) ∧
    ∀ (ε : ℝ),
      0 < ε →
        ∃ (N0 : ℕ),
          ∀ (N : ℕ),
            N0 ≤ N →
              ↑N ^ ((↑d - 3 - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.typeNumber N d) ∧
                ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.uniqueNumber N d) ∧
                  UniquePolytopes.Remark13.uniqueNumber N d ≤ UniquePolytopes.Remark13.typeNumber N d
```

```text
'UniquePolytopes.Remark13.lower_bound_all_types' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `pps : UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1`. Source: A. Padrol, E. Philippe and F. Santos, Math. Ann. 389 (2024), Theorem 1.1.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Lean theorem** `UniquePolytopes.Remark13.comparison_dim_four` (file `UniquePolytopes/Remarks/AllTypesLowerBound.lean`):

```lean
theorem UniquePolytopes.Remark13.comparison_dim_four (pps : UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1) (ε : ℝ)
  (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ↑N ^ ((1 - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.typeNumber N 4) ∧
          ↑N ^ ((4 - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.uniqueNumber N 4)
```

```text
'UniquePolytopes.Remark13.comparison_dim_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `pps : UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1`. Source: A. Padrol, E. Philippe and F. Santos, Math. Ann. 389 (2024), Theorem 1.1.
- Conditions of the statement itself:
  - `0 < ε` (named `hε`)

**Definitions of the project:** [`UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark13-padrolphilippesantos-theorem-1-1), [`UniquePolytopes.Remark13.typeNumber`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark13-typenumber), [`UniquePolytopes.Remark13.uniqueNumber`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark13-uniquenumber).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `remark_1_3_comparison` WEAKER. Missing: part (a) and the step on the N! labellings; `VertexNumbers.every_number` and `labellings_le` have them. Its lower bound for the number of all types also has the hypothesis Alon_Theorem_5_1, which the print does not use. `lower_bound_all_types` and `comparison_dim_four` have the printed comparison without this hypothesis.
- Reader: `comparison_dim_four` SAME as the printed comparison for `d = 4`. `lower_bound_all_types` STRONGER: each `d ≥ 4`. Both have the cited theorem as a hypothesis, so they do not give part (b), which is printed without a condition.
- Reader: `remark_1_3_comparison` WEAKER than the whole remark, missing part (a) and the step on the `N!` labellings; these are `VertexNumbers.every_number` and `labellings_le` (STRONGER). No reading compared all of them together with the print.
- The print compares the bounds for `d = 4`, where the exponents are 4 and 1. The theorem has this for each `d ≥ 4`, with the exponents `d(⌊d/2⌋ - 1)` and `d - 3`.
- "So for $d=4$ the exponent $4$ in Theorem 1.2 is larger" is `comparison_dim_four`, which has the two exponents `1 - ε` and `4 - ε`. The last two sentences of the remark say what the comparison does not claim.
- The upper bound `N^((d^2+ε)N)` and the values of the constant for `d = 5, .., 9` are not in the print. The hypothesis `Alon_Theorem_5_1` serves the upper bound only.
- `typeNumber N d` is the number of the types without labels, `labelledNumber N d` that of the labelled types, and `uniqueNumber N d` that of the types of the projectively unique polytopes.

### 1.3, remark, comparison with published bounds, with an upper bound

**Informal statement** (printed text):

Printed text: the text of Remark 1.3 above, after part (b).

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): Padrol, Philippe and Santos, Math. Ann. 389 (2024), Theorem 1.1, is the named hypothesis PadrolPhilippeSantos_Theorem_1_1. Alon, Mathematika 33 (1986), Theorem 5.1, is the named hypothesis Alon_Theorem_5_1; it gives an upper bound that the printed remark does not have.

**Lean theorem** `UniquePolytopes.Remark13.remark_1_3_comparison` (file `UniquePolytopes/Remarks/S1_3.lean`):

```lean
theorem UniquePolytopes.Remark13.remark_1_3_comparison (pps : UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1)
  (alon : UniquePolytopes.Remark13.Alon_Theorem_5_1) :
  ((4 * (4 / 2 - 1) = 4 ∧
        5 * (5 / 2 - 1) = 5 ∧
          6 * (6 / 2 - 1) = 12 ∧ 7 * (7 / 2 - 1) = 14 ∧ 8 * (8 / 2 - 1) = 24 ∧ 9 * (9 / 2 - 1) = 27) ∧
      (∀ (d : ℕ), Even d → ↑d * (↑(d / 2) - 1) = ↑d * (↑d - 2) / 2) ∧
        (∀ (d : ℕ), Odd d → ↑d * (↑(d / 2) - 1) = ↑d * (↑d - 3) / 2) ∧
          ∀ (d : ℕ), 4 ≤ d → ↑d - 3 < ↑d * (↑(d / 2) - 1)) ∧
    ∀ (d : ℕ),
      4 ≤ d →
        ∀ (ε : ℝ),
          0 < ε →
            ∃ (N0 : ℕ),
              ∀ (N : ℕ),
                N0 ≤ N →
                  ↑N ^ ((↑d - 3 - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.typeNumber N d) ∧
                    ↑(UniquePolytopes.Remark13.typeNumber N d) ≤ ↑N ^ ((↑d ^ 2 + ε) * ↑N) ∧
                      ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.uniqueNumber N d) ∧
                        UniquePolytopes.Remark13.uniqueNumber N d ≤ UniquePolytopes.Remark13.typeNumber N d
```

```text
'UniquePolytopes.Remark13.remark_1_3_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `pps : UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1`. Source: A. Padrol, E. Philippe and F. Santos, Math. Ann. 389 (2024), Theorem 1.1.
- **Published theorem, assumed and not proved here:** `alon : UniquePolytopes.Remark13.Alon_Theorem_5_1`. Source: N. Alon, Mathematika 33 (1986), Theorem 5.1. It gives an upper bound that the printed remark does not have.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Remark13.labellings_le` (file `UniquePolytopes/Remarks/S1_3b.lean`):

```lean
theorem UniquePolytopes.Remark13.labellings_le (N d : ℕ) :
  (∀ (t : UniquePolytopes.Remark13.Types N d),
      (UniquePolytopes.Remark13.labellings t).Finite ∧ (UniquePolytopes.Remark13.labellings t).ncard ≤ N.factorial) ∧
    ⋃ (t : UniquePolytopes.Remark13.Types N d), UniquePolytopes.Remark13.labellings t =
        UniquePolytopes.Remark13.Labelled N d ∧
      UniquePolytopes.Remark13.labelledNumber N d ≤ N.factorial * UniquePolytopes.Remark13.typeNumber N d
```

```text
'UniquePolytopes.Remark13.labellings_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark13-padrolphilippesantos-theorem-1-1), [`UniquePolytopes.Remark13.Alon_Theorem_5_1`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark13-alon-theorem-5-1), [`UniquePolytopes.Remark13.typeNumber`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark13-typenumber), [`UniquePolytopes.Remark13.uniqueNumber`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark13-uniquenumber), [`UniquePolytopes.Remark13.Types`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark13-types), [`UniquePolytopes.Remark13.labellings`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark13-labellings), [`UniquePolytopes.Remark13.Labelled`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark13-labelled), [`UniquePolytopes.Remark13.labelledNumber`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark13-labellednumber).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `remark_1_3_comparison` WEAKER. Missing: part (a) and the step on the N! labellings; `VertexNumbers.every_number` and `labellings_le` have them. Its lower bound for the number of all types also has the hypothesis Alon_Theorem_5_1, which the print does not use. `lower_bound_all_types` and `comparison_dim_four` have the printed comparison without this hypothesis.
- Reader: `comparison_dim_four` SAME as the printed comparison for `d = 4`. `lower_bound_all_types` STRONGER: each `d ≥ 4`. Both have the cited theorem as a hypothesis, so they do not give part (b), which is printed without a condition.
- Reader: `remark_1_3_comparison` WEAKER than the whole remark, missing part (a) and the step on the `N!` labellings; these are `VertexNumbers.every_number` and `labellings_le` (STRONGER). No reading compared all of them together with the print.
- The print compares the bounds for `d = 4`, where the exponents are 4 and 1. The theorem has this for each `d ≥ 4`, with the exponents `d(⌊d/2⌋ - 1)` and `d - 3`.
- "So for $d=4$ the exponent $4$ in Theorem 1.2 is larger" is `comparison_dim_four`, which has the two exponents `1 - ε` and `4 - ε`. The last two sentences of the remark say what the comparison does not claim.
- The upper bound `N^((d^2+ε)N)` and the values of the constant for `d = 5, .., 9` are not in the print. The hypothesis `Alon_Theorem_5_1` serves the upper bound only.
- `typeNumber N d` is the number of the types without labels, `labelledNumber N d` that of the labelled types, and `uniqueNumber N d` that of the types of the projectively unique polytopes.

### 2.1, lemma

**Informal statement** (printed text):

> Let $d\ge2$.
>
> **(a)** The pyramid over a projectively unique $d$-polytope is a projectively unique $(d+1)$-polytope.
>
> **(b)** If the pyramids over two $d$-polytopes $P$ and $P'$ are combinatorially equivalent, then $P$ and $P'$ are combinatorially equivalent.
>
> **(c)** Let $L$ be a subfield of $\mathbb R$. The pyramid over a $d$-polytope $P$ has a realization over $L$ if and only if $P$ has one.

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_pyramid_pu` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_pyramid_pu {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v)
  (hu : PU6.ProjectivelyUnique v) {w : Option V → Fin (d + 1) → ℝ} (h : PL.U1.IsPyramidOver v w) :
  PU6.IsPolytope w ∧ PU6.ProjectivelyUnique w
```

```text
'UniquePolytopes.lem_pyramid_pu' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hu`)
  - `PL.U1.IsPyramidOver v w` (named `h`)

**Lean theorem** `UniquePolytopes.lem_pyramid_type` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_pyramid_type {V V' : Type} {d : ℕ} {v : V → Fin d → ℝ} {v' : V' → Fin d → ℝ}
  {w : Option V → Fin (d + 1) → ℝ} {w' : Option V' → Fin (d + 1) → ℝ} (h : PL.U1.IsPyramidOver v w)
  (h' : PL.U1.IsPyramidOver v' w') (hc : PU6.CombEquiv w w') : PU6.CombEquiv v v'
```

```text
'UniquePolytopes.lem_pyramid_type' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U1.IsPyramidOver v w` (named `h`)
  - `PL.U1.IsPyramidOver v' w'` (named `h'`)
  - `PU6.CombEquiv w w'` (named `hc`)

**Lean theorem** `UniquePolytopes.PyramidField.pyramid_realization` (file `UniquePolytopes/Remarks/PyramidField.lean`):

```lean
theorem UniquePolytopes.PyramidField.pyramid_realization {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}
  (hv : UniquePolytopes.Challenge.IsPolytope v) {w : Option V → Fin (d + 1) → ℝ} (hw : PL.U1.IsPyramidOver v w)
  (L : Subfield ℝ) :
  UniquePolytopes.Challenge.HasRealizationOver w L ↔ UniquePolytopes.Challenge.HasRealizationOver v L
```

```text
'UniquePolytopes.PyramidField.pyramid_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)
  - `PL.U1.IsPyramidOver v w` (named `hw`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PL.U1.IsPyramidOver`](VERIFY-DEFINITIONS.md#def-pl-u1-ispyramidover), [`PU6.CombEquiv`](VERIFY-DEFINITIONS.md#def-pu6-combequiv), [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.HasRealizationOver`](VERIFY.md#def-uniquepolytopes-challenge-hasrealizationover).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `lem_pyramid_pu` STRONGER. Each natural number d, not only d >= 2. `lem_pyramid_type` STRONGER. Each natural number d, and the two families need not be polytopes.
- `IsPyramidOver v w`: the base of `w` is the image of `v` under an injective affine map, and the apex is outside of the affine hull of the base.
- More general than the print: `d` is any natural number, and part (b) holds for all families of points.
- Reader for part (c): STRONGER, only in the range of `d`: `pyramid_realization` has every `d`. The pyramid is any pyramid over `v`, with any apex, and `v` need not be projectively unique. The Lean proof is the printed one.
- The Lean proof of (b) is not the printed one: it exchanges the two possible apexes, and the print compares two facets.

### 3.1, lemma

**Informal statement** (printed text):

> The holes and rims are given in Table 3.1, with all choices of signs. For $D'$ and $X'$ we exchange the two coordinates in $D$ and $X$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_holes` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_holes {n : ℕ} (hn : 42 ≤ n) (_h5 : n.Coprime 5) (i j : ZMod n) :
  ({s : PT4.Cap.Cl n | PT4.PapForm.phi s (PT4.Lnk.capPt PT4.Cap.Kind.D (i, j)) < 0} = {(i, j), (i + 1, j)} ∧
      {s : PT4.Cap.Cl n | PT4.PapForm.phi s (PT4.Lnk.capPt PT4.Cap.Kind.D (i, j)) = 0} =
        {(i - 1, j), (i + 2, j), (i, j + 1), (i, j - 1), (i + 1, j + 1), (i + 1, j - 1)}) ∧
    ({s : PT4.Cap.Cl n | PT4.PapForm.phi s (PT4.Lnk.capPt PT4.Cap.Kind.D' (i, j)) < 0} = {(i, j), (i, j + 1)} ∧
        {s : PT4.Cap.Cl n | PT4.PapForm.phi s (PT4.Lnk.capPt PT4.Cap.Kind.D' (i, j)) = 0} =
          {(i, j - 1), (i, j + 2), (i + 1, j), (i - 1, j), (i + 1, j + 1), (i - 1, j + 1)}) ∧
      ({s : PT4.Cap.Cl n | PT4.PapForm.phi s (PT4.Lnk.capPt PT4.Cap.Kind.X (i, j)) < 0} =
            {(i, j), (i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)} ∧
          {s : PT4.Cap.Cl n | PT4.PapForm.phi s (PT4.Lnk.capPt PT4.Cap.Kind.X (i, j)) = 0} =
            {(i + 2, j), (i - 2, j), (i + 1, j + 1), (i + 1, j - 1), (i - 1, j + 1), (i - 1, j - 1)}) ∧
        ({s : PT4.Cap.Cl n | PT4.PapForm.phi s (PT4.Lnk.capPt PT4.Cap.Kind.X' (i, j)) < 0} =
              {(i, j), (i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)} ∧
            {s : PT4.Cap.Cl n | PT4.PapForm.phi s (PT4.Lnk.capPt PT4.Cap.Kind.X' (i, j)) = 0} =
              {(i, j + 2), (i, j - 2), (i + 1, j + 1), (i + 1, j - 1), (i - 1, j + 1), (i - 1, j - 1)}) ∧
          {s : PT4.Cap.Cl n | PT4.PapForm.phi s (PT4.Lnk.capPt PT4.Cap.Kind.O (i, j)) < 0} = {(i, j)} ∧
            {s : PT4.Cap.Cl n | PT4.PapForm.phi s (PT4.Lnk.capPt PT4.Cap.Kind.O (i, j)) = 0} =
              {(i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)}
```

```text
'UniquePolytopes.lem_holes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `_h5`)

**Definitions of the project:** [`PT4.Cap.Cl`](VERIFY-DEFINITIONS.md#def-pt4-cap-cl), [`PT4.PapForm.phi`](VERIFY-DEFINITIONS.md#def-pt4-papform-phi), [`PT4.Lnk.capPt`](VERIFY-DEFINITIONS.md#def-pt4-lnk-cappt), [`PT4.Cap.Kind`](VERIFY-DEFINITIONS.md#def-pt4-cap-kind).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME for `lem_holes`. A separate AI reader read the Lean statement and its definitions without the paper and without the proof; a comparison of that reading with the print found no difference in content. This was before version 2 of the paper; the Lean statement did not change after it.
- Table 3.1 is written out: for each of the five kinds of caps, the set of the cells where the form is negative (the hole) and the set where it is `0` (the rim).
- The assumptions of Section 3 on `n` are hypotheses: `n ≥ 42`, `n` prime to `5`.

### 3.2, lemma

**Informal statement** (printed text):

> If two cells are equal or adjacent and each of them lies in the hole of a cap in $\mathcal C$, then it is the same cap.

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_samecap` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_samecap {n : ℕ} (hn : 42 ≤ n) (_h5 : n.Coprime 5) (S : Finset (PT4.Cap.Cl n))
  (hS : PT4.Lnk.Allowed S) {w w' : Fin 4 → ℝ} (hw : w ∈ PT4.PapForm.CapSet S) (hw' : w' ∈ PT4.PapForm.CapSet S)
  {s s' : PT4.Cap.Cl n} (hs : s = s' ∨ PT4.PapForm.Adj s s') (h : PT4.PapForm.phi s w < 0)
  (h' : PT4.PapForm.phi s' w' < 0) : w = w'
```

```text
'UniquePolytopes.lem_samecap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `_h5`)
  - `PT4.Lnk.Allowed S` (named `hS`)
  - `w ∈ PT4.PapForm.CapSet S` (named `hw`)
  - `w' ∈ PT4.PapForm.CapSet S` (named `hw'`)
  - `s = s' ∨ PT4.PapForm.Adj s s'` (named `hs`)
  - `PT4.PapForm.phi s w < 0` (named `h`)
  - `PT4.PapForm.phi s' w' < 0` (named `h'`)

**Definitions of the project:** [`PT4.Cap.Cl`](VERIFY-DEFINITIONS.md#def-pt4-cap-cl), [`PT4.Lnk.Allowed`](VERIFY-DEFINITIONS.md#def-pt4-lnk-allowed), [`PT4.PapForm.CapSet`](VERIFY-DEFINITIONS.md#def-pt4-papform-capset), [`PT4.PapForm.Adj`](VERIFY-DEFINITIONS.md#def-pt4-papform-adj), [`PT4.PapForm.phi`](VERIFY-DEFINITIONS.md#def-pt4-papform-phi).

**Second proof** `ShortProofs.SameCap.lem_samecap_short` (file `UniquePolytopes/ShortProofs/SameCap.lean`):

```lean
theorem ShortProofs.SameCap.lem_samecap_short {n : ℕ} (hn : 42 ≤ n) (_h5 : n.Coprime 5) (S : Finset (PT4.Cap.Cl n))
  (hS : PT4.Lnk.Allowed S) {w w' : Fin 4 → ℝ} (hw : w ∈ PT4.PapForm.CapSet S) (hw' : w' ∈ PT4.PapForm.CapSet S)
  {s s' : PT4.Cap.Cl n} (hs : s = s' ∨ PT4.PapForm.Adj s s') (h : PT4.PapForm.phi s w < 0)
  (h' : PT4.PapForm.phi s' w' < 0) : w = w'
```

```text
'ShortProofs.SameCap.lem_samecap_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `lem_samecap` SAME. `lem_samecap_short` SAME.
- A cap is given as a point, and "the same cap" says that the two points are equal.
- The set `T` of the paper is `S`.
- Second proof: `ShortProofs.SameCap.lem_samecap_short` in `ShortProofs/SameCap.lean`, with the same statement. It follows the printed proof.

### 3.3, definition

**Informal statement** (printed text):

> $P_{n,T}$ is the convex hull of the $2n$ points $v_t,u_r$ and the $6n+|T|$ caps in $\mathcal C$.

**Status:** definition.

**Lean definition** `PL.U1.Points` (file `Library/PaperForms/CapTable.lean`):

```lean
def PL.U1.Points : {n : ℕ} → Finset (PT4.Cap.Cl n) → Set (Fin 4 → ℝ) :=
fun {n : ℕ} (S : Finset (PT4.Cap.Cl n)) ↦
  {x : Fin 4 → ℝ |
    (∃ (t : ZMod n), x = PT4.Lnk.pr (PT4.Lnk.v t) 0) ∨
      (∃ (r : ZMod n), x = PT4.Lnk.pr 0 (PT4.Lnk.v r)) ∨ x ∈ PT4.PapForm.CapSet S}
```

```text
'PL.U1.Points' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Lean definition** `UniquePolytopes.PrintedDefinitions.P` (file `UniquePolytopes/Remarks/Definitions.lean`):

```lean
def UniquePolytopes.PrintedDefinitions.P : (n : ℕ) → Finset (ZMod n × ZMod n) → Set (Fin 4 → ℝ) :=
fun (n : ℕ) (T : Finset (ZMod n × ZMod n)) ↦
  (convexHull ℝ)
    (((Set.range fun (t : ZMod n) ↦ UniquePolytopes.Challenge.pair (UniquePolytopes.Challenge.vertex t) 0) ∪
        Set.range fun (r : ZMod n) ↦ UniquePolytopes.Challenge.pair 0 (UniquePolytopes.Challenge.vertex r)) ∪
      UniquePolytopes.Challenge.caps T)
```

```text
'UniquePolytopes.PrintedDefinitions.P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Lean theorem** `UniquePolytopes.PrintedDefinitions.definition_3_3` (file `UniquePolytopes/Remarks/Definitions.lean`):

```lean
theorem UniquePolytopes.PrintedDefinitions.definition_3_3 {n : ℕ} (hn : 42 ≤ n) (h5 : n.Coprime 5)
  (T : Finset (ZMod n × ZMod n)) (hT : UniquePolytopes.Challenge.Allowed T) :
  UniquePolytopes.PrintedDefinitions.P n T = (convexHull ℝ) (UniquePolytopes.Challenge.points T) ∧
    ((Set.range fun (t : ZMod n) ↦ UniquePolytopes.Challenge.pair (UniquePolytopes.Challenge.vertex t) 0) ∪
            Set.range fun (r : ZMod n) ↦
              UniquePolytopes.Challenge.pair 0 (UniquePolytopes.Challenge.vertex r)).ncard =
        2 * n ∧
      (UniquePolytopes.Challenge.caps T).ncard = 6 * n + T.card ∧
        Set.extremePoints ℝ (UniquePolytopes.PrintedDefinitions.P n T) = UniquePolytopes.Challenge.points T
```

```text
'UniquePolytopes.PrintedDefinitions.definition_3_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `h5`)
  - `UniquePolytopes.Challenge.Allowed T` (named `hT`)

**Lean theorem** `UniquePolytopes.PrintedDefinitions.points_formal` (file `UniquePolytopes/Remarks/Definitions.lean`):

```lean
theorem UniquePolytopes.PrintedDefinitions.points_formal {n : ℕ} [NeZero n] (T : Finset (ZMod n × ZMod n)) :
  UniquePolytopes.Challenge.points T = PL.U1.Points T
```

```text
'UniquePolytopes.PrintedDefinitions.points_formal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)

**Definitions of the project:** [`PT4.Cap.Cl`](VERIFY-DEFINITIONS.md#def-pt4-cap-cl), [`UniquePolytopes.Challenge.Allowed`](VERIFY.md#def-uniquepolytopes-challenge-allowed), [`UniquePolytopes.PrintedDefinitions.P`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-printeddefinitions-p), [`UniquePolytopes.Challenge.points`](VERIFY.md#def-uniquepolytopes-challenge-points), [`UniquePolytopes.Challenge.pair`](VERIFY.md#def-uniquepolytopes-challenge-pair), [`UniquePolytopes.Challenge.vertex`](VERIFY.md#def-uniquepolytopes-challenge-vertex), [`UniquePolytopes.Challenge.caps`](VERIFY.md#def-uniquepolytopes-challenge-caps), [`PL.U1.Points`](VERIFY-DEFINITIONS.md#def-pl-u1-points).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `Points` SAME. The set of the points v_t, u_r and the caps; the polytope is its convex hull. `P` SAME.
- The definition has the set of the points `v_t`, `u_r` and the caps. `P_{n,T}` is the convex hull of this set (Theorem 3.4). `PT4.Lnk.P S` is the same set as a family with named points, and `PL.U1.points_range` says so.
- `P n T` is the convex hull as printed. `definition_3_3` proves the numbers `2n` and `6n + |T|` for `n ≥ 42` prime to 5, and that the extreme points are these points. `points_formal` says that the point sets of the two forms are equal. Reader: `definition_3_3` STRONGER, `points_formal` SAME.

### 3.5, lemma

**Informal statement** (printed text):

> Let $x$ be one of the points $v_t$, $u_r$, $w\in\mathcal C$. The forms $\varphi_{t,r}$ of all open cells $(t,r)$ with $\varphi_{t,r}(x)=0$ have the common kernel $\langle x\rangle$ in $\mathbb R^5$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_kernel` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_kernel {n : ℕ} (hn : 42 ≤ n) (h5 : n.Coprime 5) (S : Finset (PT4.Cap.Cl n))
  (hS : PT4.Lnk.Allowed S) {x : Fin 4 → ℝ} (hx : x ∈ PL.U1.Points S) :
  ⨅ s ∈ {s : PT4.Cap.Cl n | PT4.PapForm.Open S s ∧ PT4.PapForm.phi s x = 0}, LinearMap.ker (PL.U1.phiL s) = ℝ ∙ (1, x)
```

```text
'UniquePolytopes.lem_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `h5`)
  - `PT4.Lnk.Allowed S` (named `hS`)
  - `x ∈ PL.U1.Points S` (named `hx`)

**Definitions of the project:** [`PT4.Cap.Cl`](VERIFY-DEFINITIONS.md#def-pt4-cap-cl), [`PT4.Lnk.Allowed`](VERIFY-DEFINITIONS.md#def-pt4-lnk-allowed), [`PL.U1.Points`](VERIFY-DEFINITIONS.md#def-pl-u1-points), [`PT4.PapForm.Open`](VERIFY-DEFINITIONS.md#def-pt4-papform-open), [`PT4.PapForm.phi`](VERIFY-DEFINITIONS.md#def-pt4-papform-phi), [`PL.U1.phiL`](VERIFY-DEFINITIONS.md#def-pl-u1-phil).

**Second proof** `ShortProofs.Kernel.lem_kernel_short` (file `UniquePolytopes/ShortProofs/Kernel.lean`):

```lean
theorem ShortProofs.Kernel.lem_kernel_short {n : ℕ} (hn : 42 ≤ n) (h5 : n.Coprime 5) (S : Finset (PT4.Cap.Cl n))
  (hS : PT4.Lnk.Allowed S) {x : Fin 4 → ℝ} (hx : x ∈ PL.U1.Points S) :
  ⨅ s ∈ {s : PT4.Cap.Cl n | PT4.PapForm.Open S s ∧ PT4.PapForm.phi s x = 0}, LinearMap.ker (PL.U1.phiL s) = ℝ ∙ (1, x)
```

```text
'ShortProofs.Kernel.lem_kernel_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `lem_kernel_short` SAME.
- `phiL s` is the linear form `φ_{t,r}` on `ℝ × ℝ^4`, and the point `x` has the vector `(1, x)`.
- Second proof: `ShortProofs.Kernel.lem_kernel_short` in `ShortProofs/Kernel.lean`, with the same statement. It follows the printed proof.

### 3.6, lemma

**Informal statement** (printed text):

> The following holds for $P_{n,T}$.
>
> **(a)** For each open cell $(t,r)$ the function $\varphi_{t,r}$ is the form of a facet of $P_{n,T}$. The vertices of this facet are $v_{t-1},v_t,u_{r-1},u_r$ and the caps in $\mathcal C$ that have $(t,r)$ in the rim.
>
> **(b)** The $8n+|T|$ points $v_t$, $u_r$ and $w\in\mathcal C$ are different vertices of $P_{n,T}$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_facets` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_facets {n : ℕ} {S : Finset (PT4.Cap.Cl n)} (hn : 42 ≤ n) (h5 : n.Coprime 5)
  (hS : PT4.Lnk.Allowed S) :
  (∀ (t r : ZMod n),
      PT4.PapForm.Open S (t, r) →
        (∀ (b : PT4.Lnk.Vx n ↥S), 0 ≤ PT4.PapForm.phi (t, r) (PT4.Lnk.P S b)) ∧
          {b : PT4.Lnk.Vx n ↥S | PT4.PapForm.phi (t, r) (PT4.Lnk.P S b) = 0} = PaperU.FacetNames S t r ∧
            PT4.PapForm.IsFacet (PT4.Lnk.P S) (PaperU.FacetNames S t r)) ∧
    Function.Injective (PT4.Lnk.P S) ∧
      affineSpan ℝ (Set.range (PT4.Lnk.P S)) = ⊤ ∧
        Set.extremePoints ℝ ((convexHull ℝ) (Set.range (PT4.Lnk.P S))) = Set.range (PT4.Lnk.P S) ∧
          Nat.card (PT4.Lnk.Vx n ↥S) = 8 * n + S.card ∧
            (Set.range (PT4.Lnk.P S)).ncard = 8 * n + S.card ∧
              (Set.range fun (c : PT4.Lnk.Cp n ↥S) ↦ PT4.Lnk.P S (Sum.inr c)) = PT4.PapForm.CapSet S
```

```text
'UniquePolytopes.lem_facets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `h5`)
  - `PT4.Lnk.Allowed S` (named `hS`)

**Definitions of the project:** [`PT4.Cap.Cl`](VERIFY-DEFINITIONS.md#def-pt4-cap-cl), [`PT4.Lnk.Allowed`](VERIFY-DEFINITIONS.md#def-pt4-lnk-allowed), [`PT4.PapForm.Open`](VERIFY-DEFINITIONS.md#def-pt4-papform-open), [`PT4.Lnk.Vx`](VERIFY-DEFINITIONS.md#def-pt4-lnk-vx), [`PT4.PapForm.phi`](VERIFY-DEFINITIONS.md#def-pt4-papform-phi), [`PT4.Lnk.P`](VERIFY-DEFINITIONS.md#def-pt4-lnk-p), [`PaperU.FacetNames`](VERIFY-DEFINITIONS.md#def-paperu-facetnames), [`PT4.PapForm.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4-papform-isfacet), [`PT4.Lnk.Cp`](VERIFY-DEFINITIONS.md#def-pt4-lnk-cp), [`PT4.PapForm.CapSet`](VERIFY-DEFINITIONS.md#def-pt4-papform-capset).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME for `lem_facets`. A separate AI reader read the Lean statement and its definitions without the paper and without the proof; a comparison of that reading with the print found no difference in content. This was before version 2 of the paper; the Lean statement did not change after it.
- (a) The Lean statement has three parts: the form is `≥ 0` at all vertices; its zeros are the vertices named in the print; they are the vertices of a facet.
- (b) The points are different, they are the extreme points of their convex hull, and there are `8n + |T|` of them.

### 4.1, lemma

**Informal statement** (printed text):

> $\dim V=\dim U=3$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_planes` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_planes {n : ℕ} {S : Finset (PT4.Cap.Cl n)} (hn : 42 ≤ n) (h5 : n.Coprime 5)
  (hS : PT4.Lnk.Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : PT4.Lnk.Vx n ↥S ≃ κ)
  (hσ : PU6.IsCombIso (PT4.Lnk.P S) q σ) :
  Module.finrank ℝ ↥(PT4.PapForm.VV fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) = 3 ∧
    Module.finrank ℝ ↥(PT4.PapForm.UU fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) = 3
```

```text
'UniquePolytopes.lem_planes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `h5`)
  - `PT4.Lnk.Allowed S` (named `hS`)
  - `PU6.IsCombIso (PT4.Lnk.P S) q σ` (named `hσ`)

**Definitions of the project:** [`PT4.Cap.Cl`](VERIFY-DEFINITIONS.md#def-pt4-cap-cl), [`PT4.Lnk.Allowed`](VERIFY-DEFINITIONS.md#def-pt4-lnk-allowed), [`PT4.Lnk.Vx`](VERIFY-DEFINITIONS.md#def-pt4-lnk-vx), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4.Lnk.P`](VERIFY-DEFINITIONS.md#def-pt4-lnk-p), [`PT4.PapForm.R5`](VERIFY-DEFINITIONS.md#def-pt4-papform-r5), [`PT4.PapForm.VV`](VERIFY-DEFINITIONS.md#def-pt4-papform-vv), [`PT4.PapForm.UU`](VERIFY-DEFINITIONS.md#def-pt4-papform-uu).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME for `lem_planes`. A separate AI reader read the Lean statement and its definitions without the paper and without the proof; a comparison of that reading with the print found no difference in content. This was before version 2 of the paper; the Lean statement did not change after it.
- The setting of Section 4 is written out: `σ` is an isomorphism from the face lattice of `P_{n,T}` to that of `q`. The Lean statement asks nothing else of the family `q`; the paper has a polytope.

### 4.2, lemma

**Informal statement** (printed text):

> $V\cap U$ is a line $\langle o\rangle$, and $V+U=\mathbb R^5$. For a suitable $o$ and suitable positive factors of the forms, there are linear forms $\alpha_t$ on $V$ and $\beta_r$ on $U$ with $\alpha_t(o)=\beta_r(o)=1$ and
>
> $$\psi_{t,r}|_V=\alpha_t,\qquad\psi_{t,r}|_U=\beta_r\qquad\text{for all open cells }(t,r).\tag{4.1}$$

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_centre` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_centre {n : ℕ} {S : Finset (PT4.Cap.Cl n)} (hn : 42 ≤ n) (h5 : n.Coprime 5)
  (hS : PT4.Lnk.Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : PT4.Lnk.Vx n ↥S ≃ κ)
  (_hσ : PU6.IsCombIso (PT4.Lnk.P S) q σ) (ψ : PT4.Cap.Cl n → Module.Dual ℝ PT4.PapForm.R5)
  (hψ : PT4.PapForm.CellForms S (fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) ψ) :
  ∃ (o : PT4.PapForm.R5) (c : PT4.Cap.Cl n → ℝ) (α :
    ZMod n → Module.Dual ℝ ↥(PT4.PapForm.VV fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b)))) (β :
    ZMod n → Module.Dual ℝ ↥(PT4.PapForm.UU fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b)))),
    ((PT4.PapForm.VV fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) ⊓
          PT4.PapForm.UU fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) =
        ℝ ∙ o ∧
      o ≠ 0 ∧
        ((PT4.PapForm.VV fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) ⊔
              PT4.PapForm.UU fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) =
            ⊤ ∧
          (∀ (s : PT4.Cap.Cl n), 0 < c s) ∧
            (PT4.PapForm.CellForms S (fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) fun (s : PT4.Cap.Cl n) ↦ c s • ψ s) ∧
              PT4.PapForm.Centre42 S (fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) (fun (s : PT4.Cap.Cl n) ↦ c s • ψ s) o
                α β
```

```text
'UniquePolytopes.lem_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `h5`)
  - `PT4.Lnk.Allowed S` (named `hS`)
  - `PU6.IsCombIso (PT4.Lnk.P S) q σ` (named `_hσ`)
  - `PT4.PapForm.CellForms S (fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) ψ` (named `hψ`)

**Definitions of the project:** [`PT4.Cap.Cl`](VERIFY-DEFINITIONS.md#def-pt4-cap-cl), [`PT4.Lnk.Allowed`](VERIFY-DEFINITIONS.md#def-pt4-lnk-allowed), [`PT4.Lnk.Vx`](VERIFY-DEFINITIONS.md#def-pt4-lnk-vx), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4.Lnk.P`](VERIFY-DEFINITIONS.md#def-pt4-lnk-p), [`PT4.PapForm.R5`](VERIFY-DEFINITIONS.md#def-pt4-papform-r5), [`PT4.PapForm.CellForms`](VERIFY-DEFINITIONS.md#def-pt4-papform-cellforms), [`PT4.PapForm.VV`](VERIFY-DEFINITIONS.md#def-pt4-papform-vv), [`PT4.PapForm.UU`](VERIFY-DEFINITIONS.md#def-pt4-papform-uu), [`PT4.PapForm.Centre42`](VERIFY-DEFINITIONS.md#def-pt4-papform-centre42).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME for `lem_centre`. A separate AI reader read the Lean statement and its definitions without the paper and without the proof; a comparison of that reading with the print found no difference in content. This was before version 2 of the paper; the Lean statement did not change after it.
- `CellForms` says that `ψ_{t,r}` is a form of the facet of the open cell `(t,r)`. The factors are the numbers `c s > 0`. `Centre42` holds the equations `α_t(o) = β_r(o) = 1` and (4.1).

### 5.1, lemma

**Informal statement** (printed text):

> For each $i$ the line $\alpha_{i-1}\alpha_{i+2}$ is parallel to the line $\alpha_i\alpha_{i+1}$, and the line $\alpha_{i-2}\alpha_{i+2}$ is parallel to the line $\alpha_{i-1}\alpha_{i+1}$. The same holds for the points $\beta_r$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_parallel` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_parallel {n : ℕ} {S : Finset (PT4.Cap.Cl n)} (hn : 42 ≤ n) (h5 : n.Coprime 5)
  (hS : PT4.Lnk.Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (_hq : PU6.IsPolytope q) (σ : PT4.Lnk.Vx n ↥S ≃ κ)
  (_hσ : PU6.IsCombIso (PT4.Lnk.P S) q σ) (ψ : PT4.Cap.Cl n → Module.Dual ℝ PT4.PapForm.R5)
  (hψ : PT4.PapForm.CellForms S (fun (a : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ a))) ψ) (o : PT4.PapForm.R5)
  (α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.VV fun (a : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ a))))
  (β : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.UU fun (a : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ a))))
  (hc : PT4.PapForm.Centre42 S (fun (a : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ a))) ψ o α β) :
  (∀ (i : ZMod n),
      (α (i - 1) ≠ α (i + 2) ∧ α i ≠ α (i + 1) ∧ line[ℝ, α (i - 1), α (i + 2)].Parallel line[ℝ, α i, α (i + 1)]) ∧
        α (i - 2) ≠ α (i + 2) ∧
          α (i - 1) ≠ α (i + 1) ∧ line[ℝ, α (i - 2), α (i + 2)].Parallel line[ℝ, α (i - 1), α (i + 1)]) ∧
    ∀ (i : ZMod n),
      (β (i - 1) ≠ β (i + 2) ∧ β i ≠ β (i + 1) ∧ line[ℝ, β (i - 1), β (i + 2)].Parallel line[ℝ, β i, β (i + 1)]) ∧
        β (i - 2) ≠ β (i + 2) ∧
          β (i - 1) ≠ β (i + 1) ∧ line[ℝ, β (i - 2), β (i + 2)].Parallel line[ℝ, β (i - 1), β (i + 1)]
```

```text
'UniquePolytopes.lem_parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `h5`)
  - `PT4.Lnk.Allowed S` (named `hS`)
  - `PU6.IsPolytope q` (named `_hq`)
  - `PU6.IsCombIso (PT4.Lnk.P S) q σ` (named `_hσ`)
  - `PT4.PapForm.CellForms S (fun (a : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ a))) ψ` (named `hψ`)
  - `PT4.PapForm.Centre42 S (fun (a : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ a))) ψ o α β` (named `hc`)

**Definitions of the project:** [`PT4.Cap.Cl`](VERIFY-DEFINITIONS.md#def-pt4-cap-cl), [`PT4.Lnk.Allowed`](VERIFY-DEFINITIONS.md#def-pt4-lnk-allowed), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4.Lnk.Vx`](VERIFY-DEFINITIONS.md#def-pt4-lnk-vx), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4.Lnk.P`](VERIFY-DEFINITIONS.md#def-pt4-lnk-p), [`PT4.PapForm.R5`](VERIFY-DEFINITIONS.md#def-pt4-papform-r5), [`PT4.PapForm.CellForms`](VERIFY-DEFINITIONS.md#def-pt4-papform-cellforms), [`PT4.PapForm.VV`](VERIFY-DEFINITIONS.md#def-pt4-papform-vv), [`PT4.PapForm.UU`](VERIFY-DEFINITIONS.md#def-pt4-papform-uu), [`PT4.PapForm.Centre42`](VERIFY-DEFINITIONS.md#def-pt4-papform-centre42).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `lem_parallel` SAME. The forms, the point o and the points alpha_t, beta_r are those of Lemma 4.2, and lem_centre says that they exist.
- `∥` is the relation `AffineSubspace.Parallel` of Mathlib: one of the lines is a translate of the other. Lean also proves that the two points of each line are different.

### 5.2, lemma

**Informal statement** (printed text):

> There is an affine bijection $\mathbb R^2\to E_V$ that maps $a_t$ to $\alpha_t$ for all $t$. The same holds for $E_U$ and the points $\beta_t$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_regular` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_regular {n : ℕ} {S : Finset (PT4.Cap.Cl n)} (hn : 42 ≤ n) (h5 : n.Coprime 5)
  (hS : PT4.Lnk.Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : PT4.Lnk.Vx n ↥S ≃ κ)
  (hσ : PU6.IsCombIso (PT4.Lnk.P S) q σ) (ψ : PT4.Cap.Cl n → Module.Dual ℝ PT4.PapForm.R5)
  (hψ : PT4.PapForm.CellForms S (fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) ψ) (o : PT4.PapForm.R5)
  (α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.VV fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))))
  (β : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.UU fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))))
  (hc : PT4.PapForm.Centre42 S (fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) ψ o α β) :
  (∃ (γ : ℝ × ℝ →ᵃ[ℝ] Module.Dual ℝ ↥(PT4.PapForm.VV fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b)))),
      Function.Injective ⇑γ ∧
        Set.range ⇑γ =
            {f : Module.Dual ℝ ↥(PT4.PapForm.VV fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) | f ⟨o, hc.oV⟩ = 1} ∧
          ∀ (t : ZMod n), γ (PT4.Lnk.a t 0, PT4.Lnk.a t 1) = α t) ∧
    ∃ (γ : ℝ × ℝ →ᵃ[ℝ] Module.Dual ℝ ↥(PT4.PapForm.UU fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b)))),
      Function.Injective ⇑γ ∧
        Set.range ⇑γ =
            {f : Module.Dual ℝ ↥(PT4.PapForm.UU fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) | f ⟨o, hc.oU⟩ = 1} ∧
          ∀ (r : ZMod n), γ (PT4.Lnk.a r 0, PT4.Lnk.a r 1) = β r
```

```text
'UniquePolytopes.lem_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `h5`)
  - `PT4.Lnk.Allowed S` (named `hS`)
  - `PU6.IsCombIso (PT4.Lnk.P S) q σ` (named `hσ`)
  - `PT4.PapForm.CellForms S (fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) ψ` (named `hψ`)
  - `PT4.PapForm.Centre42 S (fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) ψ o α β` (named `hc`)

**Definitions of the project:** [`PT4.Cap.Cl`](VERIFY-DEFINITIONS.md#def-pt4-cap-cl), [`PT4.Lnk.Allowed`](VERIFY-DEFINITIONS.md#def-pt4-lnk-allowed), [`PT4.Lnk.Vx`](VERIFY-DEFINITIONS.md#def-pt4-lnk-vx), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4.Lnk.P`](VERIFY-DEFINITIONS.md#def-pt4-lnk-p), [`PT4.PapForm.R5`](VERIFY-DEFINITIONS.md#def-pt4-papform-r5), [`PT4.PapForm.CellForms`](VERIFY-DEFINITIONS.md#def-pt4-papform-cellforms), [`PT4.PapForm.VV`](VERIFY-DEFINITIONS.md#def-pt4-papform-vv), [`PT4.PapForm.UU`](VERIFY-DEFINITIONS.md#def-pt4-papform-uu), [`PT4.PapForm.Centre42`](VERIFY-DEFINITIONS.md#def-pt4-papform-centre42), [`PT4.Lnk.a`](VERIFY-DEFINITIONS.md#def-pt4-lnk-a).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME for `lem_regular`. A separate AI reader read the Lean statement and its definitions without the paper and without the proof; a comparison of that reading with the print found no difference in content. This was before version 2 of the paper; the Lean statement did not change after it.
- An affine bijection from the plane to `E_V` is an injective affine map to the dual of `V` with the image `E_V`.
- The Lean proof is not the printed one: it uses a theorem on the caps as level sets, and not the rotation of the polygon.

### 7.1, proposition

**Informal statement** (printed text):

> Let $d\ge4$.
>
> **(a)** For each $N\ge384+(d-4)$ there is a projectively unique $d$-polytope with exactly $N$ vertices that is not a pyramid. Hence there are infinitely many combinatorial types of such polytopes.
>
> **(b)** Let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(1-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices that are not pyramids, no two of them combinatorially equivalent.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Strength.non_pyramids` (file `UniquePolytopes/Remarks/NonPyramids.lean`):

```lean
theorem UniquePolytopes.Strength.non_pyramids (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : 384 + (d - 4) ≤ N) :
  ∃ (v : Fin N → Fin d → ℝ),
    UniquePolytopes.Challenge.IsPolytope v ∧
      UniquePolytopes.Challenge.ProjectivelyUnique v ∧ ¬UniquePolytopes.Challenge.IsPyramid v
```

```text
'UniquePolytopes.Strength.non_pyramids' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `384 + (d - 4) ≤ N` (named `hN`)

**Lean theorem** `UniquePolytopes.Strength.non_pyramids_infinite` (file `UniquePolytopes/Remarks/NonPyramids.lean`):

```lean
theorem UniquePolytopes.Strength.non_pyramids_infinite (d : ℕ) (hd : 4 ≤ d) :
  UniquePolytopes.Challenge.InfinitelyManyTypes fun {ι : Type} (v : ι → Fin d → ℝ) ↦
    UniquePolytopes.Challenge.ProjectivelyUnique v ∧ ¬UniquePolytopes.Challenge.IsPyramid v
```

```text
'UniquePolytopes.Strength.non_pyramids_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Lean theorem** `UniquePolytopes.Strength.non_pyramid_count` (file `UniquePolytopes/Remarks/NonPyramidCount.lean`):

```lean
theorem UniquePolytopes.Strength.non_pyramid_count (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N₀ : ℕ),
    ∀ (N : ℕ),
      N₀ ≤ N →
        ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
          ↑N ^ ((1 - ε) * ↑N) ≤ ↑K ∧
            (∀ (t : Fin K),
                UniquePolytopes.Challenge.IsPolytope (v t) ∧
                  UniquePolytopes.Challenge.ProjectivelyUnique (v t) ∧ ¬UniquePolytopes.Challenge.IsPyramid (v t)) ∧
              ∀ (s t : Fin K), s ≠ t → ¬UniquePolytopes.Challenge.CombEquiv (v s) (v t)
```

```text
'UniquePolytopes.Strength.non_pyramid_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

**Definitions of the project:** [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.IsPyramid`](VERIFY.md#def-uniquepolytopes-challenge-ispyramid), [`UniquePolytopes.Challenge.InfinitelyManyTypes`](VERIFY.md#def-uniquepolytopes-challenge-infinitelymanytypes), [`UniquePolytopes.Challenge.CombEquiv`](VERIFY.md#def-uniquepolytopes-challenge-combequiv).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `non_pyramids` SAME, for the first sentence of part (a). STRONGER than the first sentence of Theorem 1.1. `non_pyramids_infinite` SAME, for the second sentence of part (a). STRONGER than the second sentence of Theorem 1.1. `non_pyramid_count` SAME, for part (b). The exponent is 1 here and 4 in Theorem 1.2.
- The definitions `IsPolytope`, `ProjectivelyUnique` and `CombEquiv` are those of `Challenge.lean`; `IsPyramid` says that a facet contains all vertices except one.

### 8.1, lemma

**Informal statement** (printed text):

> Let (G2) hold, and let no two caps in $\mathcal C$ be proportional. Let $S$ be a finite set of linear forms on $\mathcal F$ that contains the values at all open cells. Suppose that each form in $S$ is non-negative on the set $\mathcal L=\{v_0,\dots,v_{n-1},u_0,\dots,u_{m-1}\}\cup\mathcal C$. Suppose also that for each $w\in\mathcal C$ the forms in $S$ that are $0$ at $w$ have the common kernel $\langle w\rangle$. Then there are a linear bijection from $\mathcal F$ to $\mathbb R^5$ and a polytope $P$ with the following properties.
>
> **(a)** The bijection maps the elements of $\mathcal L$ to positive multiples of the vectors of the vertices of $P$, and $P$ has $n+m+|\mathcal C|$ vertices.
>
> **(b)** For each open cell $s=(x_t,z_r)$ the value at $s$ is the form of a facet of $P$. The vertices of this facet are $v_{t-1},v_t,u_{r-1},u_r$ and the caps with $s$ in the rim.

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_model` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_model {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set PT4.Arith.Ell} (hn : 5 ≤ n)
  (hm : 5 ≤ m) (hx : ∀ (a b : ℕ), a < b → b < n → x a < x b) (hz : ∀ (a b : ℕ), a < b → b < m → z a < z b)
  (fin : CC.Finite) (hc : ∀ w ∈ CC, PT4.PapForm.IsCap w) (g2 : PT4.PapForm.G2 n m x z CC)
  (np : ∀ w ∈ CC, ∀ w' ∈ CC, w ≠ w' → ∀ (k : ℝ), w'.vec ≠ k • w.vec) (S : Set (Module.Dual ℝ (Fin 5 → ℝ)))
  (hS : S.Finite)
  (val :
    ∀ (t r : ℕ),
      t < n → r < m → PT4.PapForm.OpenC x z CC t r → ∃ ψ ∈ S, ∀ (e : Fin 5 → ℝ), ψ e = PT4.PapForm.fn e (x t) (z r))
  (nonneg : ∀ ψ ∈ S, ∀ (y : PT4.PapForm.Nm n m CC), 0 ≤ ψ (PT4.PapForm.vec8 n m x z CC y))
  (ker : ∀ w ∈ CC, ∀ (e : Fin 5 → ℝ), (∀ ψ ∈ S, ψ w.vec = 0 → ψ e = 0) → ∃ (k : ℝ), e = k • w.vec) :
  ∃ (p : PT4.PapForm.Nm n m CC → Fin 4 → ℝ),
    PT4.PapForm.IsModel n m x z CC p ∧ Function.Injective p ∧ Nat.card (PT4.PapForm.Nm n m CC) = n + m + CC.ncard
```

```text
'UniquePolytopes.lem_model' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `NeZero m` (instance)
  - `5 ≤ n` (named `hn`)
  - `5 ≤ m` (named `hm`)
  - `∀ (a b : ℕ), a < b → b < n → x a < x b` (named `hx`)
  - `∀ (a b : ℕ), a < b → b < m → z a < z b` (named `hz`)
  - `CC.Finite` (named `fin`)
  - `∀ w ∈ CC, PT4.PapForm.IsCap w` (named `hc`)
  - `PT4.PapForm.G2 n m x z CC` (named `g2`)
  - `∀ w ∈ CC, ∀ w' ∈ CC, w ≠ w' → ∀ (k : ℝ), w'.vec ≠ k • w.vec` (named `np`)
  - `S.Finite` (named `hS`)
  - `∀ (t r : ℕ), t < n → r < m → PT4.PapForm.OpenC x z CC t r → ∃ ψ ∈ S, ∀ (e : Fin 5 → ℝ), ψ e = PT4.PapForm.fn e (x t) (z r)` (named `val`)
  - `∀ ψ ∈ S, ∀ (y : PT4.PapForm.Nm n m CC), 0 ≤ ψ (PT4.PapForm.vec8 n m x z CC y)` (named `nonneg`)
  - `∀ w ∈ CC, ∀ (e : Fin 5 → ℝ), (∀ ψ ∈ S, ψ w.vec = 0 → ψ e = 0) → ∃ (k : ℝ), e = k • w.vec` (named `ker`)

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapForm.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-papform-iscap), [`PT4.PapForm.G2`](VERIFY-DEFINITIONS.md#def-pt4-papform-g2), [`PT4.Arith.Ell.vec`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-vec), [`PT4.PapForm.OpenC`](VERIFY-DEFINITIONS.md#def-pt4-papform-openc), [`PT4.PapForm.fn`](VERIFY-DEFINITIONS.md#def-pt4-papform-fn), [`PT4.PapForm.Nm`](VERIFY-DEFINITIONS.md#def-pt4-papform-nm), [`PT4.PapForm.vec8`](VERIFY-DEFINITIONS.md#def-pt4-papform-vec8), [`PT4.PapForm.IsModel`](VERIFY-DEFINITIONS.md#def-pt4-papform-ismodel).

**Second proof** `ShortProofs.Model.lem_model_short` (file `UniquePolytopes/ShortProofs/Model.lean`):

```lean
theorem ShortProofs.Model.lem_model_short {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set PT4.Arith.Ell} (hn : 5 ≤ n)
  (hm : 5 ≤ m) (hx : ∀ (a b : ℕ), a < b → b < n → x a < x b) (hz : ∀ (a b : ℕ), a < b → b < m → z a < z b)
  (fin : CC.Finite) (hc : ∀ w ∈ CC, PT4.PapForm.IsCap w) (g2 : PT4.PapForm.G2 n m x z CC)
  (np : ∀ w ∈ CC, ∀ w' ∈ CC, w ≠ w' → ∀ (k : ℝ), w'.vec ≠ k • w.vec) (S : Set (Module.Dual ℝ (Fin 5 → ℝ)))
  (hS : S.Finite)
  (val :
    ∀ (t r : ℕ),
      t < n → r < m → PT4.PapForm.OpenC x z CC t r → ∃ ψ ∈ S, ∀ (e : Fin 5 → ℝ), ψ e = PT4.PapForm.fn e (x t) (z r))
  (nonneg : ∀ ψ ∈ S, ∀ (y : PT4.PapForm.Nm n m CC), 0 ≤ ψ (PT4.PapForm.vec8 n m x z CC y))
  (ker : ∀ w ∈ CC, ∀ (e : Fin 5 → ℝ), (∀ ψ ∈ S, ψ w.vec = 0 → ψ e = 0) → ∃ (k : ℝ), e = k • w.vec) :
  ∃ (p : PT4.PapForm.Nm n m CC → Fin 4 → ℝ),
    PT4.PapForm.IsModel n m x z CC p ∧ Function.Injective p ∧ Nat.card (PT4.PapForm.Nm n m CC) = n + m + CC.ncard
```

```text
'ShortProofs.Model.lem_model_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `lem_model` SAME. `lem_model_short` SAME.
- `IsModel p` holds the linear bijection, part (a) and part (b).
- The hypothesis on the common kernel asks for one inclusion only. The other one is clear, so the hypothesis is not stronger.
- The columns and rows are strictly increasing sequences with `n, m ≥ 5`, as in Section 8.
- Second proof: `ShortProofs.Model.lem_model_short` in `ShortProofs/Model.lean`, with the same statement. It follows the printed proof.

### 8.2, proposition

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `UniquePolytopes.prop_reduction` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.prop_reduction {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set PT4.Arith.Ell} (hn : 5 ≤ n)
  (hm : 5 ≤ m) (hx : ∀ (a b : ℕ), a < b → b < n → x a < x b) (hz : ∀ (a b : ℕ), a < b → b < m → z a < z b)
  (hc : ∀ w ∈ CC, PT4.PapForm.IsCap w) (g2 : PT4.PapForm.G2 n m x z CC) (g3 : PT4.PapForm.G3 n m x z CC)
  (g4 : PT4.PapForm.G4 n m x z CC) {p : PT4.PapForm.Nm n m CC → Fin 4 → ℝ} (hp : PT4.PapForm.IsModel n m x z CC p)
  {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : PT4.PapForm.Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ) :
  (Module.finrank ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)) = 3 ∧
      Module.finrank ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)) = 3 ∧
        ∃ (o : PT4.PapForm.E5),
          o ≠ 0 ∧ PT4.PapForm.V8 (PT4.PapForm.Xq q σ) ⊓ PT4.PapForm.U8 (PT4.PapForm.Xq q σ) = ℝ ∙ o) ∧
    (∃ (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5), PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ) ∧
      (∀ (φ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5),
          PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) φ →
            ∃ (c : ZMod n → ZMod m → ℝ) (o : PT4.PapForm.E5) (α :
              ZMod n → Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))) (β :
              ZMod m → Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))),
              (∀ (t : ZMod n) (r : ZMod m), 0 < c t r) ∧
                (PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) fun (t : ZMod n) (r : ZMod m) ↦ c t r • φ t r) ∧
                  PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) (fun (t : ZMod n) (r : ZMod m) ↦ c t r • φ t r) o α
                    β) ∧
        ∀ (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5),
          PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ →
            ∀ (o : PT4.PapForm.E5) (α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)))
              (β : ZMod m → Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)))
              (C : PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) ψ o α β),
              PT4.PapForm.V8 (PT4.PapForm.Xq q σ) ⊓ PT4.PapForm.U8 (PT4.PapForm.Xq q σ) = ℝ ∙ o ∧
                (PaperU.ConvexGon ⟨o, C.oV⟩ α ∧ PaperU.ConvexGon ⟨o, C.oU⟩ β) ∧
                  ((∀ (w : PT4.PapForm.E5),
                        ∃ (y : ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))) (y' : ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))),
                          w = ↑y + ↑y') ∧
                      ∀ (y : ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))) (y' : ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)))
                        (t : ZMod n) (r : ZMod m),
                        PT4.PapForm.OpenC x z CC t.val r.val → (ψ t r) (↑y + ↑y') = (α t) y + (β r) y') ∧
                    ∀ (γ : ℝ × ℝ →ᵃ[ℝ] Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))),
                      Function.Injective ⇑γ →
                        Set.range ⇑γ = {a : Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)) | a ⟨o, C.oV⟩ = 1} →
                          (∀ (t : ZMod n), γ (x t.val, x t.val ^ 2) = α t) →
                            ∀ (γ' : ℝ × ℝ →ᵃ[ℝ] Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))),
                              Function.Injective ⇑γ' →
                                Set.range ⇑γ' =
                                    {b : Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)) | b ⟨o, C.oU⟩ = 1} →
                                  (∀ (r : ZMod m), γ' (z r.val, z r.val ^ 2) = β r) →
                                    ∃ (G : PT4.PapForm.E5 ≃ₗ[ℝ] Fin 5 → ℝ),
                                      (∀ (y : PT4.PapForm.E5) (t : ZMod n) (r : ZMod m),
                                          PT4.PapForm.OpenC x z CC t.val r.val →
                                            PT4.PapForm.fn (G y) (x t.val) (z r.val) = (ψ t r) y) ∧
                                        (∀ (t : ZMod n),
                                            ∃ (k : ℝ),
                                              0 < k ∧
                                                G (1, q (σ (Sum.inl t))) =
                                                  k • PT4.PapForm.vec8 n m x z CC (Sum.inl t)) ∧
                                          (∀ (r : ZMod m),
                                              ∃ (k : ℝ),
                                                0 < k ∧
                                                  G (1, q (σ (Sum.inr (Sum.inl r)))) =
                                                    k • PT4.PapForm.vec8 n m x z CC (Sum.inr (Sum.inl r))) ∧
                                            ∀ (w : ↑CC),
                                              PT4.PapForm.Rigid n m x z ↑w →
                                                (∀ (t r : ℕ),
                                                    t < n →
                                                      r < m → (↑w).F (x t) (z r) = 0 → PT4.PapForm.OpenC x z CC t r) →
                                                  ∃ (k : ℝ),
                                                    0 < k ∧
                                                      G (1, q (σ (Sum.inr (Sum.inr w)))) =
                                                        k • PT4.PapForm.vec8 n m x z CC (Sum.inr (Sum.inr w))
```

```text
'UniquePolytopes.prop_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `NeZero m` (instance)
  - `5 ≤ n` (named `hn`)
  - `5 ≤ m` (named `hm`)
  - `∀ (a b : ℕ), a < b → b < n → x a < x b` (named `hx`)
  - `∀ (a b : ℕ), a < b → b < m → z a < z b` (named `hz`)
  - `∀ w ∈ CC, PT4.PapForm.IsCap w` (named `hc`)
  - `PT4.PapForm.G2 n m x z CC` (named `g2`)
  - `PT4.PapForm.G3 n m x z CC` (named `g3`)
  - `PT4.PapForm.G4 n m x z CC` (named `g4`)
  - `PT4.PapForm.IsModel n m x z CC p` (named `hp`)
  - `PU6.IsPolytope q` (named `hq`)
  - `PU6.IsCombIso p q σ` (named `hσ`)

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapForm.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-papform-iscap), [`PT4.PapForm.G2`](VERIFY-DEFINITIONS.md#def-pt4-papform-g2), [`PT4.PapForm.G3`](VERIFY-DEFINITIONS.md#def-pt4-papform-g3), [`PT4.PapForm.G4`](VERIFY-DEFINITIONS.md#def-pt4-papform-g4), [`PT4.PapForm.Nm`](VERIFY-DEFINITIONS.md#def-pt4-papform-nm), [`PT4.PapForm.IsModel`](VERIFY-DEFINITIONS.md#def-pt4-papform-ismodel), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4.PapForm.E5`](VERIFY-DEFINITIONS.md#def-pt4-papform-e5), [`PT4.PapForm.V8`](VERIFY-DEFINITIONS.md#def-pt4-papform-v8), [`PT4.PapForm.Xq`](VERIFY-DEFINITIONS.md#def-pt4-papform-xq), [`PT4.PapForm.U8`](VERIFY-DEFINITIONS.md#def-pt4-papform-u8), [`PT4.PapForm.CellForms8`](VERIFY-DEFINITIONS.md#def-pt4-papform-cellforms8), [`PT4.PapForm.Centre8`](VERIFY-DEFINITIONS.md#def-pt4-papform-centre8), [`PaperU.ConvexGon`](VERIFY-DEFINITIONS.md#def-paperu-convexgon), [`PT4.PapForm.OpenC`](VERIFY-DEFINITIONS.md#def-pt4-papform-openc), [`PT4.PapForm.fn`](VERIFY-DEFINITIONS.md#def-pt4-papform-fn), [`PT4.PapForm.vec8`](VERIFY-DEFINITIONS.md#def-pt4-papform-vec8), [`PT4.PapForm.Rigid`](VERIFY-DEFINITIONS.md#def-pt4-papform-rigid), [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f).

**Second proof** `ShortProofs.Reduction.prop_reduction_short` (file `UniquePolytopes/ShortProofs/Reduction.lean`):

```lean
theorem ShortProofs.Reduction.prop_reduction_short {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set PT4.Arith.Ell}
  (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ (a b : ℕ), a < b → b < n → x a < x b)
  (hz : ∀ (a b : ℕ), a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, PT4.PapForm.IsCap w) (g2 : PT4.PapForm.G2 n m x z CC)
  (g3 : PT4.PapForm.G3 n m x z CC) (g4 : PT4.PapForm.G4 n m x z CC) {p : PT4.PapForm.Nm n m CC → Fin 4 → ℝ}
  (hp : PT4.PapForm.IsModel n m x z CC p) {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q)
  (σ : PT4.PapForm.Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ) :
  (Module.finrank ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)) = 3 ∧
      Module.finrank ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)) = 3 ∧
        ∃ (o : PT4.PapForm.E5),
          o ≠ 0 ∧ PT4.PapForm.V8 (PT4.PapForm.Xq q σ) ⊓ PT4.PapForm.U8 (PT4.PapForm.Xq q σ) = ℝ ∙ o) ∧
    (∃ (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5), PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ) ∧
      (∀ (φ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5),
          PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) φ →
            ∃ (c : ZMod n → ZMod m → ℝ) (o : PT4.PapForm.E5) (α :
              ZMod n → Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))) (β :
              ZMod m → Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))),
              (∀ (t : ZMod n) (r : ZMod m), 0 < c t r) ∧
                (PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) fun (t : ZMod n) (r : ZMod m) ↦ c t r • φ t r) ∧
                  PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) (fun (t : ZMod n) (r : ZMod m) ↦ c t r • φ t r) o α
                    β) ∧
        ∀ (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5),
          PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ →
            ∀ (o : PT4.PapForm.E5) (α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)))
              (β : ZMod m → Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)))
              (C : PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) ψ o α β),
              PT4.PapForm.V8 (PT4.PapForm.Xq q σ) ⊓ PT4.PapForm.U8 (PT4.PapForm.Xq q σ) = ℝ ∙ o ∧
                (PaperU.ConvexGon ⟨o, C.oV⟩ α ∧ PaperU.ConvexGon ⟨o, C.oU⟩ β) ∧
                  ((∀ (w : PT4.PapForm.E5),
                        ∃ (y : ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))) (y' : ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))),
                          w = ↑y + ↑y') ∧
                      ∀ (y : ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))) (y' : ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)))
                        (t : ZMod n) (r : ZMod m),
                        PT4.PapForm.OpenC x z CC t.val r.val → (ψ t r) (↑y + ↑y') = (α t) y + (β r) y') ∧
                    ∀ (γ : ℝ × ℝ →ᵃ[ℝ] Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))),
                      Function.Injective ⇑γ →
                        Set.range ⇑γ = {a : Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)) | a ⟨o, C.oV⟩ = 1} →
                          (∀ (t : ZMod n), γ (x t.val, x t.val ^ 2) = α t) →
                            ∀ (γ' : ℝ × ℝ →ᵃ[ℝ] Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))),
                              Function.Injective ⇑γ' →
                                Set.range ⇑γ' =
                                    {b : Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)) | b ⟨o, C.oU⟩ = 1} →
                                  (∀ (r : ZMod m), γ' (z r.val, z r.val ^ 2) = β r) →
                                    ∃ (G : PT4.PapForm.E5 ≃ₗ[ℝ] Fin 5 → ℝ),
                                      (∀ (y : PT4.PapForm.E5) (t : ZMod n) (r : ZMod m),
                                          PT4.PapForm.OpenC x z CC t.val r.val →
                                            PT4.PapForm.fn (G y) (x t.val) (z r.val) = (ψ t r) y) ∧
                                        (∀ (t : ZMod n),
                                            ∃ (k : ℝ),
                                              0 < k ∧
                                                G (1, q (σ (Sum.inl t))) =
                                                  k • PT4.PapForm.vec8 n m x z CC (Sum.inl t)) ∧
                                          (∀ (r : ZMod m),
                                              ∃ (k : ℝ),
                                                0 < k ∧
                                                  G (1, q (σ (Sum.inr (Sum.inl r)))) =
                                                    k • PT4.PapForm.vec8 n m x z CC (Sum.inr (Sum.inl r))) ∧
                                            ∀ (w : ↑CC),
                                              PT4.PapForm.Rigid n m x z ↑w →
                                                (∀ (t r : ℕ),
                                                    t < n →
                                                      r < m → (↑w).F (x t) (z r) = 0 → PT4.PapForm.OpenC x z CC t r) →
                                                  ∃ (k : ℝ),
                                                    0 < k ∧
                                                      G (1, q (σ (Sum.inr (Sum.inr w)))) =
                                                        k • PT4.PapForm.vec8 n m x z CC (Sum.inr (Sum.inr w))
```

```text
'ShortProofs.Reduction.prop_reduction_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `prop_reduction_short` SAME.
- The setting is written out: `P` is a polytope as in Lemma 8.1 with (G2), (G3), (G4), and `Q` is a polytope with an isomorphism from the face lattice of `P`.
- Part (b) holds for each choice of the facet forms: there are positive factors, a vector `o` and forms `α_t`, `β_r` with (4.1), and (5.1) and (5.2) hold for all such choices.
- Second proof: `ShortProofs.Reduction.prop_reduction_short` in `ShortProofs/Reduction.lean`, with the same statement. It follows the printed proof.

### 9.1, proposition

**Informal statement** (printed text):

> Let $P$ and $Q$ be as in Proposition 8.2. We write $\alpha_x$ and $\beta_z$ for the points of the column $x$ and of the row $z$. Suppose that $\mathcal C$ contains the following caps, that all points in the third column of Table 9.1 are cells for these caps, and that these cells are open:
> a cap $D(i,\cdot)$ for each $i=1,\dots,N-2$ and a cap $X(i,\cdot)$ for each $i=2,\dots,N-2$;
> a cap $D'(\cdot,j)$ for each $j=1,\dots,M-2$ and a cap $X'(\cdot,j)$ for each $j=2,\dots,M-2$;
> and three level caps $L_1(c,c')$, $L_2(d,c')$, $L_3(e,e')$ with integers $c,d,c',e,e'$ such that $4\le c,d\le N-4$, $8\le c'\le M-8$, $8\le e\le N-8$, $4\le e'\le M-4$.
> Then there are affine bijections $\mathbb R^2\to E_V$ with $(k,k^2)\mapsto\alpha_k$ for $k=0,\dots,N$, and $\mathbb R^2\to E_U$ with $(k,k^2)\mapsto\beta_k$ for $k=0,\dots,M$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.prop_integer` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.prop_integer {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set PT4.Arith.Ell} (hn : 5 ≤ n)
  (hm : 5 ≤ m) (hx : ∀ (a b : ℕ), a < b → b < n → x a < x b) (hz : ∀ (a b : ℕ), a < b → b < m → z a < z b)
  (hc : ∀ w ∈ CC, PT4.PapForm.IsCap w) (g2 : PT4.PapForm.G2 n m x z CC) (g3 : PT4.PapForm.G3 n m x z CC)
  (g4 : PT4.PapForm.G4 n m x z CC) {p : PT4.PapForm.Nm n m CC → Fin 4 → ℝ} (hp : PT4.PapForm.IsModel n m x z CC p)
  {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : PT4.PapForm.Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ)
  (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5) (hψ : PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ)
  (o : PT4.PapForm.E5) (α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)))
  (β : ZMod m → Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)))
  (C : PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) ψ o α β) {N M : ℤ}
  (hcol : ∀ (k : ℤ), 0 ≤ k → k ≤ N → ∃ t < n, x t = ↑k) (hrow : ∀ (k : ℤ), 0 ≤ k → k ≤ M → ∃ r < m, z r = ↑k)
  (hD : ∀ (i : ℤ), 1 ≤ i → i ≤ N - 2 → ∃ (j : ℝ), PaperU.HasCap n m x z CC (PaperU.fD (↑i) j) (PaperU.cD (↑i) j))
  (hX : ∀ (i : ℤ), 2 ≤ i → i ≤ N - 2 → ∃ (j : ℝ), PaperU.HasCap n m x z CC (PaperU.fX (↑i) j) (PaperU.cX (↑i) j))
  (hD' : ∀ (j : ℤ), 1 ≤ j → j ≤ M - 2 → ∃ (i : ℝ), PaperU.HasCap n m x z CC (PaperU.fD' i ↑j) (PaperU.cD' i ↑j))
  (hX' : ∀ (j : ℤ), 2 ≤ j → j ≤ M - 2 → ∃ (i : ℝ), PaperU.HasCap n m x z CC (PaperU.fX' i ↑j) (PaperU.cX' i ↑j))
  {c d c' e e' : ℤ} (hc4 : 4 ≤ c ∧ c ≤ N - 4) (hd4 : 4 ≤ d ∧ d ≤ N - 4) (hc8 : 8 ≤ c' ∧ c' ≤ M - 8)
  (he8 : 8 ≤ e ∧ e ≤ N - 8) (he4 : 4 ≤ e' ∧ e' ≤ M - 4)
  (hL1 : PaperU.HasCap n m x z CC (PaperU.fL1 ↑c ↑c') (PaperU.cL1 ↑c ↑c'))
  (hL2 : PaperU.HasCap n m x z CC (PaperU.fL2 ↑d ↑c') (PaperU.cL2 ↑d ↑c'))
  (hL3 : PaperU.HasCap n m x z CC (PaperU.fL3 ↑e ↑e') (PaperU.cL3 ↑e ↑e')) :
  (∃ (γ : ℝ × ℝ →ᵃ[ℝ] Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))),
      Function.Injective ⇑γ ∧
        Set.range ⇑γ = {f : Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)) | f ⟨o, C.oV⟩ = 1} ∧
          ∀ (k : ℤ) (t : ZMod n), 0 ≤ k → k ≤ N → x t.val = ↑k → γ (↑k, ↑k ^ 2) = α t) ∧
    ∃ (γ : ℝ × ℝ →ᵃ[ℝ] Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))),
      Function.Injective ⇑γ ∧
        Set.range ⇑γ = {f : Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)) | f ⟨o, C.oU⟩ = 1} ∧
          ∀ (k : ℤ) (r : ZMod m), 0 ≤ k → k ≤ M → z r.val = ↑k → γ (↑k, ↑k ^ 2) = β r
```

```text
'UniquePolytopes.prop_integer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `NeZero m` (instance)
  - `5 ≤ n` (named `hn`)
  - `5 ≤ m` (named `hm`)
  - `∀ (a b : ℕ), a < b → b < n → x a < x b` (named `hx`)
  - `∀ (a b : ℕ), a < b → b < m → z a < z b` (named `hz`)
  - `∀ w ∈ CC, PT4.PapForm.IsCap w` (named `hc`)
  - `PT4.PapForm.G2 n m x z CC` (named `g2`)
  - `PT4.PapForm.G3 n m x z CC` (named `g3`)
  - `PT4.PapForm.G4 n m x z CC` (named `g4`)
  - `PT4.PapForm.IsModel n m x z CC p` (named `hp`)
  - `PU6.IsPolytope q` (named `hq`)
  - `PU6.IsCombIso p q σ` (named `hσ`)
  - `PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ` (named `hψ`)
  - `PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) ψ o α β` (named `C`)
  - `∀ (k : ℤ), 0 ≤ k → k ≤ N → ∃ t < n, x t = ↑k` (named `hcol`)
  - `∀ (k : ℤ), 0 ≤ k → k ≤ M → ∃ r < m, z r = ↑k` (named `hrow`)
  - `∀ (i : ℤ), 1 ≤ i → i ≤ N - 2 → ∃ (j : ℝ), PaperU.HasCap n m x z CC (PaperU.fD (↑i) j) (PaperU.cD (↑i) j)` (named `hD`)
  - `∀ (i : ℤ), 2 ≤ i → i ≤ N - 2 → ∃ (j : ℝ), PaperU.HasCap n m x z CC (PaperU.fX (↑i) j) (PaperU.cX (↑i) j)` (named `hX`)
  - `∀ (j : ℤ), 1 ≤ j → j ≤ M - 2 → ∃ (i : ℝ), PaperU.HasCap n m x z CC (PaperU.fD' i ↑j) (PaperU.cD' i ↑j)` (named `hD'`)
  - `∀ (j : ℤ), 2 ≤ j → j ≤ M - 2 → ∃ (i : ℝ), PaperU.HasCap n m x z CC (PaperU.fX' i ↑j) (PaperU.cX' i ↑j)` (named `hX'`)
  - `4 ≤ c ∧ c ≤ N - 4` (named `hc4`)
  - `4 ≤ d ∧ d ≤ N - 4` (named `hd4`)
  - `8 ≤ c' ∧ c' ≤ M - 8` (named `hc8`)
  - `8 ≤ e ∧ e ≤ N - 8` (named `he8`)
  - `4 ≤ e' ∧ e' ≤ M - 4` (named `he4`)
  - `PaperU.HasCap n m x z CC (PaperU.fL1 ↑c ↑c') (PaperU.cL1 ↑c ↑c')` (named `hL1`)
  - `PaperU.HasCap n m x z CC (PaperU.fL2 ↑d ↑c') (PaperU.cL2 ↑d ↑c')` (named `hL2`)
  - `PaperU.HasCap n m x z CC (PaperU.fL3 ↑e ↑e') (PaperU.cL3 ↑e ↑e')` (named `hL3`)

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapForm.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-papform-iscap), [`PT4.PapForm.G2`](VERIFY-DEFINITIONS.md#def-pt4-papform-g2), [`PT4.PapForm.G3`](VERIFY-DEFINITIONS.md#def-pt4-papform-g3), [`PT4.PapForm.G4`](VERIFY-DEFINITIONS.md#def-pt4-papform-g4), [`PT4.PapForm.Nm`](VERIFY-DEFINITIONS.md#def-pt4-papform-nm), [`PT4.PapForm.IsModel`](VERIFY-DEFINITIONS.md#def-pt4-papform-ismodel), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4.PapForm.E5`](VERIFY-DEFINITIONS.md#def-pt4-papform-e5), [`PT4.PapForm.CellForms8`](VERIFY-DEFINITIONS.md#def-pt4-papform-cellforms8), [`PT4.PapForm.Xq`](VERIFY-DEFINITIONS.md#def-pt4-papform-xq), [`PT4.PapForm.V8`](VERIFY-DEFINITIONS.md#def-pt4-papform-v8), [`PT4.PapForm.U8`](VERIFY-DEFINITIONS.md#def-pt4-papform-u8), [`PT4.PapForm.Centre8`](VERIFY-DEFINITIONS.md#def-pt4-papform-centre8), [`PaperU.HasCap`](VERIFY-DEFINITIONS.md#def-paperu-hascap), [`PaperU.fD`](VERIFY-DEFINITIONS.md#def-paperu-fd), [`PaperU.cD`](VERIFY-DEFINITIONS.md#def-paperu-cd), [`PaperU.fX`](VERIFY-DEFINITIONS.md#def-paperu-fx), [`PaperU.cX`](VERIFY-DEFINITIONS.md#def-paperu-cx), [`PaperU.fD'`](VERIFY-DEFINITIONS.md#def-paperu-fd-prime), [`PaperU.cD'`](VERIFY-DEFINITIONS.md#def-paperu-cd-prime), [`PaperU.fX'`](VERIFY-DEFINITIONS.md#def-paperu-fx-prime), [`PaperU.cX'`](VERIFY-DEFINITIONS.md#def-paperu-cx-prime), [`PaperU.fL1`](VERIFY-DEFINITIONS.md#def-paperu-fl1), [`PaperU.cL1`](VERIFY-DEFINITIONS.md#def-paperu-cl1), [`PaperU.fL2`](VERIFY-DEFINITIONS.md#def-paperu-fl2), [`PaperU.cL2`](VERIFY-DEFINITIONS.md#def-paperu-cl2), [`PaperU.fL3`](VERIFY-DEFINITIONS.md#def-paperu-fl3), [`PaperU.cL3`](VERIFY-DEFINITIONS.md#def-paperu-cl3).

**Second proof** `ShortProofs.IntegerPoints.prop_integer_short` (file `UniquePolytopes/ShortProofs/IntegerPoints.lean`):

```lean
theorem ShortProofs.IntegerPoints.prop_integer_short {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set PT4.Arith.Ell}
  (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ (a b : ℕ), a < b → b < n → x a < x b)
  (hz : ∀ (a b : ℕ), a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, PT4.PapForm.IsCap w) (g2 : PT4.PapForm.G2 n m x z CC)
  (g3 : PT4.PapForm.G3 n m x z CC) (g4 : PT4.PapForm.G4 n m x z CC) {p : PT4.PapForm.Nm n m CC → Fin 4 → ℝ}
  (hp : PT4.PapForm.IsModel n m x z CC p) {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q)
  (σ : PT4.PapForm.Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ) (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5)
  (hψ : PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ) (o : PT4.PapForm.E5)
  (α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)))
  (β : ZMod m → Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)))
  (C : PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) ψ o α β) {N M : ℤ}
  (hcol : ∀ (k : ℤ), 0 ≤ k → k ≤ N → ∃ t < n, x t = ↑k) (hrow : ∀ (k : ℤ), 0 ≤ k → k ≤ M → ∃ r < m, z r = ↑k)
  (hD : ∀ (i : ℤ), 1 ≤ i → i ≤ N - 2 → ∃ (j : ℝ), PaperU.HasCap n m x z CC (PaperU.fD (↑i) j) (PaperU.cD (↑i) j))
  (hX : ∀ (i : ℤ), 2 ≤ i → i ≤ N - 2 → ∃ (j : ℝ), PaperU.HasCap n m x z CC (PaperU.fX (↑i) j) (PaperU.cX (↑i) j))
  (hD' : ∀ (j : ℤ), 1 ≤ j → j ≤ M - 2 → ∃ (i : ℝ), PaperU.HasCap n m x z CC (PaperU.fD' i ↑j) (PaperU.cD' i ↑j))
  (hX' : ∀ (j : ℤ), 2 ≤ j → j ≤ M - 2 → ∃ (i : ℝ), PaperU.HasCap n m x z CC (PaperU.fX' i ↑j) (PaperU.cX' i ↑j))
  {c d c' e e' : ℤ} (hc4 : 4 ≤ c ∧ c ≤ N - 4) (hd4 : 4 ≤ d ∧ d ≤ N - 4) (hc8 : 8 ≤ c' ∧ c' ≤ M - 8)
  (he8 : 8 ≤ e ∧ e ≤ N - 8) (he4 : 4 ≤ e' ∧ e' ≤ M - 4)
  (hL1 : PaperU.HasCap n m x z CC (PaperU.fL1 ↑c ↑c') (PaperU.cL1 ↑c ↑c'))
  (hL2 : PaperU.HasCap n m x z CC (PaperU.fL2 ↑d ↑c') (PaperU.cL2 ↑d ↑c'))
  (hL3 : PaperU.HasCap n m x z CC (PaperU.fL3 ↑e ↑e') (PaperU.cL3 ↑e ↑e')) :
  (∃ (γ : ℝ × ℝ →ᵃ[ℝ] Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))),
      Function.Injective ⇑γ ∧
        Set.range ⇑γ = {f : Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)) | f ⟨o, C.oV⟩ = 1} ∧
          ∀ (k : ℤ) (t : ZMod n), 0 ≤ k → k ≤ N → x t.val = ↑k → γ (↑k, ↑k ^ 2) = α t) ∧
    ∃ (γ : ℝ × ℝ →ᵃ[ℝ] Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))),
      Function.Injective ⇑γ ∧
        Set.range ⇑γ = {f : Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)) | f ⟨o, C.oU⟩ = 1} ∧
          ∀ (k : ℤ) (r : ZMod m), 0 ≤ k → k ≤ M → z r.val = ↑k → γ (↑k, ↑k ^ 2) = β r
```

```text
'ShortProofs.IntegerPoints.prop_integer_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `prop_integer_short` SAME.
- `HasCap` says that `𝒞` contains the cap with the given formula of Table 9.1, and that the points of the third column of the table are open cells.
- The affine bijections are given as in Lemma 5.2.
- Second proof: `ShortProofs.IntegerPoints.prop_integer_short` in `ShortProofs/IntegerPoints.lean`, with the same statement. It follows the printed proof.

### 10.1, definition

**Informal statement** (printed text):

> An *arithmetic system* consists of integers $N_1,M_1\ge1$, a finite set $Y\subset(0,N_1)$ of real numbers that are not integers, and a finite set $\mathcal C_1$ of caps. Put $N=N_1+100$ and $M=M_1+100$. The columns are the numbers in $\{0,1,\dots,N\}\cup Y$, and the rows are $0,1,\dots,M$. The conditions are as follows.
>
> **(A1)** For $w\in\mathcal C_1$ we have $w(x,z)>0$ if $x\ge N_1$ or $z\ge M_1$.
>
> **(A2)** The hole of each cap in $\mathcal C_1$ is not empty. The holes of different caps in $\mathcal C_1$ are disjoint, and no rim cell of a cap in $\mathcal C_1$ lies in a hole of a cap in $\mathcal C_1$.
>
> **(A3)** All caps in $\mathcal C_1$ are rigid.
>
> **(A4)** The following holds for each family of points $\alpha_x\in\mathbb R^2$, where $x$ runs through the columns. Suppose that the points $\alpha_x$ are the vertices of a convex polygon in the cyclic order of the columns, and that $\alpha_k=(k,k^2)$ for the integers $k=0,\dots,N$. Suppose also that for each $w\in\mathcal C_1$ there are an affine function $f_w$ on $\mathbb R^2$ and a polynomial $g_w$ of degree at most $2$ such that $f_w(\alpha_x)+g_w(z)$ is $0$ at all rim cells $(x,z)$ of $w$ and is not $0$ at some cell. Then $\alpha_x=(x,x^2)$ for all $x\in Y$.

**Status:** definition.

**Lean definition** `PT4.PapLay.System` (file `Library/GridLayout/Definitions.lean`):

```lean
structure PT4.PapLay.System (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell) : Prop
number of parameters: 4
fields:
  PT4.PapLay.System.hN : 1 ≤ N1
  PT4.PapLay.System.hM : 1 ≤ M1
  PT4.PapLay.System.hY : ∀ y ∈ Y, 0 < y ∧ y < ↑N1 ∧ ∀ (k : ℤ), y ≠ ↑k
  PT4.PapLay.System.caps : ∀ w ∈ C₁, PT4.PapLay.IsCap w
  PT4.PapLay.System.A1 : ∀ w ∈ C₁, ∀ (x z : ℝ), ↑N1 ≤ x ∨ ↑M1 ≤ z → 0 < w.F x z
  PT4.PapLay.System.A2hole : ∀ w ∈ C₁,
      ∃ t < PT4.Arith.nn N1 Y, ∃ r < PT4.Arith.mm M1, w.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0
  PT4.PapLay.System.A2disj : ∀ w ∈ C₁,
      ∀ w' ∈ C₁,
        w ≠ w' →
          ∀ t < PT4.Arith.nn N1 Y,
            ∀ r < PT4.Arith.mm M1,
              ¬(w.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0 ∧ w'.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0)
  PT4.PapLay.System.A2rim : ∀ w ∈ C₁,
      ∀ w' ∈ C₁,
        ∀ t < PT4.Arith.nn N1 Y,
          ∀ r < PT4.Arith.mm M1,
            w.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) = 0 → ¬w'.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0
  PT4.PapLay.System.A3 : ∀ w ∈ C₁,
      PT4.PapLay.Rigid (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row w
  PT4.PapLay.System.A4 : PT4.PapLay.A4 N1 M1 Y C₁
constructor:
  PT4.PapLay.System.mk {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell} (hN : 1 ≤ N1) (hM : 1 ≤ M1)
    (hY : ∀ y ∈ Y, 0 < y ∧ y < ↑N1 ∧ ∀ (k : ℤ), y ≠ ↑k) (caps : ∀ w ∈ C₁, PT4.PapLay.IsCap w)
    (A1 : ∀ w ∈ C₁, ∀ (x z : ℝ), ↑N1 ≤ x ∨ ↑M1 ≤ z → 0 < w.F x z)
    (A2hole :
      ∀ w ∈ C₁, ∃ t < PT4.Arith.nn N1 Y, ∃ r < PT4.Arith.mm M1, w.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0)
    (A2disj :
      ∀ w ∈ C₁,
        ∀ w' ∈ C₁,
          w ≠ w' →
            ∀ t < PT4.Arith.nn N1 Y,
              ∀ r < PT4.Arith.mm M1,
                ¬(w.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0 ∧
                    w'.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0))
    (A2rim :
      ∀ w ∈ C₁,
        ∀ w' ∈ C₁,
          ∀ t < PT4.Arith.nn N1 Y,
            ∀ r < PT4.Arith.mm M1,
              w.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) = 0 → ¬w'.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0)
    (A3 : ∀ w ∈ C₁, PT4.PapLay.Rigid (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row w)
    (A4 : PT4.PapLay.A4 N1 M1 Y C₁) : PT4.PapLay.System N1 M1 Y C₁
```

```text
'PT4.PapLay.System' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Lean definition** `UniquePolytopes.PrintedDefinitions.ArithmeticSystem` (file `UniquePolytopes/Remarks/Definitions.lean`):

```lean
structure UniquePolytopes.PrintedDefinitions.ArithmeticSystem (N₁ M₁ : ℕ) (Y : Set ℝ) (C₁ : Set (ℝ → ℝ → ℝ)) : Prop
number of parameters: 4
fields:
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.one_le : 1 ≤ N₁ ∧ 1 ≤ M₁
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.finite_Y : Y.Finite
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.mem_Y : ∀ y ∈ Y, 0 < y ∧ y < ↑N₁ ∧ ∀ (k : ℤ), y ≠ ↑k
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.finite_C : C₁.Finite
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.cap : ∀ w ∈ C₁, UniquePolytopes.PrintedDefinitions.IsCap w
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.A1 : ∀ w ∈ C₁, ∀ (x z : ℝ), ↑N₁ ≤ x ∨ ↑M₁ ≤ z → 0 < w x z
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.A2 : (∀ w ∈ C₁,
        (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
            (UniquePolytopes.PrintedDefinitions.rows M₁) w).Nonempty) ∧
      (∀ w ∈ C₁,
          ∀ w' ∈ C₁,
            w ≠ w' →
              Disjoint
                (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                  (UniquePolytopes.PrintedDefinitions.rows M₁) w)
                (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                  (UniquePolytopes.PrintedDefinitions.rows M₁) w')) ∧
        ∀ w ∈ C₁,
          ∀ w' ∈ C₁,
            Disjoint
              (UniquePolytopes.PrintedDefinitions.rim (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                (UniquePolytopes.PrintedDefinitions.rows M₁) w)
              (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                (UniquePolytopes.PrintedDefinitions.rows M₁) w')
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.A3 : ∀ w ∈ C₁,
      ∀ (F : ℝ → ℝ → ℝ),
        UniquePolytopes.PrintedDefinitions.InF F →
          (∀
              p ∈
                UniquePolytopes.PrintedDefinitions.rim (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                  (UniquePolytopes.PrintedDefinitions.rows M₁) w,
              F p.1 p.2 = 0) →
            ∃ (k : ℝ), ∀ (x z : ℝ), F x z = k * w x z
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.A4 : ∀
      (α : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y) → ℝ × ℝ),
      UniquePolytopes.PrintedDefinitions.IsPolygon (UniquePolytopes.PrintedDefinitions.columns N₁ Y) α →
        (∀ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)) (k : ℕ), ↑x = ↑k → α x = (↑k, ↑k ^ 2)) →
          (∀ w ∈ C₁,
              ∃ (f : ℝ × ℝ →ᵃ[ℝ] ℝ) (g : Polynomial ℝ),
                g.natDegree ≤ 2 ∧
                  (∀ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)),
                      ∀ z ∈ UniquePolytopes.PrintedDefinitions.rows M₁,
                        w (↑x) z = 0 → f (α x) + Polynomial.eval z g = 0) ∧
                    ∃ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)),
                      ∃ z ∈ UniquePolytopes.PrintedDefinitions.rows M₁, f (α x) + Polynomial.eval z g ≠ 0) →
            ∀ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)), ↑x ∈ Y → α x = (↑x, ↑x ^ 2)
constructor:
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.mk {N₁ M₁ : ℕ} {Y : Set ℝ} {C₁ : Set (ℝ → ℝ → ℝ)}
    (one_le : 1 ≤ N₁ ∧ 1 ≤ M₁) (finite_Y : Y.Finite) (mem_Y : ∀ y ∈ Y, 0 < y ∧ y < ↑N₁ ∧ ∀ (k : ℤ), y ≠ ↑k)
    (finite_C : C₁.Finite) (cap : ∀ w ∈ C₁, UniquePolytopes.PrintedDefinitions.IsCap w)
    (A1 : ∀ w ∈ C₁, ∀ (x z : ℝ), ↑N₁ ≤ x ∨ ↑M₁ ≤ z → 0 < w x z)
    (A2 :
      (∀ w ∈ C₁,
          (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
              (UniquePolytopes.PrintedDefinitions.rows M₁) w).Nonempty) ∧
        (∀ w ∈ C₁,
            ∀ w' ∈ C₁,
              w ≠ w' →
                Disjoint
                  (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                    (UniquePolytopes.PrintedDefinitions.rows M₁) w)
                  (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                    (UniquePolytopes.PrintedDefinitions.rows M₁) w')) ∧
          ∀ w ∈ C₁,
            ∀ w' ∈ C₁,
              Disjoint
                (UniquePolytopes.PrintedDefinitions.rim (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                  (UniquePolytopes.PrintedDefinitions.rows M₁) w)
                (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                  (UniquePolytopes.PrintedDefinitions.rows M₁) w'))
    (A3 :
      ∀ w ∈ C₁,
        ∀ (F : ℝ → ℝ → ℝ),
          UniquePolytopes.PrintedDefinitions.InF F →
            (∀
                p ∈
                  UniquePolytopes.PrintedDefinitions.rim (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                    (UniquePolytopes.PrintedDefinitions.rows M₁) w,
                F p.1 p.2 = 0) →
              ∃ (k : ℝ), ∀ (x z : ℝ), F x z = k * w x z)
    (A4 :
      ∀ (α : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y) → ℝ × ℝ),
        UniquePolytopes.PrintedDefinitions.IsPolygon (UniquePolytopes.PrintedDefinitions.columns N₁ Y) α →
          (∀ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)) (k : ℕ), ↑x = ↑k → α x = (↑k, ↑k ^ 2)) →
            (∀ w ∈ C₁,
                ∃ (f : ℝ × ℝ →ᵃ[ℝ] ℝ) (g : Polynomial ℝ),
                  g.natDegree ≤ 2 ∧
                    (∀ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)),
                        ∀ z ∈ UniquePolytopes.PrintedDefinitions.rows M₁,
                          w (↑x) z = 0 → f (α x) + Polynomial.eval z g = 0) ∧
                      ∃ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)),
                        ∃ z ∈ UniquePolytopes.PrintedDefinitions.rows M₁, f (α x) + Polynomial.eval z g ≠ 0) →
              ∀ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)), ↑x ∈ Y → α x = (↑x, ↑x ^ 2)) :
    UniquePolytopes.PrintedDefinitions.ArithmeticSystem N₁ M₁ Y C₁
```

```text
'UniquePolytopes.PrintedDefinitions.ArithmeticSystem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Lean theorem** `UniquePolytopes.PrintedDefinitions.definition_10_1` (file `UniquePolytopes/Remarks/Definitions.lean`):

```lean
theorem UniquePolytopes.PrintedDefinitions.definition_10_1 (N₁ M₁ : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell)
  (hC : ∀ w ∈ C₁, PT4.PapLay.IsCap w) :
  PT4.PapLay.System N₁ M₁ Y C₁ ↔
    UniquePolytopes.PrintedDefinitions.ArithmeticSystem N₁ M₁ (↑Y) (PT4.Arith.Ell.F '' ↑C₁)
```

```text
'UniquePolytopes.PrintedDefinitions.definition_10_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∀ w ∈ C₁, PT4.PapLay.IsCap w` (named `hC`)

**Lean theorem** `UniquePolytopes.PrintedDefinitions.caps_by_numbers` (file `UniquePolytopes/Remarks/Definitions.lean`):

```lean
theorem UniquePolytopes.PrintedDefinitions.caps_by_numbers {C₁ : Set (ℝ → ℝ → ℝ)} (hf : C₁.Finite)
  (hC : ∀ w ∈ C₁, UniquePolytopes.PrintedDefinitions.IsCap w) :
  ∃ (C : Finset PT4.Arith.Ell), (∀ w ∈ C, PT4.PapLay.IsCap w) ∧ PT4.Arith.Ell.F '' ↑C = C₁
```

```text
'UniquePolytopes.PrintedDefinitions.caps_by_numbers' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `C₁.Finite` (named `hf`)
  - `∀ w ∈ C₁, UniquePolytopes.PrintedDefinitions.IsCap w` (named `hC`)

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapLay.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-paplay-iscap), [`PT4.PapLay.System`](VERIFY-DEFINITIONS.md#def-pt4-paplay-system), [`UniquePolytopes.PrintedDefinitions.ArithmeticSystem`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-printeddefinitions-arithmeticsystem), [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f), [`UniquePolytopes.PrintedDefinitions.IsCap`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-printeddefinitions-iscap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- (A4): "the vertices of a convex polygon in the cyclic order of the columns" says that for any two successive points there is an affine function that is `0` at these two and positive at all others.
- `System` gives a cap by five numbers and the columns by their place in the order. `ArithmeticSystem` has the printed conditions, with caps as functions. `definition_10_1` proves that the two agree, and `caps_by_numbers` that each finite set of printed caps comes from such numbers. Reader: SAME for both.

### 10.2, theorem

**Informal statement** (printed text):

> Let an arithmetic system be given. There is a finite set $\mathcal C_0$ of rigid caps such that the set $\mathcal C=\mathcal C_0\cup\mathcal C_1$ satisfies (G1) to (G4), and the polytope $P(\mathcal C)$ is projectively unique. For each subfield $L$ of $\mathbb R$, the polytope $P(\mathcal C)$ has a realization over $L$ if and only if $Y\subset L$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.thm_completion_printed` (file `UniquePolytopes/PrintedCompletion.lean`):

```lean
theorem UniquePolytopes.thm_completion_printed {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell}
  (hs : PT4.PapLay.System N1 M1 Y C₁) :
  ∃ (C₀ : Finset PT4.Arith.Ell) (C : Finset PT4.Arith.Ell),
    ↑C₀ = PT4.PapForm.C0 N1 M1 Y ∧
      (∀ (w : PT4.Arith.Ell), w ∈ C ↔ w ∈ C₀ ∨ w ∈ C₁) ∧
        (∀ w ∈ C₀,
            PT4.PapLay.IsCap w ∧
              PT4.PapLay.Rigid (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row w) ∧
          PT4.PapLay.G1 (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C ∧
            PT4.PapLay.G2 (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C ∧
              PT4.PapLay.G3 (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C ∧
                PT4.PapLay.G4 (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C ∧
                  (∃ (p : PT4.PapLay.Name (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) C → Fin 4 → ℝ),
                      PT4.PapLay.IsP (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C p) ∧
                    ∀ (p : PT4.PapLay.Name (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) C → Fin 4 → ℝ),
                      PT4.PapLay.IsP (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C p →
                        PU6.ProjectivelyUnique p ∧
                          ∀ (L : Subfield ℝ),
                            (∃ (κ : Type) (x : Fintype κ) (w : κ → Fin 4 → ℝ),
                                PU6.IsPolytope w ∧ PU6.CombEquiv p w ∧ ∀ (i : κ) (j : Fin 4), w i j ∈ L) ↔
                              ∀ y ∈ Y, y ∈ L
```

```text
'UniquePolytopes.thm_completion_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapLay.System N1 M1 Y C₁` (named `hs`)

**Lean theorem** `UniquePolytopes.printed_caps` (file `UniquePolytopes/PrintedCompletion.lean`):

```lean
theorem UniquePolytopes.printed_caps {N1 : ℕ} {Y : Finset ℝ} :
  (∀ (t j : ℕ) (y z : ℝ),
      (PT4.PapForm.Dcol N1 Y t j).F y z =
        (y - PT4.Arith.col N1 Y (t - 1)) * (y - PT4.Arith.col N1 Y (t + 1)) /
            ((PT4.Arith.col N1 Y t - PT4.Arith.col N1 Y (t - 1)) *
              (PT4.Arith.col N1 Y (t + 1) - PT4.Arith.col N1 Y t)) +
          1 / 2 * (z - ↑j) * (z - ↑j - 1)) ∧
    ∀ (i j x z : ℝ),
      (PT4.Arith.eD i j).F x z = 1 / 2 * (x - i) * (x - i - 1) + (z - j) ^ 2 - 1 ∧
        (PT4.Arith.eD' i j).F x z = (x - i) ^ 2 - 1 + 1 / 2 * (z - j) * (z - j - 1) ∧
          (PT4.Arith.eX i j).F x z = 1 / 3 * ((x - i) ^ 2 - 1) + (z - j) ^ 2 - 1 ∧
            (PT4.Arith.eX' i j).F x z = (x - i) ^ 2 - 1 + 1 / 3 * ((z - j) ^ 2 - 1) ∧
              { la := 15, mu := 1, rho := 64, c := i, d := j }.F x z = 15 * (x - i) ^ 2 + (z - j) ^ 2 - 64 ∧
                { la := 15, mu := 4, rho := 256, c := i, d := j }.F x z = 15 * (x - i) ^ 2 + 4 * (z - j) ^ 2 - 256 ∧
                  { la := 1, mu := 15, rho := 64, c := i, d := j }.F x z = (x - i) ^ 2 + 15 * (z - j) ^ 2 - 64
```

```text
'UniquePolytopes.printed_caps' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.printed_blocks` (file `UniquePolytopes/PrintedCompletion.lean`):

```lean
theorem UniquePolytopes.printed_blocks {N1 M1 : ℕ} :
  (∀ (j : ℕ),
      (M1 + 57 ≤ j ∧ j ≤ M1 + 97 → PT4.PapForm.pj N1 M1 j = N1 + 60) ∧
        (¬(M1 + 57 ≤ j ∧ j ≤ M1 + 97) → PT4.PapForm.pj N1 M1 j = N1)) ∧
    ∀ (x : ℝ),
      (↑N1 - 3 ≤ x ∧ x ≤ ↑N1 + 37 → PT4.PapForm.qx N1 M1 x = M1 + 60) ∧
        (¬(↑N1 - 3 ≤ x ∧ x ≤ ↑N1 + 37) → PT4.PapForm.qx N1 M1 x = M1)
```

```text
'UniquePolytopes.printed_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.thm_completion` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.thm_completion {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell}
  (hs : PT4.PapLay.System N1 M1 Y C₁) :
  ∃ (C₀ : Finset PT4.Arith.Ell) (C : Finset PT4.Arith.Ell),
    (∀ (w : PT4.Arith.Ell), w ∈ C ↔ w ∈ C₀ ∨ w ∈ C₁) ∧
      (∀ w ∈ C₀,
          PT4.PapLay.IsCap w ∧
            PT4.PapLay.Rigid (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row w) ∧
        PT4.PapLay.G1 (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C ∧
          PT4.PapLay.G2 (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C ∧
            PT4.PapLay.G3 (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C ∧
              PT4.PapLay.G4 (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C ∧
                (∃ (p : PT4.PapLay.Name (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) C → Fin 4 → ℝ),
                    PT4.PapLay.IsP (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C p) ∧
                  ∀ (p : PT4.PapLay.Name (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) C → Fin 4 → ℝ),
                    PT4.PapLay.IsP (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C p →
                      PU6.ProjectivelyUnique p ∧
                        ∀ (L : Subfield ℝ),
                          (∃ (κ : Type) (x : Fintype κ) (w : κ → Fin 4 → ℝ),
                              PU6.IsPolytope w ∧ PU6.CombEquiv p w ∧ ∀ (i : κ) (j : Fin 4), w i j ∈ L) ↔
                            ∀ y ∈ Y, y ∈ L
```

```text
'UniquePolytopes.thm_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapLay.System N1 M1 Y C₁` (named `hs`)

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapLay.System`](VERIFY-DEFINITIONS.md#def-pt4-paplay-system), [`PT4.PapForm.C0`](VERIFY-DEFINITIONS.md#def-pt4-papform-c0), [`PT4.PapLay.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-paplay-iscap), [`PT4.PapLay.Rigid`](VERIFY-DEFINITIONS.md#def-pt4-paplay-rigid), [`PT4.Arith.nn`](VERIFY-DEFINITIONS.md#def-pt4-arith-nn), [`PT4.Arith.mm`](VERIFY-DEFINITIONS.md#def-pt4-arith-mm), [`PT4.Arith.col`](VERIFY-DEFINITIONS.md#def-pt4-arith-col), [`PT4.PapLay.row`](VERIFY-DEFINITIONS.md#def-pt4-paplay-row), [`PT4.PapLay.G1`](VERIFY-DEFINITIONS.md#def-pt4-paplay-g1), [`PT4.PapLay.G2`](VERIFY-DEFINITIONS.md#def-pt4-paplay-g2), [`PT4.PapLay.G3`](VERIFY-DEFINITIONS.md#def-pt4-paplay-g3), [`PT4.PapLay.G4`](VERIFY-DEFINITIONS.md#def-pt4-paplay-g4), [`PT4.PapLay.Name`](VERIFY-DEFINITIONS.md#def-pt4-paplay-name), [`PT4.PapLay.IsP`](VERIFY-DEFINITIONS.md#def-pt4-paplay-isp), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.CombEquiv`](VERIFY-DEFINITIONS.md#def-pu6-combequiv), [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f), [`PT4.PapForm.Dcol`](VERIFY-DEFINITIONS.md#def-pt4-papform-dcol), [`PT4.Arith.eD`](VERIFY-DEFINITIONS.md#def-pt4-arith-ed), [`PT4.Arith.eD'`](VERIFY-DEFINITIONS.md#def-pt4-arith-ed-prime), [`PT4.Arith.eX`](VERIFY-DEFINITIONS.md#def-pt4-arith-ex), [`PT4.Arith.eX'`](VERIFY-DEFINITIONS.md#def-pt4-arith-ex-prime), [`PT4.PapForm.pj`](VERIFY-DEFINITIONS.md#def-pt4-papform-pj), [`PT4.PapForm.qx`](VERIFY-DEFINITIONS.md#def-pt4-papform-qx).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `thm_completion_printed` STRONGER than the printed sentence, because it names the set $\mathcal C_0$; SAME together with the description of the set that the paper gives after the theorem. The reader saw only the Lean statements and their definitions, and another reader compared this reading with the print.
- The set $\mathcal C_0$ of the paper is `PT4.PapForm.C0`. `printed_caps` compares its caps with (10.1) and with the functions of Table 9.1; the table has also the rim cells of the caps, and they are not in this theorem. `printed_blocks` is the printed rule for the numbers $p$ and $q$.
- `thm_completion` says only that some set $\mathcal C_0$ exists, as the printed sentence does (statement reader: SAME for that sentence). Its proof uses another set, `PT4.PapLay.C0`: there the rows of the three caps $D'_x$ depend on the number of the column $x$ in the order of the columns, and in the print they depend on the value of $x$. So `thm_completion` alone does not give the theorem for the set that the paper describes.
- The proof of `thm_completion_printed` follows the print with one difference: that $Y\subset L$ if $P(\mathcal C)$ has a realization over $L$ is shown with linear relations between the functions $v_t$, and not with affine coordinates of the points.
- The condition `Y ⊂ L` is `∀ y ∈ Y, y ∈ L`.
- `IsP p` says that `p` is the polytope `P(𝒞)`, by parts (a) and (b) of Lemma 8.1. The theorem says that such a `p` exists, and that the two properties hold for each of them.

### 10.3, lemma

**Informal statement** (printed text):

> Let $\mathcal C_1$ be a finite set of caps with (A1), and let $\mathcal C=\mathcal C_0\cup\mathcal C_1$.
>
> **(a)** All caps in $\mathcal C_0$ are rigid. Their holes are not empty, are disjoint from each other and from the holes of the caps in $\mathcal C_1$, and all their rim cells are open. All these hole cells and rim cells are in the columns $x\ge N_1$ or in the rows $z\ge M_1$. No hole cell of a cap in $\mathcal C_0$ is in the first or the last column or row.
>
> **(b)** $\mathcal C$ satisfies (G2), (G3) and (G4). If $\mathcal C_1$ satisfies (A2), then $\mathcal C$ satisfies (G1) too.

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_host` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_host {N1 M1 : ℕ} {Y : Finset ℝ} {C1 : Set PT4.Arith.Ell} (hD : PT4.PapForm.Dat N1 M1 Y C1)
  (hA : PT4.PapForm.A1 N1 M1 C1) :
  ((PT4.PapForm.C0 N1 M1 Y).Finite ∧
      ∀ w ∈ PT4.PapForm.C0 N1 M1 Y,
        PT4.PapForm.IsCap w ∧
          PT4.PapForm.Rigid (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapForm.row w) ∧
    (∀ w ∈ PT4.PapForm.C0 N1 M1 Y,
        ∃ (t : ℕ) (r : ℕ),
          t < PT4.Arith.nn N1 Y ∧ r < PT4.Arith.mm M1 ∧ w.F (PT4.Arith.col N1 Y t) (PT4.PapForm.row r) < 0) ∧
      (∀ w ∈ PT4.PapForm.C0 N1 M1 Y,
          ∀ w' ∈ PT4.PapForm.C0 N1 M1 Y ∪ C1,
            w ≠ w' →
              ∀ (t r : ℕ),
                t < PT4.Arith.nn N1 Y →
                  r < PT4.Arith.mm M1 →
                    ¬(w.F (PT4.Arith.col N1 Y t) (PT4.PapForm.row r) < 0 ∧
                        w'.F (PT4.Arith.col N1 Y t) (PT4.PapForm.row r) < 0)) ∧
        (∀ w ∈ PT4.PapForm.C0 N1 M1 Y,
            ∀ (t r : ℕ),
              t < PT4.Arith.nn N1 Y →
                r < PT4.Arith.mm M1 →
                  w.F (PT4.Arith.col N1 Y t) (PT4.PapForm.row r) = 0 →
                    PT4.PapForm.OpenC (PT4.Arith.col N1 Y) PT4.PapForm.row (PT4.PapForm.C0 N1 M1 Y ∪ C1) t r) ∧
          (∀ w ∈ PT4.PapForm.C0 N1 M1 Y,
              ∀ (t r : ℕ),
                t < PT4.Arith.nn N1 Y →
                  r < PT4.Arith.mm M1 →
                    w.F (PT4.Arith.col N1 Y t) (PT4.PapForm.row r) < 0 ∨
                        w.F (PT4.Arith.col N1 Y t) (PT4.PapForm.row r) = 0 →
                      ↑N1 ≤ PT4.Arith.col N1 Y t ∨ ↑M1 ≤ PT4.PapForm.row r) ∧
            (∀ w ∈ PT4.PapForm.C0 N1 M1 Y,
                ∀ (t r : ℕ),
                  t < PT4.Arith.nn N1 Y →
                    r < PT4.Arith.mm M1 →
                      w.F (PT4.Arith.col N1 Y t) (PT4.PapForm.row r) < 0 →
                        t ≠ 0 ∧ t ≠ PT4.Arith.nn N1 Y - 1 ∧ r ≠ 0 ∧ r ≠ PT4.Arith.mm M1 - 1) ∧
              PT4.PapForm.G2 (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapForm.row
                  (PT4.PapForm.C0 N1 M1 Y ∪ C1) ∧
                PT4.PapForm.G3 (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapForm.row
                    (PT4.PapForm.C0 N1 M1 Y ∪ C1) ∧
                  PT4.PapForm.G4 (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapForm.row
                      (PT4.PapForm.C0 N1 M1 Y ∪ C1) ∧
                    (PT4.PapForm.A2 (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapForm.row C1 →
                      PT4.PapForm.G1 (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapForm.row
                        (PT4.PapForm.C0 N1 M1 Y ∪ C1))
```

```text
'UniquePolytopes.lem_host' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapForm.Dat N1 M1 Y C1` (named `hD`)
  - `PT4.PapForm.A1 N1 M1 C1` (named `hA`)

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapForm.Dat`](VERIFY-DEFINITIONS.md#def-pt4-papform-dat), [`PT4.PapForm.A1`](VERIFY-DEFINITIONS.md#def-pt4-papform-a1), [`PT4.PapForm.C0`](VERIFY-DEFINITIONS.md#def-pt4-papform-c0), [`PT4.PapForm.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-papform-iscap), [`PT4.PapForm.Rigid`](VERIFY-DEFINITIONS.md#def-pt4-papform-rigid), [`PT4.Arith.nn`](VERIFY-DEFINITIONS.md#def-pt4-arith-nn), [`PT4.Arith.mm`](VERIFY-DEFINITIONS.md#def-pt4-arith-mm), [`PT4.Arith.col`](VERIFY-DEFINITIONS.md#def-pt4-arith-col), [`PT4.PapForm.row`](VERIFY-DEFINITIONS.md#def-pt4-papform-row), [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f), [`PT4.PapForm.OpenC`](VERIFY-DEFINITIONS.md#def-pt4-papform-openc), [`PT4.PapForm.G2`](VERIFY-DEFINITIONS.md#def-pt4-papform-g2), [`PT4.PapForm.G3`](VERIFY-DEFINITIONS.md#def-pt4-papform-g3), [`PT4.PapForm.G4`](VERIFY-DEFINITIONS.md#def-pt4-papform-g4), [`PT4.PapForm.A2`](VERIFY-DEFINITIONS.md#def-pt4-papform-a2), [`PT4.PapForm.G1`](VERIFY-DEFINITIONS.md#def-pt4-papform-g1).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `lem_host` SAME.
- `C0 N1 M1 Y` is the set of caps `𝒞_0` that Section 10 defines, with the formulas of Table 9.1 and (10.1).
- `Dat` holds the conditions of Definition 10.1 on the numbers and on `𝒞_1` before (A1).

### 11.1, lemma

**Informal statement** (printed text):

> Suppose that $\mathcal C_1$ contains the caps that are named in each part.
>
> **(a)** The chord cap for $\{x_1,x_2\},\{x_3,x_4\}$ forces that the lines $\alpha_{x_1}\alpha_{x_2}$ and $\alpha_{x_3}\alpha_{x_4}$ are parallel.
>
> **(b)** Let $s$ be a real number that is not an integer, and let $s$ and $s+1$ be columns. For three different integers $j<s$, take a chord cap for $\{j-1,s+1\},\{j,s\}$. Then there is a real number $s'$ such that $s$ is good with the value $s'$ and $s+1$ is good with the value $s'+1$.
>
> **(c)** Let $x$ be a column, and let $y,y_1,y_2$ and $\bar y,\bar y_1,\bar y_2$ be good columns with $y\ne\bar y$, $x+y=y_1+y_2$ and $x+\bar y=\bar y_1+\bar y_2$. Take the chord caps for $\{x,y\},\{y_1,y_2\}$ and for $\{x,\bar y\},\{\bar y_1,\bar y_2\}$. If $y_1'+y_2'-y'=\bar y_1'+\bar y_2'-\bar y'$, then $x$ is good with this value.
>
> **(d)** Let $r+1,p+1,1-p$ be good with the values $r'+1,p'+1,1-p'$. The square cap for $p$ forces $r'=\frac12p'^2$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_arith_par` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_arith_par {n m : ℕ} {x z : ℕ → ℝ} {C₁ : Finset PT4.Arith.Ell} {α : ℝ → ℝ × ℝ}
  (S : PT4.PapLay.Setting n m x z C₁ α) {p q r s d : ℝ} {w : PT4.Arith.Ell} (hc : PT4.PapLay.ChordFor p q r s d w)
  (hw : w ∈ C₁) (c1 : PT4.PapLay.IsCol n x p) (c2 : PT4.PapLay.IsCol n x q) (c3 : PT4.PapLay.IsCol n x r)
  (c4 : PT4.PapLay.IsCol n x s) (r0 : PT4.PapLay.IsCol m z d) (r1 : PT4.PapLay.IsCol m z (d - 1))
  (r2 : PT4.PapLay.IsCol m z (d + 1)) : PT4.PapLay.Par (α p) (α q) (α r) (α s)
```

```text
'UniquePolytopes.lem_arith_par' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapLay.Setting n m x z C₁ α` (named `S`)
  - `PT4.PapLay.ChordFor p q r s d w` (named `hc`)
  - `w ∈ C₁` (named `hw`)
  - `PT4.PapLay.IsCol n x p` (named `c1`)
  - `PT4.PapLay.IsCol n x q` (named `c2`)
  - `PT4.PapLay.IsCol n x r` (named `c3`)
  - `PT4.PapLay.IsCol n x s` (named `c4`)
  - `PT4.PapLay.IsCol m z d` (named `r0`)
  - `PT4.PapLay.IsCol m z (d - 1)` (named `r1`)
  - `PT4.PapLay.IsCol m z (d + 1)` (named `r2`)

**Lean theorem** `UniquePolytopes.lem_arith_new` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_arith_new {n m : ℕ} {x z : ℕ → ℝ} {C₁ : Finset PT4.Arith.Ell} {α : ℝ → ℝ × ℝ}
  (S : PT4.PapLay.Setting n m x z C₁ α) {s : ℝ} (_hs : ∀ (k : ℤ), s ≠ ↑k) (c0 : PT4.PapLay.IsCol n x s)
  (c1 : PT4.PapLay.IsCol n x (s + 1)) (j : Fin 3 → ℤ) (hj : Function.Injective j) (_js : ∀ (i : Fin 3), ↑(j i) < s)
  (w : Fin 3 → PT4.Arith.Ell) (d : Fin 3 → ℝ)
  (hc : ∀ (i : Fin 3), PT4.PapLay.ChordFor (↑(j i) - 1) (s + 1) (↑(j i)) s (d i) (w i)) (hw : ∀ (i : Fin 3), w i ∈ C₁)
  (cj : ∀ (i : Fin 3), PT4.PapLay.IsCol n x ↑(j i)) (cj' : ∀ (i : Fin 3), PT4.PapLay.IsCol n x (↑(j i) - 1))
  (r0 : ∀ (i : Fin 3), PT4.PapLay.IsCol m z (d i)) (r1 : ∀ (i : Fin 3), PT4.PapLay.IsCol m z (d i - 1))
  (r2 : ∀ (i : Fin 3), PT4.PapLay.IsCol m z (d i + 1)) :
  ∃ (s' : ℝ), PT4.PapLay.Good n x α s s' ∧ PT4.PapLay.Good n x α (s + 1) (s' + 1)
```

```text
'UniquePolytopes.lem_arith_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapLay.Setting n m x z C₁ α` (named `S`)
  - `∀ (k : ℤ), s ≠ ↑k` (named `_hs`)
  - `PT4.PapLay.IsCol n x s` (named `c0`)
  - `PT4.PapLay.IsCol n x (s + 1)` (named `c1`)
  - `Function.Injective j` (named `hj`)
  - `∀ (i : Fin 3), ↑(j i) < s` (named `_js`)
  - `∀ (i : Fin 3), PT4.PapLay.ChordFor (↑(j i) - 1) (s + 1) (↑(j i)) s (d i) (w i)` (named `hc`)
  - `∀ (i : Fin 3), w i ∈ C₁` (named `hw`)
  - `∀ (i : Fin 3), PT4.PapLay.IsCol n x ↑(j i)` (named `cj`)
  - `∀ (i : Fin 3), PT4.PapLay.IsCol n x (↑(j i) - 1)` (named `cj'`)
  - `∀ (i : Fin 3), PT4.PapLay.IsCol m z (d i)` (named `r0`)
  - `∀ (i : Fin 3), PT4.PapLay.IsCol m z (d i - 1)` (named `r1`)
  - `∀ (i : Fin 3), PT4.PapLay.IsCol m z (d i + 1)` (named `r2`)

**Lean theorem** `UniquePolytopes.lem_arith_sum` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_arith_sum {n m : ℕ} {x z : ℕ → ℝ} {C₁ : Finset PT4.Arith.Ell} {α : ℝ → ℝ × ℝ}
  (S : PT4.PapLay.Setting n m x z C₁ α) {c y y₁ y₂ e e₁ e₂ v v₁ v₂ u u₁ u₂ : ℝ} (cx : PT4.PapLay.IsCol n x c)
  (gy : PT4.PapLay.Good n x α y v) (gy₁ : PT4.PapLay.Good n x α y₁ v₁) (gy₂ : PT4.PapLay.Good n x α y₂ v₂)
  (ge : PT4.PapLay.Good n x α e u) (ge₁ : PT4.PapLay.Good n x α e₁ u₁) (ge₂ : PT4.PapLay.Good n x α e₂ u₂)
  (hne : y ≠ e) (_s1 : c + y = y₁ + y₂) (_s2 : c + e = e₁ + e₂) {w w' : PT4.Arith.Ell} {d d' : ℝ}
  (hc : PT4.PapLay.ChordFor c y y₁ y₂ d w) (hw : w ∈ C₁) (hc' : PT4.PapLay.ChordFor c e e₁ e₂ d' w') (hw' : w' ∈ C₁)
  (r0 : PT4.PapLay.IsCol m z d) (r1 : PT4.PapLay.IsCol m z (d - 1)) (r2 : PT4.PapLay.IsCol m z (d + 1))
  (r0' : PT4.PapLay.IsCol m z d') (r1' : PT4.PapLay.IsCol m z (d' - 1)) (r2' : PT4.PapLay.IsCol m z (d' + 1))
  (ht : v₁ + v₂ - v = u₁ + u₂ - u) : PT4.PapLay.Good n x α c (v₁ + v₂ - v)
```

```text
'UniquePolytopes.lem_arith_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapLay.Setting n m x z C₁ α` (named `S`)
  - `PT4.PapLay.IsCol n x c` (named `cx`)
  - `PT4.PapLay.Good n x α y v` (named `gy`)
  - `PT4.PapLay.Good n x α y₁ v₁` (named `gy₁`)
  - `PT4.PapLay.Good n x α y₂ v₂` (named `gy₂`)
  - `PT4.PapLay.Good n x α e u` (named `ge`)
  - `PT4.PapLay.Good n x α e₁ u₁` (named `ge₁`)
  - `PT4.PapLay.Good n x α e₂ u₂` (named `ge₂`)
  - `y ≠ e` (named `hne`)
  - `c + y = y₁ + y₂` (named `_s1`)
  - `c + e = e₁ + e₂` (named `_s2`)
  - `PT4.PapLay.ChordFor c y y₁ y₂ d w` (named `hc`)
  - `w ∈ C₁` (named `hw`)
  - `PT4.PapLay.ChordFor c e e₁ e₂ d' w'` (named `hc'`)
  - `w' ∈ C₁` (named `hw'`)
  - `PT4.PapLay.IsCol m z d` (named `r0`)
  - `PT4.PapLay.IsCol m z (d - 1)` (named `r1`)
  - `PT4.PapLay.IsCol m z (d + 1)` (named `r2`)
  - `PT4.PapLay.IsCol m z d'` (named `r0'`)
  - `PT4.PapLay.IsCol m z (d' - 1)` (named `r1'`)
  - `PT4.PapLay.IsCol m z (d' + 1)` (named `r2'`)
  - `v₁ + v₂ - v = u₁ + u₂ - u` (named `ht`)

**Lean theorem** `UniquePolytopes.lem_arith_square` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_arith_square {n m : ℕ} {x z : ℕ → ℝ} {C₁ : Finset PT4.Arith.Ell} {α : ℝ → ℝ × ℝ}
  (S : PT4.PapLay.Setting n m x z C₁ α) {p p' r' d : ℝ} (hp : 2 < p) (cm : PT4.PapLay.IsCol n x (-1))
  (gr : PT4.PapLay.Good n x α (p ^ 2 / 2 + 1) (r' + 1)) (gp : PT4.PapLay.Good n x α (p + 1) (p' + 1))
  (gm : PT4.PapLay.Good n x α (1 - p) (1 - p')) (hw : PT4.PapLay.squareCap p d ∈ C₁)
  (hr : ∀ (i : ℤ), -7 ≤ i → i ≤ 7 → PT4.PapLay.IsCol m z (d + ↑i)) : r' = p' ^ 2 / 2
```

```text
'UniquePolytopes.lem_arith_square' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapLay.Setting n m x z C₁ α` (named `S`)
  - `2 < p` (named `hp`)
  - `PT4.PapLay.IsCol n x (-1)` (named `cm`)
  - `PT4.PapLay.Good n x α (p ^ 2 / 2 + 1) (r' + 1)` (named `gr`)
  - `PT4.PapLay.Good n x α (p + 1) (p' + 1)` (named `gp`)
  - `PT4.PapLay.Good n x α (1 - p) (1 - p')` (named `gm`)
  - `PT4.PapLay.squareCap p d ∈ C₁` (named `hw`)
  - `∀ (i : ℤ), -7 ≤ i → i ≤ 7 → PT4.PapLay.IsCol m z (d + ↑i)` (named `hr`)

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapLay.Setting`](VERIFY-DEFINITIONS.md#def-pt4-paplay-setting), [`PT4.PapLay.ChordFor`](VERIFY-DEFINITIONS.md#def-pt4-paplay-chordfor), [`PT4.PapLay.IsCol`](VERIFY-DEFINITIONS.md#def-pt4-paplay-iscol), [`PT4.PapLay.Par`](VERIFY-DEFINITIONS.md#def-pt4-paplay-par), [`PT4.PapLay.Good`](VERIFY-DEFINITIONS.md#def-pt4-paplay-good), [`PT4.PapLay.squareCap`](VERIFY-DEFINITIONS.md#def-pt4-paplay-squarecap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `lem_arith_par` SAME. `lem_arith_new` SAME. `lem_arith_sum` SAME. `lem_arith_square` SAME.
- `Setting` holds the hypotheses of (A4): the points `α_x` are a convex polygon, `α_k = (k, k^2)` for the integer columns, and each cap has its functions `f_w`, `g_w`.
- The columns and rows that the definition of a chord cap or a square cap asks for are written as hypotheses.

### 11.2, proposition

**Informal statement** (printed text):

> Let $K$ be a real number field. There are arithmetic systems with $\mathbb Q(Y)=K$ in which $N_1$ is as large as we want.

**Status:** proved.

**Lean theorem** `UniquePolytopes.prop_system` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.prop_system (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ ↥K] (N0 : ℕ) :
  ∃ (N1 : ℕ) (M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell),
    N0 ≤ N1 ∧ PT4.PapLay.System N1 M1 Y C₁ ∧ IntermediateField.adjoin ℚ ↑Y = K
```

```text
'UniquePolytopes.prop_system' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `FiniteDimensional ℚ ↥K` (instance)

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapLay.System`](VERIFY-DEFINITIONS.md#def-pt4-paplay-system).

**Second proof** `ShortProofs.FieldSystem.prop_system_short` (file `UniquePolytopes/ShortProofs/FieldSystem.lean`):

```lean
theorem ShortProofs.FieldSystem.prop_system_short (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ ↥K] (N0 : ℕ) :
  ∃ (N1 : ℕ) (M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell),
    N0 ≤ N1 ∧ PT4.PapLay.System N1 M1 Y C₁ ∧ IntermediateField.adjoin ℚ ↑Y = K
```

```text
'ShortProofs.FieldSystem.prop_system_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `prop_system` SAME. `prop_system_short` SAME.
- "As large as we want" is: for each `N0` there is such a system with `N1 ≥ N0`. `K` is a subfield of `ℝ` of finite degree over `ℚ`.
- Second proof: `ShortProofs.FieldSystem.prop_system_short` in `ShortProofs/FieldSystem.lean`, with the same statement. It follows the printed proof.

### 11.3, proposition

**Informal statement** (printed text):

> Each projectively unique polytope has a least field of realization, and it is a real number field. In dimension $4$ the least fields of realization of the projectively unique polytopes are exactly the real number fields, and each of them belongs to infinitely many combinatorial types.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Strength.least_field` (file `UniquePolytopes/Remarks/LeastField.lean`):

```lean
theorem UniquePolytopes.Strength.least_field {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ)
  (hv : UniquePolytopes.Challenge.IsPolytope v) (hu : UniquePolytopes.Challenge.ProjectivelyUnique v) :
  ∃ (K : Subfield ℝ),
    FiniteDimensional ℚ ↥K ∧ ∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver v L ↔ K ≤ L
```

```text
'UniquePolytopes.Strength.least_field' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)
  - `UniquePolytopes.Challenge.ProjectivelyUnique v` (named `hu`)

**Lean theorem** `UniquePolytopes.Strength.least_fields_of_dim_four` (file `UniquePolytopes/Remarks/LeastField.lean`):

```lean
theorem UniquePolytopes.Strength.least_fields_of_dim_four (K : Subfield ℝ) :
  ((∃ (ι : Type) (x : Fintype ι) (v : ι → Fin 4 → ℝ),
        UniquePolytopes.Challenge.IsPolytope v ∧
          UniquePolytopes.Challenge.ProjectivelyUnique v ∧
            ∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver v L ↔ K ≤ L) ↔
      FiniteDimensional ℚ ↥K) ∧
    (FiniteDimensional ℚ ↥K →
      UniquePolytopes.Challenge.InfinitelyManyTypes fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦
        UniquePolytopes.Challenge.ProjectivelyUnique v ∧
          ∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver v L ↔ K ≤ L)
```

```text
'UniquePolytopes.Strength.least_fields_of_dim_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.HasRealizationOver`](VERIFY.md#def-uniquepolytopes-challenge-hasrealizationover), [`UniquePolytopes.Challenge.InfinitelyManyTypes`](VERIFY.md#def-uniquepolytopes-challenge-infinitelymanytypes).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `least_field` SAME, for the first sentence. `least_fields_of_dim_four` SAME, for the second sentence. Its second part is Theorem 1.4.
- "Least field" is: a realization over `L` exists if and only if `K ≤ L`, for each subfield `L` of `ℝ`.

### 11.4, proposition

**Informal statement** (printed text):

> Let $P_{n,T}$ be as in Theorem 3.4. For each subfield $L$ of $\mathbb{R}$, the polytope $P_{n,T}$ has a realization over $L$ if and only if $\cos(2\pi/n)\in L$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Strength.least_field_PnT` (file `UniquePolytopes/Remarks/LeastFieldOfPnT.lean`):

```lean
theorem UniquePolytopes.Strength.least_field_PnT {n : ℕ} (hn : 42 ≤ n) (h5 : n.Coprime 5) (T : Finset (ZMod n × ZMod n))
  (hT : UniquePolytopes.Challenge.Allowed T) {ι : Type} [Fintype ι] (p : ι → Fin 4 → ℝ)
  (hr : Set.range p = UniquePolytopes.Challenge.points T) (hp : UniquePolytopes.Challenge.IsPolytope p)
  (L : Subfield ℝ) : UniquePolytopes.Challenge.HasRealizationOver p L ↔ Real.cos (2 * Real.pi / ↑n) ∈ L
```

```text
'UniquePolytopes.Strength.least_field_PnT' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `h5`)
  - `UniquePolytopes.Challenge.Allowed T` (named `hT`)
  - `Set.range p = UniquePolytopes.Challenge.points T` (named `hr`)
  - `UniquePolytopes.Challenge.IsPolytope p` (named `hp`)

**Definitions of the project:** [`UniquePolytopes.Challenge.Allowed`](VERIFY.md#def-uniquepolytopes-challenge-allowed), [`UniquePolytopes.Challenge.points`](VERIFY.md#def-uniquepolytopes-challenge-points), [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.HasRealizationOver`](VERIFY.md#def-uniquepolytopes-challenge-hasrealizationover).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `least_field_PnT` SAME. That the points are the vertices of a polytope is a hypothesis; Theorem 3.4 gives it.
- Not stated: the text after the proposition on the degree of this field and on examples.

### 11.5, proposition

**Informal statement** (printed text):

> There is a constant $C$ such that for each $i\ge0$ there is a projectively unique $4$-polytope with at most $C(i+1)$ vertices whose least field of realization has degree $2^i$ over $\mathbb{Q}$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Strength.degree_growth` (file `UniquePolytopes/Remarks/DegreeGrowth.lean`):

```lean
theorem UniquePolytopes.Strength.degree_growth :
  ∃ (c : ℕ),
    ∀ (i : ℕ),
      ∃ (ι : Type) (x : Fintype ι) (v : ι → Fin 4 → ℝ) (K : Subfield ℝ),
        UniquePolytopes.Challenge.IsPolytope v ∧
          UniquePolytopes.Challenge.ProjectivelyUnique v ∧
            Fintype.card ι ≤ c * (i + 1) ∧
              Module.finrank ℚ ↥K = 2 ^ i ∧
                ∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver v L ↔ K ≤ L
```

```text
'UniquePolytopes.Strength.degree_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.HasRealizationOver`](VERIFY.md#def-uniquepolytopes-challenge-hasrealizationover).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `degree_growth` SAME, with one constant for all `i`.
- The least field is described as in Proposition 11.3.

### 11.6, proposition

**Informal statement** (printed text):

> Let $K$ be a real number field and let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(4-\varepsilon)N}$ combinatorial types of projectively unique $4$-polytopes with exactly $N$ vertices and with the least field of realization $K$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.field_count_four` (file `UniquePolytopes/Separate.lean`):

```lean
theorem UniquePolytopes.field_count_four (K : Subfield ℝ) (hK : FiniteDimensional ℚ ↥K) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (k : ℕ) (V : Fin k → Type) (x : (t : Fin k) → Fintype (V t)) (v : (t : Fin k) → V t → Fin 4 → ℝ),
          ↑N ^ ((4 - ε) * ↑N) ≤ ↑k ∧
            (∀ (t : Fin k),
                UniquePolytopes.Challenge.IsPolytope (v t) ∧
                  UniquePolytopes.Challenge.ProjectivelyUnique (v t) ∧
                    Fintype.card (V t) = N ∧
                      ∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver (v t) L ↔ K ≤ L) ∧
              ∀ (t t' : Fin k), t ≠ t' → ¬UniquePolytopes.Challenge.CombEquiv (v t) (v t')
```

```text
'UniquePolytopes.field_count_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `FiniteDimensional ℚ ↥K` (named `hK`)
  - `0 < ε` (named `hε`)

**Definitions of the project:** [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.HasRealizationOver`](VERIFY.md#def-uniquepolytopes-challenge-hasrealizationover), [`UniquePolytopes.Challenge.CombEquiv`](VERIFY.md#def-uniquepolytopes-challenge-combequiv).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME. The number `N0` depends on `K` and on `ε`. "The least field of realization is `K`" is: the polytope has a realization over a subfield `L` of the real numbers if and only if `L` contains `K`.
- The types are a list of `k ≥ N^((4-ε)N)` polytopes with exactly `N` vertices, no two of them combinatorially equivalent. For `ε ≥ 4` the bound is at most 1, in the paper too.
- The proof is `UniquePolytopes.Strength.field_count_four` in `Remarks/FieldCountFour.lean`, with the same statement. It uses `Remarks/DivisorBound.lean` (the number of the integer points on an ellipse), `Remarks/CapPool.lean` (many rigid caps in one square) and `Remarks/DenseSystem.lean` (the arithmetic systems and the equivalent choices). No theorem of number theory is a hypothesis.
- `Remarks/ManyTypesPerField.lean` has a weaker theorem, `UniquePolytopes.Strength.field_count`: at least `N^(cN)` types for some `c > 0`, with at most `N` vertices. The paper does not print this statement. `Remarks/DenseSystem.lean` uses lemmas of this module.
- That module and `Remarks/ComplexFamily.lean` use one name for two different lemmas, so they cannot be imported together; the theorem is in `Separate.lean` for this reason.

### 12.1, definition

**Informal statement** (printed text):

> $P$ is *isolated over $\mathbb C$* if there is a complex polynomial $h$ in the coordinates of vectors and forms with $h(x_i,a_F)\ne0$ such that each complex system for $P$ with $h(x_i',a_F')\ne0$ is equivalent to $(x_i,a_F)$.

**Status:** definition.

**Lean definition** `PT4FlagP.ComplexIsolated` (file `Library/FlagInequality/Main.lean`):

```lean
def PT4FlagP.ComplexIsolated : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  ∃ (b : PT4Fin.Fct v → ℝ) (a : PT4Fin.Fct v → Fin d → ℝ),
    PT4FlagP.FacetForms v b a ∧
      ∃ (h : MvPolynomial ((ι ⊕ PT4Fin.Fct v) × Fin (d + 1)) ℂ),
        (MvPolynomial.eval (PT4FlagC.pt (PT4FlagP.cx v) fun (F : PT4Fin.Fct v) ↦ PT4FlagP.cf (b F) (a F))) h ≠ 0 ∧
          ∀ (x' : ι → Fin (d + 1) → ℂ) (a' : PT4Fin.Fct v → Fin (d + 1) → ℂ),
            (∀ (F : PT4Fin.Fct v), ∀ i ∈ ↑F, a' F ⬝ᵥ x' i = 0) →
              (MvPolynomial.eval (PT4FlagC.pt x' a')) h ≠ 0 →
                PT4FlagC.Equivalent (PT4FlagP.cx v) (fun (F : PT4Fin.Fct v) ↦ PT4FlagP.cf (b F) (a F)) x' a'
```

```text
'PT4FlagP.ComplexIsolated' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Lean definition** `UniquePolytopes.PrintedDefinitions.IsolatedWith` (file `UniquePolytopes/Remarks/Definitions.lean`):

```lean
def UniquePolytopes.PrintedDefinitions.IsolatedWith : {ι : Type} →
  {d : ℕ} →
    (v : ι → Fin d → ℝ) →
      (UniquePolytopes.Challenge.Facet v → ℝ) → (UniquePolytopes.Challenge.Facet v → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : UniquePolytopes.Challenge.Facet v → ℝ)
    (a : UniquePolytopes.Challenge.Facet v → Fin d → ℝ) ↦
  ∃ (h : MvPolynomial ((ι ⊕ UniquePolytopes.Challenge.Facet v) × Fin (d + 1)) ℂ),
    (MvPolynomial.eval
            (UniquePolytopes.Challenge.coordinates (UniquePolytopes.Challenge.vertexVector v)
              fun (F : UniquePolytopes.Challenge.Facet v) ↦ UniquePolytopes.Challenge.formVector (b F) (a F)))
          h ≠
        0 ∧
      ∀ (x' : ι → Fin (d + 1) → ℂ) (a' : UniquePolytopes.Challenge.Facet v → Fin (d + 1) → ℂ),
        (∀ (F : UniquePolytopes.Challenge.Facet v), ∀ i ∈ ↑F, a' F ⬝ᵥ x' i = 0) →
          (MvPolynomial.eval (UniquePolytopes.Challenge.coordinates x' a')) h ≠ 0 →
            UniquePolytopes.Challenge.SystemEquiv (UniquePolytopes.Challenge.vertexVector v)
              (fun (F : UniquePolytopes.Challenge.Facet v) ↦ UniquePolytopes.Challenge.formVector (b F) (a F)) x' a'
```

```text
'UniquePolytopes.PrintedDefinitions.IsolatedWith' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Lean theorem** `UniquePolytopes.PrintedDefinitions.definition_12_1` (file `UniquePolytopes/Remarks/Definitions.lean`):

```lean
theorem UniquePolytopes.PrintedDefinitions.definition_12_1 {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ)
  (hv : UniquePolytopes.Challenge.IsPolytope v) :
  (UniquePolytopes.Challenge.IsolatedOverC v ↔ PT4FlagP.ComplexIsolated v) ∧
    (∃ (b : UniquePolytopes.Challenge.Facet v → ℝ) (a : UniquePolytopes.Challenge.Facet v → Fin d → ℝ),
        UniquePolytopes.Challenge.AreFacetForms v b a) ∧
      ∀ (b : UniquePolytopes.Challenge.Facet v → ℝ) (a : UniquePolytopes.Challenge.Facet v → Fin d → ℝ),
        UniquePolytopes.Challenge.AreFacetForms v b a →
          (UniquePolytopes.Challenge.IsolatedOverC v ↔ UniquePolytopes.PrintedDefinitions.IsolatedWith v b a)
```

```text
'UniquePolytopes.PrintedDefinitions.definition_12_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)

**Definitions of the project:** [`UniquePolytopes.Challenge.Facet`](VERIFY.md#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.IsolatedOverC`](VERIFY.md#def-uniquepolytopes-challenge-isolatedoverc), [`PT4FlagP.ComplexIsolated`](VERIFY-DEFINITIONS.md#def-pt4flagp-complexisolated), [`UniquePolytopes.Challenge.AreFacetForms`](VERIFY.md#def-uniquepolytopes-challenge-arefacetforms), [`UniquePolytopes.PrintedDefinitions.IsolatedWith`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-printeddefinitions-isolatedwith).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `ComplexIsolated` SAME. For d = 4; the definition is given for each dimension d and asks for one list of facet forms. The choice of the list has no effect (definition_12_1). `IsolatedWith` SAME. For d = 4; the definition is given for each dimension d and for one list of facet forms.
- The Lean definition asks for one choice of the positive factors of the facet forms; see Theorem 1.5 (b). In `Challenge.lean` it is `IsolatedOverC`.
- `IsolatedWith v b a` is the printed condition for one list of facet forms. `definition_12_1` proves that the choice of the list has no effect. Reader: STRONGER (each dimension, not only 4).

### 12.1, example after the definition: simplicial 4-polytopes with six vertices

**Informal statement** (printed text):

Printed text after the definition (first sentence of the example, and its end):

> Each simplicial $4$-polytope $P$ with six vertices is isolated over $\mathbb C$; examples are the free sum of a tetrahedron and a segment and the free sum of two triangles. [...] Here $f_0=6$ and $f_{03}=4f_3$, so (1.1) holds with equality.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Remarks.simplicial_six_isolated` (file `UniquePolytopes/Remarks/SixVertices.lean`):

```lean
theorem UniquePolytopes.Remarks.simplicial_six_isolated :
  (∀ (ι : Type) [inst : Fintype ι] (v : ι → Fin 4 → ℝ),
      PU6.IsPolytope v →
        UniquePolytopes.Remarks.Simplicial v →
          Fintype.card ι = 6 →
            PT4FlagP.ComplexIsolated v ∧
              PL.U1.f0 v = 6 ∧
                PL.U1.f03 v = 4 * PL.U1.f3 v ∧ 4 * (↑(PL.U1.f0 v) + ↑(PL.U1.f3 v)) - 24 = ↑(PL.U1.f03 v)) ∧
    (PU6.IsPolytope UniquePolytopes.Remarks.sumTetrahedronSegment ∧
        UniquePolytopes.Remarks.Simplicial UniquePolytopes.Remarks.sumTetrahedronSegment) ∧
      PU6.IsPolytope UniquePolytopes.Remarks.sumTriangles ∧
        UniquePolytopes.Remarks.Simplicial UniquePolytopes.Remarks.sumTriangles
```

```text
'UniquePolytopes.Remarks.simplicial_six_isolated' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`UniquePolytopes.Remarks.Simplicial`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remarks-simplicial), [`PT4FlagP.ComplexIsolated`](VERIFY-DEFINITIONS.md#def-pt4flagp-complexisolated), [`PL.U1.f0`](VERIFY-DEFINITIONS.md#def-pl-u1-f0), [`PL.U1.f03`](VERIFY-DEFINITIONS.md#def-pl-u1-f03), [`PL.U1.f3`](VERIFY-DEFINITIONS.md#def-pl-u1-f3), [`UniquePolytopes.Remarks.sumTetrahedronSegment`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remarks-sumtetrahedronsegment), [`UniquePolytopes.Remarks.sumTriangles`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remarks-sumtriangles).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME.
- The two free sums are given by coordinates.
- The proof differs from the printed one: the graph of the pairs of a vertex and a facet that does not contain it takes the place of the six determinants.

### 12.2, lemma

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_gadget` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_gadget :
  (∀ (κ : Fin 6) (x z : ℝ), PL.U3.Cap κ x z ≤ 0 → -11 < x ∧ x < 6 ∧ -(11 / 2) < z ∧ z < 17 / 2) ∧
    ((∀ (κ : Fin 6) (u v : ℤ), PL.U3.Cap κ ↑u ↑v = 0 ↔ (u, v) ∈ PL.U3.Rim κ) ∧
        (∀ (κ : Fin 6),
            ↑κ < 4 →
              ∀ (F : ℝ → ℝ → ℝ),
                PL.U3.FF F →
                  (∀ (u v : ℤ), PL.U3.Cap κ ↑u ↑v = 0 → F ↑u ↑v = 0) →
                    ∃ (k : ℝ), ∀ (x z : ℝ), F x z = k * PL.U3.Cap κ x z) ∧
          ∀ (κ κ' : Fin 6) (u v : ℤ),
            (u, v) ∈ PL.U3.Rim κ ∨ (u, v) = (-3, 1) ∨ (u, v) = (4, 1) → 0 ≤ PL.U3.Cap κ' ↑u ↑v) ∧
      ((∀ (κ : Fin 6) (s : Fin 7), PL.U3.edgeH (PL.U3.Cap κ) (PL.U3.sK s) (PL.U3.sL s) (PL.U3.sT s) = PL.U3.Val κ s) ∧
          (∀ (s : Fin 7),
              ∃ (κ₁ : Fin 6) (κ₂ : Fin 6),
                κ₁ ≠ κ₂ ∧
                  ∀ (κ : Fin 6),
                    (κ = κ₁ ∨ κ = κ₂ → PL.U3.edgeH (PL.U3.Cap κ) (PL.U3.sK s) (PL.U3.sL s) (PL.U3.sT s) = 0) ∧
                      (κ ≠ κ₁ → κ ≠ κ₂ → 0 < PL.U3.edgeH (PL.U3.Cap κ) (PL.U3.sK s) (PL.U3.sL s) (PL.U3.sT s))) ∧
            (∀ (F : ℝ → ℝ → ℝ),
                PL.U3.FF F →
                  (∀ (s : Fin 7),
                      s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 →
                        PL.U3.edgeH F (PL.U3.sK s) (PL.U3.sL s) (PL.U3.sT s) = 0) →
                    ∃ (k : ℝ), ∀ (x z : ℝ), F x z = k * PL.U3.Cap 4 x z) ∧
              ∀ (F : ℝ → ℝ → ℝ),
                PL.U3.FF F →
                  (∀ (s : Fin 7),
                      s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 6 →
                        PL.U3.edgeH F (PL.U3.sK s) (PL.U3.sL s) (PL.U3.sT s) = 0) →
                    ∃ (k : ℝ), ∀ (x z : ℝ), F x z = k * PL.U3.Cap 5 x z) ∧
        (∀ (κ κ' : Fin 6),
            κ ≠ κ' →
              ∀ (k l : ℤ) (t : ℝ),
                0 < t →
                  t < 1 →
                    (PL.U3.edgeH (PL.U3.Cap κ) k l t = 0 →
                        PL.U3.edgeH (PL.U3.Cap κ') k l t = 0 →
                          ∃ (s : Fin 7), k = PL.U3.sK s ∧ l = PL.U3.sL s ∧ t = PL.U3.sT s) ∧
                      ¬(PL.U3.edgeV (PL.U3.Cap κ) k l t = 0 ∧ PL.U3.edgeV (PL.U3.Cap κ') k l t = 0)) ∧
          ∀ (x z : ℝ),
            0 < PL.U3.Cap 0 x z + PL.U3.Cap 2 x z ∧
              0 < PL.U3.Cap 0 x z + 3 * PL.U3.Cap 3 x z ∧
                0 < 4 * PL.U3.Cap 0 x z + PL.U3.Cap 4 x z ∧
                  0 < PL.U3.Cap 1 x z + PL.U3.Cap 2 x z ∧
                    0 < PL.U3.Cap 1 x z + PL.U3.Cap 3 x z ∧
                      0 < 2 * PL.U3.Cap 1 x z + PL.U3.Cap 4 x z ∧
                        0 < PL.U3.Cap 2 x z + PL.U3.Cap 3 x z ∧
                          0 < 2 * PL.U3.Cap 2 x z + PL.U3.Cap 5 x z ∧
                            0 < 3 * PL.U3.Cap 3 x z + PL.U3.Cap 5 x z ∧
                              0 < PL.U3.Cap 0 x z + PL.U3.Cap 1 x z + PL.U3.Cap 5 x z
```

```text
'UniquePolytopes.lem_gadget' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PL.U3.Cap`](VERIFY-DEFINITIONS.md#def-pl-u3-cap), [`PL.U3.Rim`](VERIFY-DEFINITIONS.md#def-pl-u3-rim), [`PL.U3.FF`](VERIFY-DEFINITIONS.md#def-pl-u3-ff), [`PL.U3.edgeH`](VERIFY-DEFINITIONS.md#def-pl-u3-edgeh), [`PL.U3.sK`](VERIFY-DEFINITIONS.md#def-pl-u3-sk), [`PL.U3.sL`](VERIFY-DEFINITIONS.md#def-pl-u3-sl), [`PL.U3.sT`](VERIFY-DEFINITIONS.md#def-pl-u3-st), [`PL.U3.Val`](VERIFY-DEFINITIONS.md#def-pl-u3-val), [`PL.U3.edgeV`](VERIFY-DEFINITIONS.md#def-pl-u3-edgev).

**Second proof** `ShortProofs.Gadget.lem_gadget_short` (file `UniquePolytopes/ShortProofs/Gadget.lean`):

```lean
theorem ShortProofs.Gadget.lem_gadget_short :
  (∀ (κ : Fin 6) (x z : ℝ), PL.U3.Cap κ x z ≤ 0 → -11 < x ∧ x < 6 ∧ -(11 / 2) < z ∧ z < 17 / 2) ∧
    ((∀ (κ : Fin 6) (u v : ℤ), PL.U3.Cap κ ↑u ↑v = 0 ↔ (u, v) ∈ PL.U3.Rim κ) ∧
        (∀ (κ : Fin 6),
            ↑κ < 4 →
              ∀ (F : ℝ → ℝ → ℝ),
                PL.U3.FF F →
                  (∀ (u v : ℤ), PL.U3.Cap κ ↑u ↑v = 0 → F ↑u ↑v = 0) →
                    ∃ (k : ℝ), ∀ (x z : ℝ), F x z = k * PL.U3.Cap κ x z) ∧
          ∀ (κ κ' : Fin 6) (u v : ℤ),
            (u, v) ∈ PL.U3.Rim κ ∨ (u, v) = (-3, 1) ∨ (u, v) = (4, 1) → 0 ≤ PL.U3.Cap κ' ↑u ↑v) ∧
      ((∀ (κ : Fin 6) (s : Fin 7), PL.U3.edgeH (PL.U3.Cap κ) (PL.U3.sK s) (PL.U3.sL s) (PL.U3.sT s) = PL.U3.Val κ s) ∧
          (∀ (s : Fin 7),
              ∃ (κ₁ : Fin 6) (κ₂ : Fin 6),
                κ₁ ≠ κ₂ ∧
                  ∀ (κ : Fin 6),
                    (κ = κ₁ ∨ κ = κ₂ → PL.U3.edgeH (PL.U3.Cap κ) (PL.U3.sK s) (PL.U3.sL s) (PL.U3.sT s) = 0) ∧
                      (κ ≠ κ₁ → κ ≠ κ₂ → 0 < PL.U3.edgeH (PL.U3.Cap κ) (PL.U3.sK s) (PL.U3.sL s) (PL.U3.sT s))) ∧
            (∀ (F : ℝ → ℝ → ℝ),
                PL.U3.FF F →
                  (∀ (s : Fin 7),
                      s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 →
                        PL.U3.edgeH F (PL.U3.sK s) (PL.U3.sL s) (PL.U3.sT s) = 0) →
                    ∃ (k : ℝ), ∀ (x z : ℝ), F x z = k * PL.U3.Cap 4 x z) ∧
              ∀ (F : ℝ → ℝ → ℝ),
                PL.U3.FF F →
                  (∀ (s : Fin 7),
                      s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 6 →
                        PL.U3.edgeH F (PL.U3.sK s) (PL.U3.sL s) (PL.U3.sT s) = 0) →
                    ∃ (k : ℝ), ∀ (x z : ℝ), F x z = k * PL.U3.Cap 5 x z) ∧
        (∀ (κ κ' : Fin 6),
            κ ≠ κ' →
              ∀ (k l : ℤ) (t : ℝ),
                0 < t →
                  t < 1 →
                    (PL.U3.edgeH (PL.U3.Cap κ) k l t = 0 →
                        PL.U3.edgeH (PL.U3.Cap κ') k l t = 0 →
                          ∃ (s : Fin 7), k = PL.U3.sK s ∧ l = PL.U3.sL s ∧ t = PL.U3.sT s) ∧
                      ¬(PL.U3.edgeV (PL.U3.Cap κ) k l t = 0 ∧ PL.U3.edgeV (PL.U3.Cap κ') k l t = 0)) ∧
          ∀ (x z : ℝ),
            0 < PL.U3.Cap 0 x z + PL.U3.Cap 2 x z ∧
              0 < PL.U3.Cap 0 x z + 3 * PL.U3.Cap 3 x z ∧
                0 < 4 * PL.U3.Cap 0 x z + PL.U3.Cap 4 x z ∧
                  0 < PL.U3.Cap 1 x z + PL.U3.Cap 2 x z ∧
                    0 < PL.U3.Cap 1 x z + PL.U3.Cap 3 x z ∧
                      0 < 2 * PL.U3.Cap 1 x z + PL.U3.Cap 4 x z ∧
                        0 < PL.U3.Cap 2 x z + PL.U3.Cap 3 x z ∧
                          0 < 2 * PL.U3.Cap 2 x z + PL.U3.Cap 5 x z ∧
                            0 < 3 * PL.U3.Cap 3 x z + PL.U3.Cap 5 x z ∧
                              0 < PL.U3.Cap 0 x z + PL.U3.Cap 1 x z + PL.U3.Cap 5 x z
```

```text
'ShortProofs.Gadget.lem_gadget_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `lem_gadget_short` SAME.
- The six caps are `Cap 0, .., Cap 5` for `R_1, .., R_4, W_1, W_2`, and the seven points are numbered from `0`. Table 12.1 is written out in `Rim` and `Val`.
- Parts (b) to (d) are finite computations with rational numbers. The kernel of Lean checks them.
- Second proof: `ShortProofs.Gadget.lem_gadget_short` in `ShortProofs/Gadget.lean`, with the same statement. It follows the printed proof. The least values are proved positive; the numbers that the print gives for them are not in the statement.

### 12.3, lemma

**Informal statement** (printed text):

> For $\nu=1,2,3$ let $s_\nu^*$ be a point inside the grid edge of $s_\nu$. Let $w_1\in\mathcal F$ have the value $0$ at $s_1^*,s_2^*,s_3^*,s_4,s_5$, and let $w_1$ be positive at the cells $(-3,1)$ and $(4,1)$. Let $w_2\in\mathcal F$ have the value $0$ at $s_1^*,s_2^*,s_3^*,s_6,s_7$, and let $w_2$ be positive at the cell $(4,1)$. Then $s_\nu^*=s_\nu$ for $\nu=1,2,3$, and $w_1,w_2$ are positive multiples of $W_1,W_2$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_acnode` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_acnode (t₁ t₂ t₃ : ℝ) (h1 : 0 < t₁ ∧ t₁ < 1) (_h2 : 0 < t₂ ∧ t₂ < 1) (h3 : 0 < t₃ ∧ t₃ < 1)
  (w₁ w₂ : ℝ → ℝ → ℝ) (F1 : PL.U3.FF w₁) (F2 : PL.U3.FF w₂) (a1 : PL.U3.edgeH w₁ (PL.U3.sK 0) (PL.U3.sL 0) t₁ = 0)
  (a2 : PL.U3.edgeH w₁ (PL.U3.sK 1) (PL.U3.sL 1) t₂ = 0) (a3 : PL.U3.edgeH w₁ (PL.U3.sK 2) (PL.U3.sL 2) t₃ = 0)
  (a4 : PL.U3.edgeH w₁ (PL.U3.sK 3) (PL.U3.sL 3) (PL.U3.sT 3) = 0)
  (a5 : PL.U3.edgeH w₁ (PL.U3.sK 4) (PL.U3.sL 4) (PL.U3.sT 4) = 0) (p1 : 0 < w₁ (-3) 1) (p2 : 0 < w₁ 4 1)
  (b1 : PL.U3.edgeH w₂ (PL.U3.sK 0) (PL.U3.sL 0) t₁ = 0) (b2 : PL.U3.edgeH w₂ (PL.U3.sK 1) (PL.U3.sL 1) t₂ = 0)
  (b3 : PL.U3.edgeH w₂ (PL.U3.sK 2) (PL.U3.sL 2) t₃ = 0)
  (b4 : PL.U3.edgeH w₂ (PL.U3.sK 5) (PL.U3.sL 5) (PL.U3.sT 5) = 0)
  (b5 : PL.U3.edgeH w₂ (PL.U3.sK 6) (PL.U3.sL 6) (PL.U3.sT 6) = 0) (p3 : 0 < w₂ 4 1) :
  (t₁ = PL.U3.sT 0 ∧ t₂ = PL.U3.sT 1 ∧ t₃ = PL.U3.sT 2) ∧
    (∃ (k : ℝ), 0 < k ∧ ∀ (x z : ℝ), w₁ x z = k * PL.U3.Cap 4 x z) ∧
      ∃ (k : ℝ), 0 < k ∧ ∀ (x z : ℝ), w₂ x z = k * PL.U3.Cap 5 x z
```

```text
'UniquePolytopes.lem_acnode' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < t₁ ∧ t₁ < 1` (named `h1`)
  - `0 < t₂ ∧ t₂ < 1` (named `_h2`)
  - `0 < t₃ ∧ t₃ < 1` (named `h3`)
  - `PL.U3.FF w₁` (named `F1`)
  - `PL.U3.FF w₂` (named `F2`)
  - `PL.U3.edgeH w₁ (PL.U3.sK 0) (PL.U3.sL 0) t₁ = 0` (named `a1`)
  - `PL.U3.edgeH w₁ (PL.U3.sK 1) (PL.U3.sL 1) t₂ = 0` (named `a2`)
  - `PL.U3.edgeH w₁ (PL.U3.sK 2) (PL.U3.sL 2) t₃ = 0` (named `a3`)
  - `PL.U3.edgeH w₁ (PL.U3.sK 3) (PL.U3.sL 3) (PL.U3.sT 3) = 0` (named `a4`)
  - `PL.U3.edgeH w₁ (PL.U3.sK 4) (PL.U3.sL 4) (PL.U3.sT 4) = 0` (named `a5`)
  - `0 < w₁ (-3) 1` (named `p1`)
  - `0 < w₁ 4 1` (named `p2`)
  - `PL.U3.edgeH w₂ (PL.U3.sK 0) (PL.U3.sL 0) t₁ = 0` (named `b1`)
  - `PL.U3.edgeH w₂ (PL.U3.sK 1) (PL.U3.sL 1) t₂ = 0` (named `b2`)
  - `PL.U3.edgeH w₂ (PL.U3.sK 2) (PL.U3.sL 2) t₃ = 0` (named `b3`)
  - `PL.U3.edgeH w₂ (PL.U3.sK 5) (PL.U3.sL 5) (PL.U3.sT 5) = 0` (named `b4`)
  - `PL.U3.edgeH w₂ (PL.U3.sK 6) (PL.U3.sL 6) (PL.U3.sT 6) = 0` (named `b5`)
  - `0 < w₂ 4 1` (named `p3`)

**Definitions of the project:** [`PL.U3.FF`](VERIFY-DEFINITIONS.md#def-pl-u3-ff), [`PL.U3.edgeH`](VERIFY-DEFINITIONS.md#def-pl-u3-edgeh), [`PL.U3.sK`](VERIFY-DEFINITIONS.md#def-pl-u3-sk), [`PL.U3.sL`](VERIFY-DEFINITIONS.md#def-pl-u3-sl), [`PL.U3.sT`](VERIFY-DEFINITIONS.md#def-pl-u3-st), [`PL.U3.Cap`](VERIFY-DEFINITIONS.md#def-pl-u3-cap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME for `lem_acnode`. A separate AI reader read the Lean statement and its definitions without the paper and without the proof; a comparison of that reading with the print found no difference in content. This was before version 2 of the paper; the Lean statement did not change after it.
- The point `s_ν^*` inside the grid edge is given by its place `t_ν` with `0 < t_ν < 1`.

### 12.4, remark

**Informal statement** (printed text):

> Over $\mathbb C$ the equation (12.5) defines a cubic curve through $0$. Near $0$ each point $(\xi,\zeta)$ of this curve belongs to exactly one solution $(\xi,\eta,\zeta)$ of (12.3) and (12.4), because the factor $10(9-4\xi)$ of $\eta$ is not $0$ there. The point $0$ is an isolated point of the set of its real points, because the part of degree $2$ of (12.5), the quadratic form $28\xi^2-36\xi\zeta+135\zeta^2$, is positive definite. Such a point is called an *acnode*. The proof of Theorem 1.5 does not use this. Figure 12.3 shows the real points of (12.5) in the range that the proof of Lemma 12.3 uses.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Remark124.remark_12_4` (file `UniquePolytopes/Remarks/S12_4.lean`):

```lean
theorem UniquePolytopes.Remark124.remark_12_4 :
  (UniquePolytopes.Remark124.cubicPoly.totalDegree = 3 ∧
      (∀ (ξ ζ : ℂ),
          (MvPolynomial.eval ![ξ, ζ]) UniquePolytopes.Remark124.cubicPoly = UniquePolytopes.Remark124.cubic ξ ζ) ∧
        UniquePolytopes.Remark124.cubic 0 0 = 0) ∧
    (∃ U ∈ nhds (0, 0),
        ∀ p ∈ U,
          10 * (9 - 4 * p.1) ≠ 0 ∧
            (UniquePolytopes.Remark124.cubic p.1 p.2 = 0 →
              ∃! η : ℂ, UniquePolytopes.Remark124.First p.1 η p.2 ∧ UniquePolytopes.Remark124.Second p.1 η p.2)) ∧
      ((∀ (ξ ζ : ℝ), (ξ, ζ) ≠ (0, 0) → 0 < 28 * ξ ^ 2 - 36 * ξ * ζ + 135 * ζ ^ 2) ∧
          ∃ U ∈ nhds (0, 0), U ∩ {p : ℝ × ℝ | UniquePolytopes.Remark124.cubic p.1 p.2 = 0} = {(0, 0)}) ∧
        ∀ (ξ ζ : ℝ), ξ < 9 / 34 → ζ < 3 / 5 → (UniquePolytopes.Remark124.cubic ξ ζ = 0 ↔ ξ = 0 ∧ ζ = 0)
```

```text
'UniquePolytopes.Remark124.remark_12_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Remark124.elimination` (file `UniquePolytopes/Remarks/S12_4.lean`):

```lean
theorem UniquePolytopes.Remark124.elimination {ξ ζ : ℂ} (h : 10 * (9 - 4 * ξ) ≠ 0) :
  (UniquePolytopes.Remark124.cubic ξ ζ = 0 ↔
      ∃ (η : ℂ), UniquePolytopes.Remark124.First ξ η ζ ∧ UniquePolytopes.Remark124.Second ξ η ζ) ∧
    ∀ (η η' : ℂ), UniquePolytopes.Remark124.First ξ η ζ → UniquePolytopes.Remark124.First ξ η' ζ → η = η'
```

```text
'UniquePolytopes.Remark124.elimination' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `10 * (9 - 4 * ξ) ≠ 0` (named `h`)

**Lean theorem** `UniquePolytopes.Remark124.degree_two_part` (file `UniquePolytopes/Remarks/DegreeTwoPart.lean`):

```lean
theorem UniquePolytopes.Remark124.degree_two_part :
  (MvPolynomial.homogeneousComponent 2) UniquePolytopes.Remark124.cubicPoly =
      28 * MvPolynomial.X 0 ^ 2 - 36 * MvPolynomial.X 0 * MvPolynomial.X 1 + 135 * MvPolynomial.X 1 ^ 2 ∧
    (MvPolynomial.homogeneousComponent 0) UniquePolytopes.Remark124.cubicPoly = 0 ∧
      (MvPolynomial.homogeneousComponent 1) UniquePolytopes.Remark124.cubicPoly = 0 ∧
        ∀ (ξ ζ : ℝ),
          (ξ, ζ) ≠ (0, 0) →
            ∃ (r : ℝ),
              0 < r ∧
                (MvPolynomial.eval ![↑ξ, ↑ζ])
                    ((MvPolynomial.homogeneousComponent 2) UniquePolytopes.Remark124.cubicPoly) =
                  ↑r
```

```text
'UniquePolytopes.Remark124.degree_two_part' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.Remark124.cubicPoly`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark124-cubicpoly), [`UniquePolytopes.Remark124.cubic`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark124-cubic), [`UniquePolytopes.Remark124.First`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark124-first), [`UniquePolytopes.Remark124.Second`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remark124-second).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `remark_12_4` WEAKER. Missing: one clause, that the form 28 xi^2 - 36 xi zeta + 135 zeta^2 is the part of degree 2 of (12.5). `degree_two_part` states it, with the parts of degree 0 and 1, which are 0. All other clauses are here, and the range xi < 9/34, zeta < 3/5 is stated too.
- Reader: `degree_two_part` STRONGER than its clause of the remark: it also says that the parts of degree 0 and 1 are 0.
- Reader: `elimination` STRONGER than its clause of the remark. It holds for each `ξ` other than `9/4`.
- "Near 0" is a neighbourhood in the usual topology. "Cubic" says that the polynomial has the total degree 3.

### 12.5, lemma

**Informal statement** (printed text):

> For each point $e=s_\nu$ of a copy, the form $F\mapsto F[e]$ defines a facet of $P(a,b)$ with exactly five vertices. If $e$ is inside the grid edge of $(k,l),(k+1,l)$, these are $v_k,u_{l-1},u_l$ and the two caps of the copy that have the value $0$ at $s_\nu$ in Table 12.1.

**Status:** proved.

**Lean theorem** `UniquePolytopes.lem_five` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.lem_five (a b : ℕ) {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P) (i : Fin a) (j : Fin b)
  (ν : Fin 7) :
  (∀ (y : PT4.PapForm.Nm (PT4.Arith.nn (17 * a + 1) ∅) (PT4.Arith.mm (14 * b + 1)) (PT4.PapForm.CCab a b)),
      0 ≤
        PT4.PapForm.edgeVal (↑(PT4.PapForm.kC i ν)) (PT4.PapForm.tt ν) (↑(PT4.PapForm.lC j ν))
          (PT4.PapForm.fn
            (PT4.PapForm.vec8 (PT4.Arith.nn (17 * a + 1) ∅) (PT4.Arith.mm (14 * b + 1)) (PT4.Arith.col (17 * a + 1) ∅)
              PT4.PapForm.row (PT4.PapForm.CCab a b) y))) ∧
    PT4.PapForm.IsFacet P
        {y : PL.U3.NmP a b |
          PT4.PapForm.edgeVal (↑(PT4.PapForm.kC i ν)) (PT4.PapForm.tt ν) (↑(PT4.PapForm.lC j ν))
              (PT4.PapForm.fn
                (PT4.PapForm.vec8 (PT4.Arith.nn (17 * a + 1) ∅) (PT4.Arith.mm (14 * b + 1))
                  (PT4.Arith.col (17 * a + 1) ∅) PT4.PapForm.row (PT4.PapForm.CCab a b) y)) =
            0} ∧
      {y : PT4.PapForm.Nm (PT4.Arith.nn (17 * a + 1) ∅) (PT4.Arith.mm (14 * b + 1)) (PT4.PapForm.CCab a b) |
            PT4.PapForm.edgeVal (↑(PT4.PapForm.kC i ν)) (PT4.PapForm.tt ν) (↑(PT4.PapForm.lC j ν))
                (PT4.PapForm.fn
                  (PT4.PapForm.vec8 (PT4.Arith.nn (17 * a + 1) ∅) (PT4.Arith.mm (14 * b + 1))
                    (PT4.Arith.col (17 * a + 1) ∅) PT4.PapForm.row (PT4.PapForm.CCab a b) y)) =
              0} =
          {Sum.inl ↑(PT4.PapForm.kC i ν), Sum.inr (Sum.inl ↑(PT4.PapForm.lC j ν - 1)),
            Sum.inr (Sum.inl ↑(PT4.PapForm.lC j ν)), Sum.inr (Sum.inr (PT4.PapForm.cpy i j (PT4.PapForm.z1 ν))),
            Sum.inr (Sum.inr (PT4.PapForm.cpy i j (PT4.PapForm.z2 ν)))} ∧
        {y : PT4.PapForm.Nm (PT4.Arith.nn (17 * a + 1) ∅) (PT4.Arith.mm (14 * b + 1)) (PT4.PapForm.CCab a b) |
              PT4.PapForm.edgeVal (↑(PT4.PapForm.kC i ν)) (PT4.PapForm.tt ν) (↑(PT4.PapForm.lC j ν))
                  (PT4.PapForm.fn
                    (PT4.PapForm.vec8 (PT4.Arith.nn (17 * a + 1) ∅) (PT4.Arith.mm (14 * b + 1))
                      (PT4.Arith.col (17 * a + 1) ∅) PT4.PapForm.row (PT4.PapForm.CCab a b) y)) =
                0}.ncard =
          5
```

```text
'UniquePolytopes.lem_five' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)

**Definitions of the project:** [`PL.U3.NmP`](VERIFY-DEFINITIONS.md#def-pl-u3-nmp), [`PL.U3.IsPab`](VERIFY-DEFINITIONS.md#def-pl-u3-ispab), [`PT4.PapForm.Nm`](VERIFY-DEFINITIONS.md#def-pt4-papform-nm), [`PT4.Arith.nn`](VERIFY-DEFINITIONS.md#def-pt4-arith-nn), [`PT4.Arith.mm`](VERIFY-DEFINITIONS.md#def-pt4-arith-mm), [`PT4.PapForm.CCab`](VERIFY-DEFINITIONS.md#def-pt4-papform-ccab), [`PT4.PapForm.edgeVal`](VERIFY-DEFINITIONS.md#def-pt4-papform-edgeval), [`PT4.PapForm.kC`](VERIFY-DEFINITIONS.md#def-pt4-papform-kc), [`PT4.PapForm.tt`](VERIFY-DEFINITIONS.md#def-pt4-papform-tt), [`PT4.PapForm.lC`](VERIFY-DEFINITIONS.md#def-pt4-papform-lc), [`PT4.PapForm.fn`](VERIFY-DEFINITIONS.md#def-pt4-papform-fn), [`PT4.PapForm.vec8`](VERIFY-DEFINITIONS.md#def-pt4-papform-vec8), [`PT4.Arith.col`](VERIFY-DEFINITIONS.md#def-pt4-arith-col), [`PT4.PapForm.row`](VERIFY-DEFINITIONS.md#def-pt4-papform-row), [`PT4.PapForm.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4-papform-isfacet), [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapForm.cpy`](VERIFY-DEFINITIONS.md#def-pt4-papform-cpy), [`PT4.PapForm.z1`](VERIFY-DEFINITIONS.md#def-pt4-papform-z1), [`PT4.PapForm.z2`](VERIFY-DEFINITIONS.md#def-pt4-papform-z2).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `lem_five` SAME.
- `IsPab a b P` says that `P` is made as in the paper: the caps of `P(a,b)`, and the linear bijection of Lemma 8.1 whose first coordinate is the sum of the forms in the set `S`.
- The value `F[e]` of (12.1) is `edgeVal`. All seven points are inside horizontal grid edges, so the names `v_k, u_(l-1), u_l` of the print cover all of them.

### 12.6, proposition

**Informal statement** (printed text):

> The polytopes $P(a,b)$ are projectively unique, and they are not pyramids.

**Status:** proved.

**Lean theorem** `UniquePolytopes.prop_acnunique` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.prop_acnunique (a b : ℕ) :
  (∃ (P : PL.U3.NmP a b → Fin 4 → ℝ), PL.U3.IsPab a b P) ∧
    ∀ (P : PL.U3.NmP a b → Fin 4 → ℝ),
      PL.U3.IsPab a b P → PU6.IsPolytope P ∧ PU6.ProjectivelyUnique P ∧ ¬PT4FlagP.IsPyramid P
```

```text
'UniquePolytopes.prop_acnunique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PL.U3.NmP`](VERIFY-DEFINITIONS.md#def-pl-u3-nmp), [`PL.U3.IsPab`](VERIFY-DEFINITIONS.md#def-pl-u3-ispab), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PT4FlagP.IsPyramid`](VERIFY-DEFINITIONS.md#def-pt4flagp-ispyramid).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `prop_acnunique` STRONGER. It also says that P(a,b) exists and is a polytope, and it allows a = 0 and b = 0.
- The Lean statement also says that `P(a,b)` exists and is a polytope. It holds for all `a, b ≥ 0`.

### 12.7, proposition

**Informal statement** (printed text):

> **(a)** For $P(a,b)$ we have $f_0=6ab+102a+84b+1201$ and
>
> $$4(f_0+f_3)-f_{03}=ab-102a-84b-1190=(a-84)(b-102)-9758 .$$
>
> **(b)** For each integer $z$ there is a projectively unique $4$-polytope that is not a pyramid, has a realization over $\mathbb{Q}$ and has $4(f_0+f_3)-f_{03}=z$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.prop_acncount` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.prop_acncount (a b : ℕ) {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P) :
  (Nat.card (PL.U3.NmP a b) = 6 * a * b + 102 * a + 84 * b + 1201 ∧ Function.Injective P) ∧
    ↑a * ↑b - 102 * ↑a - 84 * ↑b - 1190 ≤
      4 * (↑(Nat.card (PL.U3.NmP a b)) + ↑(Nat.card { Z : Set (PL.U3.NmP a b) // PT4Fin.IsFacet P Z })) -
        ↑(Nat.card { p : { Z : Set (PL.U3.NmP a b) // PT4Fin.IsFacet P Z } × PL.U3.NmP a b // p.2 ∈ ↑p.1 })
```

```text
'UniquePolytopes.prop_acncount' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)

**Lean theorem** `UniquePolytopes.Strength.flag_exact` (file `UniquePolytopes/Remarks/FlagCountExact.lean`):

```lean
theorem UniquePolytopes.Strength.flag_exact (a b : ℕ) {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P) :
  4 * (↑(Nat.card (PL.U3.NmP a b)) + ↑(Nat.card { Z : Set (PL.U3.NmP a b) // PT4Fin.IsFacet P Z })) -
      ↑(Nat.card { p : { Z : Set (PL.U3.NmP a b) // PT4Fin.IsFacet P Z } × PL.U3.NmP a b // p.2 ∈ ↑p.1 }) =
    ↑a * ↑b - 102 * ↑a - 84 * ↑b - 1190
```

```text
'UniquePolytopes.Strength.flag_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)

**Lean theorem** `UniquePolytopes.Strength.every_integer_rational` (file `UniquePolytopes/Remarks/FlagCountRational.lean`):

```lean
theorem UniquePolytopes.Strength.every_integer_rational (z : ℤ) :
  ∃ (ι : Type) (x : Fintype ι) (v : ι → Fin 4 → ℝ),
    UniquePolytopes.Challenge.IsPolytope v ∧
      UniquePolytopes.Challenge.ProjectivelyUnique v ∧
        ¬UniquePolytopes.Challenge.IsPyramid v ∧
          UniquePolytopes.Challenge.HasRealizationOver v ⊥ ∧
            4 * (↑(UniquePolytopes.Challenge.f0 v) + ↑(UniquePolytopes.Challenge.f3 v)) -
                ↑(UniquePolytopes.Challenge.f03 v) =
              z
```

```text
'UniquePolytopes.Strength.every_integer_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Strength.every_integer` (file `UniquePolytopes/Remarks/FlagCountExact.lean`):

```lean
theorem UniquePolytopes.Strength.every_integer (z : ℤ) :
  ∃ (ι : Type) (x : Fintype ι) (v : ι → Fin 4 → ℝ),
    UniquePolytopes.Challenge.IsPolytope v ∧
      UniquePolytopes.Challenge.ProjectivelyUnique v ∧
        ¬UniquePolytopes.Challenge.IsPyramid v ∧
          4 * (↑(UniquePolytopes.Challenge.f0 v) + ↑(UniquePolytopes.Challenge.f3 v)) -
              ↑(UniquePolytopes.Challenge.f03 v) =
            z
```

```text
'UniquePolytopes.Strength.every_integer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PL.U3.NmP`](VERIFY-DEFINITIONS.md#def-pl-u3-nmp), [`PL.U3.IsPab`](VERIFY-DEFINITIONS.md#def-pl-u3-ispab), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.IsPyramid`](VERIFY.md#def-uniquepolytopes-challenge-ispyramid), [`UniquePolytopes.Challenge.HasRealizationOver`](VERIFY.md#def-uniquepolytopes-challenge-hasrealizationover), [`UniquePolytopes.Challenge.f0`](VERIFY.md#def-uniquepolytopes-challenge-f0), [`UniquePolytopes.Challenge.f3`](VERIFY.md#def-uniquepolytopes-challenge-f3), [`UniquePolytopes.Challenge.f03`](VERIFY.md#def-uniquepolytopes-challenge-f03).

**Second proof** `ShortProofs.FlagCount.prop_acncount_short` (file `UniquePolytopes/ShortProofs/FlagCount.lean`):

```lean
theorem ShortProofs.FlagCount.prop_acncount_short (a b : ℕ) {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P) :
  (Nat.card (PL.U3.NmP a b) = 6 * a * b + 102 * a + 84 * b + 1201 ∧ Function.Injective P) ∧
    ↑a * ↑b - 102 * ↑a - 84 * ↑b - 1190 ≤
      4 * (↑(Nat.card (PL.U3.NmP a b)) + ↑(Nat.card { Z : Set (PL.U3.NmP a b) // PT4Fin.IsFacet P Z })) -
        ↑(Nat.card { p : { Z : Set (PL.U3.NmP a b) // PT4Fin.IsFacet P Z } × PL.U3.NmP a b // p.2 ∈ ↑p.1 })
```

```text
'ShortProofs.FlagCount.prop_acncount_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `prop_acncount` and `prop_acncount_short` WEAKER. Missing from Proposition 12.7: the equation in part (a), where this theorem has one inequality, and part (b). `UniquePolytopes.Strength.flag_exact` has the equation, and `UniquePolytopes.Strength.every_integer_rational` has part (b).
- Reader: `flag_exact` has the second equation of part (a), also for `a = 0` and `b = 0`; WEAKER than part (a), because the formula for `f_0` is not in it. That formula is `UniquePolytopes.prop_acncount`. `every_integer` WEAKER than part (b), because the realization over the rational numbers is not in it; `every_integer_rational` has it. STRONGER than Theorem 1.5 (a). `every_integer_rational` SAME, for part (b). STRONGER than Theorem 1.5 (a).
- `prop_acncount` has the formula for `f_0` and one direction of the equation. `flag_exact` has the equation. The product `(a-84)(b-102) - 9758` is the same number by expansion.
- The facets are the maximal proper faces, and `f_03` counts the pairs of a facet and a vertex on it. The inequality and the equation are stated in the integers. They hold for all `a, b ≥ 0`.
- Second proof: `ShortProofs.FlagCount.prop_acncount_short` in `ShortProofs/FlagCount.lean`, with the same statement. It follows the printed proof of the inequality, with two differences: the step on the domino caps takes the least value of a sum of forms on the section (the print uses a convex combination), and the boxes have coordinates that are multiples of 1/2.

### 12.7, text after the proof of Theorem 1.5 (a): the polytope P(173,212)

**Informal statement** (printed text):

Printed text after the proof of Theorem 1.5 (a):

> For example, $P(173,212)$ violates (1.1). It has $256711$ vertices, and its natural guess is $32$. This is the smallest example among the polytopes $P(a,b)$; see Corollary 12.12. By Theorem 1.5 (b) this polytope is not isolated over $\mathbb C$, although it is projectively unique.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Strength.least_example` (file `UniquePolytopes/Remarks/TwoExamples.lean`):

```lean
theorem UniquePolytopes.Strength.least_example :
  (∃ (P : PL.U3.NmP 173 212 → Fin 4 → ℝ), PL.U3.IsPab 173 212 P) ∧
    (∀ (P : PL.U3.NmP 173 212 → Fin 4 → ℝ),
        PL.U3.IsPab 173 212 P →
          UniquePolytopes.Challenge.IsPolytope P ∧
            UniquePolytopes.Challenge.ProjectivelyUnique P ∧
              ¬UniquePolytopes.Challenge.IsPyramid P ∧
                UniquePolytopes.Challenge.f0 P = 256711 ∧
                  4 * (↑(UniquePolytopes.Challenge.f0 P) + ↑(UniquePolytopes.Challenge.f3 P)) -
                      ↑(UniquePolytopes.Challenge.f03 P) =
                    32) ∧
      ∀ (a b : ℕ) (P : PL.U3.NmP a b → Fin 4 → ℝ),
        PL.U3.IsPab a b P →
          24 <
              4 * (↑(UniquePolytopes.Challenge.f0 P) + ↑(UniquePolytopes.Challenge.f3 P)) -
                ↑(UniquePolytopes.Challenge.f03 P) →
            256711 ≤ UniquePolytopes.Challenge.f0 P ∧ (UniquePolytopes.Challenge.f0 P = 256711 → a = 173 ∧ b = 212)
```

```text
'UniquePolytopes.Strength.least_example' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Strength.not_isolated` (file `UniquePolytopes/Remarks/ComplexFamily.lean`):

```lean
theorem UniquePolytopes.Strength.not_isolated (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {P : PL.U3.NmP a b → Fin 4 → ℝ}
  (hP : PL.U3.IsPab a b P) : ¬UniquePolytopes.Challenge.IsolatedOverC P
```

```text
'UniquePolytopes.Strength.not_isolated' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ a` (named `ha`)
  - `1 ≤ b` (named `hb`)
  - `PL.U3.IsPab a b P` (named `hP`)

**Lean theorem** `UniquePolytopes.Remarks.smallest_example` (file `UniquePolytopes/Remarks/SmallestExample.lean`):

```lean
theorem UniquePolytopes.Remarks.smallest_example :
  ((∃ (P : PL.U3.NmP 173 212 → Fin 4 → ℝ), PL.U3.IsPab 173 212 P) ∧
      ∀ (P : PL.U3.NmP 173 212 → Fin 4 → ℝ),
        PL.U3.IsPab 173 212 P →
          PL.U1.f0 P = 256711 ∧
            32 ≤ 4 * (↑(PL.U1.f0 P) + ↑(PL.U1.f3 P)) - ↑(PL.U1.f03 P) ∧
              PU6.IsPolytope P ∧ PU6.ProjectivelyUnique P ∧ ¬PT4FlagP.IsPyramid P ∧ ¬PT4FlagP.ComplexIsolated P) ∧
    (∀ (a b : ℕ), 24 < ↑a * ↑b - 102 * ↑a - 84 * ↑b - 1190 ↔ 9782 < (↑a - 84) * (↑b - 102)) ∧
      ∀ (a b : ℕ),
        24 < ↑a * ↑b - 102 * ↑a - 84 * ↑b - 1190 →
          ∀ (P : PL.U3.NmP a b → Fin 4 → ℝ),
            PL.U3.IsPab a b P → 256711 ≤ PL.U1.f0 P ∧ (PL.U1.f0 P = 256711 → a = 173 ∧ b = 212)
```

```text
'UniquePolytopes.Remarks.smallest_example' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PL.U3.NmP`](VERIFY-DEFINITIONS.md#def-pl-u3-nmp), [`PL.U3.IsPab`](VERIFY-DEFINITIONS.md#def-pl-u3-ispab), [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.IsPyramid`](VERIFY.md#def-uniquepolytopes-challenge-ispyramid), [`UniquePolytopes.Challenge.f0`](VERIFY.md#def-uniquepolytopes-challenge-f0), [`UniquePolytopes.Challenge.f3`](VERIFY.md#def-uniquepolytopes-challenge-f3), [`UniquePolytopes.Challenge.f03`](VERIFY.md#def-uniquepolytopes-challenge-f03), [`UniquePolytopes.Challenge.IsolatedOverC`](VERIFY.md#def-uniquepolytopes-challenge-isolatedoverc), [`PL.U1.f0`](VERIFY-DEFINITIONS.md#def-pl-u1-f0), [`PL.U1.f3`](VERIFY-DEFINITIONS.md#def-pl-u1-f3), [`PL.U1.f03`](VERIFY-DEFINITIONS.md#def-pl-u1-f03), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PT4FlagP.IsPyramid`](VERIFY-DEFINITIONS.md#def-pt4flagp-ispyramid), [`PT4FlagP.ComplexIsolated`](VERIFY-DEFINITIONS.md#def-pt4flagp-complexisolated).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `least_example` WEAKER than this text, because "not isolated over the complex numbers" is not in it; all other parts are. `not_isolated` has the missing part, for all `a, b ≥ 1`. `smallest_example` has it for `P(173,212)`, but it has `32 ≤ 4(f_0+f_3) - f_03` in place of the equality.
- "Violates (1.1)" is: `4(f_0+f_3) - f_03` is larger than 24.
- The condition `(a-84)(b-102) > 9782` is a clause of `smallest_example`. The paper has this step in the proof of Corollary 12.12.

### 12.8, proposition

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `UniquePolytopes.prop_cxdim_choice` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.prop_cxdim_choice {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : PU6.IsPolytope v)
  (hnp : ¬PT4FlagP.IsPyramid v) :
  (∃ (b : PT4Fin.Fct v → ℝ) (a : PT4Fin.Fct v → Fin 4 → ℝ), PT4FlagP.FacetForms v b a) ∧
    ∃ (B : Fin (4 + 1) → ι) (T : SimpleGraph (ι ⊕ PT4Fin.Fct v)), PL.F2.IsNorm v B T
```

```text
'UniquePolytopes.prop_cxdim_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `¬PT4FlagP.IsPyramid v` (named `hnp`)

**Lean theorem** `UniquePolytopes.prop_cxdim_real` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.prop_cxdim_real {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : PU6.IsPolytope v)
  (hu : PU6.ProjectivelyUnique v) {b : PT4Fin.Fct v → ℝ} {a : PT4Fin.Fct v → Fin 4 → ℝ}
  (hf : PT4FlagP.FacetForms v b a) {B : Fin 5 → ι} {T : SimpleGraph (ι ⊕ PT4Fin.Fct v)} (hN : PL.F2.IsNorm v B T) :
  ∃ (U : Set (PL.F2.Vars v → ℝ)),
    IsOpen U ∧
      PL.F2.base v b a ∈ U ∧
        ∀ z ∈ U,
          (∀ (k : PL.F2.Eqs v T), (MvPolynomial.eval (PL.F2.toC z)) (PL.F2.sys v b a B T k) = 0) →
            z = PL.F2.base v b a
```

```text
'UniquePolytopes.prop_cxdim_real' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hu`)
  - `PT4FlagP.FacetForms v b a` (named `hf`)
  - `PL.F2.IsNorm v B T` (named `hN`)

**Lean theorem** `UniquePolytopes.prop_cxdim_dim` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.prop_cxdim_dim {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} {b : PT4Fin.Fct v → ℝ}
  {a : PT4Fin.Fct v → Fin 4 → ℝ} (hf : PT4FlagP.FacetForms v b a) {B : Fin 5 → ι} {T : SimpleGraph (ι ⊕ PT4Fin.Fct v)}
  (hN : PL.F2.IsNorm v B T) :
  (∀ (k : PL.F2.Eqs v T), (MvPolynomial.eval (PL.F2.toC (PL.F2.base v b a))) (PL.F2.sys v b a B T k) = 0) ∧
    ∀ (n : ℕ),
      ↑n ≤ 4 * (↑(PL.U1.f0 v) + ↑(PL.U1.f3 v)) - ↑(PL.U1.f03 v) - 24 →
        ↑n ≤ PL.F2.LocDim (Ideal.span (Set.range (PL.F2.sys v b a B T))) (PL.F2.toC (PL.F2.base v b a))
```

```text
'UniquePolytopes.prop_cxdim_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4FlagP.FacetForms v b a` (named `hf`)
  - `PL.F2.IsNorm v B T` (named `hN`)

**Lean theorem** `UniquePolytopes.prop_cxdim_rate` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.prop_cxdim_rate :
  (∀ (t : ℕ) (P : PL.U3.NmP t t → Fin 4 → ℝ),
      PL.U3.IsPab t t P →
        Nat.card (PL.U3.NmP t t) = 6 * t ^ 2 + 186 * t + 1201 ∧
          ∀ (b : PT4Fin.Fct P → ℝ) (a : PT4Fin.Fct P → Fin 4 → ℝ),
            PT4FlagP.FacetForms P b a →
              ∀ (B : Fin (4 + 1) → PL.U3.NmP t t) (T : SimpleGraph (PL.U3.NmP t t ⊕ PT4Fin.Fct P)),
                PL.F2.IsNorm P B T →
                  ∀ (n : ℕ),
                    ↑n ≤ ↑t ^ 2 - 186 * ↑t - 1214 →
                      ↑n ≤
                        PL.F2.LocDim (Ideal.span (Set.range (PL.F2.sys P b a B T))) (PL.F2.toC (PL.F2.base P b a))) ∧
    ∀ c < 1 / 6,
      ∃ (t₀ : ℕ),
        ∀ t ≥ t₀,
          ∀ (P : PL.U3.NmP t t → Fin 4 → ℝ),
            PL.U3.IsPab t t P →
              ∀ (b : PT4Fin.Fct P → ℝ) (a : PT4Fin.Fct P → Fin 4 → ℝ),
                PT4FlagP.FacetForms P b a →
                  ∀ (B : Fin (4 + 1) → PL.U3.NmP t t) (T : SimpleGraph (PL.U3.NmP t t ⊕ PT4Fin.Fct P)),
                    PL.F2.IsNorm P B T →
                      ∃ (n : ℕ),
                        c * ↑(Nat.card (PL.U3.NmP t t)) ≤ ↑n ∧
                          ↑n ≤
                            PL.F2.LocDim (Ideal.span (Set.range (PL.F2.sys P b a B T))) (PL.F2.toC (PL.F2.base P b a))
```

```text
'UniquePolytopes.prop_cxdim_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Strength.complex_family` (file `UniquePolytopes/Remarks/ComplexFamily.lean`):

```lean
theorem UniquePolytopes.Strength.complex_family (a b : ℕ) {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P)
  {β : PT4Fin.Fct P → ℝ} {α : PT4Fin.Fct P → Fin 4 → ℝ} (hf : PT4FlagP.FacetForms P β α) :
  ∃ (B : Fin (4 + 1) → PL.U3.NmP a b) (Tr : SimpleGraph (PL.U3.NmP a b ⊕ PT4Fin.Fct P)),
    PL.F2.IsNorm P B Tr ∧
      ↑(a * b) ≤ PL.F2.LocDim (Ideal.span (Set.range (PL.F2.sys P β α B Tr))) (PL.F2.toC (PL.F2.base P β α))
```

```text
'UniquePolytopes.Strength.complex_family' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)
  - `PT4FlagP.FacetForms P β α` (named `hf`)

**Lean theorem** `UniquePolytopes.Strength.not_isolated` (file `UniquePolytopes/Remarks/ComplexFamily.lean`):

```lean
theorem UniquePolytopes.Strength.not_isolated (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {P : PL.U3.NmP a b → Fin 4 → ℝ}
  (hP : PL.U3.IsPab a b P) : ¬UniquePolytopes.Challenge.IsolatedOverC P
```

```text
'UniquePolytopes.Strength.not_isolated' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ a` (named `ha`)
  - `1 ≤ b` (named `hb`)
  - `PL.U3.IsPab a b P` (named `hP`)

**Lean theorem** `UniquePolytopes.Strength.nodes` (file `UniquePolytopes/Remarks/ProductOfNodes.lean`):

```lean
theorem UniquePolytopes.Strength.nodes (a b : ℕ) {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P)
  {β : PT4Fin.Fct P → ℝ} {α : PT4Fin.Fct P → Fin 4 → ℝ} (hf : PT4FlagP.FacetForms P β α)
  {B : Fin (4 + 1) → PL.U3.NmP a b} {Tr : SimpleGraph (PL.U3.NmP a b ⊕ PT4Fin.Fct P)} (hN : PL.F2.IsNorm P B Tr)
  [Fintype (PL.F2.Vars P)] :
  ∃ (Ψ : (Fin a × Fin b → ℂ × ℂ) → PL.F2.Vars P → ℂ) (Λ : (PL.F2.Vars P → ℂ) → Fin a × Fin b → ℂ × ℂ),
    AnalyticAt ℂ Ψ 0 ∧
      AnalyticAt ℂ Λ (PL.F2.toC (PL.F2.base P β α)) ∧
        Ψ 0 = PL.F2.toC (PL.F2.base P β α) ∧
          (∀ᶠ (t : Fin a × Fin b → ℂ × ℂ) in nhds 0, Λ (Ψ t) = t) ∧
            ∀ᶠ (t : Fin a × Fin b → ℂ × ℂ) in nhds 0,
              (∀ (c : Fin a × Fin b), UniquePolytopes.Strength.cubic (t c).1 (t c).2 = 0) →
                ∀ (k : PL.F2.Eqs P Tr), (MvPolynomial.eval (Ψ t)) (PL.F2.sys P β α B Tr k) = 0
```

```text
'UniquePolytopes.Strength.nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)
  - `PT4FlagP.FacetForms P β α` (named `hf`)
  - `PL.F2.IsNorm P B Tr` (named `hN`)

**Lean theorem** `UniquePolytopes.Strength.nodes_openSets` (file `UniquePolytopes/Remarks/NodesOpenSets.lean`):

```lean
theorem UniquePolytopes.Strength.nodes_openSets (a b : ℕ) {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P)
  {β : PT4Fin.Fct P → ℝ} {α : PT4Fin.Fct P → Fin 4 → ℝ} (hf : PT4FlagP.FacetForms P β α)
  {B : Fin (4 + 1) → PL.U3.NmP a b} {Tr : SimpleGraph (PL.U3.NmP a b ⊕ PT4Fin.Fct P)} (hN : PL.F2.IsNorm P B Tr)
  [Fintype (PL.F2.Vars P)] :
  ∃ (U : Set (ℂ × ℂ)) (V : Set (PL.F2.Vars P → ℂ)) (Ψ : (Fin a × Fin b → ℂ × ℂ) → PL.F2.Vars P → ℂ) (Λ :
    (PL.F2.Vars P → ℂ) → Fin a × Fin b → ℂ × ℂ),
    IsOpen U ∧
      0 ∈ U ∧
        IsOpen V ∧
          PL.F2.toC (PL.F2.base P β α) ∈ V ∧
            AnalyticOnNhd ℂ Ψ (Set.univ.pi fun (x : Fin a × Fin b) ↦ U) ∧
              AnalyticOnNhd ℂ Λ V ∧
                Set.MapsTo Ψ (Set.univ.pi fun (x : Fin a × Fin b) ↦ U) V ∧
                  Ψ 0 = PL.F2.toC (PL.F2.base P β α) ∧
                    (∀ t ∈ Set.univ.pi fun (x : Fin a × Fin b) ↦ U, Λ (Ψ t) = t) ∧
                      ∀
                        t ∈
                          Set.univ.pi fun (x : Fin a × Fin b) ↦
                            {w : ℂ × ℂ | UniquePolytopes.Strength.cubic w.1 w.2 = 0} ∩ U,
                        ∀ (k : PL.F2.Eqs P Tr), (MvPolynomial.eval (Ψ t)) (PL.F2.sys P β α B Tr k) = 0
```

```text
'UniquePolytopes.Strength.nodes_openSets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)
  - `PT4FlagP.FacetForms P β α` (named `hf`)
  - `PL.F2.IsNorm P B Tr` (named `hN`)

**Lean theorem** `UniquePolytopes.Strength.jacobian_kernel` (file `UniquePolytopes/Remarks/JacobianKernel.lean`):

```lean
theorem UniquePolytopes.Strength.jacobian_kernel (a b : ℕ) {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P)
  {β : PT4Fin.Fct P → ℝ} {α : PT4Fin.Fct P → Fin 4 → ℝ} (hf : PT4FlagP.FacetForms P β α)
  {B : Fin (4 + 1) → PL.U3.NmP a b} {Tr : SimpleGraph (PL.U3.NmP a b ⊕ PT4Fin.Fct P)} (hN : PL.F2.IsNorm P B Tr)
  [Fintype (PL.F2.Vars P)] :
  2 * (a * b) ≤
    Module.finrank ℂ
      ↥(Matrix.of fun (k : PL.F2.Eqs P Tr) (s : PL.F2.Vars P) ↦
              (MvPolynomial.eval (PL.F2.toC (PL.F2.base P β α)))
                ((MvPolynomial.pderiv s) (PL.F2.sys P β α B Tr k))).mulVecLin.ker
```

```text
'UniquePolytopes.Strength.jacobian_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)
  - `PT4FlagP.FacetForms P β α` (named `hf`)
  - `PL.F2.IsNorm P B Tr` (named `hN`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4FlagP.IsPyramid`](VERIFY-DEFINITIONS.md#def-pt4flagp-ispyramid), [`PT4Fin.Fct`](VERIFY-DEFINITIONS.md#def-pt4fin-fct), [`PT4FlagP.FacetForms`](VERIFY-DEFINITIONS.md#def-pt4flagp-facetforms), [`PL.F2.IsNorm`](VERIFY-DEFINITIONS.md#def-pl-f2-isnorm), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PL.F2.Vars`](VERIFY-DEFINITIONS.md#def-pl-f2-vars), [`PL.F2.base`](VERIFY-DEFINITIONS.md#def-pl-f2-base), [`PL.F2.Eqs`](VERIFY-DEFINITIONS.md#def-pl-f2-eqs), [`PL.F2.toC`](VERIFY-DEFINITIONS.md#def-pl-f2-toc), [`PL.F2.sys`](VERIFY-DEFINITIONS.md#def-pl-f2-sys), [`PL.U1.f0`](VERIFY-DEFINITIONS.md#def-pl-u1-f0), [`PL.U1.f3`](VERIFY-DEFINITIONS.md#def-pl-u1-f3), [`PL.U1.f03`](VERIFY-DEFINITIONS.md#def-pl-u1-f03), [`PL.F2.LocDim`](VERIFY-DEFINITIONS.md#def-pl-f2-locdim), [`PL.U3.NmP`](VERIFY-DEFINITIONS.md#def-pl-u3-nmp), [`PL.U3.IsPab`](VERIFY-DEFINITIONS.md#def-pl-u3-ispab), [`UniquePolytopes.Challenge.IsolatedOverC`](VERIFY.md#def-uniquepolytopes-challenge-isolatedoverc), [`UniquePolytopes.Strength.cubic`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-strength-cubic).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### 12.8, text after the proof: the polytope P(1,1)

**Informal statement** (printed text):

Printed text after the proof:

> The smallest polytope to which (d) and (e) apply is $P(1,1)$, with $1393$ vertices; see Corollary 12.11. It has only one realization up to projective maps. For each choice of the five vertices and of the tree, $p$ is an isolated real point of $Z$ by (a). But by (e) the image under $\Psi$ of the curve $\Delta$ near $0$ lies in $Z$ and passes through $p$. Here the count of parameters in (b) gives nothing, because $\operatorname{NG}(P(1,1))=-1375$. The bounds in (d) and (e) are sharp by Proposition 12.26. The bounds in (b) and (c) are not sharp for $P(t,t)$, where the dimension is $t^2$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Strength.small_example` (file `UniquePolytopes/Remarks/TwoExamples.lean`):

```lean
theorem UniquePolytopes.Strength.small_example :
  (∃ (P : PL.U3.NmP 1 1 → Fin 4 → ℝ), PL.U3.IsPab 1 1 P) ∧
    ∀ (P : PL.U3.NmP 1 1 → Fin 4 → ℝ),
      PL.U3.IsPab 1 1 P →
        UniquePolytopes.Challenge.IsPolytope P ∧
          UniquePolytopes.Challenge.ProjectivelyUnique P ∧
            ¬UniquePolytopes.Challenge.IsPyramid P ∧
              UniquePolytopes.Challenge.f0 P = 1393 ∧
                4 * (↑(UniquePolytopes.Challenge.f0 P) + ↑(UniquePolytopes.Challenge.f3 P)) -
                      ↑(UniquePolytopes.Challenge.f03 P) =
                    -1375 ∧
                  ¬UniquePolytopes.Challenge.IsolatedOverC P
```

```text
'UniquePolytopes.Strength.small_example' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Strength.complex_family` (file `UniquePolytopes/Remarks/ComplexFamily.lean`):

```lean
theorem UniquePolytopes.Strength.complex_family (a b : ℕ) {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P)
  {β : PT4Fin.Fct P → ℝ} {α : PT4Fin.Fct P → Fin 4 → ℝ} (hf : PT4FlagP.FacetForms P β α) :
  ∃ (B : Fin (4 + 1) → PL.U3.NmP a b) (Tr : SimpleGraph (PL.U3.NmP a b ⊕ PT4Fin.Fct P)),
    PL.F2.IsNorm P B Tr ∧
      ↑(a * b) ≤ PL.F2.LocDim (Ideal.span (Set.range (PL.F2.sys P β α B Tr))) (PL.F2.toC (PL.F2.base P β α))
```

```text
'UniquePolytopes.Strength.complex_family' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)
  - `PT4FlagP.FacetForms P β α` (named `hf`)

**Lean theorem** `UniquePolytopes.prop_acncount` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.prop_acncount (a b : ℕ) {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P) :
  (Nat.card (PL.U3.NmP a b) = 6 * a * b + 102 * a + 84 * b + 1201 ∧ Function.Injective P) ∧
    ↑a * ↑b - 102 * ↑a - 84 * ↑b - 1190 ≤
      4 * (↑(Nat.card (PL.U3.NmP a b)) + ↑(Nat.card { Z : Set (PL.U3.NmP a b) // PT4Fin.IsFacet P Z })) -
        ↑(Nat.card { p : { Z : Set (PL.U3.NmP a b) // PT4Fin.IsFacet P Z } × PL.U3.NmP a b // p.2 ∈ ↑p.1 })
```

```text
'UniquePolytopes.prop_acncount' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)

**Definitions of the project:** [`PL.U3.NmP`](VERIFY-DEFINITIONS.md#def-pl-u3-nmp), [`PL.U3.IsPab`](VERIFY-DEFINITIONS.md#def-pl-u3-ispab), [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.IsPyramid`](VERIFY.md#def-uniquepolytopes-challenge-ispyramid), [`UniquePolytopes.Challenge.f0`](VERIFY.md#def-uniquepolytopes-challenge-f0), [`UniquePolytopes.Challenge.f3`](VERIFY.md#def-uniquepolytopes-challenge-f3), [`UniquePolytopes.Challenge.f03`](VERIFY.md#def-uniquepolytopes-challenge-f03), [`UniquePolytopes.Challenge.IsolatedOverC`](VERIFY.md#def-uniquepolytopes-challenge-isolatedoverc), [`PT4Fin.Fct`](VERIFY-DEFINITIONS.md#def-pt4fin-fct), [`PT4FlagP.FacetForms`](VERIFY-DEFINITIONS.md#def-pt4flagp-facetforms), [`PL.F2.IsNorm`](VERIFY-DEFINITIONS.md#def-pl-f2-isnorm), [`PL.F2.LocDim`](VERIFY-DEFINITIONS.md#def-pl-f2-locdim), [`PL.F2.Vars`](VERIFY-DEFINITIONS.md#def-pl-f2-vars), [`PL.F2.Eqs`](VERIFY-DEFINITIONS.md#def-pl-f2-eqs), [`PL.F2.sys`](VERIFY-DEFINITIONS.md#def-pl-f2-sys), [`PL.F2.toC`](VERIFY-DEFINITIONS.md#def-pl-f2-toc), [`PL.F2.base`](VERIFY-DEFINITIONS.md#def-pl-f2-base), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `small_example` WEAKER than this text; it has the two numbers and that the polytope is projectively unique. The family of positive dimension is `complex_family` for `a = b = 1`: the dimension of `Z` at `p` is at least 1 for a suitable choice. For each choice, `nodes` with `a = b = 1` gives the image under `Ψ` of the curve (12.5) near 0, which lies in `Z` and passes through `p`.
- "The smallest": by `prop_acncount` the number of vertices of `P(a,b)` is `6ab + 102a + 84b + 1201`. For `a, b ≥ 1` it is at least 1393, with equality only for `a = b = 1`. This is `smallest_family_member`. "Smallest" is read as the least number of vertices.
- Reader: `smallest_family_member` WEAKER. Missing: that the names counted by `f0` are the vertices of `P(a,b)`; the number 1393 and the minimum are numbers of names. `smallest_family_member_polytope` has the missing words.
- Statement reader: `smallest_family_member_polytope` SAME, for the words on the smallest polytope, the number 1393 and the one realization up to projective maps. The vertices are the extreme points of the convex hull. The range `a, b ≥ 1` is the printed one for (d) and (e); the two parts themselves are not restated in this theorem.
- Section 1 has a part of this text: "Such a family exists already for a polytope with $1393$ vertices, which satisfies (1.1)". The inequality (1.1) for this polytope follows from Corollary 12.11.

### 12.8, text after the proof: P(1,1) is the smallest

**Informal statement** (printed text):

Printed text after the proof:

> The smallest polytope to which (d) and (e) apply is $P(1,1)$, with $1393$ vertices; see Corollary 12.11. It has only one realization up to projective maps. For each choice of the five vertices and of the tree, $p$ is an isolated real point of $Z$ by (a). But by (e) the image under $\Psi$ of the curve $\Delta$ near $0$ lies in $Z$ and passes through $p$. Here the count of parameters in (b) gives nothing, because $\operatorname{NG}(P(1,1))=-1375$. The bounds in (d) and (e) are sharp by Proposition 12.26. The bounds in (b) and (c) are not sharp for $P(t,t)$, where the dimension is $t^2$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Strength.smallest_family_member` (file `UniquePolytopes/Remarks/SmallestFamilyMember.lean`):

```lean
theorem UniquePolytopes.Strength.smallest_family_member :
  (∃ (P : PL.U3.NmP 1 1 → Fin 4 → ℝ), PL.U3.IsPab 1 1 P) ∧
    (∀ (P : PL.U3.NmP 1 1 → Fin 4 → ℝ), PL.U3.IsPab 1 1 P → UniquePolytopes.Challenge.f0 P = 1393) ∧
      ∀ (a b : ℕ) (P : PL.U3.NmP a b → Fin 4 → ℝ),
        1 ≤ a →
          1 ≤ b →
            PL.U3.IsPab a b P →
              1393 ≤ UniquePolytopes.Challenge.f0 P ∧ (UniquePolytopes.Challenge.f0 P = 1393 → a = 1 ∧ b = 1)
```

```text
'UniquePolytopes.Strength.smallest_family_member' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Strength.smallest_family_member_polytope` (file `UniquePolytopes/Remarks/SmallestPolytope.lean`):

```lean
theorem UniquePolytopes.Strength.smallest_family_member_polytope :
  (∀ (a b : ℕ), ∃ (P : PL.U3.NmP a b → Fin 4 → ℝ), PL.U3.IsPab a b P) ∧
    (∀ (P : PL.U3.NmP 1 1 → Fin 4 → ℝ),
        PL.U3.IsPab 1 1 P →
          UniquePolytopes.Challenge.IsPolytope P ∧
            UniquePolytopes.Challenge.ProjectivelyUnique P ∧
              (Set.extremePoints ℝ ((convexHull ℝ) (Set.range P))).ncard = 1393 ∧
                UniquePolytopes.Challenge.f0 P = 1393) ∧
      ∀ (a b : ℕ) (P : PL.U3.NmP a b → Fin 4 → ℝ),
        1 ≤ a →
          1 ≤ b →
            PL.U3.IsPab a b P →
              UniquePolytopes.Challenge.IsPolytope P ∧
                UniquePolytopes.Challenge.ProjectivelyUnique P ∧
                  Function.Injective P ∧
                    Set.extremePoints ℝ ((convexHull ℝ) (Set.range P)) = Set.range P ∧
                      (Set.extremePoints ℝ ((convexHull ℝ) (Set.range P))).ncard = UniquePolytopes.Challenge.f0 P ∧
                        1393 ≤ (Set.extremePoints ℝ ((convexHull ℝ) (Set.range P))).ncard ∧
                          ((Set.extremePoints ℝ ((convexHull ℝ) (Set.range P))).ncard = 1393 → a = 1 ∧ b = 1)
```

```text
'UniquePolytopes.Strength.smallest_family_member_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PL.U3.NmP`](VERIFY-DEFINITIONS.md#def-pl-u3-nmp), [`PL.U3.IsPab`](VERIFY-DEFINITIONS.md#def-pl-u3-ispab), [`UniquePolytopes.Challenge.f0`](VERIFY.md#def-uniquepolytopes-challenge-f0), [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `small_example` WEAKER than this text; it has the two numbers and that the polytope is projectively unique. The family of positive dimension is `complex_family` for `a = b = 1`: the dimension of `Z` at `p` is at least 1 for a suitable choice. For each choice, `nodes` with `a = b = 1` gives the image under `Ψ` of the curve (12.5) near 0, which lies in `Z` and passes through `p`.
- "The smallest": by `prop_acncount` the number of vertices of `P(a,b)` is `6ab + 102a + 84b + 1201`. For `a, b ≥ 1` it is at least 1393, with equality only for `a = b = 1`. This is `smallest_family_member`. "Smallest" is read as the least number of vertices.
- Reader: `smallest_family_member` WEAKER. Missing: that the names counted by `f0` are the vertices of `P(a,b)`; the number 1393 and the minimum are numbers of names. `smallest_family_member_polytope` has the missing words.
- Statement reader: `smallest_family_member_polytope` SAME, for the words on the smallest polytope, the number 1393 and the one realization up to projective maps. The vertices are the extreme points of the convex hull. The range `a, b ≥ 1` is the printed one for (d) and (e); the two parts themselves are not restated in this theorem.
- Section 1 has a part of this text: "Such a family exists already for a polytope with $1393$ vertices, which satisfies (1.1)". The inequality (1.1) for this polytope follows from Corollary 12.11.

### 12.9, proposition

**Informal statement** (printed text):

> **(a)** Let $P$ be a projectively unique $4$-polytope that is not a pyramid. If the slack ideal of $P$ is toric, then $P$ satisfies (1.1).
>
> **(b)** For each $t\ge1$ the slack ideal of $P(t,t)$ is not toric.

**Status:** proved.

**Lean theorem** `UniquePolytopes.prop_slack_toric` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.prop_slack_toric {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : PU6.IsPolytope v)
  (hu : PU6.ProjectivelyUnique v) (hnp : ¬PT4FlagP.IsPyramid v) (hT : PL.F2.IsToric (PL.F2.slackIdeal v)) :
  4 * (PL.U1.f0 v + PL.U1.f3 v) ≤ PL.U1.f03 v + 24
```

```text
'UniquePolytopes.prop_slack_toric' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hu`)
  - `¬PT4FlagP.IsPyramid v` (named `hnp`)
  - `PL.F2.IsToric (PL.F2.slackIdeal v)` (named `hT`)

**Lean theorem** `ShortProofs.Slack.prop_slack_not_printed` (file `UniquePolytopes/ShortProofs/Slack.lean`):

```lean
theorem ShortProofs.Slack.prop_slack_not_printed (t : ℕ) (_ht : 1 ≤ t) (P : PL.U3.NmP t t → Fin 4 → ℝ)
  (hP : PL.U3.IsPab t t P) : ¬PL.F2.IsToric (PL.F2.slackIdeal P)
```

```text
'ShortProofs.Slack.prop_slack_not_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ t` (named `_ht`)
  - `PL.U3.IsPab t t P` (named `hP`)

**Lean theorem** `UniquePolytopes.prop_slack_not` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.prop_slack_not (t : ℕ) (ht : 193 ≤ t) (P : PL.U3.NmP t t → Fin 4 → ℝ) (hP : PL.U3.IsPab t t P) :
  ¬PL.F2.IsToric (PL.F2.slackIdeal P)
```

```text
'UniquePolytopes.prop_slack_not' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `193 ≤ t` (named `ht`)
  - `PL.U3.IsPab t t P` (named `hP`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PT4FlagP.IsPyramid`](VERIFY-DEFINITIONS.md#def-pt4flagp-ispyramid), [`PL.F2.IsToric`](VERIFY-DEFINITIONS.md#def-pl-f2-istoric), [`PL.F2.NI`](VERIFY-DEFINITIONS.md#def-pl-f2-ni), [`PL.F2.slackIdeal`](VERIFY-DEFINITIONS.md#def-pl-f2-slackideal), [`PL.U1.f0`](VERIFY-DEFINITIONS.md#def-pl-u1-f0), [`PL.U1.f3`](VERIFY-DEFINITIONS.md#def-pl-u1-f3), [`PL.U1.f03`](VERIFY-DEFINITIONS.md#def-pl-u1-f03), [`PL.U3.NmP`](VERIFY-DEFINITIONS.md#def-pl-u3-nmp), [`PL.U3.IsPab`](VERIFY-DEFINITIONS.md#def-pl-u3-ispab).

**Second proof** `ShortProofs.Slack.prop_slack_toric_short` (file `UniquePolytopes/ShortProofs/Slack.lean`):

```lean
theorem ShortProofs.Slack.prop_slack_toric_short {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : PU6.IsPolytope v)
  (hu : PU6.ProjectivelyUnique v) (hnp : ¬PT4FlagP.IsPyramid v) (hT : PL.F2.IsToric (PL.F2.slackIdeal v)) :
  4 * (PL.U1.f0 v + PL.U1.f3 v) ≤ PL.U1.f03 v + 24
```

```text
'ShortProofs.Slack.prop_slack_toric_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Second proof** `ShortProofs.Slack.prop_slack_not_short` (file `UniquePolytopes/ShortProofs/Slack.lean`):

```lean
theorem ShortProofs.Slack.prop_slack_not_short (t : ℕ) (ht : 193 ≤ t) (P : PL.U3.NmP t t → Fin 4 → ℝ)
  (hP : PL.U3.IsPab t t P) : ¬PL.F2.IsToric (PL.F2.slackIdeal P)
```

```text
'ShortProofs.Slack.prop_slack_not_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Second proof** `ShortProofs.Slack.toric_vertices_le` (file `UniquePolytopes/ShortProofs/Slack.lean`):

```lean
theorem ShortProofs.Slack.toric_vertices_le {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : PU6.IsPolytope v)
  (hT : PL.F2.IsToric (PL.F2.slackIdeal v)) : Fintype.card ι ≤ 32
```

```text
'ShortProofs.Slack.toric_vertices_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### 12.9, text after the proposition: infinitely many types whose slack ideals are not toric

**Informal statement** (printed text):

Printed text after the proof:

> By Theorem 1.1 there are infinitely many types of projectively unique $4$-polytopes with more than $32$ vertices. The proof of Proposition 12.9 (b) excludes a toric slack ideal for a polytope with so many vertices. So their slack ideals are not toric.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Remarks.infinitely_many_not_toric` (file `UniquePolytopes/Remarks/ManyVertices.lean`):

```lean
theorem UniquePolytopes.Remarks.infinitely_many_not_toric :
  (∀ (ι : Type) [inst : Fintype ι] (v : ι → Fin 4 → ℝ),
      PU6.IsPolytope v → 32 < Fintype.card ι → ¬PL.F2.IsToric (PL.F2.slackIdeal v)) ∧
    ∃ (v : (t : ℕ) → Fin (384 + t) → Fin 4 → ℝ),
      (∀ (t : ℕ),
          PU6.IsPolytope (v t) ∧
            PU6.ProjectivelyUnique (v t) ∧ 32 < Nat.card (Fin (384 + t)) ∧ ¬PL.F2.IsToric (PL.F2.slackIdeal (v t))) ∧
        ∀ (s t : ℕ), s ≠ t → ¬PU6.CombEquiv (v s) (v t)
```

```text
'UniquePolytopes.Remarks.infinitely_many_not_toric' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Remarks.slack_not_toric_of_many` (file `UniquePolytopes/Remarks/ManyVertices.lean`):

```lean
theorem UniquePolytopes.Remarks.slack_not_toric_of_many {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : PU6.IsPolytope v)
  (hN : 32 < Fintype.card ι) : ¬PL.F2.IsToric (PL.F2.slackIdeal v)
```

```text
'UniquePolytopes.Remarks.slack_not_toric_of_many' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `32 < Fintype.card ι` (named `hN`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PL.F2.IsToric`](VERIFY-DEFINITIONS.md#def-pl-f2-istoric), [`PL.F2.NI`](VERIFY-DEFINITIONS.md#def-pl-f2-ni), [`PL.F2.slackIdeal`](VERIFY-DEFINITIONS.md#def-pl-f2-slackideal), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PU6.CombEquiv`](VERIFY-DEFINITIONS.md#def-pu6-combequiv).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER for both: one polytope for each number of vertices from 384 on, and the clause on slack ideals for every 4-polytope with more than 32 vertices.

### 12.10, proposition

**Informal statement** (printed text):

> **(a)** For each $4$-polytope the space of flexes modulo trivial flexes has dimension at least $4(f_0+f_3)-f_{03}-24$.
>
> **(b)** For each integer $m\ge0$ there is a projectively unique $4$-polytope that is not a pyramid and for which this dimension is at least $m$.
>
> **(c)** For the polytope $P(a,b)$ with $a,b\ge1$ this dimension is at least $2ab$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Strength.first_order` (file `UniquePolytopes/Remarks/FirstOrderFlexes.lean`):

```lean
theorem UniquePolytopes.Strength.first_order {ι : Type} (v : ι → Fin 4 → ℝ) (b : UniquePolytopes.Challenge.Facet v → ℝ)
  (a : UniquePolytopes.Challenge.Facet v → Fin 4 → ℝ) [Fintype ι]
  (hf : UniquePolytopes.Challenge.AreFacetForms v b a) :
  UniquePolytopes.Strength.trivialFlexes v b a ≤ UniquePolytopes.Strength.flexes v b a ∧
    4 * (↑(UniquePolytopes.Challenge.f0 v) + ↑(UniquePolytopes.Challenge.f3 v)) - ↑(UniquePolytopes.Challenge.f03 v) -
        24 ≤
      ↑(Module.finrank ℝ
          (↥(UniquePolytopes.Strength.flexes v b a) ⧸
            Submodule.comap (UniquePolytopes.Strength.flexes v b a).subtype
              (UniquePolytopes.Strength.trivialFlexes v b a)))
```

```text
'UniquePolytopes.Strength.first_order' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.AreFacetForms v b a` (named `hf`)

**Lean theorem** `UniquePolytopes.Strength.unique_with_flexes` (file `UniquePolytopes/Remarks/FirstOrderFlexes.lean`):

```lean
theorem UniquePolytopes.Strength.unique_with_flexes (n : ℕ) :
  ∃ (ι : Type) (x : Fintype ι) (v : ι → Fin 4 → ℝ),
    UniquePolytopes.Challenge.IsPolytope v ∧
      UniquePolytopes.Challenge.ProjectivelyUnique v ∧
        ¬UniquePolytopes.Challenge.IsPyramid v ∧
          ∀ (b : UniquePolytopes.Challenge.Facet v → ℝ) (a : UniquePolytopes.Challenge.Facet v → Fin 4 → ℝ),
            UniquePolytopes.Challenge.AreFacetForms v b a →
              n ≤
                Module.finrank ℝ
                  (↥(UniquePolytopes.Strength.flexes v b a) ⧸
                    Submodule.comap (UniquePolytopes.Strength.flexes v b a).subtype
                      (UniquePolytopes.Strength.trivialFlexes v b a))
```

```text
'UniquePolytopes.Strength.unique_with_flexes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Strength.flexes_pab` (file `UniquePolytopes/Remarks/FirstOrderFlexCount.lean`):

```lean
theorem UniquePolytopes.Strength.flexes_pab (a b : ℕ) {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P)
  {β : UniquePolytopes.Challenge.Facet P → ℝ} {α : UniquePolytopes.Challenge.Facet P → Fin 4 → ℝ}
  (hf : UniquePolytopes.Challenge.AreFacetForms P β α) :
  2 * (a * b) ≤
    Module.finrank ℝ
      (↥(UniquePolytopes.Strength.flexes P β α) ⧸
        Submodule.comap (UniquePolytopes.Strength.flexes P β α).subtype
          (UniquePolytopes.Strength.trivialFlexes P β α))
```

```text
'UniquePolytopes.Strength.flexes_pab' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)
  - `UniquePolytopes.Challenge.AreFacetForms P β α` (named `hf`)

**Definitions of the project:** [`UniquePolytopes.Challenge.Facet`](VERIFY.md#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.AreFacetForms`](VERIFY.md#def-uniquepolytopes-challenge-arefacetforms), [`UniquePolytopes.Strength.trivialFlexes`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-strength-trivialflexes), [`UniquePolytopes.Strength.flexes`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-strength-flexes), [`UniquePolytopes.Challenge.f0`](VERIFY.md#def-uniquepolytopes-challenge-f0), [`UniquePolytopes.Challenge.f3`](VERIFY.md#def-uniquepolytopes-challenge-f3), [`UniquePolytopes.Challenge.f03`](VERIFY.md#def-uniquepolytopes-challenge-f03), [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.IsPyramid`](VERIFY.md#def-uniquepolytopes-challenge-ispyramid), [`PL.U3.NmP`](VERIFY-DEFINITIONS.md#def-pl-u3-nmp), [`PL.U3.IsPab`](VERIFY-DEFINITIONS.md#def-pl-u3-ispab).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `first_order` STRONGER than part (a): it holds for each finite family of points with facet forms, polytope or not. `unique_with_flexes` SAME, for part (b), for each choice of the facet forms. `flexes_pab` SAME, for part (c), for each choice of the facet forms; `a = 0` or `b = 0` is allowed and trivial.
- `first_order` says also that the trivial flexes are flexes. The dimension modulo the trivial flexes is the difference of the two dimensions.
- The choice of the forms of the facets (`AreFacetForms`) is free in all parts.
- The text after the proof says that `P(1,1)` already has nontrivial solutions of the linearized equations. This is `flexes_pab` for `a = b = 1`, with the bound 2.

### 12.11, corollary

**Informal statement** (printed text):

> The polytope $P(1,1)$ has $1393$ vertices, and $4(f_0+f_3)-f_{03}=-1375$. It is projectively unique and not a pyramid, but it is not isolated over $\mathbb{C}$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Strength.small_example` (file `UniquePolytopes/Remarks/TwoExamples.lean`):

```lean
theorem UniquePolytopes.Strength.small_example :
  (∃ (P : PL.U3.NmP 1 1 → Fin 4 → ℝ), PL.U3.IsPab 1 1 P) ∧
    ∀ (P : PL.U3.NmP 1 1 → Fin 4 → ℝ),
      PL.U3.IsPab 1 1 P →
        UniquePolytopes.Challenge.IsPolytope P ∧
          UniquePolytopes.Challenge.ProjectivelyUnique P ∧
            ¬UniquePolytopes.Challenge.IsPyramid P ∧
              UniquePolytopes.Challenge.f0 P = 1393 ∧
                4 * (↑(UniquePolytopes.Challenge.f0 P) + ↑(UniquePolytopes.Challenge.f3 P)) -
                      ↑(UniquePolytopes.Challenge.f03 P) =
                    -1375 ∧
                  ¬UniquePolytopes.Challenge.IsolatedOverC P
```

```text
'UniquePolytopes.Strength.small_example' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PL.U3.NmP`](VERIFY-DEFINITIONS.md#def-pl-u3-nmp), [`PL.U3.IsPab`](VERIFY-DEFINITIONS.md#def-pl-u3-ispab), [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.IsPyramid`](VERIFY.md#def-uniquepolytopes-challenge-ispyramid), [`UniquePolytopes.Challenge.f0`](VERIFY.md#def-uniquepolytopes-challenge-f0), [`UniquePolytopes.Challenge.f3`](VERIFY.md#def-uniquepolytopes-challenge-f3), [`UniquePolytopes.Challenge.f03`](VERIFY.md#def-uniquepolytopes-challenge-f03), [`UniquePolytopes.Challenge.IsolatedOverC`](VERIFY.md#def-uniquepolytopes-challenge-isolatedoverc).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME.
- The theorem says that a polytope `P(1,1)` exists and that each family of vertices made as in the paper (`IsPab 1 1 P`) has these properties. `f0`, `f3` and `f03` are the numbers of the vertices, of the facets and of the pairs of a facet and a vertex on it.
- The sentence after the proof, that the converse of Theorem 1.5 (b) is false, is this theorem with `-1375 ≤ 24`: `P(1,1)` satisfies (1.1), but it is not isolated over the complex numbers.

### 12.12, corollary

**Informal statement** (printed text):

> The polytope $P(173,212)$ has $256711$ vertices, and $4(f_0+f_3)-f_{03}=32$. It is projectively unique and not a pyramid, and it violates (1.1). Each other polytope $P(a,b)$ that violates (1.1) has more than $256711$ vertices.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Strength.least_example` (file `UniquePolytopes/Remarks/TwoExamples.lean`):

```lean
theorem UniquePolytopes.Strength.least_example :
  (∃ (P : PL.U3.NmP 173 212 → Fin 4 → ℝ), PL.U3.IsPab 173 212 P) ∧
    (∀ (P : PL.U3.NmP 173 212 → Fin 4 → ℝ),
        PL.U3.IsPab 173 212 P →
          UniquePolytopes.Challenge.IsPolytope P ∧
            UniquePolytopes.Challenge.ProjectivelyUnique P ∧
              ¬UniquePolytopes.Challenge.IsPyramid P ∧
                UniquePolytopes.Challenge.f0 P = 256711 ∧
                  4 * (↑(UniquePolytopes.Challenge.f0 P) + ↑(UniquePolytopes.Challenge.f3 P)) -
                      ↑(UniquePolytopes.Challenge.f03 P) =
                    32) ∧
      ∀ (a b : ℕ) (P : PL.U3.NmP a b → Fin 4 → ℝ),
        PL.U3.IsPab a b P →
          24 <
              4 * (↑(UniquePolytopes.Challenge.f0 P) + ↑(UniquePolytopes.Challenge.f3 P)) -
                ↑(UniquePolytopes.Challenge.f03 P) →
            256711 ≤ UniquePolytopes.Challenge.f0 P ∧ (UniquePolytopes.Challenge.f0 P = 256711 → a = 173 ∧ b = 212)
```

```text
'UniquePolytopes.Strength.least_example' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Remarks.least_count` (file `UniquePolytopes/Remarks/SmallestExample.lean`):

```lean
theorem UniquePolytopes.Remarks.least_count (a b : ℕ) (h : 9782 < (↑a - 84) * (↑b - 102)) :
  256711 ≤ 6 * a * b + 102 * a + 84 * b + 1201 ∧ (6 * a * b + 102 * a + 84 * b + 1201 = 256711 → a = 173 ∧ b = 212)
```

```text
'UniquePolytopes.Remarks.least_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `9782 < (↑a - 84) * (↑b - 102)` (named `h`)

**Lean theorem** `UniquePolytopes.Remarks.pair_qualifies` (file `UniquePolytopes/Remarks/PairQualifies.lean`):

```lean
theorem UniquePolytopes.Remarks.pair_qualifies :
  (173 - 84) * (212 - 102) = 89 * 110 ∧
    89 * 110 = 9790 ∧ 9782 < 9790 ∧ 9782 < (173 - 84) * (212 - 102) ∧ 24 < 173 * 212 - 102 * 173 - 84 * 212 - 1190
```

```text
'UniquePolytopes.Remarks.pair_qualifies' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Remarks.least_f0` (file `UniquePolytopes/Remarks/PairQualifies.lean`):

```lean
theorem UniquePolytopes.Remarks.least_f0 :
  IsLeast
      {N : ℕ |
        ∃ (a : ℕ) (b : ℕ) (P : PL.U3.NmP a b → Fin 4 → ℝ),
          9782 < (↑a - 84) * (↑b - 102) ∧ PL.U3.IsPab a b P ∧ PL.U1.f0 P = N}
      256711 ∧
    (∃ (P : PL.U3.NmP 173 212 → Fin 4 → ℝ), PL.U3.IsPab 173 212 P ∧ PL.U1.f0 P = 256711) ∧
      ∀ (a b : ℕ) (P : PL.U3.NmP a b → Fin 4 → ℝ),
        9782 < (↑a - 84) * (↑b - 102) → PL.U3.IsPab a b P → PL.U1.f0 P = 256711 → a = 173 ∧ b = 212
```

```text
'UniquePolytopes.Remarks.least_f0' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PL.U3.NmP`](VERIFY-DEFINITIONS.md#def-pl-u3-nmp), [`PL.U3.IsPab`](VERIFY-DEFINITIONS.md#def-pl-u3-ispab), [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.IsPyramid`](VERIFY.md#def-uniquepolytopes-challenge-ispyramid), [`UniquePolytopes.Challenge.f0`](VERIFY.md#def-uniquepolytopes-challenge-f0), [`UniquePolytopes.Challenge.f3`](VERIFY.md#def-uniquepolytopes-challenge-f3), [`UniquePolytopes.Challenge.f03`](VERIFY.md#def-uniquepolytopes-challenge-f03), [`PL.U1.f0`](VERIFY-DEFINITIONS.md#def-pl-u1-f0).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `least_example` SAME. "Violates (1.1)" is: `4(f_0+f_3) - f_03` is larger than 24. The last clause of the theorem says that such a `P(a,b)` has at least 256711 vertices, and exactly 256711 only for `(a,b) = (173,212)`; so each other one has more. The numbers `a` and `b` can also be 0.
- Reader, for the steps: each is WEAKER than the corollary. `least_count` is the last part of the printed proof, on the numbers only: with `u = a - 84` and `v = b - 102`, the inequality `uv ≥ 9783` gives at least 256711 vertices, and equality only for `(173,212)`. `pair_qualifies` has the numbers for `(173,212)`: `89 · 110 = 9790`. `least_f0` says that 256711 is the least value of `f_0` for these pairs.
- The proof of `least_count` is not the printed one: it goes through more values of `a`.

### text of Section 1: dimension at most three, and four is the smallest dimension with infinitely many types

**Informal statement** (printed text):

> In dimension at most $3$ there are only finitely many combinatorial types of projectively unique polytopes [Adiprasito and Ziegler, Section 1].
>
> [...]
>
> The main point of the theorem is the dimension: four is the smallest dimension with infinitely many types.

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): Adiprasito and Ziegler, Invent. Math. 199 (2015), Section 1, is the named hypothesis AdiprasitoZiegler_Section_1.

**Lean theorem** `UniquePolytopes.Text.low_dimension` (file `UniquePolytopes/Remarks/SmallestDimension.lean`):

```lean
theorem UniquePolytopes.Text.low_dimension (AZ : UniquePolytopes.Text.AdiprasitoZiegler_Section_1) {d : ℕ} (hd : d ≤ 3) :
  ¬UniquePolytopes.Text.InfinitelyManyUnique d
```

```text
'UniquePolytopes.Text.low_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `AZ : UniquePolytopes.Text.AdiprasitoZiegler_Section_1`. Source: K. Adiprasito and G. Ziegler, Invent. Math. 199 (2015), Section 1.
- Conditions of the statement itself:
  - `d ≤ 3` (named `hd`)

**Lean theorem** `UniquePolytopes.Text.four_smallest` (file `UniquePolytopes/Remarks/SmallestDimension.lean`):

```lean
theorem UniquePolytopes.Text.four_smallest (AZ : UniquePolytopes.Text.AdiprasitoZiegler_Section_1) :
  IsLeast {d : ℕ | UniquePolytopes.Text.InfinitelyManyUnique d} 4
```

```text
'UniquePolytopes.Text.four_smallest' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `AZ : UniquePolytopes.Text.AdiprasitoZiegler_Section_1`. Source: K. Adiprasito and G. Ziegler, Invent. Math. 199 (2015), Section 1.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.Text.AdiprasitoZiegler_Section_1`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-adiprasitoziegler-section-1), [`UniquePolytopes.Text.InfinitelyManyUnique`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-infinitelymanyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `low_dimension` SAME, from the published classification that is its hypothesis. `four_smallest` SAME, from the same hypothesis.
- The hypothesis `AdiprasitoZiegler_Section_1` is the classification that the cited section states. The part of `four_smallest` that dimension 4 has infinitely many types is Theorem 1.1 and uses no hypothesis.

### text of Section 1, after Theorem 1.1: the list of eleven types

**Informal statement** (printed text):

> In particular, the list of Shephard is not complete, since each of its eleven types has at most nine vertices [Adiprasito and Ziegler, Table A.1].

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.no_finite_list` (file `UniquePolytopes/Remarks/Introduction.lean`):

```lean
theorem UniquePolytopes.Text.no_finite_list {k : ℕ} (V : Fin k → Type) (w : (j : Fin k) → V j → Fin 4 → ℝ) :
  ∃ (N : ℕ) (v : Fin N → Fin 4 → ℝ),
    PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ ∀ (j : Fin k), ¬PU6.CombEquiv v (w j)
```

```text
'UniquePolytopes.Text.no_finite_list' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PU6.CombEquiv`](VERIFY-DEFINITIONS.md#def-pu6-combequiv).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `no_finite_list` STRONGER. Compared with "the list of Shephard is not complete": no finite list is complete. The printed reason, at most nine vertices, is a fact of the cited table and is not stated.
- Reader: STRONGER. No finite list of any length is complete.
- The printed reason, that the eleven types have at most nine vertices, is a fact of the cited table. It is not stated in Lean, and the theorem does not use it.

### text of Sections 1 and 7: large d from published results

**Informal statement** (printed text):

> For $d\ge76$ the statement on the numbers of vertices in Theorem 1.1 also follows from results of Adiprasito and Ziegler and of McMullen, and we claim no novelty there.

> We call $N-d-1$ the excess of a $d$-polytope with $N$ vertices. The $69$-dimensional polytopes in [AZ, Theorem II] have the excesses $83,95,107,\dots$, an arithmetic progression with difference $12$. The other facts that we need are in [McM, Sections 3, 5 and 6].
>
> To fill the gaps in the progression, we first need small polytopes with all excesses below its difference. A simplex has excess $0$. The product of two simplices of dimensions $a,b\ge1$ is projectively unique, and it has dimension $a+b$ and excess $ab$. For $a,b\ge2$ there is also a projectively unique $(a+b)$-polytope with excess $ab-1$. So each excess from $0$ to $11$ occurs in a dimension at most $7$.
>
> Pyramids and vertex sums of projectively unique polytopes are projectively unique. A pyramid has the same excess as its base, and in a vertex sum both the dimensions and the excesses add. So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess $\ge83$ in a dimension at most $69+7=76$, and pyramids give it in each dimension $d\ge76$. Theorem 1.1 needs only the excesses $\ge100$. This argument does not give rational coordinates. Remark 1.3 (a) follows for $d\ge76$ in a similar way, with vertex sums of the small polytopes for the smaller excesses; see [CU, Section 7].

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): Three published theorems are named hypotheses: AdiprasitoZiegler_Theorem_II (Invent. Math. 199 (2015), Theorem II); McMullen_Theorem_5_2 and McMullen_Section_6 (Discrete Math. 14 (1976), Theorem 5.2 and Section 6).

**Lean theorem** `UniquePolytopes.Text.large_dimension` (file `UniquePolytopes/Remarks/LargeDimension.lean`):

```lean
theorem UniquePolytopes.Text.large_dimension (AZ : UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II)
  (M5 : UniquePolytopes.Text.McMullen_Theorem_5_2) (M6 : UniquePolytopes.Text.McMullen_Section_6) (d : ℕ)
  (hd : 76 ≤ d) :
  (∀ (N : ℕ), 384 + (d - 4) ≤ N → ∃ (v : Fin N → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v) ∧
    ∀ (N : ℕ), d + 17 ≤ N → ∃ (v : Fin N → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

```text
'UniquePolytopes.Text.large_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `AZ : UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II`. Source: K. Adiprasito and G. Ziegler, Invent. Math. 199 (2015), Theorem II.
- **Published theorem, assumed and not proved here:** `M5 : UniquePolytopes.Text.McMullen_Theorem_5_2`. Source: P. McMullen, Discrete Math. 14 (1976), Theorem 5.2.
- **Published theorem, assumed and not proved here:** `M6 : UniquePolytopes.Text.McMullen_Section_6`. Source: P. McMullen, Discrete Math. 14 (1976), Section 6.
- Conditions of the statement itself:
  - `76 ≤ d` (named `hd`)

**Lean theorem** `UniquePolytopes.Text.every_number_of_published` (file `UniquePolytopes/Remarks/LargeDimension.lean`):

```lean
theorem UniquePolytopes.Text.every_number_of_published (AZ : UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II)
  (M5 : UniquePolytopes.Text.McMullen_Theorem_5_2) (M6 : UniquePolytopes.Text.McMullen_Section_6) (d : ℕ)
  (hd : 76 ≤ d) (N : ℕ) (hN : d + 17 ≤ N) : ∃ (v : Fin N → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

```text
'UniquePolytopes.Text.every_number_of_published' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `AZ : UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II`. Source: K. Adiprasito and G. Ziegler, Invent. Math. 199 (2015), Theorem II.
- **Published theorem, assumed and not proved here:** `M5 : UniquePolytopes.Text.McMullen_Theorem_5_2`. Source: P. McMullen, Discrete Math. 14 (1976), Theorem 5.2.
- **Published theorem, assumed and not proved here:** `M6 : UniquePolytopes.Text.McMullen_Section_6`. Source: P. McMullen, Discrete Math. 14 (1976), Section 6.
- Conditions of the statement itself:
  - `76 ≤ d` (named `hd`)
  - `d + 17 ≤ N` (named `hN`)

**Definitions of the project:** [`UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-adiprasitoziegler-theorem-ii), [`UniquePolytopes.Text.McMullen_Theorem_5_2`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-mcmullen-theorem-5-2), [`UniquePolytopes.Text.McMullen_Section_6`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-mcmullen-section-6), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `large_dimension` SAME, from the three published theorems that are its hypotheses. The readers saw earlier wordings of this remark; its two conclusions on the numbers of vertices are the same in the final print. `every_number_of_published` is the second half of `large_dimension`.
- [AZ] is Adiprasito and Ziegler, Invent. Math. 199 (2015); [McM] is McMullen, Discrete Math. 14 (1976); [CU] is the paper that the remark names for its parts (a) and (b).
- The three definitions are the named hypotheses. `AdiprasitoZiegler_Theorem_II` was compared with the text of the preprint arXiv:1212.5812. `McMullen_Theorem_5_2` and `McMullen_Section_6` were compared with the printed article, pages 355 to 357.
- Theorem 1.1 is proved in this folder for all `d ≥ 4` without these hypotheses.
- The excess of a `d`-polytope with `N` vertices is `N - d - 1`. So the excesses $\ge83$ are the numbers `N ≥ d + 84`, and `every_excess` is the sentence on them. `Occurs d e` says that there is a projectively unique `d`-polytope with the excess `e`. The steps: `Occurs.product` (the product of two simplices; for `b = 0` the simplex with the excess 0), `Occurs.pyramid` (a pyramid keeps the excess), `Occurs.sum` (in a vertex sum the dimensions and the excesses add; from `McMullen_Theorem_5_2`) and `small` (each excess up to 12 occurs in dimension 7; from `McMullen_Section_6`). The polytopes with the excess `ab - 1` are the hypothesis `McMullen_Section_6`.
- Reader: `Occurs.product` WEAKER: missing is that the polytope is the product of two simplices. `Occurs.pyramid` WEAKER: missing is that the pyramid over the given polytope is projectively unique. `Occurs.sum` WEAKER: missing is that the vertex sum is projectively unique; that is the hypothesis `McMullen_Theorem_5_2`. `small` STRONGER: each excess from 0 to 12, in dimension exactly 7. The theorems of `Remarks/Constructions.lean` have the missing words.
- Statement reader: `product_two_simplices` STRONGER: all `a, b ≥ 0`, with coordinates and without a cited theorem; `b = 0` is the sentence on a simplex. `pyramid_excess` SAME, without a cited theorem. `vertex_sum_excess` SAME, from `McMullen_Theorem_5_2`; it asks `d, d' ≥ 1`, and the print names no bound. `excess_69` SAME, from `AdiprasitoZiegler_Theorem_II`; for each `j` such a polytope exists. `every_excess` SAME, from the three published theorems.
- `gaps_filled_unique` is the step "So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess $\ge83$ in a dimension at most $69+7=76$": the two summands and the vertex sum are projectively unique polytopes. A separate reader compared it with an earlier wording of this step ("We fill the gaps in this progression by vertex sums with small polytopes") and found them the same. An earlier form, `gaps_filled` in the same file, was read as WEAKER: missing is that the two summands are projectively unique polytopes.

### text of Sections 1 and 7: large d, the step on the small excesses

**Informal statement** (printed text):

> For $d\ge76$ the statement on the numbers of vertices in Theorem 1.1 also follows from results of Adiprasito and Ziegler and of McMullen, and we claim no novelty there.

> We call $N-d-1$ the excess of a $d$-polytope with $N$ vertices. The $69$-dimensional polytopes in [AZ, Theorem II] have the excesses $83,95,107,\dots$, an arithmetic progression with difference $12$. The other facts that we need are in [McM, Sections 3, 5 and 6].
>
> To fill the gaps in the progression, we first need small polytopes with all excesses below its difference. A simplex has excess $0$. The product of two simplices of dimensions $a,b\ge1$ is projectively unique, and it has dimension $a+b$ and excess $ab$. For $a,b\ge2$ there is also a projectively unique $(a+b)$-polytope with excess $ab-1$. So each excess from $0$ to $11$ occurs in a dimension at most $7$.
>
> Pyramids and vertex sums of projectively unique polytopes are projectively unique. A pyramid has the same excess as its base, and in a vertex sum both the dimensions and the excesses add. So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess $\ge83$ in a dimension at most $69+7=76$, and pyramids give it in each dimension $d\ge76$. Theorem 1.1 needs only the excesses $\ge100$. This argument does not give rational coordinates. Remark 1.3 (a) follows for $d\ge76$ in a similar way, with vertex sums of the small polytopes for the smaller excesses; see [CU, Section 7].

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): McMullen_Section_6 (Discrete Math. 14 (1976), Section 6) is a named hypothesis.

**Lean theorem** `UniquePolytopes.Text.small` (file `UniquePolytopes/Remarks/LargeDimension.lean`):

```lean
theorem UniquePolytopes.Text.small (M6 : UniquePolytopes.Text.McMullen_Section_6) {e : ℕ} (he : e ≤ 12) :
  UniquePolytopes.Text.Occurs 7 e
```

```text
'UniquePolytopes.Text.small' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `M6 : UniquePolytopes.Text.McMullen_Section_6`. Source: P. McMullen, Discrete Math. 14 (1976), Section 6.
- Conditions of the statement itself:
  - `e ≤ 12` (named `he`)

**Definitions of the project:** [`UniquePolytopes.Text.McMullen_Section_6`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-mcmullen-section-6), [`UniquePolytopes.Text.Occurs`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-occurs).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `large_dimension` SAME, from the three published theorems that are its hypotheses. The readers saw earlier wordings of this remark; its two conclusions on the numbers of vertices are the same in the final print. `every_number_of_published` is the second half of `large_dimension`.
- [AZ] is Adiprasito and Ziegler, Invent. Math. 199 (2015); [McM] is McMullen, Discrete Math. 14 (1976); [CU] is the paper that the remark names for its parts (a) and (b).
- The three definitions are the named hypotheses. `AdiprasitoZiegler_Theorem_II` was compared with the text of the preprint arXiv:1212.5812. `McMullen_Theorem_5_2` and `McMullen_Section_6` were compared with the printed article, pages 355 to 357.
- Theorem 1.1 is proved in this folder for all `d ≥ 4` without these hypotheses.
- The excess of a `d`-polytope with `N` vertices is `N - d - 1`. So the excesses $\ge83$ are the numbers `N ≥ d + 84`, and `every_excess` is the sentence on them. `Occurs d e` says that there is a projectively unique `d`-polytope with the excess `e`. The steps: `Occurs.product` (the product of two simplices; for `b = 0` the simplex with the excess 0), `Occurs.pyramid` (a pyramid keeps the excess), `Occurs.sum` (in a vertex sum the dimensions and the excesses add; from `McMullen_Theorem_5_2`) and `small` (each excess up to 12 occurs in dimension 7; from `McMullen_Section_6`). The polytopes with the excess `ab - 1` are the hypothesis `McMullen_Section_6`.
- Reader: `Occurs.product` WEAKER: missing is that the polytope is the product of two simplices. `Occurs.pyramid` WEAKER: missing is that the pyramid over the given polytope is projectively unique. `Occurs.sum` WEAKER: missing is that the vertex sum is projectively unique; that is the hypothesis `McMullen_Theorem_5_2`. `small` STRONGER: each excess from 0 to 12, in dimension exactly 7. The theorems of `Remarks/Constructions.lean` have the missing words.
- Statement reader: `product_two_simplices` STRONGER: all `a, b ≥ 0`, with coordinates and without a cited theorem; `b = 0` is the sentence on a simplex. `pyramid_excess` SAME, without a cited theorem. `vertex_sum_excess` SAME, from `McMullen_Theorem_5_2`; it asks `d, d' ≥ 1`, and the print names no bound. `excess_69` SAME, from `AdiprasitoZiegler_Theorem_II`; for each `j` such a polytope exists. `every_excess` SAME, from the three published theorems.
- `gaps_filled_unique` is the step "So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess $\ge83$ in a dimension at most $69+7=76$": the two summands and the vertex sum are projectively unique polytopes. A separate reader compared it with an earlier wording of this step ("We fill the gaps in this progression by vertex sums with small polytopes") and found them the same. An earlier form, `gaps_filled` in the same file, was read as WEAKER: missing is that the two summands are projectively unique polytopes.

### text of Sections 1 and 7: large d, the steps on products of two simplices, pyramids and vertex sums

**Informal statement** (printed text):

> For $d\ge76$ the statement on the numbers of vertices in Theorem 1.1 also follows from results of Adiprasito and Ziegler and of McMullen, and we claim no novelty there.

> We call $N-d-1$ the excess of a $d$-polytope with $N$ vertices. The $69$-dimensional polytopes in [AZ, Theorem II] have the excesses $83,95,107,\dots$, an arithmetic progression with difference $12$. The other facts that we need are in [McM, Sections 3, 5 and 6].
>
> To fill the gaps in the progression, we first need small polytopes with all excesses below its difference. A simplex has excess $0$. The product of two simplices of dimensions $a,b\ge1$ is projectively unique, and it has dimension $a+b$ and excess $ab$. For $a,b\ge2$ there is also a projectively unique $(a+b)$-polytope with excess $ab-1$. So each excess from $0$ to $11$ occurs in a dimension at most $7$.
>
> Pyramids and vertex sums of projectively unique polytopes are projectively unique. A pyramid has the same excess as its base, and in a vertex sum both the dimensions and the excesses add. So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess $\ge83$ in a dimension at most $69+7=76$, and pyramids give it in each dimension $d\ge76$. Theorem 1.1 needs only the excesses $\ge100$. This argument does not give rational coordinates. Remark 1.3 (a) follows for $d\ge76$ in a similar way, with vertex sums of the small polytopes for the smaller excesses; see [CU, Section 7].

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): McMullen_Theorem_5_2 (Discrete Math. 14 (1976), Theorem 5.2) is a named hypothesis.

**Lean theorem** `UniquePolytopes.Text.Occurs.pyramid` (file `UniquePolytopes/Remarks/LargeDimension.lean`):

```lean
theorem UniquePolytopes.Text.Occurs.pyramid {d e : ℕ} (h : UniquePolytopes.Text.Occurs d e) :
  UniquePolytopes.Text.Occurs (d + 1) e
```

```text
'UniquePolytopes.Text.Occurs.pyramid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `UniquePolytopes.Text.Occurs d e` (named `h`)

**Lean theorem** `UniquePolytopes.Text.Occurs.product` (file `UniquePolytopes/Remarks/LargeDimension.lean`):

```lean
theorem UniquePolytopes.Text.Occurs.product (a b : ℕ) : UniquePolytopes.Text.Occurs (a + b) (a * b)
```

```text
'UniquePolytopes.Text.Occurs.product' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Text.Occurs.sum` (file `UniquePolytopes/Remarks/LargeDimension.lean`):

```lean
theorem UniquePolytopes.Text.Occurs.sum (M : UniquePolytopes.Text.McMullen_Theorem_5_2) {d e d' e' : ℕ} (hd : 1 ≤ d)
  (hd' : 1 ≤ d') (h : UniquePolytopes.Text.Occurs d e) (h' : UniquePolytopes.Text.Occurs d' e') :
  UniquePolytopes.Text.Occurs (d + d') (e + e')
```

```text
'UniquePolytopes.Text.Occurs.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `M : UniquePolytopes.Text.McMullen_Theorem_5_2`. Source: P. McMullen, Discrete Math. 14 (1976), Theorem 5.2.
- Conditions of the statement itself:
  - `1 ≤ d` (named `hd`)
  - `1 ≤ d'` (named `hd'`)
  - `UniquePolytopes.Text.Occurs d e` (named `h`)
  - `UniquePolytopes.Text.Occurs d' e'` (named `h'`)

**Lean theorem** `UniquePolytopes.RemarkForms.product_two_simplices` (file `UniquePolytopes/Remarks/Constructions.lean`):

```lean
theorem UniquePolytopes.RemarkForms.product_two_simplices (a b : ℕ) :
  PU6.IsPolytope (UniquePolytopes.RemarkForms.simplexProduct a b) ∧
    PU6.ProjectivelyUnique (UniquePolytopes.RemarkForms.simplexProduct a b) ∧
      Fintype.card (Option (Fin a) × Option (Fin b)) = a + b + 1 + a * b
```

```text
'UniquePolytopes.RemarkForms.product_two_simplices' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.RemarkForms.pyramid_excess` (file `UniquePolytopes/Remarks/Constructions.lean`):

```lean
theorem UniquePolytopes.RemarkForms.pyramid_excess {V : Type} [Fintype V] {d e : ℕ} {v : V → Fin d → ℝ}
  (hv : PU6.IsPolytope v) (hu : PU6.ProjectivelyUnique v) (hc : Fintype.card V = d + 1 + e)
  {z : Option V → Fin (d + 1) → ℝ} (h : PL.U1.IsPyramidOver v z) :
  PU6.IsPolytope z ∧ PU6.ProjectivelyUnique z ∧ Fintype.card (Option V) = d + 1 + 1 + e
```

```text
'UniquePolytopes.RemarkForms.pyramid_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hu`)
  - `Fintype.card V = d + 1 + e` (named `hc`)
  - `PL.U1.IsPyramidOver v z` (named `h`)

**Lean theorem** `UniquePolytopes.RemarkForms.vertex_sum_excess` (file `UniquePolytopes/Remarks/Constructions.lean`):

```lean
theorem UniquePolytopes.RemarkForms.vertex_sum_excess (M : UniquePolytopes.Text.McMullen_Theorem_5_2) {ι κ : Type} [Fintype ι]
  [Fintype κ] [DecidableEq κ] {d d' e e' : ℕ} (hd : 1 ≤ d) (hd' : 1 ≤ d') {v : ι → Fin d → ℝ} {w : κ → Fin d' → ℝ}
  (hv : PU6.IsPolytope v) (hu : PU6.ProjectivelyUnique v) (hw : PU6.IsPolytope w) (hw' : PU6.ProjectivelyUnique w)
  (cv : Fintype.card ι = d + 1 + e) (cw : Fintype.card κ = d' + 1 + e') (a : ι) (b : κ)
  (u : ι ⊕ { j : κ // j ≠ b } → Fin (d + d') → ℝ) (h : UniquePolytopes.Text.IsVertexSum v a w b u) :
  PU6.IsPolytope u ∧ PU6.ProjectivelyUnique u ∧ Fintype.card (ι ⊕ { j : κ // j ≠ b }) = d + d' + 1 + (e + e')
```

```text
'UniquePolytopes.RemarkForms.vertex_sum_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `M : UniquePolytopes.Text.McMullen_Theorem_5_2`. Source: P. McMullen, Discrete Math. 14 (1976), Theorem 5.2.
- Conditions of the statement itself:
  - `1 ≤ d` (named `hd`)
  - `1 ≤ d'` (named `hd'`)
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hu`)
  - `PU6.IsPolytope w` (named `hw`)
  - `PU6.ProjectivelyUnique w` (named `hw'`)
  - `Fintype.card ι = d + 1 + e` (named `cv`)
  - `Fintype.card κ = d' + 1 + e'` (named `cw`)
  - `UniquePolytopes.Text.IsVertexSum v a w b u` (named `h`)

**Definitions of the project:** [`UniquePolytopes.Text.Occurs`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-occurs), [`UniquePolytopes.Text.McMullen_Theorem_5_2`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-mcmullen-theorem-5-2), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`UniquePolytopes.RemarkForms.simplexProduct`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-remarkforms-simplexproduct), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PL.U1.IsPyramidOver`](VERIFY-DEFINITIONS.md#def-pl-u1-ispyramidover), [`UniquePolytopes.Text.IsVertexSum`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-isvertexsum).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `large_dimension` SAME, from the three published theorems that are its hypotheses. The readers saw earlier wordings of this remark; its two conclusions on the numbers of vertices are the same in the final print. `every_number_of_published` is the second half of `large_dimension`.
- [AZ] is Adiprasito and Ziegler, Invent. Math. 199 (2015); [McM] is McMullen, Discrete Math. 14 (1976); [CU] is the paper that the remark names for its parts (a) and (b).
- The three definitions are the named hypotheses. `AdiprasitoZiegler_Theorem_II` was compared with the text of the preprint arXiv:1212.5812. `McMullen_Theorem_5_2` and `McMullen_Section_6` were compared with the printed article, pages 355 to 357.
- Theorem 1.1 is proved in this folder for all `d ≥ 4` without these hypotheses.
- The excess of a `d`-polytope with `N` vertices is `N - d - 1`. So the excesses $\ge83$ are the numbers `N ≥ d + 84`, and `every_excess` is the sentence on them. `Occurs d e` says that there is a projectively unique `d`-polytope with the excess `e`. The steps: `Occurs.product` (the product of two simplices; for `b = 0` the simplex with the excess 0), `Occurs.pyramid` (a pyramid keeps the excess), `Occurs.sum` (in a vertex sum the dimensions and the excesses add; from `McMullen_Theorem_5_2`) and `small` (each excess up to 12 occurs in dimension 7; from `McMullen_Section_6`). The polytopes with the excess `ab - 1` are the hypothesis `McMullen_Section_6`.
- Reader: `Occurs.product` WEAKER: missing is that the polytope is the product of two simplices. `Occurs.pyramid` WEAKER: missing is that the pyramid over the given polytope is projectively unique. `Occurs.sum` WEAKER: missing is that the vertex sum is projectively unique; that is the hypothesis `McMullen_Theorem_5_2`. `small` STRONGER: each excess from 0 to 12, in dimension exactly 7. The theorems of `Remarks/Constructions.lean` have the missing words.
- Statement reader: `product_two_simplices` STRONGER: all `a, b ≥ 0`, with coordinates and without a cited theorem; `b = 0` is the sentence on a simplex. `pyramid_excess` SAME, without a cited theorem. `vertex_sum_excess` SAME, from `McMullen_Theorem_5_2`; it asks `d, d' ≥ 1`, and the print names no bound. `excess_69` SAME, from `AdiprasitoZiegler_Theorem_II`; for each `j` such a polytope exists. `every_excess` SAME, from the three published theorems.
- `gaps_filled_unique` is the step "So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess $\ge83$ in a dimension at most $69+7=76$": the two summands and the vertex sum are projectively unique polytopes. A separate reader compared it with an earlier wording of this step ("We fill the gaps in this progression by vertex sums with small polytopes") and found them the same. An earlier form, `gaps_filled` in the same file, was read as WEAKER: missing is that the two summands are projectively unique polytopes.

### text of Sections 1 and 7: large d, the excesses 83, 95, 107, ... of the 69-dimensional polytopes

**Informal statement** (printed text):

> For $d\ge76$ the statement on the numbers of vertices in Theorem 1.1 also follows from results of Adiprasito and Ziegler and of McMullen, and we claim no novelty there.

> We call $N-d-1$ the excess of a $d$-polytope with $N$ vertices. The $69$-dimensional polytopes in [AZ, Theorem II] have the excesses $83,95,107,\dots$, an arithmetic progression with difference $12$. The other facts that we need are in [McM, Sections 3, 5 and 6].
>
> To fill the gaps in the progression, we first need small polytopes with all excesses below its difference. A simplex has excess $0$. The product of two simplices of dimensions $a,b\ge1$ is projectively unique, and it has dimension $a+b$ and excess $ab$. For $a,b\ge2$ there is also a projectively unique $(a+b)$-polytope with excess $ab-1$. So each excess from $0$ to $11$ occurs in a dimension at most $7$.
>
> Pyramids and vertex sums of projectively unique polytopes are projectively unique. A pyramid has the same excess as its base, and in a vertex sum both the dimensions and the excesses add. So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess $\ge83$ in a dimension at most $69+7=76$, and pyramids give it in each dimension $d\ge76$. Theorem 1.1 needs only the excesses $\ge100$. This argument does not give rational coordinates. Remark 1.3 (a) follows for $d\ge76$ in a similar way, with vertex sums of the small polytopes for the smaller excesses; see [CU, Section 7].

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): AdiprasitoZiegler_Theorem_II (Invent. Math. 199 (2015), Theorem II) is a named hypothesis.

**Lean theorem** `UniquePolytopes.RemarkForms.excess_69` (file `UniquePolytopes/Remarks/Constructions.lean`):

```lean
theorem UniquePolytopes.RemarkForms.excess_69 (AZ : UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II) (j : ℕ) :
  UniquePolytopes.Text.Occurs 69 (83 + 12 * j)
```

```text
'UniquePolytopes.RemarkForms.excess_69' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `AZ : UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II`. Source: K. Adiprasito and G. Ziegler, Invent. Math. 199 (2015), Theorem II.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-adiprasitoziegler-theorem-ii), [`UniquePolytopes.Text.Occurs`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-occurs).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `large_dimension` SAME, from the three published theorems that are its hypotheses. The readers saw earlier wordings of this remark; its two conclusions on the numbers of vertices are the same in the final print. `every_number_of_published` is the second half of `large_dimension`.
- [AZ] is Adiprasito and Ziegler, Invent. Math. 199 (2015); [McM] is McMullen, Discrete Math. 14 (1976); [CU] is the paper that the remark names for its parts (a) and (b).
- The three definitions are the named hypotheses. `AdiprasitoZiegler_Theorem_II` was compared with the text of the preprint arXiv:1212.5812. `McMullen_Theorem_5_2` and `McMullen_Section_6` were compared with the printed article, pages 355 to 357.
- Theorem 1.1 is proved in this folder for all `d ≥ 4` without these hypotheses.
- The excess of a `d`-polytope with `N` vertices is `N - d - 1`. So the excesses $\ge83$ are the numbers `N ≥ d + 84`, and `every_excess` is the sentence on them. `Occurs d e` says that there is a projectively unique `d`-polytope with the excess `e`. The steps: `Occurs.product` (the product of two simplices; for `b = 0` the simplex with the excess 0), `Occurs.pyramid` (a pyramid keeps the excess), `Occurs.sum` (in a vertex sum the dimensions and the excesses add; from `McMullen_Theorem_5_2`) and `small` (each excess up to 12 occurs in dimension 7; from `McMullen_Section_6`). The polytopes with the excess `ab - 1` are the hypothesis `McMullen_Section_6`.
- Reader: `Occurs.product` WEAKER: missing is that the polytope is the product of two simplices. `Occurs.pyramid` WEAKER: missing is that the pyramid over the given polytope is projectively unique. `Occurs.sum` WEAKER: missing is that the vertex sum is projectively unique; that is the hypothesis `McMullen_Theorem_5_2`. `small` STRONGER: each excess from 0 to 12, in dimension exactly 7. The theorems of `Remarks/Constructions.lean` have the missing words.
- Statement reader: `product_two_simplices` STRONGER: all `a, b ≥ 0`, with coordinates and without a cited theorem; `b = 0` is the sentence on a simplex. `pyramid_excess` SAME, without a cited theorem. `vertex_sum_excess` SAME, from `McMullen_Theorem_5_2`; it asks `d, d' ≥ 1`, and the print names no bound. `excess_69` SAME, from `AdiprasitoZiegler_Theorem_II`; for each `j` such a polytope exists. `every_excess` SAME, from the three published theorems.
- `gaps_filled_unique` is the step "So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess $\ge83$ in a dimension at most $69+7=76$": the two summands and the vertex sum are projectively unique polytopes. A separate reader compared it with an earlier wording of this step ("We fill the gaps in this progression by vertex sums with small polytopes") and found them the same. An earlier form, `gaps_filled` in the same file, was read as WEAKER: missing is that the two summands are projectively unique polytopes.

### text of Sections 1 and 7: large d, the gaps in the progression are filled by vertex sums with small polytopes

**Informal statement** (printed text):

> For $d\ge76$ the statement on the numbers of vertices in Theorem 1.1 also follows from results of Adiprasito and Ziegler and of McMullen, and we claim no novelty there.

> We call $N-d-1$ the excess of a $d$-polytope with $N$ vertices. The $69$-dimensional polytopes in [AZ, Theorem II] have the excesses $83,95,107,\dots$, an arithmetic progression with difference $12$. The other facts that we need are in [McM, Sections 3, 5 and 6].
>
> To fill the gaps in the progression, we first need small polytopes with all excesses below its difference. A simplex has excess $0$. The product of two simplices of dimensions $a,b\ge1$ is projectively unique, and it has dimension $a+b$ and excess $ab$. For $a,b\ge2$ there is also a projectively unique $(a+b)$-polytope with excess $ab-1$. So each excess from $0$ to $11$ occurs in a dimension at most $7$.
>
> Pyramids and vertex sums of projectively unique polytopes are projectively unique. A pyramid has the same excess as its base, and in a vertex sum both the dimensions and the excesses add. So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess $\ge83$ in a dimension at most $69+7=76$, and pyramids give it in each dimension $d\ge76$. Theorem 1.1 needs only the excesses $\ge100$. This argument does not give rational coordinates. Remark 1.3 (a) follows for $d\ge76$ in a similar way, with vertex sums of the small polytopes for the smaller excesses; see [CU, Section 7].

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): Three published theorems are named hypotheses: AdiprasitoZiegler_Theorem_II (Invent. Math. 199 (2015), Theorem II); McMullen_Theorem_5_2 and McMullen_Section_6 (Discrete Math. 14 (1976), Theorem 5.2 and Section 6).

**Lean theorem** `UniquePolytopes.RemarkForms.gaps_filled_unique` (file `UniquePolytopes/Remarks/Constructions.lean`):

```lean
theorem UniquePolytopes.RemarkForms.gaps_filled_unique (AZ : UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II)
  (M5 : UniquePolytopes.Text.McMullen_Theorem_5_2) (M6 : UniquePolytopes.Text.McMullen_Section_6) (j r : ℕ)
  (hr : r ≤ 11) :
  ∃ (v : Fin (69 + 1 + (83 + 12 * j)) → Fin 69 → ℝ) (w : Fin (7 + 1 + r) → Fin 7 → ℝ) (a :
    Fin (69 + 1 + (83 + 12 * j))) (b : Fin (7 + 1 + r)) (u :
    Fin (69 + 1 + (83 + 12 * j)) ⊕ { i : Fin (7 + 1 + r) // i ≠ b } → Fin (69 + 7) → ℝ),
    PU6.IsPolytope v ∧
      PU6.ProjectivelyUnique v ∧
        PU6.IsPolytope w ∧
          PU6.ProjectivelyUnique w ∧
            UniquePolytopes.Text.IsVertexSum v a w b u ∧
              PU6.IsPolytope u ∧
                PU6.ProjectivelyUnique u ∧
                  Fintype.card (Fin (69 + 1 + (83 + 12 * j)) ⊕ { i : Fin (7 + 1 + r) // i ≠ b }) =
                    76 + 1 + (83 + 12 * j + r)
```

```text
'UniquePolytopes.RemarkForms.gaps_filled_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `AZ : UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II`. Source: K. Adiprasito and G. Ziegler, Invent. Math. 199 (2015), Theorem II.
- **Published theorem, assumed and not proved here:** `M5 : UniquePolytopes.Text.McMullen_Theorem_5_2`. Source: P. McMullen, Discrete Math. 14 (1976), Theorem 5.2.
- **Published theorem, assumed and not proved here:** `M6 : UniquePolytopes.Text.McMullen_Section_6`. Source: P. McMullen, Discrete Math. 14 (1976), Section 6.
- Conditions of the statement itself:
  - `r ≤ 11` (named `hr`)

**Definitions of the project:** [`UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-adiprasitoziegler-theorem-ii), [`UniquePolytopes.Text.McMullen_Theorem_5_2`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-mcmullen-theorem-5-2), [`UniquePolytopes.Text.McMullen_Section_6`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-mcmullen-section-6), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`UniquePolytopes.Text.IsVertexSum`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-isvertexsum).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `large_dimension` SAME, from the three published theorems that are its hypotheses. The readers saw earlier wordings of this remark; its two conclusions on the numbers of vertices are the same in the final print. `every_number_of_published` is the second half of `large_dimension`.
- [AZ] is Adiprasito and Ziegler, Invent. Math. 199 (2015); [McM] is McMullen, Discrete Math. 14 (1976); [CU] is the paper that the remark names for its parts (a) and (b).
- The three definitions are the named hypotheses. `AdiprasitoZiegler_Theorem_II` was compared with the text of the preprint arXiv:1212.5812. `McMullen_Theorem_5_2` and `McMullen_Section_6` were compared with the printed article, pages 355 to 357.
- Theorem 1.1 is proved in this folder for all `d ≥ 4` without these hypotheses.
- The excess of a `d`-polytope with `N` vertices is `N - d - 1`. So the excesses $\ge83$ are the numbers `N ≥ d + 84`, and `every_excess` is the sentence on them. `Occurs d e` says that there is a projectively unique `d`-polytope with the excess `e`. The steps: `Occurs.product` (the product of two simplices; for `b = 0` the simplex with the excess 0), `Occurs.pyramid` (a pyramid keeps the excess), `Occurs.sum` (in a vertex sum the dimensions and the excesses add; from `McMullen_Theorem_5_2`) and `small` (each excess up to 12 occurs in dimension 7; from `McMullen_Section_6`). The polytopes with the excess `ab - 1` are the hypothesis `McMullen_Section_6`.
- Reader: `Occurs.product` WEAKER: missing is that the polytope is the product of two simplices. `Occurs.pyramid` WEAKER: missing is that the pyramid over the given polytope is projectively unique. `Occurs.sum` WEAKER: missing is that the vertex sum is projectively unique; that is the hypothesis `McMullen_Theorem_5_2`. `small` STRONGER: each excess from 0 to 12, in dimension exactly 7. The theorems of `Remarks/Constructions.lean` have the missing words.
- Statement reader: `product_two_simplices` STRONGER: all `a, b ≥ 0`, with coordinates and without a cited theorem; `b = 0` is the sentence on a simplex. `pyramid_excess` SAME, without a cited theorem. `vertex_sum_excess` SAME, from `McMullen_Theorem_5_2`; it asks `d, d' ≥ 1`, and the print names no bound. `excess_69` SAME, from `AdiprasitoZiegler_Theorem_II`; for each `j` such a polytope exists. `every_excess` SAME, from the three published theorems.
- `gaps_filled_unique` is the step "So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess $\ge83$ in a dimension at most $69+7=76$": the two summands and the vertex sum are projectively unique polytopes. A separate reader compared it with an earlier wording of this step ("We fill the gaps in this progression by vertex sums with small polytopes") and found them the same. An earlier form, `gaps_filled` in the same file, was read as WEAKER: missing is that the two summands are projectively unique polytopes.

### text of Sections 1 and 7: large d, each excess from 83 on in each dimension from 76 on

**Informal statement** (printed text):

> For $d\ge76$ the statement on the numbers of vertices in Theorem 1.1 also follows from results of Adiprasito and Ziegler and of McMullen, and we claim no novelty there.

> We call $N-d-1$ the excess of a $d$-polytope with $N$ vertices. The $69$-dimensional polytopes in [AZ, Theorem II] have the excesses $83,95,107,\dots$, an arithmetic progression with difference $12$. The other facts that we need are in [McM, Sections 3, 5 and 6].
>
> To fill the gaps in the progression, we first need small polytopes with all excesses below its difference. A simplex has excess $0$. The product of two simplices of dimensions $a,b\ge1$ is projectively unique, and it has dimension $a+b$ and excess $ab$. For $a,b\ge2$ there is also a projectively unique $(a+b)$-polytope with excess $ab-1$. So each excess from $0$ to $11$ occurs in a dimension at most $7$.
>
> Pyramids and vertex sums of projectively unique polytopes are projectively unique. A pyramid has the same excess as its base, and in a vertex sum both the dimensions and the excesses add. So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess $\ge83$ in a dimension at most $69+7=76$, and pyramids give it in each dimension $d\ge76$. Theorem 1.1 needs only the excesses $\ge100$. This argument does not give rational coordinates. Remark 1.3 (a) follows for $d\ge76$ in a similar way, with vertex sums of the small polytopes for the smaller excesses; see [CU, Section 7].

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): Three published theorems are named hypotheses: AdiprasitoZiegler_Theorem_II (Invent. Math. 199 (2015), Theorem II); McMullen_Theorem_5_2 and McMullen_Section_6 (Discrete Math. 14 (1976), Theorem 5.2 and Section 6).

**Lean theorem** `UniquePolytopes.RemarkForms.every_excess` (file `UniquePolytopes/Remarks/Constructions.lean`):

```lean
theorem UniquePolytopes.RemarkForms.every_excess (AZ : UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II)
  (M5 : UniquePolytopes.Text.McMullen_Theorem_5_2) (M6 : UniquePolytopes.Text.McMullen_Section_6) (d e : ℕ)
  (hd : 76 ≤ d) (he : 83 ≤ e) : UniquePolytopes.Text.Occurs d e
```

```text
'UniquePolytopes.RemarkForms.every_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `AZ : UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II`. Source: K. Adiprasito and G. Ziegler, Invent. Math. 199 (2015), Theorem II.
- **Published theorem, assumed and not proved here:** `M5 : UniquePolytopes.Text.McMullen_Theorem_5_2`. Source: P. McMullen, Discrete Math. 14 (1976), Theorem 5.2.
- **Published theorem, assumed and not proved here:** `M6 : UniquePolytopes.Text.McMullen_Section_6`. Source: P. McMullen, Discrete Math. 14 (1976), Section 6.
- Conditions of the statement itself:
  - `76 ≤ d` (named `hd`)
  - `83 ≤ e` (named `he`)

**Definitions of the project:** [`UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-adiprasitoziegler-theorem-ii), [`UniquePolytopes.Text.McMullen_Theorem_5_2`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-mcmullen-theorem-5-2), [`UniquePolytopes.Text.McMullen_Section_6`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-mcmullen-section-6), [`UniquePolytopes.Text.Occurs`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-occurs).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `large_dimension` SAME, from the three published theorems that are its hypotheses. The readers saw earlier wordings of this remark; its two conclusions on the numbers of vertices are the same in the final print. `every_number_of_published` is the second half of `large_dimension`.
- [AZ] is Adiprasito and Ziegler, Invent. Math. 199 (2015); [McM] is McMullen, Discrete Math. 14 (1976); [CU] is the paper that the remark names for its parts (a) and (b).
- The three definitions are the named hypotheses. `AdiprasitoZiegler_Theorem_II` was compared with the text of the preprint arXiv:1212.5812. `McMullen_Theorem_5_2` and `McMullen_Section_6` were compared with the printed article, pages 355 to 357.
- Theorem 1.1 is proved in this folder for all `d ≥ 4` without these hypotheses.
- The excess of a `d`-polytope with `N` vertices is `N - d - 1`. So the excesses $\ge83$ are the numbers `N ≥ d + 84`, and `every_excess` is the sentence on them. `Occurs d e` says that there is a projectively unique `d`-polytope with the excess `e`. The steps: `Occurs.product` (the product of two simplices; for `b = 0` the simplex with the excess 0), `Occurs.pyramid` (a pyramid keeps the excess), `Occurs.sum` (in a vertex sum the dimensions and the excesses add; from `McMullen_Theorem_5_2`) and `small` (each excess up to 12 occurs in dimension 7; from `McMullen_Section_6`). The polytopes with the excess `ab - 1` are the hypothesis `McMullen_Section_6`.
- Reader: `Occurs.product` WEAKER: missing is that the polytope is the product of two simplices. `Occurs.pyramid` WEAKER: missing is that the pyramid over the given polytope is projectively unique. `Occurs.sum` WEAKER: missing is that the vertex sum is projectively unique; that is the hypothesis `McMullen_Theorem_5_2`. `small` STRONGER: each excess from 0 to 12, in dimension exactly 7. The theorems of `Remarks/Constructions.lean` have the missing words.
- Statement reader: `product_two_simplices` STRONGER: all `a, b ≥ 0`, with coordinates and without a cited theorem; `b = 0` is the sentence on a simplex. `pyramid_excess` SAME, without a cited theorem. `vertex_sum_excess` SAME, from `McMullen_Theorem_5_2`; it asks `d, d' ≥ 1`, and the print names no bound. `excess_69` SAME, from `AdiprasitoZiegler_Theorem_II`; for each `j` such a polytope exists. `every_excess` SAME, from the three published theorems.
- `gaps_filled_unique` is the step "So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess $\ge83$ in a dimension at most $69+7=76$": the two summands and the vertex sum are projectively unique polytopes. A separate reader compared it with an earlier wording of this step ("We fill the gaps in this progression by vertex sums with small polytopes") and found them the same. An earlier form, `gaps_filled` in the same file, was read as WEAKER: missing is that the two summands are projectively unique polytopes.

### text of Section 1, before Theorem 1.4: three real number fields

**Informal statement** (printed text):

> Isomorphic subfields of $\mathbb R$ can be different. For example, the three real roots of $x^3-4x-1$ generate three different real number fields.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.three_fields` (file `UniquePolytopes/Remarks/ThreeFields.lean`):

```lean
theorem UniquePolytopes.Text.three_fields :
  ∃ (a : Fin 3 → ℝ),
    Function.Injective a ∧
      {x : ℝ | x ^ 3 - 4 * x - 1 = 0} = Set.range a ∧
        (∀ (i : Fin 3), Module.finrank ℚ ↥ℚ⟮a i⟯ = 3) ∧
          (∀ (i j : Fin 3), i ≠ j → ℚ⟮a i⟯ ≠ ℚ⟮a j⟯) ∧ ∀ (i j : Fin 3), Nonempty (↥ℚ⟮a i⟯ ≃ₐ[ℚ] ↥ℚ⟮a j⟯)
```

```text
'UniquePolytopes.Text.three_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME.
- The statement also says that the three fields have degree 3 and are isomorphic.

### text of Section 1, before (1.1): the dimension 24

**Informal statement** (printed text):

> If $P$ is projectively unique and not a pyramid, then the dimension of its realization space is $24$, the dimension of the group of projective transformations of $\mathbb R^4$. Indeed, all realizations are images of one of them, and it remains to compare the images with the transformations. The transformations that are defined on a given realization form an open part of this group. So the group acts on the realization space only in this partial sense. This action is free if $P$ is not a join of two proper faces [Adiprasito and Ziegler, Section 1]. In other words, a transformation that fixes each vertex of a realization is then the identity. A $4$-polytope that is such a join is a pyramid, so here the action is free. Hence the realization space has the dimension of the group. If $P$ is a projectively unique pyramid, then the dimension is smaller, because a family of projective maps with one real parameter fixes the apex and all points of the base.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.dimension_24` (file `UniquePolytopes/Remarks/RealizationDimension.lean`):

```lean
theorem UniquePolytopes.Text.dimension_24 {ι : Type} [Fintype ι] {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p)
  (hu : PU6.ProjectivelyUnique p) (hnp : ¬PT4FlagP.IsPyramid p) : dimH (UniquePolytopes.Text.realizationSpace p) = 24
```

```text
'UniquePolytopes.Text.dimension_24' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope p` (named `hp`)
  - `PU6.ProjectivelyUnique p` (named `hu`)
  - `¬PT4FlagP.IsPyramid p` (named `hnp`)

**Lean theorem** `UniquePolytopes.Text.projective_maps_free` (file `UniquePolytopes/Remarks/RealizationDimension.lean`):

```lean
theorem UniquePolytopes.Text.projective_maps_free {ι : Type} [Fintype ι] {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) :
  Module.finrank ℝ UniquePolytopes.Text.H5 = 24 + 1 ∧
    IsOpen {M : UniquePolytopes.Text.H5 | IsUnit M ∧ ∀ (i : ι), 0 < (M (1, p i)).1} ∧
      1 ∈ {M : UniquePolytopes.Text.H5 | IsUnit M ∧ ∀ (i : ι), 0 < (M (1, p i)).1} ∧
        (¬PT4FlagP.IsPyramid p →
          ∀ M ∈ {M : UniquePolytopes.Text.H5 | IsUnit M ∧ ∀ (i : ι), 0 < (M (1, p i)).1},
            ∀ M' ∈ {M : UniquePolytopes.Text.H5 | IsUnit M ∧ ∀ (i : ι), 0 < (M (1, p i)).1},
              UniquePolytopes.Text.imageBy p M = UniquePolytopes.Text.imageBy p M' → ∃ (c : ℝ), 0 < c ∧ M' = c • M)
```

```text
'UniquePolytopes.Text.projective_maps_free' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope p` (named `hp`)

**Lean theorem** `UniquePolytopes.Text.join_is_pyramid` (file `UniquePolytopes/Remarks/Introduction.lean`):

```lean
theorem UniquePolytopes.Text.join_is_pyramid {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : PU6.IsPolytope v) {F G : Set ι}
  (hF : F.Nonempty) (hG : G.Nonempty) (hFG : F ∪ G = Set.univ)
  (hd : Disjoint (Submodule.span ℝ (PT4Fin.hom v '' F)) (Submodule.span ℝ (PT4Fin.hom v '' G))) : PT4FlagP.IsPyramid v
```

```text
'UniquePolytopes.Text.join_is_pyramid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `F.Nonempty` (named `hF`)
  - `G.Nonempty` (named `hG`)
  - `F ∪ G = Set.univ` (named `hFG`)
  - `Disjoint (Submodule.span ℝ (PT4Fin.hom v '' F)) (Submodule.span ℝ (PT4Fin.hom v '' G))` (named `hd`)

**Lean theorem** `UniquePolytopes.Text.dimension_pyramid` (file `UniquePolytopes/Remarks/RealizationDimension.lean`):

```lean
theorem UniquePolytopes.Text.dimension_pyramid {ι : Type} [Fintype ι] {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p)
  (hu : PU6.ProjectivelyUnique p) (hpy : PT4FlagP.IsPyramid p) :
  (UniquePolytopes.Text.realizationSpace p).Nonempty ∧
    dimH (UniquePolytopes.Text.realizationSpace p) ≤ 23 ∧
      dimH (UniquePolytopes.Text.realizationSpace p) < 24 ∧
        ∃ (i0 : ι) (T : ℝ → UniquePolytopes.Text.E5 →ₗ[ℝ] UniquePolytopes.Text.E5),
          PT4Fin.IsFacet p {j : ι | j ≠ i0} ∧
            ∀ (s : ℝ),
              0 < s →
                Function.Bijective ⇑(T s) ∧
                  (T s) (1, p i0) = s • (1, p i0) ∧
                    (∀ y ∈ (convexHull ℝ) (p '' {j : ι | j ≠ i0}), (T s) (1, y) = (1, y)) ∧
                      ∀ (s' : ℝ), (∃ (c : ℝ), T s' = c • T s) → s' = s
```

```text
'UniquePolytopes.Text.dimension_pyramid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope p` (named `hp`)
  - `PU6.ProjectivelyUnique p` (named `hu`)
  - `PT4FlagP.IsPyramid p` (named `hpy`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PT4FlagP.IsPyramid`](VERIFY-DEFINITIONS.md#def-pt4flagp-ispyramid), [`PT4Fin.Fct`](VERIFY-DEFINITIONS.md#def-pt4fin-fct), [`UniquePolytopes.Text.instFintypeFct_uniquePolytopes`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-instfintypefct-uniquepolytopes), [`UniquePolytopes.Text.realizationSpace`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-realizationspace), [`UniquePolytopes.Text.H5`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-h5), [`UniquePolytopes.Text.E5`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-e5), [`UniquePolytopes.Text.imageBy`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-imageby), [`PT4Fin.Eh`](VERIFY-DEFINITIONS.md#def-pt4fin-eh), [`PT4Fin.hom`](VERIFY-DEFINITIONS.md#def-pt4fin-hom), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The realization space has four numbers for each vertex and four for each facet, and one equation for each incidence, as in the text before this one. The point 0 is inside each realization.
- "Dimension" is the Hausdorff dimension; the paper does not name a notion of dimension.
- Reader: `dimension_24` SAME; `projective_maps_free` SAME; `join_is_pyramid` STRONGER (any two non-empty vertex sets that cover, with independent spans; they need not be faces); `dimension_pyramid` STRONGER (the space is not empty, its dimension is at most 23, and the family of maps is given).
- `projective_maps_free` is stated on linear maps of `ℝ⁵`. The number 24 for the group appears as `25 = 24 + 1`, and the quotient by scalars is not formed. The paper cites the free action; here it is proved, for each 4-polytope that is not a pyramid.

### text of Section 1, after Theorem 1.4: a polytope and the pyramid over it have the same least field

**Informal statement** (printed text):

> By taking pyramids over these polytopes, we get the same in each dimension $d\ge4$, because a polytope and the pyramid over it have the same least field (Lemma 2.1 (c)), and the pyramid is again projectively unique (Lemma 2.1 (a)).

**Status:** proved.

**Lean theorem** `UniquePolytopes.PyramidField.pyramid_leastField` (file `UniquePolytopes/Remarks/PyramidField.lean`):

```lean
theorem UniquePolytopes.PyramidField.pyramid_leastField {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}
  (hv : UniquePolytopes.Challenge.IsPolytope v) {w : Option V → Fin (d + 1) → ℝ} (hw : PL.U1.IsPyramidOver v w)
  (K : Subfield ℝ) :
  (∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver w L ↔ K ≤ L) ↔
    ∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver v L ↔ K ≤ L
```

```text
'UniquePolytopes.PyramidField.pyramid_leastField' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)
  - `PL.U1.IsPyramidOver v w` (named `hw`)

**Definitions of the project:** [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`PL.U1.IsPyramidOver`](VERIFY-DEFINITIONS.md#def-pl-u1-ispyramidover), [`UniquePolytopes.Challenge.HasRealizationOver`](VERIFY.md#def-uniquepolytopes-challenge-hasrealizationover).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER than "a polytope and the pyramid over it have the same least field": every polytope with finitely many vertices, projectively unique or not, in every dimension. The statement does not say that a least field exists; for a projectively unique polytope this is Proposition 11.3.
- The conclusion for each dimension $d\ge4$ is not a Lean statement of its own. It follows from Theorem 1.4, this theorem and `lem_pyramid_pu`, used $d-4$ times. The repository of the paper [CU], https://github.com/latitude441/counting-polytopes-lean, has this conclusion as a theorem: `CountingPolytopes.FieldTypes.types_with_field` says for each $d\ge4$ and each real number field $K$ that for all large $N$ at least $N^{(4-\varepsilon)N}$ types of projectively unique $d$-polytopes with $N$ vertices have the least field $K$. With `least_field` of this repository the least fields in each dimension $d\ge4$ are exactly the real number fields.

### text of Section 1, after Theorem 1.4: a space that is stably equivalent to a point and has positive dimension modulo projective maps

**Informal statement** (printed text):

> That theorem prescribes a realization space only up to stable equivalence, and a space that is stably equivalent to a point can still have positive dimension modulo projective maps.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Pentagon.pentagon_space` (file `UniquePolytopes/Remarks/PentagonSpace.lean`):

```lean
theorem UniquePolytopes.Pentagon.pentagon_space :
  UniquePolytopes.Pentagon.StablyEquivalent UniquePolytopes.Pentagon.params Set.univ ∧
    (IsOpen UniquePolytopes.Pentagon.params ∧ UniquePolytopes.Pentagon.params.Nonempty) ∧
      (∀ s ∈ UniquePolytopes.Pentagon.params, PU6.IsPolytope (UniquePolytopes.Pentagon.penta s)) ∧
        (∀ s ∈ UniquePolytopes.Pentagon.params,
            ∀ s' ∈ UniquePolytopes.Pentagon.params,
              PU6.IsCombIso (UniquePolytopes.Pentagon.penta s) (UniquePolytopes.Pentagon.penta s')
                (Equiv.refl (Fin 5))) ∧
          (∀ s ∈ UniquePolytopes.Pentagon.params,
              ∀ s' ∈ UniquePolytopes.Pentagon.params,
                PU6.IsProjIso (UniquePolytopes.Pentagon.penta s) (UniquePolytopes.Pentagon.penta s')
                    (Equiv.refl (Fin 5)) →
                  s = s') ∧
            ∀ s ∈ UniquePolytopes.Pentagon.params,
              ∀ (κ : Type) (w : κ → Fin 2 → ℝ) (σ : Fin 5 ≃ κ),
                PU6.IsPolytope w →
                  PU6.IsCombIso (UniquePolytopes.Pentagon.penta s) w σ →
                    ∃ s' ∈ UniquePolytopes.Pentagon.params, PU6.IsProjIso (UniquePolytopes.Pentagon.penta s') w σ
```

```text
'UniquePolytopes.Pentagon.pentagon_space' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.Pentagon.StablyEquivalent`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-pentagon-stablyequivalent), [`UniquePolytopes.Pentagon.params`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-pentagon-params), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`UniquePolytopes.Pentagon.penta`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-pentagon-penta), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PU6.IsProjIso`](VERIFY-DEFINITIONS.md#def-pu6-isprojiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME for the sentence on "a space". The first part of the sentence, on the theorem of Richter-Gebert, is a citation and has no Lean statement.
- The example is the space of the labelled pentagons modulo projective maps, with four vertices at the corners of a square. It is open and not empty in the plane, it is stably equivalent to a point, and different points of it are pentagons that are not projectively equivalent with the labels.
- The stable equivalence is stated for this normalized space, not for the full realization space of the pentagon.
- The definition of stable equivalence is Definition 3 in Richter-Gebert and Ziegler, with integer coefficients for the rational functions.

### text of Section 1, after Theorem 1.5: the equation x^2 + y^2 = 0

**Informal statement** (printed text):

> The simplest model of such a failure is the equation $x^2+y^2=0$. It is one equation for two unknowns, and $0$ is an isolated real solution, but over $\mathbb{C}$ the solutions are two lines through $0$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Model.sum_of_squares` (file `UniquePolytopes/Remarks/SumOfTwoSquares.lean`):

```lean
theorem UniquePolytopes.Model.sum_of_squares :
  {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 0} = {0} ∧
    ∃ (L : Submodule ℂ (ℂ × ℂ)) (L' : Submodule ℂ (ℂ × ℂ)),
      Module.finrank ℂ ↥L = 1 ∧ Module.finrank ℂ ↥L' = 1 ∧ L ≠ L' ∧ {q : ℂ × ℂ | q.1 ^ 2 + q.2 ^ 2 = 0} = ↑L ∪ ↑L'
```

```text
'UniquePolytopes.Model.sum_of_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME. The set of the real solutions is `{0}`. The set of the complex solutions is the union of two different lines through 0.

### text of Section 1, after Theorem 1.5: the linearized equations

**Informal statement** (printed text):

> This limits how one can prove that a polytope is projectively unique: the normalized complex solutions near it can still have positive dimension. The linearized equations always have solutions that come from projective maps and from the factors of the vectors and forms. These solutions are called trivial. If the normalized complex solutions near $P$ have positive dimension, then the linearized equations have other solutions too.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Tangent.flex_of_positive_dimension` (file `UniquePolytopes/Remarks/TangentFlex.lean`):

```lean
theorem UniquePolytopes.Tangent.flex_of_positive_dimension {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} {b : PT4Fin.Fct v → ℝ}
  {a : PT4Fin.Fct v → Fin d → ℝ} {B : Fin (d + 1) → ι} {T : SimpleGraph (ι ⊕ PT4Fin.Fct v)} [Fintype ι]
  (hf : PT4FlagP.FacetForms v b a) (hN : PL.F2.IsNorm v B T)
  (h : 1 ≤ PL.F2.LocDim (Ideal.span (Set.range (PL.F2.sys v b a B T))) (PL.F2.toC (PL.F2.base v b a))) :
  ∃ (ξ : ι → Fin (d + 1) → ℝ) (η : PT4Fin.Fct v → Fin (d + 1) → ℝ),
    UniquePolytopes.Tangent.IsFlex v b a ξ η ∧ ¬UniquePolytopes.Tangent.IsTrivialFlex v b a ξ η
```

```text
'UniquePolytopes.Tangent.flex_of_positive_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4FlagP.FacetForms v b a` (named `hf`)
  - `PL.F2.IsNorm v B T` (named `hN`)
  - `1 ≤ PL.F2.LocDim (Ideal.span (Set.range (PL.F2.sys v b a B T))) (PL.F2.toC (PL.F2.base v b a))` (named `h`)

**Definitions of the project:** [`PT4Fin.Fct`](VERIFY-DEFINITIONS.md#def-pt4fin-fct), [`PT4FlagP.FacetForms`](VERIFY-DEFINITIONS.md#def-pt4flagp-facetforms), [`PL.F2.IsNorm`](VERIFY-DEFINITIONS.md#def-pl-f2-isnorm), [`PL.F2.LocDim`](VERIFY-DEFINITIONS.md#def-pl-f2-locdim), [`PL.F2.Vars`](VERIFY-DEFINITIONS.md#def-pl-f2-vars), [`PL.F2.Eqs`](VERIFY-DEFINITIONS.md#def-pl-f2-eqs), [`PL.F2.sys`](VERIFY-DEFINITIONS.md#def-pl-f2-sys), [`PL.F2.toC`](VERIFY-DEFINITIONS.md#def-pl-f2-toc), [`PL.F2.base`](VERIFY-DEFINITIONS.md#def-pl-f2-base), [`UniquePolytopes.Tangent.IsFlex`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-tangent-isflex), [`UniquePolytopes.Tangent.IsTrivialFlex`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-tangent-istrivialflex).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER. It holds in every dimension, for each choice of the `d+1` fixed vertices and of the spanning tree, and it does not need a polytope or projective uniqueness.
- "Positive dimension" is `1 ≤ LocDim` for the normalized system of Section 12. The theorem says nothing if there is no such tree; this happens for pyramids, which the paper excludes.
- The theorem gives one solution that is not trivial. The bound in a later sentence of the text is Proposition 12.10.

### text of Section 1, after Theorem 1.1: the real solutions near P

**Informal statement** (printed text):

> If $P$ is a projectively unique $4$-polytope that is not a pyramid, then $P$ is an isolated real solution of its normalized equations (Proposition 12.8 (a)).

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.near_real_solutions` (file `UniquePolytopes/Remarks/NearSolutions.lean`):

```lean
theorem UniquePolytopes.Text.near_real_solutions {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} {b : PT4Fin.Fct v → ℝ}
  {a : PT4Fin.Fct v → Fin d → ℝ} [Fintype ι] (hv : PU6.IsPolytope v) (hu : PU6.ProjectivelyUnique v)
  (hf : PT4FlagP.FacetForms v b a) :
  ∃ (U : Set (PL.F2.Vars v → ℝ)),
    IsOpen U ∧
      PL.F2.base v b a ∈ U ∧
        ∀ z ∈ U,
          (∀ (F : PT4Fin.Fct v), ∀ i ∈ ↑F, (PL.F2.forms z F) (PL.F2.vecs z i) = 0) →
            ∃ (g : PT4Fin.Eh d ≃ₗ[ℝ] PT4Fin.Eh d) (c : ι → ℝ) (e : PT4Fin.Fct v → ℝ),
              (∀ (i : ι), 0 < c i ∧ PL.F2.vecs z i = c i • g (1, v i)) ∧
                ∀ (F : PT4Fin.Fct v),
                  0 < e F ∧ ∀ (y : PT4Fin.Eh d), (PL.F2.forms z F) (g y) = e F * (PL.F2.forms (PL.F2.base v b a) F) y
```

```text
'UniquePolytopes.Text.near_real_solutions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hu`)
  - `PT4FlagP.FacetForms v b a` (named `hf`)

**Definitions of the project:** [`PT4Fin.Fct`](VERIFY-DEFINITIONS.md#def-pt4fin-fct), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PT4FlagP.FacetForms`](VERIFY-DEFINITIONS.md#def-pt4flagp-facetforms), [`PL.F2.Vars`](VERIFY-DEFINITIONS.md#def-pl-f2-vars), [`PL.F2.base`](VERIFY-DEFINITIONS.md#def-pl-f2-base), [`PU6.IsFace`](VERIFY-DEFINITIONS.md#def-pu6-isface), [`PT4Fin.Eh`](VERIFY-DEFINITIONS.md#def-pt4fin-eh), [`PT4Fin.hom`](VERIFY-DEFINITIONS.md#def-pt4fin-hom), [`PL.F2.forms`](VERIFY-DEFINITIONS.md#def-pl-f2-forms), [`PL.F2.vecs`](VERIFY-DEFINITIONS.md#def-pl-f2-vecs).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The sentence itself is Proposition 12.8 (a); its Lean theorem is `UniquePolytopes.prop_cxdim_real`. The theorem of this entry is the same fact before the normalization: near $P$, each real solution of the incidence equations is an image of $P$ under a projective map. An earlier version of the paper printed it in this form.
- Reader, for that form: STRONGER. Every dimension `d`, pyramids included; the factors of the vectors and of the forms are positive.
- `U` is the neighbourhood of `P`. The system is all incidence equations, without a normalization.

### text of Section 1, the idea: the facets of the free sum of two polygons

**Informal statement** (printed text):

> Let $A$ and $B$ be two $n$-gons in complementary planes of $\mathbb R^4$ that have an interior point $o$ in common. The facets of the *free sum* $\operatorname{conv}(A\cup B)$ are the $n^2$ tetrahedra $\operatorname{conv}(e\cup e')$, where $e$ is a side of $A$ and $e'$ is a side of $B$. We arrange them in a square grid that closes up in both directions, with a column for each side of $A$ and a row for each side of $B$. Two facets share a ridge if and only if they are neighbours in the grid.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.free_sum_facets_general` (file `UniquePolytopes/Remarks/FreeSum.lean`):

```lean
theorem UniquePolytopes.Text.free_sum_facets_general {n m : ℕ} {A : ZMod n → Fin 4 → ℝ} {B : ZMod m → Fin 4 → ℝ}
  (hA : UniquePolytopes.Text.IsGon A) (hB : UniquePolytopes.Text.IsGon B)
  (hc : IsCompl (vectorSpan ℝ (Set.range A)) (vectorSpan ℝ (Set.range B))) {o : Fin 4 → ℝ}
  (oA : o ∈ intrinsicInterior ℝ ((convexHull ℝ) (Set.range A)))
  (oB : o ∈ intrinsicInterior ℝ ((convexHull ℝ) (Set.range B))) :
  PU6.IsPolytope (Sum.elim A B) ∧
    (∀ (Z : Set (ZMod n ⊕ ZMod m)),
        PT4Fin.IsFacet (Sum.elim A B) Z ↔ ∃ (t : ZMod n) (r : ZMod m), Z = UniquePolytopes.Text.cellOf t r) ∧
      (Function.Injective fun (c : ZMod n × ZMod m) ↦ UniquePolytopes.Text.cellOf c.1 c.2) ∧
        (∀ (t : ZMod n) (r : ZMod m), AffineIndependent ℝ ![A (t - 1), A t, B (r - 1), B r]) ∧
          ∀ (c c' : ZMod n × ZMod m),
            c ≠ c' →
              ((UniquePolytopes.Text.cellOf c.1 c.2 ∩ UniquePolytopes.Text.cellOf c'.1 c'.2).ncard = 3 ↔
                c.1 = c'.1 ∧ (c'.2 = c.2 + 1 ∨ c.2 = c'.2 + 1) ∨ c.2 = c'.2 ∧ (c'.1 = c.1 + 1 ∨ c.1 = c'.1 + 1))
```

```text
'UniquePolytopes.Text.free_sum_facets_general' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Text.IsGon A` (named `hA`)
  - `UniquePolytopes.Text.IsGon B` (named `hB`)
  - `IsCompl (vectorSpan ℝ (Set.range A)) (vectorSpan ℝ (Set.range B))` (named `hc`)
  - `o ∈ intrinsicInterior ℝ ((convexHull ℝ) (Set.range A))` (named `oA`)
  - `o ∈ intrinsicInterior ℝ ((convexHull ℝ) (Set.range B))` (named `oB`)

**Lean theorem** `UniquePolytopes.Text.free_sum_facets` (file `UniquePolytopes/Remarks/RegularPolygon.lean`):

```lean
theorem UniquePolytopes.Text.free_sum_facets {n : ℕ} [NeZero n] (hn : 7 ≤ n) :
  (∀ (Z : Set (ZMod n ⊕ ZMod n)),
      PT4Fin.IsFacet (UniquePolytopes.Text.freeSum n) Z ↔
        ∃ (t : ZMod n) (r : ZMod n), Z = UniquePolytopes.Text.tet t r) ∧
    (Function.Injective fun (c : ZMod n × ZMod n) ↦ UniquePolytopes.Text.tet c.1 c.2) ∧
      (∀ (t r : ZMod n),
          AffineIndependent ℝ
            ![UniquePolytopes.Text.freeSum n (Sum.inl (t - 1)), UniquePolytopes.Text.freeSum n (Sum.inl t),
              UniquePolytopes.Text.freeSum n (Sum.inr (r - 1)), UniquePolytopes.Text.freeSum n (Sum.inr r)]) ∧
        ∀ (t r : ZMod n),
          UniquePolytopes.Text.tet t r ∩ UniquePolytopes.Text.tet (t + 1) r =
              {Sum.inl t, Sum.inr (r - 1), Sum.inr r} ∧
            UniquePolytopes.Text.tet t r ∩ UniquePolytopes.Text.tet t (r + 1) =
              {Sum.inl (t - 1), Sum.inl t, Sum.inr r}
```

```text
'UniquePolytopes.Text.free_sum_facets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `7 ≤ n` (named `hn`)

**Definitions of the project:** [`UniquePolytopes.Text.IsGon`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-isgon), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`UniquePolytopes.Text.cellOf`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-cellof), [`UniquePolytopes.Text.freeSum`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-freesum), [`UniquePolytopes.Text.tet`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-tet).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `free_sum_facets_general` STRONGER. It is about an `n`-gon and an `m`-gon for all `n, m ≥ 3`; the printed case is `n = m`.
- The grid: the column `t` is the side of `A` with the ends `t - 1` and `t`, and the row `r` is the side of `B` with the ends `r - 1` and `r`. Two different facets have three common vertices if and only if their cells are neighbours, with the indices modulo `n` and modulo `m`.
- `free_sum_facets` (file `Remarks/RegularPolygon.lean`) is the case of two regular `n`-gons, `n ≥ 7`, with a common centre. Reader: WEAKER than the printed text, for this reason.

### text of Section 1, the idea: one recurrence for the regular polygon and the parabola, and what forces the two values of kappa

**Informal statement** (printed text):

> The regular polygon and the parabola are two cases of one recurrence. In both cases there are vectors $e_i$, the steps from one point to the next, and the dominoes make the chord $e_{i-1}+e_i+e_{i+1}$ parallel to $e_i$. So $e_{i-1}+e_{i+1}$ is a multiple of $e_i$. The crosses make the longer chord $e_{i-2}+e_{i-1}+e_i+e_{i+1}$ parallel to $e_{i-1}+e_i$. Since $e_{i-1}$ and $e_i$ are independent, this shows that the factor is the same for all $i$, so $e_{i-1}+e_{i+1}=\kappa e_i$ with one number $\kappa$.
>
> In the first case the $e_i$ are the edge vectors of the polar polygon, and in the second case they are the differences of the points for consecutive integers $x$. The regular polygon closes up after $n$ steps and is convex, and this forces $\kappa=2\cos(2\pi/n)$. On the parabola there is only an open chain of points, and further caps force $\kappa=2$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Conics.recurrence_parabola_polygon` (file `UniquePolytopes/Remarks/ConicRecurrence.lean`):

```lean
theorem UniquePolytopes.Conics.recurrence_parabola_polygon (N : ℕ) :
  (UniquePolytopes.Conics.Recurrence 2 N fun (k : ℕ) ↦ (↑k, ↑k ^ 2)) ∧
    ∀ (n : ℕ),
      UniquePolytopes.Conics.Recurrence (2 * Real.cos (2 * Real.pi / ↑n)) N fun (t : ℕ) ↦
        (Real.cos (↑t * (2 * Real.pi / ↑n)), Real.sin (↑t * (2 * Real.pi / ↑n)))
```

```text
'UniquePolytopes.Conics.recurrence_parabola_polygon' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.KappaForced.closed_polygon` (file `UniquePolytopes/Remarks/KappaForced.lean`):

```lean
theorem UniquePolytopes.KappaForced.closed_polygon {n : ℕ} (hn : 3 ≤ n) (α : ZMod n → ℝ × ℝ)
  (conv :
    ∀ (i t t' : ZMod n),
      t ≠ i →
        t ≠ i + 1 →
          t' ≠ i →
            t' ≠ i + 1 →
              0 <
                UniquePolytopes.KappaForced.side (α i) (α (i + 1)) (α t) *
                  UniquePolytopes.KappaForced.side (α i) (α (i + 1)) (α t'))
  {κ : ℝ} (rec : ∀ (i : ZMod n), α i - α (i - 1) + (α (i + 2) - α (i + 1)) = κ • (α (i + 1) - α i)) :
  κ = 2 * Real.cos (2 * Real.pi / ↑n)
```

```text
'UniquePolytopes.KappaForced.closed_polygon' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `3 ≤ n` (named `hn`)
  - `∀ (i t t' : ZMod n), t ≠ i → t ≠ i + 1 → t' ≠ i → t' ≠ i + 1 → 0 < UniquePolytopes.KappaForced.side (α i) (α (i + 1)) (α t) * UniquePolytopes.KappaForced.side (α i) (α (i + 1)) (α t')` (named `conv`)
  - `∀ (i : ZMod n), α i - α (i - 1) + (α (i + 2) - α (i + 1)) = κ • (α (i + 1) - α i)` (named `rec`)

**Lean theorem** `UniquePolytopes.KappaForced.caps_force_two` (file `UniquePolytopes/Remarks/KappaForced.lean`):

```lean
theorem UniquePolytopes.KappaForced.caps_force_two {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set PT4.Arith.Ell}
  (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ (a b : ℕ), a < b → b < n → x a < x b)
  (hz : ∀ (a b : ℕ), a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, PT4.PapForm.IsCap w) (g2 : PT4.PapForm.G2 n m x z CC)
  (g3 : PT4.PapForm.G3 n m x z CC) (g4 : PT4.PapForm.G4 n m x z CC) {p : PT4.PapForm.Nm n m CC → Fin 4 → ℝ}
  (hp : PT4.PapForm.IsModel n m x z CC p) {μ : Type} (q : μ → Fin 4 → ℝ) (hq : PU6.IsPolytope q)
  (σ : PT4.PapForm.Nm n m CC ≃ μ) (hσ : PU6.IsCombIso p q σ) (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5)
  (hψ : PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ) (o : PT4.PapForm.E5)
  (α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)))
  (β : ZMod m → Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)))
  (C : PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) ψ o α β) {N M : ℤ}
  (hcol : ∀ (k : ℤ), 0 ≤ k → k ≤ N → ∃ t < n, x t = ↑k) (hrow : ∀ (k : ℤ), 0 ≤ k → k ≤ M → ∃ r < m, z r = ↑k)
  (hD : ∀ (i : ℤ), 1 ≤ i → i ≤ N - 2 → ∃ (j : ℝ), PaperU.HasCap n m x z CC (PaperU.fD (↑i) j) (PaperU.cD (↑i) j))
  (hX : ∀ (i : ℤ), 2 ≤ i → i ≤ N - 2 → ∃ (j : ℝ), PaperU.HasCap n m x z CC (PaperU.fX (↑i) j) (PaperU.cX (↑i) j))
  (hD' : ∀ (j : ℤ), 1 ≤ j → j ≤ M - 2 → ∃ (i : ℝ), PaperU.HasCap n m x z CC (PaperU.fD' i ↑j) (PaperU.cD' i ↑j))
  (hX' : ∀ (j : ℤ), 2 ≤ j → j ≤ M - 2 → ∃ (i : ℝ), PaperU.HasCap n m x z CC (PaperU.fX' i ↑j) (PaperU.cX' i ↑j))
  {c d c' e e' : ℤ} (hc4 : 4 ≤ c ∧ c ≤ N - 4) (hd4 : 4 ≤ d ∧ d ≤ N - 4) (hc8 : 8 ≤ c' ∧ c' ≤ M - 8)
  (he8 : 8 ≤ e ∧ e ≤ N - 8) (he4 : 4 ≤ e' ∧ e' ≤ M - 4)
  (hL1 : PaperU.HasCap n m x z CC (PaperU.fL1 ↑c ↑c') (PaperU.cL1 ↑c ↑c'))
  (hL2 : PaperU.HasCap n m x z CC (PaperU.fL2 ↑d ↑c') (PaperU.cL2 ↑d ↑c'))
  (hL3 : PaperU.HasCap n m x z CC (PaperU.fL3 ↑e ↑e') (PaperU.cL3 ↑e ↑e')) :
  (∀ (A : ℤ → Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))),
      (∀ (k : ℤ) (t : ZMod n), 0 ≤ k → k ≤ N → x t.val = ↑k → A k = α t) →
        ∀ (κ : ℝ),
          (∀ (i : ℤ), 1 ≤ i → i ≤ N - 2 → A i - A (i - 1) + (A (i + 2) - A (i + 1)) = κ • (A (i + 1) - A i)) ↔
            κ = 2) ∧
    ∀ (B : ℤ → Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))),
      (∀ (k : ℤ) (r : ZMod m), 0 ≤ k → k ≤ M → z r.val = ↑k → B k = β r) →
        ∀ (κ : ℝ),
          (∀ (i : ℤ), 1 ≤ i → i ≤ M - 2 → B i - B (i - 1) + (B (i + 2) - B (i + 1)) = κ • (B (i + 1) - B i)) ↔ κ = 2
```

```text
'UniquePolytopes.KappaForced.caps_force_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `NeZero m` (instance)
  - `5 ≤ n` (named `hn`)
  - `5 ≤ m` (named `hm`)
  - `∀ (a b : ℕ), a < b → b < n → x a < x b` (named `hx`)
  - `∀ (a b : ℕ), a < b → b < m → z a < z b` (named `hz`)
  - `∀ w ∈ CC, PT4.PapForm.IsCap w` (named `hc`)
  - `PT4.PapForm.G2 n m x z CC` (named `g2`)
  - `PT4.PapForm.G3 n m x z CC` (named `g3`)
  - `PT4.PapForm.G4 n m x z CC` (named `g4`)
  - `PT4.PapForm.IsModel n m x z CC p` (named `hp`)
  - `PU6.IsPolytope q` (named `hq`)
  - `PU6.IsCombIso p q σ` (named `hσ`)
  - `PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ` (named `hψ`)
  - `PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) ψ o α β` (named `C`)
  - `∀ (k : ℤ), 0 ≤ k → k ≤ N → ∃ t < n, x t = ↑k` (named `hcol`)
  - `∀ (k : ℤ), 0 ≤ k → k ≤ M → ∃ r < m, z r = ↑k` (named `hrow`)
  - `∀ (i : ℤ), 1 ≤ i → i ≤ N - 2 → ∃ (j : ℝ), PaperU.HasCap n m x z CC (PaperU.fD (↑i) j) (PaperU.cD (↑i) j)` (named `hD`)
  - `∀ (i : ℤ), 2 ≤ i → i ≤ N - 2 → ∃ (j : ℝ), PaperU.HasCap n m x z CC (PaperU.fX (↑i) j) (PaperU.cX (↑i) j)` (named `hX`)
  - `∀ (j : ℤ), 1 ≤ j → j ≤ M - 2 → ∃ (i : ℝ), PaperU.HasCap n m x z CC (PaperU.fD' i ↑j) (PaperU.cD' i ↑j)` (named `hD'`)
  - `∀ (j : ℤ), 2 ≤ j → j ≤ M - 2 → ∃ (i : ℝ), PaperU.HasCap n m x z CC (PaperU.fX' i ↑j) (PaperU.cX' i ↑j)` (named `hX'`)
  - `4 ≤ c ∧ c ≤ N - 4` (named `hc4`)
  - `4 ≤ d ∧ d ≤ N - 4` (named `hd4`)
  - `8 ≤ c' ∧ c' ≤ M - 8` (named `hc8`)
  - `8 ≤ e ∧ e ≤ N - 8` (named `he8`)
  - `4 ≤ e' ∧ e' ≤ M - 4` (named `he4`)
  - `PaperU.HasCap n m x z CC (PaperU.fL1 ↑c ↑c') (PaperU.cL1 ↑c ↑c')` (named `hL1`)
  - `PaperU.HasCap n m x z CC (PaperU.fL2 ↑d ↑c') (PaperU.cL2 ↑d ↑c')` (named `hL2`)
  - `PaperU.HasCap n m x z CC (PaperU.fL3 ↑e ↑e') (PaperU.cL3 ↑e ↑e')` (named `hL3`)

**Lean theorem** `UniquePolytopes.Recurrence.parallels_give_recurrence` (file `UniquePolytopes/Remarks/RealizationRecurrence.lean`):

```lean
theorem UniquePolytopes.Recurrence.parallels_give_recurrence.{u_1} {E : Type u_1} [AddCommGroup E] [_root_.Module ℝ E] {N : ℤ}
  (α : ℤ → E) (h1 : ∀ (i : ℤ), 1 ≤ i → i ≤ N - 2 → line[ℝ, α (i - 1), α (i + 2)].Parallel line[ℝ, α i, α (i + 1)])
  (h2 : ∀ (i : ℤ), 2 ≤ i → i ≤ N - 2 → line[ℝ, α (i - 2), α (i + 2)].Parallel line[ℝ, α (i - 1), α (i + 1)])
  (ind : ∀ (i : ℤ), 1 ≤ i → i ≤ N - 1 → LinearIndependent ℝ ![α i - α (i - 1), α (i + 1) - α i]) :
  ∃ (κ : ℝ), ∀ (i : ℤ), 1 ≤ i → i ≤ N - 2 → α i - α (i - 1) + (α (i + 2) - α (i + 1)) = κ • (α (i + 1) - α i)
```

```text
'UniquePolytopes.Recurrence.parallels_give_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∀ (i : ℤ), 1 ≤ i → i ≤ N - 2 → line[ℝ, α (i - 1), α (i + 2)].Parallel line[ℝ, α i, α (i + 1)]` (named `h1`)
  - `∀ (i : ℤ), 2 ≤ i → i ≤ N - 2 → line[ℝ, α (i - 2), α (i + 2)].Parallel line[ℝ, α (i - 1), α (i + 1)]` (named `h2`)
  - `∀ (i : ℤ), 1 ≤ i → i ≤ N - 1 → LinearIndependent ℝ ![α i - α (i - 1), α (i + 1) - α i]` (named `ind`)

**Lean theorem** `UniquePolytopes.Recurrence.closed_recurrence` (file `UniquePolytopes/Remarks/RealizationRecurrence.lean`):

```lean
theorem UniquePolytopes.Recurrence.closed_recurrence {n : ℕ} {S : Finset (PT4.Cap.Cl n)} (hn : 42 ≤ n) (h5 : n.Coprime 5)
  (hS : PT4.Lnk.Allowed S) {κ' : Type} (q : κ' → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : PT4.Lnk.Vx n ↥S ≃ κ')
  (hσ : PU6.IsCombIso (PT4.Lnk.P S) q σ) :
  (∃ (ψ : PT4.Cap.Cl n → Module.Dual ℝ PT4.PapForm.R5) (o : PT4.PapForm.R5) (α :
      ZMod n → Module.Dual ℝ ↥(PT4.PapForm.VV fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b)))) (β :
      ZMod n → Module.Dual ℝ ↥(PT4.PapForm.UU fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b)))),
      PT4.PapForm.CellForms S (fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) ψ ∧
        PT4.PapForm.Centre42 S (fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) ψ o α β) ∧
    ∀ (ψ : PT4.Cap.Cl n → Module.Dual ℝ PT4.PapForm.R5) (o : PT4.PapForm.R5)
      (α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.VV fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))))
      (β : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.UU fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b)))),
      PT4.PapForm.CellForms S (fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) ψ →
        PT4.PapForm.Centre42 S (fun (b : PT4.Lnk.Vx n ↥S) ↦ (1, q (σ b))) ψ o α β →
          ∀ (κ : ℝ),
            ((∀ (i : ZMod n), α i - α (i - 1) + (α (i + 2) - α (i + 1)) = κ • (α (i + 1) - α i)) ↔
                κ = 2 * Real.cos (2 * Real.pi / ↑n)) ∧
              ((∀ (i : ZMod n), β i - β (i - 1) + (β (i + 2) - β (i + 1)) = κ • (β (i + 1) - β i)) ↔
                κ = 2 * Real.cos (2 * Real.pi / ↑n))
```

```text
'UniquePolytopes.Recurrence.closed_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `h5`)
  - `PT4.Lnk.Allowed S` (named `hS`)
  - `PU6.IsPolytope q` (named `hq`)
  - `PU6.IsCombIso (PT4.Lnk.P S) q σ` (named `hσ`)

**Lean theorem** `UniquePolytopes.Recurrence.chain_recurrence` (file `UniquePolytopes/Remarks/RealizationRecurrence.lean`):

```lean
theorem UniquePolytopes.Recurrence.chain_recurrence {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set PT4.Arith.Ell}
  (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ (a b : ℕ), a < b → b < n → x a < x b)
  (hz : ∀ (a b : ℕ), a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, PT4.PapForm.IsCap w) (g2 : PT4.PapForm.G2 n m x z CC)
  (g3 : PT4.PapForm.G3 n m x z CC) (g4 : PT4.PapForm.G4 n m x z CC) {p : PT4.PapForm.Nm n m CC → Fin 4 → ℝ}
  (hp : PT4.PapForm.IsModel n m x z CC p) {μ : Type} (q : μ → Fin 4 → ℝ) (hq : PU6.IsPolytope q)
  (σ : PT4.PapForm.Nm n m CC ≃ μ) (hσ : PU6.IsCombIso p q σ) {N M : ℤ}
  (hcol : ∀ (k : ℤ), 0 ≤ k → k ≤ N → ∃ t < n, x t = ↑k) (hrow : ∀ (k : ℤ), 0 ≤ k → k ≤ M → ∃ r < m, z r = ↑k)
  (hD : ∀ (i : ℤ), 1 ≤ i → i ≤ N - 2 → ∃ (j : ℝ), PaperU.HasCap n m x z CC (PaperU.fD (↑i) j) (PaperU.cD (↑i) j))
  (hX : ∀ (i : ℤ), 2 ≤ i → i ≤ N - 2 → ∃ (j : ℝ), PaperU.HasCap n m x z CC (PaperU.fX (↑i) j) (PaperU.cX (↑i) j))
  (hD' : ∀ (j : ℤ), 1 ≤ j → j ≤ M - 2 → ∃ (i : ℝ), PaperU.HasCap n m x z CC (PaperU.fD' i ↑j) (PaperU.cD' i ↑j))
  (hX' : ∀ (j : ℤ), 2 ≤ j → j ≤ M - 2 → ∃ (i : ℝ), PaperU.HasCap n m x z CC (PaperU.fX' i ↑j) (PaperU.cX' i ↑j))
  {c d c' e e' : ℤ} (hc4 : 4 ≤ c ∧ c ≤ N - 4) (hd4 : 4 ≤ d ∧ d ≤ N - 4) (hc8 : 8 ≤ c' ∧ c' ≤ M - 8)
  (he8 : 8 ≤ e ∧ e ≤ N - 8) (he4 : 4 ≤ e' ∧ e' ≤ M - 4)
  (hL1 : PaperU.HasCap n m x z CC (PaperU.fL1 ↑c ↑c') (PaperU.cL1 ↑c ↑c'))
  (hL2 : PaperU.HasCap n m x z CC (PaperU.fL2 ↑d ↑c') (PaperU.cL2 ↑d ↑c'))
  (hL3 : PaperU.HasCap n m x z CC (PaperU.fL3 ↑e ↑e') (PaperU.cL3 ↑e ↑e')) :
  (∃ (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5) (o : PT4.PapForm.E5) (α :
      ZMod n → Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))) (β :
      ZMod m → Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))),
      PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ ∧ PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) ψ o α β) ∧
    ∀ (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5) (o : PT4.PapForm.E5)
      (α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)))
      (β : ZMod m → Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))),
      PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ →
        PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) ψ o α β →
          (∀ (A : ℤ → Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))),
              (∀ (k : ℤ) (t : ZMod n), 0 ≤ k → k ≤ N → x t.val = ↑k → A k = α t) →
                ∀ (κ : ℝ),
                  (∀ (i : ℤ), 1 ≤ i → i ≤ N - 2 → A i - A (i - 1) + (A (i + 2) - A (i + 1)) = κ • (A (i + 1) - A i)) ↔
                    κ = 2) ∧
            ∀ (B : ℤ → Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))),
              (∀ (k : ℤ) (r : ZMod m), 0 ≤ k → k ≤ M → z r.val = ↑k → B k = β r) →
                ∀ (κ : ℝ),
                  (∀ (i : ℤ), 1 ≤ i → i ≤ M - 2 → B i - B (i - 1) + (B (i + 2) - B (i + 1)) = κ • (B (i + 1) - B i)) ↔
                    κ = 2
```

```text
'UniquePolytopes.Recurrence.chain_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `NeZero m` (instance)
  - `5 ≤ n` (named `hn`)
  - `5 ≤ m` (named `hm`)
  - `∀ (a b : ℕ), a < b → b < n → x a < x b` (named `hx`)
  - `∀ (a b : ℕ), a < b → b < m → z a < z b` (named `hz`)
  - `∀ w ∈ CC, PT4.PapForm.IsCap w` (named `hc`)
  - `PT4.PapForm.G2 n m x z CC` (named `g2`)
  - `PT4.PapForm.G3 n m x z CC` (named `g3`)
  - `PT4.PapForm.G4 n m x z CC` (named `g4`)
  - `PT4.PapForm.IsModel n m x z CC p` (named `hp`)
  - `PU6.IsPolytope q` (named `hq`)
  - `PU6.IsCombIso p q σ` (named `hσ`)
  - `∀ (k : ℤ), 0 ≤ k → k ≤ N → ∃ t < n, x t = ↑k` (named `hcol`)
  - `∀ (k : ℤ), 0 ≤ k → k ≤ M → ∃ r < m, z r = ↑k` (named `hrow`)
  - `∀ (i : ℤ), 1 ≤ i → i ≤ N - 2 → ∃ (j : ℝ), PaperU.HasCap n m x z CC (PaperU.fD (↑i) j) (PaperU.cD (↑i) j)` (named `hD`)
  - `∀ (i : ℤ), 2 ≤ i → i ≤ N - 2 → ∃ (j : ℝ), PaperU.HasCap n m x z CC (PaperU.fX (↑i) j) (PaperU.cX (↑i) j)` (named `hX`)
  - `∀ (j : ℤ), 1 ≤ j → j ≤ M - 2 → ∃ (i : ℝ), PaperU.HasCap n m x z CC (PaperU.fD' i ↑j) (PaperU.cD' i ↑j)` (named `hD'`)
  - `∀ (j : ℤ), 2 ≤ j → j ≤ M - 2 → ∃ (i : ℝ), PaperU.HasCap n m x z CC (PaperU.fX' i ↑j) (PaperU.cX' i ↑j)` (named `hX'`)
  - `4 ≤ c ∧ c ≤ N - 4` (named `hc4`)
  - `4 ≤ d ∧ d ≤ N - 4` (named `hd4`)
  - `8 ≤ c' ∧ c' ≤ M - 8` (named `hc8`)
  - `8 ≤ e ∧ e ≤ N - 8` (named `he8`)
  - `4 ≤ e' ∧ e' ≤ M - 4` (named `he4`)
  - `PaperU.HasCap n m x z CC (PaperU.fL1 ↑c ↑c') (PaperU.cL1 ↑c ↑c')` (named `hL1`)
  - `PaperU.HasCap n m x z CC (PaperU.fL2 ↑d ↑c') (PaperU.cL2 ↑d ↑c')` (named `hL2`)
  - `PaperU.HasCap n m x z CC (PaperU.fL3 ↑e ↑e') (PaperU.cL3 ↑e ↑e')` (named `hL3`)

**Lean theorem** `PT4.PapForm.prop_8_2_a` (file `Library/GridForms/Reduction.lean`):

```lean
theorem PT4.PapForm.prop_8_2_a {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set PT4.Arith.Ell} (hn : 5 ≤ n)
  (hm : 5 ≤ m) (g2 : PT4.PapForm.G2 n m x z CC) (g3 : PT4.PapForm.G3 n m x z CC) (g4 : PT4.PapForm.G4 n m x z CC)
  {p : PT4.PapForm.Nm n m CC → Fin 4 → ℝ} (hp : PT4.PapForm.IsModel n m x z CC p) {κ : Type} (q : κ → Fin 4 → ℝ)
  (hq : PU6.IsPolytope q) (σ : PT4.PapForm.Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ) :
  Module.finrank ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)) = 3 ∧
    Module.finrank ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)) = 3 ∧
      ∃ (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5) (o : PT4.PapForm.E5) (α :
        ZMod n → Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))) (β :
        ZMod m → Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))),
        PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ ∧
          PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) ψ o α β ∧
            PT4.PapForm.V8 (PT4.PapForm.Xq q σ) ⊓ PT4.PapForm.U8 (PT4.PapForm.Xq q σ) = ℝ ∙ o ∧
              PT4.PapForm.V8 (PT4.PapForm.Xq q σ) ⊔ PT4.PapForm.U8 (PT4.PapForm.Xq q σ) = ⊤
```

```text
'PT4.PapForm.prop_8_2_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `NeZero m` (instance)
  - `5 ≤ n` (named `hn`)
  - `5 ≤ m` (named `hm`)
  - `PT4.PapForm.G2 n m x z CC` (named `g2`)
  - `PT4.PapForm.G3 n m x z CC` (named `g3`)
  - `PT4.PapForm.G4 n m x z CC` (named `g4`)
  - `PT4.PapForm.IsModel n m x z CC p` (named `hp`)
  - `PU6.IsPolytope q` (named `hq`)
  - `PU6.IsCombIso p q σ` (named `hσ`)

**Definitions of the project:** [`UniquePolytopes.Conics.Recurrence`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-conics-recurrence), [`UniquePolytopes.KappaForced.side`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-kappaforced-side), [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapForm.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-papform-iscap), [`PT4.PapForm.G2`](VERIFY-DEFINITIONS.md#def-pt4-papform-g2), [`PT4.PapForm.G3`](VERIFY-DEFINITIONS.md#def-pt4-papform-g3), [`PT4.PapForm.G4`](VERIFY-DEFINITIONS.md#def-pt4-papform-g4), [`PT4.PapForm.Nm`](VERIFY-DEFINITIONS.md#def-pt4-papform-nm), [`PT4.PapForm.IsModel`](VERIFY-DEFINITIONS.md#def-pt4-papform-ismodel), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4.PapForm.E5`](VERIFY-DEFINITIONS.md#def-pt4-papform-e5), [`PT4.PapForm.CellForms8`](VERIFY-DEFINITIONS.md#def-pt4-papform-cellforms8), [`PT4.PapForm.Xq`](VERIFY-DEFINITIONS.md#def-pt4-papform-xq), [`PT4.PapForm.V8`](VERIFY-DEFINITIONS.md#def-pt4-papform-v8), [`PT4.PapForm.U8`](VERIFY-DEFINITIONS.md#def-pt4-papform-u8), [`PT4.PapForm.Centre8`](VERIFY-DEFINITIONS.md#def-pt4-papform-centre8), [`PaperU.HasCap`](VERIFY-DEFINITIONS.md#def-paperu-hascap), [`PaperU.fD`](VERIFY-DEFINITIONS.md#def-paperu-fd), [`PaperU.cD`](VERIFY-DEFINITIONS.md#def-paperu-cd), [`PaperU.fX`](VERIFY-DEFINITIONS.md#def-paperu-fx), [`PaperU.cX`](VERIFY-DEFINITIONS.md#def-paperu-cx), [`PaperU.fD'`](VERIFY-DEFINITIONS.md#def-paperu-fd-prime), [`PaperU.cD'`](VERIFY-DEFINITIONS.md#def-paperu-cd-prime), [`PaperU.fX'`](VERIFY-DEFINITIONS.md#def-paperu-fx-prime), [`PaperU.cX'`](VERIFY-DEFINITIONS.md#def-paperu-cx-prime), [`PaperU.fL1`](VERIFY-DEFINITIONS.md#def-paperu-fl1), [`PaperU.cL1`](VERIFY-DEFINITIONS.md#def-paperu-cl1), [`PaperU.fL2`](VERIFY-DEFINITIONS.md#def-paperu-fl2), [`PaperU.cL2`](VERIFY-DEFINITIONS.md#def-paperu-cl2), [`PaperU.fL3`](VERIFY-DEFINITIONS.md#def-paperu-fl3), [`PaperU.cL3`](VERIFY-DEFINITIONS.md#def-paperu-cl3), [`PT4.Cap.Cl`](VERIFY-DEFINITIONS.md#def-pt4-cap-cl), [`PT4.Lnk.Allowed`](VERIFY-DEFINITIONS.md#def-pt4-lnk-allowed), [`PT4.Lnk.Vx`](VERIFY-DEFINITIONS.md#def-pt4-lnk-vx), [`PT4.Lnk.P`](VERIFY-DEFINITIONS.md#def-pt4-lnk-p), [`PT4.PapForm.R5`](VERIFY-DEFINITIONS.md#def-pt4-papform-r5), [`PT4.PapForm.VV`](VERIFY-DEFINITIONS.md#def-pt4-papform-vv), [`PT4.PapForm.UU`](VERIFY-DEFINITIONS.md#def-pt4-papform-uu), [`PT4.PapForm.CellForms`](VERIFY-DEFINITIONS.md#def-pt4-papform-cellforms), [`PT4.PapForm.Centre42`](VERIFY-DEFINITIONS.md#def-pt4-papform-centre42).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `recurrence_parabola_polygon` WEAKER. The theorem has the recurrence and both values of `κ` for the two model sequences.
- Reader: `closed_polygon` SAME, for "the polygon closes up after `n` steps, and this forces `κ = 2cos(2π/n)`". It is for each `n ≥ 3` and each strictly convex `n`-gon with the recurrence. Convexity is the printed context (the polar polygon); without it the statement is false, because of the regular star polygons. The recurrence is a hypothesis, as in the sentence. Note of 30 December 2026: the reader saw an earlier wording of the sentence. The present one says that the polygon "closes up after $n$ steps and is convex", so it names the condition itself.
- Reader: `caps_force_two` WEAKER by itself, for "further caps force `κ = 2`". Missing part: that the facet forms `ψ`, the common point `o` and the points `α`, `β` exist for each polytope `Q` of the type; they are hypotheses. The library theorem `prop_8_2_a`, a part of Proposition 8.2, says that they exist for each such `Q`. The two theorems together give the printed clause. All caps, rims and ranges are those of Proposition 9.1.
- `caps_force_two` is derived from Proposition 9.1 (`prop_integer`), not from the equation `κ² = κ + 2` of the printed proof. It says that the recurrence holds with the number `κ` if and only if `κ = 2`, for the columns and for the rows.
- The step from the two families of parallel chords to the recurrence with one number `κ`: `parallels_give_recurrence` is this step for any points with the two families of parallel chords and with independent consecutive edge vectors. `closed_recurrence` is the closed polygon for each polytope `Q` with the face lattice of `P_{n,T}`: the polar points exist, and for all such points the recurrence holds with `κ` if and only if `κ = 2cos(2π/n)`. Its proof uses Lemma 5.2. `chain_recurrence` is the open chain for each `Q`: the data of Proposition 8.2 exist, and the recurrence holds with `κ` if and only if `κ = 2`.
- Reader: `parallels_give_recurrence` SAME; the independence of consecutive edge vectors is a hypothesis, which the paper has from convexity. `closed_recurrence` SAME, for the closed polygon. `chain_recurrence` SAME, for the open chain; that the polytopes of the paper meet its hypotheses on the caps is not a part of it.

### text of Section 1, the idea, and Section 13, Question 5: the conics

**Informal statement** (printed text):

> In general, if two consecutive edge vectors are independent, the points of such a sequence lie on an ellipse if $|\kappa|<2$, on a parabola if $\kappa=2$, and on a hyperbola if $\kappa>2$ [...].

**Status:** proved.

**Lean theorem** `UniquePolytopes.Conics.recurrence_conic` (file `UniquePolytopes/Remarks/ConicRecurrence.lean`):

```lean
theorem UniquePolytopes.Conics.recurrence_conic (κ : ℝ) (N : ℕ) (α : ℕ → ℝ × ℝ) (h : UniquePolytopes.Conics.Recurrence κ N α)
  (ind : LinearIndependent ℝ ![α 1 - α 0, α 2 - α 1]) :
  (|κ| < 2 → ∃ (C : Set (ℝ × ℝ)), UniquePolytopes.Conics.IsEllipse C ∧ ∀ i ≤ N, α i ∈ C) ∧
    (κ = 2 → ∃ (C : Set (ℝ × ℝ)), UniquePolytopes.Conics.IsParabola C ∧ ∀ i ≤ N, α i ∈ C) ∧
      (2 < κ → ∃ (C : Set (ℝ × ℝ)), UniquePolytopes.Conics.IsHyperbola C ∧ ∀ i ≤ N, α i ∈ C)
```

```text
'UniquePolytopes.Conics.recurrence_conic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Conics.Recurrence κ N α` (named `h`)
  - `LinearIndependent ℝ ![α 1 - α 0, α 2 - α 1]` (named `ind`)

**Definitions of the project:** [`UniquePolytopes.Conics.Recurrence`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-conics-recurrence), [`UniquePolytopes.Conics.IsEllipse`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-conics-isellipse), [`UniquePolytopes.Conics.IsParabola`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-conics-isparabola), [`UniquePolytopes.Conics.IsHyperbola`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-conics-ishyperbola).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME. `Recurrence` is in the entry before this one.
- The sequence is a finite chain of points whose first two edges are independent. This is the printed condition: by the recurrence the determinant of two consecutive edges is the same number along the chain. As in the paper, there is no statement for `κ ≤ -2`.
- Question 5 of Section 13 begins with a similar sentence. The question itself is open.

### text of Section 2: the labelled form implies the form without labels

**Informal statement** (printed text):

> This is the labelled form of the definition, as in [Adiprasito and Ziegler, Definition 2.0.1 and Section 5.1]. It implies the form without labels: any two polytopes of the type of $P$ are projectively equivalent.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.labelled_implies_unlabelled` (file `UniquePolytopes/Remarks/LabelledForm.lean`):

```lean
theorem UniquePolytopes.Text.labelled_implies_unlabelled {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ}
  (hu : PU6.ProjectivelyUnique v) {κ μ : Type} [Fintype κ] [Fintype μ] {w : κ → Fin d → ℝ} {u : μ → Fin d → ℝ}
  (hw : PU6.IsPolytope w) (hu' : PU6.IsPolytope u) (h : PU6.CombEquiv v w) (h' : PU6.CombEquiv v u) :
  PU6.ProjEquiv w u
```

```text
'UniquePolytopes.Text.labelled_implies_unlabelled' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.ProjectivelyUnique v` (named `hu`)
  - `PU6.IsPolytope w` (named `hw`)
  - `PU6.IsPolytope u` (named `hu'`)
  - `PU6.CombEquiv v w` (named `h`)
  - `PU6.CombEquiv v u` (named `h'`)

**Definitions of the project:** [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.CombEquiv`](VERIFY-DEFINITIONS.md#def-pu6-combequiv), [`PU6.ProjEquiv`](VERIFY-DEFINITIONS.md#def-pu6-projequiv).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME.

### text of Section 2: the form of a facet

**Informal statement** (printed text):

> The *form of a facet* is the linear form that is $0$ on the facet and positive at all other vertices. It is unique up to a positive factor.

**Status:** proved.

**Lean theorem** `UniquePolytopes.PrintedDefinitions.facetForms_unique` (file `UniquePolytopes/Remarks/Definitions.lean`):

```lean
theorem UniquePolytopes.PrintedDefinitions.facetForms_unique {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ}
  (hv : UniquePolytopes.Challenge.IsPolytope v) {b b' : UniquePolytopes.Challenge.Facet v → ℝ}
  {a a' : UniquePolytopes.Challenge.Facet v → Fin d → ℝ} (h : UniquePolytopes.Challenge.AreFacetForms v b a)
  (h' : UniquePolytopes.Challenge.AreFacetForms v b' a') :
  ∃ (k : UniquePolytopes.Challenge.Facet v → ℝ),
    (∀ (F : UniquePolytopes.Challenge.Facet v), 0 < k F) ∧
      (∀ (F : UniquePolytopes.Challenge.Facet v), b' F = k F * b F) ∧
        ∀ (F : UniquePolytopes.Challenge.Facet v), a' F = k F • a F
```

```text
'UniquePolytopes.PrintedDefinitions.facetForms_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)
  - `UniquePolytopes.Challenge.AreFacetForms v b a` (named `h`)
  - `UniquePolytopes.Challenge.AreFacetForms v b' a'` (named `h'`)

**Definitions of the project:** [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.Facet`](VERIFY.md#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.AreFacetForms`](VERIFY.md#def-uniquepolytopes-challenge-arefacetforms).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER. Every dimension `d`.
- `AreFacetForms v b a` says that, for each facet, the affine function with the numbers `b F` and `a F` is 0 on the facet and positive at all other vertices.

### (F1), (F2) in Section 2

**Informal statement** (printed text):

> (F1) Three different vertices of a polytope are linearly independent, because no line contains three vertices. (F2) Let $\psi,\psi'$ be the forms of two different facets, and let $x,y,z$ be three different vertices on both facets. Then $\ker\psi\cap\ker\psi'=\langle x,y,z\rangle$, because both sides have dimension $3$. So $\langle x,y,z\rangle$ contains every common vertex of the two facets.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.fact_F1` (file `UniquePolytopes/Remarks/ThreeFacts.lean`):

```lean
theorem UniquePolytopes.Text.fact_F1 {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : PU6.IsPolytope v) {i j k : ι}
  (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : LinearIndependent ℝ ![(1, v i), (1, v j), (1, v k)]
```

```text
'UniquePolytopes.Text.fact_F1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `i ≠ j` (named `hij`)
  - `i ≠ k` (named `hik`)
  - `j ≠ k` (named `hjk`)

**Lean theorem** `UniquePolytopes.Text.fact_F2` (file `UniquePolytopes/Remarks/ThreeFacts.lean`):

```lean
theorem UniquePolytopes.Text.fact_F2 {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : PU6.IsPolytope v) {F G : PT4Fin.Fct v}
  (hFG : F ≠ G) {ψ ψ' : Module.Dual ℝ (PT4Fin.Eh 4)} (h : UniquePolytopes.Text.IsFormOf v F ψ)
  (h' : UniquePolytopes.Text.IsFormOf v G ψ') {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
  (hi : i ∈ ↑F ∧ i ∈ ↑G) (hj : j ∈ ↑F ∧ j ∈ ↑G) (hk : k ∈ ↑F ∧ k ∈ ↑G) :
  LinearMap.ker ψ ⊓ LinearMap.ker ψ' = Submodule.span ℝ {(1, v i), (1, v j), (1, v k)} ∧
    ∀ l ∈ ↑F, l ∈ ↑G → (1, v l) ∈ Submodule.span ℝ {(1, v i), (1, v j), (1, v k)}
```

```text
'UniquePolytopes.Text.fact_F2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `F ≠ G` (named `hFG`)
  - `UniquePolytopes.Text.IsFormOf v F ψ` (named `h`)
  - `UniquePolytopes.Text.IsFormOf v G ψ'` (named `h'`)
  - `i ≠ j` (named `hij`)
  - `i ≠ k` (named `hik`)
  - `j ≠ k` (named `hjk`)
  - `i ∈ ↑F ∧ i ∈ ↑G` (named `hi`)
  - `j ∈ ↑F ∧ j ∈ ↑G` (named `hj`)
  - `k ∈ ↑F ∧ k ∈ ↑G` (named `hk`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4Fin.Fct`](VERIFY-DEFINITIONS.md#def-pt4fin-fct), [`PT4Fin.Eh`](VERIFY-DEFINITIONS.md#def-pt4fin-eh), [`UniquePolytopes.Text.IsFormOf`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-isformof), [`PU6.IsFace`](VERIFY-DEFINITIONS.md#def-pu6-isface), [`PT4Fin.hom`](VERIFY-DEFINITIONS.md#def-pt4fin-hom).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `fact_F1` STRONGER (every dimension `d`); `fact_F2` SAME. That the span in (F2) has dimension 3 follows with (F1).
- The file has also `fact_F3`, on the forms of three different facets. The paper does not print this statement.

### text of Section 3: the points v_t

**Informal statement** (printed text):

> The points $v_t$ are the vertices of the regular $n$-gon $\{y:a_t\cdot y\le1\text{ for all }t\}$, and its side on the line $a_t\cdot y=1$ is $[v_{t-1},v_t]$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.regular_polygon` (file `UniquePolytopes/Remarks/RegularPolygon.lean`):

```lean
theorem UniquePolytopes.Text.regular_polygon {n : ℕ} [NeZero n] (hn : 7 ≤ n) :
  (convexHull ℝ) (Set.range PT4.Lnk.v) = UniquePolytopes.Text.polygon n ∧
    Set.extremePoints ℝ (UniquePolytopes.Text.polygon n) = Set.range PT4.Lnk.v ∧
      (∀ (t : ZMod n),
          {y : Fin 2 → ℝ | y ∈ UniquePolytopes.Text.polygon n ∧ PT4.Lnk.a t ⬝ᵥ y = 1} =
            segment ℝ (PT4.Lnk.v (t - 1)) (PT4.Lnk.v t)) ∧
        Function.Injective PT4.Lnk.v ∧
          ∀ (t : ZMod n),
            PT4.Lnk.v t =
              (1 / Real.cos (Real.pi / ↑n)) •
                ![Real.cos (2 * Real.pi * ↑t.val / ↑n + Real.pi / ↑n),
                  Real.sin (2 * Real.pi * ↑t.val / ↑n + Real.pi / ↑n)]
```

```text
'UniquePolytopes.Text.regular_polygon' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `7 ≤ n` (named `hn`)

**Definitions of the project:** [`PT4.Lnk.v`](VERIFY-DEFINITIONS.md#def-pt4-lnk-v), [`UniquePolytopes.Text.polygon`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-polygon), [`PT4.Lnk.a`](VERIFY-DEFINITIONS.md#def-pt4-lnk-a).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER. All printed parts, for `n ≥ 7` in place of `n ≥ 42` prime to 5.

### Table 3.2, third column

**Informal statement** (printed text):

What the paper has there, in words (not a quotation): Table 3.2, "The caps of $P_{n,T}$": for each cap, the residue of the place, then the residues of the cells in the holes. $X(i,j)$: $0$; $-5,-1,0,1,5$. $X'(i,j)$: $8$; $3,7,8,9,13$. $D(i,j)$: $19$ and $22$; $19,20$ and $22,23$. $D'(i,j)$: $16$ and $31$; $11,16$ and $26,31$. $O(i,j)$ with $(i,j)\in T$: odd, from $37$ to $n-11$; the same.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.table_3_2` (file `UniquePolytopes/Remarks/CapTables.lean`):

```lean
theorem UniquePolytopes.Text.table_3_2 {n : ℕ} (hn : 42 ≤ n) (h5 : n.Coprime 5) (i j : ZMod n) :
  (UniquePolytopes.Text.residue (i, j) = 0 →
      UniquePolytopes.Text.holeResidues (PT4.Lnk.capPt PT4.Cap.Kind.X (i, j)) = {-5, -1, 0, 1, 5}) ∧
    (UniquePolytopes.Text.residue (i, j) = 8 →
        UniquePolytopes.Text.holeResidues (PT4.Lnk.capPt PT4.Cap.Kind.X' (i, j)) = {3, 7, 8, 9, 13}) ∧
      (UniquePolytopes.Text.residue (i, j) = 19 →
          UniquePolytopes.Text.holeResidues (PT4.Lnk.capPt PT4.Cap.Kind.D (i, j)) = {19, 20}) ∧
        (UniquePolytopes.Text.residue (i, j) = 22 →
            UniquePolytopes.Text.holeResidues (PT4.Lnk.capPt PT4.Cap.Kind.D (i, j)) = {22, 23}) ∧
          (UniquePolytopes.Text.residue (i, j) = 16 →
              UniquePolytopes.Text.holeResidues (PT4.Lnk.capPt PT4.Cap.Kind.D' (i, j)) = {11, 16}) ∧
            (UniquePolytopes.Text.residue (i, j) = 31 →
                UniquePolytopes.Text.holeResidues (PT4.Lnk.capPt PT4.Cap.Kind.D' (i, j)) = {26, 31}) ∧
              UniquePolytopes.Text.holeResidues (PT4.Lnk.capPt PT4.Cap.Kind.O (i, j)) =
                {UniquePolytopes.Text.residue (i, j)}
```

```text
'UniquePolytopes.Text.table_3_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `h5`)

**Definitions of the project:** [`UniquePolytopes.Text.residue`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-residue), [`UniquePolytopes.Text.holeResidues`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-holeresidues), [`PT4.Lnk.capPt`](VERIFY-DEFINITIONS.md#def-pt4-lnk-cappt), [`PT4.Cap.Kind`](VERIFY-DEFINITIONS.md#def-pt4-cap-kind).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME. The row for `O` holds for every residue.

### text of Section 3: (P1)

**Informal statement** (printed text):

> (P1) Each cell in the rim of a cap in $\mathcal C$ is open. By Lemma 3.1 it is adjacent to a cell in the hole of this cap and does not lie in this hole. So Lemma 3.2 applies.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.rim_open` (file `UniquePolytopes/Remarks/OpenCells.lean`):

```lean
theorem UniquePolytopes.Text.rim_open {n : ℕ} {S : Finset (PT4.Cap.Cl n)} (hn : 42 ≤ n) (hS : PT4.Lnk.Allowed S)
  {w : Fin 4 → ℝ} (hw : w ∈ PT4.PapForm.CapSet S) {s : PT4.Cap.Cl n} (h : PT4.PapForm.phi s w = 0) :
  PT4.PapForm.Open S s
```

```text
'UniquePolytopes.Text.rim_open' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `PT4.Lnk.Allowed S` (named `hS`)
  - `w ∈ PT4.PapForm.CapSet S` (named `hw`)
  - `PT4.PapForm.phi s w = 0` (named `h`)

**Definitions of the project:** [`PT4.Cap.Cl`](VERIFY-DEFINITIONS.md#def-pt4-cap-cl), [`PT4.Lnk.Allowed`](VERIFY-DEFINITIONS.md#def-pt4-lnk-allowed), [`PT4.PapForm.CapSet`](VERIFY-DEFINITIONS.md#def-pt4-papform-capset), [`PT4.PapForm.phi`](VERIFY-DEFINITIONS.md#def-pt4-papform-phi), [`PT4.PapForm.Open`](VERIFY-DEFINITIONS.md#def-pt4-papform-open).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER. It does not need that `n` is prime to 5.
- The notation is that of the next entry.

### text of Section 3: (P2), (P3), (P4)

**Informal statement** (printed text):

> (P2) Each column and each row has at least three open cells. By Lemma 3.2, every run of consecutive cells of a column that are not open lies in one hole, and so it has at most three cells. Hence at least $n/4$ cells of the column are open. The rows are similar.
>
> (P3) For each $i$ there are caps $D(i,\cdot)$ and $X(i,\cdot)$ in $\mathcal C$. For each $j$ there is an $i$ such that $D(i,j)$ and $D(i+3,j)$ are in $\mathcal C$. The same holds for $D',X'$ with the coordinates exchanged. Indeed, each residue occurs in every row, and it occurs in every column because $5$ is invertible modulo $n$. The residues of the two dominoes in one row satisfy $22=19+3$, and those of the two dominoes in one column satisfy $16=31-5\cdot3$.
>
> (P4) For each $i$ there is a row in which the cells of the columns $i$ and $i+1$ are both open. The same holds with rows and columns exchanged.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.fact_P2` (file `UniquePolytopes/Remarks/OpenCells.lean`):

```lean
theorem UniquePolytopes.Text.fact_P2 {n : ℕ} {S : Finset (PT4.Cap.Cl n)} (hn : 42 ≤ n) (h5 : n.Coprime 5)
  (hS : PT4.Lnk.Allowed S) :
  (∀ (t : ZMod n),
      3 ≤ {r : ZMod n | PT4.PapForm.Open S (t, r)}.ncard ∧ n ≤ 4 * {r : ZMod n | PT4.PapForm.Open S (t, r)}.ncard) ∧
    ∀ (r : ZMod n),
      3 ≤ {t : ZMod n | PT4.PapForm.Open S (t, r)}.ncard ∧ n ≤ 4 * {t : ZMod n | PT4.PapForm.Open S (t, r)}.ncard
```

```text
'UniquePolytopes.Text.fact_P2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `h5`)
  - `PT4.Lnk.Allowed S` (named `hS`)

**Lean theorem** `UniquePolytopes.Text.open_in_four` (file `UniquePolytopes/Remarks/OpenCells.lean`):

```lean
theorem UniquePolytopes.Text.open_in_four {n : ℕ} {S : Finset (PT4.Cap.Cl n)} (hn : 42 ≤ n) (h5 : n.Coprime 5)
  (hS : PT4.Lnk.Allowed S) (t r : ZMod n) :
  (PT4.PapForm.Open S (t, r) ∨
      PT4.PapForm.Open S (t, r + 1) ∨ PT4.PapForm.Open S (t, r + 2) ∨ PT4.PapForm.Open S (t, r + 3)) ∧
    (PT4.PapForm.Open S (t, r) ∨
      PT4.PapForm.Open S (t + 1, r) ∨ PT4.PapForm.Open S (t + 2, r) ∨ PT4.PapForm.Open S (t + 3, r))
```

```text
'UniquePolytopes.Text.open_in_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `h5`)
  - `PT4.Lnk.Allowed S` (named `hS`)

**Lean theorem** `UniquePolytopes.Text.fact_P3` (file `UniquePolytopes/Remarks/OpenCells.lean`):

```lean
theorem UniquePolytopes.Text.fact_P3 {n : ℕ} (h5 : n.Coprime 5) (S : Finset (PT4.Cap.Cl n)) :
  ((∀ (i : ZMod n),
        (∃ (j : ZMod n), PT4.Lnk.capPt PT4.Cap.Kind.D (i, j) ∈ PT4.PapForm.CapSet S) ∧
          ∃ (j : ZMod n), PT4.Lnk.capPt PT4.Cap.Kind.X (i, j) ∈ PT4.PapForm.CapSet S) ∧
      ∀ (j : ZMod n),
        ∃ (i : ZMod n),
          PT4.Lnk.capPt PT4.Cap.Kind.D (i, j) ∈ PT4.PapForm.CapSet S ∧
            PT4.Lnk.capPt PT4.Cap.Kind.D (i + 3, j) ∈ PT4.PapForm.CapSet S) ∧
    (∀ (j : ZMod n),
        (∃ (i : ZMod n), PT4.Lnk.capPt PT4.Cap.Kind.D' (i, j) ∈ PT4.PapForm.CapSet S) ∧
          ∃ (i : ZMod n), PT4.Lnk.capPt PT4.Cap.Kind.X' (i, j) ∈ PT4.PapForm.CapSet S) ∧
      ∀ (i : ZMod n),
        ∃ (j : ZMod n),
          PT4.Lnk.capPt PT4.Cap.Kind.D' (i, j) ∈ PT4.PapForm.CapSet S ∧
            PT4.Lnk.capPt PT4.Cap.Kind.D' (i, j + 3) ∈ PT4.PapForm.CapSet S
```

```text
'UniquePolytopes.Text.fact_P3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `n.Coprime 5` (named `h5`)

**Lean theorem** `UniquePolytopes.Text.fact_P4` (file `UniquePolytopes/Remarks/OpenCells.lean`):

```lean
theorem UniquePolytopes.Text.fact_P4 {n : ℕ} {S : Finset (PT4.Cap.Cl n)} (hn : 42 ≤ n) (h5 : n.Coprime 5)
  (hS : PT4.Lnk.Allowed S) :
  (∀ (i : ZMod n), ∃ (r : ZMod n), PT4.PapForm.Open S (i, r) ∧ PT4.PapForm.Open S (i + 1, r)) ∧
    ∀ (j : ZMod n), ∃ (t : ZMod n), PT4.PapForm.Open S (t, j) ∧ PT4.PapForm.Open S (t, j + 1)
```

```text
'UniquePolytopes.Text.fact_P4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `42 ≤ n` (named `hn`)
  - `n.Coprime 5` (named `h5`)
  - `PT4.Lnk.Allowed S` (named `hS`)

**Definitions of the project:** [`PT4.Cap.Cl`](VERIFY-DEFINITIONS.md#def-pt4-cap-cl), [`PT4.Lnk.Allowed`](VERIFY-DEFINITIONS.md#def-pt4-lnk-allowed), [`PT4.PapForm.Open`](VERIFY-DEFINITIONS.md#def-pt4-papform-open), [`PT4.PapForm.CapSet`](VERIFY-DEFINITIONS.md#def-pt4-papform-capset), [`PT4.Lnk.capPt`](VERIFY-DEFINITIONS.md#def-pt4-lnk-cappt), [`PT4.Cap.Kind`](VERIFY-DEFINITIONS.md#def-pt4-cap-kind).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `fact_P2` SAME. The printed reason, that a run of cells that are not open lies in one hole, is in the hand proof and is not a clause. `open_in_four` SAME, for "at most three cells". `fact_P3` STRONGER: only n prime to 5 is needed. `fact_P4` SAME.
- `Allowed S` says that `S` is a set `T` of the text, `CapSet S` is the set `C` of the caps, `capPt k (i,j)` is the cap of the kind `k` at the place `(i,j)`, and `Open S s` says that no cap of `C` is negative at the cell `s`.
- (P1) has its own entry above.

### text of Section 5, the proof of Lemma 5.2: star polygons

**Informal statement** (printed text):

> *Here convexity is needed*, since the points $a_{ht}$ of a star polygon satisfy all conditions of Lemma 5.1. By (5.1) all other points $\alpha_t$ lie on one side of the line $\alpha_0\alpha_1$. In a regular $n$-gon this holds only for two neighbouring vertices.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Star.star_parallel` (file `UniquePolytopes/Remarks/StarPolygon.lean`):

```lean
theorem UniquePolytopes.Star.star_parallel {n : ℕ} (hn : 5 ≤ n) {h : ℤ} (hh : IsCoprime h ↑n) (i : ℤ) :
  (UniquePolytopes.Star.P n h (i - 1) ≠ UniquePolytopes.Star.P n h (i + 2) ∧
      UniquePolytopes.Star.P n h i ≠ UniquePolytopes.Star.P n h (i + 1) ∧
        line[ℝ, UniquePolytopes.Star.P n h (i - 1), UniquePolytopes.Star.P n h (i + 2)].Parallel
          line[ℝ, UniquePolytopes.Star.P n h i, UniquePolytopes.Star.P n h (i + 1)]) ∧
    UniquePolytopes.Star.P n h (i - 2) ≠ UniquePolytopes.Star.P n h (i + 2) ∧
      UniquePolytopes.Star.P n h (i - 1) ≠ UniquePolytopes.Star.P n h (i + 1) ∧
        line[ℝ, UniquePolytopes.Star.P n h (i - 2), UniquePolytopes.Star.P n h (i + 2)].Parallel
          line[ℝ, UniquePolytopes.Star.P n h (i - 1), UniquePolytopes.Star.P n h (i + 1)]
```

```text
'UniquePolytopes.Star.star_parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `5 ≤ n` (named `hn`)
  - `IsCoprime h ↑n` (named `hh`)

**Lean theorem** `UniquePolytopes.Star.star_not_convex` (file `UniquePolytopes/Remarks/StarPolygon.lean`):

```lean
theorem UniquePolytopes.Star.star_not_convex {n : ℕ} {h : ℤ} (h2 : 2 ≤ h) (hn : h + 2 ≤ ↑n) :
  UniquePolytopes.Star.side (UniquePolytopes.Star.P n h 0) (UniquePolytopes.Star.P n h 1)
        (UniquePolytopes.Star.P n 1 1) <
      0 ∧
    0 <
      UniquePolytopes.Star.side (UniquePolytopes.Star.P n h 0) (UniquePolytopes.Star.P n h 1)
        (UniquePolytopes.Star.P n 1 (h + 1))
```

```text
'UniquePolytopes.Star.star_not_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 ≤ h` (named `h2`)
  - `h + 2 ≤ ↑n` (named `hn`)

**Definitions of the project:** [`UniquePolytopes.Star.P`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-star-p), [`UniquePolytopes.Star.side`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-star-side).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME for both theorems.
- `P n h t` is the point `a_{ht}`. `star_parallel` has all conditions of Lemma 5.1, for `n ≥ 5` and `h` prime to `n`.
- `star_not_convex`: for `2 ≤ h ≤ n-2` the vertices `a_1` and `a_{h+1}` are strictly on different sides of the line through `a_0` and `a_h`. A rotation gives the same for each other chord.

### text of Section 7: the first count, Theorem 1.2 with the exponent 1 in place of 4

**Informal statement** (printed text):

> In this section we count the polytopes $P_{n,T}$. This gives Theorem 1.2 with the exponent $1$ in place of $4$: *Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(1-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices, no two of them combinatorially equivalent.*

**Status:** proved.

**Lean theorem** `UniquePolytopes.thm_count` (file `UniquePolytopes/Statements.lean`):

```lean
theorem UniquePolytopes.thm_count (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
          ↑N ^ ((1 - ε) * ↑N) ≤ ↑K ∧
            (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
              ∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')
```

```text
'UniquePolytopes.thm_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PU6.CombEquiv`](VERIFY-DEFINITIONS.md#def-pu6-combequiv).

**Second proof** `ShortProofs.Count.thm_count_short` (file `UniquePolytopes/ShortProofs/Count.lean`):

```lean
theorem ShortProofs.Count.thm_count_short (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
          ↑N ^ ((1 - ε) * ↑N) ≤ ↑K ∧
            (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
              ∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')
```

```text
'ShortProofs.Count.thm_count_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `thm_count_short` SAME, for this statement, which is also that of `thm_count`.
- The proof of `thm_count` in `Library/` is not the printed one. It takes the polytopes of Remark 1.3 (b), whose exponent is larger.
- Second proof: `ShortProofs.Count.thm_count_short` in `ShortProofs/Count.lean`, with the same statement. It follows the printed proof, with the polytopes `P_{n,T}` and their pyramids. An explicit threshold takes the place of the term `o(1)`.

### text of Section 7: Steps 1 to 4 of the proof of Proposition 7.1

**Informal statement** (printed text):

> *Step 1. If $w\ne v$ is a vertex such that no proper face of $P$ contains $v$ and $w$, then $v$ satisfies (7.1).* [...]
>
> *Step 2. If $P$ is projectively unique and $v$ satisfies (7.1), then $P^v$ is projectively unique.* [...] The faces of $P^v$ that contain $(x_v,1)$ correspond to the faces of $P$ [...]
>
> *Step 3. If $P$ is not a pyramid and $v$ satisfies (7.1), then the vertex $(x_v,1)$ of $P^v$ satisfies (7.1) too.* [...]
>
> *Step 4. No proper face of $P_{n,T}$ contains $v_0$ and $v_2$, and $P_{n,T}$ is not a pyramid.*

**Status:** proved.

**Lean theorem** `UniquePolytopes.Strength.Split.rig_of_far` (file `UniquePolytopes/Remarks/NonPyramids.lean`):

```lean
theorem UniquePolytopes.Strength.Split.rig_of_far {ι E : Type} [AddCommGroup E] [_root_.Module ℝ E] {x : ι → E}
  (h : PU6.HPoly x) {v w : ι} (hw : w ≠ v)
  (far : ∀ (H : Module.Dual ℝ E), (∀ (i : ι), 0 ≤ H (x i)) → H (x v) = 0 → H (x w) = 0 → ∀ (i : ι), H (x i) = 0) :
  UniquePolytopes.Strength.Split.Rig x v
```

```text
'UniquePolytopes.Strength.Split.rig_of_far' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.HPoly x` (named `h`)
  - `w ≠ v` (named `hw`)
  - `∀ (H : Module.Dual ℝ E), (∀ (i : ι), 0 ≤ H (x i)) → H (x v) = 0 → H (x w) = 0 → ∀ (i : ι), H (x i) = 0` (named `far`)

**Lean theorem** `UniquePolytopes.Strength.Split.HPU_spl` (file `UniquePolytopes/Remarks/NonPyramids.lean`):

```lean
theorem UniquePolytopes.Strength.Split.HPU_spl {ι E : Type} [AddCommGroup E] [_root_.Module ℝ E] [DecidableEq ι]
  [FiniteDimensional ℝ E] {x : ι → E} (hp : PU6.HPoly x) (h : PU6.HPU x) {v : ι}
  (hr : UniquePolytopes.Strength.Split.Rig x v) : PU6.HPU (UniquePolytopes.Strength.Split.spl x v)
```

```text
'UniquePolytopes.Strength.Split.HPU_spl' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `FiniteDimensional ℝ E` (instance)
  - `PU6.HPoly x` (named `hp`)
  - `PU6.HPU x` (named `h`)
  - `UniquePolytopes.Strength.Split.Rig x v` (named `hr`)

**Lean theorem** `UniquePolytopes.Strength.Split.link` (file `UniquePolytopes/Remarks/NonPyramidCount.lean`):

```lean
theorem UniquePolytopes.Strength.Split.link {ι E : Type} [AddCommGroup E] [_root_.Module ℝ E] [DecidableEq ι] (x : ι → E)
  (v : ι) (Z : Set ι) :
  UniquePolytopes.Strength.Split.HFace x Z ↔
    UniquePolytopes.Strength.Split.HFace (UniquePolytopes.Strength.Split.spl x v)
      (insert (some v) (UniquePolytopes.Strength.Split.nm v '' Z))
```

```text
'UniquePolytopes.Strength.Split.link' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Strength.Split.Rig_spl` (file `UniquePolytopes/Remarks/NonPyramids.lean`):

```lean
theorem UniquePolytopes.Strength.Split.Rig_spl {ι E : Type} [AddCommGroup E] [_root_.Module ℝ E] [DecidableEq ι] {x : ι → E}
  (h : PU6.HPoly x) (hn : UniquePolytopes.Strength.Split.Np x) {v : ι} (hr : UniquePolytopes.Strength.Split.Rig x v) :
  UniquePolytopes.Strength.Split.Rig (UniquePolytopes.Strength.Split.spl x v) (some v)
```

```text
'UniquePolytopes.Strength.Split.Rig_spl' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.HPoly x` (named `h`)
  - `UniquePolytopes.Strength.Split.Np x` (named `hn`)
  - `UniquePolytopes.Strength.Split.Rig x v` (named `hr`)

**Lean theorem** `UniquePolytopes.Strength.Split.far` (file `UniquePolytopes/Remarks/NonPyramids.lean`):

```lean
theorem UniquePolytopes.Strength.Split.far {n : ℕ} [NeZero n] {κ : Type} (hn : 42 ≤ n) (z : κ → PT4.Cap.Cl n)
  (H : Module.Dual ℝ PT4.Cap.E5) (hH : ∀ (a : PT4.Lnk.Vx n κ), 0 ≤ H (PT4.Lnk.vx z a))
  (h0 : H (PT4.Lnk.vx z (Sum.inl (Sum.inl 0))) = 0) (h2 : H (PT4.Lnk.vx z (Sum.inl (Sum.inl ↑2))) = 0)
  (a : PT4.Lnk.Vx n κ) : H (PT4.Lnk.vx z a) = 0
```

```text
'UniquePolytopes.Strength.Split.far' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `42 ≤ n` (named `hn`)
  - `∀ (a : PT4.Lnk.Vx n κ), 0 ≤ H (PT4.Lnk.vx z a)` (named `hH`)
  - `H (PT4.Lnk.vx z (Sum.inl (Sum.inl 0))) = 0` (named `h0`)
  - `H (PT4.Lnk.vx z (Sum.inl (Sum.inl ↑2))) = 0` (named `h2`)

**Lean theorem** `UniquePolytopes.Strength.Split.np` (file `UniquePolytopes/Remarks/NonPyramids.lean`):

```lean
theorem UniquePolytopes.Strength.Split.np {n : ℕ} [NeZero n] {κ : Type} (hn : 42 ≤ n) (z : κ → PT4.Cap.Cl n) :
  UniquePolytopes.Strength.Split.Np (PT4.Lnk.vx z)
```

```text
'UniquePolytopes.Strength.Split.np' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `42 ≤ n` (named `hn`)

**Lean theorem** `UniquePolytopes.FaceCondition.hpu_iff` (file `UniquePolytopes/Remarks/FaceCondition.lean`):

```lean
theorem UniquePolytopes.FaceCondition.hpu_iff {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : PU6.IsPolytope v) :
  (PU6.HPU fun (i : ι) ↦ (1, v i)) ↔ PU6.ProjectivelyUnique v
```

```text
'UniquePolytopes.FaceCondition.hpu_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)

**Definitions of the project:** [`PU6.HPoly`](VERIFY-DEFINITIONS.md#def-pu6-hpoly), [`UniquePolytopes.Strength.Split.Rig`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-strength-split-rig), [`PU6.HPU`](VERIFY-DEFINITIONS.md#def-pu6-hpu), [`UniquePolytopes.Strength.Split.spl`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-strength-split-spl), [`UniquePolytopes.Strength.Split.HFace`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-strength-split-hface), [`UniquePolytopes.Strength.Split.nm`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-strength-split-nm), [`UniquePolytopes.Strength.Split.Np`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-strength-split-np), [`PT4.Cap.Cl`](VERIFY-DEFINITIONS.md#def-pt4-cap-cl), [`PT4.Cap.E5`](VERIFY-DEFINITIONS.md#def-pt4-cap-e5), [`PT4.Lnk.Vx`](VERIFY-DEFINITIONS.md#def-pt4-lnk-vx), [`PT4.Lnk.vx`](VERIFY-DEFINITIONS.md#def-pt4-lnk-vx), [`PT4.Lnk.Cp`](VERIFY-DEFINITIONS.md#def-pt4-lnk-cp), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `rig_of_far` (Step 1) STRONGER. `HPU_spl` (Step 2) SAME. `link` (Step 2, the faces of `P^v` that contain `(x_v,1)`) STRONGER; in these faces `(x_v,-1)` has the place of `v`. `Rig_spl` (Step 3) STRONGER. `far` and `np` (Step 4) STRONGER: `n` prime to 5 is not needed, and `T` is any family of places.
- `spl x v` is the family of the vectors of `P^v`: `none` is `(x_v,-1)`, and `some v` is `(x_v,1)`. `Rig x v` is the condition (7.1), and `Np x` says that the vectors without any one of them span the space. `vx z` is the family of the vectors of `P_{n,T}`, up to positive factors.
- `HPU x` ("projectively unique") asks only that each face of `P` goes to a face of the other family. For polytopes this is equal to the printed definition: `hpu_iff`, in every dimension. The reason is `same_faces`: if each face of a first family is a face of a second one of the same dimension, then the two have the same faces. The proof is by induction on the dimension and does not use flags.
- Reader: `hpu_iff` SAME as the printed definition of projective uniqueness, on its right side; the face condition and the equivalence are not printed. `same_faces` DIFFERENT: the paper does not print this statement; it supports `hpu_iff`, and no printed clause is credited to it.
- The steps alone do not give Proposition 7.1. Its theorems are in the entry on that proposition.

### (8.2)

**Informal statement** (printed text):

> A cap is rigid if its rim contains the four cells $\{x,x'\}\times\{z,z'\}$ with $x\ne x'$, $z\ne z'$, and one more cell that is not in the columns $x,x'$ or not in the rows $z,z'$. (8.2)

**Status:** proved.

**Lean theorem** `PT4.PapForm.rigid_crit` (file `Library/GridForms/Grid.lean`):

```lean
theorem PT4.PapForm.rigid_crit {n m : ℕ} {x z : ℕ → ℝ} {w : PT4.Arith.Ell} (hw : PT4.PapForm.IsCap w) {t t' r r' a b : ℕ}
  (ht : t < n) (ht' : t' < n) (hr : r < m) (hr' : r' < m) (ha : a < n) (hb : b < m) (nx : x t ≠ x t')
  (nz : z r ≠ z r') (h1 : w.F (x t) (z r) = 0) (h2 : w.F (x t) (z r') = 0) (h3 : w.F (x t') (z r) = 0)
  (h4 : w.F (x t') (z r') = 0) (h5 : w.F (x a) (z b) = 0) (off : x a ≠ x t ∧ x a ≠ x t' ∨ z b ≠ z r ∧ z b ≠ z r') :
  PT4.PapForm.Rigid n m x z w
```

```text
'PT4.PapForm.rigid_crit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapForm.IsCap w` (named `hw`)
  - `t < n` (named `ht`)
  - `t' < n` (named `ht'`)
  - `r < m` (named `hr`)
  - `r' < m` (named `hr'`)
  - `a < n` (named `ha`)
  - `b < m` (named `hb`)
  - `x t ≠ x t'` (named `nx`)
  - `z r ≠ z r'` (named `nz`)
  - `w.F (x t) (z r) = 0` (named `h1`)
  - `w.F (x t) (z r') = 0` (named `h2`)
  - `w.F (x t') (z r) = 0` (named `h3`)
  - `w.F (x t') (z r') = 0` (named `h4`)
  - `w.F (x a) (z b) = 0` (named `h5`)
  - `x a ≠ x t ∧ x a ≠ x t' ∨ z b ≠ z r ∧ z b ≠ z r'` (named `off`)

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapForm.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-papform-iscap), [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f), [`PT4.PapForm.Rigid`](VERIFY-DEFINITIONS.md#def-pt4-papform-rigid).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER. The numbers of the columns and of the rows need not be increasing, and there need not be five of them.

### text of Section 8, after Lemma 8.1

**Informal statement** (printed text):

> If (G1) and (G2) hold and all caps in $\mathcal C$ are rigid, then we can take for $S$ the values at the open cells. Two caps with disjoint holes that are not empty are not proportional, since the factor would be positive and the holes would be equal. In this case we write $P(\mathcal C)$ for the polytope. Its type is determined by the columns, the rows and $\mathcal C$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.grid_polytope` (file `UniquePolytopes/Remarks/GridPolytope.lean`):

```lean
theorem UniquePolytopes.Text.grid_polytope {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set PT4.Arith.Ell} (hn : 5 ≤ n)
  (hm : 5 ≤ m) (hx : ∀ (a b : ℕ), a < b → b < n → x a < x b) (hz : ∀ (a b : ℕ), a < b → b < m → z a < z b)
  (fin : CC.Finite) (hc : ∀ w ∈ CC, PT4.PapForm.IsCap w) (g1 : PT4.PapForm.G1 n m x z CC)
  (g2 : PT4.PapForm.G2 n m x z CC) (rig : ∀ w ∈ CC, PT4.PapForm.Rigid n m x z w) :
  (have S :=
      {ψ : Module.Dual ℝ (Fin 5 → ℝ) |
        ∃ (t : ℕ) (r : ℕ),
          t < n ∧ r < m ∧ PT4.PapForm.OpenC x z CC t r ∧ ψ = UniquePolytopes.Text.valueAt (x t) (z r)};
    S.Finite ∧
      (∀ ψ ∈ S, ∀ (y : PT4.PapForm.Nm n m CC), 0 ≤ ψ (PT4.PapForm.vec8 n m x z CC y)) ∧
        ∀ w ∈ CC, ⨅ ψ ∈ {ψ : Module.Dual ℝ (Fin 5 → ℝ) | ψ ∈ S ∧ ψ w.vec = 0}, LinearMap.ker ψ = ℝ ∙ w.vec) ∧
    (∃ (p : PT4.PapForm.Nm n m CC → Fin 4 → ℝ),
        PT4.PapForm.IsModel n m x z CC p ∧
          Function.Injective p ∧ Nat.card (PT4.PapForm.Nm n m CC) = n + m + CC.ncard) ∧
      ∀ (p q : PT4.PapForm.Nm n m CC → Fin 4 → ℝ),
        PT4.PapForm.IsModel n m x z CC p →
          PT4.PapForm.IsModel n m x z CC q →
            PU6.IsProjIso p q (Equiv.refl (PT4.PapForm.Nm n m CC)) ∧
              PU6.IsCombIso p q (Equiv.refl (PT4.PapForm.Nm n m CC))
```

```text
'UniquePolytopes.Text.grid_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `NeZero m` (instance)
  - `5 ≤ n` (named `hn`)
  - `5 ≤ m` (named `hm`)
  - `∀ (a b : ℕ), a < b → b < n → x a < x b` (named `hx`)
  - `∀ (a b : ℕ), a < b → b < m → z a < z b` (named `hz`)
  - `CC.Finite` (named `fin`)
  - `∀ w ∈ CC, PT4.PapForm.IsCap w` (named `hc`)
  - `PT4.PapForm.G1 n m x z CC` (named `g1`)
  - `PT4.PapForm.G2 n m x z CC` (named `g2`)
  - `∀ w ∈ CC, PT4.PapForm.Rigid n m x z w` (named `rig`)

**Lean theorem** `UniquePolytopes.Text.disjoint_holes_not_proportional` (file `UniquePolytopes/Remarks/DisjointHoles.lean`):

```lean
theorem UniquePolytopes.Text.disjoint_holes_not_proportional {n m : ℕ} {x z : ℕ → ℝ} {w w' : PT4.Arith.Ell}
  (hw : PT4.PapForm.IsCap w) (hw' : PT4.PapForm.IsCap w') (h : (UniquePolytopes.Text.holeOf n m x z w).Nonempty)
  (h' : (UniquePolytopes.Text.holeOf n m x z w').Nonempty)
  (hd : Disjoint (UniquePolytopes.Text.holeOf n m x z w) (UniquePolytopes.Text.holeOf n m x z w')) :
  (¬∃ (k : ℝ), ∀ (a b : ℝ), w'.F a b = k * w.F a b) ∧ ¬∃ (k : ℝ), ∀ (a b : ℝ), w.F a b = k * w'.F a b
```

```text
'UniquePolytopes.Text.disjoint_holes_not_proportional' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapForm.IsCap w` (named `hw`)
  - `PT4.PapForm.IsCap w'` (named `hw'`)
  - `(UniquePolytopes.Text.holeOf n m x z w).Nonempty` (named `h`)
  - `(UniquePolytopes.Text.holeOf n m x z w').Nonempty` (named `h'`)
  - `Disjoint (UniquePolytopes.Text.holeOf n m x z w) (UniquePolytopes.Text.holeOf n m x z w')` (named `hd`)

**Lean theorem** `UniquePolytopes.Text.not_proportional` (file `UniquePolytopes/Remarks/GridPolytope.lean`):

```lean
theorem UniquePolytopes.Text.not_proportional {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set PT4.Arith.Ell}
  (hc : ∀ w ∈ CC, PT4.PapForm.IsCap w) (g1 : PT4.PapForm.G1 n m x z CC) (w : PT4.Arith.Ell) :
  w ∈ CC → ∀ w' ∈ CC, w ≠ w' → ∀ (k : ℝ), w'.vec ≠ k • w.vec
```

```text
'UniquePolytopes.Text.not_proportional' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `NeZero m` (instance)
  - `∀ w ∈ CC, PT4.PapForm.IsCap w` (named `hc`)
  - `PT4.PapForm.G1 n m x z CC` (named `g1`)
  - `w ∈ CC`
  - `w' ∈ CC`
  - `w ≠ w'`

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapForm.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-papform-iscap), [`PT4.PapForm.G1`](VERIFY-DEFINITIONS.md#def-pt4-papform-g1), [`PT4.PapForm.G2`](VERIFY-DEFINITIONS.md#def-pt4-papform-g2), [`PT4.PapForm.Rigid`](VERIFY-DEFINITIONS.md#def-pt4-papform-rigid), [`PT4.PapForm.OpenC`](VERIFY-DEFINITIONS.md#def-pt4-papform-openc), [`UniquePolytopes.Text.valueAt`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-valueat), [`PT4.PapForm.Nm`](VERIFY-DEFINITIONS.md#def-pt4-papform-nm), [`PT4.PapForm.vec8`](VERIFY-DEFINITIONS.md#def-pt4-papform-vec8), [`PT4.Arith.Ell.vec`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-vec), [`PT4.PapForm.IsModel`](VERIFY-DEFINITIONS.md#def-pt4-papform-ismodel), [`PU6.IsProjIso`](VERIFY-DEFINITIONS.md#def-pu6-isprojiso), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`UniquePolytopes.Text.holeOf`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-holeof), [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `grid_polytope` SAME; `disjoint_holes_not_proportional`, the second sentence, SAME.
- `not_proportional` (file `Remarks/GridPolytope.lean`) is the second sentence for caps with (G1). Reader: WEAKER, for this reason.
- Two polytopes for the same data have the same type; `grid_polytope` proves also that they are projectively equivalent.

### text of Section 8, after Proposition 8.2: (8.4), an open cell of the second kind, and (8.5)

**Informal statement** (printed text):

> Let $w$ be a vertex of $Q$ that belongs to a cap, and let $f,g$ be its functions in (5.2). Then
>
> $$f(\alpha_t)+g(\beta_r)=0\ \text{at the open rim cells of }w,\qquad f(\alpha_t)+g(\beta_r)>0\ \text{at the other open cells}. \qquad (8.4)$$
>
> There is an open cell of the second kind. Indeed, the function of the cap is not $0$, and by (G2) the values at the open cells have the common kernel $0$; see the beginning of the proof of Lemma 8.1. So in $P$, and hence in $Q$, some facet of an open cell does not contain this vertex.
>
> [...] if the rim of a cap has open cells in three different rows and in three different columns, then its functions $f$ and $g$ are not constant. (8.5)

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.cap_values` (file `UniquePolytopes/Remarks/CapFunctions.lean`):

```lean
theorem UniquePolytopes.Text.cap_values {n m : ℕ} {x z : ℕ → ℝ} {CC : Set PT4.Arith.Ell} {κ : Type} (q : κ → Fin 4 → ℝ)
  (σ : PT4.PapForm.Nm n m CC ≃ κ) (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5)
  (hψ : PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ) (o : PT4.PapForm.E5)
  (α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)))
  (β : ZMod m → Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)))
  (C : PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) ψ o α β) (w : ↑CC) (y : ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)))
  (y' : ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))) (e : PT4.PapForm.Xq q σ (Sum.inr (Sum.inr w)) = ↑y + ↑y') (t : ZMod n)
  (r : ZMod m) (ok : PT4.PapForm.OpenC x z CC t.val r.val) :
  ((↑w).F (x t.val) (z r.val) = 0 → (α t) y + (β r) y' = 0) ∧
    ((↑w).F (x t.val) (z r.val) ≠ 0 → 0 < (α t) y + (β r) y')
```

```text
'UniquePolytopes.Text.cap_values' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ` (named `hψ`)
  - `PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) ψ o α β` (named `C`)
  - `PT4.PapForm.Xq q σ (Sum.inr (Sum.inr w)) = ↑y + ↑y'` (named `e`)
  - `PT4.PapForm.OpenC x z CC t.val r.val` (named `ok`)

**Lean theorem** `UniquePolytopes.Text.second_kind` (file `UniquePolytopes/Remarks/CapFunctions.lean`):

```lean
theorem UniquePolytopes.Text.second_kind {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set PT4.Arith.Ell} (hn : 5 ≤ n)
  (hx : ∀ (a b : ℕ), a < b → b < n → x a < x b) (hz : ∀ (a b : ℕ), a < b → b < m → z a < z b)
  (hc : ∀ w ∈ CC, PT4.PapForm.IsCap w) (g2 : PT4.PapForm.G2 n m x z CC) {κ : Type} (q : κ → Fin 4 → ℝ)
  (σ : PT4.PapForm.Nm n m CC ≃ κ) (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5)
  (hψ : PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ) (w : ↑CC) :
  ∃ (t : ZMod n) (r : ZMod m),
    PT4.PapForm.OpenC x z CC t.val r.val ∧
      (↑w).F (x t.val) (z r.val) ≠ 0 ∧ 0 < (ψ t r) (PT4.PapForm.Xq q σ (Sum.inr (Sum.inr w)))
```

```text
'UniquePolytopes.Text.second_kind' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `NeZero m` (instance)
  - `5 ≤ n` (named `hn`)
  - `∀ (a b : ℕ), a < b → b < n → x a < x b` (named `hx`)
  - `∀ (a b : ℕ), a < b → b < m → z a < z b` (named `hz`)
  - `∀ w ∈ CC, PT4.PapForm.IsCap w` (named `hc`)
  - `PT4.PapForm.G2 n m x z CC` (named `g2`)
  - `PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ` (named `hψ`)

**Lean theorem** `UniquePolytopes.Text.not_constant` (file `UniquePolytopes/Remarks/CapFunctions.lean`):

```lean
theorem UniquePolytopes.Text.not_constant {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set PT4.Arith.Ell} (hn : 5 ≤ n)
  (hm : 5 ≤ m) (hx : ∀ (a b : ℕ), a < b → b < n → x a < x b) (hz : ∀ (a b : ℕ), a < b → b < m → z a < z b)
  (hc : ∀ w ∈ CC, PT4.PapForm.IsCap w) (g2 : PT4.PapForm.G2 n m x z CC) (g3 : PT4.PapForm.G3 n m x z CC)
  (g4 : PT4.PapForm.G4 n m x z CC) {p : PT4.PapForm.Nm n m CC → Fin 4 → ℝ} (hp : PT4.PapForm.IsModel n m x z CC p)
  {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : PT4.PapForm.Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ)
  (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5) (hψ : PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ)
  (o : PT4.PapForm.E5) (α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)))
  (β : ZMod m → Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ)))
  (C : PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) ψ o α β) (w : ↑CC) (y : ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ)))
  (y' : ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))) (e : PT4.PapForm.Xq q σ (Sum.inr (Sum.inr w)) = ↑y + ↑y') :
  ((∃ (t : Fin 3 → ZMod n) (r : Fin 3 → ZMod m),
        Function.Injective r ∧
          ∀ (k : Fin 3), PT4.PapForm.OpenC x z CC (t k).val (r k).val ∧ (↑w).F (x (t k).val) (z (r k).val) = 0) →
      ¬∃ (c : ℝ), ∀ (a : Module.Dual ℝ ↥(PT4.PapForm.V8 (PT4.PapForm.Xq q σ))), a ⟨o, C.oV⟩ = 1 → a y = c) ∧
    ((∃ (t : Fin 3 → ZMod n) (r : Fin 3 → ZMod m),
        Function.Injective t ∧
          ∀ (k : Fin 3), PT4.PapForm.OpenC x z CC (t k).val (r k).val ∧ (↑w).F (x (t k).val) (z (r k).val) = 0) →
      ¬∃ (c : ℝ), ∀ (b : Module.Dual ℝ ↥(PT4.PapForm.U8 (PT4.PapForm.Xq q σ))), b ⟨o, C.oU⟩ = 1 → b y' = c)
```

```text
'UniquePolytopes.Text.not_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `NeZero m` (instance)
  - `5 ≤ n` (named `hn`)
  - `5 ≤ m` (named `hm`)
  - `∀ (a b : ℕ), a < b → b < n → x a < x b` (named `hx`)
  - `∀ (a b : ℕ), a < b → b < m → z a < z b` (named `hz`)
  - `∀ w ∈ CC, PT4.PapForm.IsCap w` (named `hc`)
  - `PT4.PapForm.G2 n m x z CC` (named `g2`)
  - `PT4.PapForm.G3 n m x z CC` (named `g3`)
  - `PT4.PapForm.G4 n m x z CC` (named `g4`)
  - `PT4.PapForm.IsModel n m x z CC p` (named `hp`)
  - `PU6.IsPolytope q` (named `hq`)
  - `PU6.IsCombIso p q σ` (named `hσ`)
  - `PT4.PapForm.CellForms8 x z (PT4.PapForm.Xq q σ) ψ` (named `hψ`)
  - `PT4.PapForm.Centre8 x z (PT4.PapForm.Xq q σ) ψ o α β` (named `C`)
  - `PT4.PapForm.Xq q σ (Sum.inr (Sum.inr w)) = ↑y + ↑y'` (named `e`)

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapForm.Nm`](VERIFY-DEFINITIONS.md#def-pt4-papform-nm), [`PT4.PapForm.E5`](VERIFY-DEFINITIONS.md#def-pt4-papform-e5), [`PT4.PapForm.CellForms8`](VERIFY-DEFINITIONS.md#def-pt4-papform-cellforms8), [`PT4.PapForm.Xq`](VERIFY-DEFINITIONS.md#def-pt4-papform-xq), [`PT4.PapForm.V8`](VERIFY-DEFINITIONS.md#def-pt4-papform-v8), [`PT4.PapForm.U8`](VERIFY-DEFINITIONS.md#def-pt4-papform-u8), [`PT4.PapForm.Centre8`](VERIFY-DEFINITIONS.md#def-pt4-papform-centre8), [`PT4.PapForm.OpenC`](VERIFY-DEFINITIONS.md#def-pt4-papform-openc), [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f), [`PT4.PapForm.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-papform-iscap), [`PT4.PapForm.G2`](VERIFY-DEFINITIONS.md#def-pt4-papform-g2), [`PT4.PapForm.G3`](VERIFY-DEFINITIONS.md#def-pt4-papform-g3), [`PT4.PapForm.G4`](VERIFY-DEFINITIONS.md#def-pt4-papform-g4), [`PT4.PapForm.IsModel`](VERIFY-DEFINITIONS.md#def-pt4-papform-ismodel), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `cap_values` SAME, for given cell forms and a given centre; in the paper they come from Proposition 8.2. `second_kind` STRONGER: of the conditions on the grid it uses only (G2). `not_constant` STRONGER: each half is stated alone. The two halves together give (8.5).
- The hypotheses are those of Proposition 8.2 (`prop_reduction`). `Xq q σ (.inr (.inr w))` is the vector `(1, vertex)` of `Q` with the name of the cap `w`, and `OpenC` says that a cell is open. The vector is `y + y'` with `y` in `V` and `y'` in `U`; its functions are `f(α) = α(y)` and `g(β) = β(y')`.
- "`f` is constant" is: there is `c` with `α(y) = c` for all linear forms `α` on `V` with `α(o) = 1`.

### Table 9.1

**Informal statement** (printed text):

What the paper has there, in words (not a quotation): Table 9.1, "Caps on the integer points": for each of the caps $D,D',X,X',L_1,L_2,L_3$, the function and the cells in the rim. For example $D(i,j)$: $\frac12(x-i)(x-i-1)+(z-j)^2-1$; $(i,j\pm1),(i+1,j\pm1),(i-1,j),(i+2,j)$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.table_9_1` (file `UniquePolytopes/Remarks/CapTables.lean`):

```lean
theorem UniquePolytopes.Text.table_9_1 (i j x z : ℤ) :
  (PaperU.fD ↑i ↑j ↑x ↑z = 0 ↔ (x - i, z - j) ∈ [(0, 1), (0, -1), (1, 1), (1, -1), (-1, 0), (2, 0)]) ∧
    (PaperU.fD' ↑i ↑j ↑x ↑z = 0 ↔ (x - i, z - j) ∈ [(1, 0), (-1, 0), (1, 1), (-1, 1), (0, -1), (0, 2)]) ∧
      (PaperU.fX ↑i ↑j ↑x ↑z = 0 ↔ (x - i, z - j) ∈ [(1, 1), (1, -1), (-1, 1), (-1, -1), (2, 0), (-2, 0)]) ∧
        (PaperU.fX' ↑i ↑j ↑x ↑z = 0 ↔ (x - i, z - j) ∈ [(1, 1), (1, -1), (-1, 1), (-1, -1), (0, 2), (0, -2)]) ∧
          (PaperU.fL1 ↑i ↑j ↑x ↑z = 0 ↔
              (x - i, z - j) ∈
                [(0, 8), (0, -8), (1, 7), (1, -7), (-1, 7), (-1, -7), (2, 2), (2, -2), (-2, 2), (-2, -2)]) ∧
            (PaperU.fL2 ↑i ↑j ↑x ↑z = 0 ↔
                (x - i, z - j) ∈
                  [(0, 8), (0, -8), (2, 7), (2, -7), (-2, 7), (-2, -7), (4, 2), (4, -2), (-4, 2), (-4, -2)]) ∧
              (PaperU.fL3 ↑i ↑j ↑x ↑z = 0 ↔
                (x - i, z - j) ∈
                  [(8, 0), (-8, 0), (7, 1), (7, -1), (-7, 1), (-7, -1), (2, 2), (2, -2), (-2, 2), (-2, -2)])
```

```text
'UniquePolytopes.Text.table_9_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PaperU.fD`](VERIFY-DEFINITIONS.md#def-paperu-fd), [`PaperU.fD'`](VERIFY-DEFINITIONS.md#def-paperu-fd-prime), [`PaperU.fX`](VERIFY-DEFINITIONS.md#def-paperu-fx), [`PaperU.fX'`](VERIFY-DEFINITIONS.md#def-paperu-fx-prime), [`PaperU.fL1`](VERIFY-DEFINITIONS.md#def-paperu-fl1), [`PaperU.fL2`](VERIFY-DEFINITIONS.md#def-paperu-fl2), [`PaperU.fL3`](VERIFY-DEFINITIONS.md#def-paperu-fl3).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME, at integer columns and rows, which is the scope of the table.
- `fD`, ..., `fL3` are the seven printed functions.

### Table 10.1

**Informal statement** (printed text):

What the paper has there, in words (not a quotation): Table 10.1, "The columns and the rows that the caps use". Row services, $p=N_1$: $N_1\le x\le N_1+34$; $z\le M_1+58$ or $z\ge M_1+96$. Row services, $p=N_1+60$: $N_1+60\le x\le N_1+94$; $M_1+55\le z\le M_1+99$. Column services, $q=M_1$: $x\le N_1-2$ or $x\ge N_1+36$; $M_1\le z\le M_1+34$. Column services, $q=M_1+60$: $N_1-5\le x\le N_1+39$; $M_1+60\le z\le M_1+94$. $L_1$: $N_1+38\le x\le N_1+42$; $M_1+37\le z\le M_1+53$. $L_2$: $N_1+44\le x\le N_1+52$; $M_1+37\le z\le M_1+53$. $L_3$: $N_1+39\le x\le N_1+55$; $M_1+54\le z\le M_1+58$. The caps in $\mathcal C_1$: $x<N_1$; $z<M_1$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.table_10_1` (file `UniquePolytopes/Remarks/HostTable.lean`):

```lean
theorem UniquePolytopes.Text.table_10_1 {N1 M1 : ℕ} {Y : Finset ℝ} (hg : PT4.Arith.Good N1 Y) (h1 : 1 ≤ N1) {t r : ℕ}
  (ht : t < PT4.Arith.nn N1 Y) :
  (∀ (j : ℕ),
      1 ≤ j →
        j ≤ M1 + 100 - 1 →
          ∀ w ∈ UniquePolytopes.Text.rowService N1 M1 j,
            w.F (PT4.Arith.col N1 Y t) ↑r ≤ 0 →
              (PT4.PapForm.pj N1 M1 j = N1 →
                  ↑N1 ≤ PT4.Arith.col N1 Y t ∧ PT4.Arith.col N1 Y t ≤ ↑N1 + 34 ∧ (r ≤ M1 + 58 ∨ M1 + 96 ≤ r)) ∧
                (PT4.PapForm.pj N1 M1 j = N1 + 60 →
                  ↑N1 + 60 ≤ PT4.Arith.col N1 Y t ∧ PT4.Arith.col N1 Y t ≤ ↑N1 + 94 ∧ M1 + 55 ≤ r ∧ r ≤ M1 + 99)) ∧
    (∀ (u : ℕ),
        1 ≤ u →
          u + 2 ≤ PT4.Arith.nn N1 Y →
            ∀ w ∈ UniquePolytopes.Text.columnService N1 M1 Y u,
              w.F (PT4.Arith.col N1 Y t) ↑r ≤ 0 →
                (PT4.PapForm.qx N1 M1 (PT4.Arith.col N1 Y u) = M1 →
                    (PT4.Arith.col N1 Y t ≤ ↑N1 - 2 ∨ ↑N1 + 36 ≤ PT4.Arith.col N1 Y t) ∧ M1 ≤ r ∧ r ≤ M1 + 34) ∧
                  (PT4.PapForm.qx N1 M1 (PT4.Arith.col N1 Y u) = M1 + 60 →
                    ↑N1 - 5 ≤ PT4.Arith.col N1 Y t ∧ PT4.Arith.col N1 Y t ≤ ↑N1 + 39 ∧ M1 + 60 ≤ r ∧ r ≤ M1 + 94)) ∧
      ((PT4.Arith.cap0 N1 M1 Y PT4.Arith.Ix0.L1).F (PT4.Arith.col N1 Y t) ↑r ≤ 0 →
          ↑N1 + 38 ≤ PT4.Arith.col N1 Y t ∧ PT4.Arith.col N1 Y t ≤ ↑N1 + 42 ∧ M1 + 37 ≤ r ∧ r ≤ M1 + 53) ∧
        ((PT4.Arith.cap0 N1 M1 Y PT4.Arith.Ix0.L2).F (PT4.Arith.col N1 Y t) ↑r ≤ 0 →
            ↑N1 + 44 ≤ PT4.Arith.col N1 Y t ∧ PT4.Arith.col N1 Y t ≤ ↑N1 + 52 ∧ M1 + 37 ≤ r ∧ r ≤ M1 + 53) ∧
          ((PT4.Arith.cap0 N1 M1 Y PT4.Arith.Ix0.L3).F (PT4.Arith.col N1 Y t) ↑r ≤ 0 →
            ↑N1 + 39 ≤ PT4.Arith.col N1 Y t ∧ PT4.Arith.col N1 Y t ≤ ↑N1 + 55 ∧ M1 + 54 ≤ r ∧ r ≤ M1 + 58)
```

```text
'UniquePolytopes.Text.table_10_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.Arith.Good N1 Y` (named `hg`)
  - `1 ≤ N1` (named `h1`)
  - `t < PT4.Arith.nn N1 Y` (named `ht`)

**Lean theorem** `UniquePolytopes.Text.table_10_1_last` (file `UniquePolytopes/Remarks/HostLastLine.lean`):

```lean
theorem UniquePolytopes.Text.table_10_1_last {N1 M1 : ℕ} {Y : Finset ℝ} {C1 : Set PT4.Arith.Ell}
  (hA1 : PT4.PapForm.A1 N1 M1 C1) {w : PT4.Arith.Ell} (hw : w ∈ C1) {t r : ℕ}
  (h : w.F (PT4.Arith.col N1 Y t) ↑r < 0 ∨ w.F (PT4.Arith.col N1 Y t) ↑r = 0) : PT4.Arith.col N1 Y t < ↑N1 ∧ r < M1
```

```text
'UniquePolytopes.Text.table_10_1_last' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapForm.A1 N1 M1 C1` (named `hA1`)
  - `w ∈ C1` (named `hw`)
  - `w.F (PT4.Arith.col N1 Y t) ↑r < 0 ∨ w.F (PT4.Arith.col N1 Y t) ↑r = 0` (named `h`)

**Definitions of the project:** [`PT4.Arith.Good`](VERIFY-DEFINITIONS.md#def-pt4-arith-good), [`PT4.Arith.nn`](VERIFY-DEFINITIONS.md#def-pt4-arith-nn), [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`UniquePolytopes.Text.rowService`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-rowservice), [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f), [`PT4.Arith.col`](VERIFY-DEFINITIONS.md#def-pt4-arith-col), [`PT4.PapForm.pj`](VERIFY-DEFINITIONS.md#def-pt4-papform-pj), [`UniquePolytopes.Text.columnService`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-columnservice), [`PT4.PapForm.qx`](VERIFY-DEFINITIONS.md#def-pt4-papform-qx), [`PT4.Arith.cap0`](VERIFY-DEFINITIONS.md#def-pt4-arith-cap0), [`PT4.Arith.Ix0`](VERIFY-DEFINITIONS.md#def-pt4-arith-ix0), [`PT4.PapForm.A1`](VERIFY-DEFINITIONS.md#def-pt4-papform-a1).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `table_10_1` is about lines 1 to 7 and `table_10_1_last` about line 8. Reader: `table_10_1` WEAKER than the whole table, because line 8 is not in it; `table_10_1_last` SAME for line 8. The two theorems together have all lines.
- A cap uses the cells of its hole and of its rim: its value there is `≤ 0`.

### text of Section 10: the caps in C_0

**Informal statement** (printed text):

What the paper has there, in words (not a quotation): The set $\mathcal C_0$ consists of the row services, the column services and the level caps $L_1(N_1+40,M_1+45)$, $L_2(N_1+48,M_1+45)$, $L_3(N_1+47,M_1+56)$, as the paragraphs "Row service", "Column service" and "Level caps" of Section 10 list them.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.C0_services` (file `UniquePolytopes/Remarks/HostTable.lean`):

```lean
theorem UniquePolytopes.Text.C0_services {N1 M1 : ℕ} {Y : Finset ℝ} :
  PT4.PapForm.C0 N1 M1 Y =
    {w : PT4.Arith.Ell |
      (∃ (j : ℕ), 1 ≤ j ∧ j ≤ M1 + 100 - 1 ∧ w ∈ UniquePolytopes.Text.rowService N1 M1 j) ∨
        (∃ (t : ℕ), 1 ≤ t ∧ t + 2 ≤ PT4.Arith.nn N1 Y ∧ w ∈ UniquePolytopes.Text.columnService N1 M1 Y t) ∨
          w = PT4.Arith.cap0 N1 M1 Y PT4.Arith.Ix0.L1 ∨
            w = PT4.Arith.cap0 N1 M1 Y PT4.Arith.Ix0.L2 ∨ w = PT4.Arith.cap0 N1 M1 Y PT4.Arith.Ix0.L3}
```

```text
'UniquePolytopes.Text.C0_services' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapForm.C0`](VERIFY-DEFINITIONS.md#def-pt4-papform-c0), [`UniquePolytopes.Text.rowService`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-rowservice), [`PT4.Arith.nn`](VERIFY-DEFINITIONS.md#def-pt4-arith-nn), [`UniquePolytopes.Text.columnService`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-columnservice), [`PT4.Arith.cap0`](VERIFY-DEFINITIONS.md#def-pt4-arith-cap0), [`PT4.Arith.Ix0`](VERIFY-DEFINITIONS.md#def-pt4-arith-ix0).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME. The theorem is true by the definition of `C0`, as the printed text is.

### text of Section 11, first paragraph: translation

**Informal statement** (printed text):

> At the end of each construction we translate all columns and all caps by one integer $a$, so that the first column is $0$. Then we replace the points $\alpha_x$ by their images under the affine map $(x,y)\mapsto(x+a,\,y+2ax+a^2)$, which maps $(k,k^2)$ to $(k+a,(k+a)^2)$. Holes, rims, rigid caps and the condition (A4) are preserved.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.translation` (file `UniquePolytopes/Remarks/Translation.lean`):

```lean
theorem UniquePolytopes.Text.translation (n m : ℕ) (x z : ℕ → ℝ) (a : ℤ) :
  (∀ (w : PT4.Arith.Ell),
      {p : ℕ × ℕ | p.1 < n ∧ p.2 < m ∧ (UniquePolytopes.Text.shiftCap (↑a) w).F (x p.1 + ↑a) (z p.2) < 0} =
          {p : ℕ × ℕ | p.1 < n ∧ p.2 < m ∧ w.F (x p.1) (z p.2) < 0} ∧
        {p : ℕ × ℕ | p.1 < n ∧ p.2 < m ∧ (UniquePolytopes.Text.shiftCap (↑a) w).F (x p.1 + ↑a) (z p.2) = 0} =
            {p : ℕ × ℕ | p.1 < n ∧ p.2 < m ∧ w.F (x p.1) (z p.2) = 0} ∧
          (PT4.PapLay.IsCap (UniquePolytopes.Text.shiftCap (↑a) w) ↔ PT4.PapLay.IsCap w) ∧
            (PT4.PapLay.Rigid n m (fun (t : ℕ) ↦ x t + ↑a) z (UniquePolytopes.Text.shiftCap (↑a) w) ↔
              PT4.PapLay.Rigid n m x z w)) ∧
    (∀ (C : Set PT4.Arith.Ell),
        UniquePolytopes.Text.FixesColumns n m (fun (t : ℕ) ↦ x t + ↑a) z (UniquePolytopes.Text.shiftCap ↑a '' C) ↔
          UniquePolytopes.Text.FixesColumns n m x z C) ∧
      ∀ (t : ℝ), UniquePolytopes.Text.tau ↑a (t, t ^ 2) = (t + ↑a, (t + ↑a) ^ 2)
```

```text
'UniquePolytopes.Text.translation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f), [`UniquePolytopes.Text.shiftCap`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-shiftcap), [`PT4.PapLay.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-paplay-iscap), [`PT4.PapLay.Rigid`](VERIFY-DEFINITIONS.md#def-pt4-paplay-rigid), [`UniquePolytopes.Text.FixesColumns`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-fixescolumns), [`UniquePolytopes.Text.tau`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-tau).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME.
- `FixesColumns` is the condition (A4) for all columns; the integer columns are fixed.

### text of Section 11, after (11.1) and (11.2): rims and holes

**Informal statement** (printed text):

> Its rim contains $(x_1,d),(x_2,d),(x_3,d\pm1),(x_4,d\pm1)$, and its hole contains $(x_3,d)$. [...] Its rim contains $(-1,d\pm5),(r+1,d\pm5),(p+1,d\pm7),(1-p,d\pm1)$, and its hole contains $(p+1,d)$.

**Status:** proved.

**Lean theorem** `PT4.PapLay.chord_rim` (file `Library/GridLayout/CapLemma.lean`):

```lean
theorem PT4.PapLay.chord_rim {x₁ x₂ x₃ x₄ : ℝ} (h1 : x₁ < x₃) (h2 : x₃ < x₄) (h3 : x₄ < x₂) (e : x₁ + x₂ = x₃ + x₄) (d : ℝ) :
  (PT4.PapLay.chordCap x₁ x₂ x₄ d).F x₁ d = 0 ∧
    (PT4.PapLay.chordCap x₁ x₂ x₄ d).F x₂ d = 0 ∧
      (∀ (s : ℝ),
          s = d - 1 ∨ s = d + 1 →
            (PT4.PapLay.chordCap x₁ x₂ x₄ d).F x₃ s = 0 ∧ (PT4.PapLay.chordCap x₁ x₂ x₄ d).F x₄ s = 0) ∧
        (PT4.PapLay.chordCap x₁ x₂ x₄ d).F x₃ d < 0
```

```text
'PT4.PapLay.chord_rim' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `x₁ < x₃` (named `h1`)
  - `x₃ < x₄` (named `h2`)
  - `x₄ < x₂` (named `h3`)
  - `x₁ + x₂ = x₃ + x₄` (named `e`)

**Lean theorem** `PT4.PapLay.square_rim` (file `Library/GridLayout/CapLemma.lean`):

```lean
theorem PT4.PapLay.square_rim {p : ℝ} (hp : 2 < p) (d : ℝ) :
  (∀ (s : ℝ),
      s = d - 5 ∨ s = d + 5 →
        (PT4.PapLay.squareCap p d).F (-1) s = 0 ∧ (PT4.PapLay.squareCap p d).F (p ^ 2 / 2 + 1) s = 0) ∧
    (∀ (s : ℝ), s = d - 7 ∨ s = d + 7 → (PT4.PapLay.squareCap p d).F (p + 1) s = 0) ∧
      (∀ (s : ℝ), s = d - 1 ∨ s = d + 1 → (PT4.PapLay.squareCap p d).F (1 - p) s = 0) ∧
        (PT4.PapLay.squareCap p d).F (p + 1) d < 0
```

```text
'PT4.PapLay.square_rim' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 < p` (named `hp`)

**Definitions of the project:** [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f), [`PT4.PapLay.chordCap`](VERIFY-DEFINITIONS.md#def-pt4-paplay-chordcap), [`PT4.PapLay.squareCap`](VERIFY-DEFINITIONS.md#def-pt4-paplay-squarecap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME for both: the six printed rim cells and the hole cell of the chord cap, and the eight printed rim cells and the hole cell of the square cap.

### text of Section 11, after (11.2): rigid caps

**Informal statement** (printed text):

> By (8.2) the chord caps and the square caps are rigid.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.chord_cap_rigid` (file `UniquePolytopes/Remarks/RigidCaps.lean`):

```lean
theorem UniquePolytopes.Text.chord_cap_rigid {n m : ℕ} {x z : ℕ → ℝ} {x₁ x₂ x₃ x₄ d : ℝ} (h1 : x₁ < x₃) (h2 : x₃ < x₄)
  (h3 : x₄ < x₂) (e : x₁ + x₂ = x₃ + x₄) (c1 : PT4.PapLay.IsCol n x x₁) (c3 : PT4.PapLay.IsCol n x x₃)
  (c4 : PT4.PapLay.IsCol n x x₄) (r1 : PT4.PapLay.IsCol m z (d - 1)) (r2 : PT4.PapLay.IsCol m z d)
  (r3 : PT4.PapLay.IsCol m z (d + 1)) :
  PT4.PapForm.IsCap (PT4.PapLay.chordCap x₁ x₂ x₄ d) ∧ PT4.PapForm.Rigid n m x z (PT4.PapLay.chordCap x₁ x₂ x₄ d)
```

```text
'UniquePolytopes.Text.chord_cap_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `x₁ < x₃` (named `h1`)
  - `x₃ < x₄` (named `h2`)
  - `x₄ < x₂` (named `h3`)
  - `x₁ + x₂ = x₃ + x₄` (named `e`)
  - `PT4.PapLay.IsCol n x x₁` (named `c1`)
  - `PT4.PapLay.IsCol n x x₃` (named `c3`)
  - `PT4.PapLay.IsCol n x x₄` (named `c4`)
  - `PT4.PapLay.IsCol m z (d - 1)` (named `r1`)
  - `PT4.PapLay.IsCol m z d` (named `r2`)
  - `PT4.PapLay.IsCol m z (d + 1)` (named `r3`)

**Lean theorem** `UniquePolytopes.Text.square_cap_rigid` (file `UniquePolytopes/Remarks/RigidCaps.lean`):

```lean
theorem UniquePolytopes.Text.square_cap_rigid {n m : ℕ} {x z : ℕ → ℝ} {p d : ℝ} (hp : 2 < p) (c1 : PT4.PapLay.IsCol n x (-1))
  (c2 : PT4.PapLay.IsCol n x (p ^ 2 / 2 + 1)) (c3 : PT4.PapLay.IsCol n x (p + 1)) (r1 : PT4.PapLay.IsCol m z (d - 5))
  (r2 : PT4.PapLay.IsCol m z (d + 5)) (r3 : PT4.PapLay.IsCol m z (d + 7)) :
  PT4.PapForm.IsCap (PT4.PapLay.squareCap p d) ∧ PT4.PapForm.Rigid n m x z (PT4.PapLay.squareCap p d)
```

```text
'UniquePolytopes.Text.square_cap_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 < p` (named `hp`)
  - `PT4.PapLay.IsCol n x (-1)` (named `c1`)
  - `PT4.PapLay.IsCol n x (p ^ 2 / 2 + 1)` (named `c2`)
  - `PT4.PapLay.IsCol n x (p + 1)` (named `c3`)
  - `PT4.PapLay.IsCol m z (d - 5)` (named `r1`)
  - `PT4.PapLay.IsCol m z (d + 5)` (named `r2`)
  - `PT4.PapLay.IsCol m z (d + 7)` (named `r3`)

**Definitions of the project:** [`PT4.PapLay.IsCol`](VERIFY-DEFINITIONS.md#def-pt4-paplay-iscol), [`PT4.PapForm.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-papform-iscap), [`PT4.PapLay.chordCap`](VERIFY-DEFINITIONS.md#def-pt4-paplay-chordcap), [`PT4.PapForm.Rigid`](VERIFY-DEFINITIONS.md#def-pt4-papform-rigid), [`PT4.PapLay.squareCap`](VERIFY-DEFINITIONS.md#def-pt4-paplay-squarecap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER for both. The number `x₂` need not be a column, and the square cap needs three of the four columns and three of the rows. The theorems also give the positive factors.

### text of Section 11: the example for the field of the square root of 2

**Informal statement** (printed text):

> *Example.* We want a system with $\mathbb{Q}(Y)=K$ for a given real number field $K$. For $K=\mathbb{Q}(\sqrt2)$ the construction is short, and it shows the idea of the general proof. Let $p=2\sqrt2$. Then $p>2$ and $\frac12p^2=4$. We use the columns $p$, $p+1$, $1-p$ and integer columns. The three caps of Lemma 11.1(b) for $s=p$ and $j=0,1,2$ give a real number $p'$ such that $p$ and $p+1$ are good with the values $p'$ and $p'+1$. The chord caps for $\{1-p,p\},\{0,1\}$ and for $\{1-p,p+1\},\{0,2\}$ make $1-p$ good with the value $1-p'$, by Lemma 11.1(c); Figure 11.2 shows this step. The column $\frac12p^2+1=5$ is an integer, so it is good with the value $5$. Hence the square cap for $p$ gives $4=\frac12p'^2$ by Lemma 11.1(d). So $p'=2\sqrt2$ or $p'=-2\sqrt2$. The column $p$ lies between the columns $2$ and $3$. By the cyclic order of the vertices of the convex polygon, the points of the columns $2,p,3$ have the same orientation as those of three increasing integer columns. They are the points $(k,k^2)$ for $k=2,p',3$, so $(p'-2)(3-p')>0$, that is, $2<p'<3$. So $p'=p$. After a translation by an integer, these six caps, with disjoint sets of rows, and the three columns in $Y$ are an arithmetic system with $\mathbb{Q}(Y)=\mathbb{Q}(\sqrt2)$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.SqrtTwo.sqrt_two_system` (file `UniquePolytopes/Remarks/SqrtTwoSystem.lean`):

```lean
theorem UniquePolytopes.SqrtTwo.sqrt_two_system :
  ∃ (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell),
    PT4.PapLay.System 29 781 Y C₁ ∧
      ↑Y = {2 * √2 + 2, 2 * √2 + 3, 3 - 2 * √2} ∧
        Y.card = 3 ∧
          ↑C₁ =
              {PT4.PapLay.chordCap 1 (2 * √2 + 3) (2 * √2 + 2) 65,
                PT4.PapLay.chordCap 2 (2 * √2 + 3) (2 * √2 + 2) 195,
                PT4.PapLay.chordCap 3 (2 * √2 + 3) (2 * √2 + 2) 325,
                PT4.PapLay.chordCap (3 - 2 * √2) (2 * √2 + 2) 3 455,
                PT4.PapLay.chordCap (3 - 2 * √2) (2 * √2 + 3) 4 585,
                have __src := PT4.PapLay.squareCap (2 * √2) 715;
                { la := __src.la, mu := __src.mu, rho := __src.rho, c := (PT4.PapLay.squareCap (2 * √2) 715).c + 2,
                  d := __src.d }} ∧
            C₁.card = 6 ∧ IntermediateField.adjoin ℚ ↑Y = ℚ⟮√2⟯
```

```text
'UniquePolytopes.SqrtTwo.sqrt_two_system' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapLay.System`](VERIFY-DEFINITIONS.md#def-pt4-paplay-system), [`PT4.PapLay.chordCap`](VERIFY-DEFINITIONS.md#def-pt4-paplay-chordcap), [`PT4.PapLay.squareCap`](VERIFY-DEFINITIONS.md#def-pt4-paplay-squarecap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME, for the last sentence of the passage. The sentences before it are the proof and have no statement of their own.
- All columns are moved by 2. The numbers `N_1 = 29`, `M_1 = 781` and the rows of the centres are a choice of this file; the paper says only that a translation and disjoint sets of rows exist.
- That the caps use disjoint sets of rows is not a part of the statement. The reader computed it from the rows of the centres.

### text of Section 12, after Definition 12.1: projective images

**Informal statement** (printed text):

> It does not change if we replace $P$ by a projective image.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.isolated_of_proj` (file `UniquePolytopes/Remarks/IsolatedInvariant.lean`):

```lean
theorem UniquePolytopes.Text.isolated_of_proj {ι κ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} {σ : ι ≃ κ}
  (h : PU6.IsProjIso v w σ) (hv : PT4FlagP.ComplexIsolated v) : PT4FlagP.ComplexIsolated w
```

```text
'UniquePolytopes.Text.isolated_of_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsProjIso v w σ` (named `h`)
  - `PT4FlagP.ComplexIsolated v` (named `hv`)

**Definitions of the project:** [`PU6.IsProjIso`](VERIFY-DEFINITIONS.md#def-pu6-isprojiso), [`PT4FlagP.ComplexIsolated`](VERIFY-DEFINITIONS.md#def-pt4flagp-complexisolated).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER. Every dimension `d`. One direction for all pairs gives both, because the inverse of a projective map is projective.

### caption of Figure 12.3

**Informal statement** (printed text):

> The real points of the cubic (12.5) in the frame $-1/10<\xi<9/10$, $-2/5<\zeta<3/5$. Here $\xi,\eta,\zeta$ are the shifts of $s_1^*,s_2^*,s_3^*$ from $s_1,s_2,s_3$, and $\eta$ follows from (12.3); in the frame $s_1^*$ and $s_3^*$ are inside their grid edges. In Lemma 12.3, $w_1$ is positive at the cells $(-3,1)$ and $(4,1)$, and these two conditions together give $\xi<9/34$ (grey). There the cubic has only the point $0$, an isolated point of the curve. So $\xi=\eta=\zeta=0$, that is, $s_\nu^*=s_\nu$, as the lemma asserts. The other real points in the frame form one arc (thick). On it $s_2^*$ is inside its grid edge too, but $w_1$ is not positive at both cells.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.figure_12_1_caption` (file `UniquePolytopes/Remarks/FigureCaption.lean`):

```lean
theorem UniquePolytopes.Text.figure_12_1_caption :
  (∀ (ξ ζ : ℝ),
      UniquePolytopes.Text.InFrame (ξ, ζ) ↔ (0 < 1 / 10 + ξ ∧ 1 / 10 + ξ < 1) ∧ 1 < 7 / 5 + ζ ∧ 7 / 5 + ζ < 2) ∧
    (∀ (ξ ζ : ℝ), UniquePolytopes.Text.InFrame (ξ, ζ) → ∃! η : ℝ, 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ)) ∧
      (∀ (ξ ζ : ℝ),
          UniquePolytopes.Text.InFrame (ξ, ζ) →
            ∀ (w : ℝ → ℝ → ℝ),
              PL.U3.FF w →
                PL.U3.edgeH w (PL.U3.sK 0) (PL.U3.sL 0) (1 / 10 + ξ) = 0 →
                  PL.U3.edgeH w (PL.U3.sK 3) (PL.U3.sL 3) (PL.U3.sT 3) = 0 →
                    PL.U3.edgeH w (PL.U3.sK 4) (PL.U3.sL 4) (PL.U3.sT 4) = 0 →
                      0 < w (-3) 1 → 0 < w 4 1 → ξ < 9 / 34) ∧
        {p : ℝ × ℝ | UniquePolytopes.Text.InFrame p ∧ p.1 < 9 / 34 ∧ UniquePolytopes.Text.cubic p.1 p.2 = 0} =
            {(0, 0)} ∧
          (∃ (U : Set (ℝ × ℝ)), IsOpen U ∧ U ∩ {p : ℝ × ℝ | UniquePolytopes.Text.cubic p.1 p.2 = 0} = {(0, 0)}) ∧
            (∀ (ξ η ζ : ℝ),
                UniquePolytopes.Text.InFrame (ξ, ζ) →
                  ξ < 9 / 34 →
                    UniquePolytopes.Text.cubic ξ ζ = 0 →
                      3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ) → ξ = 0 ∧ η = 0 ∧ ζ = 0) ∧
              Nonempty
                  (↑{p : ℝ × ℝ |
                        UniquePolytopes.Text.InFrame p ∧ UniquePolytopes.Text.cubic p.1 p.2 = 0 ∧ p ≠ (0, 0)} ≃ₜ
                    ↑(Set.Ioo 0 1)) ∧
                ∀ (ξ η ζ : ℝ),
                  UniquePolytopes.Text.InFrame (ξ, ζ) →
                    UniquePolytopes.Text.cubic ξ ζ = 0 →
                      (ξ, ζ) ≠ (0, 0) →
                        3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ) →
                          (-2 < -7 / 4 + η ∧ -7 / 4 + η < -1) ∧
                            ∀ (w : ℝ → ℝ → ℝ),
                              PL.U3.FF w →
                                PL.U3.edgeH w (PL.U3.sK 0) (PL.U3.sL 0) (1 / 10 + ξ) = 0 →
                                  PL.U3.edgeH w (PL.U3.sK 1) (PL.U3.sL 1) (1 / 4 + η) = 0 →
                                    PL.U3.edgeH w (PL.U3.sK 2) (PL.U3.sL 2) (2 / 5 + ζ) = 0 →
                                      PL.U3.edgeH w (PL.U3.sK 3) (PL.U3.sL 3) (PL.U3.sT 3) = 0 →
                                        PL.U3.edgeH w (PL.U3.sK 4) (PL.U3.sL 4) (PL.U3.sT 4) = 0 →
                                          ¬(0 < w (-3) 1 ∧ 0 < w 4 1)
```

```text
'UniquePolytopes.Text.figure_12_1_caption' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Text.figure_12_1_arc` (file `UniquePolytopes/Remarks/FigureCaption.lean`):

```lean
theorem UniquePolytopes.Text.figure_12_1_arc :
  Nonempty
      (↑{p : ℝ × ℝ | UniquePolytopes.Text.InFrame p ∧ UniquePolytopes.Text.cubic p.1 p.2 = 0 ∧ p ≠ (0, 0)} ≃ₜ
        ↑(Set.Ioo 0 1)) ∧
    ∀ (ξ η ζ : ℝ),
      UniquePolytopes.Text.InFrame (ξ, ζ) →
        UniquePolytopes.Text.cubic ξ ζ = 0 →
          (ξ, ζ) ≠ (0, 0) → 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ) → -2 < -7 / 4 + η ∧ -7 / 4 + η < -1
```

```text
'UniquePolytopes.Text.figure_12_1_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Text.figure_12_1_frame` (file `UniquePolytopes/Remarks/FigureFrame.lean`):

```lean
theorem UniquePolytopes.Text.figure_12_1_frame :
  (∀ (ξ ζ : ℝ),
      -1 / 10 < ξ ∧ ξ < 9 / 10 ∧ -2 / 5 < ζ ∧ ζ < 3 / 5 ↔
        (0 < 1 / 10 + ξ ∧ 1 / 10 + ξ < 1) ∧ 0 < 2 / 5 + ζ ∧ 2 / 5 + ζ < 1) ∧
    (∀ (ξ ζ : ℝ),
        -1 / 10 < ξ →
          ξ < 9 / 10 → -2 / 5 < ζ → ζ < 3 / 5 → ∃! η : ℝ, 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ)) ∧
      (∀ (ξ ζ : ℝ),
          -1 / 10 < ξ →
            ξ < 9 / 10 →
              -2 / 5 < ζ →
                ζ < 3 / 5 →
                  ∀ (w : ℝ → ℝ → ℝ),
                    PL.U3.FF w →
                      PL.U3.edgeH w (PL.U3.sK 0) (PL.U3.sL 0) (1 / 10 + ξ) = 0 →
                        PL.U3.edgeH w (PL.U3.sK 3) (PL.U3.sL 3) (PL.U3.sT 3) = 0 →
                          PL.U3.edgeH w (PL.U3.sK 4) (PL.U3.sL 4) (PL.U3.sT 4) = 0 →
                            0 < w (-3) 1 → 0 < w 4 1 → ξ < 9 / 34) ∧
        ∀ (ξ η ζ : ℝ),
          -1 / 10 < ξ →
            ξ < 9 / 34 →
              -2 / 5 < ζ →
                ζ < 3 / 5 →
                  (28 - 20 * ζ) * ξ ^ 2 - 36 * ξ * ζ + (135 - 150 * ξ) * ζ ^ 2 = 0 →
                    3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ) → ξ = 0 ∧ η = 0 ∧ ζ = 0
```

```text
'UniquePolytopes.Text.figure_12_1_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Text.figure_12_1` (file `UniquePolytopes/Remarks/AcnodeArc.lean`):

```lean
theorem UniquePolytopes.Text.figure_12_1 :
  {p : ℝ × ℝ | UniquePolytopes.Text.InFrame p ∧ UniquePolytopes.Text.cubic p.1 p.2 = 0} =
      insert (0, 0) (UniquePolytopes.Text.arc '' Set.Ioo (14 / 27) UniquePolytopes.Text.mEnd) ∧
    14 / 27 < UniquePolytopes.Text.mEnd ∧
      Set.InjOn UniquePolytopes.Text.arc (Set.Ioo (14 / 27) UniquePolytopes.Text.mEnd) ∧
        ContinuousOn UniquePolytopes.Text.arc (Set.Ioo (14 / 27) UniquePolytopes.Text.mEnd) ∧
          (∀ p ∈ UniquePolytopes.Text.arc '' Set.Ioo (14 / 27) UniquePolytopes.Text.mEnd, 9 / 34 < p.1) ∧
            ∀ (ξ η ζ : ℝ),
              (ξ, ζ) ∈ UniquePolytopes.Text.arc '' Set.Ioo (14 / 27) UniquePolytopes.Text.mEnd →
                3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ) →
                  (0 < 1 / 10 + ξ ∧ 1 / 10 + ξ < 1) ∧
                    (0 < 1 / 4 + η ∧ 1 / 4 + η < 1) ∧
                      (0 < 2 / 5 + ζ ∧ 2 / 5 + ζ < 1) ∧
                        ∀ (w : ℝ → ℝ → ℝ),
                          PL.U3.FF w →
                            PL.U3.edgeH w (PL.U3.sK 0) (PL.U3.sL 0) (1 / 10 + ξ) = 0 →
                              PL.U3.edgeH w (PL.U3.sK 1) (PL.U3.sL 1) (1 / 4 + η) = 0 →
                                PL.U3.edgeH w (PL.U3.sK 2) (PL.U3.sL 2) (2 / 5 + ζ) = 0 →
                                  PL.U3.edgeH w (PL.U3.sK 3) (PL.U3.sL 3) (PL.U3.sT 3) = 0 →
                                    PL.U3.edgeH w (PL.U3.sK 4) (PL.U3.sL 4) (PL.U3.sT 4) = 0 →
                                      ¬(0 < w (-3) 1 ∧ 0 < w 4 1)
```

```text
'UniquePolytopes.Text.figure_12_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.Text.InFrame`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-inframe), [`PL.U3.FF`](VERIFY-DEFINITIONS.md#def-pl-u3-ff), [`PL.U3.edgeH`](VERIFY-DEFINITIONS.md#def-pl-u3-edgeh), [`PL.U3.sK`](VERIFY-DEFINITIONS.md#def-pl-u3-sk), [`PL.U3.sL`](VERIFY-DEFINITIONS.md#def-pl-u3-sl), [`PL.U3.sT`](VERIFY-DEFINITIONS.md#def-pl-u3-st), [`UniquePolytopes.Text.cubic`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-cubic), [`UniquePolytopes.Text.arc`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-arc), [`UniquePolytopes.Text.mEnd`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-mend).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `figure_12_1_caption` SAME, compared with the whole caption.
- "One arc" is read as "homeomorphic to an open interval"; the frame is open.
- The theorem does not prove that the conditions on `w_1` and `w_2` give (12.3) and (12.5). The caption only cites these equations; that step is Lemma 12.3. The drawing itself has no Lean statement.
- `figure_12_1_arc` is the part on the arc (Reader: SAME for its two clauses). `figure_12_1` (file `Remarks/AcnodeArc.lean`) and `figure_12_1_frame` (file `Remarks/FigureFrame.lean`) are steps of the proof; each has only a part of the caption (Reader: WEAKER).
- The names of the theorems have the number 12.1. In the paper the figure is Figure 12.3.

### text of Section 12, the proof of Lemma 12.2: the numbers

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.centres` (file `UniquePolytopes/Remarks/GadgetNumbers.lean`):

```lean
theorem UniquePolytopes.Text.centres (i : Fin 6) :
  (∀ (x z : ℝ),
      PL.U3.Cap i (UniquePolytopes.Text.capCentre i).1 (UniquePolytopes.Text.capCentre i).2 ≤ PL.U3.Cap i x z) ∧
    -11 < (UniquePolytopes.Text.capCentre i).1 ∧
      (UniquePolytopes.Text.capCentre i).1 < 6 ∧
        -(11 / 2) < (UniquePolytopes.Text.capCentre i).2 ∧ (UniquePolytopes.Text.capCentre i).2 < 17 / 2
```

```text
'UniquePolytopes.Text.centres' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Text.boundary_minimum` (file `UniquePolytopes/Remarks/GadgetNumbers.lean`):

```lean
theorem UniquePolytopes.Text.boundary_minimum :
  IsLeast
    {y : ℝ | ∃ (i : Fin 6) (x : ℝ) (z : ℝ), (x = -11 ∨ x = 6 ∨ z = -(11 / 2) ∨ z = 17 / 2) ∧ y = PL.U3.Cap i x z}
    (59 / 4)
```

```text
'UniquePolytopes.Text.boundary_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Text.sums_minimum` (file `UniquePolytopes/Remarks/GadgetNumbers.lean`):

```lean
theorem UniquePolytopes.Text.sums_minimum :
  (∀ (j : Fin 10) (x z : ℝ),
      UniquePolytopes.Text.ten (UniquePolytopes.Text.tenCentre j).1 (UniquePolytopes.Text.tenCentre j).2 j ≤
        UniquePolytopes.Text.ten x z j) ∧
    IsLeast
      (Set.range fun (j : Fin 10) ↦
        UniquePolytopes.Text.ten (UniquePolytopes.Text.tenCentre j).1 (UniquePolytopes.Text.tenCentre j).2 j)
      (16539 / 2404)
```

```text
'UniquePolytopes.Text.sums_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Text.cells_and_edges` (file `UniquePolytopes/Remarks/GadgetNumbers.lean`):

```lean
theorem UniquePolytopes.Text.cells_and_edges :
  (∀ (u v : ℤ), (u, v) ∈ UniquePolytopes.Text.boxCells ↔ -11 < ↑u ∧ ↑u < 6 ∧ -(11 / 2) < ↑v ∧ ↑v < 17 / 2) ∧
    UniquePolytopes.Text.boxCells.card = 224 ∧
      (∀ (k l : ℤ),
          (k, l) ∈ UniquePolytopes.Text.hEdges ↔
            (k, l) ∈ UniquePolytopes.Text.boxCells ∨ (k + 1, l) ∈ UniquePolytopes.Text.boxCells) ∧
        (∀ (k l : ℤ),
            (k, l) ∈ UniquePolytopes.Text.vEdges ↔
              (k, l) ∈ UniquePolytopes.Text.boxCells ∨ (k, l + 1) ∈ UniquePolytopes.Text.boxCells) ∧
          UniquePolytopes.Text.hEdges.card + UniquePolytopes.Text.vEdges.card = 478
```

```text
'UniquePolytopes.Text.cells_and_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Text.rim_minima` (file `UniquePolytopes/Remarks/GadgetNumbers.lean`):

```lean
theorem UniquePolytopes.Text.rim_minima (i : Fin 6) :
  IsLeast {y : ℝ | ∃ p ∈ UniquePolytopes.Text.rimCells, y = PL.U3.Cap i ↑p.1 ↑p.2} (![0, 0, 0, 0, 120, 36] i)
```

```text
'UniquePolytopes.Text.rim_minima' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Text.determinants` (file `UniquePolytopes/Remarks/GadgetNumbers.lean`):

```lean
theorem UniquePolytopes.Text.determinants :
  (∀ (i : Fin 4),
      (Matrix.of fun (k j : Fin 4) ↦
            UniquePolytopes.Text.fourFunctions j ↑(UniquePolytopes.Text.firstRim i k).1
              ↑(UniquePolytopes.Text.firstRim i k).2).det =
        ![102, -38, -42, 144] i) ∧
    ∀ (i : Fin 2),
      (Matrix.of fun (k j : Fin 4) ↦
            PL.U3.edgeH (UniquePolytopes.Text.fourFunctions j) (PL.U3.sK (UniquePolytopes.Text.firstPoint i k))
              (PL.U3.sL (UniquePolytopes.Text.firstPoint i k)) (PL.U3.sT (UniquePolytopes.Text.firstPoint i k))).det =
        ![108 / 5, -168 / 5] i
```

```text
'UniquePolytopes.Text.determinants' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Text.sign_changes` (file `UniquePolytopes/Remarks/GadgetNumbers.lean`):

```lean
theorem UniquePolytopes.Text.sign_changes (r : Fin 6) :
  {e ∈ UniquePolytopes.Text.hEdges |
          PT4.Acn.Pz (UniquePolytopes.Text.pairs r).1 e.1 e.2 *
                PT4.Acn.Pz (UniquePolytopes.Text.pairs r).1 (e.1 + 1) e.2 <
              0 ∧
            PT4.Acn.Pz (UniquePolytopes.Text.pairs r).2 e.1 e.2 *
                PT4.Acn.Pz (UniquePolytopes.Text.pairs r).2 (e.1 + 1) e.2 <
              0}.card +
      {e ∈ UniquePolytopes.Text.vEdges |
          PT4.Acn.Pz (UniquePolytopes.Text.pairs r).1 e.1 e.2 *
                PT4.Acn.Pz (UniquePolytopes.Text.pairs r).1 e.1 (e.2 + 1) <
              0 ∧
            PT4.Acn.Pz (UniquePolytopes.Text.pairs r).2 e.1 e.2 *
                PT4.Acn.Pz (UniquePolytopes.Text.pairs r).2 e.1 (e.2 + 1) <
              0}.card =
    ![2, 2, 3, 4, 2, 6] r
```

```text
'UniquePolytopes.Text.sign_changes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Text.coincidences` (file `UniquePolytopes/Remarks/GadgetNumbers.lean`):

```lean
theorem UniquePolytopes.Text.coincidences (r : Fin 6) (k l : ℤ) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
  (PL.U3.edgeH (PL.U3.Cap (UniquePolytopes.Text.pairs r).1) k l t = 0 ∧
        PL.U3.edgeH (PL.U3.Cap (UniquePolytopes.Text.pairs r).2) k l t = 0 ↔
      ∃ s ∈ UniquePolytopes.Text.coincide r, k = PL.U3.sK s ∧ l = PL.U3.sL s ∧ t = PL.U3.sT s) ∧
    ¬(PL.U3.edgeV (PL.U3.Cap (UniquePolytopes.Text.pairs r).1) k l t = 0 ∧
        PL.U3.edgeV (PL.U3.Cap (UniquePolytopes.Text.pairs r).2) k l t = 0)
```

```text
'UniquePolytopes.Text.coincidences' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < t` (named `h0`)
  - `t < 1` (named `h1`)

**Definitions of the project:** [`PL.U3.Cap`](VERIFY-DEFINITIONS.md#def-pl-u3-cap), [`UniquePolytopes.Text.capCentre`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-capcentre), [`UniquePolytopes.Text.ten`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-ten), [`UniquePolytopes.Text.tenCentre`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-tencentre), [`UniquePolytopes.Text.boxCells`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-boxcells), [`UniquePolytopes.Text.hEdges`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-hedges), [`UniquePolytopes.Text.vEdges`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-vedges), [`UniquePolytopes.Text.rimCells`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-rimcells), [`UniquePolytopes.Text.fourFunctions`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-fourfunctions), [`UniquePolytopes.Text.firstRim`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-firstrim), [`PL.U3.edgeH`](VERIFY-DEFINITIONS.md#def-pl-u3-edgeh), [`PL.U3.sK`](VERIFY-DEFINITIONS.md#def-pl-u3-sk), [`UniquePolytopes.Text.firstPoint`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-firstpoint), [`PL.U3.sL`](VERIFY-DEFINITIONS.md#def-pl-u3-sl), [`PL.U3.sT`](VERIFY-DEFINITIONS.md#def-pl-u3-st), [`PT4.Acn.Pz`](VERIFY-DEFINITIONS.md#def-pt4-acn-pz), [`UniquePolytopes.Text.pairs`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-pairs), [`UniquePolytopes.Text.coincide`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-coincide), [`PL.U3.edgeV`](VERIFY-DEFINITIONS.md#def-pl-u3-edgev).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `centres`, `boundary_minimum`, `sums_minimum`, `cells_and_edges`, `rim_minima`, `determinants`, `sign_changes` SAME. `coincidences` STRONGER: it holds for all grid edges, not only for the 478, and it is an "if and only if".
- `Cap 0`, …, `Cap 5` are `R_1, R_2, R_3, R_4, W_1, W_2`. `edgeH F k l t` and `edgeV F k l t` are the form (12.1) of the function `F` at the point with the parameter `t` inside a grid edge.
- Lemma 12.2 itself is `UniquePolytopes.lem_gadget`.

### text of Section 12, before Lemma 12.5: (G1) for P(a,b)

**Informal statement** (printed text):

> The caps $W_1$ and $W_2$ of a copy have common hole cells, so (G1) does not hold and Theorem 10.2 does not apply.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.g1_fails` (file `UniquePolytopes/Remarks/CapTables.lean`):

```lean
theorem UniquePolytopes.Text.g1_fails (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
  (∀ (i : Fin a) (j : Fin b),
      ↑(PT4.PapForm.cpy i j 4) ≠ ↑(PT4.PapForm.cpy i j 5) ∧
        ∃ (t : ℕ) (r : ℕ),
          t < PT4.Arith.nn (17 * a + 1) ∅ ∧
            r < PT4.Arith.mm (14 * b + 1) ∧
              (↑(PT4.PapForm.cpy i j 4)).F (PT4.Arith.col (17 * a + 1) ∅ t) (PT4.PapForm.row r) < 0 ∧
                (↑(PT4.PapForm.cpy i j 5)).F (PT4.Arith.col (17 * a + 1) ∅ t) (PT4.PapForm.row r) < 0) ∧
    ¬PT4.PapForm.G1 (PT4.Arith.nn (17 * a + 1) ∅) (PT4.Arith.mm (14 * b + 1)) (PT4.Arith.col (17 * a + 1) ∅)
        PT4.PapForm.row (PT4.PapForm.CCab a b)
```

```text
'UniquePolytopes.Text.g1_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ a` (named `ha`)
  - `1 ≤ b` (named `hb`)

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapForm.CCab`](VERIFY-DEFINITIONS.md#def-pt4-papform-ccab), [`PT4.PapForm.cpy`](VERIFY-DEFINITIONS.md#def-pt4-papform-cpy), [`PT4.Arith.nn`](VERIFY-DEFINITIONS.md#def-pt4-arith-nn), [`PT4.Arith.mm`](VERIFY-DEFINITIONS.md#def-pt4-arith-mm), [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f), [`PT4.Arith.col`](VERIFY-DEFINITIONS.md#def-pt4-arith-col), [`PT4.PapForm.row`](VERIFY-DEFINITIONS.md#def-pt4-papform-row), [`PT4.PapForm.G1`](VERIFY-DEFINITIONS.md#def-pt4-papform-g1).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME. The statement gives at least one common hole cell in each copy; the paper has the plural.
- The caps of a copy have the numbers 0 to 5; `W_1` and `W_2` have the numbers 4 and 5.

### (12.7)

**Informal statement** (printed text):

> the facet $\Phi$ contains two of the vertices $v_t$ if $y$ is a vertex of $\mathcal A$, one if $y$ is inside a side of $\mathcal A$, and none if not. The same holds for $y'$, $\mathcal B$ and the vertices $u_r$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.facet_points` (file `UniquePolytopes/Remarks/FacetPoints.lean`):

```lean
theorem UniquePolytopes.Text.facet_points {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (ψ : Module.Dual ℝ (Fin 5 → ℝ)) (h0 : ψ ≠ 0)
  (hv : ∀ t ≤ N, 0 ≤ ψ (UniquePolytopes.Text.vVec N t)) (hu : ∀ r ≤ M, 0 ≤ ψ (UniquePolytopes.Text.uVec M r)) :
  0 < ψ (Pi.single 0 1) ∧
    ∃! q : (ℝ × ℝ) × ℝ × ℝ,
      (∀ (e : Fin 5 → ℝ), ψ e = ψ (Pi.single 0 1) * UniquePolytopes.Text.tilde e q) ∧
        ((UniquePolytopes.Text.IsVert N q.1 → {t : ℕ | t ≤ N ∧ ψ (UniquePolytopes.Text.vVec N t) = 0}.ncard = 2) ∧
            (UniquePolytopes.Text.InsideSide N q.1 →
                {t : ℕ | t ≤ N ∧ ψ (UniquePolytopes.Text.vVec N t) = 0}.ncard = 1) ∧
              (¬UniquePolytopes.Text.IsVert N q.1 →
                ¬UniquePolytopes.Text.InsideSide N q.1 →
                  {t : ℕ | t ≤ N ∧ ψ (UniquePolytopes.Text.vVec N t) = 0} = ∅)) ∧
          (UniquePolytopes.Text.IsVert M q.2 → {r : ℕ | r ≤ M ∧ ψ (UniquePolytopes.Text.uVec M r) = 0}.ncard = 2) ∧
            (UniquePolytopes.Text.InsideSide M q.2 →
                {r : ℕ | r ≤ M ∧ ψ (UniquePolytopes.Text.uVec M r) = 0}.ncard = 1) ∧
              (¬UniquePolytopes.Text.IsVert M q.2 →
                ¬UniquePolytopes.Text.InsideSide M q.2 → {r : ℕ | r ≤ M ∧ ψ (UniquePolytopes.Text.uVec M r) = 0} = ∅)
```

```text
'UniquePolytopes.Text.facet_points' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 ≤ N` (named `hN`)
  - `2 ≤ M` (named `hM`)
  - `ψ ≠ 0` (named `h0`)
  - `∀ t ≤ N, 0 ≤ ψ (UniquePolytopes.Text.vVec N t)` (named `hv`)
  - `∀ r ≤ M, 0 ≤ ψ (UniquePolytopes.Text.uVec M r)` (named `hu`)

**Lean theorem** `UniquePolytopes.Text.facet_vertices` (file `UniquePolytopes/Remarks/FacetVertices.lean`):

```lean
theorem UniquePolytopes.Text.facet_vertices (a b : ℕ) {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P)
  {Z : Set (PL.U3.NmP a b)} (hZ : PT4Fin.IsFacet P Z) :
  (∃ (q : (ℝ × ℝ) × ℝ × ℝ), UniquePolytopes.Text.BelongsTo a b Z q) ∧
    ∀ (q : (ℝ × ℝ) × ℝ × ℝ),
      UniquePolytopes.Text.BelongsTo a b Z q →
        ((UniquePolytopes.Text.IsVert (17 * a + 101) q.1 →
              {t : ZMod (PT4.Arith.nn (17 * a + 1) ∅) | Sum.inl t ∈ Z}.ncard = 2) ∧
            (UniquePolytopes.Text.InsideSide (17 * a + 101) q.1 →
                {t : ZMod (PT4.Arith.nn (17 * a + 1) ∅) | Sum.inl t ∈ Z}.ncard = 1) ∧
              (¬UniquePolytopes.Text.IsVert (17 * a + 101) q.1 →
                ¬UniquePolytopes.Text.InsideSide (17 * a + 101) q.1 →
                  {t : ZMod (PT4.Arith.nn (17 * a + 1) ∅) | Sum.inl t ∈ Z}.ncard = 0)) ∧
          (UniquePolytopes.Text.IsVert (14 * b + 101) q.2 →
              {r : ZMod (PT4.Arith.mm (14 * b + 1)) | Sum.inr (Sum.inl r) ∈ Z}.ncard = 2) ∧
            (UniquePolytopes.Text.InsideSide (14 * b + 101) q.2 →
                {r : ZMod (PT4.Arith.mm (14 * b + 1)) | Sum.inr (Sum.inl r) ∈ Z}.ncard = 1) ∧
              (¬UniquePolytopes.Text.IsVert (14 * b + 101) q.2 →
                ¬UniquePolytopes.Text.InsideSide (14 * b + 101) q.2 →
                  {r : ZMod (PT4.Arith.mm (14 * b + 1)) | Sum.inr (Sum.inl r) ∈ Z}.ncard = 0)
```

```text
'UniquePolytopes.Text.facet_vertices' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)
  - `PT4Fin.IsFacet P Z` (named `hZ`)

**Definitions of the project:** [`UniquePolytopes.Text.vVec`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-vvec), [`UniquePolytopes.Text.uVec`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-uvec), [`UniquePolytopes.Text.tilde`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-tilde), [`UniquePolytopes.Text.IsVert`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-isvert), [`UniquePolytopes.Text.InsideSide`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-insideside), [`PL.U3.NmP`](VERIFY-DEFINITIONS.md#def-pl-u3-nmp), [`PL.U3.IsPab`](VERIFY-DEFINITIONS.md#def-pl-u3-ispab), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`UniquePolytopes.Text.BelongsTo`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-belongsto), [`PT4.Arith.nn`](VERIFY-DEFINITIONS.md#def-pt4-arith-nn), [`PT4.Arith.mm`](VERIFY-DEFINITIONS.md#def-pt4-arith-mm), [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapForm.CCab`](VERIFY-DEFINITIONS.md#def-pt4-papform-ccab).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER. The counts 2, 1, 0 hold for every non-zero form that is nonnegative at all `v_t` and `u_r`, so for the form of each facet.
- The step from a facet of `P(a,b)` to its form is not in the statement of `facet_points`; it is in `facet_vertices`, which is about the vertices on a facet of `P(a,b)`. The facet belongs to the point `q` if `F̃(q) ≥ 0` for the function of each vertex, with the value 0 exactly for the vertices on the facet.
- Reader: `facet_vertices` SAME.
- The statement also gives the unique point `q` of the text before (12.7).

### (12.8)

**Informal statement** (printed text):

> A facet whose point $q=(y,y')$ in (12.7) is a vertex of $\mathcal A\times\mathcal B$ belongs to an open cell by nonnegativity. We show
>
> Every other facet has at most four vertices except the $7ab$ five-vertex facets of Lemma 12.5. (12.8)

**Status:** proved.

**Lean theorem** `PT4.Acn.classify` (file `Library/FlagCounterexample/Closure.lean`):

```lean
theorem PT4.Acn.classify {a b : ℕ} {Z : Set (PT4.Arith.Vtx (PT4.Acn.Gi a b) (17 * a + 1) (14 * b + 1) ∅)}
  (hZ : PU6.IsFace (PT4.Acn.acn a b) Z) (hne : Z ≠ Set.univ)
  (hmax :
    ∀ (Z' : Set (PT4.Arith.Vtx (PT4.Acn.Gi a b) (17 * a + 1) (14 * b + 1) ∅)),
      PU6.IsFace (PT4.Acn.acn a b) Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ) :
  (∃ (t : ZMod (PT4.Arith.nn (17 * a + 1) ∅)) (r : ZMod (PT4.Arith.mm (14 * b + 1))),
      PT4.Arith.ok (17 * a + 1) (14 * b + 1) ∅ (PT4.Acn.gad a b) t r ∧
        Z =
          {v : PT4.Arith.Vtx (PT4.Acn.Gi a b) (17 * a + 1) (14 * b + 1) ∅ |
            PT4.Arith.Inc (17 * a + 1) (14 * b + 1) ∅ (PT4.Acn.gad a b) t r v}) ∨
    (∃ (s : PT4.Acn.Gs a b),
        Z =
          {v : PT4.Arith.Vtx (PT4.Acn.Gi a b) (17 * a + 1) (14 * b + 1) ∅ |
            PT4.Acn.SI PT4.Acn.pk PT4.Acn.pr PT4.Acn.p1 PT4.Acn.p2 s v}) ∨
      Z.ncard ≤ 4
```

```text
'PT4.Acn.classify' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsFace (PT4.Acn.acn a b) Z` (named `hZ`)
  - `Z ≠ Set.univ` (named `hne`)
  - `∀ (Z' : Set (PT4.Arith.Vtx (PT4.Acn.Gi a b) (17 * a + 1) (14 * b + 1) ∅)), PU6.IsFace (PT4.Acn.acn a b) Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ` (named `hmax`)

**Definitions of the project:** [`PT4.Arith.Vtx`](VERIFY-DEFINITIONS.md#def-pt4-arith-vtx), [`PT4.Acn.Gi`](VERIFY-DEFINITIONS.md#def-pt4-acn-gi), [`PU6.IsFace`](VERIFY-DEFINITIONS.md#def-pu6-isface), [`PT4.Acn.acn`](VERIFY-DEFINITIONS.md#def-pt4-acn-acn), [`PT4.Arith.nn`](VERIFY-DEFINITIONS.md#def-pt4-arith-nn), [`PT4.Arith.mm`](VERIFY-DEFINITIONS.md#def-pt4-arith-mm), [`PT4.Arith.ok`](VERIFY-DEFINITIONS.md#def-pt4-arith-ok), [`PT4.Acn.gad`](VERIFY-DEFINITIONS.md#def-pt4-acn-gad), [`PT4.Arith.Inc`](VERIFY-DEFINITIONS.md#def-pt4-arith-inc), [`PT4.Acn.Gs`](VERIFY-DEFINITIONS.md#def-pt4-acn-gs), [`PT4.Acn.SI`](VERIFY-DEFINITIONS.md#def-pt4-acn-si), [`PT4.Acn.pk`](VERIFY-DEFINITIONS.md#def-pt4-acn-pk), [`PT4.Acn.pr`](VERIFY-DEFINITIONS.md#def-pt4-acn-pr), [`PT4.Acn.p1`](VERIFY-DEFINITIONS.md#def-pt4-acn-p1), [`PT4.Acn.p2`](VERIFY-DEFINITIONS.md#def-pt4-acn-p2).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER. Each facet of `P(a,b)` is the facet of an open cell, or one of the `7ab` sets of Lemma 12.5, or it has at most four vertices. It holds also for `a = 0` or `b = 0`.
- `acn a b` is `P(a,b)` with the normalization by the open cells only; the paper adds the `7ab` points. The two are projective images of each other, and their facets are the same sets of names.
- That the `7ab` sets are facets is Lemma 12.5.

### text of Section 12, before Proposition 12.8: the point p of Z

**Informal statement** (printed text):

> Let $Z$ be the set of all complex solutions. It contains $p$. By the computation in that proof, a point of $Z$ that is equivalent to $p$ is equal to $p$. So all other points of $Z$ are complex systems that are not equivalent to $p$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.equivalent_point_eq` (file `UniquePolytopes/Remarks/NearSolutions.lean`):

```lean
theorem UniquePolytopes.Text.equivalent_point_eq {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} {b : PT4Fin.Fct v → ℝ}
  {a : PT4Fin.Fct v → Fin d → ℝ} {B : Fin (d + 1) → ι} {T : SimpleGraph (ι ⊕ PT4Fin.Fct v)} [Fintype ι]
  (hf : PT4FlagP.FacetForms v b a) (hN : PL.F2.IsNorm v B T) :
  (∀ (k : PL.F2.Eqs v T), (MvPolynomial.eval (PL.F2.toC (PL.F2.base v b a))) (PL.F2.sys v b a B T k) = 0) ∧
    ∀ (z : PL.F2.Vars v → ℂ),
      (∀ (k : PL.F2.Eqs v T), (MvPolynomial.eval z) (PL.F2.sys v b a B T k) = 0) →
        (PT4FlagC.Equivalent (PT4FlagP.cx v) (fun (F : PT4Fin.Fct v) ↦ PT4FlagP.cf (b F) (a F))
            (fun (i : ι) (k : Fin (d + 1)) ↦ z (Sum.inl i, k)) fun (F : PT4Fin.Fct v) (k : Fin (d + 1)) ↦
            z (Sum.inr F, k)) →
          z = PL.F2.toC (PL.F2.base v b a)
```

```text
'UniquePolytopes.Text.equivalent_point_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4FlagP.FacetForms v b a` (named `hf`)
  - `PL.F2.IsNorm v B T` (named `hN`)

**Definitions of the project:** [`PT4Fin.Fct`](VERIFY-DEFINITIONS.md#def-pt4fin-fct), [`PT4FlagP.FacetForms`](VERIFY-DEFINITIONS.md#def-pt4flagp-facetforms), [`PL.F2.IsNorm`](VERIFY-DEFINITIONS.md#def-pl-f2-isnorm), [`PL.F2.Eqs`](VERIFY-DEFINITIONS.md#def-pl-f2-eqs), [`PL.F2.Vars`](VERIFY-DEFINITIONS.md#def-pl-f2-vars), [`PL.F2.toC`](VERIFY-DEFINITIONS.md#def-pl-f2-toc), [`PL.F2.base`](VERIFY-DEFINITIONS.md#def-pl-f2-base), [`PL.F2.sys`](VERIFY-DEFINITIONS.md#def-pl-f2-sys), [`PT4FlagC.Equivalent`](VERIFY-DEFINITIONS.md#def-pt4flagc-equivalent), [`PT4FlagP.cx`](VERIFY-DEFINITIONS.md#def-pt4flagp-cx), [`PT4FlagP.cf`](VERIFY-DEFINITIONS.md#def-pt4flagp-cf).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER. Every dimension `d`, and only a basis and a spanning tree are assumed.
- The last sentence is the same statement for the other points of `Z`.

### text of Section 12, the proof of Proposition 12.9 (b): a toric slack ideal, the matrix with the entries 0 and 1, and the bound 32

**Informal statement** (printed text):

> Setting every $t_j=1$ gives the binary nonincidence matrix as a zero of any toric slack ideal. Its rank is at most five, so at most five basis rows determine its columns. These columns are distinct, because a vertex is determined by the set of the facets that contain it. Hence $f_0\le2^5=32$ [...]

**Status:** proved.

**Lean theorem** `UniquePolytopes.Text.zero_one_matrix` (file `UniquePolytopes/Remarks/SlackRank.lean`):

```lean
theorem UniquePolytopes.Text.zero_one_matrix {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : PU6.IsPolytope v)
  (hT : PL.F2.IsToric (PL.F2.slackIdeal v)) :
  (UniquePolytopes.Text.matrix01 v).rank ≤ 5 ∧
    ∀ (i j : ι),
      i ≠ j →
        (fun (F : PT4Fin.Fct v) ↦ UniquePolytopes.Text.matrix01 v F i) ≠ fun (F : PT4Fin.Fct v) ↦
          UniquePolytopes.Text.matrix01 v F j
```

```text
'UniquePolytopes.Text.zero_one_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PL.F2.IsToric (PL.F2.slackIdeal v)` (named `hT`)

**Lean theorem** `ShortProofs.Slack.toric_vertices_le` (file `UniquePolytopes/ShortProofs/Slack.lean`):

```lean
theorem ShortProofs.Slack.toric_vertices_le {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : PU6.IsPolytope v)
  (hT : PL.F2.IsToric (PL.F2.slackIdeal v)) : Fintype.card ι ≤ 32
```

```text
'ShortProofs.Slack.toric_vertices_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PL.F2.IsToric (PL.F2.slackIdeal v)` (named `hT`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PL.F2.IsToric`](VERIFY-DEFINITIONS.md#def-pl-f2-istoric), [`PL.F2.NI`](VERIFY-DEFINITIONS.md#def-pl-f2-ni), [`PL.F2.slackIdeal`](VERIFY-DEFINITIONS.md#def-pl-f2-slackideal), [`PT4Fin.Fct`](VERIFY-DEFINITIONS.md#def-pt4fin-fct), [`UniquePolytopes.Text.matrix01`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-text-matrix01).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `zero_one_matrix` SAME, for the rank and the different columns. The bound 32 is `ShortProofs.Slack.toric_vertices_le`, SAME.
- The bound 32 is `ShortProofs.Slack.toric_vertices_le`; its statement is in the entry on Proposition 12.9.
- The first sentence is a step of the Lean proof. It is not a part of the formal statement.

### text of Section 12, after Proposition 12.9: the positive semidefinite rank

**Informal statement** (printed text):

> It is at least $5$ for each $4$-polytope, and there are exactly $31$ combinatorial types of $4$-polytopes for which it can be equal to $5$. In eleven of them each realization has the rank $5$, and these are the types in the list of Shephard [GPRT]. So all but finitely many types in Theorem 1.1 for $d=4$ have a rank larger than $5$.

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): Gouveia, Pashkovich, Robinson and Thomas 2017 (J. Combin. Theory Ser. A 145), Theorem 4.1 and Section 1, is the named hypothesis GPRT.

**Lean theorem** `UniquePolytopes.PsdRank.rank_of_unique` (file `UniquePolytopes/Remarks/PsdRank.lean`):

```lean
theorem UniquePolytopes.PsdRank.rank_of_unique (cited : UniquePolytopes.PsdRank.GPRT) :
  (∃ (V : ℕ → Type) (x : (t : ℕ) → Fintype (V t)) (v : (t : ℕ) → V t → Fin 4 → ℝ),
      (∀ (t : ℕ), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
        ∀ (s t : ℕ), s ≠ t → ¬PU6.CombEquiv (v s) (v t)) ∧
    ∀ (V : ℕ → Type) (x : (t : ℕ) → Fintype (V t)) (v : (t : ℕ) → V t → Fin 4 → ℝ),
      (∀ (t : ℕ), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) →
        (∀ (s t : ℕ), s ≠ t → ¬PU6.CombEquiv (v s) (v t)) →
          {t : ℕ |
                ¬∀ (κ : Type) (x : Fintype κ) (w : κ → Fin 4 → ℝ),
                    PU6.IsPolytope w → PU6.CombEquiv (v t) w → 5 < UniquePolytopes.PsdRank.psdRank w}.encard ≤
            31
```

```text
'UniquePolytopes.PsdRank.rank_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `cited : UniquePolytopes.PsdRank.GPRT`. Source: J. Gouveia, K. Pashkovich, R. Robinson and R. Thomas, J. Combin. Theory Ser. A 145 (2017), Theorem 4.1 and Section 1.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.PsdRank.rank_larger` (file `UniquePolytopes/Remarks/PsdRank.lean`):

```lean
theorem UniquePolytopes.PsdRank.rank_larger (cited : UniquePolytopes.PsdRank.GPRT) {T : Type} (V : T → Type)
  [(t : T) → Fintype (V t)] (v : (t : T) → V t → Fin 4 → ℝ) (ne : ∀ (s t : T), s ≠ t → ¬PU6.CombEquiv (v s) (v t)) :
  {t : T |
        ¬∀ (κ : Type) (x : Fintype κ) (w : κ → Fin 4 → ℝ),
            PU6.IsPolytope w → PU6.CombEquiv (v t) w → 5 < UniquePolytopes.PsdRank.psdRank w}.encard ≤
    31
```

```text
'UniquePolytopes.PsdRank.rank_larger' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `cited : UniquePolytopes.PsdRank.GPRT`. Source: J. Gouveia, K. Pashkovich, R. Robinson and R. Thomas, J. Combin. Theory Ser. A 145 (2017), Theorem 4.1 and Section 1.
- Conditions of the statement itself:
  - `∀ (s t : T), s ≠ t → ¬PU6.CombEquiv (v s) (v t)` (named `ne`)

**Definitions of the project:** [`UniquePolytopes.PsdRank.GPRT`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-psdrank-gprt), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PU6.CombEquiv`](VERIFY-DEFINITIONS.md#def-pu6-combequiv), [`UniquePolytopes.PsdRank.psdRank`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-psdrank-psdrank).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER for both theorems. At most 31 types are left out, and the bound is for each realization of a type.
- `GPRT` is a hypothesis: the rank is at least 5 for each 4-polytope, and there are exactly 31 types for which it can be 5 (Gouveia, Pashkovich, Robinson and Thomas, J. Combin. Theory Ser. A 145 (2017), Theorem 4.1 and Section 1; read in arXiv:1506.00187). The paper cites the same source.
- `rank_of_unique` is the sentence on Theorem 1.1. `rank_larger` is the same for each family of 4-polytopes of pairwise different types.
- Not stated: that for the eleven types in the list of Shephard each realization has the rank 5. This is a citation.

### the definitions of Sections 2 and 12 in their usual form (projective map, combinatorial type, slack ideal)

**Informal statement** (printed text):

> A *projective map* of a polytope $P\subset\mathbb R^d$ is a map that is induced by a linear bijection of $\mathbb R^{d+1}$ and is defined at all points of $P$. [...] Two polytopes are *combinatorially equivalent*, or have the same *combinatorial type*, if their face lattices are isomorphic. [...]
>
> The slack ideal consists of all complex polynomials $h$ in the unknowns for which the product of $h$ and some monomial is in the ideal of the $6\times6$ minors of this matrix.

**Status:** proved.

**Lean theorem** `UniquePolytopes.UsualForms.projIso_iff` (file `UniquePolytopes/UsualForms.lean`):

```lean
theorem UniquePolytopes.UsualForms.projIso_iff {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) :
  UniquePolytopes.Challenge.IsProjIso v w σ ↔
    ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)),
      (∀ x ∈ (convexHull ℝ) (Set.range v), (g (1, x)).1 ≠ 0) ∧
        UniquePolytopes.UsualForms.pm g '' (convexHull ℝ) (Set.range v) = (convexHull ℝ) (Set.range w) ∧
          ∀ (i : ι), UniquePolytopes.UsualForms.pm g (v i) = w (σ i)
```

```text
'UniquePolytopes.UsualForms.projIso_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.UsualForms.combEquiv_iff` (file `UniquePolytopes/UsualForms.lean`):

```lean
theorem UniquePolytopes.UsualForms.combEquiv_iff {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ} {v : ι → Fin d → ℝ}
  {w : κ → Fin d → ℝ} (hv : UniquePolytopes.Challenge.IsPolytope v) (hw : UniquePolytopes.Challenge.IsPolytope w) :
  UniquePolytopes.Challenge.CombEquiv v w ↔
    Nonempty
      ({ F : Set (Fin d → ℝ) // IsExposed ℝ ((convexHull ℝ) (Set.range v)) F } ≃o
        { F : Set (Fin d → ℝ) // IsExposed ℝ ((convexHull ℝ) (Set.range w)) F })
```

```text
'UniquePolytopes.UsualForms.combEquiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)
  - `UniquePolytopes.Challenge.IsPolytope w` (named `hw`)

**Lean theorem** `UniquePolytopes.UsualForms.slack_iff_pow` (file `UniquePolytopes/UsualForms.lean`):

```lean
theorem UniquePolytopes.UsualForms.slack_iff_pow.{u_1} (K : Type u_1) [CommRing K] {V : Type} [Finite V] {d : ℕ}
  (v : V → Fin d → ℝ) (f : MvPolynomial (PT4.Slk.Pr v) K) :
  f ∈ PT4.Slk.slackIdeal K v ↔ ∃ (k : ℕ), (∏ᶠ (p : PT4.Slk.Pr v), MvPolynomial.X p) ^ k * f ∈ PT4.Slk.minorIdeal K v
```

```text
'UniquePolytopes.UsualForms.slack_iff_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)

**Lean theorem** `UniquePolytopes.UsualForms.slack_agree` (file `UniquePolytopes/UsualForms.lean`):

```lean
theorem UniquePolytopes.UsualForms.slack_agree {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ}
  (hv : UniquePolytopes.Challenge.IsPolytope v) (f : MvPolynomial (PL.F2.NI v) ℂ) :
  f ∈ PL.F2.slackIdeal v ↔ (MvPolynomial.rename ⇑(UniquePolytopes.UsualForms.pairs hv)) f ∈ PT4.Slk.slackIdeal ℂ v
```

```text
'UniquePolytopes.UsualForms.slack_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)

**Definitions of the project:** [`UniquePolytopes.Challenge.IsProjIso`](VERIFY.md#def-uniquepolytopes-challenge-isprojiso), [`UniquePolytopes.UsualForms.pm`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-usualforms-pm), [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.CombEquiv`](VERIFY.md#def-uniquepolytopes-challenge-combequiv), [`PT4.Slk.Pr`](VERIFY-DEFINITIONS.md#def-pt4-slk-pr), [`PT4.Slk.slackIdeal`](VERIFY-DEFINITIONS.md#def-pt4-slk-slackideal), [`PT4.Slk.minorIdeal`](VERIFY-DEFINITIONS.md#def-pt4-slk-minorideal), [`PL.F2.NI`](VERIFY-DEFINITIONS.md#def-pl-f2-ni), [`PL.F2.slackIdeal`](VERIFY-DEFINITIONS.md#def-pl-f2-slackideal), [`UniquePolytopes.UsualForms.pairs`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-usualforms-pairs).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- These theorems are not in the paper. They show that the Lean definitions, which are for lists of vertices, are the printed ones. A separate reader read the Lean statements, without comments and proofs, and compared them with the print: `projIso_iff`, `combEquiv_iff` and `slack_agree` SAME, `slack_iff_pow` STRONGER (each dimension and each commutative ring).
- `projIso_iff`: `IsProjIso` has one condition for each vertex. It is the same as a projective map that is defined at all points of the convex hull, takes it onto the other convex hull, and induces the given bijection of the vertices.
- `combEquiv_iff`: `CombEquiv` is the same as an isomorphism of the ordered sets of all exposed faces of the two convex hulls. The empty face and the whole polytope are in these sets.
- `slack_iff_pow`: the slack ideal of Proposition 12.25 (`PT4.Slk.slackIdeal`) is the saturation of the ideal of the minors by the product of all unknowns. `slack_agree`: over $\mathbb C$ it is the slack ideal of Proposition 12.9 (`PL.F2.slackIdeal`), up to the names of the facets.
