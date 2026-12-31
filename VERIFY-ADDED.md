# Verification guide, continued: the statements that version 2 of the paper adds

This file belongs to [VERIFY.md](VERIFY.md), release `unique-polytopes-v2.5`. It has the last rows of `CLAIMS.tsv`, in the same form as [VERIFY-STATEMENTS.md](VERIFY-STATEMENTS.md). "Section 1", "Section 4" and "Section 5" of the guide are sections of that file. "Section 12" and the like are sections of the paper.

### 11.8, proposition

**Informal statement** (printed text):

> Let $P$ be a projectively unique $d$-polytope with $N$ vertices. Then the degree over $\mathbb Q$ of the least field of realization of $P$ is at most $(2d+3)^{d(N-d-1)}$.
>
> For $d=4$ this is $11^{4(N-5)}$. So a projectively unique $4$-polytope with the least field $K$ has at least
> \[
> 5+\frac{\log\,[K:\mathbb Q]}{4\log 11}
> \]
> vertices.
>
> [...] If a system of polynomials of degree at most $D$ in $s$ unknowns has integer coefficients, then each coordinate of an isolated real solution is an algebraic number of degree at most $(2D+1)^s$ [HKLMT, Theorem 23]. The same bound holds for the degree of the field that all coordinates $c_1,\dots,c_s$ of the solution generate.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Degree.least_field_degree_printed` (file `UniquePolytopes/Remarks/LeastFieldDegree.lean`):

```lean
theorem UniquePolytopes.Degree.least_field_degree_printed {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ)
  (hv : UniquePolytopes.Challenge.IsPolytope v) (hu : UniquePolytopes.Challenge.ProjectivelyUnique v) :
  ∃ (K : Subfield ℝ),
    FiniteDimensional ℚ ↥K ∧
      (∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver v L ↔ K ≤ L) ∧
        Module.finrank ℚ ↥K ≤ (2 * d + 3) ^ (d * (Fintype.card ι - d - 1))
```

```text
'UniquePolytopes.Degree.least_field_degree_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)
  - `UniquePolytopes.Challenge.ProjectivelyUnique v` (named `hu`)

**Lean theorem** `UniquePolytopes.Degree.least_field_degree` (file `UniquePolytopes/Remarks/LeastFieldDegree.lean`):

```lean
theorem UniquePolytopes.Degree.least_field_degree {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ)
  (hv : UniquePolytopes.Challenge.IsPolytope v) (hu : UniquePolytopes.Challenge.ProjectivelyUnique v) :
  ∃ (K : Subfield ℝ),
    FiniteDimensional ℚ ↥K ∧
      (∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver v L ↔ K ≤ L) ∧
        Module.finrank ℚ ↥K ≤ (2 * d + 2) ^ (d * (Fintype.card ι - d - 1))
```

```text
'UniquePolytopes.Degree.least_field_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)
  - `UniquePolytopes.Challenge.ProjectivelyUnique v` (named `hu`)

**Lean theorem** `UniquePolytopes.Degree.small_field` (file `UniquePolytopes/Remarks/LeastFieldDegree.lean`):

```lean
theorem UniquePolytopes.Degree.small_field {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ)
  (hv : UniquePolytopes.Challenge.IsPolytope v) (hu : UniquePolytopes.Challenge.ProjectivelyUnique v) :
  ∃ (L : IntermediateField ℚ ℝ),
    FiniteDimensional ℚ ↥L ∧
      Module.finrank ℚ ↥L ≤ (2 * d + 2) ^ (d * (Fintype.card ι - d - 1)) ∧
        UniquePolytopes.Challenge.HasRealizationOver v L.toSubfield
```

```text
'UniquePolytopes.Degree.small_field' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)
  - `UniquePolytopes.Challenge.ProjectivelyUnique v` (named `hu`)

**Definitions of the project:** [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.HasRealizationOver`](VERIFY.md#def-uniquepolytopes-challenge-hasrealizationover).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `least_field_degree_printed` SAME. `isolated_degree` STRONGER.
- Second reading: `least_field_degree` STRONGER and `small_field` STRONGER: they have the base `2d+2` in place of `2d+3`. `small_field` gives some field with a realization and this degree, and does not name the least field. `least_field_degree_printed` follows from them.
- The proof of Proposition 11.8 in Lean differs from the print in one step: the bound for isolated solutions is proved, and the paper cites it.
- `vertices_ge`: the statement reader said WEAKER for this statement alone, because it does not say that the least field has finite degree over ℚ. `least_field_degree_printed` says it, and the two together are SAME.
- `HasRealizationOver v L`: the polytope with the vertex list `v` has a realization with all coordinates in the subfield `L` of ℝ. The least field `K` is given by its definition.
- `isolated_degree` is the bound for isolated real zeros for one polynomial `g ≥ 0` of degree at most `e`, with the bound `e^s`. For a system of polynomials of degree at most `D` take the sum of their squares and `e = 2D`; this step is not in the Lean statement. The paper cites a bound with the base `2D+1` for systems. It is proved here, so no published theorem is a hypothesis.

### text after Proposition 11.8: the bound for d = 4

**Informal statement** (printed text):

> Let $P$ be a projectively unique $d$-polytope with $N$ vertices. Then the degree over $\mathbb Q$ of the least field of realization of $P$ is at most $(2d+3)^{d(N-d-1)}$.
>
> For $d=4$ this is $11^{4(N-5)}$. So a projectively unique $4$-polytope with the least field $K$ has at least
> \[
> 5+\frac{\log\,[K:\mathbb Q]}{4\log 11}
> \]
> vertices.
>
> [...] If a system of polynomials of degree at most $D$ in $s$ unknowns has integer coefficients, then each coordinate of an isolated real solution is an algebraic number of degree at most $(2D+1)^s$ [HKLMT, Theorem 23]. The same bound holds for the degree of the field that all coordinates $c_1,\dots,c_s$ of the solution generate.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Degree.vertices_ge` (file `UniquePolytopes/Remarks/LeastFieldDegree.lean`):

```lean
theorem UniquePolytopes.Degree.vertices_ge {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ)
  (hv : UniquePolytopes.Challenge.IsPolytope v) (hu : UniquePolytopes.Challenge.ProjectivelyUnique v) (K : Subfield ℝ)
  (hK : ∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver v L ↔ K ≤ L) :
  Module.finrank ℚ ↥K ≤ 11 ^ (4 * (Fintype.card ι - 5)) ∧
    5 + Real.log ↑(Module.finrank ℚ ↥K) / (4 * Real.log 11) ≤ ↑(Fintype.card ι)
```

```text
'UniquePolytopes.Degree.vertices_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)
  - `UniquePolytopes.Challenge.ProjectivelyUnique v` (named `hu`)
  - `∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver v L ↔ K ≤ L` (named `hK`)

**Lean theorem** `UniquePolytopes.Degree.least_field_degree_printed` (file `UniquePolytopes/Remarks/LeastFieldDegree.lean`):

```lean
theorem UniquePolytopes.Degree.least_field_degree_printed {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ)
  (hv : UniquePolytopes.Challenge.IsPolytope v) (hu : UniquePolytopes.Challenge.ProjectivelyUnique v) :
  ∃ (K : Subfield ℝ),
    FiniteDimensional ℚ ↥K ∧
      (∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver v L ↔ K ≤ L) ∧
        Module.finrank ℚ ↥K ≤ (2 * d + 3) ^ (d * (Fintype.card ι - d - 1))
```

```text
'UniquePolytopes.Degree.least_field_degree_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)
  - `UniquePolytopes.Challenge.ProjectivelyUnique v` (named `hu`)

**Definitions of the project:** [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.HasRealizationOver`](VERIFY.md#def-uniquepolytopes-challenge-hasrealizationover).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `least_field_degree_printed` SAME. `isolated_degree` STRONGER.
- Second reading: `least_field_degree` STRONGER and `small_field` STRONGER: they have the base `2d+2` in place of `2d+3`. `small_field` gives some field with a realization and this degree, and does not name the least field. `least_field_degree_printed` follows from them.
- The proof of Proposition 11.8 in Lean differs from the print in one step: the bound for isolated solutions is proved, and the paper cites it.
- `vertices_ge`: the statement reader said WEAKER for this statement alone, because it does not say that the least field has finite degree over ℚ. `least_field_degree_printed` says it, and the two together are SAME.
- `HasRealizationOver v L`: the polytope with the vertex list `v` has a realization with all coordinates in the subfield `L` of ℝ. The least field `K` is given by its definition.
- `isolated_degree` is the bound for isolated real zeros for one polynomial `g ≥ 0` of degree at most `e`, with the bound `e^s`. For a system of polynomials of degree at most `D` take the sum of their squares and `e = 2D`; this step is not in the Lean statement. The paper cites a bound with the base `2D+1` for systems. It is proved here, so no published theorem is a hypothesis.

### text before the proof of Proposition 11.8: the degree of the field of an isolated real zero

**Informal statement** (printed text):

> Let $P$ be a projectively unique $d$-polytope with $N$ vertices. Then the degree over $\mathbb Q$ of the least field of realization of $P$ is at most $(2d+3)^{d(N-d-1)}$.
>
> For $d=4$ this is $11^{4(N-5)}$. So a projectively unique $4$-polytope with the least field $K$ has at least
> \[
> 5+\frac{\log\,[K:\mathbb Q]}{4\log 11}
> \]
> vertices.
>
> [...] If a system of polynomials of degree at most $D$ in $s$ unknowns has integer coefficients, then each coordinate of an isolated real solution is an algebraic number of degree at most $(2D+1)^s$ [HKLMT, Theorem 23]. The same bound holds for the degree of the field that all coordinates $c_1,\dots,c_s$ of the solution generate.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Degree.isolated_degree` (file `UniquePolytopes/Remarks/LeastFieldDegree.lean`):

```lean
theorem UniquePolytopes.Degree.isolated_degree {σ : Type} [Fintype σ] [DecidableEq σ] {e : ℕ} (he : 1 ≤ e)
  (g : MvPolynomial σ ℚ) (hg : g.totalDegree ≤ e) (pos : ∀ (x : σ → ℝ), 0 ≤ (MvPolynomial.aeval x) g) {a : σ → ℝ}
  (h0 : (MvPolynomial.aeval a) g = 0) (hi : ∀ᶠ (x : σ → ℝ) in nhds a, (MvPolynomial.aeval x) g = 0 → x = a) :
  FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ (Set.range a)) ∧
    Module.finrank ℚ ↥(IntermediateField.adjoin ℚ (Set.range a)) ≤ e ^ Fintype.card σ
```

```text
'UniquePolytopes.Degree.isolated_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ e` (named `he`)
  - `g.totalDegree ≤ e` (named `hg`)
  - `∀ (x : σ → ℝ), 0 ≤ (MvPolynomial.aeval x) g` (named `pos`)
  - `(MvPolynomial.aeval a) g = 0` (named `h0`)
  - `∀ᶠ (x : σ → ℝ) in nhds a, (MvPolynomial.aeval x) g = 0 → x = a` (named `hi`)

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `least_field_degree_printed` SAME. `isolated_degree` STRONGER.
- Second reading: `least_field_degree` STRONGER and `small_field` STRONGER: they have the base `2d+2` in place of `2d+3`. `small_field` gives some field with a realization and this degree, and does not name the least field. `least_field_degree_printed` follows from them.
- The proof of Proposition 11.8 in Lean differs from the print in one step: the bound for isolated solutions is proved, and the paper cites it.
- `vertices_ge`: the statement reader said WEAKER for this statement alone, because it does not say that the least field has finite degree over ℚ. `least_field_degree_printed` says it, and the two together are SAME.
- `HasRealizationOver v L`: the polytope with the vertex list `v` has a realization with all coordinates in the subfield `L` of ℝ. The least field `K` is given by its definition.
- `isolated_degree` is the bound for isolated real zeros for one polynomial `g ≥ 0` of degree at most `e`, with the bound `e^s`. For a system of polynomials of degree at most `D` take the sum of their squares and `e = 2D`; this step is not in the Lean statement. The paper cites a bound with the base `2D+1` for systems. It is proved here, so no published theorem is a hypothesis.

### 11.7, proposition

**Informal statement** (printed text):

> There is a number $c_0>0$ with the following property. Let $0<\varepsilon\le1$. For all sufficiently large $N$ and for each integer $k$ with $0\le k\le c_0\varepsilon N$ there are at least $N^{(4-\varepsilon)N}$ combinatorial types of projectively unique $4$-polytopes with exactly $N$ vertices and with the least field of realization $\mathbb Q(2^{1/2^k})$. This field has degree $2^k$ over $\mathbb Q$.
>
> Here the bound for $N$ depends only on $\varepsilon$, and not on $k$. For $k=\lfloor c_0\varepsilon N\rfloor$ the degree is more than $2^{c_0\varepsilon N-1}$. With $\varepsilon=1$ this gives, for every sufficiently large $N$, a projectively unique $4$-polytope with exactly $N$ vertices whose least field of realization has degree more than $2^{c_0N-1}$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Strength.degree_count` (file `UniquePolytopes/Remarks/DegreeCount.lean`):

```lean
theorem UniquePolytopes.Strength.degree_count :
  ∃ (c₀ : ℝ),
    0 < c₀ ∧
      ∀ (ε : ℝ),
        0 < ε →
          ε ≤ 1 →
            ∃ (N0 : ℕ),
              ∀ (N : ℕ),
                N0 ≤ N →
                  ∀ (i : ℕ),
                    ↑i ≤ c₀ * ε * ↑N →
                      ∃ (k : ℕ) (V : Fin k → Type) (x : (t : Fin k) → Fintype (V t)) (v :
                        (t : Fin k) → V t → Fin 4 → ℝ),
                        ↑N ^ ((4 - ε) * ↑N) ≤ ↑k ∧
                          (∀ (t : Fin k),
                              UniquePolytopes.Challenge.IsPolytope (v t) ∧
                                UniquePolytopes.Challenge.ProjectivelyUnique (v t) ∧
                                  Fintype.card (V t) = N ∧
                                    ∀ (L : Subfield ℝ),
                                      UniquePolytopes.Challenge.HasRealizationOver (v t) L ↔
                                        ℚ⟮2 ^ (1 / 2 ^ i)⟯.toSubfield ≤ L) ∧
                            ∀ (t t' : Fin k), t ≠ t' → ¬UniquePolytopes.Challenge.CombEquiv (v t) (v t')
```

```text
'UniquePolytopes.Strength.degree_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Strength.finrank_two` (file `UniquePolytopes/Remarks/DegreeCount.lean`):

```lean
theorem UniquePolytopes.Strength.finrank_two (i : ℕ) : Module.finrank ℚ ↥ℚ⟮2 ^ (1 / 2 ^ i)⟯.toSubfield = 2 ^ i
```

```text
'UniquePolytopes.Strength.finrank_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.HasRealizationOver`](VERIFY.md#def-uniquepolytopes-challenge-hasrealizationover), [`UniquePolytopes.Challenge.CombEquiv`](VERIFY.md#def-uniquepolytopes-challenge-combequiv).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `degree_count` with `finrank_two` SAME. `degree_count_field` SAME, for an earlier wording; it also gives $N^{(4-\varepsilon)N}$ types for one field.
- The two sentences after the proposition are `degree_count_large` (with $k=\lfloor c_0\varepsilon N\rfloor$; the number `c₀` is that of the proposition) and `degree_large` (with $\varepsilon=1$). `degree_count_large` is also the text of Section 1 on many types with one common least field of degree more than $2^{c_0\varepsilon N-1}$. A separate AI reader compared these two theorems with the print, without the proofs. `degree_large`: FAITHFUL. `degree_count_large`: FAITHFUL for the first printed sentence and for the sentence of Section 1, and only on a smaller scope for the second printed sentence, because it does not name the field $\mathbb Q(2^{1/2^k})$ with $k=\lfloor c_0\varepsilon N\rfloor$ and its degree. `degree_count_floor` has the full text.
- `degree_count_floor` (file `Remarks/DegreeCountFloor.lean`) has the proposition and the three sentences after it with one number `c₀`: for $k=\lfloor c_0\varepsilon N\rfloor$ the field is `rootField k`, that is $\mathbb Q(2^{1/2^k})$, its degree is $2^k$, and this is more than $2^{c_0\varepsilon N-1}$. `ManyTypes ε N K` says that at least $N^{(4-\varepsilon)N}$ types have the least field `K`. A separate AI reader compared it with the print, without the proof: FAITHFUL, with no difference that weakens the printed text.
- `degree_count_field` has each $\varepsilon>0$ and a degree of at least `2 ^ (c * N)` with some number `c > 0`; its reader compared it with an earlier wording.
- The bound `N0` depends only on `ε`. The printed `k` is `i` in Lean.
- The declarations of `Remarks/DegreeCountSteps.lean` are also in `Remarks/DenseSystem.lean` and `Remarks/ManyTypesPerField.lean`. They are repeated under another name, so that these theorems can be imported together with the other modules of this folder.

### text after Proposition 11.7: a degree that is exponential in N

**Informal statement** (printed text):

> There is a number $c_0>0$ with the following property. Let $0<\varepsilon\le1$. For all sufficiently large $N$ and for each integer $k$ with $0\le k\le c_0\varepsilon N$ there are at least $N^{(4-\varepsilon)N}$ combinatorial types of projectively unique $4$-polytopes with exactly $N$ vertices and with the least field of realization $\mathbb Q(2^{1/2^k})$. This field has degree $2^k$ over $\mathbb Q$.
>
> Here the bound for $N$ depends only on $\varepsilon$, and not on $k$. For $k=\lfloor c_0\varepsilon N\rfloor$ the degree is more than $2^{c_0\varepsilon N-1}$. With $\varepsilon=1$ this gives, for every sufficiently large $N$, a projectively unique $4$-polytope with exactly $N$ vertices whose least field of realization has degree more than $2^{c_0N-1}$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Strength.degree_count_large` (file `UniquePolytopes/Remarks/DegreeCount.lean`):

```lean
theorem UniquePolytopes.Strength.degree_count_large :
  ∃ (c₀ : ℝ),
    0 < c₀ ∧
      (∀ (ε : ℝ),
          0 < ε →
            ε ≤ 1 →
              ∃ (N0 : ℕ),
                ∀ (N : ℕ),
                  N0 ≤ N →
                    ∀ (i : ℕ),
                      ↑i ≤ c₀ * ε * ↑N →
                        ∃ (k : ℕ) (V : Fin k → Type) (x : (t : Fin k) → Fintype (V t)) (v :
                          (t : Fin k) → V t → Fin 4 → ℝ),
                          ↑N ^ ((4 - ε) * ↑N) ≤ ↑k ∧
                            (∀ (t : Fin k),
                                UniquePolytopes.Challenge.IsPolytope (v t) ∧
                                  UniquePolytopes.Challenge.ProjectivelyUnique (v t) ∧
                                    Fintype.card (V t) = N ∧
                                      ∀ (L : Subfield ℝ),
                                        UniquePolytopes.Challenge.HasRealizationOver (v t) L ↔
                                          ℚ⟮2 ^ (1 / 2 ^ i)⟯.toSubfield ≤ L) ∧
                              ∀ (t t' : Fin k), t ≠ t' → ¬UniquePolytopes.Challenge.CombEquiv (v t) (v t')) ∧
        ∀ (ε : ℝ),
          0 < ε →
            ε ≤ 1 →
              ∃ (N0 : ℕ),
                ∀ (N : ℕ),
                  N0 ≤ N →
                    ∃ (K : Subfield ℝ),
                      FiniteDimensional ℚ ↥K ∧
                        2 ^ (c₀ * ε * ↑N - 1) < ↑(Module.finrank ℚ ↥K) ∧
                          ∃ (k : ℕ) (V : Fin k → Type) (x : (t : Fin k) → Fintype (V t)) (v :
                            (t : Fin k) → V t → Fin 4 → ℝ),
                            ↑N ^ ((4 - ε) * ↑N) ≤ ↑k ∧
                              (∀ (t : Fin k),
                                  UniquePolytopes.Challenge.IsPolytope (v t) ∧
                                    UniquePolytopes.Challenge.ProjectivelyUnique (v t) ∧
                                      Fintype.card (V t) = N ∧
                                        ∀ (L : Subfield ℝ),
                                          UniquePolytopes.Challenge.HasRealizationOver (v t) L ↔ K ≤ L) ∧
                                ∀ (t t' : Fin k), t ≠ t' → ¬UniquePolytopes.Challenge.CombEquiv (v t) (v t')
```

```text
'UniquePolytopes.Strength.degree_count_large' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Strength.degree_large` (file `UniquePolytopes/Remarks/DegreeCount.lean`):

```lean
theorem UniquePolytopes.Strength.degree_large :
  ∃ (c₀ : ℝ),
    0 < c₀ ∧
      ∃ (N0 : ℕ),
        ∀ (N : ℕ),
          N0 ≤ N →
            ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (K : Subfield ℝ),
              UniquePolytopes.Challenge.IsPolytope v ∧
                UniquePolytopes.Challenge.ProjectivelyUnique v ∧
                  Fintype.card V = N ∧
                    FiniteDimensional ℚ ↥K ∧
                      (∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver v L ↔ K ≤ L) ∧
                        2 ^ (c₀ * ↑N - 1) < ↑(Module.finrank ℚ ↥K)
```

```text
'UniquePolytopes.Strength.degree_large' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.Strength.degree_count_field` (file `UniquePolytopes/Remarks/DegreeCount.lean`):

```lean
theorem UniquePolytopes.Strength.degree_count_field (ε : ℝ) (hε : 0 < ε) :
  ∃ (c : ℝ),
    0 < c ∧
      ∃ (N0 : ℕ),
        ∀ (N : ℕ),
          N0 ≤ N →
            ∃ (K : Subfield ℝ),
              FiniteDimensional ℚ ↥K ∧
                2 ^ (c * ↑N) ≤ ↑(Module.finrank ℚ ↥K) ∧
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
'UniquePolytopes.Strength.degree_count_field' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < ε` (named `hε`)

**Lean theorem** `UniquePolytopes.PrintedForms.degree_count_floor` (file `UniquePolytopes/Remarks/DegreeCountFloor.lean`):

```lean
theorem UniquePolytopes.PrintedForms.degree_count_floor :
  ∃ (c₀ : ℝ),
    0 < c₀ ∧
      (∀ (ε : ℝ),
          0 < ε →
            ε ≤ 1 →
              ∃ (N0 : ℕ),
                ∀ (N : ℕ),
                  N0 ≤ N →
                    (∀ (k : ℕ),
                        ↑k ≤ c₀ * ε * ↑N →
                          UniquePolytopes.PrintedForms.ManyTypes ε N (UniquePolytopes.PrintedForms.rootField k) ∧
                            Module.finrank ℚ ↥(UniquePolytopes.PrintedForms.rootField k) = 2 ^ k) ∧
                      ∀ (k : ℕ),
                        k = ⌊c₀ * ε * ↑N⌋₊ →
                          UniquePolytopes.PrintedForms.ManyTypes ε N (UniquePolytopes.PrintedForms.rootField k) ∧
                            Module.finrank ℚ ↥(UniquePolytopes.PrintedForms.rootField k) = 2 ^ k ∧
                              2 ^ (c₀ * ε * ↑N - 1) <
                                ↑(Module.finrank ℚ ↥(UniquePolytopes.PrintedForms.rootField k))) ∧
        ∃ (N0 : ℕ),
          ∀ (N : ℕ),
            N0 ≤ N →
              ∀ (k : ℕ),
                k = ⌊c₀ * ↑N⌋₊ →
                  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ),
                    UniquePolytopes.Challenge.IsPolytope v ∧
                      UniquePolytopes.Challenge.ProjectivelyUnique v ∧
                        Fintype.card V = N ∧
                          (∀ (L : Subfield ℝ),
                              UniquePolytopes.Challenge.HasRealizationOver v L ↔
                                UniquePolytopes.PrintedForms.rootField k ≤ L) ∧
                            Module.finrank ℚ ↥(UniquePolytopes.PrintedForms.rootField k) = 2 ^ k ∧
                              2 ^ (c₀ * ↑N - 1) < ↑(Module.finrank ℚ ↥(UniquePolytopes.PrintedForms.rootField k))
```

```text
'UniquePolytopes.PrintedForms.degree_count_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.HasRealizationOver`](VERIFY.md#def-uniquepolytopes-challenge-hasrealizationover), [`UniquePolytopes.Challenge.CombEquiv`](VERIFY.md#def-uniquepolytopes-challenge-combequiv), [`UniquePolytopes.PrintedForms.ManyTypes`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-printedforms-manytypes), [`UniquePolytopes.PrintedForms.rootField`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-printedforms-rootfield), [`UniquePolytopes.Challenge.IsCombIso`](VERIFY.md#def-uniquepolytopes-challenge-iscombiso), [`UniquePolytopes.Challenge.IsFace`](VERIFY.md#def-uniquepolytopes-challenge-isface), [`UniquePolytopes.Challenge.IsProjIso`](VERIFY.md#def-uniquepolytopes-challenge-isprojiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: `degree_count` with `finrank_two` SAME. `degree_count_field` SAME, for an earlier wording; it also gives $N^{(4-\varepsilon)N}$ types for one field.
- The two sentences after the proposition are `degree_count_large` (with $k=\lfloor c_0\varepsilon N\rfloor$; the number `c₀` is that of the proposition) and `degree_large` (with $\varepsilon=1$). `degree_count_large` is also the text of Section 1 on many types with one common least field of degree more than $2^{c_0\varepsilon N-1}$. A separate AI reader compared these two theorems with the print, without the proofs. `degree_large`: FAITHFUL. `degree_count_large`: FAITHFUL for the first printed sentence and for the sentence of Section 1, and only on a smaller scope for the second printed sentence, because it does not name the field $\mathbb Q(2^{1/2^k})$ with $k=\lfloor c_0\varepsilon N\rfloor$ and its degree. `degree_count_floor` has the full text.
- `degree_count_floor` (file `Remarks/DegreeCountFloor.lean`) has the proposition and the three sentences after it with one number `c₀`: for $k=\lfloor c_0\varepsilon N\rfloor$ the field is `rootField k`, that is $\mathbb Q(2^{1/2^k})$, its degree is $2^k$, and this is more than $2^{c_0\varepsilon N-1}$. `ManyTypes ε N K` says that at least $N^{(4-\varepsilon)N}$ types have the least field `K`. A separate AI reader compared it with the print, without the proof: FAITHFUL, with no difference that weakens the printed text.
- `degree_count_field` has each $\varepsilon>0$ and a degree of at least `2 ^ (c * N)` with some number `c > 0`; its reader compared it with an earlier wording.
- The bound `N0` depends only on `ε`. The printed `k` is `i` in Lean.
- The declarations of `Remarks/DegreeCountSteps.lean` are also in `Remarks/DenseSystem.lean` and `Remarks/ManyTypesPerField.lean`. They are repeated under another name, so that these theorems can be imported together with the other modules of this folder.

### 12.15, lemma

**Informal statement** (printed text):

> Let $P$ be a $4$-polytope that is not a pyramid, with a choice of the five vertices and of the tree. The solutions over $A$ of the normalized system with the residue $p$ correspond bijectively and naturally to the classes of $A$-realizations of $P$. The class of a solution is the class of its vectors.

**Status:** proved.

**Lean theorem** `PT4.Ger.norm_iso` (file `Library/LocalStructure/NormalizedSystem.lean`):

```lean
theorem PT4.Ger.norm_iso {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {a : PT4.GConv.Fac v → Fin (d + 1) → ℝ} {b : Fin (d + 1) → V}
  {T : SimpleGraph (V ⊕ PT4.GConv.Fac v)} [Finite V] (hv : PU6.IsPolytope v) (N : PT4.Ger.Norm v a b T) :
  ∃ (f :
    (A : Type) →
      [inst : CommRing A] →
        [inst_1 : Algebra ℝ A] →
          (L : PT4.LocSch.Loc A) → PT4.Ger.Zl (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a) L → PT4.LocSch.Def L v),
    (∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A), Function.Bijective (f A L)) ∧
      ∀ (A B : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] [inst_2 : CommRing B] [inst_3 : Algebra ℝ B]
        (LA : PT4.LocSch.Loc A) (LB : PT4.LocSch.Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ (a : A), LB.π (φ a) = LA.π a)
        (x : PT4.Ger.Zl (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a) LA),
        PT4.LocSch.dmap φ hφ v (f A LA x) = f B LB (PT4.Ger.zlMap (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a) φ hφ x)
```

```text
'PT4.Ger.norm_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `PU6.IsPolytope v` (named `hv`)
  - `PT4.Ger.Norm v a b T` (named `N`)

**Lean theorem** `PT4.LocSys.class_of_vectors` (file `Library/LocalSystems/ClassOfVectors.lean`):

```lean
theorem PT4.LocSys.class_of_vectors {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {a : PT4.GConv.Fac v → Fin (d + 1) → ℝ}
  {b : Fin (d + 1) → V} {T : SimpleGraph (V ⊕ PT4.GConv.Fac v)} [Finite V] (hv : PU6.IsPolytope v)
  (N : PT4.Ger.Norm v a b T) :
  ∃ (h :
    ∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A)
      (x : PT4.Ger.Zl (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a) L), PT4.LocSch.AReal L v (PT4.Ger.vc ↑x)),
    (∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A),
        Function.Bijective fun (x : PT4.Ger.Zl (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a) L) ↦
          ⟦⟨PT4.Ger.vc ↑x, h A L x⟩⟧) ∧
      ∀ (A B : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] [inst_2 : CommRing B] [inst_3 : Algebra ℝ B]
        (LA : PT4.LocSch.Loc A) (LB : PT4.LocSch.Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ (a : A), LB.π (φ a) = LA.π a)
        (x : PT4.Ger.Zl (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a) LA),
        PT4.LocSch.dmap φ hφ v ⟦⟨PT4.Ger.vc ↑x, h A LA x⟩⟧ =
          ⟦⟨PT4.Ger.vc ↑(PT4.Ger.zlMap (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a) φ hφ x),
              h B LB (PT4.Ger.zlMap (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a) φ hφ x)⟩⟧
```

```text
'PT4.LocSys.class_of_vectors' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `PU6.IsPolytope v` (named `hv`)
  - `PT4.Ger.Norm v a b T` (named `N`)

**Definitions of the project:** [`PT4.GConv.Fac`](VERIFY-DEFINITIONS.md#def-pt4-gconv-fac), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4.Ger.Norm`](VERIFY-DEFINITIONS.md#def-pt4-ger-norm), [`PT4.LocSch.Loc`](VERIFY-DEFINITIONS.md#def-pt4-locsch-loc), [`PT4.Ger.Zl`](VERIFY-DEFINITIONS.md#def-pt4-ger-zl), [`PT4.Ger.Vr`](VERIFY-DEFINITIONS.md#def-pt4-ger-vr), [`PT4.Ger.Eq`](VERIFY-DEFINITIONS.md#def-pt4-ger-eq), [`PT4.Ger.nsys`](VERIFY-DEFINITIONS.md#def-pt4-ger-nsys), [`PT4.Ger.npt`](VERIFY-DEFINITIONS.md#def-pt4-ger-npt), [`PT4.LocSch.Def`](VERIFY-DEFINITIONS.md#def-pt4-locsch-def), [`PT4.LocSch.dmap`](VERIFY-DEFINITIONS.md#def-pt4-locsch-dmap), [`PT4.Ger.zlMap`](VERIFY-DEFINITIONS.md#def-pt4-ger-zlmap), [`PT4.LocSch.AReal`](VERIFY-DEFINITIONS.md#def-pt4-locsch-areal), [`PT4.Ger.vc`](VERIFY-DEFINITIONS.md#def-pt4-ger-vc), [`PT4.LocSch.setoid`](VERIFY-DEFINITIONS.md#def-pt4-locsch-setoid).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### 12.16, lemma

**Informal statement** (printed text):

> Let $G$ at $p$ and $H$ at $q$ be as in the definition of locally isomorphic. Suppose that for all $A$ there are natural bijections $\Phi$ from the solutions of $G$ over $A$ with the residue $p$ to the solutions of $H$ over $A$ with the residue $q$. Then $G$ at $p$ and $H$ at $q$ are locally isomorphic.

**Status:** proved.

**Lean theorem** `PT4.Ger.locIso_of` (file `Library/LocalStructure/LocalIsomorphism.lean`):

```lean
theorem PT4.Ger.locIso_of {σ κ τ l : Type} [Finite σ] [Finite κ] [Finite τ] [Finite l] {G : κ → MvPolynomial σ ℝ} {p : σ → ℝ}
  (hp : ∀ (k : κ), (MvPolynomial.aeval p) (G k) = 0) {H : l → MvPolynomial τ ℝ} {q : τ → ℝ}
  (hq : ∀ (k : l), (MvPolynomial.aeval q) (H k) = 0)
  (f :
    (A : Type) →
      [inst : CommRing A] → [inst_1 : Algebra ℝ A] → (L : PT4.LocSch.Loc A) → PT4.Ger.Zl G p L → PT4.Ger.Zl H q L)
  (hf : ∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A), Function.Bijective (f A L))
  (hn :
    ∀ (A B : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] [inst_2 : CommRing B] [inst_3 : Algebra ℝ B]
      (LA : PT4.LocSch.Loc A) (LB : PT4.LocSch.Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ (a : A), LB.π (φ a) = LA.π a)
      (x : PT4.Ger.Zl G p LA), PT4.Ger.zlMap H q φ hφ (f A LA x) = f B LB (PT4.Ger.zlMap G p φ hφ x)) :
  PT4.Ger.LocIso G p H q
```

```text
'PT4.Ger.locIso_of' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite σ` (instance)
  - `Finite κ` (instance)
  - `Finite τ` (instance)
  - `Finite l` (instance)
  - `∀ (k : κ), (MvPolynomial.aeval p) (G k) = 0` (named `hp`)
  - `∀ (k : l), (MvPolynomial.aeval q) (H k) = 0` (named `hq`)
  - `∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A), Function.Bijective (f A L)` (named `hf`)
  - `∀ (A B : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] [inst_2 : CommRing B] [inst_3 : Algebra ℝ B] (LA : PT4.LocSch.Loc A) (LB : PT4.LocSch.Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ (a : A), LB.π (φ a) = LA.π a) (x : PT4.Ger.Zl G p LA), PT4.Ger.zlMap H q φ hφ (f A LA x) = f B LB (PT4.Ger.zlMap G p φ hφ x)` (named `hn`)

**Definitions of the project:** [`PT4.LocSch.Loc`](VERIFY-DEFINITIONS.md#def-pt4-locsch-loc), [`PT4.Ger.Zl`](VERIFY-DEFINITIONS.md#def-pt4-ger-zl), [`PT4.Ger.zlMap`](VERIFY-DEFINITIONS.md#def-pt4-ger-zlmap), [`PT4.Ger.LocIso`](VERIFY-DEFINITIONS.md#def-pt4-ger-lociso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: SAME.
- `Zl G p L` is the set of the solutions of `G` over `A` with the residue `p`. `LocIso` is the printed relation "locally isomorphic", for each commutative ℝ-algebra.

### 12.13, theorem

**Informal statement** (printed text):

> (a) Let $g_1,\dots,g_r$ be polynomials in $n$ unknowns with rational coefficients, and let $c\in\mathbb R^n$ be an isolated point of the set of their real common zeros. For each $N$ there is a projectively unique $4$-polytope with more than $N$ vertices, not a pyramid, such that for each choice of the five vertices and of the tree the normalized system at $p$ is locally isomorphic to the system $g_1=\dots=g_r=0$ at $c$.
>
> (b) Conversely, let $P$ be a projectively unique $4$-polytope that is not a pyramid. Each normalized system of $P$ at $p$ is locally isomorphic to a system of polynomials with rational coefficients at an isolated point of its set of real zeros.

**Status:** proved.

**Lean theorem** `PT4.Ger.germ_zero` (file `UniquePolytopes/Remarks/LocalStructure.lean`):

```lean
theorem PT4.Ger.germ_zero {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : PT4.LocSco.IsoZ g c) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ),
    N < Fintype.card V ∧
      PU6.IsPolytope v ∧
        PU6.ProjectivelyUnique v ∧
          ¬PT4FlagP.IsPyramid v ∧
            (∀ (a : PT4.GConv.Fac v → Fin (4 + 1) → ℝ),
                PT4.Ger.Supp v a →
                  ∃ (b : Fin (4 + 1) → V) (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)), PT4.Ger.Norm v a b T) ∧
              ∀ (a : PT4.GConv.Fac v → Fin (4 + 1) → ℝ) (b : Fin (4 + 1) → V) (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)),
                PT4.Ger.Norm v a b T →
                  PT4.Ger.LocIso (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a)
                    (fun (j : Fin r) ↦ (MvPolynomial.map (algebraMap ℚ ℝ)) (g j)) c
```

```text
'PT4.Ger.germ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.LocSco.IsoZ g c` (named `hc`)

**Lean theorem** `PT4.Ger.germ_conv` (file `UniquePolytopes/Remarks/LocalStructure.lean`):

```lean
theorem PT4.Ger.germ_conv {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : PU6.IsPolytope v) (hu : PU6.ProjectivelyUnique v) :
  ∃ (n : ℕ) (r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ),
    PT4.LocSco.IsoZ g c ∧
      ∀ (a : PT4.GConv.Fac v → Fin (4 + 1) → ℝ) (b : Fin (4 + 1) → V) (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)),
        PT4.Ger.Norm v a b T →
          PT4.Ger.LocIso (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a)
            (fun (j : Fin r) ↦ (MvPolynomial.map (algebraMap ℚ ℝ)) (g j)) c
```

```text
'PT4.Ger.germ_conv' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hu`)

**Definitions of the project:** [`PT4.LocSco.IsoZ`](VERIFY-DEFINITIONS.md#def-pt4-locsco-isoz), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PT4FlagP.IsPyramid`](VERIFY-DEFINITIONS.md#def-pt4flagp-ispyramid), [`PT4.GConv.Fac`](VERIFY-DEFINITIONS.md#def-pt4-gconv-fac), [`PT4.Ger.Supp`](VERIFY-DEFINITIONS.md#def-pt4-ger-supp), [`PT4.Ger.Norm`](VERIFY-DEFINITIONS.md#def-pt4-ger-norm), [`PT4.Ger.LocIso`](VERIFY-DEFINITIONS.md#def-pt4-ger-lociso), [`PT4.Ger.Vr`](VERIFY-DEFINITIONS.md#def-pt4-ger-vr), [`PT4.Ger.Eq`](VERIFY-DEFINITIONS.md#def-pt4-ger-eq), [`PT4.Ger.nsys`](VERIFY-DEFINITIONS.md#def-pt4-ger-nsys), [`PT4.Ger.npt`](VERIFY-DEFINITIONS.md#def-pt4-ger-npt).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: (a) SAME. (b) STRONGER: one rational system serves all choices of the forms, of the five vertices and of the tree.
- `Norm v a b T` is a choice of the forms, of the five vertices and of the tree. `germ_zero` says also that such a choice exists for each choice of the forms. In `germ_conv` "not a pyramid" is used only for this existence, so it is not a hypothesis.
- The proof of `germ_zero` in Lean is the printed one: Lemma 12.20, Proposition 12.23, the polytope $P(\mathcal C)$ of Theorem 10.2 for the printed set $\mathcal C_0$, and Proposition 12.19. See the entries of these results and of the polytope of an isolated zero below.
- `Challenge.lean` has this theorem too, with definitions from Mathlib only: `Theorem_12_13_a` and `Theorem_12_13_b`, proved as `theorem_12_13_a` and `theorem_12_13_b` in `Solution.lean`. `VERIFY.md` has the entries.

### text of Section 1: the theorem on local structure as stated there, and the example after it

**Informal statement** (printed text):

> Let $c$ be an isolated point of the set of real zeros of a system of polynomials with rational coefficients. Then there are infinitely many types of projectively unique $4$-polytopes, not pyramids, whose normalized equations at $P$ are locally isomorphic to this system at $c$. Conversely, the normalized equations of each projectively unique $4$-polytope that is not a pyramid are locally isomorphic to such a system.
>
> [...] For example, the equation $y^2=0$ has one real solution, and this solution is double. By the theorem there are infinitely many types of projectively unique $4$-polytopes whose normalized equations are locally isomorphic to this equation at $0$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.PrintedForms.local_structure` (file `UniquePolytopes/Remarks/PrintedLocalStructure.lean`):

```lean
theorem UniquePolytopes.PrintedForms.local_structure :
  (∀ {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ),
      PT4.LocSco.IsoZ g c →
        UniquePolytopes.Challenge.InfinitelyManyTypes fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦
          UniquePolytopes.Challenge.ProjectivelyUnique v ∧
            ¬UniquePolytopes.Challenge.IsPyramid v ∧
              (∀ (a : PT4.GConv.Fac v → Fin (4 + 1) → ℝ),
                  PT4.Ger.Supp v a →
                    ∃ (b : Fin (4 + 1) → ι) (T : SimpleGraph (ι ⊕ PT4.GConv.Fac v)), PT4.Ger.Norm v a b T) ∧
                ∀ (a : PT4.GConv.Fac v → Fin (4 + 1) → ℝ) (b : Fin (4 + 1) → ι)
                  (T : SimpleGraph (ι ⊕ PT4.GConv.Fac v)),
                  PT4.Ger.Norm v a b T →
                    PT4.Ger.LocIso (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a)
                      (fun (j : Fin r) ↦ (MvPolynomial.map (algebraMap ℚ ℝ)) (g j)) c) ∧
    ∀ {V : Type} [Fintype V] (v : V → Fin 4 → ℝ),
      UniquePolytopes.Challenge.IsPolytope v →
        UniquePolytopes.Challenge.ProjectivelyUnique v →
          ¬UniquePolytopes.Challenge.IsPyramid v →
            (∀ (a : PT4.GConv.Fac v → Fin (4 + 1) → ℝ),
                PT4.Ger.Supp v a →
                  ∃ (b : Fin (4 + 1) → V) (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)), PT4.Ger.Norm v a b T) ∧
              ∃ (n : ℕ) (r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ),
                PT4.LocSco.IsoZ g c ∧
                  ∀ (a : PT4.GConv.Fac v → Fin (4 + 1) → ℝ) (b : Fin (4 + 1) → V)
                    (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)),
                    PT4.Ger.Norm v a b T →
                      PT4.Ger.LocIso (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a)
                        (fun (j : Fin r) ↦ (MvPolynomial.map (algebraMap ℚ ℝ)) (g j)) c
```

```text
'UniquePolytopes.PrintedForms.local_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.PrintedForms.double_point` (file `UniquePolytopes/Remarks/PrintedLocalStructure.lean`):

```lean
theorem UniquePolytopes.PrintedForms.double_point :
  UniquePolytopes.Challenge.InfinitelyManyTypes fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦
    UniquePolytopes.Challenge.ProjectivelyUnique v ∧
      ¬UniquePolytopes.Challenge.IsPyramid v ∧
        (∀ (a : PT4.GConv.Fac v → Fin (4 + 1) → ℝ),
            PT4.Ger.Supp v a →
              ∃ (b : Fin (4 + 1) → ι) (T : SimpleGraph (ι ⊕ PT4.GConv.Fac v)), PT4.Ger.Norm v a b T) ∧
          ∀ (a : PT4.GConv.Fac v → Fin (4 + 1) → ℝ) (b : Fin (4 + 1) → ι) (T : SimpleGraph (ι ⊕ PT4.GConv.Fac v)),
            PT4.Ger.Norm v a b T →
              PT4.Ger.LocIso (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a) (fun (x : Fin 1) ↦ MvPolynomial.X 0 ^ 2)
                fun (x : Fin 1) ↦ 0
```

```text
'UniquePolytopes.PrintedForms.double_point' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`PT4.LocSco.IsoZ`](VERIFY-DEFINITIONS.md#def-pt4-locsco-isoz), [`PT4.GConv.Fac`](VERIFY-DEFINITIONS.md#def-pt4-gconv-fac), [`UniquePolytopes.Challenge.InfinitelyManyTypes`](VERIFY.md#def-uniquepolytopes-challenge-infinitelymanytypes), [`PT4.Ger.nsys`](VERIFY-DEFINITIONS.md#def-pt4-ger-nsys), [`PT4.Ger.Supp`](VERIFY-DEFINITIONS.md#def-pt4-ger-supp), [`PT4.Ger.LocIso`](VERIFY-DEFINITIONS.md#def-pt4-ger-lociso), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`PT4.Ger.Norm`](VERIFY-DEFINITIONS.md#def-pt4-ger-norm), [`PT4.Ger.Eq`](VERIFY-DEFINITIONS.md#def-pt4-ger-eq), [`PT4.Ger.Vr`](VERIFY-DEFINITIONS.md#def-pt4-ger-vr), [`PT4.Ger.npt`](VERIFY-DEFINITIONS.md#def-pt4-ger-npt), [`UniquePolytopes.Challenge.IsPyramid`](VERIFY.md#def-uniquepolytopes-challenge-ispyramid), [`PT4.LocShp.pev`](VERIFY-DEFINITIONS.md#def-pt4-locshp-pev), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`PU6.IsFace`](VERIFY-DEFINITIONS.md#def-pu6-isface), [`UniquePolytopes.Challenge.CombEquiv`](VERIFY.md#def-uniquepolytopes-challenge-combequiv), [`UniquePolytopes.Challenge.IsCombIso`](VERIFY.md#def-uniquepolytopes-challenge-iscombiso), [`UniquePolytopes.Challenge.IsFace`](VERIFY.md#def-uniquepolytopes-challenge-isface), [`PT4.Ger.val`](VERIFY-DEFINITIONS.md#def-pt4-ger-val), [`PT4.LocSch.hz`](VERIFY-DEFINITIONS.md#def-pt4-locsch-hz), [`UniquePolytopes.Challenge.IsProjIso`](VERIFY.md#def-uniquepolytopes-challenge-isprojiso), [`PT4.GConv.graph`](VERIFY-DEFINITIONS.md#def-pt4-gconv-graph), [`UniquePolytopes.Challenge.Facet`](VERIFY.md#def-uniquepolytopes-challenge-facet).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- A separate AI reader compared the two theorems with the print, without the proofs. `local_structure`: FAITHFUL. `double_point`: FAITHFUL, with the scope that "this equation" is $y^2=0$ in one unknown at $0$; the reader had only the last sentence of the print, without the sentence with the equation. The theorem says also "not pyramids".
- "Infinitely many types" is a sequence of such polytopes, no two of them combinatorially equivalent (`InfinitelyManyTypes` of `Challenge.lean`). `Supp v a`: `a` is a choice of the forms of the facets. `Norm v a b T`: `b` is a choice of the five vertices and `T` of the tree. `nsys v a b T` is the normalized system, `npt v a` is the point of the polytope, `IsoZ g c` says that `c` is an isolated real zero of the system `g`, and `LocIso` is "locally isomorphic".
- The isomorphism is there for each choice of the forms, of the five vertices and of the tree, and such a choice exists. In the converse one system serves for all choices.
- The theorems follow from `germ_zero` and `germ_conv` of the entry before.

### 12.14, corollary

**Informal statement** (printed text):

> (a) For all $m\ge1$ and $N$ there is a projectively unique $4$-polytope with rational vertices and with more than $N$ vertices, not a pyramid, whose normalized systems at $p$ are locally isomorphic to the equation $y^m=0$ at $0$.
>
> (b) Let $k\ge1$. A polytope as in (a) with $m=k+1$ has a nontrivial first-order flex that extends up to order $k$, and none of its nontrivial first-order flexes extends up to order $k+1$.

**Status:** proved.

**Lean theorem** `PT4.Ger.germ_pow` (file `UniquePolytopes/Remarks/LocalStructure.lean`):

```lean
theorem PT4.Ger.germ_pow (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ),
    N < Fintype.card V ∧
      PU6.IsPolytope v ∧
        PU6.ProjectivelyUnique v ∧
          ¬PT4FlagP.IsPyramid v ∧
            (∀ (i : V) (k : Fin 4), ∃ (q : ℚ), v i k = ↑q) ∧
              PT4.Ger.PowRep v m ∧
                (∀ (a : PT4.GConv.Fac v → Fin (4 + 1) → ℝ),
                    PT4.Ger.Supp v a →
                      ∃ (b : Fin (4 + 1) → V) (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)), PT4.Ger.Norm v a b T) ∧
                  (∀ (a : PT4.GConv.Fac v → Fin (4 + 1) → ℝ) (b : Fin (4 + 1) → V)
                      (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)),
                      PT4.Ger.Norm v a b T →
                        PT4.Ger.LocIso (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a)
                          (fun (x : Unit) ↦ MvPolynomial.X () ^ m) fun (x : Unit) ↦ 0) ∧
                    ∀ (k : ℕ),
                      1 ≤ k →
                        m = k + 1 →
                          ∀ (a : PT4.GConv.Fac v → Fin (4 + 1) → ℝ),
                            PT4.Ger.Supp v a →
                              (∃ (x : V → Fin (4 + 1) → Polynomial ℝ) (α :
                                  PT4.GConv.Fac v → Fin (4 + 1) → Polynomial ℝ),
                                  PT4.Ger.Fam v a k x α ∧
                                    ¬PT4.Ger.Triv v a (fun (i : V) (j : Fin (4 + 1)) ↦ (x i j).coeff 1)
                                        fun (Z : PT4.GConv.Fac v) (j : Fin (4 + 1)) ↦ (α Z j).coeff 1) ∧
                                ∀ (x : V → Fin (4 + 1) → Polynomial ℝ)
                                  (α : PT4.GConv.Fac v → Fin (4 + 1) → Polynomial ℝ),
                                  PT4.Ger.Fam v a (k + 1) x α →
                                    PT4.Ger.Triv v a (fun (i : V) (j : Fin (4 + 1)) ↦ (x i j).coeff 1)
                                      fun (Z : PT4.GConv.Fac v) (j : Fin (4 + 1)) ↦ (α Z j).coeff 1
```

```text
'PT4.Ger.germ_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ m` (named `hm`)

**Lean theorem** `PT4.Ger.flex_order_locIso` (file `UniquePolytopes/Remarks/FlexOrder.lean`):

```lean
theorem PT4.Ger.flex_order_locIso {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : PU6.IsPolytope v)
  (hnp : ¬PT4FlagP.IsPyramid v) {k : ℕ} (hk : 1 ≤ k) {a : PT4.GConv.Fac v → Fin 5 → ℝ} {b : Fin 5 → V}
  {T : SimpleGraph (V ⊕ PT4.GConv.Fac v)} (N : PT4.Ger.Norm v a b T)
  (h :
    PT4.Ger.LocIso (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a) (fun (x : Unit) ↦ MvPolynomial.X () ^ (k + 1))
      fun (x : Unit) ↦ 0)
  {a' : PT4.GConv.Fac v → Fin 5 → ℝ} (ha : PT4.Ger.Supp v a') :
  (∃ (x : V → Fin (4 + 1) → Polynomial ℝ) (α : PT4.GConv.Fac v → Fin (4 + 1) → Polynomial ℝ),
      PT4.Ger.Fam v a' k x α ∧
        ¬PT4.Ger.Triv v a' (fun (i : V) (j : Fin (4 + 1)) ↦ (x i j).coeff 1)
            fun (Z : PT4.GConv.Fac v) (j : Fin (4 + 1)) ↦ (α Z j).coeff 1) ∧
    ∀ (x : V → Fin (4 + 1) → Polynomial ℝ) (α : PT4.GConv.Fac v → Fin (4 + 1) → Polynomial ℝ),
      PT4.Ger.Fam v a' (k + 1) x α →
        PT4.Ger.Triv v a' (fun (i : V) (j : Fin (4 + 1)) ↦ (x i j).coeff 1)
          fun (Z : PT4.GConv.Fac v) (j : Fin (4 + 1)) ↦ (α Z j).coeff 1
```

```text
'PT4.Ger.flex_order_locIso' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `¬PT4FlagP.IsPyramid v` (named `hnp`)
  - `1 ≤ k` (named `hk`)
  - `PT4.Ger.Norm v a b T` (named `N`)
  - `PT4.Ger.LocIso (PT4.Ger.nsys v a b T) (PT4.Ger.npt v a) (fun (x : Unit) ↦ MvPolynomial.X () ^ (k + 1)) fun (x : Unit) ↦ 0` (named `h`)
  - `PT4.Ger.Supp v a'` (named `ha`)

**Lean theorem** `PT4.Ger.flex_order` (file `UniquePolytopes/Remarks/FlexOrder.lean`):

```lean
theorem PT4.Ger.flex_order {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : PU6.IsPolytope v) (hnp : ¬PT4FlagP.IsPyramid v)
  {k : ℕ} (hk : 1 ≤ k) (h : PT4.Ger.PowRep v (k + 1)) {a : PT4.GConv.Fac v → Fin 5 → ℝ} (ha : PT4.Ger.Supp v a) :
  (∃ (x : V → Fin (4 + 1) → Polynomial ℝ) (α : PT4.GConv.Fac v → Fin (4 + 1) → Polynomial ℝ),
      PT4.Ger.Fam v a k x α ∧
        ¬PT4.Ger.Triv v a (fun (i : V) (j : Fin (4 + 1)) ↦ (x i j).coeff 1)
            fun (Z : PT4.GConv.Fac v) (j : Fin (4 + 1)) ↦ (α Z j).coeff 1) ∧
    ∀ (x : V → Fin (4 + 1) → Polynomial ℝ) (α : PT4.GConv.Fac v → Fin (4 + 1) → Polynomial ℝ),
      PT4.Ger.Fam v a (k + 1) x α →
        PT4.Ger.Triv v a (fun (i : V) (j : Fin (4 + 1)) ↦ (x i j).coeff 1)
          fun (Z : PT4.GConv.Fac v) (j : Fin (4 + 1)) ↦ (α Z j).coeff 1
```

```text
'PT4.Ger.flex_order' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `¬PT4FlagP.IsPyramid v` (named `hnp`)
  - `1 ≤ k` (named `hk`)
  - `PT4.Ger.PowRep v (k + 1)` (named `h`)
  - `PT4.Ger.Supp v a` (named `ha`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PT4FlagP.IsPyramid`](VERIFY-DEFINITIONS.md#def-pt4flagp-ispyramid), [`PT4.Ger.PowRep`](VERIFY-DEFINITIONS.md#def-pt4-ger-powrep), [`PT4.GConv.Fac`](VERIFY-DEFINITIONS.md#def-pt4-gconv-fac), [`PT4.Ger.Supp`](VERIFY-DEFINITIONS.md#def-pt4-ger-supp), [`PT4.Ger.Norm`](VERIFY-DEFINITIONS.md#def-pt4-ger-norm), [`PT4.Ger.LocIso`](VERIFY-DEFINITIONS.md#def-pt4-ger-lociso), [`PT4.Ger.Vr`](VERIFY-DEFINITIONS.md#def-pt4-ger-vr), [`PT4.Ger.Eq`](VERIFY-DEFINITIONS.md#def-pt4-ger-eq), [`PT4.Ger.nsys`](VERIFY-DEFINITIONS.md#def-pt4-ger-nsys), [`PT4.Ger.npt`](VERIFY-DEFINITIONS.md#def-pt4-ger-npt), [`PT4.Ger.Fam`](VERIFY-DEFINITIONS.md#def-pt4-ger-fam), [`PT4.Ger.Triv`](VERIFY-DEFINITIONS.md#def-pt4-ger-triv).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: (a) SAME for the final print: `germ_pow` has the rational vertices as the clause on `ℚ`. For (b), `flex_order` SAME, and `germ_pow` alone is WEAKER if (b) is read for each polytope as in (a). `flex_order` is the general form. Its hypothesis `PowRep v (k + 1)` says that the classes of realizations over all local rings are, naturally, the solutions of $y^{k+1}=0$.
- `flex_order_locIso` is (b) with the printed hypothesis: a normalized system is locally isomorphic to $y^{k+1}=0$ at $0$. One normalized system is enough. The theorem follows from `flex_order`, because `powRep_of_locIso` gives `PowRep v (k + 1)` from this hypothesis. A separate AI reader compared `flex_order_locIso` with the print, without the proof: FAITHFUL. The theorem is more general than the print: it asks nothing about rational vertices, projective uniqueness or the number of vertices. That such polytopes exist is part (a) and is not in this theorem.
- `Fam v a k x α`: a family of vectors and forms that solves the incidence equations modulo $t^{k+1}$. `Triv`: the trivial first-order flexes.

### text of the proof of Theorem 12.13 (a): a projectively unique 4-polytope with many vertices is not a pyramid

**Informal statement** (printed text):

> It is not a pyramid: a facet with all vertices but one would contain three consecutive $v_t$ and three consecutive $u_r$. These functions span $\mathcal F$, so the form of the facet would be $0$.

**Status:** proved.

**Lean theorem** `PT4.Ger.not_pyramid` (file `Library/LocalStructure/NoPyramid.lean`):

```lean
theorem PT4.Ger.not_pyramid {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : PU6.IsPolytope v) (hu : PU6.ProjectivelyUnique v)
  (hc : 12 < Fintype.card V) : ¬PT4FlagP.IsPyramid v
```

```text
'PT4.Ger.not_pyramid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hu`)
  - `12 < Fintype.card V` (named `hc`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PT4FlagP.IsPyramid`](VERIFY-DEFINITIONS.md#def-pt4flagp-ispyramid).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: no printed statement of its own.
- The printed argument is for the polytopes of the proof. The Lean theorem is for each projectively unique 4-polytope with more than 12 vertices. `PT4FlagP.IsPyramid v`: all vertices but one are the vertices of one facet.

### 12.17, lemma

**Informal statement** (printed text):

> Let $\mathcal C$ satisfy (G1) and (G2), let all caps in $\mathcal C$ be rigid, and let no hole cell be in the first or the last column or row. Suppose also:
>
> (X) if the ends $s,s'$ of a grid edge are in the holes of two different caps $w,w'$, then $w'>0$ at the point of this edge where $w=0$.
>
> Then each facet of $P(\mathcal C)$ that is not the facet of an open cell has exactly four vertices.

**Status:** proved.

**Lean theorem** `PT4.LocSys.four_vertices` (file `Library/LocalSystems/FourVertices.lean`):

```lean
theorem PT4.LocSys.four_vertices {n m : ℕ} {x z : ℕ → ℝ} {C : Finset PT4.Arith.Ell}
  (hx : ∀ (a b : ℕ), a < b → b < n → x a < x b) (hz : ∀ (a b : ℕ), a < b → b < m → z a < z b)
  (caps : ∀ w ∈ C, PT4.PapLay.IsCap w) (h1 : PT4.PapLay.G1 n m x z C) (h2 : PT4.PapLay.G2 n m x z C)
  (hb : PT4.LocSys.NoBorder n m x z C) (hX : PT4.LocSys.CondX n m x z C) (hn : 0 < n) (hm : 0 < m)
  {p : PT4.PapLay.Name n m C → Fin 4 → ℝ} (hp : PT4.PapLay.IsP n m x z C p) {Z : Set (PT4.PapLay.Name n m C)}
  (hZ : PT4.PapLay.IsFacet p Z) :
  (∃ t < n,
      ∃ r < m,
        PT4.PapLay.Opn x z C t r ∧ Z = {i : PT4.PapLay.Name n m C | PT4.PapLay.fun_ n m x z C i (x t) (z r) = 0}) ∨
    Z.ncard = 4
```

```text
'PT4.LocSys.four_vertices' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∀ (a b : ℕ), a < b → b < n → x a < x b` (named `hx`)
  - `∀ (a b : ℕ), a < b → b < m → z a < z b` (named `hz`)
  - `∀ w ∈ C, PT4.PapLay.IsCap w` (named `caps`)
  - `PT4.PapLay.G1 n m x z C` (named `h1`)
  - `PT4.PapLay.G2 n m x z C` (named `h2`)
  - `PT4.LocSys.NoBorder n m x z C` (named `hb`)
  - `PT4.LocSys.CondX n m x z C` (named `hX`)
  - `0 < n` (named `hn`)
  - `0 < m` (named `hm`)
  - `PT4.PapLay.IsP n m x z C p` (named `hp`)
  - `PT4.PapLay.IsFacet p Z` (named `hZ`)

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapLay.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-paplay-iscap), [`PT4.PapLay.G1`](VERIFY-DEFINITIONS.md#def-pt4-paplay-g1), [`PT4.PapLay.G2`](VERIFY-DEFINITIONS.md#def-pt4-paplay-g2), [`PT4.LocSys.NoBorder`](VERIFY-DEFINITIONS.md#def-pt4-locsys-noborder), [`PT4.LocSys.CondX`](VERIFY-DEFINITIONS.md#def-pt4-locsys-condx), [`PT4.PapLay.Name`](VERIFY-DEFINITIONS.md#def-pt4-paplay-name), [`PT4.PapLay.IsP`](VERIFY-DEFINITIONS.md#def-pt4-paplay-isp), [`PT4.PapLay.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4-paplay-isfacet), [`PT4.PapLay.Opn`](VERIFY-DEFINITIONS.md#def-pt4-paplay-opn), [`PT4.PapLay.fun_`](VERIFY-DEFINITIONS.md#def-pt4-paplay-fun).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Second reading: STRONGER. The rigidity of the caps and $n,m\ge5$ are not assumed. The polytope is each `p` with `IsP`; this condition contains the facets of the open cells, which the print has from Lemma 8.1.
- Two steps of the proof differ from the print; the comment in `Library/LocalSystems/FourVertices.lean` names them.
- The hypotheses are the printed ones, with (X) for each pair of neighbouring cells of a row or of a column. The facets are the sets `Z` with `IsFacet p Z`.

### 12.18, lemma

**Informal statement** (printed text):

> For an arithmetic system with (A5) each facet of $P(\mathcal C)$ that is not the facet of an open cell has exactly four vertices.

**Status:** proved.

**Lean theorem** `PT4.LocSys.four_vertices_system` (file `Library/LocalSystems/PrintedCaps.lean`):

```lean
theorem PT4.LocSys.four_vertices_system {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ C : Finset PT4.Arith.Ell}
  (hs : PT4.PapLay.System N1 M1 Y C₁) (h5 : PT4.LocSys.A5 N1 M1 Y C₁)
  (hC : ∀ (w : PT4.Arith.Ell), w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁)
  {p : PT4.PapLay.Name (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) C → Fin 4 → ℝ}
  (hp : PT4.PapLay.IsP (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C p)
  {Z : Set (PT4.PapLay.Name (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) C)} (hZ : PT4.PapLay.IsFacet p Z) :
  (∃ t < PT4.Arith.nn N1 Y,
      ∃ r < PT4.Arith.mm M1,
        PT4.PapLay.Opn (PT4.Arith.col N1 Y) PT4.PapLay.row C t r ∧
          Z =
            {i : PT4.PapLay.Name (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) C |
              PT4.PapLay.fun_ (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C i
                  (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) =
                0}) ∨
    Z.ncard = 4
```

```text
'PT4.LocSys.four_vertices_system' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapLay.System N1 M1 Y C₁` (named `hs`)
  - `PT4.LocSys.A5 N1 M1 Y C₁` (named `h5`)
  - `∀ (w : PT4.Arith.Ell), w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁` (named `hC`)
  - `PT4.PapLay.IsP (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C p` (named `hp`)
  - `PT4.PapLay.IsFacet p Z` (named `hZ`)

**Lean theorem** `PT4.LocSys.exists_union` (file `Library/LocalSystems/PrintedCaps.lean`):

```lean
theorem PT4.LocSys.exists_union {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell} (hs : PT4.PapLay.System N1 M1 Y C₁) :
  ∃ (C : Finset PT4.Arith.Ell), ∀ (w : PT4.Arith.Ell), w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁
```

```text
'PT4.LocSys.exists_union' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapLay.System N1 M1 Y C₁` (named `hs`)

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapLay.System`](VERIFY-DEFINITIONS.md#def-pt4-paplay-system), [`PT4.LocSys.A5`](VERIFY-DEFINITIONS.md#def-pt4-locsys-a5), [`PT4.PapForm.C0`](VERIFY-DEFINITIONS.md#def-pt4-papform-c0), [`PT4.PapLay.Name`](VERIFY-DEFINITIONS.md#def-pt4-paplay-name), [`PT4.Arith.nn`](VERIFY-DEFINITIONS.md#def-pt4-arith-nn), [`PT4.Arith.mm`](VERIFY-DEFINITIONS.md#def-pt4-arith-mm), [`PT4.PapLay.IsP`](VERIFY-DEFINITIONS.md#def-pt4-paplay-isp), [`PT4.Arith.col`](VERIFY-DEFINITIONS.md#def-pt4-arith-col), [`PT4.PapLay.row`](VERIFY-DEFINITIONS.md#def-pt4-paplay-row), [`PT4.PapLay.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4-paplay-isfacet), [`PT4.PapLay.Opn`](VERIFY-DEFINITIONS.md#def-pt4-paplay-opn), [`PT4.PapLay.fun_`](VERIFY-DEFINITIONS.md#def-pt4-paplay-fun).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Second reading: SAME.
- The set $\mathcal C_0$ is the printed one, `PT4.PapForm.C0`. The hypothesis `hC` says that `C` is its union with $\mathcal C_1$; `exists_union` shows that this finite set exists. There is no condition on $Y$.
- `four_vertices_numbers` (file `Library/LocalSystems/FourVerticesSystem.lean`) is the same statement for the set `PT4.PapLay.C0`, in which the rows of the caps $D'_x$ depend on the number of the column $x$. No other entry of Section 12 uses that set.
- `System` is the definition of an arithmetic system, and `A5` is (A5).

### 12.19, proposition

**Informal statement** (printed text):

> Let an arithmetic system with (A5) be given, and let $P(\mathcal C)$ be the polytope of Theorem 10.2. The classes of $A$-realizations of $P(\mathcal C)$ correspond bijectively and naturally to the families $(\alpha_x)_{x\in Y}$ of points $\alpha_x\in A^2$ with the residues $(x,x^2)$ that satisfy the following condition, where $\alpha_k=(k,k^2)$ for the integer columns $k$:
> \[\tag{12.14}
> \text{for each $w\in\mathcal C_1$ there is a function $F_w=f+g\in\mathcal F_A$ with the residue $w$ and with $f(\alpha_x)+g(z)=0$ at all rim cells $(x,z)$ of $w$.}
> \]

**Status:** proved.

**Lean theorem** `PT4.LocSys.local_correspondence` (file `Library/LocalSystems/SystemCorrespondence.lean`):

```lean
theorem PT4.LocSys.local_correspondence {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ C : Finset PT4.Arith.Ell}
  (hs : PT4.PapLay.System N1 M1 Y C₁) (h5 : PT4.LocSys.A5 N1 M1 Y C₁)
  (hC : ∀ (w : PT4.Arith.Ell), w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁)
  {p : PT4.PapLay.Name (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) C → Fin 4 → ℝ}
  (hp : PT4.PapLay.IsP (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C p) :
  ∃ (F :
    (A : Type) →
      [inst : CommRing A] →
        [inst_1 : Algebra ℝ A] → (L : PT4.LocSch.Loc A) → PT4.LocSys.Fam N1 M1 Y C₁ L → PT4.LocSch.Def L p),
    (∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A), Function.Bijective (F A L)) ∧
      ∀ (A B : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] [inst_2 : CommRing B] [inst_3 : Algebra ℝ B]
        (LA : PT4.LocSch.Loc A) (LB : PT4.LocSch.Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ (a : A), LB.π (φ a) = LA.π a)
        (α : PT4.LocSys.Fam N1 M1 Y C₁ LA), F B LB (PT4.LocSys.famMap φ hφ α) = PT4.LocSch.dmap φ hφ p (F A LA α)
```

```text
'PT4.LocSys.local_correspondence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapLay.System N1 M1 Y C₁` (named `hs`)
  - `PT4.LocSys.A5 N1 M1 Y C₁` (named `h5`)
  - `∀ (w : PT4.Arith.Ell), w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁` (named `hC`)
  - `PT4.PapLay.IsP (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C p` (named `hp`)

**Lean theorem** `PT4.LocSys.exists_polytope` (file `Library/LocalSystems/SystemCorrespondence.lean`):

```lean
theorem PT4.LocSys.exists_polytope {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ C : Finset PT4.Arith.Ell}
  (hs : PT4.PapLay.System N1 M1 Y C₁) (h5 : PT4.LocSys.A5 N1 M1 Y C₁)
  (hC : ∀ (w : PT4.Arith.Ell), w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) :
  ∃ (p : PT4.PapLay.Name (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) C → Fin 4 → ℝ),
    PT4.PapLay.IsP (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C p
```

```text
'PT4.LocSys.exists_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.PapLay.System N1 M1 Y C₁` (named `hs`)
  - `PT4.LocSys.A5 N1 M1 Y C₁` (named `h5`)
  - `∀ (w : PT4.Arith.Ell), w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁` (named `hC`)

**Definitions of the project:** [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapLay.System`](VERIFY-DEFINITIONS.md#def-pt4-paplay-system), [`PT4.LocSys.A5`](VERIFY-DEFINITIONS.md#def-pt4-locsys-a5), [`PT4.PapForm.C0`](VERIFY-DEFINITIONS.md#def-pt4-papform-c0), [`PT4.PapLay.Name`](VERIFY-DEFINITIONS.md#def-pt4-paplay-name), [`PT4.Arith.nn`](VERIFY-DEFINITIONS.md#def-pt4-arith-nn), [`PT4.Arith.mm`](VERIFY-DEFINITIONS.md#def-pt4-arith-mm), [`PT4.PapLay.IsP`](VERIFY-DEFINITIONS.md#def-pt4-paplay-isp), [`PT4.Arith.col`](VERIFY-DEFINITIONS.md#def-pt4-arith-col), [`PT4.PapLay.row`](VERIFY-DEFINITIONS.md#def-pt4-paplay-row), [`PT4.LocSch.Loc`](VERIFY-DEFINITIONS.md#def-pt4-locsch-loc), [`PT4.LocSys.Fam`](VERIFY-DEFINITIONS.md#def-pt4-locsys-fam), [`PT4.LocSch.Def`](VERIFY-DEFINITIONS.md#def-pt4-locsch-def), [`PT4.LocSys.famMap`](VERIFY-DEFINITIONS.md#def-pt4-locsys-fammap), [`PT4.LocSch.dmap`](VERIFY-DEFINITIONS.md#def-pt4-locsch-dmap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Second reading: SAME: the set $\mathcal C_0$, the families, the condition (12.14), the classes, "bijective" and "natural" agree.
- The set $\mathcal C_0$ is the printed one, `PT4.PapForm.C0`. The hypothesis `hC` says that `C` is its union with $\mathcal C_1$; `exists_union` in `Library/LocalSystems/PrintedCaps.lean` shows that this finite set exists, and `exists_polytope` that the polytope $P(\mathcal C)$ exists. There is no condition on $Y$.
- `local_correspondence_numbers` (file `Library/LocalSystems/LocalCorrespondence.lean`) is the same statement for the set `PT4.PapLay.C0`, in which the rows of the caps $D'_x$ depend on the number of the column $x$. No other entry of Section 12 uses that set.
- One step of the proof differs from the print: that the points depend only on the class. Lean compares the values at four rows and at four pairs of neighbouring integer columns.
- `Fam N1 M1 Y C₁ L` is the set of the families with (12.14), `Def L p` is the set of the classes of A-realizations. The bijection goes from the families to the classes.

### 12.20, lemma

**Informal statement** (printed text):

> There are a system $G$ and a real zero $\zeta$ of it with the following properties. The unknowns are $p_1,\dots,p_m$ and $r_a$ for the elements $a$ of a set $S\subset\{1,\dots,m\}$. The equations are $r_a=\frac12p_a^2$ for $a\in S$ and finitely many linear equations with integer coefficients. The solutions of $G$ over $A$ with the residue $\zeta$ correspond bijectively and naturally to the solutions of $g_1=\dots=g_r=0$ over $A$ with the residue $c$, and $\zeta$ is an isolated real zero of $G$. At $\zeta$ we have $p_a>2$ for all $a$, no $p_a$ is an integer, and for $a\in S$ none of the numbers
> \[\tag{12.16}
> 2p_a,\quad r_a,\quad r_a\pm p_a,\quad r_a\pm2p_a
> \]
> is an integer.

**Status:** proved.

**Lean theorem** `PT4.LocSys.square_form` (file `Library/LocalSystems/SquareForm.lean`):

```lean
theorem PT4.LocSys.square_form {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : PT4.LocSco.IsoZ g c) :
  ∃ (I : Type) (K : Type) (x : Fintype I) (x_1 : DecidableEq I) (x_2 : Fintype K) (G : PT4.LocSys.NSys I K) (ζ :
    I → ℝ) (ρ : ↥G.S → ℝ),
    G.Sol ζ ρ ∧
      (∃ (ε : ℝ), 0 < ε ∧ ∀ (p : I → ℝ) (r : ↥G.S → ℝ), G.Sol p r → (∀ (a : I), |p a - ζ a| < ε) → p = ζ ∧ r = ρ) ∧
        (∀ (a : I), 2 < ζ a ∧ PT4.LocSys.NI (ζ a)) ∧
          (∀ (a : ↥G.S),
              PT4.LocSys.NI (2 * ζ ↑a) ∧
                PT4.LocSys.NI (ρ a) ∧
                  PT4.LocSys.NI (ρ a + ζ ↑a) ∧
                    PT4.LocSys.NI (ρ a - ζ ↑a) ∧ PT4.LocSys.NI (ρ a + 2 * ζ ↑a) ∧ PT4.LocSys.NI (ρ a - 2 * ζ ↑a)) ∧
            (∀ (L : Subfield ℝ), (∀ (i : Fin n), c i ∈ L) → ∀ (a : I), ζ a ∈ L) ∧
              ∃ (F :
                (A : Type) →
                  [inst : CommRing A] →
                    [inst_1 : Algebra ℝ A] → (L : PT4.LocSch.Loc A) → PT4.LocShp.Zr g c L → G.Zs ζ ρ L),
                (∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A),
                    Function.Bijective (F A L)) ∧
                  ∀ (A B : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] [inst_2 : CommRing B]
                    [inst_3 : Algebra ℝ B] (LA : PT4.LocSch.Loc A) (LB : PT4.LocSch.Loc B) (φ : A →ₐ[ℝ] B)
                    (hφ : ∀ (a : A), LB.π (φ a) = LA.π a) (x_3 : PT4.LocShp.Zr g c LA),
                    F B LB (PT4.LocShp.zrMap g c φ hφ x_3) = G.zsMap ζ ρ φ hφ (F A LA x_3)
```

```text
'PT4.LocSys.square_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.LocSco.IsoZ g c` (named `hc`)

**Definitions of the project:** [`PT4.LocSco.IsoZ`](VERIFY-DEFINITIONS.md#def-pt4-locsco-isoz), [`PT4.LocSys.NSys`](VERIFY-DEFINITIONS.md#def-pt4-locsys-nsys), [`PT4.LocSys.NSys.Sol`](VERIFY-DEFINITIONS.md#def-pt4-locsys-nsys-sol), [`PT4.LocSys.NI`](VERIFY-DEFINITIONS.md#def-pt4-locsys-ni), [`PT4.LocSch.Loc`](VERIFY-DEFINITIONS.md#def-pt4-locsch-loc), [`PT4.LocShp.Zr`](VERIFY-DEFINITIONS.md#def-pt4-locshp-zr), [`PT4.LocSys.NSys.Zs`](VERIFY-DEFINITIONS.md#def-pt4-locsys-nsys-zs), [`PT4.LocShp.zrMap`](VERIFY-DEFINITIONS.md#def-pt4-locshp-zrmap), [`PT4.LocSys.NSys.zsMap`](VERIFY-DEFINITIONS.md#def-pt4-locsys-nsys-zsmap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Second reading: STRONGER, by the additional conclusion in the next note.
- The system in the Lean proof is another one: its unknowns come from all monomials up to a degree, and the printed proof takes the results of a computation of the polynomials.
- `IsoZ g c` says that c is an isolated real zero of g. The theorem has one more conclusion: each field that contains the coordinates of c contains the numbers ζ.

### 12.21, lemma

**Informal statement** (printed text):

> Let a finite set of columns be given.
>
> (a) For each choice of $x_1,\dots,x_4$ there is an integer $B\ge2$ for which the rim of (12.17) has only the eight named cells.
>
> (b) Suppose that each of the two numbers $h+r-p-1$ and $h+r+p-1$ is not a column or is one of the four named columns. Then there are integers $\mu,\nu$ with $\nu>0$ and $2\nu<\mu<3\nu$ for which the rim of the translate of (12.19) by $h$ has only the eight named cells.
>

**Status:** proved.

**Lean theorem** `PT4.LocSys.chordB_rim` (file `Library/LocalSystems/FewRimCells.lean`):

```lean
theorem PT4.LocSys.chordB_rim (S : Finset ℝ) {x₁ x₂ x₃ x₄ : ℝ} (h13 : x₁ < x₃) (h34 : x₃ < x₄) (hs : x₁ + x₂ = x₃ + x₄) :
  ∃ (B : ℕ),
    2 ≤ B ∧
      ∀ (d : ℤ),
        ∀ x ∈ S,
          ∀ (z : ℤ),
            (PT4.LocSys.chordB x₁ x₂ x₄ ↑d ↑B).F x ↑z = 0 →
              (x = x₁ ∨ x = x₂) ∧ (↑z = ↑d + 1 ∨ ↑z = ↑d - 1) ∨ (x = x₃ ∨ x = x₄) ∧ (↑z = ↑d + ↑B ∨ ↑z = ↑d - ↑B)
```

```text
'PT4.LocSys.chordB_rim' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `x₁ < x₃` (named `h13`)
  - `x₃ < x₄` (named `h34`)
  - `x₁ + x₂ = x₃ + x₄` (named `hs`)

**Lean theorem** `PT4.LocSys.squareB_rim` (file `Library/LocalSystems/FewRimCells.lean`):

```lean
theorem PT4.LocSys.squareB_rim (S : Finset ℝ) {p h : ℝ} (hp : 2 < p)
  (c1 : h + p ^ 2 / 2 - p - 1 ∈ S → h + p ^ 2 / 2 - p - 1 ∈ {h - 1, h + p ^ 2 / 2 + 1, h + p + 1, h + 1 - p})
  (c2 : h + p ^ 2 / 2 + p - 1 ∈ S → h + p ^ 2 / 2 + p - 1 ∈ {h - 1, h + p ^ 2 / 2 + 1, h + p + 1, h + 1 - p}) :
  ∃ (μ : ℤ) (ν : ℤ),
    0 < ν ∧
      2 * ν < μ ∧
        μ < 3 * ν ∧
          ∀ (d : ℤ),
            ∀ x ∈ S,
              ∀ (z : ℤ),
                (PT4.LocSys.squareB p h (↑d) μ ν).F x ↑z = 0 →
                  (x = h - 1 ∨ x = h + p ^ 2 / 2 + 1) ∧
                      (↑z = ↑d + ↑(PT4.LocSys.b2 μ ν) ∨ ↑z = ↑d - ↑(PT4.LocSys.b2 μ ν)) ∨
                    x = h + p + 1 ∧ (↑z = ↑d + ↑(PT4.LocSys.b3 μ ν) ∨ ↑z = ↑d - ↑(PT4.LocSys.b3 μ ν)) ∨
                      x = h + 1 - p ∧ (↑z = ↑d + ↑(PT4.LocSys.b1 μ ν) ∨ ↑z = ↑d - ↑(PT4.LocSys.b1 μ ν))
```

```text
'PT4.LocSys.squareB_rim' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 < p` (named `hp`)
  - `h + p ^ 2 / 2 - p - 1 ∈ S → h + p ^ 2 / 2 - p - 1 ∈ {h - 1, h + p ^ 2 / 2 + 1, h + p + 1, h + 1 - p}` (named `c1`)
  - `h + p ^ 2 / 2 + p - 1 ∈ S → h + p ^ 2 / 2 + p - 1 ∈ {h - 1, h + p ^ 2 / 2 + 1, h + p + 1, h + 1 - p}` (named `c2`)

**Definitions of the project:** [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f), [`PT4.LocSys.chordB`](VERIFY-DEFINITIONS.md#def-pt4-locsys-chordb), [`PT4.LocSys.squareB`](VERIFY-DEFINITIONS.md#def-pt4-locsys-squareb), [`PT4.LocSys.b2`](VERIFY-DEFINITIONS.md#def-pt4-locsys-b2), [`PT4.LocSys.b3`](VERIFY-DEFINITIONS.md#def-pt4-locsys-b3), [`PT4.LocSys.b1`](VERIFY-DEFINITIONS.md#def-pt4-locsys-b1).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Second reading: `chordB_rim` SAME for (a): "only the eight named cells" is stated as an inclusion. `squareB_rim` STRONGER for (b): `h` is a real number. One choice of the numbers serves for all integer centres `d`.
- The proof of (b) is the printed one: first $\nu=1$, where the number is between two neighbouring squares, and then a residue class of pairs. The proof of (a) differs in the step modulo a prime: it uses the sum of the squares, and the print counts the points of a conic.
- The rows are all integers, and the numbers do not depend on the centre d.

### 12.22, lemma

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `PT4.LocSys.chord_lift` (file `Library/LocalSystems/LiftedCaps.lean`):

```lean
theorem PT4.LocSys.chord_lift {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) {cols rows : Set ℝ} {α : ℝ → A × A}
  {x₁ x₂ x₃ x₄ d B : ℝ} (h13 : x₁ < x₃) (h34 : x₃ < x₄) (hs : x₁ + x₂ = x₃ + x₄) (hB : 1 < B) (c₁ : x₁ ∈ cols)
  (c₂ : x₂ ∈ cols) (c₃ : x₃ ∈ cols) (c₄ : x₄ ∈ cols) (r₁ : d + 1 ∈ rows) (r₂ : d + B ∈ rows)
  (e₁ : PT4.LocSys.ResP L α x₁) (e₂ : PT4.LocSys.ResP L α x₂) (e₃ : PT4.LocSys.ResP L α x₃)
  (e₄ : PT4.LocSys.ResP L α x₄)
  (named :
    ∀ x ∈ cols,
      ∀ z ∈ rows,
        (PT4.LocSys.chordB x₁ x₂ x₄ d B).F x z = 0 →
          (x = x₁ ∨ x = x₂) ∧ (z = d + 1 ∨ z = d - 1) ∨ (x = x₃ ∨ x = x₄) ∧ (z = d + B ∨ z = d - B)) :
  PT4.LocSys.Lifts L cols rows α (PT4.LocSys.chordB x₁ x₂ x₄ d B) ↔ PT4.LocSys.Mult (α x₂ - α x₁) (α x₄ - α x₃)
```

```text
'PT4.LocSys.chord_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `x₁ < x₃` (named `h13`)
  - `x₃ < x₄` (named `h34`)
  - `x₁ + x₂ = x₃ + x₄` (named `hs`)
  - `1 < B` (named `hB`)
  - `x₁ ∈ cols` (named `c₁`)
  - `x₂ ∈ cols` (named `c₂`)
  - `x₃ ∈ cols` (named `c₃`)
  - `x₄ ∈ cols` (named `c₄`)
  - `d + 1 ∈ rows` (named `r₁`)
  - `d + B ∈ rows` (named `r₂`)
  - `PT4.LocSys.ResP L α x₁` (named `e₁`)
  - `PT4.LocSys.ResP L α x₂` (named `e₂`)
  - `PT4.LocSys.ResP L α x₃` (named `e₃`)
  - `PT4.LocSys.ResP L α x₄` (named `e₄`)
  - `∀ x ∈ cols, ∀ z ∈ rows, (PT4.LocSys.chordB x₁ x₂ x₄ d B).F x z = 0 → (x = x₁ ∨ x = x₂) ∧ (z = d + 1 ∨ z = d - 1) ∨ (x = x₃ ∨ x = x₄) ∧ (z = d + B ∨ z = d - B)` (named `named`)

**Lean theorem** `PT4.LocSys.good_mult` (file `Library/LocalSystems/LiftedCaps.lean`):

```lean
theorem PT4.LocSys.good_mult {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) {α : ℝ → A × A} {x₁ x₂ x₃ x₄ : ℝ}
  {y₁ y₂ y₃ y₄ : A} (h12 : x₁ ≠ x₂) (h34 : x₃ ≠ x₄) (e₁ : PT4.LocSys.ResP L α x₁) (e₂ : PT4.LocSys.ResP L α x₂)
  (e₃ : PT4.LocSys.ResP L α x₃) (e₄ : PT4.LocSys.ResP L α x₄) (g₁ : PT4.LocSys.Good α x₁ y₁)
  (g₂ : PT4.LocSys.Good α x₂ y₂) (g₃ : PT4.LocSys.Good α x₃ y₃) (g₄ : PT4.LocSys.Good α x₄ y₄) :
  PT4.LocSys.Mult (α x₂ - α x₁) (α x₄ - α x₃) ↔ y₁ + y₂ = y₃ + y₄
```

```text
'PT4.LocSys.good_mult' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `x₁ ≠ x₂` (named `h12`)
  - `x₃ ≠ x₄` (named `h34`)
  - `PT4.LocSys.ResP L α x₁` (named `e₁`)
  - `PT4.LocSys.ResP L α x₂` (named `e₂`)
  - `PT4.LocSys.ResP L α x₃` (named `e₃`)
  - `PT4.LocSys.ResP L α x₄` (named `e₄`)
  - `PT4.LocSys.Good α x₁ y₁` (named `g₁`)
  - `PT4.LocSys.Good α x₂ y₂` (named `g₂`)
  - `PT4.LocSys.Good α x₃ y₃` (named `g₃`)
  - `PT4.LocSys.Good α x₄ y₄` (named `g₄`)

**Lean theorem** `PT4.LocSys.new_good` (file `Library/LocalSystems/LiftedCaps.lean`):

```lean
theorem PT4.LocSys.new_good {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) {cols rows : Set ℝ} {α : ℝ → A × A}
  {s : ℝ} (j : Fin 3 → ℤ) (hj : Function.Injective j) (hs : ∀ (k : Fin 3), ↑(j k) < s) (w : Fin 3 → PT4.Arith.Ell)
  (int :
    ∀ (k : Fin 3),
      PT4.LocSys.Good α (↑(j k)) ((algebraMap ℝ A) ↑(j k)) ∧
        PT4.LocSys.Good α (↑(j k) - 1) ((algebraMap ℝ A) (↑(j k) - 1)))
  (e : PT4.LocSys.ResP L α s) (e' : PT4.LocSys.ResP L α (s + 1))
  (cp : ∀ (k : Fin 3), PT4.LocSys.CapOf cols rows (w k) (↑(j k) - 1) (s + 1) (↑(j k)) s)
  (l : ∀ (k : Fin 3), PT4.LocSys.Lifts L cols rows α (w k)) :
  ∃ (s' : A), PT4.LocSys.Good α s s' ∧ PT4.LocSys.Good α (s + 1) (s' + 1)
```

```text
'PT4.LocSys.new_good' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Function.Injective j` (named `hj`)
  - `∀ (k : Fin 3), ↑(j k) < s` (named `hs`)
  - `∀ (k : Fin 3), PT4.LocSys.Good α (↑(j k)) ((algebraMap ℝ A) ↑(j k)) ∧ PT4.LocSys.Good α (↑(j k) - 1) ((algebraMap ℝ A) (↑(j k) - 1))` (named `int`)
  - `PT4.LocSys.ResP L α s` (named `e`)
  - `PT4.LocSys.ResP L α (s + 1)` (named `e'`)
  - `∀ (k : Fin 3), PT4.LocSys.CapOf cols rows (w k) (↑(j k) - 1) (s + 1) (↑(j k)) s` (named `cp`)
  - `∀ (k : Fin 3), PT4.LocSys.Lifts L cols rows α (w k)` (named `l`)

**Lean theorem** `PT4.LocSys.new_mult` (file `Library/LocalSystems/LiftedCaps.lean`):

```lean
theorem PT4.LocSys.new_mult {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) {α : ℝ → A × A} {s : ℝ}
  (j : Fin 3 → ℤ) (hj : Function.Injective j) (hs : ∀ (k : Fin 3), ↑(j k) < s)
  (int :
    ∀ (k : Fin 3),
      PT4.LocSys.Good α (↑(j k)) ((algebraMap ℝ A) ↑(j k)) ∧
        PT4.LocSys.Good α (↑(j k) - 1) ((algebraMap ℝ A) (↑(j k) - 1)))
  (e : PT4.LocSys.ResP L α s) (e' : PT4.LocSys.ResP L α (s + 1))
  (h : ∀ (k : Fin 3), PT4.LocSys.Mult (α (s + 1) - α (↑(j k) - 1)) (α s - α ↑(j k))) :
  ∃ (s' : A), PT4.LocSys.Good α s s' ∧ PT4.LocSys.Good α (s + 1) (s' + 1)
```

```text
'PT4.LocSys.new_mult' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Function.Injective j` (named `hj`)
  - `∀ (k : Fin 3), ↑(j k) < s` (named `hs`)
  - `∀ (k : Fin 3), PT4.LocSys.Good α (↑(j k)) ((algebraMap ℝ A) ↑(j k)) ∧ PT4.LocSys.Good α (↑(j k) - 1) ((algebraMap ℝ A) (↑(j k) - 1))` (named `int`)
  - `PT4.LocSys.ResP L α s` (named `e`)
  - `PT4.LocSys.ResP L α (s + 1)` (named `e'`)
  - `∀ (k : Fin 3), PT4.LocSys.Mult (α (s + 1) - α (↑(j k) - 1)) (α s - α ↑(j k))` (named `h`)

**Lean theorem** `PT4.LocSys.sum_good` (file `Library/LocalSystems/LiftedCaps.lean`):

```lean
theorem PT4.LocSys.sum_good {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) {cols rows : Set ℝ} {α : ℝ → A × A}
  {w w' : PT4.Arith.Ell} {x y y₁ y₂ z z₁ z₂ : ℝ} {y' y₁' y₂' z' z₁' z₂' : A} (hyz : y ≠ z) (hxy : x ≠ y) (hxz : x ≠ z)
  (hy : y₁ ≠ y₂) (hz : z₁ ≠ z₂) (ex : PT4.LocSys.ResP L α x) (ey : PT4.LocSys.ResP L α y)
  (ey₁ : PT4.LocSys.ResP L α y₁) (ey₂ : PT4.LocSys.ResP L α y₂) (ez : PT4.LocSys.ResP L α z)
  (ez₁ : PT4.LocSys.ResP L α z₁) (ez₂ : PT4.LocSys.ResP L α z₂) (gy : PT4.LocSys.Good α y y')
  (gy₁ : PT4.LocSys.Good α y₁ y₁') (gy₂ : PT4.LocSys.Good α y₂ y₂') (gz : PT4.LocSys.Good α z z')
  (gz₁ : PT4.LocSys.Good α z₁ z₁') (gz₂ : PT4.LocSys.Good α z₂ z₂') (cp : PT4.LocSys.CapOf cols rows w y x y₁ y₂)
  (cp' : PT4.LocSys.CapOf cols rows w' z x z₁ z₂) (l : PT4.LocSys.Lifts L cols rows α w)
  (l' : PT4.LocSys.Lifts L cols rows α w') (e : y₁' + y₂' - y' = z₁' + z₂' - z') :
  PT4.LocSys.Good α x (y₁' + y₂' - y')
```

```text
'PT4.LocSys.sum_good' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `y ≠ z` (named `hyz`)
  - `x ≠ y` (named `hxy`)
  - `x ≠ z` (named `hxz`)
  - `y₁ ≠ y₂` (named `hy`)
  - `z₁ ≠ z₂` (named `hz`)
  - `PT4.LocSys.ResP L α x` (named `ex`)
  - `PT4.LocSys.ResP L α y` (named `ey`)
  - `PT4.LocSys.ResP L α y₁` (named `ey₁`)
  - `PT4.LocSys.ResP L α y₂` (named `ey₂`)
  - `PT4.LocSys.ResP L α z` (named `ez`)
  - `PT4.LocSys.ResP L α z₁` (named `ez₁`)
  - `PT4.LocSys.ResP L α z₂` (named `ez₂`)
  - `PT4.LocSys.Good α y y'` (named `gy`)
  - `PT4.LocSys.Good α y₁ y₁'` (named `gy₁`)
  - `PT4.LocSys.Good α y₂ y₂'` (named `gy₂`)
  - `PT4.LocSys.Good α z z'` (named `gz`)
  - `PT4.LocSys.Good α z₁ z₁'` (named `gz₁`)
  - `PT4.LocSys.Good α z₂ z₂'` (named `gz₂`)
  - `PT4.LocSys.CapOf cols rows w y x y₁ y₂` (named `cp`)
  - `PT4.LocSys.CapOf cols rows w' z x z₁ z₂` (named `cp'`)
  - `PT4.LocSys.Lifts L cols rows α w` (named `l`)
  - `PT4.LocSys.Lifts L cols rows α w'` (named `l'`)
  - `y₁' + y₂' - y' = z₁' + z₂' - z'` (named `e`)

**Lean theorem** `PT4.LocSys.sum_mult` (file `Library/LocalSystems/LiftedCaps.lean`):

```lean
theorem PT4.LocSys.sum_mult {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) {α : ℝ → A × A}
  {x y y₁ y₂ z z₁ z₂ : ℝ} {y' y₁' y₂' z' z₁' z₂' : A} (hyz : y ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hy : y₁ ≠ y₂)
  (hz : z₁ ≠ z₂) (ex : PT4.LocSys.ResP L α x) (ey : PT4.LocSys.ResP L α y) (ey₁ : PT4.LocSys.ResP L α y₁)
  (ey₂ : PT4.LocSys.ResP L α y₂) (ez : PT4.LocSys.ResP L α z) (ez₁ : PT4.LocSys.ResP L α z₁)
  (ez₂ : PT4.LocSys.ResP L α z₂) (gy : PT4.LocSys.Good α y y') (gy₁ : PT4.LocSys.Good α y₁ y₁')
  (gy₂ : PT4.LocSys.Good α y₂ y₂') (gz : PT4.LocSys.Good α z z') (gz₁ : PT4.LocSys.Good α z₁ z₁')
  (gz₂ : PT4.LocSys.Good α z₂ z₂') (h : PT4.LocSys.Mult (α x - α y) (α y₂ - α y₁))
  (h' : PT4.LocSys.Mult (α x - α z) (α z₂ - α z₁)) (e : y₁' + y₂' - y' = z₁' + z₂' - z') :
  PT4.LocSys.Good α x (y₁' + y₂' - y')
```

```text
'PT4.LocSys.sum_mult' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `y ≠ z` (named `hyz`)
  - `x ≠ y` (named `hxy`)
  - `x ≠ z` (named `hxz`)
  - `y₁ ≠ y₂` (named `hy`)
  - `z₁ ≠ z₂` (named `hz`)
  - `PT4.LocSys.ResP L α x` (named `ex`)
  - `PT4.LocSys.ResP L α y` (named `ey`)
  - `PT4.LocSys.ResP L α y₁` (named `ey₁`)
  - `PT4.LocSys.ResP L α y₂` (named `ey₂`)
  - `PT4.LocSys.ResP L α z` (named `ez`)
  - `PT4.LocSys.ResP L α z₁` (named `ez₁`)
  - `PT4.LocSys.ResP L α z₂` (named `ez₂`)
  - `PT4.LocSys.Good α y y'` (named `gy`)
  - `PT4.LocSys.Good α y₁ y₁'` (named `gy₁`)
  - `PT4.LocSys.Good α y₂ y₂'` (named `gy₂`)
  - `PT4.LocSys.Good α z z'` (named `gz`)
  - `PT4.LocSys.Good α z₁ z₁'` (named `gz₁`)
  - `PT4.LocSys.Good α z₂ z₂'` (named `gz₂`)
  - `PT4.LocSys.Mult (α x - α y) (α y₂ - α y₁)` (named `h`)
  - `PT4.LocSys.Mult (α x - α z) (α z₂ - α z₁)` (named `h'`)
  - `y₁' + y₂' - y' = z₁' + z₂' - z'` (named `e`)

**Lean theorem** `PT4.LocSys.square_lift` (file `Library/LocalSystems/LiftedCaps.lean`):

```lean
theorem PT4.LocSys.square_lift {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) {cols rows : Set ℝ}
  {α : ℝ → A × A} {p h d : ℝ} {μ ν : ℤ} {p' r' : A} (hp : 2 < p) (h0 : 0 < ν) (h1 : 2 * ν < μ) (h2 : μ < 3 * ν)
  (c₁ : h - 1 ∈ cols) (c₂ : h + p ^ 2 / 2 + 1 ∈ cols) (c₃ : h + p + 1 ∈ cols) (c₄ : h + 1 - p ∈ cols)
  (r₁ : d + ↑(PT4.LocSys.b1 μ ν) ∈ rows) (r₂ : d + ↑(PT4.LocSys.b2 μ ν) ∈ rows)
  (r₂' : d - ↑(PT4.LocSys.b2 μ ν) ∈ rows) (r₃ : d + ↑(PT4.LocSys.b3 μ ν) ∈ rows) (πp : L.π p' = p)
  (πr : L.π r' = p ^ 2 / 2) (g₁ : PT4.LocSys.Good α (h - 1) ((algebraMap ℝ A) (h - 1)))
  (g₂ : PT4.LocSys.Good α (h + p ^ 2 / 2 + 1) ((algebraMap ℝ A) h + r' + 1))
  (g₃ : PT4.LocSys.Good α (h + p + 1) ((algebraMap ℝ A) h + p' + 1))
  (g₄ : PT4.LocSys.Good α (h + 1 - p) ((algebraMap ℝ A) h + 1 - p'))
  (named :
    ∀ x ∈ cols,
      ∀ z ∈ rows,
        (PT4.LocSys.squareB p h d μ ν).F x z = 0 →
          (x = h - 1 ∨ x = h + p ^ 2 / 2 + 1) ∧ (z = d + ↑(PT4.LocSys.b2 μ ν) ∨ z = d - ↑(PT4.LocSys.b2 μ ν)) ∨
            x = h + p + 1 ∧ (z = d + ↑(PT4.LocSys.b3 μ ν) ∨ z = d - ↑(PT4.LocSys.b3 μ ν)) ∨
              x = h + 1 - p ∧ (z = d + ↑(PT4.LocSys.b1 μ ν) ∨ z = d - ↑(PT4.LocSys.b1 μ ν))) :
  PT4.LocSys.Lifts L cols rows α (PT4.LocSys.squareB p h d μ ν) ↔ r' = (algebraMap ℝ A) (1 / 2) * p' ^ 2
```

```text
'PT4.LocSys.square_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 < p` (named `hp`)
  - `0 < ν` (named `h0`)
  - `2 * ν < μ` (named `h1`)
  - `μ < 3 * ν` (named `h2`)
  - `h - 1 ∈ cols` (named `c₁`)
  - `h + p ^ 2 / 2 + 1 ∈ cols` (named `c₂`)
  - `h + p + 1 ∈ cols` (named `c₃`)
  - `h + 1 - p ∈ cols` (named `c₄`)
  - `d + ↑(PT4.LocSys.b1 μ ν) ∈ rows` (named `r₁`)
  - `d + ↑(PT4.LocSys.b2 μ ν) ∈ rows` (named `r₂`)
  - `d - ↑(PT4.LocSys.b2 μ ν) ∈ rows` (named `r₂'`)
  - `d + ↑(PT4.LocSys.b3 μ ν) ∈ rows` (named `r₃`)
  - `L.π p' = p` (named `πp`)
  - `L.π r' = p ^ 2 / 2` (named `πr`)
  - `PT4.LocSys.Good α (h - 1) ((algebraMap ℝ A) (h - 1))` (named `g₁`)
  - `PT4.LocSys.Good α (h + p ^ 2 / 2 + 1) ((algebraMap ℝ A) h + r' + 1)` (named `g₂`)
  - `PT4.LocSys.Good α (h + p + 1) ((algebraMap ℝ A) h + p' + 1)` (named `g₃`)
  - `PT4.LocSys.Good α (h + 1 - p) ((algebraMap ℝ A) h + 1 - p')` (named `g₄`)
  - `∀ x ∈ cols, ∀ z ∈ rows, (PT4.LocSys.squareB p h d μ ν).F x z = 0 → (x = h - 1 ∨ x = h + p ^ 2 / 2 + 1) ∧ (z = d + ↑(PT4.LocSys.b2 μ ν) ∨ z = d - ↑(PT4.LocSys.b2 μ ν)) ∨ x = h + p + 1 ∧ (z = d + ↑(PT4.LocSys.b3 μ ν) ∨ z = d - ↑(PT4.LocSys.b3 μ ν)) ∨ x = h + 1 - p ∧ (z = d + ↑(PT4.LocSys.b1 μ ν) ∨ z = d - ↑(PT4.LocSys.b1 μ ν))` (named `named`)

**Definitions of the project:** [`PT4.LocSch.Loc`](VERIFY-DEFINITIONS.md#def-pt4-locsch-loc), [`PT4.LocSys.ResP`](VERIFY-DEFINITIONS.md#def-pt4-locsys-resp), [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f), [`PT4.LocSys.chordB`](VERIFY-DEFINITIONS.md#def-pt4-locsys-chordb), [`PT4.LocSys.Lifts`](VERIFY-DEFINITIONS.md#def-pt4-locsys-lifts), [`PT4.LocSys.Mult`](VERIFY-DEFINITIONS.md#def-pt4-locsys-mult), [`PT4.LocSys.Good`](VERIFY-DEFINITIONS.md#def-pt4-locsys-good), [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.LocSys.CapOf`](VERIFY-DEFINITIONS.md#def-pt4-locsys-capof), [`PT4.LocSys.b1`](VERIFY-DEFINITIONS.md#def-pt4-locsys-b1), [`PT4.LocSys.b2`](VERIFY-DEFINITIONS.md#def-pt4-locsys-b2), [`PT4.LocSys.b3`](VERIFY-DEFINITIONS.md#def-pt4-locsys-b3), [`PT4.LocSys.squareB`](VERIFY-DEFINITIONS.md#def-pt4-locsys-squareb).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Second reading: STRONGER for the seven theorems. The columns and rows are any sets that contain the named ones, and `B` is any real number larger than 1. `good_mult`, `new_mult` and `sum_mult` have the relation of part (a) as the hypothesis and not the caps; `chord_lift` gives this relation from the caps. In `new_mult` and `new_good` the number `s` can be an integer. In `square_lift` the number `h` is real, and it is a hypothesis that the column `h-1` is good; for an integer `h` this holds.
- Part (c) was printed in a shorter form at the second reading ("Lemma 11.1 (c) holds for values in $A$"). The present text has the condition that the caps can be lifted, as `sum_good` has it (`l`, `l'`); the Lean theorem did not change. After that a separate AI reader compared the seven theorems with the present text of (a) to (d), without the proofs: FAITHFUL for each part, on the scope of the hypotheses. The hypotheses in question are: in (a) the four columns are in the order $x_1<x_3<x_4<x_2$; in (c) the two columns of each pair are different; in (b) the integer columns $j-1$ and $j$, and in (d) the column $h-1$, are good with their own values. The paper has them too: Section 11 has this order of the columns of a cap, the number $h$ is an integer there, and an integer column $k$ is good with the value $k$. The reader did not have the definition of `CapOf`. We compared it afterwards: it allows the two pairs, and the two columns of a pair, in each order.
- `new_good` and `sum_good` are (b) and (c) with the caps; `CapOf` says that a cap belongs to two pairs of columns and has only its named rim cells. In `new_mult` and `sum_mult` the caps enter by part (a).

### 12.23, proposition

**Informal statement** (printed text):

> For $g_1,\dots,g_r$ and $c$ as in Theorem 12.13 (a) there are arithmetic systems with (A5) and with $N_1$ as large as we want, for which the families (12.14) correspond bijectively and naturally to the solutions of $g_1=\dots=g_r=0$ over $A$ with the residue $c$.

**Status:** proved.

**Lean theorem** `PT4.LocSys.arithmetic_system` (file `Library/LocalSystems/ArithmeticSystem.lean`):

```lean
theorem PT4.LocSys.arithmetic_system {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : PT4.LocSco.IsoZ g c)
  (N : ℕ) :
  ∃ (N1 : ℕ) (M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell),
    N ≤ N1 ∧
      PT4.PapLay.System N1 M1 Y C₁ ∧
        PT4.LocSys.A5 N1 M1 Y C₁ ∧
          (∀ (S : Subfield ℝ), (∀ (i : Fin n), c i ∈ S) → ∀ y ∈ Y, y ∈ S) ∧
            ∃ (F :
              (A : Type) →
                [inst : CommRing A] →
                  [inst_1 : Algebra ℝ A] →
                    (L : PT4.LocSch.Loc A) → PT4.LocShp.Zr g c L → PT4.LocSys.Fam N1 M1 Y C₁ L),
              (∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A),
                  Function.Bijective (F A L)) ∧
                ∀ (A B : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] [inst_2 : CommRing B] [inst_3 : Algebra ℝ B]
                  (LA : PT4.LocSch.Loc A) (LB : PT4.LocSch.Loc B) (φ : A →ₐ[ℝ] B)
                  (hφ : ∀ (a : A), LB.π (φ a) = LA.π a) (x : PT4.LocShp.Zr g c LA),
                  F B LB (PT4.LocShp.zrMap g c φ hφ x) = PT4.LocSys.famMap φ hφ (F A LA x)
```

```text
'PT4.LocSys.arithmetic_system' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.LocSco.IsoZ g c` (named `hc`)

**Lean theorem** `PT4.LocSys.arithmetic_system_counted` (file `Library/LocalSystems/ArithmeticSystem.lean`):

```lean
theorem PT4.LocSys.arithmetic_system_counted {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ)
  (hc : PT4.LocSco.IsoZ g c) (N : ℕ) :
  ∃ (I : Type) (K : Type) (x : Fintype I) (x_1 : Fintype K) (G : PT4.LocSys.NSys I K) (ζ : PT4.LocSys.Zt G → ℝ) (l :
    K → List (Bool × PT4.LocSys.Zt G)) (J : ℕ) (Kn : ℕ) (N1 : ℕ) (M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell),
    ((G.Sol (fun (a : I) ↦ ζ (Sum.inl a)) fun (a : ↥G.S) ↦ ζ (Sum.inr a)) ∧
        (∀ (e : K) (z : PT4.LocSys.Zt G → ℝ),
            PT4.LocSys.ls (l e) z = ∑ a : I, ↑(G.cp e a) * z (Sum.inl a) + ∑ a : ↥G.S, ↑(G.cr e a) * z (Sum.inr a)) ∧
          2 ≤ J ∧
            1 ≤ Kn ∧
              (∃ (T : ℤ) (W : ℤ × ℤ) (t : PT4.LocSys.Nm G J Kn l → ℤ), PT4.LocSys.Lay T W t ζ N1 M1 Y C₁) ∧
                C₁.card =
                  3 * (Fintype.card I + G.S.card + 1) +
                          4 * (G.S.card + (J - 1) + Fintype.card I * Kn + ∑ e : K, ((l e).length - 1)) +
                        1 +
                      {e : K | 2 ≤ (l e).length}.card +
                    G.S.card) ∧
      N ≤ N1 ∧
        PT4.PapLay.System N1 M1 Y C₁ ∧
          PT4.LocSys.A5 N1 M1 Y C₁ ∧
            (∀ (S : Subfield ℝ), (∀ (i : Fin n), c i ∈ S) → ∀ y ∈ Y, y ∈ S) ∧
              ∃ (F :
                (A : Type) →
                  [inst : CommRing A] →
                    [inst_1 : Algebra ℝ A] →
                      (L : PT4.LocSch.Loc A) → PT4.LocShp.Zr g c L → PT4.LocSys.Fam N1 M1 Y C₁ L),
                (∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A),
                    Function.Bijective (F A L)) ∧
                  ∀ (A B : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] [inst_2 : CommRing B]
                    [inst_3 : Algebra ℝ B] (LA : PT4.LocSch.Loc A) (LB : PT4.LocSch.Loc B) (φ : A →ₐ[ℝ] B)
                    (hφ : ∀ (a : A), LB.π (φ a) = LA.π a) (x : PT4.LocShp.Zr g c LA),
                    F B LB (PT4.LocShp.zrMap g c φ hφ x) = PT4.LocSys.famMap φ hφ (F A LA x)
```

```text
'PT4.LocSys.arithmetic_system_counted' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.LocSco.IsoZ g c` (named `hc`)

**Definitions of the project:** [`PT4.LocSco.IsoZ`](VERIFY-DEFINITIONS.md#def-pt4-locsco-isoz), [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapLay.System`](VERIFY-DEFINITIONS.md#def-pt4-paplay-system), [`PT4.LocSys.A5`](VERIFY-DEFINITIONS.md#def-pt4-locsys-a5), [`PT4.LocSch.Loc`](VERIFY-DEFINITIONS.md#def-pt4-locsch-loc), [`PT4.LocShp.Zr`](VERIFY-DEFINITIONS.md#def-pt4-locshp-zr), [`PT4.LocSys.Fam`](VERIFY-DEFINITIONS.md#def-pt4-locsys-fam), [`PT4.LocShp.zrMap`](VERIFY-DEFINITIONS.md#def-pt4-locshp-zrmap), [`PT4.LocSys.famMap`](VERIFY-DEFINITIONS.md#def-pt4-locsys-fammap), [`PT4.LocSys.NSys.Sol`](VERIFY-DEFINITIONS.md#def-pt4-locsys-nsys-sol), [`PT4.LocSys.Nm`](VERIFY-DEFINITIONS.md#def-pt4-locsys-nm), [`PT4.LocSys.NSys`](VERIFY-DEFINITIONS.md#def-pt4-locsys-nsys), [`PT4.LocSys.Zt`](VERIFY-DEFINITIONS.md#def-pt4-locsys-zt), [`PT4.LocSys.Lay`](VERIFY-DEFINITIONS.md#def-pt4-locsys-lay), [`PT4.LocSys.ls`](VERIFY-DEFINITIONS.md#def-pt4-locsys-ls), [`PT4.LocShp.pev`](VERIFY-DEFINITIONS.md#def-pt4-locshp-pev), [`PT4.Arith.mm`](VERIFY-DEFINITIONS.md#def-pt4-arith-mm), [`PT4.PapLay.A4`](VERIFY-DEFINITIONS.md#def-pt4-paplay-a4), [`PT4.PapLay.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-paplay-iscap), [`PT4.Arith.col`](VERIFY-DEFINITIONS.md#def-pt4-arith-col), [`PT4.PapLay.Rigid`](VERIFY-DEFINITIONS.md#def-pt4-paplay-rigid), [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f), [`PT4.Arith.nn`](VERIFY-DEFINITIONS.md#def-pt4-arith-nn), [`PT4.PapLay.row`](VERIFY-DEFINITIONS.md#def-pt4-paplay-row), [`PT4.PapLay.ConvexPolygon`](VERIFY-DEFINITIONS.md#def-pt4-paplay-convexpolygon), [`PT4.PapLay.Fits`](VERIFY-DEFINITIONS.md#def-pt4-paplay-fits), [`PT4.Arith.aff`](VERIFY-DEFINITIONS.md#def-pt4-arith-aff), [`PT4.Arith.colSet`](VERIFY-DEFINITIONS.md#def-pt4-arith-colset), [`PT4.PapLay.ev`](VERIFY-DEFINITIONS.md#def-pt4-paplay-ev), [`PT4.LocSys.FamP`](VERIFY-DEFINITIONS.md#def-pt4-locsys-famp), [`PT4.LocSys.ColS`](VERIFY-DEFINITIONS.md#def-pt4-locsys-cols), [`PT4.LocSys.ext`](VERIFY-DEFINITIONS.md#def-pt4-locsys-ext), [`PT4.LocSys.Lifts`](VERIFY-DEFINITIONS.md#def-pt4-locsys-lifts), [`PT4.LocSys.RowS`](VERIFY-DEFINITIONS.md#def-pt4-locsys-rows), [`PT4.LocSch.ptA`](VERIFY-DEFINITIONS.md#def-pt4-locsch-pta), [`PT4.Arith.Ell.vec`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-vec), [`PT4.LocSch.Loc.pv`](VERIFY-DEFINITIONS.md#def-pt4-locsch-loc-pv), [`PT4.LocSys.evA`](VERIFY-DEFINITIONS.md#def-pt4-locsys-eva), [`PT4.LocSys.Cl'`](VERIFY-DEFINITIONS.md#def-pt4-locsys-cl), [`PT4.LocSys.Cd`](VERIFY-DEFINITIONS.md#def-pt4-locsys-cd), [`PT4.LocSys.rc`](VERIFY-DEFINITIONS.md#def-pt4-locsys-rc), [`PT4.LocSys.Pc`](VERIFY-DEFINITIONS.md#def-pt4-locsys-pc), [`PT4.LocSys.Qd`](VERIFY-DEFINITIONS.md#def-pt4-locsys-qd), [`PT4.LocSys.SqP`](VERIFY-DEFINITIONS.md#def-pt4-locsys-sqp), [`PT4.LocSys.Val`](VERIFY-DEFINITIONS.md#def-pt4-locsys-val), [`PT4.LocSys.ChP`](VERIFY-DEFINITIONS.md#def-pt4-locsys-chp), [`PT4.LocSys.Cr4`](VERIFY-DEFINITIONS.md#def-pt4-locsys-cr4), [`PT4.LocSys.pq`](VERIFY-DEFINITIONS.md#def-pt4-locsys-pq), [`PT4.LocSys.Snd`](VERIFY-DEFINITIONS.md#def-pt4-locsys-snd), [`PT4.LocSys.cv`](VERIFY-DEFINITIONS.md#def-pt4-locsys-cv), [`PT4.LocSys.Sol'`](VERIFY-DEFINITIONS.md#def-pt4-locsys-sol), [`PT4.LocSys.nv`](VERIFY-DEFINITIONS.md#def-pt4-locsys-nv), [`PT4.LocSys.Cn`](VERIFY-DEFINITIONS.md#def-pt4-locsys-cn), [`PT4.LocSys.Sq4`](VERIFY-DEFINITIONS.md#def-pt4-locsys-sq4), [`PT4.LocSys.Crs`](VERIFY-DEFINITIONS.md#def-pt4-locsys-crs), [`PT4.LocSys.Mult`](VERIFY-DEFINITIONS.md#def-pt4-locsys-mult), [`PT4.LocSys.ResP`](VERIFY-DEFINITIONS.md#def-pt4-locsys-resp), [`PT4.LocSys.nmc`](VERIFY-DEFINITIONS.md#def-pt4-locsys-nmc), [`PT4.LocSys.fm`](VERIFY-DEFINITIONS.md#def-pt4-locsys-fm), [`PT4.LocSys.fq`](VERIFY-DEFINITIONS.md#def-pt4-locsys-fq), [`PT4.LocSys.eqq`](VERIFY-DEFINITIONS.md#def-pt4-locsys-eqq), [`PT4.LocSys.nz`](VERIFY-DEFINITIONS.md#def-pt4-locsys-nz), [`PT4.LocSys.Fm`](VERIFY-DEFINITIONS.md#def-pt4-locsys-fm-type), [`PT4.LocSys.sgf`](VERIFY-DEFINITIONS.md#def-pt4-locsys-sgf), [`PT4.LocSys.sj`](VERIFY-DEFINITIONS.md#def-pt4-locsys-sj), [`PT4.LocSys.sg`](VERIFY-DEFINITIONS.md#def-pt4-locsys-sg), [`PT4.LocSys.fmap`](VERIFY-DEFINITIONS.md#def-pt4-locsys-fmap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Second reading: STRONGER, by the additional conclusion in the last note.
- The Lean construction has the printed names, columns and caps. `arithmetic_system_counted` has the list and the number of the caps in its statement: `Lay` says that `C₁` consists of one cap for each printed chord (`Pc`, `pq`) and one square cap for each $a\in S$. For $m$ unknowns $p_a$ and equations with $q_e$ terms the number is $3(m+|S|+1)+4(|S|+(J-1)+mK+\sum_e(q_e-1))+1+\#\{e:q_e\ge2\}+|S|$. The paper does not print this number. No separate reader compared this statement with the print.
- The theorem has one more conclusion: each field that contains the coordinates of c contains Y.

### text of the proof of Theorem 12.13 (a): the polytope of the system

**Informal statement** (printed text):

> Let $P(\mathcal C)$ be the polytope of Theorem 10.2 for a system of Proposition 12.23 with $N_1>N$. It is projectively unique and has more than $N$ vertices. It is not a pyramid [...].
>
> [...] Then $(X_i)\mapsto(g(X_i))$ is a natural bijection from the classes of $A$-realizations of $P(\mathcal C)$ to those of $P'$.

**Status:** proved.

**Lean theorem** `PT4.LocSys.polytope_of_zero` (file `Library/LocalSystems/PolytopeOfZero.lean`):

```lean
theorem PT4.LocSys.polytope_of_zero {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : PT4.LocSco.IsoZ g c)
  (N : ℕ) :
  ∃ (N1 : ℕ) (M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell) (C : Finset PT4.Arith.Ell) (p :
    PT4.PapLay.Name (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) C → Fin 4 → ℝ),
    N < N1 ∧
      PT4.PapLay.System N1 M1 Y C₁ ∧
        PT4.LocSys.A5 N1 M1 Y C₁ ∧
          (∀ (w : PT4.Arith.Ell), w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) ∧
            PT4.PapLay.IsP (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C p ∧
              N < Fintype.card (PT4.PapLay.Name (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) C) ∧
                PU6.ProjectivelyUnique p ∧
                  ¬PT4FlagP.IsPyramid p ∧
                    (∀ (S : Subfield ℝ), (∀ (i : Fin n), c i ∈ S) → ∀ y ∈ Y, y ∈ S) ∧
                      ∃ (F :
                        (A : Type) →
                          [inst : CommRing A] →
                            [inst_1 : Algebra ℝ A] →
                              (L : PT4.LocSch.Loc A) → PT4.LocShp.Zr g c L → PT4.LocSch.Def L p),
                        (∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A),
                            Function.Bijective (F A L)) ∧
                          ∀ (A B : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] [inst_2 : CommRing B]
                            [inst_3 : Algebra ℝ B] (LA : PT4.LocSch.Loc A) (LB : PT4.LocSch.Loc B) (φ : A →ₐ[ℝ] B)
                            (hφ : ∀ (a : A), LB.π (φ a) = LA.π a) (x : PT4.LocShp.Zr g c LA),
                            F B LB (PT4.LocShp.zrMap g c φ hφ x) = PT4.LocSch.dmap φ hφ p (F A LA x)
```

```text
'PT4.LocSys.polytope_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.LocSco.IsoZ g c` (named `hc`)

**Definitions of the project:** [`PT4.PapLay.Name`](VERIFY-DEFINITIONS.md#def-pt4-paplay-name), [`PT4.Arith.mm`](VERIFY-DEFINITIONS.md#def-pt4-arith-mm), [`PT4.LocSco.IsoZ`](VERIFY-DEFINITIONS.md#def-pt4-locsco-isoz), [`PT4.LocSch.Loc`](VERIFY-DEFINITIONS.md#def-pt4-locsch-loc), [`PT4.LocSch.Def`](VERIFY-DEFINITIONS.md#def-pt4-locsch-def), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PT4FlagP.IsPyramid`](VERIFY-DEFINITIONS.md#def-pt4flagp-ispyramid), [`PT4.PapLay.System`](VERIFY-DEFINITIONS.md#def-pt4-paplay-system), [`PT4.LocSch.dmap`](VERIFY-DEFINITIONS.md#def-pt4-locsch-dmap), [`PT4.Arith.col`](VERIFY-DEFINITIONS.md#def-pt4-arith-col), [`PT4.LocShp.Zr`](VERIFY-DEFINITIONS.md#def-pt4-locshp-zr), [`PT4.LocSys.A5`](VERIFY-DEFINITIONS.md#def-pt4-locsys-a5), [`PT4.PapLay.IsP`](VERIFY-DEFINITIONS.md#def-pt4-paplay-isp), [`PT4.Arith.nn`](VERIFY-DEFINITIONS.md#def-pt4-arith-nn), [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.LocShp.zrMap`](VERIFY-DEFINITIONS.md#def-pt4-locshp-zrmap), [`PT4.PapForm.C0`](VERIFY-DEFINITIONS.md#def-pt4-papform-c0), [`PT4.PapLay.row`](VERIFY-DEFINITIONS.md#def-pt4-paplay-row), [`PT4.LocShp.pev`](VERIFY-DEFINITIONS.md#def-pt4-locshp-pev), [`PT4.LocSch.AReal`](VERIFY-DEFINITIONS.md#def-pt4-locsch-areal), [`PT4.LocSch.setoid`](VERIFY-DEFINITIONS.md#def-pt4-locsch-setoid), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`PT4.LocSch.Loc.pv`](VERIFY-DEFINITIONS.md#def-pt4-locsch-loc-pv), [`PT4.LocSch.hz`](VERIFY-DEFINITIONS.md#def-pt4-locsch-hz), [`PU6.IsFace`](VERIFY-DEFINITIONS.md#def-pu6-isface), [`PT4.LocSch.Eqv`](VERIFY-DEFINITIONS.md#def-pt4-locsch-eqv), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PU6.IsProjIso`](VERIFY-DEFINITIONS.md#def-pu6-isprojiso), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4.PapLay.A4`](VERIFY-DEFINITIONS.md#def-pt4-paplay-a4), [`PT4.PapLay.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-paplay-iscap), [`PT4.PapLay.Rigid`](VERIFY-DEFINITIONS.md#def-pt4-paplay-rigid), [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f), [`PT4.PapLay.ConvexPolygon`](VERIFY-DEFINITIONS.md#def-pt4-paplay-convexpolygon), [`PT4.PapLay.Fits`](VERIFY-DEFINITIONS.md#def-pt4-paplay-fits), [`PT4.Arith.aff`](VERIFY-DEFINITIONS.md#def-pt4-arith-aff), [`PT4.PapLay.ev`](VERIFY-DEFINITIONS.md#def-pt4-paplay-ev), [`PT4.Arith.colSet`](VERIFY-DEFINITIONS.md#def-pt4-arith-colset), [`PT4.PapLay.fun_`](VERIFY-DEFINITIONS.md#def-pt4-paplay-fun), [`PT4.PapLay.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4-paplay-isfacet), [`PT4.PapLay.Opn`](VERIFY-DEFINITIONS.md#def-pt4-paplay-opn), [`PT4.PapLay.vfun`](VERIFY-DEFINITIONS.md#def-pt4-paplay-vfun), [`PT4.PapForm.qx`](VERIFY-DEFINITIONS.md#def-pt4-papform-qx), [`PT4.Arith.eD`](VERIFY-DEFINITIONS.md#def-pt4-arith-ed), [`PT4.PapForm.pj`](VERIFY-DEFINITIONS.md#def-pt4-papform-pj), [`PT4.Arith.eX`](VERIFY-DEFINITIONS.md#def-pt4-arith-ex), [`PT4.Arith.eX'`](VERIFY-DEFINITIONS.md#def-pt4-arith-ex), [`PT4.Arith.eD'`](VERIFY-DEFINITIONS.md#def-pt4-arith-ed), [`PT4.PapForm.Dcol`](VERIFY-DEFINITIONS.md#def-pt4-papform-dcol), [`PT4.Arith.eC`](VERIFY-DEFINITIONS.md#def-pt4-arith-ec).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The polytope in Lean is the printed one: $P(\mathcal C)$ for the printed set $\mathcal C_0$ (`PT4.PapForm.C0`) and the system of Proposition 12.23. `polytope_of_zero` names the system, the set of caps and the polytope in its statement.
- `polytope_of_zero_over` gives the polytope $P'$ of the proof of Corollary 12.14: a projective image with vertices in a field that contains the coordinates of $c$. `power_polytope` is the case of the equation $y^m=0$, with rational vertices.
- No separate reader compared the present form of these statements with the print.

### text of the proof of Corollary 12.14: rational vertices, and the classes of a projective image

**Informal statement** (printed text):

> Let $P(\mathcal C)$ be the polytope of Theorem 10.2 for a system of Proposition 12.23 with $N_1>N$. It is projectively unique and has more than $N$ vertices. It is not a pyramid [...].
>
> [...] Then $(X_i)\mapsto(g(X_i))$ is a natural bijection from the classes of $A$-realizations of $P(\mathcal C)$ to those of $P'$.

**Status:** proved.

**Lean theorem** `PT4.LocSys.polytope_of_zero_over` (file `Library/LocalSystems/PolytopeOfZero.lean`):

```lean
theorem PT4.LocSys.polytope_of_zero_over {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ)
  (hc : PT4.LocSco.IsoZ g c) (N : ℕ) (S : Subfield ℝ) (hS : ∀ (i : Fin n), c i ∈ S) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ),
    N < Fintype.card V ∧
      PU6.IsPolytope v ∧
        PU6.ProjectivelyUnique v ∧
          ¬PT4FlagP.IsPyramid v ∧
            (∀ (i : V) (k : Fin 4), v i k ∈ S) ∧
              ∃ (F :
                (A : Type) →
                  [inst : CommRing A] →
                    [inst_1 : Algebra ℝ A] → (L : PT4.LocSch.Loc A) → PT4.LocShp.Zr g c L → PT4.LocSch.Def L v),
                (∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A),
                    Function.Bijective (F A L)) ∧
                  ∀ (A B : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] [inst_2 : CommRing B]
                    [inst_3 : Algebra ℝ B] (LA : PT4.LocSch.Loc A) (LB : PT4.LocSch.Loc B) (φ : A →ₐ[ℝ] B)
                    (hφ : ∀ (a : A), LB.π (φ a) = LA.π a) (x : PT4.LocShp.Zr g c LA),
                    F B LB (PT4.LocShp.zrMap g c φ hφ x) = PT4.LocSch.dmap φ hφ v (F A LA x)
```

```text
'PT4.LocSys.polytope_of_zero_over' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.LocSco.IsoZ g c` (named `hc`)
  - `∀ (i : Fin n), c i ∈ S` (named `hS`)

**Lean theorem** `PT4.LocSys.power_polytope` (file `Library/LocalSystems/PolytopeOfZero.lean`):

```lean
theorem PT4.LocSys.power_polytope (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ),
    N < Fintype.card V ∧
      PU6.IsPolytope v ∧
        PU6.ProjectivelyUnique v ∧
          ¬PT4FlagP.IsPyramid v ∧
            (∀ (i : V) (k : Fin 4), ∃ (q : ℚ), v i k = ↑q) ∧
              ∃ (f :
                (A : Type) →
                  [inst : CommRing A] →
                    [inst_1 : Algebra ℝ A] → (L : PT4.LocSch.Loc A) → { y : A // y ^ m = 0 } → PT4.LocSch.Def L v),
                (∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A),
                    Function.Bijective (f A L)) ∧
                  ∀ (A B : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] [inst_2 : CommRing B]
                    [inst_3 : Algebra ℝ B] (LA : PT4.LocSch.Loc A) (LB : PT4.LocSch.Loc B) (φ : A →ₐ[ℝ] B)
                    (hφ : ∀ (a : A), LB.π (φ a) = LA.π a) (y : { y : A // y ^ m = 0 }),
                    PT4.LocSch.dmap φ hφ v (f A LA y) = f B LB (PT4.LocSb.powMap m φ y)
```

```text
'PT4.LocSys.power_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ m` (named `hm`)

**Lean theorem** `PT4.LocSys.classes_proj` (file `Library/LocalSystems/PolytopeOfZero.lean`):

```lean
theorem PT4.LocSys.classes_proj {V W : Type} {d : ℕ} {v : V → Fin d → ℝ} {w : W → Fin d → ℝ} {σ : V ≃ W}
  (h : PU6.IsProjIso v w σ) :
  ∃ (F :
    (A : Type) →
      [inst : CommRing A] →
        [inst_1 : Algebra ℝ A] → (L : PT4.LocSch.Loc A) → PT4.LocSch.Def L w → PT4.LocSch.Def L v),
    (∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A), Function.Bijective (F A L)) ∧
      ∀ (A B : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] [inst_2 : CommRing B] [inst_3 : Algebra ℝ B]
        (LA : PT4.LocSch.Loc A) (LB : PT4.LocSch.Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ (a : A), LB.π (φ a) = LA.π a)
        (x : PT4.LocSch.Def LA w), F B LB (PT4.LocSch.dmap φ hφ w x) = PT4.LocSch.dmap φ hφ v (F A LA x)
```

```text
'PT4.LocSys.classes_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsProjIso v w σ` (named `h`)

**Definitions of the project:** [`PT4.LocSco.IsoZ`](VERIFY-DEFINITIONS.md#def-pt4-locsco-isoz), [`PT4.LocSch.Loc`](VERIFY-DEFINITIONS.md#def-pt4-locsch-loc), [`PT4.LocSch.Def`](VERIFY-DEFINITIONS.md#def-pt4-locsch-def), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PT4FlagP.IsPyramid`](VERIFY-DEFINITIONS.md#def-pt4flagp-ispyramid), [`PT4.LocSch.dmap`](VERIFY-DEFINITIONS.md#def-pt4-locsch-dmap), [`PT4.LocShp.Zr`](VERIFY-DEFINITIONS.md#def-pt4-locshp-zr), [`PT4.LocShp.zrMap`](VERIFY-DEFINITIONS.md#def-pt4-locshp-zrmap), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4.LocShp.pev`](VERIFY-DEFINITIONS.md#def-pt4-locshp-pev), [`PT4.LocSch.AReal`](VERIFY-DEFINITIONS.md#def-pt4-locsch-areal), [`PT4.LocSch.setoid`](VERIFY-DEFINITIONS.md#def-pt4-locsch-setoid), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`PT4.LocSch.Loc.pv`](VERIFY-DEFINITIONS.md#def-pt4-locsch-loc-pv), [`PT4.LocSch.hz`](VERIFY-DEFINITIONS.md#def-pt4-locsch-hz), [`PU6.IsFace`](VERIFY-DEFINITIONS.md#def-pu6-isface), [`PT4.LocSch.Eqv`](VERIFY-DEFINITIONS.md#def-pt4-locsch-eqv), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PU6.IsProjIso`](VERIFY-DEFINITIONS.md#def-pu6-isprojiso), [`PT4.LocSb.powMap`](VERIFY-DEFINITIONS.md#def-pt4-locsb-powmap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The polytope in Lean is the printed one: $P(\mathcal C)$ for the printed set $\mathcal C_0$ (`PT4.PapForm.C0`) and the system of Proposition 12.23. `polytope_of_zero` names the system, the set of caps and the polytope in its statement.
- `polytope_of_zero_over` gives the polytope $P'$ of the proof of Corollary 12.14: a projective image with vertices in a field that contains the coordinates of $c$. `power_polytope` is the case of the equation $y^m=0$, with rational vertices.
- No separate reader compared the present form of these statements with the print.

### 12.24, lemma

**Informal statement** (printed text):

> Let $\sigma=(c_id_F\,a_F(x_i))$ with real numbers $c_i,d_F>0$.
>
> (a) Let $M$ be a matrix over $A$ with the residue $\sigma$. Let $M_{F,i}=0$ for $p_i\in F$, and let all $6\times6$ minors of $M$ be $0$. Then $M$ is a slack
> matrix of an $A$-realization of $P$.
>
> (b) Let $M$ and $M'$ be slack matrices of two equivalent $A$-realizations of $P$. Then there are $r_F,s_i\in A$ with $M_{F,i}=r_Fs_iM'_{F,i}$ for all $F$ and $i$.

**Status:** proved.

**Lean theorem** `PT4.Slk.real_of_slack` (file `UniquePolytopes/Remarks/SlackNotRadical.lean`):

```lean
theorem PT4.Slk.real_of_slack {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) {V : Type} [Fintype V] {d : ℕ}
  {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v) (a : PT4.Slk.Fct v → Fin (d + 1) → ℝ)
  (h0 : ∀ (F : PT4.Slk.Fct v) (i : V), 0 ≤ a F ⬝ᵥ PT4.LocSch.hz (v i))
  (h1 : ∀ (F : PT4.Slk.Fct v) (i : V), a F ⬝ᵥ PT4.LocSch.hz (v i) = 0 ↔ i ∈ ↑F) (ρ : V → ℝ) (hρ : ∀ (i : V), 0 < ρ i)
  (M : Matrix (PT4.Slk.Fct v) V A)
  (hM : ∀ (F : PT4.Slk.Fct v) (i : V), L.π (M F i) = a F ⬝ᵥ ρ i • PT4.LocSch.hz (v i))
  (hz' : ∀ (F : PT4.Slk.Fct v), ∀ i ∈ ↑F, M F i = 0)
  (h6 : ∀ (f : Fin (d + 2) → PT4.Slk.Fct v) (g : Fin (d + 2) → V), (M.submatrix f g).det = 0) :
  ∃ (α : PT4.Slk.Fct v → Fin (d + 1) → A) (Y : V → Fin (d + 1) → A),
    (∀ (F : PT4.Slk.Fct v) (i : V), M F i = α F ⬝ᵥ Y i) ∧ PT4.LocSch.AReal L v Y
```

```text
'PT4.Slk.real_of_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `∀ (F : PT4.Slk.Fct v) (i : V), 0 ≤ a F ⬝ᵥ PT4.LocSch.hz (v i)` (named `h0`)
  - `∀ (F : PT4.Slk.Fct v) (i : V), a F ⬝ᵥ PT4.LocSch.hz (v i) = 0 ↔ i ∈ ↑F` (named `h1`)
  - `∀ (i : V), 0 < ρ i` (named `hρ`)
  - `∀ (F : PT4.Slk.Fct v) (i : V), L.π (M F i) = a F ⬝ᵥ ρ i • PT4.LocSch.hz (v i)` (named `hM`)
  - `∀ (F : PT4.Slk.Fct v), ∀ i ∈ ↑F, M F i = 0` (named `hz'`)
  - `∀ (f : Fin (d + 2) → PT4.Slk.Fct v) (g : Fin (d + 2) → V), (M.submatrix f g).det = 0` (named `h6`)

**Lean theorem** `PT4.Slk.scale_of_eqv` (file `UniquePolytopes/Remarks/SlackNotRadical.lean`):

```lean
theorem PT4.Slk.scale_of_eqv {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) {V : Type} [Fintype V] {d : ℕ}
  {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v) (T : V → Fin (d + 1) → A)
  (hT : ∀ (i : V), ∃ (ρ : ℝ), 0 < ρ ∧ L.pv (T i) = ρ • PT4.LocSch.hz (v i)) (β : PT4.Slk.Fct v → Fin (d + 1) → A)
  (b1 : ∀ (F : PT4.Slk.Fct v) (i : V), L.pv (β F) ⬝ᵥ PT4.LocSch.hz (v i) = 0 ↔ i ∈ ↑F)
  (b2 : ∀ (F : PT4.Slk.Fct v), ∀ i ∈ ↑F, β F ⬝ᵥ T i = 0) (M : Matrix (PT4.Slk.Fct v) V A)
  (hz' : ∀ (F : PT4.Slk.Fct v), ∀ i ∈ ↑F, M F i = 0) (α : PT4.Slk.Fct v → Fin (d + 1) → A) (Y : V → Fin (d + 1) → A)
  (e : ∀ (F : PT4.Slk.Fct v) (i : V), M F i = α F ⬝ᵥ Y i) (q : PT4.LocSch.Eqv L T Y) :
  ∃ (r : PT4.Slk.Fct v → A) (c : V → A), ∀ (F : PT4.Slk.Fct v) (i : V), M F i = r F * c i * β F ⬝ᵥ T i
```

```text
'PT4.Slk.scale_of_eqv' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `∀ (i : V), ∃ (ρ : ℝ), 0 < ρ ∧ L.pv (T i) = ρ • PT4.LocSch.hz (v i)` (named `hT`)
  - `∀ (F : PT4.Slk.Fct v) (i : V), L.pv (β F) ⬝ᵥ PT4.LocSch.hz (v i) = 0 ↔ i ∈ ↑F` (named `b1`)
  - `∀ (F : PT4.Slk.Fct v), ∀ i ∈ ↑F, β F ⬝ᵥ T i = 0` (named `b2`)
  - `∀ (F : PT4.Slk.Fct v), ∀ i ∈ ↑F, M F i = 0` (named `hz'`)
  - `∀ (F : PT4.Slk.Fct v) (i : V), M F i = α F ⬝ᵥ Y i` (named `e`)
  - `PT4.LocSch.Eqv L T Y` (named `q`)

**Definitions of the project:** [`PT4.LocSch.Loc`](VERIFY-DEFINITIONS.md#def-pt4-locsch-loc), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4.Slk.Fct`](VERIFY-DEFINITIONS.md#def-pt4-slk-fct), [`PT4.LocSch.hz`](VERIFY-DEFINITIONS.md#def-pt4-locsch-hz), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`PT4.LocSch.AReal`](VERIFY-DEFINITIONS.md#def-pt4-locsch-areal), [`PT4.LocSch.Loc.pv`](VERIFY-DEFINITIONS.md#def-pt4-locsch-loc-pv), [`PT4.LocSch.Eqv`](VERIFY-DEFINITIONS.md#def-pt4-locsch-eqv).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: (a) SAME, (b) STRONGER, because the hypotheses on the forms are weaker. The dimension is any `d`.
- The factors $d_F>0$ of the printed residue are in the forms `a`, which are any supporting forms.

### 12.25, proposition

**Informal statement** (printed text):

> For all integers $m\ge2$ and $N\ge1$ there are a projectively unique $4$-polytope $P$ with rational vertices and more than $N$ vertices, and a polynomial $h$ in the unknowns $X_{F,i}$, such that
> $h^m$ is in the slack ideal of $P$ and $h^{m-1}$ is not. In particular, there are infinitely many types of projectively unique $4$-polytopes whose slack ideal is not radical.

**Status:** proved.

**Lean theorem** `PT4.Slk.slack_nilpotent` (file `UniquePolytopes/Remarks/SlackNotRadical.lean`):

```lean
theorem PT4.Slk.slack_nilpotent.{u_1} (m : ℕ) (hm : 2 ≤ m) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ),
    N < Fintype.card V ∧
      PU6.IsPolytope v ∧
        PU6.ProjectivelyUnique v ∧
          (∀ (i : V) (k : Fin 4), ∃ (q : ℚ), v i k = ↑q) ∧
            ∃ (h : MvPolynomial (PT4.Slk.Pr v) ℝ),
              ∀ (K : Type u_1) [inst : Field K] [inst_1 : Algebra ℝ K],
                (MvPolynomial.map (algebraMap ℝ K)) h ^ m ∈ PT4.Slk.slackIdeal K v ∧
                  (MvPolynomial.map (algebraMap ℝ K)) h ^ (m - 1) ∉ PT4.Slk.slackIdeal K v
```

```text
'PT4.Slk.slack_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 ≤ m` (named `hm`)

**Lean theorem** `PT4.Slk.slack_not_radical` (file `UniquePolytopes/Remarks/SlackNotRadical.lean`):

```lean
theorem PT4.Slk.slack_not_radical (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ),
    N < Fintype.card V ∧
      PU6.IsPolytope v ∧
        PU6.ProjectivelyUnique v ∧
          (∀ (i : V) (k : Fin 4), ∃ (q : ℚ), v i k = ↑q) ∧
            ¬(PT4.Slk.slackIdeal ℂ v).IsRadical ∧ ¬(PT4.Slk.slackIdeal ℝ v).IsRadical
```

```text
'PT4.Slk.slack_not_radical' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `PT4.Slk.slack_of_param` (file `UniquePolytopes/Remarks/SlackNotRadical.lean`):

```lean
theorem PT4.Slk.slack_of_param.{u_1} {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v) (m : ℕ)
  (hm : 2 ≤ m)
  (F :
    (A : Type) →
      [inst : CommRing A] → [inst_1 : Algebra ℝ A] → PT4.LocSch.Loc A → { y : A // y ^ m = 0 } → V → Fin (d + 1) → A)
  (hF : PT4.Slk.Param m v F) :
  ∃ (h : MvPolynomial (PT4.Slk.Pr v) ℝ),
    ∀ (K : Type u_1) [inst : Field K] [inst_1 : Algebra ℝ K],
      (MvPolynomial.map (algebraMap ℝ K)) h ^ m ∈ PT4.Slk.slackIdeal K v ∧
        (MvPolynomial.map (algebraMap ℝ K)) h ^ (m - 1) ∉ PT4.Slk.slackIdeal K v
```

```text
'PT4.Slk.slack_of_param' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `2 ≤ m` (named `hm`)
  - `PT4.Slk.Param m v F` (named `hF`)

**Lean theorem** `UniquePolytopes.UsualForms.slack_infinitely_many` (file `UniquePolytopes/UsualForms.lean`):

```lean
theorem UniquePolytopes.UsualForms.slack_infinitely_many (m : ℕ) (hm : 2 ≤ m) :
  UniquePolytopes.Challenge.InfinitelyManyTypes fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦
    UniquePolytopes.Challenge.ProjectivelyUnique v ∧
      (∀ (i : ι) (k : Fin 4), ∃ (q : ℚ), v i k = ↑q) ∧
        (∃ (h : MvPolynomial (PT4.Slk.Pr v) ℂ),
            h ^ m ∈ PT4.Slk.slackIdeal ℂ v ∧ h ^ (m - 1) ∉ PT4.Slk.slackIdeal ℂ v) ∧
          ¬(PT4.Slk.slackIdeal ℂ v).IsRadical
```

```text
'UniquePolytopes.UsualForms.slack_infinitely_many' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 ≤ m` (named `hm`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PT4.Slk.Pr`](VERIFY-DEFINITIONS.md#def-pt4-slk-pr), [`PT4.Slk.slackIdeal`](VERIFY-DEFINITIONS.md#def-pt4-slk-slackideal), [`PT4.LocSch.Loc`](VERIFY-DEFINITIONS.md#def-pt4-locsch-loc), [`PT4.Slk.Param`](VERIFY-DEFINITIONS.md#def-pt4-slk-param), [`UniquePolytopes.Challenge.InfinitelyManyTypes`](VERIFY.md#def-uniquepolytopes-challenge-infinitelymanytypes), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Statement reader: STRONGER for the three theorems. The polynomial `h` has real coefficients, and the conclusion holds over ℝ and over each field that contains ℝ.
- `slackIdeal K v` is the set of the polynomials whose product with some monomial is in the ideal of the 6-minors of the symbolic slack matrix (for `d = 4`).
- "Infinitely many types" is "for each `N` more than `N` vertices" in `slack_nilpotent` and `slack_not_radical`. `slack_infinitely_many` has it as printed, over $\mathbb C$ and for each $m\ge2$. A separate reader compared this last theorem with the print: SAME as the statement in Section 1, and STRONGER than the last sentence of the proposition.
- `Challenge.lean` has this proposition too, with definitions from Mathlib only: `Proposition_12_25`, proved as `proposition_12_25` in `Solution.lean`. `VERIFY.md` has the entry.

### 11.9, proposition

**Informal statement** (printed text):

> There is a constant $C$ with the following property. Let a system consist of $B$ unknowns and conditions in all, where each condition has one of the forms
> \[
> x_a+x_b=x_c,\qquad x_ax_b=x_c,\qquad x_a=1,\qquad x_a>0,
> \]
> and let it have exactly one real solution $x$. Then there is a projectively unique $4$-polytope, not a pyramid, with at most $C(B+1)$ vertices and with the least field of realization $\mathbb Q(x)$, the field that the coordinates of $x$ generate.

**Status:** proved.

**Lean theorem** `PT4.Ger.one_solution_printed` (file `UniquePolytopes/Remarks/OneSolution.lean`):

```lean
theorem PT4.Ger.one_solution_printed :
  ∃ (c : ℕ),
    ∀ (P : PT4.Sz.Prog),
      ∀ x ∈ P.Sol,
        (∀ y ∈ P.Sol, y = x) →
          ∃ (V : Type) (x_1 : Fintype V) (v : V → Fin 4 → ℝ),
            Fintype.card V ≤ c * (P.size + 1) ∧
              PU6.IsPolytope v ∧
                PU6.ProjectivelyUnique v ∧
                  ¬PT4FlagP.IsPyramid v ∧
                    ∀ (L : Subfield ℝ),
                      (∃ (κ : Type) (x : Fintype κ) (w : κ → Fin 4 → ℝ) (σ : V ≃ κ),
                          PU6.IsPolytope w ∧ PU6.IsCombIso v w σ ∧ ∀ (i : κ) (l : Fin 4), w i l ∈ L) ↔
                        Subfield.closure (Set.range x) ≤ L
```

```text
'PT4.Ger.one_solution_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `PT4.OneSol.printed_length` (file `Library/LinearSize/PrintedLength.lean`):

```lean
theorem PT4.OneSol.printed_length (P : PT4.Sz.Prog) (x : Fin P.n → ℝ) (hx : x ∈ P.Sol) (h1 : ∀ y ∈ P.Sol, y = x) :
  ∃ (N1 : ℕ) (M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell) (C : Finset PT4.Arith.Ell) (p :
    PT4.PapLay.Name (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) C → Fin 4 → ℝ),
    N1 ≤ 2723 ∧
      M1 ≤ 10 ^ 8 * (P.size + 1) ∧
        PT4.PapLay.System N1 M1 Y C₁ ∧
          (∀ (w : PT4.Arith.Ell), w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) ∧
            PT4.PapLay.IsP (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row C p ∧
              Fintype.card (PT4.PapLay.Name (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) C) ≤ 6 * 10 ^ 8 * (P.size + 1) ∧
                PU6.IsPolytope p ∧
                  PU6.ProjectivelyUnique p ∧
                    ¬PT4FlagP.IsPyramid p ∧
                      ∀ (L : Subfield ℝ),
                        (∃ (κ : Type) (x : Fintype κ) (w : κ → Fin 4 → ℝ),
                            PU6.IsPolytope w ∧ PU6.CombEquiv p w ∧ ∀ (i : κ) (j : Fin 4), w i j ∈ L) ↔
                          Subfield.closure (Set.range x) ≤ L
```

```text
'PT4.OneSol.printed_length' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `x ∈ P.Sol` (named `hx`)
  - `∀ y ∈ P.Sol, y = x` (named `h1`)

**Lean theorem** `PT4.Ger.one_solution` (file `UniquePolytopes/Remarks/OneSolution.lean`):

```lean
theorem PT4.Ger.one_solution (P : PT4.Sz.Prog) (x : Fin P.n → ℝ) (hx : x ∈ P.Sol) (h1 : ∀ y ∈ P.Sol, y = x) :
  ∃ (V : Type) (x_1 : Fintype V) (v : V → Fin 4 → ℝ),
    Fintype.card V ≤ 53785 * P.size + 111373 ∧
      PU6.IsPolytope v ∧
        PU6.ProjectivelyUnique v ∧
          ¬PT4FlagP.IsPyramid v ∧
            ∀ (L : Subfield ℝ),
              (∃ (κ : Type) (x : Fintype κ) (w : κ → Fin 4 → ℝ) (σ : V ≃ κ),
                  PU6.IsPolytope w ∧ PU6.IsCombIso v w σ ∧ ∀ (i : κ) (l : Fin 4), w i l ∈ L) ↔
                Subfield.closure (Set.range x) ≤ L
```

```text
'PT4.Ger.one_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `x ∈ P.Sol` (named `hx`)
  - `∀ y ∈ P.Sol, y = x` (named `h1`)

**Definitions of the project:** [`PT4.Sz.Prog`](VERIFY-DEFINITIONS.md#def-pt4-sz-prog), [`PT4.Sz.Prog.Sol`](VERIFY-DEFINITIONS.md#def-pt4-sz-prog-sol), [`PT4.Sz.Prog.size`](VERIFY-DEFINITIONS.md#def-pt4-sz-prog-size), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PT4FlagP.IsPyramid`](VERIFY-DEFINITIONS.md#def-pt4flagp-ispyramid), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PU6.IsFace`](VERIFY-DEFINITIONS.md#def-pu6-isface), [`PU6.IsProjIso`](VERIFY-DEFINITIONS.md#def-pu6-isprojiso), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`PT4.PapLay.Name`](VERIFY-DEFINITIONS.md#def-pt4-paplay-name), [`PT4.Arith.mm`](VERIFY-DEFINITIONS.md#def-pt4-arith-mm), [`PU6.CombEquiv`](VERIFY-DEFINITIONS.md#def-pu6-combequiv), [`PT4.PapLay.System`](VERIFY-DEFINITIONS.md#def-pt4-paplay-system), [`PT4.Arith.col`](VERIFY-DEFINITIONS.md#def-pt4-arith-col), [`PT4.PapLay.IsP`](VERIFY-DEFINITIONS.md#def-pt4-paplay-isp), [`PT4.Arith.nn`](VERIFY-DEFINITIONS.md#def-pt4-arith-nn), [`PT4.Arith.Ell`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell), [`PT4.PapForm.C0`](VERIFY-DEFINITIONS.md#def-pt4-papform-c0), [`PT4.PapLay.row`](VERIFY-DEFINITIONS.md#def-pt4-paplay-row), [`PT4.PapLay.A4`](VERIFY-DEFINITIONS.md#def-pt4-paplay-a4), [`PT4.PapLay.IsCap`](VERIFY-DEFINITIONS.md#def-pt4-paplay-iscap), [`PT4.PapLay.Rigid`](VERIFY-DEFINITIONS.md#def-pt4-paplay-rigid), [`PT4.Arith.Ell.F`](VERIFY-DEFINITIONS.md#def-pt4-arith-ell-f), [`PT4.PapLay.ConvexPolygon`](VERIFY-DEFINITIONS.md#def-pt4-paplay-convexpolygon), [`PT4.PapLay.Fits`](VERIFY-DEFINITIONS.md#def-pt4-paplay-fits), [`PT4.Arith.aff`](VERIFY-DEFINITIONS.md#def-pt4-arith-aff), [`PT4.PapLay.ev`](VERIFY-DEFINITIONS.md#def-pt4-paplay-ev), [`PT4.Arith.colSet`](VERIFY-DEFINITIONS.md#def-pt4-arith-colset), [`PT4.PapLay.fun_`](VERIFY-DEFINITIONS.md#def-pt4-paplay-fun), [`PT4.PapLay.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4-paplay-isfacet), [`PT4.PapLay.Opn`](VERIFY-DEFINITIONS.md#def-pt4-paplay-opn), [`PT4.PapLay.vfun`](VERIFY-DEFINITIONS.md#def-pt4-paplay-vfun), [`PT4.PapForm.qx`](VERIFY-DEFINITIONS.md#def-pt4-papform-qx), [`PT4.Arith.eD`](VERIFY-DEFINITIONS.md#def-pt4-arith-ed), [`PT4.PapForm.pj`](VERIFY-DEFINITIONS.md#def-pt4-papform-pj), [`PT4.Arith.eX`](VERIFY-DEFINITIONS.md#def-pt4-arith-ex), [`PT4.Arith.eX'`](VERIFY-DEFINITIONS.md#def-pt4-arith-ex), [`PT4.Arith.eD'`](VERIFY-DEFINITIONS.md#def-pt4-arith-ed), [`PT4.PapForm.Dcol`](VERIFY-DEFINITIONS.md#def-pt4-papform-dcol), [`PT4.Arith.eC`](VERIFY-DEFINITIONS.md#def-pt4-arith-ec).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `one_solution_printed` is the printed statement with the printed proof. No separate reader compared this statement with the print.
- `printed_length` says more about its polytope: it is $P(\mathcal C)$ for the printed set $\mathcal C_0$ and an arithmetic system with $N_1\le2723$ and $M_1\le10^8(B+1)$. The constant is $6\cdot10^8$; the paper gives no number. In Lean a name that is used several times is formed again each time, so the constant is larger than necessary.
- `one_solution` is a second theorem with another polytope and a better constant: at most $53785B+111373$ vertices. Statement reader for this theorem: STRONGER.
- `P.size` counts the unknowns and the conditions of the system `P`, and `P.Sol` is the set of its real solutions.

### 12.26, proposition

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `UniquePolytopes.Germ.locIso_cubs` (file `UniquePolytopes/Remarks/AllNodes.lean`):

```lean
theorem UniquePolytopes.Germ.locIso_cubs {a b : ℕ} {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P)
  {α : PT4.GConv.Fac P → Fin 5 → ℝ} {B : Fin 5 → PL.U3.NmP a b} {T : SimpleGraph (PL.U3.NmP a b ⊕ PT4.GConv.Fac P)}
  (N : PT4.Ger.Norm P α B T) :
  PT4.Ger.LocIso (PT4.Ger.nsys P α B T) (PT4.Ger.npt P α) (UniquePolytopes.Germ.cubs a b)
    fun (x : (Fin a × Fin b) × Fin 2) ↦ 0
```

```text
'UniquePolytopes.Germ.locIso_cubs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)
  - `PT4.Ger.Norm P α B T` (named `N`)

**Lean theorem** `UniquePolytopes.Germ.germ_nodes` (file `UniquePolytopes/Remarks/AllNodes.lean`):

```lean
theorem UniquePolytopes.Germ.germ_nodes {a b : ℕ} {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P)
  {α : PT4.GConv.Fac P → Fin 5 → ℝ} {B : Fin 5 → PL.U3.NmP a b} {T : SimpleGraph (PL.U3.NmP a b ⊕ PT4.GConv.Fac P)}
  (N : PT4.Ger.Norm P α B T) [Fintype (PT4.Ger.Vr P)] :
  ∃ (Λ : (PT4.Ger.Vr P → ℂ) → Fin a × Fin b → ℂ × ℂ) (Ψ : (Fin a × Fin b → ℂ × ℂ) → PT4.Ger.Vr P → ℂ),
    (AnalyticAt ℂ Λ fun (s : PT4.Ger.Vr P) ↦ ↑(PT4.Ger.npt P α s)) ∧
      AnalyticAt ℂ Ψ 0 ∧
        (Λ fun (s : PT4.Ger.Vr P) ↦ ↑(PT4.Ger.npt P α s)) = 0 ∧
          (Ψ 0 = fun (s : PT4.Ger.Vr P) ↦ ↑(PT4.Ger.npt P α s)) ∧
            (∀ᶠ (x : PT4.Ger.Vr P → ℂ) in nhds fun (s : PT4.Ger.Vr P) ↦ ↑(PT4.Ger.npt P α s),
                (∀ (k : PT4.Ger.Eq P T), (MvPolynomial.aeval x) (PT4.Ger.nsys P α B T k) = 0) →
                  (∀ (c : Fin a × Fin b), UniquePolytopes.Strength.cubic (Λ x c).1 (Λ x c).2 = 0) ∧ Ψ (Λ x) = x) ∧
              ∀ᶠ (t : Fin a × Fin b → ℂ × ℂ) in nhds 0,
                (∀ (c : Fin a × Fin b), UniquePolytopes.Strength.cubic (t c).1 (t c).2 = 0) →
                  (∀ (k : PT4.Ger.Eq P T), (MvPolynomial.aeval (Ψ t)) (PT4.Ger.nsys P α B T k) = 0) ∧ Λ (Ψ t) = t
```

```text
'UniquePolytopes.Germ.germ_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)
  - `PT4.Ger.Norm P α B T` (named `N`)

**Lean theorem** `UniquePolytopes.Germ.dim_nsys` (file `UniquePolytopes/Remarks/AllNodes.lean`):

```lean
theorem UniquePolytopes.Germ.dim_nsys {a b : ℕ} {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P)
  {α : PT4.GConv.Fac P → Fin 5 → ℝ} {B : Fin 5 → PL.U3.NmP a b} {T : SimpleGraph (PL.U3.NmP a b ⊕ PT4.GConv.Fac P)}
  (N : PT4.Ger.Norm P α B T) :
  (PL.F2.LocDim (Ideal.span (Set.range fun (k : PT4.Ger.Eq P T) ↦ UniquePolytopes.Germ.mp (PT4.Ger.nsys P α B T k)))
      fun (s : PT4.Ger.Vr P) ↦ ↑(PT4.Ger.npt P α s)) =
    ↑(a * b)
```

```text
'UniquePolytopes.Germ.dim_nsys' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)
  - `PT4.Ger.Norm P α B T` (named `N`)

**Lean theorem** `UniquePolytopes.Germ.lin_nsys` (file `UniquePolytopes/Remarks/AllNodes.lean`):

```lean
theorem UniquePolytopes.Germ.lin_nsys {a b : ℕ} (K : Type) [Field K] [Algebra ℝ K] {P : PL.U3.NmP a b → Fin 4 → ℝ}
  (hP : PL.U3.IsPab a b P) {α : PT4.GConv.Fac P → Fin 5 → ℝ} {B : Fin 5 → PL.U3.NmP a b}
  {T : SimpleGraph (PL.U3.NmP a b ⊕ PT4.GConv.Fac P)} (N : PT4.Ger.Norm P α B T) [Fintype (PT4.Ger.Vr P)] :
  Module.finrank K ↥(UniquePolytopes.Germ.lin K (PT4.Ger.nsys P α B T) (PT4.Ger.npt P α)) = 2 * (a * b)
```

```text
'UniquePolytopes.Germ.lin_nsys' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)
  - `PT4.Ger.Norm P α B T` (named `N`)

**Lean theorem** `UniquePolytopes.Germ.flexes_exact` (file `UniquePolytopes/Remarks/AllNodes.lean`):

```lean
theorem UniquePolytopes.Germ.flexes_exact (a b : ℕ) {P : PL.U3.NmP a b → Fin 4 → ℝ} (hP : PL.U3.IsPab a b P)
  {β : UniquePolytopes.Challenge.Facet P → ℝ} {α : UniquePolytopes.Challenge.Facet P → Fin 4 → ℝ}
  (hf : UniquePolytopes.Challenge.AreFacetForms P β α) :
  Module.finrank ℝ
      (↥(UniquePolytopes.Strength.flexes P β α) ⧸
        Submodule.comap (UniquePolytopes.Strength.flexes P β α).subtype
          (UniquePolytopes.Strength.trivialFlexes P β α)) =
    2 * (a * b)
```

```text
'UniquePolytopes.Germ.flexes_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.U3.IsPab a b P` (named `hP`)
  - `UniquePolytopes.Challenge.AreFacetForms P β α` (named `hf`)

**Definitions of the project:** [`PL.U3.NmP`](VERIFY-DEFINITIONS.md#def-pl-u3-nmp), [`PL.U3.IsPab`](VERIFY-DEFINITIONS.md#def-pl-u3-ispab), [`PT4.GConv.Fac`](VERIFY-DEFINITIONS.md#def-pt4-gconv-fac), [`PT4.Ger.Norm`](VERIFY-DEFINITIONS.md#def-pt4-ger-norm), [`PT4.Ger.LocIso`](VERIFY-DEFINITIONS.md#def-pt4-ger-lociso), [`PT4.Ger.Vr`](VERIFY-DEFINITIONS.md#def-pt4-ger-vr), [`PT4.Ger.Eq`](VERIFY-DEFINITIONS.md#def-pt4-ger-eq), [`PT4.Ger.nsys`](VERIFY-DEFINITIONS.md#def-pt4-ger-nsys), [`PT4.Ger.npt`](VERIFY-DEFINITIONS.md#def-pt4-ger-npt), [`UniquePolytopes.Germ.cubs`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-germ-cubs), [`UniquePolytopes.Strength.cubic`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-strength-cubic), [`PL.F2.LocDim`](VERIFY-DEFINITIONS.md#def-pl-f2-locdim), [`UniquePolytopes.Germ.mp`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-germ-mp), [`UniquePolytopes.Germ.lin`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-germ-lin), [`UniquePolytopes.Challenge.Facet`](VERIFY.md#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.AreFacetForms`](VERIFY.md#def-uniquepolytopes-challenge-arefacetforms), [`UniquePolytopes.Strength.flexes`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-strength-flexes), [`UniquePolytopes.Strength.trivialFlexes`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-strength-trivialflexes).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- (a) Statement reader: `locIso_cubs` SAME for the first sentence, `germ_nodes` SAME for the two other sentences. `LocIso` is the printed relation "locally isomorphic", for each commutative ℝ-algebra. In `germ_nodes` the maps `Λ` and `Ψ` are analytic at `p` and at 0, and "near" is "for all points of a neighbourhood". `Strength.cubic` is the left side of (12.5).
- (a) That each plane curve has a node at 0 is not a separate statement: it is read from the quadratic part $28\xi^2-36\xi\zeta+135\zeta^2$, which has a discriminant that is not 0.
- (b) Statement reader: `dim_nsys` SAME. The dimension is the Krull dimension of the local ring at `p` of the complex solutions.
- (c) Statement reader: `lin_nsys` SAME, for each field that contains ℝ. `flexes_exact` SAME.
- `exists_norm_pab` says that a polytope P(a,b) exists, and that for each P(a,b) and each choice of the forms there are five vertices and a tree. Statement reader: SAME, compared with the text on the choice.
- In all these theorems `a = 0` and `b = 0` are allowed. `IsPab a b P` says that `P` is the polytope P(a,b), as in Proposition 12.6.
- Parts (d) and (e) of Proposition 12.8 and part (c) of Proposition 12.10 give the lower bounds. The theorems here show that near `p` there are no other solutions and that the bounds $ab$ and $2ab$ are exact.

### text on the choice of the five vertices and of the tree for P(a,b)

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `UniquePolytopes.Germ.exists_norm_pab` (file `UniquePolytopes/Remarks/AllNodes.lean`):

```lean
theorem UniquePolytopes.Germ.exists_norm_pab (a b : ℕ) :
  (∃ (P : PL.U3.NmP a b → Fin 4 → ℝ), PL.U3.IsPab a b P) ∧
    ∀ (P : PL.U3.NmP a b → Fin 4 → ℝ),
      PL.U3.IsPab a b P →
        ∀ (α : PT4.GConv.Fac P → Fin 5 → ℝ),
          PT4.Ger.Supp P α →
            ∃ (B : Fin (4 + 1) → PL.U3.NmP a b) (T : SimpleGraph (PL.U3.NmP a b ⊕ PT4.GConv.Fac P)),
              PT4.Ger.Norm P α B T
```

```text
'UniquePolytopes.Germ.exists_norm_pab' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PL.U3.NmP`](VERIFY-DEFINITIONS.md#def-pl-u3-nmp), [`PL.U3.IsPab`](VERIFY-DEFINITIONS.md#def-pl-u3-ispab), [`PT4.GConv.Fac`](VERIFY-DEFINITIONS.md#def-pt4-gconv-fac), [`PT4.Ger.Supp`](VERIFY-DEFINITIONS.md#def-pt4-ger-supp), [`PT4.Ger.Norm`](VERIFY-DEFINITIONS.md#def-pt4-ger-norm).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- (a) Statement reader: `locIso_cubs` SAME for the first sentence, `germ_nodes` SAME for the two other sentences. `LocIso` is the printed relation "locally isomorphic", for each commutative ℝ-algebra. In `germ_nodes` the maps `Λ` and `Ψ` are analytic at `p` and at 0, and "near" is "for all points of a neighbourhood". `Strength.cubic` is the left side of (12.5).
- (a) That each plane curve has a node at 0 is not a separate statement: it is read from the quadratic part $28\xi^2-36\xi\zeta+135\zeta^2$, which has a discriminant that is not 0.
- (b) Statement reader: `dim_nsys` SAME. The dimension is the Krull dimension of the local ring at `p` of the complex solutions.
- (c) Statement reader: `lin_nsys` SAME, for each field that contains ℝ. `flexes_exact` SAME.
- `exists_norm_pab` says that a polytope P(a,b) exists, and that for each P(a,b) and each choice of the forms there are five vertices and a tree. Statement reader: SAME, compared with the text on the choice.
- In all these theorems `a = 0` and `b = 0` are allowed. `IsPab a b P` says that `P` is the polytope P(a,b), as in Proposition 12.6.
- Parts (d) and (e) of Proposition 12.8 and part (c) of Proposition 12.10 give the lower bounds. The theorems here show that near `p` there are no other solutions and that the bounds $ab$ and $2ab$ are exact.

### 12.27, proposition

**Informal statement** (printed text):

> Let $d\ge2$, and let $P$ be a projectively unique $d$-polytope.
>
> (a) The inequality $f_0+d\,f_{d-1}\le f_{0,d-1}+d+1$ holds if and only if $f_0\ne d+2$ or $P$ is a pyramid.
>
> (b) The inequality $d\,f_0+f_{d-1}\le f_{0,d-1}+d+1$ holds if and only if $f_{d-1}\ne d+2$ or $P$ is a pyramid.
>
> (c) Let $d=4$. If $f_0\ge7$, then $\operatorname{NG}(P)\le3f_0+5$. If $f_3\ge7$, then $\operatorname{NG}(P)\le3f_3+5$.

**Status:** proved.

**Lean theorem** `PT4.LinB.T1` (file `UniquePolytopes/Remarks/LinearFlagBound.lean`):

```lean
theorem PT4.LinB.T1 {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : PU6.IsPolytope v) (hU : PU6.ProjectivelyUnique v)
  (h7 : 7 ≤ Fintype.card ι) :
  Fintype.card ι + 4 * {Z : Set ι | PT4Fin.IsFacet v Z}.ncard ≤
    {p : Set ι × ι | PT4Fin.IsFacet v p.1 ∧ p.2 ∈ p.1}.ncard + 5
```

```text
'PT4.LinB.T1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hU`)
  - `7 ≤ Fintype.card ι` (named `h7`)

**Lean theorem** `PT4.LinB.T2` (file `UniquePolytopes/Remarks/LinearFlagBound.lean`):

```lean
theorem PT4.LinB.T2 {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : PU6.IsPolytope v) (hU : PU6.ProjectivelyUnique v)
  (h7 : 7 ≤ {Z : Set ι | PT4Fin.IsFacet v Z}.ncard) :
  4 * Fintype.card ι + {Z : Set ι | PT4Fin.IsFacet v Z}.ncard ≤
    {p : Set ι × ι | PT4Fin.IsFacet v p.1 ∧ p.2 ∈ p.1}.ncard + 5
```

```text
'PT4.LinB.T2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hU`)
  - `7 ≤ {Z : Set ι | PT4Fin.IsFacet v Z}.ncard` (named `h7`)

**Lean theorem** `PT4.LinB.vertices_iff` (file `UniquePolytopes/Remarks/LinearFlagBound.lean`):

```lean
theorem PT4.LinB.vertices_iff {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : PU6.IsPolytope v)
  (hU : PU6.ProjectivelyUnique v) (hd : 2 ≤ d) :
  Fintype.card ι + d * Nat.card (PT4Fin.Fct v) ≤ Nat.card { p : PT4Fin.Fct v × ι // p.2 ∈ ↑p.1 } + (d + 1) ↔
    Fintype.card ι ≠ d + 2 ∨ PT4FlagP.IsPyramid v
```

```text
'PT4.LinB.vertices_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hU`)
  - `2 ≤ d` (named `hd`)

**Lean theorem** `PT4.LinB.facets_iff` (file `UniquePolytopes/Remarks/LinearFlagBound.lean`):

```lean
theorem PT4.LinB.facets_iff {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : PU6.IsPolytope v)
  (hU : PU6.ProjectivelyUnique v) (hd : 2 ≤ d) :
  d * Fintype.card ι + Nat.card (PT4Fin.Fct v) ≤ Nat.card { p : PT4Fin.Fct v × ι // p.2 ∈ ↑p.1 } + (d + 1) ↔
    Nat.card (PT4Fin.Fct v) ≠ d + 2 ∨ PT4FlagP.IsPyramid v
```

```text
'PT4.LinB.facets_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hU`)
  - `2 ≤ d` (named `hd`)

**Lean theorem** `UniquePolytopes.PrintedForms.natural_guess` (file `UniquePolytopes/Remarks/PrintedLocalStructure.lean`):

```lean
theorem UniquePolytopes.PrintedForms.natural_guess {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ)
  (hv : UniquePolytopes.Challenge.IsPolytope v) (hU : UniquePolytopes.Challenge.ProjectivelyUnique v) :
  (7 ≤ UniquePolytopes.Challenge.f0 v →
      UniquePolytopes.PrintedForms.NG v ≤ 3 * ↑(UniquePolytopes.Challenge.f0 v) + 5) ∧
    (7 ≤ UniquePolytopes.Challenge.f3 v →
      UniquePolytopes.PrintedForms.NG v ≤ 3 * ↑(UniquePolytopes.Challenge.f3 v) + 5)
```

```text
'UniquePolytopes.PrintedForms.natural_guess' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `UniquePolytopes.Challenge.IsPolytope v` (named `hv`)
  - `UniquePolytopes.Challenge.ProjectivelyUnique v` (named `hU`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`PT4Fin.Fct`](VERIFY-DEFINITIONS.md#def-pt4fin-fct), [`PU6.IsFace`](VERIFY-DEFINITIONS.md#def-pu6-isface), [`PT4Fin.Eh`](VERIFY-DEFINITIONS.md#def-pt4fin-eh), [`PT4Fin.hom`](VERIFY-DEFINITIONS.md#def-pt4fin-hom), [`PT4FlagP.IsPyramid`](VERIFY-DEFINITIONS.md#def-pt4flagp-ispyramid), [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.f3`](VERIFY.md#def-uniquepolytopes-challenge-f3), [`UniquePolytopes.Challenge.f0`](VERIFY.md#def-uniquepolytopes-challenge-f0), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.PrintedForms.NG`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-printedforms-ng), [`UniquePolytopes.Challenge.Facet`](VERIFY.md#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.IsFace`](VERIFY.md#def-uniquepolytopes-challenge-isface), [`UniquePolytopes.Challenge.IsCombIso`](VERIFY.md#def-uniquepolytopes-challenge-iscombiso), [`UniquePolytopes.Challenge.IsProjIso`](VERIFY.md#def-uniquepolytopes-challenge-isprojiso), [`UniquePolytopes.Challenge.f03`](VERIFY.md#def-uniquepolytopes-challenge-f03).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Part (a) is `vertices_iff` and part (b) is `facets_iff`. Part (c) is `T1` and `T2`: `T1` is $f_0+4f_3\le f_{03}+5$. Add $3f_0$ to the two sides to get the printed form, with $\operatorname{NG}(P)=4(f_0+f_3)-f_{03}$. `natural_guess` (file `Remarks/PrintedLocalStructure.lean`) is part (c) as printed, for the flag numbers of `Challenge.lean`; the number `NG v` is an integer. A separate AI reader compared `natural_guess` with the print, without the proof: FAITHFUL, with the scope that the polytope is projectively unique, as in the first sentence of the proposition.
- `T2` is the same for at least 7 facets, with vertices and facets exchanged: $4f_0+f_3\le f_{03}+5$.
- `vertices_iff` and `facets_iff` are for each dimension $d\ge2$: $f_0+d\,f_{d-1}\le f_{0,d-1}+d+1$ holds if and only if the polytope does not have exactly $d+2$ vertices or is a pyramid, and the same with vertices and facets exchanged.
- Statement reader: `T1`, `T2`, `vertices_iff`, `facets_iff` SAME, for the inequalities in words. Second reading: `vertices_exception` and `facets_exception` STRONGER than the "only if" parts of (a) and (b): they do not assume projective uniqueness, and they give the exact equality with $d+2$. `simplicial`, `simple` and `T3_simplicial` have no printed statement; they follow from (a) and (b).
- The proof of (b) in Lean does not use the polar polytope; the printed proof does.
- `ProjectivelyUnique` is the labelled form for every realization. `Fct v` is the type of the facets as faces of dimension $d-1$, and `IsFacet` is "maximal proper face"; for a polytope the two are the same.
- It is not claimed that the constant 5 is attained by a projectively unique 4-polytope with at least 7 vertices.

### the exceptions to the linear bound, and polytopes with all facets simplices or all vertices simple

**Informal statement** (printed text):

> Let $d\ge2$, and let $P$ be a projectively unique $d$-polytope.
>
> (a) The inequality $f_0+d\,f_{d-1}\le f_{0,d-1}+d+1$ holds if and only if $f_0\ne d+2$ or $P$ is a pyramid.
>
> (b) The inequality $d\,f_0+f_{d-1}\le f_{0,d-1}+d+1$ holds if and only if $f_{d-1}\ne d+2$ or $P$ is a pyramid.
>
> (c) Let $d=4$. If $f_0\ge7$, then $\operatorname{NG}(P)\le3f_0+5$. If $f_3\ge7$, then $\operatorname{NG}(P)\le3f_3+5$.

**Status:** proved.

**Lean theorem** `PT4.LinB.vertices_exception` (file `UniquePolytopes/Remarks/LinearFlagBound.lean`):

```lean
theorem PT4.LinB.vertices_exception {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hc : Fintype.card ι = d + 2)
  (hv : PU6.IsPolytope v) (hp : ¬PT4FlagP.IsPyramid v) :
  Fintype.card ι + d * Nat.card (PT4Fin.Fct v) = Nat.card { p : PT4Fin.Fct v × ι // p.2 ∈ ↑p.1 } + (d + 2)
```

```text
'PT4.LinB.vertices_exception' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Fintype.card ι = d + 2` (named `hc`)
  - `PU6.IsPolytope v` (named `hv`)
  - `¬PT4FlagP.IsPyramid v` (named `hp`)

**Lean theorem** `PT4.LinB.facets_exception` (file `UniquePolytopes/Remarks/LinearFlagBound.lean`):

```lean
theorem PT4.LinB.facets_exception {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hc : Nat.card (PT4Fin.Fct v) = d + 2)
  (hv : PU6.IsPolytope v) (hp : ¬PT4FlagP.IsPyramid v) :
  d * Fintype.card ι + Nat.card (PT4Fin.Fct v) = Nat.card { p : PT4Fin.Fct v × ι // p.2 ∈ ↑p.1 } + (d + 2)
```

```text
'PT4.LinB.facets_exception' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Nat.card (PT4Fin.Fct v) = d + 2` (named `hc`)
  - `PU6.IsPolytope v` (named `hv`)
  - `¬PT4FlagP.IsPyramid v` (named `hp`)

**Lean theorem** `PT4.LinB.simplicial` (file `UniquePolytopes/Remarks/LinearFlagBound.lean`):

```lean
theorem PT4.LinB.simplicial {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : PU6.IsPolytope v)
  (hU : PU6.ProjectivelyUnique v) (hd : 2 ≤ d) (hs : ∀ (F : PT4Fin.Fct v), (↑F).ncard = d) : Fintype.card ι ≤ d + 2
```

```text
'PT4.LinB.simplicial' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hU`)
  - `2 ≤ d` (named `hd`)
  - `∀ (F : PT4Fin.Fct v), (↑F).ncard = d` (named `hs`)

**Lean theorem** `PT4.LinB.simple` (file `UniquePolytopes/Remarks/LinearFlagBound.lean`):

```lean
theorem PT4.LinB.simple {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : PU6.IsPolytope v)
  (hU : PU6.ProjectivelyUnique v) (hd : 2 ≤ d) (hs : ∀ (i : ι), {F : PT4Fin.Fct v | i ∈ ↑F}.ncard = d) :
  Nat.card (PT4Fin.Fct v) ≤ d + 2
```

```text
'PT4.LinB.simple' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hU`)
  - `2 ≤ d` (named `hd`)
  - `∀ (i : ι), {F : PT4Fin.Fct v | i ∈ ↑F}.ncard = d` (named `hs`)

**Lean theorem** `PT4.LinB.T3_simplicial` (file `UniquePolytopes/Remarks/LinearFlagBound.lean`):

```lean
theorem PT4.LinB.T3_simplicial {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : PU6.IsPolytope v)
  (hU : PU6.ProjectivelyUnique v) (hs : ∀ (Z : Set ι), PT4Fin.IsFacet v Z → Z.ncard = 4) : Fintype.card ι ≤ 6
```

```text
'PT4.LinB.T3_simplicial' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hU`)
  - `∀ (Z : Set ι), PT4Fin.IsFacet v Z → Z.ncard = 4` (named `hs`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4FlagP.IsPyramid`](VERIFY-DEFINITIONS.md#def-pt4flagp-ispyramid), [`PT4Fin.Fct`](VERIFY-DEFINITIONS.md#def-pt4fin-fct), [`PU6.IsFace`](VERIFY-DEFINITIONS.md#def-pu6-isface), [`PT4Fin.Eh`](VERIFY-DEFINITIONS.md#def-pt4fin-eh), [`PT4Fin.hom`](VERIFY-DEFINITIONS.md#def-pt4fin-hom), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Part (a) is `vertices_iff` and part (b) is `facets_iff`. Part (c) is `T1` and `T2`: `T1` is $f_0+4f_3\le f_{03}+5$. Add $3f_0$ to the two sides to get the printed form, with $\operatorname{NG}(P)=4(f_0+f_3)-f_{03}$. `natural_guess` (file `Remarks/PrintedLocalStructure.lean`) is part (c) as printed, for the flag numbers of `Challenge.lean`; the number `NG v` is an integer. A separate AI reader compared `natural_guess` with the print, without the proof: FAITHFUL, with the scope that the polytope is projectively unique, as in the first sentence of the proposition.
- `T2` is the same for at least 7 facets, with vertices and facets exchanged: $4f_0+f_3\le f_{03}+5$.
- `vertices_iff` and `facets_iff` are for each dimension $d\ge2$: $f_0+d\,f_{d-1}\le f_{0,d-1}+d+1$ holds if and only if the polytope does not have exactly $d+2$ vertices or is a pyramid, and the same with vertices and facets exchanged.
- Statement reader: `T1`, `T2`, `vertices_iff`, `facets_iff` SAME, for the inequalities in words. Second reading: `vertices_exception` and `facets_exception` STRONGER than the "only if" parts of (a) and (b): they do not assume projective uniqueness, and they give the exact equality with $d+2$. `simplicial`, `simple` and `T3_simplicial` have no printed statement; they follow from (a) and (b).
- The proof of (b) in Lean does not use the polar polytope; the printed proof does.
- `ProjectivelyUnique` is the labelled form for every realization. `Fct v` is the type of the facets as faces of dimension $d-1$, and `IsFacet` is "maximal proper face"; for a polytope the two are the same.
- It is not claimed that the constant 5 is attained by a projectively unique 4-polytope with at least 7 vertices.

### question (1) of Section 13: 19 vertices, 20 vertices and each larger number; the paper prints no proof

**Informal statement** (printed text):

> For which $N$ with $10\le N\le18$ is there a projectively unique $4$-polytope with $N$ vertices? The types in the list of Shephard have at most nine vertices [Adiprasito and Ziegler, Table A.1], and there is an example for each $N\ge19$ by Remark 1.3 (a), which is proved in [CU, Theorem 1.2]. These examples need not be rational. For which $N$ with $10\le N\le104$ is there a projectively unique $4$-polytope with $N$ vertices that all have rational coordinates?

**Status:** proved.

**Lean theorem** `UniquePolytopes.VertexNumbers.nineteen` (file `UniquePolytopes/VertexNumbers.lean`):

```lean
theorem UniquePolytopes.VertexNumbers.nineteen :
  ∃ (v : Fin 19 → Fin 4 → ℝ), UniquePolytopes.Challenge.IsPolytope v ∧ UniquePolytopes.Challenge.ProjectivelyUnique v
```

```text
'UniquePolytopes.VertexNumbers.nineteen' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.VertexNumbers.nineteen_facets` (file `UniquePolytopes/VertexNumbers.lean`):

```lean
theorem UniquePolytopes.VertexNumbers.nineteen_facets :
  ∃ (v : Fin 19 → Fin 4 → ℝ),
    UniquePolytopes.Challenge.IsPolytope v ∧
      UniquePolytopes.Challenge.ProjectivelyUnique v ∧
        ∀ (Z : Set (Fin 19)),
          UniquePolytopes.Challenge.IsFace v Z ∧ Module.finrank ℝ ↥(vectorSpan ℝ (v '' Z)) = 3 ↔
            ∃ f < 26, ∀ (i : Fin 19), i ∈ Z ↔ ↑i ∈ PT4.R19.Tab19.getD f []
```

```text
'UniquePolytopes.VertexNumbers.nineteen_facets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.VertexNumbers.twenty` (file `UniquePolytopes/VertexNumbers.lean`):

```lean
theorem UniquePolytopes.VertexNumbers.twenty :
  ∃ (v : Fin 20 → Fin 4 → ℝ), UniquePolytopes.Challenge.IsPolytope v ∧ UniquePolytopes.Challenge.ProjectivelyUnique v
```

```text
'UniquePolytopes.VertexNumbers.twenty' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.VertexNumbers.every_number` (file `UniquePolytopes/VertexNumbers.lean`):

```lean
theorem UniquePolytopes.VertexNumbers.every_number (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : d + 15 ≤ N) :
  ∃ (v : Fin N → Fin d → ℝ), UniquePolytopes.Challenge.IsPolytope v ∧ UniquePolytopes.Challenge.ProjectivelyUnique v
```

```text
'UniquePolytopes.VertexNumbers.every_number' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `d + 15 ≤ N` (named `hN`)

**Definitions of the project:** [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.IsCombIso`](VERIFY.md#def-uniquepolytopes-challenge-iscombiso), [`UniquePolytopes.Challenge.IsProjIso`](VERIFY.md#def-uniquepolytopes-challenge-isprojiso), [`UniquePolytopes.Challenge.IsFace`](VERIFY.md#def-uniquepolytopes-challenge-isface), [`PT4.R19.Tab19`](VERIFY-DEFINITIONS.md#def-pt4-r19-tab19).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- **The paper prints no proof of this.** The proofs in words are in the comments of the Lean files. The numbers of formulas and the names of sections in the lines "SOURCE" of `Library/Nineteen/` and `Library/Twenty/` are those of longer proofs in words that this repository does not have.
- Two separate AI readers, one for 19 and one for 20 vertices, read the library theorems (`PT4.R19.r19`, `PT4.R19.projectively_unique_19`, `PT4.R19.projectively_unique_all_dim`, `PT4.R20.projectively_unique_20`, `PT4.R20.projectively_unique_all_dim`, `PT4.R20.every_vertex_number`, `PT4.R20.every_vertex_number_all_dim`) without the proofs. They found that each one says what its words say: there is such a polytope with 19 vertices and exactly the 26 listed facets; with 20 vertices; with each number $N\ge d+16$.
- `nineteen`, `nineteen_facets` and `twenty` are these theorems for the definitions of `Challenge.lean`. `every_number` joins the cases $N=d+15$ and $N\ge d+16$. A separate AI reader compared these four theorems and the definitions of `Challenge.lean` with question (1) and with the note on formal verification at the end of the paper, without the proofs: FAITHFUL for each of the four. `nineteen_facets` says more than the print, which gives no facets; the reader did not have the table `Tab19` and did not check it. `every_number` states the existence only, and not that the polytope is a pyramid. The reader saw an earlier text of question (1), which had the sentence on all $d\ge4$ and $N\ge d+15$; in the present text this is Remark 1.3 (a). This repository has no record of a separate reading of `every_number` beside the present text.
- The proof for 19 vertices uses large computations: a table of integers that the kernel of Lean checks. The table was found by a program that is not in this repository and that the proof does not trust.
- For rational coordinates, `UniquePolytopes.RationalVertexNumbers.rational_every_number_four` has each $N\ge105$. The last sentence of the print asks a question and has no Lean statement.
- Not stated: the numbers $N\le18$, the face numbers of the polytopes, and a list of the facets of the polytope with 20 vertices.
- The facts of the cited table (the types in the list of Shephard have at most nine vertices) have no Lean statement.

### text after Theorem 1.1: Theorem 1.1 of version 1 follows from the present one

**Informal statement:** Theorem 1.1 of the present version implies Theorem 1.1 of version 1 of the paper, each $N\ge384+(d-4)$. The entry of the theorem of version 1 is in Section 1 of [VERIFY.md](VERIFY.md).

**Status:** proved.

**Lean theorem** `UniquePolytopes.RationalVertexNumbers.first_version` (file `UniquePolytopes/RationalVertexNumbers.lean`):

```lean
theorem UniquePolytopes.RationalVertexNumbers.first_version : UniquePolytopes.Challenge.Theorem_1_1_version_1

def UniquePolytopes.Challenge.Theorem_1_1_version_1 : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    (∀ (N : ℕ),
        384 + (d - 4) ≤ N →
          ∃ (v : Fin N → Fin d → ℝ),
            UniquePolytopes.Challenge.IsPolytope v ∧ UniquePolytopes.Challenge.ProjectivelyUnique v) ∧
      UniquePolytopes.Challenge.InfinitelyManyTypes fun {ι : Type} (v : ι → Fin d → ℝ) ↦
        UniquePolytopes.Challenge.ProjectivelyUnique v
```

```text
'UniquePolytopes.RationalVertexNumbers.first_version' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.Challenge.Theorem_1_1_version_1`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-challenge-theorem-1-1-version-1), [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.InfinitelyManyTypes`](VERIFY.md#def-uniquepolytopes-challenge-infinitelymanytypes), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.CombEquiv`](VERIFY.md#def-uniquepolytopes-challenge-combequiv), [`UniquePolytopes.Challenge.IsCombIso`](VERIFY.md#def-uniquepolytopes-challenge-iscombiso), [`UniquePolytopes.Challenge.IsFace`](VERIFY.md#def-uniquepolytopes-challenge-isface), [`UniquePolytopes.Challenge.IsProjIso`](VERIFY.md#def-uniquepolytopes-challenge-isprojiso).

### 14.1, definition

**Informal statement** (printed text):

> Let $\mathcal K$ be a finite set of centres. Let $S(\mathcal K)$ be the set of all sites at which the functions $w_{a,b}$ with $(a,b)\in\mathcal K$ and $w_1,\dots,w_5$ are non-negative. The set $\mathcal K$ is admissible for $(m,n)$ if the following holds.
> (S1) Each integer from $3$ to $2m-3$ is the first coordinate of a centre in $\mathcal K$, and each integer from $3$ to $2n-3$ is the second coordinate of one.
> (S2) For each centre in $\mathcal K$, at least three corners of each of its two rectangles are in $S(\mathcal K)$.
> (S3) The twenty contacts in Table 14.1 are in $S(\mathcal K)$.

**Status:** definition.

**Lean definition** `UniquePolytopes.AsPrinted.Section14.Admissible` (file `UniquePolytopes/AsPrinted.lean`): its text is in [`UniquePolytopes.AsPrinted.Section14.Admissible`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-admissible).

```text
'UniquePolytopes.AsPrinted.Section14.Admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Lean definition** `RatPU.Adm` (file `Library/Rational/Defs.lean`): its text is in [`RatPU.Adm`](VERIFY-DEFINITIONS.md#def-ratpu-adm).

```text
'RatPU.Adm' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Definitions of the project:** [`UniquePolytopes.AsPrinted.Section14.Admissible`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-admissible), [`UniquePolytopes.AsPrinted.Section14.R`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-r-capital), [`UniquePolytopes.AsPrinted.Section14.ThreeCorners`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-threecorners), [`UniquePolytopes.AsPrinted.Section14.contacts`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-contacts), [`UniquePolytopes.AsPrinted.Section14.S`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-s), [`UniquePolytopes.AsPrinted.Section14.r`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-r), [`UniquePolytopes.AsPrinted.Section14.IsCentre`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-iscentre), [`UniquePolytopes.AsPrinted.Section14.w`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-w), [`UniquePolytopes.AsPrinted.Section14.ws`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-ws), [`UniquePolytopes.AsPrinted.Section14.Dl`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-dl), [`UniquePolytopes.AsPrinted.Section14.q`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-q), [`RatPU.Adm`](VERIFY-DEFINITIONS.md#def-ratpu-adm), [`RatPU.spec`](VERIFY-DEFINITIONS.md#def-ratpu-spec), [`RatPU.Z5`](VERIFY-DEFINITIONS.md#def-ratpu-z5), [`RatPU.site`](VERIFY-DEFINITIONS.md#def-ratpu-site), [`RatPU.rr`](VERIFY-DEFINITIONS.md#def-ratpu-rr), [`RatPU.Three`](VERIFY-DEFINITIONS.md#def-ratpu-three), [`RatPU.req`](VERIFY-DEFINITIONS.md#def-ratpu-req), [`RatPU.ord`](VERIFY-DEFINITIONS.md#def-ratpu-ord), [`RatPU.X1`](VERIFY-DEFINITIONS.md#def-ratpu-x1), [`RatPU.Zf`](VERIFY-DEFINITIONS.md#def-ratpu-zf), [`RatPU.Y1`](VERIFY-DEFINITIONS.md#def-ratpu-y1), [`RatPU.X2`](VERIFY-DEFINITIONS.md#def-ratpu-x2), [`RatPU.Y2`](VERIFY-DEFINITIONS.md#def-ratpu-y2), [`RatPU.mixed`](VERIFY-DEFINITIONS.md#def-ratpu-mixed), [`RatPU.dl`](VERIFY-DEFINITIONS.md#def-ratpu-dl).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `Adm m n O S` is for a set `O` of centres and a set `S` of sites. `nnO` and `nnS` say that all these functions are non-negative on `S`, so `S` is a subset of $S(\mathcal K)$ and can be smaller. `cen` says that `O` has only centres, `cenA` and `cenB` are (S1), `rect1` and `rect2` are (S2), and `sp` is (S3). `hm`, `hn` are $m,n\ge11$.
- `col` and `row` say that `S` meets each column and each row. The paper derives this from (S1) and (S2); in Lean it is a part of the definition.
- If `Adm m n O S` holds, then (S1), (S2) and (S3) hold for $S(\mathcal K)$, because $S\subseteq S(\mathcal K)$. This is `of_adm` in `AsPrinted.lean`.
- A site `(x, z)` is the vector `site (x, z)` $=(1,x,x^2,z,z^2)$, and a function $c_0+c_1x+c_2x^2+c_3z+c_4z^2$ is the vector of its five coefficients. `pts m n S` is the set $E(\mathcal K)$ (for `S` in place of $S(\mathcal K)$), and `sel m n O` is the set of the basic functions.
- `Section14.Admissible` in `AsPrinted.lean` is the printed definition, for the full set $S(\mathcal K)$ (`Section14.S`). `adm_of` and `of_adm` there show that it gives `Adm` for this set, and that `Adm` for any set of sites gives it. An AI system wrote this definition from the print. Separate AI readers of two model families compared `Section14.Admissible` with the print, without its name and without the proofs, among altered statements. Both said that it is the printed one. They did not read `Adm`.

### 14.2, lemma

**Informal statement** (printed text):

> Let $\mathcal K$ be admissible. The basic functions of $\mathcal K$ are extreme for $\mathcal K$, and no two of them are proportional.

**Status:** proved.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.count` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.count : UniquePolytopes.AsPrinted.Section14.Count

def UniquePolytopes.AsPrinted.Section14.Count : Prop :=
∀ (m n : ℤ) (K : Finset (ℤ × ℤ)),
  UniquePolytopes.AsPrinted.Section14.Admissible m n K →
    ↑(UniquePolytopes.AsPrinted.Section14.basic m n K).ncard = m + n + 10 + ↑K.card
```

```text
'UniquePolytopes.AsPrinted.Section14.count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.lemma_14_2` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.lemma_14_2 : UniquePolytopes.AsPrinted.Section14.Lemma_14_2

def UniquePolytopes.AsPrinted.Section14.Lemma_14_2 : Prop :=
∀ (m n : ℤ) (K : Finset (ℤ × ℤ)),
  UniquePolytopes.AsPrinted.Section14.Admissible m n K →
    (∀ F ∈ UniquePolytopes.AsPrinted.Section14.basic m n K, UniquePolytopes.AsPrinted.Section14.Extreme m n K F) ∧
      UniquePolytopes.AsPrinted.Section14.NoTwoProportional (UniquePolytopes.AsPrinted.Section14.basic m n K)
```

```text
'UniquePolytopes.AsPrinted.Section14.lemma_14_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `RatPU.B0_adm` (file `Library/Rational/BasicFunctions.lean`):

```lean
theorem RatPU.B0_adm (m n : ℤ) (O : Finset (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (h : RatPU.Adm m n O S) :
  ∃ (H : Finset RatPU.Z5),
    ↑H = RatPU.sel m n O ∧ RatPU.DualData (RatPU.pts m n S) (RatPU.sel m n O) H ∧ ↑H.card = m + n + 10 + ↑O.card
```

```text
'RatPU.B0_adm' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `RatPU.Adm m n O S` (named `h`)

**Definitions of the project:** [`UniquePolytopes.AsPrinted.Section14.Count`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-count), [`UniquePolytopes.AsPrinted.Section14.Admissible`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-admissible), [`UniquePolytopes.AsPrinted.Section14.basic`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-basic), [`UniquePolytopes.AsPrinted.Section14.Fn`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.R`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-r-capital), [`UniquePolytopes.AsPrinted.Section14.ThreeCorners`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-threecorners), [`UniquePolytopes.AsPrinted.Section14.contacts`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-contacts), [`UniquePolytopes.AsPrinted.Section14.S`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-s), [`UniquePolytopes.AsPrinted.Section14.r`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-r), [`UniquePolytopes.AsPrinted.Section14.IsCentre`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-iscentre), [`UniquePolytopes.AsPrinted.Section14.w`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-w), [`UniquePolytopes.AsPrinted.Section14.ws`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-ws), [`UniquePolytopes.AsPrinted.Section14.Dl`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-dl), [`UniquePolytopes.AsPrinted.Section14.q`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-q), [`UniquePolytopes.AsPrinted.Section14.ev`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-ev), [`UniquePolytopes.AsPrinted.Section14.Lemma_14_2`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-lemma-14-2), [`UniquePolytopes.AsPrinted.Section14.NoTwoProportional`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-notwoproportional), [`UniquePolytopes.AsPrinted.Section14.Extreme`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-extreme), [`UniquePolytopes.AsPrinted.Section14.Proportional`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-proportional), [`UniquePolytopes.AsPrinted.Section14.E`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-e), [`UniquePolytopes.AsPrinted.Section14.sigP`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-sigp), [`UniquePolytopes.AsPrinted.Section14.rhoP`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-rhop), [`UniquePolytopes.AsPrinted.Section14.sigM`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-sigm), [`UniquePolytopes.AsPrinted.Section14.rhoM`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-rhom), [`RatPU.sel`](VERIFY-DEFINITIONS.md#def-ratpu-sel), [`RatPU.DualData`](VERIFY-DEFINITIONS.md#def-ratpu-dualdata), [`RatPU.Z5`](VERIFY-DEFINITIONS.md#def-ratpu-z5), [`RatPU.pts`](VERIFY-DEFINITIONS.md#def-ratpu-pts), [`RatPU.Adm`](VERIFY-DEFINITIONS.md#def-ratpu-adm), [`RatPU.ht`](VERIFY-DEFINITIONS.md#def-ratpu-ht), [`RatPU.Kf`](VERIFY-DEFINITIONS.md#def-ratpu-kf), [`RatPU.spec`](VERIFY-DEFINITIONS.md#def-ratpu-spec), [`RatPU.Hf`](VERIFY-DEFINITIONS.md#def-ratpu-hf), [`RatPU.ord`](VERIFY-DEFINITIONS.md#def-ratpu-ord), [`RatPU.X1`](VERIFY-DEFINITIONS.md#def-ratpu-x1), [`RatPU.Zf`](VERIFY-DEFINITIONS.md#def-ratpu-zf), [`RatPU.Y1`](VERIFY-DEFINITIONS.md#def-ratpu-y1), [`RatPU.X2`](VERIFY-DEFINITIONS.md#def-ratpu-x2), [`RatPU.Y2`](VERIFY-DEFINITIONS.md#def-ratpu-y2), [`RatPU.mixed`](VERIFY-DEFINITIONS.md#def-ratpu-mixed), [`RatPU.rr`](VERIFY-DEFINITIONS.md#def-ratpu-rr), [`RatPU.dl`](VERIFY-DEFINITIONS.md#def-ratpu-dl), [`RatPU.toR`](VERIFY-DEFINITIONS.md#def-ratpu-tor), [`RatPU.Vp`](VERIFY-DEFINITIONS.md#def-ratpu-vp), [`RatPU.site`](VERIFY-DEFINITIONS.md#def-ratpu-site), [`RatPU.Um`](VERIFY-DEFINITIONS.md#def-ratpu-um), [`RatPU.Vm`](VERIFY-DEFINITIONS.md#def-ratpu-vm), [`RatPU.Up`](VERIFY-DEFINITIONS.md#def-ratpu-up), [`RatPU.Three`](VERIFY-DEFINITIONS.md#def-ratpu-three), [`RatPU.req`](VERIFY-DEFINITIONS.md#def-ratpu-req).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `H` is the set of the basic functions. In `DualData X F H` the fields `nonneg`, `pos` and `rank` say that each function in `H` is extreme: it is non-negative at the forms in `X`, positive at one of them, and the forms at which it is $0$ have the common kernel spanned by it. `indep` says that no two functions in `H` are proportional, and `span` says that they span the space.
- The theorem also has the number $m+n+10+|\mathcal K|$ of the basic functions, which the paper counts in the text before the lemma.
- The set of sites can be smaller than $S(\mathcal K)$; see Definition 14.1.
- `Section14.lemma_14_2` in `AsPrinted.lean` is the printed lemma, and `Section14.count` is the number of the basic functions. An AI system wrote this statement from the print, and Lean proved it from the theorems of `Library/Rational/`. Separate AI readers of two model families compared this statement with the print, without its name and without the proofs, among altered statements. Both said that it is the printed one.

### 14.3, theorem

**Informal statement** (printed text):

> Let $\mathcal K$ be admissible for $(m,n)$. Let $\mathcal G\subset\mathcal F$ be a finite set of functions with rational coefficients that contains the basic functions of $\mathcal K$. Suppose that all functions in $\mathcal G$ are extreme for $\mathcal K$ and that no two of them are proportional. Then there are a linear bijection from $\mathcal F$ to $\mathbb R^5$ and a $4$-polytope $P(\mathcal G)$ with rational vertices such that the bijection maps the functions in $\mathcal G$ to positive multiples of the vectors of the vertices. This polytope has exactly $|\mathcal G|$ vertices, and it is projectively unique.

**Status:** proved.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.theorem_14_3` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.theorem_14_3 : UniquePolytopes.AsPrinted.Section14.Theorem_14_3

def UniquePolytopes.AsPrinted.Section14.Theorem_14_3 : Prop :=
∀ (m n : ℤ) (K : Finset (ℤ × ℤ)),
  UniquePolytopes.AsPrinted.Section14.Admissible m n K →
    ∀ (G : Finset UniquePolytopes.AsPrinted.Section14.Fn),
      (∀ F ∈ G, ∀ (i : Fin 5), ∃ (t : ℚ), F i = ↑t) →
        UniquePolytopes.AsPrinted.Section14.basic m n K ⊆ ↑G →
          (∀ F ∈ G, UniquePolytopes.AsPrinted.Section14.Extreme m n K F) →
            UniquePolytopes.AsPrinted.Section14.NoTwoProportional ↑G →
              ∃ (e : UniquePolytopes.AsPrinted.Section14.Fn ≃ₗ[ℝ] Fin 5 → ℝ) (P : Set (Fin 4 → ℝ)),
                UniquePolytopes.AsPrinted.IsPolytope P ∧
                  UniquePolytopes.AsPrinted.ProjectivelyUnique P ∧
                    (UniquePolytopes.AsPrinted.Vertices P).ncard = G.card ∧
                      (∀ v ∈ UniquePolytopes.AsPrinted.Vertices P, ∀ (i : Fin 4), ∃ (t : ℚ), v i = ↑t) ∧
                        ∃ (p : UniquePolytopes.AsPrinted.Section14.Fn → Fin 4 → ℝ),
                          Set.BijOn p (↑G) (UniquePolytopes.AsPrinted.Vertices P) ∧
                            ∀ F ∈ G, ∃ (c : ℝ), 0 < c ∧ e F = c • UniquePolytopes.AsPrinted.lift (p F)
```

```text
'UniquePolytopes.AsPrinted.Section14.theorem_14_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `RatPU.partA_proved` (file `Library/Rational/FormsRecovered.lean`):

```lean
theorem RatPU.partA_proved (m n : ℤ) (O : Finset (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (h : RatPU.Adm m n O S) :
  RatPU.Rigid (RatPU.pts m n S) (RatPU.sel m n O)
```

```text
'RatPU.partA_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `RatPU.Adm m n O S` (named `h`)

**Lean theorem** `RatPU.partB_dual_proved` (file `Library/Rational/Polytopes.lean`):

```lean
theorem RatPU.partB_dual_proved (X F : Set RatPU.Z5) (H : Finset RatPU.Z5) (hR : RatPU.Rigid X F) (hD : RatPU.DualData X F H)
  (d : ℕ) (hd : 4 ≤ d) : RatPU.Good d (H.card + (d - 4))
```

```text
'RatPU.partB_dual_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `RatPU.Rigid X F` (named `hR`)
  - `RatPU.DualData X F H` (named `hD`)
  - `4 ≤ d` (named `hd`)

**Definitions of the project:** [`UniquePolytopes.AsPrinted.Section14.Theorem_14_3`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-theorem-14-3), [`UniquePolytopes.AsPrinted.Section14.Admissible`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-admissible), [`UniquePolytopes.AsPrinted.lift`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-lift), [`UniquePolytopes.AsPrinted.Section14.basic`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-basic), [`UniquePolytopes.AsPrinted.Section14.Fn`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-projectivelyunique), [`UniquePolytopes.AsPrinted.Section14.NoTwoProportional`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-notwoproportional), [`UniquePolytopes.AsPrinted.IsPolytope`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-ispolytope), [`UniquePolytopes.AsPrinted.Vertices`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-vertices), [`UniquePolytopes.AsPrinted.Section14.Extreme`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-extreme), [`UniquePolytopes.AsPrinted.Section14.R`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-r-capital), [`UniquePolytopes.AsPrinted.Section14.ThreeCorners`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-threecorners), [`UniquePolytopes.AsPrinted.Section14.contacts`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-contacts), [`UniquePolytopes.AsPrinted.Section14.S`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-s), [`UniquePolytopes.AsPrinted.Section14.r`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-r), [`UniquePolytopes.AsPrinted.Section14.IsCentre`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-iscentre), [`UniquePolytopes.AsPrinted.Section14.w`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-w), [`UniquePolytopes.AsPrinted.Section14.ws`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-ws), [`UniquePolytopes.AsPrinted.Section14.Dl`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-dl), [`UniquePolytopes.AsPrinted.Section14.q`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-q), [`UniquePolytopes.AsPrinted.Section14.ev`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-ev), [`UniquePolytopes.AsPrinted.FaceLattice`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-facelattice), [`UniquePolytopes.AsPrinted.IsFace`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-isface), [`UniquePolytopes.AsPrinted.projMap`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-projmap), [`UniquePolytopes.AsPrinted.Section14.Proportional`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-proportional), [`UniquePolytopes.AsPrinted.Section14.E`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-e), [`UniquePolytopes.AsPrinted.Section14.sigP`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-sigp), [`UniquePolytopes.AsPrinted.Section14.rhoP`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-rhop), [`UniquePolytopes.AsPrinted.Section14.sigM`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-sigm), [`UniquePolytopes.AsPrinted.Section14.rhoM`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-rhom), [`RatPU.Rigid`](VERIFY-DEFINITIONS.md#def-ratpu-rigid), [`RatPU.sel`](VERIFY-DEFINITIONS.md#def-ratpu-sel), [`RatPU.pts`](VERIFY-DEFINITIONS.md#def-ratpu-pts), [`RatPU.Adm`](VERIFY-DEFINITIONS.md#def-ratpu-adm), [`RatPU.toR`](VERIFY-DEFINITIONS.md#def-ratpu-tor), [`RatPU.Z5`](VERIFY-DEFINITIONS.md#def-ratpu-z5), [`RatPU.ht`](VERIFY-DEFINITIONS.md#def-ratpu-ht), [`RatPU.Kf`](VERIFY-DEFINITIONS.md#def-ratpu-kf), [`RatPU.spec`](VERIFY-DEFINITIONS.md#def-ratpu-spec), [`RatPU.Hf`](VERIFY-DEFINITIONS.md#def-ratpu-hf), [`RatPU.ord`](VERIFY-DEFINITIONS.md#def-ratpu-ord), [`RatPU.X1`](VERIFY-DEFINITIONS.md#def-ratpu-x1), [`RatPU.Zf`](VERIFY-DEFINITIONS.md#def-ratpu-zf), [`RatPU.Y1`](VERIFY-DEFINITIONS.md#def-ratpu-y1), [`RatPU.X2`](VERIFY-DEFINITIONS.md#def-ratpu-x2), [`RatPU.Y2`](VERIFY-DEFINITIONS.md#def-ratpu-y2), [`RatPU.mixed`](VERIFY-DEFINITIONS.md#def-ratpu-mixed), [`RatPU.rr`](VERIFY-DEFINITIONS.md#def-ratpu-rr), [`RatPU.dl`](VERIFY-DEFINITIONS.md#def-ratpu-dl), [`RatPU.Vp`](VERIFY-DEFINITIONS.md#def-ratpu-vp), [`RatPU.site`](VERIFY-DEFINITIONS.md#def-ratpu-site), [`RatPU.Um`](VERIFY-DEFINITIONS.md#def-ratpu-um), [`RatPU.Vm`](VERIFY-DEFINITIONS.md#def-ratpu-vm), [`RatPU.Up`](VERIFY-DEFINITIONS.md#def-ratpu-up), [`RatPU.Three`](VERIFY-DEFINITIONS.md#def-ratpu-three), [`RatPU.req`](VERIFY-DEFINITIONS.md#def-ratpu-req), [`RatPU.Good`](VERIFY-DEFINITIONS.md#def-ratpu-good), [`RatPU.DualData`](VERIFY-DEFINITIONS.md#def-ratpu-dualdata), [`PU6.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-pu6-projectivelyunique), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PU6.IsProjIso`](VERIFY-DEFINITIONS.md#def-pu6-isprojiso), [`PU6.IsFace`](VERIFY-DEFINITIONS.md#def-pu6-isface).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `Library/Rational/` has two theorems in place of the printed one. `partA_proved` recovers the forms: the zeros and the signs of the basic functions alone fix the vectors in `pts m n S` up to a linear bijection and positive factors (`Rigid`). This is the claim (14.7) of the printed proof. `partB_dual_proved` recovers the vertices from the forms and gives the polytope.
- `Good d N` says that there is a projectively unique $d$-polytope with $N$ vertices and rational coordinates. So `partB_dual_proved` does not name the linear bijection from $\mathcal F$ to $\mathbb R^5$ of the print; it is in the proof. It is for each $d\ge4$, with $d-4$ pyramids.
- The functions in $\mathcal G$ have integer coefficients in Lean. Nothing is lost: a function with rational coefficients has a positive multiple with integer coefficients, and this multiple gives the same vertex.
- The set of sites can be smaller than $S(\mathcal K)$; see Definition 14.1.
- A separate AI reader compared `partA_proved` with the statement in words in its comment: FAITHFUL. The comment was made more exact after this reading; the Lean statement did not change.
- Credit: the integer grid, the functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler, *Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3. Here the roles of vertices and facets are exchanged, as in Section 14 of the paper.
- `Section14.theorem_14_3` in `AsPrinted.lean` is the whole printed theorem: rational coefficients, the linear bijection, the positive multiples, the number of the vertices, rational coordinates and projective uniqueness. An AI system wrote this statement from the print, and Lean proved it from the theorems of `Library/Rational/`. Separate AI readers of two model families compared this statement with the print, without its name and without the proofs, among altered statements. Both said that it is the printed one.

### 14.4, lemma

**Informal statement** (printed text):

> Write $F_1,\dots,F_4$ for the values of $F\in\mathcal F$ at the four contacts of a function in Table 14.1, in the order of the table. Then
> $2\sigma_-(F)=-F_1+3F_2-3F_3+F_4$ for $w_1$, $2\rho_-(F)=-F_1+3F_2-3F_3+F_4$ for $w_3$, $2\rho_+(F)=3F_1-8F_2+6F_3-F_4$ for $w_5$, $2\sigma_+(F)=-F_1+6F_2-8F_3+3F_4$ for $w_5$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.lemma_14_4` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.lemma_14_4 : UniquePolytopes.AsPrinted.Section14.Lemma_14_4

def UniquePolytopes.AsPrinted.Section14.Lemma_14_4 : Prop :=
∀ (m n : ℤ) (F : UniquePolytopes.AsPrinted.Section14.Fn),
  have v := fun (i : Fin 5) (j : Fin 4) ↦
    UniquePolytopes.AsPrinted.Section14.ev F ↑(UniquePolytopes.AsPrinted.Section14.contacts m n i j).1
      ↑(UniquePolytopes.AsPrinted.Section14.contacts m n i j).2;
  2 * UniquePolytopes.AsPrinted.Section14.sigM F = -v 0 0 + 3 * v 0 1 - 3 * v 0 2 + v 0 3 ∧
    2 * UniquePolytopes.AsPrinted.Section14.rhoM F = -v 2 0 + 3 * v 2 1 - 3 * v 2 2 + v 2 3 ∧
      2 * UniquePolytopes.AsPrinted.Section14.rhoP m F = 3 * v 4 0 - 8 * v 4 1 + 6 * v 4 2 - v 4 3 ∧
        2 * UniquePolytopes.AsPrinted.Section14.sigP n F = -v 4 0 + 6 * v 4 1 - 8 * v 4 2 + 3 * v 4 3
```

```text
'UniquePolytopes.AsPrinted.Section14.lemma_14_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.AsPrinted.Section14.Lemma_14_4`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-lemma-14-4), [`UniquePolytopes.AsPrinted.Section14.sigP`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-sigp), [`UniquePolytopes.AsPrinted.Section14.rhoP`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-rhop), [`UniquePolytopes.AsPrinted.Section14.Fn`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.ev`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-ev), [`UniquePolytopes.AsPrinted.Section14.contacts`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-contacts), [`UniquePolytopes.AsPrinted.Section14.sigM`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-sigm), [`UniquePolytopes.AsPrinted.Section14.rhoM`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-rhom).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The four contacts are those of `Section14.contacts`, in the order of Table 14.1. In `Library/Rational/` these identities are a step inside the proof of `partA_proved`.
- An AI system wrote this statement from the print, and Lean proved it from the theorems of `Library/Rational/`. Separate AI readers of two model families compared this statement with the print, without its name and without the proofs, among altered statements. Both said that it is the printed one.

### 14.5, proposition

**Informal statement** (printed text):

> The following sets are admissible.
> (a) Let $m=n=25$, and let $\mathcal K_{25}$ be the set of the $45$ centres $(a,b(a))$ of the first row of Table 14.2. It has $105$ basic functions. The $119$ functions in Table 14.3 are extreme for $\mathcal K_{25}$. No two of these $224$ functions are proportional.
> (b) Let $m=n=32$, and let $\mathcal K_{32}$ be the set of the $59$ centres $(a,b(a))$ of the second row of Table 14.2. It has $133$ basic functions. The $142$ functions in Table 14.4 are extreme for $\mathcal K_{32}$. No two of these $275$ functions are proportional.
> (c) Let $n=58$, let $m\ge71$ and $0\le j\le2$. Let $\mathcal K_{m,j}$ consist of the $2m-5$ centres $(a,b(a))$ of the last row of Table 14.2 and of the first $j$ of the two centres $(20,59),(60,43)$. It has $3m+63+j$ basic functions.

**Status:** proved.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.prop_14_5_a` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.prop_14_5_a : UniquePolytopes.AsPrinted.Section14.Prop_14_5_a

def UniquePolytopes.AsPrinted.Section14.Prop_14_5_a : Prop :=
UniquePolytopes.AsPrinted.Section14.Admissible 25 25
    (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row25) ∧
  (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row25).card = 45 ∧
    (UniquePolytopes.AsPrinted.Section14.basic 25 25
            (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row25)).ncard =
        105 ∧
      UniquePolytopes.AsPrinted.Section14.add25.length = 119 ∧
        (∀ f ∈ UniquePolytopes.AsPrinted.Section14.add25,
            UniquePolytopes.AsPrinted.Section14.Extreme 25 25
              (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row25)
              (UniquePolytopes.AsPrinted.Section14.fn f)) ∧
          (UniquePolytopes.AsPrinted.Section14.basic 25 25
                    (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row25) ∪
                  UniquePolytopes.AsPrinted.Section14.fn ''
                    {f : ℤ × ℤ × ℤ × ℤ × ℤ | f ∈ UniquePolytopes.AsPrinted.Section14.add25}).ncard =
              224 ∧
            UniquePolytopes.AsPrinted.Section14.NoTwoProportional
              (UniquePolytopes.AsPrinted.Section14.basic 25 25
                  (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row25) ∪
                UniquePolytopes.AsPrinted.Section14.fn ''
                  {f : ℤ × ℤ × ℤ × ℤ × ℤ | f ∈ UniquePolytopes.AsPrinted.Section14.add25})
```

```text
'UniquePolytopes.AsPrinted.Section14.prop_14_5_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.prop_14_5_b` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.prop_14_5_b : UniquePolytopes.AsPrinted.Section14.Prop_14_5_b

def UniquePolytopes.AsPrinted.Section14.Prop_14_5_b : Prop :=
UniquePolytopes.AsPrinted.Section14.Admissible 32 32
    (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row32) ∧
  (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row32).card = 59 ∧
    (UniquePolytopes.AsPrinted.Section14.basic 32 32
            (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row32)).ncard =
        133 ∧
      UniquePolytopes.AsPrinted.Section14.add32.length = 142 ∧
        (∀ f ∈ UniquePolytopes.AsPrinted.Section14.add32,
            UniquePolytopes.AsPrinted.Section14.Extreme 32 32
              (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row32)
              (UniquePolytopes.AsPrinted.Section14.fn f)) ∧
          (UniquePolytopes.AsPrinted.Section14.basic 32 32
                    (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row32) ∪
                  UniquePolytopes.AsPrinted.Section14.fn ''
                    {f : ℤ × ℤ × ℤ × ℤ × ℤ | f ∈ UniquePolytopes.AsPrinted.Section14.add32}).ncard =
              275 ∧
            UniquePolytopes.AsPrinted.Section14.NoTwoProportional
              (UniquePolytopes.AsPrinted.Section14.basic 32 32
                  (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row32) ∪
                UniquePolytopes.AsPrinted.Section14.fn ''
                  {f : ℤ × ℤ × ℤ × ℤ × ℤ | f ∈ UniquePolytopes.AsPrinted.Section14.add32})
```

```text
'UniquePolytopes.AsPrinted.Section14.prop_14_5_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.prop_14_5_c` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.prop_14_5_c : UniquePolytopes.AsPrinted.Section14.Prop_14_5_c

def UniquePolytopes.AsPrinted.Section14.Prop_14_5_c : Prop :=
∀ (b : ℤ → ℤ),
  UniquePolytopes.AsPrinted.Section14.IsB58 b →
    ∀ (m : ℤ) (j : ℕ),
      71 ≤ m →
        j ≤ 2 →
          UniquePolytopes.AsPrinted.Section14.Admissible m 58 (UniquePolytopes.AsPrinted.Section14.Kmj b m j) ∧
            ↑(UniquePolytopes.AsPrinted.Section14.basic m 58 (UniquePolytopes.AsPrinted.Section14.Kmj b m j)).ncard =
              3 * m + 63 + ↑j
```

```text
'UniquePolytopes.AsPrinted.Section14.prop_14_5_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.b58_exists` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.b58_exists : ∃ (b : ℤ → ℤ), UniquePolytopes.AsPrinted.Section14.IsB58 b
```

```text
'UniquePolytopes.AsPrinted.Section14.b58_exists' depends on axioms: [propext, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `RatPU.partB_finite_proved` (file `Library/Rational/SmallNumbers.lean`):

```lean
theorem RatPU.partB_finite_proved (v : ℕ) (h1 : 105 ≤ v) (h2 : v ≤ 275) : RatPU.Has v
```

```text
'RatPU.partB_finite_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `105 ≤ v` (named `h1`)
  - `v ≤ 275` (named `h2`)

**Lean theorem** `RatPU.partB_family_proved` (file `Library/Rational/LargeNumbers.lean`):

```lean
theorem RatPU.partB_family_proved (v : ℕ) (h : 276 ≤ v) : RatPU.Has v
```

```text
'RatPU.partB_family_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `276 ≤ v` (named `h`)

**Lean theorem** `RatPU.a25` (file `Library/Rational/SmallNumbers.lean`):

```lean
theorem RatPU.a25 : RatPU.admB 25 25 RatPU.O25 RatPU.R25 = true
```

```text
'RatPU.a25' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `RatPU.f25` (file `Library/Rational/SmallNumbers.lean`):

```lean
theorem RatPU.f25 : RatPU.L25.all (RatPU.okF 25 25 RatPU.R25) = true
```

```text
'RatPU.f25' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `RatPU.p25` (file `Library/Rational/SmallNumbers.lean`):

```lean
theorem RatPU.p25 : RatPU.npB 25 25 RatPU.O25 RatPU.L25 = true
```

```text
'RatPU.p25' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `RatPU.a32` (file `Library/Rational/SmallNumbers.lean`):

```lean
theorem RatPU.a32 : RatPU.admB 32 32 RatPU.O32 RatPU.R32 = true
```

```text
'RatPU.a32' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `RatPU.f32` (file `Library/Rational/SmallNumbers.lean`):

```lean
theorem RatPU.f32 : RatPU.L32.all (RatPU.okF 32 32 RatPU.R32) = true
```

```text
'RatPU.f32' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `RatPU.p32` (file `Library/Rational/SmallNumbers.lean`):

```lean
theorem RatPU.p32 : RatPU.npB 32 32 RatPU.O32 RatPU.L32 = true
```

```text
'RatPU.p32' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `RatPU.admB_spec` (file `Library/Rational/Checker.lean`):

```lean
theorem RatPU.admB_spec {m n : ℕ} {O : List (ℤ × ℤ)} {R : RatPU.Rows} (h : RatPU.admB m n O R = true) :
  RatPU.Adm (↑m) (↑n) O.toFinset (RatPU.Sof R)
```

```text
'RatPU.admB_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `RatPU.admB m n O R = true` (named `h`)

**Lean theorem** `RatPU.okF_spec` (file `Library/Rational/Checker.lean`):

```lean
theorem RatPU.okF_spec {m n : ℕ} {R : RatPU.Rows} {c : RatPU.Cert} (h : RatPU.okF m n R c = true) : RatPU.Fine m n R c.1
```

```text
'RatPU.okF_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `RatPU.okF m n R c = true` (named `h`)

**Lean theorem** `RatPU.has_of` (file `Library/Rational/Checker.lean`):

```lean
theorem RatPU.has_of (m n : ℕ) (O : List (ℤ × ℤ)) (R : RatPU.Rows) (L : List RatPU.Cert) (h1 : RatPU.admB m n O R = true)
  (h2 : L.all (RatPU.okF m n R) = true) (h3 : RatPU.npB m n O L = true) (j : ℕ) (hj : j ≤ L.length) :
  RatPU.Has (m + n + 10 + O.length + j)
```

```text
'RatPU.has_of' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `RatPU.admB m n O R = true` (named `h1`)
  - `L.all (RatPU.okF m n R) = true` (named `h2`)
  - `RatPU.npB m n O L = true` (named `h3`)
  - `j ≤ L.length` (named `hj`)

**Lean theorem** `RatPU.fam_adm` (file `Library/Rational/LargeNumbers.lean`):

```lean
theorem RatPU.fam_adm {m : ℤ} (hm : 71 ≤ m) (j : ℕ) : RatPU.Adm m 58 (RatPU.Os m j) (RatPU.Sm m (RatPU.Os m j))
```

```text
'RatPU.fam_adm' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `71 ≤ m` (named `hm`)

**Lean theorem** `RatPU.Os_card` (file `Library/Rational/LargeNumbers.lean`):

```lean
theorem RatPU.Os_card {m : ℤ} (hm : 71 ≤ m) {j : ℕ} (hj : j ≤ 2) : ↑(RatPU.Os m j).card = 2 * m - 5 + ↑j
```

```text
'RatPU.Os_card' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `71 ≤ m` (named `hm`)
  - `j ≤ 2` (named `hj`)

**Definitions of the project:** [`UniquePolytopes.AsPrinted.Section14.Prop_14_5_a`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-prop-14-5-a), [`UniquePolytopes.AsPrinted.Section14.Admissible`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-admissible), [`UniquePolytopes.AsPrinted.Section14.basic`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-basic), [`UniquePolytopes.AsPrinted.Section14.Fn`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.centresOf`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-centresof), [`UniquePolytopes.AsPrinted.Section14.NoTwoProportional`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-notwoproportional), [`UniquePolytopes.AsPrinted.Section14.add25`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add25), [`UniquePolytopes.AsPrinted.Section14.Extreme`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-extreme), [`UniquePolytopes.AsPrinted.Section14.fn`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-fn), [`UniquePolytopes.AsPrinted.Section14.row25`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-row25), [`UniquePolytopes.AsPrinted.Section14.R`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-r-capital), [`UniquePolytopes.AsPrinted.Section14.ThreeCorners`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-threecorners), [`UniquePolytopes.AsPrinted.Section14.contacts`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-contacts), [`UniquePolytopes.AsPrinted.Section14.S`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-s), [`UniquePolytopes.AsPrinted.Section14.r`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-r), [`UniquePolytopes.AsPrinted.Section14.IsCentre`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-iscentre), [`UniquePolytopes.AsPrinted.Section14.w`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-w), [`UniquePolytopes.AsPrinted.Section14.ws`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-ws), [`UniquePolytopes.AsPrinted.Section14.Dl`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-dl), [`UniquePolytopes.AsPrinted.Section14.q`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-q), [`UniquePolytopes.AsPrinted.Section14.ev`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-ev), [`UniquePolytopes.AsPrinted.Section14.Proportional`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-proportional), [`UniquePolytopes.AsPrinted.Section14.add25p4`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add25p4), [`UniquePolytopes.AsPrinted.Section14.add25p2`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add25p2), [`UniquePolytopes.AsPrinted.Section14.add25p0`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add25p0), [`UniquePolytopes.AsPrinted.Section14.add25p3`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add25p3), [`UniquePolytopes.AsPrinted.Section14.add25p5`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add25p5), [`UniquePolytopes.AsPrinted.Section14.add25p1`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add25p1), [`UniquePolytopes.AsPrinted.Section14.E`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-e), [`UniquePolytopes.AsPrinted.Section14.sigP`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-sigp), [`UniquePolytopes.AsPrinted.Section14.rhoP`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-rhop), [`UniquePolytopes.AsPrinted.Section14.sigM`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-sigm), [`UniquePolytopes.AsPrinted.Section14.rhoM`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-rhom), [`UniquePolytopes.AsPrinted.Section14.Prop_14_5_b`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-prop-14-5-b), [`UniquePolytopes.AsPrinted.Section14.row32`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-row32), [`UniquePolytopes.AsPrinted.Section14.add32`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add32), [`UniquePolytopes.AsPrinted.Section14.add32p6`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add32p6), [`UniquePolytopes.AsPrinted.Section14.add32p2`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add32p2), [`UniquePolytopes.AsPrinted.Section14.add32p3`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add32p3), [`UniquePolytopes.AsPrinted.Section14.add32p5`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add32p5), [`UniquePolytopes.AsPrinted.Section14.add32p4`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add32p4), [`UniquePolytopes.AsPrinted.Section14.add32p7`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add32p7), [`UniquePolytopes.AsPrinted.Section14.add32p1`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add32p1), [`UniquePolytopes.AsPrinted.Section14.add32p0`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-add32p0), [`UniquePolytopes.AsPrinted.Section14.Prop_14_5_c`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-prop-14-5-c), [`UniquePolytopes.AsPrinted.Section14.IsB58`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-isb58), [`UniquePolytopes.AsPrinted.Section14.Kmj`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-kmj), [`UniquePolytopes.AsPrinted.Section14.row58`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-row58), [`RatPU.Has`](VERIFY-DEFINITIONS.md#def-ratpu-has), [`RatPU.sel`](VERIFY-DEFINITIONS.md#def-ratpu-sel), [`RatPU.DualData`](VERIFY-DEFINITIONS.md#def-ratpu-dualdata), [`RatPU.Z5`](VERIFY-DEFINITIONS.md#def-ratpu-z5), [`RatPU.pts`](VERIFY-DEFINITIONS.md#def-ratpu-pts), [`RatPU.Adm`](VERIFY-DEFINITIONS.md#def-ratpu-adm), [`RatPU.ht`](VERIFY-DEFINITIONS.md#def-ratpu-ht), [`RatPU.Kf`](VERIFY-DEFINITIONS.md#def-ratpu-kf), [`RatPU.spec`](VERIFY-DEFINITIONS.md#def-ratpu-spec), [`RatPU.Hf`](VERIFY-DEFINITIONS.md#def-ratpu-hf), [`RatPU.ord`](VERIFY-DEFINITIONS.md#def-ratpu-ord), [`RatPU.X1`](VERIFY-DEFINITIONS.md#def-ratpu-x1), [`RatPU.Zf`](VERIFY-DEFINITIONS.md#def-ratpu-zf), [`RatPU.Y1`](VERIFY-DEFINITIONS.md#def-ratpu-y1), [`RatPU.X2`](VERIFY-DEFINITIONS.md#def-ratpu-x2), [`RatPU.Y2`](VERIFY-DEFINITIONS.md#def-ratpu-y2), [`RatPU.mixed`](VERIFY-DEFINITIONS.md#def-ratpu-mixed), [`RatPU.rr`](VERIFY-DEFINITIONS.md#def-ratpu-rr), [`RatPU.dl`](VERIFY-DEFINITIONS.md#def-ratpu-dl), [`RatPU.toR`](VERIFY-DEFINITIONS.md#def-ratpu-tor), [`RatPU.Vp`](VERIFY-DEFINITIONS.md#def-ratpu-vp), [`RatPU.site`](VERIFY-DEFINITIONS.md#def-ratpu-site), [`RatPU.Um`](VERIFY-DEFINITIONS.md#def-ratpu-um), [`RatPU.Vm`](VERIFY-DEFINITIONS.md#def-ratpu-vm), [`RatPU.Up`](VERIFY-DEFINITIONS.md#def-ratpu-up), [`RatPU.Three`](VERIFY-DEFINITIONS.md#def-ratpu-three), [`RatPU.req`](VERIFY-DEFINITIONS.md#def-ratpu-req), [`RatPU.R25`](VERIFY-DEFINITIONS.md#def-ratpu-r25), [`RatPU.admB`](VERIFY-DEFINITIONS.md#def-ratpu-admb), [`RatPU.O25`](VERIFY-DEFINITIONS.md#def-ratpu-o25), [`RatPU.Rows`](VERIFY-DEFINITIONS.md#def-ratpu-rows), [`RatPU.threeB`](VERIFY-DEFINITIONS.md#def-ratpu-threeb), [`RatPU.mx`](VERIFY-DEFINITIONS.md#def-ratpu-mx), [`RatPU.anyR`](VERIFY-DEFINITIONS.md#def-ratpu-anyr), [`RatPU.mv`](VERIFY-DEFINITIONS.md#def-ratpu-mv), [`RatPU.allR`](VERIFY-DEFINITIONS.md#def-ratpu-allr), [`RatPU.F5`](VERIFY-DEFINITIONS.md#def-ratpu-f5), [`RatPU.allS`](VERIFY-DEFINITIONS.md#def-ratpu-alls), [`RatPU.memB`](VERIFY-DEFINITIONS.md#def-ratpu-memb), [`RatPU.sg`](VERIFY-DEFINITIONS.md#def-ratpu-sg), [`RatPU.ordM`](VERIFY-DEFINITIONS.md#def-ratpu-ordm), [`RatPU.specM`](VERIFY-DEFINITIONS.md#def-ratpu-specm), [`RatPU.okF`](VERIFY-DEFINITIONS.md#def-ratpu-okf), [`RatPU.Cert`](VERIFY-DEFINITIONS.md#def-ratpu-cert), [`RatPU.L25`](VERIFY-DEFINITIONS.md#def-ratpu-l25), [`RatPU.pin`](VERIFY-DEFINITIONS.md#def-ratpu-pin), [`RatPU.dt`](VERIFY-DEFINITIONS.md#def-ratpu-dt), [`RatPU.det4`](VERIFY-DEFINITIONS.md#def-ratpu-det4), [`RatPU.pv`](VERIFY-DEFINITIONS.md#def-ratpu-pv), [`RatPU.d3`](VERIFY-DEFINITIONS.md#def-ratpu-d3), [`RatPU.L25p5`](VERIFY-DEFINITIONS.md#def-ratpu-l25p5), [`RatPU.L25p2`](VERIFY-DEFINITIONS.md#def-ratpu-l25p2), [`RatPU.L25p4`](VERIFY-DEFINITIONS.md#def-ratpu-l25p4), [`RatPU.L25p1`](VERIFY-DEFINITIONS.md#def-ratpu-l25p1), [`RatPU.L25p0`](VERIFY-DEFINITIONS.md#def-ratpu-l25p0), [`RatPU.L25p3`](VERIFY-DEFINITIONS.md#def-ratpu-l25p3), [`RatPU.npB`](VERIFY-DEFINITIONS.md#def-ratpu-npb), [`RatPU.mxF`](VERIFY-DEFINITIONS.md#def-ratpu-mxf), [`RatPU.pwB`](VERIFY-DEFINITIONS.md#def-ratpu-pwb), [`RatPU.npF`](VERIFY-DEFINITIONS.md#def-ratpu-npf), [`RatPU.O32`](VERIFY-DEFINITIONS.md#def-ratpu-o32), [`RatPU.R32`](VERIFY-DEFINITIONS.md#def-ratpu-r32), [`RatPU.L32`](VERIFY-DEFINITIONS.md#def-ratpu-l32), [`RatPU.L32p7`](VERIFY-DEFINITIONS.md#def-ratpu-l32p7), [`RatPU.L32p3`](VERIFY-DEFINITIONS.md#def-ratpu-l32p3), [`RatPU.L32p5`](VERIFY-DEFINITIONS.md#def-ratpu-l32p5), [`RatPU.L32p4`](VERIFY-DEFINITIONS.md#def-ratpu-l32p4), [`RatPU.L32p6`](VERIFY-DEFINITIONS.md#def-ratpu-l32p6), [`RatPU.L32p1`](VERIFY-DEFINITIONS.md#def-ratpu-l32p1), [`RatPU.L32p0`](VERIFY-DEFINITIONS.md#def-ratpu-l32p0), [`RatPU.L32p2`](VERIFY-DEFINITIONS.md#def-ratpu-l32p2), [`RatPU.Sof`](VERIFY-DEFINITIONS.md#def-ratpu-sof), [`RatPU.Fine`](VERIFY-DEFINITIONS.md#def-ratpu-fine), [`RatPU.toZ`](VERIFY-DEFINITIONS.md#def-ratpu-toz), [`RatPU.Sm`](VERIFY-DEFINITIONS.md#def-ratpu-sm), [`RatPU.Os`](VERIFY-DEFINITIONS.md#def-ratpu-os), [`RatPU.Ex`](VERIFY-DEFINITIONS.md#def-ratpu-ex), [`RatPU.bb`](VERIFY-DEFINITIONS.md#def-ratpu-bb), [`RatPU.ixB`](VERIFY-DEFINITIONS.md#def-ratpu-ixb), [`RatPU.tabB`](VERIFY-DEFINITIONS.md#def-ratpu-tabb).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Parts (a) and (b) are finite checks of tables of integers. `O25`, `R25`, `L25` are the centres, the sites and the further functions for (a), and `O32`, `R32`, `L32` those for (b). `a25` and `a32` with `admB_spec` say that the sets are admissible, `f25` and `f32` with `okF_spec` say that the further functions are extreme, and `p25` and `p32` with the proof of `has_of` that no two functions are proportional. The kernel of Lean does the calculations (`decide +kernel`).
- A script outside this repository compared the tables: the centres and the further functions of `Library/Rational/Tables.lean` and the first $132$ values $b(a)$ of `Library/Rational/LargeNumbers.lean` are those of Tables 14.2 to 14.4, in the same order, and `R25` and `R32` are the full sets $S(\mathcal K_{25})$ and $S(\mathcal K_{32})$, with $286$ and $546$ sites. `AsPrinted.lean` now has these equalities in Lean.
- Part (c) is `fam_adm` and `Os_card`: the set `Os m j` is admissible and has $2m-5+j$ centres. With `B0_adm` it has $m+58+10+2m-5+j=3m+63+j$ basic functions.
- `Has N` says that there are such an admissible set and a set of $N$ functions as in Theorem 14.3. `partB_finite_proved` and `partB_family_proved` have the conclusion that the proof of Theorem 1.1 uses: `Has N` for $105\le N\le275$ and for $N\ge276$.
- `Section14.prop_14_5_a`, `prop_14_5_b` and `prop_14_5_c` in `AsPrinted.lean` are the three printed parts with the printed tables. Lean checks there that the centres and the functions are those of `Library/Rational/Tables.lean`, and that the listed sites are the full sets $S(\mathcal K_{25})$ and $S(\mathcal K_{32})$. `b58_exists` says that there is a function $b(a)$ as in the last row of Table 14.2. An AI system wrote these statements; the numbers of the tables came from the source of the paper by a script. Separate AI readers of two model families compared these statements with the print, without their names and without the proofs, among altered statements. Both said that they are the printed ones.

### Section 14: formulas and Table 14.1, formulas (14.1), (14.3), (14.5), (14.9), (14.10) and Table 14.1

**Informal statement** (printed text):

> At the other end forms the functions are positive.

**Status:** proved.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.eq_14_1` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.eq_14_1 : UniquePolytopes.AsPrinted.Section14.Eq_14_1

def UniquePolytopes.AsPrinted.Section14.Eq_14_1 : Prop :=
∀ (m n : ℤ) (F : UniquePolytopes.AsPrinted.Section14.Fn),
  (UniquePolytopes.AsPrinted.Section14.rhoM F = F 2 - F 1 ∧
      UniquePolytopes.AsPrinted.Section14.rhoP m F = (2 * ↑m + 1) * F 2 + F 1 ∧
        UniquePolytopes.AsPrinted.Section14.sigM F = F 4 - F 3 ∧
          UniquePolytopes.AsPrinted.Section14.sigP n F = (2 * ↑n + 1) * F 4 + F 3) ∧
    ∀ (t : ℝ),
      UniquePolytopes.AsPrinted.Section14.rhoM F =
          UniquePolytopes.AsPrinted.Section14.ev F (-1) t - UniquePolytopes.AsPrinted.Section14.ev F 0 t ∧
        UniquePolytopes.AsPrinted.Section14.rhoP m F =
            UniquePolytopes.AsPrinted.Section14.ev F (↑m + 1) t - UniquePolytopes.AsPrinted.Section14.ev F (↑m) t ∧
          UniquePolytopes.AsPrinted.Section14.sigM F =
              UniquePolytopes.AsPrinted.Section14.ev F t (-1) - UniquePolytopes.AsPrinted.Section14.ev F t 0 ∧
            UniquePolytopes.AsPrinted.Section14.sigP n F =
              UniquePolytopes.AsPrinted.Section14.ev F t (↑n + 1) - UniquePolytopes.AsPrinted.Section14.ev F t ↑n
```

```text
'UniquePolytopes.AsPrinted.Section14.eq_14_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.eq_14_3` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.eq_14_3 : UniquePolytopes.AsPrinted.Section14.Eq_14_3

def UniquePolytopes.AsPrinted.Section14.Eq_14_3 : Prop :=
∀ (m n a b A B L : ℤ) (F : UniquePolytopes.AsPrinted.Section14.Fn),
  (∀ (x z : ℝ), UniquePolytopes.AsPrinted.Section14.ev F x z = UniquePolytopes.AsPrinted.Section14.q a b A B L x z) →
    UniquePolytopes.AsPrinted.Section14.rhoM F = 4 * ↑A * (1 + ↑a) ∧
      UniquePolytopes.AsPrinted.Section14.rhoP m F = 4 * ↑A * (2 * ↑m + 1 - ↑a) ∧
        UniquePolytopes.AsPrinted.Section14.sigM F = 4 * ↑B * (1 + ↑b) ∧
          UniquePolytopes.AsPrinted.Section14.sigP n F = 4 * ↑B * (2 * ↑n + 1 - ↑b)
```

```text
'UniquePolytopes.AsPrinted.Section14.eq_14_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.eq_14_3_real` (file `UniquePolytopes/AsPrintedForms.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.eq_14_3_real : UniquePolytopes.AsPrinted.Section14.Eq_14_3_real

def UniquePolytopes.AsPrinted.Section14.Eq_14_3_real : Prop :=
∀ (m n : ℤ) (a b A B L : ℝ) (F : UniquePolytopes.AsPrinted.Section14.Fn),
  (∀ (x z : ℝ), UniquePolytopes.AsPrinted.Section14.ev F x z = A * (2 * x - a) ^ 2 + B * (2 * z - b) ^ 2 - L) →
    UniquePolytopes.AsPrinted.Section14.rhoM F = 4 * A * (1 + a) ∧
      UniquePolytopes.AsPrinted.Section14.rhoP m F = 4 * A * (2 * ↑m + 1 - a) ∧
        UniquePolytopes.AsPrinted.Section14.sigM F = 4 * B * (1 + b) ∧
          UniquePolytopes.AsPrinted.Section14.sigP n F = 4 * B * (2 * ↑n + 1 - b)
```

```text
'UniquePolytopes.AsPrinted.Section14.eq_14_3_real' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.eq_14_5` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.eq_14_5 : UniquePolytopes.AsPrinted.Section14.Eq_14_5

def UniquePolytopes.AsPrinted.Section14.Eq_14_5 : Prop :=
∀ (c : ℤ × ℤ) (x z : ℤ), 5 ≤ |2 * x - c.1| ∨ 5 ≤ |2 * z - c.2| → 0 < UniquePolytopes.AsPrinted.Section14.w c ↑x ↑z
```

```text
'UniquePolytopes.AsPrinted.Section14.eq_14_5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.eq_14_9` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.eq_14_9 : UniquePolytopes.AsPrinted.Section14.Eq_14_9

def UniquePolytopes.AsPrinted.Section14.Eq_14_9 : Prop :=
∀ (m x z : ℤ),
  71 ≤ m →
    0 ≤ x →
      x ≤ m →
        0 ≤ z →
          z ≤ 58 →
            6 ≤ x →
              0 ≤ UniquePolytopes.AsPrinted.Section14.ws m 58 0 ↑x ↑z ∧
                0 ≤ UniquePolytopes.AsPrinted.Section14.ws m 58 2 ↑x ↑z ∧
                  0 ≤ UniquePolytopes.AsPrinted.Section14.ws m 58 3 ↑x ↑z
```

```text
'UniquePolytopes.AsPrinted.Section14.eq_14_9' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.eq_14_10` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.eq_14_10 : UniquePolytopes.AsPrinted.Section14.Eq_14_10

def UniquePolytopes.AsPrinted.Section14.Eq_14_10 : Prop :=
∀ (m x z : ℤ),
  71 ≤ m →
    0 ≤ x →
      x ≤ m →
        0 ≤ z →
          z ≤ 58 →
            x ≤ m - 7 ∨ 6 ≤ z ∧ z ≤ 52 →
              0 ≤ UniquePolytopes.AsPrinted.Section14.ws m 58 1 ↑x ↑z ∧
                0 ≤ UniquePolytopes.AsPrinted.Section14.ws m 58 4 ↑x ↑z
```

```text
'UniquePolytopes.AsPrinted.Section14.eq_14_10' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.table_14_1` (file `UniquePolytopes/AsPrinted.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.table_14_1 : UniquePolytopes.AsPrinted.Section14.Table_14_1

def UniquePolytopes.AsPrinted.Section14.Table_14_1 : Prop :=
∀ (m n : ℤ),
  11 ≤ m →
    11 ≤ n →
      (∀ (i : Fin 5) (j : Fin 4),
          UniquePolytopes.AsPrinted.Section14.ws m n i ↑(UniquePolytopes.AsPrinted.Section14.contacts m n i j).1
              ↑(UniquePolytopes.AsPrinted.Section14.contacts m n i j).2 =
            0) ∧
        ∀ (i : Fin 5) (F : UniquePolytopes.AsPrinted.Section14.Fn),
          (∀ (x z : ℝ),
              UniquePolytopes.AsPrinted.Section14.ev F x z = UniquePolytopes.AsPrinted.Section14.ws m n i x z) →
            (if i = 2 ∨ i = 3 then UniquePolytopes.AsPrinted.Section14.rhoM F = 0
              else 0 < UniquePolytopes.AsPrinted.Section14.rhoM F) ∧
              (if i = 4 then UniquePolytopes.AsPrinted.Section14.rhoP m F = 0
                else 0 < UniquePolytopes.AsPrinted.Section14.rhoP m F) ∧
                (if i = 0 ∨ i = 1 then UniquePolytopes.AsPrinted.Section14.sigM F = 0
                  else 0 < UniquePolytopes.AsPrinted.Section14.sigM F) ∧
                  if i = 4 then UniquePolytopes.AsPrinted.Section14.sigP n F = 0
                  else 0 < UniquePolytopes.AsPrinted.Section14.sigP n F
```

```text
'UniquePolytopes.AsPrinted.Section14.table_14_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.AsPrinted.Section14.Eq_14_1`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-eq-14-1), [`UniquePolytopes.AsPrinted.Section14.sigP`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-sigp), [`UniquePolytopes.AsPrinted.Section14.rhoP`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-rhop), [`UniquePolytopes.AsPrinted.Section14.Fn`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.ev`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-ev), [`UniquePolytopes.AsPrinted.Section14.sigM`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-sigm), [`UniquePolytopes.AsPrinted.Section14.rhoM`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-rhom), [`UniquePolytopes.AsPrinted.Section14.Eq_14_3`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-eq-14-3), [`UniquePolytopes.AsPrinted.Section14.q`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-q), [`UniquePolytopes.AsPrinted.Section14.Eq_14_3_real`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-eq-14-3-real), [`UniquePolytopes.AsPrinted.Section14.Eq_14_5`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-eq-14-5), [`UniquePolytopes.AsPrinted.Section14.w`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-w), [`UniquePolytopes.AsPrinted.Section14.r`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-r), [`UniquePolytopes.AsPrinted.Section14.Dl`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-dl), [`UniquePolytopes.AsPrinted.Section14.R`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-r-capital), [`UniquePolytopes.AsPrinted.Section14.Eq_14_9`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-eq-14-9), [`UniquePolytopes.AsPrinted.Section14.ws`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-ws), [`UniquePolytopes.AsPrinted.Section14.Eq_14_10`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-eq-14-10), [`UniquePolytopes.AsPrinted.Section14.Table_14_1`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-table-14-1), [`UniquePolytopes.AsPrinted.Section14.contacts`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-contacts).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The formulas are named by their printed numbers. (14.1) has the end forms and also their form as differences. Formulas (14.2) and (14.4) are part of the definitions `Section14.basic` and `Section14.w`.
- Formula (14.3) has two statements. `eq_14_3_real` is the printed formula: the numbers $a,b,A,B,L$ are any real numbers, because the print puts no condition on them. `eq_14_3` is the case of integers, which the proof of `table_14_1` uses.
- `table_14_1` says that each of the five functions is $0$ at its four contacts and at the end forms that the table lists, and positive at the other end forms (the quoted sentence).
- (14.9) and (14.10) are for $n=58$ and $m\ge71$, as in the proof of Proposition 14.5 (c).
- The next entry has the formulas (14.6), (14.7) and (14.8).
- An AI system wrote these statements from the print, and Lean proved them from the theorems of `Library/Rational/`. Separate AI readers of two model families compared these statements with the print, without their names and without the proofs, among altered statements. Both said that they are the printed ones, with one exception: one family found that `eq_14_3` is formula (14.3) for integers $a,b,A,B,L$ only, and the print does not restrict these numbers. `eq_14_3_real` was written after this finding. No separate reader has compared it with the print.

### Section 14: formulas (14.6), (14.7) and (14.8), steps in the proof of Theorem 14.3

**Informal statement** (printed text):

> For $F\in\mathcal G$ let $F'\in\mathbb R^5$ be the vector of the corresponding vertex of $Q$. [...] So there is a linear form $\varepsilon'$ on $\mathbb R^5$ that defines the corresponding face of $Q$. This means that
> $\varepsilon'(F')=0$ if $\varepsilon(F)=0$, $\quad\varepsilon'(F')>0$ if $\varepsilon(F)>0\quad(F\in\mathcal G)$. (14.6)
>
> [...] There is a linear bijection $g$ from the space $\mathcal F^*$ of linear forms on $\mathcal F$ to $W$ such that $\varepsilon'$ is a positive multiple of $g(\varepsilon)$ for each $\varepsilon\in E$. (14.7)
>
> [...] Thus there is one number $\kappa$ with $e_{i-1}+e_{i+1}=\kappa e_i\ (1\le i\le m-2)$, $\ e_{i-2}+e_{i+2}=(\kappa^2-2)e_i\ (2\le i\le m-3)$. (14.8)
> [...] We have $\kappa\ne-1$. [...] For the rows we get (14.8) for the $f_i$, with a number $\kappa'\ne-1$.

**Status:** proved.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.eq_14_6` (file `UniquePolytopes/AsPrintedForms.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.eq_14_6 : UniquePolytopes.AsPrinted.Section14.Eq_14_6

def UniquePolytopes.AsPrinted.Section14.Eq_14_6 : Prop :=
∀ (m n : ℤ) (K : Finset (ℤ × ℤ)),
  UniquePolytopes.AsPrinted.Section14.Admissible m n K →
    ∀ (G : Finset UniquePolytopes.AsPrinted.Section14.Fn),
      UniquePolytopes.AsPrinted.Section14.Choice m n K G →
        ∀ (e : UniquePolytopes.AsPrinted.Section14.Fn ≃ₗ[ℝ] Fin 5 → ℝ) (P : Set (Fin 4 → ℝ))
          (p : UniquePolytopes.AsPrinted.Section14.Fn → Fin 4 → ℝ),
          UniquePolytopes.AsPrinted.Section14.IsPG G e P p →
            ∀ (Q : Set (Fin 4 → ℝ)),
              UniquePolytopes.AsPrinted.IsPolytope Q →
                ∀ (φ : UniquePolytopes.AsPrinted.FaceLattice P ≃o UniquePolytopes.AsPrinted.FaceLattice Q),
                  ∃ (q : UniquePolytopes.AsPrinted.Section14.Fn → Fin 4 → ℝ),
                    Set.BijOn q (↑G) (UniquePolytopes.AsPrinted.Vertices Q) ∧
                      (∀ F ∈ G, ∃ (A : UniquePolytopes.AsPrinted.FaceLattice P), ↑A = {p F} ∧ ↑(φ A) = {q F}) ∧
                        ∃ (ε' : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn → Module.Dual ℝ (Fin 5 → ℝ)),
                          UniquePolytopes.AsPrinted.Section14.Signs m n K (↑G)
                              (fun (F : UniquePolytopes.AsPrinted.Section14.Fn) ↦
                                UniquePolytopes.AsPrinted.lift (q F))
                              ε' ∧
                            ∀ (ε : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn),
                              ⇑ε ∈ UniquePolytopes.AsPrinted.Section14.E m n K →
                                (∀ y ∈ Q, 0 ≤ (ε' ε) (UniquePolytopes.AsPrinted.lift y)) ∧
                                  ∃ (A : UniquePolytopes.AsPrinted.FaceLattice P),
                                    ↑A = {x : Fin 4 → ℝ | x ∈ P ∧ ε (e.symm (UniquePolytopes.AsPrinted.lift x)) = 0} ∧
                                      ↑(φ A) = {y : Fin 4 → ℝ | y ∈ Q ∧ (ε' ε) (UniquePolytopes.AsPrinted.lift y) = 0}
```

```text
'UniquePolytopes.AsPrinted.Section14.eq_14_6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.eq_14_7` (file `UniquePolytopes/AsPrintedForms.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.eq_14_7 : UniquePolytopes.AsPrinted.Section14.Eq_14_7

def UniquePolytopes.AsPrinted.Section14.Eq_14_7 : Prop :=
∀ (m n : ℤ) (K : Finset (ℤ × ℤ)),
  UniquePolytopes.AsPrinted.Section14.Admissible m n K →
    ∀ (F' : UniquePolytopes.AsPrinted.Section14.Fn → Fin 5 → ℝ)
      (ε' : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn → Module.Dual ℝ (Fin 5 → ℝ)),
      UniquePolytopes.AsPrinted.Section14.Signs m n K (UniquePolytopes.AsPrinted.Section14.basic m n K) F' ε' →
        ∃ (g : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn ≃ₗ[ℝ] Module.Dual ℝ (Fin 5 → ℝ)),
          ∀ (ε : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn),
            ⇑ε ∈ UniquePolytopes.AsPrinted.Section14.E m n K → ∃ (c : ℝ), 0 < c ∧ ε' ε = c • g ε
```

```text
'UniquePolytopes.AsPrinted.Section14.eq_14_7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `UniquePolytopes.AsPrinted.Section14.eq_14_8` (file `UniquePolytopes/AsPrintedForms.lean`):

```lean
theorem UniquePolytopes.AsPrinted.Section14.eq_14_8 : UniquePolytopes.AsPrinted.Section14.Eq_14_8

def UniquePolytopes.AsPrinted.Section14.Eq_14_8 : Prop :=
∀ (m n : ℤ) (K : Finset (ℤ × ℤ)),
  UniquePolytopes.AsPrinted.Section14.Admissible m n K →
    ∀ (F' : UniquePolytopes.AsPrinted.Section14.Fn → Fin 5 → ℝ)
      (ε' : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn → Module.Dual ℝ (Fin 5 → ℝ)),
      UniquePolytopes.AsPrinted.Section14.Signs m n K (UniquePolytopes.AsPrinted.Section14.basic m n K) F' ε' →
        ∀ s₀ ∈ UniquePolytopes.AsPrinted.Section14.S m n K,
          (∃ (p : ℤ → Module.Dual ℝ (Fin 5 → ℝ)) (q : ℤ → Module.Dual ℝ (Fin 5 → ℝ)),
              UniquePolytopes.AsPrinted.Section14.Split m n K F' ε' s₀ p q) ∧
            ∀ (p q : ℤ → Module.Dual ℝ (Fin 5 → ℝ)),
              UniquePolytopes.AsPrinted.Section14.Split m n K F' ε' s₀ p q →
                (∃ (κ : ℝ), κ ≠ -1 ∧ UniquePolytopes.AsPrinted.Section14.Recurrence m p κ) ∧
                  ∃ (κ' : ℝ), κ' ≠ -1 ∧ UniquePolytopes.AsPrinted.Section14.Recurrence n q κ'
```

```text
'UniquePolytopes.AsPrinted.Section14.eq_14_8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.AsPrinted.Section14.Eq_14_6`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-eq-14-6), [`UniquePolytopes.AsPrinted.Section14.Admissible`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-admissible), [`UniquePolytopes.AsPrinted.FaceLattice`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-facelattice), [`UniquePolytopes.AsPrinted.lift`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-lift), [`UniquePolytopes.AsPrinted.Section14.Signs`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-signs), [`UniquePolytopes.AsPrinted.Section14.IsPG`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-ispg), [`UniquePolytopes.AsPrinted.Section14.Choice`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-choice), [`UniquePolytopes.AsPrinted.Section14.Fn`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.E`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-e), [`UniquePolytopes.AsPrinted.IsFace`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-isface), [`UniquePolytopes.AsPrinted.IsPolytope`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-ispolytope), [`UniquePolytopes.AsPrinted.Vertices`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-vertices), [`UniquePolytopes.AsPrinted.Section14.R`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-r-capital), [`UniquePolytopes.AsPrinted.Section14.ThreeCorners`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-threecorners), [`UniquePolytopes.AsPrinted.Section14.contacts`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-contacts), [`UniquePolytopes.AsPrinted.Section14.S`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-s), [`UniquePolytopes.AsPrinted.Section14.r`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-r), [`UniquePolytopes.AsPrinted.Section14.IsCentre`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-iscentre), [`UniquePolytopes.AsPrinted.Section14.w`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-w), [`UniquePolytopes.AsPrinted.Section14.ws`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-ws), [`UniquePolytopes.AsPrinted.Section14.Dl`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-dl), [`UniquePolytopes.AsPrinted.Section14.q`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-q), [`UniquePolytopes.AsPrinted.Section14.basic`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-basic), [`UniquePolytopes.AsPrinted.Section14.NoTwoProportional`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-notwoproportional), [`UniquePolytopes.AsPrinted.Section14.Extreme`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-extreme), [`UniquePolytopes.AsPrinted.Section14.ev`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-ev), [`UniquePolytopes.AsPrinted.Section14.Proportional`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-proportional), [`UniquePolytopes.AsPrinted.Section14.sigP`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-sigp), [`UniquePolytopes.AsPrinted.Section14.rhoP`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-rhop), [`UniquePolytopes.AsPrinted.Section14.sigM`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-sigm), [`UniquePolytopes.AsPrinted.Section14.rhoM`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-rhom), [`UniquePolytopes.AsPrinted.Section14.Eq_14_7`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-eq-14-7), [`UniquePolytopes.AsPrinted.Section14.Eq_14_8`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-eq-14-8), [`UniquePolytopes.AsPrinted.Section14.Recurrence`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-recurrence), [`UniquePolytopes.AsPrinted.Section14.Split`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-split), [`UniquePolytopes.AsPrinted.Section14.rhoMForm`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-rhomform), [`UniquePolytopes.AsPrinted.Section14.normSite`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-normsite), [`UniquePolytopes.AsPrinted.Section14.sigMForm`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-sigmform), [`UniquePolytopes.AsPrinted.Section14.rhoPForm`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-rhopform), [`UniquePolytopes.AsPrinted.Section14.sigPForm`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-sigpform), [`UniquePolytopes.AsPrinted.Section14.siteForm`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-siteform), [`UniquePolytopes.AsPrinted.Section14.oneFn`](VERIFY-DEFINITIONS.md#def-uniquepolytopes-asprinted-section14-onefn).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `Eq_14_6` is for each polytope $P(\mathcal G)$ with the two bijections of Theorem 14.3 (`IsPG`). The printed one, the convex hull of the points $F/\Lambda(F)$, is one of them, and `pg_exists` says that there is one. The form $\varepsilon'$ is non-negative on $Q$ and is $0$ on exactly the face of $Q$ that corresponds to the face of $P(\mathcal G)$ at which $\varepsilon$ is $0$.
- `Eq_14_7` and `Eq_14_8` are for all vectors $F'$ and forms $\varepsilon'$ that satisfy (14.6) for the basic functions. The paper has them for the vectors of a polytope $Q$ and says that the proof uses (14.6) only for the basic functions. So the Lean statements say more.
- In `Eq_14_8` the vectors $p_x\in R$ and $q_z\in T$ are given by the properties that Step 3 of the printed proof has for them (`Split`): they exist, and the formula holds for each choice of them. The numbers $\kappa$ and $\kappa'$ are not $-1$.
- `E_linear` says that each element of $E(\mathcal K)$ is a linear form, so "for each linear form in $E(\mathcal K)$" leaves out nothing.
- The Lean proofs take another order than the print. (14.7) comes from `RatPU.partA_proved`, whose proof follows the printed steps, and (14.8) then comes from (14.7), with $\kappa=\kappa'=2$. The printed order, first an unknown number and then the value $2$, is in `RatPU.chain` and `RatPU.two` (`Library/Rational/OnePlane.lean`).
- An AI system wrote these statements from the print, and the same system wrote the proofs. It then made 10 planted changes, each in one definition or statement, and with each of them a proof failed. Separate AI readers of two model families compared these statements with the print, without their names and without the proofs, among altered statements. Both said that they are the printed ones.
