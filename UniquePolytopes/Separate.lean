/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.FieldCountFour
public import UniquePolytopes.Remarks.CountFour

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Many types over each real number field, and Theorem 1.2

Printed: Proposition 11.6 and Theorem 1.2, "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

These two theorems are in a file of their own, because their proofs use the module `Remarks/ManyTypesPerField.lean`, and this module has a name that the module `Remarks/ComplexFamily.lean`
uses too. So the two modules cannot be imported together.

HAND PROOF of Theorem 1.2. (The full text is in the first comment of `Remarks/CountFour.lean`.) For `d = 4` take `K = ℚ` in Proposition 11.6. For `d > 4` take `d - 4` pyramids over the 4-polytopes with `N - (d - 4)` vertices, and use Lemma 2.1 (a) and (b).

HAND PROOF of Proposition 11.6. (The full text is in the first comment of `Remarks/FieldCountFour.lean`.) We can assume `ε ≤ 1`. Put `η = ε/100`, `r = ⌊N^(1/2 - η)⌋` and `s = ⌊√N⌋ + 1`. There is a host polytope of dimension 4 with the least field `K` that has at least `N`
free squares and at most `a + 240 N^(1-η)` vertices, where `a` depends only on `K`. Into each free square one can put any one of at least `r^(8 - ε/10)` caps, independently of the other squares, and the polytope stays projectively unique with the least field
`K`. Let `B` be the number of the vertices of the host, and fill `M = N - B` squares. Then each polytope has exactly `N` vertices, and `M ≥ (1-η) N` for large `N`. The number of the choices is at least
`r^((8 - ε/10) M) ≥ N^((4 - ε/2) N)`. A projective map between two of these polytopes is fixed by the images of eight vertices, so at most `N^8` choices have one combinatorial type. So there are at least `N^((4 - ε/2) N - 8) ≥ N^((4-ε) N)` types for all large `N`.

FIDELITY of Theorem 1.2. Printed: "Let d ≥ 4 and ε > 0. For all sufficiently large N there are at least N^((4-ε)N) projectively unique d-polytopes with exactly N vertices, no two of them combinatorially equivalent." `count_four` states this. It is `Theorem_1_2` of `Challenge.lean`; the last line of this file checks it. A reader who saw only the Lean statement, and a comparison of that reading with the print, gave the word SAME.

FIDELITY of Proposition 11.6. Printed: "Let K be a real number field and let ε > 0. For all sufficiently large N there are at least N^((4-ε)N) combinatorial types of projectively unique 4-polytopes with exactly N vertices and with the least field of realization K."
Lean states this. The types are a list of `k ≥ N^((4-ε)N)` polytopes, no two of them combinatorially equivalent. A real number field is a subfield of `ℝ` of finite degree over `ℚ`. "The least field is `K`" says: for each subfield `L` of `ℝ` there is a
realization over `L` if and only if `K ≤ L`.

STATEMENTS.
* `field_count_four` : the statement of `UniquePolytopes.Strength.field_count_four`, word for word.
* `count_four` : the statement of `UniquePolytopes.Strength.count_four`, word for word.
-/

namespace UniquePolytopes

/-- **Proposition 11.6.** For each real number field `K` and each `ε > 0` there are, for all large `N`, at least `N^((4-ε)N)` projectively unique 4-polytopes with exactly `N` vertices and the least field `K`, no two of them combinatorially equivalent. -/
theorem field_count_four (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (k : ℕ) (V : Fin k → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ Fintype.card (V t) = N ∧
        ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ K ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') :=
  Strength.field_count_four K hK ε hε

/-- **Theorem 1.2.** Let `d ≥ 4` and `ε > 0`. For all sufficiently large `N` there are at least `N ^ ((4 - ε) N)` projectively unique `d`-polytopes with exactly `N` vertices, no two of them combinatorially equivalent. The proof is the printed one. -/
theorem count_four (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ ∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t') :=
  Strength.count_four d hd ε hε

example : Challenge.Theorem_1_2 := count_four

end UniquePolytopes
