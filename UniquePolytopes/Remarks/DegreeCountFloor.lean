/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.DegreeCount

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The degree of the common least field for `k = ⌊c₀ ε N⌋`

Place: "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", the text after Proposition 11.7.

=== PRINTED TEXT
Here the bound for $N$ depends only on $\varepsilon$, and not on $k$. For $k=\lfloor c_0\varepsilon N\rfloor$ the degree is more than $2^{c_0\varepsilon N-1}$. With $\varepsilon=1$ this gives, for every sufficiently large $N$, a projectively unique $4$-polytope
with exactly $N$ vertices whose least field of realization has degree more than $2^{c_0N-1}$.

=== HAND PROOF
Let c_0 be the number of Proposition 11.7 (`degree_count`), let 0 < ε <= 1, and let N be at least the bound N_0(ε) of the proposition. The field Q(2^(1/2^k)) has degree 2^k over Q, because x^(2^k) - 2 is irreducible by the criterion of Eisenstein (`finrank_two`).
Let k = floor(c_0 ε N). Then k <= c_0 ε N, so the proposition applies to this k: at least N^((4-ε)N) types with exactly N vertices have the least field Q(2^(1/2^k)). Also k > c_0 ε N - 1, so the degree 2^k is more than 2^(c_0 ε N - 1).
For the last sentence take ε = 1 and N >= 1. The number of types is at least N^(3N) > 0, so there is one such polytope.

=== FIDELITY
`degree_count_floor` has one number c_0 for all its parts. The bound N0 is chosen after ε and before N and k.
Part 1 is Proposition 11.7 with its last sentence (the degree is 2^k). Part 2 is the second printed sentence: k is floor(c_0 ε N), K is the field Q(2^(1/2^k)) with the real root, K has degree 2^k over Q, this is more than 2^(c_0 ε N - 1), and K is the least field of realization of
at least N^((4-ε)N) pairwise inequivalent projectively unique 4-polytopes with exactly N vertices. Part 3 is the third printed sentence with the same c_0, and it names the field also.
"Least field of realization K" is: for each subfield L of the real numbers there is a realization over L if and only if K ≤ L. `⌊x⌋₊` is the floor of a real number x >= 0 as a natural number. The number of types is given by a list of n polytopes, no two of them combinatorially equivalent, with N^((4-ε)N) <= n.
There is no hypothesis beyond the printed ones, and no difference in strength is known.
-/

namespace UniquePolytopes.PrintedForms

open Module IntermediateField

/-- The real field `ℚ(2^(1/2^k))`. -/
noncomputable def rootField (k : ℕ) : Subfield ℝ := ℚ⟮(2 : ℝ) ^ (1 / 2 ^ k : ℝ)⟯.toSubfield

/-- There are at least `N^((4-ε)N)` combinatorial types of projectively unique `4`-polytopes with exactly `N` vertices and with the least field of realization `K`. -/
def ManyTypes (ε : ℝ) (N : ℕ) (K : Subfield ℝ) : Prop :=
  ∃ (n : ℕ) (V : Fin n → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ n ∧
    (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ Fintype.card (V t) = N ∧
      ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ K ≤ L) ∧
    ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t')

/-- **Proposition 11.7 and the text after it**, with one number `c₀`: the types for each `k ≤ c₀ ε N`, the degree for `k = ⌊c₀ ε N⌋`, and one polytope for `ε = 1`. -/
theorem degree_count_floor : ∃ c₀ : ℝ, 0 < c₀ ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (∀ k : ℕ, (k : ℝ) ≤ c₀ * ε * N → ManyTypes ε N (rootField k) ∧ finrank ℚ (rootField k) = 2 ^ k) ∧
      ∀ k : ℕ, k = ⌊c₀ * ε * N⌋₊ → ManyTypes ε N (rootField k) ∧ finrank ℚ (rootField k) = 2 ^ k ∧
        (2 : ℝ) ^ (c₀ * ε * N - 1) < finrank ℚ (rootField k)) ∧
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k : ℕ, k = ⌊c₀ * N⌋₊ →
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), Challenge.IsPolytope v ∧ Challenge.ProjectivelyUnique v ∧ Fintype.card V = N ∧
        (∀ L : Subfield ℝ, Challenge.HasRealizationOver v L ↔ rootField k ≤ L) ∧
        finrank ℚ (rootField k) = 2 ^ k ∧ (2 : ℝ) ^ (c₀ * N - 1) < finrank ℚ (rootField k) := by
  obtain ⟨c₀, h0, main⟩ := Strength.degree_count
  have deg : ∀ k, finrank ℚ (rootField k) = 2 ^ k := Strength.finrank_two
  have large : ∀ x : ℝ, (2 : ℝ) ^ (x - 1) < finrank ℚ (rootField ⌊x⌋₊) := fun x => by
    have := Nat.lt_floor_add_one x
    rw [deg, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  refine ⟨c₀, h0, fun ε hε h1 => ?_, ?_⟩
  · obtain ⟨N0, hN0⟩ := main ε hε h1
    refine ⟨N0, fun N hN => ⟨fun k hk => ⟨hN0 N hN k hk, deg k⟩, ?_⟩⟩
    rintro k rfl
    exact ⟨hN0 N hN _ (Nat.floor_le (by positivity)), deg _, large _⟩
  · obtain ⟨N0, hN0⟩ := main 1 one_pos le_rfl
    refine ⟨max N0 1, fun N hN => ?_⟩
    obtain ⟨hN, hN'⟩ := max_le_iff.1 hN
    rintro k rfl
    have N1 : (0 : ℝ) < N := by exact_mod_cast hN'
    obtain ⟨n, V, fV, v, hn, h, -⟩ := hN0 N hN ⌊c₀ * N⌋₊ (by rw [mul_one]; exact Nat.floor_le (by positivity))
    have n0 : 0 < n := by exact_mod_cast (Real.rpow_pos_of_pos N1 _).trans_le hn
    obtain ⟨p1, p2, p3, p4⟩ := h ⟨0, n0⟩
    exact ⟨V ⟨0, n0⟩, fV _, v ⟨0, n0⟩, p1, p2, p3, p4, deg _, large _⟩

end UniquePolytopes.PrintedForms
