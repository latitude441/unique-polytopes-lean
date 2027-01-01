/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LinkedCaps.Main
public import Library.CapsAllDims.Main
public import Library.NumberFields.Main
public import Library.FlagCounterexample.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorems 1.1, 1.2, 1.4 and 1.5 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

Objects. A d-polytope is the family of its vertices in R^d (IsPolytope: convex position, affine span R^d). A face is a set of vertices where a valid affine inequality is tight. CombEquiv v w: a bijection of the vertices carries faces to faces in both directions. ProjectivelyUnique v: each such bijection onto a polytope w is induced by an invertible linear map of R x R^d up to positive factors at the vectors (1, v_i).

types_of_sizes. Suppose that a property P of polytopes holds for polytopes with at least b vertices, for each b. Then the set of the vertex numbers of polytopes with P is not bounded, so it is infinite. Take a sequence of different numbers in this set and one polytope for each of them. Combinatorially equivalent polytopes have the same number of vertices, so no two members of the sequence are equivalent.

thm_main. The first part is `every_number_all_dim`. For d = 4 write N = 8 n + k with n >= 48 prime to 5 and k small, and take the polytope P_(n,T) of Theorem 3.4 with |T| = k: a free sum of two regular n-gons with 8 n - 2 n = 6 n forced caps and k optional caps. For d > 4 take d - 4 pyramids over such a polytope with N - (d - 4) vertices; a pyramid over a projectively unique polytope is projectively unique, and it has one more vertex and one more dimension. The second part follows from types_of_sizes, since N can be as large as we want.

thm_count. The theorem `count_dim` gives, for each eps > 0 and all large N, at least N^((E - eps) N) projectively unique d-polytopes with N vertices that are pairwise not equivalent, where E = d (floor(d/2) - 1). For d >= 4 we have floor(d/2) >= 2, so E >= d >= 4 >= 1. For N >= 1 the power N^x does not decrease when x grows, so N^((1 - eps) N) <= N^((E - eps) N). This is not the printed proof: the printed proof counts the polytopes P_(n,T), and `count_dim` counts other polytopes, with free sums of floor(d/2) polygons.

thm_field. The theorem `real_fields_many` gives, for each b, a projectively unique 4-polytope P with at least b vertices that has a realization over a subfield L of R if and only if K is contained in L. Its construction: there is an arithmetic system (Definition 10.1) with Q(Y) = K and N1 >= b (Proposition 11.2); its polytope is projectively unique, and it has a realization over L if and only if Y is contained in L (Theorem 10.2). Then use types_of_sizes.

flag_family. For the polytopes P(a, b), `acnode_family` says that they are projectively unique, `acn_not_pyramid` that they are not pyramids, and `acn_count` that f_03 + a b <= 4 (f_0 + f_3) + 102 a + 84 b + 1190. For a = b = k + 400 we have a b - 102 a - 84 b - 1190 = (k + 400)^2 - 186 (k + 400) - 1190 = k^2 + 614 k + 84410 > k. So f_03 + k < 4 (f_0 + f_3). The columns alone give more than k vertices.

thm_flag_a. The first part is flag_family. For the second part let C be a real number and b a natural number. Take flag_family with the number k = max(b, ceiling of C) (the ceiling is 0 if C < 0). The polytope has at least b vertices, and f_03 < 4 (f_0 + f_3) - k <= 4 (f_0 + f_3) - C. Then use types_of_sizes.

thm_flag_b. This is `flag_inequality`, with natural numbers in place of real numbers. Its proof is the printed one. Join the vertex i and the facet F if i is not on F. Since P is a 4-polytope that is not a pyramid, this graph is connected. Regard the coordinates of f_0 vectors and f_3 forms in C^5 as 5 (f_0 + f_3) unknowns. Take the f_03 incidence equations, 25 equations that fix five vectors which are a basis, and f_0 + f_3 - 1 equations that fix the values at the edges of a spanning tree. Since P is isolated over C, the given vectors and forms are the only solution where the polynomial h is not 0, so they are a component of dimension 0. By the height theorem 0 >= 5 (f_0 + f_3) - f_03 - 25 - (f_0 + f_3 - 1), which is the claim.

=== STATEMENTS
* thm_main : Let d >= 4. (1) For every natural number N >= 384 + (d - 4) there is a family of N points of R^d, indexed by 0, ..., N - 1, that is a polytope (convex position, affine span R^d) and projectively unique. (2) There is a sequence v_0, v_1, v_2, ... of finite families of points of R^d, each a projectively unique polytope, such that v_s and v_t are not combinatorially equivalent for s not equal to t.
  Reader verdict: FAITHFUL
* thm_count : Let d >= 4 and let eps > 0 be a real number. There is N0 such that for every natural number N >= N0 there are a natural number K with N^((1 - eps) N) <= K (a real power) and K families v_0, ..., v_(K-1) of N points of R^d, each a polytope and projectively unique, such that v_t and v_t' are not combinatorially equivalent for t not equal to t'.
  Reader verdict: FAITHFUL
* thm_field : Let K be a subfield of R that has finite dimension over Q. There is a sequence v_0, v_1, ... of finite families of points of R^4 such that each v_t is a polytope, is projectively unique, and has this property: for every subfield L of R, there is a polytope w (a finite family of points of R^4) that is combinatorially equivalent to v_t and has all coordinates in L if and only if K is contained in L. For s not equal to t, v_s and v_t are not combinatorially equivalent.
  Reader verdict: FAITHFUL
* thm_flag_a : (1) For every natural number k there is a finite family v of points of R^4 that is a polytope, is projectively unique, is not a pyramid (no facet contains all vertices but one) and satisfies f_03 + k < 4 (f_0 + f_3). (2) For every real number C there is a sequence v_0, v_1, ... of finite families of points of R^4, each a polytope, projectively unique and not a pyramid, for which the inequality 4 (f_0 + f_3) - C <= f_03 is false, such that v_s and v_t are not combinatorially equivalent for s not equal to t. Here f_0 is the number of the vertices, f_3 the number of the facets and f_03 the number of the pairs of a facet and a vertex on it.
  Reader verdict: FAITHFUL
* thm_flag_b : Let v be a finite family of points of R^4 that is a polytope, is not a pyramid and is isolated over C (ComplexIsolated). Then 4 (f_0 + f_3) - 24 <= f_03. ComplexIsolated says: for some choice of the affine forms of the facets (nonnegative at all vertices, 0 exactly on the facet) there is a complex polynomial h in the coordinates of the vectors and forms that is not 0 at the vectors (1, v_i) and these forms, and every system of complex vectors x'_i and forms a'_F in C^5 with a'_F(x'_i) = 0 for all i on F and with h not 0 is equivalent to the given one (one linear isomorphism and one factor for each vector and each form). Projective uniqueness is not assumed.
  Reader verdict: FAITHFUL
-/

/-! The printed forms of Theorems 1.1, 1.2, 1.4 and 1.5 of the paper "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" (labels thm:main, thm:count, thm:field, thm:flag).
All of them are short deductions from theorems: PT4.Lnk.every_number_all_dim, PT4.Dim.count_dim,
PT4.Arith.real_fields_many, PT4.Acn.acn_count with PT4.Acn.acnode_family and PT4.Acn.acn_not_pyramid, PT4FlagP.flag_inequality.

THE NOTIONS are those of the module Library.DimSix.Main. A d-polytope is the family of its vertices in R^d (`IsPolytope`: convex position,
affine span R^d). `CombEquiv`: a bijection of the vertices carries faces to faces in both directions; this is an isomorphism of the
face lattices. `ProjectivelyUnique`: EACH isomorphism onto the face lattice of a d-polytope is induced by a projective map that is
defined on the whole polytope (the labelled form of Section 2 of the paper). -/

namespace PL.U1

open PU6 (IsPolytope ProjectivelyUnique CombEquiv)

/-- A sequence of pairwise inequivalent polytopes from polytopes with arbitrarily many vertices.
HAND PROOF. The set of the vertex numbers is not bounded, so it is infinite, and it has an injective enumeration. Combinatorially
equivalent polytopes have the same number of vertices. -/
theorem types_of_sizes {d : ℕ} (P : ∀ V : Type, Fintype V → (V → Fin d → ℝ) → Prop)
    (h : ∀ b : ℕ, ∃ (V : Type) (fV : Fintype V) (v : V → Fin d → ℝ), b ≤ Nat.card V ∧ P V fV v) :
    ∃ (V : ℕ → Type) (fV : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin d → ℝ), (∀ t, P (V t) (fV t) (v t)) ∧
      ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) := by
  choose V fV v hb hP using h
  have inf : (Set.range fun b => Nat.card (V b)).Infinite := by
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨B, hB⟩
    have h1 : Nat.card (V (B + 1)) ≤ B := hB ⟨B + 1, rfl⟩
    have h2 := hb (B + 1)
    omega
  let e := inf.natEmbedding
  choose b hbe using fun t => (e t).2
  refine ⟨fun t => V (b t), fun t => fV (b t), fun t => v (b t), fun t => hP _, ?_⟩
  rintro s t hst ⟨σ, -⟩
  have h1 : Nat.card (V (b s)) = Nat.card (V (b t)) := Nat.card_congr σ
  exact hst (e.injective (Subtype.ext ((hbe s).symm.trans (h1.trans (hbe t)))))

/-- **Theorem 1.1** (thm:main). Let d >= 4. For each N >= 384 + (d - 4) there is a projectively unique
d-polytope with exactly N vertices. Hence there are infinitely many combinatorial types of projectively unique d-polytopes.
HAND PROOF. The first part is the theorem `PT4.Lnk.every_number_all_dim`: for N >= 384 write N = 8 n + k with n >= 48 prime
to 5 and k <= 15, take P_{n,T} with |T| = k, and take d - 4 pyramids. The second part: polytopes with different numbers of vertices
have different types.
FIDELITY. As printed. "Exactly N vertices": the family has the index set Fin N, and its points are different, since they are in convex
position. "Infinitely many types": a sequence of such polytopes, no two of them combinatorially equivalent. -/
theorem thm_main (d : ℕ) (hd : 4 ≤ d) :
    (∀ N : ℕ, 384 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v) ∧
    ∃ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin d → ℝ), (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧
      ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) := by
  refine ⟨fun N hN => PT4.Lnk.every_number_all_dim d hd N hN,
    types_of_sizes (fun _ _ v => IsPolytope v ∧ ProjectivelyUnique v) fun b => ?_⟩
  obtain ⟨v, hv⟩ := PT4.Lnk.every_number_all_dim d hd (384 + (d - 4) + b) (by omega)
  exact ⟨_, inferInstance, v, by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega, hv⟩

/-- **The first count of Section 7**: Theorem 1.2 with the exponent 1 in place of 4. Let d >= 4 and eps > 0. For all sufficiently large N there are at least
N^((1 - eps) N) projectively unique d-polytopes with exactly N vertices, no two of them combinatorially equivalent.
HAND PROOF. The theorem `PT4.Dim.count_dim` gives N^((E - eps) N) of them for all large N, with E = d ([d/2] - 1). For
d >= 4 we have [d/2] >= 2, so E >= 4 >= 1, and for N >= 1 the power N^x grows with x.
FIDELITY. As printed. The power is the real power, K is the number of the polytopes in the list v. The proof is not the printed one:
the printed proof counts the polytopes P_{n,T}; the theorem uses other polytopes and gives more. -/
theorem thm_count (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((1 - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ t t', t ≠ t' → ¬ CombEquiv (v t) (v t') := by
  obtain ⟨N0, h⟩ := PT4.Dim.count_dim d hd ε hε
  refine ⟨N0 + 1, fun N hN => ?_⟩
  obtain ⟨K, v, h1, h2, h3⟩ := h N (by omega)
  refine ⟨K, v, le_trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) ?_) h1, h2, h3⟩
  have d4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have k2 : (2 : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d / 2)
  have e1 : (1 : ℝ) ≤ (d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) := by nlinarith
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)

/-- **Theorem 1.4** (thm:field). Let K be a real number field (a subfield of R of finite degree over Q).
There are infinitely many combinatorial types of projectively unique 4-polytopes P such that for each subfield L of R, the polytope P
has a realization over L (a polytope with the same face lattice whose vertices have all their coordinates in L) if and only if K is
contained in L.
HAND PROOF. The theorem `PT4.Arith.real_fields_many` gives for each b such a polytope with at least b vertices. Polytopes with
different numbers of vertices have different types.
FIDELITY. As printed. "Infinitely many types": a sequence of such polytopes, no two of them combinatorially equivalent. -/
theorem thm_field (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) :
    ∃ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ),
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t) ∧
        ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), IsPolytope w ∧ CombEquiv (v t) w ∧ ∀ i j, w i j ∈ L) ↔ K ≤ L) ∧
      ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) :=
  types_of_sizes (fun _ _ v => IsPolytope v ∧ ProjectivelyUnique v ∧
    ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), IsPolytope w ∧ CombEquiv v w ∧ ∀ i j, w i j ∈ L) ↔ K ≤ L)
    fun b => PT4.Arith.real_fields_many K hK b

/-- f_0: the number of the vertices -/
noncomputable def f0 {ι : Type} (_ : ι → Fin 4 → ℝ) : ℕ := Nat.card ι
/-- f_3: the number of the facets -/
noncomputable def f3 {ι : Type} (v : ι → Fin 4 → ℝ) : ℕ := Nat.card (PT4Fin.Fct v)
/-- f_03: the number of the pairs of a facet and a vertex on it -/
noncomputable def f03 {ι : Type} (v : ι → Fin 4 → ℝ) : ℕ := Nat.card {p : PT4Fin.Fct v × ι // p.2 ∈ p.1.1}

/-- the family P(k + 400, k + 400): many vertices, and f_03 + k < 4 (f_0 + f_3)
HAND PROOF. For P(a, b) the theorem `PT4.Acn.acn_count` says f_03 + a b <= 4 (f_0 + f_3) + 102 a + 84 b + 1190. With
a = b = k + 400 we have a b - 186 a - 1190 = k^2 + 614 k + 84410 > k. The columns alone give 17 a + 102 vertices. -/
theorem flag_family (k : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), k ≤ Nat.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧
    ¬ PT4FlagP.IsPyramid v ∧ f03 v + k < 4 * (f0 v + f3 v) := by
  refine ⟨_, Fintype.ofFinite _, PT4.Acn.acn (k + 400) (k + 400), ?_, (PT4.Acn.acnode_family _ _).1, (PT4.Acn.acnode_family _ _).2,
    PT4.Acn.acn_not_pyramid _ _, ?_⟩
  · have h1 := Nat.card_le_card_of_injective (Sum.inl : ZMod (PT4.Arith.nn (17 * (k + 400) + 1) ∅) → PT4.Arith.Vtx (PT4.Acn.Gi (k + 400) (k + 400)) (17 * (k + 400) + 1) (14 * (k + 400) + 1) ∅)
      Sum.inl_injective
    rw [Nat.card_zmod] at h1
    have h2 : k ≤ PT4.Arith.nn (17 * (k + 400) + 1) ∅ := by simp only [PT4.Arith.nn]; omega
    exact h2.trans h1
  · have h := PT4.Acn.acn_count (k + 400) (k + 400)
    have e : (k + 400) * (k + 400) = k * k + 800 * k + 160000 := by ring
    rw [e] at h
    have := Nat.zero_le (k * k)
    unfold f03 f0 f3
    omega

/-- **Theorem 1.5 (a)** (thm:flag, flag:false). (1) For each integer k >= 0 there is a projectively unique
4-polytope that is not a pyramid and has f_03 + k < 4 (f_0 + f_3). (2) For each real constant C (C = 24 is the inequality (1.1) of the
paper) the inequality f_03 >= 4 (f_0 + f_3) - C fails for infinitely many types of projectively unique 4-polytopes that are not pyramids.
HAND PROOF. (1) is `flag_family`. (2) For a given b take k = max(b, [C] + 1) there; the polytope has at least b vertices and
f_03 < 4 (f_0 + f_3) - k <= 4 (f_0 + f_3) - C. So there are such polytopes with arbitrarily many vertices, and polytopes with
different numbers of vertices have different types.
FIDELITY. As printed; "every other constant in place of 24" is read as every real constant. `PT4FlagP.IsPyramid`: some facet contains
all vertices but one. -/
theorem thm_flag_a :
    (∀ k : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧
      f03 v + k < 4 * (f0 v + f3 v)) ∧
    ∀ C : ℝ, ∃ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ),
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t) ∧ ¬ PT4FlagP.IsPyramid (v t) ∧
        ¬ ((4 : ℝ) * (f0 (v t) + f3 (v t)) - C ≤ f03 (v t))) ∧
      ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) := by
  refine ⟨fun k => ?_, fun C => types_of_sizes (fun _ _ v => IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧
    ¬ ((4 : ℝ) * (f0 v + f3 v) - C ≤ f03 v)) fun b => ?_⟩
  · obtain ⟨V, fV, v, -, h⟩ := flag_family k
    exact ⟨V, fV, v, h⟩
  · obtain ⟨V, fV, v, h0, h1, h2, h3, h4⟩ := flag_family (max b ⌈C⌉₊)
    refine ⟨V, fV, v, le_trans (le_max_left _ _) h0, h1, h2, h3, ?_⟩
    have h5 : ((max b ⌈C⌉₊ : ℕ) : ℝ) ≥ C := le_trans (Nat.le_ceil C) (by exact_mod_cast le_max_right _ _)
    have h6 : (f03 v : ℝ) + ((max b ⌈C⌉₊ : ℕ) : ℝ) < 4 * (f0 v + f3 v) := by exact_mod_cast h4
    intro h7
    linarith

/-- **Theorem 1.5 (b)** (flag:iso). A 4-polytope that is not a pyramid and is isolated over C satisfies
f_03 >= 4 (f_0 + f_3) - 24. HAND PROOF. This is the theorem `PT4FlagP.flag_inequality`; its proof is the printed one (a spanning
tree of the graph of the non-incident pairs, and the height theorem for f_03 + 25 + (f_0 + f_3 - 1) equations in 5 (f_0 + f_3) unknowns).
FIDELITY. `PT4FlagP.ComplexIsolated` is Definition 12.1 of the paper (def:iso): one choice of the forms of the facets, a complex
polynomial h in the coordinates of vectors and forms that is not 0 at the vertices and these forms, and each complex system with
h /= 0 is equivalent to them. The paper says "the form a_F", which is unique up to a positive factor; the Lean text says "for some
choice of the forms". This is the weaker demand, so the Lean theorem covers the printed one. Projective uniqueness is not assumed. -/
theorem thm_flag_b {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hnp : ¬ PT4FlagP.IsPyramid v)
    (hiso : PT4FlagP.ComplexIsolated v) : (4 : ℝ) * (f0 v + f3 v) - 24 ≤ f03 v := by
  have h := PT4FlagP.flag_inequality v hv hnp hiso
  have h' : 4 * (f0 v + f3 v) ≤ f03 v + 24 := by
    unfold f0 f3 f03
    rw [Nat.card_eq_fintype_card (α := ι)]
    exact h
  have : (4 : ℝ) * (f0 v + f3 v) ≤ f03 v + 24 := by exact_mod_cast h'
  linarith

end PL.U1

#print axioms PL.U1.thm_main
#print axioms PL.U1.thm_count
#print axioms PL.U1.thm_field
#print axioms PL.U1.thm_flag_a
#print axioms PL.U1.thm_flag_b
