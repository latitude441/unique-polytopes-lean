/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 1: for d ≥ 76 the numbers of vertices follow from published results

## Hand proof

The proof is the one of the part "Earlier bounds in high dimensions" at the end of Section 7, with the steps written out. `Occurs d e` says that there is a projectively unique d-polytope with d + 1 + e vertices; the number e is the excess.

1. `Occurs.pyramid`. A pyramid over a projectively unique polytope is projectively unique (Lemma 2.1 (a), proved in the library). It adds one dimension and one vertex, so it keeps the excess.

2. `Occurs.sum`. The vertex sum of a d-polytope P at v_a and a d'-polytope P' at w_b: put P into ℝ^d × {w_b} and P' into {v_a} × ℝ^d'. The two affine subspaces meet in the point (v_a, w_b) only. By McMullen's Theorem 5.2 this is a
projectively unique (d+d')-polytope. It has one vertex less than P and P' together, so the excess is the sum of the two excesses.

3. `product_unique`, `Occurs.product`. The product of simplices of dimensions a and b is projectively unique; it has dimension a + b and (a+1)(b+1) vertices, so the excess is ab. This is proved here and not cited. The vertex vectors are
x_ij = (e_i, f_j), where f_j is 0 or a unit vector. The forms D_i (the i-th coordinate of the first factor) and B_j (1 at the vertices with the second name j and 0 at the others) define faces. Let x'_ij be the vectors of a polytope Q of the same
type. Then Q has forms D'_i, B'_j with the same zeros. These are a + b + 2 forms on a space of dimension a + b + 1, so there is a relation ∑ c_i D'_i = ∑ e_j B'_j that is not trivial. At x'_ij it says c_i D'_i(x'_ij) = e_j B'_j(x'_ij), and
both forms are positive there. So c_i and e_j have the same sign for all i and j, and none is 0. We can assume that all are positive. The linear map with the coordinates c_i D'_i and e_j B'_j (j ≠ 0) carries x'_ij to a positive multiple of x_ij. It
is onto, because the x_ij span, so it is bijective.

4. `small`. For (a,b) = (0,0), (1,1), (1,2), (1,3), (2,2), (2,3), (2,4), (3,3), (2,5), (3,4) the products have the excesses 0, 1, 2, 3, 4, 6, 8, 9, 10, 12 and a dimension at most 7. McMullen's polytopes for (2,3), (2,4), (3,4) have the excesses
5, 7, 11 and a dimension at most 7. By 1 each excess from 0 to 12 occurs in dimension 7.

5. `sums_of_small`. By 2 and induction each excess from 0 to 12k occurs in dimension 7k. So each excess up to 83 occurs in dimension 49, and by 1 in each dimension from 49 on.

6. The polytopes of Adiprasito and Ziegler for d = 69 have 12(n+1) + 129 vertices, so the excesses are 83, 95, 107, … A vertex sum with a polytope of step 4 with an excess at most 11 gives each excess from 83 on in dimension 76. By 1 it occurs in
each dimension d ≥ 76.

So for d ≥ 76 each number N ≥ d + 17 occurs (`every_number_of_published`). Theorem 1.1 has N ≥ 384 + (d - 4), and Remark 1.3 (a) has N ≥ d + 17 (`large_dimension`).

## Fidelity statement

Printed (Section 1): "For d ≥ 76 the statement on the numbers of vertices in Theorem 1.1 also follows from results of Adiprasito and Ziegler and of McMullen, and we claim no novelty there." The part "Earlier bounds in high dimensions" at the end of Section 7 has the steps, and there:
"Theorem 1.1 needs only the excesses ≥ 379. Remark 1.3 (a) follows for d ≥ 76 in a similar way, with vertex sums of the small polytopes for the smaller excesses". The excess of a d-polytope with N vertices is N - d - 1.
The two conclusions on the numbers of vertices are `large_dimension`. An excess ≥ 83 is a number N ≥ d + 84, so it is in the second half of this theorem. The theorems on the steps in this file say that some projectively unique polytope has the dimension and the excess of the step.
The module `Constructions` has the steps for the product, the pyramid and the vertex sum themselves, and the sentence on the excesses ≥ 83.

The published results are three named hypotheses. Each one is a definition of a proposition, and none is an axiom.

* `AdiprasitoZiegler_Theorem_II`. K. A. Adiprasito, G. M. Ziegler, Many projectively unique polytopes, Invent. Math. 199 (2015), 581-652, Theorem II (read in arXiv 1212.5812): "For each d ≥ 69, there exists an infinite family of distinct
d-dimensional polytopes PCCTP_d[n], n ≥ 1, with 12(n+1) + 60 + d vertices, all of which are projectively unique." Lean: for each d ≥ 69 and each n ≥ 1 there is a projectively unique d-polytope with this number of vertices.
* `McMullen_Theorem_5_2`. P. McMullen, Constructions for projectively unique polytopes, Discrete Math. 14 (1976), 347-358, Theorem 5.2 (read at the source, p. 355): "A vertex sum of two projectively unique polytopes is projectively unique." The vertex sum of P and Q at a vertex of P and a vertex of Q is the convex
hull of copies of P and Q whose affine spans meet in exactly one point, and this point is the chosen vertex of both copies. Its dimension is the sum of the two dimensions.
Lean: `IsVertexSum` is this definition with injective affine maps for the copies, and the vertices of the sum are those of P and those of Q without the chosen one.
* `McMullen_Section_6`. The same article, Section 6 (read at the source, pp. 356-357): for prisms P_i of dimension d_i over (d_i - 1)-simplices F_i the subdirect product is projectively unique; it has d_1 ... d_k + d_1 + ... + d_k vertices and the
dimension d_1 + ... + d_k. The hypothesis is the case k = 2. So for a, b ≥ 2 there is a projectively unique polytope with a+b+ab vertices and dimension a+b.

The last two hypotheses were compared with the article of McMullen, and they agree with it.

Lean states: from the three hypotheses, for each d ≥ 76, the statement on the numbers of vertices in Theorem 1.1 and Remark 1.3 (a). The dimension 7 for the pieces of excess at most 12, and so the number 76, is as in the printed remark. The facts of
McMullen on pyramids (Theorem 3.1) and on products of simplices (Theorems 3.3 and 5.1) are proved and not assumed. The words "we claim no novelty" are not a mathematical claim.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
The readers saw earlier wordings of the remark. The two conclusions on the numbers of vertices are the same in the final print.
* `large_dimension` : SAME, from the three published theorems that are its hypotheses.
* `every_number_of_published` : the second half of `large_dimension`, from the same three hypotheses.
* `prodVec_hpu` : DIFFERENT: a step on products of two simplices. The paper does not print it, so `CLAIMS.tsv` does not list it. It does not replace `McMullen_Section_6`: it has (a+1)(b+1) vertices, not a+b+ab.
A reader compared the steps with the paragraph in the same way.
* `Occurs.product` : WEAKER: missing is that the polytope is the product of two simplices; it says only that some projectively unique polytope has this dimension and excess.
* `Occurs.pyramid` : WEAKER: missing is that the pyramid over the given polytope is projectively unique; only that the excess occurs again in the next dimension.
* `Occurs.sum` : WEAKER: missing is that the vertex sum is projectively unique; that is the hypothesis `McMullen_Theorem_5_2`, and only dimensions and excesses of some polytope add.
* `small` : STRONGER: each excess from 0 to 12, in dimension exactly 7.
-/

namespace UniquePolytopes.Text

open Module
open PU6 (IsPolytope IsFace IsCombIso ProjectivelyUnique)

/-! ## The published results -/

/-- Adiprasito and Ziegler, Invent. Math. 199 (2015), Theorem II. -/
def AdiprasitoZiegler_Theorem_II : Prop :=
  ∀ d : ℕ, 69 ≤ d → ∀ n : ℕ, 1 ≤ n → ∃ v : Fin (12 * (n + 1) + 60 + d) → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v

/-- `u` is a vertex sum of `v` at the vertex `a` and `w` at the vertex `b`: `u` lists the vertices of copies of `v` and `w` whose affine spans meet exactly in the point that is the vertex `a` of the first copy and the vertex `b` of the second copy. -/
def IsVertexSum {ι κ : Type} {d e : ℕ} (v : ι → Fin d → ℝ) (a : ι) (w : κ → Fin e → ℝ) (b : κ) (u : ι ⊕ {j : κ // j ≠ b} → Fin (d + e) → ℝ) : Prop :=
  ∃ (A : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + e) → ℝ)) (B : (Fin e → ℝ) →ᵃ[ℝ] (Fin (d + e) → ℝ)), Function.Injective A ∧ Function.Injective B ∧
    A (v a) = B (w b) ∧ Set.range A ∩ Set.range B = {A (v a)} ∧ (∀ i, u (.inl i) = A (v i)) ∧ ∀ j, u (.inr j) = B (w j.1)

/-- McMullen, Discrete Math. 14 (1976), Theorem 5.2: a vertex sum of projectively unique polytopes is a projectively unique polytope, and its dimension is the sum of the two dimensions. -/
def McMullen_Theorem_5_2 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (d e : ℕ), 1 ≤ d → 1 ≤ e → ∀ (v : ι → Fin d → ℝ) (w : κ → Fin e → ℝ),
    IsPolytope v → ProjectivelyUnique v → IsPolytope w → ProjectivelyUnique w →
    ∀ (a : ι) (b : κ) (u : ι ⊕ {j : κ // j ≠ b} → Fin (d + e) → ℝ), IsVertexSum v a w b u → IsPolytope u ∧ ProjectivelyUnique u

/-- McMullen, Discrete Math. 14 (1976), Section 6: for `a, b ≥ 2` a projectively unique polytope of dimension `a + b` with `a + b + a b` vertices. -/
def McMullen_Section_6 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∃ v : Fin (a + b + a * b) → Fin (a + b) → ℝ, IsPolytope v ∧ ProjectivelyUnique v

/-! ## The excess -/

/-- There is a projectively unique `d`-polytope with `d + 1 + e` vertices. -/
def Occurs (d e : ℕ) : Prop := ∃ v : Fin (d + 1 + e) → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v

theorem occurs_of {d e N : ℕ} (hN : N = d + 1 + e) (h : ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v) : Occurs d e := by
  subst hN; exact h

theorem Occurs.number {d e N : ℕ} (h : Occurs d e) (hN : N = d + 1 + e) : ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v := by
  subst hN; exact h

/-- Other names of the vertices. -/
theorem relabel {ι ι' : Type} {d : ℕ} {v : ι → Fin d → ℝ} (s : ι' ≃ ι) (h : IsPolytope v ∧ ProjectivelyUnique v) :
    IsPolytope (v ∘ s) ∧ ProjectivelyUnique (v ∘ s) := by
  refine ⟨⟨by rw [s.surjective.range_comp]; exact h.1.1, h.1.2.comp_embedding s.toEmbedding⟩, ?_⟩
  intro κ _ w hw σ hσ
  have face : ∀ Z : Set ι, IsFace (v ∘ s) (s ⁻¹' Z) ↔ IsFace v Z := by
    intro Z
    constructor
    · rintro ⟨b, a, h1, h2⟩
      refine ⟨b, a, fun i => by simpa using h1 (s.symm i), Set.ext fun i => ?_⟩
      have := Set.ext_iff.1 h2 (s.symm i)
      simpa using this
    · rintro ⟨b, a, h1, h2⟩
      exact ⟨b, a, fun i => h1 (s i), Set.ext fun i => Set.ext_iff.1 h2 (s i)⟩
  obtain ⟨g, k, hg⟩ := h.2 κ w hw (s.symm.trans σ) fun Z => by
    rw [← face, hσ, Equiv.coe_trans, Set.image_comp, Equiv.image_eq_preimage_symm s.symm, Equiv.symm_symm]
  exact ⟨g, k ∘ s, fun i => by simpa using hg (s i)⟩

theorem occurs_of_type {ι : Type} [Fintype ι] {d e : ℕ} {v : ι → Fin d → ℝ} (h : IsPolytope v ∧ ProjectivelyUnique v) (c : Fintype.card ι = d + 1 + e) : Occurs d e :=
  occurs_of c ⟨_, relabel (Fintype.equivFin ι).symm h⟩

/-- The pyramid with the apex (0, …, 0, 1) is a pyramid. -/
theorem pyr_over {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : PL.U1.IsPyramidOver v (PT4.G.pyr v) := by
  let A : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) := LinearMap.snd ℝ ℝ _ ∘ₗ PT4.G.up d ∘ₗ LinearMap.inr ℝ ℝ _
  have hA : ∀ x, A x = Fin.snoc (α := fun _ => ℝ) x 0 := fun x => rfl
  refine ⟨A.toAffineMap, fun x y h => funext fun j => ?_, fun i => rfl, ?_⟩
  · have := congrFun (show A x = A y from h) j.castSucc
    rw [hA, hA] at this
    simpa using this
  · rintro ⟨x, hx⟩
    have := congrFun (show A x = _ from hx) (Fin.last d)
    rw [hA] at this
    simp [PT4.G.pyr] at this

/-- A pyramid keeps the excess. -/
theorem Occurs.pyramid {d e : ℕ} (h : Occurs d e) : Occurs (d + 1) e := by
  obtain ⟨v, h1, h2⟩ := h
  exact occurs_of_type (PL.U1.lem_pyramid_a h1 h2 (pyr_over v)) (by rw [Fintype.card_option, Fintype.card_fin]; ring)

theorem Occurs.up {d e : ℕ} (h : Occurs d e) {d' : ℕ} (hd : d ≤ d') : Occurs d' e := by
  induction d', hd using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih.pyramid

/-! ## Vertex sums -/

/-- x ↦ (x, c) -/
def leftCopy (d e : ℕ) (c : Fin e → ℝ) : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + e) → ℝ) where
  toFun x := Fin.append x c
  linear := { toFun := fun x => Fin.append x 0
              map_add' := fun x y => by ext j; refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
              map_smul' := fun t x => by ext j; refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp }
  map_vadd' x y := by ext j; refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

/-- y ↦ (c, y) -/
def rightCopy (d e : ℕ) (c : Fin d → ℝ) : (Fin e → ℝ) →ᵃ[ℝ] (Fin (d + e) → ℝ) where
  toFun y := Fin.append c y
  linear := { toFun := fun y => Fin.append 0 y
              map_add' := fun x y => by ext j; refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
              map_smul' := fun t x => by ext j; refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp }
  map_vadd' x y := by ext j; refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

theorem append_eq {d e : ℕ} {x x' : Fin d → ℝ} {y y' : Fin e → ℝ} (h : Fin.append x y = Fin.append x' y') : x = x' ∧ y = y' :=
  ⟨funext fun j => by simpa using congrFun h (Fin.castAdd e j), funext fun j => by simpa using congrFun h (Fin.natAdd d j)⟩

/-- Each two polytopes have a vertex sum at each two vertices. -/
theorem vertexSum_exists {ι κ : Type} {d e : ℕ} (v : ι → Fin d → ℝ) (a : ι) (w : κ → Fin e → ℝ) (b : κ) : ∃ u, IsVertexSum v a w b u := by
  refine ⟨Sum.elim (fun i => leftCopy d e (w b) (v i)) fun j => rightCopy d e (v a) (w j.1), leftCopy d e (w b), rightCopy d e (v a),
    fun x y h => (append_eq h).1, fun x y h => (append_eq h).2, rfl, ?_, fun _ => rfl, fun _ => rfl⟩
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, y, hy⟩
    have h : v a = x := (append_eq (show Fin.append (v a) y = Fin.append x (w b) from hy)).1
    rw [← h]; rfl
  · rintro rfl
    exact ⟨⟨_, rfl⟩, w b, rfl⟩

/-- The excess of a vertex sum is the sum of the excesses. -/
theorem Occurs.sum (M : McMullen_Theorem_5_2) {d e d' e' : ℕ} (hd : 1 ≤ d) (hd' : 1 ≤ d') (h : Occurs d e) (h' : Occurs d' e') : Occurs (d + d') (e + e') := by
  classical
  obtain ⟨v, v1, v2⟩ := h
  obtain ⟨w, w1, w2⟩ := h'
  let a : Fin (d + 1 + e) := ⟨0, by omega⟩
  let b : Fin (d' + 1 + e') := ⟨0, by omega⟩
  obtain ⟨u, hu⟩ := vertexSum_exists v a w b
  refine occurs_of_type (M _ _ d d' hd hd' v w v1 v2 w1 w2 a b u hu) ?_
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  omega

/-! ## Products of simplices -/

/-- The vertex vectors (e_i, f_j) of the product of a simplex with the vertices `Fin (a+1)` and a simplex with the vertices `Option (Fin b)`; f_none = 0. -/
def prodVec (a b : ℕ) : Fin (a + 1) × Option (Fin b) → (Fin (a + 1) → ℝ) × (Fin b → ℝ) := fun p => (Pi.single p.1 1, p.2.elim 0 fun j => Pi.single j 1)

/-- The i-th coordinate of the first factor. -/
def formD (a b : ℕ) (i : Fin (a + 1)) : Dual ℝ ((Fin (a + 1) → ℝ) × (Fin b → ℝ)) := LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ _

/-- The form with the value 1 at the vertices with the second name j and 0 at the others. -/
noncomputable def formB (a b : ℕ) : Option (Fin b) → Dual ℝ ((Fin (a + 1) → ℝ) × (Fin b → ℝ))
  | none => ∑ i, LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ _ - ∑ j, LinearMap.proj j ∘ₗ LinearMap.snd ℝ _ _
  | some j => LinearMap.proj j ∘ₗ LinearMap.snd ℝ _ _

theorem formD_val (a b : ℕ) (i : Fin (a + 1)) (p) : formD a b i (prodVec a b p) = if p.1 = i then 1 else 0 := by
  simp [formD, prodVec, Pi.single_apply, eq_comm]

theorem formB_val (a b : ℕ) (j : Option (Fin b)) (p) : formB a b j (prodVec a b p) = if p.2 = j then 1 else 0 := by
  obtain ⟨i, k⟩ := p
  rcases j with _ | j <;> rcases k with _ | k <;> simp [formB, prodVec, LinearMap.sum_apply, Pi.single_apply, eq_comm]

theorem prodVec_span (a b : ℕ) : Submodule.span ℝ (Set.range (prodVec a b)) = ⊤ := by
  rw [eq_top_iff]
  have h0 : ∀ i, ((Pi.single i 1, 0) : (Fin (a + 1) → ℝ) × (Fin b → ℝ)) ∈ Submodule.span ℝ (Set.range (prodVec a b)) := fun i => Submodule.subset_span ⟨(i, none), rfl⟩
  have h1 : ∀ j, ((0, Pi.single j 1) : (Fin (a + 1) → ℝ) × (Fin b → ℝ)) ∈ Submodule.span ℝ (Set.range (prodVec a b)) := fun j => by
    have := Submodule.sub_mem _ (Submodule.subset_span (s := Set.range (prodVec a b)) ⟨(0, some j), rfl⟩) (h0 0)
    simpa [prodVec] using this
  rintro ⟨y, t⟩ -
  have e : ((y, t) : (Fin (a + 1) → ℝ) × (Fin b → ℝ)) = ∑ i, y i • ((Pi.single i 1, 0) : (Fin (a + 1) → ℝ) × (Fin b → ℝ)) + ∑ j, t j • (0, Pi.single j 1) := by
    refine Prod.ext ?_ ?_
    · ext k; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · ext k; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h0 i)) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h1 j))

theorem prodVec_hpoly (a b : ℕ) : PU6.HPoly (prodVec a b) := by
  have D := formD_val a b
  have B := formB_val a b
  refine ⟨prodVec_span a b, ⟨∑ i, formD a b i, fun p => ?_⟩, fun p => ⟨∑ i, formD a b i - formD a b p.1 + (∑ j, formB a b j - formB a b p.2), ?_, fun q hq => ?_⟩⟩
  · simp [LinearMap.sum_apply, D]
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, D, B, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; norm_num
  · have ne : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun h => hq (Prod.ext h.1 h.2)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, D, B, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs with h1 h2 h2
    · exact absurd ⟨h1, h2⟩ ne
    all_goals norm_num

/-- The product of two simplices is projectively unique. -/
theorem prodVec_hpu (a b : ℕ) : PU6.HPU (prodVec a b) := by
  intro E' _ _ _ hd x' hF
  have hD : ∀ i, ∃ H' : Dual ℝ E', ∀ p, 0 ≤ H' (x' p) ∧ (H' (x' p) = 0 ↔ formD a b i (prodVec a b p) = 0) := fun i =>
    hF _ fun p => by rw [formD_val]; split_ifs <;> norm_num
  have hB : ∀ j, ∃ H' : Dual ℝ E', ∀ p, 0 ≤ H' (x' p) ∧ (H' (x' p) = 0 ↔ formB a b j (prodVec a b p) = 0) := fun j =>
    hF _ fun p => by rw [formB_val]; split_ifs <;> norm_num
  choose D hD using hD
  choose B hB using hB
  have D0 : ∀ i p, p.1 ≠ i → D i (x' p) = 0 := fun i p h => (hD i p).2.2 (by rw [formD_val, ite_eq_right h])
  have B0 : ∀ j p, p.2 ≠ j → B j (x' p) = 0 := fun j p h => (hB j p).2.2 (by rw [formB_val, ite_eq_right h])
  have D1 : ∀ p, 0 < D p.1 (x' p) := fun p => lt_of_le_of_ne (hD _ p).1 fun h => by
    have := (hD p.1 p).2.1 h.symm; rw [formD_val, ite_eq_left rfl] at this; exact one_ne_zero this
  have B1 : ∀ p, 0 < B p.2 (x' p) := fun p => lt_of_le_of_ne (hB _ p).1 fun h => by
    have := (hB p.2 p).2.1 h.symm; rw [formB_val, ite_eq_left rfl] at this; exact one_ne_zero this
  -- the relation between the a + b + 2 forms
  have dep : ¬ LinearIndependent ℝ (Sum.elim D B) := fun li => by
    have := li.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq, hd] at this
    simp at this
  obtain ⟨g, rel, k0, hk0⟩ := Fintype.not_linearIndependent_iff.1 dep
  have ev : ∀ p : Fin (a + 1) × Option (Fin b), g (.inl p.1) * D p.1 (x' p) + g (.inr p.2) * B p.2 (x' p) = 0 := fun p => by
    have h := congrArg (fun f : Dual ℝ E' => f (x' p)) rel
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h
    rwa [Finset.sum_eq_single p.1 (fun i _ hi => by rw [D0 i p hi.symm, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single p.2 (fun j _ hj => by rw [B0 j p hj.symm, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at h
  have g0 : g (.inl 0) ≠ 0 := by
    intro h
    have hj : ∀ j, g (.inr j) = 0 := fun j => by
      have := ev (0, j); rw [h, zero_mul, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right (B1 (0, j)).ne'
    have hi : ∀ i, g (.inl i) = 0 := fun i => by
      have := ev (i, none); rw [hj, zero_mul, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (D1 (i, none)).ne'
    rcases k0 with i | j
    exacts [hk0 (hi i), hk0 (hj j)]
  let c : Fin (a + 1) → ℝ := fun i => g (.inl i) / g (.inl 0)
  let e : Option (Fin b) → ℝ := fun j => -(g (.inr j) / g (.inl 0))
  have ce : ∀ p : Fin (a + 1) × Option (Fin b), c p.1 * D p.1 (x' p) = e p.2 * B p.2 (x' p) := fun p => by
    have := ev p
    simp only [c, e]; field_simp; linarith
  have c0 : c 0 = 1 := div_self g0
  have epos : ∀ j, 0 < e j := fun j => by
    have h := ce (0, j)
    have h' : 0 < e j * B j (x' (0, j)) := by rw [← h]; simpa only [c0, one_mul] using D1 (0, j)
    exact pos_of_mul_pos_left h' (B1 (0, j)).le
  have cpos : ∀ i, 0 < c i := fun i => by
    have h := ce (i, none)
    have h' : 0 < c i * D i (x' (i, none)) := by rw [h]; exact mul_pos (epos _) (B1 (i, none))
    exact pos_of_mul_pos_left h' (D1 (i, none)).le
  let L : E' →ₗ[ℝ] (Fin (a + 1) → ℝ) × (Fin b → ℝ) := (LinearMap.pi fun i => c i • D i).prod (LinearMap.pi fun j => e (some j) • B (some j))
  let q : Fin (a + 1) × Option (Fin b) → ℝ := fun p => c p.1 * D p.1 (x' p)
  have hq : ∀ p, 0 < q p := fun p => mul_pos (cpos _) (D1 p)
  have hL : ∀ p, L (x' p) = q p • prodVec a b p := by
    intro p
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · show c i * D i (x' p) = q p * (Pi.single p.1 (1 : ℝ) : Fin (a + 1) → ℝ) i
      by_cases h : p.1 = i
      · subst h; simp [q]
      · rw [D0 i p h, Pi.single_eq_of_ne (Ne.symm h)]; simp
    · show e (some j) * B (some j) (x' p) = q p * (p.2.elim (0 : Fin b → ℝ) fun k => Pi.single k 1) j
      by_cases h : p.2 = some j
      · have := ce p
        rw [h] at this ⊢
        simp only [Option.elim_some, Pi.single_eq_same, mul_one, q]
        exact this.symm
      · rw [B0 _ p h, mul_zero]
        rcases hp : p.2 with _ | k
        · simp
        · have : j ≠ k := fun hj => h (by rw [hp, hj])
          simp [Pi.single_eq_of_ne this]
  have surj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← prodVec_span a b, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ⟨(q p)⁻¹ • x' p, by rw [map_smul, hL, smul_smul, inv_mul_cancel₀ (hq p).ne', one_smul]⟩
  let G : E' ≃ₗ[ℝ] (Fin (a + 1) → ℝ) × (Fin b → ℝ) := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 surj, surj⟩
  refine ⟨G.symm, q, fun p => ⟨hq p, ?_⟩⟩
  rw [← map_smul, LinearEquiv.eq_symm_apply]
  exact hL p

/-- The product of simplices of dimensions a and b: dimension a + b, excess ab. -/
theorem Occurs.product (a b : ℕ) : Occurs (a + b) (a * b) := by
  obtain ⟨v, h⟩ := PU6.affine_of_homog (d := a + b) (by simp; ring) (prodVec a b) (prodVec_hpoly a b) (prodVec_hpu a b)
  exact occurs_of_type h (by simp; ring)

/-! ## The numbers of vertices -/

/-- Each excess from 0 to 12 occurs in dimension 7. -/
theorem small (M6 : McMullen_Section_6) {e : ℕ} (he : e ≤ 12) : Occurs 7 e := by
  have six : ∀ a b, 2 ≤ a → 2 ≤ b → ∀ e, a * b = e + 1 → Occurs (a + b) e := fun a b ha hb e h => occurs_of (by rw [h]; ring) (M6 a b ha hb)
  interval_cases e
  · exact (Occurs.product 0 0).up (by norm_num)
  · exact (Occurs.product 1 1).up (by norm_num)
  · exact (Occurs.product 1 2).up (by norm_num)
  · exact (Occurs.product 1 3).up (by norm_num)
  · exact (Occurs.product 2 2).up (by norm_num)
  · exact (six 2 3 (by norm_num) (by norm_num) 5 (by norm_num)).up (by norm_num)
  · exact (Occurs.product 2 3).up (by norm_num)
  · exact (six 2 4 (by norm_num) (by norm_num) 7 (by norm_num)).up (by norm_num)
  · exact (Occurs.product 2 4).up (by norm_num)
  · exact (Occurs.product 3 3).up (by norm_num)
  · exact (Occurs.product 2 5).up (by norm_num)
  · exact (six 3 4 (by norm_num) (by norm_num) 11 (by norm_num)).up (by norm_num)
  · exact (Occurs.product 3 4).up (by norm_num)

/-- Each excess from 0 to 12(k+1) occurs in dimension 7(k+1). -/
theorem sums_of_small (M5 : McMullen_Theorem_5_2) (M6 : McMullen_Section_6) (k : ℕ) : ∀ e, e ≤ 12 * (k + 1) → Occurs (7 * (k + 1)) e := by
  induction k with
  | zero => exact fun e he => small M6 (by omega)
  | succ k ih =>
    intro e he
    have h := Occurs.sum M5 (by omega) (by norm_num) (ih (e - min e 12) (by omega)) (small M6 (e := min e 12) (by omega))
    have e1 : e - min e 12 + min e 12 = e := by omega
    have e2 : 7 * (k + 1) + 7 = 7 * (k + 1 + 1) := by ring
    rwa [e1, e2] at h

/-- For `d ≥ 76` each number `N ≥ d + 17` of vertices occurs, by the three published results. -/
theorem every_number_of_published (AZ : AdiprasitoZiegler_Theorem_II) (M5 : McMullen_Theorem_5_2) (M6 : McMullen_Section_6)
    (d : ℕ) (hd : 76 ≤ d) (N : ℕ) (hN : d + 17 ≤ N) : ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show d + 1 ≤ N by omega)
  refine Occurs.number ?_ rfl
  rcases Nat.lt_or_ge e 83 with h | h
  · exact (sums_of_small M5 M6 6 e (by omega)).up (by omega)
  · have big : Occurs 69 (83 + 12 * ((e - 83) / 12)) := occurs_of (by omega) (AZ 69 le_rfl ((e - 83) / 12 + 1) (by omega))
    have s := Occurs.sum M5 (by norm_num) (by norm_num) big (small M6 (e := (e - 83) % 12) (by omega))
    have e1 : 83 + 12 * ((e - 83) / 12) + (e - 83) % 12 = e := by omega
    rw [e1] at s
    exact s.up hd

/-- **Section 1.** For `d ≥ 76` the statement on the numbers of vertices in Theorem 1.1, and Remark 1.3 (a), follow from the published results. -/
theorem large_dimension (AZ : AdiprasitoZiegler_Theorem_II) (M5 : McMullen_Theorem_5_2) (M6 : McMullen_Section_6) (d : ℕ) (hd : 76 ≤ d) :
    (∀ N : ℕ, 384 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v) ∧
    ∀ N : ℕ, d + 17 ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v :=
  ⟨fun N hN => every_number_of_published AZ M5 M6 d hd N (by omega), fun N hN => every_number_of_published AZ M5 M6 d hd N (by omega)⟩

end UniquePolytopes.Text

#print axioms UniquePolytopes.Text.prodVec_hpu
#print axioms UniquePolytopes.Text.every_number_of_published
#print axioms UniquePolytopes.Text.large_dimension
