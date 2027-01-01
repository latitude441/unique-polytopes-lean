/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FinitelyManyFacets.Main
public import Library.FlagInequality.Core

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem 1.5(b) and Definition 12.1 of 'Projectively unique polytopes in every dimension at least four: their number and their fields of realization'.

Objects. A d-polytope is given by the list v of its vertices in R^d: the points span R^d affinely and none is in the convex hull of the others. Put x_i = (1, v_i) in R^(d+1). A face is the set of the vertices at which some valid affine inequality is an equality. A facet F is a face whose vectors x_i span a space of dimension d (Fct). The polytope is a pyramid if for some vertex i the set of all other vertices is a facet.

1. forms_separate. Let the vectors x_i span R^(d+1), let h_F be a linear form for each facet F that is 0 at x_i exactly for i in F, and let all h_F be 0 at y. Each h_F is not 0. Every form f that is >= 0 at all x_i and whose zeros among the x_i span a hyperplane is a form of a facet, so it is a multiple of h_F (form_unique) and f(y) = 0. By the theorem that valid inequalities follow from the facet inequalities (gen), applied to y and to -y, every form g that is >= 0 at all x_i has g(y) = 0. The first coordinate is such a form, so the first coordinate of y is 0. For any form g, g plus a large multiple of the first coordinate is >= 0 at all x_i. So g(y) = 0 for all g, and y = 0.

2. pyramid_of_small. Let d = 4 and let V be a nonempty set of vertices such that each facet contains V or contains the complement of V, and let the spans E1 of V and E2 of the complement satisfy dim E1 <= 2 and dim E1 + dim E2 = 5. Take u in V. By 1 there is a facet F without u, and F contains the complement of V. Suppose that a vertex j that is not u is not on F. Then j is in V, and x_u, x_j are independent and span E1. If F had a vertex k in V, then x_k would be a combination of x_u and x_j, so the three different vertices u, j, k would be on one line. This is impossible for vertices of a polytope. So F lies in the complement of V. Then 4 = dim of the span of F <= dim E2 = 5 - 2 = 3, a contradiction. So F contains every vertex except u, and v is a pyramid.

3. connected_of_not_pyramid. Let G be a graph on the vertices and facets in which a vertex and a facet are joined whenever the vertex is not on the facet. Suppose that G is not connected. Take the component S of a node, and let V be the set of the vertices in S. A facet outside S contains V, and a facet in S contains the complement of V. V and its complement are not empty, because no facet contains all vertices. If y lies in both spans E1 and E2, then every h_F is 0 at y, so y = 0 by 1. So the dimensions of E1 and E2 add to 5, and one of them is at most 2. By 2, applied to V or to its complement, v is a pyramid.

4. cf_cx. The product of (b, a) and (1, v_i), as complex vectors, is the number b + sum_k a_k v_(i,k).

5. ComplexUnique.isolated. Let h be the product of the polynomials a'_F(x'_i) over all pairs with i not on F. It is not 0 at the vertices and facet forms of v. If the complex points and forms satisfy the incidences and h is not 0 at them, then a'_F(x'_i) = 0 exactly for i on F. So uniqueness over C gives the equivalence.

6. span_cx. The map R^(d+1) -> C^(d+1) is real linear, so the complex span of the vectors x_i contains the images of all real vectors, and these contain the standard basis.

7. flag_inequality. By 3 the graph of the pairs (vertex, facet) with the vertex not on the facet is connected. The vectors x_i span C^5 by 6. The theorem count, with r = 5, says: if points spanning C^r and forms with a connected graph of nonzero values have a Zariski neighbourhood in which every solution of the same incidence equations is equivalent to them, then the number I of incidences satisfies r (f0 + f3) + 1 <= I + r^2 + (f0 + f3). Its proof fixes a basis among the points (r^2 equations) and the values on a spanning tree of the graph (f0 + f3 - 1 equations); then the given solution is isolated, and Krull's height theorem bounds the number of equations from below by the number r (f0 + f3) of unknowns. For r = 5 this is 4 (f0 + f3) <= f03 + 24.

=== STATEMENTS
* forms_separate : Let v be a finite family of points of R^d such that the vectors (1, v_i) span R x R^d. For each facet F (a face, given as a vertex set, whose vectors (1, v_i) span a space of dimension d) let h_F be a linear form whose zeros among the vectors (1, v_i) are exactly those with i in F. If y satisfies h_F(y) = 0 for every F, then y = 0.
  Reader verdict: FAITHFUL
* connected_of_not_pyramid : Let v be a finite family that lists the vertices of a 4-dimensional polytope in R^4, and let v not be a pyramid (there is no vertex i such that the set of all vertices except i is a facet). Let G be any simple graph on the disjoint union of the vertices and the facets in which a vertex i and a facet F are adjacent whenever i is not on F. Then G is connected.
  Reader verdict: FAITHFUL
* cf_cx : For points v_i of R^d, a real number b, a in R^d and an index i: the dot product of the complex vectors (b, a) and (1, v_i) is the real number b + sum_k a_k v_(i,k), read as a complex number.
  Reader verdict: FAITHFUL
* ComplexUnique.isolated : Let v be a finite family of points of R^d that is projectively unique over C: there are real affine forms of the facets (>= 0 at all v_i, and 0 exactly on the facet) such that all complex vectors x'_i and forms a'_F with a'_F(x'_i) = 0 exactly for i on F are equivalent to the vectors (1, v_i) and these forms. Then v is isolated over C: there are such facet forms and a complex polynomial h in the coordinates of vectors and forms, not 0 at the vectors (1, v_i) and these forms, such that all complex x', a' with a'_F(x'_i) = 0 for i on F and h(x', a') not 0 are equivalent to them. (Equivalent: x'_i = c_i g(x_i) and a'_F(g y) = d_F a_F(y) for one linear bijection g of C^(d+1) and nonzero complex numbers c_i, d_F.)
  Reader verdict: FAITHFUL
* span_cx : Let v be a finite family of points of R^d such that the real vectors (1, v_i) span R x R^d over R. Then the complex vectors (1, v_i) span C^(d+1) over C.
  Reader verdict: FAITHFUL
* flag_inequality : Let v be a finite family that lists the vertices of a 4-dimensional polytope in R^4, let v not be a pyramid, and let v be isolated over C in the sense given at ComplexUnique.isolated. Then 4 (number of vertices + number of facets) <= (number of pairs of a facet and a vertex on it) + 24. Projective uniqueness is not assumed.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module MvPolynomial

namespace PT4FlagP

open PT4Fin PT4FlagC

open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique dual_coord)

/-! ## 1. The facet forms separate the vectors -/
theorem forms_separate {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤)
    (h : Fct v → Dual ℝ (Eh d)) (h2 : ∀ F, F.1 = {i | h F (1, v i) = 0}) (y : Eh d) (hy : ∀ F, h F y = 0) : y = 0 := by
  classical
  have hf0 : ∀ F : Fct v, h F ≠ 0 := by
    intro F h0
    apply F.ne_univ v hs
    rw [h2 F, h0]; ext i; simp
  have hz : ∀ f : Dual ℝ (Eh d), (∀ i, 0 ≤ f (hom v i)) →
      finrank ℝ (Submodule.span ℝ (hom v '' {i | f (hom v i) = 0})) + 1 = finrank ℝ (Eh d) → f y = 0 := by
    intro f hf hr
    have hr' : finrank ℝ (Submodule.span ℝ (hom v '' {i | f (hom v i) = 0})) = d := by
      rw [finrank_Eh] at hr; omega
    let F : Fct v := ⟨{i | f (hom v i) = 0}, (face_iff v _).2 ⟨f, hf, rfl⟩, hr'⟩
    have hmem : ∀ i, f (1, v i) = 0 ↔ h F (1, v i) = 0 := fun i => by
      have : i ∈ F.1 ↔ i ∈ {i | h F (1, v i) = 0} := by rw [← h2 F]
      exact this
    obtain ⟨c, hc⟩ := form_unique _ F.2.2 (h F) f (hf0 F)
      (zero_on_span v F.1 (h F) fun i hi => (hmem i).1 hi) (zero_on_span v F.1 f fun i hi => hi)
    rw [hc, LinearMap.smul_apply, hy F, smul_zero]
  have hg : ∀ g : Dual ℝ (Eh d), (∀ i, 0 ≤ g (hom v i)) → g y = 0 := fun g hg => by
    have a1 := gen (hom v) hs y (fun f hf hr => (hz f hf hr).ge) g hg
    have a2 := gen (hom v) hs (-y) (fun f hf hr => by rw [map_neg, hz f hf hr, neg_zero]) g hg
    rw [map_neg] at a2
    linarith
  have h0 : y.1 = 0 := hg (LinearMap.fst ℝ ℝ (Fin d → ℝ)) fun i => zero_le_one
  refine (Module.forall_dual_apply_eq_zero_iff ℝ y).1 fun g => ?_
  have h3 := hg (g + (∑ i, |g (hom v i)|) • LinearMap.fst ℝ ℝ (Fin d → ℝ)) fun i => by
    have a1 := Finset.single_le_sum (f := fun i => |g (hom v i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have a2 := neg_abs_le (g (hom v i))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul, mul_one]
    have a3 : |g (hom v i)| ≤ ∑ i, |g (hom v i)| := a1
    linarith
  simpa [h0] using h3

/-! ## 2. A 4-polytope that is no pyramid has a connected table of non-incidences -/
/-- `v` is a pyramid: some facet contains all vertices but one -/
def IsPyramid {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop := ∃ i, IsFacet v {j | j ≠ i}

theorem pyramid_of_small {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : IsPolytope v)
    (h : Fct v → Dual ℝ (Eh 4)) (h2 : ∀ F, F.1 = {i | h F (1, v i) = 0}) (V : Set ι) (hV : V.Nonempty)
    (hF : ∀ F : Fct v, (∀ i ∈ V, i ∈ F.1) ∨ ∀ i, i ∉ V → i ∈ F.1)
    (hr : finrank ℝ (Submodule.span ℝ (hom v '' V)) ≤ 2)
    (hsum : finrank ℝ (Submodule.span ℝ (hom v '' V)) + finrank ℝ (Submodule.span ℝ (hom v '' Vᶜ)) = 5) : IsPyramid v := by
  classical
  have hs := span_of_affine v hv.1
  obtain ⟨u, hu⟩ := hV
  obtain ⟨F, hFu⟩ : ∃ F : Fct v, u ∉ F.1 := by
    by_contra hc
    push Not at hc
    have h0 := forms_separate v hs h h2 (hom v u) fun F => by have := hc F; rw [h2 F] at this; exact this
    exact one_ne_zero (congrArg Prod.fst h0)
  have hF2 : ∀ i, i ∉ V → i ∈ F.1 := (hF F).resolve_left fun hc => hFu (hc u hu)
  refine ⟨u, ?_⟩
  suffices hall : F.1 = {j | j ≠ u} by rw [← hall]; exact Fct.isFacet v hs F
  ext j
  refine ⟨fun hj hju => hFu (hju ▸ hj), fun hju => ?_⟩
  have hju' : j ≠ u := hju
  by_contra hjF
  have hjV : j ∈ V := by by_contra hc; exact hjF (hF2 j hc)
  -- the two vertices span the span of V
  have hli : LinearIndependent ℝ ![hom v u, hom v j] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e1 : s + t = 0 := by simpa using congrArg Prod.fst hst
    have e2 : s • v u + t • v j = 0 := by simpa using congrArg Prod.snd hst
    have e3 : t = -s := by linarith
    rw [e3, neg_smul, ← sub_eq_add_neg, ← smul_sub] at e2
    rcases smul_eq_zero.1 e2 with h0 | h0
    · exact ⟨h0, by rw [e3, h0, neg_zero]⟩
    · exact absurd (hv.2.injective (sub_eq_zero.1 h0)).symm hju'
  have hP : finrank ℝ (Submodule.span ℝ {hom v u, hom v j}) = 2 := by
    have := finrank_span_eq_card hli
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union, Fintype.card_fin] at this
  have hle : Submodule.span ℝ {hom v u, hom v j} ≤ Submodule.span ℝ (hom v '' V) := by
    refine Submodule.span_mono ?_
    rintro _ (rfl | rfl)
    · exact ⟨u, hu, rfl⟩
    · exact ⟨j, hjV, rfl⟩
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [hP]; exact hr)
  have hsub : F.1 ⊆ Vᶜ := by
    intro k hk hkV
    have hk1 : hom v k ∈ Submodule.span ℝ {hom v u, hom v j} := by rw [heq]; exact Submodule.subset_span ⟨k, hkV, rfl⟩
    obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hk1
    exact no_three v hv.2 u j k hju'.symm (fun hc => hFu (hc ▸ hk)) (fun hc => hjF (hc ▸ hk)) s t hst.symm
  have h3 := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) (Set.image_mono (f := hom v) hsub))
  have h4 := F.2.2
  have h5 := Submodule.finrank_mono hle
  rw [hP] at h5
  omega

theorem connected_of_not_pyramid {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hnp : ¬ IsPyramid v)
    (G : SimpleGraph (ι ⊕ Fct v)) (hG : ∀ i (F : Fct v), i ∉ F.1 → G.Adj (.inl i) (.inr F)) : G.Connected := by
  classical
  have hs := span_of_affine v hv.1
  choose h h1 h2 using fun F : Fct v => (face_iff v _).1 F.2.1
  have hz : ∀ F : Fct v, ∀ j ∈ F.1, h F (1, v j) = 0 := fun F j hj => by rw [h2 F] at hj; exact hj
  have hι : Nonempty ι := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    rw [Set.range_eq_empty, Submodule.span_empty] at hs
    have := finrank_Eh 4
    rw [← finrank_top, ← hs, finrank_bot] at this
    omega
  have : Nonempty (ι ⊕ Fct v) := hι.map Sum.inl
  refine SimpleGraph.Connected.mk ?_
  by_contra hnc
  simp only [SimpleGraph.Preconnected, not_forall] at hnc
  obtain ⟨u₁, w₁, hw⟩ := hnc
  let S : Set (ι ⊕ Fct v) := {u | G.Reachable u₁ u}
  let V : Set ι := {i | .inl i ∈ S}
  have hc1 : ∀ i (F : Fct v), i ∈ V → .inr F ∉ S → i ∈ F.1 := fun i F hi hFS => by
    by_contra hc
    exact hFS (SimpleGraph.Reachable.trans hi (hG i F hc).reachable)
  have hc2 : ∀ i (F : Fct v), i ∉ V → .inr F ∈ S → i ∈ F.1 := fun i F hi hFS => by
    by_contra hc
    exact hi (SimpleGraph.Reachable.trans hFS (hG i F hc).symm.reachable)
  have hV1 : V.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rcases hu : u₁ with i | F
    · have : i ∈ V := by show G.Reachable u₁ (.inl i); rw [hu]
      rw [hc] at this; exact this
    · refine F.ne_univ v hs (Set.eq_univ_of_forall fun i => hc2 i F (by rw [hc]; exact fun h => h) ?_)
      show G.Reachable u₁ (.inr F); rw [hu]
  have hV2 : (Vᶜ).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hc
    rcases hu : w₁ with i | F
    · have : i ∈ V := by rw [hc]; trivial
      exact hw (by rw [hu]; exact this)
    · exact F.ne_univ v hs (Set.eq_univ_of_forall fun i => hc1 i F (by rw [hc]; trivial) (fun hFS => hw (by rw [hu]; exact hFS)))
  let E₁ := Submodule.span ℝ (hom v '' V)
  let E₂ := Submodule.span ℝ (hom v '' Vᶜ)
  have hsup : E₁ ⊔ E₂ = ⊤ := by
    rw [← Submodule.span_union, ← Set.image_union, Set.union_compl_self, Set.image_univ]; exact hs
  have hinf : E₁ ⊓ E₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hy1, hy2⟩
    refine (Submodule.mem_bot ℝ).2 (forms_separate v hs h h2 y fun F => ?_)
    by_cases hFS : .inr F ∈ S
    · exact zero_on_span v _ (h F) (fun i hi => hz F i (hc2 i F hi hFS)) y hy2
    · exact zero_on_span v _ (h F) (fun i hi => hz F i (hc1 i F hi hFS)) y hy1
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq E₁ E₂
  rw [hsup, hinf, finrank_top, finrank_bot, finrank_Eh] at hsum
  have hsplit : ∀ F : Fct v, (∀ i ∈ V, i ∈ F.1) ∨ ∀ i, i ∉ V → i ∈ F.1 := fun F => by
    by_cases hFS : .inr F ∈ S
    · exact Or.inr fun i hi => hc2 i F hi hFS
    · exact Or.inl fun i hi => hc1 i F hi hFS
  rcases le_or_gt (finrank ℝ E₁) 2 with hle | hgt
  · exact hnp (pyramid_of_small v hv h h2 V hV1 hsplit hle hsum.symm)
  · refine hnp (pyramid_of_small v hv h h2 Vᶜ hV2 (fun F => (hsplit F).symm.imp (fun a i hi => a i hi) (fun a i hi => a i (not_not.1 hi))) ?_ ?_)
    · show finrank ℝ E₂ ≤ 2; omega
    · rw [compl_compl]; show finrank ℝ E₂ + finrank ℝ E₁ = 5; omega

/-! ## 3. The table of a polytope over the complex numbers -/
/-- the homogeneous coordinates `(1, v i)` of the vertices, as complex vectors -/
def cx {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (i : ι) : Fin (d + 1) → ℂ := Fin.cons 1 fun k => (v i k : ℂ)

/-- the coefficients `(b, a)` of the affine form `b + ∑ a_k y_k`, as a complex vector -/
def cf {d : ℕ} (b : ℝ) (a : Fin d → ℝ) : Fin (d + 1) → ℂ := Fin.cons (b : ℂ) fun k => (a k : ℂ)

theorem cf_cx {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : ℝ) (a : Fin d → ℝ) (i : ι) :
    cf b a ⬝ᵥ cx v i = ((b + ∑ k, a k * v i k : ℝ) : ℂ) := by
  simp [cf, cx, dotProduct, Fin.sum_univ_succ]

/-- `b F + ∑ a_F y >= 0` are the inequalities of the facets of `v` -/
def FacetForms {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : Fct v → ℝ) (a : Fct v → Fin d → ℝ) : Prop :=
  ∀ F i, 0 ≤ b F + ∑ k, a F k * v i k ∧ (b F + ∑ k, a F k * v i k = 0 ↔ i ∈ F.1)

/-- **Isolated over the complex numbers.** There is a polynomial `h` in the coordinates of the points and forms, not zero at the vertices and facet forms of `v`, such that
all complex points `x'` and forms `a'` with the incidences of `v` and with `h ≠ 0` are equivalent to those of `v` (one linear isomorphism, one factor for each point and
each form). -/
def ComplexIsolated {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∃ (b : Fct v → ℝ) (a : Fct v → Fin d → ℝ), FacetForms v b a ∧ ∃ h : MvPolynomial ((ι ⊕ Fct v) × Fin (d + 1)) ℂ,
    eval (pt (cx v) fun F => cf (b F) (a F)) h ≠ 0 ∧ ∀ (x' : ι → Fin (d + 1) → ℂ) (a' : Fct v → Fin (d + 1) → ℂ),
      (∀ F i, i ∈ F.1 → a' F ⬝ᵥ x' i = 0) → eval (pt x' a') h ≠ 0 → Equivalent (cx v) (fun F => cf (b F) (a F)) x' a'

/-- **Projectively unique over the complex numbers.** All complex points `x'` and forms `a'` with `a'_F (x'_i) = 0` exactly for the incident pairs of `v` are equivalent
to the vertices and facet forms of `v`. -/
def ComplexUnique {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∃ (b : Fct v → ℝ) (a : Fct v → Fin d → ℝ), FacetForms v b a ∧ ∀ (x' : ι → Fin (d + 1) → ℂ) (a' : Fct v → Fin (d + 1) → ℂ),
    (∀ F i, a' F ⬝ᵥ x' i = 0 ↔ i ∈ F.1) → Equivalent (cx v) (fun F => cf (b F) (a F)) x' a'

theorem ComplexUnique.isolated {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : ComplexUnique v) : ComplexIsolated v := by
  classical
  obtain ⟨b, a, hba, hU⟩ := hv
  have : Fintype (Fct v) := Fintype.ofFinite _
  refine ⟨b, a, hba, ∏ p : {p : Fct v × ι // p.2 ∉ p.1.1}, val p.1.1 p.1.2, ?_, fun x' a' h1 h2 => hU x' a' fun F i => ⟨fun h3 => ?_, h1 F i⟩⟩
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun p _ => ?_
    rw [eval_val, cf_cx]
    exact fun h0 => p.2 ((hba _ _).2.1 (by exact_mod_cast h0))
  · by_contra hc
    rw [map_prod] at h2
    refine Finset.prod_ne_zero_iff.1 h2 (⟨(F, i), hc⟩ : {p : Fct v × ι // p.2 ∉ p.1.1}) (Finset.mem_univ _) ?_
    rw [eval_val]; exact h3

theorem span_cx {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) :
    Submodule.span ℂ (Set.range (cx v)) = ⊤ := by
  classical
  let φ : Eh d →ₗ[ℝ] (Fin (d + 1) → ℂ) :=
    { toFun := fun y => Fin.cons (y.1 : ℂ) fun k => (y.2 k : ℂ)
      map_add' := fun y z => by
        funext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp
      map_smul' := fun c y => by
        funext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp }
  let W := Submodule.span ℂ (Set.range (cx v))
  have h1 : ∀ y : Eh d, φ y ∈ W := by
    intro y
    have hy : y ∈ Submodule.span ℝ (Set.range (hom v)) := by rw [hs]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Submodule.subset_span ⟨i, ?_⟩
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp [φ, cx]
    | zero => rw [map_zero]; exact W.zero_mem
    | add y z _ _ h1 h2 => rw [map_add]; exact W.add_mem h1 h2
    | smul c y _ h1 =>
      rw [map_smul]
      have : (c • φ y : Fin (d + 1) → ℂ) = (c : ℂ) • φ y := by funext k; simp
      rw [this]; exact W.smul_mem _ h1
  rw [eq_top_iff]
  intro z _
  have hz : z = ∑ k, z k • (Pi.single k (1 : ℂ) : Fin (d + 1) → ℂ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hz]
  refine W.sum_mem fun k _ => W.smul_mem _ ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · have := h1 ((1, 0) : Eh d)
    have e : φ ((1, 0) : Eh d) = Pi.single 0 1 := by
      funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [φ]
    rwa [e] at this
  · have := h1 ((0, Pi.single k 1) : Eh d)
    have e : φ ((0, Pi.single k 1) : Eh d) = Pi.single k.succ 1 := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [φ, Pi.single_apply, (Fin.succ_ne_zero k).symm]
      · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ, Pi.single_apply, Fin.succ_inj]
        split <;> simp
    rwa [e] at this

/-! ## 4. The flag inequality -/
/-- **The flag inequality.** Let `v` list the vertices of a 4-polytope that is not a pyramid. If its class is isolated over the complex numbers, then
`f_03 >= 4 (f_0 + f_3) - 24`. -/
theorem flag_inequality {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hnp : ¬ IsPyramid v) (hiso : ComplexIsolated v) :
    4 * (Fintype.card ι + Nat.card (Fct v)) ≤ Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + 24 := by
  classical
  obtain ⟨b, a, hba, h, hh, hU⟩ := hiso
  have : Fintype (Fct v) := Fintype.ofFinite _
  have hval : ∀ F i, cf (b F) (a F) ⬝ᵥ cx v i = 0 ↔ i ∈ F.1 := fun F i => by
    rw [cf_cx, ← (hba F i).2]; exact_mod_cast Iff.rfl
  have hG : (offGraph (cx v) fun F => cf (b F) (a F)).Connected :=
    connected_of_not_pyramid v hv hnp _ fun i F hi => Or.inl ⟨i, F, rfl, rfl, fun h0 => hi ((hval F i).1 h0)⟩
  have h1 := count (cx v) (fun F => cf (b F) (a F)) (span_cx v (span_of_affine v hv.1)) hG h hh
    fun x' a' h3 h4 => hU x' a' (fun F i hi => h3 F i ((hval F i).2 hi)) h4
  have h2 : Nat.card {p : Fct v × ι // cf (b p.1) (a p.1) ⬝ᵥ cx v p.2 = 0} = Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun p => hval p.1 p.2)
  rw [h2] at h1
  rw [Nat.card_eq_fintype_card (α := Fct v)]
  omega

end PT4FlagP
