/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.DimSix.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Eh(d) = R x R^d. A point y of R^d has the vector (1, y). A family v of points of R^d, with an index set I, is a polytope with these vertices (IsPolytope) if the points span R^d affinely and are convexly independent. A set Z of indices is a face (IsFace) if there is an affine function b + a.y that is >= 0 at all v_i and 0 exactly for the i in Z. The empty set and the set of all indices are faces. A facet (IsFacet) is a face Z that is not the set of all indices and is contained in no other face except itself and the set of all indices. Fct(v) is the set of the faces Z for which the vectors (1, v_i), i in Z, span a space of dimension d.

face_iff. A linear form f on R x R^d has f(1, y) = f(1, 0) + sum_k f(0, u_k)*y_k with the unit vectors u_k, and each affine function has this form. So the definition of a face can use linear forms on R x R^d.
face_empty. Take the constant function 1.
mem_hull. Let y not be in the convex hull of the finitely many v_i. The hull is compact and convex, so an affine function separates: it is negative at y and positive on the hull. This contradicts the hypothesis on y.
face_vertex. For a finite convexly independent family, v_j is not in the convex hull of the other points. A separating affine function, shifted to be 0 at v_j, is positive at all other points (vertex_form). So {j} is a face.
convexIndependent_of_faces. If each {j} is a face, then an affine function is 0 at v_j and positive at all other points, so v_j is not in the convex hull of any of the other points.
span_of_affine. The set of the y with (1, y) in the span W of the vectors (1, v_i) contains the v_i and is closed under affine combinations. So it is R^d, and (t, y) = t*(1, 0) + (1, y) - (1, 0) is in W.
affine_of_span. For a finite family write (1, p) = sum m_i*(1, v_i). The first coordinate gives sum m_i = 1, so p is an affine combination of the v_i.

Good.face. Let F be a finite family of sets of indices and q_f linear forms such that q_f is >= 0 at all (1, w_j) and 0 exactly for j in F_f, and let U be an open convex set that contains all w_j, such that each y in U with q_f(1, y) >= 0 for all f is in the convex hull of the w_j. Let Z be a non-empty set of indices.
First let Z be a face with the form g. Clearly Z is in the intersection of the F_f that contain Z. Let k be in this intersection, and suppose g(1, w_k) > 0. Let z be the mean of the points w_j, j in Z, and y(s) = (1+s)*z - s*w_k. For small s > 0 the point y(s) is in U. If Z is in F_f, then q_f is 0 at z and at w_k, so it is 0 at y(s). If Z is not in F_f, then q_f(1, z) > 0, so q_f(1, y(s)) > 0 for small s. As there are finitely many f, y(s) is in the convex hull for some s > 0, so g(1, y(s)) >= 0. But g(1, y(s)) = -s*g(1, w_k) < 0, a contradiction. So Z is the intersection.
Conversely let Z be the intersection of the F_f that contain Z. The sum of these q_f is >= 0 at all points, and it is 0 at w_k exactly if k is in all these F_f, that is for k in Z.

gen. Let finitely many vectors x_i span the space E of finite dimension, and let y satisfy f(y) >= 0 for each form f that is >= 0 on all x_i and whose zeros among the x_i span a hyperplane. We show h(y) >= 0 for each form h with h(x_i) >= 0 for all i, by induction on the number of the i with h(x_i) not 0. If h = 0 this is clear. Let W be the span of the x_i with h(x_i) = 0. If W is a hyperplane, the hypothesis applies. If not, dim W + 1 < dim E, and there is a form h' that is 0 on W and is not a multiple of h (exists_second, by the dimension of the annihilator). Let m and M be the minimum and the maximum of h'(x_i)/h(x_i) over the i with h(x_i) > 0. Then m < M, because otherwise h' = m*h on the spanning vectors. The forms h' - m*h and M*h - h' are >= 0 at all x_i and have at least one more zero among them than h. By induction both are >= 0 at y, and their sum is (M-m)*h. So h(y) >= 0.

finrank_Eh. dim(R x R^d) = 1 + d.
form_unique. The forms that are 0 on a space W of dimension d form a space of dimension (d+1) - d = 1.
zero_on_span. The kernel of f contains the vectors (1, v_i), i in Z, so it contains their span.
Fct.ne_univ. If Z were the set of all indices, the span would have dimension d+1 and not d.
Fct.isFacet. Let Z in Fct(v) have the form f, and let Z' be a face with the form g that contains Z. Then f is not 0, and f and g are 0 on the span of Z, which has dimension d. So g = c*f. If c = 0, then Z' is the set of all indices; if not, Z' = Z.
facets_cut. Let h_Z be a form for each Z in Fct(v), and let y be a point with h_Z(1, y) >= 0 for all of them. By mem_hull and gen it is enough to show f(1, y) >= 0 for each valid form f whose zeros span a space of dimension d. The zero set Z of f is in Fct(v), and f = c*h_Z by form_unique. At a vertex off Z both are positive, so c > 0.
isFacet_iff. The direction from the dimension condition is Fct.isFacet. Let Z be a facet. If Z is empty and d is not 0, then there is a vertex j. The face {j} contains Z, so {j} is the set of all indices. Then one vector spans R x R^d, which is false. So d = 0, and the span of the empty set has dimension 0. If Z is not empty, take forms h_F for all F in Fct(v). By facets_cut the hypotheses of Good.face hold with U = R^d. So Z is the intersection of the F in Fct(v) that contain Z. There is at least one such F, because otherwise Z would be the set of all indices. As F is a face with F not equal to the set of all indices, the maximality of Z gives Z = F.
no_three. Let (1, v_c) = s*(1, v_a) + t*(1, v_b) with three different indices. A form that is 0 at v_a and positive at the other vertices gives t > 0, and in the same way s > 0. A form that is 0 at v_c and positive at the others gives 0 > 0.

=== STATEMENTS
* face_iff : For every index set I, every d, every family v of points of R^d and every set Z of indices: Z is a face of v (there are b in R and a in R^d with b + a.v_i >= 0 for all i and Z = {i : b + a.v_i = 0}) if and only if there is a linear form f on R x R^d with f(1, v_i) >= 0 for all i and Z = {i : f(1, v_i) = 0}.
  Reader verdict: FAITHFUL
* face_empty : For every family v of points of R^d the empty set is a face of v.
  Reader verdict: FAITHFUL
* mem_hull : Let v be a finite family of points of R^d and y in R^d. If g(1, y) >= 0 for each linear form g on R x R^d that has g(1, v_i) >= 0 for all i, then y is in the convex hull of the points v_i.
  Reader verdict: FAITHFUL
* face_vertex : Let v be a finite convexly independent family of points of R^d. Then {j} is a face of v for each index j. (No condition on the affine span.)
  Reader verdict: FAITHFUL
* convexIndependent_of_faces : Let w be a family of points of R^d with any index set. If {j} is a face of w for each index j, then the family w is convexly independent.
  Reader verdict: FAITHFUL
* span_of_affine : Let v be a family of points of R^d with any index set. If the affine span of the points is R^d, then the vectors (1, v_i) span R x R^d.
  Reader verdict: FAITHFUL
* affine_of_span : Let v be a finite family of points of R^d. If the vectors (1, v_i) span R x R^d, then the affine span of the points v_i is R^d.
  Reader verdict: FAITHFUL
* Good.face : Let w be a finite family of points of R^d, let F_f be sets of indices and q_f linear forms on R x R^d, f in a finite set, and assume the condition Good: q_f(1, w_j) >= 0 for all f, j, with equality if and only if j is in F_f; and there is an open convex set U in R^d that contains all w_j, such that each y in U with q_f(1, y) >= 0 for all f is in the convex hull of the w_j. Then for each non-empty set Z of indices: Z is a face of w if and only if Z is the set of all k that are in F_f for every f with Z contained in F_f. (If no F_f contains Z, this set is the set of all indices.)
  Reader verdict: FAITHFUL
* gen : Let x be a finite family of vectors that spans a real vector space E of finite dimension, and let y be in E. Assume f(y) >= 0 for each linear form f on E with f(x_i) >= 0 for all i for which the span of {x_i : f(x_i) = 0} has dimension dim E - 1. Then h(y) >= 0 for each linear form h on E with h(x_i) >= 0 for all i.
  Reader verdict: FAITHFUL
* finrank_Eh : For every natural number d the real vector space R x R^d has dimension d + 1.
  Reader verdict: FAITHFUL
* form_unique : Let W be a linear subspace of R x R^d of dimension d, and let f and g be linear forms on R x R^d that are 0 on W, with f not 0. Then g = c*f for some real number c.
  Reader verdict: FAITHFUL
* zero_on_span : Let v be a family of points of R^d, Z a set of indices and f a linear form on R x R^d with f(1, v_i) = 0 for all i in Z. Then f is 0 on the span of the vectors (1, v_i), i in Z.
  Reader verdict: FAITHFUL
* Fct.ne_univ : Let v be a family of points of R^d for which the vectors (1, v_i) span R x R^d, and let Z be a face of v for which the vectors (1, v_i), i in Z, span a space of dimension d. Then Z is not the set of all indices.
  Reader verdict: FAITHFUL
* Fct.isFacet : Let v be a family of points of R^d for which the vectors (1, v_i) span R x R^d, and let Z be a face of v for which the vectors (1, v_i), i in Z, span a space of dimension d. Then Z is a facet: Z is a face, it is not the set of all indices, and each face that contains Z is Z or the set of all indices.
  Reader verdict: FAITHFUL
* facets_cut : Let v be a finite family of points of R^d for which the vectors (1, v_i) span R x R^d. For each face Z of v whose vectors (1, v_i), i in Z, span a space of dimension d let h_Z be a linear form with h_Z(1, v_i) >= 0 for all i and Z = {i : h_Z(1, v_i) = 0}. If y in R^d has h_Z(1, y) >= 0 for all these Z, then y is in the convex hull of the points v_i.
  Reader verdict: FAITHFUL
* isFacet_iff : Let v be a finite family of points of R^d that is a polytope (the points span R^d affinely and are convexly independent), and let Z be a set of indices. Then Z is a facet (a face that is not the set of all indices and that is contained in no face other than Z and the set of all indices) if and only if Z is a face and the vectors (1, v_i), i in Z, span a space of dimension d. (For d = 0 the empty set is the facet.)
  Reader verdict: FAITHFUL
* no_three : Let v be a finite convexly independent family of points of R^d, and let a, b, c be three different indices. Then (1, v_c) is not of the form s*(1, v_a) + t*(1, v_b) with real numbers s, t.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module Filter Topology

namespace PT4Fin

open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique dual_coord)

/-! ### Forms on `ℝ × ℝ^d` -/
abbrev Eh (d : ℕ) := ℝ × (Fin d → ℝ)

theorem face_iff {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) :
    IsFace v Z ↔ ∃ f : Dual ℝ (Eh d), (∀ i, 0 ≤ f (1, v i)) ∧ Z = {i | f (1, v i) = 0} := by
  constructor
  · rintro ⟨b, a, h1, h2⟩
    let f : Dual ℝ (Eh d) := b • LinearMap.fst ℝ ℝ (Fin d → ℝ) + ∑ k, a k • (LinearMap.proj k).comp (LinearMap.snd ℝ ℝ (Fin d → ℝ))
    have hf : ∀ i, f (1, v i) = b + ∑ k, a k * v i k := fun i => by simp [f, LinearMap.sum_apply]
    exact ⟨f, fun i => by rw [hf]; exact h1 i, by rw [h2]; ext i; simp only [Set.mem_ofPred_eq, hf]⟩
  · rintro ⟨f, h1, h2⟩
    have hf : ∀ i, f (1, v i) = f (1, 0) + ∑ k, f (0, Pi.single k 1) * v i k := fun i => by rw [dual_coord, one_mul]
    exact ⟨f (1, 0), fun k => f (0, Pi.single k 1), fun i => by rw [← hf]; exact h1 i, by rw [h2]; ext i; simp only [Set.mem_ofPred_eq, hf]⟩

theorem face_empty {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : IsFace v ∅ :=
  ⟨1, 0, fun i => by simp, by ext i; simp⟩

theorem hom_comb {d : ℕ} (a b : ℝ) (h : a + b = 1) (y z : Fin d → ℝ) : ((1, a • y + b • z) : Eh d) = a • (1, y) + b • (1, z) := by
  apply Prod.ext
  · simp [h]
  · simp

theorem convex_pos {d : ℕ} (g : Dual ℝ (Eh d)) : Convex ℝ {y : Fin d → ℝ | 0 < g (1, y)} := by
  intro y hy z hz a b ha hb hab
  simp only [Set.mem_ofPred_eq] at *
  rw [hom_comb a b hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hz
  · have := mul_pos ha' hy; have := mul_nonneg hb hz.le; linarith

theorem convex_nonneg {d : ℕ} (g : Dual ℝ (Eh d)) : Convex ℝ {y : Fin d → ℝ | 0 ≤ g (1, y)} := by
  intro y hy z hz a b ha hb hab
  simp only [Set.mem_ofPred_eq] at *
  rw [hom_comb a b hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have := mul_nonneg ha hy; have := mul_nonneg hb hz; linarith

theorem cont_form {d : ℕ} (g : Dual ℝ (Eh d)) : Continuous fun y : Fin d → ℝ => g (1, y) :=
  g.continuous_of_finiteDimensional.comp (by fun_prop)

/-- a point that satisfies all valid inequalities is in the convex hull -/
theorem mem_hull {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (y : Fin d → ℝ)
    (hy : ∀ g : Dual ℝ (Eh d), (∀ i, 0 ≤ g (1, v i)) → 0 ≤ g (1, y)) : y ∈ convexHull ℝ (Set.range v) := by
  by_contra h
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (Set.range v))
    ((Set.finite_range v).isCompact_convexHull ℝ).isClosed h
  let g : Dual ℝ (Eh d) := (f : (Fin d → ℝ) →ₗ[ℝ] ℝ).comp (LinearMap.snd ℝ ℝ (Fin d → ℝ)) - u • LinearMap.fst ℝ ℝ (Fin d → ℝ)
  have hg : ∀ z, g (1, z) = f z - u := fun z => by simp [g]
  have := hy g fun i => by rw [hg]; have := h2 (v i) (subset_convexHull ℝ _ ⟨i, rfl⟩); linarith
  rw [hg] at this
  linarith

/-- each vertex has a supporting form -/
theorem vertex_form {ι : Type} [Finite ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : ConvexIndependent ℝ v) (j : ι) :
    ∃ g : Dual ℝ (Eh d), g (1, v j) = 0 ∧ ∀ k, k ≠ j → 0 < g (1, v k) := by
  have h := (convexIndependent_iff_notMem_convexHull_sdiff.1 hv) j Set.univ
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (v '' (Set.univ \ {j})))
    (((Set.toFinite _).image v).isCompact_convexHull ℝ).isClosed h
  let g : Dual ℝ (Eh d) := (f : (Fin d → ℝ) →ₗ[ℝ] ℝ).comp (LinearMap.snd ℝ ℝ (Fin d → ℝ)) - f (v j) • LinearMap.fst ℝ ℝ (Fin d → ℝ)
  have hg : ∀ z, g (1, z) = f z - f (v j) := fun z => by simp [g]
  refine ⟨g, by rw [hg, sub_self], fun k hk => ?_⟩
  rw [hg]
  have := h2 (v k) (subset_convexHull ℝ _ ⟨k, ⟨trivial, hk⟩, rfl⟩)
  linarith

theorem face_vertex {ι : Type} [Finite ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : ConvexIndependent ℝ v) (j : ι) : IsFace v {j} := by
  obtain ⟨g, h1, h2⟩ := vertex_form v hv j
  refine (face_iff v _).2 ⟨g, fun k => ?_, ?_⟩
  · by_cases hk : k = j
    · rw [hk, h1]
    · exact (h2 k hk).le
  · ext k
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => by rw [h, h1], fun h => by by_contra hk; exact (h2 k hk).ne' h⟩

theorem convexIndependent_of_faces {ι : Type} {d : ℕ} (w : ι → Fin d → ℝ) (h : ∀ j, IsFace w {j}) : ConvexIndependent ℝ w := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hi
  obtain ⟨g, h1, h2⟩ := (face_iff w _).1 (h i)
  have hsub : w '' (s \ {i}) ⊆ {y | 0 < g (1, y)} := by
    rintro _ ⟨k, ⟨_, hk⟩, rfl⟩
    refine lt_of_le_of_ne (h1 k) fun h0 => hk ?_
    rw [h2]; exact h0.symm
  have h3 := convexHull_min hsub (convex_pos g) hi
  have h4 : i ∈ ({i} : Set ι) := rfl
  rw [h2] at h4
  exact h3.ne' h4

/-! ### Spanning -/
theorem span_of_affine {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (h : affineSpan ℝ (Set.range v) = ⊤) :
    Submodule.span ℝ (Set.range fun i => ((1, v i) : Eh d)) = ⊤ := by
  set W := Submodule.span ℝ (Set.range fun i => ((1, v i) : Eh d))
  have h1 : ∀ y : Fin d → ℝ, ((1, y) : Eh d) ∈ W := by
    intro y
    have hy : y ∈ affineSpan ℝ (Set.range v) := by rw [h]; trivial
    refine affineSpan_induction (p := fun y => ((1, y) : Eh d) ∈ W) hy ?_ ?_
    · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
    · intro c u v w hu hv hw
      have : ((1, c • (u -ᵥ v) +ᵥ w) : Eh d) = c • ((1, u) - (1, v)) + (1, w) := by
        apply Prod.ext <;> simp
      rw [this]
      exact W.add_mem (W.smul_mem _ (W.sub_mem hu hv)) hw
  rw [eq_top_iff]
  rintro ⟨t, y⟩ _
  have : ((t, y) : Eh d) = t • (1, 0) + ((1, y) - (1, 0)) := by apply Prod.ext <;> simp
  rw [this]
  exact W.add_mem (W.smul_mem _ (h1 0)) (W.sub_mem (h1 y) (h1 0))

theorem affine_of_span {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ)
    (h : Submodule.span ℝ (Set.range fun i => ((1, v i) : Eh d)) = ⊤) : affineSpan ℝ (Set.range v) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  have hp : ((1, p) : Eh d) ∈ Submodule.span ℝ (Set.range fun i => ((1, v i) : Eh d)) := by rw [h]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hp
  obtain ⟨m, hm⟩ := hp
  have h1 : ∑ i, m i = 1 := by simpa [Prod.fst_sum] using congrArg Prod.fst hm
  have h2 : ∑ i, m i • v i = p := by simpa [Prod.snd_sum] using congrArg Prod.snd hm
  rw [← h2, ← Finset.affineCombination_eq_linear_combination _ _ _ h1]
  exact affineCombination_mem_affineSpan h1 v

/-! ### The face lattice from a finite family of forms -/
/-- `q` lists forms, `F` their zero sets on the points `w`; near the hull of `w` they cut out the hull. -/
structure Good {ι Φ : Type} {d : ℕ} (F : Φ → Set ι) (w : ι → Fin d → ℝ) (q : Φ → Dual ℝ (Eh d)) : Prop where
  val : ∀ f j, 0 ≤ q f (1, w j) ∧ (q f (1, w j) = 0 ↔ j ∈ F f)
  dom : ∃ U : Set (Fin d → ℝ), IsOpen U ∧ Convex ℝ U ∧ (∀ j, w j ∈ U) ∧ ∀ y ∈ U, (∀ f, 0 ≤ q f (1, y)) → y ∈ convexHull ℝ (Set.range w)

theorem nonneg_hull {ι : Type} {d : ℕ} (w : ι → Fin d → ℝ) (g : Dual ℝ (Eh d)) (hg : ∀ i, 0 ≤ g (1, w i)) (y : Fin d → ℝ)
    (hy : y ∈ convexHull ℝ (Set.range w)) : 0 ≤ g (1, y) :=
  convexHull_min (by rintro _ ⟨i, rfl⟩; exact hg i) (convex_nonneg g) hy

/-- the faces are the intersections of the sets `F f` -/
theorem Good.face {ι Φ : Type} [Fintype ι] [Finite Φ] {d : ℕ} {F : Φ → Set ι} {w : ι → Fin d → ℝ} {q : Φ → Dual ℝ (Eh d)}
    (G : Good F w q) (Z : Set ι) (hZ : Z.Nonempty) : IsFace w Z ↔ Z = {k | ∀ f, Z ⊆ F f → k ∈ F f} := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  rw [face_iff]
  constructor
  · rintro ⟨g, hg, hZg⟩
    apply Set.Subset.antisymm
    · intro k hk f hf; exact hf hk
    intro k hk
    rw [hZg]
    by_contra hgk
    have hgk' : 0 < g (1, w k) := lt_of_le_of_ne (hg k) (Ne.symm hgk)
    obtain ⟨U, hU, hUc, hwU, hdom⟩ := G.dom
    let S := Z.toFinset
    have hS : S.Nonempty := Set.toFinset_nonempty.2 hZ
    have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    let c : ℝ := (S.card : ℝ)⁻¹
    have hc : 0 < c := inv_pos.2 hSc
    have hsum : ∑ _j ∈ S, c = 1 := by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hSc.ne'
    let z : Fin d → ℝ := ∑ j ∈ S, c • w j
    have hzU : z ∈ U := hUc.sum_mem (fun _ _ => hc.le) hsum fun j _ => hwU j
    have hz : ((1, z) : Eh d) = ∑ j ∈ S, c • ((1, w j) : Eh d) := by
      apply Prod.ext
      · rw [Prod.fst_sum]; simpa using hsum.symm
      · rw [Prod.snd_sum]; rfl
    have hval : ∀ h : Dual ℝ (Eh d), h (1, z) = ∑ j ∈ S, c * h (1, w j) := fun h => by
      rw [hz, map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    let y : ℝ → Fin d → ℝ := fun s => (1 + s) • z + (-s) • w k
    have hy : ∀ (h : Dual ℝ (Eh d)) s, h (1, y s) = (1 + s) * h (1, z) - s * h (1, w k) := fun h s => by
      simp only [y]
      rw [hom_comb (1 + s) (-s) (by ring), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    have hyc : Continuous y := by fun_prop
    have hy0 : y 0 = z := by simp [y]
    have e1 : ∀ᶠ s in 𝓝 (0 : ℝ), y s ∈ U := hyc.continuousAt.eventually_mem (hU.mem_nhds (by rw [hy0]; exact hzU))
    have e2 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ f, 0 ≤ q f (1, y s) := by
      rw [eventually_all]
      intro f
      by_cases hf : Z ⊆ F f
      · refine Eventually.of_forall fun s => ?_
        rw [hy, hval, ((G.val f k).2).2 (hk f hf), Finset.sum_eq_zero fun j hj => by
          rw [((G.val f j).2).2 (hf (Set.mem_toFinset.1 hj)), mul_zero]]
        simp
      · rw [Set.not_subset] at hf
        obtain ⟨j, hj, hjf⟩ := hf
        have hpos : 0 < q f (1, y 0) := by
          rw [hy0, hval]
          refine Finset.sum_pos' (fun j _ => mul_nonneg hc.le (G.val f j).1) ⟨j, Set.mem_toFinset.2 hj, mul_pos hc ?_⟩
          exact lt_of_le_of_ne (G.val f j).1 fun h => hjf ((G.val f j).2.1 h.symm)
        exact ((((cont_form (q f)).comp hyc).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hpos)).mono fun s hs => (le_of_lt hs))
    have e3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    obtain ⟨s, h1, h2, h3⟩ := ((e1.filter_mono nhdsWithin_le_nhds).and ((e2.filter_mono nhdsWithin_le_nhds).and e3)).exists
    have h4 := nonneg_hull w g hg _ (hdom _ h1 h2)
    rw [hy, hval, Finset.sum_eq_zero fun j hj => by
      have : j ∈ Z := Set.mem_toFinset.1 hj
      rw [hZg] at this
      rw [show g (1, w j) = 0 from this, mul_zero]] at h4
    have := mul_pos h3 hgk'
    linarith
  · intro hZe
    refine ⟨∑ f ∈ Finset.univ.filter (fun f => Z ⊆ F f), q f, fun i => ?_, ?_⟩
    · rw [LinearMap.sum_apply]; exact Finset.sum_nonneg fun f _ => (G.val f i).1
    · conv_lhs => rw [hZe]
      ext k
      simp only [Set.mem_ofPred_eq]
      rw [LinearMap.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun f _ => (G.val f k).1]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall₂_congr fun f _ => (G.val f k).2.symm

/-! ## 3. Facet inequalities generate all valid inequalities -/
/-- the forms that vanish on a set of vectors -/
theorem exists_second {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E)
    (h : Dual ℝ E) (hW : finrank ℝ W + 1 < finrank ℝ E) : ∃ h' : Dual ℝ E, (∀ y ∈ W, h' y = 0) ∧ ∀ c : ℝ, h' ≠ c • h := by
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  by_contra hc
  push Not at hc
  have h2 : W.dualAnnihilator ≤ Submodule.span ℝ {h} := by
    intro f hf
    rw [Submodule.mem_dualAnnihilator] at hf
    obtain ⟨c, rfl⟩ := hc f hf
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have h3 := (Submodule.finrank_mono h2).trans (finrank_span_le_card ({h} : Set (Dual ℝ E)))
  rw [Set.toFinset_singleton, Finset.card_singleton] at h3
  omega

/-- GEN: a vector that satisfies all facet inequalities satisfies all valid inequalities -/
theorem gen {ι : Type} [Fintype ι] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (x : ι → E)
    (hs : Submodule.span ℝ (Set.range x) = ⊤) (y : E)
    (hy : ∀ f : Dual ℝ E, (∀ i, 0 ≤ f (x i)) → finrank ℝ (Submodule.span ℝ (x '' {i | f (x i) = 0})) + 1 = finrank ℝ E → 0 ≤ f y) :
    ∀ h : Dual ℝ E, (∀ i, 0 ≤ h (x i)) → 0 ≤ h y := by
  classical
  have ext0 : ∀ f g : Dual ℝ E, (∀ i, f (x i) = g (x i)) → f = g := by
    intro f g hfg
    apply LinearMap.ext_on_range hs hfg
  suffices H : ∀ (n : ℕ) (h : Dual ℝ E), (∀ i, 0 ≤ h (x i)) → (Finset.univ.filter fun i => h (x i) ≠ 0).card = n → 0 ≤ h y from
    fun h hh => H _ h hh rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h hh hn
  by_cases h0 : h = 0
  · rw [h0]; exact le_rfl
  set W := Submodule.span ℝ (x '' {i | h (x i) = 0}) with hWd
  have hW : ∀ z ∈ W, h z = 0 := by
    intro z hz
    have : W ≤ LinearMap.ker h := by
      rw [hWd, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact hi
    exact this hz
  have hWlt : finrank ℝ W < finrank ℝ E := by
    apply Submodule.finrank_lt
    intro htop
    exact h0 (LinearMap.ext fun z => hW z (by rw [htop]; trivial))
  by_cases hfac : finrank ℝ W + 1 = finrank ℝ E
  · exact hy h hh hfac
  obtain ⟨h', h1, h2⟩ := exists_second W h (by omega)
  have hZ : ∀ i, h (x i) = 0 → h' (x i) = 0 := fun i hi => h1 _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  let S := Finset.univ.filter fun i => h (x i) ≠ 0
  have hS : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    apply h0
    apply ext0
    intro i
    by_contra hi
    have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    rw [hS] at this
    exact absurd this (Finset.notMem_empty _)
  obtain ⟨a, haS, ha⟩ := S.exists_min_image (fun i => h' (x i) / h (x i)) hS
  obtain ⟨b, hbS, hb⟩ := S.exists_max_image (fun i => h' (x i) / h (x i)) hS
  set m := h' (x a) / h (x a)
  set M := h' (x b) / h (x b)
  have hpos : ∀ i ∈ S, 0 < h (x i) := fun i hi => lt_of_le_of_ne (hh i) (Ne.symm (Finset.mem_filter.1 hi).2)
  have hr : ∀ i ∈ S, h' (x i) = h' (x i) / h (x i) * h (x i) := fun i hi => by have := (hpos i hi).ne'; field_simp
  have hmM : m < M := by
    rcases lt_or_eq_of_le (ha b hbS) with hlt | heq
    · exact hlt
    · exfalso
      apply h2 m
      apply ext0
      intro i
      rw [LinearMap.smul_apply, smul_eq_mul]
      by_cases hi : h (x i) = 0
      · rw [hi, hZ i hi, mul_zero]
      · have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
        have e1 := ha i hiS
        have e2 := hb i hiS
        have e3 : h' (x i) / h (x i) = m := le_antisymm (e2.trans heq.symm.le) e1
        rw [hr i hiS, e3]
  have drop : ∀ (g : Dual ℝ E) (c : ι), c ∈ S → g (x c) = 0 → (∀ i, h (x i) = 0 → g (x i) = 0) →
      (Finset.univ.filter fun i => g (x i) ≠ 0).card < n := by
    intro g c hc hgc hg
    rw [← hn]
    apply Finset.card_lt_card
    have hsub : (Finset.univ.filter fun i => g (x i) ≠ 0) ⊆ S := by
      intro i hi
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      intro h5
      exact (Finset.mem_filter.1 hi).2 (hg i h5)
    refine (Finset.ssubset_iff_of_subset hsub).2 ?_
    exact ⟨c, hc, fun h => (Finset.mem_filter.1 h).2 hgc⟩
  have p1 : 0 ≤ (h' - m • h) y := by
    refine ih _ (drop (h' - m • h) a haS ?_ ?_) (h' - m • h) ?_ rfl
    · have := hr a haS
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; linarith
    · intro i hi
      rw [LinearMap.sub_apply, LinearMap.smul_apply, hi, hZ i hi, smul_zero, sub_zero]
    · intro i
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hi : h (x i) = 0
      · rw [hi, hZ i hi, mul_zero, sub_zero]
      · have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
        have := mul_le_mul_of_nonneg_right (ha i hiS) (hpos i hiS).le
        have := hr i hiS
        linarith
  have p2 : 0 ≤ (M • h - h') y := by
    refine ih _ (drop (M • h - h') b hbS ?_ ?_) (M • h - h') ?_ rfl
    · have := hr b hbS
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; linarith
    · intro i hi
      rw [LinearMap.sub_apply, LinearMap.smul_apply, hi, hZ i hi, smul_zero, sub_zero]
    · intro i
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hi : h (x i) = 0
      · rw [hi, hZ i hi, mul_zero, sub_zero]
      · have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
        have := mul_le_mul_of_nonneg_right (hb i hiS) (hpos i hiS).le
        have := hr i hiS
        linarith
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at p1 p2
  have : 0 ≤ (M - m) * h y := by linarith
  exact nonneg_of_mul_nonneg_right this (sub_pos.2 hmM)

/-! ## 5. The statement -/
/-- `Z` is the vertex set of a facet: a maximal proper face -/
def IsFacet {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ

/-! ## 6. Facets by rank -/
/-- the homogenized vertices -/
abbrev hom {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : ι → Eh d := fun i => (1, v i)

theorem finrank_Eh (d : ℕ) : finrank ℝ (Eh d) = d + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; omega

/-- the faces of rank `d` (affine dimension `d - 1`) -/
abbrev Fct {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Type :=
  {Z : Set ι // IsFace v Z ∧ finrank ℝ (Submodule.span ℝ (hom v '' Z)) = d}

/-- the form of a facet is unique up to a factor -/
theorem form_unique {d : ℕ} (W : Submodule ℝ (Eh d)) (hW : finrank ℝ W = d) (f g : Dual ℝ (Eh d)) (hf0 : f ≠ 0)
    (hf : ∀ y ∈ W, f y = 0) (hg : ∀ y ∈ W, g y = 0) : ∃ c : ℝ, g = c • f := by
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [finrank_Eh, hW] at h1
  have h2 : finrank ℝ W.dualAnnihilator = 1 := by omega
  let f' : W.dualAnnihilator := ⟨f, (Submodule.mem_dualAnnihilator f).2 hf⟩
  let g' : W.dualAnnihilator := ⟨g, (Submodule.mem_dualAnnihilator g).2 hg⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' f' (fun h => hf0 (congrArg Subtype.val h))).1 h2 g'
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

theorem zero_on_span {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) (f : Dual ℝ (Eh d)) (h : ∀ i ∈ Z, f (1, v i) = 0) :
    ∀ y ∈ Submodule.span ℝ (hom v '' Z), f y = 0 := by
  intro y hy
  have : Submodule.span ℝ (hom v '' Z) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; exact h i hi
  exact this hy

theorem Fct.ne_univ {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) (F : Fct v) :
    F.1 ≠ Set.univ := by
  intro h
  have h2 := F.2.2
  rw [h, Set.image_univ, hs, finrank_top, finrank_Eh] at h2
  omega

/-- a face of rank `d` is a facet -/
theorem Fct.isFacet {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) (F : Fct v) :
    IsFacet v F.1 := by
  refine ⟨F.2.1, F.ne_univ v hs, fun Z' hZ' hsub => ?_⟩
  obtain ⟨f, hf, hfZ⟩ := (face_iff v _).1 F.2.1
  obtain ⟨g, hg, hgZ⟩ := (face_iff v _).1 hZ'
  have hf0 : f ≠ 0 := by
    rintro rfl
    apply F.ne_univ v hs
    rw [hfZ]; ext i; simp
  obtain ⟨c, rfl⟩ := form_unique _ F.2.2 f g hf0
    (zero_on_span v F.1 f fun i hi => by rw [hfZ] at hi; exact hi)
    (zero_on_span v F.1 g fun i hi => by have := hsub hi; rw [hgZ] at this; exact this)
  by_cases hc : c = 0
  · right; rw [hgZ, hc]; ext i; simp
  · left; rw [hgZ, hfZ]; ext i; simp [hc]

/-- chosen forms of the facets cut out the hull -/
theorem facets_cut {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤)
    (h : Fct v → Dual ℝ (Eh d)) (h1 : ∀ F i, 0 ≤ h F (1, v i)) (h2 : ∀ F, F.1 = {i | h F (1, v i) = 0}) (y : Fin d → ℝ)
    (hy : ∀ F, 0 ≤ h F (1, y)) : y ∈ convexHull ℝ (Set.range v) := by
  refine mem_hull v y (gen (hom v) hs (1, y) fun f hf hr => ?_)
  have hr' : finrank ℝ (Submodule.span ℝ (hom v '' {i | f (hom v i) = 0})) = d := by
    rw [finrank_Eh] at hr; omega
  let F : Fct v := ⟨{i | f (hom v i) = 0}, (face_iff v _).2 ⟨f, hf, rfl⟩, hr'⟩
  have hmem : ∀ i, f (1, v i) = 0 ↔ h F (1, v i) = 0 := fun i => by
    have : i ∈ F.1 ↔ i ∈ {i | h F (1, v i) = 0} := by rw [← h2 F]
    exact this
  obtain ⟨j, hj⟩ : ∃ j, j ∉ F.1 := by
    by_contra hc
    push Not at hc
    exact F.ne_univ v hs (Set.eq_univ_of_forall hc)
  have hfj : 0 < f (1, v j) := lt_of_le_of_ne (hf j) fun h => hj h.symm
  have hhj : 0 < h F (1, v j) := lt_of_le_of_ne (h1 F j) fun h => hj ((hmem j).2 h.symm)
  obtain ⟨c, hc⟩ := form_unique _ F.2.2 (h F) f (by intro h0; rw [h0] at hhj; exact lt_irrefl _ hhj)
    (zero_on_span v F.1 (h F) fun i hi => (hmem i).1 hi) (zero_on_span v F.1 f fun i hi => hi)
  have hcp : 0 < c := by
    rw [hc, LinearMap.smul_apply, smul_eq_mul] at hfj
    exact pos_of_mul_pos_left hfj hhj.le
  rw [hc, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg hcp.le (hy F)

/-- `IsFacet` (maximal proper face) and "face of rank `d`" agree. -/
theorem isFacet_iff {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) (Z : Set ι) :
    IsFacet v Z ↔ IsFace v Z ∧ finrank ℝ (Submodule.span ℝ (hom v '' Z)) = d := by
  have hs := span_of_affine v hv.1
  refine ⟨fun hZ => ⟨hZ.1, ?_⟩, fun h => Fct.isFacet v hs ⟨Z, h⟩⟩
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · rw [Set.image_empty, Submodule.span_empty, finrank_bot]
    by_contra hd
    have hι : Nonempty ι := by
      by_contra hι
      rw [not_nonempty_iff] at hι
      rw [Set.range_eq_empty, Submodule.span_empty] at hs
      have := finrank_Eh d
      rw [← finrank_top, ← hs, finrank_bot] at this
      omega
    obtain ⟨j⟩ := hι
    rcases hZ.2.2 {j} (face_vertex v hv.2 j) (Set.empty_subset _) with h | h
    · exact Set.singleton_ne_empty j h
    · have h3 : Set.range (hom v) = {hom v j} := by rw [← Set.image_univ, ← h, Set.image_singleton]
      rw [h3] at hs
      have h4 := finrank_span_le_card ({hom v j} : Set (Eh d)) (R := ℝ)
      rw [hs, finrank_top, finrank_Eh, Set.toFinset_singleton, Finset.card_singleton] at h4
      omega
  · choose h h1 h2 using fun F : Fct v => (face_iff v _).1 F.2.1
    have G : Good (fun F : Fct v => F.1) v h :=
      ⟨fun F j => ⟨h1 F j, by conv_rhs => rw [h2 F]
                              rfl⟩, Set.univ, isOpen_univ, convex_univ, fun _ => trivial, fun y _ hy => facets_cut v hs h h1 h2 y hy⟩
    have hZe := (G.face Z hne).1 hZ.1
    have : ∃ F : Fct v, Z ⊆ F.1 := by
      by_contra hc
      push Not at hc
      apply hZ.2.1
      rw [hZe]
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun F hF => absurd hF (hc F)
    obtain ⟨F, hF⟩ := this
    rcases hZ.2.2 F.1 F.2.1 hF with h | h
    · rw [← h]; exact F.2.2
    · exact absurd h (F.ne_univ v hs)

/-! ## 8. The theorems -/
/-- no vertex is on the line through two others -/
theorem no_three {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : ConvexIndependent ℝ v) (a b c : ι) (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (s t : ℝ) : hom v c ≠ s • hom v a + t • hom v b := by
  intro h
  have ev : ∀ g : Dual ℝ (Eh d), g (1, v c) = s * g (1, v a) + t * g (1, v b) := fun g => by
    have := congrArg g h
    rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
  obtain ⟨ga, a1, a2⟩ := vertex_form v hv a
  obtain ⟨gb, b1, b2⟩ := vertex_form v hv b
  obtain ⟨gc, c1, c2⟩ := vertex_form v hv c
  have h1 := ev ga
  rw [a1, mul_zero, zero_add] at h1
  have ht : 0 < t := pos_of_mul_pos_left (h1 ▸ a2 c hca) (a2 b hab.symm).le
  have h2 := ev gb
  rw [b1, mul_zero, add_zero] at h2
  have hs : 0 < s := pos_of_mul_pos_left (h2 ▸ b2 c hcb) (b2 a hab).le
  have h3 := ev gc
  rw [c1] at h3
  have := mul_pos hs (c2 a hca.symm)
  have := mul_pos ht (c2 b hcb.symm)
  linarith

end PT4Fin
