/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DimSix.Main
public import Library.AlgebraicReal.Point

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. A labelled point family v : V -> R^d is a polytope (IsPolytope) if its points span R^d affinely and are convexly independent, that is, no point lies in the convex hull of a set of the others. A set Z of labels is a face (IsFace) if there are b and a with b + sum_k a_k v_i(k) >= 0 for all i and Z is exactly the set of labels where this is 0. A projective isomorphism of v onto w along a bijection s of the labels is a linear bijection g of R x R^d with g(1, v_i) = k_i (1, w_{s(i)}), all k_i > 0.

form_eq. The vector (1, x) is (1, 0) + sum_k x_k (0, e_k). Apply the linear form psi.

Faces and linear forms. For numbers b, a let linf(b, a) be the linear form (t, x) -> b t + sum_k a_k x_k on R x R^d, so its value at (1, x) is b + sum_k a_k x_k (linf_one). If a linear form psi is 0 at (1, v_i) for i in Z and positive for i not in Z, then Z is a face: by form_eq take b = psi(1, 0) and a_k = psi(0, e_k) (face_of_form). The converse is the definition of a face, since a number >= 0 that is not 0 is positive (form_of_face).

Points are faces, and conversely. Let V be finite and v convexly independent. The convex hull C of the points v_j, j not equal to i, is compact and does not contain v_i. By the separation theorem there are a continuous linear form f and a number u with f(v_i) < u < f(y) for all y in C. The form (t, x) -> f(x) - t f(v_i) is 0 at (1, v_i) and positive at the other (1, v_j). So {i} is a face (point_face). Conversely let every {i} be a face, and let v_i be in the convex hull of the points v_j, j in s, with i not in s. The form of the face {i} is positive at all v_j, j in s, so it is positive on their convex hull, but it is 0 at v_i. This is a contradiction, so v is convexly independent (ci_of_faces).

Affine span. If the points v_i span R^d affinely, then the vectors (1, v_i) span R x R^d: by induction over the affine span each (1, x) is in their linear span, and (s, x) = (1, x) + (s - 1)(1, 0) (hat_span). If the vectors (1, v_i) span R x R^d, then for each l the vector (0, e_l) is a combination sum_i c_i (1, v_i), so sum_i c_i = 0 and sum_i c_i v_i = e_l (unit_cert). If there are such numbers c for every l, and V is not empty, then each e_l is in the direction space of the affine span, so the affine span is R^d (aff_of_cert).

proj_polytope. Let v be a polytope and let g, k give a projective isomorphism of v onto w with the same labels. V is not empty, because the empty set does not span R^d affinely in the sense used here (the affine span of the empty set is empty). We have (1, w_i) = k_i^{-1} g(1, v_i). First, the span of the vectors (1, w_i) contains all g(1, v_i), so its preimage under g contains all (1, v_i), hence everything by hat_span. As g is onto, the vectors (1, w_i) span R x R^d, and unit_cert and aff_of_cert give that the w_i span R^d affinely. Second, let {i} be the face of v at i (point_face) with the form L = linf(b, a). The form L composed with g^{-1} has the value k_j^{-1} L(1, v_j) at (1, w_j), which is 0 for j = i and positive for the other j. So {i} is a face of w (face_of_form), and w is convexly independent by ci_of_faces.

The other results of the file.
Each polytope has a realization with algebraic vertices: hand proof.

THEOREM A. Let v = (v_i), i in V, be the vertices of a polytope of dimension d in R^d (V finite; the points are in convex position and span R^d affinely). There are points w_i of R^d, all coordinates algebraic over Q, that are the vertices of a polytope of dimension d, such that for each set Z of names: Z is the vertex set of a face of v if and only if Z is the vertex set of a face of w. THEOREM B (used for A). Let x be a point of R^N, N finite, and S a finite set of polynomials with integer coefficients. There is a point y with algebraic coordinates such that for each P in S: P(x) = 0 gives P(y) = 0, and P(x) > 0 gives P(y) > 0.

REMARK. Theorem B is a case of the transfer principle of Tarski and Seidenberg: a finite system of polynomial equations and strict inequalities over Q that has a real solution has a solution in real algebraic numbers. The proof here does not quote that theorem; Section 1 proves the case.

ONE STEP. Let L be a subfield of R that contains each real number that is algebraic over L. Let t be a real number and let x_1, .., x_N be algebraic over L(t). Claim: there is y in L^N with the signs of x, for a finite set S of polynomials over Z. If t is in L, all x_i are in L; take y = x. Now let t be outside L. Then t is transcendental over L.
(1) L contains Q, so it is dense in R, and there is an ultrafilter U on L that converges to t. No single element of L is in all of its sets, because t is not in L. Let L* be the ultrapower: functions g : L -> L, two of them equal if they agree on a set of U. L* is a field that contains L (constant functions). Say that the class of g has the standard part z (z real) if g tends to z along U. Classes with standard parts add, multiply, and have inverses (for z /= 0) with the sums, products and inverses of the standard parts.
(2) Let tau be the class of the identity. Its standard part is t. tau is transcendental over L: a polynomial over L that is 0 on a set of U is 0 at infinitely many elements, because a finite set outside t is not in U. So there is a homomorphism s0 : L(t) -> L* over L with s0(t) = tau. The set of all z in L(t) for which s0(z) has the standard part z is a field; it contains L and t; so it is L(t).
(3) The characteristic is 0, so L(t)(x_1, .., x_N) = L(t)(theta) for one theta. Let m be the minimal polynomial of theta over L(t). theta is a simple zero of m, so m changes its sign at theta. For an element s of L let m_s be the polynomial over L that we get if we replace each coefficient c of m by the value at s of a function for s0(c). By (2) the coefficients of m_s converge along U to those of m. So for each small interval around theta, m_s has values of different signs at its ends for U-almost all s, and a zero in it. Let r(s) be a zero of m_s that is nearest to theta (m_s is monic, for U-almost all s). Then r tends to theta along U, and r(s) is in L, because it is a real number that is algebraic over L. The class of r is a zero of the image of m under s0. So s0 extends to a homomorphism s1 : L(t)(theta) -> L* with s1(theta) = [r]. As in (2), s1(z) has the standard part z for each z in L(t)(theta).
(4) Let f_i : L -> L be a function for s1(x_i). If P(x) = 0, then P(s1(x_1), ..) = s1(P(x)) = 0, so P(f_1(s), ..) = 0 for U-almost all s. If P(x) > 0, then P(f_1(s), ..) tends to P(x) > 0 along U, so it is > 0 for U-almost all s. S is finite, so one s is good for all P in S. Take y_i = f_i(s).

INDUCTION. The coordinates of x are algebraic over Q(t_1, .., t_n) for some real numbers t_1, .., t_n (take the coordinates themselves). Induction on n: for n = 0 the coordinates are algebraic over Q. For n >= 1 let L be the set of all real numbers that are algebraic over Q(t_1, .., t_(n-1)). It is a field that contains each real number algebraic over it, and the x_i are algebraic over L(t_n). The step gives a point of L^N with the same signs (for P(x) = 0 and for P(x) > 0), and the induction hypothesis goes on from there.

Write v_i^ = (1, v_i) in R x R^d. We put finitely many equations and strict inequalities with integer coefficients on the coordinates of the v_i and on further real numbers, such that each solution is a polytope with the face lattice of v.
(1) FACES. If Z is the vertex set of a face, there are b, a_1, .., a_d with b + sum_k a_k v_ik = 0 for i in Z and > 0 for i not in Z. Conversely such numbers show that Z is the vertex set of a face.
(2) SETS THAT ARE NOT FACES. Let Z not be the vertex set of a face. Claim: there are numbers c_i, i in V, with sum_i c_i = 0, sum_i c_i v_i = 0, c_i >= 0 for all i not in Z, and c_i > 0 for one i not in Z. Let W be the span of the v_i^, i in Z, and K the convex hull of the v_i^, i not in Z; K is compact. If K and W are disjoint, a linear form separates them: it is < u on K and > u' on W with u < u'. A linear form that is bounded below on a linear space is 0 on it. So it is 0 on W, u' < 0, and its negative is 0 at the v_i^, i in Z, and > 0 at all others: Z would be a face. So K and W have a common point sum_(i not in Z) p_i v_i^ = sum_(i in Z) q_i v_i^, p_i >= 0 with sum 1. Take c_i = p_i outside Z and - q_i in Z. Conversely such numbers show that Z is not a face: if b + sum_k a_k v_ik is 0 on Z and > 0 outside, then 0 = sum_i c_i (b + sum_k a_k v_ik) is a sum of numbers >= 0, one of them > 0.
(3) DIMENSION. The v_i^ span R x R^d. So for each l there are u_li with sum_i u_li = 0 and sum_i u_li v_i = the unit vector e_l. Conversely such numbers show that the v_i span R^d affinely, if V is not empty.
(4) ALGEBRAIC POINT. Take all numbers v_ik, and for each set Z the numbers b, a_k, c_i, and the u_li. The finitely many conditions of (1), (2), (3) are polynomials over Z that are 0 or > 0 (a condition c_i >= 0 is "= 0" or "> 0" at the given point). Theorem B gives algebraic numbers with the same conditions. Let w_i be the new points. By (1) and (2), Z is a face of w if and only if it is a face of v, for every set Z. By (3) the w_i span R^d affinely. Each vertex v_i is a face of v (separate it from the hull of the others), so each {i} is a face of w, and the w_i are in convex position. So w is a polytope with the face lattice of v.

If an allowed projective map (a linear bijection of R x R^d that carries each v_i^ to a positive multiple of w_i^) carries the vertices of a d-polytope to points w_i, then the w_i are the vertices of a d-polytope. Proof: the w_i^ span R x R^d, so the w_i span R^d affinely. The linear form of the face {i}, composed with the inverse map, is 0 at w_i^ and > 0 at the other w_j^. So each {i} is a face, and the points are in convex position.

=== STATEMENTS
* form_eq : For every natural number d, every linear form psi : R x R^d -> R and every x in R^d: psi(1, x) = psi(1, 0) + sum over k in {0, .., d-1} of psi(0, e_k) x_k, where e_k is the k-th unit vector.
  Reader verdict: FAITHFUL
* proj_polytope : Let V be a finite type, d a natural number and v, w : V -> R^d. If v is a polytope (its points span R^d affinely and are convexly independent) and there are a linear bijection g of R x R^d and numbers k_i with k_i > 0 and g(1, v_i) = k_i (1, w_i) for every i in V, then w is a polytope. The projective isomorphism is along the identity of the labels.
  Reader verdict: FAITHFUL
* nonface_cert, not_face_of_cert, cond : So each d-polytope has a realization w of its face lattice with algebraic vertices. Let d be a natural number and let v i (i in a finite set V) be the vertices of a d-polytope in R^d, each listed once. There are points w i of R^d (i in V) with all coordinates algebraic over Q that are the vertices of a d-polytope, such that for each subset Z of V: the points v i, i in Z, are exactly the vertices of a face of v if and only if the points w i, i in Z, are exactly the vertices of a face of w.
* point_face : In a convex independent finite family each point is a face
* hat_span : The points v i span R^d affinely exactly if the (1, v i) span R x R^d; the second as a statement on the unit vectors
-/

/-! # Algebraic real

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4.Face

section general

variable {V : Type} {d : ℕ}

/-- a linear form on R x R^d as an affine form -/
theorem form_eq (ψ : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ) (x : Fin d → ℝ) : ψ (1, x) = ψ (1, 0) + ∑ k, ψ (0, Pi.single k 1) * x k := by
  have e : ((1, x) : ℝ × (Fin d → ℝ)) = (1, 0) + ∑ k, x k • ((0, Pi.single k 1) : ℝ × (Fin d → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · ext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [e, map_add, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- the affine form with the coefficients b, a as a linear form on R x R^d -/
def linf (b : ℝ) (a : Fin d → ℝ) : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ where
  toFun x := b * x.1 + ∑ k, a k * x.2 k
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring

theorem linf_one (b : ℝ) (a x : Fin d → ℝ) : linf b a (1, x) = b + ∑ k, a k * x k := by
  show b * 1 + _ = _
  rw [mul_one]

theorem face_of_form {v : V → Fin d → ℝ} {Z : Set V} (ψ : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ) (h0 : ∀ i ∈ Z, ψ (1, v i) = 0) (h1 : ∀ i, i ∉ Z → 0 < ψ (1, v i)) :
    PU6.IsFace v Z := by
  classical
  refine ⟨ψ (1, 0), fun k => ψ (0, Pi.single k 1), fun i => ?_, ?_⟩
  · rw [← form_eq]
    by_cases h : i ∈ Z
    · exact (h0 i h).ge
    · exact (h1 i h).le
  · ext i
    show i ∈ Z ↔ _ = 0
    rw [← form_eq]
    refine ⟨h0 i, fun h => ?_⟩
    by_contra hn
    exact (h1 i hn).ne' h

theorem form_of_face {v : V → Fin d → ℝ} {Z : Set V} (h : PU6.IsFace v Z) : ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i ∈ Z, b + ∑ k, a k * v i k = 0) ∧ ∀ i, i ∉ Z → 0 < b + ∑ k, a k * v i k := by
  obtain ⟨b, a, h1, rfl⟩ := h
  exact ⟨b, a, fun i hi => hi, fun i hi => lt_of_le_of_ne (h1 i) fun q => hi q.symm⟩

/-- in a convex independent finite family each point is a face -/
theorem point_face [Finite V] {v : V → Fin d → ℝ} (h : ConvexIndependent ℝ v) (i : V) : PU6.IsFace v {i} := by
  classical
  have h1 : v i ∉ convexHull ℝ (v '' {j | j ≠ i}) := fun q => h {j | j ≠ i} i q rfl
  have hfin : (v '' {j | j ≠ i}).Finite := (Set.toFinite _).image v
  have h2 : IsCompact (convexHull ℝ (v '' {j | j ≠ i})) := hfin.isCompact_convexHull ℝ
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) h2.isClosed h1
  let ψ : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ := f.toLinearMap ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ) - f (v i) • LinearMap.fst ℝ ℝ (Fin d → ℝ)
  have hψ : ∀ x, ψ (1, x) = f x - f (v i) := fun x => by simp [ψ]
  refine face_of_form ψ (fun j hj => ?_) fun j hj => ?_
  · rw [hψ, Set.mem_singleton_iff.1 hj, sub_self]
  · rw [hψ]
    have := hf (v j) (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
    linarith

theorem ci_of_faces {v : V → Fin d → ℝ} (h : ∀ i, PU6.IsFace v {i}) : ConvexIndependent ℝ v := by
  intro s i hi
  by_contra hs
  obtain ⟨b, a, h0, h1⟩ := form_of_face (h i)
  let g : (Fin d → ℝ) →ₗ[ℝ] ℝ := linf 0 a ∘ₗ LinearMap.inr ℝ ℝ (Fin d → ℝ)
  have hg : ∀ x, g x = ∑ k, a k * x k := fun x => by simp [g, linf]
  have hc : Convex ℝ {x | -b < g x} := convex_halfSpace_gt g.isLinear _
  have hsub : v '' s ⊆ {x | -b < g x} := by
    rintro _ ⟨j, hj, rfl⟩
    have hji : j ∉ ({i} : Set V) := fun q => hs (by rw [← Set.mem_singleton_iff.1 q]; exact hj)
    have := h1 j hji
    show -b < g (v j)
    rw [hg]; linarith
  have h2 : -b < g (v i) := convexHull_min hsub hc hi
  have h3 := h0 i rfl
  rw [hg] at h2
  linarith

/-- the points v i span R^d affinely exactly if the (1, v i) span R x R^d; the second as a statement on the unit vectors -/
theorem hat_span {v : V → Fin d → ℝ} (h : affineSpan ℝ (Set.range v) = ⊤) : Submodule.span ℝ (Set.range fun i => ((1, v i) : ℝ × (Fin d → ℝ))) = ⊤ := by
  have h1 : ∀ x : Fin d → ℝ, ((1, x) : ℝ × (Fin d → ℝ)) ∈ Submodule.span ℝ (Set.range fun i => ((1, v i) : ℝ × (Fin d → ℝ))) := by
    intro x
    have hx : x ∈ affineSpan ℝ (Set.range v) := by rw [h]; trivial
    refine affineSpan_induction (p := fun x => ((1, x) : ℝ × (Fin d → ℝ)) ∈ Submodule.span ℝ (Set.range fun i => ((1, v i) : ℝ × (Fin d → ℝ)))) hx ?_ ?_
    · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
    · intro c u v w hu hv hw
      have e : ((1, c • (u -ᵥ v) +ᵥ w) : ℝ × (Fin d → ℝ)) = c • ((1, u) - (1, v)) + (1, w) := by
        refine Prod.ext ?_ ?_ <;> simp
      rw [e]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ hu hv)) hw
  rw [Submodule.eq_top_iff']
  rintro ⟨s, x⟩
  have e : ((s, x) : ℝ × (Fin d → ℝ)) = (1, x) + (s - 1) • ((1, x) - (1, x - x)) + (s - 1) • ((1, x - x)  - (1, x)) + (s - 1) • (1, 0) := by
    refine Prod.ext ?_ ?_ <;> simp
  rw [e]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (h1 x) (Submodule.smul_mem _ _ (Submodule.sub_mem _ (h1 _) (h1 _))))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (h1 _) (h1 _)))) (Submodule.smul_mem _ _ (h1 0))

theorem unit_cert [Fintype V] {v : V → Fin d → ℝ} (h : Submodule.span ℝ (Set.range fun i => ((1, v i) : ℝ × (Fin d → ℝ))) = ⊤) (l : Fin d) :
    ∃ c : V → ℝ, ∑ i, c i = 0 ∧ ∀ k, ∑ i, c i * v i k = if k = l then 1 else 0 := by
  classical
  have h1 : ((0, Pi.single l 1) : ℝ × (Fin d → ℝ)) ∈ Submodule.span ℝ (Set.range fun i => ((1, v i) : ℝ × (Fin d → ℝ))) := by rw [h]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
  refine ⟨c, ?_, fun k => ?_⟩
  · have := congrArg Prod.fst hc
    simpa [Prod.fst_sum] using this
  · have := congrFun (congrArg Prod.snd hc) k
    simpa [Prod.snd_sum, Finset.sum_apply, Pi.single_apply] using this

theorem aff_of_cert [Fintype V] [Nonempty V] {v : V → Fin d → ℝ} (h : ∀ l, ∃ c : V → ℝ, ∑ i, c i = 0 ∧ ∀ k, ∑ i, c i * v i k = if k = l then 1 else 0) :
    affineSpan ℝ (Set.range v) = ⊤ := by
  classical
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ (Set.range_nonempty v)]
  have h1 : ∀ l : Fin d, (Pi.single l 1 : Fin d → ℝ) ∈ vectorSpan ℝ (Set.range v) := by
    intro l
    obtain ⟨c, c0, c1⟩ := h l
    have := weightedVSub_mem_vectorSpan (k := ℝ) (s := Finset.univ) (w := c) c0 v
    rw [Finset.weightedVSub_eq_linear_combination _ c0] at this
    have e : (Pi.single l 1 : Fin d → ℝ) = ∑ i, c i • v i := by
      ext k; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]; rw [c1 k, Pi.single_apply]
    rw [e]; exact this
  rw [Submodule.eq_top_iff']
  intro x
  have e : x = ∑ l, x l • (Pi.single l 1 : Fin d → ℝ) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (h1 l)

theorem sum_sub [Fintype V] {E : Type} [AddCommMonoid E] (P : V → Prop) [DecidablePred P] (F : V → E) (h : ∀ i, ¬ P i → F i = 0) : ∑ i, F i = ∑ i : {i // P i}, F i := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) F]
  exact (Finset.sum_filter_of_ne fun i _ hi => by by_contra q; exact hi (h i q)).symm

/-- the certificate for "Z is not a face" -/
theorem nonface_cert [Fintype V] {v : V → Fin d → ℝ} {Z : Set V} (h : ¬ PU6.IsFace v Z) :
    ∃ c : V → ℝ, (∀ i, i ∉ Z → 0 ≤ c i) ∧ ∑ i, c i = 0 ∧ (∀ k, ∑ i, c i * v i k = 0) ∧ ∃ i, i ∉ Z ∧ 0 < c i := by
  classical
  let hat : V → ℝ × (Fin d → ℝ) := fun i => (1, v i)
  let W : Submodule ℝ (ℝ × (Fin d → ℝ)) := Submodule.span ℝ (hat '' Z)
  -- a cone over the other points meets W
  have key : ∃ x ∈ convexHull ℝ (hat '' Zᶜ), x ∈ W := by
    by_contra hn
    push Not at hn
    have hfin : (hat '' Zᶜ).Finite := (Set.toFinite _).image hat
    have hd : Disjoint (convexHull ℝ (hat '' Zᶜ)) (W : Set (ℝ × (Fin d → ℝ))) := Set.disjoint_left.2 fun x hx hx' => hn x hx hx'
    obtain ⟨f, u, u', hu, huu, hu'⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ _) (hfin.isCompact_convexHull ℝ) W.convex W.closed_of_finiteDimensional hd
    have hW : ∀ x ∈ W, f x = 0 := by
      intro x hx
      by_contra hne
      have := hu' (((u' - 1) / f x) • x) (W.smul_mem _ hx)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
      linarith
    have h0 := hu' 0 W.zero_mem
    rw [map_zero] at h0
    refine h (face_of_form (-f.toLinearMap) (fun i hi => ?_) fun i hi => ?_)
    · show -(f (hat i)) = 0
      rw [hW _ (Submodule.subset_span ⟨i, hi, rfl⟩), neg_zero]
    · show 0 < -(f (hat i))
      have := hu _ (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
      linarith
  obtain ⟨x, hx, hxW⟩ := key
  obtain ⟨p, p0, p1, p2⟩ : ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∃ i, i ∉ Z ∧ 0 < p i) ∧ ((∀ i ∈ Z, p i = 0) ∧ ∑ i, p i • hat i = x) := by
    have hx' : x ∈ convexHull ℝ (Set.range fun i : (Zᶜ : Set V) => hat i) := by
      have e : (Set.range fun i : (Zᶜ : Set V) => hat i) = hat '' Zᶜ := by ext y; simp
      rw [e]; exact hx
    rw [convexHull_range_eq_exists_affineCombination] at hx'
    obtain ⟨s, w, w0, w1, rfl⟩ := hx'
    rw [Finset.affineCombination_eq_linear_combination _ _ _ w1]
    let p : V → ℝ := fun i => if hi : i ∈ Zᶜ then (if (⟨i, hi⟩ : (Zᶜ : Set V)) ∈ s then w ⟨i, hi⟩ else 0) else 0
    have pv : ∀ i : (Zᶜ : Set V), p i = if i ∈ s then w i else 0 := fun i => by simp only [p]; rw [dif_pos i.2]
    have pz : ∀ i ∈ Z, p i = 0 := fun i hi => by simp only [p]; rw [dif_neg (fun q => q hi)]
    have p0 : ∀ i, 0 ≤ p i := by
      intro i
      by_cases hi : i ∈ Z
      · rw [pz i hi]
      · rw [pv ⟨i, hi⟩]
        split_ifs with q
        · exact w0 _ q
        · exact le_rfl
    refine ⟨p, p0, ?_, pz, ?_⟩
    · by_contra hn
      push Not at hn
      have : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi => by
        have h1 := hn i i.2
        have h2 := p0 i
        rw [pv, if_pos hi] at h1 h2
        exact le_antisymm h1 h2
      rw [w1] at this
      exact one_ne_zero this
    · have h1 : ∑ i, p i • hat i = ∑ i : (Zᶜ : Set V), p i • hat i := sum_sub (· ∈ Zᶜ) _ fun i hi => by rw [pz i (not_not.1 hi), zero_smul]
      rw [h1]
      simp only [pv, ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
  obtain ⟨q, hq⟩ : ∃ q : V → ℝ, (∀ i, i ∉ Z → q i = 0) ∧ ∑ i, q i • hat i = x := by
    have h1 : x ∈ Submodule.span ℝ (Set.range fun i : Z => hat i) := by
      have e : (Set.range fun i : Z => hat i) = hat '' Z := by ext y; simp
      rw [e]; exact hxW
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
    refine ⟨fun i => if hi : i ∈ Z then c ⟨i, hi⟩ else 0, fun i hi => dif_neg hi, ?_⟩
    rw [← hc]
    refine (sum_sub (· ∈ Z) _ fun i hi => by beta_reduce; rw [dif_neg hi, zero_smul]).trans (Finset.sum_congr rfl fun i _ => ?_)
    beta_reduce; rw [dif_pos i.2]
  have hsum : ∑ i, (p i - q i) • hat i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [p2.2, hq.2, sub_self]
  refine ⟨fun i => p i - q i, fun i hi => ?_, ?_, fun k => ?_, ?_⟩
  · show 0 ≤ p i - q i
    rw [hq.1 i hi, sub_zero]; exact p0 i
  · have := congrArg Prod.fst hsum
    simpa [Prod.fst_sum, hat] using this
  · have := congrFun (congrArg Prod.snd hsum) k
    simpa [Prod.snd_sum, Finset.sum_apply, hat] using this
  · obtain ⟨i, hi, hi'⟩ := p1
    exact ⟨i, hi, by show 0 < p i - q i; rw [hq.1 i hi, sub_zero]; exact hi'⟩

theorem not_face_of_cert [Fintype V] {v : V → Fin d → ℝ} {Z : Set V} {c : V → ℝ} (h1 : ∀ i, i ∉ Z → 0 ≤ c i) (h2 : ∑ i, c i = 0)
    (h3 : ∀ k, ∑ i, c i * v i k = 0) (h4 : ∃ i, i ∉ Z ∧ 0 < c i) : ¬ PU6.IsFace v Z := by
  classical
  intro h
  obtain ⟨b, a, f0, f1⟩ := form_of_face h
  have e : ∑ i, c i * (b + ∑ k, a k * v i k) = 0 := by
    have : ∀ i, c i * (b + ∑ k, a k * v i k) = b * c i + ∑ k, a k * (c i * v i k) := by
      intro i; rw [mul_add, Finset.mul_sum, mul_comm]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    simp only [this, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, h2, mul_zero, zero_add, Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => by rw [← Finset.mul_sum, h3 k, mul_zero]
  have nn : ∀ i ∈ Finset.univ, 0 ≤ c i * (b + ∑ k, a k * v i k) := by
    intro i _
    by_cases hi : i ∈ Z
    · rw [f0 i hi, mul_zero]
    · exact mul_nonneg (h1 i hi) (f1 i hi).le
  obtain ⟨i, hi, hi'⟩ := h4
  have := (Finset.sum_eq_zero_iff_of_nonneg nn).1 e i (Finset.mem_univ _)
  exact (mul_pos hi' (f1 i hi)).ne' this

/-! ### Algebraic realization -/
/-- names of the numbers: coordinates; b, a_k and c_i for each set Z; -/
abbrev Nm (V : Type) (d : ℕ) : Type := (V × Fin d) ⊕ (Set V × Fin d) ⊕ (Set V) ⊕ (Set V × V) ⊕ (Fin d × V)

/-- names of the conditions -/
abbrev Cd (V : Type) (d : ℕ) : Type := (Set V × V) ⊕ (Set V × V) ⊕ (Set V) ⊕ (Set V × Fin d) ⊕ (Fin d) ⊕ (Fin d × Fin d)

open MvPolynomial in
/-- the conditions -/
noncomputable def cond [Fintype V] : Cd V d → MvPolynomial (Nm V d) ℤ
  | .inl (Z, i) => X (.inr (.inr (.inl Z))) + ∑ k, X (.inr (.inl (Z, k))) * X (.inl (i, k))
  | .inr (.inl (Z, i)) => X (.inr (.inr (.inr (.inl (Z, i)))))
  | .inr (.inr (.inl Z)) => ∑ i, X (.inr (.inr (.inr (.inl (Z, i)))))
  | .inr (.inr (.inr (.inl (Z, k)))) => ∑ i, X (.inr (.inr (.inr (.inl (Z, i))))) * X (.inl (i, k))
  | .inr (.inr (.inr (.inr (.inl l)))) => ∑ i, X (.inr (.inr (.inr (.inr (l, i)))))
  | .inr (.inr (.inr (.inr (.inr (l, k))))) => ∑ i, X (.inr (.inr (.inr (.inr (l, i))))) * X (.inl (i, k)) - C (if k = l then 1 else 0)

/-- a projective image of a polytope, with the same names of the vertices, is a polytope -/
theorem proj_polytope [Fintype V] {v w : V → Fin d → ℝ} (hv : PU6.IsPolytope v) (h : PU6.IsProjIso v w (Equiv.refl V)) : PU6.IsPolytope w := by
  classical
  obtain ⟨g, k, hg⟩ := h
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hv.1
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at this
    exact bot_ne_top this
  have hg' : ∀ i, ((1, w i) : ℝ × (Fin d → ℝ)) = (k i)⁻¹ • g (1, v i) := fun i => by
    rw [(hg i).2, smul_smul, inv_mul_cancel₀ (hg i).1.ne', one_smul]; rfl
  refine ⟨aff_of_cert (unit_cert ?_), ci_of_faces fun i => ?_⟩
  · have h1 : ∀ i, g (1, v i) ∈ Submodule.span ℝ (Set.range fun i => ((1, w i) : ℝ × (Fin d → ℝ))) := fun i => by
      rw [(hg i).2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h2 : Submodule.span ℝ (Set.range fun i => ((1, v i) : ℝ × (Fin d → ℝ))) ≤ (Submodule.span ℝ (Set.range fun i => ((1, w i) : ℝ × (Fin d → ℝ)))).comap g.toLinearMap :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h1 i)
    rw [hat_span hv.1] at h2
    rw [Submodule.eq_top_iff']
    intro x
    have := h2 (show g.symm x ∈ ⊤ from trivial)
    rw [Submodule.mem_comap] at this
    simpa using this
  · obtain ⟨b, a, h0, h1⟩ := form_of_face (point_face hv.2 i)
    have e : ∀ j, (linf b a ∘ₗ g.symm.toLinearMap) (1, w j) = (k j)⁻¹ * (b + ∑ m, a m * v j m) := fun j => by
      rw [hg' j, map_smul, smul_eq_mul, ← linf_one]; simp
    refine face_of_form (linf b a ∘ₗ g.symm.toLinearMap) (fun j hj => ?_) fun j hj => ?_
    · rw [e, h0 j hj, mul_zero]
    · rw [e]; exact mul_pos (inv_pos.2 (hg j).1) (h1 j hj)

end general

end PT4.Face
