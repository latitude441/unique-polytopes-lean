/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThreeFin.Stab

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Let v be the vertices of P, x_i = (1, v_i) in R^4, and let a_F be coefficient vectors of facet forms. Let X be the space of all (x, a), dim X = 4 f0 + 4 f2, and let Psi(x, a) be the list of the numbers a_F . x_i for the N incident pairs i in F.
(1) `jac_surj`: the derivative D(dx, da) = (a_F . dx_i + da_F . x_i) at P maps onto R^N. If not, there are numbers m(i,F), not all zero, on the incident pairs with sum_F m(i,F) a_F = 0 for each i and sum_i m(i,F) x_i = 0 for each F. Let A be the set of all i, and B the set of all F, on which m is not zero. Three facet forms are independent, three vertices also. So m is zero on this i or this F, a contradiction.
(2) Let K = ker D, so dim K >= 4 f0 + 4 f2 - N. Let pi be a projection of X onto K. The map (Psi, pi) has a surjective derivative at P, so it carries neighbourhoods of P to neighbourhoods (inverse function theorem). So for each small k in K there is y in X near P with Psi(y) = 0 and pi(y - P) = k.
P is projectively unique, so y = (s_i M x_i, t_F a_F adj(M)) with a 4 x 4 matrix M and numbers s_i, t_F; we may take s_i = 1 for one vertex i. So y is a value of a polynomial map from a space of dimension 16 + (f0 - 1) + f2.
(4) So a C1 map from a space of dimension 15 + f0 + f2 to K covers a neighbourhood of 0. So dim K <= 15 + f0 + f2 (the range of a C1 map from a smaller space has a dense complement).

Take a linear form e with different values at all vertices. (1) `mid_le`: at each vertex i at most two facets F have a vertex p with e(p) > e(i) and a vertex q with e(q) < e(i). Let F_1, F_2, F_3 be three of them. The vector u_k = (e(i) - e(q_k)) x_(p_k) + (e(p_k) - e(i)) x_(q_k) - (e(p_k) - e(q_k)) x_i is in the plane W = {t = 0, e = 0} of R x R^3. For the facet forms a_k we have a_k(u_k) = 0, and a_k(u_l) > 0 for l /= k, because two different facets have at most two common vertices. By (2) the three vectors are independent, but dim W = 2.
(2) `tri`: vectors y_k (at most three) with linear forms g_k, g_k(y_k) = 0, g_k(y_l) > 0 for l /= k, y_k /= 0, are linearly independent: in a relation sum m_k y_k = 0 two of the coefficients have the same sign; apply the form of the third one.
(3) Each incidence (i, F) is of the sort "i is the highest vertex of F", "i is the lowest vertex of F" or "middle". For B there are at most |B| of the first and of the second sort, by (1) at most 2 |A| of the third sort. So the number is at most 2 (|A| + |B|). Let i be the highest vertex in A. If i is middle on some F in B, then the highest vertex of F is not in A, so there are fewer than |B| of the first sort; if not, then there are at most 2 (|A| - 1) of the third sort. For all vertices and facets the highest and the lowest vertex are never middle.

(`stable'`) For t near t0 the forms H_F(t) cut out the hull of w(t) inside one ball: near each point y of the hull of w(t0) there is a vertex j such that each F without j has H_F > 0 near (t0, y); if y is an extreme point of the region at the parameter t, then y + s (y - w_j(t)) stays in the region for small s > 0, so y = w_j(t). Compactness of the ball gives one neighbourhood for all y; the theorem of Krein and Milman gives the hull. By PT4Fin.Good.face the nonempty faces are then the intersections of the zero sets of the forms, and these sets are the same for t and t0. The property "the points (1, w_j) span" is open. Each single vertex is a face, so the points are in convex position.

Notes on the statements. `ProjectivelyUnique` is the labelled form, for all realizations; the proof uses it for the identity labelling. `finite_pu3` has the form of PT4Fin.finite_types: the set of the pairs (n, set of the vertex sets of the faces) for vertices numbered 0, .., n - 1. No cited theorem, no table. `Fct v` is the type of the faces of rank 3 (PT4Fin.isFacet_iff: the maximal proper faces). No hypothesis but `IsPolytope v`; no cited theorem. IsPolytope, IsFace, IsCombIso, Fct are those, imported and not changed. No hypothesis but the listed ones; no cited theorem.

=== STATEMENTS
* jac_surj : Each projectively unique 3-polytope has f0 + f2 <= 11, f0 the number of its vertices, f2 the number of its facets. Words. A d-polytope is given by the finite list of its vertices: points of R^d in convex position (each point is a vertex, no point twice) that span R^d affinely. A face is the set of the vertices at which an affine function b + a.x is 0 that is >= 0 at all vertices; the empty set and the set of all vertices are faces. A facet is a face that is not the set of all vertices and is contained in no other such face. A d-polytope P is projectively unique if EVERY isomorphism of its face lattice onto the face lattice of a d-polytope Q comes from a projective transformation that is defined on P and carries P onto Q (every realization, not only those near one; the labelled form). The labelled face lattice of a polytope with the vertices 0, .., n - 1 is the set of the vertex sets of its faces. No hypothesis but "3-polytope" and "projectively unique". The theorems do not say which types there are, and not how many.
* near : All solutions of the incidence equations near P are polytopes with the same labelled face lattice
-/

/-! # Three fin

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module Filter Topology

open scoped Matrix

set_option linter.unusedSectionVars false

namespace PT4.Pu3

open PT4Fin

abbrev R4 := Fin 4 → ℝ

/-- homogeneous coordinates -/
def co : Eh 3 ≃ₗ[ℝ] R4 where
  toFun z := Fin.cons z.1 z.2
  invFun x := (x 0, fun k => x k.succ)
  map_add' y z := by funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp
  map_smul' c z := by funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp
  left_inv z := by simp
  right_inv x := by funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp

theorem co_zero (z : Eh 3) : co z 0 = z.1 := rfl

theorem co_succ (z : Eh 3) (k : Fin 3) : co z k.succ = z.2 k := rfl

/-- the form with the coefficients a -/
def fm : R4 ≃ₗ[ℝ] Dual ℝ (Eh 3) := (dotProductEquiv ℝ (Fin 4)).trans co.dualMap

theorem fm_apply (a : R4) (z : Eh 3) : fm a z = a ⬝ᵥ co z := rfl

theorem contDiff_det {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (f : P → Matrix (Fin 4) (Fin 4) ℝ) (h : ∀ i j, ContDiff ℝ 1 fun p => f p i j) : ContDiff ℝ 1 fun p => (f p).det := by
  simp only [Matrix.det_apply]
  exact ContDiff.sum fun σ _ => (contDiff_prod fun i _ => h _ _).const_smul _

theorem contDiff_adj {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (f : P → Matrix (Fin 4) (Fin 4) ℝ) (h : ∀ i j, ContDiff ℝ 1 fun p => f p i j) (i j : Fin 4) : ContDiff ℝ 1 fun p => (f p).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_det _ fun k l => ?_
  by_cases hk : k = j
  · subst hk; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne hk]; exact h k l

section

variable {ι : Type} [Fintype ι] {v : ι → Fin 3 → ℝ}

noncomputable instance : Fintype (Fct v) := Fintype.ofFinite _

/-- the incident pairs -/
abbrev Pr (v : ι → Fin 3 → ℝ) : Type := {p : ι × Fct v // p.1 ∈ p.2.1}

noncomputable instance : Fintype (Pr v) := Fintype.ofFinite _

/-- all points and all forms -/
abbrev X (v : ι → Fin 3 → ℝ) : Type := (ι → R4) × (Fct v → R4)

/-- the incidence equations -/
def Psi (y : X v) (p : Pr v) : ℝ := y.2 p.1.2 ⬝ᵥ y.1 p.1.1

/-- the derivative of `Psi` -/
noncomputable def Dp (y : X v) : X v →L[ℝ] (Pr v → ℝ) := LinearMap.toContinuousLinearMap
  { toFun := fun z p => y.2 p.1.2 ⬝ᵥ z.1 p.1.1 + z.2 p.1.2 ⬝ᵥ y.1 p.1.1
    map_add' := fun z z' => by
      funext p
      show y.2 p.1.2 ⬝ᵥ (z.1 p.1.1 + z'.1 p.1.1) + (z.2 p.1.2 + z'.2 p.1.2) ⬝ᵥ y.1 p.1.1 = _
      rw [dotProduct_add, add_dotProduct, Pi.add_apply]; ring
    map_smul' := fun c z => by
      funext p
      show y.2 p.1.2 ⬝ᵥ (c • z.1 p.1.1) + (c • z.2 p.1.2) ⬝ᵥ y.1 p.1.1 = _
      rw [dotProduct_smul, smul_dotProduct, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring }

theorem Dp_apply (y z : X v) (p : Pr v) : Dp y z p = y.2 p.1.2 ⬝ᵥ z.1 p.1.1 + z.2 p.1.2 ⬝ᵥ y.1 p.1.1 := rfl

theorem hasDeriv_Psi (y : X v) : HasStrictFDerivAt (Psi (v := v)) (Dp y) y := by
  rw [hasStrictFDerivAt_pi']
  intro p
  have h1 : ∀ k : Fin 4, HasStrictFDerivAt (fun z : X v => z.1 p.1.1 k) ((ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.proj p.1.1).comp (ContinuousLinearMap.fst ℝ (ι → R4) (Fct v → R4)))) y :=
    fun k => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => R4) p.1.1).comp (ContinuousLinearMap.fst ℝ (ι → R4) (Fct v → R4)))).hasStrictFDerivAt
  have h2 : ∀ k : Fin 4, HasStrictFDerivAt (fun z : X v => z.2 p.1.2 k) ((ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.proj p.1.2).comp (ContinuousLinearMap.snd ℝ (ι → R4) (Fct v → R4)))) y :=
    fun k => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fct v => R4) p.1.2).comp (ContinuousLinearMap.snd ℝ (ι → R4) (Fct v → R4)))).hasStrictFDerivAt
  have h3 := HasStrictFDerivAt.fun_sum (u := Finset.univ) fun (k : Fin 4) _ => (h2 k).mul (h1 k)
  refine h3.congr_fderiv ?_
  ext z
  · simp [Dp_apply, dotProduct, Finset.sum_add_distrib]
  · simp [Dp_apply, dotProduct, Finset.sum_add_distrib, mul_comm]

/-- the configuration of the polytope -/
def base (v : ι → Fin 3 → ℝ) (a : Fct v → R4) : X v := (fun i => co (hom v i), a)

/-- **The incidence equations are independent at each 3-polytope.** -/
theorem jac_surj (hv : IsPolytope v) (a : Fct v → R4) (H : Forms v fun F => fm (a F)) : LinearMap.range (Dp (base v a)).toLinearMap = ⊤ := by
  classical
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have hs := span_of_affine v hv.1
  let m : ι → Fct v → ℝ := fun i F => if h : i ∈ F.1 then f (Pi.single ⟨(i, F), h⟩ 1) else 0
  have hm0 : ∀ i F, i ∉ F.1 → m i F = 0 := fun i F h => dite_eq_right h
  have hfe : ∀ r : Pr v → ℝ, f r = ∑ p : Pr v, r p * m p.1.1 p.1.2 := fun r => by
    conv_lhs => rw [← Finset.univ_sum_single r]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : (Pi.single p (r p) : Pr v → ℝ) = r p • Pi.single p 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have h5 : m p.1.1 p.1.2 = f (Pi.single p 1) := dite_eq_left p.2
    rw [this, map_smul, smul_eq_mul, h5]
  have hsum : ∀ r : ι → Fct v → ℝ, f (fun p => r p.1.1 p.1.2) = ∑ i, ∑ F, r i F * m i F := fun r => by
    rw [hfe]
    have e1 : ∑ p ∈ Finset.univ.filter (fun p : ι × Fct v => p.1 ∈ p.2.1), r p.1 p.2 * m p.1 p.2 = ∑ p : Pr v, r p.1.1 p.1.2 * m p.1.1 p.1.2 :=
      Finset.sum_subtype _ (fun p => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ p)) fun p : ι × Fct v => r p.1 p.2 * m p.1 p.2
    refine e1.symm.trans ?_
    rw [Finset.sum_filter_of_ne fun p _ hp => ?_]
    · exact Fintype.sum_prod_type _
    · by_contra h
      exact hp (by rw [hm0 _ _ h, mul_zero])
  -- the relation at a vertex
  have rel1 : ∀ i, ∑ F, m i F • fm (a F) = 0 := fun i => by
    refine LinearMap.ext fun z => ?_
    have h1 : f (Dp (base v a) (Pi.single i (co z), 0)) = 0 := hf ⟨_, rfl⟩
    have h2 : Dp (base v a) (Pi.single i (co z), 0) = fun p : Pr v => (fun (j : ι) (F : Fct v) => a F ⬝ᵥ (Pi.single i (co z) : ι → R4) j) p.1.1 p.1.2 := by
      funext p; rw [Dp_apply]; simp [base]
    rw [h2, hsum (fun (j : ι) (F : Fct v) => a F ⬝ᵥ (Pi.single i (co z) : ι → R4) j), Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun F _ => by rw [Pi.single_eq_of_ne hj, dotProduct_zero, zero_mul]) (fun h => absurd (Finset.mem_univ i) h)] at h1
    rw [LinearMap.zero_apply, LinearMap.sum_apply, ← h1]
    exact Finset.sum_congr rfl fun F _ => by rw [LinearMap.smul_apply, smul_eq_mul, fm_apply, Pi.single_eq_same, mul_comm]
  -- the relation at a facet
  have rel2 : ∀ F, ∑ i, m i F • hom v i = 0 := fun F => by
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_
    obtain ⟨b, rfl⟩ := fm.surjective φ
    have h1 : f (Dp (base v a) (0, Pi.single F b)) = 0 := hf ⟨_, rfl⟩
    have h2 : Dp (base v a) (0, Pi.single F b) = fun p : Pr v => (fun (j : ι) (G : Fct v) => (Pi.single F b : Fct v → R4) G ⬝ᵥ co (hom v j)) p.1.1 p.1.2 := by
      funext p; rw [Dp_apply]; simp [base]
    rw [h2, hsum (fun (j : ι) (G : Fct v) => (Pi.single F b : Fct v → R4) G ⬝ᵥ co (hom v j)), Finset.sum_comm, Finset.sum_eq_single F (fun G _ hG => Finset.sum_eq_zero fun j _ => by rw [Pi.single_eq_of_ne hG, zero_dotProduct, zero_mul]) (fun h => absurd (Finset.mem_univ F) h)] at h1
    rw [map_sum, ← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, fm_apply, Pi.single_eq_same, mul_comm]
  -- the support
  let A := Finset.univ.filter fun i => ∃ F, m i F ≠ 0
  let B := Finset.univ.filter fun F => ∃ i, m i F ≠ 0
  have hA : ∀ i, i ∈ A ↔ ∃ F, m i F ≠ 0 := fun i => by simp [A]
  have hB : ∀ F, F ∈ B ↔ ∃ i, m i F ≠ 0 := fun F => by simp [B]
  have hAn : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    refine hf0 (LinearMap.ext fun r => ?_)
    rw [hfe, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    have : m p.1.1 p.1.2 = 0 := by
      by_contra h0
      have := (hA p.1.1).2 ⟨_, h0⟩
      rw [h] at this
      exact Finset.notMem_empty _ this
    rw [this, mul_zero]
  rcases exists_low hv A B (.inl hAn) with ⟨i, hi, S, hS, hSm⟩ | ⟨F, hF, S, hS, hSm⟩
  · obtain ⟨F, hF⟩ := (hA i).1 hi
    have h1 := rel1 i
    have h0 : ∀ G, G ∉ S → m i G = 0 := fun G hG => by
      by_contra h
      exact hG ((hSm G).2 ⟨(hB G).2 ⟨i, h⟩, by by_contra h'; exact h (hm0 _ _ h')⟩)
    rw [← Finset.sum_subset (Finset.subset_univ S) fun G _ hG => by rw [h0 G hG, zero_smul]] at h1
    have h2 := indep_forms hs H S hS (m i) h1
    by_cases hFS : F ∈ S
    · exact hF (h2 F hFS)
    · exact hF (h0 F hFS)
  · obtain ⟨i, hi⟩ := (hB F).1 hF
    have h1 := rel2 F
    have h0 : ∀ j, j ∉ S → m j F = 0 := fun j hj => by
      by_contra h
      exact hj ((hSm j).2 ⟨(hA j).2 ⟨F, h⟩, by by_contra h'; exact h (hm0 _ _ h')⟩)
    rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by rw [h0 j hj, zero_smul]] at h1
    have h2 := indep_points v hv.2 S hS (fun j => m j F) h1
    by_cases hiS : i ∈ S
    · exact hi (h2 i hiS)
    · exact hi (h0 i hiS)

/-! ## 2. The realizations near P -/
/-- the points and forms with all incidences, first coordinates of the points positive -/
abbrev Tm (v : ι → Fin 3 → ℝ) : Type := {y : X v // Psi y = 0 ∧ ∀ i, 0 < y.1 i 0}

/-- the affine points -/
noncomputable def aff (t : Tm v) (i : ι) (k : Fin 3) : ℝ := t.1.1 i k.succ / t.1.1 i 0

theorem aff_hom (t : Tm v) (i : ι) : co (1, aff t i) = (t.1.1 i 0)⁻¹ • t.1.1 i := by
  have h := (t.2.2 i).ne'
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [co_zero, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h]
  · rw [co_succ, Pi.smul_apply, smul_eq_mul]
    exact div_eq_inv_mul _ _

theorem aff_cont : Continuous (aff (v := v)) := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  have h1 : ∀ k : Fin 4, Continuous fun t : Tm v => t.1.1 i k := fun k => by fun_prop
  exact (h1 _).div (h1 _) fun t => (t.2.2 i).ne'

theorem base_mem (a : Fct v → R4) (H : Forms v fun F => fm (a F)) : Psi (base v a) = 0 ∧ ∀ i, 0 < (base v a).1 i 0 :=
  ⟨by funext p; exact (H.zr p.1.2 p.1.1).2 p.2, fun i => by rw [base]; show 0 < co (hom v i) 0; rw [co_zero]; exact one_pos⟩

/-- all solutions of the incidence equations near P are polytopes with the same labelled face lattice -/
theorem near (hv : IsPolytope v) (a : Fct v → R4) (H : Forms v fun F => fm (a F)) :
    ∀ᶠ t in 𝓝 (⟨base v a, base_mem a H⟩ : Tm v), IsPolytope (aff t) ∧ IsCombIso v (aff t) (Equiv.refl ι) := by
  refine same_faces (⟨base v a, base_mem a H⟩ : Tm v) v hv aff aff_cont ?_ (fun F t => fm (t.1.2 F)) (fun F => ?_) H fun F t j hj => ?_
  · funext i k
    show co (hom v i) k.succ / co (hom v i) 0 = v i k
    rw [co_succ, co_zero]; exact div_one _
  · have : (fun q : Tm v × (Fin 3 → ℝ) => fm (q.1.1.2 F) (1, q.2)) = fun q => q.1.1.2 F 0 * 1 + ∑ k : Fin 3, q.1.1.2 F k.succ * q.2 k := by
      funext q; rw [fm_apply, dotProduct, Fin.sum_univ_succ]; rfl
    rw [this]; fun_prop
  · rw [fm_apply, aff_hom, dotProduct_smul]
    have : t.1.2 F ⬝ᵥ t.1.1 j = 0 := congrFun t.2.1 ⟨(j, F), hj⟩
    rw [this, smul_zero]

noncomputable instance (i₀ : ι) : Fintype {i : ι // i ≠ i₀} := Fintype.ofFinite _

/-- the parameters: a matrix, a factor for each vertex but one, a factor for each facet -/
abbrev Param (v : ι → Fin 3 → ℝ) (i₀ : ι) : Type := (Fin 4 → Fin 4 → ℝ) × ({i : ι // i ≠ i₀} → ℝ) × (Fct v → ℝ)

end

end PT4.Pu3
