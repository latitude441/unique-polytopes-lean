/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FinitelyManyFacets.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Stability of the face lattice for continuous families

=== HAND PROOF
(`stable'`) Let B be an open ball around 0 that contains the points w(y0), and let S(y) be the set of the points z of the closed ball at which all forms H_F(y) are >= 0. For y near y0 the points w(y) are in B, and H_F(y) is positive at w_j(y) for j not in F. For each z of the closed ball one of two conditions holds for y near y0, and by compactness for all z at once: some H_F(y) is negative at z,
or z is in B and there is an index j such that all H_F(y) with j not in F are positive at z. In the second case at y0, z is a convex combination of the w_i(y0), and j is an index with a positive coefficient.
Let z be an extreme point of S(y), and take such a j. If z is not w_j(y), then the segment from w_j(y) to z can be extended a little beyond z inside S(y): the forms with j in F are 0 at w_j(y) and >= 0 at z, and the others are positive at z. So z is no extreme point, a contradiction. By Krein and Milman S(y) is the convex hull of the points w_j(y).
(`simplex_form'`) The hyperplane of a facet with d vertices is given by a determinant in the vertices, so it follows the vertices continuously.
(`move'`) By the two steps before, w(y) is for y near y0 a polytope with the same face lattice and the same labels. Projective uniqueness for the identity labelling gives the linear isomorphism g.

=== STATEMENTS
* stable' : Let points w(y) and forms H_F(y) depend continuously on a point y of a topological space, let H_F(y) be 0 at w_j(y) for all j in F, and let the forms H_F(y0) be >= 0 on the points w(y0), be 0 exactly for j in F, and cut out the convex hull of the points w(y0). Then for all y near y0 the forms H_F(y) are >= 0 on the points w(y), are 0 exactly for j in F, and cut out the convex hull of the points w(y) near that hull.
* span_eventually' : the condition that the points span is open
* simplex_form' : the hyperplane of a facet with d vertices follows its vertices
* move' : Let P be projectively unique with vertices v_j, let points w(y) depend continuously on y with w(y0) = v, and let each facet with more than d vertices keep a form that depends continuously on y and is 0 at the moved vertices of the facet. Then for all y near y0 there are a linear isomorphism g of R^(d+1) and k_j > 0 with g(1, v_j) = k_j (1, w_j(y)).

=== FIDELITY
The definitions are those of `Library/FinitelyManyFacets/Main.lean`. The parameter y is a point of any topological space. The hypotheses are the continuity of y ↦ w(y) and of (y, z) ↦ H_F(y)(1, z), and the zeros of H_F(y) at the vertices of F.
-/

open Module Filter Topology

namespace PT4Stab
open PT4Fin
open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique dual_coord)

/-- spanning is an open condition -/
theorem span_eventually' {Y : Type} [TopologicalSpace Y] (y₀ : Y) {ι : Type} [Fintype ι] {d : ℕ} (w : Y → ι → Fin d → ℝ) (hw : Continuous w)
    (h : Submodule.span ℝ (Set.range fun i => ((1, w y₀ i) : Eh d)) = ⊤) :
    ∀ᶠ t in 𝓝 y₀, Submodule.span ℝ (Set.range fun i => ((1, w t i) : Eh d)) = ⊤ := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ (fun i => ((1, w y₀ i) : Eh d))
  have : Fintype κ := Fintype.ofInjective a ha
  have hc : Fintype.card κ = finrank ℝ (Eh d) := by
    rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hsp, h, finrank_top]
  have ho : IsOpen {f : κ → Eh d | LinearIndependent ℝ f} := isOpen_setOfPred_linearIndependent
  have hcont : Continuous fun t : Y => (fun c : κ => ((1, w t (a c)) : Eh d)) := by fun_prop
  filter_upwards [(ho.preimage hcont).mem_nhds hli] with t ht
  have ht' : LinearIndependent ℝ (fun c : κ => ((1, w t (a c)) : Eh d)) := ht
  rw [eq_top_iff, ← ht'.span_eq_top_of_card_eq_finrank' hc]
  apply Submodule.span_mono
  rintro _ ⟨c, rfl⟩
  exact ⟨a c, rfl⟩

/-- STABILITY: the property `Good` persists for a continuous family of points (any parameter space `Y`) on which the forms keep their zeros. -/
theorem stable' {Y : Type} [TopologicalSpace Y] (y₀ : Y) {ι Φ : Type} [Fintype ι] [Finite Φ] {d : ℕ} (F : Φ → Set ι) (w : Y → ι → Fin d → ℝ) (hw : Continuous w)
    (H : Φ → Y → Dual ℝ (Eh d)) (hH : ∀ f, Continuous fun p : Y × (Fin d → ℝ) => H f p.1 (1, p.2))
    (hz : ∀ f t, ∀ j ∈ F f, H f t (1, w t j) = 0)
    (h0 : ∀ f j, 0 ≤ H f y₀ (1, w y₀ j) ∧ (H f y₀ (1, w y₀ j) = 0 ↔ j ∈ F f))
    (hdom : ∀ y, (∀ f, 0 ≤ H f y₀ (1, y)) → y ∈ convexHull ℝ (Set.range (w y₀))) :
    ∀ᶠ t in 𝓝 y₀, Good F (w t) (fun f => H f t) := by
  classical
  -- a ball
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Fin d → ℝ)).1 (Set.finite_range (w y₀)).isBounded
  have hwj : ∀ j, Continuous fun t => w t j := fun j => (continuous_apply j).comp hw
  have a1 : ∀ᶠ t in 𝓝 y₀, ∀ j, w t j ∈ Metric.ball (0 : Fin d → ℝ) R := by
    rw [eventually_all]
    exact fun j => (hwj j).continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (hR ⟨j, rfl⟩))
  have a2 : ∀ᶠ t in 𝓝 y₀, ∀ f j, j ∉ F f → 0 < H f t (1, w t j) := by
    rw [eventually_all]; intro f
    rw [eventually_all]; intro j
    by_cases hj : j ∈ F f
    · exact Eventually.of_forall fun t h => absurd hj h
    · have hpos : 0 < H f y₀ (1, w y₀ j) := lt_of_le_of_ne (h0 f j).1 fun h => hj ((h0 f j).2.1 h.symm)
      have hc : Continuous fun t => H f t (1, w t j) := (hH f).comp (continuous_id.prodMk (hwj j))
      exact (hc.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hpos)).mono fun t ht _ => ht
  have a3 : ∀ᶠ t in 𝓝 y₀, ∀ y ∈ Metric.closedBall (0 : Fin d → ℝ) R,
      (∃ f, H f t (1, y) < 0) ∨ (y ∈ Metric.ball (0 : Fin d → ℝ) R ∧ ∃ j, ∀ f, j ∉ F f → 0 < H f t (1, y)) := by
    refine (isCompact_closedBall (0 : Fin d → ℝ) R).eventually_forall_of_forall_eventually (x₀ := y₀)
      (P := fun t y => (∃ f, H f t (1, y) < 0) ∨ (y ∈ Metric.ball (0 : Fin d → ℝ) R ∧ ∃ j, ∀ f, j ∉ F f → 0 < H f t (1, y))) ?_
    intro y _
    by_cases hy : ∀ f, 0 ≤ H f y₀ (1, y)
    · have hyh := hdom y hy
      have hyb : y ∈ Metric.ball (0 : Fin d → ℝ) R := convexHull_min hR (convex_ball _ _) hyh
      rw [convexHull_range_eq_exists_affineCombination] at hyh
      obtain ⟨s, m, hm0, hm1, rfl⟩ := hyh
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hm1] at *
      obtain ⟨j, hj, hmj⟩ : ∃ j ∈ s, 0 < m j := by
        by_contra h
        push Not at h
        have := Finset.sum_nonpos h
        linarith
      have hval : ∀ f, H f y₀ (1, ∑ i ∈ s, m i • w y₀ i) = ∑ i ∈ s, m i * H f y₀ (1, w y₀ i) := by
        intro f
        have : ((1, ∑ i ∈ s, m i • w y₀ i) : Eh d) = ∑ i ∈ s, m i • ((1, w y₀ i) : Eh d) := by
          apply Prod.ext
          · rw [Prod.fst_sum]; simpa using hm1.symm
          · rw [Prod.snd_sum]; rfl
        rw [this, map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
      have hpos : ∀ f, j ∉ F f → 0 < H f y₀ (1, ∑ i ∈ s, m i • w y₀ i) := by
        intro f hf
        rw [hval]
        refine Finset.sum_pos' (fun i hi => mul_nonneg (hm0 i hi) (h0 f i).1) ⟨j, hj, mul_pos hmj ?_⟩
        exact lt_of_le_of_ne (h0 f j).1 fun h => hf ((h0 f j).2.1 h.symm)
      have b1 : ∀ᶠ p : Y × (Fin d → ℝ) in 𝓝 (y₀, ∑ i ∈ s, m i • w y₀ i), p.2 ∈ Metric.ball (0 : Fin d → ℝ) R :=
        continuous_snd.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hyb)
      have b2 : ∀ᶠ p : Y × (Fin d → ℝ) in 𝓝 (y₀, ∑ i ∈ s, m i • w y₀ i), ∀ f, j ∉ F f → 0 < H f p.1 (1, p.2) := by
        rw [eventually_all]; intro f
        by_cases hf : j ∈ F f
        · exact Eventually.of_forall fun t h => absurd hf h
        · exact ((hH f).tendsto (y₀, ∑ i ∈ s, m i • w y₀ i)).eventually (lt_mem_nhds (hpos f hf)) |>.mono fun t ht _ => ht
      filter_upwards [b1, b2] with p h1 h2
      exact Or.inr ⟨h1, j, h2⟩
    · push Not at hy
      obtain ⟨f, hf⟩ := hy
      exact (((hH f).tendsto (y₀, y)).eventually (gt_mem_nhds hf)).mono fun p hp => Or.inl ⟨f, hp⟩
  filter_upwards [a1, a2, a3] with t h1 h2 h3
  have hval : ∀ f j, 0 ≤ H f t (1, w t j) ∧ (H f t (1, w t j) = 0 ↔ j ∈ F f) := by
    intro f j
    by_cases hj : j ∈ F f
    · rw [hz f t j hj]; exact ⟨le_rfl, fun _ => hj, fun _ => rfl⟩
    · exact ⟨(h2 f j hj).le, fun h => absurd h (h2 f j hj).ne', fun h => absurd h hj⟩
  refine ⟨hval, Metric.ball 0 R, Metric.isOpen_ball, convex_ball _ _, h1, ?_⟩
  let S : Set (Fin d → ℝ) := Metric.closedBall 0 R ∩ {y | ∀ f, 0 ≤ H f t (1, y)}
  have hScl : IsClosed {y : Fin d → ℝ | ∀ f, 0 ≤ H f t (1, y)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_le continuous_const (cont_form _)
  have hSc : IsCompact S := (isCompact_closedBall _ _).inter_right hScl
  have hSx : Convex ℝ S := by
    refine (convex_closedBall _ _).inter ?_
    rw [Set.ofPred_forall]
    exact convex_iInter fun f => convex_nonneg _
  have hext : S.extremePoints ℝ ⊆ Set.range (w t) := by
    intro y hy
    obtain ⟨⟨hyb, hyf⟩, hye⟩ := hy
    rcases h3 y hyb with ⟨f, hf⟩ | ⟨hyo, j, hj⟩
    · exact absurd (hyf f) (not_le.2 hf)
    refine ⟨j, ?_⟩
    let y1 : ℝ → Fin d → ℝ := fun s => (1 + s) • y + (-s) • w t j
    have hy1 : ∀ (h : Dual ℝ (Eh d)) s, h (1, y1 s) = (1 + s) * h (1, y) - s * h (1, w t j) := fun h s => by
      simp only [y1]
      rw [hom_comb (1 + s) (-s) (by ring), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    have hyc : Continuous y1 := by fun_prop
    have hy0 : y1 0 = y := by simp [y1]
    have e1 : ∀ᶠ s in 𝓝 (0 : ℝ), y1 s ∈ Metric.ball (0 : Fin d → ℝ) R :=
      hyc.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (by rw [hy0]; exact hyo))
    have e2 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ f, j ∉ F f → 0 < H f t (1, y1 s) := by
      rw [eventually_all]; intro f
      by_cases hf : j ∈ F f
      · exact Eventually.of_forall fun t h => absurd hf h
      · have hpos : 0 < H f t (1, y1 0) := by rw [hy0]; exact hj f hf
        exact (((cont_form (H f t)).comp hyc).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hpos)).mono fun s hs _ => hs
    have e3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    obtain ⟨s, g1, g2, g3⟩ := ((e1.filter_mono nhdsWithin_le_nhds).and ((e2.filter_mono nhdsWithin_le_nhds).and e3)).exists
    have m1 : y1 s ∈ S := by
      refine ⟨Metric.ball_subset_closedBall g1, fun f => ?_⟩
      by_cases hf : j ∈ F f
      · rw [hy1, hz f t j hf, mul_zero, sub_zero]; exact mul_nonneg (by linarith) (hyf f)
      · exact (g2 f hf).le
    have m2 : w t j ∈ S := ⟨Metric.ball_subset_closedBall (h1 j), fun f => (hval f j).1⟩
    refine hye m2 m1 ⟨s / (1 + s), 1 / (1 + s), by positivity, by positivity, by field_simp; ring, ?_⟩
    simp only [y1]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  intro y hy hyf
  have hyS : y ∈ S := ⟨Metric.ball_subset_closedBall hy, hyf⟩
  rw [← closure_convexHull_extremePoints hSc hSx] at hyS
  exact closure_minimal (convexHull_mono hext) ((Set.finite_range (w t)).isCompact_convexHull ℝ).isClosed hyS



theorem simplex_form' {Y : Type} [TopologicalSpace Y] (y₀ : Y) {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤)
    (S : Fct v) (hS : S.1.ncard ≤ d) (a : Dual ℝ (Eh d)) (ha : S.1 = {i | a (1, v i) = 0})
    (w : Y → ι → Fin d → ℝ) (hw : Continuous w) (hw0 : w y₀ = v) :
    ∃ H : Y → Dual ℝ (Eh d), (Continuous fun p : Y × (Fin d → ℝ) => H p.1 (1, p.2)) ∧ H y₀ = a ∧
      ∀ t, ∀ j ∈ S.1, H t (1, w t j) = 0 := by
  classical
  have hfin : finrank ℝ (Submodule.span ℝ (hom v '' S.1)) = d := S.2.2
  have hle : d ≤ S.1.ncard := by
    have h1 := finrank_span_le_card (R := ℝ) (hom v '' S.1)
    rw [← Set.ncard_eq_toFinset_card'] at h1
    have h2 := Set.ncard_image_le (f := hom v) (Set.toFinite S.1)
    omega
  have hcard : Nat.card S.1 = d := by rw [Nat.card_coe_set_eq]; omega
  let e : Fin d ≃ S.1 := (Finite.equivFinOfCardEq hcard).symm
  let b : Basis (Fin (d + 1)) ℝ (Eh d) := Module.finBasisOfFinrankEq ℝ (Eh d) (finrank_Eh d)
  let m : Y → Fin (d + 1) → Eh d := fun t => Fin.cons 0 fun k => (1, w t (e k))
  let D : Y → Dual ℝ (Eh d) := fun t => b.det.toMultilinearMap.toLinearMap (m t) 0
  have hD : ∀ t y, D t y = b.det (Fin.cons y fun k => ((1, w t (e k)) : Eh d)) := by
    intro t y
    show b.det (Function.update (m t) 0 y) = _
    congr 1
    exact Fin.update_cons_zero _ _ _
  have hwj : ∀ j, Continuous fun t => w t j := fun j => (continuous_apply j).comp hw
  have hcont : Continuous fun p : Y × (Fin d → ℝ) => D p.1 (1, p.2) := by
    simp only [hD, Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [Basis.toMatrix_apply]
    have hr : Continuous (fun x : Eh d => b.coord i x) := (b.coord i).continuous_of_finiteDimensional
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.cons_zero]
      exact hr.comp (continuous_const.prodMk continuous_snd)
    · simp only [Fin.cons_succ]
      exact hr.comp (continuous_const.prodMk ((hwj _).comp continuous_fst))
  have hz : ∀ t, ∀ j ∈ S.1, D t (1, w t j) = 0 := by
    intro t j hj
    rw [hD]
    refine b.det.map_eq_zero_of_eq _ (i := 0) (j := (e.symm ⟨j, hj⟩).succ) ?_ (Fin.succ_ne_zero _).symm
    simp
  have hai : ∀ i ∈ S.1, a (1, v i) = 0 := fun i hi => by rw [ha] at hi; exact hi
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply S.ne_univ v hs
    rw [ha]; ext i; simp
  obtain ⟨c, hc⟩ := form_unique _ S.2.2 a (D y₀) ha0 (zero_on_span v S.1 a hai)
    (zero_on_span v S.1 (D y₀) fun i hi => by have := hz y₀ i hi; rwa [hw0] at this)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S.1 := by
      by_contra h
      push Not at h
      exact S.ne_univ v hs (Set.eq_univ_of_forall h)
    have hr : Set.range (fun k : Fin d => hom v (e k)) = hom v '' S.1 := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨_, (e k).2, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨e.symm ⟨i, hi⟩, by simp⟩
    have hli0 : LinearIndependent ℝ (fun k : Fin d => hom v (e k)) := by
      rw [linearIndependent_iff_card_eq_finrank_span, hr, Fintype.card_fin]
      exact hfin.symm
    have hnot : hom v j ∉ Submodule.span ℝ (Set.range fun k : Fin d => hom v (e k)) := by
      rw [hr]
      intro h
      exact hj (by rw [ha]; exact zero_on_span v S.1 a hai _ h)
    have hli : LinearIndependent ℝ (Fin.cons (hom v j) fun k : Fin d => hom v (e k) : Fin (d + 1) → Eh d) :=
      linearIndependent_finCons.2 ⟨hli0, hnot⟩
    have hspan := hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, finrank_Eh])
    have hu := (Module.Basis.is_basis_iff_det b).1 ⟨hli, hspan⟩
    apply hu.ne_zero
    have h5 := congrArg (fun f : Dual ℝ (Eh d) => f (1, v j)) hc
    simp only [hD, hw0, LinearMap.zero_apply] at h5
    exact h5
  refine ⟨fun t => c⁻¹ • D t, ?_, ?_, fun t j hj => ?_⟩
  · simp only [LinearMap.smul_apply]
    exact hcont.const_smul c⁻¹
  · show c⁻¹ • D y₀ = a
    rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · show c⁻¹ • D t (1, w t j) = 0
    rw [hz t j hj, smul_zero]

/-! ## 3. A move of vertices and of the hyperplanes of the facets that are not simplices -/

/-- If the vertices move along a path and the forms of the facets with more than `d` vertices follow, then projective uniqueness gives for small times a
linear map that carries each vertex to its new place, up to a positive factor. -/
theorem move' {Y : Type} [TopologicalSpace Y] (y₀ : Y) {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v)
    (h : Fct v → Dual ℝ (Eh d)) (h1 : ∀ F i, 0 ≤ h F (1, v i)) (h2 : ∀ F, F.1 = {i | h F (1, v i) = 0})
    (w : Y → ι → Fin d → ℝ) (hwc : Continuous w) (hw0 : w y₀ = v)
    (H : Fct v → Y → Dual ℝ (Eh d)) (hHc : ∀ F, d < F.1.ncard → Continuous fun p : Y × (Fin d → ℝ) => H F p.1 (1, p.2))
    (hH0 : ∀ F, d < F.1.ncard → H F y₀ = h F) (hHz : ∀ F, d < F.1.ncard → ∀ t, ∀ j ∈ F.1, H F t (1, w t j) = 0) :
    ∀ᶠ t in 𝓝 y₀, ∃ (g : Eh d ≃ₗ[ℝ] Eh d) (k : ι → ℝ), ∀ j, 0 < k j ∧ g (1, v j) = k j • ((1, w t j) : Eh d) := by
  classical
  have hs := span_of_affine v hv.1
  have key : ∀ F : Fct v, ∃ H' : Y → Dual ℝ (Eh d), (Continuous fun p : Y × (Fin d → ℝ) => H' p.1 (1, p.2)) ∧ H' y₀ = h F ∧
      ∀ t, ∀ j ∈ F.1, H' t (1, w t j) = 0 := by
    intro F
    by_cases hF : d < F.1.ncard
    · exact ⟨H F, hHc F hF, hH0 F hF, hHz F hF⟩
    · exact simplex_form' y₀ v hs F (not_lt.1 hF) (h F) (h2 F) w hwc hw0
  choose G hGc hG0 hGz using key
  have hst := stable' y₀ (fun F : Fct v => F.1) w hwc G hGc hGz
    (fun F j => by
      rw [hG0, hw0]
      refine ⟨h1 F j, ?_⟩
      conv_rhs => rw [h2 F]
      rfl)
    (fun y hy => by
      rw [hw0]
      exact facets_cut v hs h h1 h2 y fun F => by rw [← hG0]; exact hy F)
  have G0 := hst.self_of_nhds
  rw [hw0] at G0
  have hsp := span_eventually' y₀ w hwc (by rw [hw0]; exact hs)
  filter_upwards [hst, hsp] with t Gt hspt
  have hfaces : ∀ Z, IsFace v Z ↔ IsFace (w t) Z := by
    intro Z
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => face_empty _, fun _ => face_empty _⟩
    · rw [G0.face Z hne, Gt.face Z hne]
  have hwP : IsPolytope (w t) :=
    ⟨affine_of_span _ hspt, convexIndependent_of_faces _ fun j => (hfaces _).1 (face_vertex v hv.2 j)⟩
  obtain ⟨g, k, hg⟩ := hU ι (w t) hwP (Equiv.refl ι) fun Z => by
    rw [Equiv.coe_refl, Set.image_id]; exact hfaces Z
  exact ⟨g, k, hg⟩


end PT4Stab

