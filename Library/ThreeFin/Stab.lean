/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThreeFin.Count

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let w(t) be points in R^d and H_F(t) forms on R x R^d, continuous in the parameter t in T, one form for each facet F of the polytope with the vertices w(t0). Let H_F(t) = 0 at w_j(t) for each vertex j of F, and let H_F(t0) be a form of the facet F. Then for all t near t0 the points w(t) are the vertices of a polytope with the same labelled face lattice.

(`stable'`) For t near t0 the forms H_F(t) cut out the hull of w(t) inside one ball: near each point y of the hull of w(t0) there is a vertex j such that each F without j has H_F > 0 near (t0, y); if y is an extreme point of the region at the parameter t, then y + s (y - w_j(t)) stays in the region for small s > 0, so y = w_j(t). Compactness of the ball gives one neighbourhood for all y; the theorem of Krein and Milman gives the hull. By PT4Fin.Good.face the nonempty faces are then the intersections of the zero sets of the forms, and these sets are the same for t and t0. The property "the points (1, w_j) span" is open. Each single vertex is a face, so the points are in convex position.

Notes on the statements. IsPolytope, IsFace, IsCombIso, Fct are those, imported and not changed. No hypothesis but the listed ones; no cited theorem.

=== STATEMENTS
* same_faces : `same_faces` in plain words: let w(t) be points of R^d and H_F(t) linear forms on R x R^d, one for each facet F of the polytope with the vertices v = w(t0), continuous in a parameter t of a topological space. Let H_F(t) be 0 at (1, w_j(t)) for each vertex j of F, and let H_F(t0) be a form of the facet F. Then for all t near t0 the points w(t) are the vertices of a polytope with the same labelled face lattice.
* stable' : STABILITY: the property `Good` persists near a point of the parameter space, if the forms keep their zeros.
-/

/-! # Three fin: stab

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module Filter Topology

set_option linter.unusedSectionVars false

namespace PT4.Pu3

open PT4Fin

/-- spanning is an open condition -/
theorem span_eventually' {ι : Type} [Fintype ι] {d : ℕ} {T : Type} [TopologicalSpace T] (t₀ : T) (w : T → ι → Fin d → ℝ) (hw : Continuous w)
    (h : Submodule.span ℝ (Set.range fun i => ((1, w t₀ i) : Eh d)) = ⊤) :
    ∀ᶠ t in 𝓝 t₀, Submodule.span ℝ (Set.range fun i => ((1, w t i) : Eh d)) = ⊤ := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ (fun i => ((1, w t₀ i) : Eh d))
  have : Fintype κ := Fintype.ofInjective a ha
  have hc : Fintype.card κ = finrank ℝ (Eh d) := by
    rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hsp, h, finrank_top]
  have ho : IsOpen {f : κ → Eh d | LinearIndependent ℝ f} := isOpen_setOfPred_linearIndependent
  have hcont : Continuous fun t : T => (fun c : κ => ((1, w t (a c)) : Eh d)) := by fun_prop
  filter_upwards [(ho.preimage hcont).mem_nhds hli] with t ht
  have ht' : LinearIndependent ℝ (fun c : κ => ((1, w t (a c)) : Eh d)) := ht
  rw [eq_top_iff, ← ht'.span_eq_top_of_card_eq_finrank' hc]
  apply Submodule.span_mono
  rintro _ ⟨c, rfl⟩
  exact ⟨a c, rfl⟩

/-- STABILITY: the property `Good` persists near a point of the parameter space, if the forms keep their zeros. -/
theorem stable' {ι Φ : Type} [Fintype ι] [Finite Φ] {d : ℕ} (F : Φ → Set ι) {T : Type} [TopologicalSpace T] (t₀ : T) (w : T → ι → Fin d → ℝ) (hw : Continuous w)
    (H : Φ → T → Dual ℝ (Eh d)) (hH : ∀ f, Continuous fun p : T × (Fin d → ℝ) => H f p.1 (1, p.2))
    (hz : ∀ f t, ∀ j ∈ F f, H f t (1, w t j) = 0)
    (h0 : ∀ f j, 0 ≤ H f t₀ (1, w t₀ j) ∧ (H f t₀ (1, w t₀ j) = 0 ↔ j ∈ F f))
    (hdom : ∀ y, (∀ f, 0 ≤ H f t₀ (1, y)) → y ∈ convexHull ℝ (Set.range (w t₀))) :
    ∀ᶠ t in 𝓝 t₀, Good F (w t) (fun f => H f t) := by
  classical
  -- a ball
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Fin d → ℝ)).1 (Set.finite_range (w t₀)).isBounded
  have hwj : ∀ j, Continuous fun t => w t j := fun j => (continuous_apply j).comp hw
  have a1 : ∀ᶠ t in 𝓝 t₀, ∀ j, w t j ∈ Metric.ball (0 : Fin d → ℝ) R := by
    rw [eventually_all]
    exact fun j => (hwj j).continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (hR ⟨j, rfl⟩))
  have a2 : ∀ᶠ t in 𝓝 t₀, ∀ f j, j ∉ F f → 0 < H f t (1, w t j) := by
    rw [eventually_all]; intro f
    rw [eventually_all]; intro j
    by_cases hj : j ∈ F f
    · exact Eventually.of_forall fun t h => absurd hj h
    · have hpos : 0 < H f t₀ (1, w t₀ j) := lt_of_le_of_ne (h0 f j).1 fun h => hj ((h0 f j).2.1 h.symm)
      have hc : Continuous fun t => H f t (1, w t j) := (hH f).comp (continuous_id.prodMk (hwj j))
      exact (hc.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hpos)).mono fun t ht _ => ht
  have a3 : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ Metric.closedBall (0 : Fin d → ℝ) R,
      (∃ f, H f t (1, y) < 0) ∨ (y ∈ Metric.ball (0 : Fin d → ℝ) R ∧ ∃ j, ∀ f, j ∉ F f → 0 < H f t (1, y)) := by
    refine (isCompact_closedBall (0 : Fin d → ℝ) R).eventually_forall_of_forall_eventually (x₀ := t₀)
      (P := fun t y => (∃ f, H f t (1, y) < 0) ∨ (y ∈ Metric.ball (0 : Fin d → ℝ) R ∧ ∃ j, ∀ f, j ∉ F f → 0 < H f t (1, y))) ?_
    intro y _
    by_cases hy : ∀ f, 0 ≤ H f t₀ (1, y)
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
      have hval : ∀ f, H f t₀ (1, ∑ i ∈ s, m i • w t₀ i) = ∑ i ∈ s, m i * H f t₀ (1, w t₀ i) := by
        intro f
        have : ((1, ∑ i ∈ s, m i • w t₀ i) : Eh d) = ∑ i ∈ s, m i • ((1, w t₀ i) : Eh d) := by
          apply Prod.ext
          · rw [Prod.fst_sum]; simpa using hm1.symm
          · rw [Prod.snd_sum]; rfl
        rw [this, map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
      have hpos : ∀ f, j ∉ F f → 0 < H f t₀ (1, ∑ i ∈ s, m i • w t₀ i) := by
        intro f hf
        rw [hval]
        refine Finset.sum_pos' (fun i hi => mul_nonneg (hm0 i hi) (h0 f i).1) ⟨j, hj, mul_pos hmj ?_⟩
        exact lt_of_le_of_ne (h0 f j).1 fun h => hf ((h0 f j).2.1 h.symm)
      have b1 : ∀ᶠ p : T × (Fin d → ℝ) in 𝓝 (t₀, ∑ i ∈ s, m i • w t₀ i), p.2 ∈ Metric.ball (0 : Fin d → ℝ) R :=
        continuous_snd.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hyb)
      have b2 : ∀ᶠ p : T × (Fin d → ℝ) in 𝓝 (t₀, ∑ i ∈ s, m i • w t₀ i), ∀ f, j ∉ F f → 0 < H f p.1 (1, p.2) := by
        rw [eventually_all]; intro f
        by_cases hf : j ∈ F f
        · exact Eventually.of_forall fun t h => absurd hf h
        · exact ((hH f).tendsto (t₀, ∑ i ∈ s, m i • w t₀ i)).eventually (lt_mem_nhds (hpos f hf)) |>.mono fun t ht _ => ht
      filter_upwards [b1, b2] with p h1 h2
      exact Or.inr ⟨h1, j, h2⟩
    · push Not at hy
      obtain ⟨f, hf⟩ := hy
      exact (((hH f).tendsto (t₀, y)).eventually (gt_mem_nhds hf)).mono fun p hp => Or.inl ⟨f, hp⟩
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

/-- **The labelled face lattice is constant near t₀.** -/
theorem same_faces {ι : Type} [Fintype ι] {d : ℕ} {T : Type} [TopologicalSpace T] (t₀ : T) (v : ι → Fin d → ℝ) (hv : IsPolytope v) (w : T → ι → Fin d → ℝ) (hw : Continuous w) (hwv : w t₀ = v)
    (H : Fct v → T → Dual ℝ (Eh d)) (hH : ∀ f, Continuous fun p : T × (Fin d → ℝ) => H f p.1 (1, p.2)) (h0 : Forms v fun F => H F t₀)
    (hz : ∀ F t, ∀ j ∈ F.1, H F t (1, w t j) = 0) :
    ∀ᶠ t in 𝓝 t₀, IsPolytope (w t) ∧ IsCombIso v (w t) (Equiv.refl ι) := by
  subst hwv
  have hs := span_of_affine _ hv.1
  have hst := stable' (fun F : Fct (w t₀) => F.1) t₀ w hw H hH hz (fun F j => ⟨h0.nn F j, h0.zr F j⟩)
    (fun y hy => facets_cut _ hs (fun F => H F t₀) h0.nn (fun F => Set.ext fun i => (h0.zr F i).symm) y hy)
  have G0 := hst.self_of_nhds
  filter_upwards [hst, span_eventually' t₀ w hw hs] with t Gt hspt
  have hfaces : ∀ Z, IsFace (w t₀) Z ↔ IsFace (w t) Z := by
    intro Z
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => face_empty _, fun _ => face_empty _⟩
    · rw [G0.face Z hne, Gt.face Z hne]
  exact ⟨⟨affine_of_span _ hspt, convexIndependent_of_faces _ fun j => (hfaces _).1 (face_vertex _ hv.2 j)⟩, fun Z => by
    rw [Equiv.coe_refl, Set.image_id]; exact hfaces Z⟩

end PT4.Pu3
