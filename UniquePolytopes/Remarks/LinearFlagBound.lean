/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LinearBound.Count
public import Library.FlagInequality.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Linear inequalities for the flag numbers of a projectively unique polytope

For a projectively unique 4-polytope with at least 7 vertices, f0 + 4 f3 <= f03 + 5 (`T1`). In other words, 4 (f0 + f3) - f03 <= 3 f0 + 5.

=== HAND PROOF
(vertices) Use `count_of_move` for the vectors x_i = (1, v_i) and the facet forms h_F, with m = d. A solution (s, b) of b_F(x_i) + s_i h_F(D) = 0, b_F(D) = 0, D the general vector, satisfies the hypotheses of `line` with y_i = s_i D. (`points_rel`)
(facets) Use `count_of_move` for the vectors h_F in the dual space and the forms "value at x_i". They span, because only 0 is a zero of all facet forms; a vector with the zeros of x_i is a multiple of x_i (`at_vertex`). Let D' be a general form. A solution gives numbers s_F and vectors y_i with h_F(y_i) + s_F D'(x_i) = 0, D'(y_i) = 0.
`line` with b_F = s_F D' gives g with g x_i = k_i (x_i + e y_i). The form (h_F + e s_F D') o g is 0 at the vertices of F, so it is c_F h_F; c_F != 0, because h_F + e s_F D' = 0 and one vertex of F give e s_F = 0 and h_F = 0. So the transposed inverse of g carries h_F to c_F^-1 (h_F + e s_F D'), as `count_of_move` asks. (`facets_rel`)
No duality theorem is used.
(d + 2 vertices) There is one relation sum l_i x_i = 0, l != 0. If the polytope is a pyramid with apex i, the form of its base gives l_i = 0, and `lin_of_map` applies (`rel_points`); the same for d + 2 facets (`rel_facets`): all facets but the base contain the apex.
If it is not a pyramid, a facet with d + 1 vertices would leave out one vertex only, so each facet has d vertices, and f_{0,d-1} = d f_{d-1} (`vertices_exception`). For d + 2 facets: a vertex i in d + 1 facets misses one facet G only. A vertex j != i that is not on G has all its facets among those of i, so x_i is a multiple of x_j, which is false.
So G has all vertices but i, and the polytope is a pyramid. So each vertex is in d facets, and f_{0,d-1} = d f_0 (`facets_exception`). QED.

=== STATEMENTS
* `T1`: each projectively unique 4-polytope with at least 7 vertices satisfies f0 + 4 f3 <= f03 + 5.
* `T2`: each projectively unique 4-polytope with at least 7 facets satisfies 4 f0 + f3 <= f03 + 5.
* `vertices_iff`: let d >= 2 and let P be a projectively unique d-polytope. Then f_0 + d f_(d-1) <= f_(0,d-1) + (d+1) holds if and only if P does not have exactly d + 2 vertices or P is a pyramid.
* `facets_iff`: let d >= 2 and let P be a projectively unique d-polytope. Then d f_0 + f_(d-1) <= f_(0,d-1) + (d+1) holds if and only if P does not have exactly d + 2 facets or P is a pyramid.
* `vertices_exception`, `facets_exception`: a d-polytope (projectively unique or not, every d) that is not a pyramid and has exactly d + 2 vertices satisfies f_0 + d f_(d-1) = f_(0,d-1) + (d+2); one that is not a pyramid and has exactly d + 2 facets satisfies d f_0 + f_(d-1) = f_(0,d-1) + (d+2).
* `simplicial`, `simple`: let d >= 2. A projectively unique d-polytope in which each facet has exactly d vertices has at most d + 2 vertices; one in which each vertex is on exactly d facets has at most d + 2 facets. `T3_simplicial`: a projectively unique 4-polytope in which each facet has exactly 4 vertices has at most 6 vertices.

=== FIDELITY
A d-polytope is given by the finite list of its vertices: points of R^d in convex position (each point is a vertex, no point twice) that span R^d affinely. It is projectively unique if EVERY isomorphism of its face lattice onto the face lattice of a d-polytope Q comes from a projective transformation that is defined on it and carries it onto Q (every realization, not only those near one; the form with labels). A facet is a maximal proper face; for a polytope this is the same as a face whose vectors (1, v_i) span a space of dimension d. A pyramid is a polytope with a facet that has all vertices but one.
Numbers: f_0 vertices, f_(d-1) facets, f_(0,d-1) pairs (facet, vertex on it); for d = 4 they are f0, f3, f03.
`Fct v` is the type of the facets as faces of rank d, and `isFacet_iff` shows that these are the maximal proper faces. In `T1` and `T2` the facets are counted as maximal proper faces (`IsFacet`), and f03 is the number of the pairs (facet Z, vertex i in Z). The inequalities are in natural numbers without subtraction.
`ProjectivelyUnique` is the labelled form for every realization; the proof uses it for realizations near v only. No hypothesis is a cited theorem.
-/

open Module

namespace PT4.LinB
open PT4Fin PT4.Sm2 PT4FlagP

section main
variable {ι : Type} [Fintype ι] {d : ℕ}

/-! ## 1. Small facts -/

omit [Fintype ι] in
theorem hom_ne (v : ι → Fin d → ℝ) (hv : IsPolytope v) (i j : ι) (hij : i ≠ j) (c : ℝ) : hom v j ≠ c • hom v i := by
  intro h
  have h1 : (1 : ℝ) = c * 1 := congrArg Prod.fst h
  have h2 : v j = c • v i := congrArg Prod.snd h
  rw [mul_one] at h1
  rw [← h1, one_smul] at h2
  exact hij (hv.2.injective h2.symm)

omit [Fintype ι] in
theorem hom_ne_zero (v : ι → Fin d → ℝ) (i : ι) : hom v i ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)

omit [Fintype ι] in
theorem form_ne (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) (h : Fct v → Dual ℝ (Eh d))
    (h2 : ∀ F i, h F (hom v i) = 0 ↔ i ∈ F.1) (F : Fct v) : h F ≠ 0 := by
  intro h0
  refine F.ne_univ v hs (Set.eq_univ_of_forall fun i => (h2 F i).1 ?_)
  rw [h0]; rfl

omit [Fintype ι] in
theorem form_mult (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) (h : Fct v → Dual ℝ (Eh d))
    (h2 : ∀ F i, h F (hom v i) = 0 ↔ i ∈ F.1) (F : Fct v) (b : Dual ℝ (Eh d)) (hb : ∀ i ∈ F.1, b (hom v i) = 0) : ∃ c : ℝ, b = c • h F :=
  form_unique _ F.2.2 (h F) b (form_ne v hs h h2 F) (zero_on_span v F.1 (h F) fun i hi => (h2 F i).2 hi) (zero_on_span v F.1 b hb)

omit [Fintype ι] in
/-- a facet that is contained in a facet is equal to it -/
theorem fct_eq (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) (F G : Fct v) (hFG : F.1 ⊆ G.1) : F = G := by
  rcases (F.isFacet v hs).2.2 G.1 G.2.1 hFG with h | h
  · exact Subtype.ext h.symm
  · exact absurd h (G.ne_univ v hs)

omit [Fintype ι] in
theorem fct_nonempty (v : ι → Fin d → ℝ) (hd : 2 ≤ d) (F : Fct v) : F.1.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro h
  have := F.2.2
  rw [h, Set.image_empty, Submodule.span_empty, finrank_bot] at this
  omega

/-- the facet forms span the dual space -/
theorem span_forms (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) (h : Fct v → Dual ℝ (Eh d))
    (h2 : ∀ F i, h F (hom v i) = 0 ↔ i ∈ F.1) : Submodule.span ℝ (Set.range h) = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  obtain ⟨y, rfl⟩ := (bijective_dual_eval ℝ (Eh d)).2 φ
  have : y = 0 := forms_separate v hs h (fun F => by ext i; exact (h2 F i).symm) y fun F => hle (Submodule.subset_span ⟨F, rfl⟩)
  exact hφ (by rw [this, map_zero])

/-- a vector on which the forms of the facets at the vertex i vanish is a multiple of (1, v_i) -/
theorem at_vertex (v : ι → Fin d → ℝ) (hv : IsPolytope v) (h : Fct v → Dual ℝ (Eh d)) (h1 : ∀ F i, 0 ≤ h F (hom v i))
    (h2 : ∀ F i, h F (hom v i) = 0 ↔ i ∈ F.1) (i : ι) (y : Eh d) (hy : ∀ F : Fct v, i ∈ F.1 → h F y = 0) : ∃ c : ℝ, y = c • hom v i := by
  have := face_span v (span_of_affine v hv.1) h h1 h2 {i} (face_vertex v hv.2 i) y fun F hF => hy F (hF rfl)
  rw [Set.image_singleton, Submodule.mem_span_singleton] at this
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc.symm⟩

/-! ## 2. The two inequalities, with the exception as a condition on linear relations -/

theorem points_rel (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (hd : 2 ≤ d)
    (hN : Fintype.card ι ≠ d + 2 ∨ ∃ l : ι → ℝ, (∃ i, l i ≠ 0) ∧ (∃ i, l i = 0) ∧ ∑ i, l i • hom v i = 0) :
    Fintype.card ι + d * Nat.card (Fct v) ≤ Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + (d + 1) := by
  classical
  have hs := span_of_affine v hv.1
  obtain ⟨h, h1, h2⟩ := forms v
  have : Fintype (Fct v) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card (α := Fct v)]
  refine count_of_move (hom v) h (fun F => F.1) hs (hom_ne_zero v) (hom_ne v hv) d (finrank_Eh d) hd hN (form_ne v hs h h2) (form_mult v hs h h2) ?_
  intro δ s b _ hb heq
  obtain ⟨e, he, g, k, hg⟩ := line v hv hU h h1 h2 (fun i => s i • δ) b (fun F i hi => by rw [map_smul, smul_eq_mul]; exact heq F i hi)
    (fun F i _ => by rw [map_smul, hb F, smul_zero])
  exact ⟨e, g.toLinearMap, k, he, fun i => ⟨(hg i).1, by rw [← smul_smul]; exact (hg i).2⟩⟩

theorem facets_rel (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (hd : 2 ≤ d) [Fintype (Fct v)] (h : Fct v → Dual ℝ (Eh d))
    (h1 : ∀ F i, 0 ≤ h F (hom v i)) (h2 : ∀ F i, h F (hom v i) = 0 ↔ i ∈ F.1)
    (hN : Fintype.card (Fct v) ≠ d + 2 ∨ ∃ l : Fct v → ℝ, (∃ F, l F ≠ 0) ∧ (∃ F, l F = 0) ∧ ∑ F, l F • h F = 0) :
    Fintype.card (Fct v) + d * Fintype.card ι ≤ Nat.card {p : ι × Fct v // p.1 ∈ p.2.1} + (d + 1) := by
  classical
  have hs := span_of_affine v hv.1
  refine count_of_move h (fun i => Dual.eval ℝ (Eh d) (hom v i)) (fun i => {F : Fct v | i ∈ F.1}) (span_forms v hs h h2) (form_ne v hs h h2) ?_ d
    (by rw [Subspace.dual_finrank_eq, finrank_Eh]) hd hN ?_ ?_ ?_
  · intro F G hFG c hc
    refine hFG (fct_eq v hs F G fun i hi => (h2 G i).1 ?_)
    rw [hc, LinearMap.smul_apply, (h2 F i).2 hi, smul_zero]
  · intro i h0
    exact hom_ne_zero v i ((bijective_dual_eval ℝ (Eh d)).1 (by rw [h0, map_zero]))
  · intro i b hb
    obtain ⟨y, rfl⟩ := (bijective_dual_eval ℝ (Eh d)).2 b
    obtain ⟨c, hc⟩ := at_vertex v hv h h1 h2 i y hb
    exact ⟨c, by rw [hc, map_smul]⟩
  · intro η s b hη hb heq
    choose y hy using fun i => (bijective_dual_eval ℝ (Eh d)).2 (b i)
    have hy1 : ∀ i, η (y i) = 0 := fun i => by have := hb i; rw [← hy i] at this; exact this
    have hy2 : ∀ (F : Fct v), ∀ i ∈ F.1, h F (y i) + s F * η (hom v i) = 0 := fun F i hi => by
      have := heq i F hi; rw [← hy i] at this; exact this
    obtain ⟨e, he, g, k, hg⟩ := line v hv hU h h1 h2 y (fun F => s F • η)
      (fun F i hi => by rw [LinearMap.smul_apply, smul_eq_mul, add_comm]; exact hy2 F i hi)
      (fun F i _ => by rw [LinearMap.smul_apply, hy1 i, smul_zero])
    -- the moved facet forms, pulled back by g, are multiples of the facet forms
    have hc : ∀ F : Fct v, ∃ c : ℝ, g.dualMap (h F + (e * s F) • η) = c • h F := fun F => by
      refine form_mult v hs h h2 F _ fun i hi => ?_
      rw [LinearEquiv.dualMap_apply, (hg i).2, map_smul]
      have a1 := hy2 F i hi
      have : (h F + (e * s F) • η) (hom v i + e • y i) = 0 := by
        rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_add, map_smul, map_smul, hy1 i, (h2 F i).2 hi]
        simp only [smul_eq_mul]
        linear_combination e * a1
      rw [this, smul_zero]
    choose c hc using hc
    have hc0 : ∀ F, c F ≠ 0 := by
      intro F h0
      have a1 := hc F
      rw [h0, zero_smul] at a1
      have a2 : h F + (e * s F) • η = 0 := g.dualMap.injective (by rw [a1, map_zero])
      obtain ⟨i, hi⟩ := fct_nonempty v hd F
      have a3 : h F (hom v i) + (e * s F) * η (hom v i) = 0 := LinearMap.congr_fun a2 (hom v i)
      rw [(h2 F i).2 hi, zero_add] at a3
      have a4 : e * s F = 0 := (mul_eq_zero.1 a3).resolve_right (hη i)
      rw [a4, zero_smul, add_zero] at a2
      exact form_ne v hs h h2 F a2
    refine ⟨e, g.dualMap.symm.toLinearMap, fun F => (c F)⁻¹, he, fun F => ⟨inv_ne_zero (hc0 F), ?_⟩⟩
    show g.dualMap.symm (h F) = _
    rw [LinearEquiv.symm_apply_eq, map_smul, hc F, smul_smul, inv_mul_cancel₀ (hc0 F), one_smul]

/-! ## 3. Pyramids -/

theorem exists_rel {κ E : Type} [Fintype κ] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (x : κ → E) (h : finrank ℝ E < Fintype.card κ) :
    ∃ l : κ → ℝ, (∃ i, l i ≠ 0) ∧ ∑ i, l i • x i = 0 := by
  have h1 : ¬ LinearIndependent ℝ x := fun hl => by have := hl.fintype_card_le_finrank; omega
  obtain ⟨l, h2, h3⟩ := Fintype.not_linearIndependent_iff.1 h1
  exact ⟨l, h3, h2⟩

theorem rel_points (v : ι → Fin d → ℝ) (hc : Fintype.card ι = d + 2) (hp : IsPyramid v) :
    ∃ l : ι → ℝ, (∃ i, l i ≠ 0) ∧ (∃ i, l i = 0) ∧ ∑ i, l i • hom v i = 0 := by
  classical
  obtain ⟨l, h1, h3⟩ := exists_rel (hom v) (by rw [finrank_Eh]; omega)
  obtain ⟨i, hi⟩ := hp
  obtain ⟨f, _, f2⟩ := (face_iff v _).1 hi.1
  have hm : ∀ j, j ≠ i ↔ f (hom v j) = 0 := fun j => by
    have : j ∈ ({j | j ≠ i} : Set ι) ↔ j ∈ {j | f (1, v j) = 0} := by rw [← f2]
    exact this
  refine ⟨l, h1, ⟨i, ?_⟩, h3⟩
  have h4 := congrArg f h3
  rw [map_sum, map_zero, Finset.sum_eq_single i (fun j _ hj => by rw [map_smul, (hm j).1 hj, smul_zero]) (fun h => absurd (Finset.mem_univ i) h), map_smul,
    smul_eq_mul] at h4
  exact (mul_eq_zero.1 h4).resolve_right fun h0 => (hm i).2 h0 rfl

theorem rel_facets (v : ι → Fin d → ℝ) (hv : IsPolytope v) [Fintype (Fct v)] (h : Fct v → Dual ℝ (Eh d)) (h2 : ∀ F i, h F (hom v i) = 0 ↔ i ∈ F.1)
    (hc : Fintype.card (Fct v) = d + 2) (hp : IsPyramid v) : ∃ l : Fct v → ℝ, (∃ F, l F ≠ 0) ∧ (∃ F, l F = 0) ∧ ∑ F, l F • h F = 0 := by
  classical
  have hs := span_of_affine v hv.1
  obtain ⟨l, h1, h3⟩ := exists_rel h (by rw [Subspace.dual_finrank_eq, finrank_Eh]; omega)
  obtain ⟨i, hi⟩ := hp
  let G : Fct v := ⟨_, (isFacet_iff v hv _).1 hi⟩
  refine ⟨l, h1, ⟨G, ?_⟩, h3⟩
  have h4 := LinearMap.congr_fun h3 (hom v i)
  rw [LinearMap.sum_apply, Finset.sum_eq_single G (fun F _ hF => by
    have : i ∈ F.1 := by
      by_contra hn
      exact hF (fct_eq v hs F G fun j hj => by rintro rfl; exact hn hj)
    rw [LinearMap.smul_apply, (h2 F i).2 this, smul_zero]) (fun h => absurd (Finset.mem_univ G) h), LinearMap.smul_apply, smul_eq_mul] at h4
  exact (mul_eq_zero.1 h4).resolve_right fun h0 => (h2 G i).1 h0 rfl

/-! ## 4. Counts of pairs -/

theorem card_pairs (v : ι → Fin d → ℝ) [Fintype (Fct v)] : Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} = ∑ F : Fct v, F.1.ncard := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (F : Fct v) (i : ι) => i ∈ F.1), Nat.card_sigma]
  exact Finset.sum_congr rfl fun F _ => Nat.card_coe_set_eq _

theorem card_pairs' (v : ι → Fin d → ℝ) : Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} = ∑ i : ι, {F : Fct v | i ∈ F.1}.ncard := by
  rw [Nat.card_congr ((Equiv.prodComm (Fct v) ι).subtypeEquiv (p := fun p => p.2 ∈ p.1.1) (q := fun p => p.1 ∈ p.2.1) fun p => Iff.rfl),
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (i : ι) (F : Fct v) => i ∈ F.1), Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ => Nat.card_coe_set_eq {F : Fct v | i ∈ F.1}

/-- a facet has at least d vertices -/
theorem le_ncard (v : ι → Fin d → ℝ) (F : Fct v) : d ≤ F.1.ncard := by
  classical
  have g1 := finrank_span_le_card (R := ℝ) (hom v '' F.1)
  rw [← Set.ncard_eq_toFinset_card', F.2.2] at g1
  exact g1.trans (Set.ncard_image_le (Set.toFinite F.1))

/-- a vertex is in at least d facets -/
theorem le_degree (v : ι → Fin d → ℝ) (hv : IsPolytope v) (i : ι) : d ≤ {F : Fct v | i ∈ F.1}.ncard := by
  classical
  obtain ⟨h, h1, h2⟩ := forms v
  have : Fintype {F : Fct v | i ∈ F.1} := Fintype.ofFinite _
  let L : Eh d →ₗ[ℝ] ({F : Fct v | i ∈ F.1} → ℝ) := LinearMap.pi fun F => h F.1
  have hk : LinearMap.ker L ≤ Submodule.span ℝ {hom v i} := fun y hy => by
    obtain ⟨c, rfl⟩ := at_vertex v hv h h1 h2 i y fun F hF => congrFun (LinearMap.mem_ker.1 hy) ⟨F, hF⟩
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have e1 := LinearMap.finrank_range_add_finrank_ker L
  have e2 := Submodule.finrank_le (LinearMap.range L)
  have e3 := (Submodule.finrank_mono hk).trans (finrank_span_le_card ({hom v i} : Set (Eh d)))
  rw [Set.toFinset_singleton, Finset.card_singleton] at e3
  rw [finrank_Eh] at e1
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at e2
  omega

/-! ## 5. The theorems -/

/-- **Theorem B, vertices.** A projectively unique d-polytope, d >= 2, that does not have exactly d + 2 vertices, or is a pyramid, satisfies f_{0,d-1} >= f_0 + d f_{d-1} - (d+1). -/
theorem vertices (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (hd : 2 ≤ d) (hN : Fintype.card ι ≠ d + 2 ∨ IsPyramid v) :
    Fintype.card ι + d * Nat.card (Fct v) ≤ Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + (d + 1) := by
  refine points_rel v hv hU hd ?_
  by_cases hc : Fintype.card ι = d + 2
  · exact Or.inr (rel_points v hc (hN.resolve_left fun h => h hc))
  · exact Or.inl hc

/-- **Theorem B, facets.** A projectively unique d-polytope, d >= 2, that does not have exactly d + 2 facets, or is a pyramid, satisfies f_{0,d-1} >= d f_0 + f_{d-1} - (d+1). -/
theorem facets (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (hd : 2 ≤ d) (hN : Nat.card (Fct v) ≠ d + 2 ∨ IsPyramid v) :
    d * Fintype.card ι + Nat.card (Fct v) ≤ Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + (d + 1) := by
  classical
  have : Fintype (Fct v) := Fintype.ofFinite _
  obtain ⟨h, h1, h2⟩ := forms v
  rw [Nat.card_eq_fintype_card (α := Fct v)] at hN ⊢
  have key := facets_rel v hv hU hd h h1 h2 (by
    by_cases hc : Fintype.card (Fct v) = d + 2
    · exact Or.inr (rel_facets v hv h h2 hc (hN.resolve_left fun h => h hc))
    · exact Or.inl hc)
  rw [Nat.card_congr ((Equiv.prodComm (Fct v) ι).subtypeEquiv (p := fun p => p.2 ∈ p.1.1) (q := fun p => p.1 ∈ p.2.1) fun p => Iff.rfl)]
  omega

/-- A d-polytope with d + 2 vertices that is not a pyramid (projectively unique or not) has only simplex facets, so f_{0,d-1} = f_0 + d f_{d-1} - (d+2). -/
theorem vertices_exception (v : ι → Fin d → ℝ) (hc : Fintype.card ι = d + 2) (hv : IsPolytope v) (hp : ¬ IsPyramid v) :
    Fintype.card ι + d * Nat.card (Fct v) = Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + (d + 2) := by
  classical
  have : Fintype (Fct v) := Fintype.ofFinite _
  have hs := span_of_affine v hv.1
  have hF : ∀ F : Fct v, F.1.ncard = d := by
    intro F
    have a1 := le_ncard v F
    have a2 := Set.ncard_add_ncard_compl F.1
    rw [Nat.card_eq_fintype_card, hc] at a2
    by_contra hne
    have a3 : F.1ᶜ.ncard ≤ 1 := by omega
    obtain ⟨i, hi⟩ : ∃ i, i ∉ F.1 := by
      by_contra h
      push Not at h
      exact F.ne_univ v hs (Set.eq_univ_of_forall h)
    refine hp ⟨i, ?_⟩
    have : ({j | j ≠ i} : Set ι) = F.1 := by
      ext j
      constructor
      · intro hj
        by_contra hjF
        exact hj ((Set.ncard_le_one_iff (Set.toFinite _)).1 a3 hjF hi)
      · rintro hj rfl; exact hi hj
    rw [this]; exact F.isFacet v hs
  rw [card_pairs, Finset.sum_congr rfl fun F _ => hF F, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, hc, Nat.mul_comm d]
  omega

/-- A d-polytope with d + 2 facets that is not a pyramid (projectively unique or not) has exactly d facets at each vertex, so f_{0,d-1} = d f_0 + f_{d-1} - (d+2). -/
theorem facets_exception (v : ι → Fin d → ℝ) (hc : Nat.card (Fct v) = d + 2) (hv : IsPolytope v) (hp : ¬ IsPyramid v) :
    d * Fintype.card ι + Nat.card (Fct v) = Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + (d + 2) := by
  classical
  have : Fintype (Fct v) := Fintype.ofFinite _
  have hs := span_of_affine v hv.1
  obtain ⟨h, h1, h2⟩ := forms v
  have hi : ∀ i : ι, {F : Fct v | i ∈ F.1}.ncard = d := by
    intro i
    have a1 := le_degree v hv i
    have a2 := Set.ncard_add_ncard_compl {F : Fct v | i ∈ F.1}
    rw [hc] at a2
    by_contra hne
    have a3 : {F : Fct v | i ∈ F.1}ᶜ.ncard ≤ 1 := by omega
    obtain ⟨G, hG⟩ : ∃ G : Fct v, i ∉ G.1 := by
      by_contra hn
      push Not at hn
      exact hom_ne_zero v i (forms_separate v hs h (fun F => by ext j; exact (h2 F j).symm) _ fun F => (h2 F i).2 (hn F))
    refine hp ⟨i, ?_⟩
    have : ({j | j ≠ i} : Set ι) = G.1 := by
      ext j
      constructor
      · intro hj
        by_contra hjG
        obtain ⟨c, hc'⟩ := at_vertex v hv h h1 h2 j (hom v i) fun F hF => (h2 F i).2 (by
          by_contra hiF
          have : F = G := (Set.ncard_le_one_iff (Set.toFinite _)).1 a3 hiF hG
          exact hjG (this ▸ hF))
        exact hom_ne v hv j i hj c hc'
      · rintro hj rfl; exact hG hj
    rw [this]; exact G.isFacet v hs
  rw [card_pairs', Finset.sum_congr rfl fun i _ => hi i, Finset.sum_const, Finset.card_univ, smul_eq_mul, hc, Nat.mul_comm d]

/-- **The exact scope, vertices**: the inequality fails exactly for d + 2 vertices without a pyramid. -/
theorem vertices_iff (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (hd : 2 ≤ d) :
    Fintype.card ι + d * Nat.card (Fct v) ≤ Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + (d + 1) ↔ (Fintype.card ι ≠ d + 2 ∨ IsPyramid v) := by
  refine ⟨fun h => ?_, vertices v hv hU hd⟩
  by_contra hn
  push Not at hn
  have := vertices_exception v hn.1 hv hn.2
  omega

/-- **The exact scope, facets.** -/
theorem facets_iff (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (hd : 2 ≤ d) :
    d * Fintype.card ι + Nat.card (Fct v) ≤ Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + (d + 1) ↔ (Nat.card (Fct v) ≠ d + 2 ∨ IsPyramid v) := by
  refine ⟨fun h => ?_, facets v hv hU hd⟩
  by_contra hn
  push Not at hn
  have := facets_exception v hn.1 hv hn.2
  omega

/-- if every facet of a projectively unique d-polytope is a simplex, it has at most d + 2 vertices -/
theorem simplicial (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (hd : 2 ≤ d) (hs : ∀ F : Fct v, F.1.ncard = d) :
    Fintype.card ι ≤ d + 2 := by
  classical
  have : Fintype (Fct v) := Fintype.ofFinite _
  by_cases hc : Fintype.card ι = d + 2
  · omega
  have key := vertices v hv hU hd (Or.inl hc)
  rw [card_pairs, Finset.sum_congr rfl fun F _ => hs F, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, Nat.mul_comm d] at key
  omega

/-- if every vertex of a projectively unique d-polytope is in exactly d facets, it has at most d + 2 facets -/
theorem simple (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (hd : 2 ≤ d) (hs : ∀ i, {F : Fct v | i ∈ F.1}.ncard = d) :
    Nat.card (Fct v) ≤ d + 2 := by
  classical
  by_cases hc : Nat.card (Fct v) = d + 2
  · omega
  have key := facets v hv hU hd (Or.inl hc)
  rw [card_pairs', Finset.sum_congr rfl fun i _ => hs i, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm d] at key
  omega

end main

/-! ## 6. Dimension 4, with facets as maximal proper faces -/

section four
variable {ι : Type} [Fintype ι]

/-- the number of facets, as maximal proper faces -/
theorem card_facets {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) : {Z : Set ι | IsFacet v Z}.ncard = Nat.card (Fct v) := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun Z => isFacet_iff v hv Z)

/-- the number of incident pairs, with facets as maximal proper faces -/
theorem card_incident {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) :
    {p : Set ι × ι | IsFacet v p.1 ∧ p.2 ∈ p.1}.ncard = Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun p => ⟨(⟨p.1.1, (isFacet_iff v hv _).1 p.2.1⟩, p.1.2), p.2.2⟩
      invFun := fun p => ⟨(p.1.1.1, p.1.2), (isFacet_iff v hv _).2 p.1.1.2, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **T1.** A projectively unique 4-polytope with at least 7 vertices has f03 + 5 >= f0 + 4 f3. (No condition on pyramids.) -/
theorem T1 (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (h7 : 7 ≤ Fintype.card ι) :
    Fintype.card ι + 4 * {Z : Set ι | IsFacet v Z}.ncard ≤ {p : Set ι × ι | IsFacet v p.1 ∧ p.2 ∈ p.1}.ncard + 5 := by
  rw [card_facets v hv, card_incident v hv]
  exact vertices v hv hU (by norm_num) (Or.inl (by omega))

/-- **T2.** A projectively unique 4-polytope with at least 7 facets has f03 + 5 >= 4 f0 + f3. (No condition on pyramids.) -/
theorem T2 (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (h7 : 7 ≤ {Z : Set ι | IsFacet v Z}.ncard) :
    4 * Fintype.card ι + {Z : Set ι | IsFacet v Z}.ncard ≤ {p : Set ι × ι | IsFacet v p.1 ∧ p.2 ∈ p.1}.ncard + 5 := by
  rw [card_facets v hv] at h7 ⊢
  rw [card_incident v hv]
  exact facets v hv hU (by norm_num) (Or.inl (by omega))

/-- if every facet of a projectively unique 4-polytope is a simplex, then f0 <= 6 -/
theorem T3_simplicial (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (hs : ∀ Z, IsFacet v Z → Z.ncard = 4) : Fintype.card ι ≤ 6 :=
  simplicial v hv hU (by norm_num) fun F => hs F.1 ((isFacet_iff v hv _).2 F.2)

end four

end PT4.LinB

