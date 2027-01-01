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
# Hand proof and fidelity statement

=== HAND PROOF
Let v be the vertices of a 3-polytope, Fct v its facets.

Take a linear form e with different values at all vertices. (1) `mid_le`: at each vertex i at most two facets F have a vertex p with e(p) > e(i) and a vertex q with e(q) < e(i). Let F_1, F_2, F_3 be three of them. The vector u_k = (e(i) - e(q_k)) x_(p_k) + (e(p_k) - e(i)) x_(q_k) - (e(p_k) - e(q_k)) x_i is in the plane W = {t = 0, e = 0} of R x R^3. For the facet forms a_k we have a_k(u_k) = 0, and a_k(u_l) > 0 for l /= k, because two different facets have at most two common vertices. By (2) the three vectors are independent, but dim W = 2.
(2) `tri`: vectors y_k (at most three) with linear forms g_k, g_k(y_k) = 0, g_k(y_l) > 0 for l /= k, y_k /= 0, are linearly independent: in a relation sum m_k y_k = 0 two of the coefficients have the same sign; apply the form of the third one.
(3) Each incidence (i, F) is of the sort "i is the highest vertex of F", "i is the lowest vertex of F" or "middle". For B there are at most |B| of the first and of the second sort, by (1) at most 2 |A| of the third sort. So the number is at most 2 (|A| + |B|). Let i be the highest vertex in A. If i is middle on some F in B, then the highest vertex of F is not in A, so there are fewer than |B| of the first sort; if not, then there are at most 2 (|A| - 1) of the third sort. For all vertices and facets the highest and the lowest vertex are never middle.

Notes on the statements. `Fct v` is the type of the faces of rank 3 (PT4Fin.isFacet_iff: the maximal proper faces). No hypothesis but `IsPolytope v`; no cited theorem.

=== STATEMENTS
* part_lt, total_le, exists_low, indep_forms, indep_points : Let v be the vertices of a 3-polytope and Fct v the type of its facets.
* tri : At most three vectors with separating forms are independent
* eq_of_sub : One facet is not contained in another one
* facet_eq : Two facets with three common vertices are equal
* mid_le : At each vertex at most two facets are middle
* exists_height : a linear form with different values at all vertices
* inc_le : The three sorts of incidences: A' contains all vertices in A with a middle facet in B, B' all facets in B with their highest vertex in A, B'' all facets in B with their lowest vertex in A
-/

/-! # Three fin: count

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4Fin

export PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)

end PT4Fin

open Module

set_option linter.unusedSectionVars false

namespace PT4.Pu3

open PT4Fin

/-! ## 1. Vectors with separating forms are independent -/
/-- at most three vectors with separating forms are independent -/
theorem tri {κ V : Type} [AddCommGroup V] [Module ℝ V] (y : κ → V) (g : κ → V →ₗ[ℝ] ℝ) (h0 : ∀ k, y k ≠ 0) (h1 : ∀ k, g k (y k) = 0) (S : Finset κ)
    (h2 : ∀ k ∈ S, ∀ l ∈ S, l ≠ k → 0 < g k (y l)) (hS : S.card ≤ 3) (m : κ → ℝ) (hm : ∑ k ∈ S, m k • y k = 0) : ∀ k ∈ S, m k = 0 := by
  classical
  -- if all coefficients but one have the same sign, then all are zero
  have key : ∀ m : κ → ℝ, ∑ k ∈ S, m k • y k = 0 → ∀ k ∈ S, (∀ l ∈ S, l ≠ k → 0 ≤ m l) → ∀ l ∈ S, m l = 0 := by
    intro m hm k hk hp
    have e1 : ∑ l ∈ S, m l * g k (y l) = 0 := by
      have := congrArg (g k) hm
      rw [map_sum, map_zero] at this
      rw [← this]; exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]
    have e2 : ∀ l ∈ S, 0 ≤ m l * g k (y l) := fun l hl => by
      by_cases h : l = k
      · rw [h, h1, mul_zero]
      · exact mul_nonneg (hp l hl h) (h2 k hk l hl h).le
    have e3 : ∀ l ∈ S, l ≠ k → m l = 0 := fun l hl h =>
      (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg e2).1 e1 l hl)).resolve_right (h2 k hk l hl h).ne'
    have e4 : m k = 0 := by
      rw [Finset.sum_eq_single_of_mem k hk fun l hl h => by rw [e3 l hl h, zero_smul]] at hm
      exact (smul_eq_zero.1 hm).resolve_right (h0 k)
    intro l hl
    by_cases h : l = k
    · rw [h, e4]
    · exact e3 l hl h
  have key' : ∀ k ∈ S, (∀ l ∈ S, l ≠ k → m l ≤ 0) → ∀ l ∈ S, m l = 0 := by
    intro k hk hp l hl
    have := key (fun l => - m l) (by simp only [neg_smul, Finset.sum_neg_distrib, hm, neg_zero]) k hk (fun l hl h => neg_nonneg.2 (hp l hl h)) l hl
    exact neg_eq_zero.1 this
  intro k hk
  -- the signs
  have hc : (S.erase k).card ≤ 2 := by rw [Finset.card_erase_of_mem hk]; omega
  by_contra hne
  have a1 : ∀ k' ∈ S, ∃ l ∈ S, l ≠ k' ∧ m l < 0 := fun k' hk' => by
    by_contra hcon; push Not at hcon
    exact hne (key m hm k' hk' hcon k hk)
  have a2 : ∀ k' ∈ S, ∃ l ∈ S, l ≠ k' ∧ 0 < m l := fun k' hk' => by
    by_contra hcon; push Not at hcon
    exact hne (key' k' hk' hcon k hk)
  obtain ⟨n1, b1, -, c1⟩ := a1 k hk
  obtain ⟨n2, b2, d2, c2⟩ := a1 n1 b1
  obtain ⟨p1, b3, -, c3⟩ := a2 k hk
  obtain ⟨p2, b4, d4, c4⟩ := a2 p1 b3
  have h4 : ({n1, n2, p1, p2} : Finset κ).card = 4 := by
    have q1 : n1 ≠ p1 := by rintro rfl; linarith
    have q2 : n1 ≠ p2 := by rintro rfl; linarith
    have q3 : n2 ≠ p1 := by rintro rfl; linarith
    have q4 : n2 ≠ p2 := by rintro rfl; linarith
    rw [Finset.card_insert_of_notMem (by simp [d2.symm, q1, q2]), Finset.card_insert_of_notMem (by simp [q3, q4]),
      Finset.card_insert_of_notMem (by simp [d4.symm]), Finset.card_singleton]
  have h5 : ({n1, n2, p1, p2} : Finset κ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card h5
  omega

section

variable {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ)

theorem hom_ne (i : ι) : hom v i ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)

/-- at most three vertices are independent -/
theorem indep_points (hv : ConvexIndependent ℝ v) (S : Finset ι) (hS : S.card ≤ 3) (m : ι → ℝ) (hm : ∑ k ∈ S, m k • hom v k = 0) :
    ∀ k ∈ S, m k = 0 := by
  choose g h1 h2 using fun j => vertex_form v hv j
  exact tri (hom v) g (hom_ne v) h1 S (fun k _ l _ h => h2 k l h) hS m hm

/-- chosen forms of the facets -/
structure Forms (h : Fct v → Dual ℝ (Eh d)) : Prop where
  nn : ∀ F i, 0 ≤ h F (1, v i)
  zr : ∀ F i, h F (1, v i) = 0 ↔ i ∈ F.1

theorem exists_forms : ∃ h, Forms v h := by
  choose h h1 h2 using fun F : Fct v => (face_iff v _).1 F.2.1
  exact ⟨h, h1, fun F i => by conv_rhs => rw [h2 F]
                              rfl⟩

variable {v}

theorem Forms.ne {h : Fct v → Dual ℝ (Eh d)} (H : Forms v h) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) (F : Fct v) : h F ≠ 0 := by
  intro h0
  refine F.ne_univ v hs (Set.eq_univ_of_forall fun i => (H.zr F i).1 ?_)
  rw [h0]; rfl

/-- one facet is not contained in another one -/
theorem Fct.eq_of_sub (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) (F G : Fct v) (h : F.1 ⊆ G.1) : F = G := by
  rcases (Fct.isFacet v hs F).2.2 G.1 G.2.1 h with e | e
  · exact Subtype.ext e.symm
  · exact (G.ne_univ v hs e).elim

/-- at most three facet forms are independent -/
theorem indep_forms (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) {h : Fct v → Dual ℝ (Eh d)} (H : Forms v h) (S : Finset (Fct v)) (hS : S.card ≤ 3)
    (m : Fct v → ℝ) (hm : ∑ F ∈ S, m F • h F = 0) : ∀ F ∈ S, m F = 0 := by
  classical
  let z : Fct v → Eh d := fun F => ∑ i ∈ F.1.toFinset, hom v i
  have hz : ∀ F G : Fct v, h G (z F) = ∑ i ∈ F.1.toFinset, h G (1, v i) := fun F G => by rw [map_sum]
  refine tri h (fun F => Dual.eval ℝ (Eh d) (z F)) (H.ne hs) (fun F => ?_) S (fun F _ G _ hne => ?_) hS m hm
  · rw [Dual.eval_apply, hz]
    exact Finset.sum_eq_zero fun i hi => (H.zr F i).2 (Set.mem_toFinset.1 hi)
  · rw [Dual.eval_apply, hz]
    have : ¬ F.1 ⊆ G.1 := fun hsub => hne (Fct.eq_of_sub hs F G hsub).symm
    obtain ⟨i, hi, hi'⟩ := Set.not_subset.1 this
    exact Finset.sum_pos' (fun i _ => H.nn G i) ⟨i, Set.mem_toFinset.2 hi, lt_of_le_of_ne (H.nn G i) fun e => hi' ((H.zr G i).1 e.symm)⟩

end

section

variable {ι : Type} [Fintype ι] {v : ι → Fin 3 → ℝ}

/-- two facets with three common vertices are equal -/
theorem facet_eq (hv : IsPolytope v) (F G : Fct v) (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hF : a ∈ F.1 ∧ b ∈ F.1 ∧ c ∈ F.1) (hG : a ∈ G.1 ∧ b ∈ G.1 ∧ c ∈ G.1) : F = G := by
  classical
  have hs := span_of_affine v hv.1
  obtain ⟨h, H⟩ := exists_forms v
  let W : Submodule ℝ (Eh 3) := Submodule.span ℝ (Set.range ![hom v a, hom v b, hom v c])
  have hli : LinearIndependent ℝ ![hom v a, hom v b, hom v c] := by
    rw [Fintype.linearIndependent_iff]
    intro m hm
    have := indep_points v hv.2 {a, b, c} (by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton])
      (fun k => if k = a then m 0 else if k = b then m 1 else m 2) (by
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
        rw [Fin.sum_univ_three] at hm
        simpa [hab.symm, hac.symm, hbc.symm, add_assoc] using hm)
    intro k
    fin_cases k
    · simpa using this a (by simp)
    · simpa [hab.symm] using this b (by simp)
    · simpa [hac.symm, hbc.symm] using this c (by simp)
  have hW : finrank ℝ W = 3 := by rw [finrank_span_eq_card hli]; rfl
  have zero : ∀ F : Fct v, a ∈ F.1 ∧ b ∈ F.1 ∧ c ∈ F.1 → ∀ y ∈ W, h F y = 0 := by
    intro F hF y hy
    have : W ≤ LinearMap.ker (h F) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact (H.zr F a).2 hF.1
      · exact (H.zr F b).2 hF.2.1
      · exact (H.zr F c).2 hF.2.2
    exact this hy
  obtain ⟨c, hc⟩ := form_unique W hW (h F) (h G) (H.ne hs F) (zero F hF) (zero G hG)
  refine Fct.eq_of_sub hs F G fun i hi => (H.zr G i).1 ?_
  rw [hc, LinearMap.smul_apply, (H.zr F i).2 hi, smul_zero]

/-- the facet F has a vertex above i and a vertex below i -/
def Mid (e : Dual ℝ (Eh 3)) (i : ι) (F : Fct v) : Prop := (∃ p ∈ F.1, e (hom v i) < e (hom v p)) ∧ ∃ q ∈ F.1, e (hom v q) < e (hom v i)

/-- at each vertex at most two facets are middle -/
theorem mid_le (hv : IsPolytope v) (e : Dual ℝ (Eh 3)) (i : ι) (S : Finset (Fct v)) (hS : ∀ F ∈ S, i ∈ F.1 ∧ Mid e i F) : S.card ≤ 2 := by
  classical
  by_contra hcon
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
  obtain ⟨h, H⟩ := exists_forms v
  have hs := span_of_affine v hv.1
  have : Nonempty ι := ⟨i⟩
  choose! p hp hp' using fun F (hF : F ∈ T) => (hS F (hTS hF)).2.1
  choose! q hq hq' using fun F (hF : F ∈ T) => (hS F (hTS hF)).2.2
  let u : Fct v → Eh 3 := fun F => (e (hom v i) - e (hom v (q F))) • hom v (p F) + (e (hom v (p F)) - e (hom v i)) • hom v (q F) - (e (hom v (p F)) - e (hom v (q F))) • hom v i
  have hu : ∀ F ∈ T, ∀ G ∈ T, h G (u F) = (e (hom v i) - e (hom v (q F))) * h G (hom v (p F)) + (e (hom v (p F)) - e (hom v i)) * h G (hom v (q F)) := by
    intro F _ G hG
    simp only [u]
    rw [map_sub, map_add, map_smul, map_smul, map_smul, (H.zr G i).2 (hS G (hTS hG)).1, smul_zero, sub_zero, smul_eq_mul, smul_eq_mul]
  -- the restricted forms separate
  let y : T → Eh 3 := fun F => u F.1
  have hpos : ∀ F G : T, G ≠ F → 0 < h F.1 (y G) := by
    rintro ⟨F, hF⟩ ⟨G, hG⟩ hne
    have hne' : G ≠ F := fun h => hne (Subtype.ext h)
    show 0 < h F (u G)
    rw [hu G hG F hF]
    have a1 := hp' G hG
    have a2 := hq' G hG
    have b1 := H.nn F (p G)
    have b2 := H.nn F (q G)
    by_contra hle
    have c1 := mul_nonneg (sub_nonneg.2 a2.le) b1
    have c2 := mul_nonneg (sub_nonneg.2 a1.le) b2
    have d1 : (e (hom v i) - e (hom v (q G))) * h F (hom v (p G)) = 0 := by linarith
    have d2 : (e (hom v (p G)) - e (hom v i)) * h F (hom v (q G)) = 0 := by linarith
    have e1 := (H.zr F (p G)).1 ((mul_eq_zero.1 d1).resolve_left (sub_pos.2 a2).ne')
    have e2 := (H.zr F (q G)).1 ((mul_eq_zero.1 d2).resolve_left (sub_pos.2 a1).ne')
    refine hne' (facet_eq hv G F i (p G) (q G) ?_ ?_ ?_ ⟨(hS G (hTS hG)).1, hp G hG, hq G hG⟩ ⟨(hS F (hTS hF)).1, e1, e2⟩)
    · intro h; rw [← h] at a1; exact lt_irrefl _ a1
    · intro h; rw [← h] at a2; exact lt_irrefl _ a2
    · intro h; rw [← h] at a2; exact lt_irrefl _ (a1.trans a2)
  have hzero : ∀ F : T, h F.1 (y F) = 0 := by
    rintro ⟨F, hF⟩
    show h F (u F) = 0
    rw [hu F hF F hF, (H.zr F (p F)).2 (hp F hF), (H.zr F (q F)).2 (hq F hF), mul_zero, mul_zero, add_zero]
  have hcT : Fintype.card T = 3 := by rw [Fintype.card_coe, hT]
  have hne0 : ∀ F : T, y F ≠ 0 := by
    intro F h0
    obtain ⟨G, hG⟩ : ∃ G : T, F ≠ G := by
      have : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨G, hG⟩ := exists_ne F
      exact ⟨G, hG.symm⟩
    have := hpos G F hG
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  have hli : LinearIndependent ℝ y := by
    rw [Fintype.linearIndependent_iff]
    intro m hm k
    exact tri y (fun F => h F.1) hne0 hzero Finset.univ (fun F _ G _ hne => hpos F G hne) (by rw [Finset.card_univ, hcT]) m hm k (Finset.mem_univ k)
  -- the plane
  let L : Eh 3 →ₗ[ℝ] ℝ × ℝ := (LinearMap.fst ℝ ℝ (Fin 3 → ℝ)).prod e
  have hL : ∀ F : T, y F ∈ LinearMap.ker L := by
    rintro ⟨F, hF⟩
    rw [LinearMap.mem_ker]
    apply Prod.ext
    · show (u F).1 = 0
      simp [u, hom]
    · show e (u F) = 0
      simp only [u]
      rw [map_sub, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  have hsurj : Function.Surjective L := by
    obtain ⟨F, hF⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    have hlt : e (hom v (q F)) < e (hom v (p F)) := (hq' F hF).trans (hp' F hF)
    have hne : e (hom v (p F)) - e (hom v (q F)) ≠ 0 := (sub_pos.2 hlt).ne'
    rintro ⟨s, t⟩
    refine ⟨((t - s * e (hom v (q F))) / (e (hom v (p F)) - e (hom v (q F)))) • hom v (p F) + (s - (t - s * e (hom v (q F))) / (e (hom v (p F)) - e (hom v (q F)))) • hom v (q F), ?_⟩
    have hL' : ∀ z, L z = (z.1, e z) := fun z => rfl
    rw [hL']
    apply Prod.ext
    · simp [hom]
    · show e _ = t
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      field_simp; ring
  have hker : finrank ℝ (LinearMap.ker L) = 2 := by
    have := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_Eh, Module.finrank_prod, Module.finrank_self] at this
    omega
  have hli' : LinearIndependent ℝ (fun F : T => (⟨y F, hL F⟩ : LinearMap.ker L)) :=
    LinearIndependent.of_comp (LinearMap.ker L).subtype (by exact hli)
  have := hli'.fintype_card_le_finrank
  omega

/-! ## 4. The count -/
/-- a linear form with different values at all vertices -/
theorem exists_height (hv : IsPolytope v) : ∃ e : Dual ℝ (Eh 3), Function.Injective fun i => e (hom v i) := by
  classical
  let P := {p : ι × ι // p.1 ≠ p.2}
  have hne : ∀ p : P, hom v p.1.1 - hom v p.1.2 ≠ 0 := fun p h => p.2 (hv.2.injective (congrArg Prod.snd (sub_eq_zero.1 h)))
  obtain ⟨e, he⟩ : ∃ e : Dual ℝ (Eh 3), ∀ p : P, e (hom v p.1.1 - hom v p.1.2) ≠ 0 := Module.exists_dual_forall_apply_ne_zero _ hne
  refine ⟨e, fun i j hij => ?_⟩
  by_contra hij'
  apply he ⟨(i, j), hij'⟩
  rw [map_sub]; exact sub_eq_zero.2 hij

/-- the number of incidences between A and B -/
noncomputable def inc (A : Finset ι) (B : Finset (Fct v)) : ℕ := by
  classical exact ((A ×ˢ B).filter fun p => p.1 ∈ p.2.1).card

/-- the three sorts of incidences: A' contains all vertices in A with a middle facet in B, B' all facets in B with their highest vertex in A, B'' all facets in B with their lowest vertex in A -/
theorem inc_le (hv : IsPolytope v) (e : Dual ℝ (Eh 3)) (he : Function.Injective fun i => e (hom v i)) (A A' : Finset ι) (B B' B'' : Finset (Fct v))
    (hA : ∀ i ∈ A, ∀ F ∈ B, i ∈ F.1 → Mid e i F → i ∈ A') (hB : ∀ i ∈ A, ∀ F ∈ B, i ∈ F.1 → (∀ p ∈ F.1, e (hom v p) ≤ e (hom v i)) → F ∈ B')
    (hB' : ∀ i ∈ A, ∀ F ∈ B, i ∈ F.1 → (∀ p ∈ F.1, e (hom v i) ≤ e (hom v p)) → F ∈ B'') : inc A B ≤ 2 * A'.card + B'.card + B''.card := by
  classical
  let P := (A ×ˢ B).filter fun p : ι × Fct v => p.1 ∈ p.2.1
  have hP : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ∈ p.2.1 := fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
    exact ⟨h3, h4, h2⟩
  let P1 := P.filter fun p => ∀ q ∈ p.2.1, e (hom v q) ≤ e (hom v p.1)
  let P2 := P.filter fun p => ∀ q ∈ p.2.1, e (hom v p.1) ≤ e (hom v q)
  let P3 := P.filter fun p => Mid e p.1 p.2
  have c0 : P ⊆ P3 ∪ P1 ∪ P2 := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : ∀ q ∈ p.2.1, e (hom v q) ≤ e (hom v p.1)
    · exact .inl (.inr (Finset.mem_filter.2 ⟨hp, h1⟩))
    by_cases h2 : ∀ q ∈ p.2.1, e (hom v p.1) ≤ e (hom v q)
    · exact .inr (Finset.mem_filter.2 ⟨hp, h2⟩)
    push Not at h1 h2
    exact .inl (.inl (Finset.mem_filter.2 ⟨hp, h1, h2⟩))
  have c1 : P1.card ≤ B'.card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) fun p hp q hq hpq => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      obtain ⟨h3, h4, h5⟩ := hP p h1
      exact hB _ h3 _ h4 h5 h2
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hq
      have a1 := h2 q.1 (by rw [hpq]; exact (hP q k1).2.2)
      have a2 := k2 p.1 (by rw [← hpq]; exact (hP p h1).2.2)
      exact Prod.ext (he (le_antisymm a2 a1)) hpq
  have c2 : P2.card ≤ B''.card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) fun p hp q hq hpq => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      obtain ⟨h3, h4, h5⟩ := hP p h1
      exact hB' _ h3 _ h4 h5 h2
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hq
      have a1 := h2 q.1 (by rw [hpq]; exact (hP q k1).2.2)
      have a2 := k2 p.1 (by rw [← hpq]; exact (hP p h1).2.2)
      exact Prod.ext (he (le_antisymm a1 a2)) hpq
  have c3 : P3.card ≤ 2 * A'.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (s := P3) (t := A') (f := fun p : ι × Fct v => p.1) (fun p hp => ?_) 2 fun i _ => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      obtain ⟨h3, h4, h5⟩ := hP p h1
      exact hA _ h3 _ h4 h5 h2
    · have : (P3.filter fun p => p.1 = i).card = ((P3.filter fun p => p.1 = i).image Prod.snd).card :=
        (Finset.card_image_of_injOn fun p hp q hq hpq => Prod.ext ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm) hpq).symm
      rw [this]
      refine mid_le hv e i _ fun F hF => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hF
      obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hp
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h1
      exact ⟨(hP p h2).2.2, h3⟩
  have c4 := (Finset.card_le_card c0).trans (Finset.card_union_le _ _)
  have c5 := Finset.card_union_le P3 P1
  have c6 : inc A B = P.card := by unfold inc; rfl
  omega

/-- **The count for a part.** -/
theorem part_lt (hv : IsPolytope v) (A : Finset ι) (B : Finset (Fct v)) (h : A.Nonempty ∨ B.Nonempty) : inc A B < 2 * (A.card + B.card) := by
  classical
  obtain ⟨e, he⟩ := exists_height hv
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have : inc (∅ : Finset ι) B = 0 := by unfold inc; rw [Finset.empty_product, Finset.filter_empty, Finset.card_empty]
    have := Finset.card_pos.2 (h.resolve_left Finset.not_nonempty_empty)
    omega
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image (fun i => e (hom v i)) hA
  by_cases hm : ∃ F ∈ B, i ∈ F.1 ∧ Mid e i F
  · obtain ⟨F, hF, -, ⟨p, hp, hp'⟩, -⟩ := hm
    have := inc_le hv e he A A B (B.erase F) B (fun i hi _ _ _ _ => hi) (fun j hj G hG _ hjG => Finset.mem_erase.2 ⟨?_, hG⟩) (fun _ _ F hF _ _ => hF)
    · have := Finset.card_erase_lt_of_mem hF
      omega
    · rintro rfl
      exact absurd (hp'.trans_le (hjG p hp)) (not_lt.2 (hmax j hj))
  · push Not at hm
    have := inc_le hv e he A (A.erase i) B B B (fun j hj G hG hjG hM => Finset.mem_erase.2 ⟨?_, hj⟩) (fun _ _ F hF _ _ => hF) (fun _ _ F hF _ _ => hF)
    · have := Finset.card_erase_lt_of_mem hi
      omega
    · rintro rfl
      exact hm G hG hjG hM

/-- **The count for all vertices and facets.** -/
theorem total_le (hv : IsPolytope v) (B : Finset (Fct v)) : inc Finset.univ B + 4 ≤ 2 * (Fintype.card ι + B.card) := by
  classical
  obtain ⟨e, he⟩ := exists_height hv
  have hs := span_of_affine v hv.1
  have hcard : 1 < Fintype.card ι := by
    have := finrank_range_le_card (R := ℝ) (hom v)
    rw [Set.finrank, hs, finrank_top, finrank_Eh] at this
    omega
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 hcard
  obtain ⟨i, -, hi⟩ := (Finset.univ : Finset ι).exists_max_image (fun i => e (hom v i)) Finset.univ_nonempty
  obtain ⟨j, -, hj⟩ := (Finset.univ : Finset ι).exists_min_image (fun i => e (hom v i)) Finset.univ_nonempty
  have hij : i ≠ j := by
    rintro rfl
    obtain ⟨k, hk⟩ := exists_ne i
    exact hk (he (le_antisymm (hi k (Finset.mem_univ k)) (hj k (Finset.mem_univ k))))
  have := inc_le hv e he Finset.univ ((Finset.univ.erase i).erase j) B B B (fun k _ G _ _ hM => ?_) (fun _ _ F hF _ _ => hF) (fun _ _ F hF _ _ => hF)
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at this
    omega
  · obtain ⟨⟨p, -, hp⟩, q, -, hq⟩ := hM
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, Finset.mem_univ k⟩⟩
    · rintro rfl; exact absurd hq (not_lt.2 (hj q (Finset.mem_univ q)))
    · rintro rfl; exact absurd hp (not_lt.2 (hi p (Finset.mem_univ p)))

/-- **Each part has an element with at most three incidences inside the part.** -/
theorem exists_low (hv : IsPolytope v) (A : Finset ι) (B : Finset (Fct v)) (h : A.Nonempty ∨ B.Nonempty) :
    (∃ i ∈ A, ∃ S : Finset (Fct v), S.card ≤ 3 ∧ ∀ F, F ∈ S ↔ F ∈ B ∧ i ∈ F.1) ∨ ∃ F ∈ B, ∃ S : Finset ι, S.card ≤ 3 ∧ ∀ i, i ∈ S ↔ i ∈ A ∧ i ∈ F.1 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have k1 : ∀ i ∈ A, 4 ≤ (B.filter fun F => i ∈ F.1).card := fun i hi => by
    by_contra hlt
    obtain ⟨F, hF⟩ := h1 i hi (B.filter fun F => i ∈ F.1) (by omega)
    rw [Finset.mem_filter] at hF; tauto
  have k2 : ∀ F ∈ B, 4 ≤ (A.filter fun i => i ∈ F.1).card := fun F hF => by
    by_contra hlt
    obtain ⟨i, hi⟩ := h2 F hF (A.filter fun i => i ∈ F.1) (by omega)
    rw [Finset.mem_filter] at hi; tauto
  have e1 : inc A B = ∑ i ∈ A, (B.filter fun F => i ∈ F.1).card := by
    unfold inc; rw [Finset.card_filter, Finset.sum_product]; exact Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm
  have e2 : inc A B = ∑ F ∈ B, (A.filter fun i => i ∈ F.1).card := by
    unfold inc; rw [Finset.card_filter, Finset.sum_product_right]; exact Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm
  have s1 := Finset.card_nsmul_le_sum A _ 4 k1
  have s2 := Finset.card_nsmul_le_sum B _ 4 k2
  rw [← e1, smul_eq_mul] at s1
  rw [← e2, smul_eq_mul] at s2
  have := part_lt hv A B h
  omega

end

end PT4.Pu3
