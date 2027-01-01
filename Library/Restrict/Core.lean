/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The words: d = dimension, V = vertices, facets = maximal proper faces; the entry (i,Z) is 0 if the vertex i is on the facet Z, and > 0 if not.

(1) [Core: rel_face, between, cover, diamond] Let p i = (1, v i). A set is a face iff it is the zero set of a linear form that is >= 0 on all p i. Rank of a face = dimension of the span of its p i. If G < K are faces and rank K >= rank G + 2, take a form h that is 0 on G and at one vertex j of K outside G, and < 0 somewhere on K; add the right multiple of h to a form with zero set G: a face strictly between G and K. So there is a face H with G < H <= K and rank H = rank G + 1. If G <= G' < K, subtract from a form with zero set G the right multiple of a form with zero set G': a face H with rank H = rank G + 1, H <= K, and H and G' have only G in common. Taking K = V: each face is an intersection of facets.
(2) [Core: Pat.climb, Pat.rank_eq] Let M be a matrix with the pattern and rank <= d+1, x i its rows, phi_Z the coordinate Z. Along a chain of faces with rank steps 1 the span of the x i grows in each step (a facet that contains the smaller face and not the larger one gives a coordinate). The whole chain has d+1 steps. So for EVERY face G the span of the x i, i in G, has dimension rank G.
(3) [Core: Pat.cone] Let G be a face and f a form on the row space, f = 0 on the x i, i in G, and f(x j) >= 0 for all j in faces H > G of rank G + 1. Then f = sum c_Z phi_Z with c_Z >= 0. Induction from G = V down. Take a facet Z that contains G, and t = the least f(x j)/phi_Z(x j) over the j outside Z in faces H as above; let j0 be a minimum, in H0. f' = f - t phi_Z is 0 on H0 by (2), and it satisfies the assumption at H0: let K > H0 have rank H0 + 1, j in K outside H0. By (1) there is H > G of rank G + 1 in K that meets H0 in G only; let k in H outside G. By (2) x j = a x k + u with u in the span of H0; a facet Y that contains H0 and not j does not contain k; phi_Y gives a > 0. So f'(x j) = a f'(x k) >= 0.
(4) [Core: Pat.faces] With G empty in (3): the zero set of a form that is >= 0 on all x i is an intersection of facets of v. So the x i have the same faces as v.

=== STATEMENTS
* Vf, rk, cover, diamond, Pat, rank_eq, cone, faces : Words. x is a list of vectors x_i (i in V finite) of a real vector space. A face of x (`Vf`) is the zero set of a linear form that is >= 0 on all x_i, and the rank of a set of names is the dimension of the span of its vectors.
* rel_face : a form that is `≥ 0` on a face cuts a face out of it
* rk_lt : One more vector outside the hyperplane raises the rank
* between : Between two faces whose ranks differ by at least 2 there is a third one
-/

/-! # Restrict: core

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4.GConv

section faces

variable {V E : Type} [AddCommGroup E] [Module ℝ E]

/-- `Z` is the zero set of a linear form that is `≥ 0` on the vectors `x i` -/
def Vf (x : V → E) (Z : Set V) : Prop := ∃ f : Dual ℝ E, (∀ i ∈ Z, f (x i) = 0) ∧ ∀ i, i ∉ Z → 0 < f (x i)

/-- the rank of the vectors `x i`, `i ∈ Z` -/
noncomputable def rk (x : V → E) (Z : Set V) : ℕ := finrank ℝ (Submodule.span ℝ (x '' Z))

theorem vf_univ (x : V → E) : Vf x Set.univ := ⟨0, fun _ _ => rfl, fun i hi => absurd (Set.mem_univ i) hi⟩

theorem vf_of_nonneg {x : V → E} (f : Dual ℝ E) (h : ∀ i, 0 ≤ f (x i)) : Vf x {i | f (x i) = 0} :=
  ⟨f, fun _ hi => hi, fun i hi => lt_of_le_of_ne (h i) fun q => hi q.symm⟩

theorem zero_span {x : V → E} {Z : Set V} {f : Dual ℝ E} (h : ∀ i ∈ Z, f (x i) = 0) : ∀ y ∈ Submodule.span ℝ (x '' Z), f y = 0 := by
  have : Submodule.span ℝ (x '' Z) ≤ LinearMap.ker f := Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact h i hi)
  exact fun y hy => this hy

/-- a form that is `≥ 0` on a face cuts a face out of it -/
theorem rel_face [Finite V] {x : V → E} {K : Set V} (hK : Vf x K) (g : Dual ℝ E) (hg : ∀ i ∈ K, 0 ≤ g (x i)) : Vf x {i | i ∈ K ∧ g (x i) = 0} := by
  obtain ⟨w, w0, w1⟩ := hK
  obtain ⟨u, hu⟩ := (Set.finite_range fun i => -g (x i) / w (x i)).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt u
  refine ⟨g + (N : ℝ) • w, fun i hi => ?_, fun i hi => ?_⟩
  · simp [w0 i hi.1, hi.2]
  · by_cases hiK : i ∈ K
    · have h1 : g (x i) ≠ 0 := fun q => hi ⟨hiK, q⟩
      simp only [LinearMap.add_apply, LinearMap.smul_apply, w0 i hiK, smul_zero, add_zero]
      exact lt_of_le_of_ne (hg i hiK) (Ne.symm h1)
    · have h1 := w1 i hiK
      have h2 : -g (x i) / w (x i) < N := (hu ⟨i, rfl⟩).trans_lt hN
      rw [div_lt_iff₀ h1] at h2
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith

variable [FiniteDimensional ℝ E]

theorem rk_mono {x : V → E} {G K : Set V} (h : G ⊆ K) : rk x G ≤ rk x K := Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

/-- one more vector outside the hyperplane raises the rank -/
theorem rk_lt {x : V → E} {G K : Set V} (h : G ⊆ K) {f : Dual ℝ E} (h0 : ∀ i ∈ G, f (x i) = 0) {j : V} (hj : j ∈ K) (h1 : f (x j) ≠ 0) :
    rk x G < rk x K := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono h)) fun q => h1 ?_
  exact zero_span h0 _ (by rw [q]; exact Submodule.subset_span ⟨j, hj, rfl⟩)

theorem face_rk_lt {x : V → E} {G K : Set V} (hG : Vf x G) (h : G ⊂ K) : rk x G < rk x K := by
  obtain ⟨f, f0, f1⟩ := hG
  obtain ⟨j, hj, hj'⟩ := Set.exists_of_ssubset h
  exact rk_lt h.1 f0 hj (f1 j hj').ne'

/-- between two faces whose ranks differ by at least 2 there is a third one -/
theorem between [Finite V] {x : V → E} {G K : Set V} (hG : Vf x G) (hK : Vf x K) (h : G ⊂ K) (hr : rk x G + 2 ≤ rk x K) :
    ∃ H, Vf x H ∧ G ⊂ H ∧ H ⊂ K := by
  classical
  obtain ⟨j, hj, hjG⟩ := Set.exists_of_ssubset h
  let W := Submodule.span ℝ (x '' G) ⊔ Submodule.span ℝ {x j}
  have hW : finrank ℝ W ≤ rk x G + 1 := by
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
    exact (finrank_span_le_card ({x j} : Set E)).trans (by simp)
  obtain ⟨k, hk, hkW⟩ : ∃ k ∈ K, x k ∉ W := by
    by_contra hc
    push Not at hc
    have : Submodule.span ℝ (x '' K) ≤ W := Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact hc i hi)
    have := Submodule.finrank_mono this
    unfold rk at hr hW
    omega
  obtain ⟨h0, hh0, hhW⟩ := Submodule.exists_le_ker_of_notMem hkW
  obtain ⟨h1, hh1, hhG, hhj⟩ : ∃ h1 : Dual ℝ E, h1 (x k) < 0 ∧ (∀ i ∈ G, h1 (x i) = 0) ∧ h1 (x j) = 0 := by
    have a1 : ∀ i ∈ G, h0 (x i) = 0 := fun i hi => hhW (Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, rfl⟩))
    have a2 : h0 (x j) = 0 := hhW (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    rcases lt_or_gt_of_ne hh0 with q | q
    · exact ⟨h0, q, a1, a2⟩
    · exact ⟨-h0, by simpa using q, fun i hi => by simp [a1 i hi], by simp [a2]⟩
  obtain ⟨t, t0, t1⟩ := hG
  obtain ⟨i0, ⟨hi0, hi1⟩, hmin⟩ := Set.exists_min_image {i | i ∈ K ∧ h1 (x i) < 0} (fun i => t (x i) / (-h1 (x i))) (Set.toFinite _) ⟨k, hk, hh1⟩
  have hi0G : i0 ∉ G := fun q => by rw [hhG i0 q] at hi1; exact lt_irrefl _ hi1
  set c := t (x i0) / (-h1 (x i0)) with hc
  have hc0 : 0 < c := div_pos (t1 i0 hi0G) (by linarith)
  have tn : ∀ i, 0 ≤ t (x i) := fun i => by by_cases hi : i ∈ G; exacts [(t0 i hi).ge, (t1 i hi).le]
  let g : Dual ℝ E := t + c • h1
  have gv : ∀ i, g (x i) = t (x i) + c * h1 (x i) := fun i => rfl
  refine ⟨{i | i ∈ K ∧ g (x i) = 0}, rel_face hK g fun i hi => ?_, ⟨fun i hi => ⟨h.1 hi, ?_⟩, fun q => hi0G (q ⟨hi0, ?_⟩)⟩, ⟨fun i hi => hi.1, fun q => ?_⟩⟩
  · rw [gv]
    rcases lt_or_ge (h1 (x i)) 0 with q | q
    · have := hmin i ⟨hi, q⟩
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    · have := mul_nonneg hc0.le q
      linarith [tn i]
  · rw [gv, t0 i hi, hhG i hi]; simp
  · rw [gv, hc]
    have : h1 (x i0) ≠ 0 := hi1.ne
    field_simp
    ring
  · have := (q hj).2
    rw [gv, hhj, mul_zero, add_zero] at this
    exact (t1 j hjG).ne' this

/-- COVER: from a face G to a larger face K there is a step of rank 1 -/
theorem cover [Finite V] {x : V → E} {G : Set V} (hG : Vf x G) : ∀ (n : ℕ) (K : Set V), K.ncard = n → Vf x K → G ⊂ K → ∃ H, Vf x H ∧ G ⊂ H ∧ H ⊆ K ∧ rk x H = rk x G + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K hn hK h
  by_cases hr : rk x G + 2 ≤ rk x K
  · obtain ⟨H, hH, h1, h2⟩ := between hG hK h hr
    obtain ⟨H', a, b, c, d⟩ := ih H.ncard (by rw [← hn]; exact Set.ncard_lt_ncard h2 (Set.toFinite _)) H rfl hH h1
    exact ⟨H', a, b, c.trans h2.1, d⟩
  · have := face_rk_lt hG h
    exact ⟨K, hK, h, le_rfl, by omega⟩

/-- the second way up: G ⊆ G' ⊂ K faces, then a face H ⊆ K of rank one more than G meets G' in G only -/
theorem diamond [Finite V] {x : V → E} {G G' K : Set V} (hG : Vf x G) (hG' : Vf x G') (hK : Vf x K) (h : G ⊆ G') (h' : G' ⊂ K) :
    ∃ H, Vf x H ∧ G ⊂ H ∧ H ⊆ K ∧ (∀ i ∈ H, i ∈ G' → i ∈ G) ∧ rk x H = rk x G + 1 := by
  classical
  obtain ⟨j, hj, hjG⟩ := Set.exists_of_ssubset h'
  obtain ⟨p, p0, p1⟩ := hG'
  have hG0 := hG
  obtain ⟨t, t0, t1⟩ := hG
  obtain ⟨i0, ⟨hi0, hi1⟩, hmin⟩ := Set.exists_min_image {i | i ∈ K ∧ i ∉ G'} (fun i => t (x i) / p (x i)) (Set.toFinite _) ⟨j, hj, hjG⟩
  set c := t (x i0) / p (x i0) with hc
  let g : Dual ℝ E := t - c • p
  have gv : ∀ i, g (x i) = t (x i) - c * p (x i) := fun i => rfl
  have tn : ∀ i, 0 ≤ t (x i) := fun i => by by_cases hi : i ∈ G; exacts [(t0 i hi).ge, (t1 i hi).le]
  have hH : Vf x {i | i ∈ K ∧ g (x i) = 0} := rel_face hK g fun i hi => by
    rw [gv]
    by_cases q : i ∈ G'
    · rw [p0 i q]; simpa using tn i
    · have := hmin i ⟨hi, q⟩
      rw [le_div_iff₀ (p1 i q)] at this
      linarith
  have hGH : G ⊂ {i | i ∈ K ∧ g (x i) = 0} := by
    refine ⟨fun i hi => ⟨h'.1 (h hi), by rw [gv, t0 i hi, p0 i (h hi)]; simp⟩, fun q => hi1 (h (q ⟨hi0, ?_⟩))⟩
    rw [gv, hc, div_mul_cancel₀ _ (p1 i0 hi1).ne', sub_self]
  obtain ⟨H, a, b, c', d⟩ := cover hG0 _ _ rfl hH hGH
  refine ⟨H, a, b, fun i hi => (c' hi).1, fun i hi hi' => ?_, d⟩
  by_contra q
  have := (c' hi).2
  rw [gv, p0 i hi', mul_zero, sub_zero] at this
  exact (t1 i q).ne' this

end faces

/-! ## Two systems of vectors with one incidence pattern -/
/-- `p` : vectors whose faces are known, cut out by the family `Zf`; `x`, `φ` : a second system with the same zero pattern, in a space that is not larger -/
structure Pat {V F E₀ E : Type} [AddCommGroup E₀] [Module ℝ E₀] [AddCommGroup E] [Module ℝ E] (p : V → E₀) (Zf : F → Set V) (x : V → E)
    (φ : F → Dual ℝ E) : Prop where
  zero : ∀ z, ∀ i ∈ Zf z, φ z (x i) = 0
  pos : ∀ z i, i ∉ Zf z → 0 < φ z (x i)
  face : ∀ z, Vf p (Zf z)
  sep : ∀ G, Vf p G → ∀ j, j ∉ G → ∃ z, G ⊆ Zf z ∧ j ∉ Zf z
  empty : Vf p ∅
  span : Submodule.span ℝ (Set.range x) = ⊤
  dim : finrank ℝ E ≤ rk p Set.univ

section pat

variable {V F E₀ E : Type} [Finite V] [Fintype F] [AddCommGroup E₀] [Module ℝ E₀] [FiniteDimensional ℝ E₀] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {p : V → E₀} {Zf : F → Set V} {x : V → E} {φ : F → Dual ℝ E}

omit [Fintype F] in
theorem Pat.climb (h : Pat p Zf x φ) : ∀ (n : ℕ) (G K : Set V), (K \ G).ncard = n → Vf p G → Vf p K → G ⊆ K → rk x G + rk p K ≤ rk x K + rk p G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G K hn hG hK hs
  by_cases e : G = K
  · rw [e]
  have hs' : G ⊂ K := lt_of_le_of_ne hs e
  obtain ⟨H, hH, h1, h2, h3⟩ := cover hG _ K rfl hK hs'
  obtain ⟨j, hj, hjG⟩ := Set.exists_of_ssubset h1
  obtain ⟨z, hz, hjz⟩ := h.sep G hG j hjG
  have r1 : rk x G < rk x H := rk_lt h1.1 (fun i hi => h.zero z i (hz hi)) hj (h.pos z j hjz).ne'
  have := ih (K \ H).ncard (by
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun i hi => ⟨hi.1, fun q => hi.2 (h1.1 q)⟩, fun q => ?_⟩ (Set.toFinite _)
    exact (q ⟨h2 hj, hjG⟩).2 hj) H K rfl hH hK h2
  omega

omit [Finite V] in
theorem rk_empty {W : Type} [AddCommGroup W] [Module ℝ W] (y : V → W) : rk y ∅ = 0 := by
  unfold rk; rw [Set.image_empty, Submodule.span_empty, finrank_bot]

omit [Fintype F] in
/-- RANK TRANSFER -/
theorem Pat.rank_eq (h : Pat p Zf x φ) {G : Set V} (hG : Vf p G) : rk x G = rk p G := by
  have h1 := h.climb _ ∅ G rfl h.empty hG (Set.empty_subset _)
  have h2 := h.climb _ G Set.univ rfl hG (vf_univ _) (Set.subset_univ _)
  rw [rk_empty, rk_empty] at h1
  have h3 : rk x Set.univ = finrank ℝ E := by unfold rk; rw [Set.image_univ, h.span, finrank_top]
  have := h.dim
  omega

/-- THE CONE OF THE FORMS: each form that is `≥ 0` on the vectors `x` at a face G and one step above it is a combination of the `φ z` with coefficients `≥ 0` -/
theorem Pat.cone (h : Pat p Zf x φ) : ∀ (n : ℕ) (G : Set V), Gᶜ.ncard = n → Vf p G → ∀ f : Dual ℝ E, (∀ i ∈ G, f (x i) = 0) →
    (∀ H, Vf p H → G ⊆ H → rk p H = rk p G + 1 → ∀ j ∈ H, 0 ≤ f (x j)) → ∃ c : F → ℝ, (∀ z, 0 ≤ c z) ∧ f = ∑ z, c z • φ z := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn hG f f0 f1
  by_cases e : G = Set.univ
  · refine ⟨0, fun _ => le_rfl, ?_⟩
    have : f = 0 := LinearMap.ext_on_range h.span fun i => by rw [f0 i (by rw [e]; trivial)]; rfl
    rw [this]; simp
  obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem G).1 e
  obtain ⟨z, hz, hjz⟩ := h.sep G hG j hj
  have hzu : Zf z ⊂ Set.univ := lt_of_le_of_ne (Set.subset_univ _) fun q => hjz (by rw [q]; trivial)
  obtain ⟨H, hH, b1, -, b3, b4⟩ := diamond hG (h.face z) (vf_univ p) hz hzu
  obtain ⟨k, hk, hkG⟩ := Set.exists_of_ssubset b1
  obtain ⟨i0, ⟨hi0, H0, hH0, c1, c2, c3⟩, hmin⟩ := Set.exists_min_image {i | i ∉ Zf z ∧ ∃ H, Vf p H ∧ G ⊆ H ∧ rk p H = rk p G + 1 ∧ i ∈ H}
    (fun i => f (x i) / φ z (x i)) (Set.toFinite _) ⟨k, fun q => hkG (b3 k hk q), H, hH, b1.1, b4, hk⟩
  have t0 : 0 ≤ f (x i0) / φ z (x i0) := div_nonneg (f1 H0 hH0 c1 c2 i0 c3) (h.pos z i0 hi0).le
  set t := f (x i0) / φ z (x i0) with ht
  let f' : Dual ℝ E := f - t • φ z
  have fv : ∀ y, f' y = f y - t * φ z y := fun y => rfl
  have g0 : ∀ i ∈ G, f' (x i) = 0 := fun i hi => by rw [fv, f0 i hi, h.zero z i (hz hi)]; simp
  have g1 : ∀ H, Vf p H → G ⊆ H → rk p H = rk p G + 1 → ∀ j ∈ H, 0 ≤ f' (x j) := fun H a b c j hj => by
    rw [fv]
    by_cases q : j ∈ Zf z
    · rw [h.zero z j q]; simpa using f1 H a b c j hj
    · have := hmin j ⟨q, H, a, b, c, hj⟩
      rw [le_div_iff₀ (h.pos z j q)] at this
      linarith
  have g2 : f' (x i0) = 0 := by rw [fv, ht, div_mul_cancel₀ _ (h.pos z i0 hi0).ne', sub_self]
  have hi0G : i0 ∉ G := fun q => hi0 (hz q)
  -- f' is 0 on H0
  have sp : ∀ (A B : Set V), Vf p A → Vf p B → A ⊆ B → rk p B = rk p A + 1 → ∀ (ψ : Dual ℝ E) (k : V), (∀ i ∈ A, ψ (x i) = 0) → k ∈ B → ψ (x k) ≠ 0 →
      ∀ j ∈ B, ∃ a : ℝ, ∃ u ∈ Submodule.span ℝ (x '' A), x j = a • x k + u := by
    intro A B hA hB hAB hr ψ k ψ0 hk ψ1 j hj
    let W := Submodule.span ℝ {x k} ⊔ Submodule.span ℝ (x '' A)
    have w1 : W ≤ Submodule.span ℝ (x '' B) := sup_le (Submodule.span_le.2 (by rintro _ rfl; exact Submodule.subset_span ⟨k, hk, rfl⟩)) (Submodule.span_mono (Set.image_mono hAB))
    have w2 : Submodule.span ℝ (x '' A) < W := by
      refine lt_of_le_of_ne le_sup_right fun q => ψ1 (zero_span ψ0 _ ?_)
      rw [q]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    have w3 := Submodule.finrank_lt_finrank_of_lt w2
    have r1 := h.rank_eq hA
    have r2 := h.rank_eq hB
    unfold rk at r1 r2 hr
    have w4 : W = Submodule.span ℝ (x '' B) := Submodule.eq_of_le_of_finrank_le w1 (by omega)
    have : x j ∈ W := by rw [w4]; exact Submodule.subset_span ⟨j, hj, rfl⟩
    obtain ⟨y, hy, u, hu, e⟩ := Submodule.mem_sup.1 this
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨a, u, hu, e.symm⟩
  have g3 : ∀ i ∈ H0, f' (x i) = 0 := fun i hi => by
    obtain ⟨a, u, hu, e⟩ := sp G H0 hG hH0 c1 c2 (φ z) i0 (fun i hi => h.zero z i (hz hi)) c3 (h.pos z i0 hi0).ne' i hi
    rw [e, map_add, map_smul, g2, zero_span g0 u hu]; simp
  have hsub : G ⊂ H0 := ⟨c1, fun q => hi0G (q c3)⟩
  obtain ⟨c, hc, hcf⟩ := ih H0ᶜ.ncard (by rw [← hn]; exact Set.ncard_lt_ncard (compl_lt_compl_iff_lt.2 hsub) (Set.toFinite _)) H0 rfl hH0 f' g3 (by
    intro K hK hHK hr j hj
    by_cases q : j ∈ H0
    · exact (g3 j q).ge
    have hHK' : H0 ⊂ K := ⟨hHK, fun q' => q (q' hj)⟩
    obtain ⟨H, hH, b1, b2, b3, b4⟩ := diamond hG hH0 hK c1 hHK'
    obtain ⟨k, hk, hkG⟩ := Set.exists_of_ssubset b1
    have hkH : k ∉ H0 := fun q => hkG (b3 k hk q)
    obtain ⟨y, hy, hjy⟩ := h.sep H0 hH0 j q
    have hky : k ∉ Zf y := by
      intro hky
      obtain ⟨g, a0, a1⟩ := h.face y
      have hf : Vf p {i | i ∈ K ∧ g (p i) = 0} := rel_face hK g fun i _ => by by_cases q : i ∈ Zf y; exacts [(a0 i q).ge, (a1 i q).le]
      have l1 : rk p H0 < rk p {i | i ∈ K ∧ g (p i) = 0} := face_rk_lt hH0 ⟨fun i hi => ⟨hHK hi, a0 i (hy hi)⟩, fun q' => hkH (q' ⟨b2 hk, a0 k hky⟩)⟩
      have l2 : rk p {i | i ∈ K ∧ g (p i) = 0} < rk p K := face_rk_lt hf ⟨fun i hi => hi.1, fun q' => (a1 j hjy).ne' (q' hj).2⟩
      omega
    have y0 : ∀ i ∈ H0, φ y (x i) = 0 := fun i hi => h.zero y i (hy hi)
    obtain ⟨a, u, hu, e⟩ := sp H0 K hH0 hK hHK hr (φ y) k y0 (b2 hk) (h.pos y k hky).ne' j hj
    have s1 := h.pos y j hjy
    rw [e, map_add, map_smul, zero_span y0 u hu, add_zero, smul_eq_mul] at s1
    have s2 : 0 < a := pos_of_mul_pos_left s1 (h.pos y k hky).le
    rw [e, map_add, map_smul, zero_span g3 u hu, add_zero, smul_eq_mul]
    exact mul_nonneg s2.le (g1 H hH b1.1 b4 k hk))
  refine ⟨c + Pi.single z t, fun y => add_nonneg (hc y) (by by_cases q : y = z; · subst q; simpa using t0
                                                            · simp [q]), ?_⟩
  have : f = f' + t • φ z := by simp [f']
  rw [this, hcf]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  simp [Pi.single_apply, ite_smul]

/-- the two systems have the same faces -/
theorem Pat.faces (h : Pat p Zf x φ) (Z : Set V) : Vf x Z ↔ Vf p Z := by
  classical
  constructor
  · rintro ⟨f, f0, f1⟩
    have fn : ∀ i, 0 ≤ f (x i) := fun i => by by_cases hi : i ∈ Z; exacts [(f0 i hi).ge, (f1 i hi).le]
    obtain ⟨c, hc, e⟩ := h.cone _ ∅ rfl h.empty f (fun i hi => absurd hi (Set.notMem_empty i)) fun _ _ _ _ j _ => fn j
    choose a a0 a1 using h.face
    have an : ∀ z i, 0 ≤ a z (p i) := fun z i => by by_cases hi : i ∈ Zf z; exacts [(a0 z i hi).ge, (a1 z i hi).le]
    have pn : ∀ z i, 0 ≤ φ z (x i) := fun z i => by by_cases hi : i ∈ Zf z; exacts [(h.zero z i hi).ge, (h.pos z i hi).le]
    let g : Dual ℝ E₀ := ∑ z, c z • a z
    have gv : ∀ i, g (p i) = ∑ z, c z * a z (p i) := fun i => by simp [g, LinearMap.sum_apply]
    have fv : ∀ i, f (x i) = ∑ z, c z * φ z (x i) := fun i => by rw [e]; simp [LinearMap.sum_apply]
    have key : ∀ i, f (x i) = 0 ↔ g (p i) = 0 := fun i => by
      rw [fv, gv, Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hc z) (pn z i), Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hc z) (an z i)]
      refine forall_congr' fun z => imp_congr_right fun _ => ?_
      rw [mul_eq_zero, mul_eq_zero]
      refine or_congr Iff.rfl ?_
      by_cases hi : i ∈ Zf z
      · simp [h.zero z i hi, a0 z i hi]
      · simp [(h.pos z i hi).ne', (a1 z i hi).ne']
    have : Z = {i | g (p i) = 0} := by
      ext i
      refine ⟨fun hi => (key i).1 (f0 i hi), fun hi => ?_⟩
      by_contra q
      exact (f1 i q).ne' ((key i).2 hi)
    rw [this]
    exact vf_of_nonneg g fun i => by rw [gv]; exact Finset.sum_nonneg fun z _ => mul_nonneg (hc z) (an z i)
  · intro hZ
    have pn : ∀ z i, 0 ≤ φ z (x i) := fun z i => by by_cases hi : i ∈ Zf z; exacts [(h.zero z i hi).ge, (h.pos z i hi).le]
    refine ⟨∑ z ∈ Finset.univ.filter (fun z => Z ⊆ Zf z), φ z, fun i hi => ?_, fun i hi => ?_⟩
    · rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun z hz => h.zero z i ((Finset.mem_filter.1 hz).2 hi)
    · rw [LinearMap.sum_apply]
      obtain ⟨z, hz, hiz⟩ := h.sep Z hZ i hi
      exact Finset.sum_pos' (fun z _ => pn z i) ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩, h.pos z i hiz⟩

end pat

end PT4.GConv
