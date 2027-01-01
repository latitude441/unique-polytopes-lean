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
# Simplicial 4-polytopes with six vertices are isolated over ℂ

## Hand proof

Let P be a simplicial 4-polytope with the six vertices p_i, let x_i = (1, p_i), and let a_F be the forms of the facets. Each facet has four vertices, so exactly two vertices are not on it. So P is not a pyramid (a facet that
contains all vertices but one has five vertices), and by the first step of the proof of Theorem 1.5 (b) the graph Γ that joins a vertex and a facet if the vertex is not on the facet is connected.

Step 1 (`relation_zero`). Let x'_i be vectors of ℂ^5 and a'_F forms with a'_F(x'_i) = 0 exactly for p_i ∈ F, and let ∑ λ_i x'_i = 0. If one λ_i is 0, then all are 0. Indeed, let i and j be the two vertices that are not on F. The form a'_F
gives λ_i a'_F(x'_i) + λ_j a'_F(x'_j) = 0, and both values of a'_F are not 0. So λ_i = 0 if and only if λ_j = 0. As Γ is connected, this goes from one vertex to all.

Step 2. Six vectors of ℂ^5 are dependent, so there is a relation ∑ λ_i x'_i = 0 that is not trivial, and by step 1 no λ_i is 0. In the same way there is a relation ∑ μ_i x_i = 0 with all μ_i ≠ 0. Put c_i = μ_i/λ_i. Let F be a facet
and i, j the vertices not on it. Put d_F = a'_F(x'_i)/(c_i a_F(x_i)). The two relations give a'_F(x'_j) = d_F c_j a_F(x_j). So a'_F(x'_i) = d_F c_i a_F(x_i) for all i and F. As the x_i span ℂ^5 and the a_F have the only common zero 0,
there is a linear bijection g with x'_i = c_i g(x_i) and a'_F = d_F a_F ∘ g^(-1).

Step 3. So each complex system for P in which a'_F(x'_i) ≠ 0 for all p_i ∉ F is equivalent to (x_i, a_F). The product h of all a'_F(x'_i) with p_i ∉ F is a polynomial that is not 0 at (x_i, a_F). So P is isolated over ℂ.

The numbers. f_0 = 6 and f_03 = 4 f_3, so 4(f_0 + f_3) - f_03 = 24.

The two examples. The free sum of a tetrahedron and a segment is the convex hull of e_1, e_2, e_3, -(e_1+e_2+e_3), e_4, -e_4; the free sum of two triangles is the convex hull of e_1, e_2, -(e_1+e_2), e_3, e_4, -(e_3+e_4). For each of the
six points there is a linear form that is larger at it than at the others, so they are in convex position. The point 0 is an affine combination of them, so their affine hull is ℝ^4. A facet spans a space of dimension 4, so it
has at least four vertices. If it has five, let j be the sixth vertex and a the form of the facet. The points satisfy a relation ∑ μ_i x_i = 0 with all μ_i ≠ 0, so μ_j a(x_j) = 0, and the sixth vertex is on the facet too, which is false.

## Fidelity statement

Fidelity (verdict of a reader who did not write the file): `simplicial_six_isolated` SAME.

Printed (Section 12, Example after Definition 12.1): "Each simplicial 4-polytope P with six vertices is isolated over ℂ; examples are the free sum of a tetrahedron and a segment and the free sum of two triangles." The end of
the example: "Here f_0 = 6 and f_{03} = 4f_3, so (1.1) holds with equality."

Lean states: (1) for each 4-polytope v with six vertices such that each facet has exactly four vertices, v is isolated over ℂ (Definition 12.1, `ComplexIsolated`), f_0 = 6, f_03 = 4 f_3 and 4(f_0 + f_3) - 24 = f_03; (2) the two point lists
above are 4-polytopes with six vertices, and each facet of them has four vertices. Differences: "simplicial" is written as "each facet has exactly four vertices"; for a facet of a 4-polytope this says that it is a tetrahedron.
The free sums are given by coordinates, with the point 0 inside both summands. The proof differs from the printed one: the printed h has also the six determinants of five vectors as factors; the graph Γ makes them unnecessary.
-/

open Module Matrix

namespace UniquePolytopes.Remarks

open PU6 (IsPolytope IsFace)
open PT4Fin
open PT4FlagP
open PT4FlagC (offGraph)
open PL.F2 (exists_forms scaling_equiv cx_separate)
open PL.U1 (f0 f3 f03)

/-- simplicial: each facet (a maximal proper face) has exactly four vertices -/
def Simplicial {ι : Type} (v : ι → Fin 4 → ℝ) : Prop := ∀ Z : Set ι, IsFacet v Z → Z.ncard = 4

section six

variable {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ}

theorem not_pyramid (hS : Simplicial v) (h6 : Fintype.card ι = 6) : ¬ IsPyramid v := by
  rintro ⟨i, hi⟩
  have h1 := hS _ hi
  have h2 : ({j | j ≠ i} : Set ι) = {i}ᶜ := rfl
  have h3 := Set.ncard_add_ncard_compl ({i} : Set ι)
  rw [Nat.card_eq_fintype_card, h6, Set.ncard_singleton, ← h2, h1] at h3
  omega

/-- exactly two vertices are not on a facet -/
theorem off_two (hv : IsPolytope v) (hS : Simplicial v) (h6 : Fintype.card ι = 6) (F : Fct v) : ∃ p q, p ≠ q ∧ ∀ i, i ∉ F.1 ↔ i = p ∨ i = q := by
  have h1 := hS _ (Fct.isFacet v (span_of_affine v hv.1) F)
  have h3 := Set.ncard_add_ncard_compl F.1
  rw [Nat.card_eq_fintype_card, h6, h1] at h3
  obtain ⟨p, q, hpq, h⟩ := Set.ncard_eq_two.1 (show F.1ᶜ.ncard = 2 by omega)
  exact ⟨p, q, hpq, fun i => by rw [← Set.mem_compl_iff, h]; simp⟩

variable {x : ι → Fin 5 → ℂ} {a : Fct v → Fin 5 → ℂ}

/-- a relation of the vectors, seen by the form of a facet -/
theorem two_terms (hx : ∀ F i, a F ⬝ᵥ x i = 0 ↔ i ∈ F.1) {l : ι → ℂ} (hl : ∑ i, l i • x i = 0) (F : Fct v) {p q : ι} (hpq : p ≠ q) (h : ∀ i, i ∉ F.1 ↔ i = p ∨ i = q) :
    l p * (a F ⬝ᵥ x p) + l q * (a F ⬝ᵥ x q) = 0 := by
  classical
  have h1 : ∑ i, l i * (a F ⬝ᵥ x i) = 0 := by
    have h2 : a F ⬝ᵥ (∑ i, l i • x i) = 0 := by rw [hl, dotProduct_zero]
    rw [dotProduct_sum] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
  rw [← h1]
  symm
  refine Finset.sum_eq_add p q hpq (fun i _ hi => ?_) (fun hp => absurd (Finset.mem_univ _) hp) (fun hp => absurd (Finset.mem_univ _) hp)
  have : i ∈ F.1 := by
    by_contra hc
    rcases (h i).1 hc with h | h
    · exact hi.1 h
    · exact hi.2 h
  rw [(hx F i).2 this, mul_zero]

/-- Step 1: a relation with one coefficient 0 is trivial. -/
theorem relation_zero (hv : IsPolytope v) (hS : Simplicial v) (h6 : Fintype.card ι = 6) (hx : ∀ F i, a F ⬝ᵥ x i = 0 ↔ i ∈ F.1)
    {l : ι → ℂ} (hl : ∑ i, l i • x i = 0) {i0 : ι} (h0 : l i0 = 0) : ∀ i, l i = 0 := by
  have hG : (offGraph x a).Connected :=
    connected_of_not_pyramid v hv (not_pyramid hS h6) _ fun i F hi => Or.inl ⟨i, F, rfl, rfl, fun h => hi ((hx F i).1 h)⟩
  let P : ι ⊕ Fct v → Prop := Sum.elim (fun i => l i = 0) (fun F => ∀ i, i ∉ F.1 → l i = 0)
  have step : ∀ u w, (offGraph x a).Adj u w → P u → P w := by
    rintro u w (⟨i, F, rfl, rfl, hne⟩ | ⟨i, F, rfl, rfl, hne⟩) hu
    · intro j hj
      obtain ⟨p, q, hpq, h⟩ := off_two hv hS h6 F
      have hi : i ∉ F.1 := fun hi => hne ((hx F i).2 hi)
      have e := two_terms hx hl F hpq h
      have hu' : l i = 0 := hu
      have hp : a F ⬝ᵥ x p ≠ 0 := fun h1 => (h p).2 (Or.inl rfl) ((hx F p).1 h1)
      have hq : a F ⬝ᵥ x q ≠ 0 := fun h1 => (h q).2 (Or.inr rfl) ((hx F q).1 h1)
      rcases (h i).1 hi with rfl | rfl <;> rcases (h j).1 hj with rfl | rfl
      · exact hu'
      · rw [hu', zero_mul, zero_add] at e
        exact (mul_eq_zero.1 e).resolve_right hq
      · rw [hu', zero_mul, add_zero] at e
        exact (mul_eq_zero.1 e).resolve_right hp
      · exact hu'
    · exact hu i fun hi => hne ((hx F i).2 hi)
  have walk : ∀ u w, (offGraph x a).Walk u w → P u → P w := by
    intro u w W
    induction W with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (step _ _ h hu)
  intro i
  obtain ⟨W⟩ := hG.preconnected (.inl i0) (.inl i)
  exact walk _ _ W h0

/-- six vectors of `ℂ^5` with the incidences of `v` have a relation in which no coefficient is 0 -/
theorem exists_relation (hv : IsPolytope v) (hS : Simplicial v) (h6 : Fintype.card ι = 6) (hx : ∀ F i, a F ⬝ᵥ x i = 0 ↔ i ∈ F.1) :
    ∃ l : ι → ℂ, ∑ i, l i • x i = 0 ∧ ∀ i, l i ≠ 0 := by
  have h1 : ¬ LinearIndependent ℂ x := fun h => by
    have := h.fintype_card_le_finrank
    rw [h6, finrank_fin_fun] at this
    omega
  obtain ⟨l, hl, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h1
  exact ⟨l, hl, fun j hj => hi (relation_zero hv hS h6 hx hl hj i)⟩

theorem ratio {l0 li m0 mi N0 Ni M0 Mi : ℂ} (_h1 : l0 ≠ 0) (h2 : li ≠ 0) (h3 : m0 ≠ 0) (h5 : M0 ≠ 0)
    (e1 : l0 * N0 + li * Ni = 0) (e2 : m0 * M0 + mi * Mi = 0) : Ni = N0 / (m0 / l0 * M0) * (mi / li) * Mi := by
  field_simp
  linear_combination m0 * M0 * e1 - l0 * N0 * e2

/-- Step 2: all complex points and forms with the incidences of `v` are equivalent to `v`. -/
theorem six_complexUnique (hv : IsPolytope v) (hS : Simplicial v) (h6 : Fintype.card ι = 6) : ComplexUnique v := by
  classical
  obtain ⟨b, f, hf⟩ := exists_forms v
  refine ⟨b, f, hf, fun x' a' hx' => ?_⟩
  have hx : ∀ F i, cf (b F) (f F) ⬝ᵥ cx v i = 0 ↔ i ∈ F.1 := fun F i => by
    rw [cf_cx, ← (hf F i).2]; exact_mod_cast Iff.rfl
  obtain ⟨l, hl, hl0⟩ := exists_relation hv hS h6 hx'
  obtain ⟨m, hm, hm0⟩ := exists_relation hv hS h6 hx
  choose p q hpq ho using off_two hv hS h6
  have hN : ∀ F, a' F ⬝ᵥ x' (p F) ≠ 0 := fun F h => (ho F (p F)).2 (Or.inl rfl) ((hx' F _).1 h)
  have hM : ∀ F, cf (b F) (f F) ⬝ᵥ cx v (p F) ≠ 0 := fun F h => (ho F (p F)).2 (Or.inl rfl) ((hx F _).1 h)
  refine scaling_equiv (cx v) (fun F => cf (b F) (f F)) x' a' (span_cx v (span_of_affine v hv.1)) (cx_separate hv hf)
    (fun i => m i / l i) (fun F => (a' F ⬝ᵥ x' (p F)) / (m (p F) / l (p F) * (cf (b F) (f F) ⬝ᵥ cx v (p F))))
    (fun i => div_ne_zero (hm0 i) (hl0 i)) (fun F => div_ne_zero (hN F) (mul_ne_zero (div_ne_zero (hm0 _) (hl0 _)) (hM F))) fun F i => ?_
  by_cases hi : i ∈ F.1
  · rw [(hx' F i).2 hi, (hx F i).2 hi, mul_zero]
  · rcases (ho F i).1 hi with rfl | rfl
    · have h1 := hl0 (p F); have h2 := hm0 (p F); have h3 := hM F
      rw [mul_assoc, div_mul_cancel₀]
      exact mul_ne_zero (div_ne_zero h2 h1) h3
    · exact ratio (hl0 _) (hl0 _) (hm0 _) (hM F) (two_terms hx' hl F (hpq F) (ho F)) (two_terms hx hm F (hpq F) (ho F))

/-- `f_03 = 4 f_3` for a simplicial 4-polytope -/
theorem f03_simplicial (hv : IsPolytope v) (hS : Simplicial v) : f03 v = 4 * f3 v := by
  classical
  have : Fintype (Fct v) := Fintype.ofFinite _
  have h4 : ∀ F : Fct v, Nat.card {i // i ∈ F.1} = 4 := fun F => hS F.1 (Fct.isFacet v (span_of_affine v hv.1) F)
  unfold f03 f3
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (F : Fct v) (i : ι) => i ∈ F.1), Nat.card_sigma]
  simp only [h4, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  ring

end six

/-! ## The two examples -/

/-- the free sum of a tetrahedron and a segment -/
def sumTetrahedronSegment : Fin 6 → Fin 4 → ℝ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, -1, -1, 0], ![0, 0, 0, 1], ![0, 0, 0, -1]]

/-- the free sum of two triangles -/
def sumTriangles : Fin 6 → Fin 4 → ℝ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![-1, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, -1]]

theorem convex_of_forms {ι : Type} {v : ι → Fin 4 → ℝ} (h : ∀ i, ∃ a : Fin 4 → ℝ, ∀ j, j ≠ i → a ⬝ᵥ v j < a ⬝ᵥ v i) : ConvexIndependent ℝ v := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hi
  obtain ⟨a, ha⟩ := h i
  have hc : Convex ℝ {y : Fin 4 → ℝ | a ⬝ᵥ y < a ⬝ᵥ v i} :=
    convex_halfSpace_lt ⟨fun y z => dotProduct_add a y z, fun c y => dotProduct_smul c a y⟩ _
  have := convexHull_min (s := v '' (s \ {i})) (t := {y : Fin 4 → ℝ | a ⬝ᵥ y < a ⬝ᵥ v i}) (by rintro _ ⟨j, hj, rfl⟩; exact ha j hj.2) hc hi
  exact lt_irrefl (a ⬝ᵥ v i) this

theorem affine_of_comb {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (h : ∀ y : Fin 4 → ℝ, ∃ w : ι → ℝ, ∑ i, w i = 1 ∧ ∑ i, w i • v i = y) :
    affineSpan ℝ (Set.range v) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨w, h1, h2⟩ := h y
  rw [← h2, ← Finset.affineCombination_eq_linear_combination _ _ _ h1]
  exact affineCombination_mem_affineSpan h1 v

/-- six points of a 4-polytope with a relation in which no coefficient is 0: each facet has four vertices -/
theorem simplicial_of_relation {v : Fin 6 → Fin 4 → ℝ} (hv : IsPolytope v) {m : Fin 6 → ℝ} (hm : ∀ i, m i ≠ 0) (h0 : ∑ i, m i = 0) (h1 : ∑ i, m i • v i = 0) : Simplicial v := by
  classical
  intro Z hZ
  obtain ⟨hF, hr⟩ := (isFacet_iff v hv Z).1 hZ
  have hlow : 4 ≤ Z.ncard := by
    have h2 : (hom v '' Z).ncard ≤ Z.ncard := Set.ncard_image_le (Set.toFinite Z)
    have h3 := finrank_span_le_card (R := ℝ) (hom v '' Z)
    rw [hr, ← Set.ncard_eq_toFinset_card'] at h3
    exact h3.trans h2
  by_contra hne
  have h4 := Set.ncard_add_ncard_compl Z
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h4
  have h5 : Zᶜ.ncard ≠ 0 := fun h => hZ.2.1 (by rw [Set.ncard_eq_zero, Set.compl_empty_iff] at h; exact h)
  obtain ⟨j, hj⟩ := Set.ncard_eq_one.1 (show Zᶜ.ncard = 1 by omega)
  obtain ⟨f, -, hfZ⟩ := (face_iff v Z).1 hF
  have h6 : ∑ i, m i • ((1, v i) : Eh 4) = 0 := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; simpa using h0
    · rw [Prod.snd_sum]; simpa using h1
  have h7 : ∑ i, m i * f (1, v i) = 0 := by
    have := congrArg f h6
    rwa [map_sum, map_zero, Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]] at this
  have h8 : ∀ i, i ≠ j → m i * f (1, v i) = 0 := fun i hi => by
    have : i ∈ Z := by
      by_contra hc
      have : i ∈ Zᶜ := hc
      rw [hj] at this; exact hi this
    rw [hfZ] at this
    rw [show f (1, v i) = 0 from this, mul_zero]
  rw [Finset.sum_eq_single j (fun i _ hi => h8 i hi) (fun h => absurd (Finset.mem_univ _) h)] at h7
  have h9 : j ∈ Z := by rw [hfZ]; exact (mul_eq_zero.1 h7).resolve_left (hm j)
  have : j ∈ Zᶜ := by rw [hj]; rfl
  exact this h9

theorem tetrahedronSegment : IsPolytope sumTetrahedronSegment ∧ Simplicial sumTetrahedronSegment := by
  have hp : IsPolytope sumTetrahedronSegment := by
    refine ⟨affine_of_comb fun y => ⟨![y 0, y 1, y 2, 0, (1 - y 0 - y 1 - y 2 + y 3) / 2, (1 - y 0 - y 1 - y 2 - y 3) / 2], ?_, ?_⟩, convex_of_forms fun i => ?_⟩
    · simp [Fin.sum_univ_six]; ring
    · ext k; fin_cases k <;> simp [Fin.sum_univ_six, sumTetrahedronSegment]; ring
    · refine ⟨![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, -1, -1, 0], ![0, 0, 0, 1], ![0, 0, 0, -1]] i, fun j hj => ?_⟩
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | (simp [sumTetrahedronSegment, dotProduct, Fin.sum_univ_four]; try norm_num)
  refine ⟨hp, simplicial_of_relation hp (m := ![1, 1, 1, 1, -2, -2]) (fun i => ?_) ?_ ?_⟩
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_six]; norm_num
  · ext k; fin_cases k <;> simp [Fin.sum_univ_six, sumTetrahedronSegment]

theorem triangles : IsPolytope sumTriangles ∧ Simplicial sumTriangles := by
  have hp : IsPolytope sumTriangles := by
    refine ⟨affine_of_comb fun y => ⟨![y 0, y 1, 0, y 2 + (1 - y 0 - y 1 - y 2 - y 3) / 3, y 3 + (1 - y 0 - y 1 - y 2 - y 3) / 3, (1 - y 0 - y 1 - y 2 - y 3) / 3], ?_, ?_⟩, convex_of_forms fun i => ?_⟩
    · simp [Fin.sum_univ_six]; ring
    · ext k; fin_cases k <;> simp [Fin.sum_univ_six, sumTriangles]
    · refine ⟨![![1, 0, 0, 0], ![0, 1, 0, 0], ![-1, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, -1]] i, fun j hj => ?_⟩
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | (simp [sumTriangles, dotProduct, Fin.sum_univ_four]; try norm_num)
  refine ⟨hp, simplicial_of_relation hp (m := ![1, 1, 1, -1, -1, -1]) (fun i => ?_) ?_ ?_⟩
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_six]
  · ext k; fin_cases k <;> simp [Fin.sum_univ_six, sumTriangles]

/-- **Section 12, the example after Definition 12.1.** Each simplicial 4-polytope with six vertices is isolated over `ℂ`, and the flag number inequality holds for it with equality; the two free sums are examples. -/
theorem simplicial_six_isolated :
    (∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ), IsPolytope v → Simplicial v → Fintype.card ι = 6 →
      ComplexIsolated v ∧ f0 v = 6 ∧ f03 v = 4 * f3 v ∧ (4 : ℤ) * (f0 v + f3 v) - 24 = f03 v) ∧
    (IsPolytope sumTetrahedronSegment ∧ Simplicial sumTetrahedronSegment) ∧
    (IsPolytope sumTriangles ∧ Simplicial sumTriangles) := by
  refine ⟨fun ι _ v hv hS h6 => ?_, tetrahedronSegment, triangles⟩
  have h0 : f0 v = 6 := by unfold f0; rw [Nat.card_eq_fintype_card, h6]
  have h3 := f03_simplicial hv hS
  exact ⟨(six_complexUnique hv hS h6).isolated, h0, h3, by rw [h0, h3]; push_cast; ring⟩

end UniquePolytopes.Remarks

#print axioms UniquePolytopes.Remarks.simplicial_six_isolated
