/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restrict.Lin

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The words: d = dimension, V = vertices, facets = maximal proper faces; the entry (i,Z) is 0 if the vertex i is on the facet Z, and > 0 if not.

(1) [Core: rel_face, between, cover, diamond] Let p i = (1, v i). A set is a face iff it is the zero set of a linear form that is >= 0 on all p i. Rank of a face = dimension of the span of its p i. If G < K are faces and rank K >= rank G + 2, take a form h that is 0 on G and at one vertex j of K outside G, and < 0 somewhere on K; add the right multiple of h to a form with zero set G: a face strictly between G and K. So there is a face H with G < H <= K and rank H = rank G + 1. If G <= G' < K, subtract from a form with zero set G the right multiple of a form with zero set G': a face H with rank H = rank G + 1, H <= K, and H and G' have only G in common. Taking K = V: each face is an intersection of facets.
(7) [Slack: slack_poly] For each facet Z take a flag of Z: vertices j_1..j_d of Z that are independent in EVERY realization, and a vertex o outside Z. S(i,Z) = det(j_1..j_d,i) det(j_1..j_d,o) is a polynomial in the coordinates of w, 0 for i in Z and > 0 outside: a slack matrix of w.
(8) [Lin: potential, forest_const; Slack: slack_unique, exists_expo, nrm] Let T be a spanning forest of the graph on vertices and facets with an edge for each entry that is not 0. There are monomials in the entries (exponents in Z, found along T) such that scaling the rows and columns by them gives 1 on T. Two slack matrices of w differ by factors of rows and columns; if both are 1 on T then the product of the two factors is 1 along T, so at all places of the graph: they are equal. No assumption that the graph is connected.

=== STATEMENTS
* Fac, Pos, graph, NF, IsSlack, NF_basic, slack_poly, slack_unique : Words. A d-polytope is given by the finite list of its vertices: points v_i of R^d in convex position (each point is a vertex, no point twice) that span R^d affinely; the vertices have names i in V. A face is the set of the vertices where an affine form that is >= 0 on all of them is 0; a facet is a maximal face that is not the whole polytope. A realization of v is a d-polytope w with the same names and the same faces. Two realizations are in one class if a projective map that is defined on the first (positive factors) carries each vertex to the vertex with the same name; reflections are allowed. M(v) is the set of the classes with the quotient topology. A class is over a subfield L of R if SOME member has all coordinates in L. A basic set over Q is the set of the real points at which finitely many polynomials over Q are 0 and finitely many are > 0; it can be empty. Regular over Q: one quotient of two polynomials over Q whose denominator has no zero on the set. Words (matrices). v is a d-polytope; the rows are the vertices i, the columns the facets Z. The pattern (`Pos`): M(i,Z) = 0 if i is on Z, M(i,Z) > 0 if not. The graph of v has the vertices and the facets as nodes and an edge i-Z if i is not on Z. A spanning forest T of a graph is a subgraph without cycles in which the same pairs of nodes are joined by a path (the graph can have several components). M is a slack matrix of w (`IsSlack`): M(i,Z) = k_i a_Z(1,w_i) with factors k_i > 0 and linear forms a_Z on R x R^d. `NF v T` is the set of the matrices with the pattern, of rank at most d+1, with 1 at the edges of T.
* fac_sep : Each face is the intersection of the facets that contain it
* real_face : a realization has the same faces
* slack_proj : a projective image has the same slack matrices
* det_li : The determinant is not 0 exactly for independent vectors
* nrm_reg : The normal form is regular in each parameter in which the matrix is polynomial
-/

/-! # Restrict: slack

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.GConv

export PT4.G (Real)

end PT4.GConv

open Module MvPolynomial

namespace PT4.GConv

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G (Reg Basic Real coord)

open PT4Fin (Eh hom)

/-! ## 1. Facets -/
/-- the facets of the polytope v (maximal proper faces) -/
def Fac {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {Z : Set V // PT4Fin.IsFacet v Z}

instance {V : Type} [Finite V] {d : ℕ} (v : V → Fin d → ℝ) : Finite (Fac v) := inferInstanceAs (Finite {Z : Set V // PT4Fin.IsFacet v Z})

noncomputable instance {V : Type} [Finite V] {d : ℕ} (v : V → Fin d → ℝ) : Fintype (Fac v) := Fintype.ofFinite _

section

variable {V : Type} {d : ℕ}

theorem isFace_vf (v : V → Fin d → ℝ) (Z : Set V) : IsFace v Z ↔ Vf (hom v) Z := by
  refine (PT4Fin.face_iff v Z).trans ?_
  constructor
  · rintro ⟨f, h, rfl⟩; exact vf_of_nonneg f h
  · rintro ⟨f, f0, f1⟩
    refine ⟨f, fun i => ?_, ?_⟩
    · by_cases h : i ∈ Z; exacts [(f0 i h).ge, (f1 i h).le]
    · ext i; exact ⟨fun h => f0 i h, fun h => by by_contra q; exact (f1 i q).ne' h⟩

theorem vf_empty (v : V → Fin d → ℝ) : Vf (hom v) ∅ := (isFace_vf v ∅).1 (PT4Fin.face_empty v)

/-- each face is the intersection of the facets that contain it -/
theorem fac_sep [Finite V] (v : V → Fin d → ℝ) (G : Set V) (hG : Vf (hom v) G) (j : V) (hj : j ∉ G) : ∃ Z : Fac v, G ⊆ Z.1 ∧ j ∉ Z.1 := by
  obtain ⟨K, ⟨h1, h2, h3⟩, hmax⟩ := Set.exists_max_image {K | Vf (hom v) K ∧ G ⊆ K ∧ j ∉ K} Set.ncard (Set.toFinite _) ⟨G, hG, le_rfl, hj⟩
  have big : ∀ H, Vf (hom v) H → K ⊂ H → j ∈ H := fun H hH hs => by
    by_contra q
    exact absurd (hmax H ⟨hH, h2.trans hs.1, q⟩) (not_le.2 (Set.ncard_lt_ncard hs (Set.toFinite _)))
  refine ⟨⟨K, (isFace_vf v K).2 h1, fun q => h3 (by rw [q]; trivial), fun Z' hZ' hs => ?_⟩, h2, h3⟩
  by_contra hc
  push Not at hc
  have hZ := (isFace_vf v Z').1 hZ'
  obtain ⟨H, hH, a, -, b, -⟩ := diamond h1 hZ (vf_univ _) hs (lt_of_le_of_ne (Set.subset_univ _) hc.2)
  exact h3 (b j (big H hH a) (big Z' hZ (lt_of_le_of_ne hs (Ne.symm hc.1))))

theorem rk_univ {v : V → Fin d → ℝ} (hv : IsPolytope v) : rk (hom v) Set.univ = d + 1 := by
  unfold rk
  rw [Set.image_univ, PT4Fin.span_of_affine v hv.1, finrank_top, PT4Fin.finrank_Eh]

theorem rk_fac [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) (Z : Fac v) : rk (hom v) Z.1 = d := by
  have := Fintype.ofFinite V
  exact ((PT4Fin.isFacet_iff v hv Z.1).1 Z.2).2

/-- a realization has the same faces -/
theorem real_face {v : V → Fin d → ℝ} (w : Real v) (Z : Set V) : IsFace w.1 Z ↔ IsFace v Z := by
  have := w.2.2 Z
  rw [show (Equiv.refl V) '' Z = Z by simp] at this
  exact this.symm

theorem fac_real {v : V → Fin d → ℝ} (w : Real v) (Z : Set V) : PT4Fin.IsFacet w.1 Z ↔ PT4Fin.IsFacet v Z := by
  constructor
  · exact fun h => ⟨(real_face w Z).1 h.1, h.2.1, fun Z' hZ' => h.2.2 Z' ((real_face w Z').2 hZ')⟩
  · exact fun h => ⟨(real_face w Z).2 h.1, h.2.1, fun Z' hZ' => h.2.2 Z' ((real_face w Z').1 hZ')⟩

/-! ## 2. Matrices with the zero pattern -/
/-- the pattern: 0 at the incidences, positive elsewhere -/
structure Pos (v : V → Fin d → ℝ) (M : V × Fac v → ℝ) : Prop where
  zero : ∀ i (Z : Fac v), i ∈ Z.1 → M (i, Z) = 0
  pos : ∀ i (Z : Fac v), i ∉ Z.1 → 0 < M (i, Z)

theorem Pos.nn {v : V → Fin d → ℝ} {M : V × Fac v → ℝ} (h : Pos v M) (i : V) (Z : Fac v) : 0 ≤ M (i, Z) := by
  by_cases q : i ∈ Z.1; exacts [(h.zero i Z q).ge, (h.pos i Z q).le]

/-- the span of the rows -/
def R {v : V → Fin d → ℝ} (M : V × Fac v → ℝ) : Submodule ℝ (Fac v → ℝ) := Submodule.span ℝ (Set.range fun i Z => M (i, Z))

/-- the row i -/
def xr {v : V → Fin d → ℝ} (M : V × Fac v → ℝ) (i : V) : R M := ⟨fun Z => M (i, Z), Submodule.subset_span ⟨i, rfl⟩⟩

/-- the coordinate Z on the rows -/
def fr {v : V → Fin d → ℝ} (M : V × Fac v → ℝ) (Z : Fac v) : Dual ℝ (R M) := (LinearMap.proj Z).comp (R M).subtype

theorem fr_xr {v : V → Fin d → ℝ} (M : V × Fac v → ℝ) (Z : Fac v) (i : V) : fr M Z (xr M i) = M (i, Z) := rfl

theorem xr_span {v : V → Fin d → ℝ} (M : V × Fac v → ℝ) : Submodule.span ℝ (Set.range (xr M)) = ⊤ := by
  apply Submodule.map_injective_of_injective (R M).injective_subtype
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]; rfl

theorem rank_R [Finite V] {v : V → Fin d → ℝ} (M : V × Fac v → ℝ) : (Matrix.of fun i Z => M (i, Z)).rank = finrank ℝ (R M) := by
  rw [Matrix.rank_eq_finrank_span_row]; rfl

theorem pat [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) {M : V × Fac v → ℝ} (h : Pos v M) (hr : finrank ℝ (R M) ≤ d + 1) :
    Pat (hom v) (fun Z : Fac v => Z.1) (xr M) (fr M) where
  zero Z i hi := h.zero i Z hi
  pos Z i hi := h.pos i Z hi
  face Z := (isFace_vf v Z.1).1 Z.2.1
  sep := fac_sep v
  empty := vf_empty v
  span := xr_span M
  dim := by rw [rk_univ hv]; exact hr

theorem pat_dim [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) {M : V × Fac v → ℝ} (h : Pos v M) (hr : finrank ℝ (R M) ≤ d + 1) : finrank ℝ (R M) = d + 1 := by
  have := (pat hv h hr).rank_eq (vf_univ _)
  rw [rk_univ hv] at this
  rw [← this]; unfold rk
  rw [Set.image_univ, xr_span, finrank_top]

theorem row_pos [Finite V] {v : V → Fin d → ℝ} {M : V × Fac v → ℝ} (h : Pos v M) (i : V) : 0 < ∑ Z, M (i, Z) := by
  obtain ⟨Z, -, hZ⟩ := fac_sep v ∅ (vf_empty v) i (Set.notMem_empty i)
  exact Finset.sum_pos' (fun Z _ => h.nn i Z) ⟨Z, Finset.mem_univ _, h.pos i Z hZ⟩

/-! ## 3. The incidence graph and the normal forms -/
/-- the graph of the places that are not 0: vertex i and facet Z are joined when i is not on Z -/
def graph (v : V → Fin d → ℝ) : SimpleGraph (V ⊕ Fac v) := SimpleGraph.fromRel fun a b => ∃ i Z, a = .inl i ∧ b = .inr Z ∧ i ∉ Z.1

theorem graph_adj {v : V → Fin d → ℝ} (i : V) (Z : Fac v) : (graph v).Adj (.inl i) (.inr Z) ↔ i ∉ Z.1 := by
  simp [graph, SimpleGraph.fromRel_adj]

theorem graph_cases {v : V → Fin d → ℝ} {a b : V ⊕ Fac v} (h : (graph v).Adj a b) :
    (∃ i Z, a = .inl i ∧ b = .inr Z ∧ i ∉ Z.1) ∨ ∃ i Z, b = .inl i ∧ a = .inr Z ∧ i ∉ Z.1 := by
  rw [graph, SimpleGraph.fromRel_adj] at h; exact h.2

/-- the set of the normal forms: the zero pattern, positive elsewhere, rank at most d + 1, and 1 on the forest T -/
def NF (v : V → Fin d → ℝ) [Finite V] (T : SimpleGraph (V ⊕ Fac v)) : Set (V × Fac v → ℝ) :=
  {M | Pos v M ∧ (Matrix.of fun i Z => M (i, Z)).rank ≤ d + 1 ∧ ∀ i Z, T.Adj (.inl i) (.inr Z) → M (i, Z) = 1}

theorem NF.dim [Finite V] {v : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Fac v)} {M : V × Fac v → ℝ} (h : M ∈ NF v T) : finrank ℝ (R M) ≤ d + 1 := by
  rw [← rank_R]; exact h.2.1

/-- THE NORMAL FORMS ARE A BASIC SET -/
theorem NF_basic [Finite V] (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v)) : Basic (NF v T) := by
  classical
  have := Fintype.ofFinite V
  have e : NF v T = {M | (M ∈ {M | ∀ p : V × Fac v, M ∈ {M : V × Fac v → ℝ | (p.1 ∈ p.2.1 → M p = 0) ∧ (p.1 ∉ p.2.1 → 0 < M p)}} ∧
      M ∈ {M | ∀ p : V × Fac v, M ∈ {M : V × Fac v → ℝ | T.Adj (.inl p.1) (.inr p.2) → M p = 1}}) ∧
      M ∈ {M | ∀ ab : (Fin (d + 1 + 1) → V) × (Fin (d + 1 + 1) → Fac v), M ∈ {M : V × Fac v → ℝ | ((Matrix.of fun i Z => M (i, Z)).submatrix ab.1 ab.2).det = 0}}} := by
    ext M
    simp only [NF, Set.mem_ofPred_eq, rank_le_iff, Prod.forall]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨fun i Z => ⟨h1.zero i Z, h1.pos i Z⟩, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨fun i Z => (h1 i Z).1, fun i Z => (h1 i Z).2⟩, h2, h3⟩⟩
  have triv : Basic (Set.univ : Set (V × Fac v → ℝ)) := ⟨∅, ∅, by ext; simp⟩
  rw [e]
  refine basic_and (basic_and (basic_all fun p => ?_) (basic_all fun p => ?_)) (basic_all fun ab => ?_)
  · by_cases q : p.1 ∈ p.2.1
    · convert basic_eq (X p : MvPolynomial (V × Fac v) ℚ) using 1
      ext M; simp [q]
    · convert basic_pos (X p : MvPolynomial (V × Fac v) ℚ) using 1
      ext M; simp [q]
  · by_cases q : T.Adj (.inl p.1) (.inr p.2)
    · convert basic_eq (X p - 1 : MvPolynomial (V × Fac v) ℚ) using 1
      ext M; simp [q, sub_eq_zero]
    · convert triv using 1
      ext M; simp [q]
  · convert basic_eq (Matrix.det (Matrix.of fun k l => (X (ab.1 k, ab.2 l) : MvPolynomial (V × Fac v) ℚ))) using 1
    ext M
    simp only [Set.mem_ofPred_eq]
    rw [AlgHom.map_det]
    have : (AlgHom.mapMatrix (aeval M : MvPolynomial (V × Fac v) ℚ →ₐ[ℚ] ℝ)) (Matrix.of fun k l => X (ab.1 k, ab.2 l)) = (Matrix.of fun i Z => M (i, Z)).submatrix ab.1 ab.2 := by
      ext k l; simp
    rw [this]

/-! ## 4. Slack matrices -/
/-- M is a slack matrix of w: the row i is a positive multiple of the values of affine forms a Z (one for each facet) at the vertex w i -/
def IsSlack {v : V → Fin d → ℝ} (w : V → Fin d → ℝ) (M : V × Fac v → ℝ) : Prop :=
  ∃ (k : V → ℝ) (a : Fac v → Dual ℝ (Eh d)), (∀ i, 0 < k i) ∧ ∀ i Z, M (i, Z) = k i * a Z (1, w i)

theorem slack_rank [Finite V] {v w : V → Fin d → ℝ} {M : V × Fac v → ℝ} (h : IsSlack w M) : finrank ℝ (R M) ≤ d + 1 := by
  obtain ⟨k, a, -, h⟩ := h
  have h1 : R M ≤ LinearMap.range (LinearMap.pi a) := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    refine ⟨k i • (1, w i), ?_⟩
    funext Z
    rw [LinearMap.pi_apply, map_smul]; exact (h i Z).symm)
  have h2 := Submodule.finrank_mono h1
  have h3 := LinearMap.finrank_range_le (LinearMap.pi a : Eh d →ₗ[ℝ] (Fac v → ℝ))
  rw [PT4Fin.finrank_Eh] at h3
  omega

/-- a projective image has the same slack matrices -/
theorem slack_proj {v w w' : V → Fin d → ℝ} {M : V × Fac v → ℝ} (h : IsSlack w M) (hw : IsProjIso w w' (Equiv.refl V)) : IsSlack w' M := by
  obtain ⟨k, a, hk, h⟩ := h
  obtain ⟨g, c, hg⟩ := hw
  refine ⟨fun i => k i * c i, fun Z => (a Z).comp g.symm.toLinearMap, fun i => mul_pos (hk i) (hg i).1, fun i Z => ?_⟩
  have h1 : ((1, w i) : Eh d) = c i • g.symm (1, w' i) := by rw [← map_smul, LinearEquiv.eq_symm_apply]; exact (hg i).2
  rw [h, h1, map_smul, smul_eq_mul, mul_assoc]; rfl

/-- one normal form for each realization -/
theorem slack_unique [Finite V] {v : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) (w : Real v)
    {M M' : V × Fac v → ℝ} (h : Pos v M) (h' : Pos v M') (s : IsSlack w.1 M) (s' : IsSlack w.1 M')
    (t : ∀ i Z, T.Adj (.inl i) (.inr Z) → M (i, Z) = 1) (t' : ∀ i Z, T.Adj (.inl i) (.inr Z) → M' (i, Z) = 1) : M = M' := by
  obtain ⟨k, a, hk, s⟩ := s
  obtain ⟨k', a', hk', s'⟩ := s'
  have hc : ∀ Z, ∃ c : ℝ, a' Z = c • a Z := fun Z => by
    have hZ : PT4Fin.IsFacet w.1 Z.1 := (fac_real w Z.1).2 Z.2
    obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem Z.1).1 Z.2.2.1
    refine PT4Fin.form_unique (Submodule.span ℝ (hom w.1 '' Z.1)) (rk_fac w.2.1 ⟨Z.1, hZ⟩) _ _ (fun q => ?_)
      (PT4Fin.zero_on_span _ _ _ fun i hi => ?_) (PT4Fin.zero_on_span _ _ _ fun i hi => ?_)
    · have := h.pos j Z hj
      rw [s, q] at this; simp at this
    · have := h.zero i Z hi
      rw [s] at this
      exact (mul_eq_zero.1 this).resolve_left (hk i).ne'
    · have := h'.zero i Z hi
      rw [s'] at this
      exact (mul_eq_zero.1 this).resolve_left (hk' i).ne'
  choose c hc using hc
  have s2 : ∀ i Z, M' (i, Z) = k' i * (c Z * a Z (1, w.1 i)) := fun i Z => by rw [s', hc]; rfl
  let q : V ⊕ Fac v → ℝ := Sum.elim (fun i => k' i / k i) fun Z => (c Z)⁻¹
  have e : ∀ i Z, T.Adj (.inl i) (.inr Z) → q (.inl i) = q (.inr Z) := fun i Z ht => by
    have h1 := t i Z ht
    have h2 := t' i Z ht
    rw [s] at h1
    rw [s2] at h2
    have c0 : c Z ≠ 0 := by rintro q; rw [q] at h2; simp at h2
    have a0 : a Z (1, w.1 i) ≠ 0 := by intro q; rw [q] at h1; simp at h1
    have k0 := (hk i).ne'
    show k' i / k i = (c Z)⁻¹
    rw [div_eq_iff k0, eq_comm, inv_mul_eq_iff_eq_mul₀ c0]
    apply mul_right_cancel₀ a0
    linarith
  have key := @forest_const _ _ _ _ hT q (fun x y hxy => by
    rcases graph_cases (hT.1 hxy) with ⟨i, Z, rfl, rfl, -⟩ | ⟨i, Z, rfl, rfl, -⟩
    · exact e i Z hxy
    · exact (e i Z hxy.symm).symm)
  funext ⟨i, Z⟩
  by_cases hi : i ∈ Z.1
  · rw [h.zero i Z hi, h'.zero i Z hi]
  · have h1 : k' i / k i = (c Z)⁻¹ := key ((graph_adj i Z).2 hi)
    have h2 := h'.pos i Z hi
    rw [s2] at h2
    have c0 : c Z ≠ 0 := by rintro q; rw [q] at h2; simp at h2
    rw [div_eq_iff (hk i).ne', eq_comm, inv_mul_eq_iff_eq_mul₀ c0] at h1
    rw [s, s2, h1]; ring

/-! ## 5. Slack matrices that are polynomials in the coordinates of the realization -/
/-- the coordinates of ℝ × ℝ^d in one list -/
def cd (d : ℕ) : Eh d →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun t := Fin.cons t.1 t.2
  map_add' x y := by funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_smul' c x := by funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem cd_inj (d : ℕ) : Function.Injective (cd d) := by
  intro x y h
  refine Prod.ext (congrFun h 0) (funext fun i => ?_)
  exact congrFun h i.succ

/-- the determinant is not 0 exactly for independent vectors -/
theorem det_li {u : Fin (d + 1) → Eh d} : (Matrix.of fun r => cd d (u r)).det ≠ 0 ↔ LinearIndependent ℝ u := by
  have h1 : LinearIndependent ℝ u ↔ LinearIndependent ℝ (Matrix.of fun r => cd d (u r)).row := by
    rw [← LinearMap.linearIndependent_iff (cd d) (LinearMap.ker_eq_bot.2 (cd_inj d))]; rfl
  rw [h1, Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem slack_poly [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) : ∃ s : V × Fac v → MvPolynomial (V × Fin d) ℚ, ∀ w : Real v,
    Pos v (fun p => aeval (coord w) (s p)) ∧ IsSlack w.1 fun p => aeval (coord w) (s p) := by
  classical
  have fl : ∀ Z : Fac v, ∃ (j : Fin d → V) (z : Fin d → Fac v), (∀ k, j k ∈ Z.1) ∧ (∀ k l, l < k → j l ∈ (z k).1) ∧ ∀ k, j k ∉ (z k).1 := fun Z => by
    have : ∀ n, rk (hom v) Z.1 = n → ∃ (j : Fin n → V) (z : Fin n → Fac v), (∀ k, j k ∈ Z.1) ∧ (∀ k l, l < k → j l ∈ (z k).1) ∧ ∀ k, j k ∉ (z k).1 := by
      rintro _ rfl; exact flag (fac_sep v) (vf_empty v) ((isFace_vf v _).1 Z.2.1)
    exact this d (rk_fac hv Z)
  choose j z j1 j2 j3 using fl
  have out : ∀ Z : Fac v, ∃ o, o ∉ Z.1 := fun Z => (Set.ne_univ_iff_exists_notMem Z.1).1 Z.2.2.1
  choose o ho using out
  let row : V → Fin (d + 1) → MvPolynomial (V × Fin d) ℚ := fun i => Fin.cons 1 fun k => X (i, k)
  let nm : Fac v → V → Fin (d + 1) → V := fun Z i => Fin.snoc (j Z) i
  let zm : Fac v → Fin (d + 1) → Fac v := fun Z => Fin.snoc (z Z) Z
  let P : Fac v → V → MvPolynomial (V × Fin d) ℚ := fun Z i => (Matrix.of fun r => row (nm Z i r)).det
  refine ⟨fun p => P p.2 p.1 * P p.2 (o p.2), fun w => ?_⟩
  -- the determinants at w
  let D : Fac v → V → ℝ := fun Z i => (Matrix.of fun r => cd d (hom w.1 (nm Z i r))).det
  have hD : ∀ Z i, aeval (coord w) (P Z i) = D Z i := fun Z i => by
    show aeval (coord w) (Matrix.det _) = _
    rw [AlgHom.map_det]
    congr 1
    ext r c
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    refine Fin.cases ?_ (fun c => ?_) c
    · simp [row, cd, hom]
    · simp [row, cd, hom, coord]
  let L : Fac v → Dual ℝ (Eh d) := fun Z => ((Matrix.detRowAlternating (R := ℝ) (n := Fin (d + 1))).toMultilinearMap.toLinearMap (fun r => cd d (hom w.1 (nm Z (o Z) r))) (Fin.last d)).comp (cd d)
  have hL : ∀ Z i, L Z (1, w.1 i) = D Z i := fun Z i => by
    show Matrix.det (Function.update (fun r => cd d (hom w.1 (nm Z (o Z) r))) (Fin.last d) (cd d (1, w.1 i))) = Matrix.det _
    congr 1
    funext r
    show Function.update (fun r => cd d (hom w.1 (nm Z (o Z) r))) (Fin.last d) (cd d (1, w.1 i)) r = cd d (hom w.1 (nm Z i r))
    refine Fin.lastCases ?_ (fun r => ?_) r
    · simp [nm, hom]
    · rw [Function.update_of_ne (Fin.castSucc_lt_last r).ne]; simp [nm]
  have fw : ∀ Z : Fac v, ∃ f : Dual ℝ (Eh d), (∀ i ∈ Z.1, f (1, w.1 i) = 0) ∧ ∀ i, i ∉ Z.1 → 0 < f (1, w.1 i) := fun Z =>
    (isFace_vf w.1 Z.1).1 ((real_face w Z.1).2 Z.2.1)
  choose f f0 f1 using fw
  have rZ : ∀ Z : Fac v, rk (hom w.1) Z.1 = d := fun Z => rk_fac w.2.1 ⟨Z.1, (fac_real w Z.1).2 Z.2⟩
  have D0 : ∀ Z i, i ∈ Z.1 → D Z i = 0 := fun Z i hi => by
    by_contra q
    have h1 := finrank_span_eq_card (det_li.1 q)
    have h2 : Submodule.span ℝ (Set.range fun r => hom w.1 (nm Z i r)) ≤ Submodule.span ℝ (hom w.1 '' Z.1) := Submodule.span_mono (by
      rintro _ ⟨r, rfl⟩
      refine ⟨nm Z i r, ?_, rfl⟩
      refine Fin.lastCases ?_ (fun r => ?_) r
      · simpa [nm] using hi
      · simpa [nm] using j1 Z r)
    have h3 := Submodule.finrank_mono h2
    have h4 := rZ Z
    unfold rk at h4
    rw [Fintype.card_fin] at h1
    omega
  have D1 : ∀ Z i, i ∉ Z.1 → D Z i ≠ 0 := fun Z i hi => det_li.2 (tri (PT4Fin.finrank_Eh d) (fun r => hom w.1 (nm Z i r)) (fun k => f (zm Z k)) (fun k l hl => by
      have hl' : l ≠ Fin.last d := fun q => by rw [q] at hl; exact absurd (Fin.le_last k) (not_le.2 hl)
      obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 hl'
      revert hl
      refine Fin.lastCases ?_ (fun k => ?_) k
      · intro _
        have := f0 Z _ (j1 Z l)
        simpa [nm, zm, hom] using this
      · intro hl
        have := f0 _ _ (j2 Z k l (by simpa using hl))
        simpa [nm, zm, hom] using this) (fun k => by
      refine Fin.lastCases ?_ (fun k => ?_) k
      · have := (f1 Z i hi).ne'
        simpa [nm, zm, hom] using this
      · have := (f1 _ _ (j3 Z k)).ne'
        simpa [nm, zm, hom] using this)).1
  have hc : ∀ Z, ∃ c : ℝ, L Z = c • f Z := fun Z => by
    refine PT4Fin.form_unique (Submodule.span ℝ (hom w.1 '' Z.1)) (rZ Z) _ _ (fun q => ?_)
      (PT4Fin.zero_on_span _ _ _ fun i hi => f0 Z i hi) (PT4Fin.zero_on_span _ _ _ fun i hi => by rw [hL]; exact D0 Z i hi)
    have := f1 Z _ (ho Z)
    rw [q] at this; simp at this
  have val : ∀ i (Z : Fac v), aeval (coord w) (P Z i * P Z (o Z)) = D Z i * D Z (o Z) := fun i Z => by rw [map_mul, hD, hD]
  refine ⟨⟨fun i Z hi => ?_, fun i Z hi => ?_⟩, fun _ => 1, fun Z => D Z (o Z) • L Z, fun _ => one_pos, fun i Z => ?_⟩
  · show aeval (coord w) (P Z i * P Z (o Z)) = 0
    rw [val, D0 Z i hi, zero_mul]
  · show 0 < aeval (coord w) (P Z i * P Z (o Z))
    obtain ⟨c, hc⟩ := hc Z
    have e : ∀ i, D Z i = c * f Z (1, w.1 i) := fun i => by rw [← hL, hc]; rfl
    have c0 : c ≠ 0 := fun q => D1 Z i hi (by rw [e, q, zero_mul])
    rw [val, e, e]
    have := mul_pos (mul_pos (f1 Z i hi) (f1 Z _ (ho Z))) (mul_self_pos.2 c0)
    nlinarith [this]
  · show aeval (coord w) (P Z i * P Z (o Z)) = 1 * (D Z (o Z) * L Z (1, w.1 i))
    rw [val, hL]; ring

/-! ## 6. The normal form of a slack matrix -/
open Classical in
/-- the entry, with 1 at the incidences -/
noncomputable def mt {v : V → Fin d → ℝ} (M : V × Fac v → ℝ) (p : V × Fac v) : ℝ := if p.1 ∈ p.2.1 then 1 else M p

/-- the monomial with the exponents e in the entries that are not 0 -/
noncomputable def mon [Finite V] {v : V → Fin d → ℝ} (M : V × Fac v → ℝ) (e : V × Fac v → ℤ) : ℝ :=
  have := Fintype.ofFinite V
  ∏ p, mt M p ^ e p

variable [Finite V]

theorem mt_pos {v : V → Fin d → ℝ} {M : V × Fac v → ℝ} (h : Pos v M) (p : V × Fac v) : 0 < mt M p := by
  unfold mt; split_ifs with q
  · exact one_pos
  · exact h.pos p.1 p.2 q

theorem mon_pos {v : V → Fin d → ℝ} {M : V × Fac v → ℝ} (h : Pos v M) (e : V × Fac v → ℤ) : 0 < mon M e :=
  Finset.prod_pos fun p _ => zpow_pos (mt_pos h p) _

theorem mon_add {v : V → Fin d → ℝ} {M : V × Fac v → ℝ} (h : Pos v M) (e e' : V × Fac v → ℤ) : mon M (e + e') = mon M e * mon M e' := by
  unfold mon
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => zpow_add₀ (mt_pos h p).ne' _ _

theorem mon_zero {v : V → Fin d → ℝ} (M : V × Fac v → ℝ) : mon M 0 = 1 := by
  unfold mon; exact Finset.prod_eq_one fun p _ => by simp

open Classical in
/-- the exponent 1 at the place p -/
noncomputable def ex1 {v : V → Fin d → ℝ} (p : V × Fac v) : V × Fac v → ℤ := fun q => if q = p then 1 else 0

theorem mon_single {v : V → Fin d → ℝ} (M : V × Fac v → ℝ) (p : V × Fac v) : mon M (ex1 p) = mt M p := by
  letI := Fintype.ofFinite V
  unfold mon
  rw [Finset.prod_eq_single p]
  · simp [ex1]
  · intro q _ hq; simp [ex1, hq]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- the matrix scaled by the monomials q -/
noncomputable def nrm {v : V → Fin d → ℝ} (q : V ⊕ Fac v → (V × Fac v → ℤ)) (M : V × Fac v → ℝ) : V × Fac v → ℝ :=
  fun p => mon M (q (.inl p.1)) * M p * mon M (-q (.inr p.2))

/-- the exponents that belong to a forest -/
def Expo {v : V → Fin d → ℝ} (T : SimpleGraph (V ⊕ Fac v)) (q : V ⊕ Fac v → (V × Fac v → ℤ)) : Prop :=
  ∀ i Z, T.Adj (.inl i) (.inr Z) → q (.inr Z) = q (.inl i) + ex1 (i, Z)

theorem exists_expo {v : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Fac v)} (hT : T.IsAcyclic) : ∃ q, Expo T q := by
  classical
  let c : V ⊕ Fac v → V ⊕ Fac v → (V × Fac v → ℤ) := fun a b => match a, b with
    | .inl i, .inr Z => ex1 (i, Z)
    | .inr Z, .inl i => - ex1 (i, Z)
    | _, _ => 0
  obtain ⟨q, hq⟩ := potential c (fun a b => by rcases a with a | a <;> rcases b with b | b <;> simp [c]) _ T rfl hT
  refine ⟨q, fun i Z h => ?_⟩
  have := hq _ _ h
  exact this

theorem nrm_pos {v : V → Fin d → ℝ} {M : V × Fac v → ℝ} (h : Pos v M) (q : V ⊕ Fac v → (V × Fac v → ℤ)) : Pos v (nrm q M) where
  zero i Z hi := by unfold nrm; rw [h.zero i Z hi]; simp
  pos i Z hi := mul_pos (mul_pos (mon_pos h _) (h.pos i Z hi)) (mon_pos h _)

theorem nrm_one {v : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Fac v)} (hT : T ≤ graph v) {q : V ⊕ Fac v → (V × Fac v → ℤ)} (hq : Expo T q) {M : V × Fac v → ℝ}
    (h : Pos v M) (i : V) (Z : Fac v) (ht : T.Adj (.inl i) (.inr Z)) : nrm q M (i, Z) = 1 := by
  classical
  have hi : i ∉ Z.1 := (graph_adj i Z).1 (hT ht)
  have e : M (i, Z) = mon M (ex1 (i, Z)) := by rw [mon_single]; unfold mt; rw [ite_eq_right hi]
  unfold nrm
  show mon M (q (.inl i)) * M (i, Z) * mon M (-q (.inr Z)) = 1
  rw [e, ← mon_add h, ← mon_add h, ← mon_zero M]
  congr 1
  have := hq i Z ht
  rw [this]; abel

theorem nrm_slack {v w : V → Fin d → ℝ} {M : V × Fac v → ℝ} (h : Pos v M) (s : IsSlack w M) (q : V ⊕ Fac v → (V × Fac v → ℤ)) : IsSlack w (nrm q M) := by
  obtain ⟨k, a, hk, s⟩ := s
  refine ⟨fun i => mon M (q (.inl i)) * k i, fun Z => mon M (-q (.inr Z)) • a Z, fun i => mul_pos (mon_pos h _) (hk i), fun i Z => ?_⟩
  show mon M (q (.inl i)) * M (i, Z) * mon M (-q (.inr Z)) = _
  rw [s, LinearMap.smul_apply, smul_eq_mul]; ring

theorem nrm_mem {v : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Fac v)} (hT : T ≤ graph v) {q : V ⊕ Fac v → (V × Fac v → ℤ)} (hq : Expo T q) {w : V → Fin d → ℝ}
    {M : V × Fac v → ℝ} (h : Pos v M) (s : IsSlack w M) : nrm q M ∈ NF v T :=
  ⟨nrm_pos h q, by rw [rank_R]; exact slack_rank (nrm_slack h s q), nrm_one hT hq h⟩

/-- the normal form is regular in each parameter in which the matrix is polynomial -/
theorem nrm_reg {X' ν : Type} {co : X' → ν → ℝ} {v : V → Fin d → ℝ} (s : V × Fac v → MvPolynomial ν ℚ) (h : ∀ x, Pos v fun p => aeval (co x) (s p))
    (q : V ⊕ Fac v → (V × Fac v → ℤ)) (p : V × Fac v) : Reg co fun x => nrm q (fun p => aeval (co x) (s p)) p := by
  classical
  have h1 : ∀ p, Reg co fun x => mt (fun p => aeval (co x) (s p)) p := fun p => by
    by_cases hp : p.1 ∈ p.2.1
    · simpa [mt, hp] using reg_poly (co := co) 1
    · simpa [mt, hp] using reg_poly (co := co) (s p)
  have h2 : ∀ e, Reg co fun x => mon (fun p => aeval (co x) (s p)) e := fun e =>
    reg_prod _ _ fun p => reg_zpow (h1 p) (fun x => (mt_pos (h x) p).ne') _
  exact reg_mul (reg_mul (h2 _) (reg_poly (s p))) (h2 _)

end

end PT4.GConv
