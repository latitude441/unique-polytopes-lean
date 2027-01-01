/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restrict.Slack

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

HAND PROOF (d = dimension, V = vertices, facets = maximal proper faces, 0/+ pattern: the entry (i,Z) is 0 if the vertex i is on the facet Z, and > 0 if not).
(1) [Core: rel_face, between, cover, diamond] Let p i = (1, v i). A set is a face iff it is the zero set of a linear form that is >= 0 on all p i. Rank of a face = dimension of the span of its p i. If G < K are faces and rank K >= rank G + 2, take a form h that is 0 on G and at one vertex j of K outside G, and < 0 somewhere on K; add the right multiple of h to a form with zero set G: a face strictly between G and K. So there is a face H with G < H <= K and rank H = rank G + 1. If G <= G' < K, subtract from a form with zero set G the right multiple of a form with zero set G': a face H with rank H = rank G + 1, H <= K, and H and G' have only G in common. Taking K = V: each face is an intersection of facets.
(2) [Core: Pat.climb, Pat.rank_eq] Let M be a matrix with the pattern and rank <= d+1, x i its rows, phi_Z the coordinate Z. Along a chain of faces with rank steps 1 the span of the x i grows in each step (a facet that contains the smaller face and not the larger one gives a coordinate). The whole chain has d+1 steps. So for EVERY face G the span of the x i, i in G, has dimension rank G.
(3) [Core: Pat.cone] Let G be a face and f a form on the row space, f = 0 on the x i, i in G, and f(x j) >= 0 for all j in faces H > G of rank G + 1. Then f = sum c_Z phi_Z with c_Z >= 0. Induction from G = V down. Take a facet Z that contains G, and t = the least f(x j)/phi_Z(x j) over the j outside Z in faces H as above; let j0 be a minimum, in H0. f' = f - t phi_Z is 0 on H0 by (2), and it satisfies the assumption at H0: let K > H0 have rank H0 + 1, j in K outside H0. By (1) there is H > G of rank G + 1 in K that meets H0 in G only; let k in H outside G. By (2) x j = a x k + u with u in the span of H0; a facet Y that contains H0 and not j does not contain k; phi_Y gives a > 0. So f'(x j) = a f'(x k) >= 0.
(4) [Core: Pat.faces] With G empty in (3): the zero set of a form that is >= 0 on all x i is an intersection of facets of v. So the x i have the same faces as v.
(5) [Lin: flag, tri; Main: exists_chart, chart_face] Let K be a face of rank r + 1. A flag of faces of K gives vertices j_0, .., j_r in K and facets Z_0, .., Z_r with j_l on Z_k for l < k, j_k not on Z_k. So for every M as in (2) the forms sum_Z phi_Z, phi_(Z_1), .., phi_(Z_r) have a triangular table on x(j_0), .., x(j_r) and are coordinates on the span of K. sum_Z phi_Z is > 0 at each x i. So i -> (M(i,Z_k) / sum_Z M(i,Z))_(k = 1..r) is a polytope of dimension r whose faces are those of v inside K. For K = V it is a realization w(M) of v, and M is a slack matrix of w(M); if M is over L then w(M) is over L.
(6) [Main: proj_of_slack] If M is a slack matrix of w (M(i,Z) = k_i a_Z(1, w i), k_i > 0) then y -> (a_Z(y))_Z is an isomorphism of R x R^d onto the row space, by (2) and dimensions; so w and w(M) are equivalent.
(7) [Slack: slack_poly] For each facet Z take a flag of Z: vertices j_1..j_d of Z that are independent in EVERY realization, and a vertex o outside Z. S(i,Z) = det(j_1..j_d,i) det(j_1..j_d,o) is a polynomial in the coordinates of w, 0 for i in Z and > 0 outside: a slack matrix of w.
(8) [Lin: potential, forest_const; Slack: slack_unique, exists_expo, nrm] Let T be a spanning forest of the graph on vertices and facets with an edge for each entry that is not 0. There are monomials in the entries (exponents in Z, found along T) such that scaling the rows and columns by them gives 1 on T. Two slack matrices of w differ by factors of rows and columns; if both are 1 on T then the product of the two factors is 1 along T, so at all places of the graph: they are equal. No assumption that the graph is connected.
(9) [Main: classes, G2_all] By (5) to (8): class of w -> normal form of S(w) and M -> class of w(M) are inverse to each other. The first is regular in w, the second in M. The marked faces are given by (5) with K = the face.

The normal form of a marked polygon face as a quotient of polynomials over ℚ in the entries of the slack matrix, with positive denominators in every realization.

b0, b1, b2, b3 are four consecutive vertices of the polygon. For each of the three edges b0b1, b1b2, b2b3 there is a facet Z1, Z2, Z3 of the polytope that meets the polygon in this edge only (a facet that contains the edge and not a third vertex; ranks). For a vertex i of the polygon put A(i) = M(i,Z1) M(b3,Z2) M(b0,Z3), B(i) = M(i,Z2) M(b3,Z1) M(b0,Z3), C(i) = M(i,Z3) M(b0,Z2) M(b3,Z1). They are >= 0, the sum is > 0 (a vertex that is not on the edge b0b1 has A > 0; B(b0) > 0; C(b1) > 0). As forms on the plane of the polygon the three are independent (triangular table at b1, b2, b0). So i -> (A, C)/(A+B+C) is a projective image of the polygon, with b0 -> (0,1/2) since B(b0) = C(b0), b1 -> (0,1), b2 -> (1,0), b3 -> (1/2,0) since A(b3) = B(b3). A projective map of the plane that fixes these four points is the identity. Factors of the rows and columns of M cancel.

Notes on the statements. T is any spanning forest: a subgraph without cycles in which the same pairs are joined by a path; `exists_forest` gives one. "Over L": SOME realization of the class has coordinates in L, exactly if ALL entries of the matrix are in L, for every subfield L of the real numbers. All statements are for EVERY realization; none is local. Dimension d is any natural number (d = 0 included). The marked faces can meet and can have any dimension; v itself is allowed as a marked face. Reflections are allowed. NOT SAID: that the numbers of equations are small; anything on the classes with the names forgotten; that the basic set is smooth. No cited theorem, no table, no computer search. `FaceAs F v e`: the vertices e i are those of a 2-face of v with the shape F. "Consecutive": the pairs b0b1, b1b2, b2b3 are edges of F, the four names are different (so the polygon has at least 4 vertices). `Std b N`: N is a convex polygon with these four vertices at the four fixed rational points. M is ANY slack matrix of w with the pattern, so in particular the normal form in `NF v T`. Another normal form with four rational points in general position differs by one fixed projective map over ℚ; this is not stated in Lean. No cited theorem, no table.

=== STATEMENTS
* G2_all : Words. A d-polytope is given by the finite list of its vertices: points v_i of R^d in convex position (each point is a vertex, no point twice) that span R^d affinely; the vertices have names i in V. A face is the set of the vertices where an affine form that is >= 0 on all of them is 0; a facet is a maximal face that is not the whole polytope. A realization of v is a d-polytope w with the same names and the same faces. Two realizations are in one class if a projective map that is defined on the first (positive factors) carries each vertex to the vertex with the same name; reflections are allowed. M(v) is the set of the classes with the quotient topology. A class is over a subfield L of R if SOME member has all coordinates in L. A basic set over Q is the set of the real points at which finitely many polynomials over Q are 0 and finitely many are > 0; it can be empty. Regular over Q: one quotient of two polynomials over Q whose denominator has no zero on the set. Words (matrices). v is a d-polytope; the rows are the vertices i, the columns the facets Z. The pattern (`Pos`): M(i,Z) = 0 if i is on Z, M(i,Z) > 0 if not. The graph of v has the vertices and the facets as nodes and an edge i-Z if i is not on Z. A spanning forest T of a graph is a subgraph without cycles in which the same pairs of nodes are joined by a path (the graph can have several components). M is a slack matrix of w (`IsSlack`): M(i,Z) = k_i a_Z(1,w_i) with factors k_i > 0 and linear forms a_Z on R x R^d. `NF v T` is the set of the matrices with the pattern, of rank at most d+1, with 1 at the edges of T. (1) `classes_are_matrices`: let v be a d-polytope, for any d, and T a spanning forest of its graph. Then there is a bijection Theta of M(v) with `NF v T` such that: the class of w goes to the matrix M if and only if M is a slack matrix of w; a class is over L if and only if all entries of its matrix are in L (each subfield L of R); Theta is a homeomorphism; Theta([w]) is regular over Q in the coordinates of w, and there is one choice of a realization W(y) in each class, y in `NF v T`, whose coordinates are regular over Q in y. `mem_NF` has the definition of `NF v T` in words. (2) `G2_all`: let v be a d-polytope with finitely many marked faces of any dimensions r_j, which may meet; the face j has the shape of an r_j-polytope F_j. Then there are a non-empty basic set S over Q in a finite-dimensional space, for each j a family G_j(y), y in S, of r_j-polytopes with one face lattice, whose coordinates are regular over Q on S, and a bijection Theta of M(v) with S such that: a class is over L if and only if its point is over L; in EVERY realization in the class c the marked face j is projectively G_j(Theta(c)); Theta is a homeomorphism; Theta([w]) is regular over Q in the coordinates of w, and there is one choice of a realization W(y) in each class, y in S, whose coordinates are regular over Q in y. (3) `polygon_normal_form`: let v be a d-polytope with a marked 2-face e of the shape F, and b_0, b_1, b_2, b_3 four different vertices of the polygon such that b_0 b_1, b_1 b_2, b_2 b_3 are edges. Then there are polynomials P_i (two for each i) and Q_i over Q in the matrix entries such that for EVERY realization w of v and each slack matrix M of w with the pattern: Q_i(M) > 0 for all i; the points N_i = P_i(M)/Q_i(M) are a convex polygon with N(b_0) = (0,1/2), N(b_1) = (0,1), N(b_2) = (1,0), N(b_3) = (1/2,0) (`Std`); the marked face of w is projectively N; and N is the only polygon with these two properties. (4) `same_shape_iff`: let the face e of w be projectively N and the face e of w' be projectively N', with N and N' in the position `Std` for the same b. Then the two faces are projectively one polygon if and only if N = N'.
* chart_face : The face K in the chart: a polytope of dimension r with the faces of v inside K
* whole : a chart of the whole polytope
* real_of : THE REALIZATION of a matrix of the pattern: a polytope with the faces of v, and the matrix is one of its slack matrices
* proj_of_slack : Realizations with one slack matrix are projectively equivalent
* classes : THE CLASSIFICATION BY NORMAL FORMS. For each d-polytope v and each spanning forest T of the graph of the places that are not 0 there is a bijection Θ of the classes with names and the set `NF v T`, such that for each realization w: Θ(class of w) is the only matrix of `NF v T` that is a slack matrix of w; it is a homeomorphism, regular in both directions, and the inverse map is M ↦ class of `ch z M`.
* rk_marked : The rank of a marked face
* shape_as : The shape of the face in the chart, in the realization of M
* proj_poly : a projective image of a polytope is a polytope
-/

/-! # Restrict

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module MvPolynomial

namespace PT4.GConv

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G (Reg Basic Real coord Cls cl Over FaceAs Restr Carries Homeo Biregular SameType RegFam Input G2Gen)

open PT4Fin (Eh hom)

variable {V : Type} [Finite V] {d r : ℕ} {v : V → Fin d → ℝ}

/-! ## 1. Charts: the realization of a matrix, and the shape of a face -/
/-- the point number i: the entries in the columns z k, divided by the sum of the row -/
noncomputable def ch (z : Fin r → Fac v) (M : V × Fac v → ℝ) (i : V) : Fin r → ℝ := fun k => M (i, z k) / ∑ Z, M (i, Z)

/-- the linear map behind `ch` -/
noncomputable def ps (z : Fin r → Fac v) (M : V × Fac v → ℝ) : R M →ₗ[ℝ] Eh r := (∑ Z, fr M Z).prod (LinearMap.pi fun k => fr M (z k))

theorem ps_xr (z : Fin r → Fac v) {M : V × Fac v → ℝ} (h : Pos v M) (i : V) : ps z M (xr M i) = (∑ Z, M (i, Z)) • ((1, ch z M i) : Eh r) := by
  have h0 := (row_pos h i).ne'
  refine Prod.ext ?_ (funext fun k => ?_)
  · show (∑ Z, fr M Z) (xr M i) = (∑ Z, M (i, Z)) * 1
    rw [LinearMap.sum_apply, mul_one]; rfl
  · show M (i, z k) = (∑ Z, M (i, Z)) * (M (i, z k) / ∑ Z, M (i, Z))
    field_simp

/-- the columns z are a chart of the face K in every matrix of the pattern -/
def IsChart (v : V → Fin d → ℝ) (K : Set V) (z : Fin r → Fac v) : Prop :=
  ∀ M, Pos v M → finrank ℝ (R M) ≤ d + 1 → ∀ y ∈ Submodule.span ℝ (xr M '' K), ps z M y = 0 → y = 0

theorem exists_chart (hv : IsPolytope v) {K : Set V} (hK : IsFace v K) (hr : rk (hom v) K = r + 1) : ∃ z : Fin r → Fac v, IsChart v K z := by
  have hK' := (isFace_vf v K).1 hK
  have fl : ∀ n, rk (hom v) K = n → ∃ (j : Fin n → V) (z : Fin n → Fac v), (∀ k, j k ∈ K) ∧ (∀ k l, l < k → j l ∈ (z k).1) ∧ ∀ k, j k ∉ (z k).1 := by
    rintro _ rfl; exact flag (fac_sep v) (vf_empty v) hK'
  obtain ⟨j, z, j1, j2, j3⟩ := fl _ hr
  refine ⟨fun k => z k.succ, fun M hM hd y hy h0 => ?_⟩
  let U := Submodule.span ℝ (xr M '' K)
  have hU : finrank ℝ U = r + 1 := by rw [← hr]; exact (pat hv hM hd).rank_eq hK'
  let u : Fin (r + 1) → U := fun l => ⟨xr M (j l), Submodule.subset_span ⟨j l, j1 l, rfl⟩⟩
  let g0 : Fin (r + 1) → Dual ℝ (R M) := Fin.cons (∑ Z, fr M Z) fun k => fr M (z k.succ)
  have hs : ∀ i, (∑ Z, fr M Z) (xr M i) = ∑ Z, M (i, Z) := fun i => by rw [LinearMap.sum_apply]; rfl
  have t := (tri hU u (fun k => (g0 k).comp U.subtype) (fun k l => by
    refine Fin.cases ?_ (fun k => ?_) k
    · intro hl; exact absurd hl (Fin.not_lt_zero l)
    · intro hl; exact hM.zero _ _ (j2 _ _ hl)) (fun k => by
    refine Fin.cases ?_ (fun k => ?_) k
    · show (∑ Z, fr M Z) (xr M (j 0)) ≠ 0
      rw [hs]; exact (row_pos hM _).ne'
    · exact (hM.pos _ _ (j3 _)).ne')).2.2 ⟨y, hy⟩ (fun k => by
    refine Fin.cases ?_ (fun k => ?_) k
    · exact congrArg Prod.fst h0
    · exact congrFun (congrArg Prod.snd h0) k)
  exact congrArg Subtype.val t

/-- the face K in the chart: a polytope of dimension r with the faces of v inside K -/
theorem chart_face (hv : IsPolytope v) {I : Type} {e : I → V} (he : Function.Injective e) (hK : IsFace v (Set.range e)) (hr : rk (hom v) (Set.range e) = r + 1)
    {z : Fin r → Fac v} (hz : IsChart v (Set.range e) z) {M : V × Fac v → ℝ} (hM : Pos v M) (hd : finrank ℝ (R M) ≤ d + 1) :
    IsPolytope (fun i => ch z M (e i)) ∧ (∀ Z, IsFace (fun i => ch z M (e i)) Z ↔ IsFace v (e '' Z)) ∧
      ∃ ψ : Eh r →ₗ[ℝ] R M, Function.Injective ψ ∧ ∀ i, ψ (1, ch z M (e i)) = (∑ Z, M (e i, Z))⁻¹ • xr M (e i) := by
  have hI : Finite I := Finite.of_injective e he
  have := Fintype.ofFinite I
  have hK' := (isFace_vf v _).1 hK
  have P := pat hv hM hd
  let U := Submodule.span ℝ (xr M '' Set.range e)
  have hU : finrank ℝ U = finrank ℝ (Eh r) := by rw [PT4Fin.finrank_Eh, ← hr]; exact P.rank_eq hK'
  let f : U →ₗ[ℝ] Eh r := (ps z M).comp U.subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    exact fun y hy => Subtype.ext (hz M hM hd y.1 y.2 hy)
  have hf' : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hf, hU]
  let E : U ≃ₗ[ℝ] Eh r := LinearEquiv.ofBijective f ⟨hf, hf'⟩
  let u : I → U := fun i => ⟨xr M (e i), Submodule.subset_span ⟨e i, ⟨i, rfl⟩, rfl⟩⟩
  have l0 : ∀ i, 0 < ∑ Z, M (e i, Z) := fun i => row_pos hM _
  have Eu : ∀ i, E (u i) = (∑ Z, M (e i, Z)) • ((1, ch z M (e i)) : Eh r) := fun i => ps_xr z hM (e i)
  have Es : ∀ i, E.symm (1, ch z M (e i)) = (∑ Z, M (e i, Z))⁻¹ • u i := fun i => by
    rw [LinearEquiv.symm_apply_eq, map_smul, Eu, smul_smul, inv_mul_cancel₀ (l0 i).ne', one_smul]
  have su : Submodule.span ℝ (Set.range u) = ⊤ := by
    apply Submodule.map_injective_of_injective U.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    show _ = Submodule.span ℝ (xr M '' Set.range e)
    rw [← Set.range_comp]; rfl
  have sp : Submodule.span ℝ (Set.range fun i => ((1, ch z M (e i)) : Eh r)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have h1 : E.symm y ∈ Submodule.span ℝ (Set.range u) := by rw [su]; trivial
    have h2 : Submodule.span ℝ (Set.range u) ≤ (Submodule.span ℝ (Set.range fun i => ((1, ch z M (e i)) : Eh r))).comap E.toLinearMap :=
      Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        show E (u i) ∈ Submodule.span ℝ (Set.range fun i => ((1, ch z M (e i)) : Eh r))
        rw [Eu]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have h3 := h2 h1
    rw [Submodule.mem_comap] at h3
    simpa using h3
  have F : ∀ Z, IsFace (fun i => ch z M (e i)) Z ↔ IsFace v (e '' Z) := fun Z => by
    rw [isFace_vf, isFace_vf v, ← P.faces]
    constructor
    · rintro ⟨g, g0, g1⟩
      let g' : Dual ℝ (R M) := g.comp (ps z M)
      have v' : ∀ i, g' (xr M (e i)) = (∑ Z, M (e i, Z)) * g (1, ch z M (e i)) := fun i => by
        show g (ps z M (xr M (e i))) = _
        rw [ps_xr z hM, map_smul, smul_eq_mul]
      have n : ∀ i, 0 ≤ g (1, ch z M (e i)) := fun i => by by_cases h : i ∈ Z; exacts [(g0 i h).ge, (g1 i h).le]
      have := rel_face ((P.faces _).2 hK') g' (by rintro _ ⟨i, rfl⟩; rw [v']; exact mul_nonneg (l0 i).le (n i))
      convert this using 1
      ext i
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, by rw [v']; exact mul_eq_zero_of_right _ (g0 i hi)⟩
      · rintro ⟨⟨i, rfl⟩, h⟩
        rw [v'] at h
        refine ⟨i, ?_, rfl⟩
        by_contra q
        exact (mul_pos (l0 i) (g1 i q)).ne' h
    · rintro ⟨g, g0, g1⟩
      have v' : ∀ i, (g.comp (U.subtype.comp E.symm.toLinearMap)) (hom (fun i => ch z M (e i)) i) = (∑ Z, M (e i, Z))⁻¹ * g (xr M (e i)) := fun i => by
        show g (E.symm (1, ch z M (e i)) : U) = _
        rw [Es, Submodule.coe_smul, map_smul, smul_eq_mul]
      refine ⟨g.comp (U.subtype.comp E.symm.toLinearMap), fun i hi => ?_, fun i hi => ?_⟩
      · rw [v', g0 _ ⟨i, hi, rfl⟩, mul_zero]
      · rw [v']; exact mul_pos (inv_pos.2 (l0 i)) (g1 _ (by rintro ⟨j, hj, h⟩; rw [he h] at hj; exact hi hj))
  refine ⟨⟨PT4Fin.affine_of_span _ sp, PT4Fin.convexIndependent_of_faces _ fun i => (F _).2 ?_⟩, F, U.subtype.comp E.symm.toLinearMap,
    U.injective_subtype.comp E.symm.injective, fun i => ?_⟩
  · rw [Set.image_singleton]
    have := Fintype.ofFinite V
    exact PT4Fin.face_vertex v hv.2 _
  · show ((E.symm (1, ch z M (e i)) : U) : R M) = _
    rw [Es]; rfl

/-! ## 2. The realization of a normal form -/
/-- a chart of the whole polytope -/
theorem whole (hv : IsPolytope v) : ∃ z : Fin d → Fac v, IsChart v Set.univ z := exists_chart hv ((isFace_vf v _).2 (vf_univ _)) (rk_univ hv)

/-- THE REALIZATION of a matrix of the pattern: a polytope with the faces of v, and the matrix is one of its slack matrices -/
theorem real_of (hv : IsPolytope v) {z : Fin d → Fac v} (hz : IsChart v Set.univ z) {M : V × Fac v → ℝ} (hM : Pos v M) (hd : finrank ℝ (R M) ≤ d + 1) :
    IsPolytope (ch z M) ∧ IsCombIso v (ch z M) (Equiv.refl V) ∧ IsSlack (ch z M) M := by
  have hu : Set.range (id : V → V) = Set.univ := Set.range_id
  obtain ⟨h1, h2, ψ, h3, h4⟩ := chart_face (r := d) hv (e := (id : V → V)) Function.injective_id (by rw [hu]; exact (isFace_vf v _).2 (vf_univ _)) (by rw [hu]; exact rk_univ hv) (by rw [hu]; exact hz) hM hd
  refine ⟨h1, fun Z => ?_, fun i => ∑ Z, M (i, Z), fun Z => (fr M Z).comp ψ, fun i => row_pos hM i, fun i Z => ?_⟩
  · have := h2 Z
    rw [Set.image_id] at this
    rw [show (Equiv.refl V) '' Z = Z by simp]
    exact this.symm
  · show _ = _ * fr M Z (ψ (1, ch z M (id i)))
    rw [h4, map_smul, smul_eq_mul]
    show M (i, Z) = (∑ Z, M (i, Z)) * ((∑ Z, M (i, Z))⁻¹ * M (i, Z))
    rw [mul_inv_cancel_left₀ (row_pos hM i).ne']

/-- realizations with one slack matrix are projectively equivalent -/
theorem proj_of_slack (hv : IsPolytope v) {z : Fin d → Fac v} (hz : IsChart v Set.univ z) {M : V × Fac v → ℝ} (hM : Pos v M) (hd : finrank ℝ (R M) ≤ d + 1)
    {w : V → Fin d → ℝ} (s : IsSlack w M) : IsProjIso w (ch z M) (Equiv.refl V) := by
  obtain ⟨k, a, hk, s⟩ := s
  let A : Eh d →ₗ[ℝ] (Fac v → ℝ) := LinearMap.pi a
  have hA : ∀ i, A (1, w i) = (k i)⁻¹ • (xr M i : Fac v → ℝ) := fun i => by
    funext Z
    show a Z (1, w i) = (k i)⁻¹ * M (i, Z)
    rw [s, inv_mul_cancel_left₀ (hk i).ne']
  have dR := pat_dim hv hM hd
  have h1 : R M ≤ LinearMap.range A := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    refine ⟨k i • (1, w i), ?_⟩
    rw [map_smul, hA, smul_smul, mul_inv_cancel₀ (hk i).ne', one_smul]; rfl)
  have h2 : R M = LinearMap.range A := Submodule.eq_of_le_of_finrank_le h1 (by
    have := LinearMap.finrank_range_le A
    rw [PT4Fin.finrank_Eh] at this
    omega)
  let B : Eh d →ₗ[ℝ] R M := A.codRestrict (R M) fun y => by rw [h2]; exact ⟨y, rfl⟩
  have hB : Function.Surjective B := fun y => by
    obtain ⟨x, hx⟩ := h1 y.2
    exact ⟨x, Subtype.ext hx⟩
  have eq1 : finrank ℝ (Eh d) = finrank ℝ (R M) := by rw [dR, PT4Fin.finrank_Eh]
  let B' : Eh d ≃ₗ[ℝ] R M := LinearEquiv.ofBijective B ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq1).2 hB, hB⟩
  have ip : Function.Injective (ps z M) := by
    rw [injective_iff_map_eq_zero]
    exact fun y hy => hz M hM hd y (by rw [Set.image_univ, xr_span]; trivial) hy
  let C : R M ≃ₗ[ℝ] Eh d := LinearEquiv.ofBijective (ps z M) ⟨ip, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq1.symm).1 ip⟩
  have hB' : ∀ i, B' (1, w i) = (k i)⁻¹ • xr M i := fun i => Subtype.ext (hA i)
  refine ⟨B'.trans C, fun i => (k i)⁻¹ * ∑ Z, M (i, Z), fun i => ⟨mul_pos (inv_pos.2 (hk i)) (row_pos hM i), ?_⟩⟩
  rw [LinearEquiv.trans_apply, hB', map_smul]
  show (k i)⁻¹ • ps z M (xr M i) = _
  rw [ps_xr z hM, smul_smul]; rfl

/-! ## 3. The classes are the normal forms -/
/-- THE CLASSIFICATION BY NORMAL FORMS. For each d-polytope v and each spanning forest T of the graph of the places that are not 0 there is a bijection Θ of the
classes with names and the set `NF v T`, such that for each realization w: Θ(class of w) is the only matrix of `NF v T` that is a slack matrix of w; it is a homeomorphism, regular in both directions,
and the inverse map is M ↦ class of `ch z M`. -/
theorem classes (hv : IsPolytope v) {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) {z : Fin d → Fac v} (hz : IsChart v Set.univ z) :
    ∃ Θ : Cls v ≃ NF v T, (∀ (w : Real v) (M : NF v T), Θ (cl w) = M ↔ IsSlack w.1 M.1) ∧ (∀ (w : Real v) (M : NF v T), w.1 = ch z M.1 → Θ (cl w) = M) ∧
      (∀ c L, Over c L ↔ ∀ n, (Θ c).1 n ∈ L) ∧ Homeo Θ ∧ Biregular Θ := by
  obtain ⟨q, hq⟩ := exists_expo hT.2.1
  obtain ⟨s, hs⟩ := slack_poly hv
  let N : Real v → NF v T := fun w => ⟨nrm q fun p => aeval (coord w) (s p), nrm_mem hT.1 hq (hs w).1 (hs w).2⟩
  have Ns : ∀ w : Real v, IsSlack w.1 (N w).1 := fun w => nrm_slack (hs w).1 (hs w).2 q
  have uni : ∀ (w : Real v) (M : NF v T), IsSlack w.1 M.1 → N w = M := fun w M h =>
    Subtype.ext (slack_unique hT w (N w).2.1 M.2.1 (Ns w) h (N w).2.2.2 M.2.2.2)
  let W : NF v T → Real v := fun M => ⟨ch z M.1, (real_of hv hz M.2.1 (NF.dim M.2)).1, (real_of hv hz M.2.1 (NF.dim M.2)).2.1⟩
  have Ws : ∀ M, IsSlack (W M).1 M.1 := fun M => (real_of hv hz M.2.1 (NF.dim M.2)).2.2
  let Θ : Cls v ≃ NF v T :=
    { toFun := Quotient.lift N fun w w' h => uni w (N w') (by
        have h' : IsProjIso w'.1 w.1 (Equiv.refl V) := PT4.G.proj_symm h
        exact slack_proj (Ns w') h')
      invFun := fun M => cl (W M)
      left_inv := fun c => by
        obtain ⟨w, rfl⟩ := PT4.G.cl_surj c
        exact (PT4.G.cl_eq.2 (proj_of_slack hv hz (N w).2.1 (NF.dim (N w).2) (Ns w))).symm
      right_inv := fun M => uni (W M) M (Ws M) }
  have ΘN : ∀ w, Θ (cl w) = N w := fun w => rfl
  have reg1 : ∀ n, Reg (coord (v := v)) fun w => (Θ (cl w)).1 n := fun n => nrm_reg s (fun w => (hs w).1) q n
  have reg2 : ∀ x i, Reg (Subtype.val : NF v T → V × Fac v → ℝ) fun y => (W y).1 x i := fun x i =>
    ⟨X (x, z i), ∑ Z, X (x, Z), fun M => by
      have := row_pos M.2.1 x
      simp only [map_sum, aeval_X]
      exact ⟨this.ne', rfl⟩⟩
  have cco : Continuous (coord (v := v)) := continuous_pi fun p => (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_subtype_val)
  refine ⟨Θ, fun w M => ⟨fun h => ?_, uni w M⟩, fun w M h => uni w M (by rw [h]; exact Ws M), fun c L => ⟨?_, fun h => ⟨W (Θ c), Θ.symm_apply_apply c, fun x i => reg_field (reg2 x i) L h⟩⟩, ⟨?_, ?_⟩, reg1, W, fun _ => rfl, reg2⟩
  · rw [← h]; exact Ns w
  · rintro ⟨w, rfl, h⟩ n
    exact reg_field (reg1 n) L fun p => h p.1 p.2
  · refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
    exact isQuotientMap_quot_mk.continuous_iff.2 (reg_continuous cco (reg1 n))
  · refine continuous_quot_mk.comp (Continuous.subtype_mk (continuous_pi fun x => continuous_pi fun i => ?_) _)
    exact reg_continuous continuous_subtype_val (reg2 x i)

/-! ## 4. The marked faces: the classes and a basic set -/
omit [Finite V] in
/-- the rank of a marked face -/
theorem rk_marked {I : Type} {F : I → Fin r → ℝ} (hF : IsPolytope F) {e : I → V} (h : FaceAs F v e) : rk (hom v) (Set.range e) = r + 1 := by
  obtain ⟨-, -, φ, c, h1, h2⟩ := h
  have : Submodule.span ℝ (hom v '' Set.range e) = LinearMap.range φ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨(c i)⁻¹ • (1, F i), ?_⟩
      rw [map_smul, (h2 i).2, smul_smul, inv_mul_cancel₀ (h2 i).1.ne', one_smul]
    · rw [LinearMap.range_eq_map, ← PT4Fin.span_of_affine F hF.1, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      show φ (1, F i) ∈ _
      rw [(h2 i).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e i, ⟨i, rfl⟩, rfl⟩)
  unfold rk
  rw [this, LinearMap.finrank_range_of_inj h1, PT4Fin.finrank_Eh]

/-- the shape of the face in the chart, in the realization of M -/
theorem shape_as (hv : IsPolytope v) {z : Fin d → Fac v} (hz : IsChart v Set.univ z) {I : Type} {e : I → V} (he : Function.Injective e) (hK : IsFace v (Set.range e))
    (hr : rk (hom v) (Set.range e) = r + 1) {y : Fin r → Fac v} (hy : IsChart v (Set.range e) y) {M : V × Fac v → ℝ} (hM : Pos v M) (hd : finrank ℝ (R M) ≤ d + 1) :
    FaceAs (fun i => ch y M (e i)) (ch z M) e := by
  obtain ⟨-, -, ψ, h3, h4⟩ := chart_face hv he hK hr hy hM hd
  have ip : Function.Injective (ps z M) := by
    rw [injective_iff_map_eq_zero]
    exact fun y hy => hz M hM hd y (by rw [Set.image_univ, xr_span]; trivial) hy
  refine ⟨he, ?_, (ps z M).comp ψ, fun _ => 1, ip.comp h3, fun i => ⟨one_pos, ?_⟩⟩
  · have := (real_of hv hz hM hd).2.1 (Set.range e)
    rw [show (Equiv.refl V) '' Set.range e = Set.range e by simp] at this
    exact this.1 hK
  · show ps z M (ψ (1, ch y M (e i))) = _
    rw [h4, map_smul, ps_xr z hM, smul_smul, inv_mul_cancel₀ (row_pos hM _).ne']

end PT4.GConv

namespace PT4.G

open PT4.GConv PU6

/-- for each d-polytope v with finitely many marked faces of any dimensions there are a non-empty
basic set S over ℚ and families G j of polytopes, regular over ℚ on S, and a bijection of the classes with names of v and S that keeps the fields of definition, that carries the restriction
map of v to the map G in EVERY realization, that is a homeomorphism and that is regular over ℚ in both directions. -/
theorem G2_all (d : ℕ) : G2Gen d fun Θ => Homeo Θ ∧ Biregular Θ := by
  intro V _ v hv J _ I r F e hF he
  obtain ⟨T, hT⟩ := exists_forest (GConv.graph v)
  obtain ⟨z, hz⟩ := whole hv
  have hy : ∀ j, ∃ y : Fin (r j) → Fac v, IsChart v (Set.range (e j)) y := fun j => exists_chart hv (he j).2.1 (rk_marked (hF j) (he j))
  choose y hy using hy
  obtain ⟨Θ, h1, h2, h3, h4, h5⟩ := classes hv hT hz
  have cf := fun j (M : NF v T) => chart_face hv (he j).1 (he j).2.1 (rk_marked (hF j) (he j)) (hy j) M.2.1 (NF.dim M.2)
  refine ⟨V × Fac v, NF v T, fun j M i => ch (y j) M.1 (e j i), Θ, ⟨inferInstance, inferInstance, fun j => Finite.of_injective _ (he j).1, fun _ => trivial, NF_basic v T, ?_, fun j => ⟨⟨fun M => (cf j M).1, fun M M' Z => ?_⟩, fun i a => ?_⟩⟩, ⟨h3, fun j c => ?_⟩, h4, h5⟩
  · exact ⟨_, (Θ (cl (base hv))).2⟩
  · rw [show (Equiv.refl (I j)) '' Z = Z by simp]
    exact ((cf j M).2.1 Z).trans ((cf j M').2.1 Z).symm
  · refine ⟨MvPolynomial.X (e j i, y j a), ∑ Z, MvPolynomial.X (e j i, Z), fun M => ?_⟩
    have := row_pos M.2.1 (e j i)
    simp only [map_sum, MvPolynomial.aeval_X]
    exact ⟨this.ne', rfl⟩
  · obtain ⟨a, b, -⟩ := real_of hv hz (Θ c).2.1 (NF.dim (Θ c).2)
    let w : Real v := ⟨ch z (Θ c).1, a, b⟩
    have hw : cl w = c := Θ.injective (h2 w (Θ c) rfl)
    rw [← hw]
    refine (restr_iff w).2 ?_
    rw [hw]
    exact shape_as hv hz (he j).1 (he j).2.1 (rk_marked (hF j) (he j)) (hy j) (Θ c).2.1 (NF.dim (Θ c).2)

end PT4.G

open Module MvPolynomial

namespace PT4.GConv

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G (Real coord Cls cl FaceAs)

open PT4Fin (Eh hom)

variable {V I : Type} [Finite V] {d r : ℕ} {v : V → Fin d → ℝ}

/-- a projective image of a polytope is a polytope -/
theorem proj_poly {I : Type} [Finite I] {r : ℕ} {G N : I → Fin r → ℝ} (hG : IsPolytope G) (h : IsProjIso G N (Equiv.refl I)) : IsPolytope N := by
  have := Fintype.ofFinite I
  have hc := PT4.G.proj_comb h
  obtain ⟨g, k, hg⟩ := h
  refine ⟨PT4Fin.affine_of_span _ ?_, PT4Fin.convexIndependent_of_faces _ fun i => ?_⟩
  · rw [eq_top_iff]
    intro y _
    have h1 : g.symm y ∈ Submodule.span ℝ (Set.range fun i => ((1, G i) : Eh r)) := by rw [PT4Fin.span_of_affine G hG.1]; trivial
    have h2 : Submodule.span ℝ (Set.range fun i => ((1, G i) : Eh r)) ≤ (Submodule.span ℝ (Set.range fun i => ((1, N i) : Eh r))).comap g.toLinearMap :=
      Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        show g (1, G i) ∈ Submodule.span ℝ (Set.range fun i => ((1, N i) : Eh r))
        rw [(hg i).2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have h3 := h2 h1
    rw [Submodule.mem_comap] at h3
    simpa using h3
  · have := (hc {i}).1 (PT4Fin.face_vertex G hG.2 i)
    rw [show (Equiv.refl I) '' {i} = {i} by simp] at this
    exact this

end PT4.GConv
