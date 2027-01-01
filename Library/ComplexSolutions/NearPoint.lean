/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagInequality.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file proves, for every dimension d, the step in the proof of Proposition 12.8(a) of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" that says: a real system near the polytope is the system of the polytope. The complex solution set of the proposition does not occur in this file.

Objects. A polytope is given by the list v of its vertices in R^d (IsPolytope: the points v_i span R^d affinely and are convexly independent). hom v is the list of the vectors (1, v_i) in R x R^d. A face is the set of the indices i at which a valid affine inequality is an equality. Fct v is the set of the facets F of v; the vectors (1, v_i) with i in F span a space of dimension d. lin(c) is the linear form y -> c_0 y_0 + sum c_k y_k on R x R^d. A neighbourhood of hom v is taken in the space of all lists y of vectors of R x R^d.

lin_apply, lin_smul, exists_lin, lin_ne, lin_cont. By the definition, lin(r c) = r lin(c); each linear form is some lin(c); lin(c) is not 0 if c is not 0; lin(c)(y_i) is continuous in (y, c).

face_in_facet. A face that is not the set of all vertices is contained in a maximal face of this kind, since there are finitely many faces, and a maximal proper face is a facet.

zeros_in_facet. For all y near hom v: if a form f that is not 0 is >= 0 at all y_i, then its zero set {i : f(y_i) = 0} is contained in a facet of v. It is enough to show this for the forms lin(c) with |c| = 1, since a positive factor changes nothing. The sphere |c| = 1 is compact, so it is enough to show it for all (y, c') near (hom v, c), for each fixed c in the sphere. If lin(c) is negative at some (1, v_i), then lin(c') is negative at y_i for (y, c') near, and there is nothing to show. If lin(c) >= 0 at all (1, v_i), then its zeros form a face; it is a proper face, because the vectors (1, v_i) span R x R^d and lin(c) is not 0. So the zeros lie in a facet F. For each i not in F, lin(c)(1, v_i) > 0, so lin(c')(y_i) > 0 for (y, c') near. So the zeros of lin(c') at y are in F.

near_comb. Let y be so near hom v that zeros_in_facet applies and that the first coordinates of all y_i are positive. Let y span R x R^d, and let q_F, F a facet of v, be forms with q_F(y_i) >= 0 and q_F(y_i) = 0 exactly for i in F. Put k_i = the first coordinate of y_i and w_i = (the rest of y_i) / k_i, so y_i = k_i (1, w_i). The signs and zeros of a form at y_i and at (1, w_i) are the same. The polytope v is cut out by its facet forms, and its faces are the sets of vertices on which chosen facet forms are 0. We show that the forms q_F play the same role for w. Let z satisfy q_F(1, z) >= 0 for all F. To show that z is in the convex hull of the w_i, it is enough to show f(1, z) >= 0 for each form f that is >= 0 at all (1, w_i) and whose zeros among the (1, w_i) span a space of dimension d. Such an f is not 0. By the choice of y its zeros lie in one facet F of v. q_F is 0 at these zeros too, and it is not 0, since some i is not in F. Two forms that are 0 on one space of dimension d are proportional, so f = c q_F. At an i outside F the value of q_F is positive and that of f is >= 0, so c >= 0. Hence f(1, z) >= 0. So w is cut out by the forms q_F with the same incidences, and its faces are the same index sets as those of v. In particular each {i} is a face of w, so the w_i are convexly independent, and they span R^d affinely because y spans.

rigid. Let y_i = c_i g(x_i) and q_F(g(z)) = e_F h_F(z) for all z, with a linear bijection g. Let T be a connected graph on the disjoint union of the points and the forms whose edges join a point i and a form F, with h_F(x_i) not 0 and q_F(y_i) = h_F(x_i) on the edges. On an edge, h_F(x_i) = q_F(c_i g(x_i)) = c_i e_F h_F(x_i), so c_i e_F = 1. So the function that is c_i on the points and 1/e_F on the forms is constant on edges, and T is connected, so it is one constant c. It is not 0: the point i0 has a neighbour F, because T is connected and has the other node F0, and c e_F = 1. On the chosen spanning points, x_(B j) = y_(B j) = c g(x_(B j)), so g = 1/c there, and so on the whole space. Then y_i = c x_i / c = x_i. And h_F(z) = (1/e_F) q_F(g(z)) = c (1/c) q_F(z) = q_F(z).

near_unique. Let v be projectively unique, y near hom v as in near_comb, and q with the signs of v at y, and suppose y_(B j) = (1, v_(B j)) for indices B j whose vectors span. Then y spans. By near_comb, y_i = k_i (1, w_i) with a polytope w that has the face lattice of v by the identity on the names. As v is projectively unique, there are a linear bijection g and m_i > 0 with g(1, v_i) = m_i (1, w_i). So y_i = (k_i / m_i) g(1, v_i). For a facet F, the form q_F o g is 0 at the vectors (1, v_i) with i in F, and so is h_F. These vectors span a space of dimension d and h_F is not 0, so q_F o g is a multiple of h_F. Now rigid gives y = hom v and q = h; h_F(1, v_i) is not 0 on the edges, because the edges join i and F with i not in F.

=== STATEMENTS
* lin_apply : For c and y in R x R^d, lin(c)(y) = c.1 y.1 + the sum over k of c.2(k) y.2(k).
  Reader verdict: FAITHFUL
* lin_smul : For a real number r and c, y in R x R^d, lin(r c)(y) = r lin(c)(y).
  Reader verdict: FAITHFUL
* near_comb : Let v be a finite list of points of R^d that is the list of the vertices of a d-dimensional polytope (affine span R^d, convexly independent). Then for all lists y of vectors of R x R^d in some neighbourhood of the list ((1, v_i))_i the following holds for every family of linear forms q_F, F in the set of the facets of v: if the vectors y_i span R x R^d, and for all F and i, q_F(y_i) >= 0, and q_F(y_i) = 0 if and only if i is in F, then there are points w_i in R^d and real numbers k_i > 0 with y_i = k_i (1, w_i) such that w is the list of the vertices of a d-dimensional polytope and the identity on the indices is an isomorphism of the face lattices of v and w.
  Reader verdict: FAITHFUL
* rigid : Let E be a real vector space, x, y two families of vectors of E over an index set I, h, q two families of linear forms on E over an index set Phi, g a linear bijection of E, c a function from I and e a function from Phi to the real numbers, with y_i = c_i g(x_i) for all i and q_F(g(z)) = e_F h_F(z) for all F and z. Let T be a connected simple graph on the disjoint union of I and Phi in which each edge joins an element of I and an element of Phi, with h_F(x_i) not 0 and q_F(y_i) = h_F(x_i) for each edge {i, F}. Let B be a map from an index set to I such that the vectors x_(B j) span E, and y_(B j) = x_(B j) for all j. Let i0 in I and F0 in Phi exist. Then y = x and q = h. (No sign and no finiteness is assumed.)
  Reader verdict: FAITHFUL
* near_unique : Let v be a finite list of points of R^d that is the list of the vertices of a d-dimensional polytope and let v be projectively unique. Let h_F, F in the set of the facets of v, be linear forms on R x R^d with h_F(1, v_i) >= 0, and h_F(1, v_i) = 0 if and only if i is in F. Let T be a connected simple graph on the disjoint union of the indices and the facets in which each edge joins an index i and a facet F with i not in F. Let B be a map to the indices such that the vectors (1, v_(B j)) span R x R^d, and let i0 be an index and F0 a facet. Then for all lists y of vectors of R x R^d in some neighbourhood of the list ((1, v_i))_i the following holds for every family of linear forms q_F: if q_F(y_i) >= 0, with q_F(y_i) = 0 if and only if i is in F, for all F and i; y_(B j) = (1, v_(B j)) for all j; and q_F(y_i) = h_F(1, v_i) for each edge {i, F} of T; then y_i = (1, v_i) for all i and q = h. (The neighbourhood does not depend on q.)
  Reader verdict: FAITHFUL
-/

/-! # Near a polytope the signs of the facet forms fix the face lattice; projective uniqueness and a normalization fix the point

SOURCE. The proof of Proposition 12.8 (a) of the paper (label prop:cxdim): a real system near the polytope is equivalent to it.

HAND PROOF. (1) `zeros_in_facet`: let y be near x = (1, v). If a form f /= 0 is >= 0 at all y_i, its zero set is contained in a facet of v. It is enough to show this for f in the unit sphere, which is compact, so for each f0 in the sphere and
all (y, f) near (x, f0). If f0 is < 0 at some x_i, then f is < 0 at y_i. If f0 >= 0 at all x_i, the zeros of f0 are a proper face, which lies in a facet F, and f > 0 at the other y_i.
(2) `near_comb`: let y be near x, let y span, and let forms q_F have at y the signs of the facet forms of v at x. Let w_i be the point with y_i = k_i (1, w_i), k_i > 0. A form f of a facet of w has its zeros in one facet F of v by (1), and q_F is zero
there, so f is a multiple of q_F. So w is cut out by the forms q_F, and its faces are the intersections of the sets F, as for v. So w is a polytope with the face lattice of v.
(3) `rigid`: if y_i = c_i g(x_i) and q_F o g = d_F h_F and q_F(y_i) = h_F(x_i) /= 0 on the edges of a connected graph, then c_i d_F = 1 there, so all c_i are one number c and d_F = 1/c. On a basis g(x_i) = x_i / c. So g = 1/c, y = x and q = h.
FIDELITY. No hypothesis beyond the statements; every dimension d.
-/

open Module Topology

namespace PL.F2
open PT4Fin
open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique dual_coord)

/-- the form with the coefficients c -/
noncomputable def lin {d : ℕ} (c : Eh d) : Dual ℝ (Eh d) :=
  c.1 • LinearMap.fst ℝ ℝ (Fin d → ℝ) + ∑ k, c.2 k • (LinearMap.proj k).comp (LinearMap.snd ℝ ℝ (Fin d → ℝ))

theorem lin_apply {d : ℕ} (c y : Eh d) : lin c y = c.1 * y.1 + ∑ k, c.2 k * y.2 k := by
  simp [lin, LinearMap.sum_apply]

theorem exists_lin {d : ℕ} (f : Dual ℝ (Eh d)) : ∃ c, f = lin c := by
  refine ⟨(f (1, 0), fun k => f (0, Pi.single k 1)), LinearMap.ext fun y => ?_⟩
  obtain ⟨t, u⟩ := y
  rw [dual_coord, lin_apply]
  simp only [mul_comm]

theorem lin_smul {d : ℕ} (r : ℝ) (c y : Eh d) : lin (r • c) y = r * lin c y := by
  simp only [lin_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

theorem lin_cont {d : ℕ} {ι : Type} (i : ι) : Continuous fun p : (ι → Eh d) × Eh d => lin p.2 (p.1 i) := by
  simp only [lin_apply]
  fun_prop

theorem lin_ne {d : ℕ} {c : Eh d} (h : c ≠ 0) : lin c ≠ 0 := by
  intro h0
  apply h
  have h1 := lin_apply c ((1, 0) : Eh d)
  rw [h0] at h1
  refine Prod.ext (by simpa using h1.symm) (funext fun k => ?_)
  have h2 := lin_apply c ((0, Pi.single k 1) : Eh d)
  rw [h0] at h2
  simpa [Pi.single_apply] using h2.symm

/-- a proper face lies in a facet -/
theorem face_in_facet {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) (Z : Set ι) (hZ : IsFace v Z) (hne : Z ≠ Set.univ) :
    ∃ F : Fct v, Z ⊆ F.1 := by
  obtain ⟨M, hZM, hM⟩ := (Set.toFinite {Z : Set ι | IsFace v Z ∧ Z ≠ Set.univ}).exists_le_maximal (a := Z) ⟨hZ, hne⟩
  have hF : IsFacet v M := ⟨hM.prop.1, hM.prop.2, fun Z' h1 h2 => by
    by_cases h3 : Z' = Set.univ
    · exact Or.inr h3
    · exact Or.inl (Set.Subset.antisymm (hM.le_of_ge ⟨h1, h3⟩ h2) h2)⟩
  exact ⟨⟨M, (isFacet_iff v hv M).1 hF⟩, hZM⟩

theorem zeros_in_facet {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) :
    ∀ᶠ y in 𝓝 (hom v), ∀ f : Dual ℝ (Eh d), f ≠ 0 → (∀ i, 0 ≤ f (y i)) → ∃ F : Fct v, {i | f (y i) = 0} ⊆ F.1 := by
  have hs := span_of_affine v hv.1
  have key : ∀ᶠ y in 𝓝 (hom v), ∀ c ∈ Metric.sphere (0 : Eh d) 1, (∀ i, 0 ≤ lin c (y i)) → ∃ F : Fct v, {i | lin c (y i) = 0} ⊆ F.1 := by
    refine IsCompact.eventually_forall_of_forall_eventually (P := fun (y : ι → Eh d) (c : Eh d) => (∀ i, 0 ≤ lin c (y i)) → ∃ F : Fct v, {i | lin c (y i) = 0} ⊆ F.1)
      (isCompact_sphere (0 : Eh d) 1) fun c hc => ?_
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    by_cases h : ∀ i, 0 ≤ lin c (hom v i)
    · have hne : {i | lin c (hom v i) = 0} ≠ Set.univ := by
        intro h0
        apply lin_ne hc0
        have h1 : Submodule.span ℝ (Set.range (hom v)) ≤ LinearMap.ker (lin c) := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          have : i ∈ {i | lin c (hom v i) = 0} := by rw [h0]; trivial
          exact this
        rw [hs] at h1
        exact LinearMap.ext fun y => h1 trivial
      obtain ⟨F, hF⟩ := face_in_facet v hv _ ((face_iff v _).2 ⟨lin c, h, rfl⟩) hne
      have h2 : ∀ᶠ p : (ι → Eh d) × Eh d in 𝓝 (hom v, c), ∀ i, i ∉ F.1 → 0 < lin p.2 (p.1 i) := by
        rw [Filter.eventually_all]
        intro i
        by_cases hi : i ∈ F.1
        · exact Filter.Eventually.of_forall fun _ h => absurd hi h
        · have h3 : 0 < lin c (hom v i) := lt_of_le_of_ne (h i) fun h4 => hi (hF h4.symm)
          exact ((lin_cont i).continuousAt.eventually (lt_mem_nhds h3)).mono fun p hp _ => hp
      refine h2.mono fun p hp _ => ⟨F, fun i hi => ?_⟩
      by_contra hc
      exact (hp i hc).ne' hi
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact ((lin_cont i).continuousAt.eventually (gt_mem_nhds hi)).mono fun p hp h => absurd (h i) (not_le.2 hp)
  refine key.mono fun y hy f hf h => ?_
  obtain ⟨c, rfl⟩ := exists_lin f
  have hc : c ≠ 0 := by
    rintro rfl
    exact hf (LinearMap.ext fun y => by rw [lin_apply]; simp)
  have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨F, hF⟩ := hy (‖c‖⁻¹ • c) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']) fun i => by
    rw [lin_smul]; exact mul_nonneg (inv_pos.2 hn).le (h i)
  refine ⟨F, fun i hi => hF ?_⟩
  show lin _ _ = 0
  rw [lin_smul, show lin c (y i) = 0 from hi, mul_zero]

/-- near v, points and forms with the signs of v are a polytope with the face lattice of v -/
theorem near_comb {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) :
    ∀ᶠ y in 𝓝 (hom v), ∀ q : Fct v → Dual ℝ (Eh d), Submodule.span ℝ (Set.range y) = ⊤ →
      (∀ F i, 0 ≤ q F (y i) ∧ (q F (y i) = 0 ↔ i ∈ F.1)) →
      ∃ (w : ι → Fin d → ℝ) (k : ι → ℝ), (∀ i, 0 < k i ∧ y i = k i • hom w i) ∧ IsPolytope w ∧ IsCombIso v w (Equiv.refl ι) := by
  have hs := span_of_affine v hv.1
  have h1 : ∀ᶠ y in 𝓝 (hom v), ∀ i, 0 < (y i).1 := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous fun y : ι → Eh d => (y i).1 := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < (hom v i).1 from one_pos))
  filter_upwards [zeros_in_facet v hv, h1] with y hy hy1 q hsy hq
  let w : ι → Fin d → ℝ := fun i => (y i).1⁻¹ • (y i).2
  have hw : ∀ i, y i = (y i).1 • hom w i := fun i => by
    refine Prod.ext ?_ ?_
    · show (y i).1 = (y i).1 * 1; rw [mul_one]
    · show (y i).2 = (y i).1 • (y i).1⁻¹ • (y i).2
      rw [smul_smul, mul_inv_cancel₀ (hy1 i).ne', one_smul]
  have hval : ∀ (f : Dual ℝ (Eh d)) i, f (y i) = (y i).1 * f (1, w i) := fun f i => by
    conv_lhs => rw [hw i]
    rw [map_smul, smul_eq_mul]
  have hnn : ∀ (f : Dual ℝ (Eh d)) i, 0 ≤ f (y i) ↔ 0 ≤ f (1, w i) := fun f i => by
    rw [hval]; exact mul_nonneg_iff_of_pos_left (hy1 i)
  have hz : ∀ (f : Dual ℝ (Eh d)) i, f (y i) = 0 ↔ f (1, w i) = 0 := fun f i => by
    rw [hval, mul_eq_zero, or_iff_right (hy1 i).ne']
  have hsw : Submodule.span ℝ (Set.range (hom w)) = ⊤ := by
    rw [eq_top_iff, ← hsy, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hw i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hqw : ∀ F i, 0 ≤ q F (1, w i) ∧ (q F (1, w i) = 0 ↔ i ∈ F.1) := fun F i => ⟨(hnn _ i).1 (hq F i).1, by rw [← hz]; exact (hq F i).2⟩
  choose h h1 h2 using fun F : Fct v => (face_iff v _).1 F.2.1
  have Gv : Good (fun F : Fct v => F.1) v h := by
    refine ⟨fun F i => ⟨h1 F i, ?_⟩, Set.univ, isOpen_univ, convex_univ, fun _ => trivial, fun z _ hz => facets_cut v hs h h1 h2 z hz⟩
    show h F (1, v i) = 0 ↔ i ∈ F.1
    conv_rhs => rw [h2 F]
    rfl
  have Gw : Good (fun F : Fct v => F.1) w q := by
    refine ⟨hqw, Set.univ, isOpen_univ, convex_univ, fun _ => trivial, fun z _ hzq => mem_hull w z (gen (hom w) hsw (1, z) fun f hf hr => ?_)⟩
    have hr' : finrank ℝ (Submodule.span ℝ (hom w '' {i | f (hom w i) = 0})) = d := by
      rw [finrank_Eh] at hr; omega
    have hf0 : f ≠ 0 := by
      rintro rfl
      have : {i | (0 : Dual ℝ (Eh d)) (hom w i) = 0} = Set.univ := Set.eq_univ_of_forall fun i => rfl
      rw [this, Set.image_univ, hsw, finrank_top, finrank_Eh] at hr'
      omega
    obtain ⟨F, hF⟩ := hy f hf0 fun i => (hnn f i).2 (hf i)
    obtain ⟨i, hi⟩ : ∃ i, i ∉ F.1 := by
      by_contra hc
      push Not at hc
      exact F.ne_univ v hs (Set.eq_univ_of_forall hc)
    have hqi : 0 < q F (1, w i) := lt_of_le_of_ne (hqw F i).1 fun e => hi ((hqw F i).2.1 e.symm)
    have hqF : q F ≠ 0 := fun e => by rw [e] at hqi; exact lt_irrefl _ hqi
    obtain ⟨c, hc⟩ := form_unique _ hr' (q F) f hqF (zero_on_span w _ (q F) fun j hj => (hqw F j).2.2 (hF ((hz f j).2 hj)))
      (zero_on_span w _ f fun j hj => hj)
    have h3 := hf i
    rw [hc] at h3 ⊢
    have h4 : 0 ≤ c := nonneg_of_mul_nonneg_left (by simpa using h3) hqi
    exact mul_nonneg h4 (hzq F)
  have hcomb : IsCombIso v w (Equiv.refl ι) := fun Z => by
    rw [show (Equiv.refl ι) '' Z = Z from Set.image_id Z]
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · exact iff_of_true (face_empty v) (face_empty w)
    · rw [Gv.face Z hne, Gw.face Z hne]
  refine ⟨w, fun i => (y i).1, fun i => ⟨hy1 i, hw i⟩, ⟨affine_of_span w hsw, convexIndependent_of_faces w fun j => ?_⟩, hcomb⟩
  have := (hcomb {j}).1 (face_vertex v hv.2 j)
  rwa [show (Equiv.refl ι) '' {j} = {j} from Set.image_id _] at this

/-- the factors agree along a connected graph, and the normalization fixes everything -/
theorem rigid {ι Φ κ E : Type} [AddCommGroup E] [Module ℝ E] (x y : ι → E) (h q : Φ → Dual ℝ E) (g : E ≃ₗ[ℝ] E) (c : ι → ℝ) (e : Φ → ℝ)
    (hc : ∀ i, y i = c i • g (x i)) (he : ∀ F z, q F (g z) = e F * h F z) (T : SimpleGraph (ι ⊕ Φ)) (hT : T.Connected)
    (hbip : ∀ u w, T.Adj u w → ∃ i F, (u = .inl i ∧ w = .inr F) ∨ (w = .inl i ∧ u = .inr F))
    (htree : ∀ i F, T.Adj (.inl i) (.inr F) → h F (x i) ≠ 0 ∧ q F (y i) = h F (x i))
    (B : κ → ι) (hB : Submodule.span ℝ (Set.range (x ∘ B)) = ⊤) (hxy : ∀ j, y (B j) = x (B j)) (i₀ : ι) (F₀ : Φ) : y = x ∧ q = h := by
  let ψ : ι ⊕ Φ → ℝ := Sum.elim c fun F => (e F)⁻¹
  have hstep : ∀ i F, T.Adj (.inl i) (.inr F) → c i * e F = 1 := by
    intro i F hadj
    obtain ⟨h1, h2⟩ := htree i F hadj
    rw [hc i, map_smul, he, smul_eq_mul, ← mul_assoc] at h2
    exact mul_right_cancel₀ h1 (by rw [h2, one_mul])
  have hψ : ∀ u w, T.Adj u w → ψ u = ψ w := by
    intro u w hadj
    obtain ⟨i, F, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hbip u w hadj
    · exact eq_inv_of_mul_eq_one_left (hstep i F hadj)
    · exact (eq_inv_of_mul_eq_one_left (hstep i F hadj.symm)).symm
  have hconst : ∀ u w, ψ u = ψ w := by
    intro u w
    obtain ⟨p⟩ := hT.preconnected u w
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hψ _ _ hadj).trans ih
  -- c is not zero: the node i₀ has a neighbour
  have hc0 : c i₀ ≠ 0 := by
    obtain ⟨p⟩ := hT.preconnected (.inl i₀) (.inr F₀)
    cases p with
    | cons hadj _ =>
      obtain ⟨i, F, ⟨h1, rfl⟩ | ⟨_, h1⟩⟩ := hbip _ _ hadj
      · have h2 := hstep i₀ F hadj
        intro h3; rw [h3, zero_mul] at h2; exact zero_ne_one h2
      · cases h1
  have hci : ∀ i, c i = c i₀ := fun i => hconst (.inl i) (.inl i₀)
  have hg : ∀ z, g z = (c i₀)⁻¹ • z := by
    intro z
    have hz : z ∈ Submodule.span ℝ (Set.range (x ∘ B)) := by rw [hB]; trivial
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      have h1 := hc (B j)
      rw [hxy, hci] at h1
      show g (x (B j)) = (c i₀)⁻¹ • x (B j)
      rw [eq_inv_smul_iff₀ hc0]; exact h1.symm
    | zero => simp
    | add a b _ _ h1 h2 => rw [map_add, h1, h2, smul_add]
    | smul t a _ h1 => rw [map_smul, h1, smul_comm]
  refine ⟨funext fun i => by rw [hc i, hg, hci i, smul_smul, mul_inv_cancel₀ hc0, one_smul], funext fun F => LinearMap.ext fun z => ?_⟩
  have h1 := he F (c i₀ • z)
  have h2 : c i₀ = (e F)⁻¹ := hconst (.inl i₀) (.inr F)
  have h3 : e F ≠ 0 := fun h0 => hc0 (by rw [h2, h0, inv_zero])
  rw [hg, smul_smul, inv_mul_cancel₀ hc0, one_smul, map_smul, smul_eq_mul, h2, ← mul_assoc, mul_inv_cancel₀ h3, one_mul] at h1
  exact h1

/-- **One real point.** Let v be a projectively unique polytope with the facet forms h. Near v, points y and forms q with the signs of v, which agree with v on a basis and on the edges of a connected graph of non-incident pairs, are v and h. -/
theorem near_unique {ι κ : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hu : ProjectivelyUnique v)
    (h : Fct v → Dual ℝ (Eh d)) (hh : ∀ F i, 0 ≤ h F (1, v i) ∧ (h F (1, v i) = 0 ↔ i ∈ F.1))
    (T : SimpleGraph (ι ⊕ Fct v)) (hT : T.Connected)
    (hbip : ∀ u w, T.Adj u w → ∃ i F, ((u = .inl i ∧ w = .inr F) ∨ (w = .inl i ∧ u = .inr F)) ∧ i ∉ F.1)
    (B : κ → ι) (hB : Submodule.span ℝ (Set.range (hom v ∘ B)) = ⊤) (i₀ : ι) (F₀ : Fct v) :
    ∀ᶠ y in 𝓝 (hom v), ∀ q : Fct v → Dual ℝ (Eh d), (∀ F i, 0 ≤ q F (y i) ∧ (q F (y i) = 0 ↔ i ∈ F.1)) → (∀ j, y (B j) = hom v (B j)) →
      (∀ i F, T.Adj (.inl i) (.inr F) → q F (y i) = h F (hom v i)) → y = hom v ∧ q = h := by
  have hs := span_of_affine v hv.1
  filter_upwards [near_comb v hv] with y hy q hq hyB hyT
  have hsy : Submodule.span ℝ (Set.range y) = ⊤ := by
    rw [eq_top_iff, ← hB]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨B j, hyB j⟩
  obtain ⟨w, k, hw, hwp, hwc⟩ := hy q hsy hq
  obtain ⟨g, m, hg⟩ := hu ι w hwp (Equiv.refl ι) hwc
  have hyg : ∀ i, y i = (k i * (m i)⁻¹) • g (hom v i) := fun i => by
    rw [show g (hom v i) = m i • hom w i from (hg i).2, smul_smul, mul_assoc, inv_mul_cancel₀ (hg i).1.ne', mul_one]
    exact (hw i).2
  have hF : ∀ F : Fct v, ∃ c : ℝ, (q F).comp g.toLinearMap = c • h F := fun F => by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ F.1 := by
      by_contra hc
      push Not at hc
      exact F.ne_univ v hs (Set.eq_univ_of_forall hc)
    refine form_unique _ F.2.2 (h F) _ (fun e => hi ((hh F i).2.1 (by rw [e]; rfl))) (zero_on_span v _ _ fun j hj => (hh F j).2.2 hj)
      (zero_on_span v _ _ fun j hj => ?_)
    show q F (g (hom v j)) = 0
    have h1 := (hq F j).2.2 hj
    rw [hyg j, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (mul_pos (hw j).1 (inv_pos.2 (hg j).1)).ne'
  choose e he using hF
  refine rigid (hom v) y h q g _ e hyg (fun F z => ?_) T hT (fun u w' hadj => ?_) (fun i F hadj => ⟨fun h0 => ?_, hyT i F hadj⟩) B hB hyB i₀ F₀
  · exact LinearMap.congr_fun (he F) z
  · obtain ⟨i, F, h1, -⟩ := hbip u w' hadj
    exact ⟨i, F, h1⟩
  · obtain ⟨i', F', ⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩ := hbip _ _ hadj
    · cases h1; cases h2; exact h3 ((hh _ _).2.1 h0)
    · cases h1

end PL.F2

#print axioms PL.F2.near_comb
#print axioms PL.F2.near_unique
