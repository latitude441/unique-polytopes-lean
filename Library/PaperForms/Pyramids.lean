/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.AllDims.Base
public import Library.CapsPyramids.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 2.1 (a) and (b), Projectively unique polytopes in every dimension at least four: their number and their fields of realization.

Objects. A polytope is the family v of its vertices in R^d: the points span R^d affinely and are in convex position. A face is the set of the vertices at which an affine function that is >= 0 at all vertices is 0 (the empty set and the set of all vertices are faces). A combinatorial equivalence is a bijection of the vertices that carries faces to faces in both directions. A pyramid over v is a family w in R^(d+1) with one more name, the apex, such that an injective affine map A from R^d to R^(d+1) carries the vertices of v to the vertices of the base of w, and the apex is not in the image of A (IsPyramidOver).

faceAs. The linear map phi(t,x) = (t, A_0 x + t A(0)), with A_0 the linear part of A, is injective and carries (1,x) to (1, A(x)). The vector (1, apex) is not in the image of phi, because the apex is not in the image of A. So there is a linear form f that is 0 on the image and not 0 at (1, apex); f(1, apex) f is positive there. So the base is a face of w, and phi shows that it is projectively v.

pyramid_isPolytope. By faceAs and the lemma split, R x R^(d+1) is the direct sum of the span of the base and the line of the apex. The vectors (1, v_i) span R x R^d, so the vectors (1, w_o) span R x R^(d+1), and the points w span R^(d+1) affinely. By the lemma faces_pyr a set Z of vertices of w is a face exactly if its part in the base is a face of v. For the apex alone this part is empty, and the empty set is a face; for one vertex of the base it is this vertex, which is a face of v. So each vertex is a face, and the points w are in convex position.

lem_pyramid_a. Let v be projectively unique, w a pyramid over v, and sigma an isomorphism from the face lattice of w to that of a polytope q in R^(d+1). By faces_pyr all pyramids over v have the same faces for the same names, so q is, with names carried back by sigma, a realization of the pyramid over v (all_names). By base_exists the base of q is projectively a realization G of v in R^d with the same names. Since v is projectively unique, a projective map carries v to G with the names. Now R x R^(d+1) is the direct sum of the span of the base and the line of the apex, for w and for q, so the linear map on the span of the base extends by apex to apex (proj_up). The extension is a projective map from w to q that induces sigma. So w is projectively unique, and it is a polytope by pyramid_isPolytope.

lem_pyramid_b. Call a vertex a free if for any two sets Z and Z' of vertices that differ at most in a, Z is a face only if Z' is a face. The apex of a pyramid is free, because by faces_pyr only the part of Z in the base matters. An isomorphism carries free vertices to free vertices (apex_map). Let sigma be an isomorphism from the pyramid w over v to the pyramid w' over v'. In w' the image b of the apex of w and the apex a' of w' are both free. The exchange of two free vertices carries faces to faces (apex_swap): a set that contains exactly one of them can be changed by taking this one out and putting the other one in. So sigma followed by the exchange of b and a' is an isomorphism rho from w to w' that carries apex to apex. It restricts to a bijection of the bases. A set Z of vertices of v is a face of v exactly if it is a face of w (faces_pyr), exactly if rho(Z) is a face of w', exactly if the image of Z is a face of v'. So v and v' are combinatorially equivalent. The printed proof argues with the common facet of the two pyramids; the proof here uses the exchange of the two free vertices.

=== STATEMENTS
* lem_pyramid_a : Let v be a finite family of points of R^d, d any natural number (d = 0 and d = 1 included; the paper has d >= 2), that is the vertex family of a d-dimensional polytope and is projectively unique: for each polytope w in R^d and each bijection of the vertices that is an isomorphism of the face lattices, a linear bijection of R x R^d carries each (1, v_i) to a positive multiple of (1, w) at the vertex of the same name. Let w be any pyramid over v (an injective affine map from R^d to R^(d+1) carries v to the base of w, and the apex is not in its image). Then w is the vertex family of a (d+1)-dimensional polytope, and w is projectively unique.
  Reader verdict: FAITHFUL
* lem_pyramid_b : Let v and v' be families of points of R^d (over any two index sets, d any natural number), w a pyramid over v and w' a pyramid over v'. If a bijection of the vertices of w and w' carries faces to faces in both directions, then there is such a bijection for v and v'. It is not assumed that v and v' are polytopes or that they are finite.
  Reader verdict: FAITHFUL
-/

/-! Lemma 2.1 (lem:pyramid) of the paper "Projectively unique polytopes in every dimension at least four: their number and their fields of realization"
(), for EVERY pyramid over the polytope, not only for the pyramid with the
apex (0,..,0,1). -/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PL.U1

open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique CombEquiv)

open PT4.G (pyr faceAs_pyr comb_pyr proj_up base_exists faces_pyr all_names)

/-- `w` is a pyramid over `v`: an injective affine map A of R^d into R^(d+1) carries the vertices of the base to the vertices `some i`, and
the apex `none` is not in the hyperplane A(R^d) -/
def IsPyramidOver {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : Option V → Fin (d + 1) → ℝ) : Prop :=
  ∃ A : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ), Function.Injective A ∧ (∀ i, w (some i) = A (v i)) ∧ w none ∉ Set.range A

/-- the base of a pyramid is a face, and it is projectively v.
HAND PROOF. phi(t,x) = (t, A_0 x + t A(0)) with the linear part A_0 of A is linear and injective, and it carries (1,x) to (1,A x). The
vector (1, apex) is not in the image of phi, so there is a linear form that is 0 on the image and positive at the apex. -/
theorem faceAs {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {w : Option V → Fin (d + 1) → ℝ} (h : IsPyramidOver v w) :
    PT4.G.FaceAs v w (some : V → Option V) := by
  obtain ⟨A, hA, h1, h2⟩ := h
  let φ : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin (d + 1) → ℝ)) :=
    (LinearMap.fst ℝ ℝ _).prod (A.linear ∘ₗ LinearMap.snd ℝ ℝ _ + (LinearMap.fst ℝ ℝ _).smulRight (A 0))
  have hφ : ∀ t x, φ (t, x) = (t, A.linear x + t • A 0) := fun t x => by simp [φ]
  have hφ1 : ∀ x, φ (1, x) = (1, A x) := fun x => by
    rw [hφ, one_smul]
    have := A.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at this
    rw [this]
  have inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨t, x⟩ h0
    rw [hφ] at h0
    obtain ⟨t0, x0⟩ := Prod.mk.inj h0
    subst t0
    rw [zero_smul, add_zero] at x0
    have : x = 0 := (A.linear_injective_iff.2 hA) (x0.trans (map_zero _).symm)
    rw [this]; rfl
  have na : ((1, w none) : ℝ × (Fin (d + 1) → ℝ)) ∉ LinearMap.range φ := by
    rintro ⟨⟨t, x⟩, hx⟩
    rw [hφ] at hx
    obtain ⟨t1, x1⟩ := Prod.mk.inj hx
    subst t1
    exact h2 ⟨x, by have := hφ1 x; rw [hφ] at this; exact (Prod.mk.inj this).2.symm.trans x1⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem na inferInstance
  have f0 : ∀ z, f (φ z) = 0 := fun z => by
    have : f (φ z) ∈ (LinearMap.range φ).map f := ⟨φ z, ⟨z, rfl⟩, rfl⟩
    rwa [f2, Submodule.mem_bot] at this
  have pos : 0 < (f (1, w none) • f) (1, w none) := by
    rw [LinearMap.smul_apply, smul_eq_mul]; exact mul_self_pos.2 f1
  have zero : ∀ i, (f (1, w none) • f) (1, w (some i)) = 0 := fun i => by
    rw [LinearMap.smul_apply, h1, ← hφ1, f0, smul_zero]
  refine ⟨Option.some_injective V, (PT4Fin.face_iff _ _).2 ⟨f (1, w none) • f, ?_, ?_⟩, φ, fun _ => 1, inj, fun i => ⟨one_pos, by rw [one_smul, hφ1, h1]⟩⟩
  · rintro (_ | i)
    · exact pos.le
    · exact (zero i).ge
  · ext (_ | i)
    · simp only [Set.mem_range, reduceCtorEq, exists_false, Set.mem_ofPred_eq, pos.ne']
    · simp only [Set.mem_range, exists_eq, Set.mem_ofPred_eq, zero, Option.some.injEq]

/-- a pyramid over a polytope is a polytope.
HAND PROOF. R^(d+2) is the sum of the span of the base and the line of the apex, so the vectors (1, w) span. A set of vertices is a face
exactly if its part in the base is a face of the base; so each vertex is a face. -/
theorem pyramid_isPolytope {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {w : Option V → Fin (d + 1) → ℝ}
    (h : IsPyramidOver v w) : IsPolytope w := by
  have := Fintype.ofFinite V
  have hF := faceAs h
  refine ⟨PT4Fin.affine_of_span _ ?_, PT4Fin.convexIndependent_of_faces _ ?_⟩
  · obtain ⟨Ψ, c, c1, c2⟩ := PT4.G.split hv hF
    set W := Submodule.span ℝ (Set.range fun i => ((1, w i) : ℝ × (Fin (d + 1) → ℝ))) with hW
    have b1 : ∀ z : ℝ × (Fin d → ℝ), Ψ (z, 0) ∈ W := by
      intro z
      have hz : z ∈ Submodule.span ℝ (Set.range fun i => ((1, v i) : ℝ × (Fin d → ℝ))) := by rw [PT4Fin.span_of_affine v hv.1]; trivial
      have hle : Submodule.span ℝ (Set.range fun i => ((1, v i) : ℝ × (Fin d → ℝ))) ≤ W.comap (Ψ.toLinearMap ∘ₗ LinearMap.inl ℝ (ℝ × (Fin d → ℝ)) ℝ) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        show Ψ ((1, v i), 0) ∈ W
        rw [(c1 i).2]
        exact W.smul_mem _ (Submodule.subset_span ⟨some i, rfl⟩)
      exact hle hz
    rw [eq_top_iff]
    intro y _
    obtain ⟨⟨z, t⟩, rfl⟩ := Ψ.surjective y
    have e : ((z, t) : (ℝ × (Fin d → ℝ)) × ℝ) = (z, 0) + t • (0, 1) := by simp
    rw [e, map_add, map_smul, c2]
    exact W.add_mem (b1 z) (W.smul_mem _ (Submodule.subset_span ⟨none, rfl⟩))
  · rintro (_ | i)
    · refine (faces_pyr hF _).2 ?_
      have : (some ⁻¹' {none} : Set V) = ∅ := by ext; simp
      rw [this]; exact PT4Fin.face_empty v
    · refine (faces_pyr hF _).2 ?_
      have : (some ⁻¹' {some i} : Set V) = {i} := by ext; simp
      rw [this]; exact PT4Fin.face_vertex v hv.2 i

/-- **Lemma 2.1 (a)** (pyr:pu). The pyramid over a projectively unique d-polytope is a projectively unique
(d+1)-polytope.
HAND PROOF. Let an isomorphism of the face lattice of the pyramid w over v onto that of a (d+1)-polytope Q be given. Name the vertices
of Q by it. The base of Q is a facet, and by leaving out one coordinate it is a realization G of v with the same names. Since v is
projectively unique, a projective map carries v to G with the names. R^(d+2) is the direct sum of the span of the base and the line of the
apex, for w and for Q. So the map extends by apex -> apex, and it induces the given isomorphism.
FIDELITY. For every polytope v in R^d, every d (the paper has d >= 2), and every pyramid over v (`IsPyramidOver`). Projectively unique
is the labelled form of Section 2. -/
theorem lem_pyramid_a {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v)
    {w : Option V → Fin (d + 1) → ℝ} (h : IsPyramidOver v w) : IsPolytope w ∧ ProjectivelyUnique w := by
  refine ⟨pyramid_isPolytope hv h, ?_⟩
  intro κ _ q hq σ hσ
  have hF := faceAs h
  have c1 : IsCombIso (pyr v) w (Equiv.refl _) := comb_pyr (faceAs_pyr v) hF (fun Z => by simp)
  have c2 : IsCombIso (pyr v) q σ := fun Z => by
    have := c1 Z
    rw [Equiv.coe_refl, Set.image_id] at this
    rw [this]; exact hσ Z
  obtain ⟨w', hw', -⟩ := all_names hq c2
  obtain ⟨G, hG⟩ := base_exists hv w'
  have p1 : IsProjIso v G.1 (Equiv.refl V) := hu V G.1 G.2.1 _ G.2.2
  obtain ⟨g, k, hg⟩ := proj_up hv G.2.1 hF hG p1
  refine ⟨g, k, fun o => ⟨(hg o).1, ?_⟩⟩
  have e : (Equiv.optionCongr (Equiv.refl V)) o = o := by cases o <;> rfl
  rw [(hg o).2, e, hw']

/-- **Lemma 2.1 (b)** (pyr:type). If the pyramids over two d-polytopes P and P' are combinatorially equivalent, then
P and P' are combinatorially equivalent.
HAND PROOF. Call a vertex free if it can be put into each face and taken out of each face. The apex of a pyramid is free, and an
isomorphism carries free vertices to free vertices. So in the second pyramid the image b of the apex of the first one and the apex a' are
both free, and the exchange of b and a' carries faces to faces. After this exchange the isomorphism carries apex to apex, so it restricts
to the bases, whose faces are the traces of the faces.
FIDELITY. For every pyramid over P and over P', every d. Only the face structure enters: that v and v' are polytopes is not needed. -/
theorem lem_pyramid_b {V V' : Type} {d : ℕ} {v : V → Fin d → ℝ} {v' : V' → Fin d → ℝ} {w : Option V → Fin (d + 1) → ℝ}
    {w' : Option V' → Fin (d + 1) → ℝ} (h : IsPyramidOver v w) (h' : IsPyramidOver v' w') (hc : CombEquiv w w') : CombEquiv v v' := by
  classical
  obtain ⟨σ, hσ⟩ := hc
  have free : ∀ {U : Type} {u : U → Fin d → ℝ} {z : Option U → Fin (d + 1) → ℝ}, IsPyramidOver u z → PT4.Cap.Pyr.Apex z none := by
    intro U u z hz Z Z' hZ h1
    rw [faces_pyr (faceAs hz)] at h1 ⊢
    have e : (some ⁻¹' Z' : Set U) = some ⁻¹' Z := by ext i; exact (hZ (some i) (by simp)).symm
    rw [e]; exact h1
  have ap : PT4.Cap.Pyr.Apex w' (σ none) := PT4.Cap.Pyr.apex_map hσ (free h)
  have ap0 : PT4.Cap.Pyr.Apex w' none := free h'
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = σ.trans (Equiv.swap none (σ none)) := ⟨_, rfl⟩
  have hρ0 : ρ none = none := by rw [hρ, Equiv.trans_apply, Equiv.swap_apply_right]
  have hρf : ∀ Z, IsFace w Z ↔ IsFace w' (ρ '' Z) := by
    intro Z
    have e : ρ '' Z = Equiv.swap none (σ none) '' (σ '' Z) := by rw [hρ, ← Set.image_comp]; rfl
    rw [e, hσ Z]
    refine ⟨PT4.Cap.Pyr.apex_swap ap0 ap _, fun h => ?_⟩
    have h2 := PT4.Cap.Pyr.apex_swap ap0 ap _ h
    rw [← Set.image_comp] at h2
    simpa using h2
  have hτ : ∀ i, some (ρ.removeNone i) = ρ (some i) := by
    intro i
    refine Equiv.removeNone_some ρ ?_
    cases hx : ρ (some i) with
    | none => exact absurd (ρ.injective (hx.trans hρ0.symm)) (by simp)
    | some j => exact ⟨j, rfl⟩
  refine ⟨ρ.removeNone, fun Z => ?_⟩
  have e1 : (some ⁻¹' (some '' Z : Set (Option V)) : Set V) = Z := Set.preimage_image_eq _ (Option.some_injective V)
  have e2 : (some ⁻¹' (ρ '' (some '' Z)) : Set V') = ρ.removeNone '' Z := by
    ext j
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hj⟩
      exact ⟨i, hi, Option.some_injective _ ((hτ i).trans hj)⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, (hτ i).symm⟩
  rw [← e1, ← faces_pyr (faceAs h), hρf, faces_pyr (faceAs h'), e1, e2]

end PL.U1
