/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FinitelyManyFacets.Main
public import Library.Faces.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. A family v of points of R^d with an index set V is a polytope with these vertices (IsPolytope) if the points span R^d affinely and are convexly independent. A face (IsFace) is a set Z of names for which some affine function is >= 0 at all points and 0 exactly on Z. A bijection sigma of the names of v and w is an isomorphism of the face lattices (IsCombIso) if, for every set Z, Z is a face of v if and only if sigma(Z) is a face of w. It is a projective isomorphism (IsProjIso) if there are a linear bijection g of R x R^d and numbers k_i > 0 with g(1, v_i) = k_i*(1, w_{sigma(i)}) for all i.
Real(v) is the set of the polytopes w with the same names as v for which the identity of the names is an isomorphism of the face lattices. Two elements of Real(v) are equivalent if the identity of the names is a projective isomorphism between them. Cls(v) is the set of the classes, and cl(w) is the class of w. FaceAs(G, w, e) says that the points w_{e(i)} are the different vertices of one face of w, and that an injective linear map carries each (1, G_i) to a positive multiple of (1, w_{e(i)}). The file only defines FaceAs.

face_iff. An affine function on R^d is the same as a linear form on R x R^d restricted to the vectors (1, y). This is the lemma of the same name on polytopes with finitely many facets.
proj_refl. The identity with all factors 1.
proj_symm. If g(1, v_i) = k_i*(1, w_{sigma(i)}), then g^-1(1, w_j) = k_i^-1*(1, v_i) with i = sigma^-1(j).
proj_trans. If g and g' are the maps for u, v and for v, w, then g'(g(1, u_i)) = k_i*k'_{sigma(i)}*(1, w_{tau(sigma(i))}), and the factors are positive.
comb_symm, comb_trans. The definition is an equivalence for every set Z. For the inverse one applies it to sigma^-1(Z), and for the composition one applies it twice.
cl_eq. Equality of classes is equivalence of their representatives, because the relation is an equivalence relation by proj_refl, proj_symm and proj_trans.
poly_rename, face_rename. If the names of a polytope w are changed by a bijection sigma, the set of points is the same, and convex independence stays. The same affine functions give the faces, so Z is a face of the renamed family if and only if sigma(Z) is a face of w.
all_names. Let w be a polytope and sigma an isomorphism of the face lattices from v to w. Put w'_x = w_{sigma(x)}. This is a polytope with the names of v by poly_rename. For each Z, Z is a face of v if and only if sigma(Z) is a face of w, that is, if and only if Z is a face of w'. So w' is in Real(v). By cl_eq, u and w' are in one class if and only if the identity is a projective isomorphism from u to w'. As w'_x = w_{sigma(x)}, this says exactly that sigma is a projective isomorphism from u to w.

The other results of the file.
Definitions for realization spaces of polytopes with prescribed faces.

"every realization" and "some realization" of a class give the same restriction relation; a class has at most one restriction to a marked face. Each proof is a composition of linear maps with positive factors.

Notes on the statements. A TYPE OF d-POLYTOPE WITH NAMES is given by one realization v : V → ℝ^d (V finite, `IsPolytope v`). `Real v` = all polytopes w : V → ℝ^d with the same face lattice by the identity of V. A realization whose vertices have other names κ is one of these after renaming (`all_names`). M(v) is `Cls v`: `Real v` modulo projective maps that are defined on the polytope and keep the names. Reflections are allowed. `Cls0 v`: the same with the names forgotten (any bijection of the vertices). `Over c L`: SOME realization in the class c has all coordinates in the subfield L of ℝ. `Basic S`: S is the set of the real solutions of finitely many polynomial equations and strict inequalities over ℚ. It can be empty. `FaceAs G w e`: the points w (e i) are the vertices of one face of w, each listed once, and an injective linear map carries (1, G i) to a POSITIVE multiple of (1, w (e i)). For G in the plane and w in ℝ^4 this is `PT4.Face.FaceProj` (`faceAs_faceProj`, by definition). `Restr v e c G`: EVERY realization in the class c has the face e projectively equal to G. This is the statement "rho_e(c) = class of G". A map from S to M(F) that is regular over ℚ is given by a family G y (y in S) of polytopes of ONE type whose coordinates are quotients of polynomials over ℚ without zeros of the denominators on S. In G1 the marked faces are pairwise disjoint; they are polygons (r = 2) or facets (r = 3).

=== STATEMENTS
* face_iff : For every index set V, every d, every family v of points of R^d and every set Z of names: Z is a face of v (there are b in R and a in R^d with b + a.v_i >= 0 for all i and Z = {i : b + a.v_i = 0}) if and only if there is a linear form f on R x R^d with f(1, v_i) >= 0 for all i and Z = {i : f(1, v_i) = 0}.
  Reader verdict: FAITHFUL
* proj_symm : Let v, w be families of points of R^d with index sets V, W and sigma: V -> W a bijection. If sigma is a projective isomorphism from v to w (a linear bijection of R x R^d carries each (1, v_i) to a positive multiple of (1, w_{sigma(i)})), then the inverse of sigma is a projective isomorphism from w to v.
  Reader verdict: FAITHFUL
* proj_trans : Let u, v, w be families of points of R^d with index sets U, V, W and sigma: U -> V, tau: V -> W bijections. If sigma is a projective isomorphism from u to v and tau is one from v to w, then the composition (first sigma, then tau) is a projective isomorphism from u to w.
  Reader verdict: FAITHFUL
* comb_symm : Let v, w be families of points of R^d with index sets V, W and sigma: V -> W a bijection. If sigma carries faces to faces in both directions (for every set Z, Z is a face of v if and only if sigma(Z) is a face of w), then the inverse of sigma has this property from w to v.
  Reader verdict: FAITHFUL
* comb_trans : Let u, v, w be families of points of R^d with index sets U, V, W and sigma: U -> V, tau: V -> W bijections. If sigma is an isomorphism of the faces from u to v (for every set Z, Z is a face of u if and only if sigma(Z) is a face of v) and tau is one from v to w, then the composition (first sigma, then tau) is one from u to w.
  Reader verdict: FAITHFUL
* all_names : Let v be a family of points of R^d with names V, let w be a polytope in R^d with names in a set K, and let sigma: V -> K be a bijection such that for every set Z of names, Z is a face of v if and only if sigma(Z) is a face of w. Then there is an element w' of Real(v) (a polytope with the names V that has the same faces as v) with w'_x = w_{sigma(x)} for all x, such that for every u in Real(v): u and w' are in the same projective class (with the identity on the names) if and only if sigma is a projective isomorphism from u to w. (It is not assumed that v is a polytope or that V is finite.)
  Reader verdict: FAITHFUL
* Real, Cls, cl, Cls0, Over, FaceAs, Restr, Basic, Reg, SameType, RegFam, Carries, Homeo, Biregular, Input, G2Gen, restr_iff, unique : Words. A d-polytope is given by the finite list of its vertices: points v_i of R^d in convex position (each point is a vertex, no point twice) that span R^d affinely; the vertices have names i in V. A face is the set of the vertices where an affine form that is >= 0 on all of them is 0; a facet is a maximal face that is not the whole polytope. A realization of v is a d-polytope w with the same names and the same faces. Two realizations are in one class if a projective map that is defined on the first (positive factors) carries each vertex to the vertex with the same name; reflections are allowed. M(v) is the set of the classes with the quotient topology. A class is over a subfield L of R if SOME member has all coordinates in L. A basic set over Q is the set of the real points at which finitely many polynomials over Q are 0 and finitely many are > 0; it can be empty. Regular over Q: one quotient of two polynomials over Q whose denominator has no zero on the set. Definitions for realization spaces with marked faces, and elementary facts on them. `Real v`: the realizations of v. `Cls v`: M(v); `cl w`: the class of w; `Cls0 v`: the classes with the names forgotten. `Over c L`: the class c is over L. `FaceAs G w e`: the list e of vertices is injective, it is the vertex set of a face of w, and an injective linear map carries each (1,G_i) to a positive multiple of (1,w_e(i)); so the face is projectively G. `Restr v e c G`: the face e is projectively G in EVERY realization in the class c.
* face_move : The forms can be moved by a map that carries the points to positive multiples of points
* proj_comb : a projective image has the same faces
* move : a projective map with names carries marked faces to marked faces
* source : a projective image of G serves as well
-/

/-! # Restriction: defs

An extract: this file holds only the declarations that the theorems of this repository use. -/

open MvPolynomial

namespace PT4.G

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-- a face is the zero set of a linear form on ℝ × ℝ^d that is ≥ 0 on the points -/
theorem face_iff {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) :
    IsFace v Z ↔ ∃ f : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ, (∀ i, 0 ≤ f (1, v i)) ∧ Z = {i | f (1, v i) = 0} := PT4Fin.face_iff v Z

/-- the forms can be moved by a map that carries the points to positive multiples of points -/
theorem face_move {V : Type} {d d' : ℕ} {v : V → Fin d → ℝ} {w : V → Fin d' → ℝ} (g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d' → ℝ))) (k : V → ℝ)
    (h : ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w i) : ℝ × (Fin d' → ℝ))) {Z : Set V} (hZ : IsFace w Z) : IsFace v Z := by
  obtain ⟨f, h1, h2⟩ := (face_iff w Z).1 hZ
  have e : ∀ i, (f ∘ₗ g) (1, v i) = k i * f (1, w i) := fun i => by
    show f (g (1, v i)) = _
    rw [(h i).2, map_smul, smul_eq_mul]
  refine (face_iff v Z).2 ⟨f ∘ₗ g, fun i => by rw [e]; exact mul_nonneg (h i).1.le (h1 i), ?_⟩
  rw [h2]; ext i
  simp only [Set.mem_ofPred_eq, e, mul_eq_zero, (h i).1.ne', false_or]

/-! ## 1. Realizations and classes -/
/-- the realizations, with the names V, of the type of v -/
def Real {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V)}

instance {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : TopologicalSpace (Real v) := inferInstanceAs (TopologicalSpace {w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V)})

theorem proj_refl {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : IsProjIso v v (Equiv.refl V) :=
  ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, by simp⟩⟩

theorem proj_symm {V W : Type} {d : ℕ} {v : V → Fin d → ℝ} {w : W → Fin d → ℝ} {σ : V ≃ W} (h : IsProjIso v w σ) : IsProjIso w v σ.symm := by
  obtain ⟨g, k, hg⟩ := h
  refine ⟨g.symm, fun j => (k (σ.symm j))⁻¹, fun j => ⟨inv_pos.2 (hg _).1, ?_⟩⟩
  have h1 := (hg (σ.symm j)).2
  rw [σ.apply_symm_apply] at h1
  rw [LinearEquiv.symm_apply_eq, map_smul, h1, smul_smul, inv_mul_cancel₀ (hg _).1.ne', one_smul]

theorem proj_trans {U V W : Type} {d : ℕ} {u : U → Fin d → ℝ} {v : V → Fin d → ℝ} {w : W → Fin d → ℝ} {σ : U ≃ V} {τ : V ≃ W}
    (h : IsProjIso u v σ) (h' : IsProjIso v w τ) : IsProjIso u w (σ.trans τ) := by
  obtain ⟨g, k, hg⟩ := h
  obtain ⟨g', k', hg'⟩ := h'
  refine ⟨g.trans g', fun i => k i * k' (σ i), fun i => ⟨mul_pos (hg i).1 (hg' _).1, ?_⟩⟩
  rw [LinearEquiv.trans_apply, (hg i).2, map_smul, (hg' _).2, smul_smul]
  rfl

theorem comb_refl {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : IsCombIso v v (Equiv.refl V) := fun Z => by simp

theorem comb_symm {V W : Type} {d : ℕ} {v : V → Fin d → ℝ} {w : W → Fin d → ℝ} {σ : V ≃ W} (h : IsCombIso v w σ) : IsCombIso w v σ.symm := fun Z => by
  rw [h (σ.symm '' Z), ← Set.image_comp]; simp

theorem comb_trans {U V W : Type} {d : ℕ} {u : U → Fin d → ℝ} {v : V → Fin d → ℝ} {w : W → Fin d → ℝ} {σ : U ≃ V} {τ : V ≃ W}
    (h : IsCombIso u v σ) (h' : IsCombIso v w τ) : IsCombIso u w (σ.trans τ) := fun Z => by
  rw [h Z, h' (σ '' Z), ← Set.image_comp]; rfl

/-- a projective image has the same faces -/
theorem proj_comb {V : Type} {d : ℕ} {v w : V → Fin d → ℝ} (h : IsProjIso v w (Equiv.refl V)) : IsCombIso v w (Equiv.refl V) := by
  have h' := proj_symm h
  obtain ⟨g, k, hg⟩ := h
  obtain ⟨g', k', hg'⟩ := h'
  intro Z
  have hZ : (Equiv.refl V) '' Z = Z := by simp
  rw [hZ]
  exact ⟨face_move g'.toLinearMap k' hg', face_move g.toLinearMap k hg⟩

/-- projectively equivalent with names -/
def setoid {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Setoid (Real v) where
  r w w' := IsProjIso w.1 w'.1 (Equiv.refl V)
  iseqv := ⟨fun w => proj_refl w.1, fun h => proj_symm h, fun h h' => proj_trans h h'⟩

/-- M(v): the space of the projective classes with names, with the quotient topology -/
def Cls {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quotient (setoid v)

instance {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : TopologicalSpace (Cls v) := inferInstanceAs (TopologicalSpace (Quotient (setoid v)))

/-- the class of a realization -/
def cl {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Real v) : Cls v := Quotient.mk (setoid v) w

/-- projectively equivalent by any bijection of the vertices -/
def setoid0 {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Setoid (Real v) where
  r w w' := PU6.ProjEquiv w.1 w'.1
  iseqv := ⟨fun w => ⟨_, proj_refl w.1⟩, fun ⟨_, h⟩ => ⟨_, proj_symm h⟩, fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, proj_trans h h'⟩⟩

/-- M'(v): the classes with the names forgotten -/
def Cls0 {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quotient (setoid0 v)

/-- the class c has a realization with all coordinates in L -/
def Over {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (c : Cls v) (L : Subfield ℝ) : Prop := ∃ w : Real v, cl w = c ∧ ∀ x i, w.1 x i ∈ L

/-- the identity is the only automorphism of the face lattice -/
def NoSym {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop := ∀ σ : V ≃ V, IsCombIso v v σ → σ = Equiv.refl V

theorem cl_eq {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {w w' : Real v} : cl w = cl w' ↔ IsProjIso w.1 w'.1 (Equiv.refl V) := Quotient.eq (r := setoid v)

theorem cl_surj {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (c : Cls v) : ∃ w, cl w = c := Quotient.exists_rep c

/-- the given realization -/
def base {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) : Real v := ⟨v, hv, comb_refl v⟩

/-- renaming the vertices -/
theorem poly_rename {V κ : Type} {d : ℕ} {w : κ → Fin d → ℝ} (hw : IsPolytope w) (σ : V ≃ κ) : IsPolytope fun x => w (σ x) := by
  refine ⟨?_, hw.2.comp_embedding σ.toEmbedding⟩
  have h : Set.range (fun x => w (σ x)) = Set.range w := σ.surjective.range_comp w
  rw [h]; exact hw.1

theorem face_rename {V κ : Type} {d : ℕ} (w : κ → Fin d → ℝ) (σ : V ≃ κ) (Z : Set V) : IsFace (fun x => w (σ x)) Z ↔ IsFace w (σ '' Z) := by
  constructor
  · rintro ⟨b, a, h1, h2⟩
    refine ⟨b, a, fun i => by simpa using h1 (σ.symm i), ?_⟩
    ext i
    rw [σ.image_eq_preimage_symm, h2]; simp
  · rintro ⟨b, a, h1, h2⟩
    refine ⟨b, a, fun i => h1 _, ?_⟩
    have h3 : Z = σ ⁻¹' (σ '' Z) := (σ.injective.preimage_image Z).symm
    rw [h3, h2]; rfl

/-- ALL NAMES: each polytope w, with any isomorphism σ of the face lattice of v onto that of w, is a realization in the sense of `Real v` -/
theorem all_names {V κ : Type} {d : ℕ} {v : V → Fin d → ℝ} {w : κ → Fin d → ℝ} (hw : IsPolytope w) {σ : V ≃ κ} (hσ : IsCombIso v w σ) :
    ∃ w' : Real v, (∀ x, w'.1 x = w (σ x)) ∧ ∀ u : Real v, cl u = cl w' ↔ IsProjIso u.1 w σ := by
  refine ⟨⟨fun x => w (σ x), poly_rename hw σ, fun Z => ?_⟩, fun x => rfl, fun u => ?_⟩
  · rw [hσ Z, face_rename]; simp
  · exact cl_eq

/-! ## 2. Marked faces and the restriction map -/
/-- the points w (e i) are the vertices of one face of w, and a projective map carries G to this face, vertex by vertex -/
def FaceAs {I V : Type} {r d : ℕ} (G : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) : Prop :=
  Function.Injective e ∧ IsFace w (Set.range e) ∧
    ∃ (φ : (ℝ × (Fin r → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) (c : I → ℝ), Function.Injective φ ∧
      ∀ i, 0 < c i ∧ φ (1, G i) = c i • ((1, w (e i)) : ℝ × (Fin d → ℝ))

/-- THE RESTRICTION: the marked face e is projectively G in every realization of the class c -/
def Restr {I V : Type} {r d : ℕ} (v : V → Fin d → ℝ) (e : I → V) (c : Cls v) (G : I → Fin r → ℝ) : Prop := ∀ w : Real v, cl w = c → FaceAs G w.1 e

/-- a projective map with names carries marked faces to marked faces -/
theorem FaceAs.move {I V : Type} {r d : ℕ} {G : I → Fin r → ℝ} {w w' : V → Fin d → ℝ} {e : I → V} (h : FaceAs G w e)
    (hw : IsProjIso w w' (Equiv.refl V)) : FaceAs G w' e := by
  obtain ⟨h1, h2, φ, c, h3, h4⟩ := h
  have h5 := (proj_comb hw (Set.range e)).1 h2
  obtain ⟨g, k, hg⟩ := hw
  refine ⟨h1, by simpa using h5, g.toLinearMap ∘ₗ φ, fun i => c i * k (e i), g.injective.comp h3, fun i => ⟨mul_pos (h4 i).1 (hg _).1, ?_⟩⟩
  show g (φ (1, G i)) = _
  rw [(h4 i).2, map_smul, (hg _).2, smul_smul]; rfl

/-- a projective image of G serves as well -/
theorem FaceAs.source {I V : Type} {r d : ℕ} {G G' : I → Fin r → ℝ} {w : V → Fin d → ℝ} {e : I → V} (h : FaceAs G w e)
    (hG : IsProjIso G' G (Equiv.refl I)) : FaceAs G' w e := by
  obtain ⟨h1, h2, φ, c, h3, h4⟩ := h
  obtain ⟨g, k, hg⟩ := hG
  refine ⟨h1, h2, φ ∘ₗ g.toLinearMap, fun i => k i * c i, h3.comp g.injective, fun i => ⟨mul_pos (hg i).1 (h4 i).1, ?_⟩⟩
  show φ (g (1, G' i)) = _
  rw [(hg i).2, map_smul]
  show k i • φ (1, G i) = _
  rw [(h4 i).2, smul_smul]

/-- one realization of the class is enough -/
theorem restr_iff {I V : Type} {r d : ℕ} {v : V → Fin d → ℝ} {e : I → V} {G : I → Fin r → ℝ} (w : Real v) : Restr v e (cl w) G ↔ FaceAs G w.1 e :=
  ⟨fun h => h w rfl, fun h _ hu => h.move (cl_eq.1 hu.symm)⟩

/-- the marked face determines G up to a projective map: the restriction is a map -/
theorem FaceAs.unique {I V : Type} {r d : ℕ} {G G' : I → Fin r → ℝ} {w : V → Fin d → ℝ} {e : I → V} (h : FaceAs G w e) (h' : FaceAs G' w e)
    (hG : IsPolytope G) (hG' : IsPolytope G') : IsProjIso G G' (Equiv.refl I) := by
  obtain ⟨_, _, φ, c, h3, h4⟩ := h
  obtain ⟨_, _, φ', c', h3', h4'⟩ := h'
  have s := PT4Fin.span_of_affine G hG.1
  have s' := PT4Fin.span_of_affine G' hG'.1
  have key : ∀ i, φ (1, G i) = (c i / c' i) • φ' (1, G' i) := fun i => by
    rw [(h4 i).2, (h4' i).2, smul_smul, div_mul_cancel₀ _ (h4' i).1.ne']
  have hr : LinearMap.range φ = LinearMap.range φ' := by
    apply le_antisymm
    · rw [LinearMap.range_eq_map, ← s, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨(c i / c' i) • (1, G' i), by rw [map_smul]; exact (key i).symm⟩
    · rw [LinearMap.range_eq_map, ← s', Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨(c' i / c i) • (1, G i), ?_⟩
      rw [map_smul, key, smul_smul, div_mul_div_comm, mul_comm (c' i), div_self (mul_pos (h4 i).1 (h4' i).1).ne', one_smul]
  let g := (LinearEquiv.ofInjective φ h3).trans ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective φ' h3').symm)
  refine ⟨g, fun i => c i / c' i, fun i => ⟨div_pos (h4 i).1 (h4' i).1, ?_⟩⟩
  apply h3'
  have h5 : ∀ x, φ' (g x) = φ x := fun x => by
    have := LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective φ' h3') ((LinearEquiv.ofEq _ _ hr) (LinearEquiv.ofInjective φ h3 x))
    exact congrArg Subtype.val this
  rw [h5, map_smul]; exact key i

/-! ## 3. Basic sets and regular maps over ℚ -/
/-- S is the set of the real solutions of finitely many polynomial equations and strict inequalities with rational coefficients -/
def Basic {ν : Type} (S : Set (ν → ℝ)) : Prop :=
  ∃ E P : Finset (MvPolynomial ν ℚ), S = {x | (∀ f ∈ E, aeval x f = 0) ∧ ∀ f ∈ P, 0 < aeval x f}

/-- f is one quotient of two polynomials over ℚ in the coordinates co, and the denominator has no zero -/
def Reg {X ν : Type} (co : X → ν → ℝ) (f : X → ℝ) : Prop := ∃ p q : MvPolynomial ν ℚ, ∀ x, aeval (co x) q ≠ 0 ∧ f x = aeval (co x) p / aeval (co x) q

/-- the coordinates of a realization in one list -/
def coord {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Real v) : V × Fin d → ℝ := fun p => w.1 p.1 p.2

/-- a family of polytopes with one face lattice (names I) -/
def SameType {X I : Type} {r : ℕ} (G : X → I → Fin r → ℝ) : Prop := (∀ y, IsPolytope (G y)) ∧ ∀ y z, IsCombIso (G y) (G z) (Equiv.refl I)

/-- a map from S to M(F), regular over ℚ, given by representatives -/
def RegFam {ν I : Type} {S : Set (ν → ℝ)} {r : ℕ} (G : S → I → Fin r → ℝ) : Prop := SameType G ∧ ∀ i a, Reg (Subtype.val : S → ν → ℝ) fun y => G y i a

/-! ## 4. The three forms of "the restriction map of v is the map G on S" -/
/-- FORM 1 (bijection with fields): Θ : M(v) → S is a bijection, a class is over L exactly if its point of S is over L, and the marked face number j is
projectively G j (Θ c) in every realization of the class c -/
def Carries {V ν J : Type} {I : J → Type} {r : J → ℕ} {d : ℕ} (v : V → Fin d → ℝ) (e : ∀ j, I j → V) (S : Set (ν → ℝ))
    (G : ∀ j, S → I j → Fin (r j) → ℝ) (Θ : Cls v ≃ S) : Prop :=
  (∀ c L, Over c L ↔ ∀ n, (Θ c).1 n ∈ L) ∧ ∀ j c, Restr v (e j) c (G j (Θ c))

/-- the bijection is a homeomorphism -/
def Homeo {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : Cls v ≃ S) : Prop := Continuous Θ ∧ Continuous Θ.symm

/-- the bijection is regular over ℚ in both directions: the point Θ(class of w) is regular in the coordinates of w, and there is a section
y ↦ W y (a realization in the class of y) whose coordinates are regular on S -/
def Biregular {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : Cls v ≃ S) : Prop :=
  (∀ n, Reg (coord (v := v)) fun w => (Θ (cl w)).1 n) ∧
    ∃ W : S → Real v, (∀ y, cl (W y) = Θ.symm y) ∧ ∀ x i, Reg (Subtype.val : S → ν → ℝ) fun y => (W y).1 x i

/-! ## 5. G1: which restriction maps occur -/
/-- the input of G1: a non-empty basic set S, finitely many face types I j of dimension r j, and for each j a map S → M(I j) that is regular over ℚ -/
structure Input (R : ℕ → Prop) {ν J : Type} {I : J → Type} {r : J → ℕ} (S : Set (ν → ℝ)) (G : ∀ j, S → I j → Fin (r j) → ℝ) : Prop where
  finν : Finite ν
  finJ : Finite J
  finI : ∀ j, Finite (I j)
  dim : ∀ j, R (r j)
  basic : Basic S
  ne : S.Nonempty
  fam : ∀ j, RegFam (G j)

/-- the marked faces have no common vertex -/
def Apart {V J : Type} {I : J → Type} (e : ∀ j, I j → V) : Prop := ∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))

/-! ## 6. G2: nothing else occurs -/
/-- The statement for the dimension d: for each d-polytope v with finitely many marked faces (F j is the shape of the face e j in v) there are a non-empty
basic set S and regular families G j on S such that the restriction map of v is the map G on S -/
def G2Gen (d : ℕ) (X : ∀ {V ν : Type} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)}, (Cls v ≃ S) → Prop) : Prop :=
  ∀ (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v →
    ∀ (J : Type) [Finite J] (I : J → Type) (r : J → ℕ) (F : ∀ j, I j → Fin (r j) → ℝ) (e : ∀ j, I j → V),
      (∀ j, IsPolytope (F j)) → (∀ j, FaceAs (F j) v (e j)) →
      ∃ (ν : Type) (S : Set (ν → ℝ)) (G : ∀ j, S → I j → Fin (r j) → ℝ) (Θ : Cls v ≃ S), Input (fun _ => True) S G ∧ Carries v e S G Θ ∧ X Θ

end PT4.G
