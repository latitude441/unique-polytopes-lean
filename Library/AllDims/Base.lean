/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Map

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file holds the facts on pyramids that are behind Lemma 2.1 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization"; it does not state that lemma itself.

Objects. Polytope, face and projective isomorphism are meant for labelled point families v : V -> R^d: a polytope spans R^d affinely and is convexly independent; a set Z of labels is a face if it is the zero set, on the labels, of an affine function that is >= 0 at all points; a projective isomorphism along a bijection s of the labels is a linear bijection of R x R^d that carries (1, v_i) to a positive multiple of (1, w_{s(i)}). A combinatorial isomorphism along s carries faces to faces in both directions. The type of the realizations of v is the set of all polytopes w with the same labels, in the same dimension, for which the identity of the labels is a combinatorial isomorphism. The pyramid pyr(v) over v : V -> R^d has the labels V and one more label "none". Its points in R^(d+1) are (v_i, 0) and the apex (0, 1). FaceAs G w e means: the map e of the labels of G to the labels of w is injective, its range is a face of w, and there are an injective linear map phi : R x R^r -> R x R^D and numbers c_i > 0 with phi(1, G_i) = c_i (1, w_{e(i)}).

faceAs_pyr. Let up(t, x) = (t, (x, 0)). This is linear and injective, and it carries (1, v_i) to (1, (v_i, 0)). The last coordinate is 0 at the old points and 1 at the apex, so the old labels form a face.

baseForm. If FaceAs G w some holds, the face condition gives a linear form T on R x R^D that is 0 at all (1, w_i), i in V, and positive at (1, apex).

faces_pyr. Let Z be a set of labels of w. If Z is a face with the form f >= 0, then f composed with phi has the value c_i f(1, w_i) at (1, G_i), so it is >= 0 with the zero set Z without the apex. Conversely let g be a form of the face Z' = Z without the apex, of G. The injective map phi has a linear left inverse q. The form g composed with q has the value c_i^{-1} g(1, G_i) at (1, w_i). Put m = 0 if the apex is in Z and m = 1 if not. Add the multiple of T that makes the value at the apex equal to m. As T is 0 at the old points, the values there do not change. The new form is >= 0 at all points and its zero set is Z.

comb_pyr. By faces_pyr on both sides, Z is a face of w iff Z without the apex is a face of G iff it is a face of G' iff Z is a face of w'.

pyr_base. Let v be a polytope with finitely many labels, and let w be any realization of pyr(v). The old labels form a face of pyr(v) (faceAs_pyr), so they form a face of w. Let T be its form; T is 0 at the old points of w and positive at the apex. V is not empty, since the points of v span R^d affinely. Write T(1, x) = b + sum_j a_j x_j. Not all a_j are 0: otherwise T would have the same value b at an old point and at the apex. Choose k with a_k not 0. Let D be the map that forgets the coordinate number k. On ker T it is injective, because a_k is not 0 and the coordinate k is determined by the others; both spaces have the dimension d + 1; so D restricts to a bijection of ker T onto R x R^d. Let phi be the inverse, a map into ker T. Let G_i be w_i without the coordinate k. Then phi(1, G_i) = (1, w_i), so FaceAs G w some holds. By the lemma on faces of a face, Z is a face of v iff it is a face of G. The vectors (1, G_i) span R x R^d: if a form g is 0 on all of them, then g composed with D minus a suitable multiple of T is 0 at all vectors (1, w_x), which span; so it is 0, and evaluation at phi(z) gives g = 0. The points of G are convexly independent since each single label is a face of v, so of G. So G is a realization of v. The affine map A with phi(1, x) = (1, A(x)) is injective with the range {b + a.x = 0}, and carries G_i to w_i. The base is a facet: it is a proper face, and a face that contains all old labels is the base or everything.

base_exists. This is the last part of pyr_base.

split. Let G be a polytope and FaceAs G w some, with w in R^(d+1). Let phi, c be the map and the factors, T the form of the base. T composed with phi is 0, because it is 0 at the spanning vectors (1, G_i). The linear map (z, t) -> phi(z) + t (1, apex) from (R x R^d) x R to R x R^(d+1) is injective: if the image is 0, then T gives t T(1, apex) = 0, so t = 0, and then z = 0. Both spaces have the dimension d + 2, so it is bijective. It carries ((1, G_i), 0) to c_i (1, w_i) and (0, 1) to (1, apex).

proj_up. Let g, k be the projective isomorphism of the bases along s, and let F, F' be the bijections of split for w and w', with factors c, c'. The composition of F^{-1}, of (g, identity) and of F' is a linear bijection. It carries (1, apex) to (1, apex'), and (1, w_i) to c_i^{-1} k_i c'_{s(i)} (1, w'_{s(i)}). All factors are positive.

The other results of the file.
The pyramid over a polytope has the same projective classes as its base, with names and without names, in every dimension.

v : V → ℝ^d is a polytope, pyr v : V + {none} → ℝ^(d+1) has the points (v_i, 0) and the apex (0, .., 0, 1). For a polytope w with these names write w_i for the vector (1, w_i) in ℝ × ℝ^(d+1).
(1) `faces_pyr`: let the base be a face of w, T its form (0 at the base, > 0 at the apex). A form on the base extends to the whole space, and a multiple of T gives any value at the apex. So Z is a face of w exactly if Z without the apex is a face of the base. So the pyramids over two realizations of v have one face lattice.
(2) (A) `pyr_base`: let w be any realization of pyr v. The base is a face, so T exists. T is not constant on the points, so its coefficient at some coordinate k is not 0; then the hyperplane T = 0 is mapped onto ℝ^d by "leave out the coordinate k", bijectively. Let G be the image of the base. The faces of G are the faces of w in the base, so the faces of v. G spans: a form that is 0 on G gives a form on ℝ × ℝ^(d+1) that is 0 on the base; minus a multiple of T it is 0 at the apex too, so it is 0.
(3) (B) `proj_up`, `proj_down`: ℝ × ℝ^(d+1) is the direct sum of the span of the base and the line of the apex. A linear map of the bases with positive factors extends by apex ↦ apex. A map of the pyramids that carries apex to apex carries the span of the base to the span of the base.
(4) (C) `projEquiv_iff`: let a projective map g of w onto w' carry the apex to a vertex q that is not the apex p of w'. Then w' has two forms: T', 0 at all vertices but p, and T'', 0 at all vertices but q (T'' is the form of the base of w, moved by g). The linear map z ↦ z + (T' z / T' p)(q - p) + (T'' z / T'' q)(p - q) exchanges p and q and fixes all other vertices. After g it gives a map that carries apex to apex; use (3). So (C) holds for ALL v, also if v is itself a pyramid.
(5) `restr_bijective`: by (2) and (3) the restriction to the base, M(pyr v) → M(v), is a bijection. `over_pyr`: in (2) the coordinates of G are coordinates of w.
(6) `faceAs_iff`: a list e of old names is a face of w of the shape F exactly if it is a face of G of the shape F (compose the linear maps; the range of the map of F lies in the span of the base).

Notes on the statements. `Real (pyr v)` is the set of ALL polytopes in ℝ^(d+1) with the names V + {none} and the face lattice of pyr v; `pyr_base_names` says the same for all other names. (A) is stated with an affine map A : ℝ^d → ℝ^(d+1) and a hyperplane, not in homogeneous form. "Corresponding classes" is `pyrCls`, which is the restriction map to the base. The projective maps can reverse the orientation, as in all files of this library. Every statement is for every realization. d = 0 is allowed; V is finite. NOT SAID: anything on bipyramids, prisms or joins. No cited theorem, no table, no computer search.

=== STATEMENTS
* faceAs_pyr : For every type V, every natural number d and every v : V -> R^d (no polytope hypothesis), FaceAs v (pyr v) some holds: the inclusion "some" of V into V with the extra label "none" is injective, the old labels form a face of the pyramid pyr(v), and there are an injective linear map phi : R x R^d -> R x R^(d+1) and numbers c_i > 0 with phi(1, v_i) = c_i (1, pyr(v)_i) for all i in V.
  Reader verdict: FAITHFUL
* faces_pyr : Let G : V -> R^d and w : Option V -> R^D with FaceAs G w some (d and D arbitrary, no polytope hypothesis). For every set Z of labels in Option V: Z is a face of w if and only if the set of the i in V with some i in Z is a face of G.
  Reader verdict: FAITHFUL
* comb_pyr : Let G, G' : V -> R^d and w, w' : Option V -> R^D with FaceAs G w some and FaceAs G' w' some. If the identity of V is a combinatorial isomorphism from G to G' (Z is a face of G iff Z is a face of G', for all Z), then the identity of Option V is a combinatorial isomorphism from w to w'.
  Reader verdict: FAITHFUL
* base_exists : Let V be finite and v : V -> R^d a polytope. For every realization w of the pyramid pyr(v), that is, every polytope w : Option V -> R^(d+1) with the same faces (as label sets) as pyr(v), there is a realization G of v (a polytope G : V -> R^d with the same faces as v) with FaceAs G w some.
  Reader verdict: FAITHFUL
* split : Let G : V -> R^d be a polytope and w : Option V -> R^(d+1) with FaceAs G w some. Then there are a linear bijection F from (R x R^d) x R onto R x R^(d+1) and numbers c_i, i in V, with c_i > 0 and F((1, G_i), 0) = c_i (1, w_(some i)) for all i in V, and F(0, 1) = (1, w_none).
  Reader verdict: FAITHFUL
* proj_up : Let G : V -> R^d and G' : V' -> R^d be polytopes, let w : Option V -> R^(d+1) and w' : Option V' -> R^(d+1) with FaceAs G w some and FaceAs G' w' some, and let s : V -> V' be a bijection. If there is a projective isomorphism of G onto G' along s, then there is a projective isomorphism of w onto w' along the bijection of Option V onto Option V' that is s on V and carries none to none.
  Reader verdict: FAITHFUL
* pyr, poly_pyr, pyr_base, proj_iff, apex_swap, projEquiv_iff, restr_bijective, pyrCls, pyrCls0, card_pyr : Words. A d-polytope is given by the finite list of its vertices: points v_i of R^d in convex position (each point is a vertex, no point twice) that span R^d affinely; the vertices have names i in V. A face is the set of the vertices where an affine form that is >= 0 on all of them is 0. A realization of v is a d-polytope w with the same names and the same faces. Two realizations are in one class WITH NAMES if a projective map that is defined on the whole first polytope (positive factors) carries each vertex to the vertex with the same name; in one class WITHOUT NAMES if a projective map that is defined on the whole first polytope carries its vertices to those of the other in some matching. Reflections are allowed. A class is over a subfield L of R if SOME member has all coordinates in L. An algebraic polygon is a convex polygon in R^2 with real algebraic coordinates. "A list e of vertices is a face, projectively equivalent to F" means: e has each vertex once, its vertices are the vertex set of a face, and an injective linear map carries each (1,F_i) to a positive multiple of (1,w_e(i)). The pyramid over v: the points (v_i, 0) of R^(d+1) and one new point, the apex (0,..,0,1), with the new name `none`. Let v be a d-polytope, for any d >= 0. (A) `pyr_base`: let w be ANY (d+1)-polytope with the names and the faces of the pyramid over v. Then the old points of w lie in a hyperplane and are a facet of w, the apex is outside, and there is an affine injective map A of R^d onto the hyperplane and a realization G of v with A(G_i) = w_i for all old names i; G is w without one coordinate.
* proj_down : a projective map of the pyramids that keeps the apex restricts to the bases
-/

/-! # All dims: base

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4.G

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-! ## 1. The pyramid -/
/-- THE PYRAMID over v: the names V and one more name `none`; the old points in the hyperplane x_last = 0, the apex (0, .., 0, 1) -/
def pyr {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Option V → Fin (d + 1) → ℝ
  | none => Fin.snoc (α := fun _ => ℝ) 0 1
  | some i => Fin.snoc (α := fun _ => ℝ) (v i) 0

/-- the hyperplane x_last = 0 -/
def up (d : ℕ) : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin (d + 1) → ℝ)) where
  toFun z := (z.1, Fin.snoc (α := fun _ => ℝ) z.2 0)
  map_add' z z' := by
    refine Prod.ext rfl (funext fun j => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  map_smul' t z := by
    refine Prod.ext rfl (funext fun j => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

/-- the last coordinate -/
def lastc (d : ℕ) : (ℝ × (Fin (d + 1) → ℝ)) →ₗ[ℝ] ℝ := LinearMap.proj (Fin.last d) ∘ₗ LinearMap.snd ℝ ℝ (Fin (d + 1) → ℝ)

theorem up_inj (d : ℕ) : Function.Injective (up d) := by
  intro z z' h
  have h1 : z.1 = z'.1 := congrArg (fun p : ℝ × (Fin (d + 1) → ℝ) => p.1) h
  have h2 : (Fin.snoc (α := fun _ => ℝ) z.2 0 : Fin (d + 1) → ℝ) = Fin.snoc (α := fun _ => ℝ) z'.2 0 := congrArg (fun p : ℝ × (Fin (d + 1) → ℝ) => p.2) h
  refine Prod.ext h1 (funext fun j => ?_)
  have := congrFun h2 j.castSucc
  simpa using this

theorem up_pt {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (i : V) : up d (1, v i) = (1, pyr v (some i)) := rfl

theorem last_some {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (i : V) : lastc d (1, pyr v (some i)) = 0 := by simp [lastc, pyr]

theorem last_none {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : lastc d (1, pyr v none) = 1 := by simp [lastc, pyr]

/-- the base of the pyramid is a face, and it is v -/
theorem faceAs_pyr {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : FaceAs v (pyr v) (some : V → Option V) := by
  refine ⟨Option.some_injective V, (face_iff _ _).2 ⟨lastc d, ?_, ?_⟩, up d, fun _ => 1, up_inj d, fun i => ⟨one_pos, by rw [one_smul, up_pt]⟩⟩
  · rintro (_ | i)
    · rw [last_none]; exact zero_le_one
    · rw [last_some]
  · ext (_ | i)
    · simp only [Set.mem_range, reduceCtorEq, exists_false, Set.mem_ofPred_eq, last_none, one_ne_zero]
    · simp only [Set.mem_range, exists_eq, Set.mem_ofPred_eq, last_some, Option.some.injEq]

/-! ## 2. All polytopes whose base is a face -/
/-- the form of the base -/
theorem baseForm {V : Type} {d D : ℕ} {G : V → Fin d → ℝ} {w : Option V → Fin D → ℝ} (h : FaceAs G w (some : V → Option V)) :
    ∃ T : (ℝ × (Fin D → ℝ)) →ₗ[ℝ] ℝ, (∀ i, T (1, w (some i)) = 0) ∧ 0 < T (1, w none) := by
  obtain ⟨T, h1, h2⟩ := (face_iff w _).1 h.2.1
  refine ⟨T, fun i => ?_, lt_of_le_of_ne (h1 _) fun h0 => ?_⟩
  · have : some i ∈ {x | T (1, w x) = 0} := h2 ▸ Set.mem_range_self i
    exact this
  · have : none ∈ Set.range (some : V → Option V) := by rw [h2]; exact h0.symm
    simp at this

/-- the faces of a pyramid: Z is a face exactly if Z without the apex is a face of the base -/
theorem faces_pyr {V : Type} {d D : ℕ} {G : V → Fin d → ℝ} {w : Option V → Fin D → ℝ} (h : FaceAs G w (some : V → Option V)) (Z : Set (Option V)) :
    IsFace w Z ↔ IsFace G (some ⁻¹' Z) := by
  classical
  obtain ⟨T, T0, T1⟩ := baseForm h
  obtain ⟨-, -, φ, c, hφ, hc⟩ := h
  constructor
  · intro hZ
    obtain ⟨f, f1, f2⟩ := (face_iff w _).1 hZ
    have a1 : ∀ i, (f ∘ₗ φ) (1, G i) = c i * f (1, w (some i)) := fun i => by
      show f (φ _) = _; rw [(hc i).2, map_smul, smul_eq_mul]
    refine (face_iff G _).2 ⟨f ∘ₗ φ, fun i => by rw [a1]; exact mul_nonneg (hc i).1.le (f1 _), ?_⟩
    ext i
    rw [f2, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, a1]
    simp [(hc i).1.ne']
  · intro hZ
    obtain ⟨g, g1, g2⟩ := (face_iff G _).1 hZ
    obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hφ)
    have a1 : ∀ i, (g ∘ₗ ψ) (1, w (some i)) = (c i)⁻¹ * g (1, G i) := fun i => by
      have h1 : ((1, w (some i)) : ℝ × (Fin D → ℝ)) = (c i)⁻¹ • φ (1, G i) := by rw [(hc i).2, smul_smul, inv_mul_cancel₀ (hc i).1.ne', one_smul]
      have h2 : ψ (φ (1, G i)) = (1, G i) := LinearMap.congr_fun hψ _
      show g (ψ _) = _
      rw [h1, map_smul, h2, map_smul, smul_eq_mul]
    set m : ℝ := if none ∈ Z then 0 else 1 with hm
    set F := (g ∘ₗ ψ) + ((m - (g ∘ₗ ψ) (1, w none)) / T (1, w none)) • T with hF
    have b1 : ∀ i, F (1, w (some i)) = (c i)⁻¹ * g (1, G i) := fun i => by
      rw [hF, LinearMap.add_apply, LinearMap.smul_apply, T0, smul_zero, add_zero, a1]
    have b2 : F (1, w none) = m := by
      rw [hF, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ T1.ne']; ring
    refine (face_iff w _).2 ⟨F, ?_, ?_⟩
    · rintro (_ | i)
      · rw [b2, hm]; split_ifs <;> norm_num
      · rw [b1]; exact mul_nonneg (inv_pos.2 (hc i).1).le (g1 i)
    · ext (_ | i)
      · show none ∈ Z ↔ F (1, w none) = 0
        rw [b2, hm]; split_ifs with q <;> simp [q]
      · have : i ∈ some ⁻¹' Z ↔ g (1, G i) = 0 := by rw [g2]; rfl
        show some i ∈ Z ↔ F (1, w (some i)) = 0
        rw [b1, mul_eq_zero, ← this]
        simp [(hc i).1.ne']

/-- the pyramid over a polytope is a polytope -/
theorem poly_pyr {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) : IsPolytope (pyr v) := by
  have := Fintype.ofFinite V
  refine ⟨PT4Fin.affine_of_span _ ?_, PT4Fin.convexIndependent_of_faces _ ?_⟩
  · have hs := PT4Fin.span_of_affine v hv.1
    set W := Submodule.span ℝ (Set.range fun i => ((1, pyr v i) : ℝ × (Fin (d + 1) → ℝ))) with hW
    have a : ∀ z, up d z ∈ W := fun z => by
      have h1 : up d z ∈ Submodule.map (up d) (Submodule.span ℝ (Set.range fun i => ((1, v i) : ℝ × (Fin d → ℝ)))) := by rw [hs]; exact ⟨z, trivial, rfl⟩
      rw [Submodule.map_span] at h1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨some i, rfl⟩
    rw [eq_top_iff]
    rintro ⟨t, x⟩ -
    have e : ((t, x) : ℝ × (Fin (d + 1) → ℝ)) = up d (t - x (Fin.last d), fun j => x j.castSucc) + x (Fin.last d) • (1, pyr v none) := by
      refine Prod.ext (by simp [up]) (funext fun j => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [up, pyr]
    rw [e]
    exact W.add_mem (a _) (W.smul_mem _ (Submodule.subset_span ⟨none, rfl⟩))
  · rintro (_ | i)
    · refine (faces_pyr (faceAs_pyr v) _).2 ?_
      have : (some ⁻¹' {none} : Set V) = ∅ := by ext; simp
      rw [this]; exact PT4Fin.face_empty v
    · refine (faces_pyr (faceAs_pyr v) _).2 ?_
      have : (some ⁻¹' {some i} : Set V) = {i} := by ext; simp
      rw [this]; exact PT4Fin.face_vertex v hv.2 i

/-- pyramids over two realizations of one type are of one type -/
theorem comb_pyr {V : Type} {d D : ℕ} {G G' : V → Fin d → ℝ} {w : Option V → Fin D → ℝ} {w' : Option V → Fin D → ℝ}
    (h : FaceAs G w (some : V → Option V)) (h' : FaceAs G' w' (some : V → Option V)) (hG : IsCombIso G G' (Equiv.refl V)) :
    IsCombIso w w' (Equiv.refl (Option V)) := fun Z => by
  rw [faces_pyr h, hG]; simp [faces_pyr h']

/-- the pyramid over a realization -/
def pyrR {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (G : Real v) : Real (pyr v) :=
  ⟨pyr G.1, poly_pyr G.2.1, comb_pyr (faceAs_pyr v) (faceAs_pyr G.1) G.2.2⟩

/-! ## 3. (A) Every realization of a pyramid is a pyramid over a realization of the base -/
/-- (A) Let w be ANY polytope in ℝ^(d+1) with the face lattice of the pyramid over v (names kept). Then the old names lie in one hyperplane b + a·x = 0,
they are a facet of w, the apex is outside, and an affine bijection A of ℝ^d onto the hyperplane carries a realization G of v to the old points of w.
G is w without one coordinate (number k). -/
theorem pyr_base {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (w : Real (pyr v)) :
    ∃ (G : Real v) (k : Fin (d + 1)) (A : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ)) (b : ℝ) (a : Fin (d + 1) → ℝ),
      (∀ i j, G.1 i j = w.1 (some i) (k.succAbove j)) ∧ (∀ i, A (G.1 i) = w.1 (some i)) ∧ Function.Injective A ∧
      a ≠ 0 ∧ Set.range A = {x | b + ∑ j, a j * x j = 0} ∧ 0 < b + ∑ j, a j * w.1 none j ∧
      PT4Fin.IsFacet w.1 (Set.range (some : V → Option V)) ∧ FaceAs G.1 w.1 (some : V → Option V) := by
  classical
  have := Fintype.ofFinite V
  have hF : IsFace w.1 (Set.range (some : V → Option V)) := by simpa using (w.2.2 _).1 (faceAs_pyr v).2.1
  -- the form of the base
  obtain ⟨T, t1, t2⟩ := (face_iff w.1 _).1 hF
  have T0 : ∀ i, T (1, w.1 (some i)) = 0 := fun i => by
    have : some i ∈ {x | T (1, w.1 x) = 0} := t2 ▸ Set.mem_range_self i
    exact this
  have T1 : 0 < T (1, w.1 none) := lt_of_le_of_ne (t1 _) fun h0 => by
    have : none ∈ Set.range (some : V → Option V) := by rw [t2]; exact h0.symm
    simp at this
  -- V is not empty
  obtain ⟨i0⟩ : Nonempty V := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have hs := PT4Fin.span_of_affine v hv.1
    rw [Set.range_eq_empty, Submodule.span_empty] at hs
    have := finrank_E d
    rw [← finrank_top ℝ, ← hs, finrank_bot] at this
    omega
  have coo : ∀ t x, T (t, x) = t * T (1, 0) + ∑ j, T (0, Pi.single j 1) * x j := PU6.dual_coord T
  obtain ⟨k, hk⟩ : ∃ k : Fin (d + 1), T (0, Pi.single k 1) ≠ 0 := by
    by_contra hn
    push Not at hn
    have h1 := T0 i0
    have h2 := T1
    rw [coo] at h1 h2
    simp only [hn, zero_mul, Finset.sum_const_zero, add_zero] at h1 h2
    exact absurd h1 h2.ne'
  -- without the coordinate k the hyperplane is ℝ^d
  let δ : (ℝ × (Fin (d + 1) → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)) :=
    { toFun := fun z => (z.1, fun j => z.2 (k.succAbove j)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have δinj : Function.Injective (δ ∘ₗ (LinearMap.ker T).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨t, x⟩, hz⟩ h0
    have h1 : t = 0 := congrArg (fun p : ℝ × (Fin d → ℝ) => p.1) h0
    have h2 : (fun j => x (k.succAbove j)) = 0 := congrArg (fun p : ℝ × (Fin d → ℝ) => p.2) h0
    subst h1
    rw [LinearMap.mem_ker, coo, zero_mul, zero_add, Fin.sum_univ_succAbove _ k] at hz
    have h3 : ∀ j, x (k.succAbove j) = 0 := fun j => congrFun h2 j
    simp only [h3, mul_zero, Finset.sum_const_zero, add_zero, mul_eq_zero, hk, false_or] at hz
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨j', rfl⟩
    · exact hz
    · exact h3 j'
  have hdim : finrank ℝ (LinearMap.ker T) = finrank ℝ (ℝ × (Fin d → ℝ)) := by
    have h1 : LinearMap.range T = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro s; exact ⟨(s / T (1, w.1 none)) • (1, w.1 none), by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ T1.ne']⟩
    have h2 := LinearMap.finrank_range_add_finrank_ker T
    rw [h1, finrank_top, finrank_self, finrank_E] at h2
    rw [finrank_E]; omega
  let ε := LinearEquiv.ofInjectiveOfFinrankEq (δ ∘ₗ (LinearMap.ker T).subtype) δinj hdim
  let φ : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin (d + 1) → ℝ)) := (LinearMap.ker T).subtype ∘ₗ ε.symm.toLinearMap
  have hε : ∀ z, ε z = δ z.1 := fun z => rfl
  have φinj : Function.Injective φ := (LinearMap.ker T).injective_subtype.comp ε.symm.injective
  have φδ : ∀ z, T z = 0 → φ (δ z) = z := fun z hz => by
    have : ε.symm (δ z) = ⟨z, hz⟩ := by rw [LinearEquiv.symm_apply_eq]; rfl
    show (ε.symm (δ z)).1 = z
    rw [this]
  have δφ : ∀ z, δ (φ z) = z := fun z => by
    show δ (ε.symm z).1 = z
    rw [← hε, ε.apply_symm_apply]
  have Tφ : ∀ z, T (φ z) = 0 := fun z => (ε.symm z).2
  let G : V → Fin d → ℝ := fun i j => w.1 (some i) (k.succAbove j)
  have hG : ∀ i, φ (1, G i) = (1, w.1 (some i)) := fun i => φδ _ (T0 i)
  have hA : FaceAs G w.1 (some : V → Option V) := ⟨Option.some_injective V, hF, φ, fun _ => 1, φinj, fun i => ⟨one_pos, by rw [one_smul, hG]⟩⟩
  have hfaces : ∀ Z, IsFace v Z ↔ IsFace G Z := fun Z => by
    rw [face_of_face (faceAs_pyr v), face_of_face hA, w.2.2]; simp
  have hspan : Submodule.span ℝ (Set.range fun i => ((1, G i) : ℝ × (Fin d → ℝ))) = ⊤ := by
    by_contra hne
    obtain ⟨g, g0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have g1 : ∀ i, g (1, G i) = 0 := fun i => hg (Submodule.subset_span ⟨i, rfl⟩)
    have hs := PT4Fin.span_of_affine w.1 w.2.1.1
    set r := g (δ (1, w.1 none)) / T (1, w.1 none) with hr
    have h2 : g ∘ₗ δ - r • T = 0 := by
      rw [← LinearMap.ker_eq_top, eq_top_iff, ← hs, Submodule.span_le]
      rintro _ ⟨(_ | i), rfl⟩
      · show g (δ (1, w.1 none)) - r * T (1, w.1 none) = 0
        rw [hr, div_mul_cancel₀ _ T1.ne', sub_self]
      · show g (1, G i) - r * T (1, w.1 (some i)) = 0
        rw [g1, T0, mul_zero, sub_self]
    refine g0 (LinearMap.ext fun z => ?_)
    have h3 := LinearMap.congr_fun h2 (φ z)
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Tφ, smul_zero, sub_zero, LinearMap.comp_apply, δφ] at h3
    exact h3
  have hP : IsPolytope G := ⟨PT4Fin.affine_of_span G hspan, PT4Fin.convexIndependent_of_faces G fun i => (hfaces {i}).1 (PT4Fin.face_vertex v hv.2 i)⟩
  have φ1 : ∀ z, (φ z).1 = z.1 := fun z => congrArg (fun p : ℝ × (Fin d → ℝ) => p.1) (δφ z)
  let A : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun x => (φ (1, x)).2
      linear := (LinearMap.snd ℝ ℝ _) ∘ₗ φ ∘ₗ (LinearMap.inr ℝ ℝ _)
      map_vadd' := fun x y => by
        have : ((1, y +ᵥ x) : ℝ × (Fin d → ℝ)) = (0, y) + (1, x) := by simp
        rw [this, map_add]; rfl }
  have hAφ : ∀ x, φ (1, x) = (1, A x) := fun x => Prod.ext (φ1 _) rfl
  refine ⟨⟨G, hP, fun Z => by rw [hfaces Z]; simp⟩, k, A, T (1, 0), fun j => T (0, Pi.single j 1), fun _ _ => rfl,
    fun i => congrArg (fun p : ℝ × (Fin (d + 1) → ℝ) => p.2) (hG i), fun x y hxy => ?_, fun h => hk (congrFun h k), ?_, ?_, ⟨hF, ?_, ?_⟩, hA⟩
  · have : φ (1, x) = φ (1, y) := by rw [hAφ, hAφ, hxy]
    exact congrArg (fun p : ℝ × (Fin d → ℝ) => p.2) (φinj this)
  · ext x
    have e : T (1, x) = T (1, 0) + ∑ j, T (0, Pi.single j 1) * x j := by rw [coo, one_mul]
    show x ∈ Set.range A ↔ T (1, 0) + ∑ j, T (0, Pi.single j 1) * x j = 0
    rw [← e]
    constructor
    · rintro ⟨y, rfl⟩; rw [← hAφ]; exact Tφ _
    · intro hx
      refine ⟨(δ (1, x)).2, ?_⟩
      have : φ (δ (1, x)) = (1, x) := φδ _ hx
      exact congrArg (fun p : ℝ × (Fin (d + 1) → ℝ) => p.2) this
  · have e : T (1, w.1 none) = T (1, 0) + ∑ j, T (0, Pi.single j 1) * w.1 none j := by rw [coo, one_mul]
    rw [← e]; exact T1
  · intro h
    have : (none : Option V) ∈ Set.range (some : V → Option V) := by rw [h]; trivial
    simp at this
  · intro Z' _ hZ
    by_cases hn : none ∈ Z'
    · right; ext (_ | i)
      · simp [hn]
      · simp [hZ ⟨i, rfl⟩]
    · left; refine Set.Subset.antisymm ?_ hZ
      rintro (_ | i) hi
      · exact absurd hi hn
      · exact ⟨i, rfl⟩

/-- in every realization of the pyramid the base is a realization of v -/
theorem base_exists {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (w : Real (pyr v)) :
    ∃ G : Real v, FaceAs G.1 w.1 (some : V → Option V) := by
  obtain ⟨G, _, _, _, _, -, -, -, -, -, -, -, h⟩ := pyr_base hv w
  exact ⟨G, h⟩

/-! ## 4. (B) Projective maps of pyramids and of their bases -/
/-- the space is the sum of the span of the base and the line of the apex -/
theorem split {V : Type} {d : ℕ} {G : V → Fin d → ℝ} {w : Option V → Fin (d + 1) → ℝ} (hG : IsPolytope G) (h : FaceAs G w (some : V → Option V)) :
    ∃ (Ψ : ((ℝ × (Fin d → ℝ)) × ℝ) ≃ₗ[ℝ] (ℝ × (Fin (d + 1) → ℝ))) (c : V → ℝ),
      (∀ i, 0 < c i ∧ Ψ ((1, G i), 0) = c i • ((1, w (some i)) : ℝ × (Fin (d + 1) → ℝ))) ∧ Ψ (0, 1) = (1, w none) := by
  obtain ⟨T, T0, T1⟩ := baseForm h
  obtain ⟨-, -, φ, c, hφ, hc⟩ := h
  have Tφ : T ∘ₗ φ = 0 := by
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← PT4Fin.span_of_affine G hG.1, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    show T (φ (1, G i)) = 0
    rw [(hc i).2, map_smul, T0, smul_zero]
  let Λ : ((ℝ × (Fin d → ℝ)) × ℝ) →ₗ[ℝ] (ℝ × (Fin (d + 1) → ℝ)) := φ.coprod ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (1, w none))
  have hΛ : ∀ z t, Λ (z, t) = φ z + t • (1, w none) := fun z t => by simp [Λ]
  have inj : Function.Injective Λ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z, t⟩ h0
    rw [hΛ] at h0
    have h1 := congrArg T h0
    have h2 : T (φ z) = 0 := LinearMap.congr_fun Tφ z
    rw [map_add, h2, map_smul, zero_add, map_zero, smul_eq_mul, mul_eq_zero] at h1
    have h3 : t = 0 := h1.resolve_right T1.ne'
    subst h3
    rw [zero_smul, add_zero] at h0
    rw [hφ (h0.trans (map_zero φ).symm)]; rfl
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq Λ inj ?_, c, fun i => ⟨(hc i).1, ?_⟩, ?_⟩
  · rw [finrank_prod, finrank_E, finrank_E, finrank_self]
  · show Λ _ = _; rw [hΛ, zero_smul, add_zero, (hc i).2]
  · show Λ _ = _; rw [hΛ, map_zero, zero_add, one_smul]

/-- a projective map of the bases extends to the pyramids -/
theorem proj_up {V V' : Type} {d : ℕ} {G : V → Fin d → ℝ} {G' : V' → Fin d → ℝ} {w : Option V → Fin (d + 1) → ℝ} {w' : Option V' → Fin (d + 1) → ℝ}
    (hG : IsPolytope G) (hG' : IsPolytope G') (h : FaceAs G w (some : V → Option V)) (h' : FaceAs G' w' (some : V' → Option V')) {σ : V ≃ V'}
    (hσ : IsProjIso G G' σ) : IsProjIso w w' (Equiv.optionCongr σ) := by
  obtain ⟨Ψ, c, h1, h2⟩ := split hG h
  obtain ⟨Ψ', c', h1', h2'⟩ := split hG' h'
  obtain ⟨g, k, hg⟩ := hσ
  refine ⟨Ψ.symm.trans ((g.prodCongr (LinearEquiv.refl ℝ ℝ)).trans Ψ'), fun o => o.elim 1 fun i => (c i)⁻¹ * (k i * c' (σ i)), ?_⟩
  rintro (_ | i)
  · refine ⟨one_pos, ?_⟩
    rw [LinearEquiv.trans_apply, ← h2, LinearEquiv.symm_apply_apply]
    show Ψ' (g 0, 1) = (1 : ℝ) • ((1, w' none) : ℝ × (Fin (d + 1) → ℝ))
    rw [map_zero, h2', one_smul]
  · refine ⟨mul_pos (inv_pos.2 (h1 i).1) (mul_pos (hg i).1 (h1' _).1), ?_⟩
    have e : ((1, w (some i)) : ℝ × (Fin (d + 1) → ℝ)) = Ψ ((c i)⁻¹ • ((1, G i), 0)) := by
      rw [map_smul, (h1 i).2, smul_smul, inv_mul_cancel₀ (h1 i).1.ne', one_smul]
    rw [LinearEquiv.trans_apply, e, LinearEquiv.symm_apply_apply, map_smul]
    show (c i)⁻¹ • Ψ' (g (1, G i), 0) = ((c i)⁻¹ * (k i * c' (σ i))) • ((1, w' (some (σ i))) : ℝ × (Fin (d + 1) → ℝ))
    have e2 : ((g (1, G i), 0) : (ℝ × (Fin d → ℝ)) × ℝ) = k i • ((1, G' (σ i)), 0) := by rw [(hg i).2]; simp
    rw [e2, map_smul, (h1' _).2, smul_smul, smul_smul, mul_assoc]

/-- a projective map of the pyramids that keeps the apex restricts to the bases -/
theorem proj_down {V V' : Type} {d : ℕ} {G : V → Fin d → ℝ} {G' : V' → Fin d → ℝ} {w : Option V → Fin (d + 1) → ℝ} {w' : Option V' → Fin (d + 1) → ℝ}
    (hG : IsPolytope G) (hG' : IsPolytope G') (h : FaceAs G w (some : V → Option V)) (h' : FaceAs G' w' (some : V' → Option V')) {σ : V ≃ V'}
    {τ : Option V ≃ Option V'} (hτ : ∀ i, τ (some i) = some (σ i)) (H : IsProjIso w w' τ) : IsProjIso G G' σ := by
  obtain ⟨-, -, φ, c, hφ, hc⟩ := h
  obtain ⟨-, h2', φ', c', hφ', hc'⟩ := h'
  obtain ⟨g, k, hg⟩ := H
  have r : Set.range (fun i => some (σ i) : V → Option V') = Set.range (some : V' → Option V') := σ.surjective.range_comp some
  have inj : Function.Injective (fun i => some (σ i) : V → Option V') := (Option.some_injective V').comp σ.injective
  have a1 : FaceAs G w' (fun i => some (σ i)) := ⟨inj, by rw [r]; exact h2', g.toLinearMap ∘ₗ φ, fun i => c i * k (some i), g.injective.comp hφ,
    fun i => ⟨mul_pos (hc i).1 (hg _).1, by
      show g (φ (1, G i)) = _
      rw [(hc i).2, map_smul, (hg _).2, smul_smul, hτ]⟩⟩
  have a2 : FaceAs (fun i => G' (σ i)) w' (fun i => some (σ i)) := ⟨inj, by rw [r]; exact h2', φ', fun i => c' (σ i), hφ', fun i => hc' (σ i)⟩
  exact a1.unique a2 hG (poly_rename hG' σ)

/-- (B) with names: two pyramids are projectively equivalent exactly if their bases are -/
theorem proj_iff {V : Type} {d : ℕ} {G G' : V → Fin d → ℝ} {w w' : Option V → Fin (d + 1) → ℝ} (hG : IsPolytope G) (hG' : IsPolytope G')
    (h : FaceAs G w (some : V → Option V)) (h' : FaceAs G' w' (some : V → Option V)) :
    IsProjIso w w' (Equiv.refl (Option V)) ↔ IsProjIso G G' (Equiv.refl V) :=
  ⟨fun H => proj_down hG hG' h h' (fun _ => rfl) H, fun H => by have := proj_up hG hG' h h' H; rwa [Equiv.optionCongr_refl] at this⟩

/-! ## 5. (C) Without names: two apexes of one pyramid change places by a projective map -/
/-- if the forms T, T' vanish at all points of w but one (p, q), then a projective map of w onto itself exchanges p and q and fixes the other points -/
theorem apex_swap {V : Type} [DecidableEq V] {D : ℕ} {w : V → Fin D → ℝ} {p q : V} (hpq : p ≠ q) (T T' : (ℝ × (Fin D → ℝ)) →ₗ[ℝ] ℝ)
    (h1 : ∀ i, i ≠ p → T (1, w i) = 0) (h2 : T (1, w p) ≠ 0) (h1' : ∀ i, i ≠ q → T' (1, w i) = 0) (h2' : T' (1, w q) ≠ 0) :
    IsProjIso w w (Equiv.swap p q) := by
  set P : ℝ × (Fin D → ℝ) := (1, w p) with hP
  set Q : ℝ × (Fin D → ℝ) := (1, w q) with hQ
  let A : (ℝ × (Fin D → ℝ)) →ₗ[ℝ] (ℝ × (Fin D → ℝ)) :=
    LinearMap.id + ((T P)⁻¹ • T).smulRight (Q - P) + ((T' Q)⁻¹ • T').smulRight (P - Q)
  have hA : ∀ z, A z = z + ((T P)⁻¹ * T z) • (Q - P) + ((T' Q)⁻¹ * T' z) • (P - Q) := fun z => rfl
  have tq : T Q = 0 := h1 q hpq.symm
  have tp : T' P = 0 := h1' p hpq
  have AP : A P = Q := by rw [hA, tp, inv_mul_cancel₀ h2, mul_zero, zero_smul, one_smul]; abel
  have AQ : A Q = P := by rw [hA, tq, inv_mul_cancel₀ h2', mul_zero, zero_smul, one_smul]; abel
  have inv : ∀ z, A (A z) = z := fun z => by
    have e : A (A z) = A z + ((T P)⁻¹ * T z) • (A Q - A P) + ((T' Q)⁻¹ * T' z) • (A P - A Q) := by
      conv_lhs => rw [hA z]
      simp only [map_add, map_smul, map_sub]
    rw [e, AP, AQ, hA z]; module
  refine ⟨LinearEquiv.ofInvolutive A inv, fun _ => 1, fun i => ⟨one_pos, ?_⟩⟩
  rw [one_smul]
  show A (1, w i) = _
  by_cases hi : i = p
  · subst hi; rw [Equiv.swap_apply_left]; exact AP
  by_cases hj : i = q
  · subst hj; rw [Equiv.swap_apply_right]; exact AQ
  rw [Equiv.swap_apply_of_ne_of_ne hi hj, hA, h1 i hi, h1' i hj]; simp

/-- (C) without names, for ALL bases (also for a base that is itself a pyramid) -/
theorem projEquiv_iff {V V' : Type} {d : ℕ} {G : V → Fin d → ℝ} {G' : V' → Fin d → ℝ} {w : Option V → Fin (d + 1) → ℝ} {w' : Option V' → Fin (d + 1) → ℝ}
    (hG : IsPolytope G) (hG' : IsPolytope G') (h : FaceAs G w (some : V → Option V)) (h' : FaceAs G' w' (some : V' → Option V')) :
    PU6.ProjEquiv w w' ↔ PU6.ProjEquiv G G' := by
  classical
  constructor
  · rintro ⟨τ, H⟩
    obtain ⟨τ', hn, H'⟩ : ∃ τ' : Option V ≃ Option V', τ' none = none ∧ IsProjIso w w' τ' := by
      by_cases hn : τ none = none
      · exact ⟨τ, hn, H⟩
      · refine ⟨τ.trans (Equiv.swap none (τ none)), by simp, proj_trans H ?_⟩
        obtain ⟨T', t0', t1'⟩ := baseForm h'
        obtain ⟨T, t0, t1⟩ := baseForm h
        obtain ⟨g, k, hg⟩ := H
        have key : ∀ x, (T ∘ₗ g.symm.toLinearMap) (1, w' (τ x)) = (k x)⁻¹ * T (1, w x) := fun x => by
          have : ((1, w' (τ x)) : ℝ × (Fin (d + 1) → ℝ)) = (k x)⁻¹ • g (1, w x) := by rw [(hg x).2, smul_smul, inv_mul_cancel₀ (hg x).1.ne', one_smul]
          show T (g.symm _) = _
          rw [this, map_smul, LinearEquiv.symm_apply_apply, map_smul, smul_eq_mul]
        refine apex_swap (Ne.symm hn) T' (T ∘ₗ g.symm.toLinearMap) (fun i hi => ?_) t1'.ne' (fun i hi => ?_) ?_
        · obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 hi; exact t0' j
        · obtain ⟨x, rfl⟩ := τ.surjective i
          obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 (fun h0 : x = none => hi (by rw [h0]))
          rw [key, t0, mul_zero]
        · rw [key]; exact mul_ne_zero (inv_pos.2 (hg none).1).ne' t1.ne'
    refine ⟨Equiv.removeNone τ', proj_down hG hG' h h' (fun i => ?_) H'⟩
    refine (Equiv.removeNone_some τ' (Option.ne_none_iff_exists'.1 fun h0 => ?_)).symm
    exact Option.some_ne_none i (τ'.injective (h0.trans hn.symm))
  · rintro ⟨σ, H⟩; exact ⟨_, proj_up hG hG' h h' H⟩

/-! ## 6. The bijections of the classes -/
/-- (B) THE CLASSES OF THE PYRAMID ARE THE CLASSES OF THE BASE: the restriction map to the base is a bijection -/
theorem restr_bijective {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) : Function.Bijective (restrMap hv (faceAs_pyr v)) := by
  constructor
  · intro a b hab
    obtain ⟨w, rfl⟩ := cl_surj a
    obtain ⟨w', rfl⟩ := cl_surj b
    obtain ⟨G, hG⟩ := base_exists hv w
    obtain ⟨G', hG'⟩ := base_exists hv w'
    rw [(restrMap_spec hv (faceAs_pyr v) (cl w) G).2 ((restr_iff w).2 hG), (restrMap_spec hv (faceAs_pyr v) (cl w') G').2 ((restr_iff w').2 hG')] at hab
    exact cl_eq.2 ((proj_iff G.2.1 G'.2.1 hG hG').2 (cl_eq.1 hab))
  · intro c
    obtain ⟨G, rfl⟩ := cl_surj c
    exact ⟨cl (pyrR G), (restrMap_spec hv (faceAs_pyr v) _ G).2 ((restr_iff (pyrR G)).2 (faceAs_pyr G.1))⟩

/-- the bijection M(pyr v) = M(v) -/
noncomputable def pyrCls {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) : Cls (pyr v) ≃ Cls v :=
  Equiv.ofBijective _ (restr_bijective hv)

/-- (C) the bijection of the classes without names -/
theorem pyrCls0 {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) :
    ∃ Θ : Cls0 v ≃ Cls0 (pyr v), ∀ G : Real v, Θ (Quotient.mk (setoid0 v) G) = Quotient.mk (setoid0 (pyr v)) (pyrR G) := by
  let f : Cls0 v → Cls0 (pyr v) := Quotient.map (sa := setoid0 v) (sb := setoid0 (pyr v)) pyrR
    fun G G' h => (projEquiv_iff G.2.1 G'.2.1 (faceAs_pyr G.1) (faceAs_pyr G'.1)).2 h
  refine ⟨Equiv.ofBijective f ⟨fun a b hab => ?_, fun c => ?_⟩, fun G => rfl⟩
  · obtain ⟨G, rfl⟩ := Quotient.exists_rep a
    obtain ⟨G', rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound (s := setoid0 v) ((projEquiv_iff G.2.1 G'.2.1 (faceAs_pyr G.1) (faceAs_pyr G'.1)).1 (Quotient.exact (s := setoid0 (pyr v)) hab))
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep c
    obtain ⟨G, hG⟩ := base_exists hv w
    exact ⟨Quotient.mk (setoid0 v) G, Quotient.sound (s := setoid0 (pyr v)) ((projEquiv_iff G.2.1 G.2.1 (faceAs_pyr G.1) hG).2 ⟨_, proj_refl G.1⟩)⟩

theorem card_pyr {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) :
    Nat.card (Cls (pyr v)) = Nat.card (Cls v) ∧ Nat.card (Cls0 (pyr v)) = Nat.card (Cls0 v) := by
  obtain ⟨Θ, -⟩ := pyrCls0 hv
  exact ⟨Nat.card_congr (pyrCls hv), (Nat.card_congr Θ).symm⟩

end PT4.G
