/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Imp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. A family w of points in R^d with a set V of labels is given. For a point p write (1, p) for the vector of R x R^d. A subset Z of V is a face of w (IsFace) if an affine function is >= 0 at all points and Z is the set of the labels where it is 0. Equivalently (face_iff), there is a linear form f on R x R^d with f(1, w_x) >= 0 for all x and Z = {x : f(1, w_x) = 0}. So the empty set and V are faces. FaceAs(G, w, e) says: e is an injective map from I to V, the image of e is a face of w, and an injective linear map phi from R x R^r to R x R^d carries each (1, G_i) to c_i (1, w_(e(i))) with c_i > 0. So G is, up to a projective map, the family of the points of one face of w.

finrank_E. The space R x R^d has the dimension 1 + d.

face_of_face. Let FaceAs(G, w, e) hold and let V be finite.
First let Z be a face of G, given by the form g on R x R^r. Let f be a form that gives the face e(I) of w; so f(1, w_x) = 0 for x in e(I) and f(1, w_x) > 0 for x outside e(I). Let psi be a linear left inverse of phi. Then g(psi(1, w_(e(i)))) = g(1, G_i)/c_i. Take a real number M larger than all the absolute values of g(psi(1, w_x))/f(1, w_x); there are finitely many of them. The form g psi + M f has at (1, w_(e(i))) the value g(1, G_i)/c_i >= 0, which is 0 exactly for i in Z. At the points outside e(I) it is positive. So its zero set is e(Z), and e(Z) is a face of w. This uses that e is injective.
Conversely let e(Z) be a face of w, given by the form f. The form f phi has at (1, G_i) the value c_i f(1, w_(e(i))) >= 0, and this is 0 exactly for e(i) in e(Z), that is, for i in Z. So Z is a face of G.

The other results of the file.
The restriction to a marked face is defined on EVERY class, so it is a map M(v) → M(F); and the classification implies G2.

Write W(Z) for the span of the vectors (1, w_i), i in Z, in ℝ × ℝ^d.
(1) `coords`: if W(range e) has dimension ρ + 1, the points w (e i) have affine coordinates G i in ℝ^ρ: (1, G i) ↦ (1, w (e i)) by an injective linear map, and the (1, G i) span ℝ × ℝ^ρ. (Take one point as the origin and a basis of the kernel of the first coordinate on W.)
(2) `face_of_face`: if range e is a face of w and an injective linear map φ carries (1, G i) to c_i (1, w (e i)), c_i > 0, then Z is a face of G exactly if e(Z) is a face of w. From w to G: compose the form with φ. From G to w: extend the form along φ and add a large multiple of the form of the face range e.
(3) `dim_le`: two polytopes in ℝ^r and ℝ^s with the same names and the same faces have r ≤ s. Induction on r: a maximal proper face Z of the first one has rank r; by (1), (2) it is a polytope in ℝ^(r-1) with the same faces as the face Z of the second one, whose rank is less than s + 1 because a proper face lies in a hyperplane that does not hold all points.
(4) `restr_exists`: let F be the shape of the face e of v and w a realization. By (1), (2) the face e of w is a polytope G in some ℝ^ρ with the same faces as F. By (3) twice ρ = r. So G is a realization of F.

Notes on the statements. `restrMap` is the restriction map: a function Cls v → Cls F; `restrMap_spec` says that it is the relation `Restr`.

=== STATEMENTS
* finrank_E : For every natural number d, the real vector space R x R^d has the dimension d + 1.
  Reader verdict: FAITHFUL
* face_of_face : Let I and V be types, V finite, let G be a family of points of R^r with the labels I, w a family of points of R^d with the labels V, and e a map from I to V. Suppose FaceAs(G, w, e): e is injective, the image of e is a face of w, and there are an injective linear map phi from R x R^r to R x R^d and numbers c_i > 0 with phi(1, G_i) = c_i (1, w_(e(i))) for all i. Then for every subset Z of I: Z is a face of G if and only if e(Z) is a face of w. A face is the zero set of an affine function that is >= 0 at all points, so the empty set and the whole set are faces. No hypothesis says that the points are vertices or that they span.
  Reader verdict: FAITHFUL
* dim_le, face_exists, restrMap, restrMap_spec : Words. A d-polytope is given by the finite list of its vertices in R^d: points in convex position, affine span R^d, each vertex listed once; the vertices have names. A face is the set of the vertices at which an affine form that is >= 0 on all of them is 0. A realization of v is a d-polytope with the same names and the same faces (sets of names). Two realizations are in one CLASS if a projective map that is defined on the whole first polytope carries each vertex to the vertex with the same name; reflections are allowed. M(v) is the set of the classes with the quotient topology of the space of ALL realizations. A class is OVER a subfield L of R if it has a member with all coordinates in L. A basic set over Q in R^nu is the set of the real points at which finitely many polynomials with rational coefficients are 0 and finitely many are > 0. A marked face of v of the shape F: an injective list e of vertices that is the vertex set of a face, projectively equal to the polytope F of its own dimension.
* coords : (1) affine coordinates of a list of points in its own span
* shape : The shape of a non-empty face, as a polytope in its own dimension
* rank_lt : a proper face has a smaller rank
* restr_exists : For each class the marked face has a shape
-/

/-! # Universal: map

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4.G

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-- the homogeneous vector of a point -/
abbrev hm {I : Type} {d : ℕ} (y : I → Fin d → ℝ) (i : I) : ℝ × (Fin d → ℝ) := (1, y i)

theorem finrank_E (d : ℕ) : finrank ℝ (ℝ × (Fin d → ℝ)) = d + 1 := PT4Fin.finrank_Eh d

/-- (1) affine coordinates of a list of points in its own span -/
theorem coords {I : Type} {d ρ : ℕ} (y : I → Fin d → ℝ) [Nonempty I] (h : finrank ℝ (Submodule.span ℝ (Set.range (hm y))) = ρ + 1) :
    ∃ (G : I → Fin ρ → ℝ) (φ : (ℝ × (Fin ρ → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))), Function.Injective φ ∧ (∀ i, φ (1, G i) = hm y i) ∧
      Submodule.span ℝ (Set.range (hm G)) = ⊤ := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  set W := Submodule.span ℝ (Set.range (hm y)) with hW
  let f : W →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ (Fin d → ℝ)) ∘ₗ W.subtype
  let p : I → W := fun i => ⟨hm y i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hp : ∀ i, f (p i) = 1 := fun i => rfl
  have hr : finrank ℝ (LinearMap.range f) = 1 := by
    have : LinearMap.range f = ⊤ := by
      rw [LinearMap.range_eq_top]; intro s; exact ⟨s • p i0, by rw [map_smul, hp]; simp⟩
    rw [this, finrank_top, finrank_self]
  have hk : finrank ℝ (LinearMap.ker f) = ρ := by
    have := LinearMap.finrank_range_add_finrank_ker f
    omega
  have hfr : Module.Free ℝ (LinearMap.ker f) := @Module.Free.of_divisionRing ℝ (LinearMap.ker f) _ _ _
  let B : (Fin ρ → ℝ) ≃ₗ[ℝ] LinearMap.ker f := (finBasisOfFinrankEq ℝ (LinearMap.ker f) hk).equivFun.symm
  let ψ : (ℝ × (Fin ρ → ℝ)) →ₗ[ℝ] W := (LinearMap.fst ℝ ℝ (Fin ρ → ℝ)).smulRight (p i0) + ((LinearMap.ker f).subtype ∘ₗ B.toLinearMap) ∘ₗ LinearMap.snd ℝ ℝ (Fin ρ → ℝ)
  have hψ : ∀ s t, ψ (s, t) = s • p i0 + (B t : W) := fun s t => rfl
  have hB : ∀ t, f (B t : W) = 0 := fun t => (B t).2
  have inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨s, t⟩ h0
    rw [hψ] at h0
    have h1 := congrArg f h0
    rw [map_add, map_smul, hp, hB, map_zero, smul_eq_mul, mul_one, add_zero] at h1
    subst h1
    rw [zero_smul, zero_add] at h0
    have h2 : B t = 0 := Subtype.ext h0
    rw [B.map_eq_zero_iff] at h2
    rw [h2]; rfl
  let G : I → Fin ρ → ℝ := fun i => B.symm ⟨p i - p i0, by rw [LinearMap.mem_ker, map_sub, hp, hp, sub_self]⟩
  have hG : ∀ i, ψ (1, G i) = p i := fun i => by rw [hψ, one_smul]; simp [G]
  refine ⟨G, W.subtype ∘ₗ ψ, W.injective_subtype.comp inj, fun i => congrArg Subtype.val (hG i), ?_⟩
  have sur : Function.Surjective ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_E, h])).1 inj
  rw [eq_top_iff]
  intro z _
  have h3 : (W.subtype ∘ₗ ψ) z ∈ Submodule.map (W.subtype ∘ₗ ψ) (Submodule.span ℝ (Set.range (hm G))) := by
    rw [Submodule.map_span]
    have e : (W.subtype ∘ₗ ψ) '' Set.range (hm G) = Set.range (hm y) := by
      rw [← Set.range_comp]; exact congrArg Set.range (funext fun i => congrArg Subtype.val (hG i))
    rw [e]; exact (ψ z).2
  obtain ⟨z', h4, h5⟩ := h3
  rwa [← (W.injective_subtype.comp inj) h5]

/-- (2) the faces of a face -/
theorem face_of_face {I V : Type} [Finite V] {r d : ℕ} {G : I → Fin r → ℝ} {w : V → Fin d → ℝ} {e : I → V} (h : FaceAs G w e) (Z : Set I) :
    IsFace G Z ↔ IsFace w (e '' Z) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨he, hF, φ, c, hφ, hc⟩ := h
  constructor
  · intro hZ
    obtain ⟨g, g1, g2⟩ := (face_iff G Z).1 hZ
    obtain ⟨f, f1, f2⟩ := (face_iff w _).1 hF
    obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hφ)
    have a1 : ∀ i, (g ∘ₗ ψ) (1, w (e i)) = (c i)⁻¹ * g (1, G i) := fun i => by
      have h1 : ((1, w (e i)) : ℝ × (Fin d → ℝ)) = (c i)⁻¹ • φ (1, G i) := by rw [(hc i).2, smul_smul, inv_mul_cancel₀ (hc i).1.ne', one_smul]
      have h2 : ψ (φ (1, G i)) = (1, G i) := LinearMap.congr_fun hψ _
      show g (ψ _) = _
      rw [h1, map_smul, h2, map_smul, smul_eq_mul]
    have f3 : ∀ i, f (1, w (e i)) = 0 := fun i => by
      have : e i ∈ {x | f (1, w x) = 0} := f2 ▸ Set.mem_range_self i
      exact this
    have f4 : ∀ x, x ∉ Set.range e → 0 < f (1, w x) := fun x hx => lt_of_le_of_ne (f1 x) fun h0 => hx (by rw [f2]; exact h0.symm)
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, x ∉ Set.range e → 0 < (g ∘ₗ ψ) (1, w x) + M * f (1, w x) := by
      refine ⟨∑ x, |(g ∘ₗ ψ) (1, w x) / f (1, w x)| + 1, fun x hx => ?_⟩
      have h1 : |(g ∘ₗ ψ) (1, w x) / f (1, w x)| ≤ ∑ x, |(g ∘ₗ ψ) (1, w x) / f (1, w x)| :=
        Finset.single_le_sum (f := fun x => |(g ∘ₗ ψ) (1, w x) / f (1, w x)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
      have h2 := neg_abs_le ((g ∘ₗ ψ) (1, w x) / f (1, w x))
      have h3 := f4 x hx
      have h4 : (g ∘ₗ ψ) (1, w x) = ((g ∘ₗ ψ) (1, w x) / f (1, w x)) * f (1, w x) := (div_mul_cancel₀ _ h3.ne').symm
      rw [h4, ← add_mul]
      exact mul_pos (by linarith) h3
    have b1 : ∀ x, ((g ∘ₗ ψ) + M • f) (1, w x) = (g ∘ₗ ψ) (1, w x) + M * f (1, w x) := fun x => rfl
    have b2 : ∀ i, ((g ∘ₗ ψ) + M • f) (1, w (e i)) = (c i)⁻¹ * g (1, G i) := fun i => by rw [b1, f3, mul_zero, add_zero, a1]
    refine (face_iff w _).2 ⟨(g ∘ₗ ψ) + M • f, fun x => ?_, ?_⟩
    · by_cases hx : x ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hx; rw [b2]; exact mul_nonneg (inv_pos.2 (hc i).1).le (g1 i)
      · rw [b1]; exact (hM x hx).le
    · ext x
      by_cases hx : x ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hx
        show e i ∈ e '' Z ↔ ((g ∘ₗ ψ) + M • f) (1, w (e i)) = 0
        rw [he.mem_set_image, b2, g2]
        simp [(hc i).1.ne']
      · constructor
        · rintro ⟨i, -, rfl⟩; exact absurd (Set.mem_range_self i) hx
        · intro h0; exact absurd h0 (hM x hx).ne'
  · intro hZ
    obtain ⟨f, f1, f2⟩ := (face_iff w _).1 hZ
    have a1 : ∀ i, (f ∘ₗ φ) (1, G i) = c i * f (1, w (e i)) := fun i => by
      show f (φ _) = _; rw [(hc i).2, map_smul, smul_eq_mul]
    refine (face_iff G Z).2 ⟨f ∘ₗ φ, fun i => by rw [a1]; exact mul_nonneg (hc i).1.le (f1 _), ?_⟩
    ext i
    have : i ∈ Z ↔ e i ∈ e '' Z := he.mem_set_image.symm
    rw [this, f2, Set.mem_ofPred_eq, Set.mem_ofPred_eq, a1]
    simp [(hc i).1.ne']

/-- the shape of a non-empty face, as a polytope in its own dimension -/
theorem shape {I V : Type} [Finite V] [Nonempty I] {d : ℕ} {w : V → Fin d → ℝ} (hw : IsPolytope w) {e : I → V} (he : Function.Injective e)
    (hF : IsFace w (Set.range e)) : ∃ (ρ : ℕ) (G : I → Fin ρ → ℝ), IsPolytope G ∧ FaceAs G w e ∧
      finrank ℝ (Submodule.span ℝ (hm w '' Set.range e)) = ρ + 1 := by
  have := Finite.of_injective e he
  have := Fintype.ofFinite I
  have h0 : hm w '' Set.range e = Set.range (hm fun i => w (e i)) := by rw [← Set.range_comp]; rfl
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hpos : 0 < finrank ℝ (Submodule.span ℝ (Set.range (hm fun i => w (e i)))) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨hm (fun i => w (e i)) i0, Submodule.subset_span ⟨i0, rfl⟩⟩, fun h => one_ne_zero (congrArg (fun z => z.1.1) h)⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, finrank ℝ (Submodule.span ℝ (Set.range (hm fun i => w (e i)))) = ρ + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have : Nonempty I := ⟨i0⟩
  obtain ⟨G, φ, h1, h2, h3⟩ := coords (fun i => w (e i)) hρ
  have hA : FaceAs G w e := ⟨he, hF, φ, fun _ => 1, h1, fun i => ⟨one_pos, by rw [one_smul]; exact h2 i⟩⟩
  refine ⟨ρ, G, ⟨PT4Fin.affine_of_span G h3, PT4Fin.convexIndependent_of_faces G fun i => ?_⟩, hA, by rw [h0, hρ]⟩
  refine (face_of_face hA {i}).2 ?_
  rw [Set.image_singleton]
  exact PT4Fin.face_vertex w hw.2 (e i)

/-- a proper face has a smaller rank -/
theorem rank_lt {I : Type} {s : ℕ} {G : I → Fin s → ℝ} {Z : Set I} (hZ : IsFace G Z) (hne : Z ≠ Set.univ) :
    finrank ℝ (Submodule.span ℝ (hm G '' Z)) < s + 1 := by
  rw [← finrank_E s]
  refine Submodule.finrank_lt fun htop => hne ?_
  obtain ⟨f, f1, f2⟩ := (face_iff G Z).1 hZ
  have h1 : Submodule.span ℝ (hm G '' Z) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; rw [f2] at hi; exact hi
  rw [htop, top_le_iff] at h1
  rw [f2]; ext i
  have : hm G i ∈ LinearMap.ker f := by rw [h1]; trivial
  simpa using this

/-- (3) the dimension is known from the face lattice -/
theorem dim_le : ∀ (r s : ℕ) (I : Type) [Finite I] (F : I → Fin r → ℝ) (G : I → Fin s → ℝ), IsPolytope F → IsPolytope G →
    (∀ Z, IsFace F Z ↔ IsFace G Z) → r ≤ s := by
  intro r
  induction r with
  | zero => intro s I _ F G _ _ _; exact Nat.zero_le _
  | succ r ih =>
    intro s I _ F G hF hG h
    have := Fintype.ofFinite I
    have hsF := PT4Fin.span_of_affine F hF.1
    have hI : Nonempty I := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      rw [Set.range_eq_empty, Submodule.span_empty] at hsF
      have := finrank_E (r + 1)
      rw [← finrank_top ℝ, ← hsF, finrank_bot] at this
      omega
    have hfin : {Z : Set I | IsFace F Z ∧ Z ≠ Set.univ}.Finite := Set.toFinite _
    have hemp : (∅ : Set I) ∈ {Z : Set I | IsFace F Z ∧ Z ≠ Set.univ} := ⟨PT4Fin.face_empty F, fun h => (Set.empty_ne_univ h)⟩
    obtain ⟨Z, hZ⟩ := hfin.exists_maximal ⟨_, hemp⟩
    have hfac : PT4Fin.IsFacet F Z := by
      refine ⟨hZ.prop.1, hZ.prop.2, fun Z' h1 h2 => ?_⟩
      by_contra hc
      rw [not_or] at hc
      exact hc.1 (Set.Subset.antisymm (hZ.le_of_ge (show Z' ∈ {Z : Set I | IsFace F Z ∧ Z ≠ Set.univ} from ⟨h1, hc.2⟩) h2) h2)
    have hrk := ((PT4Fin.isFacet_iff F hF Z).1 hfac).2
    have hZne : Z.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; rintro rfl
      rw [Set.image_empty, Submodule.span_empty, finrank_bot] at hrk
      omega
    have : Nonempty Z := hZne.to_subtype
    have hr : Set.range (Subtype.val : Z → I) = Z := Subtype.range_coe
    obtain ⟨ρ, F', a1, a2, a3⟩ := shape hF (e := (Subtype.val : Z → I)) Subtype.val_injective (by rw [hr]; exact hZ.prop.1)
    obtain ⟨σ, G', b1, b2, b3⟩ := shape hG (e := (Subtype.val : Z → I)) Subtype.val_injective (by rw [hr]; exact (h Z).1 hZ.prop.1)
    rw [hr] at a3 b3
    have h1 : ρ = r := by
      have : finrank ℝ (Submodule.span ℝ (hm F '' Z)) = r + 1 := hrk
      omega
    subst h1
    have h2 := ih σ Z F' G' a1 b1 fun Y => by rw [face_of_face a2, face_of_face b2, h]
    have h3 := rank_lt ((h Z).1 hZ.prop.1) hZ.prop.2
    omega

/-- (4) THE RESTRICTION IS DEFINED ON EVERY REALIZATION -/
theorem face_exists {I V : Type} [Finite V] {r d : ℕ} {v : V → Fin d → ℝ} {F : I → Fin r → ℝ} {e : I → V} (hF : IsPolytope F) (h : FaceAs F v e)
    (w : Real v) : ∃ G : Real F, FaceAs G.1 w.1 e := by
  have := Finite.of_injective e h.1
  have hfw : IsFace w.1 (Set.range e) := by simpa using (w.2.2 (Set.range e)).1 h.2.1
  have hI : Nonempty I := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have hs := PT4Fin.span_of_affine F hF.1
    rw [Set.range_eq_empty, Submodule.span_empty] at hs
    have := finrank_E r
    rw [← finrank_top ℝ, ← hs, finrank_bot] at this
    omega
  obtain ⟨ρ, G, h1, h2, -⟩ := shape w.2.1 h.1 hfw
  have hs : ∀ Z, IsFace F Z ↔ IsFace G Z := fun Z => by
    rw [face_of_face h, face_of_face h2, w.2.2 (e '' Z)]; simp
  have e1 := dim_le r ρ I F G hF h1 hs
  have e2 := dim_le ρ r I G F h1 hF fun Z => (hs Z).symm
  obtain rfl : r = ρ := le_antisymm e1 e2
  exact ⟨⟨G, h1, fun Z => by rw [hs Z]; simp⟩, h2⟩

/-- for each class the marked face has a shape -/
theorem restr_exists {I V : Type} [Finite V] {r d : ℕ} {v : V → Fin d → ℝ} {F : I → Fin r → ℝ} {e : I → V} (hF : IsPolytope F) (h : FaceAs F v e)
    (c : Cls v) : ∃ G : Real F, Restr v e c G.1 := by
  obtain ⟨w, rfl⟩ := cl_surj c
  obtain ⟨G, hG⟩ := face_exists hF h w
  exact ⟨G, (restr_iff w).2 hG⟩

/-- THE RESTRICTION MAP M(v) → M(F) of a marked face e of the shape F -/
noncomputable def restrMap {I V : Type} [Finite V] {r d : ℕ} {v : V → Fin d → ℝ} {F : I → Fin r → ℝ} {e : I → V} (hF : IsPolytope F) (h : FaceAs F v e) :
    Cls v → Cls F := fun c => cl (Classical.choose (restr_exists hF h c))

/-- the class of G is the image of c exactly if the face e is projectively G in the class c -/
theorem restrMap_spec {I V : Type} [Finite V] {r d : ℕ} {v : V → Fin d → ℝ} {F : I → Fin r → ℝ} {e : I → V} (hF : IsPolytope F) (h : FaceAs F v e)
    (c : Cls v) (G : Real F) : restrMap hF h c = cl G ↔ Restr v e c G.1 := by
  have h1 := Classical.choose_spec (restr_exists hF h c)
  set G0 := Classical.choose (restr_exists hF h c) with hG0
  have h2 : restrMap hF h c = cl G0 := rfl
  rw [h2, cl_eq]
  constructor
  · intro h3 w hw; exact (h1 w hw).source (proj_symm h3)
  · intro h3
    obtain ⟨w, hw⟩ := cl_surj c
    exact (h1 w hw).unique (h3 w hw) G0.2.1 G.2.1

end PT4.G
