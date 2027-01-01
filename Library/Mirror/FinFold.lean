/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThreeFin.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Let x_i = (p_i, y_i) in R^4 x R span R^5, let each single index and the empty set be a face of x, and let each family w with the same labelled faces that spans R^5 be a linear image of x up to positive factors. Let a map s of the indices satisfy p_(s i) = p_i, y_(s i) = - y_i. If {i : y_i >= 0} is a face, or exactly one index has y_i > 0, then there are at most 24 indices.

A FACE of a family of vectors is the zero set of a linear form that is >= 0 on the family (`HF`). Let J = {i : y_i >= 0}, and let q_j = p_j for j in J. Call q RIGID if each family q' over J that spans R^4 and has the same faces is a linear image of q up to positive factors.
(a) Let J be a face, f its form, b = f(0,1). Then b < 0 and y_j = m(p_j) for j in J, with the form m = f(.,0)/(-b) on R^4. `fold_face`: the faces of x are known from the faces Y of q and from G = {j : m(q_j) = 0}: they are the sets {i : r(i) in Y}, and the two sets where the points with y > 0, or those with y < 0, are kept only if they are in G. [A form (a, b) is >= 0 on x if and only if a + b m and a - b m are >= 0 on q; the smaller one of the two is any form >= 0 on q.] Let q' have the same faces as q. G is a face of q, so it is a face of q', with a form m'. The family (q'_j, +- m'(q'_j)) has the same faces as x, so it is the image of x under a linear map g. Then z -> (first part of g(z, m(z))) carries q_j to a positive multiple of q'_j. So q is rigid.
(b) Let y > 0 for exactly one index j0. `susp_face`: the faces of x are known from the faces Y of q: {i : r(i) in Y}, and, if j0 is not in Y, the same set with one of the two points over j0 added. Let q' have the same faces as q. The family with (q'_j, 0) for j /= j0 and (q'_j0, +-1) has the same faces as x, so it is an image of x under a linear map g. Let rho(z, t) = z - t q'_j0. Then z -> rho(g(z, 0)) carries q_j to a positive multiple of q'_j also for j = j0, because (q_j0, 0) is half the sum of the two points over j0, and rho is 0 on one of the images and 2 q'_j0 on the other one. So q is rigid.
(d) In case (b) let {j0} not be a face of q, and let q1 be q without j0. Then each form >= 0 on q1 is >= 0 at q_j0 (`push`: else add a multiple of a positive form to get a form that is 0 at j0 and > 0 on q1). Let H be the set of all j such that each form >= 0 on q1 with the value 0 at q_j0 is 0 at q_j. A form >= 0 on q1 is 0 at q_j0 if and only if it is 0 on H: let a0 be the sum of forms >= 0 on q1, 0 at q_j0, one for each j not in H that is > 0 at j. If a >= 0 on q1 is 0 on H, then a0 - e a >= 0 on q1 for small e > 0, so - e a(q_j0) >= 0. If q1' has the same faces as q1, then q1' with the additional vector sum_(j in H) q1'_j has the same faces as q. So q1 is rigid, |J| - 1 <= 11. The map i -> (i or s i in J, sign) is injective, so there are at most 2 |J| <= 24 indices.

Notes on the statements. `HF`, `HP` are the homogeneous forms of IsFace, IsPolytope: `face_iff` and `poly_hom` below. No cited theorem, no hypothesis but the listed ones.

=== STATEMENTS
* HF, HP : Words of this file. A FACE of a family x of vectors is the set of the indices at which a linear form is 0 that is >= 0 on the family (`HF`). `HP x`: the family spans the space, each single index is a face, and the empty set is a face; for x_i = (1, v_i) this says that the v_i are the vertices of a polytope (`poly_hom`). `card_fold` in plain words: let x_i = (p_i, y_i) be a finite family in (R x R^3) x R with `HP`, and let each family w in this space that spans it and has the same faces be a linear image of x up to positive factors. Let a map s of the indices satisfy p_(s i) = p_i and y_(s i) = - y_i. If { i : y_i >= 0 } is a face, or exactly one index has y_i > 0, then there are at most 24 indices.
* hf_map : Faces under a linear bijection with positive factors
* chart : a homogeneous polytope has affine coordinates
-/

/-! # Mirror: fin fold

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

set_option linter.unusedSectionVars false

namespace PT4.Pu3

open PT4Fin

section

variable {ι κ M E E' : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- `Z` is a face of the family `x`: the zero set of a form that is `≥ 0` on `x` -/
def HF (x : ι → E) (Z : Set ι) : Prop := ∃ f : Dual ℝ E, (∀ i, 0 ≤ f (x i)) ∧ Z = {i | f (x i) = 0}

/-- the family spans, each single index is a face, the empty set is a face -/
structure HP (x : ι → E) : Prop where
  span : Submodule.span ℝ (Set.range x) = ⊤
  vert : ∀ i, HF x {i}
  pos : HF x ∅

theorem face_hf {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : IsFace v Z ↔ HF (hom v) Z := face_iff v Z

theorem poly_hom [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) : IsPolytope v ↔ HP (hom v) :=
  ⟨fun h => ⟨span_of_affine v h.1, fun i => (face_hf v _).1 (face_vertex v h.2 i), (face_hf v _).1 (face_empty v)⟩,
    fun h => ⟨affine_of_span v h.span, convexIndependent_of_faces v fun i => (face_hf v _).2 (h.vert i)⟩⟩

theorem HF.form {x : ι → E} {Z : Set ι} (h : HF x Z) : ∃ f : Dual ℝ E, (∀ i, 0 ≤ f (x i)) ∧ ∀ i, f (x i) = 0 ↔ i ∈ Z := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, h1, fun i => by rw [h2]; rfl⟩

theorem HF.mk' {x : ι → E} {Z : Set ι} (f : Dual ℝ E) (h1 : ∀ i, 0 ≤ f (x i)) (h2 : ∀ i, f (x i) = 0 ↔ i ∈ Z) : HF x Z :=
  ⟨f, h1, Set.ext fun i => (h2 i).symm⟩

/-- faces under a linear bijection with positive factors -/
theorem hf_map (x : ι → E) (y : ι → E') (A : E ≃ₗ[ℝ] E') (c : ι → ℝ) (h : ∀ i, 0 < c i ∧ A (x i) = c i • y i) (Z : Set ι) : HF x Z ↔ HF y Z := by
  have e : ∀ (f : Dual ℝ E') i, f (A (x i)) = c i * f (y i) := fun f i => by rw [(h i).2, map_smul, smul_eq_mul]
  constructor
  · intro hx
    obtain ⟨f, h1, h2⟩ := hx.form
    have e' : ∀ i, f (x i) = c i * (f.comp A.symm.toLinearMap) (y i) := fun i => by rw [← e]; simp
    refine HF.mk' (f.comp A.symm.toLinearMap) (fun i => ?_) fun i => ?_
    · exact (mul_nonneg_iff_of_pos_left (h i).1).1 (by rw [← e']; exact h1 i)
    · rw [← h2, e', mul_eq_zero, or_iff_right (h i).1.ne']
  · intro hy
    obtain ⟨f, h1, h2⟩ := hy.form
    refine HF.mk' (f.comp A.toLinearMap) (fun i => ?_) fun i => ?_
    · show 0 ≤ f (A (x i)); rw [e]; exact mul_nonneg (h i).1.le (h1 i)
    · show f (A (x i)) = 0 ↔ _; rw [e, mul_eq_zero, or_iff_right (h i).1.ne', h2]

theorem span_of_forms (x : ι → E) (h : ∀ f : Dual ℝ E, (∀ i, f (x i) = 0) → f = 0) : Submodule.span ℝ (Set.range x) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  exact hf0 (h f fun i => hf (Submodule.subset_span ⟨i, rfl⟩))

theorem form_zero {x : ι → E} (h : Submodule.span ℝ (Set.range x) = ⊤) (f : Dual ℝ E) (hf : ∀ i, f (x i) = 0) : f = 0 :=
  LinearMap.ext_on_range h fun i => by rw [hf, LinearMap.zero_apply]

/-- a homogeneous polytope has affine coordinates -/
theorem chart [Fintype ι] [FiniteDimensional ℝ E] {d : ℕ} (hd : finrank ℝ E = d + 1) (x : ι → E) (hx : HP x) :
    ∃ (A : E ≃ₗ[ℝ] Eh d) (c : ι → ℝ) (v : ι → Fin d → ℝ), IsPolytope v ∧ ∀ i, 0 < c i ∧ A (x i) = c i • hom v i := by
  obtain ⟨e, h1, h2⟩ := hx.pos.form
  have h3 : ∀ i, 0 < e (x i) := fun i => lt_of_le_of_ne (h1 i) fun h => (h2 i).1 h.symm
  have hne : e ≠ 0 := by
    intro h0
    have : IsEmpty ι := ⟨fun i => by have := h3 i; rw [h0] at this; exact lt_irrefl _ this⟩
    have h4 := hx.span
    rw [Set.range_eq_empty, Submodule.span_empty] at h4
    rw [← finrank_top ℝ E, ← h4, finrank_bot] at hd
    omega
  obtain ⟨z0, hz0⟩ : ∃ z, e z = 1 := LinearMap.surjective hne 1
  have hk : finrank ℝ (LinearMap.ker e) = finrank ℝ (Fin d → ℝ) := by
    have := LinearMap.finrank_range_add_finrank_ker e
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, Module.finrank_self, hd] at this
    rw [Module.finrank_fin_fun]; omega
  let B : LinearMap.ker e ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq _ _ hk
  let P : E →ₗ[ℝ] LinearMap.ker e := (LinearMap.id - LinearMap.toSpanSingleton ℝ E z0 ∘ₗ e).codRestrict _ fun z => by
    rw [LinearMap.mem_ker]; simp [hz0]
  have hP : ∀ z, (P z : E) = z - e z • z0 := fun z => rfl
  let L : E →ₗ[ℝ] Eh d := e.prod (B.toLinearMap ∘ₗ P)
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have a1 : e z = 0 := congrArg Prod.fst hz
    have a2 : B (P z) = 0 := congrArg Prod.snd hz
    have a3 : P z = 0 := B.map_eq_zero_iff.1 a2
    have a4 := hP z
    rw [a3, a1, zero_smul, sub_zero] at a4
    exact a4.symm
  let A : E ≃ₗ[ℝ] Eh d := LinearEquiv.ofInjectiveOfFinrankEq L hL (by rw [hd, finrank_Eh])
  have hA : ∀ z, (A z).1 = e z := fun z => rfl
  let v : ι → Fin d → ℝ := fun i => (e (x i))⁻¹ • (A (x i)).2
  have hv : ∀ i, 0 < e (x i) ∧ A (x i) = e (x i) • hom v i := fun i => by
    refine ⟨h3 i, Prod.ext ?_ ?_⟩
    · show (A (x i)).1 = e (x i) * 1
      rw [hA, mul_one]
    · show (A (x i)).2 = e (x i) • (e (x i))⁻¹ • (A (x i)).2
      rw [smul_smul, mul_inv_cancel₀ (h3 i).ne', one_smul]
  refine ⟨A, fun i => e (x i), v, (poly_hom v).2 ⟨?_, fun i => ?_, ?_⟩, hv⟩
  · refine span_of_forms _ fun f hf => ?_
    have h5 : f.comp A.toLinearMap = 0 := form_zero hx.span _ fun i => by
      show f (A (x i)) = 0
      rw [(hv i).2, map_smul, hf, smul_zero]
    refine LinearMap.ext fun z => ?_
    have := LinearMap.congr_fun h5 (A.symm z)
    simpa using this
  · exact (hf_map x (hom v) A _ hv _).1 (hx.vert i)
  · exact (hf_map x (hom v) A _ hv _).1 hx.pos

end

end PT4.Pu3
