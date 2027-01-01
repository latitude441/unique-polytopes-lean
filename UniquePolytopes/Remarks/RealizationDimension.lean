/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.Introduction
public import Library.Universal.Imp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Section 1, before (1.1): the dimension of the realization space of a projectively unique polytope.

HAND PROOF. Write `x_i = (1, p_i)` in `ℝ⁵`. *The action is free.* Suppose that a linear map `X` has each `x_i` as an eigenvector. Take a vertex `i_0` with the eigenvalue `l`. If other eigenvalues occur, then the vertices
with the eigenvalue `l` and the others are two sets that cover all vertices, and their spans meet in 0. So the polytope is a join, hence a pyramid (`join_is_pyramid`). So on a polytope that is no pyramid `X` is a multiple of
the identity. If `M` and `M'` have the same effect on the vertices, apply this to `M⁻¹M'`.
*At most 24.* Let `P` be projectively unique. Each point `(q,a)` of the realization space has `q = M(P)` for a linear bijection `M`, and a factor makes the first coordinate of `M x_{i_0}` equal to 1. These `M` are in `1 + W`,
where `W` is the space of the `X` for which the first coordinate of `X x_{i_0}` is 0, and `dim W = 25 - 1 = 24`. The form `1 - a_F·y` is 0 on the facet `F` of `q`, so it is a multiple of `c_F ∘ M⁻¹`, where `c_F` is the form of `F`; the
value 1 at the origin gives the factor. So `(q,a)` is a differentiable function of `M`, and the dimension is at most 24.
*At least 24.* Translate `P` so that the origin is an interior point. For `M` near 1 the image `M(P)` is a point of the space. The derivative at 1 of `M ↦ M(P)`, on `W`, is `X ↦ ((X x_i)_2 - (X x_i)_1 p_i)_i`. If it is 0, then each `x_i`
is an eigenvector of `X`, so `X` is a multiple of the identity, and `X = 0` because `X` is in `W`. So the derivative is injective and has a linear left inverse `L`. By the inverse function theorem the image of the space under
`L` contains an open set of `ℝ²⁴`. A linear map does not raise the dimension.
*Pyramids.* Let `f` be the linear form that is 0 on the base and 1 at the vector `x_0` of the apex. The map `T_s(y) = y + (s-1) f(y) x_0` fixes the base and multiplies `x_0` by `s`. If `M` maps `P` to `q`, then so does each multiple of
`M T_s`. So we can take the first coordinate 1 at the apex and at one vertex of the base. This gives two independent conditions, so `M` is in `1 + W'` with `dim W' = 23`, and the dimension is at most 23.

FIDELITY. Printed (Section 1): "The number $4(f_0+f_3)-f_{03}$ is the number of variables minus the number of equations in a description of the realization space of $P$: there are four variables for each vertex and four for each
facet, and one equation for each pair of a facet and a vertex on it. ... If $P$ is projectively unique and not a pyramid, then the dimension of its realization space is $24$, the dimension of the group of projective transformations of $\RR^4$. Indeed, the
transformations that are defined on a given realization form an open part of this group. So the group acts on the realization space only in this partial sense, and this action is free if $P$ is not a join of two proper faces [Adiprasito and Ziegler, Section 1]. A $4$-polytope
that is such a join is a pyramid. If $P$ is a projectively unique pyramid, then the dimension is smaller, because a family of projective maps with one real parameter fixes the apex and all points of the base."
Lean. `realizationSpace p` is the set of all `(q,a)`, `q_i ∈ ℝ⁴` for each vertex and `a_F ∈ ℝ⁴` for each facet, such that the `q_i` are the vertices of a polytope with the same face lattice (with labels), `a_F·q_i = 1` if the vertex is
on the facet and `a_F·q_i < 1` if not. So the origin is an interior point of each realization; this is the usual description with four variables for each facet. "Dimension" is the Hausdorff dimension `dimH`.
`dimension_24`: for a projectively unique 4-polytope that is no pyramid it is equal to 24.
`projective_maps_free`: the 5x5 matrices have the dimension 24 + 1, so the group (the matrices up to a factor) has the dimension 24; the invertible matrices that are defined on `P`, that is, positive in the first coordinate at all
vertices, are an open set that contains 1; if `P` is no pyramid, two of them with the same images of the vertices are proportional, so they give the same projective map. The paper cites this for polytopes that are no join; here
it is proved, and no cited hypothesis is used.
`dimension_pyramid`: for a projectively unique pyramid the realization space is not empty and its dimension is at most 23, so it is smaller than 24; and there is a facet with all vertices except one, the apex, and a linear map `T_s`
for each `s > 0` that is bijective, multiplies the vector of the apex by `s` (so it fixes the apex), and fixes each point of the base; `T_s` and `T_{s'}` are proportional only for `s = s'`, so this is a family of different projective maps.
As printed.
The word "because" is in the hand proof: the bound 23 is proved with the maps `T_s`.
The module imports `Introduction` for `join_is_pyramid`.

Fidelity (verdict of a reader who did not write the file): `dimension_24` SAME ("dimension" is read as the Hausdorff dimension, for realizations with 0 inside; the paper does not name a notion of
dimension). `projective_maps_free` SAME (stated on linear representatives; the quotient by scalars is not formed in Lean). `dimension_pyramid` STRONGER (the space is not empty, the dimension is at most
23, and the family of maps is given).
-/

namespace UniquePolytopes.Text
open Module PT4Fin Filter Topology
open PT4FlagP (IsPyramid)

/-- the space `ℝ⁵ = ℝ × ℝ⁴`, in which the point `y` has the vector `(1, y)` -/
abbrev E5 : Type := Eh 4
/-- the linear maps of `ℝ⁵` -/
abbrev H5 : Type := E5 →L[ℝ] E5

variable {ι : Type} [Fintype ι]

noncomputable instance (p : ι → Fin 4 → ℝ) : Fintype (Fct p) := Fintype.ofFinite _

/-- The realization space of the polytope with the vertices `p_i`: four variables for each vertex and four for each facet, `a_F · q_i = 1` if the vertex `i` is on the facet `F`, and `a_F · q_i < 1`
if not, where the points `q_i` are the vertices of a polytope with the same face lattice. -/
def realizationSpace (p : ι → Fin 4 → ℝ) : Set ((ι → Fin 4 → ℝ) × (Fct p → Fin 4 → ℝ)) :=
  {s | PU6.IsPolytope s.1 ∧ PU6.IsCombIso p s.1 (Equiv.refl ι) ∧ ∀ F i, ∑ k, s.2 F k * s.1 i k ≤ 1 ∧ (∑ k, s.2 F k * s.1 i k = 1 ↔ i ∈ F.1)}

/-- the images of the points `p_i` under the projective map of the linear map `M` -/
noncomputable def imageBy (p : ι → Fin 4 → ℝ) (M : H5) : ι → Fin 4 → ℝ := fun i => ((M (1, p i)).1)⁻¹ • (M (1, p i)).2

omit [Fintype ι] in
theorem imageBy_eq {p q : ι → Fin 4 → ℝ} {M : H5} {i : ι} {k : ℝ} (hk : k ≠ 0) (h : M (1, p i) = k • ((1, q i) : E5)) : imageBy p M i = q i := by
  simp only [imageBy, h, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, smul_smul, inv_mul_cancel₀ hk, one_smul]

omit [Fintype ι] in
theorem imageBy_spec (p : ι → Fin 4 → ℝ) (M : H5) (i : ι) (h : (M (1, p i)).1 ≠ 0) : M (1, p i) = (M (1, p i)).1 • ((1, imageBy p M i) : E5) := by
  refine Prod.ext (by simp) ?_
  simp only [imageBy, Prod.smul_snd, smul_smul, mul_inv_cancel₀ h, one_smul]

/-! ### The action is free on a polytope that is no pyramid -/
theorem scalar_of_eigen {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) (hnp : ¬ IsPyramid p) (X : E5 →ₗ[ℝ] E5) (l : ι → ℝ) (h : ∀ i, X (1, p i) = l i • ((1, p i) : E5)) :
    ∃ c : ℝ, ∀ y, X y = c • y := by
  have hs := span_of_affine p hp.1
  have : Nonempty ι := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    rw [Set.range_eq_empty, Submodule.span_empty] at hs
    have := hs ▸ (Submodule.mem_top : ((1, 0) : E5) ∈ ⊤)
    exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot ℝ).1 this))
  obtain ⟨i0⟩ := this
  by_cases hG : {i | l i ≠ l i0}.Nonempty
  · refine absurd (join_is_pyramid hp (F := {i | l i = l i0}) (G := {i | l i ≠ l i0}) ⟨i0, rfl⟩ hG (by ext i; simp [em]) ?_) hnp
    have ind := (Module.End.eigenspaces_iSupIndep X) (l i0)
    refine ind.mono ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
      exact Module.End.mem_eigenspace_iff.2 (by rw [h i, show l i = l i0 from hi])
    · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
      exact Submodule.mem_iSup_of_mem (l i) (Submodule.mem_iSup_of_mem hi (Module.End.mem_eigenspace_iff.2 (h i)))
  · refine ⟨l i0, fun y => ?_⟩
    have e : ∀ i, l i = l i0 := fun i => by by_contra hc; exact hG ⟨i, hc⟩
    have : X = l i0 • LinearMap.id := by
      refine LinearMap.ext_on_range hs fun i => ?_
      rw [h i, e i]; rfl
    rw [this]; rfl

/-! ### The forms of the facets -/
omit [Fintype ι] in
theorem facet_form (p : ι → Fin 4 → ℝ) : ∃ c : Fct p → Dual ℝ E5, ∀ F i, 0 ≤ c F (1, p i) ∧ (c F (1, p i) = 0 ↔ i ∈ F.1) := by
  choose c h1 h2 using fun F : Fct p => (face_iff p F.1).1 F.2.1
  exact ⟨c, fun F i => ⟨h1 F i, by
    constructor
    · intro h; rw [h2 F]; exact h
    · intro h; rw [h2 F] at h; exact h⟩⟩

theorem dual_ext (c : Dual ℝ E5) (t : ℝ) (y : Fin 4 → ℝ) : c (t, y) = t * c (1, 0) + ∑ k, c (0, Pi.single k 1) * y k := PU6.dual_coord c t y

/-- a projective image of a polytope is a polytope with the same face lattice -/
theorem proj_polytope {p q : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) (h : PU6.IsProjIso p q (Equiv.refl ι)) : PU6.IsPolytope q ∧ PU6.IsCombIso p q (Equiv.refl ι) := by
  have hc := PT4.G.proj_comb' h
  refine ⟨⟨affine_of_span q ?_, convexIndependent_of_faces q fun j => ?_⟩, hc⟩
  · obtain ⟨g, k, h⟩ := h
    have hs := span_of_affine p hp.1
    rw [eq_top_iff]
    intro y _
    have : g.symm y ∈ Submodule.span ℝ (Set.range fun i => ((1, p i) : E5)) := hs ▸ Submodule.mem_top
    have h1 := Submodule.mem_map_of_mem (f := (g : E5 →ₗ[ℝ] E5)) this
    rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    refine (Submodule.map_span_le _ _ _).2 ?_ h1
    rintro _ ⟨i, rfl⟩
    rw [LinearEquiv.coe_coe, (h i).2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have := (hc {j}).1 (face_vertex p hp.2 j)
    simpa using this

/-- a projective image of `p` that has the origin on the positive side of all facets gives a point of the realization space -/
theorem mem_space {p q : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) {c : Fct p → Dual ℝ E5} (hc : ∀ F i, 0 ≤ c F (1, p i) ∧ (c F (1, p i) = 0 ↔ i ∈ F.1))
    (g : E5 ≃ₗ[ℝ] E5) (k : ι → ℝ) (h : ∀ i, 0 < k i ∧ g (1, p i) = k i • ((1, q i) : E5)) (h0 : ∀ F, 0 < c F (g.symm (1, 0))) :
    ∃ a, (q, a) ∈ realizationSpace p := by
  obtain ⟨h1, h2⟩ := proj_polytope hp ⟨g, k, h⟩
  refine ⟨fun F j => -(c F (g.symm (1, 0)))⁻¹ * c F (g.symm (0, Pi.single j 1)), h1, h2, fun F i => ?_⟩
  have e1 : (1, q i) = (k i)⁻¹ • g (1, p i) := by rw [(h i).2, smul_smul, inv_mul_cancel₀ (h i).1.ne', one_smul]
  have e2 : c F (g.symm (1, q i)) = (k i)⁻¹ * c F (1, p i) := by rw [e1, map_smul, LinearEquiv.symm_apply_apply, map_smul, smul_eq_mul]
  have e3 := dual_ext ((c F).comp (g.symm : E5 →ₗ[ℝ] E5)) 1 (q i)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e3
  rw [e2, one_mul] at e3
  have e4 : ∑ j, -(c F (g.symm (1, 0)))⁻¹ * c F (g.symm (0, Pi.single j 1)) * q i j = 1 - (c F (g.symm (1, 0)))⁻¹ * ((k i)⁻¹ * c F (1, p i)) := by
    rw [e3, mul_add, inv_mul_cancel₀ (h0 F).ne', Finset.mul_sum, ← sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have p1 := inv_pos.2 (h0 F)
  have p2 := inv_pos.2 (h i).1
  show ∑ j, -(c F (g.symm (1, 0)))⁻¹ * c F (g.symm (0, Pi.single j 1)) * q i j ≤ 1 ∧ (∑ j, -(c F (g.symm (1, 0)))⁻¹ * c F (g.symm (0, Pi.single j 1)) * q i j = 1 ↔ _)
  rw [e4]
  refine ⟨by have := mul_nonneg p1.le (mul_nonneg p2.le (hc F i).1); linarith, ?_⟩
  rw [sub_eq_self, mul_eq_zero, or_iff_right p1.ne', mul_eq_zero, or_iff_right p2.ne', (hc F i).2]

/-- coordinates on a linear subspace of the matrices -/
theorem coordinates (W : Submodule ℝ H5) {n : ℕ} (hn : finrank ℝ W = n) : ∃ J : (Fin n → ℝ) →L[ℝ] H5, Function.Injective J ∧ ∀ M, M ∈ W ↔ ∃ X, J X = M := by
  have i1 : Module.Free ℝ W := Module.Free.of_divisionRing ℝ W
  have i2 : FiniteDimensional ℝ W := FiniteDimensional.finiteDimensional_submodule W
  obtain ⟨e⟩ : Nonempty ((Fin n → ℝ) ≃ₗ[ℝ] W) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [Module.finrank_fin_fun, hn])
  refine ⟨LinearMap.toContinuousLinearMap (W.subtype ∘ₗ (e : (Fin n → ℝ) →ₗ[ℝ] W)), fun X Y h => e.injective (Subtype.ext h), fun M => ⟨fun h => ⟨e.symm ⟨M, h⟩, ?_⟩, ?_⟩⟩
  · show ((e (e.symm ⟨M, h⟩) : W) : H5) = M
    rw [e.apply_symm_apply]
  · rintro ⟨X, rfl⟩; exact (e X).2

/-! ### The upper bound -/
theorem dim_le {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) (W : Submodule ℝ H5)
    (hW : ∀ q : ι → Fin 4 → ℝ, PU6.IsPolytope q → PU6.IsCombIso p q (Equiv.refl ι) →
      ∃ (g : E5 ≃ₗ[ℝ] E5) (k : ι → ℝ), (∀ i, 0 < k i ∧ g (1, p i) = k i • ((1, q i) : E5)) ∧ LinearMap.toContinuousLinearMap (g : E5 →ₗ[ℝ] E5) - 1 ∈ W) :
    dimH (realizationSpace p) ≤ finrank ℝ W := by
  classical
  have hs := span_of_affine p hp.1
  obtain ⟨c, hc⟩ := facet_form p
  obtain ⟨J, -, hJ⟩ := coordinates W rfl
  let Ψ : (Fin (finrank ℝ W) → ℝ) → (ι → Fin 4 → ℝ) × (Fct p → Fin 4 → ℝ) := fun X =>
    (imageBy p (1 + J X), fun F j => -((c F (Ring.inverse (1 + J X : H5) (1, 0)))⁻¹ * c F (Ring.inverse (1 + J X : H5) (0, Pi.single j 1))))
  let U : Set (Fin (finrank ℝ W) → ℝ) := {X | IsUnit (1 + J X : H5) ∧ (∀ i, ((1 + J X : H5) (1, p i)).1 ≠ 0) ∧ ∀ F, c F (Ring.inverse (1 + J X : H5) (1, 0)) ≠ 0}
  have cover : realizationSpace p ⊆ Ψ '' U := by
    rintro ⟨q, a⟩ ⟨h1, h2, h3⟩
    obtain ⟨g, k, h4, h5⟩ := hW q h1 h2
    set M : H5 := LinearMap.toContinuousLinearMap (g : E5 →ₗ[ℝ] E5) with hM
    set M' : H5 := LinearMap.toContinuousLinearMap (g.symm : E5 →ₗ[ℝ] E5) with hM'
    let u : H5ˣ := ⟨M, M', ContinuousLinearMap.ext fun y => g.apply_symm_apply y, ContinuousLinearMap.ext fun y => g.symm_apply_apply y⟩
    have eM : (1 + (M - 1) : H5) = M := by abel
    have inv : Ring.inverse M = M' := Ring.inverse_unit u
    -- the form of the facet
    have form : ∀ F, ∃ s : ℝ, s ≠ 0 ∧ s * c F (g.symm (1, 0)) = 1 ∧ ∀ j, s * c F (g.symm (0, Pi.single j 1)) = - a F j := fun F => by
      let A : Dual ℝ E5 := LinearMap.fst ℝ ℝ (Fin 4 → ℝ) - ∑ j, a F j • (LinearMap.proj j).comp (LinearMap.snd ℝ ℝ (Fin 4 → ℝ))
      have hA : ∀ t y, A (t, y) = t - ∑ j, a F j * y j := fun t y => by simp [A, LinearMap.sum_apply]
      have cne : c F ≠ 0 := fun h0 => F.ne_univ p hs (Set.eq_univ_of_forall fun i => (hc F i).2.1 (by rw [h0]; rfl))
      obtain ⟨s, e⟩ := form_unique _ F.2.2 (c F) (A.comp (g : E5 →ₗ[ℝ] E5)) cne (zero_on_span p F.1 _ fun i hi => (hc F i).2.2 hi)
        (zero_on_span p F.1 _ fun i hi => by
          show A (g (1, p i)) = 0
          rw [(h4 i).2, map_smul, hA, (h3 F i).2.2 hi, sub_self, smul_zero])
      have e' : ∀ y, A y = s * c F (g.symm y) := fun y => by
        have := LinearMap.congr_fun e (g.symm y)
        simpa using this
      have e0 : s * c F (g.symm (1, 0)) = 1 := by rw [← e', hA]; simp
      refine ⟨s, left_ne_zero_of_mul (e0 ▸ one_ne_zero), e0, fun j => ?_⟩
      rw [← e', hA]
      simp [Pi.single_apply]
    obtain ⟨X, hX⟩ := (hJ _).1 h5
    refine ⟨X, ⟨?_, fun i => ?_, fun F => ?_⟩, ?_⟩
    · show IsUnit (1 + J X : H5); rw [hX, eM]; exact u.isUnit
    · show ((1 + J X : H5) (1, p i)).1 ≠ 0
      rw [hX, eM]; show (g (1, p i)).1 ≠ 0
      rw [(h4 i).2]; simpa using (h4 i).1.ne'
    · show c F (Ring.inverse (1 + J X : H5) (1, 0)) ≠ 0
      rw [hX, eM, inv]
      obtain ⟨s, -, e, -⟩ := form F
      exact right_ne_zero_of_mul (e ▸ one_ne_zero)
    · refine Prod.ext ?_ ?_
      · show imageBy p (1 + J X) = q
        rw [hX, eM]; funext i
        exact imageBy_eq (h4 i).1.ne' (h4 i).2
      · funext F j
        show -((c F (Ring.inverse (1 + J X : H5) (1, 0)))⁻¹ * c F (Ring.inverse (1 + J X : H5) (0, Pi.single j 1))) = a F j
        rw [hX, eM, inv]
        obtain ⟨s, s0, e, e'⟩ := form F
        show -((c F (g.symm (1, 0)))⁻¹ * c F (g.symm (0, Pi.single j 1))) = a F j
        rw [← eq_inv_of_mul_eq_one_left e, e' j, neg_neg]
  have diff : DifferentiableOn ℝ Ψ U := by
    intro X hX
    obtain ⟨⟨u, hu⟩, h2, h3⟩ := hX
    refine DifferentiableAt.differentiableWithinAt ?_
    have d0 : DifferentiableAt ℝ (fun X : Fin (finrank ℝ W) → ℝ => (1 + J X : H5)) X := (J.differentiableAt (x := X)).const_add (1 : H5)
    have d1 : DifferentiableAt ℝ (fun X : Fin (finrank ℝ W) → ℝ => Ring.inverse (1 + J X : H5)) X :=
      DifferentiableAt.comp (g := Ring.inverse) X (by rw [← hu]; exact (contDiffAt_ringInverse ℝ (n := 1) u).differentiableAt one_ne_zero) d0
    have ev : ∀ (φ : (Fin (finrank ℝ W) → ℝ) → H5) (y : E5), DifferentiableAt ℝ φ X → DifferentiableAt ℝ (fun X => φ X y) X := fun φ y h => h.clm_apply (differentiableAt_const y)
    refine DifferentiableAt.prodMk (differentiableAt_pi.2 fun i => ?_) (differentiableAt_pi.2 fun F => differentiableAt_pi.2 fun j => ?_)
    · have := ev _ (1, p i) d0
      exact (this.fst.inv (h2 i)).smul this.snd
    · have cd : ∀ y, DifferentiableAt ℝ (fun X : Fin (finrank ℝ W) → ℝ => c F (Ring.inverse (1 + J X : H5) y)) X := fun y =>
        (LinearMap.toContinuousLinearMap (c F)).differentiableAt.comp X (ev _ y d1)
      exact (((cd _).inv (h3 F)).mul (cd _)).neg
  exact (dimH_mono cover).trans ((diff.dimH_image_le.trans (dimH_mono (Set.subset_univ _))).trans (by rw [Real.dimH_univ_eq_finrank, Module.finrank_fin_fun]))

/-! ### The lower bound -/
/-- the condition `(X (1, p i)).1 = 0` as a linear form in `X` -/
noncomputable def firstAt (y : E5) : H5 →ₗ[ℝ] ℝ where
  toFun X := (X y).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_H5 : finrank ℝ H5 = 25 := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E5) (F' := E5)).finrank_eq, Module.finrank_linearMap, finrank_Eh]

theorem finrank_ker_firstAt (y : Fin 4 → ℝ) : finrank ℝ (LinearMap.ker (firstAt (1, y))) = 24 := by
  have h := LinearMap.finrank_range_add_finrank_ker (firstAt (1, y))
  have : LinearMap.range (firstAt (1, y)) = ⊤ := LinearMap.range_eq_top.2 fun t => ⟨t • 1, by simp [firstAt]⟩
  rw [this, finrank_top, Module.finrank_self, finrank_H5] at h
  omega

theorem le_dim {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) (hnp : ¬ IsPyramid p) (i0 : ι) (T : Set (ι → Fin 4 → ℝ)) (hT : ∀ᶠ M in 𝓝 (1 : H5), imageBy p M ∈ T) :
    24 ≤ dimH T := by
  set W := LinearMap.ker (firstAt (1, p i0)) with hWd
  obtain ⟨J, Jinj, hJ⟩ := coordinates W (finrank_ker_firstAt _)
  let Φ : (Fin 24 → ℝ) → ι → Fin 4 → ℝ := fun X => imageBy p (1 + J X)
  let ev : ι → (Fin 24 → ℝ) →L[ℝ] E5 := fun i => (ContinuousLinearMap.apply ℝ E5 ((1, p i) : E5)).comp J
  have hev : ∀ i X, ev i X = J X (1, p i) := fun _ _ => rfl
  let P1 : E5 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin 4 → ℝ)
  let P2 : E5 →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.snd ℝ ℝ (Fin 4 → ℝ)
  let Di : ι → ((Fin 24 → ℝ) →L[ℝ] (Fin 4 → ℝ)) := fun i => (P2.comp (ev i) : (Fin 24 → ℝ) →L[ℝ] (Fin 4 → ℝ)) - ((P1.comp (ev i)).smulRight (p i) : (Fin 24 → ℝ) →L[ℝ] (Fin 4 → ℝ))
  let D : (Fin 24 → ℝ) →L[ℝ] (ι → Fin 4 → ℝ) := ContinuousLinearMap.pi Di
  have hD : ∀ X i, D X i = (J X (1, p i)).2 - (J X (1, p i)).1 • p i := fun _ _ => rfl
  have strict : HasStrictFDerivAt Φ D 0 := by
    refine hasStrictFDerivAt_pi.2 fun i => ?_
    have a : HasStrictFDerivAt (fun X : Fin 24 → ℝ => (1 + J X : H5) (1, p i)) (ev i) 0 := by
      have := (ev i).hasStrictFDerivAt (x := 0) |>.const_add ((1, p i) : E5)
      exact this
    have a1 := P1.hasStrictFDerivAt.comp 0 a
    have a2 := P2.hasStrictFDerivAt.comp 0 a
    have v : (((1 + J 0 : H5) (1, p i)) : E5) = (1, p i) := by simp
    have a3 := (hasStrictDerivAt_inv (x := (((1 + J 0 : H5) (1, p i)) : E5).1) (by rw [v]; exact one_ne_zero)).comp_hasStrictFDerivAt 0 a1
    refine (a3.smul a2).congr_fderiv ?_
    ext1 X
    show ((1 + J 0 : H5) (1, p i)).1⁻¹ • (J X (1, p i)).2 + (-(((1 + J 0 : H5) (1, p i)).1 ^ 2)⁻¹ * (J X (1, p i)).1) • ((1 + J 0 : H5) (1, p i)).2 = (J X (1, p i)).2 - (J X (1, p i)).1 • p i
    rw [v]
    simp [sub_eq_add_neg]
  have inj : LinearMap.ker (D : (Fin 24 → ℝ) →ₗ[ℝ] ι → Fin 4 → ℝ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro X hX
    obtain ⟨s, hs⟩ := scalar_of_eigen hp hnp (J X).toLinearMap (fun i => (J X (1, p i)).1) fun i => by
      have := congrFun hX i
      rw [show (D : (Fin 24 → ℝ) →ₗ[ℝ] ι → Fin 4 → ℝ) X i = D X i from rfl, hD] at this
      exact Prod.ext (by simp) (by simpa using sub_eq_zero.1 this)
    have h0 : (J X (1, p i0)).1 = 0 := LinearMap.mem_ker.1 ((hJ (J X)).2 ⟨X, rfl⟩)
    have s0 : s = 0 := by
      have := congrArg Prod.fst (hs (1, p i0))
      rw [show ((J X).toLinearMap (1, p i0)).1 = 0 from h0] at this
      simpa using this.symm
    refine Jinj ((ContinuousLinearMap.ext fun y => ?_).trans (map_zero J).symm)
    have := hs y
    rw [s0, zero_smul] at this
    exact this
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  let L' : (ι → Fin 4 → ℝ) →L[ℝ] (Fin 24 → ℝ) := LinearMap.toContinuousLinearMap L
  have c1 : L'.comp D = ContinuousLinearMap.id ℝ (Fin 24 → ℝ) := ContinuousLinearMap.ext fun X => LinearMap.congr_fun hL X
  have c2 : HasStrictFDerivAt (L' ∘ Φ) (ContinuousLinearMap.id ℝ (Fin 24 → ℝ)) 0 := c1 ▸ L'.hasStrictFDerivAt.comp 0 strict
  have c3 := c2.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun X => ⟨X, rfl⟩)
  have c4 : ∀ᶠ X : Fin 24 → ℝ in 𝓝 0, Φ X ∈ T := by
    have ct : ContinuousAt (fun X : Fin 24 → ℝ => (1 + J X : H5)) 0 := (continuous_const.add J.continuous).continuousAt
    have : Tendsto (fun X : Fin 24 → ℝ => (1 + J X : H5)) (𝓝 0) (𝓝 1) := by
      have := ct.tendsto
      simpa using this
    exact this.eventually hT
  have c5 : L' '' T ∈ 𝓝 ((L' ∘ Φ) 0) := by
    rw [← c3, mem_map]
    exact c4.mono fun X hX => ⟨Φ X, hX, rfl⟩
  have c6 := (Real.dimH_of_mem_nhds c5).symm.le.trans (L'.lipschitzWith.dimH_image_le T)
  rw [Module.finrank_fin_fun] at c6
  exact_mod_cast c6

/-! ### A base point -/
omit [Fintype ι] in
theorem exists_vertex {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) (i0 : ι) : ∃ j, j ≠ i0 := by
  by_contra hc
  push Not at hc
  have hs := span_of_affine p hp.1
  have e : (Set.range fun i => ((1, p i) : E5)) = {(1, p i0)} := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; rw [hc i]; rfl
    · rintro rfl; exact ⟨i0, rfl⟩
  rw [e] at hs
  have h : finrank ℝ (Submodule.span ℝ {((1, p i0) : E5)}) = finrank ℝ (⊤ : Submodule ℝ E5) := by rw [hs]
  rw [finrank_span_singleton (fun h => one_ne_zero (congrArg Prod.fst h)), finrank_top, finrank_Eh] at h
  omega

omit [Fintype ι] in
theorem exists_index {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) : Nonempty ι := by
  by_contra hc
  rw [not_nonempty_iff] at hc
  have hs := span_of_affine p hp.1
  rw [Set.range_eq_empty, Submodule.span_empty] at hs
  have := hs ▸ (Submodule.mem_top : ((1, 0) : E5) ∈ ⊤)
  exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot ℝ).1 this))

/-- a point on the positive side of all facets -/
theorem exists_centre {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) {c : Fct p → Dual ℝ E5} (hc : ∀ F i, 0 ≤ c F (1, p i) ∧ (c F (1, p i) = 0 ↔ i ∈ F.1)) :
    ∃ o : Fin 4 → ℝ, ∀ F, 0 < c F (1, o) := by
  have := exists_index hp
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨(Fintype.card ι : ℝ)⁻¹ • ∑ i, p i, fun F => ?_⟩
  have e : ((1, (Fintype.card ι : ℝ)⁻¹ • ∑ i, p i) : E5) = (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((1, p i) : E5) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, hN.ne']
    · simp [Prod.snd_sum]
  rw [e, map_smul, map_sum, smul_eq_mul]
  refine mul_pos (inv_pos.2 hN) ?_
  obtain ⟨i, hi⟩ : ∃ i, i ∉ F.1 := by
    by_contra h
    push Not at h
    exact F.ne_univ p (span_of_affine p hp.1) (Set.eq_univ_of_forall h)
  exact Finset.sum_pos' (fun i _ => (hc F i).1) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hc F i).1 fun h => hi ((hc F i).2.1 h.symm)⟩

/-- the translation by `-o` -/
def shift (o : Fin 4 → ℝ) : E5 ≃ₗ[ℝ] E5 where
  toFun y := (y.1, y.2 - y.1 • o)
  map_add' y y' := Prod.ext rfl (by simp only [Prod.snd_add, Prod.fst_add, add_smul]; abel)
  map_smul' a y := Prod.ext rfl (by simp only [Prod.smul_snd, Prod.smul_fst, smul_sub, smul_smul, smul_eq_mul, RingHom.id_apply])
  invFun y := (y.1, y.2 + y.1 • o)
  left_inv y := Prod.ext rfl (by simp)
  right_inv y := Prod.ext rfl (by simp)

theorem shift_vertex (o y : Fin 4 → ℝ) : shift o (1, y) = (1, y - o) := Prod.ext rfl (by simp [shift])
theorem shift_symm_one (o : Fin 4 → ℝ) : (shift o).symm (1, 0) = (1, o) := Prod.ext rfl (by simp [shift])

/-- the realization space is not empty -/
theorem space_nonempty {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) : (realizationSpace p).Nonempty := by
  obtain ⟨c, hc⟩ := facet_form p
  obtain ⟨o, ho⟩ := exists_centre hp hc
  obtain ⟨a, ha⟩ := mem_space (q := fun i => p i - o) hp hc (shift o) (fun _ => 1) (fun i => ⟨one_pos, by rw [shift_vertex, one_smul]⟩) fun F => by
    rw [shift_symm_one]; exact ho F
  exact ⟨_, ha⟩

/-! ### The theorems -/
/-- The projective maps that are defined on a given `4`-polytope form an open part of the group, whose dimension is `25 - 1 = 24`; if the polytope is no pyramid, then two of these maps with the
same effect on the vertices are equal (the matrices are proportional). -/
theorem projective_maps_free {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) :
    finrank ℝ H5 = 24 + 1 ∧ IsOpen {M : H5 | IsUnit M ∧ ∀ i, 0 < (M (1, p i)).1} ∧ (1 : H5) ∈ {M : H5 | IsUnit M ∧ ∀ i, 0 < (M (1, p i)).1} ∧
    (¬ IsPyramid p → ∀ M ∈ {M : H5 | IsUnit M ∧ ∀ i, 0 < (M (1, p i)).1}, ∀ M' ∈ {M : H5 | IsUnit M ∧ ∀ i, 0 < (M (1, p i)).1},
      imageBy p M = imageBy p M' → ∃ c : ℝ, 0 < c ∧ M' = c • M) := by
  refine ⟨finrank_H5, ?_, ⟨isUnit_one, fun i => one_pos⟩, ?_⟩
  · have e : {M : H5 | IsUnit M ∧ ∀ i, 0 < (M (1, p i)).1} = {M : H5 | IsUnit M} ∩ ⋂ i, {M : H5 | 0 < (M (1, p i)).1} := by ext M; simp
    rw [e]
    refine (Units.isOpen : IsOpen {M : H5 | IsUnit M}).inter (isOpen_iInter_of_finite fun i => ?_)
    have : Continuous fun M : H5 => (M (1, p i)).1 := continuous_fst.comp (ContinuousLinearMap.apply ℝ E5 ((1, p i) : E5)).continuous
    exact isOpen_Ioi.preimage this
  · rintro hnp M ⟨⟨u, rfl⟩, h1⟩ M' ⟨-, h2⟩ h
    obtain ⟨c, hc⟩ := scalar_of_eigen hp hnp ((↑u⁻¹ * M' : H5) : E5 →ₗ[ℝ] E5) (fun i => (M' (1, p i)).1 * ((u : H5) (1, p i)).1⁻¹) fun i => by
      show (↑u⁻¹ : H5) (M' (1, p i)) = _
      rw [imageBy_spec p M' i (h2 i).ne', ← h, map_smul]
      have e : ((1, imageBy p (u : H5) i) : E5) = ((u : H5) (1, p i)).1⁻¹ • (u : H5) (1, p i) := by
        conv_rhs => rw [imageBy_spec p (u : H5) i (h1 i).ne', smul_smul]
        simp [(h1 i).ne']
      have e2 : (↑u⁻¹ : H5) ((u : H5) (1, p i)) = (1, p i) := by
        have := congrArg (fun X : H5 => X (1, p i)) u.inv_mul
        exact this
      rw [e, map_smul, e2, smul_smul]
      congr 1
      simp [(h1 i).ne']
    have e3 : M' = c • (u : H5) := ContinuousLinearMap.ext fun y => by
      have := congrArg (u : H5) (hc y)
      rw [map_smul] at this
      show M' y = c • (u : H5) y
      rw [← this]
      have e4 := congrArg (fun X : H5 => X (M' y)) u.mul_inv
      exact e4.symm
    refine ⟨c, ?_, e3⟩
    obtain ⟨i⟩ := exists_index hp
    have := h2 i
    rw [e3] at this
    exact pos_of_mul_pos_left this (h1 i).le

omit [Fintype ι] in
/-- a pyramid stays a pyramid -/
theorem pyramid_of_comb {p q : ι → Fin 4 → ℝ} (h : PU6.IsCombIso p q (Equiv.refl ι)) (hq : IsPyramid q) : IsPyramid p := by
  have h' : ∀ Z, PU6.IsFace p Z ↔ PU6.IsFace q Z := fun Z => by simpa using h Z
  obtain ⟨i, h1, h2, h3⟩ := hq
  exact ⟨i, (h' _).2 h1, h2, fun Z hZ => h3 Z ((h' Z).1 hZ)⟩

/-- the realization space of a `4`-polytope that is no pyramid has at least the dimension 24 -/
theorem dim_ge {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) (hnp : ¬ IsPyramid p) : 24 ≤ dimH (realizationSpace p) := by
  obtain ⟨c, hc⟩ := facet_form p
  obtain ⟨o, ho⟩ := exists_centre hp hc
  obtain ⟨i0⟩ := exists_index hp
  have hpr : PU6.IsProjIso p (fun i => p i - o) (Equiv.refl ι) := ⟨shift o, fun _ => 1, fun i => ⟨one_pos, by
    show shift o (1, p i) = (1 : ℝ) • ((1, p i - o) : E5)
    rw [shift_vertex, one_smul]⟩⟩
  obtain ⟨hp0, hcb⟩ := proj_polytope hp hpr
  refine (le_dim hp0 (fun h => hnp (pyramid_of_comb hcb h)) i0 (Prod.fst '' realizationSpace p) ?_).trans (LipschitzWith.prod_fst.dimH_image_le _)
  have n1 : ∀ᶠ M in 𝓝 (1 : H5), IsUnit M := Units.isOpen.mem_nhds isUnit_one
  have n2 : ∀ᶠ M in 𝓝 (1 : H5), ∀ i, 0 < (M (1, p i - o)).1 := eventually_all.2 fun i => by
    have : Continuous fun M : H5 => (M (1, p i - o)).1 := continuous_fst.comp (ContinuousLinearMap.apply ℝ E5 ((1, p i - o) : E5)).continuous
    exact this.continuousAt.eventually_mem (Ioi_mem_nhds (show (0 : ℝ) < ((1 : H5) (1, p i - o)).1 from one_pos))
  have n3 : ∀ᶠ M in 𝓝 (1 : H5), ∀ F, 0 < c F ((shift o).symm ((Ring.inverse M : H5) (1, 0))) := eventually_all.2 fun F => by
    have c1 : ContinuousAt Ring.inverse (1 : H5) := NormedRing.inverse_continuousAt (1 : H5ˣ)
    have c2 : Continuous fun M : H5 => c F ((shift o).symm (M (1, 0))) :=
      ((c F).comp ((shift o).symm : E5 →ₗ[ℝ] E5)).continuous_of_finiteDimensional.comp (ContinuousLinearMap.apply ℝ E5 ((1, 0) : E5)).continuous
    have c3 : ContinuousAt (fun M : H5 => c F ((shift o).symm ((Ring.inverse M : H5) (1, 0)))) 1 := ContinuousAt.comp (g := fun M : H5 => c F ((shift o).symm (M (1, 0)))) c2.continuousAt c1
    refine c3.eventually_mem (Ioi_mem_nhds ?_)
    rw [Ring.inverse_one]
    show 0 < c F ((shift o).symm (1, 0))
    rw [shift_symm_one]; exact ho F
  filter_upwards [n1, n2, n3] with M h1 h2 h3
  obtain ⟨u, rfl⟩ := h1
  rw [Ring.inverse_unit] at h3
  let g' : E5 ≃ₗ[ℝ] E5 := LinearEquiv.ofLinearMap ((u : H5) : E5 →ₗ[ℝ] E5) ((↑u⁻¹ : H5) : E5 →ₗ[ℝ] E5)
    (LinearMap.ext fun y => congrArg (fun X : H5 => X y) u.mul_inv) (LinearMap.ext fun y => congrArg (fun X : H5 => X y) u.inv_mul)
  obtain ⟨a, ha⟩ := mem_space (q := imageBy (fun i => p i - o) (u : H5)) hp hc ((shift o).trans g') (fun i => ((u : H5) (1, p i - o)).1) (fun i => ⟨h2 i, by
    show (u : H5) (shift o (1, p i)) = _
    rw [shift_vertex]; exact imageBy_spec (fun i => p i - o) (u : H5) i (h2 i).ne'⟩) fun F => h3 F
  exact ⟨_, ha, rfl⟩

/-- **If a `4`-polytope is projectively unique and not a pyramid, then its realization space has the dimension 24.** -/
theorem dimension_24 {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) (hu : PU6.ProjectivelyUnique p) (hnp : ¬ IsPyramid p) : dimH (realizationSpace p) = 24 := by
  refine le_antisymm ?_ (dim_ge hp hnp)
  obtain ⟨i0⟩ := exists_index hp
  have h := dim_le hp (LinearMap.ker (firstAt (1, p i0))) fun q h1 h2 => by
    obtain ⟨g, k, h⟩ := hu ι q h1 (Equiv.refl ι) h2
    have k0 := inv_pos.2 (h i0).1
    refine ⟨g.trans (LinearEquiv.smulOfNeZero ℝ E5 (k i0)⁻¹ k0.ne'), fun i => (k i0)⁻¹ * k i, fun i => ⟨mul_pos k0 (h i).1, ?_⟩, ?_⟩
    · show (k i0)⁻¹ • g (1, p i) = _
      rw [(h i).2, smul_smul]; rfl
    · show ((k i0)⁻¹ • g (1, p i0) - (1, p i0)).1 = 0
      rw [(h i0).2, smul_smul, inv_mul_cancel₀ (h i0).1.ne']; simp
  rw [finrank_ker_firstAt] at h
  exact_mod_cast h

omit [Fintype ι] in
/-- a pyramid has a linear form that is 0 on the base and 1 at the apex -/
theorem apex_form {p : ι → Fin 4 → ℝ} (h : IsPyramid p) : ∃ (i0 : ι) (f : Dual ℝ E5), PT4Fin.IsFacet p {j | j ≠ i0} ∧ f (1, p i0) = 1 ∧ ∀ j, j ≠ i0 → f (1, p j) = 0 := by
  obtain ⟨i0, h⟩ := h
  have h1 := h.1
  obtain ⟨f, -, h3⟩ := (face_iff p _).1 h1
  have h0 : f (1, p i0) ≠ 0 := fun h => by
    have : i0 ∈ {j | j ≠ i0} := by rw [h3]; exact h
    exact this rfl
  refine ⟨i0, (f (1, p i0))⁻¹ • f, h, by simp [h0], fun j hj => ?_⟩
  have : f (1, p j) = 0 := by
    have : j ∈ {j | j ≠ i0} := hj
    rw [h3] at this; exact this
  rw [LinearMap.smul_apply, this, smul_zero]

/-- the map that is the identity on `ker f` and multiplies `x` by `s`, for `f x = 1` -/
def stretchMap (f : Dual ℝ E5) (x : E5) (s : ℝ) : E5 →ₗ[ℝ] E5 where
  toFun y := y + ((s - 1) * f y) • x
  map_add' y y' := by rw [map_add, mul_add, add_smul]; abel
  map_smul' a y := by rw [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]; congr 2; ring

/-- the same map with its inverse, for `s ≠ 0` -/
noncomputable def stretch (f : Dual ℝ E5) (x : E5) (hx : f x = 1) (s : ℝ) (hs : s ≠ 0) : E5 ≃ₗ[ℝ] E5 where
  toFun y := y + ((s - 1) * f y) • x
  map_add' y y' := by rw [map_add, mul_add, add_smul]; abel
  map_smul' a y := by rw [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]; congr 2; ring
  invFun y := y + ((s⁻¹ - 1) * f y) • x
  left_inv y := by
    simp only [map_add, map_smul, hx, smul_eq_mul, mul_one]
    rw [add_assoc, ← add_smul, show (s - 1) * f y + (s⁻¹ - 1) * (f y + (s - 1) * f y) = 0 by field_simp; ring, zero_smul, add_zero]
  right_inv y := by
    simp only [map_add, map_smul, hx, smul_eq_mul, mul_one]
    rw [add_assoc, ← add_smul, show (s⁻¹ - 1) * f y + (s - 1) * (f y + (s⁻¹ - 1) * f y) = 0 by field_simp; ring, zero_smul, add_zero]

/-- **If a `4`-polytope is a projectively unique pyramid, then the dimension is smaller**: it is at most 23. A family of projective maps with one real parameter `s > 0` fixes the apex and all points
of the base. -/
theorem dimension_pyramid {p : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) (hu : PU6.ProjectivelyUnique p) (hpy : IsPyramid p) :
    (realizationSpace p).Nonempty ∧ dimH (realizationSpace p) ≤ 23 ∧ dimH (realizationSpace p) < 24 ∧
    ∃ (i0 : ι) (T : ℝ → (E5 →ₗ[ℝ] E5)), PT4Fin.IsFacet p {j | j ≠ i0} ∧ ∀ s, 0 < s → Function.Bijective (T s) ∧ T s (1, p i0) = s • ((1, p i0) : E5) ∧
      (∀ y ∈ convexHull ℝ (p '' {j | j ≠ i0}), T s (1, y) = (1, y)) ∧ ∀ s', (∃ c : ℝ, T s' = c • T s) → s' = s := by
  classical
  obtain ⟨i0, f, hfac, f1, f0⟩ := apex_form hpy
  obtain ⟨j0, hj0⟩ := exists_vertex hp i0
  have key : dimH (realizationSpace p) ≤ 23 := by
    let W : Submodule ℝ H5 := LinearMap.ker ((firstAt (1, p i0)).prod (firstAt (1, p j0)))
    have hW : finrank ℝ W = 23 := by
      have h := LinearMap.finrank_range_add_finrank_ker ((firstAt (1, p i0)).prod (firstAt (1, p j0)))
      have : LinearMap.range ((firstAt (1, p i0)).prod (firstAt (1, p j0))) = ⊤ := LinearMap.range_eq_top.2 fun ⟨a, b⟩ => by
        refine ⟨LinearMap.toContinuousLinearMap (f.smulRight ((a, 0) : E5) + (LinearMap.fst ℝ ℝ (Fin 4 → ℝ) - f).smulRight ((b, 0) : E5)), ?_⟩
        refine Prod.ext ?_ ?_
        · show (f (1, p i0) • ((a, 0) : E5) + ((1 : ℝ) - f (1, p i0)) • ((b, 0) : E5)).1 = a
          rw [f1]; simp
        · show (f (1, p j0) • ((a, 0) : E5) + ((1 : ℝ) - f (1, p j0)) • ((b, 0) : E5)).1 = b
          rw [f0 j0 hj0]; simp
      rw [this, finrank_top, Module.finrank_prod, Module.finrank_self, finrank_H5] at h
      show finrank ℝ (LinearMap.ker _) = 23
      omega
    have h := dim_le hp W fun q h1 h2 => by
      obtain ⟨g, k, h⟩ := hu ι q h1 (Equiv.refl ι) h2
      have ki := (h i0).1
      have kj := (h j0).1
      have a0 : (k j0)⁻¹ ≠ 0 := inv_ne_zero kj.ne'
      let g1 := ((stretch f (1, p i0) f1 (k j0 / k i0) (div_ne_zero kj.ne' ki.ne')).trans g).trans (LinearEquiv.smulOfNeZero ℝ E5 (k j0)⁻¹ a0)
      have e : ∀ y, g1 y = (k j0)⁻¹ • g (y + ((k j0 / k i0 - 1) * f y) • (1, p i0)) := fun _ => rfl
      have ei : g1 (1, p i0) = (1, q i0) := by
        rw [e, f1, map_add, map_smul, (h i0).2]
        simp only [Equiv.refl_apply]
        rw [smul_smul, ← add_smul, smul_smul, show (k j0)⁻¹ * (k i0 + (k j0 / k i0 - 1) * 1 * k i0) = 1 by field_simp; ring, one_smul]
      have ej : ∀ j, j ≠ i0 → g1 (1, p j) = ((k j0)⁻¹ * k j) • ((1, q j) : E5) := fun j hj => by
        rw [e, f0 j hj, mul_zero, zero_smul, add_zero, (h j).2, smul_smul]; rfl
      refine ⟨g1, fun i => if i = i0 then 1 else (k j0)⁻¹ * k i, fun i => ?_, ?_⟩
      · by_cases hi : i = i0
        · subst hi; simp only [↓reduceIte]; exact ⟨one_pos, by rw [ei, one_smul]⟩
        · simp only [hi, ↓reduceIte]; exact ⟨mul_pos (inv_pos.2 kj) (h i).1, ej i hi⟩
      · refine LinearMap.mem_ker.2 (Prod.ext ?_ ?_)
        · show (g1 (1, p i0) - (1, p i0)).1 = 0
          rw [ei]; simp
        · show (g1 (1, p j0) - (1, p j0)).1 = 0
          rw [ej j0 hj0, inv_mul_cancel₀ kj.ne']; simp
    rw [hW] at h
    exact_mod_cast h
  refine ⟨space_nonempty hp, key, key.trans_lt (by norm_num), ?_⟩
  have T0 : ∀ s, stretchMap f (1, p i0) s (1, p i0) = s • ((1, p i0) : E5) := fun s => by
    show ((1, p i0) : E5) + ((s - 1) * f (1, p i0)) • ((1, p i0) : E5) = _
    rw [f1, mul_one, sub_smul, one_smul, add_sub_cancel]
  have T1 : ∀ s y, f (1, y) = 0 → stretchMap f (1, p i0) s (1, y) = (1, y) := fun s y h => by
    show ((1, y) : E5) + ((s - 1) * f (1, y)) • ((1, p i0) : E5) = _
    rw [h, mul_zero, zero_smul, add_zero]
  refine ⟨i0, stretchMap f (1, p i0), hfac, fun s hs => ⟨(stretch f (1, p i0) f1 s hs.ne').bijective, T0 s, fun y hy => T1 s y ?_, ?_⟩⟩
  · have cv : Convex ℝ {y : Fin 4 → ℝ | f (1, y) = 0} := by
      intro y hy z hz a b _ _ hab
      show f (1, a • y + b • z) = 0
      rw [hom_comb a b hab, map_add, map_smul, map_smul, show f (1, y) = 0 from hy, show f (1, z) = 0 from hz, smul_zero, smul_zero, add_zero]
    exact convexHull_min (by rintro _ ⟨j, hj, rfl⟩; exact f0 j hj) cv hy
  · rintro s' ⟨c, e⟩
    have e1 := LinearMap.congr_fun e (1, p j0)
    rw [LinearMap.smul_apply, T1 _ _ (f0 j0 hj0), T1 _ _ (f0 j0 hj0)] at e1
    have c1 : c = 1 := by have := congrArg Prod.fst e1; simpa using this.symm
    have e2 := LinearMap.congr_fun e (1, p i0)
    rw [c1, one_smul, T0, T0] at e2
    have := congrArg Prod.fst e2
    simpa using this

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.projective_maps_free
#print axioms UniquePolytopes.Text.dimension_24
#print axioms UniquePolytopes.Text.dimension_pyramid
