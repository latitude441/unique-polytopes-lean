/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.LargeDimension

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The constructions in the remark on earlier bounds in high dimensions

Section 1: products of two simplices, pyramids, vertex sums, their excesses, and the gaps in the progression 83, 95, 107, ... of the
69-dimensional polytopes. The excess of a `d`-polytope with `N` vertices is `N - d - 1`; it is written here as
`number of vertices = d + 1 + excess`. `LargeDimension` has the numbers only; the theorems here name the construction.
-/

namespace UniquePolytopes.RemarkForms

open Module
open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique CombEquiv)
open UniquePolytopes.Text

/-! ## Products of two simplices -/

/-- The vertices of the standard `d`-simplex: `0` and the unit vectors. -/
def simplexVertex (d : ℕ) (o : Option (Fin d)) : Fin d → ℝ := o.elim 0 fun k => Pi.single k 1

/-- The vertices of the Cartesian product of the standard `a`-simplex and the standard `b`-simplex in `ℝ^(a+b)`. -/
def simplexProduct (a b : ℕ) : Option (Fin a) × Option (Fin b) → Fin (a + b) → ℝ :=
  fun p => Fin.append (simplexVertex a p.1) (simplexVertex b p.2)

/-- The linear bijection from the coordinates of `prodVec` to the homogeneous coordinates of `ℝ^(a+b)`. -/
def prodCoord (a b : ℕ) : ((Fin (a + 1) → ℝ) × (Fin b → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin (a + b) → ℝ)) where
  toFun z := (∑ i, z.1 i, Fin.append (fun k => z.1 k.succ) z.2)
  map_add' x y := by
    refine Prod.ext (by simp [Finset.sum_add_distrib]) (funext fun j => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
  map_smul' t x := by
    refine Prod.ext (by simp [Finset.mul_sum]) (funext fun j => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
  invFun y := (Fin.cons (y.1 - ∑ k, y.2 (Fin.castAdd b k)) (fun k => y.2 (Fin.castAdd b k)), fun j => y.2 (Fin.natAdd a j))
  left_inv z := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => by simp)
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [Fin.sum_univ_succ (f := z.1)]
    · simp
  right_inv y := by
    refine Prod.ext ?_ ?_
    · simp [Fin.sum_cons]
    · simp only [Fin.cons_succ]
      exact Fin.append_castAdd_natAdd

/-- **A product of two simplices is projectively unique, and its excess is `a b`.**

PRINTED (Section 1, the remark on earlier bounds): "A simplex has excess 0. The product of two simplices of dimensions a, b ≥ 1 is
projectively unique, and it has dimension a + b and excess ab."

HAND PROOF. The vectors `prodVec a b (i, j) = (e_i, f_j)` form a homogeneous polytope that is projectively unique
(`prodVec_hpoly`, `prodVec_hpu`: a comparison of the forms of the two factors). The linear bijection
`(y, z) ↦ (∑ y_i, (y_1, ..., y_a), z)` carries `(e_i, f_j)` to `(1, v(i, j))`, where `v(i, j)` is the vertex of the product of the two
standard simplices. So the points `v(i, j)` span affinely, each of them is a face, and a face lattice isomorphism to a polytope `w`
gives, form by form, the hypothesis of projective uniqueness for the vectors `(1, w)`. The number of vertices is
`(a+1)(b+1) = (a+b) + 1 + ab`.

FIDELITY. Lean states it for the product of the two standard simplices, for all `a, b ≥ 0` (a simplex is the case `b = 0`); the
product of two other simplices is the image of this one under an affine map, which Lean does not state. `ProjectivelyUnique` is the labelled form used in the folder. No published result is used. -/
theorem product_two_simplices (a b : ℕ) :
    IsPolytope (simplexProduct a b) ∧ ProjectivelyUnique (simplexProduct a b) ∧
      Fintype.card (Option (Fin a) × Option (Fin b)) = (a + b) + 1 + a * b := by
  classical
  let L := prodCoord a b
  let u : Fin (a + 1) × Option (Fin b) → Fin (a + b) → ℝ := fun q => (L (prodVec a b q)).2
  have hL : ∀ q, L (prodVec a b q) = (1, u q) := fun q => by
    refine Prod.ext ?_ rfl
    show ∑ i, (prodVec a b q).1 i = 1
    simp [prodVec]
  have hP := prodVec_hpoly a b
  have key : IsPolytope u ∧ ProjectivelyUnique u := by
    refine ⟨⟨PT4Fin.affine_of_span _ ?_, PT4Fin.convexIndependent_of_faces _ fun q => ?_⟩, ?_⟩
    · have e : (Set.range fun q => ((1, u q) : ℝ × (Fin (a + b) → ℝ))) = L.toLinearMap '' Set.range (prodVec a b) := by
        rw [← Set.range_comp]
        exact congrArg Set.range (funext fun q => (hL q).symm)
      rw [e, Submodule.span_image, prodVec_span, Submodule.map_top, LinearEquiv.range]
    · obtain ⟨H, H0, H1⟩ := hP.vert q
      refine (PT4Fin.face_iff _ _).2 ⟨H ∘ₗ L.symm.toLinearMap, fun r => ?_, Set.ext fun r => ?_⟩
      · rw [← hL r, LinearMap.comp_apply, LinearEquiv.coe_coe, L.symm_apply_apply]
        by_cases h : r = q
        · rw [h, H0]
        · exact (H1 r h).le
      · rw [Set.mem_singleton_iff, Set.mem_ofPred_eq, ← hL r, LinearMap.comp_apply, LinearEquiv.coe_coe, L.symm_apply_apply]
        exact ⟨fun h => h ▸ H0, fun h => by_contra fun ne => (H1 r ne).ne' h⟩
    · intro κ _ w _ σ hσ
      obtain ⟨g, k, hg⟩ := prodVec_hpu a b (ℝ × (Fin (a + b) → ℝ)) (by simp; ring) (fun q => (1, w (σ q))) (by
        intro H hH
        have hf : IsFace u {q | H (prodVec a b q) = 0} := by
          refine (PT4Fin.face_iff _ _).2 ⟨H ∘ₗ L.symm.toLinearMap, fun r => ?_, Set.ext fun r => ?_⟩
          · rw [← hL r, LinearMap.comp_apply, LinearEquiv.coe_coe, L.symm_apply_apply]; exact hH r
          · rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hL r, LinearMap.comp_apply, LinearEquiv.coe_coe, L.symm_apply_apply]
        obtain ⟨f, f1, f2⟩ := (PT4Fin.face_iff _ _).1 ((hσ _).1 hf)
        refine ⟨f, fun q => ⟨f1 (σ q), ?_⟩⟩
        have := Set.ext_iff.1 f2 (σ q)
        rw [σ.injective.mem_set_image] at this
        exact this.symm)
      refine ⟨L.symm.trans g, fun q => (k q)⁻¹, fun q => ⟨inv_pos.2 (hg q).1, ?_⟩⟩
      rw [LinearEquiv.trans_apply, ← hL q, L.symm_apply_apply, (hg q).2, inv_smul_smul₀ (hg q).1.ne']
  let s : Option (Fin a) × Option (Fin b) ≃ Fin (a + 1) × Option (Fin b) := Equiv.prodCongr (finSuccEquiv a).symm (Equiv.refl _)
  have e : u ∘ s = simplexProduct a b := by
    funext p
    obtain ⟨o, o'⟩ := p
    show Fin.append (fun k => (prodVec a b ((finSuccEquiv a).symm o, o')).1 k.succ) (prodVec a b ((finSuccEquiv a).symm o, o')).2 = _
    refine congrArg₂ Fin.append (funext fun k => ?_) rfl
    rcases o with _ | m
    · simp [prodVec, simplexVertex]
    · simp [prodVec, simplexVertex, Pi.single_apply]
  have r := relabel s key
  rw [e] at r
  refine ⟨r.1, r.2, ?_⟩
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
  ring

/-! ## Pyramids -/

/-- **Each pyramid over a projectively unique polytope is one, with the same excess.**

PRINTED (Section 1): "Pyramids and vertex sums of projectively unique polytopes are projectively unique. A pyramid has the same excess as
its base".

HAND PROOF. Lemma 2.1 (a) of the folder (`PL.U1.lem_pyramid_a`) gives that the pyramid is a projectively unique polytope. It has one
dimension more and one vertex more, so the excess does not change.

FIDELITY. For every pyramid `z` over `v` (`IsPyramidOver`); `pyramid_exists` says that there is one. The clause on vertex sums is
`vertex_sum_excess`. No published result is used. -/
theorem pyramid_excess {V : Type} [Fintype V] {d e : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v)
    (hc : Fintype.card V = d + 1 + e) {z : Option V → Fin (d + 1) → ℝ} (h : PL.U1.IsPyramidOver v z) :
    IsPolytope z ∧ ProjectivelyUnique z ∧ Fintype.card (Option V) = (d + 1) + 1 + e := by
  obtain ⟨h1, h2⟩ := PL.U1.lem_pyramid_a hv hu h
  exact ⟨h1, h2, by rw [Fintype.card_option, hc]; ring⟩

/-- Each family of points has a pyramid over it. HAND PROOF: put the points into the hyperplane `x_last = 0` and
take the apex `(0, ..., 0, 1)`. FIDELITY: a helper that states no
printed sentence; the print uses it without words. -/
theorem pyramid_exists {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : ∃ z, PL.U1.IsPyramidOver v z := ⟨_, pyr_over v⟩

/-! ## Vertex sums -/

/-- **Each vertex sum of two projectively unique polytopes is one, and the excesses add** (from McMullen, Theorem 5.2).

PRINTED (Section 1): "Pyramids and vertex sums of projectively unique polytopes are projectively unique. [...] in a vertex sum both the
dimensions and the excesses add."

HAND PROOF. McMullen's theorem gives that the vertex sum is a projectively unique polytope of dimension `d + d'`. It has the vertices of
both except one, so `(d+1+e) + (d'+1+e') - 1 = (d+d') + 1 + (e+e')`.

FIDELITY. The published theorem (McMullen, Discrete Math. 14 (1976), Theorem 5.2) is the named hypothesis `McMullen_Theorem_5_2`,
which asks `d, d' ≥ 1`; the print names no bound. The statement is for every
vertex sum `u` (`IsVertexSum`) at every two vertices; `vertexSum_exists` says that there is one. -/
theorem vertex_sum_excess (M : McMullen_Theorem_5_2) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {d d' e e' : ℕ} (hd : 1 ≤ d)
    (hd' : 1 ≤ d') {v : ι → Fin d → ℝ} {w : κ → Fin d' → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v) (hw : IsPolytope w)
    (hw' : ProjectivelyUnique w) (cv : Fintype.card ι = d + 1 + e) (cw : Fintype.card κ = d' + 1 + e') (a : ι) (b : κ)
    (u : ι ⊕ {j : κ // j ≠ b} → Fin (d + d') → ℝ) (h : IsVertexSum v a w b u) :
    IsPolytope u ∧ ProjectivelyUnique u ∧ Fintype.card (ι ⊕ {j : κ // j ≠ b}) = (d + d') + 1 + (e + e') := by
  obtain ⟨h1, h2⟩ := M ι κ d d' hd hd' v w hv hu hw hw' a b u h
  refine ⟨h1, h2, ?_⟩
  rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq, cv, cw]
  omega

/-! ## The progression and its gaps -/

/-- **The 69-dimensional polytopes of Adiprasito and Ziegler have the excesses 83, 95, 107, ...**

PRINTED (Section 1): "The 69-dimensional polytopes in [AZ, Theorem II] have the excesses 83, 95, 107, ..., an arithmetic progression
with difference 12."

HAND PROOF. `12(n+1) + 60 + 69 = 69 + 1 + (83 + 12(n-1))`; put `j = n - 1`.

FIDELITY. The published theorem (Adiprasito and Ziegler, Invent. Math. 199 (2015), Theorem II) is the named hypothesis
`AdiprasitoZiegler_Theorem_II`. Lean says: for each `j` there is a projectively unique 69-polytope with the excess `83 + 12 j`. -/
theorem excess_69 (AZ : AdiprasitoZiegler_Theorem_II) (j : ℕ) : Occurs 69 (83 + 12 * j) :=
  occurs_of (by omega) (AZ 69 le_rfl (j + 1) (by omega))

/-- **The gaps are filled by vertex sums with small polytopes.** For each `j` and each `r ≤ 11` a vertex sum of a 69-polytope with the
excess `83 + 12 j` and a 7-polytope with the excess `r` is a projectively unique 76-polytope with the excess `83 + 12 j + r`.

PRINTED (the end of Section 7): "So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess ≥ 83 in a dimension at most 69 + 7 = 76". An earlier version of the paper had: "We fill the gaps in
this progression by vertex sums with small polytopes".

HAND PROOF. Take the first polytope from `excess_69`, the second from `small` (products of two simplices and McMullen's Section 6, with
pyramids up to dimension 7), a vertex of each, and their vertex sum. Apply `vertex_sum_excess`.

FIDELITY. This form does not say that the two summands are projectively unique polytopes; `gaps_filled_unique` says it. It has the
hypotheses `AdiprasitoZiegler_Theorem_II`, `McMullen_Theorem_5_2` and `McMullen_Section_6`. -/
theorem gaps_filled (AZ : AdiprasitoZiegler_Theorem_II) (M5 : McMullen_Theorem_5_2) (M6 : McMullen_Section_6) (j r : ℕ) (hr : r ≤ 11) :
    ∃ (v : Fin (69 + 1 + (83 + 12 * j)) → Fin 69 → ℝ) (w : Fin (7 + 1 + r) → Fin 7 → ℝ) (a : Fin (69 + 1 + (83 + 12 * j)))
      (b : Fin (7 + 1 + r)) (u : Fin (69 + 1 + (83 + 12 * j)) ⊕ {i : Fin (7 + 1 + r) // i ≠ b} → Fin (69 + 7) → ℝ),
      IsVertexSum v a w b u ∧ IsPolytope u ∧ ProjectivelyUnique u ∧
        Fintype.card (Fin (69 + 1 + (83 + 12 * j)) ⊕ {i : Fin (7 + 1 + r) // i ≠ b}) = 76 + 1 + (83 + 12 * j + r) := by
  obtain ⟨v, v1, v2⟩ := excess_69 AZ j
  obtain ⟨w, w1, w2⟩ := small M6 (e := r) (by omega)
  let a : Fin (69 + 1 + (83 + 12 * j)) := ⟨0, by omega⟩
  let b : Fin (7 + 1 + r) := ⟨0, by omega⟩
  obtain ⟨u, hu⟩ := vertexSum_exists v a w b
  obtain ⟨h1, h2, h3⟩ := vertex_sum_excess M5 (by norm_num) (by norm_num) v1 v2 w1 w2 (Fintype.card_fin _) (Fintype.card_fin _) a b u hu
  exact ⟨v, w, a, b, u, hu, h1, h2, h3⟩

/-- **The gaps are filled by vertex sums of projectively unique polytopes.** For each `j` and each `r ≤ 11` there are a projectively
unique 69-polytope `v` with the excess `83 + 12 j` and a projectively unique 7-polytope `w` with the excess `r`, and a vertex sum of
the two, which is a projectively unique 76-polytope with the excess `83 + 12 j + r`.

PRINTED (the end of Section 7): "So each excess from 0 to 11 occurs in a dimension at most 7. [...] So a vertex sum of a polytope of the progression with one of these small polytopes gives each excess ≥ 83 in a dimension at most 69 + 7 = 76".

HAND PROOF. Take `v` from `excess_69` and `w` from `small`; both are projectively unique polytopes. Take a vertex of each one and their
vertex sum `u` (`vertexSum_exists`). By `vertex_sum_excess` it is a projectively unique polytope of dimension `69 + 7 = 76`, and the
excesses add.

FIDELITY. The small polytopes have dimension 7 exactly; the print says at most 7, and pyramids give 7. The excess of `v` and of `w` is
read from the number of the names in `Fin (d + 1 + excess)`. Three published theorems are named hypotheses:
`AdiprasitoZiegler_Theorem_II` (Invent. Math. 199 (2015), Theorem II), `McMullen_Theorem_5_2` and `McMullen_Section_6`
(Discrete Math. 14 (1976), Theorem 5.2 and Section 6). -/
theorem gaps_filled_unique (AZ : AdiprasitoZiegler_Theorem_II) (M5 : McMullen_Theorem_5_2) (M6 : McMullen_Section_6) (j r : ℕ) (hr : r ≤ 11) :
    ∃ (v : Fin (69 + 1 + (83 + 12 * j)) → Fin 69 → ℝ) (w : Fin (7 + 1 + r) → Fin 7 → ℝ) (a : Fin (69 + 1 + (83 + 12 * j)))
      (b : Fin (7 + 1 + r)) (u : Fin (69 + 1 + (83 + 12 * j)) ⊕ {i : Fin (7 + 1 + r) // i ≠ b} → Fin (69 + 7) → ℝ),
      IsPolytope v ∧ ProjectivelyUnique v ∧ IsPolytope w ∧ ProjectivelyUnique w ∧
        IsVertexSum v a w b u ∧ IsPolytope u ∧ ProjectivelyUnique u ∧
        Fintype.card (Fin (69 + 1 + (83 + 12 * j)) ⊕ {i : Fin (7 + 1 + r) // i ≠ b}) = 76 + 1 + (83 + 12 * j + r) := by
  obtain ⟨v, v1, v2⟩ := excess_69 AZ j
  obtain ⟨w, w1, w2⟩ := small M6 (e := r) (by omega)
  let a : Fin (69 + 1 + (83 + 12 * j)) := ⟨0, by omega⟩
  let b : Fin (7 + 1 + r) := ⟨0, by omega⟩
  obtain ⟨u, hu⟩ := vertexSum_exists v a w b
  obtain ⟨h1, h2, h3⟩ := vertex_sum_excess M5 (by norm_num) (by norm_num) v1 v2 w1 w2 (Fintype.card_fin _) (Fintype.card_fin _) a b u hu
  exact ⟨v, w, a, b, u, v1, v2, w1, w2, hu, h1, h2, h3⟩

/-- **Each excess `≥ 83` occurs in each dimension `≥ 76`.**

PRINTED (Section 1): "So for d ≥ 76 each excess ≥ 83 occurs".

HAND PROOF. Write `e = 83 + 12 j + r` with `r ≤ 11`. `gaps_filled` gives dimension 76; iterated pyramids keep the excess and give each
larger dimension.

FIDELITY. As printed, from three published theorems as named hypotheses: `AdiprasitoZiegler_Theorem_II` (Invent. Math. 199 (2015),
Theorem II), `McMullen_Theorem_5_2` and `McMullen_Section_6` (Discrete Math. 14 (1976), Theorem 5.2 and Section 6). -/
theorem every_excess (AZ : AdiprasitoZiegler_Theorem_II) (M5 : McMullen_Theorem_5_2) (M6 : McMullen_Section_6) (d e : ℕ)
    (hd : 76 ≤ d) (he : 83 ≤ e) : Occurs d e := by
  obtain ⟨v, w, a, b, u, -, h1, h2, h3⟩ := gaps_filled AZ M5 M6 ((e - 83) / 12) ((e - 83) % 12) (by omega)
  have e1 : 83 + 12 * ((e - 83) / 12) + (e - 83) % 12 = e := by omega
  rw [e1] at h3
  exact (occurs_of_type (d := 76) ⟨h1, h2⟩ h3).up hd

end UniquePolytopes.RemarkForms
