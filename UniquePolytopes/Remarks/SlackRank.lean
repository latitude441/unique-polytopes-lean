/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements
public import Library.Restrict.Slack

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The 0/1 matrix of a 4-polytope with a toric slack ideal

## Hand proof

Let P be a 4-polytope, and let M be the matrix with the rows F (facets) and the columns i (vertices), with the entry 0 if i is on F and the entry 1 if not.

`columns_different`. Let two columns i and j of M be equal. Then i and j are on the same facets. A vertex is the only common vertex of the facets that contain it: the set {i} is a face, and a face is the intersection of the facets that contain
it. So i = j. This is true in each dimension.

`rank_le_five`. Let the slack ideal I of P be toric. It is the kernel of a map X_(F,i) -> t^(A_(F,i)). Put 1 for all variables t. So each polynomial of I has the value 0 at the point at which all unknowns are 1. The 6 × 6 minors of the symbolic
slack matrix are in I. At this point the symbolic matrix is M. So all 6 × 6 minors of M are 0. If the rank of M were at least 6, then six rows of M would be independent, and then some six columns would give a minor that is not 0. So the rank of M is
at most 5.

## Fidelity statement

Printed (Section 1): "If the slack ideal of a 4-polytope is toric, then the matrix with the entry 0 for each incidence of a facet and a vertex and the entry 1 for all other pairs has rank at most five. So its columns, which are different,
are at most 2^5 = 32 in number, and the polytope has at most 32 vertices." 

Lean: `matrix01 v` is this matrix, with real entries; `Fct v` is the type of the facets and `ι` that of the vertices. `slackIdeal` and `IsToric` are the definitions of the numbered Proposition 12.9. `zero_one_matrix` has the two claims: the rank
is at most five, and different vertices have different columns. The bound 32 is the theorem `ShortProofs.Slack.toric_vertices_le` of the repository. `columns_different` does not need that the ideal is toric.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `zero_one_matrix` : SAME, for the rank and the different columns. The bound 32 is `ShortProofs.Slack.toric_vertices_le`, SAME.
-/

namespace UniquePolytopes.Text

open Module MvPolynomial PL.F2 PL.U3 PT4Fin PT4FlagP
open PU6 (IsPolytope)

variable {ι : Type} [Fintype ι]

open Classical in
/-- The matrix with the entry 0 for each incidence of a facet and a vertex and the entry 1 for all other pairs. -/
noncomputable def matrix01 {d : ℕ} (v : ι → Fin d → ℝ) : Matrix (Fct v) ι ℝ := fun F i => if i ∈ F.1 then 0 else 1

omit [Fintype ι] in
theorem matrix01_eq_zero {d : ℕ} {v : ι → Fin d → ℝ} (F : Fct v) (i : ι) : matrix01 v F i = 0 ↔ i ∈ F.1 := by
  unfold matrix01; split_ifs with h <;> simp [h]

/-- Different vertices have different columns. -/
theorem columns_different {d : ℕ} {v : ι → Fin d → ℝ} (hv : IsPolytope v) : Function.Injective fun i : ι => fun F : Fct v => matrix01 v F i := by
  intro i j h
  by_contra ne
  obtain ⟨Z, h1, h2⟩ := PT4.GConv.fac_sep v {i} ((PT4.GConv.isFace_vf _ _).1 (PT4Fin.face_vertex v hv.2 i)) j (fun q => ne (Set.mem_singleton_iff.1 q).symm)
  have := (PT4Fin.isFacet_iff v hv Z.1).1 Z.2
  let F : Fct v := ⟨Z.1, this⟩
  have e : matrix01 v F i = matrix01 v F j := congrFun h F
  exact h2 ((matrix01_eq_zero F j).1 (e.symm.trans ((matrix01_eq_zero F i).2 (h1 rfl))))

/-- A polynomial in the kernel of a monomial map has the value 0 at the point with all coordinates 1. -/
theorem kernel_at_one {σ : Type} {n : ℕ} (A : σ → Fin n → ℤ) (f : MvPolynomial σ ℂ)
    (hf : (aeval fun j => (AddMonoidAlgebra.single (A j) 1 : AddMonoidAlgebra ℂ (Fin n → ℤ)) : MvPolynomial σ ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ)) f = 0) :
    eval (fun _ => (1 : ℂ)) f = 0 := by
  have h : (aeval (fun _ => (1 : ℂ)) : MvPolynomial σ ℂ →ₐ[ℂ] ℂ) =
      (AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ) 1).comp (aeval fun j => (AddMonoidAlgebra.single (A j) 1 : AddMonoidAlgebra ℂ (Fin n → ℤ))) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, aeval_X, aeval_X, AddMonoidAlgebra.lift_single, one_smul]
    rfl
  have e := AlgHom.congr_fun h f
  rw [AlgHom.comp_apply, hf, map_zero, aeval_eq_eval] at e
  exact e

omit [Fintype ι] in
/-- The 6 × 6 minors of the 0/1 matrix are 0. -/
theorem minors_zero {v : ι → Fin 4 → ℝ} (hT : IsToric (slackIdeal v)) (r : Fin 6 → Fct v) (c : Fin 6 → ι) : ((matrix01 v).submatrix r c).det = 0 := by
  classical
  obtain ⟨n, A, hker⟩ := hT
  have h : ((symSlack v).submatrix r c).det ∈ slackIdeal v :=
    ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨r, c, rfl⟩⟩
  rw [hker] at h
  have hdet := kernel_at_one A _ h
  rw [RingHom.map_det] at hdet
  have he : (eval fun _ : NI v => (1 : ℂ)).mapMatrix ((symSlack v).submatrix r c) = Complex.ofRealHom.mapMatrix ((matrix01 v).submatrix r c) := by
    ext j l
    change eval (fun _ : NI v => (1 : ℂ)) (symSlack v (r j) (c l)) = (matrix01 v (r j) (c l) : ℂ)
    unfold symSlack matrix01
    by_cases hj : c l ∈ (r j).1 <;> simp [hj]
  rw [he, ← RingHom.map_det] at hdet
  exact Complex.ofReal_injective (hdet.trans Complex.ofReal_zero.symm)

/-- Independent vectors have a minor of full size that is not 0. -/
theorem select_minor {K I : Type} [Field K] [Finite I] {k : ℕ} (x : Fin k → I → K) (hx : LinearIndependent K x) :
    ∃ r : Fin k → I, (Matrix.of fun j l => x l (r j)).det ≠ 0 := by
  classical
  let := Fintype.ofFinite I
  let M : Matrix I (Fin k) K := Matrix.of fun i j => x j i
  obtain ⟨κ, b, hb, hs, hl⟩ := exists_linearIndependent' K M.row
  let : Fintype κ := Fintype.ofInjective b hb
  have hcard : Fintype.card κ = k := by
    have hc : M.rank = finrank K (Submodule.span K (Set.range x)) := M.rank_eq_finrank_span_cols
    rw [finrank_span_eq_card hx, Fintype.card_fin, M.rank_eq_finrank_span_row, ← hs, finrank_span_eq_card hl] at hc
    exact hc
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨b ∘ e, fun hd => ?_⟩
  obtain ⟨a, ha, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
  refine ha (funext (Fintype.linearIndependent_iff.1 (hl.comp e e.injective) a ?_))
  funext j
  rw [Finset.sum_apply]
  exact congrFun hz j

/-- The rank of the 0/1 matrix is at most five. -/
theorem rank_le_five {v : ι → Fin 4 → ℝ} (hT : IsToric (slackIdeal v)) : (matrix01 v).rank ≤ 5 := by
  classical
  let := Fintype.ofFinite (Fct v)
  obtain ⟨κ, b, hb, hs, hl⟩ := exists_linearIndependent' ℝ (matrix01 v).row
  let : Fintype κ := Fintype.ofInjective b hb
  rw [(matrix01 v).rank_eq_finrank_span_row, ← hs, finrank_span_eq_card hl]
  by_contra! h
  let e : Fin 6 → κ := (Fintype.equivFin κ).symm ∘ Fin.castLE h
  have hei : Function.Injective e := (Fintype.equivFin κ).symm.injective.comp (Fin.castLE_injective h)
  obtain ⟨c, hc⟩ := select_minor _ (hl.comp e hei)
  apply hc
  rw [← Matrix.det_transpose]
  exact minors_zero hT (b ∘ e) c

/-- **Section 1.** If the slack ideal of a 4-polytope is toric, then the matrix with the entry 0 for each incidence of a facet and a vertex and the entry 1 for all other pairs has rank at most five; its columns are different. -/
theorem zero_one_matrix {v : ι → Fin 4 → ℝ} (hv : IsPolytope v) (hT : IsToric (slackIdeal v)) :
    (matrix01 v).rank ≤ 5 ∧ ∀ i j : ι, i ≠ j → (fun F => matrix01 v F i) ≠ fun F => matrix01 v F j :=
  ⟨rank_le_five hT, fun _ _ ne h => ne (columns_different hv h)⟩

end UniquePolytopes.Text

#print axioms UniquePolytopes.Text.zero_one_matrix
