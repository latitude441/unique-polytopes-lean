/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.FlagCountExact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# First-order flexes

HAND PROOF. Let the facets `F` of a 4-polytope have the forms `alpha_F` on `R^5`, and let `x_i = (1, v_i)`. A first-order flex is a family of vectors `xi_i`, `eta_F` in `R^5` with
`eta_F . x_i + alpha_F . xi_i = 0` for all incident pairs. This is a homogeneous linear system of `f_03` equations in `5 f_0 + 5 f_3` unknowns, so its solutions have dimension at least
`5 (f_0 + f_3) - f_03`. The trivial flexes are those of the linear maps `A` of `R^5` (25 parameters) and of the factors of the vectors and the forms (`f_0 + f_3` parameters):
`xi_i = A x_i + s_i x_i`, `eta_F = - A^T alpha_F + t_F alpha_F`. The scalar matrix with `s_i = -1`, `t_F = 1` gives zero, so their space has dimension at most `24 + f_0 + f_3`. The difference is
`4 (f_0 + f_3) - f_03 - 24`. For `unique_with_flexes` apply this to a polytope of `every_integer` with the value `n + 24`.

PRINTED TEXT.
Proposition 12.10:
(a) For each $4$-polytope the space of flexes modulo trivial flexes has dimension at least $4(f_0+f_3)-f_{03}-24$.
(b) For each integer $m\ge0$ there is a projectively unique $4$-polytope that is not a pyramid and for which this dimension is at least $m$.

STATEMENTS.
* `first_order` : `flexes` and `trivialFlexes` are the two spaces of the paper, for each choice of forms that define the facets (`AreFacetForms`). The first contains the second, and the quotient has at least the printed dimension.
* `unique_with_flexes` : part (b), as printed.
The other definitions are those of `UniquePolytopes.Challenge`.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* `first_order` : STRONGER than part (a): it holds for each finite family of points with facet forms, polytope or not.
* `unique_with_flexes` : SAME, for part (b), for each choice of the facet forms.
-/

namespace UniquePolytopes.Strength

open Module Matrix UniquePolytopes.Challenge

section
variable {ι : Type} (v : ι → Fin 4 → ℝ) (b : Facet v → ℝ) (a : Facet v → Fin 4 → ℝ)

/-- the vector `x_i = (1, p_i)` in `ℝ^5` -/
def xv (i : ι) : Fin 5 → ℝ := Fin.cons 1 (v i)

/-- the coefficients of the form of the facet `F` -/
def av (F : Facet v) : Fin 5 → ℝ := Fin.cons (b F) (a F)

/-- The first-order flexes: families of vectors `X_i` and forms `A_F` with `A_F(x_i) + a_F(X_i) = 0` if `p_i` is on `F`. -/
def flexes : Submodule ℝ ((ι → Fin 5 → ℝ) × (Facet v → Fin 5 → ℝ)) where
  carrier := {p | ∀ F i, i ∈ F.1 → p.2 F ⬝ᵥ xv v i + av v b a F ⬝ᵥ p.1 i = 0}
  zero_mem' := fun F i _ => by simp
  add_mem' := fun {p q} hp hq F i h => by
    have h1 := hp F i h; have h2 := hq F i h
    show (p.2 F + q.2 F) ⬝ᵥ xv v i + av v b a F ⬝ᵥ (p.1 i + q.1 i) = 0
    rw [add_dotProduct, dotProduct_add]; linear_combination h1 + h2
  smul_mem' := fun c p hp F i h => by
    have h1 := hp F i h
    show (c • p.2 F) ⬝ᵥ xv v i + av v b a F ⬝ᵥ (c • p.1 i) = 0
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; linear_combination c * h1

/-- the first-order change of all `x_i, a_F` under a linear map `1 + g` and factors `1 + c_i`, `1 + d_F` -/
def trivialMap : (Matrix (Fin 5) (Fin 5) ℝ × (ι → ℝ) × (Facet v → ℝ)) →ₗ[ℝ] ((ι → Fin 5 → ℝ) × (Facet v → Fin 5 → ℝ)) where
  toFun q := (fun i => q.1 *ᵥ xv v i + q.2.1 i • xv v i, fun F => q.2.2 F • av v b a F - av v b a F ᵥ* q.1)
  map_add' p q := by
    refine Prod.ext (funext fun i => ?_) (funext fun F => ?_)
    · show (p.1 + q.1) *ᵥ xv v i + (p.2.1 i + q.2.1 i) • xv v i = (p.1 *ᵥ xv v i + p.2.1 i • xv v i) + (q.1 *ᵥ xv v i + q.2.1 i • xv v i)
      rw [add_mulVec, add_smul]; abel
    · show (p.2.2 F + q.2.2 F) • av v b a F - av v b a F ᵥ* (p.1 + q.1) = (p.2.2 F • av v b a F - av v b a F ᵥ* p.1) + (q.2.2 F • av v b a F - av v b a F ᵥ* q.1)
      rw [vecMul_add, add_smul]; abel
  map_smul' c q := by
    refine Prod.ext (funext fun i => ?_) (funext fun F => ?_)
    · show (c • q.1) *ᵥ xv v i + (c • q.2.1 i) • xv v i = c • (q.1 *ᵥ xv v i + q.2.1 i • xv v i)
      rw [smul_mulVec, smul_add, smul_assoc]
    · show (c • q.2.2 F) • av v b a F - av v b a F ᵥ* (c • q.1) = c • (q.2.2 F • av v b a F - av v b a F ᵥ* q.1)
      rw [vecMul_smul, smul_sub, smul_assoc]

/-- The trivial first-order flexes. -/
def trivialFlexes : Submodule ℝ ((ι → Fin 5 → ℝ) × (Facet v → Fin 5 → ℝ)) := LinearMap.range (trivialMap v b a)

/-- The trivial flexes are flexes, and modulo them the first-order flexes have at least the dimension `4 (f_0 + f_3) - f_03 - 24`. -/
theorem first_order [Fintype ι] (hf : AreFacetForms v b a) :
    trivialFlexes v b a ≤ flexes v b a ∧
      4 * ((f0 v : ℤ) + f3 v) - f03 v - 24 ≤ finrank ℝ (flexes v b a ⧸ (trivialFlexes v b a).comap (flexes v b a).subtype) := by
  classical
  have : Finite (Facet v) := Subtype.finite
  have : Fintype (Facet v) := Fintype.ofFinite _
  let I := {p : Facet v × ι // p.2 ∈ p.1.1}
  have : Fintype I := Fintype.ofFinite _
  have dot : ∀ F i, av v b a F ⬝ᵥ xv v i = b F + ∑ k, a F k * v i k := fun F i => by
    simp [av, xv, dotProduct, Fin.sum_univ_succ]
  have le : trivialFlexes v b a ≤ flexes v b a := by
    rintro _ ⟨⟨g, c, d⟩, rfl⟩ F i h
    show (d F • av v b a F - av v b a F ᵥ* g) ⬝ᵥ xv v i + av v b a F ⬝ᵥ (g *ᵥ xv v i + c i • xv v i) = 0
    have z : av v b a F ⬝ᵥ xv v i = 0 := by rw [dot]; exact (hf F i).2.2 h
    rw [sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, z, ← dotProduct_mulVec]; simp
  refine ⟨le, ?_⟩
  -- the flexes
  let Φ : ((ι → Fin 5 → ℝ) × (Facet v → Fin 5 → ℝ)) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun p q => p.2 q.1.1 ⬝ᵥ xv v q.1.2 + av v b a q.1.1 ⬝ᵥ p.1 q.1.2
      map_add' := fun p q => funext fun s => by
        show (p.2 s.1.1 + q.2 s.1.1) ⬝ᵥ xv v s.1.2 + av v b a s.1.1 ⬝ᵥ (p.1 s.1.2 + q.1 s.1.2) = _ + _
        rw [add_dotProduct, dotProduct_add]; ring
      map_smul' := fun c p => funext fun s => by
        show (c • p.2 s.1.1) ⬝ᵥ xv v s.1.2 + av v b a s.1.1 ⬝ᵥ (c • p.1 s.1.2) = c * _
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring }
  have kΦ : flexes v b a = LinearMap.ker Φ := by
    ext p
    rw [LinearMap.mem_ker]
    exact ⟨fun h => funext fun s => h _ _ s.2, fun h F i hi => congrFun h ⟨(F, i), hi⟩⟩
  have r1 := LinearMap.finrank_range_add_finrank_ker Φ
  have r2 := Submodule.finrank_le (LinearMap.range Φ)
  have d1 : finrank ℝ ((ι → Fin 5 → ℝ) × (Facet v → Fin 5 → ℝ)) = 5 * f0 v + 5 * f3 v := by
    have e1 : finrank ℝ (ι → Fin 5 → ℝ) = 5 * f0 v := by
      rw [finrank_pi_fintype, Finset.sum_congr rfl fun _ _ => finrank_fin_fun ℝ, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card]; rfl
    have e2 : finrank ℝ (Facet v → Fin 5 → ℝ) = 5 * f3 v := by
      rw [finrank_pi_fintype, Finset.sum_congr rfl fun _ _ => finrank_fin_fun ℝ, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card]; rfl
    rw [finrank_prod, e1, e2]
  have d2 : finrank ℝ (I → ℝ) = f03 v := by
    rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]; rfl
  rw [d1, ← kΦ] at r1
  rw [d2] at r2
  -- the trivial flexes
  have s1 := LinearMap.finrank_range_add_finrank_ker (trivialMap v b a)
  have d3 : finrank ℝ (Matrix (Fin 5) (Fin 5) ℝ × (ι → ℝ) × (Facet v → ℝ)) = 25 + (f0 v + f3 v) := by
    rw [finrank_prod, finrank_prod, finrank_matrix, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card]
    simp [f0, f3, Nat.card_eq_fintype_card]
  have s2 : 1 ≤ finrank ℝ (LinearMap.ker (trivialMap v b a)) := by
    let q : Matrix (Fin 5) (Fin 5) ℝ × (ι → ℝ) × (Facet v → ℝ) := (1, fun _ => -1, fun _ => 1)
    have hq : q ∈ LinearMap.ker (trivialMap v b a) := by
      rw [LinearMap.mem_ker]
      refine Prod.ext (funext fun i => ?_) (funext fun F => ?_)
      · show (1 : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ xv v i + (-1 : ℝ) • xv v i = 0; simp
      · show (1 : ℝ) • av v b a F - av v b a F ᵥ* (1 : Matrix (Fin 5) (Fin 5) ℝ) = 0; simp
    have : Nontrivial (LinearMap.ker (trivialMap v b a)) := ⟨⟨q, hq⟩, 0, fun h => by
      have := congrFun (congrFun (congrArg Prod.fst (congrArg Subtype.val h)) 0) 0
      simp [q] at this⟩
    exact finrank_pos
  rw [d3] at s1
  have s3 : finrank ℝ (LinearMap.range (trivialMap v b a)) = finrank ℝ (trivialFlexes v b a) := rfl
  have q1 := Submodule.finrank_quotient_add_finrank ((trivialFlexes v b a).comap (flexes v b a).subtype)
  have q2 : finrank ℝ ((trivialFlexes v b a).comap (flexes v b a).subtype) = finrank ℝ (trivialFlexes v b a) :=
    (Submodule.comapSubtypeEquivOfLe le).finrank_eq
  rw [q2] at q1
  rw [s3] at s1
  omega
end

/-- **Rigid with many first-order flexes.** For each `n` there is a projectively unique `4`-polytope that is not a pyramid and whose first-order flexes modulo
the trivial ones have dimension at least `n`, for each choice of the facet forms. -/
theorem unique_with_flexes (n : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
    ∀ b a, AreFacetForms v b a → n ≤ finrank ℝ (flexes v b a ⧸ (trivialFlexes v b a).comap (flexes v b a).subtype) := by
  obtain ⟨ι, f, v, h1, h2, h3, h4⟩ := every_integer (n + 24)
  refine ⟨ι, f, v, h1, h2, h3, fun b a hf => ?_⟩
  have := (first_order v b a hf).2
  omega

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.first_order
#print axioms UniquePolytopes.Strength.unique_with_flexes
