/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PaperForms.AcnodeFamily
public import Library.GridForms.EdgeFacets
public import Library.Restriction.Defs
public import Library.AlgebraicReal.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 12.6 and Proposition 12.7, Projectively unique polytopes in every dimension at least four: their number and their fields of realization.

Objects. For natural numbers a, b there are columns 0, ..., 17a+101, rows 0, ..., 14b+101 and a finite set of 6ab + 85a + 70b + 997 caps (the 6ab caps of the a*b blocks and the other caps). The names (NmP) are the names v_t of the columns, u_r of the rows and one name for each cap; their number is 6ab + 102a + 84b + 1201. A finite table says which cells (pairs of a column and a row) are open and which names lie on the facet of an open cell. Each name y has a function F_y, which is a vector in a real space L of dimension 5. The function H on L is the sum of the values at the open cells plus the sum of the values at 7ab further points.
IsModelP a b P: P is a family of points of R^4 with the names as index set, it is a polytope with these vertices, there are a linear bijection Theta: L -> R x R^4 and numbers l_y > 0 with Theta(F_y) = l_y*(1, P_y), and each open cell gives a facet whose vertices are the names of its table.
IsPab a b P: there is a linear bijection Theta: L -> R x R^4 whose first coordinate is H and which carries each F_y to H(F_y)*(1, P_y). This is the polytope P_{a,b} of the paper in one affine chart.

f3_fct. A facet is a proper face that is maximal. By the lemma isFacet_iff on polytopes, a face Z is a facet if and only if the vectors (1, v_i), i in Z, span a space of dimension 4 in R x R^4. So the two sets of facets are equal, and also the two sets of pairs of a facet and a vertex on it. The numbers of elements are then equal.

Invariance. A projective isomorphism carries faces to faces, because a linear form that is 0 on the image pulls back to a linear form that is 0 on the names (proj_face_image, proj_combIso). An isomorphism of the face lattices carries facets to facets (comb_facet, facetEquiv), so it keeps f_3, the number f_03 of incident pairs (comb_f3, comb_f03), and the property to be a pyramid (comb_pyramid). A polytope that is projectively isomorphic to a projectively unique polytope is projectively unique (proj_unique).

model_proj. Let P and P' be two models. Both are carried to the same vectors F_y by linear bijections up to positive factors. So P and P' are projectively isomorphic by the identity of the names (chart_proj). The family of the main library, acn a b, is a model (acn_isModel), so each model is a projective image of it.
prop_acnunique_P. The library polytope is projectively unique and not a pyramid (acnode_family, acn_not_pyramid). By model_proj and the invariance the same holds for each model.
prop_acncount_P. The count of the library polytope (prop_acncount) is a*b - 102a - 84b - 1190 <= 4*(f_0 + f_3) - f_03, with f_0 = 6ab + 102a + 84b + 1201. By invariance and f3_fct it holds for each model, with f_3 and f_03 defined by maximal proper faces. The points P_y are different, because the points of a polytope with these vertices are convexly independent.

IsPab.isModel. The value H(F_y) is positive for each name y: each F_y is >= 0 at all open cells and positive at one of them, and it is >= 0 at the 7ab points (H_pos, H_vec_pos, with the lemma lemma_12_5_P for the values at these points). So Theta(F_y) = l_y*(1, P_y) with l_y = H(F_y) > 0. By chart_proj the family P is the projective image of the library polytope, so it is a polytope (proj_polytope), and each open cell gives a facet with the names of its table, because this is true for the library polytope (facet8) and is invariant.

exists_IsPab. The function 1 has H(1) > 0 (H_one_pos). So the map e -> (H(e); e_1, ..., e_4), with e_1, ..., e_4 the coordinates of e other than the constant one, is injective: if H(e) = 0 and these four coordinates are 0, then e is a multiple of the function 1, and H(e) = 0 gives e = 0. Both spaces have dimension 5, so it is a bijection Theta. Put P_y = (the last four coordinates of Theta(F_y))/H(F_y).

printed_Pab. This joins exists_IsPab, IsPab.isModel, prop_acnunique_P and prop_acncount_P.

=== STATEMENTS
* f3_fct : Let iota be a finite index set and let v be a family of points of R^4 that is a polytope with these vertices. Then the number of the faces Z for which the vectors (1, v_i), i in Z, span a space of dimension 4 is equal to the number of the facets, where a facet is a maximal proper face; and the number of the pairs (Z, i) with Z such a face and i in Z is equal to the number of the pairs (facet, vertex on it) for facets as maximal proper faces.
  Reader verdict: FAITHFUL
* IsPab.isModel : For all natural numbers a, b and each family P of points of R^4 with the names of the polytope P_{a,b}: if IsPab a b P holds (a linear bijection from the space of dimension 5 of the functions to R x R^4 has the first coordinate H and carries each F_y to H(F_y)*(1, P_y)), then IsModelP a b P holds: P is a polytope with these vertices, a linear bijection carries each F_y to a positive multiple of (1, P_y), and each open cell gives a facet whose vertices are the names of its table.
  Reader verdict: FAITHFUL
* printed_Pab : Let a and b be any natural numbers (0 is allowed; the paper takes a, b >= 1). Then there is a family P of points of R^4 with IsPab a b P. For each P with IsPab a b P: P is a polytope with these vertices, it is projectively unique, and it is not a pyramid; the points P_y are different and their number f_0 is 6ab + 102a + 84b + 1201; and ab - 102a - 84b - 1190 <= 4*(f_0 + f_3) - f_03 as integers, where f_3 is the number of the facets (maximal proper faces) and f_03 is the number of the pairs of a facet and a vertex on it.
  Reader verdict: FAITHFUL
-/

/-! # The paper, Proposition 12.6 (prop:acnunique) and Proposition 12.7 (prop:acncount) for the printed polytope P(a,b)

SOURCE: lem:model; the construction of P(a,b) ("Let S consist of the values at the open cells and of the values at the 7ab points of the copies. ..
So Lemma lem:model gives a polytope, and we call it P(a,b)"); prop:acnunique; prop:acncount.

WHAT IS HERE. `IsModel .. (CCab a b) P` (module Library.GridForms.Model) says that P is a polytope as in Lemma lem:model for the columns 0, .., 17a+101, the rows 0, .., 14b+101 and the printed set C of caps.
`model_proj`: every such P is a projective image of the library polytope `acn a b`. `prop_acnunique_P`, `prop_acncount_P`: the two propositions for every such P. `IsPab a b P`: P is made as in the paper, with the chart whose first
coordinate is the sum H of the values at the open cells and at the 7ab points; `IsPab.isModel`, `exists_IsPab`: such a P exists and is a polytope as in Lemma lem:model; `printed_Pab`: all statements together for the printed P(a,b).
No hypothesis beyond the statements, no cited theorem. Uniform in a and b.
-/

open Module PT4.Red PT4.Arith PT4.Acn PT4.PapForm

namespace PL.U3

noncomputable section

/-! ## 1. Projective images have the same faces, facets and numbers -/

section general
variable {ι κ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} {σ : ι ≃ κ}

theorem proj_face_image (h : PU6.IsProjIso v w σ) {Z : Set κ} (hZ : PU6.IsFace w Z) : PU6.IsFace v (σ ⁻¹' Z) := by
  obtain ⟨g, k, hg⟩ := h
  obtain ⟨f, h1, h2⟩ := (PT4Fin.face_iff w Z).1 hZ
  have e : ∀ i, f (g (1, v i)) = k i * f (1, w (σ i)) := fun i => by rw [(hg i).2, map_smul, smul_eq_mul]
  refine (PT4Fin.face_iff v _).2 ⟨f.comp g.toLinearMap, fun i => ?_, ?_⟩
  · show 0 ≤ f (g (1, v i))
    rw [e]; exact mul_nonneg (hg i).1.le (h1 _)
  · ext i
    show σ i ∈ Z ↔ f (g (1, v i)) = 0
    rw [e, mul_eq_zero, or_iff_right (hg i).1.ne', h2]; rfl

/-- A projective isomorphism is an isomorphism of the face lattices.
HAND PROOF. A linear form that is >= 0 at the vectors (1, w j) and 0 exactly on Z gives by composition a form for v, because the linear map sends (1, v i) to a positive multiple of (1, w (σ i)); the inverse map gives the other direction. -/
theorem proj_combIso (h : PU6.IsProjIso v w σ) : PU6.IsCombIso v w σ := fun Z => by
  constructor
  · intro hZ
    have := proj_face_image (PT4.G.proj_symm h) hZ
    rwa [← Equiv.image_eq_preimage_symm] at this
  · intro hZ
    have := proj_face_image h hZ
    rwa [Set.preimage_image_eq _ σ.injective] at this

theorem comb_facet (h : PU6.IsCombIso v w σ) (Z : Set ι) (hZ : PT4Fin.IsFacet v Z) : PT4Fin.IsFacet w (σ '' Z) := by
  obtain ⟨h1, h2, h3⟩ := hZ
  refine ⟨(h Z).1 h1, fun e => h2 ?_, fun Z' hZ' hs => ?_⟩
  · rw [← Set.preimage_image_eq Z σ.injective, e, Set.preimage_univ]
  · have e : σ '' (σ ⁻¹' Z') = Z' := Set.image_preimage_eq _ σ.surjective
    have k := h3 (σ ⁻¹' Z') ((h _).2 (by rw [e]; exact hZ')) (Set.image_subset_iff.1 hs)
    rcases k with k | k
    · exact .inl (by rw [← e, k])
    · exact .inr (by rw [← e, k, Set.image_univ, σ.surjective.range_eq])

/-- the facets of v and of w correspond -/
def facetEquiv (h : PU6.IsCombIso v w σ) : {Z : Set ι // PT4Fin.IsFacet v Z} ≃ {Z : Set κ // PT4Fin.IsFacet w Z} where
  toFun F := ⟨σ '' F.1, comb_facet h _ F.2⟩
  invFun F := ⟨σ.symm '' F.1, comb_facet (PT4.G.comb_symm h) _ F.2⟩
  left_inv F := Subtype.ext (σ.symm_image_image F.1)
  right_inv F := Subtype.ext (σ.image_symm_image F.1)

theorem comb_f3 (h : PU6.IsCombIso v w σ) : Nat.card {Z : Set ι // PT4Fin.IsFacet v Z} = Nat.card {Z : Set κ // PT4Fin.IsFacet w Z} := Nat.card_congr (facetEquiv h)

theorem comb_f03 (h : PU6.IsCombIso v w σ) :
    Nat.card {p : {Z : Set ι // PT4Fin.IsFacet v Z} × ι // p.2 ∈ p.1.1} = Nat.card {p : {Z : Set κ // PT4Fin.IsFacet w Z} × κ // p.2 ∈ p.1.1} :=
  Nat.card_congr (((facetEquiv h).prodCongr σ).subtypeEquiv fun _ => (σ.injective.mem_set_image).symm)

theorem comb_pyramid (h : PU6.IsCombIso v w σ) (hv : PT4FlagP.IsPyramid v) : PT4FlagP.IsPyramid w := by
  obtain ⟨i, hi⟩ := hv
  refine ⟨σ i, ?_⟩
  have := comb_facet h _ hi
  have e : σ '' {j | j ≠ i} = {j | j ≠ σ i} := by
    ext j
    constructor
    · rintro ⟨k, hk, rfl⟩; exact fun q => hk (σ.injective q)
    · intro hj; exact ⟨σ.symm j, fun q => hj (by rw [← q, σ.apply_symm_apply]), σ.apply_symm_apply j⟩
  rwa [e] at this

/-- a projective image of a projectively unique polytope is projectively unique -/
theorem proj_unique (h : PU6.IsProjIso v w σ) (hv : PU6.ProjectivelyUnique v) : PU6.ProjectivelyUnique w := fun κ' _ w' hw' τ hτ => by
  have := PT4.G.proj_trans (PT4.G.proj_symm h) (hv κ' w' hw' (σ.trans τ) (PT4.G.comb_trans (proj_combIso h) hτ))
  convert this using 1
  ext j; simp

end general

/-! ## 2. Every model is a projective image of the library polytope -/

/-- two families of points that are charts of one family of vectors differ by a projective isomorphism with the same names -/
theorem chart_proj {W : Type} {x : W → Fin 5 → ℝ} {p q : W → Fin 4 → ℝ} (Θ Θ' : (Fin 5 → ℝ) ≃ₗ[ℝ] (ℝ × (Fin 4 → ℝ))) (l l' : W → ℝ)
    (h : ∀ y, 0 < l y ∧ Θ (x y) = l y • ((1, p y) : ℝ × (Fin 4 → ℝ))) (h' : ∀ y, 0 < l' y ∧ Θ' (x y) = l' y • ((1, q y) : ℝ × (Fin 4 → ℝ))) :
    PU6.IsProjIso p q (Equiv.refl W) := by
  refine ⟨Θ.symm.trans Θ', fun y => (l y)⁻¹ * l' y, fun y => ⟨mul_pos (inv_pos.2 (h y).1) (h' y).1, ?_⟩⟩
  have e : ((1, p y) : ℝ × (Fin 4 → ℝ)) = (l y)⁻¹ • Θ (x y) := by rw [(h y).2, smul_smul, inv_mul_cancel₀ (h y).1.ne', one_smul]
  rw [e, map_smul, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, (h' y).2, smul_smul]; rfl

/-- the names of the vertices of P(a,b): v_t, u_r and the caps of C -/
abbrev NmP (a b : ℕ) : Type := Nm (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (CCab a b)

/-- P is a polytope as in Lemma lem:model for the columns, the rows and the caps of P(a,b) -/
abbrev IsModelP (a b : ℕ) (P : NmP a b → Fin 4 → ℝ) : Prop := IsModel (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) P

variable {a b : ℕ} {P : NmP a b → Fin 4 → ℝ}

/-- **Every polytope as in Lemma lem:model for the caps of P(a,b) is a projective image of the library polytope acn a b**, with v_t, u_r and the caps going to the vertices of the same names (`ren a b`).
SOURCE. (lem:model (a): "The bijection maps the elements of L to positive multiples of the vectors of the vertices of P")
HAND PROOF. By the theorem `acn_isModel` the library polytope is a model too. So there are linear bijections Θ, Θ' from the functions to R x R^4 with Θ(F_y) = l(y) (1, p_y) and Θ'(F_y) = l'(y) (1, P_y), l, l' > 0. Then Θ' ∘ Θ^-1
is a linear bijection of R x R^4 and maps (1, p_y) to (l'(y)/l(y)) (1, P_y).
FIDELITY. `IsProjIso v w σ`: an invertible linear map of R x R^4 maps each (1, v i) to a positive multiple of (1, w (σ i)); this is a projective map that is admissible for the polytope. Holds for all natural a, b. -/
theorem model_proj (hP : IsModelP a b P) : PU6.IsProjIso (acn a b) P (ren a b) := by
  obtain ⟨-, ⟨Θ', l', h'⟩, -⟩ := hP
  obtain ⟨-, ⟨Θ, l, h⟩, -⟩ := acn_isModel a b
  obtain ⟨g, k, hg⟩ := chart_proj Θ Θ' l l' h h'
  refine ⟨g, fun v => k (ren a b v), fun v => ⟨(hg _).1, ?_⟩⟩
  have := (hg (ren a b v)).2
  rw [Function.comp_apply, Equiv.symm_apply_apply] at this
  exact this

/-- **Proposition 12.6 (prop:acnunique)**, printed form: "The polytopes P(a,b) are projectively unique, and they are not pyramids."
SOURCE..
HAND PROOF. The theorems `acnode_family` and `acn_not_pyramid` say this for the library polytope (their hand proofs are in the module Library.FlagCounterexample.Main and follow the proof of the paper). By `model_proj` P is a projective image of it. A projective
isomorphism is an isomorphism of the face lattices, so a pyramid would go to a pyramid. If τ is an isomorphism of the face lattices from P to a polytope Q, then its composition with the one from acn a b is induced by a projective map, and
so τ is induced by a projective map.
FIDELITY. P is any polytope as in Lemma lem:model for the columns 0, .., 17a+101, the rows 0, .., 14b+101 and the caps C = C_0 ∪ C_1; the printed P(a,b) is one of them (`IsPab.isModel`, `exists_IsPab`). `ProjectivelyUnique`: each isomorphism
of the face lattice onto that of a polytope is induced by a projective map. `IsPyramid`: all vertices except one are the vertices of a facet. a, b are any natural numbers (the paper: a, b >= 1). -/
theorem prop_acnunique_P (hP : IsModelP a b P) : PU6.IsPolytope P ∧ PU6.ProjectivelyUnique P ∧ ¬ PT4FlagP.IsPyramid P :=
  ⟨hP.1, proj_unique (model_proj hP) (acnode_family a b).2, fun h => acn_not_pyramid a b (comb_pyramid (PT4.G.comb_symm (proj_combIso (model_proj hP))) h)⟩

/-- the facets as maximal proper faces and as faces of rank 4 -/
theorem f3_fct {ι : Type} [Finite ι] {v : ι → Fin 4 → ℝ} (hv : PU6.IsPolytope v) :
    Nat.card (PT4Fin.Fct v) = Nat.card {Z : Set ι // PT4Fin.IsFacet v Z} ∧
    Nat.card {p : PT4Fin.Fct v × ι // p.2 ∈ p.1.1} = Nat.card {p : {Z : Set ι // PT4Fin.IsFacet v Z} × ι // p.2 ∈ p.1.1} := by
  have := Fintype.ofFinite ι
  let e : PT4Fin.Fct v ≃ {Z : Set ι // PT4Fin.IsFacet v Z} := Equiv.subtypeEquivRight fun Z => (PT4Fin.isFacet_iff v hv Z).symm
  exact ⟨Nat.card_congr e, Nat.card_congr ((e.prodCongr (Equiv.refl ι)).subtypeEquiv fun _ => Iff.rfl)⟩

/-- **Proposition 12.7 (prop:acncount)**, printed form: "For P(a,b) we have f0 = 6ab + 102a + 84b + 1201 and 4(f0 + f3) - f03 >= ab - 102a - 84b - 1190."
SOURCE..
HAND PROOF. For the library polytope this is `PL.U3.prop_acncount` (the inequality is the theorem `acn_count`; its hand proof is the proof of the paper). By `model_proj` P is a projective image of it, so the bijection `ren` of the vertices
maps facets to facets in both directions. So f0, f3 and f03 are equal for the two polytopes.
FIDELITY. f0 = number of the vertices (the names are the vertices, and different names have different points, last clause of the first line), f3 = number of the facets (vertex sets of maximal proper faces), f03 = number of the pairs of a facet
and a vertex on it. The inequality is in the integers. P is any polytope as in Lemma lem:model for the printed columns, rows and caps. a, b are any natural numbers (the paper: a, b >= 1). -/
theorem prop_acncount_P (hP : IsModelP a b P) :
    (Nat.card (NmP a b) = 6 * a * b + 102 * a + 84 * b + 1201 ∧ Function.Injective P) ∧
    (a * b : ℤ) - 102 * a - 84 * b - 1190 ≤
      4 * ((Nat.card (NmP a b) : ℤ) + Nat.card {Z : Set (NmP a b) // PT4Fin.IsFacet P Z}) - Nat.card {p : {Z : Set (NmP a b) // PT4Fin.IsFacet P Z} × NmP a b // p.2 ∈ p.1.1} := by
  obtain ⟨h1, h2, h3⟩ := prop_acncount a b
  have fin : Finite (Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) := Nat.finite_of_card_ne_zero (by rw [h2]; omega)
  have hc := proj_combIso (model_proj hP)
  have e0 : Nat.card (NmP a b) = Nat.card (Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) := (Nat.card_congr (ren a b)).symm
  refine ⟨⟨by rw [e0, h2], hP.1.2.injective⟩, ?_⟩
  obtain ⟨g1, g2⟩ := f3_fct h1
  rw [g1, g2, comb_f3 hc, comb_f03 hc] at h3
  rw [e0]; exact h3

/-! ## 3. The printed polytope P(a,b): the chart with the open cells and the 7ab points -/

open Classical in
/-- the sum H of the forms in S: the values at the open cells and the values F[e] at the 7ab points e = s_nu of the copies -/
def H (a b : ℕ) (e : Fin 5 → ℝ) : ℝ :=
  (∑ t : ZMod (nn (17 * a + 1) ∅), ∑ r : ZMod (mm (14 * b + 1)), if OpenC (col (17 * a + 1) ∅) row (CCab a b) t.val r.val then fn e (col (17 * a + 1) ∅ t.val) (row r.val) else 0) +
    ∑ i : Fin a, ∑ j : Fin b, ∑ ν : Fin 7, edgeVal (kC i ν) (tt ν) (lC j ν) (fn e)

/-- P is made as in the paper: a linear bijection Θ from the functions to R x R^4 has the first coordinate H, and each element y of L goes to H(y) times (1, P y) -/
def IsPab (a b : ℕ) (P : NmP a b → Fin 4 → ℝ) : Prop :=
  ∃ Θ : (Fin 5 → ℝ) ≃ₗ[ℝ] (ℝ × (Fin 4 → ℝ)), (∀ e, (Θ e).1 = H a b e) ∧
    ∀ y, Θ (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y) =
      H a b (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y) • ((1, P y) : ℝ × (Fin 4 → ℝ))

theorem fn_add (e e' : Fin 5 → ℝ) (x z : ℝ) : fn (e + e') x z = fn e x z + fn e' x z := by simp only [fn, Pi.add_apply]; ring
theorem fn_smul (k : ℝ) (e : Fin 5 → ℝ) (x z : ℝ) : fn (k • e) x z = k * fn e x z := by simp only [fn, Pi.smul_apply, smul_eq_mul]; ring

/-- H is linear -/
def HL (a b : ℕ) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun := H a b
  map_add' e e' := by
    classical
    have h1 : ∀ (p : Prop) [Decidable p] (x y : ℝ), (if p then x + y else 0) = (if p then x else 0) + if p then y else 0 := fun p _ x y => by split_ifs <;> simp
    have h2 : ∀ k τ l : ℝ, edgeVal k τ l (fn (e + e')) = edgeVal k τ l (fn e) + edgeVal k τ l (fn e') := fun k τ l => by simp only [edgeVal, fn_add]; ring
    simp only [H, fn_add, h1, h2, Finset.sum_add_distrib]; ring
  map_smul' k e := by
    classical
    have h1 : ∀ (p : Prop) [Decidable p] (x : ℝ), (if p then k * x else 0) = k * if p then x else 0 := fun p _ x => by split_ifs <;> simp
    have h2 : ∀ q τ l : ℝ, edgeVal q τ l (fn (k • e)) = k * edgeVal q τ l (fn e) := fun q τ l => by simp only [edgeVal, fn_smul]; ring
    simp only [H, fn_smul, h1, h2, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]; ring

theorem H_pos {e : Fin 5 → ℝ} (h1 : ∀ (t : ZMod (nn (17 * a + 1) ∅)) (r : ZMod (mm (14 * b + 1))), OpenC (col (17 * a + 1) ∅) row (CCab a b) t.val r.val → 0 ≤ fn e (col (17 * a + 1) ∅ t.val) (row r.val))
    (h2 : ∀ (i : Fin a) (j : Fin b) (ν : Fin 7), 0 ≤ edgeVal (kC i ν) (tt ν) (lC j ν) (fn e))
    (h3 : ∃ (t : ZMod (nn (17 * a + 1) ∅)) (r : ZMod (mm (14 * b + 1))), OpenC (col (17 * a + 1) ∅) row (CCab a b) t.val r.val ∧ 0 < fn e (col (17 * a + 1) ∅ t.val) (row r.val)) : 0 < H a b e := by
  classical
  obtain ⟨t, r, o, p⟩ := h3
  have q : ∀ (t : ZMod (nn (17 * a + 1) ∅)) (r : ZMod (mm (14 * b + 1))), 0 ≤ if OpenC (col (17 * a + 1) ∅) row (CCab a b) t.val r.val then fn e (col (17 * a + 1) ∅ t.val) (row r.val) else 0 := fun t r => by
    split_ifs with o
    · exact h1 t r o
    · exact le_rfl
  refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun ν _ => h2 i j ν)
  refine Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun r _ => q t r) ⟨t, Finset.mem_univ _, Finset.sum_pos' (fun r _ => q t r) ⟨r, Finset.mem_univ _, ?_⟩⟩
  simp only [o, ite_true]; exact p

theorem open_of_ok {t : ZMod (nn (17 * a + 1) ∅)} {r : ZMod (mm (14 * b + 1))} (o : ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r) : OpenC (col (17 * a + 1) ∅) row (CCab a b) t.val r.val := by
  intro w hw
  rw [← range_cap] at hw
  obtain ⟨c, rfl⟩ := hw
  exact not_lt.2 (o c)

/-- H > 0 on L: all forms in S are >= 0 on L, and each y in L is positive at an open cell -/
theorem H_vec_pos (y : NmP a b) : 0 < H a b (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y) := by
  have M := acn_isModel a b
  refine H_pos (fun t r o => ((M.2.2 t r o).1 y).1) (fun i j ν => (lemma_12_5_P a b M i j ν).1 y) ?_
  obtain ⟨t, r, o, h⟩ := out (gad_sys a b) ((ren a b).symm y)
  have k := form_val (gad_sys a b) o ((ren a b).symm y)
  have e : fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y) (col (17 * a + 1) ∅ t.val) (row r.val) =
      TT (17 * a + 1) (14 * b + 1) ∅ t r (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) ((ren a b).symm y)) := by
    rw [← ren_vec, Equiv.apply_symm_apply, fn_T]; rfl
  exact ⟨t, r, open_of_ok o, by rw [e]; exact lt_of_le_of_ne k.1 fun q => h (k.2.1 q.symm)⟩

/-- H(1) > 0 -/
theorem H_one_pos : 0 < H a b (Pi.single 0 1) := by
  have e : ∀ x z, fn (Pi.single 0 1) x z = 1 := fun x z => by simp [fn]
  obtain ⟨t, r, o, -⟩ := out (gad_sys a b) (.inl 0)
  exact H_pos (fun t r _ => by rw [e]; exact zero_le_one) (fun i j ν => by simp only [edgeVal, e]; linarith) ⟨t, r, open_of_ok o, by rw [e]; exact one_pos⟩

/-- the polytope of the paper is a polytope as in Lemma lem:model.
HAND PROOF. It is a chart of the same functions as acn a b, with positive factors H(y); so it is a projective image of a polytope (`chart_proj`) and is a polytope. The facets of the open cells: theorem `facet8` for any chart. -/
theorem IsPab.isModel (h : IsPab a b P) : IsModelP a b P := by
  obtain ⟨Θ, -, h⟩ := h
  have M := acn_isModel a b
  obtain ⟨M1, ⟨Θ0, l0, h0⟩, -⟩ := M
  have hf : Finite (NmP a b) := Finite.of_equiv _ (ren a b)
  have := Fintype.ofFinite (NmP a b)
  have hl := fun y => H_vec_pos (a := a) (b := b) y
  have hx : ∀ s t, s < t → t < nn (17 * a + 1) ∅ → col (17 * a + 1) ∅ s < col (17 * a + 1) ∅ t := fun s t h h' => col_mono (good0 _) h h'
  have hz : ∀ s t, s < t → t < mm (14 * b + 1) → row s < row t := fun s t h _ => by unfold row; exact_mod_cast h
  refine ⟨PT4.Face.proj_polytope M1 (chart_proj Θ0 Θ l0 _ h0 fun y => ⟨hl y, h y⟩), ⟨Θ, _, fun y => ⟨hl y, h y⟩⟩, fun t r o => facet8 (by simp only [nn]; omega) (by simp only [mm]; omega) hx hz Θ.symm _ _ hl (fun y => ?_) t r o⟩
  rw [← map_smul, LinearEquiv.eq_symm_apply]; exact h y

/-- the polytope of the paper exists.
HAND PROOF. The map e -> (H(e); e1, e2, e3, e4) is linear and injective, because H(1) > 0. Divide the image of y by H(y) > 0. -/
theorem exists_IsPab (a b : ℕ) : ∃ P : NmP a b → Fin 4 → ℝ, IsPab a b P := by
  let ψ : (Fin 5 → ℝ) →ₗ[ℝ] (ℝ × (Fin 4 → ℝ)) := (HL a b).prod (LinearMap.pi fun k : Fin 4 => LinearMap.proj k.succ)
  have inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro e he
    have h1 : HL a b e = 0 := congrArg Prod.fst he
    have h2 : ∀ k : Fin 4, e k.succ = 0 := fun k => congrFun (congrArg Prod.snd he) k
    have h3 : e = e 0 • Pi.single 0 1 := by
      ext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp
      · rw [h2 k]; simp
    have h4 : e 0 = 0 := by
      rw [h3, map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_right (H_one_pos (a := a) (b := b)).ne'
    rw [h3, h4, zero_smul]
  let Θ := LinearEquiv.ofInjectiveOfFinrankEq ψ inj (by simp [Module.finrank_prod])
  let x := vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b)
  refine ⟨fun y => (H a b (x y))⁻¹ • (Θ (x y)).2, Θ, fun e => rfl, fun y => Prod.ext ?_ ?_⟩
  · show H a b (x y) = H a b (x y) * 1
    rw [mul_one]
  · show (Θ (x y)).2 = H a b (x y) • (H a b (x y))⁻¹ • (Θ (x y)).2
    rw [smul_smul, mul_inv_cancel₀ (H_vec_pos y).ne', one_smul]

/-- **P(a,b) of the paper: it exists, and Propositions 12.6 and 12.7 hold for it.**
SOURCE. (construction), (prop:acnunique), (prop:acncount).
HAND PROOF. `exists_IsPab`, `IsPab.isModel`, `prop_acnunique_P`, `prop_acncount_P`.
FIDELITY. `IsPab a b P`: the first coordinate of the linear bijection is H, the sum of the forms in S, where S has the values at the open cells and at the 7ab points; the vertex of y in L is the point with the vector y/H(y) (proof of lem:model). The
linear bijection is not unique in the paper; the second line holds for each choice. -/
theorem printed_Pab (a b : ℕ) : (∃ P, IsPab a b P) ∧ ∀ P, IsPab a b P →
    (PU6.IsPolytope P ∧ PU6.ProjectivelyUnique P ∧ ¬ PT4FlagP.IsPyramid P) ∧
    (Nat.card (NmP a b) = 6 * a * b + 102 * a + 84 * b + 1201 ∧ Function.Injective P) ∧
    (a * b : ℤ) - 102 * a - 84 * b - 1190 ≤
      4 * ((Nat.card (NmP a b) : ℤ) + Nat.card {Z : Set (NmP a b) // PT4Fin.IsFacet P Z}) - Nat.card {p : {Z : Set (NmP a b) // PT4Fin.IsFacet P Z} × NmP a b // p.2 ∈ p.1.1} :=
  ⟨exists_IsPab a b, fun _ h => ⟨prop_acnunique_P h.isModel, prop_acncount_P h.isModel⟩⟩

end

end PL.U3

#print axioms PL.U3.model_proj
#print axioms PL.U3.prop_acnunique_P
#print axioms PL.U3.prop_acncount_P
#print axioms PL.U3.printed_Pab
