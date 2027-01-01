/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.PolytopeOfZero
public import Library.LocalStructure.Helpers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let U = R[t]/(t^m). Let T be the U-realization of the class t with its facet forms β, N = (β_F(T_i)) its slack matrix and S the residue of N, a real slack matrix of v.
(1) `factor`, `real_of_slack`: a matrix M over a test ring with the residue S, with zeros at the incidences and with all (d+2)-minors 0 is the slack matrix of an A-realization: choose d+1 rows and d+1 columns in which
S has a nonzero minor; this block B of M is invertible, and the minors that contain it say M = (columns) B^(-1) (rows).
(2) `facet_uniqueA`, `scale_of_eqv`: if this realization is equivalent to T' with the forms β', then M = (r_F c_i β'_F(T'_i)): the form of a facet is unique up to a factor, because the vertex vectors of the facet
and one more vertex vector have residues that span.
(3) `cocyc`, `const_of_factors`: write N = S (1 + μ t) modulo t^2 at the nonincident pairs. If μ(F,i) = a(F) + b(i), then after the factors 1 - a(F) t, 1 - b(i) t the slack matrix is constant, so the realization modulo
t^2 is equivalent to the constant one, which has the class 0; so t = 0 modulo t^2, which is false. Hence (linear algebra over Q) there are exponent vectors z, z' of natural numbers with the same sum in each row and in
each column and with sum (z - z') μ not 0.
(4) `bin`, `bin_scale`, `bin_eps`, `pow_X`: the binomial W = S^(z') X^z - S^z X^(z') is multiplied by a factor if the rows and columns are multiplied by factors, and W(N) = c t + (terms of order >= 2), c not 0. So
W(N)^m = 0, and (g(N) W(N))^(m-1) is not 0 for each polynomial g with g(S) not 0.
(5) Let J be the ideal of the (d+2)-minors in R[X], n the ideal of the polynomials that vanish at S, A = R[X]/(J + n^(k+1)). A is a test ring. By (1) the classes of the unknowns are the slack matrix of an A-realization; let
y be its class and φ: U -> A, t -> y. By compatibility and (2) this matrix is (r_F c_i φ(N(F,i))), so W^m is 0 in A by (4). So W^m is in J + n^(k+1) for all k.
(6) `krull`: by the intersection theorem of Krull for the module R[X]/J there is r in n with (1 - r) W^m in J. Put h = (1 - r) W. Then h^m is in J.
(7) Let K be a field that contains R. If a monomial times h^(m-1) is in the ideal of the minors over K, its value at N in K[t]/(t^m) is 0. The value of the monomial is a unit, so h(N)^(m-1) = 0, against (4).
The input is `power_family` of `Library/LocalSystems/PolytopeOfZero.lean`: the polytope is the polytope P(C) of the printed corollary for y^m = 0, realized over ℚ. No cited theorem is a hypothesis.

=== STATEMENTS
`slack_nilpotent`: for all integers m >= 2 and N >= 0 there are a projectively unique 4-polytope with rational vertices and more than N vertices, and a real polynomial h in the unknowns of its symbolic slack
matrix, such that over the real numbers and over each field that contains them h^m is in the slack ideal and h^(m-1) is not.
`slack_not_radical`: for each N there is a projectively unique 4-polytope with rational vertices and more than N vertices whose complex slack ideal and whose real slack ideal are not radical.
`slack_of_param`: the same conclusion for each polytope, of any dimension d, whose classes of realizations over test rings A are the y in A with y^m = 0 (`Param`), compatible with homomorphisms.
FIDELITY.
- Facets are the maximal proper faces, given by their sets of vertices; vertices are given by a list v without repetition (`PU6.IsPolytope`); projectively unique is `PU6.ProjectivelyUnique` (every matching of the names).
- `slackIdeal K v` is {h | some monomial times h is in the ideal of the 6-minors} (d = 4: `Fin (d + 2)`); minors with repeated rows or columns are allowed and are 0, and the order of rows and columns changes only signs. So it
  is the ideal of the printed definition. The rows are the facets, as in paper 2; the transposed matrix gives the same ideal.
- "Infinitely many types" of the printed text is "for each N more than N vertices" here.
- The polynomial h does not depend on K. The printed text says it for the complex numbers only.
The definition of the slack ideal is that of J. Gouveia, A. Macchia, R. R. Thomas, A. Wiebe, J. Pure Appl. Algebra 224 (2020), 106229, Section 2.
-/

/-! # Slack ideals that are not radical -/

open scoped Matrix
open Module MvPolynomial PT4.LocSch PT4Fin
namespace PT4.Slk

/-! ## 1. Definitions -/

/-- the facets of the polytope with the vertex list `v`, as sets of vertices -/
abbrev Fct {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {Z : Set V // PT4Fin.IsFacet v Z}

/-- the pairs of a facet and a vertex that is not on it -/
abbrev Pr {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {p : Fct v × V // p.2 ∉ p.1.1}

open Classical in

/-- the symbolic slack matrix: an unknown for each facet and each vertex not on it, and 0 at the incidences -/
noncomputable def slackMatrix (K : Type*) [CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Matrix (Fct v) V (MvPolynomial (Pr v) K) :=
  fun F i => if h : i ∈ F.1 then 0 else X ⟨(F, i), h⟩

/-- the ideal of the (d+2)-minors of the symbolic slack matrix -/
noncomputable def minorIdeal (K : Type*) [CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Ideal (MvPolynomial (Pr v) K) :=
  Ideal.span {g | ∃ (r : Fin (d + 2) → Fct v) (c : Fin (d + 2) → V), g = ((slackMatrix K v).submatrix r c).det}

/-- THE SLACK IDEAL: the polynomials h for which the product of h and some monomial is in the ideal of the (d+2)-minors -/
noncomputable def slackIdeal (K : Type*) [CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Ideal (MvPolynomial (Pr v) K) where
  carrier := {h | ∃ s : Pr v →₀ ℕ, monomial s (1 : K) * h ∈ minorIdeal K v}
  zero_mem' := ⟨0, by rw [mul_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s + t, ?_⟩
    have e : monomial (s + t) (1 : K) = monomial s 1 * monomial t 1 := by rw [monomial_mul_monomial, one_mul]
    rw [e, mul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm (monomial s 1), mul_assoc]; exact Ideal.mul_mem_left _ _ hs
    · rw [mul_assoc]; exact Ideal.mul_mem_left _ _ ht
  smul_mem' := by
    rintro c a ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hs

theorem slack_inc {K : Type*} [CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (F : Fct v) (i : V) (h : i ∈ F.1) : slackMatrix K v F i = 0 := by
  classical
  simp [slackMatrix, h]

theorem slack_X {K : Type*} [CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (e : Pr v) : slackMatrix K v e.1.1 e.1.2 = X e := by
  classical
  simp [slackMatrix, e.2]

/-! ## 2. Linear algebra over a test ring -/

/-- a determinant of size n+1 of products of vectors of length n is 0 -/
theorem det_dot {R : Type*} [CommRing R] {n : ℕ} (a x : Fin (n + 1) → Fin n → R) : (Matrix.of fun p q => a p ⬝ᵥ x q).det = 0 := by
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun p => (Fin.cons 0 (a p) : Fin (n + 1) → R)
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun k q => (Fin.cons 0 (x q) : Fin (n + 1) → R) k
  have e : (Matrix.of fun p q => a p ⬝ᵥ x q) = P * Q := by
    ext p q
    simp [P, Q, Matrix.mul_apply, Fin.sum_univ_succ, dotProduct]
  rw [e, Matrix.det_mul, Matrix.det_eq_zero_of_column_eq_zero (A := P) 0 (fun p => by simp [P]), zero_mul]

/-- from a spanning family one can choose a basis -/
theorem pick {ι : Type} {n : ℕ} (a : ι → Fin n → ℝ) (h : Submodule.span ℝ (Set.range a) = ⊤) : ∃ f : Fin n → ι, LinearIndependent ℝ fun k => a (f k) := by
  obtain ⟨κ, g, -, h2, h3⟩ := exists_linearIndependent' ℝ a
  rw [h] at h2
  let b : Basis κ ℝ (Fin n → ℝ) := Basis.mk h3 (by rw [h2])
  have : Finite κ := Module.Finite.finite_basis b
  have := Fintype.ofFinite κ
  have c : Fintype.card κ = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card]
  let e := Fintype.equivOfCardEq c
  exact ⟨fun k => g (e.symm k), h3.comp e.symm e.symm.injective⟩

/-- vectors that no form other than 0 kills span -/
theorem span_of_kill {ι : Type} {n : ℕ} (a : ι → Fin n → ℝ) (h : ∀ l : Fin n → ℝ, (∀ i, l ⬝ᵥ a i = 0) → l = 0) : Submodule.span ℝ (Set.range a) = ⊤ := by
  by_contra hn
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Submodule.span ℝ (Set.range a) := by
    by_contra hc; push Not at hc; exact hn (Submodule.eq_top_iff'.2 hc)
  obtain ⟨χ, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hx
  have hd : ∀ y, χ y = (fun j => χ (Pi.single j 1)) ⬝ᵥ y := fun y => by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (Pi.single j (y j) : Fin n → ℝ) = y j • Pi.single j 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have h0 := h (fun j => χ (Pi.single j 1)) fun i => by rw [← hd]; exact h2 (Submodule.subset_span ⟨i, rfl⟩)
  apply h1; rw [hd, h0, zero_dotProduct]

section

variable {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A)
/-- a form over A that is 0 at vectors whose residues span is 0 -/
theorem killA0 {ι : Type} {n : ℕ} (x : ι → Fin n → A) (h : ∀ l : Fin n → ℝ, (∀ i, l ⬝ᵥ L.pv (x i) = 0) → l = 0) (γ : Fin n → A) (hγ : ∀ i, γ ⬝ᵥ x i = 0) : γ = 0 := by
  obtain ⟨f, hf⟩ := pick (fun i => L.pv (x i)) (span_of_kill _ h)
  funext j
  obtain ⟨c, hc⟩ := genA L (fun k => x (f k)) hf (Pi.single j 1)
  have : γ ⬝ᵥ (Pi.single j 1 : Fin n → A) = 0 := by
    rw [hc, dotProduct_sum]; exact Finset.sum_eq_zero fun k _ => by rw [dotProduct_smul, hγ, smul_zero]
  simpa using this

/-- FACTORIZATION. A matrix over a test ring with all (n+1)-minors 0, whose residue is the matrix of the values of spanning forms at spanning vectors of length n, is the matrix of the values of
forms over A at vectors over A with these residues -/
theorem factor {Φ V : Type} {n : ℕ} (a : Φ → Fin n → ℝ) (x : V → Fin n → ℝ) (ha : Submodule.span ℝ (Set.range a) = ⊤) (hx : Submodule.span ℝ (Set.range x) = ⊤)
    (M : Matrix Φ V A) (hM : ∀ F i, L.π (M F i) = a F ⬝ᵥ x i) (h6 : ∀ (f : Fin (n + 1) → Φ) (g : Fin (n + 1) → V), (M.submatrix f g).det = 0) :
    ∃ (α : Φ → Fin n → A) (Y : V → Fin n → A), (∀ F i, M F i = α F ⬝ᵥ Y i) ∧ (∀ F, L.pv (α F) = a F) ∧ ∀ i, L.pv (Y i) = x i := by
  obtain ⟨f, hf⟩ := pick a ha
  obtain ⟨g, hg⟩ := pick x hx
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k => a (f k)
  let Q : Matrix (Fin n) (Fin n) ℝ := (Matrix.of fun k => x (g k))ᵀ
  have uP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hf)
  have uQ : IsUnit Q.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hg)
  let B : Matrix (Fin n) (Fin n) A := M.submatrix f g
  have eB : B.map L.π = P * Q := by
    ext k l; simp only [B, P, Q, Matrix.map_apply, Matrix.submatrix_apply, hM, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]; rfl
  have uB : IsUnit B.det := det_unit L B (by rw [eB, Matrix.det_mul]; exact mul_ne_zero uP.ne_zero uQ.ne_zero)
  -- the bordered determinant
  have key : ∀ F i, M F i = (fun l => M F (g l)) ⬝ᵥ (B⁻¹ *ᵥ fun k => M (f k) i) := by
    intro F i
    let _ := B.invertibleOfIsUnitDet uB
    let e : Fin (n + 1) ≃ Fin n ⊕ Fin 1 := finSumFinEquiv.symm
    have h := h6 (Sum.elim f (fun _ => F) ∘ e) (Sum.elim g (fun _ => i) ∘ e)
    have e1 : M.submatrix (Sum.elim f (fun _ : Fin 1 => F) ∘ e) (Sum.elim g (fun _ : Fin 1 => i) ∘ e) =
        (Matrix.fromBlocks B (Matrix.of fun k (_ : Fin 1) => M (f k) i) (Matrix.of fun (_ : Fin 1) l => M F (g l)) (Matrix.of fun (_ _ : Fin 1) => M F i)).submatrix e e := by
      ext p q
      simp only [Matrix.submatrix_apply, Function.comp_apply]
      rcases e p with k | k <;> rcases e q with l | l <;> simp [B]
    rw [e1, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁, Matrix.det_fin_one] at h
    have h2 := (uB.mul_right_eq_zero).1 h
    rw [Matrix.sub_apply, sub_eq_zero, Matrix.of_apply] at h2
    rw [h2, Matrix.invOf_eq_nonsing_inv, Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  let Qa : Matrix (Fin n) (Fin n) A := Q.map (algebraMap ℝ A)
  let Qi : Matrix (Fin n) (Fin n) A := Q⁻¹.map (algebraMap ℝ A)
  have qq : Qi * Qa = 1 := by
    show Q⁻¹.map (algebraMap ℝ A) * Q.map (algebraMap ℝ A) = 1
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ uQ, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨fun F => (fun l => M F (g l)) ᵥ* Qi, fun i => Qa *ᵥ (B⁻¹ *ᵥ fun k => M (f k) i), fun F i => ?_, fun F => ?_, fun i => ?_⟩
  · rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, qq, Matrix.one_mulVec]; exact key F i
  · have e1 : L.pv ((fun l => M F (g l)) ᵥ* Qi) = (a F ᵥ* Q) ᵥ* Q⁻¹ := by
      funext j
      simp only [Loc.pv, Matrix.vecMul, dotProduct, map_sum, map_mul, hM, Qi, Matrix.map_apply, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      rfl
    rw [e1, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ uQ, Matrix.vecMul_one]
  · set w := B⁻¹ *ᵥ fun k => M (f k) i
    have e1 : B *ᵥ w = fun k => M (f k) i := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ uB, Matrix.one_mulVec]
    have e2 : P *ᵥ (Q *ᵥ L.pv w) = P *ᵥ x i := by
      rw [Matrix.mulVec_mulVec, ← eB, ← pv_mulVecA, e1]
      funext k; exact hM _ _
    have e3 : Q *ᵥ L.pv w = x i := by
      have := congrArg (fun z => P⁻¹ *ᵥ z) e2
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_left _ _ uP, Matrix.nonsing_inv_mul _ uP, Matrix.one_mulVec] using this
    rw [pv_mulVecA, ← e3]; congr 1
    ext p q; simp [Qa]

end

/-! ## 3. The forms of the facets -/

/-- the form with the coefficient vector l on ℝ × ℝ^d -/
noncomputable def toF {d : ℕ} (l : Fin (d + 1) → ℝ) : Dual ℝ (Eh d) := PT4.Nil.frm (l 0) (Fin.tail l)

theorem toF_apply {d : ℕ} (l : Fin (d + 1) → ℝ) (x : ℝ) (y : Fin d → ℝ) : toF l (x, y) = l ⬝ᵥ (Fin.cons x y : Fin (d + 1) → ℝ) := by
  rw [toF, PT4.Nil.frm_apply, dotProduct, Fin.sum_univ_succ]; rfl

theorem toF_hom {d : ℕ} (l : Fin (d + 1) → ℝ) (y : Fin d → ℝ) : toF l (1, y) = l ⬝ᵥ hz y := toF_apply l 1 y

theorem toF_smul {d : ℕ} {l l' : Fin (d + 1) → ℝ} {c : ℝ} (h : toF l' = c • toF l) : l' = c • l := by
  funext j
  have e := LinearMap.congr_fun h ((Pi.single j 1 : Fin (d + 1) → ℝ) 0, Fin.tail (Pi.single j 1 : Fin (d + 1) → ℝ))
  rw [LinearMap.smul_apply, toF_apply, toF_apply, Fin.cons_self_tail] at e
  simpa using e

section real

variable {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ}
omit [Fintype V] in
/-- the vertex vectors span: no form other than 0 kills them -/
theorem vert_kill (hv : PU6.IsPolytope v) (l : Fin (d + 1) → ℝ) (h : ∀ i, l ⬝ᵥ hz (v i) = 0) : l = 0 := by
  have hs := span_of_affine v hv.1
  have : toF l = 0 := LinearMap.ext_on_range hs fun i => by rw [toF_hom, h i]; rfl
  have := toF_smul (l := 0) (l' := l) (c := 0) (by rw [this, zero_smul])
  rw [this, zero_smul]

/-- the facet forms span: no vector other than 0 is killed by them -/
theorem facet_kill (hv : PU6.IsPolytope v) (a : Fct v → Fin (d + 1) → ℝ) (h0 : ∀ F i, 0 ≤ a F ⬝ᵥ hz (v i)) (h1 : ∀ F i, a F ⬝ᵥ hz (v i) = 0 ↔ i ∈ F.1)
    (l : Fin (d + 1) → ℝ) (h : ∀ F, l ⬝ᵥ a F = 0) : l = 0 := by
  have key := (PT4.Fd.faces_of_facets (v := v) hv (E := Eh d) (by rw [finrank_Eh]) (x := hom v) (fun F => toF (a F))
    (fun F i hi => by rw [toF_hom]; exact (h1 F i).2 hi)
    (fun F i hi => by rw [toF_hom]; exact lt_of_le_of_ne (h0 F i) fun e => hi ((h1 F i).1 e.symm)) (span_of_affine v hv.1)).2.2
  let y : Eh d := (l 0, Fin.tail l)
  have hy : ∀ F, toF (a F) y = 0 := fun F => by rw [toF_apply, Fin.cons_self_tail, dotProduct_comm]; exact h F
  have k1 : ∀ f : Dual ℝ (Eh d), (∀ i, 0 ≤ f (hom v i)) → f y = 0 := fun f hf => by
    obtain ⟨c, -, e⟩ := key f hf
    rw [e, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun F _ => (congrArg (fun t => c F • t) (hy F)).trans (smul_zero _)
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => -(toF l (hom v i))).bddAbove
  have k2 := k1 (LinearMap.fst ℝ ℝ (Fin d → ℝ)) fun i => zero_le_one
  have k3 := k1 (toF l + C • LinearMap.fst ℝ ℝ (Fin d → ℝ)) fun i => by
    have := hC ⟨i, rfl⟩
    have e : (LinearMap.fst ℝ ℝ (Fin d → ℝ)) (hom v i) = 1 := rfl
    rw [LinearMap.add_apply, LinearMap.smul_apply, e, smul_eq_mul, mul_one]
    simp only at this; linarith
  rw [LinearMap.add_apply, LinearMap.smul_apply, k2, smul_zero, add_zero, toF_apply, Fin.cons_self_tail] at k3
  exact dotProduct_self_eq_zero.1 k3

/-- the form of a facet is unique up to a factor -/
theorem facet_unique (hv : PU6.IsPolytope v) {Z : Set V} (hZ : PT4Fin.IsFacet v Z) (a l : Fin (d + 1) → ℝ) (h1 : ∀ i, a ⬝ᵥ hz (v i) = 0 ↔ i ∈ Z)
    (h : ∀ i ∈ Z, l ⬝ᵥ hz (v i) = 0) : ∃ c : ℝ, l = c • a := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ Z := by
    by_contra hc; push Not at hc; exact hZ.2.1 (Set.eq_univ_of_forall hc)
  obtain ⟨c, hc⟩ := form_unique _ ((isFacet_iff v hv Z).1 hZ).2 (toF a) (toF l) (by
      intro e
      apply hj; rw [← h1, ← toF_hom, e]; rfl)
    (zero_on_span v Z _ fun i hi => by rw [toF_hom]; exact (h1 i).2 hi) (zero_on_span v Z _ fun i hi => by rw [toF_hom]; exact h i hi)
  exact ⟨c, toF_smul hc⟩

end real

section

variable {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ}
/-- over a test ring the form of a facet is unique up to a factor -/
theorem facet_uniqueA (hv : PU6.IsPolytope v) {Z : Set V} (hZ : PT4Fin.IsFacet v Z) (T : V → Fin (d + 1) → A) (hT : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ L.pv (T i) = ρ • hz (v i))
    (β γ : Fin (d + 1) → A) (b1 : ∀ i, L.pv β ⬝ᵥ hz (v i) = 0 ↔ i ∈ Z) (b2 : ∀ i ∈ Z, β ⬝ᵥ T i = 0) (c2 : ∀ i ∈ Z, γ ⬝ᵥ T i = 0) : ∃ r : A, γ = r • β := by
  choose ρ hρ hT using hT
  obtain ⟨j, hj⟩ : ∃ j, j ∉ Z := by
    by_contra hc; push Not at hc; exact hZ.2.1 (Set.eq_univ_of_forall hc)
  have uj : IsUnit (β ⬝ᵥ T j) := L.unit (by
    rw [pv_dot, hT, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (hρ j).ne' fun e => hj ((b1 j).1 e))
  refine ⟨(γ ⬝ᵥ T j) * Ring.inverse (β ⬝ᵥ T j), ?_⟩
  rw [← sub_eq_zero]
  refine killA0 L (fun i : {i // i ∈ Z ∨ i = j} => T i.1) (fun l hl => ?_) _ fun i => ?_
  · have hl' : ∀ i, (i ∈ Z ∨ i = j) → l ⬝ᵥ hz (v i) = 0 := fun i hi => by
      have := hl ⟨i, hi⟩
      rw [hT, dotProduct_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (hρ i).ne'
    obtain ⟨c, rfl⟩ := facet_unique hv hZ (L.pv β) l b1 fun i hi => hl' i (Or.inl hi)
    have := hl' j (Or.inr rfl)
    rw [smul_dotProduct, smul_eq_mul] at this
    rw [(mul_eq_zero.1 this).resolve_right fun e => hj ((b1 j).1 e), zero_smul]
  · rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rcases i.2 with hi | hi
    · rw [c2 _ hi, b2 _ hi, mul_zero, sub_zero]
    · rw [hi, mul_assoc, Ring.inverse_mul_cancel _ uj, mul_one, sub_self]

/-- STEP 1. A matrix over a test ring with zeros at the incidences, all (d+2)-minors 0 and the residue (a_F · x_i), is the matrix of values of an A-realization
Printed words: "Let M be a matrix over A with the residue σ. Let M_{F,i} = 0 for p_i ∈ F, and let all 6×6 minors of M be 0. Then M is a slack matrix of an A-realization of P."
HAND PROOF. See the heading, (1).
FIDELITY. Here d is any dimension and the minors have the size d + 2. The residue is (a_F(ρ_i x_i)) with ρ_i > 0; the factors d_F > 0 of the printed σ are in the forms a_F, which are any supporting forms. -/
theorem real_of_slack (hv : PU6.IsPolytope v) (a : Fct v → Fin (d + 1) → ℝ) (h0 : ∀ F i, 0 ≤ a F ⬝ᵥ hz (v i)) (h1 : ∀ F i, a F ⬝ᵥ hz (v i) = 0 ↔ i ∈ F.1)
    (ρ : V → ℝ) (hρ : ∀ i, 0 < ρ i) (M : Matrix (Fct v) V A) (hM : ∀ F i, L.π (M F i) = a F ⬝ᵥ (ρ i • hz (v i))) (hz' : ∀ F i, i ∈ F.1 → M F i = 0)
    (h6 : ∀ (f : Fin (d + 2) → Fct v) (g : Fin (d + 2) → V), (M.submatrix f g).det = 0) :
    ∃ (α : Fct v → Fin (d + 1) → A) (Y : V → Fin (d + 1) → A), (∀ F i, M F i = α F ⬝ᵥ Y i) ∧ AReal L v Y := by
  obtain ⟨α, Y, e1, e2, e3⟩ := factor L a (fun i => ρ i • hz (v i)) (span_of_kill _ (facet_kill hv a h0 h1)) (span_of_kill _ fun l hl => vert_kill hv l fun i => by
    have := hl i
    rw [dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (hρ i).ne') M hM h6
  refine ⟨α, Y, e1, fun i => ⟨ρ i, hρ i, e3 i⟩, fun Z hZ => ⟨α ⟨Z, hZ⟩, fun i => ?_, fun i => ?_, fun i hi => ?_⟩⟩
  · rw [e2]; exact h0 _ i
  · rw [e2]; exact h1 ⟨Z, hZ⟩ i
  · rw [← e1]; exact hz' _ i hi

/-- STEP 2. If this realization is equivalent to T, with the forms β, then the matrix is (r_F c_i β_F(T_i))
Printed words: "Let M and M' be slack matrices of two equivalent A-realizations of P. Then there are r_F, s_i ∈ A with M_{F,i} = r_F s_i M'_{F,i} for all F and i."
HAND PROOF. See the heading, (2).
FIDELITY. M' is the matrix (β_F(T_i)) and M is the matrix (α_F(Y_i)). The hypotheses on the forms are weaker than the printed ones: for β only the zeros of the residue are given, and for M only its zeros at the incidences. -/
theorem scale_of_eqv (hv : PU6.IsPolytope v) (T : V → Fin (d + 1) → A) (hT : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ L.pv (T i) = ρ • hz (v i)) (β : Fct v → Fin (d + 1) → A)
    (b1 : ∀ F i, L.pv (β F) ⬝ᵥ hz (v i) = 0 ↔ i ∈ F.1) (b2 : ∀ F, ∀ i ∈ F.1, β F ⬝ᵥ T i = 0) (M : Matrix (Fct v) V A) (hz' : ∀ F i, i ∈ F.1 → M F i = 0)
    (α : Fct v → Fin (d + 1) → A) (Y : V → Fin (d + 1) → A) (e : ∀ F i, M F i = α F ⬝ᵥ Y i) (q : Eqv L T Y) :
    ∃ (r : Fct v → A) (c : V → A), ∀ F i, M F i = r F * c i * (β F ⬝ᵥ T i) := by
  obtain ⟨g, u, hu⟩ := q
  let G := LinearMap.toMatrix' g.toLinearMap
  have hG : ∀ (F : Fct v) (i : V), (α F ᵥ* G) ⬝ᵥ T i = u i * M F i := fun F i => by
    rw [← Matrix.dotProduct_mulVec, LinearMap.toMatrix'_mulVec, e]
    show α F ⬝ᵥ g (T i) = _
    rw [(hu i).2, dotProduct_smul, smul_eq_mul]
  have hr : ∀ F : Fct v, ∃ r : A, α F ᵥ* G = r • β F := fun F =>
    facet_uniqueA L hv F.2 T hT (β F) _ (b1 F) (b2 F) fun i hi => by rw [hG, hz' F i hi, mul_zero]
  choose r hr using hr
  refine ⟨r, fun i => Ring.inverse (u i), fun F i => ?_⟩
  have h := hG F i
  rw [hr, smul_dotProduct, smul_eq_mul] at h
  have uu := L.unit (hu i).1.ne'
  calc M F i = Ring.inverse (u i) * (u i * M F i) := by rw [← mul_assoc, Ring.inverse_mul_cancel _ uu, one_mul]
    _ = r F * Ring.inverse (u i) * (β F ⬝ᵥ T i) := by rw [← h]; ring

end

/-! ## 4. The binomial -/

/-- a real function on the edges of a bipartite graph is a sum of a function of the first end and a function of the second end, or there is a pair of exponent vectors with the same
degree at each node on which it does not vanish -/
theorem cocyc {E Φ V : Type} [Fintype E] [Fintype Φ] [Fintype V] (p : E → Φ) (q : E → V) (μ : E → ℝ) :
    (∃ (a : Φ → ℝ) (b : V → ℝ), ∀ e, μ e = a (p e) + b (q e)) ∨
    ∃ z z' : E → ℕ, (∀ (R : Type) [CommMonoid R] (r : Φ → R) (c : V → R), ∏ e, (r (p e) * c (q e)) ^ z e = ∏ e, (r (p e) * c (q e)) ^ z' e) ∧
      ∑ e, (z e : ℝ) * μ e ≠ ∑ e, (z' e : ℝ) * μ e := by
  classical
  let T1 : (E → ℚ) →ₗ[ℚ] (Φ → ℚ) := LinearMap.pi fun F => ∑ e with p e = F, LinearMap.proj e
  let T2 : (E → ℚ) →ₗ[ℚ] (V → ℚ) := LinearMap.pi fun F => ∑ e with q e = F, LinearMap.proj e
  let T := T1.prod T2
  let ψ : (E → ℚ) →ₗ[ℚ] ℝ := ∑ e, (LinearMap.proj e : (E → ℚ) →ₗ[ℚ] ℚ).smulRight (μ e)
  have hψ : ∀ z, ψ z = ∑ e, (z e : ℝ) * μ e := fun z => by
    simp [ψ, LinearMap.sum_apply, Rat.smul_def]
  have s1 : ∀ e, T1 (Pi.single e 1) = Pi.single (p e) 1 := fun e => by
    funext F
    show (∑ e' with p e' = F, (LinearMap.proj e' : (E → ℚ) →ₗ[ℚ] ℚ)) (Pi.single e 1) = _
    rw [LinearMap.sum_apply, Finset.sum_filter]
    simp only [LinearMap.proj_apply, Pi.single_apply]
    rw [Finset.sum_eq_single e (fun e' _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [eq_comm]
  have s2 : ∀ e, T2 (Pi.single e 1) = Pi.single (q e) 1 := fun e => by
    funext F
    show (∑ e' with q e' = F, (LinearMap.proj e' : (E → ℚ) →ₗ[ℚ] ℚ)) (Pi.single e 1) = _
    rw [LinearMap.sum_apply, Finset.sum_filter]
    simp only [LinearMap.proj_apply, Pi.single_apply]
    rw [Finset.sum_eq_single e (fun e' _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [eq_comm]
  by_cases h : LinearMap.ker T ≤ LinearMap.ker ψ
  · left
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (((LinearMap.ker T).liftQ ψ h) ∘ₗ T.quotKerEquivRange.symm.toLinearMap)
    have hg' : ∀ z, g (T z) = ψ z := fun z => by
      have e := LinearMap.congr_fun hg (T.quotKerEquivRange (Submodule.Quotient.mk z))
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at e
      exact e
    refine ⟨fun F => g (Pi.single F 1, 0), fun i => g (0, Pi.single i 1), fun e => ?_⟩
    have e1 := hg' (Pi.single e 1)
    have e2 : T (Pi.single e 1) = (Pi.single (p e) 1, 0) + (0, Pi.single (q e) 1) := by
      rw [LinearMap.prod_apply, Function.prod_apply, s1, s2, Prod.mk_add_mk, add_zero, zero_add]
    rw [e2, map_add] at e1
    rw [e1, hψ, Finset.sum_eq_single e (fun e' _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · right
    obtain ⟨z, hz1, hz2⟩ := IsConcreteLE.not_le_iff_exists.1 h
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) z
    choose w hw using hb
    have hw' : ∀ e, (w e : ℚ) = (b : ℤ) * z e := fun e => by
      have := hw e; simpa [Submonoid.smul_def] using this
    have hT0 : T1 z = 0 ∧ T2 z = 0 := Prod.mk.inj (LinearMap.mem_ker.1 hz1)
    have d1 : ∀ F, ∑ e with p e = F, w e = 0 := fun F => by
      have := congrFun hT0.1 F
      simp only [T1, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply, Pi.zero_apply] at this
      have k : ((∑ e with p e = F, w e : ℤ) : ℚ) = 0 := by
        push_cast; simp only [hw', ← Finset.mul_sum, this, mul_zero]
      exact_mod_cast k
    have d2 : ∀ F, ∑ e with q e = F, w e = 0 := fun F => by
      have := congrFun hT0.2 F
      simp only [T2, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply, Pi.zero_apply] at this
      have k : ((∑ e with q e = F, w e : ℤ) : ℚ) = 0 := by
        push_cast; simp only [hw', ← Finset.mul_sum, this, mul_zero]
      exact_mod_cast k
    have nat : ∀ s : Finset E, ∑ e ∈ s, w e = 0 → ∑ e ∈ s, (w e).toNat = ∑ e ∈ s, (-w e).toNat := fun s hs => by
      have : ((∑ e ∈ s, (w e).toNat : ℕ) : ℤ) - ((∑ e ∈ s, (-w e).toNat : ℕ) : ℤ) = 0 := by
        push_cast [Nat.cast_sum]
        rw [← Finset.sum_sub_distrib, ← hs]
        exact Finset.sum_congr rfl fun e _ => by omega
      omega
    refine ⟨fun e => (w e).toNat, fun e => (-w e).toNat, fun R _ r c => ?_, fun he => ?_⟩
    · have f1 : ∀ x : E → ℕ, ∏ e, r (p e) ^ x e = ∏ F, r F ^ ∑ e with p e = F, x e := fun x => by
        rw [← Finset.prod_fiberwise (s := Finset.univ) (g := p)]
        exact Finset.prod_congr rfl fun F _ => by
          rw [← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]
      have f2 : ∀ x : E → ℕ, ∏ e, c (q e) ^ x e = ∏ F, c F ^ ∑ e with q e = F, x e := fun x => by
        rw [← Finset.prod_fiberwise (s := Finset.univ) (g := q)]
        exact Finset.prod_congr rfl fun F _ => by
          rw [← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]
      simp only [mul_pow, Finset.prod_mul_distrib, f1, f2]
      congr 1
      · exact Finset.prod_congr rfl fun F _ => by rw [nat _ (d1 F)]
      · exact Finset.prod_congr rfl fun F _ => by rw [nat _ (d2 F)]
    · apply hz2
      rw [LinearMap.mem_ker, hψ]
      have b0 : ((b : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero b.2)
      have : ((b : ℤ) : ℝ) * ∑ e, (z e : ℝ) * μ e = 0 := by
        rw [Finset.mul_sum, ← sub_eq_zero.2 he, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        have k1 : ((w e : ℚ) : ℝ) = ((b : ℤ) : ℝ) * (z e : ℝ) := by rw [hw' e]; push_cast; ring
        have k2 : ((w e).toNat : ℝ) - ((-w e).toNat : ℝ) = (w e : ℝ) := by
          have : (((w e).toNat : ℤ) - ((-w e).toNat : ℤ)) = w e := by omega
          exact_mod_cast this
        rw [← sub_mul, k2, ← mul_assoc, ← k1]; push_cast; ring
      exact (mul_eq_zero.1 this).resolve_left b0

/-! ## 5. Truncated polynomials and dual numbers -/

/-- K[X]/(X^m) -/
abbrev Tr (K : Type*) [CommRing K] (m : ℕ) : Type _ := Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ m}

theorem tr_zero {K : Type*} [CommRing K] {m : ℕ} (f : Polynomial K) : (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ m}) f = 0) ↔ Polynomial.X ^ m ∣ f := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- a polynomial with a simple zero at 0 has the order of nilpotency m modulo X^m -/
theorem pow_X {K : Type*} [Field K] (m : ℕ) (hm : 1 ≤ m) (f : Polynomial K) (h0 : f.coeff 0 = 0) (h1 : f.coeff 1 ≠ 0) :
    Polynomial.X ^ m ∣ f ^ m ∧ ¬ Polynomial.X ^ m ∣ f ^ (m - 1) := by
  obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.2 h0
  refine ⟨by rw [mul_pow]; exact dvd_mul_right _ _, fun h => h1 ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, mul_pow, pow_succ] at h
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero k Polynomial.X_ne_zero)).1 h
  have h3 := Polynomial.prime_X.dvd_of_dvd_pow h2
  rw [show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul]
  exact Polynomial.X_dvd_iff.1 h3

/-- a test ring from a residue map with nilpotent kernel -/
def locN {A : Type} [CommRing A] [Algebra ℝ A] (π : A →ₐ[ℝ] ℝ) (h : ∀ a, π a = 0 → IsNilpotent a) : Loc A := ⟨π, fun a ha => by
  have hn : IsNilpotent (a - algebraMap ℝ A (π a)) := h _ (by simp)
  have hu : IsUnit (algebraMap ℝ A (π a)) := ((isUnit_iff_ne_zero (a := π a)).2 ha).map (algebraMap ℝ A)
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  simpa using this⟩

/-- the residue of a truncated polynomial is its constant term -/
noncomputable def locT (m : ℕ) (hm : 1 ≤ m) : Loc (Tr ℝ m) :=
  locN (Ideal.Quotient.liftₐ _ (Polynomial.aeval (0 : ℝ)) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_pow, Polynomial.aeval_X, zero_pow (by omega), zero_mul])) fun a ha => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h0 : f.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_aeval_zero]; exact ha
    refine ⟨m, ?_⟩
    rw [← map_pow, tr_zero]
    exact pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.2 h0) m

theorem eps_pow (m : ℕ) (hm : 2 ≤ m) : (DualNumber.eps : DualNumber ℝ) ^ m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [pow_add, pow_two, DualNumber.eps_mul_eps, mul_zero]

/-- X ↦ ε -/
noncomputable def toD (m : ℕ) (hm : 2 ≤ m) : Tr ℝ m →ₐ[ℝ] DualNumber ℝ :=
  Ideal.Quotient.liftₐ _ (Polynomial.aeval (DualNumber.eps : DualNumber ℝ)) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_pow, Polynomial.aeval_X, eps_pow m hm, zero_mul])

theorem aeval_eps (f : Polynomial ℝ) : TrivSqZeroExt.fst (Polynomial.aeval (DualNumber.eps : DualNumber ℝ) f) = f.coeff 0 ∧
    TrivSqZeroExt.snd (Polynomial.aeval (DualNumber.eps : DualNumber ℝ) f) = f.coeff 1 := by
  have a1 : ∀ g : Polynomial ℝ, TrivSqZeroExt.fst (Polynomial.aeval (DualNumber.eps : DualNumber ℝ) g) = g.coeff 0 := fun g => by
    have := Polynomial.aeval_algHom_apply (TrivSqZeroExt.fstHom ℝ ℝ ℝ) (DualNumber.eps : DualNumber ℝ) g
    rw [Polynomial.coeff_zero_eq_aeval_zero]
    have e : TrivSqZeroExt.fstHom ℝ ℝ ℝ (DualNumber.eps : DualNumber ℝ) = 0 := DualNumber.fst_eps
    rw [e] at this
    exact this.symm
  refine ⟨a1 f, ?_⟩
  conv_lhs => rw [← Polynomial.divX_mul_X_add f]
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, DualNumber.snd_eps, DualNumber.fst_eps, a1, Polynomial.coeff_divX]
  simp [TrivSqZeroExt.algebraMap_eq_inl]

/-- 1 + a ε -/
noncomputable def E1 (a : ℝ) : DualNumber ℝ := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr a

theorem E1_add (a b : ℝ) : E1 (a + b) = E1 a * E1 b := by
  ext
  · simp [E1, TrivSqZeroExt.fst_mul]
  · simp [E1, TrivSqZeroExt.snd_mul, add_comm]

theorem E1_zero : E1 0 = 1 := by
  ext <;> simp [E1]

theorem E1_pow (a : ℝ) (n : ℕ) : E1 a ^ n = E1 (n * a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, E1_zero]
  | succ n ih => rw [pow_succ, ih, ← E1_add]; push_cast; ring_nf

theorem E1_prod {E : Type} (s : Finset E) (f : E → ℝ) : ∏ e ∈ s, E1 (f e) = E1 (∑ e ∈ s, f e) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, E1_zero]
  | insert a s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, E1_add]

/-- each dual number with residue s ≠ 0 is s (1 + μ ε) -/
theorem E1_ex (x : DualNumber ℝ) (h : TrivSqZeroExt.fst x ≠ 0) : x = algebraMap ℝ (DualNumber ℝ) (TrivSqZeroExt.fst x) * E1 (TrivSqZeroExt.snd x / TrivSqZeroExt.fst x) := by
  ext
  · simp [E1, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_mul]
  · simp [E1, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul]; field_simp

section

variable {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ}
theorem const_of_factors (hv : PU6.IsPolytope v) (T : V → Fin (d + 1) → DualNumber ℝ) (ρ : V → ℝ) (hρ : ∀ i, 0 < ρ i) (_hT : ∀ i, locD.pv (T i) = ρ i • hz (v i))
    (β : Fct v → Fin (d + 1) → DualNumber ℝ) (b0 : ∀ F i, 0 ≤ locD.pv (β F) ⬝ᵥ hz (v i)) (b1 : ∀ F i, locD.pv (β F) ⬝ᵥ hz (v i) = 0 ↔ i ∈ F.1)
    (a : Fct v → ℝ) (b : V → ℝ) (h : ∀ F i, β F ⬝ᵥ T i = algebraMap ℝ _ (locD.pv (β F) ⬝ᵥ (ρ i • hz (v i))) * E1 (a F + b i)) :
    Eqv locD T fun i k => algebraMap ℝ (DualNumber ℝ) (hz (v i) k) := by
  obtain ⟨f, hf⟩ := pick _ (span_of_kill (fun F => locD.pv (β F)) (facet_kill hv _ b0 b1))
  let P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun k => locD.pv (β (f k))
  have uP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hf)
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) (DualNumber ℝ) := Matrix.of fun k j => E1 (-a (f k)) * β (f k) j
  have r1 : ∀ x : ℝ, locD.π (E1 x) = 1 := fun x => by
    show TrivSqZeroExt.fst (E1 x) = 1
    simp [E1]
  have eB : B.map locD.π = P := by
    ext k j; simp only [B, P, Matrix.map_apply, Matrix.of_apply, map_mul, r1, one_mul]; rfl
  have uB : IsUnit B.det := det_unit locD B (by rw [eB]; exact uP.ne_zero)
  let Pa : Matrix (Fin (d + 1)) (Fin (d + 1)) (DualNumber ℝ) := P.map (algebraMap ℝ _)
  let Pv : Matrix (Fin (d + 1)) (Fin (d + 1)) (DualNumber ℝ) := P⁻¹.map (algebraMap ℝ _)
  have q1 : Pv * Pa = 1 := by
    show P⁻¹.map (algebraMap ℝ _) * P.map (algebraMap ℝ _) = 1
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ uP, Matrix.map_one _ (map_zero _) (map_one _)]
  have q2 : Pa * Pv = 1 := mul_eq_one_comm.1 q1
  have w1 : (Pv * B) * (B⁻¹ * Pa) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, Matrix.mul_nonsing_inv _ uB, Matrix.one_mul, q1]
  have w2 : (B⁻¹ * Pa) * (Pv * B) = 1 := mul_eq_one_comm.1 w1
  let g : (Fin (d + 1) → DualNumber ℝ) ≃ₗ[DualNumber ℝ] (Fin (d + 1) → DualNumber ℝ) := LinearEquiv.ofLinearMap (Matrix.toLin' (Pv * B)) (Matrix.toLin' (B⁻¹ * Pa))
    (by rw [← Matrix.toLin'_mul, w1, Matrix.toLin'_one]) (by rw [← Matrix.toLin'_mul, w2, Matrix.toLin'_one])
  refine ⟨g, fun i => E1 (b i) * algebraMap ℝ _ (ρ i), fun i => ⟨by rw [map_mul, r1, one_mul, AlgHom.commutes]; exact hρ i, ?_⟩⟩
  show (Pv * B) *ᵥ T i = _
  have e1 : B *ᵥ T i = Pa *ᵥ ((E1 (b i) * algebraMap ℝ _ (ρ i)) • fun k => algebraMap ℝ (DualNumber ℝ) (hz (v i) k)) := by
    funext k
    have l : (B *ᵥ T i) k = E1 (-a (f k)) * (β (f k) ⬝ᵥ T i) := by
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Finset.mul_sum, mul_assoc]
    have r : (Pa *ᵥ ((E1 (b i) * algebraMap ℝ _ (ρ i)) • fun k => algebraMap ℝ (DualNumber ℝ) (hz (v i) k))) k =
        E1 (b i) * algebraMap ℝ _ (locD.pv (β (f k)) ⬝ᵥ (ρ i • hz (v i))) := by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, dotProduct_smul, smul_eq_mul, map_mul, mul_assoc, ← dot_alg]
      rfl
    rw [l, r, h, E1_add]
    have : E1 (-a (f k)) * E1 (a (f k)) = 1 := by rw [← E1_add, neg_add_cancel, E1_zero]
    calc _ = (E1 (-a (f k)) * E1 (a (f k))) * (E1 (b i) * algebraMap ℝ _ (locD.pv (β (f k)) ⬝ᵥ (ρ i • hz (v i)))) := by ring
      _ = _ := by rw [this, one_mul]
  rw [← Matrix.mulVec_mulVec, e1, Matrix.mulVec_mulVec, q1, Matrix.one_mulVec]

end

/-- homomorphisms commute with the evaluation of polynomials -/
theorem ahom {I A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (f : I → A) (p : MvPolynomial I ℝ) :
    aeval (fun i => φ (f i)) p = φ (aeval f p) := (MvPolynomial.comp_aeval_apply (f := f) φ p).symm

section bin

variable {E : Type} [Fintype E]
/-- the binomial S^{z'} X^z - S^z X^{z'} -/
noncomputable def bin (S : E → ℝ) (z z' : E → ℕ) : MvPolynomial E ℝ :=
  C (∏ e, S e ^ z' e) * ∏ e, X e ^ z e - C (∏ e, S e ^ z e) * ∏ e, X e ^ z' e

theorem bin_eval {A : Type} [CommRing A] [Algebra ℝ A] (S : E → ℝ) (z z' : E → ℕ) (y : E → A) :
    aeval y (bin S z z') = algebraMap ℝ A (∏ e, S e ^ z' e) * ∏ e, y e ^ z e - algebraMap ℝ A (∏ e, S e ^ z e) * ∏ e, y e ^ z' e := by
  simp only [bin, map_sub, map_mul, aeval_C, map_prod, map_pow, aeval_X]

/-- factors of the same total degree come out -/
theorem bin_scale {A : Type} [CommRing A] [Algebra ℝ A] (S : E → ℝ) (z z' : E → ℕ) (y l : E → A) (h : ∏ e, l e ^ z e = ∏ e, l e ^ z' e) :
    aeval (fun e => l e * y e) (bin S z z') = (∏ e, l e ^ z e) * aeval y (bin S z z') := by
  rw [bin_eval, bin_eval]
  simp only [mul_pow, Finset.prod_mul_distrib]
  rw [← h]; ring

/-- the value at S (1 + μ ε) is a multiple of ε, and it is not 0 if the two exponent vectors have different products with μ -/
theorem bin_eps (S μ : E → ℝ) (hS : ∀ e, S e ≠ 0) (z z' : E → ℕ) (h : ∑ e, (z e : ℝ) * μ e ≠ ∑ e, (z' e : ℝ) * μ e) :
    TrivSqZeroExt.fst (aeval (fun e => algebraMap ℝ (DualNumber ℝ) (S e) * E1 (μ e)) (bin S z z')) = 0 ∧
    TrivSqZeroExt.snd (aeval (fun e => algebraMap ℝ (DualNumber ℝ) (S e) * E1 (μ e)) (bin S z z')) ≠ 0 := by
  have k : ∀ x : E → ℕ, ∏ e, (algebraMap ℝ (DualNumber ℝ) (S e) * E1 (μ e)) ^ x e = algebraMap ℝ _ (∏ e, S e ^ x e) * E1 (∑ e, (x e : ℝ) * μ e) := fun x => by
    simp only [mul_pow, Finset.prod_mul_distrib, E1_pow, E1_prod, map_prod, map_pow]
  have q : aeval (fun e => algebraMap ℝ (DualNumber ℝ) (S e) * E1 (μ e)) (bin S z z') =
      TrivSqZeroExt.inr ((∏ e, S e ^ z' e) * (∏ e, S e ^ z e) * (∑ e, (z e : ℝ) * μ e - ∑ e, (z' e : ℝ) * μ e)) := by
    rw [bin_eval, k, k]
    generalize (∏ e, S e ^ z' e) = a1
    generalize (∏ e, S e ^ z e) = a2
    generalize (∑ e, (z e : ℝ) * μ e) = a3
    generalize (∑ e, (z' e : ℝ) * μ e) = a4
    ext
    · simp [E1, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_mul]; ring
    · simp [E1, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul]; ring
  rw [q]
  refine ⟨TrivSqZeroExt.fst_inr _ _, ?_⟩
  rw [TrivSqZeroExt.snd_inr]
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun e _ => pow_ne_zero _ (hS e)) (Finset.prod_ne_zero_iff.2 fun e _ => pow_ne_zero _ (hS e))) (sub_ne_zero.2 h)

end bin

/-! ## 8. The intersection theorem of Krull in the form that is used -/

/-- if w is in J + n^(k+1) for each k, then (1 - r) w is in J for some r in n -/
theorem krull {R : Type} [CommRing R] [IsNoetherianRing R] (J n : Ideal R) (w : R) (h : ∀ k : ℕ, w ∈ J ⊔ n ^ (k + 1)) : ∃ r ∈ n, (1 - r) * w ∈ J := by
  have h1 : (Ideal.Quotient.mk J w) ∈ (⨅ i : ℕ, n ^ i • (⊤ : Submodule R (R ⧸ J))) := by
    rw [Submodule.mem_iInf]
    intro k
    obtain ⟨j, hj, b, hb, e⟩ := Submodule.mem_sup.1 (h k)
    have e1 : Ideal.Quotient.mk J w = b • (1 : R ⧸ J) := by
      rw [← e, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hj, zero_add, Algebra.smul_def, mul_one]; rfl
    rw [e1]
    exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right (Nat.le_succ k) hb) Submodule.mem_top
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff n _).1 h1
  refine ⟨r.1, r.2, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, sub_mul, one_mul, sub_eq_zero]
  rw [Algebra.smul_def] at hr
  exact hr.symm

section minors

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}
/-- a homomorphism that sends the unknowns to the values of forms at vectors of length d+1, with the value 0 at the incidences, is 0 on the ideal of the (d+2)-minors -/
theorem minor_zero {K R : Type*} [CommRing K] [CommRing R] (θ : MvPolynomial (Pr v) K →+* R) (β : Fct v → Fin (d + 1) → R) (T : V → Fin (d + 1) → R)
    (h0 : ∀ F, ∀ i ∈ F.1, β F ⬝ᵥ T i = 0) (h : ∀ e : Pr v, θ (X e) = β e.1.1 ⬝ᵥ T e.1.2) : minorIdeal K v ≤ RingHom.ker θ := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨r, c, rfl⟩
  show θ _ = 0
  rw [RingHom.map_det]
  have : θ.mapMatrix ((slackMatrix K v).submatrix r c) = Matrix.of fun p q => β (r p) ⬝ᵥ T (c q) := by
    ext p q
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, Matrix.of_apply]
    by_cases hi : c q ∈ (r p).1
    · rw [slack_inc v _ _ hi, map_zero, h0 _ _ hi]
    · rw [slack_X v ⟨(r p, c q), hi⟩, h]
  rw [this]; exact det_dot _ _

theorem minor_map (K : Type*) [CommRing K] [Algebra ℝ K] (g : MvPolynomial (Pr v) ℝ) (hg : g ∈ minorIdeal ℝ v) : MvPolynomial.map (algebraMap ℝ K) g ∈ minorIdeal K v := by
  have : minorIdeal ℝ v ≤ (minorIdeal K v).comap (MvPolynomial.map (algebraMap ℝ K)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨r, c, rfl⟩
    refine Ideal.subset_span ⟨r, c, ?_⟩
    rw [RingHom.map_det]
    congr 1
    ext1 p q
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
    by_cases hi : c q ∈ (r p).1
    · rw [slack_inc v _ _ hi, slack_inc v _ _ hi, map_zero]
    · rw [slack_X v ⟨(r p, c q), hi⟩, slack_X v ⟨(r p, c q), hi⟩, MvPolynomial.map_X]
  exact this hg

end minors

/-! ## 10. The theorem -/

/-- the functor property: F_A(y), y in A with y^m = 0, are A-realizations of v, one in each class, for each test ring A, compatible with homomorphisms -/
def Param (m : ℕ) {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (_ : Loc A), {y : A // y ^ m = 0} → V → Fin (d + 1) → A) : Prop :=
  (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), (∀ y, AReal L v (F A L y)) ∧ (∀ y y', Eqv L (F A L y) (F A L y') → y = y') ∧ ∀ X, AReal L v X → ∃ y, Eqv L (F A L y) X) ∧
  ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B), (∀ a, LB.π (φ a) = LA.π a) →
    ∀ (y : {y : A // y ^ m = 0}) (z : {z : B // z ^ m = 0}), z.1 = φ y.1 → Eqv LB (fun i k => φ (F A LA y i k)) (F B LB z)

/-- HAND PROOF. See the heading, (3) to (7).
FIDELITY. The step of the printed proof for one polytope, in each dimension: `Param m v F` says that the classes of realizations over the test rings are, naturally, the y with y^m = 0. -/
theorem slack_of_param {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v) (m : ℕ) (hm : 2 ≤ m)
    (F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (_ : Loc A), {y : A // y ^ m = 0} → V → Fin (d + 1) → A) (hF : Param m v F) :
    ∃ h : MvPolynomial (Pr v) ℝ, ∀ (K : Type*) [Field K] [Algebra ℝ K],
      (MvPolynomial.map (algebraMap ℝ K) h) ^ m ∈ slackIdeal K v ∧ (MvPolynomial.map (algebraMap ℝ K) h) ^ (m - 1) ∉ slackIdeal K v := by
  classical
  have := Fintype.ofFinite (Fct v)
  have := Fintype.ofFinite (Pr v)
  obtain ⟨hF1, hF2⟩ := hF
  -- the universal realization
  let U := Tr ℝ m
  let LU : Loc U := locT m (by omega)
  let t : U := Ideal.Quotient.mk _ Polynomial.X
  have ht : t ^ m = 0 := by rw [← map_pow, tr_zero]
  let T := F U LU ⟨t, ht⟩
  have hT : AReal LU v T := (hF1 U LU).1 _
  choose ρ hρ hres using hT.res
  choose β b0 b1 b2 using fun Z : Fct v => hT.fac Z.1 Z.2
  let N : Pr v → U := fun e => β e.1.1 ⬝ᵥ T e.1.2
  let S : Pr v → ℝ := fun e => LU.π (N e)
  have hS : ∀ e, S e ≠ 0 := fun e => by
    show LU.π (β e.1.1 ⬝ᵥ T e.1.2) ≠ 0
    rw [pv_dot, hres, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (hρ _).ne' fun h => e.2 ((b1 _ _).1 h)
  -- its image over the dual numbers
  let p : U →ₐ[ℝ] DualNumber ℝ := toD m hm
  have hp : ∀ a, locD.π (p a) = LU.π a := fun a => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    show TrivSqZeroExt.fst (Polynomial.aeval (DualNumber.eps : DualNumber ℝ) f) = Polynomial.aeval (0 : ℝ) f
    rw [(aeval_eps f).1, Polynomial.coeff_zero_eq_aeval_zero]
  have pt : p t = DualNumber.eps := by
    show Polynomial.aeval (DualNumber.eps : DualNumber ℝ) Polynomial.X = _
    rw [Polynomial.aeval_X]
  let μ : Pr v → ℝ := fun e => TrivSqZeroExt.snd (p (N e)) / S e
  have hN : ∀ e, p (N e) = algebraMap ℝ _ (S e) * E1 (μ e) := fun e => by
    have h1 : TrivSqZeroExt.fst (p (N e)) = S e := hp (N e)
    have := E1_ex (p (N e)) (by rw [h1]; exact hS e)
    rw [h1] at this; exact this
  obtain ⟨z, z', hzz, hne⟩ : ∃ z z' : Pr v → ℕ, (∀ (R : Type) [CommMonoid R] (r : Fct v → R) (c : V → R), ∏ e : Pr v, (r e.1.1 * c e.1.2) ^ z e = ∏ e : Pr v, (r e.1.1 * c e.1.2) ^ z' e) ∧
      ∑ e, (z e : ℝ) * μ e ≠ ∑ e, (z' e : ℝ) * μ e := by
    refine (cocyc (fun e : Pr v => e.1.1) (fun e : Pr v => e.1.2) μ).resolve_left ?_
    rintro ⟨a, b, hab⟩
    have k1 : Eqv locD (fun i k => p (T i k)) fun i k => algebraMap ℝ (DualNumber ℝ) (hz (v i) k) := by
      refine const_of_factors hv _ ρ hρ (fun i => by rw [pv_map p hp, hres]) (fun F k => p (β F k)) (fun F i => by rw [pv_map p hp]; exact b0 F i)
        (fun F i => by rw [pv_map p hp]; exact b1 F i) a b fun F i => ?_
      rw [dot_map p hp, pv_map p hp]
      by_cases hi : i ∈ F.1
      · rw [b2 F i hi, map_zero, dotProduct_smul, (b1 F i).2 hi, smul_zero, map_zero, zero_mul]
      · have e1 := hN ⟨(F, i), hi⟩
        have e2 : S ⟨(F, i), hi⟩ = LU.pv (β F) ⬝ᵥ (ρ i • hz (v i)) := by
          show LU.π (β F ⬝ᵥ T i) = _
          rw [pv_dot, hres]
        rw [← e2, ← hab ⟨(F, i), hi⟩]; exact e1
    have e0 : (DualNumber.eps : DualNumber ℝ) ^ m = 0 := eps_pow m hm
    have k2 := hF2 U (DualNumber ℝ) LU locD p hp ⟨t, ht⟩ ⟨DualNumber.eps, e0⟩ pt.symm
    -- the class of the constant realization is 0
    obtain ⟨y0, k3⟩ := (hF1 ℝ locR).2.2 _ (const_areal locR v)
    have hy0 : y0.1 = 0 := (pow_eq_zero_iff (by omega)).1 y0.2
    have hι : ∀ a, locD.π (Algebra.ofId ℝ (DualNumber ℝ) a) = locR.π a := fun a => AlgHom.commutes locD.π a
    have k4 := hF2 ℝ (DualNumber ℝ) locR locD (Algebra.ofId ℝ _) hι y0 ⟨0, zero_pow (by omega)⟩ (by rw [hy0, map_zero])
    have k5 := eqv_map (Algebra.ofId ℝ (DualNumber ℝ)) hι k3
    have eq := Eqv.equivalence locD V (d + 1)
    have k6 := (hF1 (DualNumber ℝ) locD).2.1 _ _ (eq.trans (eq.symm k2) (eq.trans k1 (eq.trans (eq.symm k5) k4)))
    have k7 : (DualNumber.eps : DualNumber ℝ) = 0 := congrArg Subtype.val k6
    have := congrArg TrivSqZeroExt.snd k7
    rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at this
    exact one_ne_zero this
  -- the binomial and its values
  let W := bin S z z'
  obtain ⟨w0, w1⟩ := bin_eps S μ hS z z' hne
  have hW : p (aeval N W) = aeval (fun e => algebraMap ℝ (DualNumber ℝ) (S e) * E1 (μ e)) W := by
    rw [← ahom]
    congr 1; congr 1; funext e; exact hN e
  -- a polynomial whose value at N is given by a truncated polynomial with a simple zero
  have simple : ∀ g : MvPolynomial (Pr v) ℝ, aeval S g ≠ 0 → ∃ f : Polynomial ℝ, aeval N (g * W) = Ideal.Quotient.mk _ f ∧ f.coeff 0 = 0 ∧ f.coeff 1 ≠ 0 := by
    intro g hg
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (aeval N (g * W))
    have e1 : Polynomial.aeval (DualNumber.eps : DualNumber ℝ) f = p (aeval N g) * p (aeval N W) := by
      rw [← map_mul, ← map_mul, ← hf]; rfl
    have e2 : TrivSqZeroExt.fst (p (aeval N g)) = aeval S g := by
      refine (hp _).trans ?_
      rw [← ahom]
    refine ⟨f, hf.symm, ?_, ?_⟩
    · rw [← (aeval_eps f).1, e1, TrivSqZeroExt.fst_mul, hW, w0, mul_zero]
    · rw [← (aeval_eps f).2, e1, TrivSqZeroExt.snd_mul, hW, w0, e2]
      simpa using ⟨hg, w1⟩
  have hWm : (aeval N W) ^ m = 0 := by
    obtain ⟨f, e1, e2, e3⟩ := simple 1 (by rw [map_one]; exact one_ne_zero)
    rw [one_mul] at e1
    rw [e1, ← map_pow, tr_zero]; exact (pow_X m (by omega) f e2 e3).1
  -- W^m is in J + n^(k+1) for each k
  let J := minorIdeal ℝ v
  let ev : MvPolynomial (Pr v) ℝ →ₐ[ℝ] ℝ := aeval S
  let n : Ideal (MvPolynomial (Pr v) ℝ) := RingHom.ker ev
  have hSβ : ∀ e : Pr v, S e = LU.pv (β e.1.1) ⬝ᵥ (ρ e.1.2 • hz (v e.1.2)) := fun e => by
    show LU.π (β e.1.1 ⬝ᵥ T e.1.2) = _
    rw [pv_dot, hres]
  have Jn : J ≤ n := minor_zero (ev : MvPolynomial (Pr v) ℝ →+* ℝ) (fun F => LU.pv (β F)) (fun i => ρ i • hz (v i))
    (fun F i hi => by rw [dotProduct_smul, (b1 F i).2 hi, smul_zero]) fun e => by
      show ev (X e) = _
      rw [aeval_X]; exact hSβ e
  have deep : ∀ k : ℕ, W ^ m ∈ J ⊔ n ^ (k + 1) := by
    intro k
    let I := J ⊔ n ^ (k + 1)
    have In : I ≤ n := sup_le Jn (Ideal.pow_le_self (Nat.succ_ne_zero k))
    let A := MvPolynomial (Pr v) ℝ ⧸ I
    let L : Loc A := locN (Ideal.Quotient.liftₐ I ev (fun a ha => In ha)) fun a ha => by
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hg : g ∈ n := ha
      exact ⟨k + 1, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.pow_mem_pow hg _))⟩
    let M : Matrix (Fct v) V A := fun F i => Ideal.Quotient.mk I (slackMatrix ℝ v F i)
    have hMX : ∀ e : Pr v, M e.1.1 e.1.2 = Ideal.Quotient.mk I (X e) := fun e => by
      show Ideal.Quotient.mk I (slackMatrix ℝ v e.1.1 e.1.2) = _
      rw [slack_X]
    have hM0 : ∀ F i, i ∈ F.1 → M F i = 0 := fun F i hi => by
      show Ideal.Quotient.mk I (slackMatrix ℝ v F i) = 0
      rw [slack_inc v F i hi, map_zero]
    obtain ⟨α, Y, e1, hY⟩ := real_of_slack L hv (fun F => LU.pv (β F)) b0 b1 ρ hρ M (fun F i => by
        by_cases hi : i ∈ F.1
        · rw [hM0 F i hi, map_zero, dotProduct_smul, (b1 F i).2 hi, smul_zero]
        · have := hMX ⟨(F, i), hi⟩
          simp only at this
          rw [this]
          show ev (X ⟨(F, i), hi⟩) = _
          rw [aeval_X]; exact hSβ ⟨(F, i), hi⟩) hM0 fun f g => by
        have : M.submatrix f g = (Ideal.Quotient.mk I).mapMatrix ((slackMatrix ℝ v).submatrix f g) := by ext p q; rfl
        rw [this, ← RingHom.map_det]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.subset_span ⟨f, g, rfl⟩))
    obtain ⟨y, hy⟩ := (hF1 A L).2.2 Y hY
    let φ : U →ₐ[ℝ] A := Ideal.Quotient.liftₐ _ (Polynomial.aeval y.1) (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      rw [map_mul, map_pow, Polynomial.aeval_X, y.2, zero_mul])
    have πy : L.π y.1 = 0 := by
      have := congrArg L.π y.2
      rw [map_pow, map_zero] at this
      exact (pow_eq_zero_iff (by omega)).1 this
    have hφ : ∀ a, L.π (φ a) = LU.π a := fun a => by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      show L.π (Polynomial.aeval y.1 f) = Polynomial.aeval (0 : ℝ) f
      rw [← Polynomial.aeval_algHom_apply, πy]
    have q1 := hF2 U A LU L φ hφ ⟨t, ht⟩ y (by
      show y.1 = Polynomial.aeval y.1 Polynomial.X
      rw [Polynomial.aeval_X])
    obtain ⟨r, c, hrc⟩ := scale_of_eqv L hv (fun i k => φ (T i k)) (fun i => ⟨ρ i, hρ i, by rw [pv_map φ hφ, hres]⟩) (fun F k => φ (β F k))
      (fun F i => by rw [pv_map φ hφ]; exact b1 F i) (fun F i hi => by rw [dot_map φ hφ, b2 F i hi, map_zero]) M hM0 α Y e1
      ((Eqv.equivalence L V (d + 1)).trans q1 hy)
    have e2 : Ideal.Quotient.mk I W = aeval (fun e : Pr v => (r e.1.1 * c e.1.2) * φ (N e)) W := by
      have a1 : ∀ g : MvPolynomial (Pr v) ℝ, Ideal.Quotient.mk I g = aeval (fun e => Ideal.Quotient.mk I (X e)) g := fun g => by
        have := ahom (Ideal.Quotient.mkₐ ℝ I) X g
        have e : aeval X g = g := MvPolynomial.aeval_X_left_apply g
        rw [e] at this
        exact this.symm
      rw [a1]; congr 1; congr 1; funext e
      rw [← hMX, hrc, dot_map φ hφ]
    have e3 : aeval (fun e => φ (N e)) W = φ (aeval N W) := ahom φ N W
    have e4 : Ideal.Quotient.mk I (W ^ m) = 0 := by
      rw [map_pow, e2, bin_scale S z z' _ _ (hzz A r c)]
      rw [show aeval (fun e => φ (N e)) (bin S z z') = φ (aeval N W) from e3, mul_pow, ← map_pow, hWm, map_zero, mul_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.1 e4
  -- the intersection theorem of Krull
  obtain ⟨r, hr, hJ⟩ := krull J n (W ^ m) deep
  refine ⟨(1 - r) * W, fun K _ _ => ⟨⟨0, ?_⟩, ?_⟩⟩
  · have : ((1 - r) * W) ^ m ∈ J := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have : ((1 - r) * W) ^ (k + 1) = (1 - r) ^ k * ((1 - r) * W ^ (k + 1)) := by rw [mul_pow, pow_succ, mul_assoc]
      rw [this]; exact Ideal.mul_mem_left _ _ hJ
    have h2 := minor_map K _ this
    rw [map_pow] at h2
    rw [show monomial (0 : Pr v →₀ ℕ) (1 : K) = 1 from rfl, one_mul]; exact h2
  · rintro ⟨s, hs⟩
    have hev : aeval S (1 - r) = 1 := by
      have : aeval S r = 0 := hr
      rw [map_sub, map_one, this, sub_zero]
    obtain ⟨f, f1, f2, f3⟩ := simple (1 - r) (by rw [hev]; exact one_ne_zero)
    let UK := Tr K m
    let j : U →+* UK := Ideal.quotientMap _ (Polynomial.mapRingHom (algebraMap ℝ K)) (by
      rw [Ideal.span_le]; rintro _ rfl
      show Polynomial.mapRingHom (algebraMap ℝ K) (Polynomial.X ^ m) ∈ Ideal.span {(Polynomial.X : Polynomial K) ^ m}
      rw [map_pow, Polynomial.coe_mapRingHom, Polynomial.map_X]; exact Ideal.subset_span rfl)
    let θ : MvPolynomial (Pr v) K →+* UK := eval₂Hom (algebraMap K UK) fun e => j (N e)
    have hθX : ∀ e, θ (X e) = j (N e) := fun e => eval₂_X _ _ _
    have dj : ∀ (x y : Fin (d + 1) → U), (fun k => j (x k)) ⬝ᵥ (fun k => j (y k)) = j (x ⬝ᵥ y) := fun x y => by simp [dotProduct, map_sum, map_mul]
    have θJ : minorIdeal K v ≤ RingHom.ker θ := minor_zero θ (fun F k => j (β F k)) (fun i k => j (T i k)) (fun F i hi => by rw [dj, b2 F i hi, map_zero]) fun e => by
      rw [hθX, dj]
    have h1 : θ (monomial s 1) * (θ (MvPolynomial.map (algebraMap ℝ K) ((1 - r) * W))) ^ (m - 1) = 0 := by
      rw [← map_pow, ← map_mul]; exact θJ hs
    have um : IsUnit (θ (monomial s 1)) := by
      rw [monomial_eq, map_mul, C_1, map_one, one_mul, Finsupp.prod, map_prod]
      refine IsUnit.prod_iff.2 fun e _ => ?_
      rw [map_pow, hθX]
      exact ((LU.unit (hS e)).map j).pow _
    have h2 := (um.mul_right_eq_zero).1 h1
    have h3 : θ (MvPolynomial.map (algebraMap ℝ K) ((1 - r) * W)) = j (aeval N ((1 - r) * W)) := by
      have : θ.comp (MvPolynomial.map (algebraMap ℝ K)) = j.comp (aeval N : MvPolynomial (Pr v) ℝ →ₐ[ℝ] U).toRingHom := by
        refine MvPolynomial.ringHom_ext (fun a => ?_) fun e => ?_
        · show θ (MvPolynomial.map (algebraMap ℝ K) (C a)) = j (aeval N (C a))
          rw [map_C, aeval_C]
          show eval₂ _ _ (C _) = _
          rw [eval₂_C]
          show _ = Ideal.Quotient.mk _ (Polynomial.map (algebraMap ℝ K) (Polynomial.C a))
          rw [Polynomial.map_C]; rfl
        · show θ (MvPolynomial.map (algebraMap ℝ K) (X e)) = j (aeval N (X e))
          rw [map_X, aeval_X, hθX]
      exact RingHom.congr_fun this _
    rw [h3, f1] at h2
    have h4 : (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ m})) ((Polynomial.map (algebraMap ℝ K) f) ^ (m - 1)) = 0 := by
      rw [map_pow]; exact h2
    rw [tr_zero] at h4
    refine (pow_X m (by omega) (Polynomial.map (algebraMap ℝ K) f) (by rw [Polynomial.coeff_map, f2, map_zero]) ?_).2 h4
    rw [Polynomial.coeff_map]
    exact fun h => f3 ((algebraMap ℝ K).injective (by rw [h, map_zero]))

/-- for each m >= 2 and N: a projectively unique rational 4-polytope with more than N vertices and a real polynomial h with h^m in the slack ideal and h^(m-1) not in the slack ideal, over ℝ and over each
larger field
Printed words: "For all integers m ≥ 2 and N ≥ 1 there are a projectively unique 4-polytope P with rational vertices and more than N vertices, and a polynomial h in the unknowns X_{F,i}, such that h^m is in the slack ideal of P and h^{m-1} is not."
HAND PROOF. As in print, P is the polytope of the corollary for the equation y^m = 0 (`power_family`), and `slack_of_param` gives h; see the heading.
FIDELITY. The Lean statement is stronger: h has real coefficients, and the conclusion holds over ℝ and over each field that contains ℝ. -/
theorem slack_nilpotent (m : ℕ) (hm : 2 ≤ m) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧
    (∀ i k, ∃ q : ℚ, v i k = q) ∧ ∃ h : MvPolynomial (Pr v) ℝ, ∀ (K : Type*) [Field K] [Algebra ℝ K],
      (MvPolynomial.map (algebraMap ℝ K) h) ^ m ∈ slackIdeal K v ∧ (MvPolynomial.map (algebraMap ℝ K) h) ^ (m - 1) ∉ slackIdeal K v := by
  obtain ⟨V, fV, v, h1, h2, h3, h4, F, h5, h6⟩ := PT4.LocSys.power_family m (by omega) N
  exact ⟨V, fV, v, h1, h2, h3, h4, slack_of_param h2 m hm F ⟨h5, h6⟩⟩

/-- for each N: a projectively unique rational 4-polytope with more than N vertices whose complex slack ideal is not radical
Printed words: "In particular, there are infinitely many types of projectively unique 4-polytopes whose slack ideal is not radical."
HAND PROOF. `slack_nilpotent` with m = 2: h² is in the ideal and h is not.
FIDELITY. "Infinitely many types" is "for each N more than N vertices". Both the complex and the real slack ideal are not radical. -/
theorem slack_not_radical (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧
    (∀ i k, ∃ q : ℚ, v i k = q) ∧ ¬ (slackIdeal ℂ v).IsRadical ∧ ¬ (slackIdeal ℝ v).IsRadical := by
  obtain ⟨V, fV, v, h1, h2, h3, h4, h, hh⟩ := slack_nilpotent.{0} 2 le_rfl N
  refine ⟨V, fV, v, h1, h2, h3, h4, fun hr => ?_, fun hr => ?_⟩
  · exact (hh ℂ).2 (by simpa using hr ⟨2, (hh ℂ).1⟩)
  · exact (hh ℝ).2 (by simpa using hr ⟨2, (hh ℝ).1⟩)

end PT4.Slk
