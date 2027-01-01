/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ComplexSolutions.SlackIdeal
public import Library.ComplexSolutions.ToricIdeals

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 12.9 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

Objects. Let v be a d-polytope with the vertices v_i. A facet F is a face whose vectors (1, v_i) span a space of dimension d. For each pair (F, i) with v_i not on F there is a variable x_(F,i). The symbolic slack matrix has the entry x_(F,i) at these pairs and 0 at the others. The slack ideal I_P consists of the complex polynomials f such that some power of the product of all variables times f is in the ideal of the (d+2)-minors of this matrix. The ideal T_P is the kernel of the map x_(F,i) -> s_i t_F into the polynomial ring with one variable for each vertex and each facet. An ideal is toric (IsToric) if it is the kernel of a map x_j -> t^(A_j), A_j in Z^n, into a Laurent polynomial ring.

exists_vertices and exists_facets. The vectors (1, v_i) span R^(d+1), so d + 1 of them are a basis. The forms h_F of the facets separate the points of R^(d+1) (`forms_separate`), so d + 1 of them are a basis of the dual space.

near_matrix. Let h_F be nonnegative on the vertices with the zeros exactly on F, and let S = (h_F(1, v_i)). Let m be a matrix near S with the same signs and zeros as S, such that all (d+2)-minors of m are 0. Take a basis of facets R_0, ..., R_d and a basis of vertices B_0, ..., B_d.
Step 1. Let y_i be the vector with h_(R_j)(y_i) = m(R_j, i) for all j. It depends continuously on m, and it is (1, v_i) for m = S. The matrix C = (m(R_j, B_k)) has a determinant that is not 0, since this is true for m = S.
Step 2. For a facet F let mu_F be the row with mu_F C = (m(F, B_k))_k, and let q_F = sum_j mu_F(j) h_(R_j). Then q_F(y_i) = m(F, i) for all i: the minor of the rows F, R_0, ..., R_d and the columns i, B_0, ..., B_d is 0, so there is a relation between these rows that is not 0. Since C is invertible, the coefficient of the row F is not 0, and the relation in the columns B_k shows that the coefficients of the other rows are those of mu_F up to a common factor. The column i is the claim.
Step 3. So the vectors y_i, which span and are near (1, v_i), and the forms q_F have the signs of v. By `near_comb` there are a polytope w and numbers k_i > 0 with y_i = k_i (1, w_i), and the identity of the indices is an isomorphism of the face lattices of v and w.
Step 4. Since v is projectively unique, there are a linear isomorphism g and numbers n_i > 0 with g(1, v_i) = n_i (1, w_i). So y_i = c_i g(1, v_i) with c_i = k_i / n_i > 0. The form q_F composed with g is 0 at the vertices on F, and so is h_F. The form of a facet is unique up to a factor (`form_unique`), so q_F(g(.)) = e_F h_F. Hence m(F, i) = q_F(y_i) = e_F c_i h_F(1, v_i).

graph_of_toric. Let v be projectively unique and let I_P be the kernel of x_p -> t^(A_p). Let S_p be the positive numbers of the slack matrix. The point S is a zero of I_P. For a real vector s let m_s be the matrix with the entries S_p exp(A_p . s) and with 0 at the incident pairs.
Each f in I_P is 0 at m_s: the ideal I_P is spanned by its parts of one degree, and each of these parts is 0 at S and is only multiplied by a factor if S_p is replaced by S_p exp(A_p . s) (`tw_zero`, `eval_shift`). So the (d+2)-minors of m_s are 0. The matrix m_s has the signs of S, it depends continuously on s, and m_0 = S. By near_matrix, for all s near 0 there are numbers c_i, e_F with exp(A_p . s) = c_i e_F for p = (F, i).
Now let f be in T_P. A polynomial of T_P is 0 at each point of the form (c_i e_F). So f is 0 at the point (exp(A_p . s)) for all s near 0. This value is an exponential sum in s whose coefficients are those of the image of f in the Laurent ring. An exponential sum that is 0 near 0 has only coefficients 0 (`exp_sum_zero`). So the image of f is 0, and f is in I_P.

flag_of_toric. By graph_of_toric T_P is contained in I_P. For a 4-polytope that is not a pyramid this inclusion gives 4 (f_0 + f_3) - f_03 <= 24 (`flag_of_graph`): the polytope is then isolated over C, and the flag inequality for such polytopes applies.

slack_not_toric. The polytope P = P(t, t) is projectively unique and is not a pyramid (`printed_Pab`), and by `counts` it satisfies 4 (f_0 + f_3) - f_03 >= t^2 - 186 t - 1190. For t >= 193 the right side is at least 193 * 7 - 1190 = 161, so it is larger than 24. By flag_of_toric its slack ideal is not toric.

=== STATEMENTS
* flag_of_toric : Let v be a finite family of points of R^4 with IsPolytope v (convex position, affine span R^4) that is projectively unique and is not a pyramid (no facet contains all vertices but one), and whose slack ideal over C is toric, that is, the kernel of a map x_j -> t^(A_j) with A_j in Z^n into the Laurent polynomial ring over C in n variables, for some n. Then 4 (f_0 + f_3) <= f_03 + 24, where f_0 is the number of the vertices, f_3 the number of the facets and f_03 the number of the pairs of a facet and a vertex on it.
  Reader verdict: FAITHFUL
* slack_not_toric : For every natural number t >= 193 and every family P of points of R^4 that is a polytope P(t, t) in the sense of IsPab t t P, the slack ideal of P over C is not toric. IsPab says: there is a linear isomorphism from the 5-dimensional function space onto R x R^4 whose first coordinate is the linear function H of the construction and which maps the function of each vertex name y to H(y) times (1, P_y).
  Reader verdict: FAITHFUL
-/

/-! # A projectively unique polytope with a toric slack ideal has a graphic slack ideal; so the slack ideals of P(t,t) are not toric

SOURCE. Proposition 12.9 of the paper (label prop:slack). The inclusion T_P ⊆ I_P is a part of Theorem 4.4 of J. Gouveia, A. Macchia, R. R. Thomas, A. Wiebe, Projectively unique polytopes and
toric slack ideals (arXiv 1808.01692v2).

HAND PROOF (not the proof of the source). Let I_P be the kernel of x_p -> t^(A_p), and let S be the slack matrix. For small real s the matrix m_s with the entries S_p exp(A_p . s) is a zero of I_P (`tw_zero`, `eval_shift`), so its (d+2)-minors are 0; it
has the support of S, is positive there, and is near S. (`near_matrix`) Such a matrix is the slack matrix of vectors y_i near (1, v_i) and forms q_F: take d+1 facets R with independent forms and solve a_(R_j)(y_i) = m(R_j, i); the row of F is a combination
of the rows R_j because the bordered minors are 0. By `near_comb` and projective uniqueness m = r_F c_i S. So exp(A_p . s) = r_F c_i for s near 0. An f in T_P is 0 at such points, so the exponential sum of its image in the Laurent ring is 0 near 0, so the
image is 0 (`exp_sum_zero`), and f is in I_P.
FIDELITY. The definitions are those of Library.ComplexSolutions.SlackIdeal. No cited hypothesis.
-/

open MvPolynomial Module Topology PL.U3
open PT4Fin PT4FlagC PT4FlagP
open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)

namespace PL.F2

section near
variable {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ}

theorem exists_vertices (hv : IsPolytope v) : ∃ B : Fin (d + 1) → ι, LinearIndependent ℝ (hom v ∘ B) := by
  obtain ⟨κ, b0, hb0i, hb0s, hb0l⟩ := exists_linearIndependent' ℝ (hom v)
  have : Fintype κ := Fintype.ofInjective b0 hb0i
  have hκ : Fintype.card κ = d + 1 := by
    have h1 := finrank_span_eq_card hb0l
    rw [hb0s, span_of_affine v hv.1, finrank_top, finrank_Eh] at h1
    exact h1.symm
  let e : Fin (d + 1) ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  exact ⟨b0 ∘ e, hb0l.comp e e.injective⟩

theorem exists_facets (hv : IsPolytope v) (h : Fct v → Dual ℝ (Eh d)) (h2 : ∀ F, F.1 = {i | h F (1, v i) = 0}) :
    ∃ R : Fin (d + 1) → Fct v, ∀ y, (∀ j, h (R j) y = 0) → y = 0 := by
  obtain ⟨κ, b0, hb0i, hb0s, hb0l⟩ := exists_linearIndependent' ℝ h
  have hκ : Finite κ := hb0l.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hsep : ∀ y, (∀ j, h (b0 j) y = 0) → y = 0 := fun y hy => forms_separate v (span_of_affine v hv.1) h h2 y fun F => by
    have h3 : h F ∈ Submodule.span ℝ (Set.range (h ∘ b0)) := by rw [hb0s]; exact Submodule.subset_span ⟨F, rfl⟩
    generalize h F = f at h3 ⊢
    induction h3 using Submodule.span_induction with
    | mem f hf => obtain ⟨j, rfl⟩ := hf; exact hy j
    | zero => rfl
    | add f g _ _ h1 h2 => rw [LinearMap.add_apply, h1, h2, add_zero]
    | smul t f _ h1 => rw [LinearMap.smul_apply, h1, smul_zero]
  have c1 : Fintype.card κ ≤ d + 1 := by
    have := hb0l.fintype_card_le_finrank
    rwa [Subspace.dual_finrank_eq, finrank_Eh] at this
  have c2 : d + 1 ≤ Fintype.card κ := by
    have := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.pi fun j => h (b0 j)) (by
      rw [injective_iff_map_eq_zero]
      exact fun y hy => hsep y fun j => congrFun hy j)
    rwa [finrank_Eh, Module.finrank_fintype_fun_eq_card] at this
  let e : Fin (d + 1) ≃ κ := (Fintype.equivFinOfCardEq (le_antisymm c1 c2)).symm
  exact ⟨b0 ∘ e, fun y hy => hsep y fun j => by have := hy (e.symm j); simpa using this⟩

/-- a matrix near the slack matrix, with its signs and with zero (d+2)-minors, is a scaling of it, if v is projectively unique -/
theorem near_matrix (hv : IsPolytope v) (hu : ProjectivelyUnique v) (h : Fct v → Dual ℝ (Eh d))
    (hh : ∀ F i, 0 ≤ h F (1, v i) ∧ (h F (1, v i) = 0 ↔ i ∈ F.1)) :
    ∀ᶠ m in 𝓝 (fun (F : Fct v) (i : ι) => h F (hom v i)), (∀ F i, 0 ≤ m F i ∧ (m F i = 0 ↔ i ∈ F.1)) →
      (∀ (r : Fin (d + 2) → Fct v) (c : Fin (d + 2) → ι), (Matrix.of fun j l => m (r j) (c l)).det = 0) →
      ∃ (c : ι → ℝ) (e : Fct v → ℝ), ∀ F i, m F i = e F * c i * h F (hom v i) := by
  classical
  have hs := span_of_affine v hv.1
  have h2 : ∀ F, F.1 = {i | h F (1, v i) = 0} := fun F => by ext i; exact (hh F i).2.symm
  obtain ⟨R, hR⟩ := exists_facets hv h h2
  obtain ⟨B, hB⟩ := exists_vertices hv
  let Θ : Eh d ≃ₗ[ℝ] (Fin (d + 1) → ℝ) := LinearEquiv.ofInjectiveOfFinrankEq (LinearMap.pi fun j => h (R j))
    (by rw [injective_iff_map_eq_zero]; exact fun y hy => hR y fun j => congrFun hy j) (by rw [finrank_Eh, Module.finrank_fin_fun])
  have hΘ : ∀ y j, Θ y j = h (R j) y := fun y j => rfl
  let y : (Fct v → ι → ℝ) → ι → Eh d := fun m i => Θ.symm fun j => m (R j) i
  have hyc : Continuous y := by
    refine continuous_pi fun i => ?_
    exact (LinearMap.continuous_of_finiteDimensional Θ.symm.toLinearMap).comp (by fun_prop)
  have hy0 : y (fun F i => h F (hom v i)) = hom v := funext fun i => by
    show Θ.symm _ = _
    rw [LinearEquiv.symm_apply_eq]; rfl
  have hyR : ∀ m i j, h (R j) (y m i) = m (R j) i := fun m i j => by
    rw [← hΘ]; show Θ (Θ.symm _) j = _; rw [LinearEquiv.apply_symm_apply]
  let C : (Fct v → ι → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun m => Matrix.of fun j k => m (R j) (B k)
  have hCc : Continuous fun m => (C m).det := by
    refine Continuous.matrix_det ?_
    exact continuous_pi fun j => continuous_pi fun k => by show Continuous fun m : Fct v → ι → ℝ => m (R j) (B k); fun_prop
  -- C m is invertible if and only if the vectors y m (B k) are independent
  have hCy : ∀ m w, (C m).mulVec w = 0 ↔ ∑ k, w k • y m (B k) = 0 := fun m w => by
    rw [← LinearEquiv.map_eq_zero_iff Θ]
    refine Eq.congr_left (funext fun j => ?_)
    rw [hΘ, map_sum]
    show ∑ k, m (R j) (B k) * w k = _
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hyR, smul_eq_mul, mul_comm]
  have hC0 : (C fun F i => h F (hom v i)).det ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h5 := (hCy (fun F i => h F (hom v i)) w).1 hw0
    rw [hy0] at h5
    exact hw (funext (Fintype.linearIndependent_iff.1 hB w h5))
  have ht : Filter.Tendsto y (𝓝 fun F i => h F (hom v i)) (𝓝 (hom v)) := by
    have := hyc.tendsto fun F i => h F (hom v i)
    rwa [hy0] at this
  filter_upwards [ht.eventually (near_comb v hv), hCc.continuousAt.eventually_ne hC0] with m hm hCm hsgn hdet
  let μ : Fct v → Fin (d + 1) → ℝ := fun F => Matrix.vecMul (fun k => m F (B k)) (C m)⁻¹
  have hμ : ∀ F, Matrix.vecMul (μ F) (C m) = fun k => m F (B k) := fun F => by
    show Matrix.vecMul (Matrix.vecMul _ _) _ = _
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hCm), Matrix.vecMul_one]
  let q : Fct v → Dual ℝ (Eh d) := fun F => ∑ j, μ F j • h (R j)
  have hq : ∀ F i, q F (y m i) = m F i := by
    intro F i
    have e1 : q F (y m i) = ∑ j, μ F j * m (R j) i := by
      show (∑ j, μ F j • h (R j)) (y m i) = _
      rw [LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.smul_apply, hyR, smul_eq_mul]
    obtain ⟨l, hl, hl0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 (hdet (Fin.cons F R) (Fin.cons i B))
    have c0 : l 0 * m F i + ∑ j : Fin (d + 1), l j.succ * m (R j) i = 0 := by
      have := congrFun hl0 0
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using this
    have cB : ∀ k, l 0 * m F (B k) + ∑ j : Fin (d + 1), l j.succ * m (R j) (B k) = 0 := fun k => by
      have := congrFun hl0 k.succ
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using this
    have h3 : (l 0 • μ F + fun j => l j.succ) = 0 := by
      refine Matrix.eq_zero_of_vecMul_eq_zero hCm ?_
      rw [Matrix.add_vecMul, Matrix.smul_vecMul, hμ]
      exact funext cB
    have h4 : ∀ j : Fin (d + 1), l j.succ = -(l 0 * μ F j) := fun j => by
      have : l 0 * μ F j + l j.succ = 0 := congrFun h3 j
      linarith
    have h5 : l 0 ≠ 0 := by
      intro h6
      refine hl (funext fun j => ?_)
      refine Fin.cases h6 (fun j => ?_) j
      rw [h4, h6, zero_mul, neg_zero]; rfl
    refine mul_left_cancel₀ h5 ?_
    rw [e1, Finset.mul_sum]
    have h7 : ∑ j : Fin (d + 1), l j.succ * m (R j) i = -∑ j, l 0 * (μ F j * m (R j) i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [h4]; ring
    linarith
  have hli : LinearIndependent ℝ (y m ∘ B) := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    have h1 := (hCy m w).2 hw
    by_contra hc
    exact hCm (Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, fun h0 => hc fun k => congrFun h0 k, h1⟩)
  have hsy : Submodule.span ℝ (Set.range (y m)) = ⊤ := by
    rw [eq_top_iff, ← hli.span_eq_top_of_card_eq_finrank' (by rw [finrank_Eh, Fintype.card_fin])]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨B j, rfl⟩
  obtain ⟨w, k, hw, hwp, hwc⟩ := hm q hsy fun F i => by rw [hq]; exact hsgn F i
  obtain ⟨g, n, hg⟩ := hu ι w hwp (Equiv.refl ι) hwc
  have hyg : ∀ i, y m i = (k i * (n i)⁻¹) • g (hom v i) := fun i => by
    rw [show g (hom v i) = n i • hom w i from (hg i).2, smul_smul, mul_assoc, inv_mul_cancel₀ (hg i).1.ne', mul_one]
    exact (hw i).2
  have hF : ∀ F : Fct v, ∃ c : ℝ, (q F).comp g.toLinearMap = c • h F := fun F => by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ F.1 := by
      by_contra hc
      push Not at hc
      exact F.ne_univ v hs (Set.eq_univ_of_forall hc)
    refine form_unique _ F.2.2 (h F) _ (fun e => hi ((hh F i).2.1 (by rw [e]; rfl))) (zero_on_span v _ _ fun j hj => (hh F j).2.2 hj)
      (zero_on_span v _ _ fun j hj => ?_)
    show q F (g (hom v j)) = 0
    have h1 := (hsgn F j).2.2 hj
    rw [← hq, hyg j, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (mul_pos (hw j).1 (inv_pos.2 (hg j).1)).ne'
  choose e he using hF
  refine ⟨fun i => k i * (n i)⁻¹, e, fun F i => ?_⟩
  have h1 : q F (g (hom v i)) = e F * h F (hom v i) := LinearMap.congr_fun (he F) (hom v i)
  rw [← hq, hyg i, map_smul, h1, smul_eq_mul]; ring

/-- **Projectively unique and toric gives T_P ⊆ I_P.** -/
theorem graph_of_toric (hv : IsPolytope v) (hu : ProjectivelyUnique v) (hT : IsToric (slackIdeal v)) : graphIdeal v ≤ slackIdeal v := by
  classical
  obtain ⟨n, A, hA⟩ := hT
  have hA' : ∀ f, f ∈ slackIdeal v ↔ tw A (fun _ => 1) f = 0 := fun f => by rw [hA]; rfl
  obtain ⟨b, a, hf⟩ := exists_forms v
  let h : Fct v → Dual ℝ (Eh d) := fun F => lin (b F, a F)
  have hval : ∀ F i, h F (1, v i) = b F + ∑ k, a F k * v i k := fun F i => by simp [h, lin_apply]
  have hh : ∀ F i, 0 ≤ h F (1, v i) ∧ (h F (1, v i) = 0 ↔ i ∈ F.1) := fun F i => by rw [hval]; exact hf F i
  let S : NI v → ℂ := fun p => ((h p.1.1 (1, v p.1.2) : ℝ) : ℂ)
  have hS : ∀ f, tw A (fun _ => 1) f = 0 → eval S f = 0 := fun f h1 => by
    have h2 := eval_slackIdeal (cx v) (fun F => cf (b F) (a F)) (fun F i => by rw [cf_cx, ← (hf F i).2]; exact_mod_cast Iff.rfl) f ((hA' f).2 h1)
    have h3 : S = fun p : NI v => cf (b p.1.1) (a p.1.1) ⬝ᵥ cx v p.1.2 := funext fun p => by rw [cf_cx, ← hval]
    rw [h3]; exact h2
  have hzero : ∀ s f, f ∈ slackIdeal v → eval (fun p => S p * chi s (Multiplicative.ofAdd (A p))) f = 0 := fun s f h1 => by
    rw [eval_shift, tw_zero A S hS f ((hA' f).1 h1), map_zero]
  let m : (Fin n → ℝ) → Fct v → ι → ℝ := fun s F i =>
    if hi : i ∉ F.1 then h F (1, v i) * Real.exp (∑ l, (A ⟨(F, i), hi⟩ l : ℝ) * s l) else 0
  have hmc : Continuous m := by
    refine continuous_pi fun F => continuous_pi fun i => ?_
    by_cases hi : i ∉ F.1
    · simp only [m, dite_eq_left hi]; fun_prop
    · simp only [m, dite_eq_right hi]; fun_prop
  have hm0 : m 0 = fun F i => h F (hom v i) := funext fun F => funext fun i => by
    by_cases hi : i ∉ F.1
    · simp only [m, dite_eq_left hi]; simp
    · simp only [m, dite_eq_right hi]; exact ((hh F i).2.2 (not_not.1 hi)).symm
  have ht : Filter.Tendsto m (𝓝 0) (𝓝 fun F i => h F (hom v i)) := by
    have := hmc.tendsto 0
    rwa [hm0] at this
  have hev := ht.eventually (near_matrix hv hu h hh)
  intro f hfG
  rw [hA']
  refine exp_sum_zero _ (hev.mono fun s hs => ?_)
  obtain ⟨c, e, hce⟩ := hs (fun F i => by
    by_cases hi : i ∉ F.1
    · simp only [m, dite_eq_left hi]
      have h1 : 0 < h F (1, v i) := lt_of_le_of_ne (hh F i).1 fun e => hi ((hh F i).2.1 e.symm)
      have h2 := mul_pos h1 (Real.exp_pos (∑ l, (A ⟨(F, i), hi⟩ l : ℝ) * s l))
      exact ⟨h2.le, iff_of_false h2.ne' hi⟩
    · simp only [m, dite_eq_right hi]
      exact ⟨le_rfl, iff_of_true trivial (not_not.1 hi)⟩) (fun r c => by
    have h1 : ((symSlack v).submatrix r c).det ∈ slackIdeal v := ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨r, c, rfl⟩⟩
    have h2 := hzero s _ h1
    rw [RingHom.map_det] at h2
    have h3 : (eval fun p => S p * chi s (Multiplicative.ofAdd (A p))).mapMatrix ((symSlack v).submatrix r c) =
        Complex.ofRealHom.mapMatrix (Matrix.of fun j l => m s (r j) (c l)) := by
      ext j l
      show eval _ (symSlack v (r j) (c l)) = ((m s (r j) (c l) : ℝ) : ℂ)
      by_cases hi : c l ∉ (r j).1
      · simp only [symSlack, m, dite_eq_left hi, eval_X, S, Complex.ofReal_mul]; rfl
      · simp only [symSlack, m, dite_eq_right hi, map_zero, Complex.ofReal_zero]
    rw [h3, ← RingHom.map_det] at h2
    exact Complex.ofReal_injective (h2.trans Complex.ofReal_zero.symm))
  have h4 : (fun p : NI v => (1 : ℂ) * chi s (Multiplicative.ofAdd (A p))) = fun p => eval (Sum.elim (fun i => (c i : ℂ)) fun F => (e F : ℂ))
      (X (.inl p.1.2) * X (.inr p.1.1) : MvPolynomial (ι ⊕ Fct v) ℂ) := funext fun p => by
    obtain ⟨⟨F, i⟩, hi⟩ := p
    have h1 := hce F i
    simp only [m, dite_eq_left hi] at h1
    have h2 : h F (1, v i) ≠ 0 := fun e => hi ((hh F i).2.1 e)
    have h3 : Real.exp (∑ l, (A ⟨(F, i), hi⟩ l : ℝ) * s l) = c i * e F := mul_left_cancel₀ h2 (h1.trans (by ring))
    rw [one_mul, map_mul, eval_X, eval_X]
    show ((Real.exp (∑ l, (A ⟨(F, i), hi⟩ l : ℝ) * s l) : ℝ) : ℂ) = (c i : ℂ) * (e F : ℂ)
    rw [h3, Complex.ofReal_mul]
  rw [← eval_shift, h4]
  have h5 : graphMap v f = 0 := hfG
  have h6 : (aeval (fun p : NI v => eval (Sum.elim (fun i => (c i : ℂ)) fun F => (e F : ℂ)) (X (.inl p.1.2) * X (.inr p.1.1) : MvPolynomial (ι ⊕ Fct v) ℂ)) :
      MvPolynomial (NI v) ℂ →ₐ[ℂ] ℂ) = (aeval (Sum.elim (fun i => (c i : ℂ)) fun F => (e F : ℂ))).comp (graphMap v) := by
    apply MvPolynomial.algHom_ext
    intro p
    rw [aeval_X, AlgHom.comp_apply, graphMap, aeval_X, aeval_eq_eval]
  have h7 := AlgHom.congr_fun h6 f
  rw [AlgHom.comp_apply, h5, map_zero, aeval_eq_eval] at h7
  exact h7

end near

/-- **A toric slack ideal forces the flag inequality.** A projectively unique 4-polytope that is not a pyramid and has a toric slack ideal satisfies 4 (f0 + f3) - f03 <= 24. -/
theorem flag_of_toric {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hu : ProjectivelyUnique v) (hnp : ¬ IsPyramid v) (hT : IsToric (slackIdeal v)) :
    4 * (Fintype.card ι + Nat.card (Fct v)) ≤ Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + 24 :=
  flag_of_graph v hv hnp (graph_of_toric hv hu hT)

/-- **The slack ideals of P(t,t), t >= 193, are not toric** (no cited hypothesis). -/
theorem slack_not_toric (t : ℕ) (ht : 193 ≤ t) (P : NmP t t → Fin 4 → ℝ) (hP : IsPab t t P) : ¬ IsToric (slackIdeal P) := by
  intro hI
  obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := (printed_Pab t t).2 P hP
  obtain ⟨hN, hE⟩ := counts t P hP
  have : Finite (NmP t t) := Nat.finite_of_card_ne_zero (by rw [hN]; omega)
  have := Fintype.ofFinite (NmP t t)
  have h4 := flag_of_toric P h1 h2 h3 hI
  rw [← Nat.card_eq_fintype_card] at h4
  have h5 : (24 : ℤ) < (t : ℤ) ^ 2 - 186 * t - 1190 := by
    have : (193 : ℤ) ≤ t := by exact_mod_cast ht
    nlinarith
  omega

end PL.F2

#print axioms PL.F2.near_matrix
#print axioms PL.F2.graph_of_toric
#print axioms PL.F2.slack_not_toric
