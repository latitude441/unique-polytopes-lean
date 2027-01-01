/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridForms.FiveVertices
public import Library.GridForms.Host

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 12.5 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

Objects. a and b are natural numbers. The columns are 0, 1, ..., 17a + 101 and the rows are 0, 1, ..., 14b + 101. CCab is the set of caps (functions F(x,z) = la (x - c)^2 + mu (z - d)^2 - rho) that consists of the caps of the host for N_1 = 17a + 1, M_1 = 14b + 1 without extra columns, and of the six caps R1, R2, R3, R4, W1, W2 in each of the ab copies, the copy (i, j) being the translate by (12 + 17i, 6 + 14j). The functions v_t (one for each side t, t+1 of the column polygon), u_r (the same for rows) and the caps are the vertices; vec8 gives their coefficient vectors in R^5 in the basis 1, x, x^2, z, z^2, and fn is the function of a vector. IsModel ... P says that P gives a polytope in R^4 with these vertices, that one linear bijection R^5 -> R x R^4 sends the vector of each vertex y to a positive multiple of (1, P(y)), and that each open cell (a cell where no cap is negative) defines a facet whose vertices are the functions with the value 0 there. A facet is a face whose vertices span an affine space of dimension 3. For nu = 1..7 the point s_nu = (k + tau, l) is inside the grid edge from (k, l) to (k+1, l), and F[s_nu] = (1 - tau) F(k, l) + tau F(k+1, l). The seven triples (k, tau, l) before the translation are (0, 2/20, 0), (-2, 5/20, 3), (1, 8/20, 4), (1, 18/20, 0), (-2, 4/20, 1), (-2, 12/20, 4), (-1, 18/20, 5), and the two caps with the value 0 there are W1, W2 for nu = 1, 2, 3; R3, W1 for 4; R4, W1 for 5; R1, W2 for 6; R2, W2 for 7.

range_cap and ren_vec. The polytope P(a,b) was first built with a different naming of its vertices. The set of all its caps is CCab (range_cap: both sides consist of the host caps and the caps of the copies). The caps are different from each other, so there is a bijection ren of the names, and it does not change the coefficient vector (ren_vec): for v_t and u_r the names are the same, and for a cap the name is replaced by the cap itself.

acn_isModel. P(a,b) is a polytope (acnode_family), one linear bijection takes the coefficient vectors to positive multiples of its vertices (acn_model), and each open cell gives a facet (facet8). After the renaming these are the three parts of IsModel.

lemma_12_5_P. Let P be any polytope as in IsModel. Let e = s_nu in the copy (i, j). The form F -> F[e] is a combination with positive coefficients 1 - tau and tau of two values at neighbouring cells. The functions v_t and u_r are non-negative at all cells; so they are non-negative at e, and the value is 0 only if both cell values are 0, which holds exactly for v_k, u_{l-1} and u_l. The caps of the host and of the other copies are positive at both cells. For the six caps of the copy (i, j) the values at e are given by an integer table: they are non-negative and 0 exactly for the two named caps. This proves the first and the third statement; the five names are different, which gives the number 5 (five_gen, five). For the second statement: by the linear bijection in IsModel a linear form on the space of the functions that is non-negative at the vertices defines a face of P. The five functions span a space of dimension 4: v_k, u_{l-1}, u_l are independent and have equal values at the two cells (k, l) and (k+1, l); a cap that is 0 at e and not at both cells does not have this property; and the two caps give, together with the first three, a space of dimension 4, the kernel of the form. So the affine dimension of the face is 3, and the face is a facet (facet_ren).

=== STATEMENTS
* range_cap : For natural numbers a, b (0 is allowed): the set of the values of the cap function of the layout with N_1 = 17a+1, M_1 = 14b+1, no extra columns and the 6ab caps of the copies is CCab(a,b), the union of the host caps C_0(17a+1, 14b+1, empty set) and the set of the caps of the copies.
  Reader verdict: FAITHFUL
* ren_vec : For natural numbers a, b and each vertex name v of P(a,b): the coefficient vector in R^5 of the renamed vertex ren(v), computed for the column list, the row list and the cap set CCab(a,b), is equal to the coefficient vector of v in the first naming.
  Reader verdict: FAITHFUL
* lemma_12_5_P : Let a, b be natural numbers and P a family of points of R^4, indexed by the vertex names for the columns 0..17a+101, the rows 0..14b+101 and the cap set CCab(a,b), with IsModel (P is a polytope with these vertices, one linear bijection R^5 -> R x R^4 maps the coefficient vector of each vertex y to a positive multiple of (1, P(y)), and each open cell defines a facet given by the functions that vanish there). Let i < a, j < b, and let nu be one of the seven indices; put k = 12 + 17i + k_nu, l = 6 + 14j + l_nu, tau = tau_nu as in the table in the proof. Then: (1) (1 - tau) F(k, l) + tau F(k+1, l) >= 0 for the function F of every vertex; (2) the set of the vertices where this value is 0 is a facet of P (a face whose points span an affine space of dimension 3); (3) this set is {v_k, u_{l-1}, u_l, and the two caps of the copy (i, j) with the value 0 at s_nu}, where the indices of v and u are read modulo the number of columns and rows; (4) it has exactly 5 elements.
  Reader verdict: FAITHFUL
* acn_isModel : For all natural numbers a, b the polytope P(a,b), with its vertices renamed by the inverse of ren, satisfies IsModel for the columns 0..17a+101, the rows 0..14b+101 and the cap set CCab(a,b).
  Reader verdict: FAITHFUL
-/

open Module PT4.Red PT4.Arith PT4.Acn

namespace PT4.PapForm

section
variable (a b : ℕ)

/-- the set C of caps of P(a,b) -/
noncomputable def CCab : Set Ell := C0 (17 * a + 1) (14 * b + 1) ∅ ∪ Set.range (gad a b)

theorem qx_empty {N1 M1 u : ℕ} (hu : u ≤ N1 + 99) : qx N1 M1 (col N1 ∅ u) = PC (N1 + (∅ : Finset ℝ).card) M1 u := by
  rw [col0 (by simp only [nn, Finset.card_empty]; omega), qx_nat, Finset.card_empty, add_zero]

theorem capP_empty {N1 M1 : ℕ} {c : Ix0} (o : c.Ok N1 M1 (∅ : Finset ℝ).card) : capP N1 M1 ∅ c = cap0 N1 M1 ∅ c := by
  cases c with
  | cdom u s => simp only [capP, cap0, Dcol, qx_empty (M1 := M1) (u := u) (by have := o.2; simp only [Finset.card_empty] at this; omega), ← Nat.add_assoc]
  | _ => rfl

theorem range_cap : Set.range (cap (17 * a + 1) (14 * b + 1) ∅ (gad a b)) = CCab a b := by
  have mem := mem_C0 (N1 := 17 * a + 1) (M1 := 14 * b + 1) (Y := ∅) (good0 _) (by omega)
  ext w
  constructor
  · rintro ⟨g | c, rfl⟩
    · exact .inr ⟨g, rfl⟩
    · exact .inl ((mem _).2 ⟨c.1, c.2, (capP_empty c.2).symm⟩)
  · rintro (h | ⟨g, rfl⟩)
    · obtain ⟨c, o, rfl⟩ := (mem w).1 h
      exact ⟨.inr ⟨c, o⟩, (capP_empty o).symm⟩
    · exact ⟨.inl g, rfl⟩

theorem cap_injective : Function.Injective (cap (17 * a + 1) (14 * b + 1) ∅ (gad a b)) := by
  intro c c' h
  have : acn a b (.inr (.inr c)) = acn a b (.inr (.inr c')) := by
    funext k
    simp only [acn, pol, vec, h]
  exact Sum.inr.inj (Sum.inr.inj ((acnode_family a b).1.2.injective this))

/-- the caps in the list and the set C -/
noncomputable def capE : Kap (Gi a b) (17 * a + 1) (14 * b + 1) ∅ ≃ CCab a b :=
  Equiv.ofBijective (fun c => ⟨cap (17 * a + 1) (14 * b + 1) ∅ (gad a b) c, by rw [← range_cap]; exact ⟨c, rfl⟩⟩)
    ⟨fun c c' h => cap_injective a b (congrArg Subtype.val h), fun w => by
      obtain ⟨c, hc⟩ : w.1 ∈ Set.range (cap (17 * a + 1) (14 * b + 1) ∅ (gad a b)) := by rw [range_cap]; exact w.2
      exact ⟨c, Subtype.ext hc⟩⟩

/-- the names in this file and the names of Lemma 8.1 -/
noncomputable def ren : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅ ≃ Nm (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (CCab a b) := Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (capE a b))

theorem ren_vec (v : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) : vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) (ren a b v) = vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v := by
  rcases v with t | r | c <;> rfl

theorem facet_ren {ι κ : Type} {p : κ → Fin 4 → ℝ} (e : ι ≃ κ) {Z : Set κ} (h : IsFacet (p ∘ e) (e ⁻¹' Z)) : IsFacet p Z := by
  obtain ⟨⟨b, a, h1, h2⟩, h3⟩ := h
  refine ⟨⟨b, a, fun i => ?_, ?_⟩, ?_⟩
  · have := h1 (e.symm i); simpa using this
  · ext i
    have : e.symm i ∈ e ⁻¹' Z ↔ e.symm i ∈ {i | b + ∑ k, a k * (p ∘ e) i k = 0} := by rw [h2]
    simpa using this
  · rwa [Set.image_comp, Set.image_preimage_eq _ e.surjective] at h3

/-- a cap of the copy (i,j) as an element of C -/
noncomputable def cpy {a b : ℕ} (i : Fin a) (j : Fin b) (κ : Fin 6) : CCab a b := ⟨gad a b (i, j, κ), .inr ⟨_, rfl⟩⟩

/-- LEMMA 12.5, printed form: P is any polytope as in Lemma 8.1 for the columns 0, .., 17a+101, the rows 0, .., 14b+101 and the caps C -/
theorem lemma_12_5_P {P : Nm (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (CCab a b) → Fin 4 → ℝ} (hP : IsModel (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) P) (i : Fin a) (j : Fin b) (ν : Fin 7) :
    -- the form is >= 0 at all vertices
    (∀ y, 0 ≤ edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y))) ∧
    -- its zeros are the vertices of a facet
    IsFacet P {y | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y)) = 0} ∧
    -- the vertices are v_k, u_(l-1), u_l and the two caps of the copy with the value 0 at s_nu
    {y | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y)) = 0} =
      {.inl ((kC i ν : ℤ) : ZMod _), .inr (.inl ((lC j ν - 1 : ℤ) : ZMod _)), .inr (.inl ((lC j ν : ℤ) : ZMod _)), .inr (.inr (cpy i j (z1 ν))), .inr (.inr (cpy i j (z2 ν)))} ∧
    -- exactly five
    {y | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y)) = 0}.ncard = 5 := by
  obtain ⟨-, ⟨Θ, l, hΘ⟩, -⟩ := hP
  obtain ⟨h1, h2, h3, h4⟩ := five_gen a b (P ∘ ren a b) Θ.symm (fun v => l (ren a b v)) (fun v => (hΘ _).1) (fun v => by
    rw [← ren_vec, ← map_smul, LinearEquiv.eq_symm_apply]; exact (hΘ _).2) i j ν
  have pre : ren a b ⁻¹' {y | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y)) = 0} =
      {v | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v)) = 0} := by
    ext v
    show edgeVal _ _ _ (fn (vec8 _ _ _ _ _ (ren a b v))) = 0 ↔ _
    rw [ren_vec]; rfl
  have im : {y | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y)) = 0} =
      ren a b '' {v | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v)) = 0} := by
    rw [← pre, Set.image_preimage_eq _ (ren a b).surjective]
  refine ⟨fun y => ?_, facet_ren (ren a b) (by rw [pre]; exact h2), ?_, ?_⟩
  · have := h1 ((ren a b).symm y)
    rwa [← ren_vec, Equiv.apply_symm_apply] at this
  · rw [im, h3, five]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  · rw [im, Set.ncard_image_of_injective _ (ren a b).injective, h4]

/-- P(a,b) exists: the polytope with the names of Lemma 8.1 is a polytope as in Lemma 8.1 -/
theorem acn_isModel : IsModel (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) (acn a b ∘ (ren a b).symm) := by
  obtain ⟨Θ, l, h⟩ := acn_model a b
  have hg := good0 (17 * a + 1)
  have hx : ∀ s t, s < t → t < nn (17 * a + 1) ∅ → col (17 * a + 1) ∅ s < col (17 * a + 1) ∅ t := fun s t h h' => col_mono hg h h'
  have hz : ∀ s t, s < t → t < mm (14 * b + 1) → row s < row t := fun s t h _ => by unfold row; exact_mod_cast h
  have ch : ∀ y, vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y = l ((ren a b).symm y) • Θ (1, (acn a b ∘ (ren a b).symm) y) := fun y => by
    have := (h ((ren a b).symm y)).2
    rwa [← ren_vec, Equiv.apply_symm_apply] at this
  refine ⟨⟨?_, ?_⟩, ⟨Θ.symm, fun y => l ((ren a b).symm y), fun y => ⟨(h _).1, ?_⟩⟩, fun t r o => facet8 (by simp only [nn]; omega) (by simp only [mm]; omega) hx hz Θ _ _ (fun y => (h _).1) ch t r o⟩
  · rw [(ren a b).symm.surjective.range_comp]; exact (acnode_family a b).1.1
  · exact (acnode_family a b).1.2.comp_embedding (ren a b).symm.toEmbedding
  · rw [ch y, LinearEquiv.symm_apply_eq, map_smul]

end

end PT4.PapForm

#print axioms PT4.PapForm.lemma_12_5_P
#print axioms PT4.PapForm.acn_isModel
