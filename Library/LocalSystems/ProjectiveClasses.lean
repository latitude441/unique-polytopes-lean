/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Surjectivity
public import Library.LocalStructure.Lifts
public import Library.GridLayout.Completion

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Realizations over a local ring and projective maps

HAND PROOF. Let g(1, v_i) = k_i (1, w_σ(i)) with k_i > 0. The matrix M of the inverse of g over ℝ maps (1, w_σ(i)) to a positive multiple of (1, v_i), so it maps the residues of an A-realization X of w to positive multiples of (1, v_i).
The map σ is an isomorphism of the face lattices, so for a facet Z of v there is a form α for the facet σ(Z) of w, and α M⁻¹ is a form for Z. Hence i ↦ M X_σ(i) is an A-realization of v.
A linear bijection with matrix M over ℝ is a linear bijection over A, so equivalent families go to equivalent families.
A form: if four real vectors and φ ≠ 0 are such that φ is 0 at the four vectors, and only the multiples of φ are 0 at them, then the matrix with the four vectors and φ as rows is invertible. So for vectors over A with these residues there is a form over A with the residue φ that is 0 at them.

FIDELITY. `AReal`, `Eqv` are the definitions of A-realizations and of their equivalence. -/

open scoped Matrix
open Module PT4.Red PT4.LocSch PT4.PapLay

namespace PT4.LocSys

variable {A : Type} [CommRing A] [Algebra ℝ A] {n : ℕ}

theorem dot_vecMul (α x : Fin n → A) (M N : Matrix (Fin n) (Fin n) ℝ) (h : N * M = 1) : (α ᵥ* N.map (algebraMap ℝ A)) ⬝ᵥ (M.map (algebraMap ℝ A) *ᵥ x) = α ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]

/-- a real invertible matrix gives an equivalent family -/
theorem eqv_mat (L : Loc A) {V : Type} {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ} (h : M * N = 1) (X : V → Fin n → A) : Eqv L X fun i => M.map (algebraMap ℝ A) *ᵥ X i := by
  have u : IsUnit (M.map (algebraMap ℝ A)).det := by
    have : (M.map (algebraMap ℝ A)).det * (N.map (algebraMap ℝ A)).det = 1 := by rw [← Matrix.det_mul, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_one]
    exact IsUnit.of_mul_eq_one _ this
  exact ⟨glm _ u, fun _ => 1, fun i => ⟨by simp, by rw [glm_apply, one_smul]⟩⟩

theorem eqv_comp {L : Loc A} {V W : Type} {n : ℕ} {X Y : W → Fin n → A} (e : Eqv L X Y) (σ : V → W) : Eqv L (X ∘ σ) (Y ∘ σ) := by
  obtain ⟨g, u, h⟩ := e
  exact ⟨g, fun i => u (σ i), fun i => h (σ i)⟩

/-- the matrix of a projective isomorphism maps A-realizations to A-realizations -/
theorem areal_proj {V W : Type} {d : ℕ} {v : V → Fin d → ℝ} {w : W → Fin d → ℝ} {σ : V ≃ W} (h : PU6.IsProjIso v w σ) :
    ∃ M N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, M * N = 1 ∧ N * M = 1 ∧ ∀ {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) (X : W → Fin (d + 1) → A), AReal L w X →
      AReal L v fun i => M.map (algebraMap ℝ A) *ᵥ X (σ i) := by
  have cb := proj_comb h
  obtain ⟨g, k, hk⟩ := h
  have cu : ∀ x : Fin (d + 1) → ℝ, consL d (unconsL d x) = x := fun x => by
    show (Fin.cons (x 0) (Fin.tail x) : Fin (d + 1) → ℝ) = x
    simp
  let M := LinearMap.toMatrix' (consL d ∘ₗ g.symm.toLinearMap ∘ₗ unconsL d)
  let N := LinearMap.toMatrix' (consL d ∘ₗ g.toLinearMap ∘ₗ unconsL d)
  have MN : M * N = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1; refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, uncons_cons, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, cu, LinearMap.id_apply]
  have hz' : ∀ {d : ℕ} (x : Fin d → ℝ), hz x = consL d (1, x) := fun x => rfl
  have Mh : ∀ i, M *ᵥ hz (w (σ i)) = (k i)⁻¹ • hz (v i) := fun i => by
    rw [LinearMap.toMatrix'_mulVec, hz', hz', LinearMap.comp_apply, LinearMap.comp_apply, uncons_cons, ← map_smul]
    congr 1
    rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq, map_smul, (hk i).2, smul_smul, inv_mul_cancel₀ (hk i).1.ne', one_smul]
  refine ⟨M, N, MN, mul_eq_one_comm.1 MN, fun {A} _ _ L X hX => ⟨fun i => ?_, fun Z hZ => ?_⟩⟩
  · obtain ⟨ρ, r0, r1⟩ := hX.res (σ i)
    exact ⟨ρ * (k i)⁻¹, mul_pos r0 (inv_pos.2 (hk i).1), by rw [pv_mulVec, r1, Matrix.mulVec_smul, Mh, smul_smul]⟩
  · have fac : PT4.Nil.IsFacet w (σ '' Z) := by
      refine ⟨(cb Z).1 hZ.1, fun e => hZ.2.1 (Set.eq_univ_of_forall fun i => ?_), fun Z' h1 h2 => ?_⟩
      · have : σ i ∈ σ '' Z := by rw [e]; trivial
        obtain ⟨j, hj, ej⟩ := this
        rwa [← σ.injective ej]
      · have e : σ '' (σ ⁻¹' Z') = Z' := Set.image_preimage_eq _ σ.surjective
        rcases hZ.2.2 (σ ⁻¹' Z') ((cb _).2 (by rw [e]; exact h1)) (Set.image_subset_iff.1 h2) with q | q
        · left; rw [← q, e]
        · right; rw [← e, q, Set.image_univ, σ.surjective.range_eq]
    obtain ⟨α, a1, a2, a3⟩ := hX.fac _ fac
    have val : ∀ i, L.pv (α ᵥ* N.map (algebraMap ℝ A)) ⬝ᵥ hz (v i) = k i * (L.pv α ⬝ᵥ hz (w (σ i))) := fun i => by
      have e : hz (v i) = k i • (M *ᵥ hz (w (σ i))) := by rw [Mh, smul_smul, mul_inv_cancel₀ (hk i).1.ne', one_smul]
      rw [PT4.LocSch.pv_vecMul, e, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, mul_eq_one_comm.1 MN, Matrix.vecMul_one]
    refine ⟨α ᵥ* N.map (algebraMap ℝ A), fun i => ?_, fun i => ?_, fun i hi => ?_⟩
    · rw [val]; exact mul_nonneg (hk i).1.le (a1 _)
    · rw [val, mul_eq_zero, or_iff_right (hk i).1.ne', a2]; exact σ.injective.mem_set_image
    · rw [dot_vecMul _ _ _ _ (mul_eq_one_comm.1 MN)]; exact a3 _ (Set.mem_image_of_mem σ hi)

/-- four vectors over A with the right residues have a form with the given residue -/
theorem form_four (L : Loc A) {φ : Fin 5 → ℝ} (h0 : φ ≠ 0) {y : Fin 4 → Fin 5 → ℝ} (h1 : ∀ j, φ ⬝ᵥ y j = 0) (h2 : ∀ x : Fin 5 → ℝ, (∀ j, x ⬝ᵥ y j = 0) → ∃ c : ℝ, x = c • φ)
    {X : Fin 4 → Fin 5 → A} (hX : ∀ j, L.pv (X j) = y j) : ∃ β : Fin 5 → A, L.pv β = φ ∧ ∀ j, β ⬝ᵥ X j = 0 := by
  have pp : φ ⬝ᵥ φ ≠ 0 := fun e => h0 (dotProduct_self_eq_zero.1 e)
  let M : Matrix (Fin 5) (Fin 5) A := Fin.cons (fun k => algebraMap ℝ A (φ k)) X
  let R : Matrix (Fin 5) (Fin 5) ℝ := Fin.cons φ y
  have MR : M.map L.π = R := by
    ext i k
    refine Fin.cases ?_ (fun j => ?_) i
    · show L.π (algebraMap ℝ A (φ k)) = φ k; simp
    · exact congrFun (hX j) k
  have inj : ∀ x, R *ᵥ x = 0 → x = 0 := fun x hx => by
    obtain ⟨c, rfl⟩ := h2 x fun j => by rw [dotProduct_comm]; exact congrFun hx j.succ
    have k : φ ⬝ᵥ (c • φ) = 0 := congrFun hx 0
    rw [dotProduct_smul, smul_eq_mul] at k
    rw [(mul_eq_zero.1 k).resolve_right pp, zero_smul]
  have dR : R.det ≠ 0 := fun e => by
    obtain ⟨x, x0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 e
    exact x0 (inj x hx)
  have dM : IsUnit M.det := det_unit L M (by rw [MR]; exact dR)
  let b : Fin 5 → A := Fin.cons (algebraMap ℝ A (φ ⬝ᵥ φ)) fun _ => 0
  have e : M *ᵥ (M⁻¹ *ᵥ b) = b := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ dM, Matrix.one_mulVec]
  refine ⟨M⁻¹ *ᵥ b, ?_, fun j => by rw [dotProduct_comm]; exact congrFun e j.succ⟩
  refine sub_eq_zero.1 (inj _ ?_)
  rw [Matrix.mulVec_sub, sub_eq_zero, ← MR, ← pv_mulVecA, e, MR]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · show L.π (algebraMap ℝ A (φ ⬝ᵥ φ)) = φ ⬝ᵥ φ
    simp
  · show L.π 0 = y j ⬝ᵥ φ
    rw [map_zero, dotProduct_comm, h1]

/-- the forms that are 0 at the vertices of a facet are the multiples of its form -/
theorem facet_form {V : Type} [Finite V] {p : V → Fin 4 → ℝ} (sp : ∀ x : Fin 5 → ℝ, (∀ i, x ⬝ᵥ hz (p i) = 0) → x = 0) {Z : Set V} (hZ : PT4.Nil.IsFacet p Z) :
    ∃ φ : Fin 5 → ℝ, φ ≠ 0 ∧ (∀ i, 0 ≤ φ ⬝ᵥ hz (p i)) ∧ (∀ i, φ ⬝ᵥ hz (p i) = 0 ↔ i ∈ Z) ∧ ∀ x : Fin 5 → ℝ, (∀ i ∈ Z, x ⬝ᵥ hz (p i) = 0) → ∃ c : ℝ, x = c • φ := by
  classical
  obtain ⟨⟨b, a, h1, h2⟩, h3, h4⟩ := hZ
  let φ : Fin 5 → ℝ := Fin.cons b a
  have val : ∀ i, φ ⬝ᵥ hz (p i) = b + ∑ k, a k * p i k := fun i => by rw [hz, cdot, mul_one]
  have z : ∀ i, φ ⬝ᵥ hz (p i) = 0 ↔ i ∈ Z := fun i => by rw [val, h2]; rfl
  have nn : ∀ i, 0 ≤ φ ⬝ᵥ hz (p i) := fun i => by rw [val]; exact h1 i
  have n0 : φ ≠ 0 := fun e => h3 (Set.eq_univ_of_forall fun i => (z i).1 (by rw [e, zero_dotProduct]))
  refine ⟨φ, n0, nn, z, fun x hx => ?_⟩
  haveI := Fintype.ofFinite V
  -- a small move of φ in the direction x
  by_contra no
  obtain ⟨i0, hi0⟩ : ∃ i, i ∉ Z := by by_contra q; push Not at q; exact h3 (Set.eq_univ_of_forall q)
  have p0 : ∀ i, i ∉ Z → 0 < φ ⬝ᵥ hz (p i) := fun i hi => lt_of_le_of_ne (nn i) fun e => hi ((z i).1 e.symm)
  have main : ∀ x : Fin 5 → ℝ, (∀ i ∈ Z, x ⬝ᵥ hz (p i) = 0) → (∃ i, i ∉ Z ∧ 0 < x ⬝ᵥ hz (p i)) → ∃ c : ℝ, x = c • φ := by
    intro x hx ⟨i1, m1, m2⟩
    let S := Finset.univ.filter fun i => i ∉ Z ∧ 0 < x ⬝ᵥ hz (p i)
    have hS : S.Nonempty := ⟨i1, by simp [S, m1, m2]⟩
    obtain ⟨m, hm, mn⟩ := S.exists_min_image (fun i => (φ ⬝ᵥ hz (p i)) / (x ⬝ᵥ hz (p i))) hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm mn
    set c := (φ ⬝ᵥ hz (p m)) / (x ⬝ᵥ hz (p m)) with hc
    have c0 : 0 < c := div_pos (p0 m hm.1) hm.2
    let ψ : Fin 5 → ℝ := φ - c • x
    have vψ : ∀ i, ψ ⬝ᵥ hz (p i) = φ ⬝ᵥ hz (p i) - c * (x ⬝ᵥ hz (p i)) := fun i => by simp only [ψ, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have ψ0 : ∀ i, 0 ≤ ψ ⬝ᵥ hz (p i) := fun i => by
      rw [vψ]
      by_cases hi : i ∈ Z
      · rw [hx i hi, (z i).2 hi]; simp
      · rcases le_or_gt (x ⬝ᵥ hz (p i)) 0 with q | q
        · nlinarith [nn i, mul_nonneg c0.le (neg_nonneg.2 q)]
        · have := mn i ⟨hi, q⟩
          rw [le_div_iff₀ q] at this; linarith
    have ψe : ψ = Fin.cons (ψ 0) (Fin.tail ψ) := (Fin.cons_self_tail ψ).symm
    have face : PU6.IsFace p {i | ψ ⬝ᵥ hz (p i) = 0} := ⟨ψ 0, Fin.tail ψ, fun i => by have := ψ0 i; rw [ψe, hz, cdot, mul_one] at this; exact this, by
      ext i; show ψ ⬝ᵥ hz (p i) = 0 ↔ _
      conv_lhs => rw [ψe, hz, cdot, mul_one]
      rfl⟩
    rcases h4 _ face (fun i hi => by show ψ ⬝ᵥ hz (p i) = 0; rw [vψ, hx i hi, (z i).2 hi]; simp) with q | q
    · exfalso; apply hm.1; rw [← q]; show ψ ⬝ᵥ hz (p m) = 0
      rw [vψ, hc, div_mul_cancel₀ _ hm.2.ne', sub_self]
    · have := sp ψ fun i => by have : i ∈ {i | ψ ⬝ᵥ hz (p i) = 0} := by rw [q]; trivial
                               exact this
      refine ⟨c⁻¹, ?_⟩
      have e : φ = c • x := sub_eq_zero.1 this
      rw [e, smul_smul, inv_mul_cancel₀ c0.ne', one_smul]
  by_cases h : ∃ i, i ∉ Z ∧ x ⬝ᵥ hz (p i) ≠ 0
  · obtain ⟨i, hi, hn⟩ := h
    rcases lt_or_gt_of_ne hn with q | q
    · obtain ⟨c, hc⟩ := main (-x) (fun i hi => by rw [neg_dotProduct, hx i hi, neg_zero]) ⟨i, hi, by rw [neg_dotProduct]; linarith⟩
      exact no ⟨-c, by rw [neg_smul, ← hc, neg_neg]⟩
    · exact no (main x hx ⟨i, hi, q⟩)
  · push Not at h
    exact no ⟨0, by rw [zero_smul]; exact sp x fun i => by by_cases hi : i ∈ Z; exacts [hx i hi, h i hi]⟩

end PT4.LocSys
