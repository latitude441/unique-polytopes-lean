/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagInequality.Main
public import Library.Universal.Imp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Section 12, after Definition 12.1: isolated over the complex numbers does not change under a projective image.

HAND PROOF. Let the linear bijection `G` (real, so also complex) take `x_i` to `k_i y_{σ(i)}` with `k_i > 0`. It takes facets to facets, and `A_F ∘ G⁻¹` are the forms of the facets of the
image. Let `h` be the polynomial for `P`. For a complex system `(y', A')` of the image, `(k_i G⁻¹ y'_{σ(i)}, A'_F ∘ G)` is a complex system of `P`, and its coordinates are linear in those
of `(y', A')`. Let `h'` be `h` at this system. It is a polynomial, and at the system of the image itself it is the value of `h` at the system of `P`, which is not 0. If `h' ≠ 0` at
`(y', A')`, then the system of `P` is equivalent to that of `P` itself by a map `g`, and `G g G⁻¹` is an equivalence for the image.

FIDELITY. Printed: "It does not change if we replace $P$ by a projective image." Lean (`isolated_of_proj`): if a projective map takes the vertices `v` to the vertices `w` (`IsProjIso v w σ`)
and `v` is `ComplexIsolated`, then `w` is `ComplexIsolated`. The sentence before it, "The definition refers to the realization $P$, not only to its type", explains
the definition and makes no claim.

Fidelity (verdict of a reader who did not write the file): `isolated_of_proj` STRONGER: every dimension `d`. One direction, for all pairs, gives both, since the inverse of a projective map is projective.
-/

namespace UniquePolytopes.Text
open Module PT4Fin PT4FlagP PT4FlagC Matrix MvPolynomial

section
variable {ι κ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} {σ : ι ≃ κ}

/-- `(1, v i)` as a vector with `d + 1` coordinates -/
def hx (v : ι → Fin d → ℝ) (i : ι) : Fin (d + 1) → ℝ := Fin.cons 1 (v i)

/-- a projective map as a pair of inverse matrices -/
theorem matrices (h : PU6.IsProjIso v w σ) : ∃ (M N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (k : ι → ℝ), M * N = 1 ∧ N * M = 1 ∧
    ∀ i, 0 < k i ∧ M *ᵥ hx v i = k i • hx w (σ i) := by
  obtain ⟨g, k, h⟩ := h
  let e : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) := Fin.consLinearEquiv ℝ (fun _ : Fin (d + 1) => ℝ)
  let G := (e.symm.trans g).trans e
  have he : ∀ i, e (1, v i) = hx v i := fun _ => rfl
  have he' : ∀ j, e (1, w j) = hx w j := fun _ => rfl
  refine ⟨LinearMap.toMatrix' (G : (Fin (d + 1) → ℝ) →ₗ[ℝ] _), LinearMap.toMatrix' (G.symm : (Fin (d + 1) → ℝ) →ₗ[ℝ] _), k, ?_, ?_, fun i => ⟨(h i).1, ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [LinearMap.toMatrix'_mulVec, ← he, ← he', ← map_smul, ← (h i).2]
    simp [G]

/-- the facets go to facets -/
theorem fct_image (h : PU6.IsProjIso v w σ) (F : Fct v) : PU6.IsFace w (σ '' F.1) ∧ finrank ℝ (Submodule.span ℝ (hom w '' (σ '' F.1))) = d := by
  refine ⟨(PT4.G.proj_comb' h F.1).1 F.2.1, ?_⟩
  obtain ⟨g, k, h⟩ := h
  refine Eq.trans ?_ ((LinearEquiv.finrank_map_eq g (Submodule.span ℝ (hom v '' F.1))).trans F.2.2)
  have e : Submodule.span ℝ (hom w '' (σ '' F.1)) = Submodule.map (g : Eh d →ₗ[ℝ] Eh d) (Submodule.span ℝ (hom v '' F.1)) := by
    rw [Submodule.map_span]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      have : hom w (σ i) = (k i)⁻¹ • g (hom v i) := by rw [show g (hom v i) = k i • hom w (σ i) from (h i).2, smul_smul, inv_mul_cancel₀ (h i).1.ne', one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      show g (hom v i) ∈ _
      rw [show g (hom v i) = k i • hom w (σ i) from (h i).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
  rw [e]

/-- the inverse of a projective map -/
theorem proj_inv (h : PU6.IsProjIso v w σ) : PU6.IsProjIso w v σ.symm := by
  obtain ⟨g, k, h⟩ := h
  refine ⟨g.symm, fun j => (k (σ.symm j))⁻¹, fun j => ⟨inv_pos.2 (h _).1, ?_⟩⟩
  have h1 := (h (σ.symm j)).2
  rw [Equiv.apply_symm_apply] at h1
  rw [LinearEquiv.symm_apply_eq, map_smul, h1, smul_smul, inv_mul_cancel₀ (h _).1.ne', one_smul]

/-- **Isolated over `ℂ` does not change under a projective image.** -/
theorem isolated_of_proj (h : PU6.IsProjIso v w σ) (hv : ComplexIsolated v) : ComplexIsolated w := by
  have h' := proj_inv h
  obtain ⟨M, N, k, MN, NM, hk⟩ := matrices h
  let τ : Fct v ≃ Fct w :=
    { toFun := fun F => ⟨σ '' F.1, fct_image h F⟩
      invFun := fun F => ⟨σ.symm '' F.1, fct_image h' F⟩
      left_inv := fun F => Subtype.ext (by simp [← Set.image_comp])
      right_inv := fun F => Subtype.ext (by simp [← Set.image_comp]) }
  have hτ : ∀ F i, σ i ∈ (τ F).1 ↔ i ∈ F.1 := fun F i => σ.injective.mem_set_image
  -- the complex matrices
  let Mc : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := M.map Complex.ofRealHom
  let Nc : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := N.map Complex.ofRealHom
  have MNc : Mc * Nc = 1 := by rw [← Matrix.map_mul, MN]; simp
  have NMc : Nc * Mc = 1 := by rw [← Matrix.map_mul, NM]; simp
  have cxr : ∀ i, cx v i = Complex.ofRealHom ∘ hx v i := fun i => by funext r; refine Fin.cases ?_ (fun _ => ?_) r <;> simp [cx, hx]
  have cxr' : ∀ j, cx w j = Complex.ofRealHom ∘ hx w j := fun i => by funext r; refine Fin.cases ?_ (fun _ => ?_) r <;> simp [cx, hx]
  have kc : ∀ i, (k i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (hk i).1.ne'
  have M1 : ∀ i, Mc *ᵥ cx v i = (k i : ℂ) • cx w (σ i) := fun i => by
    rw [cxr, cxr']
    funext r
    have := congrFun (hk i).2 r
    have := congrArg Complex.ofRealHom this
    rw [RingHom.map_mulVec] at this
    rw [show (Mc *ᵥ (Complex.ofRealHom ∘ hx v i)) r = _ from this]
    simp
  have N1 : ∀ i, Nc *ᵥ cx w (σ i) = (k i : ℂ)⁻¹ • cx v i := fun i => by
    have := congrArg (fun y => (k i : ℂ)⁻¹ • (Nc *ᵥ y)) (M1 i)
    simp only [Matrix.mulVec_mulVec, NMc, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ (kc i), one_smul] at this
    exact this.symm
  obtain ⟨b, a, hf, p, hp, H⟩ := hv
  -- the facet forms of the image
  let A : Fct w → Fin (d + 1) → ℝ := fun F' => (Fin.cons (b (τ.symm F')) (a (τ.symm F')) : Fin (d + 1) → ℝ) ᵥ* N
  have hA : ∀ F', cf (A F' 0) (fun r => A F' r.succ) = cf (b (τ.symm F')) (a (τ.symm F')) ᵥ* Nc := fun F' => by
    have e1 : cf (A F' 0) (fun r => A F' r.succ) = Complex.ofRealHom ∘ A F' := by funext r; refine Fin.cases ?_ (fun _ => ?_) r <;> simp [cf]
    have e2 : cf (b (τ.symm F')) (a (τ.symm F')) = Complex.ofRealHom ∘ (Fin.cons (b (τ.symm F')) (a (τ.symm F')) : Fin (d + 1) → ℝ) := by
      funext r; refine Fin.cases ?_ (fun _ => ?_) r <;> simp [cf]
    rw [e1, e2]; funext r; exact RingHom.map_vecMul _ _ _ _
  have val : ∀ F i, A (τ F) 0 + ∑ r, A (τ F) (Fin.succ r) * w (σ i) r = (k i)⁻¹ * (b F + ∑ r, a F r * v i r) := fun F i => by
    have h1 := cf_cx w (A (τ F) 0) (fun r => A (τ F) r.succ) (σ i)
    rw [hA, ← Matrix.dotProduct_mulVec, N1, dotProduct_smul, τ.symm_apply_apply, cf_cx, smul_eq_mul] at h1
    exact_mod_cast h1.symm
  refine ⟨fun F' => A F' 0, fun F' r => A F' r.succ, ?_, ?_⟩
  · intro F' j
    obtain ⟨F, rfl⟩ := τ.surjective F'
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [val, hτ]
    have hi := inv_pos.2 (hk i).1
    exact ⟨mul_nonneg hi.le (hf F i).1, by rw [mul_eq_zero, or_iff_right hi.ne', (hf F i).2]⟩
  · -- the polynomial
    let s : (ι ⊕ Fct v) × Fin (d + 1) → MvPolynomial ((κ ⊕ Fct w) × Fin (d + 1)) ℂ := fun q => match q with
      | (.inl i, r) => C ((k i : ℂ)) * ∑ l, C (Nc r l) * X (.inl (σ i), l)
      | (.inr F, r) => ∑ l, X (.inr (τ F), l) * C (Mc l r)
    have es : ∀ (x' : κ → Fin (d + 1) → ℂ) (a' : Fct w → Fin (d + 1) → ℂ),
        eval (pt x' a') (bind₁ s p) = eval (pt (fun i => (k i : ℂ) • (Nc *ᵥ x' (σ i))) fun F => a' (τ F) ᵥ* Mc) p := by
      intro x' a'
      rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
      show aeval _ (bind₁ s p) = aeval _ p
      rw [aeval_bind₁]
      congr 2
      funext q
      obtain ⟨i | F, r⟩ := q
      · simp [s, pt, Matrix.mulVec, dotProduct]
      · simp [s, pt, Matrix.vecMul, dotProduct]
    refine ⟨bind₁ s p, ?_, ?_⟩
    · rw [es]
      have q1 : (fun i => (k i : ℂ) • (Nc *ᵥ cx w (σ i))) = cx v := by funext i; rw [N1, smul_smul, mul_inv_cancel₀ (kc i), one_smul]
      have q2 : (fun F => cf (A (τ F) 0) (fun r => A (τ F) r.succ) ᵥ* Mc) = fun F => cf (b F) (a F) := by
        funext F; rw [hA, Matrix.vecMul_vecMul, NMc, Matrix.vecMul_one, τ.symm_apply_apply]
      rw [q1]
      show eval (pt (cx v) fun F => cf (A (τ F) 0) (fun r => A (τ F) r.succ) ᵥ* Mc) p ≠ 0
      rw [q2]; exact hp
    · intro x' a' hinc hne
      rw [es] at hne
      obtain ⟨g, c, e, h1, h2⟩ := H _ _ (fun F i hi => by
        rw [dotProduct_smul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, MNc, Matrix.one_mulVec, hinc _ _ ((hτ F i).2 hi), smul_zero]) hne
      let Gc : (Fin (d + 1) → ℂ) ≃ₗ[ℂ] (Fin (d + 1) → ℂ) :=
        { toFun := fun y => Mc *ᵥ y
          map_add' := fun y y' => Matrix.mulVec_add _ _ _
          map_smul' := fun c y => Matrix.mulVec_smul _ _ _
          invFun := fun y => Nc *ᵥ y
          left_inv := fun y => by simp only [Matrix.mulVec_mulVec, NMc, Matrix.one_mulVec]
          right_inv := fun y => by simp only [Matrix.mulVec_mulVec, MNc, Matrix.one_mulVec] }
      have gc : ∀ y, Gc y = Mc *ᵥ y := fun y => rfl
      have gs : ∀ y, Gc.symm y = Nc *ᵥ y := fun y => rfl
      refine ⟨(Gc.symm.trans g).trans Gc, fun j => (k (σ.symm j) : ℂ)⁻¹ * c (σ.symm j) * (k (σ.symm j) : ℂ), fun F' => e (τ.symm F'), fun j => ?_, fun F' => ?_⟩
      · obtain ⟨i, rfl⟩ := σ.surjective j
        simp only [σ.symm_apply_apply]
        refine ⟨mul_ne_zero (mul_ne_zero (inv_ne_zero (kc i)) (h1 i).1) (kc i), ?_⟩
        have h3 := congrArg (fun y => (k i : ℂ)⁻¹ • (Mc *ᵥ y)) (h1 i).2
        simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, MNc, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ (kc i), one_smul] at h3
        rw [h3, LinearEquiv.trans_apply, LinearEquiv.trans_apply, gc, gs, N1, map_smul, Matrix.mulVec_smul, smul_smul, mul_assoc _ (k i : ℂ), mul_inv_cancel₀ (kc i), mul_one]
      · obtain ⟨F, rfl⟩ := τ.surjective F'
        simp only [τ.symm_apply_apply]
        refine ⟨(h2 F).1, fun y => ?_⟩
        rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, gc, gs, Matrix.dotProduct_mulVec, (h2 F).2, hA, τ.symm_apply_apply, ← Matrix.dotProduct_mulVec]

end
end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.isolated_of_proj
