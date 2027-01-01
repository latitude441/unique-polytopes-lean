/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.ProductOfNodes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The linearized normalized system of P(a,b) has at least 2ab independent solutions

HAND PROOF. Take `Psi`, `Lam` of `nodes` (module `ProductOfNodes`). The cubic has the rational parametrization `x = s y`, `y = (28 s^2 - 36 s + 135)/(20 s^2 + 150 s)`. The numerator has two different complex roots `s = r`, and at a root the curve goes through 0 with the velocity `y'(r) (r, 1)`, `y'(r) != 0`.
Let `h` be an equation of the system. Put this curve in one copy and 0 in the other copies. Then `h(Psi)` is 0 on the curve, so its derivative at 0 is 0 at the vector `(r, 1)` of this copy. The two vectors of the two roots are independent, so the derivative of `h(Psi)` at 0 is 0. By the chain rule the derivative of `Psi` at 0
maps `C^(2ab)` into the kernel of the Jacobian matrix of the system at the realization. It is injective, because `Lam(Psi(t)) = t`.

FIDELITY. Printed (Proposition 12.8 (e), last sentence): "The linearized equations of the normalized system at p have at least 2ab independent complex solutions." Lean (`jacobian_kernel`): for each choice of the five vertices and of the tree, the kernel of the matrix of the partial derivatives of the
equations at the realization has dimension at least `2ab` over the complex numbers. Reader, who saw the Lean statement without its comments and without the paper: SAME, for this sentence.
-/

namespace UniquePolytopes.Strength

open Module Matrix Filter Topology

noncomputable section

/-- the derivative of a polynomial function -/
theorem eval_deriv {σ : Type} [Fintype σ] (q : MvPolynomial σ ℂ) (z : σ → ℂ) :
    HasFDerivAt (fun z => MvPolynomial.eval z q) (∑ s, MvPolynomial.eval z (MvPolynomial.pderiv s q) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) s)) z := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c =>
    have h := hasFDerivAt_const (𝕜 := ℂ) c z
    simp only [MvPolynomial.eval_C]
    refine h.congr_fderiv ?_
    ext u
    simp [_root_.sum_apply]
  | add p q hp hq =>
    have h := hp.fun_add hq
    simp only [map_add]
    refine h.congr_fderiv ?_
    ext u
    simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun z : σ → ℂ => z i) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) i) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) i).hasFDerivAt
    have := hp.fun_mul hX
    simp only [map_mul, MvPolynomial.eval_X]
    refine this.congr_fderiv ?_
    ext u
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Derivation.leibniz, MvPolynomial.pderiv_X,
      map_add, map_mul, MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro s _ hs; simp [Pi.single_apply, hs.symm]
      · simp
    · exact Finset.sum_congr rfl fun s _ => by ring

/-- the two directions of the cubic at 0 -/
theorem directions : ∃ r r' : ℂ, r ≠ r' ∧ ∀ s, (s = r ∨ s = r') → ∃ γ : ℂ → ℂ × ℂ, ∃ c : ℂ, c ≠ 0 ∧ γ s = 0 ∧ HasDerivAt γ (c • (s, 1)) s ∧ ∀ u, 20 * u ^ 2 + 150 * u ≠ 0 → cubic (γ u).1 (γ u).2 = 0 := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = -13824 := ⟨Complex.I * (Real.sqrt 13824 : ℝ), by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩
  have w0 : w ≠ 0 := by rintro rfl; norm_num at hw
  refine ⟨(36 + w) / 56, (36 - w) / 56, fun h => w0 (by linear_combination 28 * h), fun s hs => ?_⟩
  have q : 28 * s ^ 2 - 36 * s + 135 = 0 := by
    rcases hs with rfl | rfl
    · linear_combination (1 / 112) * hw
    · linear_combination (1 / 112) * hw
  have q1 : 56 * s - 36 ≠ 0 := by
    rcases hs with rfl | rfl
    · intro h; exact w0 (by linear_combination h)
    · intro h; exact w0 (by linear_combination -h)
  have q2 : 20 * s ^ 2 + 150 * s ≠ 0 := by
    intro h
    have h1 : s * (20 * s + 150) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [h2] at q; norm_num at q
    · have : s = -15 / 2 := by linear_combination h2 / 20
      rw [this] at q; norm_num at q
  let y : ℂ → ℂ := fun u => (28 * u ^ 2 - 36 * u + 135) / (20 * u ^ 2 + 150 * u)
  have y0 : y s = 0 := by show _ / _ = _; rw [q, zero_div]
  have dn : HasDerivAt (fun u : ℂ => 28 * u ^ 2 - 36 * u + 135) (56 * s - 36) s := by
    have := ((((hasDerivAt_id s).pow 2).const_mul 28).sub ((hasDerivAt_id s).const_mul 36)).add_const 135
    refine (this.congr_deriv ?_)
    simp; ring
  have dd : HasDerivAt (fun u : ℂ => 20 * u ^ 2 + 150 * u) (40 * s + 150) s := by
    have := (((hasDerivAt_id s).pow 2).const_mul 20).add ((hasDerivAt_id s).const_mul 150)
    refine (this.congr_deriv ?_)
    simp; ring
  have dy : HasDerivAt y ((56 * s - 36) / (20 * s ^ 2 + 150 * s)) s := by
    refine (dn.div dd q2).congr_deriv ?_
    rw [q, zero_mul, sub_zero, sq (20 * s ^ 2 + 150 * s), mul_div_mul_right _ _ q2]
  refine ⟨fun u => (u * y u, y u), (56 * s - 36) / (20 * s ^ 2 + 150 * s), div_ne_zero q1 q2, ?_, ?_, fun u hu => ?_⟩
  · show (s * y s, y s) = 0
    rw [y0, mul_zero]; rfl
  · refine (((hasDerivAt_id s).mul dy).prodMk dy).congr_deriv ?_
    refine Prod.ext ?_ ?_
    · show 1 * y s + s * _ = _ * s
      rw [y0]; ring
    · show _ = _ * (1 : ℂ)
      rw [mul_one]
  · show (28 - 20 * y u) * (u * y u) ^ 2 - 36 * (u * y u) * y u + (135 - 150 * (u * y u)) * y u ^ 2 = 0
    have h : y u * (20 * u ^ 2 + 150 * u) = 28 * u ^ 2 - 36 * u + 135 := div_mul_cancel₀ _ hu
    linear_combination (-(y u) ^ 2) * h

open PT4.PapForm PL.U3
open PL.F2 (sys toC base IsNorm Vars)
open PT4FlagP (FacetForms)

/-- **The linearized normalized system at `P(a,b)` has at least `2ab` independent solutions**, for each choice of the five vertices and of the tree. -/
theorem jacobian_kernel (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {β : PT4Fin.Fct P → ℝ} {α : PT4Fin.Fct P → Fin 4 → ℝ} (hf : FacetForms P β α)
    {B : Fin (4 + 1) → NmP a b} {Tr : SimpleGraph (NmP a b ⊕ PT4Fin.Fct P)} (hN : IsNorm P B Tr) [Fintype (Vars P)] :
    2 * (a * b) ≤ finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Matrix.of fun k s => MvPolynomial.eval (toC (base P β α)) (MvPolynomial.pderiv s (sys P β α B Tr k))))) := by
  classical
  obtain ⟨Ψ, Λ, h1, h2, h3, h4, h5⟩ := nodes a b hP hf hN
  let D := fderiv ℂ Ψ 0
  have hD : HasFDerivAt Ψ D 0 := h1.differentiableAt.hasFDerivAt
  have hL : HasFDerivAt Λ (fderiv ℂ Λ (toC (base P β α))) (Ψ 0) := by rw [h3]; exact h2.differentiableAt.hasFDerivAt
  have inj : Function.Injective D := by
    have c1 := hL.comp 0 hD
    have c2 : HasFDerivAt (Λ ∘ Ψ) (ContinuousLinearMap.id ℂ _) 0 := (hasFDerivAt_id _).congr_of_eventuallyEq h4
    have c3 := c1.unique c2
    intro u w h
    have e : ∀ u, fderiv ℂ Λ (toC (base P β α)) (D u) = u := fun u => congrArg (fun f : _ →L[ℂ] _ => f u) c3
    rw [← e u, ← e w, h]
  obtain ⟨r, r', rr, dir⟩ := directions
  have zero : ∀ k (c : Fin a × Fin b) (s : ℂ), (s = r ∨ s = r') → (∑ m, MvPolynomial.eval (toC (base P β α)) (MvPolynomial.pderiv m (sys P β α B Tr k)) * D (Pi.single c (s, 1)) m) = 0 := by
    intro k c s hs
    obtain ⟨γ, e, e0, g0, dg, cg⟩ := dir s hs
    let S : (ℂ × ℂ) →L[ℂ] (Fin a × Fin b → ℂ × ℂ) := ContinuousLinearMap.single ℂ (fun _ : Fin a × Fin b => ℂ × ℂ) c
    have d1 : HasDerivAt (fun u => S (γ u)) (S (e • (s, 1))) s := S.hasFDerivAt.comp_hasDerivAt s dg
    have z0 : S (γ s) = 0 := by rw [g0, map_zero]
    have hD' : HasFDerivAt Ψ D (S (γ s)) := by rw [z0]; exact hD
    have d2 : HasDerivAt (fun u => Ψ (S (γ u))) (D (S (e • (s, 1)))) s := hD'.comp_hasDerivAt s d1
    have hE := eval_deriv (sys P β α B Tr k) (Ψ (S (γ s)))
    have d3 := hE.comp_hasDerivAt s d2
    have ev : (fun u => MvPolynomial.eval (Ψ (S (γ u))) (sys P β α B Tr k)) =ᶠ[𝓝 s] fun _ => 0 := by
      have t1 : Tendsto (fun u => S (γ u)) (𝓝 s) (𝓝 0) := by have := d1.continuousAt.tendsto; rwa [z0] at this
      have t2 : ∀ᶠ u : ℂ in 𝓝 s, 20 * u ^ 2 + 150 * u ≠ 0 ∨ u = s := by
        by_cases q : 20 * s ^ 2 + 150 * s = 0
        · have fin : {u : ℂ | 20 * u ^ 2 + 150 * u = 0} ⊆ ({0, -15 / 2} : Set ℂ) := fun u hu => by
            have hu : 20 * u ^ 2 + 150 * u = 0 := hu
            have h1 : u * (20 * u + 150) = 0 := by linear_combination hu
            rcases mul_eq_zero.1 h1 with h2 | h2
            · exact Or.inl h2
            · exact Or.inr (by show u = _; linear_combination h2 / 20)
          have cl : IsClosed ({0, -15 / 2} \ {s} : Set ℂ) := ((Set.toFinite _).subset Set.sdiff_subset).isClosed
          filter_upwards [cl.isOpen_compl.mem_nhds (fun h => h.2 rfl)] with u hu
          by_cases k : u = s
          · exact Or.inr k
          · exact Or.inl fun h => hu ⟨fin h, k⟩
        · exact ((by fun_prop : ContinuousAt (fun u : ℂ => 20 * u ^ 2 + 150 * u) s).eventually_ne q).mono fun u h => Or.inl h
      filter_upwards [t1.eventually h5, t2] with u hu hv
      refine hu (fun c' => ?_) k
      by_cases hc : c' = c
      · subst hc
        have : S (γ u) c' = γ u := Pi.single_eq_same _ _
        rw [this]
        rcases hv with hv | rfl
        · exact cg u hv
        · rw [g0]; simp [cubic]
      · have : S (γ u) c' = 0 := Pi.single_eq_of_ne hc _
        rw [this]; simp [cubic]
    have d4 := d3.unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq ev)
    rw [z0, h3] at d4
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_smul, Pi.smul_apply] at d4
    have d5 : e * (∑ m, MvPolynomial.eval (toC (base P β α)) (MvPolynomial.pderiv m (sys P β α B Tr k)) * D (S (s, 1)) m) = 0 := by
      refine Eq.trans ?_ d4
      rw [Finset.mul_sum]
    exact (mul_eq_zero.1 d5).resolve_left e0
  let M := Matrix.mulVecLin (Matrix.of fun k s => MvPolynomial.eval (toC (base P β α)) (MvPolynomial.pderiv s (sys P β α B Tr k)))
  have comp : M ∘ₗ D.toLinearMap = 0 := by
    have one : ∀ c (p : ℂ × ℂ), M (D (Pi.single c p)) = 0 := by
      intro c p
      have hr : r - r' ≠ 0 := sub_ne_zero.2 rr
      have e : (Pi.single c p : Fin a × Fin b → ℂ × ℂ) = ((p.1 - r' * p.2) / (r - r')) • (Pi.single c (r, (1 : ℂ)) : Fin a × Fin b → ℂ × ℂ) + ((r * p.2 - p.1) / (r - r')) • (Pi.single c (r', (1 : ℂ)) : Fin a × Fin b → ℂ × ℂ) := by
        rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
        congr 1
        refine Prod.ext ?_ ?_
        · show p.1 = _ * r + _ * r'
          field_simp; ring
        · show p.2 = _ * 1 + _ * 1
          field_simp; ring
      have z : ∀ s, (s = r ∨ s = r') → M (D (Pi.single c (s, 1))) = 0 := fun s hs => funext fun k => zero k c s hs
      rw [e, map_add, map_smul, map_smul, map_add, map_smul, map_smul, z r (Or.inl rfl), z r' (Or.inr rfl), smul_zero, smul_zero, add_zero]
    refine LinearMap.pi_ext fun c p => ?_
    exact one c p
  have le : LinearMap.range D.toLinearMap ≤ LinearMap.ker M := by
    rintro _ ⟨u, rfl⟩
    exact LinearMap.congr_fun comp u
  have r1 : finrank ℂ (LinearMap.range D.toLinearMap) = 2 * (a * b) := by
    rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap) inj, finrank_pi_fintype]
    simp; ring
  rw [← r1]
  exact Submodule.finrank_mono le

end

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.jacobian_kernel
