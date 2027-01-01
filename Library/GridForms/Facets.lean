/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DimSix.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. v is a family of points of R^4 with any index set. A set Z of indices is a face (IsFace) if there are b in R and a in R^4 with b + a.v_i >= 0 for all i and Z = {i : b + a.v_i = 0}. In this file a facet (IsFacet) of a family in R^d is a face Z for which the direction space of the affine span of the points v_i, i in Z, has dimension d - 1. The definition does not ask that the points span R^d or that they are vertices.

facet_of. The setting is a chart: a linear bijection Theta from R x R^4 to a real vector space E, vectors x_i in E and numbers l_i > 0 with x_i = l_i*Theta(1, v_i). Let Z be a face with b and a, let some index i_0 not be in Z, and let w_0, ..., w_3 be four indices in Z such that the vectors x_{w_0}, ..., x_{w_3} are linearly independent. We show that the direction space of Z has dimension 3.
At least 3. The four points v_{w_k} are affinely independent. Indeed, let sum c_k = 0 and sum c_k*v_{w_k} = 0. Then sum c_k*(1, v_{w_k}) = 0, so sum (c_k/l_{w_k})*x_{w_k} = Theta(sum c_k*(1, v_{w_k})) = 0. By the independence all c_k/l_{w_k} are 0, so all c_k are 0. Four affinely independent points have a direction space of dimension 3, and it is contained in the direction space of Z.
At most 3. Let A(y) = a.y. For i and j in Z we have A(v_i - v_j) = (-b) - (-b) = 0, so the direction space of Z is in the kernel of A. If A were 0, then b = 0, because w_0 is in Z. Then b + a.v_{i_0} = 0 and i_0 would be in Z, which is false. So the kernel of A has dimension at most 3.

=== STATEMENTS
* facet_of : Let E be a real vector space, Theta: R x R^4 -> E a linear bijection, and, for an arbitrary index set I, let x_i in E, v_i in R^4 and l_i > 0 be given with x_i = l_i*Theta(1, v_i) for all i in I. Let Z be a face of v (the zero set of an affine function on R^4 that is >= 0 at all v_i), and let some index not be in Z. Let w_0, w_1, w_2, w_3 be indices in Z such that sum_k c_k*x_{w_k} = 0 implies c_k = 0 for all k. Then Z is a facet in the sense of this file: Z is a face, and the direction space of the affine span of the points v_i, i in Z, has dimension 3. It is not assumed that I is finite or that the points v_i are the vertices of a polytope.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.PapForm

/-- Z is the vertex set of a facet of the polytope with the vertices v: a face whose affine span has dimension d - 1 -/
def IsFacet {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : Prop := PU6.IsFace v Z ∧ finrank ℝ (vectorSpan ℝ (v '' Z)) + 1 = d

theorem facet_of {ι E : Type} [AddCommGroup E] [Module ℝ E] (Θ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] E) (x : ι → E) (v : ι → Fin 4 → ℝ) (l : ι → ℝ) (hl : ∀ i, 0 < l i)
    (hx : ∀ i, x i = l i • Θ (1, v i)) {Z : Set ι} (hZ : PU6.IsFace v Z) (hne : ∃ i, i ∉ Z) (w : Fin 4 → ι) (hw : ∀ k, w k ∈ Z)
    (li : ∀ c : Fin 4 → ℝ, ∑ k, c k • x (w k) = 0 → ∀ k, c k = 0) : IsFacet v Z := by
  refine ⟨hZ, ?_⟩
  have ai : AffineIndependent ℝ (v ∘ w) := by
    rw [affineIndependent_iff_of_fintype]
    intro c hc h0
    rw [Finset.weightedVSub_eq_linear_combination _ hc] at h0
    have h1 : ∑ k, (c k * (l (w k))⁻¹) • x (w k) = 0 := by
      have e : ∀ k, (c k * (l (w k))⁻¹) • x (w k) = Θ (c k • (1, v (w k))) := fun k => by
        rw [hx, smul_smul, mul_assoc, inv_mul_cancel₀ (hl _).ne', mul_one, map_smul]
      rw [Finset.sum_congr rfl fun k _ => e k, ← map_sum]
      have : ∑ k, c k • ((1, v (w k)) : ℝ × (Fin 4 → ℝ)) = 0 := by
        refine Prod.ext ?_ ?_
        · simpa [Prod.fst_sum] using hc
        · simpa [Prod.snd_sum] using h0
      rw [this, map_zero]
    intro k
    exact (mul_eq_zero.1 (li _ h1 k)).resolve_right (inv_ne_zero (hl _).ne')
  have lo : 3 ≤ finrank ℝ (vectorSpan ℝ (v '' Z)) := by
    rw [← ai.finrank_vectorSpan (n := 3) (by simp)]
    apply Submodule.finrank_mono
    apply vectorSpan_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨w k, hw k, rfl⟩
  obtain ⟨b, a, h1, rfl⟩ := hZ
  let A : Dual ℝ (Fin 4 → ℝ) := ∑ k, a k • LinearMap.proj k
  have hA : ∀ y, A y = ∑ k, a k * y k := by intro y; simp [A, LinearMap.sum_apply]
  have hi : finrank ℝ (vectorSpan ℝ (v '' {i | b + ∑ k, a k * v i k = 0})) ≤ finrank ℝ (LinearMap.ker A) := by
    apply Submodule.finrank_mono
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    show A (v i - v j) = 0
    rw [map_sub, hA, hA]
    have hi' : b + ∑ k, a k * v i k = 0 := hi
    have hj' : b + ∑ k, a k * v j k = 0 := hj
    linarith
  have lt : finrank ℝ (LinearMap.ker A) < finrank ℝ (Fin 4 → ℝ) := by
    apply Submodule.finrank_lt
    intro top
    have A0 : ∀ y, A y = 0 := fun y => by have : y ∈ LinearMap.ker A := by rw [top]; trivial
                                          exact this
    have h0 : b + ∑ k, a k * v (w 0) k = 0 := hw 0
    rw [← hA, A0, add_zero] at h0
    obtain ⟨i, hi⟩ := hne
    apply hi
    show b + ∑ k, a k * v i k = 0
    rw [← hA, A0, h0, add_zero]
  rw [finrank_fin_fun] at lt
  omega

end PT4.PapForm

#print axioms PT4.PapForm.facet_of
