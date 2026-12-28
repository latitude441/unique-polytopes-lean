/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.LocalSystems.ArithmeticSystem
import Library.LocalSystems.SystemCorrespondence
import Library.LocalSystems.ProjectiveClasses
import Library.LocalStructure.NoPyramid

/-! # The polytope of an isolated zero, with the printed construction

HAND PROOF. Take the arithmetic system of the zero with N₁ > N + 12 and its polytope. It is projectively unique, and it has more than N + 12 vertices, so it is not a pyramid. The classes of its A-realizations correspond to the families of the system, and these correspond to the zeros over A with the residue c.
If a field contains the coordinates of c, then it contains the columns, and the polytope of the completion has its vertices in this field.
A projective isomorphism of v and w is given by a matrix M; X ↦ (M X_{σ(i)}) maps A-realizations of w to A-realizations of v, and it respects the classes. The inverse isomorphism gives a matrix M', and M M' is invertible, so the map of the classes is bijective. It commutes with homomorphisms because M is a real matrix.

FIDELITY. `Def L v` is the set of the classes of the A-realizations of v. `Zr g c L` is the set of the zeros of g over A with the residue c. -/

open Matrix
open PT4.Arith PT4.PapLay PT4.LocSch PT4.LocSco PT4.LocShp

namespace PT4.LocSys

/-- THE THEOREM ON THE LOCAL STRUCTURE, BY THE PRINTED CONSTRUCTION. For all polynomials g with rational coefficients, each isolated real zero c of g and each N there is a projectively unique 4-polytope with more than N vertices, not a pyramid, whose classes of A-realizations correspond bijectively and naturally to the zeros of g over A with the residue c.
Its vertices are in each field that contains the coordinates of c; for c = 0 they are rational.
Printed words (proof of the theorem on the local structure): "Let P(C) be the polytope of Theorem [completion] for a system of Proposition [arithmetic system] with N₁>N. It is projectively unique and has more than N vertices. It is not a pyramid." And: "the solutions of the normalized system over A with the residue p correspond naturally to the solutions of g_1=…=g_r=0 over A with the residue c."
HAND PROOF. See the heading. FIDELITY. See the heading. -/
theorem polytope_of_zero {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : IsoZ g c) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧
      (∀ S : Subfield ℝ, (∀ i, c i ∈ S) → ∀ i k, v i k ∈ S) ∧
      ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → Def L v,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
          F B LB (zrMap g c φ hφ x) = dmap φ hφ v (F A LA x) := by
  classical
  obtain ⟨N1, M1, Y, C₁, hN, hs, h5, hf, F, Fb, Fn⟩ := arithmetic_system g c hc (N + 12)
  obtain ⟨F', Fb', Fn'⟩ := local_correspondence_numbers hs h5 (isP hs)
  have hu : PU6.ProjectivelyUnique (pp hs) := pu_transfer (pp_proj hs) (pol_unique hs)
  haveI : Fintype (Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁)) := Fintype.ofFinite _
  have cd : N + 12 < Fintype.card (Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁)) := by
    have : Fintype.card (Fin (nn N1 Y)) ≤ Fintype.card (Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁)) := Fintype.card_le_of_injective (fun t : Fin (nn N1 Y) => (.inl t : Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁))) fun a b h => Sum.inl.inj h
    rw [Fintype.card_fin] at this
    have e : nn N1 Y = N1 + Y.card + 100 + 1 := rfl
    omega
  refine ⟨_, inferInstance, pp hs, by omega, (isP hs).poly, hu, PT4.Ger.not_pyramid (isP hs).poly hu (by omega), fun S hS i k => (PT4.Cls.exist (sys0 hs)).coord S (hf S hS) _ _, fun A _ _ L x => F' A L (F A L x), fun A _ _ L => (Fb' A L).comp (Fb A L), fun A B _ _ _ _ LA LB φ hφ x => ?_⟩
  show F' B LB (F B LB (zrMap g c φ hφ x)) = _
  rw [Fn, Fn']

/-- PROJECTIVE ISOMORPHISMS AND CLASSES. A projective isomorphism of v and w gives a natural bijection from the classes of the A-realizations of w to those of v.
Printed words (proof of the corollary): "the vectors of P' are x_i'=c_i g(x_i) with a linear bijection g of ℝ⁵ and numbers c_i>0. Then (X_i) ↦ (g(X_i)) is a natural bijection from the classes of A-realizations of P(C) to those of P'."
HAND PROOF. See the heading. -/
theorem classes_proj {V W : Type} {d : ℕ} {v : V → Fin d → ℝ} {w : W → Fin d → ℝ} {σ : V ≃ W} (h : PU6.IsProjIso v w σ) :
    ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Def L w → Def L v,
      (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
      ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Def LA w),
        F B LB (dmap φ hφ w x) = dmap φ hφ v (F A LA x) := by
  obtain ⟨M, N, MN, NM, H⟩ := areal_proj h
  obtain ⟨M', N', MN', NM', H'⟩ := areal_proj (PT4.PapLay.proj_symm h)
  refine ⟨fun A _ _ L => Quotient.map (fun X => ⟨fun i => M.map (algebraMap ℝ A) *ᵥ X.1 (σ i), H L X.1 X.2⟩) fun X X' e => ?_, fun A _ _ L => ⟨?_, ?_⟩, ?_⟩
  · have e : Eqv L X.1 X'.1 := e
    have e2 := (setoid L W (d + 1)).trans ((setoid L W (d + 1)).symm (eqv_mat L MN X.1)) ((setoid L W (d + 1)).trans e (eqv_mat L MN X'.1))
    exact eqv_comp e2 σ
  · rintro ⟨X⟩ ⟨X'⟩ q
    refine Quotient.sound ?_
    have q : Eqv L (fun i => M.map (algebraMap ℝ A) *ᵥ X.1 (σ i)) (fun i => M.map (algebraMap ℝ A) *ᵥ X'.1 (σ i)) := Quotient.exact q
    have q2 := eqv_comp q σ.symm
    have q3 : Eqv L (fun i => M.map (algebraMap ℝ A) *ᵥ X.1 i) (fun i => M.map (algebraMap ℝ A) *ᵥ X'.1 i) := by simpa [Function.comp_def] using q2
    exact (setoid L W (d + 1)).trans (eqv_mat L MN X.1) ((setoid L W (d + 1)).trans q3 ((setoid L W (d + 1)).symm (eqv_mat L MN X'.1)))
  · rintro ⟨Z⟩
    refine ⟨Quotient.mk _ ⟨fun i => M'.map (algebraMap ℝ A) *ᵥ Z.1 (σ.symm i), H' L Z.1 Z.2⟩, Quotient.sound ?_⟩
    have k : (M * M') * (N' * N) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc M', MN', Matrix.one_mul, MN]
    have e := (setoid L V (d + 1)).symm (eqv_mat L k Z.1)
    have e' : (fun i => (M * M').map (algebraMap ℝ A) *ᵥ Z.1 i) = fun i => M.map (algebraMap ℝ A) *ᵥ (M'.map (algebraMap ℝ A) *ᵥ Z.1 (σ.symm (σ i))) := by
      funext i; rw [Matrix.map_mul, Matrix.mulVec_mulVec, Equiv.symm_apply_apply]
    rw [e'] at e
    exact e
  · rintro A B _ _ _ _ LA LB φ hφ ⟨X⟩
    refine congrArg (Quotient.mk _) (Subtype.ext ?_)
    funext i k
    show (M.map (algebraMap ℝ B) *ᵥ fun k => φ (X.1 (σ i) k)) k = φ ((M.map (algebraMap ℝ A) *ᵥ X.1 (σ i)) k)
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

end PT4.LocSys
