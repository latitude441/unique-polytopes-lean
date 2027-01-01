/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.ArithmeticSystem
public import Library.LocalSystems.SystemCorrespondence
public import Library.LocalSystems.PrintedCompletion
public import Library.LocalSystems.ProjectiveClasses
public import Library.LocalStructure.Powers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The polytope of an isolated zero, by the printed construction

HAND PROOF. (1) `polytope_of_zero`. Take the arithmetic system of the zero (`arithmetic_system`) with N₁ > N, and let C be the union of the printed set C₀ and of C₁. The polytope P(C) exists (`exists_polytope`) and is projectively unique (`completion_printed_set`). It has more than N₁ vertices, one for each column at least.
It is not a pyramid (`not_pyramid_of_isP`): a facet with all vertices but one would contain three consecutive v_t and three consecutive u_r. These functions span the space of all functions f(x) + g(z), so the form of the facet would be 0 at all vertices.
The classes of the A-realizations of P(C) correspond to the families of the system (`local_correspondence`), and these correspond to the zeros over A with the residue c (`arithmetic_system`).
(2) `polytope_of_zero_over`. Let S be a field that contains the coordinates of c. Then it contains the columns, so by the theorem on completion P(C) has a realization P' over S. Since P(C) is projectively unique, there is a projective isomorphism of P(C) and P', and it gives a natural bijection of the classes (`classes_proj`).
A projective isomorphism of v and w is given by a matrix M; X ↦ (M X_{σ(i)}) maps A-realizations of w to A-realizations of v, and it respects the classes. The inverse isomorphism gives a matrix M', and M M' is invertible, so the map of the classes is bijective. It commutes with homomorphisms because M is a real matrix.
(3) `power_polytope`. For the one equation y^m = 0 and c = 0 all columns are rational, so P' has rational vertices. The zeros over A with the residue 0 are all y in A with y^m = 0, because the residue of such a y is a real number with the power 0.

FIDELITY. This is the printed proof of the theorem on the local structure, part (a), up to the last step (`locIso_of`, in `UniquePolytopes/Remarks/LocalStructure.lean`), and of part (a) of its corollary. C₀ is the printed set `PT4.PapForm.C0`, and `IsP` is the description of P(C) in the theorem on completion.
`Def L v` is the set of the classes of the A-realizations of v. `Zr g c L` is the set of the zeros of g over A with the residue c. -/

open Matrix MvPolynomial
open PT4.Arith PT4.PapLay PT4.LocSch PT4.LocSco PT4.LocShp

namespace PT4.LocSys

/-- THE POLYTOPES P(C) ARE NOT PYRAMIDS.
Printed words: "It is not a pyramid: a facet with all vertices but one would contain three consecutive v_t and three consecutive u_r. These functions span F, so the form of the facet would be 0."
HAND PROOF. Let the facet contain all vertices but i, and let Λ be the form on the space of functions that belongs to it: Λ is 0 at all functions of names except i, and not at i. There are more than eight columns, so three consecutive functions v_t, v_(t+1), v_(t+2) with t + 3 < n are different from i. With a < b < c < d the four columns and L₀, L₁, L₂ the values of Λ at 1, x, x²:
L₀ab - L₁(a+b) + L₂ = 0, L₀bc - L₁(b+c) + L₂ = 0, L₀cd - L₁(c+d) + L₂ = 0. The differences give L₁ = L₀b and L₁ = L₀c, so L₀ = L₁ = L₂ = 0. The rows give the same for z and z². So Λ = 0, against Λ ≠ 0 at i.
FIDELITY. p is each polytope P(C) (`IsP`), for each finite set C of functions; only the columns and the rows are used. -/
theorem not_pyramid_of_isP {N1 M1 : ℕ} {Y : Finset ℝ} {C : Finset Ell} (hg : PT4.Arith.Good N1 Y) {p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ} (hp : IsP (nn N1 Y) (mm M1) (col N1 Y) row C p) : ¬ PT4FlagP.IsPyramid p := by
  rintro ⟨i, ⟨b, a, -, h2⟩, -⟩
  obtain ⟨Θ, h⟩ := hp.bij
  choose e he k k0 hk using h
  let Λ : (Fin 5 → ℝ) →ₗ[ℝ] ℝ := (b • LinearMap.fst ℝ ℝ (Fin 4 → ℝ) + ∑ j, a j • ((LinearMap.proj j : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ ℝ (Fin 4 → ℝ))) ∘ₗ Θ.toLinearMap
  have val : ∀ j, Λ (e j) = k j * (b + ∑ l, a l * p j l) := fun j => by
    show (b • LinearMap.fst ℝ ℝ (Fin 4 → ℝ) + ∑ l, a l • ((LinearMap.proj l : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ ℝ (Fin 4 → ℝ))) (Θ (e j)) = _
    rw [hk]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply, Prod.smul_mk, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun l _ => by ring
  have z : ∀ j, j ≠ i → Λ (e j) = 0 := fun j hj => by
    have : b + ∑ l, a l * p j l = 0 := (Set.ext_iff.1 h2 j).1 hj
    rw [val, this, mul_zero]
  have nz : Λ (e i) ≠ 0 := fun q => by
    rw [val, mul_eq_zero, or_iff_right (k0 i).ne'] at q
    exact (Set.ext_iff.1 h2 i).2 q rfl
  have exp : ∀ x : Fin 5 → ℝ, Λ x = x 0 * Λ (Pi.single 0 1) + x 1 * Λ (Pi.single 1 1) + x 2 * Λ (Pi.single 2 1) + x 3 * Λ (Pi.single 3 1) + x 4 * Λ (Pi.single 4 1) := fun x => by
    rw [PT4.LocSch.dual_vec]; simp only [dotProduct, Fin.sum_univ_five]; ring
  -- three consecutive functions of an increasing sequence span the polynomials of degree at most 2
  have three : ∀ (f : ℕ → ℝ) (t : ℕ) (L0 L1 L2 : ℝ), f t < f (t + 1) → f (t + 1) < f (t + 2) → f (t + 2) < f (t + 3) →
      (∀ j < 3, f (t + j) * f (t + j + 1) * L0 + -(f (t + j) + f (t + j + 1)) * L1 + L2 = 0) → L0 = 0 ∧ L1 = 0 ∧ L2 = 0 := fun f t L0 L1 L2 h1 h2 h3 h => by
    have e0 := h 0 (by omega); have e1 := h 1 (by omega); have e2 := h 2 (by omega)
    simp only [add_zero, show t + 1 + 1 = t + 2 from rfl, show t + 2 + 1 = t + 3 from rfl] at e0 e1 e2
    have q1 : f (t + 1) * L0 = L1 := mul_left_cancel₀ (sub_ne_zero.2 (h1.trans h2).ne') (by linear_combination e1 - e0)
    have q2 : f (t + 2) * L0 = L1 := mul_left_cancel₀ (sub_ne_zero.2 (h2.trans h3).ne') (by linear_combination e2 - e1)
    have q3 : L0 = 0 := mul_left_cancel₀ (sub_ne_zero.2 h2.ne') (by linear_combination q2 - q1)
    subst q3
    have q4 : L1 = 0 := by linarith
    subst q4
    exact ⟨rfl, rfl, by linarith⟩
  have cv : ∀ (t : ℕ) (ht : t + 1 < nn N1 Y), e (.inl ⟨t, by omega⟩) = ![col N1 Y t * col N1 Y (t + 1), -(col N1 Y t + col N1 Y (t + 1)), 1, 0, 0] := fun t ht => ev_inj fun y s => by
    rw [he]; show vfun _ _ _ _ = _
    simp only [vfun, ht, ite_true, PT4.PapLay.ev, Matrix.cons_val]; ring
  have rv : ∀ (r : ℕ) (hr : r + 1 < mm M1), e (.inr (.inl ⟨r, by omega⟩)) = ![PT4.PapLay.row r * PT4.PapLay.row (r + 1), 0, 0, -(PT4.PapLay.row r + PT4.PapLay.row (r + 1)), 1] := fun r hr => ev_inj fun y s => by
    rw [he]; show vfun _ _ _ _ = _
    simp only [vfun, hr, ite_true, PT4.PapLay.ev, Matrix.cons_val]; ring
  obtain ⟨t, ht, ti⟩ : ∃ t, t ≤ 4 ∧ ∀ j < 3, ∀ h : t + j < nn N1 Y, (.inl ⟨t + j, h⟩ : Name (nn N1 Y) (mm M1) C) ≠ i := by
    by_cases q : ∃ j < 3, ∃ h : 0 + j < nn N1 Y, (.inl ⟨0 + j, h⟩ : Name (nn N1 Y) (mm M1) C) = i
    · obtain ⟨j, j3, h, rfl⟩ := q
      exact ⟨4, le_rfl, fun j' h1 h2 h3 => by have := congrArg Fin.val (Sum.inl.inj h3); simp only at this; omega⟩
    · push Not at q; exact ⟨0, by omega, q⟩
  obtain ⟨r, hr, ri⟩ : ∃ r, r ≤ 4 ∧ ∀ j < 3, ∀ h : r + j < mm M1, (.inr (.inl ⟨r + j, h⟩) : Name (nn N1 Y) (mm M1) C) ≠ i := by
    by_cases q : ∃ j < 3, ∃ h : 0 + j < mm M1, (.inr (.inl ⟨0 + j, h⟩) : Name (nn N1 Y) (mm M1) C) = i
    · obtain ⟨j, j3, h, rfl⟩ := q
      exact ⟨4, le_rfl, fun j' h1 h2 h3 => by have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h3)); simp only at this; omega⟩
    · push Not at q; exact ⟨0, by omega, q⟩
  have n9 : 101 ≤ nn N1 Y := by simp only [nn]; omega
  have m9 : 101 ≤ mm M1 := by simp only [mm]; omega
  obtain ⟨l0, l1, l2⟩ := three (col N1 Y) t _ _ _ (col_mono hg (Nat.lt_succ_self _) (by omega)) (col_mono hg (Nat.lt_succ_self _) (by omega)) (col_mono hg (Nat.lt_succ_self _) (by omega)) fun j hj => by
    have := z _ (ti j hj (by omega))
    rw [cv _ (by omega), exp] at this
    simpa using this
  obtain ⟨-, l3, l4⟩ := three PT4.PapLay.row r _ _ _ (row_mono (Nat.lt_succ_self _)) (row_mono (Nat.lt_succ_self _)) (row_mono (Nat.lt_succ_self _)) fun j hj => by
    have := z _ (ri j hj (by omega))
    rw [rv _ (by omega), exp] at this
    simpa using this
  exact nz (by rw [exp, l0, l1, l2, l3, l4]; ring)

/-- THE THEOREM ON THE LOCAL STRUCTURE, BY THE PRINTED CONSTRUCTION. For all polynomials g with rational coefficients, each isolated real zero c of g and each N there are an arithmetic system (N₁, M₁, Y, C₁) with (A5) and N₁ > N, and the polytope P(C) for the union C of the printed set C₀ and of C₁, such that P(C) is projectively unique, has more than N vertices, is not a pyramid, and its classes of A-realizations correspond bijectively and naturally to the zeros of g over A with the residue c.
The columns are in each field that contains the coordinates of c.
Printed words (proof of the theorem on the local structure): "Let P(C) be the polytope of Theorem [completion] for a system of Proposition [arithmetic system] with N₁>N. It is projectively unique and has more than N vertices. It is not a pyramid." And: "the solutions of the normalized system over A with the residue p correspond naturally to the solutions of g_1=…=g_r=0 over A with the residue c."
HAND PROOF. See the heading, (1). FIDELITY. See the heading. The set C, the system and the polytope are named in the statement, so the theorem is about the polytopes P(C) of the paper and not only about some polytope. -/
theorem polytope_of_zero {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : IsoZ g c) (N : ℕ) :
    ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ C : Finset Ell) (p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ), N < N1 ∧ System N1 M1 Y C₁ ∧ A5 N1 M1 Y C₁ ∧ (∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) ∧
      IsP (nn N1 Y) (mm M1) (col N1 Y) row C p ∧ N < Fintype.card (Name (nn N1 Y) (mm M1) C) ∧ PU6.ProjectivelyUnique p ∧ ¬ PT4FlagP.IsPyramid p ∧
      (∀ S : Subfield ℝ, (∀ i, c i ∈ S) → ∀ y ∈ Y, y ∈ S) ∧
      ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → Def L p,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
          F B LB (zrMap g c φ hφ x) = dmap φ hφ p (F A LA x) := by
  classical
  obtain ⟨N1, M1, Y, C₁, hN, hs, h5, hf, F, Fb, Fn⟩ := arithmetic_system g c hc (N + 1)
  obtain ⟨C, hC⟩ := exists_union hs
  obtain ⟨p, hp⟩ := exists_polytope hs h5 hC
  obtain ⟨F', Fb', Fn'⟩ := local_correspondence hs h5 hC hp
  have hu := ((completion_printed_set hs hC).2.2.2.2.2.2 p hp).1
  have cd : N < Fintype.card (Name (nn N1 Y) (mm M1) C) := by
    have : Fintype.card (Fin (nn N1 Y)) ≤ Fintype.card (Name (nn N1 Y) (mm M1) C) := Fintype.card_le_of_injective (fun t : Fin (nn N1 Y) => (.inl t : Name (nn N1 Y) (mm M1) C)) fun a b h => Sum.inl.inj h
    rw [Fintype.card_fin] at this
    have e : nn N1 Y = N1 + Y.card + 100 + 1 := rfl
    omega
  refine ⟨N1, M1, Y, C₁, C, p, hN, hs, h5, hC, hp, cd, hu, not_pyramid_of_isP hs.hY hp, hf, fun A _ _ L x => F' A L (F A L x), fun A _ _ L => (Fb' A L).comp (Fb A L), fun A B _ _ _ _ LA LB φ hφ x => ?_⟩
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

/-- THE SAME WITH A REALIZATION OVER A FIELD. Let S be a subfield of ℝ that contains the coordinates of c. Then there is a projectively unique 4-polytope, not a pyramid, with more than N vertices and with all coordinates in S, whose classes of A-realizations correspond bijectively and naturally to the zeros of g over A with the residue c. It is a realization of the polytope P(C) of `polytope_of_zero`.
Printed words (proof of the corollary, part (a)): "So the numbers of all names in the proof of Proposition [arithmetic system] are rational, and Y ⊂ ℚ. By Theorem [completion] there is a realization P' of P(C) with rational vertices. Since P(C) is projectively unique, the vectors of P' are x_i'=c_i g(x_i) with a linear bijection g of ℝ⁵ and numbers c_i>0."
HAND PROOF. See the heading, (2). The number of the vertices, projective uniqueness and "not a pyramid" depend only on the faces: a combinatorial isomorphism maps a facet with all vertices but one to a facet with all vertices but one.
FIDELITY. In print S is ℚ; the proof is the same for each subfield. -/
theorem polytope_of_zero_over {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : IsoZ g c) (N : ℕ) (S : Subfield ℝ) (hS : ∀ i, c i ∈ S) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧ (∀ i k, v i k ∈ S) ∧
      ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → Def L v,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
          F B LB (zrMap g c φ hφ x) = dmap φ hφ v (F A LA x) := by
  obtain ⟨N1, M1, Y, C₁, C, p, hN, hs, h5, hC, hp, cd, hu, np, hf, F, Fb, Fn⟩ := polytope_of_zero g c hc N
  obtain ⟨V, fV, w, h1, ⟨σ, h2⟩, h3⟩ := (((completion_printed_set hs hC).2.2.2.2.2.2 p hp).2 S).2 (hf S hS)
  have pr : PU6.IsProjIso p w σ := hu V w h1 σ h2
  obtain ⟨F', Fb', Fn'⟩ := classes_proj (PT4.PapLay.proj_symm pr)
  have np' : ¬ PT4FlagP.IsPyramid w := fun ⟨i, hi⟩ => np (by
    have im : σ '' {j | j ≠ σ.symm i} = {j | j ≠ i} := by
      ext j; constructor
      · rintro ⟨l, hl, rfl⟩ q; exact hl (by rw [← q, σ.symm_apply_apply])
      · exact fun hj => ⟨σ.symm j, fun q => hj (σ.symm.injective q), σ.apply_symm_apply j⟩
    refine ⟨σ.symm i, (h2 _).2 (by rw [im]; exact hi.1), fun q => (q ▸ Set.mem_univ (σ.symm i) : σ.symm i ∈ {j | j ≠ σ.symm i}) rfl, fun Z' _ s => ?_⟩
    by_cases q : σ.symm i ∈ Z'
    · exact Or.inr (Set.eq_univ_of_forall fun j => (eq_or_ne j (σ.symm i)).elim (fun e => e ▸ q) fun e => s e)
    · exact Or.inl (Set.Subset.antisymm (fun j hj e => q (e ▸ hj)) s))
  refine ⟨V, fV, w, by rwa [← Fintype.card_congr σ], h1, pu_transfer pr hu, np', h3, fun A _ _ L x => F' A L (F A L x), fun A _ _ L => (Fb' A L).comp (Fb A L), fun A B _ _ _ _ LA LB φ hφ x => ?_⟩
  show F' B LB (F B LB (zrMap g c φ hφ x)) = _
  rw [Fn, Fn']

/-- THE POLYTOPE OF THE EQUATION y^m = 0, BY THE PRINTED CONSTRUCTION. For all m ≥ 1 and N there is a projectively unique 4-polytope with rational vertices and more than N vertices, not a pyramid, whose classes of A-realizations correspond bijectively and naturally to the elements y of A with y^m = 0.
Printed words (proof of the corollary, part (a)): "We take the polytope P(C) of the last proof for the one equation y^m=0 and c=0. In Lemma [normal form] all coordinates of ζ are then rational."
HAND PROOF. See the heading, (3). FIDELITY. The polytope is the realization P' over ℚ of P(C); see `polytope_of_zero_over`. -/
theorem power_polytope (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
      ∃ f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), {y : A // y ^ m = 0} → Def L v,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (y : {y : A // y ^ m = 0}),
          dmap φ hφ v (f A LA y) = f B LB (PT4.LocSb.powMap m φ y) := by
  have hm0 : m ≠ 0 := by omega
  let g : Fin 1 → MvPolynomial (Fin 1) ℚ := fun _ => X 0 ^ m
  have pg : ∀ {A : Type} [CommRing A] [Algebra ℝ A] (x : Fin 1 → A) (j : Fin 1), pev (g j) x = x 0 ^ m := fun {A} _ _ x j => by simp [g, pev]
  have hc : IsoZ g (fun _ => 0) := ⟨fun j => by rw [pg _ j]; exact zero_pow hm0, 1, one_pos, fun x hx _ => funext fun i => by
    have := hx 0
    rw [pg _ 0] at this
    rw [Subsingleton.elim i 0]; exact (pow_eq_zero_iff hm0).1 this⟩
  obtain ⟨V, fV, v, h1, h2, h3, h4, h5, F, Fb, Fn⟩ := polytope_of_zero_over g (fun _ => 0) hc N (algebraMap ℚ ℝ).fieldRange fun _ => zero_mem _
  let e : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), {y : A // y ^ m = 0} → Zr g (fun _ => 0) L := fun A _ _ L y => ⟨fun _ => y.1, fun _ => by
    have := congrArg L.π y.2
    rw [map_pow, map_zero] at this
    exact (pow_eq_zero_iff hm0).1 this, fun j => by rw [pg _ j]; exact y.2⟩
  have he : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (e A L) := fun A _ _ L =>
    ⟨fun x y h => Subtype.ext (congrFun (congrArg Subtype.val h) 0), fun x => ⟨⟨x.1 0, by have := x.2.2 0; rwa [pg _ 0] at this⟩, Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0])⟩⟩
  refine ⟨V, fV, v, h1, h2, h3, h4, fun i k => ?_, fun A _ _ L y => F A L (e A L y), fun A _ _ L => (Fb A L).comp (he A L), fun A B _ _ _ _ LA LB φ hφ y => (Fn A B LA LB φ hφ (e A LA y)).symm⟩
  obtain ⟨q, hq⟩ := h5 i k
  exact ⟨q, hq.symm⟩

/-- THE SAME POLYTOPE WITH A FAMILY OF REALIZATIONS, one for each class: for each A and each y in A with y^m = 0 an A-realization F(y), such that the classes of the F(y) are different, each class occurs, and φ(F(y)) is equivalent to F(φ(y)) for each homomorphism φ.
Printed words (proof of the proposition on slack ideals): "a local isomorphism and Lemma [normal] give for all A natural bijections between the classes of A-realizations of P and the elements y∈A with y^m=0. We say that an A-realization is in the class y if its class belongs to y."
HAND PROOF. Choose one realization in each class of `power_polytope`. FIDELITY. F(y) is a realization in the class y. -/
theorem power_family (m : ℕ) (hm : 1 ≤ m) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
    ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), {y : A // y ^ m = 0} → V → Fin 5 → A,
      (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), (∀ y, AReal L v (F A L y)) ∧ (∀ y y', Eqv L (F A L y) (F A L y') → y = y') ∧ ∀ X, AReal L v X → ∃ y, Eqv L (F A L y) X) ∧
      ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B), (∀ a, LB.π (φ a) = LA.π a) → ∀ (y : {y : A // y ^ m = 0}) (z : {z : B // z ^ m = 0}), z.1 = φ y.1 →
        Eqv LB (fun i k => φ (F A LA y i k)) (F B LB z) := by
  obtain ⟨V, fV, v, h1, h2, h3, -, h4, f, f1, f2⟩ := power_polytope m hm N
  obtain ⟨F, a, b⟩ := PT4.LocSb.unfold_def v (T := fun A _ _ _ => {y : A // y ^ m = 0}) (fun _ _ _ _ _ _ _ _ φ _ y => PT4.LocSb.powMap m φ y) f f1 f2
  refine ⟨V, fV, v, h1, h2, h3, h4, F, a, fun A B _ _ _ _ LA LB φ hφ y z e => ?_⟩
  obtain rfl : z = PT4.LocSb.powMap m φ y := Subtype.ext e
  exact b A B LA LB φ hφ y

end PT4.LocSys
