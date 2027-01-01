/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.TestRings

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
FORMS AND MINORS OVER A TEST RING. A is a commutative ℝ-algebra with residue map π onto ℝ such that each element with residue ≠ 0 is a unit (`Loc` of `Library/LocalStructure/TestRings.lean`).
HAND PROOF. (1) `unit_det`: a square matrix over A whose reduction has determinant not 0 has a unit determinant, because the reduction of the determinant is the determinant of the reduction.
(2) `kill`: a linear form over A that is 0 on n vectors whose reductions are independent is 0: its coefficient vector is in the kernel of an invertible matrix.
(3) `det_fac`: a product of an (n+1) x n and an n x (n+1) matrix has determinant 0, over every commutative ring: add a zero column to the first and a zero row to the second.
(4) `minors_iff`: let the minor of M on the rows b and the columns z (n of each) have a unit determinant. Then all minors of size n + 1 of M are 0 exactly if each column of M is a combination over A of the n columns z.
(=>) the minor on b + i, z + Z is det(P) (M(i,Z) - r P⁻¹ q) (Schur complement) with P = M[b,z], q = M[b,Z], r = M[i,z]; so M(i,Z) = r (P⁻¹ q), and P⁻¹ q does not depend on i. (<=) M[a,c] = M[a,z] (coefficients), then (3).
FIDELITY. This is the point where "there is a form over A with the right reduction that is 0 on the points of the facet" becomes "minors are 0". The n columns z must have independent reductions; with fewer independent columns it is false.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
(`det_fac`) Over a commutative ring the product of an (n+1) x n matrix and an n x (n+1) matrix has determinant 0. (`minors_iff`) Let M be a matrix over a commutative ring, and let its minor on the rows b_1, .., b_n and the columns z_1, .., z_n be a unit. Then all minors of size n + 1 of M are 0 if and only if each column of M is a combination of the columns z_1, .., z_n with coefficients in the ring. (`unit_det`) A square matrix over a test ring A whose residue has a determinant that is not 0 has a determinant that is a unit of A. (`kill`) A linear form over A in n variables that is 0 on n vectors with linearly independent residues is 0. (`minors_loc`) The statement `minors_iff` over a test ring, if the residue of the minor is not 0.
-/

/-! # Local structure: minors

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Matrix
namespace PT4.LocSco

open PT4.LocSch
section

variable {A : Type} [CommRing A]
theorem det_fac {n : ℕ} (P : Matrix (Fin (n + 1)) (Fin n) A) (Q : Matrix (Fin n) (Fin (n + 1)) A) : (P * Q).det = 0 := by
  let P' : Matrix (Fin (n + 1)) (Fin (n + 1)) A := fun i k => Fin.lastCases (motive := fun _ => A) 0 (fun k => P i k) k
  let Q' : Matrix (Fin (n + 1)) (Fin (n + 1)) A := fun k j => Fin.lastCases (motive := fun _ => A) 0 (fun k => Q k j) k
  have e : P * Q = P' * Q' := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [P', Q']
  rw [e, Matrix.det_mul, Matrix.det_eq_zero_of_column_eq_zero (Fin.last n) (fun i => by simp [P']), zero_mul]

/-- all minors of size n + 1 are 0 exactly if n columns with a unit minor generate all columns -/
theorem minors_iff {V Φ : Type} {n : ℕ} (M : Matrix V Φ A) (b : Fin n → V) (z : Fin n → Φ) (h : IsUnit (M.submatrix b z).det) :
    (∀ (a : Fin (n + 1) → V) (c : Fin (n + 1) → Φ), (M.submatrix a c).det = 0) ↔ ∀ Z, ∃ q : Fin n → A, ∀ i, M i Z = (fun l => M i (z l)) ⬝ᵥ q := by
  constructor
  · intro H Z
    let _ := Matrix.invertibleOfIsUnitDet _ h
    refine ⟨⅟(M.submatrix b z) *ᵥ fun k => M (b k) Z, fun i => ?_⟩
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    have h1 := H (Sum.elim b (fun _ => i) ∘ e.symm) (Sum.elim z (fun _ => Z) ∘ e.symm)
    have h2 : M.submatrix (Sum.elim b (fun _ => i) ∘ e.symm) (Sum.elim z (fun _ => Z) ∘ e.symm) =
        (Matrix.fromBlocks (M.submatrix b z) (Matrix.of fun k _ => M (b k) Z) (Matrix.of fun _ l => M i (z l)) (Matrix.of fun _ _ => M i Z) : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) A).submatrix e.symm e.symm := by
      ext k l
      simp only [Matrix.submatrix_apply, Function.comp]
      rcases e.symm k with k | k <;> rcases e.symm l with l | l <;> rfl
    rw [h2, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁, Matrix.det_fin_one] at h1
    have h3 := (h.mul_right_eq_zero).1 h1
    rw [Matrix.sub_apply, sub_eq_zero] at h3
    rw [Matrix.dotProduct_mulVec]
    exact h3
  · intro H a c
    choose q hq using H
    have e : M.submatrix a c = (Matrix.of fun i l => M (a i) (z l)) * Matrix.of fun l j => q (c j) l := by
      ext i j
      rw [Matrix.submatrix_apply, hq, Matrix.mul_apply]; rfl
    rw [e, det_fac]

end

section

variable {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A)
theorem pi_det {n : ℕ} (M : Matrix (Fin n) (Fin n) A) : L.π M.det = (M.map L.π).det := L.π.toRingHom.map_det M

theorem unit_det {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (h : (M.map L.π).det ≠ 0) : IsUnit M.det := L.unit (by rw [pi_det]; exact h)

/-- a form that is 0 on n vectors with independent reductions is 0 -/
theorem kill {n : ℕ} (x : Fin n → Fin n → A) (h : (Matrix.of fun k => L.pv (x k)).det ≠ 0) (β : Fin n → A) (hβ : ∀ k, β ⬝ᵥ x k = 0) : β = 0 := by
  have hu : IsUnit (Matrix.of x).det := unit_det L _ h
  have e : (Matrix.of x) *ᵥ β = 0 := by funext k; rw [Matrix.mulVec, dotProduct_comm]; exact hβ k
  have := congrArg (fun y => (Matrix.of x)⁻¹ *ᵥ y) e
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using this

/-- the lemma of the road: over a test ring, with n columns z whose reductions are independent on the rows b, "each column is a combination over A of the columns z" is the same as "the minors of size n + 1 are 0" -/
theorem minors_loc {V Φ : Type} {n : ℕ} (M : Matrix V Φ A) (b : Fin n → V) (z : Fin n → Φ) (h : (Matrix.of fun k l => L.π (M (b k) (z l))).det ≠ 0) :
    (∀ (a : Fin (n + 1) → V) (c : Fin (n + 1) → Φ), (M.submatrix a c).det = 0) ↔ ∀ Z, ∃ q : Fin n → A, ∀ i, M i Z = (fun l => M i (z l)) ⬝ᵥ q :=
  minors_iff M b z (unit_det L _ h)

end

end PT4.LocSco
