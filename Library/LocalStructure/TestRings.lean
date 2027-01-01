/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Helpers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
REALIZATIONS OVER A LOCAL ℝ-ALGEBRA. Definitions, and tests of the definitions.
HAND PROOF. (1) `Loc.unit`: an element a with π(a) ≠ 0 is a unit; this is a part of the definition. `Loc.local`: for each a, π(a) ≠ 0 or π(1 - a) ≠ 0, so A is a local ring; its maximal ideal is the kernel of π.
(2) `Eqv` is an equivalence relation: g⁻¹ and u⁻¹ (π(u⁻¹) = π(u)⁻¹ > 0); g' ∘ g and u u'.
(3) `const_areal`: the constant lift of a polytope (the real vectors (1, v i)) is an A-realization: the real supporting forms vanish on the facets.
(4) `real_one`: for A = ℝ every A-realization is equivalent to the constant one: X i = ρ i (1, v i), take g = id, u = ρ.
FIDELITY. `Loc A` is a commutative ℝ-algebra with an ℝ-algebra map π onto ℝ such that each a with π(a) ≠ 0 is a unit: this is a local ring (proved: `Loc.local`) with residue field ℝ. The elements of its maximal ideal need not be nilpotent. `AReal L v X`: the points X i in A^(d+1) reduce to positive multiples of (1, v i), and for each facet Z of v there is a form α over A with α·X i = 0 for i in Z whose reduction is a supporting form of Z (≥ 0 on all vertices, 0 exactly on Z).
`Eqv`: one element g of GL_(d+1)(A) and factors u i with π(u i) > 0, g(X i) = u i X' i. `Def L v` is the set of classes.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
A 4-polytope v is given by the finite list of its vertices v_i in R^4: convex position, affine span R^4, each vertex listed once; the vertices have names. It is projectively unique if each polytope with the same face lattice, under any matching of the names, is its image under a projective map that is defined on the whole polytope and respects the matching. A test ring is a commutative algebra A over R with a map pi of R-algebras from A to R such that each element a with pi(a) not 0 is a unit; so A is a local ring with residue field R (for example R[e]/(e^k), each local Artinian R-algebra with residue field R, and the local ring of a system of real equations at a real solution). An A-realization of v (a deformation of v over A) is a list of vectors X_i in A^5, one for each vertex, such that the residue of X_i is a positive multiple of (1, v_i), and such that for each facet of v there is a linear form over A that is 0 on the X_i of this facet and whose residue is >= 0 on all vertices and 0 exactly at the vertices of this facet. Two A-realizations X, Y are equivalent if there are one element g of GL_5(A) and factors u_i in A with positive residue such that g X_i = u_i Y_i for all i. This file holds these definitions, in each dimension d, and Def(A), the set of the classes of A-realizations of v. It also has five facts. (`Loc.local`) A test ring is a local ring, and each element that is not a unit has residue 0. (`Eqv.equivalence`) Equivalence is an equivalence relation. (`const_areal`) The vectors (1, v_i) are an A-realization. (`real_one`) Over A = R each A-realization is equivalent to this one.
-/

/-! # Local structure: test rings

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module
namespace PT4.LocSch

/-- A TEST RING IN THE WIDE SENSE: a commutative ℝ-algebra with a residue map π to ℝ such that each element with a residue different from 0 is a unit; so A is a local ring with residue field ℝ -/
structure Loc (A : Type) [CommRing A] [Algebra ℝ A] where
  π : A →ₐ[ℝ] ℝ
  unt : ∀ a, π a ≠ 0 → IsUnit a

section

variable {A : Type} [CommRing A] [Algebra ℝ A]
theorem Loc.unit (L : Loc A) {a : A} (h : L.π a ≠ 0) : IsUnit a := L.unt a h

/-- the test rings in the narrow sense: a residue map whose kernel consists of nilpotent elements -/
def Loc.ofNil (π : A →ₐ[ℝ] ℝ) (nil : ∀ a, π a = 0 → IsNilpotent a) : Loc A := ⟨π, fun a h => by
  have hn : IsNilpotent (a - algebraMap ℝ A (π a)) := nil _ (by simp)
  have hu : IsUnit (algebraMap ℝ A (π a)) := ((isUnit_iff_ne_zero (a := π a)).2 h).map (algebraMap ℝ A)
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  simpa using this⟩

/-- the reduction of a vector -/
def Loc.pv (L : Loc A) {n : ℕ} (x : Fin n → A) : Fin n → ℝ := fun k => L.π (x k)

/-- the homogeneous vector (1, v) -/
def hz {d : ℕ} (v : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons 1 v

/-- AN A-REALIZATION OF THE POLYTOPE v (near v): points X i over A reducing to positive multiples of (1, v i); each facet has a form over A that vanishes on its points and reduces to a supporting form -/
structure AReal (L : Loc A) {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (X : V → Fin (d + 1) → A) : Prop where
  res : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ L.pv (X i) = ρ • hz (v i)
  fac : ∀ Z, PT4.Nil.IsFacet v Z → ∃ α : Fin (d + 1) → A,
    (∀ i, 0 ≤ L.pv α ⬝ᵥ hz (v i)) ∧ (∀ i, L.pv α ⬝ᵥ hz (v i) = 0 ↔ i ∈ Z) ∧ ∀ i ∈ Z, α ⬝ᵥ X i = 0

/-- EQUIVALENCE: one element of GL over A and factors with positive reduction -/
def Eqv (L : Loc A) {V : Type} {n : ℕ} (X Y : V → Fin n → A) : Prop :=
  ∃ (g : (Fin n → A) ≃ₗ[A] (Fin n → A)) (u : V → A), ∀ i, 0 < L.π (u i) ∧ g (X i) = u i • Y i

theorem Eqv.equivalence (L : Loc A) (V : Type) (n : ℕ) : Equivalence (Eqv L (V := V) (n := n)) := by
  refine ⟨fun X => ⟨LinearEquiv.refl A _, fun _ => 1, fun i => ⟨by simp, by simp⟩⟩, ?_, ?_⟩
  · rintro X Y ⟨g, u, h⟩
    refine ⟨g.symm, fun i => Ring.inverse (u i), fun i => ⟨?_, ?_⟩⟩
    · have hu := L.unit (h i).1.ne'
      have e : L.π (Ring.inverse (u i)) * L.π (u i) = 1 := by
        rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
      have p := (h i).1
      by_contra k
      have k' : L.π (Ring.inverse (u i)) ≤ 0 := le_of_not_gt k
      nlinarith [mul_nonpos_of_nonpos_of_nonneg k' p.le]
    · have hu := L.unit (h i).1.ne'
      have e := congrArg g.symm (h i).2
      rw [LinearEquiv.symm_apply_apply, map_smul] at e
      rw [e, smul_smul, Ring.inverse_mul_cancel _ hu, one_smul]
  · rintro X Y Z ⟨g, u, h⟩ ⟨g', u', h'⟩
    refine ⟨g.trans g', fun i => u i * u' i, fun i => ⟨by rw [map_mul]; exact mul_pos (h i).1 (h' i).1, ?_⟩⟩
    rw [LinearEquiv.trans_apply, (h i).2, map_smul, (h' i).2, smul_smul]

/-- the setoid and the set of classes Def(v)(A) -/
def setoid (L : Loc A) (V : Type) (n : ℕ) : Setoid (V → Fin n → A) := ⟨Eqv L, Eqv.equivalence L V n⟩

/-- Def(v)(A): the classes of A-realizations of v -/
def Def (L : Loc A) {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type :=
  Quotient (Setoid.comap (Subtype.val : {X : V → Fin (d + 1) → A // AReal L v X} → _) (setoid L V (d + 1)))

theorem pv_dot (L : Loc A) {n : ℕ} (x y : Fin n → A) : L.π (x ⬝ᵥ y) = L.pv x ⬝ᵥ L.pv y := by
  simp [dotProduct, Loc.pv, map_sum, map_mul]

theorem pv_alg (L : Loc A) {n : ℕ} (x : Fin n → ℝ) : L.pv (fun k => algebraMap ℝ A (x k)) = x := by
  funext k; simp [Loc.pv]

theorem dot_alg {n : ℕ} (x y : Fin n → ℝ) : (fun k => algebraMap ℝ A (x k)) ⬝ᵥ (fun k => algebraMap ℝ A (y k)) = algebraMap ℝ A (x ⬝ᵥ y) := by
  simp [dotProduct, map_sum, map_mul]

theorem cdot {R : Type} [CommSemiring R] {d : ℕ} (b c : R) (a v : Fin d → R) :
    (Fin.cons b a : Fin (d + 1) → R) ⬝ᵥ (Fin.cons c v : Fin (d + 1) → R) = b * c + ∑ k, a k * v k := by
  simp [dotProduct, Fin.sum_univ_succ]

/-- TEST 1: the constant lift of a polytope is an A-realization -/
theorem const_areal (L : Loc A) {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : AReal L v fun i k => algebraMap ℝ A (hz (v i) k) := by
  refine ⟨fun i => ⟨1, one_pos, by rw [pv_alg, one_smul]⟩, fun Z hZ => ?_⟩
  obtain ⟨⟨b, a, h1, h2⟩, -, -⟩ := hZ
  refine ⟨fun k => algebraMap ℝ A ((Fin.cons b a : Fin (d + 1) → ℝ) k), fun i => ?_, fun i => ?_, fun i hi => ?_⟩
  · rw [pv_alg, hz, cdot, mul_one]; exact h1 i
  · rw [pv_alg, hz, cdot, mul_one, h2]; rfl
  · rw [dot_alg]; rw [h2] at hi
    have : (Fin.cons b a : Fin (d + 1) → ℝ) ⬝ᵥ hz (v i) = 0 := by rw [hz, cdot, mul_one]; exact hi
    rw [this, map_zero]

/-- the residue algebra ℝ -/
noncomputable def locR : Loc ℝ := Loc.ofNil (AlgHom.id ℝ ℝ) fun a h => ⟨1, by simpa using h⟩

/-- TEST 2: over ℝ there is one class: each ℝ-realization is equivalent to the constant one -/
theorem real_one {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (X : V → Fin (d + 1) → ℝ) (h : AReal locR v X) : Eqv locR X fun i => hz (v i) := by
  choose ρ hρ e using h.res
  refine ⟨LinearEquiv.refl ℝ _, ρ, fun i => ⟨hρ i, ?_⟩⟩
  have := e i
  simp only [Loc.pv, locR, Loc.ofNil, AlgHom.id_apply] at this
  rw [LinearEquiv.refl_apply]
  exact this

/-! ## The dual numbers -/

/-- the dual numbers ℝ[ε] -/
noncomputable def locD : Loc (DualNumber ℝ) := Loc.ofNil (TrivSqZeroExt.fstHom ℝ ℝ ℝ) fun a h => ⟨2, by
  ext
  · simp [pow_two, TrivSqZeroExt.fst_mul, show TrivSqZeroExt.fst a = 0 from h]
  · simp [pow_two, TrivSqZeroExt.snd_mul, show TrivSqZeroExt.fst a = 0 from h]⟩

end

end PT4.LocSch
