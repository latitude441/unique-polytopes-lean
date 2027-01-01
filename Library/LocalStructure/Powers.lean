/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.AllTestRings

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`pow_poly` of `Library/LocalStructure/AllTestRings.lean` gives the polytope and, for each test ring A, a natural bijection from the y in A with y^m = 0 to the classes of its A-realizations. Choose one realization in each class (`unfold_def`). A homomorphism takes the chosen realization of y to a realization in the class of the image of y, so it is equivalent to the chosen one.

=== STATEMENTS
`deform_pow`: for all m ≥ 1 and N there is a projectively unique 4-polytope with rational vertices and more than N vertices, and for each test ring A a family of A-realizations of it, one in each class, with the index set {y in A : y^m = 0}, compatible with the homomorphisms up to equivalence.
FIDELITY. A test ring is `Loc` of `Library/LocalStructure/TestRings.lean`: a commutative ℝ-algebra with a residue map to ℝ such that each element with a residue that is not 0 is a unit.
-/

/-! # Local structure: powers

An extract: this file holds only the declarations that the theorems of this repository use. -/

open PT4.LocSch PT4.LocSb PT4.Nil
namespace PT4.LocSb

/-- representatives: a family of bijections onto the classes Def(A), natural in A, gives a family of A-realizations, one for each class -/
theorem unfold_def {V : Type} {d : ℕ} (v : V → Fin d → ℝ) {T : ∀ (A : Type) [CommRing A] [Algebra ℝ A], Loc A → Type}
    (mp : ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B), (∀ a, LB.π (φ a) = LA.π a) → T A LA → T B LB)
    (f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), T A L → Def L v)
    (h : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L))
    (n : ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (y : T A LA), dmap φ hφ v (f A LA y) = f B LB (mp A B LA LB φ hφ y)) :
    ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), T A L → V → Fin (d + 1) → A,
      (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), (∀ y, AReal L v (F A L y)) ∧ (∀ y y', Eqv L (F A L y) (F A L y') → y = y') ∧ ∀ X, AReal L v X → ∃ y, Eqv L (F A L y) X) ∧
      ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (y : T A LA),
        Eqv LB (fun i k => φ (F A LA y i k)) (F B LB (mp A B LA LB φ hφ y)) := by
  have q : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (y : T A L), (Quotient.mk _ (Quotient.out (f A L y)) : Def L v) = f A L y := fun A _ _ L y => Quotient.out_eq _
  refine ⟨fun A _ _ L y => (Quotient.out (f A L y)).1, fun A _ _ L => ⟨fun y => (Quotient.out (f A L y)).2, fun y y' e => (h A L).1 ?_, fun X hX => ?_⟩, fun A B _ _ _ _ LA LB φ hφ y => ?_⟩
  · rw [← q A L y, ← q A L y']; exact Quotient.sound e
  · obtain ⟨y, hy⟩ := (h A L).2 (Quotient.mk _ ⟨X, hX⟩)
    refine ⟨y, ?_⟩
    have e := (q A L y).trans hy
    exact Quotient.exact e
  · have e := n A B LA LB φ hφ y
    rw [← q A LA y, ← q B LB] at e
    exact Quotient.exact e

/-- (1) for each m >= 1 and N a projectively unique rational 4-polytope with more than N vertices whose classes of A-realizations are the y in A with y^m = 0, for every test ring A, compatible with all maps -/
theorem deform_pow (m : ℕ) (hm : 1 ≤ m) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
    ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), {y : A // y ^ m = 0} → V → Fin 5 → A,
      (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), (∀ y, AReal L v (F A L y)) ∧ (∀ y y', Eqv L (F A L y) (F A L y') → y = y') ∧ ∀ X, AReal L v X → ∃ y, Eqv L (F A L y) X) ∧
      ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B), (∀ a, LB.π (φ a) = LA.π a) → ∀ (y : {y : A // y ^ m = 0}) (z : {z : B // z ^ m = 0}), z.1 = φ y.1 →
        Eqv LB (fun i k => φ (F A LA y i k)) (F B LB z) := by
  obtain ⟨V, fV, v, h1, h2, h3, h4, f, f1, f2⟩ := pow_poly m hm N
  obtain ⟨F, a, b⟩ := unfold_def v (T := fun A _ _ _ => {y : A // y ^ m = 0}) (fun _ _ _ _ _ _ _ _ φ _ y => powMap m φ y) f f1 f2
  refine ⟨V, fV, v, h1, h2, h3, h4, F, a, fun A B _ _ _ _ LA LB φ hφ y z e => ?_⟩
  obtain rfl : z = powMap m φ y := Subtype.ext e
  exact b A B LA LB φ hφ y

end PT4.LocSb
