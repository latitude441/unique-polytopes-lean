/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.FromSolutions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE END STATEMENT, REDUCED TO ONE NAMED STATEMENT. If each A-realization of the polytope of v0 is equivalent to XZ z for an A-point z (the statement `SurjS`, proved in `Library/LocalStructure/AllTestRings.lean`), then for every A the map
z ↦ class of XZ z from the A-points of the step system with residue v0 to Def(A) is a bijection; and the map is natural in A (for every map of ℝ-algebras A → B over ℝ).
HAND PROOF. Bijective: injective by `pmap_inj` of `Library/LocalStructure/FromSolutions.lean`, onto by SurjS. Natural: for φ : A → B with π_B ∘ φ = π_A, the values at φ ∘ z of the functions of the class are the images under φ of the values at z (φ(p(z)) = p(φ z),
uniqueness `Ev.uniq` of `Library/LocalStructure/Evaluation.lean`), so the lifts of φ ∘ z are the images of the lifts of z, and XZ (φ ∘ z) = φ (XZ z) (the chart is a real matrix). φ maps A-realizations to B-realizations (forms and residues are mapped) and
equivalences to equivalences (GL over A maps to GL over B; π_B(φ u) = π_A(u) > 0).
FIDELITY. `SurjS` is a hypothesis in this file, and `surjS` in `Library/LocalStructure/AllTestRings.lean` proves it: for every A with a Loc structure and every A-realization X of the polytope of v0 there is an A-point z with XZ z equivalent to X. `endS` is this bijection at v0 under SurjS.
`nat_XZ` / `nat_pmap` state the naturality.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Let SurjS be the statement that each A-realization of the polytope of v0 is equivalent to XZ z for an A-point z, for each test ring A. If SurjS holds, the map from A-points to classes is a bijection for each A (`endS`). SurjS is proved in `Library/LocalStructure/AllTestRings.lean`.
-/

/-! # Local structure: injectivity

An extract: this file holds only the declarations that the theorems of this repository use. -/

open scoped Matrix
open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil
namespace PT4.LocSch

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] [DecidableEq I] [DecidableEq K] {E : ES I K R} {x0 : I → ℝ}
/-- Surjectivity. This is only the statement; `surjS` in `Library/LocalStructure/AllTestRings.lean` proves it. Each A-realization of the polytope of x0 is equivalent to the A-realization of an A-point -/
def SurjS (N : ℕ) (h : E.Ok) (h0 : E.Sl x0) (n0 : E.Nr x0) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (X : VV (Qc' I K R ⊕ R) (lay E N).N1 (lay E N).M1 (lay E N).S.card → Fin 5 → A),
    AReal L (Qc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N x0) (Cv E N x0) (lay_grid N h h0 n0).2.1) X →
      ∃ z : I → A, APt L E x0 z ∧ Eqv L (XZ (N := N) h h0 n0 z) X

/-- THE BIJECTION AT x0, UNDER SurjS: the A-points of the step system with residue x0 are in bijection with Def(A) of the polytope of x0 -/
theorem endS (N : ℕ) (h : E.Ok) (h0 : E.Sl x0) (n0 : E.Nr x0) (hS : SurjS N h h0 n0) (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) :
    Function.Bijective (pmap (L := L) (N := N) h h0 n0) := by
  refine ⟨pmap_inj h h0 n0, fun c => ?_⟩
  induction c using Quotient.inductionOn with
  | h X =>
    obtain ⟨z, hz, e⟩ := hS A L X.1 X.2
    exact ⟨⟨z, hz⟩, Quotient.sound e⟩

end

end PT4.LocSch
