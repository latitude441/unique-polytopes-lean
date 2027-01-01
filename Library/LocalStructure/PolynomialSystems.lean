/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.IsolatedZero

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
POLYTOPES FOR ISOLATED ZEROS, REDUCED TO ONE STATEMENT ON STEP SYSTEMS. (1) `esGerm`: a step system E (`ES` of `Library/LocalStructure/Helpers.lean`) with E.Ok and exactly ONE real solution v0, inside the bounds Nr, gives a projectively unique 4-polytope with more than N vertices whose Def(A) is the set of A-points of E with residue v0,
naturally in A. (2) `TransAt g c`: the statement that the germ of {g = 0} at the real point c is the germ of a step system at its only real solution. (3) `polyAlg`: TransAt g c gives a projectively unique 4-polytope with Def(A) = {x ∈ A^n : π(x) = c, g(x) = 0}, naturally in A.
HAND PROOF. (1) as `germ` of `Library/LocalStructure/Germs.lean` with a general E: lay_input with the one-point set Unit, the engine (realize) for projective uniqueness, theoremS for Def. (3) compose the bijection of TransAt with (1).
FIDELITY. `Zr g c L` = {x ∈ A^n : π(x_i) = c_i, g_j(x) = 0}. `TransAt g c`: there are finite types I, K, R, a step system E on them with E.Ok, a real solution v0 with the bounds, v0 the ONLY real solution, and for every A a bijection Zr g c L → {A-points of E with residue v0}, compatible with all φ : A → B over ℝ.
`MissingAlg`: TransAt g c for every list g over ℚ and every real c that is an isolated real common zero. `Library/LocalStructure/AlgebraicPoints.lean` proves it for each c. PU6.* are the definitions of `Library/DimSix/Main.lean`; the polytope of (1) need not have rational coordinates.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
(`esGerm`) Let E be a good step system (ES.Ok of `Library/LocalStructure/Helpers.lean`) with exactly one real solution v0, near the given numbers. For each N there is a projectively unique 4-polytope with more than N vertices whose classes over each test ring A are in bijection with the solutions of E over A with residue v0, compatible with all maps of test rings. `TransAt g c` is the statement that there is such a step system E and, for each test ring A, a bijection from the x in A^n with residue c and g(x) = 0 onto the solutions of E over A with residue v0, compatible with all maps. (`polyAlg`) If TransAt g c holds, there is such a polytope for the points x. `MissingAlg` is the statement that TransAt g c holds at each isolated real zero; `Library/LocalStructure/AlgebraicPoints.lean` proves it.
-/

/-! # Local structure: polynomial systems

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch PT4.LocSb
set_option linter.unusedSectionVars false
namespace PT4.LocShp

/-- (1) A STEP SYSTEM WITH EXACTLY ONE REAL SOLUTION GIVES A PROJECTIVELY UNIQUE 4-POLYTOPE WHOSE DEFORMATION FUNCTOR IS THE FUNCTOR OF ITS A-POINTS -/
theorem esGerm {I K R : Type} [Fintype I] [Fintype K] [Fintype R] [DecidableEq I] [DecidableEq K] (E : ES I K R) (v0 : I → ℝ) (h : E.Ok) (h0 : E.Sl v0) (n0 : E.Nr v0)
    (hu : ∀ v, E.Sl v → v = v0) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧
      ∃ f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), {z : I → A // APt L E v0 z} → Def L v,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (z : I → A) (hz : APt LA E v0 z),
          dmap φ hφ v (f A LA ⟨z, hz⟩) = f B LB ⟨_, apt_map φ hφ hz⟩ := by
  have inp := lay_input E N h (fun _ : Unit => v0) (fun _ => h0) (fun _ => n0) (fun _ _ _ => rfl) (fun x hx => ⟨(), (hu x hx).symm⟩)
  let D := lay E N
  let fV : Fintype (VV (Qc' I K R ⊕ R) D.N1 D.M1 D.S.card) := Fintype.ofFinite _
  obtain ⟨tb, tn⟩ := theoremS (E := E) (v0 := v0) N h h0 n0
  refine ⟨_, fV, Qc D.N1 D.M1 D.S.card (Xv E N v0) (Cv E N v0) (inp.card ()), ?_, poly_c (inp.sys ()) _, ?_, fun A _ _ L => pmap (L := L) (N := N) h h0 n0,
    fun A _ _ L => tb A L, fun A B _ _ _ _ LA LB φ hφ z hz => tn A B LA LB φ hφ z hz⟩
  · have k := Fintype.card_le_of_injective (Sum.inl : ZMod (D.N1 + D.S.card + 100 + 1) → VV (Qc' I K R ⊕ R) D.N1 D.M1 D.S.card) Sum.inl_injective
    rw [ZMod.card] at k
    have : N ≤ D.N1 := by show N ≤ N + _ + 100; omega
    exact lt_of_lt_of_le (by omega) k
  · intro κ _ w _ σ hσ
    obtain ⟨_, h⟩ := realize _ _ inp.sys inp.card inp.same () (inp.rigid ()) w σ hσ
    exact h

variable {n r : ℕ}
/-- the solutions over A with residue c (c real) -/
def Zr (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) : Type :=
  {x : Fin n → A // (∀ i, L.π (x i) = c i) ∧ ∀ j, pev (g j) x = 0}

def zrMap (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] {LA : Loc A} {LB : Loc B}
    (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA) : Zr g c LB :=
  ⟨fun i => φ (x.1 i), fun i => by rw [hφ]; exact x.2.1 i, fun j => by rw [pev_map, x.2.2 j, map_zero]⟩

/-- (2) THE GERM OF {g = 0} AT c IS THE GERM OF A STEP SYSTEM AT ITS ONLY REAL SOLUTION -/
def TransAt (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) : Prop :=
  ∃ (I K R : Type) (_ : Fintype I) (_ : Fintype K) (_ : Fintype R) (_ : DecidableEq I) (_ : DecidableEq K) (E : ES I K R) (v0 : I → ℝ),
    E.Ok ∧ E.Sl v0 ∧ E.Nr v0 ∧ (∀ v, E.Sl v → v = v0) ∧
    ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → {z : I → A // APt L E v0 z},
      (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
      ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
        (F B LB (zrMap g c φ hφ x)).1 = fun i => φ ((F A LA x).1 i)

/-- TransAt at every isolated real common zero, also for irrational c. This is only the statement; `missingAlg` in `Library/LocalStructure/AlgebraicPoints.lean` proves it. -/
def MissingAlg : Prop :=
  ∀ (n r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ), (∀ j, pev (g j) c = 0) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin n → ℝ, (∀ j, pev (g j) x = 0) → (∀ i, |x i - c i| < ε) → x = c) → TransAt g c

/-- (3) FROM TransAt: a projectively unique 4-polytope with Def(A) = {x ∈ A^n : π(x) = c, g(x) = 0}, naturally in A -/
theorem polyAlg (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hT : TransAt g c) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧
      ∃ f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → Def L v,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
          dmap φ hφ v (f A LA x) = f B LB (zrMap g c φ hφ x) := by
  obtain ⟨I, K, R, _, _, _, _, _, E, v0, h, h0, n0, hu, F, Fb, Fn⟩ := hT
  obtain ⟨V, fV, v, h1, h2, h3, f, fb, fn⟩ := esGerm E v0 h h0 n0 hu N
  refine ⟨V, fV, v, h1, h2, h3, fun A _ _ L x => f A L (F A L x), fun A _ _ L => (fb A L).comp (Fb A L), fun A B _ _ _ _ LA LB φ hφ x => ?_⟩
  have k := fn A B LA LB φ hφ (F A LA x).1 (F A LA x).2
  refine k.trans (congrArg (f B LB) (Subtype.ext ?_))
  exact (Fn A B LA LB φ hφ x).symm

end PT4.LocShp
