/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.FlexOrder
public import Library.LocalSystems.PolytopeOfZero

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Local structure near a realization

The three end theorems on the normalized system near a realization. The hand proofs and the fidelity statements are in the comments of the theorems. -/

open Module Matrix MvPolynomial
namespace PT4.Ger

open PT4.LocSch PT4.GConv PT4.LocSco PT4.LocSb PT4.LocShp
open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)
open PT4.G (Cls cl base)

/-- **MULTIPLICITY m, AND FLEXES OF EXACT ORDER m - 1.**
Printed words: "For all m ≥ 1 and N there is a projectively unique 4-polytope with more than N vertices, not a pyramid, whose normalized systems at p are locally isomorphic to the equation y^m = 0 at 0." And: "Let k ≥ 1. A polytope as in (a) with m = k + 1 has a
nontrivial first-order flex that extends up to order k, and none of its nontrivial first-order flexes extends up to order k + 1."
HAND PROOF. This is the printed proof. Take the polytope P(C) of `germ_zero` for the one equation y^m = 0 and c = 0. Its columns are rational, so it has a realization P' with rational vertices, and P' is projectively isomorphic to P(C) (`power_polytope`).
The classes of realizations of P' over all local ℝ-algebras with residue field ℝ are the solutions of y^m = 0. By `norm_iso` they are also the solutions of the normalized system with the residue p.
So the two systems are locally isomorphic (`locIso_of`: apply the correspondence to the local rings themselves). The flexes are `flex_order`.
FIDELITY. Forms a are any supporting forms, one for each facet (`Supp`); b and T are any five vertices and any spanning tree. `Fam v a k x α`: polynomials x_i(t), a_F(t) with the values x_i, a_F at t = 0 and
a_F(t)(x_i(t)) ≡ 0 modulo t^(k+1) for i ∈ F. `Triv` is the definition of a trivial flex. The theorem says more than the first printed sentence: the vertices are rational. The second sentence is here for the polytope
of the first; `flex_order` is the general form. The polytope is a realization over ℚ of P(C) for the printed set of caps, as in print. -/
theorem germ_pow (m : ℕ) (hm : 1 ≤ m) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧
    (∀ i k, ∃ q : ℚ, v i k = q) ∧ PowRep v m ∧ (∀ a, Supp v a → ∃ b T, Norm v a b T) ∧
    (∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun _ : Unit => (X () : MvPolynomial Unit ℝ) ^ m) fun _ => 0) ∧
    ∀ k, 1 ≤ k → m = k + 1 → ∀ a, Supp v a → (∃ x α, Fam v a k x α ∧ ¬ Triv v a (fun i j => (x i j).coeff 1) fun Z j => (α Z j).coeff 1) ∧
      ∀ x α, Fam v a (k + 1) x α → Triv v a (fun i j => (x i j).coeff 1) fun Z j => (α Z j).coeff 1 := by
  obtain ⟨V, fV, v, h1, hv, hu, hnp, h4, f, f1, f2⟩ := PT4.LocSys.power_polytope m hm N
  have hm0 : m ≠ 0 := by omega
  refine ⟨V, fV, v, h1, hv, hu, hnp, h4, ⟨f, f1, f2⟩, fun a ha => exists_norm hv hnp ha, fun a b T Nm => ?_, fun k hk e a ha => flex_order hv hnp hk (by rw [← e]; exact ⟨f, f1, f2⟩) ha⟩
  -- the solutions of y^m = 0 with residue 0
  let H : Unit → MvPolynomial Unit ℝ := fun _ => X () ^ m
  have hH : ∀ {A : Type} [CommRing A] [Algebra ℝ A] (y : Unit → A) (k : Unit), aeval y (H k) = y () ^ m := fun y k => by simp [H]
  let e : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zl H (fun _ => 0) L → {y : A // y ^ m = 0} := fun A _ _ L y => ⟨y.1 (), by have := y.2.2 (); rwa [hH _ ()] at this⟩
  have he : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (e A L) := fun A _ _ L => by
    refine ⟨fun x y h => Subtype.ext (funext fun _ => congrArg Subtype.val h), fun y => ⟨⟨fun _ => y.1, fun _ => ?_, fun k => by rw [hH _ k]; exact y.2⟩, rfl⟩⟩
    have := congrArg L.π y.2
    rw [map_pow, map_zero] at this
    exact pow_eq_zero_iff hm0 |>.1 this
  exact iso_norm hv (H := H) (q := fun _ => 0) (fun k => by rw [hH _ k]; exact zero_pow hm0) (fun A _ _ L y => f A L (e A L y)) (fun A _ _ L => (f1 A L).comp (he A L))
    (fun A B _ _ _ _ LA LB φ hφ y => f2 A B LA LB φ hφ (e A LA y)) Nm

/-- **(a) EVERY ISOLATED REAL ZERO OVER ℚ OCCURS.**
Printed words: "Let g_1, ..., g_r be polynomials in n unknowns with rational coefficients, and let c ∈ ℝ^n be an isolated point of the set of their real common zeros. For each N there is a projectively unique 4-polytope with more than N vertices, not a pyramid, such that
for each choice of the five vertices and of the tree the normalized system at p is locally isomorphic to the system g_1 = ... = g_r = 0 at c."
HAND PROOF. This is the printed proof. Take the polytope P(C) for the arithmetic system of the zero, with N₁ > N (`polytope_of_zero`; it joins the lemmas on the facets with four vertices, the four functions, the normal form of the equations, the named rim cells and the arithmetic with lifted caps, and the two propositions on the families).
It is projectively unique, has more than N vertices and is not a pyramid, and its classes of A-realizations are the zeros of g over A with the residue c. By `norm_iso` the classes are also the solutions of the normalized system with the residue p. So the two systems are locally isomorphic (`locIso_of`).
FIDELITY. The polytope is P(C) for the printed set C₀ and the caps C₁ of the arithmetic system; `PT4.LocSys.polytope_of_zero` has this in its statement. `pev g x` is the value of g at x; `IsoZ g c`: g(c) = 0 and some ε > 0 is such that c is the only real zero with all coordinates at a distance less than ε. The number c is any real point (it is then algebraic). -/
theorem germ_zero {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : IsoZ g c) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
    ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧ (∀ a, Supp v a → ∃ b T, Norm v a b T) ∧
    ∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun j => map (algebraMap ℚ ℝ) (g j)) c := by
  obtain ⟨N1, M1, Y, C₁, C, v, -, -, -, -, hp, h1, hu, hnp, -, f, f1, f2⟩ := PT4.LocSys.polytope_of_zero g c hc N
  have hv := hp.poly
  exact ⟨_, inferInstance, v, h1, hv, hu, hnp, fun a ha => exists_norm hv hnp ha, fun a b T Nm =>
    iso_norm hv (H := fun j => map (algebraMap ℚ ℝ) (g j)) (q := c) (fun k => hc.1 k) (fun A _ _ L y => f A L y) (fun A _ _ L => f1 A L) (fun A B _ _ _ _ LA LB φ hφ y => (f2 A B LA LB φ hφ y).symm) Nm⟩

/-- **(b) NOTHING ELSE OCCURS.**
Printed words: "Conversely, let P be a projectively unique 4-polytope that is not a pyramid. Each normalized system of P at p is locally isomorphic to a system of polynomials with rational coefficients at an isolated point of its set of real zeros."
HAND PROOF. The classes of realizations over a test ring are the matrices with 0 at the incidences, 1 on a spanning tree and all minors of size 6 equal to 0, with the residue c of the slack matrix (`only_if`). These equations have
coefficients in ℚ. A real matrix near c with these properties is the slack matrix of a realization, so it is c.
FIDELITY. The polytope is any 4-polytope; the hypothesis "not a pyramid" enters only by the existence of a normalization, so it is not needed in the statement for a given normalization `Norm v a b T`. -/
theorem germ_conv {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v) : ∃ (n r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ), IsoZ g c ∧
    ∀ a b T, Norm v a b T → LocIso (nsys v a b T) (npt v a) (fun j => map (algebraMap ℚ ℝ) (g j)) c := by
  obtain ⟨n, r, g, c, h0, h, hc⟩ := only_if hv
  obtain ⟨f, f1, f2⟩ := h.iso
  exact ⟨n, r, g, c, hc hu, fun a b T Nm => iso_norm hv (H := fun j => map (algebraMap ℚ ℝ) (g j)) (q := c) (fun k => h0 k) (fun A _ _ L y => f A L y) (fun A _ _ L => f1 A L)
    (fun A B _ _ _ _ LA LB φ hφ y => f2 A B LA LB φ hφ y) Nm⟩

end PT4.Ger
