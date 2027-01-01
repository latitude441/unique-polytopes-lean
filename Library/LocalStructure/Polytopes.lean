/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.NormalizedSystem
public import Library.LocalStructure.Powers
public import Library.LocalStructure.Helpers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A 4-polytope that is not a pyramid has five vertices with independent vectors and a connected graph of non-incidences, so there is a normalization for each choice of the supporting forms. If the solutions of a system H with the residue q are, naturally, the classes of realizations of v, then by `norm_iso` they correspond to the solutions of the normalized system with the residue p. By `locIso_of` the two systems are locally isomorphic.

=== STATEMENTS
`exists_norm`: each choice of supporting forms of a 4-polytope that is not a pyramid is a part of a normalization. `iso_norm`: a system whose solutions over all test rings are the classes of realizations of v is locally isomorphic to each normalized system of v.
-/

/-! # Local structure: polytopes

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module Matrix MvPolynomial
namespace PT4.Ger

open PT4.LocSch PT4.GConv PT4.LocSco PT4.LocSb
open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)
open PT4.G (Cls cl base)
open PT4Fin (Eh hom Fct)

/-- the forms a_Z are supporting forms of the facets: nonnegative at the vertices, and 0 exactly at the vertices of the facet -/
def Supp {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (a : Fac v → Fin (d + 1) → ℝ) : Prop := (∀ Z i, 0 ≤ a Z ⬝ᵥ hz (v i)) ∧ ∀ Z i, a Z ⬝ᵥ hz (v i) = 0 ↔ i ∈ Z.1

/-- for all supporting forms, a 4-polytope that is not a pyramid has five vertices and a spanning tree as in the definition of the normalized system -/
theorem exists_norm {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : IsPolytope v) (hnp : ¬ PT4FlagP.IsPyramid v) {a : Fac v → Fin 5 → ℝ} (ha : Supp v a) : ∃ b T, Norm v a b T := by
  classical
  obtain ⟨b, z, hb⟩ := frame0 hv
  have C : Ctx (base hv) (fun p => a p.2 ⬝ᵥ hz (v p.1)) (fun _ => 1) a :=
    ⟨⟨fun i Z hi => (ha.2 Z i).2 hi, fun i Z hi => lt_of_le_of_ne (ha.1 Z i) fun e => hi ((ha.2 Z i).1 e.symm)⟩, fun _ => one_pos, fun i Z => by rw [one_mul]; rfl⟩
  let φ : Fct v → Fac v := fun F => ⟨F.1, (PT4Fin.isFacet_iff v hv _).2 F.2⟩
  have hφ : Function.Surjective φ := fun Z => ⟨⟨Z.1, (PT4Fin.isFacet_iff v hv _).1 Z.2⟩, rfl⟩
  let G : SimpleGraph (V ⊕ Fct v) := (graph v).comap (Sum.map id φ)
  have hG := PT4FlagP.connected_of_not_pyramid v hv hnp G fun i F hi => (graph_adj i (φ F)).2 hi
  have hc : (graph v).Connected := by
    have := hG.map (SimpleGraph.Hom.comap (Sum.map id φ) (graph v)) (Sum.map_surjective.2 ⟨Function.surjective_id, hφ⟩)
    exact this
  obtain ⟨T, h1, h2⟩ := hc.exists_isTree_le
  exact ⟨b, T, ha.1, ha.2, (C.ind hb).1, h1, h2⟩

instance {V : Type} {d : ℕ} [Finite V] (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v)) : Finite (Eq v T) := inferInstanceAs (Finite (_ ⊕ _ ⊕ _))

/-- a system whose solutions over all test rings are the classes of realizations of v is locally isomorphic to each normalized system of v -/
theorem iso_norm {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {τ l : Type} [Finite τ] [Finite l] {H : l → MvPolynomial τ ℝ} {q : τ → ℝ} (hq : ∀ k, aeval q (H k) = 0)
    (g : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zl H q L → Def L v)
    (hg : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (g A L))
    (hn : ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zl H q LA),
      dmap φ hφ v (g A LA x) = g B LB (zlMap H q φ hφ x))
    {a : Fac v → Fin (d + 1) → ℝ} {b : Fin (d + 1) → V} {T : SimpleGraph (V ⊕ Fac v)} (N : Norm v a b T) : LocIso (nsys v a b T) (npt v a) H q := by
  obtain ⟨f, hf, hfn⟩ := norm_iso hv N
  refine locIso_of (npt_zero N) hq (fun A _ _ L x => (Equiv.ofBijective _ (hg A L)).symm (f A L x)) (fun A _ _ L => (Equiv.bijective _).comp (hf A L)) fun A B _ _ _ _ LA LB φ hφ x => ?_
  refine (hg B LB).1 ?_
  rw [← hn, ← hfn]
  have e : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (y : Def L v), g A L ((Equiv.ofBijective _ (hg A L)).symm y) = y := fun A _ _ L y => (Equiv.ofBijective _ (hg A L)).apply_symm_apply y
  rw [e, e]

end PT4.Ger
