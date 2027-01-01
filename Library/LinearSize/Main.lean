/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LinearSize.Bijection
public import Library.LinearSize.Count

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE PRICE OF A PRESCRIBED SPACE OF SHAPES IS LINEAR. For each program P of size B (`Library/LinearSize/Programs.lean`: n variables, steps x_a + x_b = x_c, x_a x_b = x_c, x_a = 1, conditions x_a > 0) there is ONE face lattice of 4-polytopes with at most 53785 B + 111373 vertices whose projective classes with names are in bijection with the set S of P, for EVERY realization, and the class of the point x has a member with all coordinates in a subfield L of R exactly if all x_i are in L. The number of vertices is exactly 111373 + 25787 n + 3529 A + 53785 M + 3529 O + 2094 Z.
HAND PROOF. sys P has |I| = 52 + 13n + A + O + Z + 25M names and |K| + |R| = 52 + 12n + 2A + 2O + Z + 26M sums and square steps (card_Nm, card_SmR). The map x |-> vals x is a bijection of S onto the solutions of sys P with the bounds Nr and with "all names in L iff all x_i in L" (`Library/LinearSize/Bijection.lean`). lay_engine (N = 0) gives the polytopes with 659|I| + 1435(|K| + |R|) + 2485 vertices = 111373 + 25787 n + 3529 A + 3529 O + 2094 Z + 53785 M <= 53785 B + 111373.
FIDELITY. PU6.IsPolytope, PU6.IsCombIso, PU6.IsProjIso are the definitions of `Library/DimSix/Main.lean`, used without change. `prog_polytope`: for every program (S may be empty, finite or infinite, bounded or not) a vertex set V with the given number of elements and polytopes Q x, x in S, with: one face lattice with names; Q x and Q x' projectively equivalent with names exactly if x = x'; every realization (w, sigma) of this face lattice is projectively equivalent with names to Q x for exactly one x; the class of x has a member over L iff all x_i are in L. `prog_cls`: the same in the words of classes: for each point x0 of S, M(Q x0) = PT4.G.Cls (Q x0) is in bijection with S, keeping fields. No topology is stated. The bound counts the vertices, Fintype.card V; the polytopes have no repeated vertex (convex independence in PU6.IsPolytope).

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
A d-polytope is given by the finite list of its vertices in R^d: convex position, affine span R^d, each vertex listed once; the vertices have names. Two lists have the same faces by a matching of the names if the matching carries faces to faces in both directions. Projectively equivalent, with names: by a projective map that is defined on the whole first polytope and respects the matching. A class is a projective class WITH NAMES. A program P has n real variables and four finite lists of conditions: x_a + x_b = x_c, x_a x_b = x_c, x_a = 1, x_a > 0. Its size B is n plus the number of the list entries, repeated entries counted. Its solutions are the points x of R^n that meet every condition.
(1) For each program P there are one finite set V of names and, for each solution x of P, a 4-polytope Q_x with the vertex names V, all with the same faces, names kept; V does not depend on x.
(2) V has exactly 111373 + 25787 n + 3529 (sums) + 3529 (ones) + 2094 (signs) + 53785 (products) elements, and this is at most 53785 B + 111373.
(3) Q_x and Q_x' are projectively equivalent with names if and only if x = x'; and every 4-polytope with the faces of these polytopes, by any matching, is projectively equivalent, by this matching, to exactly one Q_x. So, if P has a solution, the classes of this type are the solutions of P, for EVERY realization.
(4) For each subfield L of R the class of Q_x has a member with all coordinates in L if and only if all coordinates of x are in L.
(1) to (4) are `prog_polytope`. (`prog_cls`) The same in the words of classes: for each solution x0 there is a 4-polytope with this number of vertices and a bijection of its set of classes with the solutions of P, such that a class has a member over L if and only if all coordinates of its solution are in L.
-/

/-! # Linear size: main

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf
namespace PT4.Sz

theorem count (P : Prog) : 6 * 0 + 659 * Fintype.card (Nm P) + 1435 * (Fintype.card (Sm P) + Fintype.card (SqI P)) + 2485 =
    111373 + 25787 * P.n + 3529 * P.add.length + 3529 * P.one.length + 2094 * P.pos.length + 53785 * P.mul.length := by
  rw [card_Nm, card_SmR]; ring

theorem count_le (P : Prog) : 111373 + 25787 * P.n + 3529 * P.add.length + 3529 * P.one.length + 2094 * P.pos.length + 53785 * P.mul.length ≤
    53785 * P.size + 111373 := by
  unfold Prog.size; omega

/-- THE END THEOREM: a 4-polytope with at most 53785 B + 111373 vertices whose classes with names are the points of the set of a program of size B -/
theorem prog_polytope (P : Prog) :
    ∃ (V : Type) (_ : Fintype V) (Q : P.Sol → V → Fin 4 → ℝ),
      Fintype.card V = 111373 + 25787 * P.n + 3529 * P.add.length + 3529 * P.one.length + 2094 * P.pos.length + 53785 * P.mul.length ∧
      Fintype.card V ≤ 53785 * P.size + 111373 ∧
      (∀ y, PU6.IsPolytope (Q y)) ∧
      (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl V)) ∧
      (∀ y y', PU6.IsProjIso (Q y) (Q y') (Equiv.refl V) ↔ y = y') ∧
      (∀ (y : P.Sol) (κ : Type) [Fintype κ] (w : κ → Fin 4 → ℝ) (σ : V ≃ κ), PU6.IsCombIso (Q y) w σ → ∃! y', PU6.IsProjIso (Q y') w σ) ∧
      (∀ (y : P.Sol) (L : Subfield ℝ), (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ) (σ : V ≃ κ),
        PU6.IsPolytope w ∧ PU6.IsProjIso (Q y) w σ ∧ ∀ v l, w v l ∈ L) ↔ ∀ i, y.1 i ∈ L) := by
  obtain ⟨V, fV, Q, hc, h1, h2, h3, h4, h5⟩ := lay_engine (sys P) 0 sys_ok (Y := P.Sol) (fun y => vals y.1) (fun y => vals_sl y.2) (fun y => vals_nr _)
    (fun y y' h => Subtype.ext (vals_inj h)) (fun v hv => by obtain ⟨x, hx, e⟩ := sl_vals hv; exact ⟨⟨x, hx⟩, e⟩)
  refine ⟨V, fV, Q, by rw [hc, count], by rw [hc, count]; exact count_le P, h1, h2, h3, h4, fun y L => (h5 y L).trans (vals_field y.1 L)⟩

end PT4.Sz
