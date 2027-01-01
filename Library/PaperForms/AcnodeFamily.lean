/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagCounterexample.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 12.7 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

Objects. For natural numbers a, b the polytope P(a,b) in R^4 has the following vertices: the 17a + 102 vertices v_t of the first polygon, the 14b + 102 vertices u_r of the second polygon, six caps for each of the a b copies of the gadget, and the caps of the fixed set C_0 for N1 = 17a + 1 and M1 = 14b + 1. f0 is the number of vertices, f3 is the number of facets (as vertex sets), and f03 is the number of pairs (facet, vertex on it).

host_card_eq. The caps of C_0 are listed by an explicit bijection: three domino caps for each of the M1 + 99 rows, one cap D' for each of M1 + 98 rows, one cap X' for each of M1 + 97 rows, the same for the columns with N1, and three level caps. The sum is 3(M1+99) + (M1+98) + (M1+97) + 3(N1+99) + (N1+98) + (N1+97) + 3 = 5(N1 + M1) + 987.

f0_eq. f0 = (17a + 102) + (14b + 102) + 6ab + 5(17a + 14b + 2) + 987 = 6ab + 102a + 84b + 1201.

prop_acncount. That P(a,b) is a polytope is part of the theorem acnode_family (the polytope P(a,b) exists, is projectively unique, and has the facets of the open cells). The inequality is the theorem acn_count, written with integers. Its proof is the count of the paper:
1. Each facet of P(a,b) is the facet of an open cell, or the facet of one of the 7ab special points (seven for each copy, with five vertices), or it has at most four vertices (classify).
2. The facet of an open cell has four polygon vertices and one more vertex for each cap whose rim contains the cell. A cap of C_0 has 6 rim cells, or 10 if it is a level cap. The caps of one copy have together 16 rim cells.
3. The sum over all facets gives f03 <= 4 f3 + (6|C_0| + 12) + 16ab + 7ab.
4. With |C_0| = 5(N1 + M1) + 987 and the value of f0 this gives f03 + ab <= 4(f0 + f3) + 102a + 84b + 1190.

=== STATEMENTS
* prop_acncount : Let a and b be natural numbers (0 is allowed; the paper has a, b >= 1). Let P be the family acn a b of points of R^4 that is indexed by the vertex names. Then (1) P is a polytope with these vertices: the points span R^4 as an affine space and no point is in the convex hull of the others. (2) The number of vertex names is f0 = 6ab + 102a + 84b + 1201. (3) As integers, ab - 102a - 84b - 1190 <= 4(f0 + f3) - f03, where f3 is the number of facets (as vertex sets) and f03 is the number of pairs (facet, vertex in it). The coordinates of the family can differ from those of the paper by a projective transformation; the three numbers do not depend on this.
  Reader verdict: FAITHFUL
-/

/-! # The paper, Lemma 12.5 (lem:five) and Proposition 12.7 (prop:acncount): the polytopes P(a,b)

SOURCE. (lem:five) (prop:acncount); construction.
The polytope is `PT4.Acn.acn a b` of the module Library.FlagCounterexample.Main. Its vertices are named by `Vtx`: `.inl t` = v_t, `.inr (.inl r)` = u_r, `.inr (.inr (.inl (i,j,c)))` = the cap c (0,..,5 = R1,..,R4,W1,W2) of the
copy (i,j), `.inr (.inr (.inr d))` = the caps of C_0.
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open PT4.Red PT4.Arith PT4.Acn Module

namespace PL.U3

noncomputable section

variable {a b : ℕ}

/-! ## The numbers -/
/-- the exact number of the caps in C_0 -/
theorem host_card_eq (N1 M1 : ℕ) : Nat.card {c : Ix0 // c.Ok N1 M1 (∅ : Finset ℝ).card} = 5 * (N1 + M1) + 987 := by
  let g : (Fin (M1 + 99) × Fin 3) ⊕ Fin (M1 + 98) ⊕ Fin (M1 + 97) ⊕ (Fin (N1 + 99) × Fin 3) ⊕ Fin (N1 + 98) ⊕ Fin (N1 + 97) ⊕ Fin 3 → {c : Ix0 // c.Ok N1 M1 (∅ : Finset ℝ).card}
    | .inl x => ⟨.rdom (x.1 + 1) x.2, by simp only [Ix0.Ok]; omega⟩
    | .inr (.inl j) => ⟨.rD (j + 1), by simp only [Ix0.Ok]; omega⟩
    | .inr (.inr (.inl j)) => ⟨.rX (j + 2), by simp only [Ix0.Ok]; omega⟩
    | .inr (.inr (.inr (.inl x))) => ⟨.cdom (x.1 + 1) x.2, by simp only [Ix0.Ok, Finset.card_empty]; omega⟩
    | .inr (.inr (.inr (.inr (.inl i)))) => ⟨.cD (i + 1), by simp only [Ix0.Ok]; omega⟩
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => ⟨.cX (i + 2), by simp only [Ix0.Ok]; omega⟩
    | .inr (.inr (.inr (.inr (.inr (.inr 0))))) => ⟨.L1, trivial⟩
    | .inr (.inr (.inr (.inr (.inr (.inr 1))))) => ⟨.L2, trivial⟩
    | .inr (.inr (.inr (.inr (.inr (.inr 2))))) => ⟨.L3, trivial⟩
  have hs : Function.Surjective g := by
    rintro ⟨c, hc⟩
    cases c with
    | rdom z s => simp only [Ix0.Ok] at hc; exact ⟨.inl (⟨z - 1, by omega⟩, s), Subtype.ext (by show Ix0.rdom (z - 1 + 1) s = _; rw [Nat.sub_add_cancel hc.1])⟩
    | rD j => simp only [Ix0.Ok] at hc; exact ⟨.inr (.inl ⟨j - 1, by omega⟩), Subtype.ext (by show Ix0.rD (j - 1 + 1) = _; rw [Nat.sub_add_cancel hc.1])⟩
    | rX j => simp only [Ix0.Ok] at hc; exact ⟨.inr (.inr (.inl ⟨j - 2, by omega⟩)), Subtype.ext (by show Ix0.rX (j - 2 + 2) = _; rw [Nat.sub_add_cancel hc.1])⟩
    | cdom t s => simp only [Ix0.Ok, Finset.card_empty] at hc; exact ⟨.inr (.inr (.inr (.inl (⟨t - 1, by omega⟩, s)))), Subtype.ext (by show Ix0.cdom (t - 1 + 1) s = _; rw [Nat.sub_add_cancel hc.1])⟩
    | cD i => simp only [Ix0.Ok] at hc; exact ⟨.inr (.inr (.inr (.inr (.inl ⟨i - 1, by omega⟩)))), Subtype.ext (by show Ix0.cD (i - 1 + 1) = _; rw [Nat.sub_add_cancel hc.1])⟩
    | cX i => simp only [Ix0.Ok] at hc; exact ⟨.inr (.inr (.inr (.inr (.inr (.inl ⟨i - 2, by omega⟩))))), Subtype.ext (by show Ix0.cX (i - 2 + 2) = _; rw [Nat.sub_add_cancel hc.1])⟩
    | L1 => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr 0))))), rfl⟩
    | L2 => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr 1))))), rfl⟩
    | L3 => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr 2))))), rfl⟩
  have hi : Function.Injective g := by
    intro x y h
    have h := congrArg Subtype.val h
    rcases x with x | x | x | x | x | x | x <;> rcases y with y | y | y | y | y | y | y
    all_goals first
      | (simp only [g, Ix0.rdom.injEq, Ix0.cdom.injEq, Ix0.rD.injEq, Ix0.rX.injEq, Ix0.cD.injEq, Ix0.cX.injEq, reduceCtorEq] at h; done)
      | (simp only [g, Ix0.rdom.injEq, Ix0.cdom.injEq] at h; obtain ⟨h, h'⟩ := h; have e : x = y := Prod.ext (Fin.ext (by omega)) h'; rw [e])
      | (simp only [g, Ix0.rD.injEq, Ix0.rX.injEq, Ix0.cD.injEq, Ix0.cX.injEq] at h; have := Fin.ext (show x.val = y.val by omega); rw [this])
      | (fin_cases x <;> fin_cases y <;> first | rfl | (simp [g] at h; done))
      | (fin_cases x <;> simp [g] at h; done)
      | (fin_cases y <;> simp [g] at h; done)
  rw [← Nat.card_congr (Equiv.ofBijective g ⟨hi, hs⟩)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem f0_eq (a b : ℕ) : Nat.card (Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) = 6 * a * b + 102 * a + 84 * b + 1201 := by
  have : Finite {c : Ix0 // c.Ok (17 * a + 1) (14 * b + 1) (∅ : Finset ℝ).card} := Nat.finite_of_card_ne_zero (by rw [host_card_eq]; omega)
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_zmod, Nat.card_zmod, nA_eq, mB_eq, host_card_eq]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Proposition 12.7 (prop:acncount)** of the paper: P(a,b) is a polytope with f0 = 6ab + 102a + 84b + 1201 vertices, and 4(f0 + f3) - f03 >= ab - 102a - 84b - 1190.
HAND PROOF. f0: there are 17a+102 vertices v_t, 14b+102 vertices u_r, 6ab caps of copies and 5(N1+M1)+987 caps of C_0 (three caps D for each of the M1+99 rows, one D' for each of M1+98 rows, one X' for each of M1+97 rows,
the same for the columns with N1, and three level caps), N1 = 17a+1, M1 = 14b+1. The inequality is the theorem PT4.Acn.acn_count (its hand proof is in the module Library.FlagCounterexample.Main; it is the proof of the paper).
FIDELITY. f0 = number of vertices, f3 = number of vertex sets of faces of rank 4 (the facets, PT4Fin.isFacet_iff), f03 = number of pairs (facet, vertex on it). The inequality is stated in the integers. a, b are any natural numbers (the paper:
a, b >= 1). The chart of the library polytope differs from the paper by a projective map; the numbers do not depend on it. Uniform in a and b. -/
theorem prop_acncount (a b : ℕ) : PU6.IsPolytope (acn a b) ∧ Nat.card (Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) = 6 * a * b + 102 * a + 84 * b + 1201 ∧
    (a * b : ℤ) - 102 * a - 84 * b - 1190 ≤
      4 * ((Nat.card (Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) : ℤ) + Nat.card (PT4Fin.Fct (acn a b))) -
        Nat.card {p : PT4Fin.Fct (acn a b) × Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅ // p.2 ∈ p.1.1} := by
  refine ⟨(acnode_family a b).1, f0_eq a b, ?_⟩
  have h := acn_count a b
  have h : ((_ : ℕ) : ℤ) ≤ _ := Int.ofNat_le.2 h
  push_cast at h
  linarith

end

end PL.U3
